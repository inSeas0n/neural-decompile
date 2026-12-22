"""Cold, read-only, zero-VRAM Mathlib4 premise resolver over ``HPR2`` binary indexes.

This module implements a pure-stdlib, file-backed ``mmap`` reader for the
``HPR2`` (``mathlib_premise_v2.bin``) binary contract without loading the
441k-declaration corpus into RAM, without calling Ollama/embedding models,
and without touching any GPU device.

When the ``HPR2`` binary is unavailable (e.g. in minimal CI environments),
:class:`Hpr2PremiseResolver` degrades gracefully (``is_available() == False``
and lookup methods return empty lists) rather than raising.
"""

from __future__ import annotations

import hashlib
import math
import mmap
import os
import re
import struct
import zlib
from dataclasses import dataclass
from functools import lru_cache
from pathlib import Path
from typing import Any

HPR2_MAGIC = b"HPR2"
HPR2_FOOTER_MAGIC = b"2RPH"
HPR2_FORMAT_VERSION = 2

SEC_DECL_META = 0x01
SEC_BM_WAND_POSTINGS = 0x06
SEC_DECL_STRINGS = 0x0C

ROLE_CONCL_PATH = 0
ROLE_REWRITE_LHS = 1
ROLE_HYP_ELIM = 2
ROLE_SYMBOLS = 3
ROLE_CTOR_PROBES = 4

_FNV1A_OFFSET = 0xCBF29CE484222325
_FNV1A_PRIME = 0x100000001B3
_MASK64 = 0xFFFFFFFFFFFFFFFF
_HASH60_MASK = 0x0FFFFFFFFFFFFFFF

_HDR_STRUCT = struct.Struct("<4sHHIIIHHIIIIQQQHHI56s")
_SEC_STRUCT = struct.Struct("<IIQQQ")
_DECL_META_STRUCT = struct.Struct("<IIBBBBIHHI")
_POSTING_KEY_STRUCT = struct.Struct("<QQIHH")
_WAND_BLOCK_HDR_STRUCT = struct.Struct("<IfIIQQHHHH6I")
_DECL_STR_HDR_STRUCT = struct.Struct("<IIIIQQQQQQ")
_FOOTER_STRUCT = struct.Struct("<32sI6I4s")
_U32_STRUCT = struct.Struct("<I")

DEFAULT_HPR2_PATH: Path | None = None

# Short, non-discriminative tokens ignored during generic query tokenization.
_STOP_TOKENS = frozenset(
    {
        "the",
        "and",
        "for",
        "with",
        "from",
        "that",
        "this",
        "rule",
        "fwd",
        "rev",
        "step",
        "expr",
        "le",
        "eq",
    }
)

# Map common MathLang s-expr operators / domain words into Mathlib4 HPR2 symbols.
_SEXPR_OP_TO_MATHLIB_TOKENS: dict[str, tuple[str, ...]] = {
    "sq": ("sq", "sq_nonneg", "pow_two"),
    "abs": ("abs", "abs_nonneg", "abs_add_le"),
    "tr": ("Matrix.trace", "trace"),
    "det": ("Matrix.det", "det"),
    "trans": ("Matrix.transpose", "transpose"),
    "matmul": ("Matrix.mul", "HMul.hMul"),
    "frob2": ("Matrix.trace", "frobenius"),
    "le": ("LE.le", "le"),
    "+": ("add", "HAdd.hAdd"),
    "-": ("sub", "HSub.hSub"),
    "*": ("mul", "HMul.hMul"),
    "/": ("div", "HDiv.hDiv"),
    "inv": ("inv", "Inv.inv"),
    "neg": ("neg", "Neg.neg"),
}

_KIND_NAMES = {
    0: "theorem",
    1: "lemma",
    2: "def",
    3: "abbrev",
    4: "instance",
    5: "inductive",
    6: "structure",
    7: "class",
    8: "axiom",
}


def align_up(value: int, align: int = 64) -> int:
    return (value + (align - 1)) & ~(align - 1)


def fnv1a64(data: bytes) -> int:
    h = _FNV1A_OFFSET
    for b in data:
        h ^= b
        h = (h * _FNV1A_PRIME) & _MASK64
    return h


def encode_posting_key(role: int, token: str | bytes) -> int:
    raw = token.encode("utf-8") if isinstance(token, str) else token
    return ((role & 0xF) << 60) | (fnv1a64(raw) & _HASH60_MASK)


def discover_hpr2_path(explicit_path: str | Path | None = None) -> Path | None:
    """Resolve the opt-in HPR2 file path from explicit arg or ``NEURAL_DECOMPILE_HPR2_PATH``."""
    if explicit_path is not None:
        return Path(explicit_path)
    for env_key in ("NEURAL_DECOMPILE_HPR2_PATH", "HPR2_MATHLIB_PREMISE_PATH"):
        val = os.environ.get(env_key, "").strip()
        if val:
            return Path(val)
    return DEFAULT_HPR2_PATH


@dataclass(frozen=True)
class Hpr2IndexMeta:
    path: str
    file_size: int
    format_version: int
    flags: int
    num_decls: int
    num_modules: int
    num_classes: int
    num_posting_keys: int
    section_count: int
    corpus_tag: str


@dataclass(frozen=True)
class Hpr2PremiseHit:
    decl_id: int
    qualname: str
    module_name: str
    signature: str
    kind: str
    score: float
    in_deg_proof: int
    matched_keys: tuple[str, ...]


class Hpr2PremiseResolver:
    """Cold, read-only, file-backed ``mmap`` Mathlib4 premise resolver.

    Never materializes the 441k declarations in RAM and never allocates GPU VRAM.
    When the backing file is absent or fails structural header/CRC validation,
    :meth:`is_available` returns ``False`` and query methods gracefully return
    empty lists.
    """

    def __init__(
        self,
        index_path: str | Path | None = None,
        *,
        max_blocks_per_key: int = 24,
        candidate_pool: int = 96,
        cache_size: int = 256,
    ) -> None:
        self._path: Path | None = discover_hpr2_path(index_path)
        self._max_blocks_per_key = max(1, int(max_blocks_per_key))
        self._candidate_pool = max(8, int(candidate_pool))
        self._cache_size = max(16, int(cache_size))

        self._file: Any = None
        self._mm: mmap.mmap | None = None
        self._meta: Hpr2IndexMeta | None = None
        self._error: str | None = None

        # Parsed section offsets (scalar ints only; zero bulk allocations)
        self._sec_decl_meta_off: int = 0
        self._sec_postings_off: int = 0
        self._block_stream_off: int = 0
        self._sec_strings_off: int = 0
        self._str_has_sigs: bool = False
        self._str_qual_offs_abs: int = 0
        self._str_mod_offs_abs: int = 0
        self._str_sig_offs_abs: int = 0
        self._str_utf8_abs: int = 0
        self._str_utf8_len: int = 0
        self._str_q_last: int = 0
        self._str_m_last: int = 0

        self._query_cache = lru_cache(maxsize=self._cache_size)(self._resolve_query_uncached)
        self._try_open()

    @property
    def path(self) -> Path | None:
        return self._path

    @property
    def error(self) -> str | None:
        return self._error

    @property
    def meta(self) -> Hpr2IndexMeta | None:
        return self._meta

    def is_available(self) -> bool:
        return self._mm is not None and self._meta is not None

    def close(self) -> None:
        if self._mm is not None:
            try:
                self._mm.close()
            except Exception:
                pass
            self._mm = None
        if self._file is not None:
            try:
                self._file.close()
            except Exception:
                pass
            self._file = None

    def __enter__(self) -> Hpr2PremiseResolver:
        return self

    def __exit__(self, *_exc: object) -> None:
        self.close()

    def __del__(self) -> None:
        self.close()

    def _try_open(self) -> None:
        if self._path is None:
            self._error = (
                "HPR2 index path not configured (set NEURAL_DECOMPILE_HPR2_PATH to enable)"
            )
            return
        if not self._path.is_file():
            self._error = f"HPR2 index not found: {self._path}"
            return
        try:
            f = open(self._path, "rb")
            file_size = os.fstat(f.fileno()).st_size
            min_len = 128 + 512 + 64
            if file_size < min_len:
                f.close()
                self._error = f"HPR2 file truncated ({file_size} < {min_len})"
                return
            mm = mmap.mmap(f.fileno(), 0, access=mmap.ACCESS_READ)
            try:
                self._parse_and_validate(mm, file_size)
            except Exception as exc:
                mm.close()
                f.close()
                self._error = f"HPR2 validation failed: {exc}"
                return
            self._file = f
            self._mm = mm
            self._error = None
        except OSError as exc:
            self._error = f"HPR2 open error: {exc}"

    def _parse_and_validate(self, mm: mmap.mmap, file_size: int) -> None:
        hdr = _HDR_STRUCT.unpack_from(mm, 0)
        (
            magic,
            version,
            flags,
            num_decls,
            num_modules,
            num_classes,
            _class_words,
            _num_rel_preds,
            num_posting_keys,
            _num_type_edges,
            _num_proof_edges,
            _num_sig_rev_edges,
            _corpus_tag_hash,
            _build_epoch,
            total_file_bytes,
            section_count,
            _import_row_u64s,
            header_crc32,
            corpus_tag_raw,
        ) = hdr

        if magic != HPR2_MAGIC:
            raise ValueError(f"invalid magic {magic!r}")
        if version != HPR2_FORMAT_VERSION:
            raise ValueError(f"unsupported version {version}")
        if total_file_bytes != file_size:
            raise ValueError(
                f"total_file_bytes mismatch ({total_file_bytes} != {file_size})"
            )
        actual_hcrc = zlib.crc32(mm[0:0x44]) & 0xFFFFFFFF
        if actual_hcrc != header_crc32:
            raise ValueError(
                f"header CRC32 mismatch ({actual_hcrc:#x} != {header_crc32:#x})"
            )

        footer_off = file_size - 64
        footer = _FOOTER_STRUCT.unpack_from(mm, footer_off)
        footer_magic = footer[-1]
        sec_dir_crc32 = footer[1]
        if footer_magic != HPR2_FOOTER_MAGIC:
            raise ValueError(f"invalid footer magic {footer_magic!r}")
        actual_scrc = zlib.crc32(mm[0x80:0x280]) & 0xFFFFFFFF
        if actual_scrc != sec_dir_crc32:
            raise ValueError(
                f"section dir CRC32 mismatch ({actual_scrc:#x} != {sec_dir_crc32:#x})"
            )

        sections: dict[int, tuple[int, int, int]] = {}
        for i in range(16):
            sid, _sflags, soff, slen, scount = _SEC_STRUCT.unpack_from(mm, 0x80 + i * 32)
            if sid == 0:
                continue
            if (soff & 63) != 0:
                raise ValueError(f"section {sid:#x} unaligned offset {soff}")
            if soff < 0x280 or soff + slen > footer_off:
                raise ValueError(f"section {sid:#x} out of bounds")
            sections[sid] = (soff, slen, scount)

        for req in (SEC_DECL_META, SEC_BM_WAND_POSTINGS, SEC_DECL_STRINGS):
            if req not in sections:
                raise ValueError(f"missing required section {req:#x}")

        self._sec_decl_meta_off = sections[SEC_DECL_META][0]
        self._sec_postings_off = sections[SEC_BM_WAND_POSTINGS][0]
        self._block_stream_off = self._sec_postings_off + align_up(
            num_posting_keys * _POSTING_KEY_STRUCT.size, 64
        )
        self._sec_strings_off = sections[SEC_DECL_STRINGS][0]

        sh = _DECL_STR_HDR_STRUCT.unpack_from(mm, self._sec_strings_off)
        s_nd, s_nm, s_flags, _r0, q_off, m_off, s_off, u_off, u_len, _r1 = sh
        if s_nd != num_decls or s_nm != num_modules:
            raise ValueError("DECL_STRINGS counts mismatch header")
        self._str_has_sigs = bool(s_flags & 1)
        self._str_qual_offs_abs = self._sec_strings_off + q_off
        self._str_mod_offs_abs = self._sec_strings_off + m_off
        self._str_sig_offs_abs = self._sec_strings_off + s_off
        self._str_utf8_abs = self._sec_strings_off + u_off
        self._str_utf8_len = u_len

        # Sentinel end offsets used to guard against index-0 offset == 0 quirk
        self._str_q_last = _U32_STRUCT.unpack_from(
            mm, self._str_qual_offs_abs + num_decls * 4
        )[0]
        self._str_m_last = _U32_STRUCT.unpack_from(
            mm, self._str_mod_offs_abs + num_modules * 4
        )[0]

        corpus_tag = corpus_tag_raw.split(b"\x00", 1)[0].decode("utf-8", errors="replace")
        self._meta = Hpr2IndexMeta(
            path=str(self._path),
            file_size=file_size,
            format_version=version,
            flags=flags,
            num_decls=num_decls,
            num_modules=num_modules,
            num_classes=num_classes,
            num_posting_keys=num_posting_keys,
            section_count=section_count,
            corpus_tag=corpus_tag,
        )

    def verify_sha256(self) -> bool:
        """Streaming SHA-256 check against the 64-byte HPR2 footer (optional)."""
        if self._mm is None or self._meta is None:
            return False
        footer_off = self._meta.file_size - 64
        expected = self._mm[footer_off : footer_off + 32]
        h = hashlib.sha256()
        chunk = 1 << 20
        pos = 0
        while pos < footer_off:
            end = min(pos + chunk, footer_off)
            h.update(self._mm[pos:end])
            pos = end
        return h.digest() == expected

    # ------------------------------------------------------------------
    # Low-level zero-copy accessors (cold mmap slices)
    # ------------------------------------------------------------------

    def _read_u32(self, abs_off: int) -> int:
        assert self._mm is not None
        return _U32_STRUCT.unpack_from(self._mm, abs_off)[0]

    def _read_utf8_slice(self, start: int, end: int) -> str:
        assert self._mm is not None
        if end <= start or end > self._str_utf8_len:
            return ""
        base = self._str_utf8_abs
        return self._mm[base + start : base + end].decode("utf-8", errors="replace")

    def get_qualname(self, decl_id: int) -> str:
        if self._mm is None or self._meta is None or not (0 <= decl_id < self._meta.num_decls):
            return ""
        off = self._str_qual_offs_abs + decl_id * 4
        s0 = self._read_u32(off)
        s1 = self._read_u32(off + 4)
        return self._read_utf8_slice(s0, s1)

    def get_module_name(self, mod_id: int) -> str:
        if self._mm is None or self._meta is None or not (0 <= mod_id < self._meta.num_modules):
            return ""
        off = self._str_mod_offs_abs + mod_id * 4
        s0 = self._read_u32(off)
        s1 = self._read_u32(off + 4)
        if mod_id == 0:
            s0 = max(s0, self._str_q_last)
        return self._read_utf8_slice(s0, s1)

    def get_signature(self, decl_id: int) -> str:
        if (
            self._mm is None
            or self._meta is None
            or not self._str_has_sigs
            or not (0 <= decl_id < self._meta.num_decls)
        ):
            return ""
        off = self._str_sig_offs_abs + decl_id * 4
        s0 = self._read_u32(off)
        s1 = self._read_u32(off + 4)
        if decl_id == 0:
            s0 = max(s0, self._str_m_last)
        return self._read_utf8_slice(s0, s1)

    def get_decl_meta(self, decl_id: int) -> tuple[int, int, int, int]:
        """Return ``(module_id, line_no, kind, in_deg_proof)`` for ``decl_id``."""
        assert self._mm is not None
        off = self._sec_decl_meta_off + decl_id * _DECL_META_STRUCT.size
        mod_id, line_no, kind, _flags, _rh, _rs, in_deg_proof, _it, _op, _sm = (
            _DECL_META_STRUCT.unpack_from(self._mm, off)
        )
        return mod_id, line_no, kind, in_deg_proof

    def _decl_id_from_qual_byte_pos(self, rel_pos: int) -> int | None:
        """Map a byte offset inside the qualname UTF-8 slice back to ``decl_id`` (O(log N))."""
        if self._mm is None or self._meta is None or rel_pos < 0 or rel_pos >= self._str_q_last:
            return None
        lo = 0
        hi = self._meta.num_decls - 1
        base = self._str_qual_offs_abs
        while lo <= hi:
            mid = (lo + hi) >> 1
            s0 = self._read_u32(base + mid * 4)
            s1 = self._read_u32(base + (mid + 1) * 4)
            if rel_pos < s0:
                hi = mid - 1
            elif rel_pos >= s1:
                lo = mid + 1
            else:
                return mid
        return None

    def _scan_qualnames_mmap(
        self, needle: str, *, max_hits: int = 24
    ) -> list[int]:
        """Zero-copy C-level ``mmap.find`` over the qualname UTF-8 blob."""
        if (
            self._mm is None
            or self._meta is None
            or len(needle) < 4
            or self._str_q_last <= 0
        ):
            return []
        needle_b = needle.encode("utf-8")
        start_abs = self._str_utf8_abs
        end_abs = self._str_utf8_abs + self._str_q_last
        pos = start_abs
        seen: set[int] = set()
        out: list[int] = []
        while len(out) < max_hits:
            idx = self._mm.find(needle_b, pos, end_abs)
            if idx < 0:
                break
            did = self._decl_id_from_qual_byte_pos(idx - start_abs)
            if did is not None and did not in seen:
                seen.add(did)
                out.append(did)
            pos = idx + len(needle_b)
        return out

    def lookup_posting_key(self, key_id: int) -> tuple[int, int, int, float] | None:
        """Binary search ``KEY_DICT`` in ``BM_WAND_POSTINGS`` (O(log K)).

        Returns ``(blocks_offset, doc_freq, num_blocks, max_score)`` or ``None``.
        """
        if self._mm is None or self._meta is None:
            return None
        lo = 0
        hi = self._meta.num_posting_keys - 1
        base = self._sec_postings_off
        stride = _POSTING_KEY_STRUCT.size
        while lo <= hi:
            mid = (lo + hi) >> 1
            k, boff, df, nb, ms_u16 = _POSTING_KEY_STRUCT.unpack_from(
                self._mm, base + mid * stride
            )
            if k == key_id:
                ms = struct.unpack("<e", struct.pack("<H", ms_u16))[0]
                return boff, df, nb, float(ms)
            if k < key_id:
                lo = mid + 1
            else:
                hi = mid - 1
        return None

    def _iter_posting_entries(
        self, blocks_offset: int, num_blocks: int
    ) -> list[tuple[int, float]]:
        """Read up to ``max_blocks_per_key`` WAND blocks from the cold mmap."""
        assert self._mm is not None
        out: list[tuple[int, float]] = []
        abs_off = self._block_stream_off + blocks_offset
        limit = min(num_blocks, self._max_blocks_per_key)
        for _ in range(limit):
            bh = _WAND_BLOCK_HDR_STRUCT.unpack_from(self._mm, abs_off)
            count = bh[6]
            decl_rel = bh[7]
            score_rel = bh[8]
            stride = bh[9]
            if count > 0:
                dids = struct.unpack_from(f"<{count}I", self._mm, abs_off + decl_rel)
                scores = struct.unpack_from(f"<{count}e", self._mm, abs_off + score_rel)
                for did, sc in zip(dids, scores, strict=True):
                    out.append((did, float(sc)))
            if stride == 0:
                break
            abs_off += stride
        return out

    # ------------------------------------------------------------------
    # Query key generation & deterministic reranking
    # ------------------------------------------------------------------

    @staticmethod
    def _extract_query_terms(
        query: str,
        *,
        expr_hint: str | None = None,
    ) -> tuple[list[tuple[int, str, float]], list[str]]:
        """Produce ``(role, token, weight)`` posting probes and lexical match tokens."""
        probes: list[tuple[int, str, float]] = []
        seen_probes: set[tuple[int, str]] = set()
        lexical: list[str] = []

        def add_probe(role: int, tok: str, weight: float) -> None:
            if not tok or (role, tok) in seen_probes:
                return
            seen_probes.add((role, tok))
            probes.append((role, tok, weight))

        raw_q = query.strip()
        if raw_q:
            # 1. Exact candidate string (both hyphen->underscore and verbatim)
            norm_under = raw_q.replace("-", "_")
            for exact in (raw_q, norm_under):
                add_probe(ROLE_SYMBOLS, exact, 2.5)
                add_probe(ROLE_REWRITE_LHS, exact, 2.0)
                add_probe(ROLE_CONCL_PATH, exact, 1.8)
                add_probe(ROLE_HYP_ELIM, exact, 1.5)
                if "." in exact:
                    short = exact.rsplit(".", 1)[-1]
                    add_probe(ROLE_SYMBOLS, short, 2.0)
                    add_probe(ROLE_REWRITE_LHS, short, 1.6)
                    lexical.append(short.lower())
                lexical.append(exact.lower())

            # 2. Split rule names (e.g. "mul-le-mul-of-nonneg-left" / "Matrix.trace_mul_comm")
            parts = [p for p in re.split(r"[\s:;,()\[\]{}]+", raw_q) if p]
            for part in parts:
                p_under = part.replace("-", "_")
                add_probe(ROLE_SYMBOLS, p_under, 1.8)
                add_probe(ROLE_REWRITE_LHS, p_under, 1.5)
                if "." in p_under:
                    short = p_under.rsplit(".", 1)[-1]
                    add_probe(ROLE_SYMBOLS, short, 1.6)
                sub_toks = [t for t in re.split(r"[._-]+", part) if len(t) >= 2]
                for st in sub_toks:
                    st_lo = st.lower()
                    if st_lo not in _STOP_TOKENS:
                        lexical.append(st_lo)
                        add_probe(ROLE_SYMBOLS, st, 0.9)
                        if st_lo != st:
                            add_probe(ROLE_SYMBOLS, st_lo, 0.85)
                # Adjacent bigram joins (e.g. "sq_nonneg", "add_le", "mul_comm")
                for i in range(len(sub_toks) - 1):
                    bg = f"{sub_toks[i]}_{sub_toks[i + 1]}"
                    add_probe(ROLE_SYMBOLS, bg, 1.4)
                    add_probe(ROLE_REWRITE_LHS, bg, 1.1)
                for i in range(len(sub_toks) - 2):
                    tg = f"{sub_toks[i]}_{sub_toks[i + 1]}_{sub_toks[i + 2]}"
                    add_probe(ROLE_SYMBOLS, tg, 1.7)

        if expr_hint:
            for op in re.findall(r"[A-Za-z_][A-Za-z0-9_.]*|[+\-*/]", expr_hint):
                mapped = _SEXPR_OP_TO_MATHLIB_TOKENS.get(op)
                if mapped:
                    for m_tok in mapped:
                        add_probe(ROLE_SYMBOLS, m_tok, 0.7)
                        add_probe(ROLE_REWRITE_LHS, m_tok, 0.65)
                        lexical.append(m_tok.lower())

        # Deduplicate lexical terms deterministically
        dedup_lex = list(dict.fromkeys(lexical))
        return probes, dedup_lex

    def _resolve_query_uncached(
        self,
        query: str,
        top_k: int,
        theorems_only: bool,
        expr_hint: str,
    ) -> tuple[Hpr2PremiseHit, ...]:
        if not self.is_available() or self._meta is None:
            return ()

        probes, lexical_terms = self._extract_query_terms(
            query, expr_hint=expr_hint or None
        )
        if not probes:
            return ()

        # Lookup posting metadata for each probe and sort rarest-first (lowest doc_freq)
        matched_lists: list[tuple[int, int, int, str, float]] = []
        for role, tok, weight in probes:
            key_id = encode_posting_key(role, tok)
            found = self.lookup_posting_key(key_id)
            if found is not None:
                boff, df, nb, _ms = found
                if df > 0 and nb > 0:
                    matched_lists.append((df, boff, nb, f"r{role}:{tok}", weight))

        matched_lists.sort(key=lambda item: (item[0], item[3]))
        n_docs = max(1, self._meta.num_decls)

        # Accumulate BM25/IDF-weighted posting scores across matched keys
        scores_by_decl: dict[int, float] = {}
        keys_by_decl: dict[int, list[str]] = {}

        # Cap to top 18 rarest posting keys to guarantee bounded cold-query latency
        for df, boff, nb, label, weight in matched_lists[:18]:
            idf = math.log(1.0 + (n_docs + 0.5) / (df + 0.5))
            entries = self._iter_posting_entries(boff, nb)
            for did, raw_sc in entries:
                contrib = weight * idf * max(0.05, raw_sc)
                scores_by_decl[did] = scores_by_decl.get(did, 0.0) + contrib
                klist = keys_by_decl.setdefault(did, [])
                if label not in klist:
                    klist.append(label)

        # Complementary zero-copy qualname scan over DECL_STRINGS for exact/suffix
        # theorem names not directly emitted as posting symbols (e.g. `two_mul_le_add_sq`,
        # `abs_add_le`, `Matrix.det_fromBlocks`).
        raw_parts = [p.replace("-", "_") for p in re.split(r"[\s,;:()\[\]{}]+", query.strip()) if p]
        scan_needles: list[str] = []
        for rp in raw_parts:
            if len(rp) >= 5 and rp not in scan_needles:
                scan_needles.append(rp)
            if "." in rp:
                short = rp.rsplit(".", 1)[-1]
                if len(short) >= 5 and short not in scan_needles:
                    scan_needles.append(short)
        for needle in scan_needles[:3]:
            for did in self._scan_qualnames_mmap(needle, max_hits=24):
                scores_by_decl[did] = scores_by_decl.get(did, 0.0) + 32.0
                klist = keys_by_decl.setdefault(did, [])
                lbl = f"qual:{needle}"
                if lbl not in klist:
                    klist.append(lbl)

        if not scores_by_decl:
            return ()

        # Pre-select top candidate pool deterministically before hydrating strings
        ranked_dids = sorted(
            scores_by_decl.items(),
            key=lambda kv: (-kv[1], kv[0]),
        )[: self._candidate_pool]

        norm_query_under = query.strip().replace("-", "_").lower()
        norm_short = (
            norm_query_under.rsplit(".", 1)[-1]
            if "." in norm_query_under
            else norm_query_under
        )
        part_set_lo = {p.lower() for p in raw_parts}
        part_short_set_lo = {p.rsplit(".", 1)[-1].lower() for p in raw_parts}

        hits: list[Hpr2PremiseHit] = []
        for did, base_score in ranked_dids:
            mod_id, _line_no, kind_code, in_deg_proof = self.get_decl_meta(did)
            if theorems_only and kind_code not in (0, 1):
                continue

            qualname = self.get_qualname(did)
            if not qualname:
                continue
            mod_name = self.get_module_name(mod_id)
            sig = self.get_signature(did)
            kind_str = _KIND_NAMES.get(kind_code, f"kind_{kind_code}")

            qn_lo = qualname.lower()
            qn_short = qn_lo.rsplit(".", 1)[-1]
            sig_lo = sig.lower()

            bonus = 0.0
            if (norm_query_under and qn_lo == norm_query_under) or qn_lo in part_set_lo:
                bonus += 450.0
            elif (norm_short and qn_short == norm_short) or qn_short in part_short_set_lo:
                bonus += 320.0
            elif any(len(p) >= 5 and p in qn_lo for p in part_set_lo):
                bonus += 140.0

            # Token overlap on qualname & signature
            qn_parts = set(re.split(r"[._]+", qn_lo))
            sig_overlap = 0
            qn_overlap = 0
            for lt in lexical_terms:
                if lt in qn_parts or (len(lt) >= 4 and lt in qn_lo):
                    qn_overlap += 1
                if lt in sig_lo:
                    sig_overlap += 1

            bonus += 2.2 * qn_overlap + 0.65 * sig_overlap
            if kind_code in (0, 1):
                bonus += 1.5
            # Prefer core algebra/order/matrix lemmas over exotic niche namespaces
            core_prefixes = (
                "real.",
                "matrix.",
                "add_",
                "mul_",
                "sq_",
                "abs_",
                "le_",
                "sub_",
            )
            if qn_lo.startswith(core_prefixes):
                bonus += 0.8
            bonus += 0.35 * math.log1p(max(0, in_deg_proof))

            final_score = round(base_score + bonus, 6)
            hits.append(
                Hpr2PremiseHit(
                    decl_id=did,
                    qualname=qualname,
                    module_name=mod_name,
                    signature=sig,
                    kind=kind_str,
                    score=final_score,
                    in_deg_proof=in_deg_proof,
                    matched_keys=tuple(sorted(keys_by_decl.get(did, ()))),
                )
            )

        # Deterministic ranking: score desc, qualname asc, decl_id asc
        hits.sort(key=lambda h: (-h.score, h.qualname, h.decl_id))
        return tuple(hits[: max(1, top_k)])

    def resolve_query(
        self,
        query: str,
        *,
        top_k: int = 5,
        theorems_only: bool = True,
        expr_hint: str | None = None,
    ) -> list[Hpr2PremiseHit]:
        """Resolve a free-form symbol/lemma query against ``mathlib_premise_v2.bin``."""
        if not self.is_available() or not query.strip():
            return []
        return list(
            self._query_cache(
                query.strip(),
                max(1, int(top_k)),
                bool(theorems_only),
                (expr_hint or "").strip(),
            )
        )

    def resolve_rule(
        self,
        rule_name: str,
        *,
        expr_hint: str | None = None,
        top_k: int = 5,
        theorems_only: bool = True,
    ) -> list[Hpr2PremiseHit]:
        """Resolve an e-graph / preorder rewrite rule name to Mathlib4 declarations.

        Handles contextual prefixes like ``add-mono-left:young-2ab`` by querying
        both the contextual rule head and normalized Mathlib4 naming variants.
        """
        if not self.is_available() or not rule_name.strip():
            return []

        raw = rule_name.strip()
        # Strip contextual lift suffixes like "add-mono-left:young-2ab" -> query base
        head = raw.split(":", 1)[0]
        # Expand terse rule abbreviations into Mathlib4 lexical cues
        cue_map = {
            "young-2ab": "two_mul_le_add_sq",
            "young-neg-2ab": "neg_two_mul_le_add_sq two_mul_le_add_sq",
            "weighted-young": "two_mul_le_add_sq sq_nonneg",
            "sq-nonneg": "sq_nonneg",
            "abs-nonneg": "abs_nonneg",
            "abs-triangle": "abs_add_le",
            "abs-sub-triangle": "abs_sub_le",
            "le-abs-self": "le_abs_self",
            "neg-le-abs": "neg_le_abs",
            "add-mono-left": "add_le_add_left add_le_add_right",
            "add-mono-right": "add_le_add_right add_le_add_left",
            "sub-mono-left": "sub_le_sub_right",
            "sub-antimono-right": "sub_le_sub_left",
            "neg-antimono": "neg_le_neg",
            "mul-nonneg-left": "mul_le_mul_of_nonneg_left",
            "mul-nonneg-right": "mul_le_mul_of_nonneg_right",
            "div-pos-left": "div_le_div_of_nonneg_right",
            "le-add-nonneg-right": "le_add_of_nonneg_right",
            "sub-nonneg-le-self": "sub_le_self",
            "cauchy-schwarz-2d": "sum_mul_sq_le_sq_mul_sq",
            "cauchy-schwarz-3d": "sum_mul_sq_le_sq_mul_sq",
            "schur-2x2-psd": "Matrix.PosSemidef schur",
            "tr-mul-comm": "Matrix.trace_mul_comm",
            "det-mul": "Matrix.det_mul",
            "det-transpose": "Matrix.det_transpose",
            "det-fromBlocks": "Matrix.det_fromBlocks",
        }
        expanded = cue_map.get(head, head.replace("-", "_"))
        return self.resolve_query(
            expanded,
            top_k=top_k,
            theorems_only=theorems_only,
            expr_hint=expr_hint,
        )

    def cache_info(self) -> Any:
        return self._query_cache.cache_info()

    def clear_cache(self) -> None:
        self._query_cache.cache_clear()


_DEFAULT_RESOLVER: Hpr2PremiseResolver | None = None


def get_default_hpr2_resolver() -> Hpr2PremiseResolver:
    """Process-wide lazily initialized cold read-only HPR2 resolver."""
    global _DEFAULT_RESOLVER
    if _DEFAULT_RESOLVER is None:
        _DEFAULT_RESOLVER = Hpr2PremiseResolver()
    return _DEFAULT_RESOLVER
