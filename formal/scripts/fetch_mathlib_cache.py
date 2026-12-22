"""Hydrate targeted Mathlib4 v4.36.0 `.olean` cache files on Windows behind an HTTPS proxy.

Windows built-in `curl.exe` uses Schannel (which ignores `SSL_CERT_FILE` / `CURL_CA_BUNDLE`),
causing `lake exe cache get` to fail with `SEC_E_UNTRUSTED_ROOT`. This script uses the
documented `MATHLIB_CACHE_GET_URL` environment variable to point `lake exe cache get` at an
ephemeral local loopback HTTP relay (`http://127.0.0.1:<port>`) backed by Python's OpenSSL
`urllib` + `SSL_CERT_FILE`, fetching ONLY the missing `.ltar` artifacts for the requested
Mathlib4 modules into `~/.cache/mathlib` and unpacking them cleanly via `cache.exe`.
"""

from __future__ import annotations

import argparse
import http.server
import os
import socketserver
import ssl
import subprocess
import sys
import threading
import urllib.error
import urllib.request
from pathlib import Path

UPSTREAM_CACHE_BASE = "https://cache.mathlib.org/mathlib4-master"
DEFAULT_TOOLCHAIN_BIN = Path.home() / ".elan" / "toolchains" / "leanprover--lean4---v4.36.0" / "bin"
DEFAULT_FORMAL_DIR = Path(__file__).resolve().parents[1]

DEFAULT_TIER_B_MODULES: tuple[str, ...] = (
    "Mathlib.Tactic.Ring",
    "Mathlib.Tactic.Positivity",
    "Mathlib.Tactic.Linarith",
    "Mathlib.Tactic.FieldSimp",
    "Mathlib.Basic.Real.Basic",
    "Mathlib.LinearAlgebra.Matrix.PosDef",
    "Mathlib.LinearAlgebra.Matrix.Charpoly.Basic",
    "Mathlib.Combinatorics.SimpleGraph.AdjMatrix",
    "Mathlib.Analysis.Convex.Strong",
    "Mathlib.Analysis.InnerProductSpace.Basic",
)


class _ThreadingHTTPServer(socketserver.ThreadingMixIn, http.server.HTTPServer):
    daemon_threads = True
    allow_reuse_address = True


def _make_relay_handler(upstream_base: str, ssl_ctx: ssl.SSLContext, stats: dict[str, int]):
    lock = threading.Lock()

    class RelayHandler(http.server.BaseHTTPRequestHandler):
        protocol_version = "HTTP/1.1"

        def log_message(self, format: str, *args: object) -> None:
            return  # Keep stdout clean

        def _forward(self, head_only: bool) -> None:
            rel = self.path.lstrip("/")
            url = f"{upstream_base.rstrip('/')}/{rel}"
            req = urllib.request.Request(
                url,
                method="HEAD" if head_only else "GET",
                headers={"User-Agent": "neural-decompile-cache-relay/1.0"},
            )
            try:
                with urllib.request.urlopen(req, context=ssl_ctx, timeout=45) as resp:
                    body = b"" if head_only else resp.read()
                    self.send_response(resp.status)
                    self.send_header("Content-Length", str(len(body)))
                    self.send_header("Content-Type", "application/octet-stream")
                    self.end_headers()
                    if not head_only and body:
                        self.wfile.write(body)
                    with lock:
                        stats["ok"] += 1
            except urllib.error.HTTPError as exc:
                self.send_response(exc.code)
                self.send_header("Content-Length", "0")
                self.end_headers()
                with lock:
                    stats["http_err"] += 1
            except Exception:
                self.send_response(502)
                self.send_header("Content-Length", "0")
                self.end_headers()
                with lock:
                    stats["net_err"] += 1

        def do_GET(self) -> None:  # noqa: N802
            self._forward(head_only=False)

        def do_HEAD(self) -> None:  # noqa: N802
            self._forward(head_only=True)

    return RelayHandler


def hydrate_mathlib_modules(
    modules: list[str] | tuple[str, ...] = DEFAULT_TIER_B_MODULES,
    formal_dir: Path = DEFAULT_FORMAL_DIR,
    toolchain_bin: Path = DEFAULT_TOOLCHAIN_BIN,
    upstream_base: str = UPSTREAM_CACHE_BASE,
    parallel_max: int = 16,
) -> dict[str, int]:
    """Fetch missing `.ltar` files for `modules` via OpenSSL relay and unpack `.olean`s."""
    ssl_ctx = ssl.create_default_context()
    stats = {"ok": 0, "http_err": 0, "net_err": 0}
    handler = _make_relay_handler(upstream_base, ssl_ctx, stats)
    server = _ThreadingHTTPServer(("127.0.0.1", 0), handler)
    port = server.server_address[1]
    thread = threading.Thread(target=server.serve_forever, daemon=True)
    thread.start()

    lake_exe = toolchain_bin / "lake.exe"
    if not lake_exe.exists():
        lake_exe = Path("lake")

    env = os.environ.copy()
    if toolchain_bin.exists():
        env["PATH"] = f"{toolchain_bin}{os.pathsep}{env.get('PATH', '')}"
    env["MATHLIB_CACHE_GET_URL"] = f"http://127.0.0.1:{port}"
    env["MATHLIB_CACHE_PARALLEL_MAX"] = str(parallel_max)
    no_proxy = env.get("NO_PROXY", "")
    env["NO_PROXY"] = f"127.0.0.1,localhost,{no_proxy}".strip(",")
    env["no_proxy"] = env["NO_PROXY"]

    try:
        cmd = [str(lake_exe), "exe", "cache", "get", *modules]
        proc = subprocess.run(
            cmd,
            cwd=str(formal_dir),
            env=env,
            capture_output=True,
            text=True,
            encoding="utf-8",
            errors="replace",
            check=False,
        )
        print(proc.stdout)
        if proc.stderr:
            print(proc.stderr, file=sys.stderr)
        stats["rc"] = proc.returncode
        return stats
    finally:
        server.shutdown()
        server.server_close()


def main() -> int:
    parser = argparse.ArgumentParser(description="Hydrate Mathlib4 v4.36.0 cache via OpenSSL relay")
    parser.add_argument("modules", nargs="*", default=list(DEFAULT_TIER_B_MODULES))
    parser.add_argument("--formal-dir", type=Path, default=DEFAULT_FORMAL_DIR)
    parser.add_argument("--parallel-max", type=int, default=16)
    args = parser.parse_args()
    stats = hydrate_mathlib_modules(
        modules=args.modules,
        formal_dir=args.formal_dir,
        parallel_max=args.parallel_max,
    )
    print(f"relay_stats={stats}")
    return int(stats.get("rc", 1))


if __name__ == "__main__":
    raise SystemExit(main())
