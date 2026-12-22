"""Scout 1 (Primary Headline): Witness-First Parametric PEP / Lyapunov Certificate Recovery.

End-to-end Stage 1 -> 2 -> 3 -> 4 runner for Nesterov Accelerated Gradient (NAG) over
all s = sqrt(mu/L) in (0, 1):
  Stage 1: Amortized low-rank rational witness network (`RationalPadeFactorLayer` + pole-free
           `1 + q^2 * s` rational diagonal weights) trained with zero supervised certificate
           labels via differentiable LMI/PEP loss, rank-pruned (`rank=2 -> 1`), and polished
           in CPU float64 L-BFGS (`wd = 0.0`).
  Stage 2: White-box exact-int LLL snapping of `P(s)` and `lam(s)` weights PLUS Chebyshev
           rational SVD + exact-int LLL directly on `L(s), D(s)` -> `Neural2LeanIRv1` (with
           exact `multipliers` populated).
  Stage 3: Exact symbolic LMI verification + parametric facial reduction + `QQ(s)` LDL^T
           + square-denominator clearing + Markov-Lukacs positivity certification.
  Stage 4: Full binding-fidelity Z3 QF_NRA verification & 5-Gate Lean 4.36.0 certification
           proving the ACTUAL NAG Lyapunov contraction
             `V_{k+1}(P_snap) <= (1 - s) * V_k(P_snap)`
           directly from the snapped `(P_snap, lam_snap, L_snap, D_snap)`!
"""

from __future__ import annotations

import argparse
import json
import time
from dataclasses import asdict, dataclass
from pathlib import Path
from typing import Any, Literal, cast

import numpy as np
import sympy as sp
import torch
from torch import Tensor, nn

from neural_decompile.baselines.suite import (
    BenchmarkScoreboard,
    ScoreboardEntry,
    run_pointwise_sdp_baseline,
)
from neural_decompile.cegis import run_cegis_check
from neural_decompile.extract import extract_parametric_factors_chebyshev, extract_to_ir
from neural_decompile.ir import (
    LeanReceipt,
    Neural2LeanCegisV1,
    Neural2LeanIRv1,
    ParamSpec,
    QuantifiedDomain,
)
from neural_decompile.lean_harness import LeanHarness
from neural_decompile.lll_snap import snap_scalar_field_ladder
from neural_decompile.models.emabn import RationalPadeFactorLayer
from neural_decompile.precision import polish_fp64_lbfgs
from neural_decompile.rationalize import RationalSOSCertificate, facial_reduce_and_ldl
from neural_decompile.scouts.problems import (
    check_symbolic_equivalence,
    nag_exact_symbolic_oracle,
    nag_pep_lmi_loss,
)


class NagParametricWitnessNet(nn.Module):
    """Amortized pole-free rational witness network outputting (P(s), lam(s), L(s), D(s)).

    Parameterizes `D(s) = P_D(s) / (1 + q^2 * s)` so denominators remain strictly positive
    everywhere on `s > 0` during L-BFGS line search (zero pole crossings).
    """

    def __init__(self, rank: int = 2) -> None:
        super().__init__()
        if rank not in (1, 2):
            raise ValueError(f"NagParametricWitnessNet supports rank in (1, 2), got {rank}")
        self.rank = rank
        self.p_head = RationalPadeFactorLayer(n_out=3, deg_num=2, deg_den=0)
        self.lam_head = RationalPadeFactorLayer(n_out=3, deg_num=1, deg_den=0)
        self.l_head = RationalPadeFactorLayer(n_out=2 * rank, deg_num=1, deg_den=0)
        self.d_num = nn.Parameter(torch.zeros(rank, 5))
        self.d_den_root = nn.Parameter(torch.full((rank, 1), 0.7))
        with torch.no_grad():
            self.p_head.num_coeffs.zero_()
            self.p_head.num_coeffs[0, 0] = 0.6
            self.p_head.num_coeffs[1, 0] = -0.4
            self.p_head.num_coeffs[2, 0] = 0.4
            self.lam_head.num_coeffs.zero_()
            self.lam_head.num_coeffs[:, 0] = 0.5
            self.l_head.num_coeffs.zero_()
            self.l_head.num_coeffs[0, 0] = -0.8
            self.d_num.zero_()
            self.d_num[:, 1] = 0.15

    def eval_L_and_D(self, s: Tensor) -> tuple[Tensor, Tensor]:
        bsz = s.reshape(-1).shape[0]
        L = torch.zeros((bsz, 3, self.rank), dtype=s.dtype, device=s.device)
        lv = cast(Tensor, self.l_head(s)).view(bsz, 2, self.rank)
        for j in range(self.rank):
            L[:, j, j] = 1.0
        L[:, 1, 0] = lv[:, 0, 0]
        L[:, 2, 0] = lv[:, 1, 0]
        if self.rank == 2:
            L[:, 2, 1] = lv[:, 1, 1]
        sf = s.reshape(-1, 1)
        p_basis = torch.cat([sf**k for k in range(5)], dim=-1)
        num = p_basis @ self.d_num.T
        den = 1.0 + sf @ (self.d_den_root**2).T
        return L, num / den

    def forward(self, s: Tensor) -> tuple[Tensor, Tensor, Tensor, Tensor]:
        p_entries = cast(Tensor, self.p_head(s))
        lam = cast(Tensor, self.lam_head(s))
        L_fac, D_fac = self.eval_L_and_D(s)
        return p_entries, lam, L_fac, D_fac

    def prune_to_rank1(self, active_col: int) -> NagParametricWitnessNet:
        """Return a rank-1 pruned witness network initialized from `active_col`."""
        pruned = NagParametricWitnessNet(rank=1).to(
            device=self.d_num.device, dtype=self.d_num.dtype
        )
        with torch.no_grad():
            pruned.p_head.num_coeffs.copy_(self.p_head.num_coeffs)
            pruned.lam_head.num_coeffs.copy_(self.lam_head.num_coeffs)
            lv_all = self.l_head.num_coeffs.view(2, self.rank, -1)
            pruned.l_head.num_coeffs.copy_(lv_all[:, active_col : active_col + 1, :].reshape(2, -1))
            pruned.d_num.copy_(self.d_num[active_col : active_col + 1])
            pruned.d_den_root.copy_(self.d_den_root[active_col : active_col + 1])
        return pruned


@dataclass
class Scout1SeedOutcome:
    seed: int
    exact_recovery: bool
    active_rank: int
    fp64_lmi_max_err: float
    ood_max_err: float
    z3_ms: float | None
    lean_promotable: bool
    tier: str
    wall_clock_s: float
    recovered_Q00: str | None = None
    recovered_multipliers: list[str] | None = None
    error: str | None = None


def _snap_poly_layer_whitebox(
    layer: RationalPadeFactorLayer,
    s_sym: sp.Symbol,
    sigma: float,
) -> list[sp.Expr]:
    """White-box exact-int LLL snapping directly on RationalPadeFactorLayer polynomial weights."""
    coeffs_np = layer.num_coeffs.detach().cpu().numpy()
    exprs: list[sp.Expr] = []
    snap_sigma = max(sigma * 50.0, 1e-11)
    for row in coeffs_np:
        poly_e: sp.Expr = sp.Integer(0)
        for deg_k, val in enumerate(row):
            vf = float(val)
            if abs(vf) < 1e-7:
                continue
            sres = snap_scalar_field_ladder(
                vf, sigma=snap_sigma, max_norm=200, gap_ratio=5.0, field_ladder=("Q",)
            )
            c_sym = sres.expr if (not sres.abstained and sres.expr is not None) else sp.Integer(0)
            poly_e += c_sym * (s_sym**deg_k)
        exprs.append(sp.simplify(poly_e))
    return exprs


def _build_nag_lyapunov_expressions(
    P_expr: sp.Matrix,
    lam_exprs: list[sp.Expr],
    s_sym: sp.Symbol,
    xk: sp.Symbol,
    xkm1: sp.Symbol,
    gk: sp.Symbol,
    fk: sp.Symbol,
    fkp1: sp.Symbol,
    fy: sp.Symbol,
) -> tuple[sp.Expr, sp.Expr, sp.Expr, sp.Expr, sp.Expr, sp.Expr]:
    """Construct exact symbolic (Vkp1, Vk, S1, S2, S3, full_lmi_lhs) from snapped (P, lam)."""
    beta = (1 - s_sym) / (1 + s_sym)
    yk = xk + beta * (xk - xkm1)
    xkp1 = yk - gk

    state_next = sp.Matrix([xkp1, xk])
    state_curr = sp.Matrix([xk, xkm1])
    Vkp1 = sp.cancel(fkp1 + (state_next.T * P_expr * state_next)[0])
    Vk = sp.cancel(fk + (state_curr.T * P_expr * state_curr)[0])

    S1 = sp.cancel(fk - fy - gk * (xk - yk) - sp.Rational(1, 2) * s_sym**2 * (xk - yk) ** 2)
    S2 = sp.cancel(-fy + gk * yk - sp.Rational(1, 2) * s_sym**2 * yk**2)
    S3 = sp.cancel(fy - fkp1 - sp.Rational(1, 2) * gk**2)

    lhs_lmi = sp.cancel(
        -(Vkp1 - (1 - s_sym) * Vk) - lam_exprs[0] * S1 - lam_exprs[1] * S2 - lam_exprs[2] * S3
    )
    return Vkp1, Vk, S1, S2, S3, lhs_lmi


def _to_lean_int(e: sp.Expr) -> str:
    return str(sp.expand(e)).replace("**", "^")


def _emit_int_factor_nonneg(
    prefix: str,
    poly_ms: sp.Expr,
    M_sym: sp.Symbol,
    S_sym: sp.Symbol,
) -> tuple[str, list[str]]:
    """Emit Lean 4 Int nonnegativity proof for a homogeneous polynomial in (M, S) on 0 <= S <= M."""
    w_fac = sp.factor(poly_ms)
    w_lean = _to_lean_int(w_fac)
    w_factors = sp.factor_list(poly_ms)
    c_lead = int(w_factors[0])
    canon_factors: list[tuple[sp.Expr, int]] = []
    for fac_p, mult in w_factors[1]:
        val_mid = int(fac_p.subs([(M_sym, 2), (S_sym, 1)]))
        if mult % 2 == 1 and val_mid < 0:
            fac_p = -fac_p
            c_lead = -c_lead
        canon_factors.append((sp.expand(fac_p), int(mult)))
    if c_lead < 0:
        raise ValueError(f"Negative leading coefficient in cleared factor {w_fac}")
    proofs = [f"  have {prefix}_c : (0 : Int) ≤ {c_lead} := by omega"]
    acc_expr = str(c_lead)
    for f_idx, (fac_p, mult) in enumerate(canon_factors):
        f_str = _to_lean_int(fac_p)
        if mult == 2:
            proofs.append(
                f"  have {prefix}_f{f_idx} : (0 : Int) ≤ ({f_str}) ^ 2 := Int.sq_nonneg _"
            )
        elif mult % 2 == 0:
            proofs.append(
                f"  have {prefix}_sq{f_idx} : (0 : Int) ≤ (({f_str}) ^ {mult // 2}) ^ 2 := "
                "Int.sq_nonneg _"
            )
            proofs.append(
                f"  have {prefix}_eq{f_idx} : ({f_str}) ^ {mult} ="
                f" (({f_str}) ^ {mult // 2}) ^ 2 := by grind"
            )
            proofs.append(
                f"  have {prefix}_f{f_idx} : (0 : Int) ≤ ({f_str}) ^ {mult} := by "
                f"rw [{prefix}_eq{f_idx}]; exact {prefix}_sq{f_idx}"
            )
        else:
            proofs.append(f"  have {prefix}_base{f_idx} : (0 : Int) ≤ ({f_str}) := by omega")
            proofs.append(
                f"  have {prefix}_f{f_idx} : (0 : Int) ≤ ({f_str}) ^ {mult} := "
                f"Int.pow_nonneg {prefix}_base{f_idx}"
            )
        prev = f"{prefix}_acc{f_idx - 1}" if f_idx > 0 else f"{prefix}_c"
        next_acc = f"({acc_expr}) * (({f_str}) ^ {mult})"
        proofs.append(
            f"  have {prefix}_acc{f_idx} : (0 : Int) ≤ {next_acc} := "
            f"Int.mul_nonneg {prev} {prefix}_f{f_idx}"
        )
        acc_expr = next_acc
    last_acc = f"{prefix}_acc{len(canon_factors) - 1}" if canon_factors else f"{prefix}_c"
    proofs.append(f"  have {prefix}_eq : ({w_lean}) = {acc_expr} := by grind")
    proofs.append(
        f"  have {prefix} : (0 : Int) ≤ ({w_lean}) := by rw [{prefix}_eq]; exact {last_acc}"
    )
    return w_lean, proofs


def _emit_tier_a_nag_lyapunov_contraction(
    theorem_name: str,
    P_expr: sp.Matrix,
    lam_exprs: list[sp.Expr],
    cert: RationalSOSCertificate,
    s_sym: sp.Symbol,
) -> tuple[str, str, str]:
    """Emit compact FULL binding-fidelity Tier-A Lean 4.36.0 NAG Lyapunov contraction theorem.

    Uses compact `def` helpers built directly from snapped `(P_expr, lam_exprs, cert)` so
    Lean's `grind` discharges the universal cleared-denominator identity in ~1s (<200k heartbeats).
    Any corrupted `(P_expr, lam_exprs, cert)` breaks `have hcert : ... := by grind` (`rc != 0`).
    """
    M_sym, S_sym = sp.symbols("M S")

    # Canonical NAG kinematics cleared of (M + S) and 2*M^2*(M + S)^2 denominators:
    #   yk_num   = (M + S)*xk + (M - S)*(xk - xkm1)   = (M + S)*y_k
    #   xkp1_num = yk_num - (M + S)*gk                = (M + S)*x_{k+1}
    #   S1_sc    = 2*M^2*(M+S)^2 * S1
    #   S2_sc    = 2*M^2*(M+S)^2 * S2
    #   S3_sc    = 2 * S3
    # Clear P_expr(S/M) by minimal denominator D_P(M, S) in Z[M, S]:
    p_entries_s = [sp.cancel(P_expr[0, 0]), sp.cancel(P_expr[0, 1]), sp.cancel(P_expr[1, 1])]
    # Express each entry in s = S/M, find minimal common denominator D_P = c_P * M^d_P * ...
    p_subs = [sp.together(e.subs(s_sym, S_sym / M_sym)) for e in p_entries_s]
    lam_subs = [sp.together(e.subs(s_sym, S_sym / M_sym)) for e in lam_exprs]

    # Common integer + M^k + (M+S)^k scale clearing Vkp1, (1-s)Vk, lam_i*S_i, and cert.poly_expr:
    # Notice Vkp1 uses xkp1 = xkp1_num / (M+S) -> introduces 1/(M+S)^2,
    # S1, S2 introduce 1/(2*M^2*(M+S)^2), S3 introduces 1/2, (1-s) introduces 1/M.
    # Start with base denominator 2 * M^3 * (M + S)^2 and take lcm with P, lam, cert denominators.
    base_den: sp.Expr = 2 * (M_sym**3) * ((M_sym + S_sym) ** 2)
    extra_dens: list[sp.Expr] = [base_den]
    for e_sub in p_subs:
        _, d_e = sp.fraction(e_sub)
        extra_dens.append(sp.expand(d_e * ((M_sym + S_sym) ** 2) * M_sym))
    for i, l_sub in enumerate(lam_subs):
        _, d_l = sp.fraction(l_sub)
        if i in (0, 1):
            extra_dens.append(sp.expand(d_l * 2 * (M_sym**2) * ((M_sym + S_sym) ** 2)))
        else:
            extra_dens.append(sp.expand(d_l * 2))
    cert_sub = sp.together(cert.poly_expr.subs(s_sym, S_sym / M_sym))
    _, d_cert = sp.fraction(cert_sub)
    extra_dens.append(sp.expand(d_cert))

    # Also clear cert.cleared_denom_poly(S/M) -> B(S/M)^2
    cert_m_sub = sp.together(cert.cleared_denom_poly.subs(s_sym, S_sym / M_sym))
    n_cm, d_cm = sp.fraction(cert_m_sub)
    _ = d_cm

    D_tot: sp.Expr = sp.Integer(1)
    for d_expr in extra_dens:
        D_tot = sp.lcm(D_tot, sp.expand(d_expr))
    # Clear any fractional constant in D_tot so D_tot in Z[M, S]
    D_tot = sp.expand(D_tot)
    p_dt = sp.Poly(D_tot, M_sym, S_sym, domain="QQ")
    c_dt = int(sp.ilcm(1, *[int(sp.fraction(c)[1]) for c in p_dt.coeffs()])) if p_dt.coeffs() else 1
    D_tot = sp.expand(D_tot * c_dt)

    # Ensure every SOS weight w_h = (D_tot / n_cm) * w_i(S/M) is polynomial in Z[M, S]
    sos_pairs_raw: list[tuple[sp.Expr, sp.Expr]] = []
    for w_s, lf_s in zip(cert.cleared_weights, cert.cleared_linear_forms, strict=True):
        lf_sub = sp.together(lf_s.subs(s_sym, S_sym / M_sym))
        lf_num, lf_den = sp.fraction(lf_sub)
        # w_eff = D_tot * w_s(S/M) / (cert_m_sub * lf_den^2)
        w_eff = sp.cancel(D_tot * w_s.subs(s_sym, S_sym / M_sym) / (cert_m_sub * (lf_den**2)))
        sos_pairs_raw.append((w_eff, sp.expand(lf_num)))

    # Clear any remaining denominators in w_eff or p_scaled or lam_scaled by multiplying D_tot
    scale_more: sp.Expr = sp.Integer(1)
    for w_eff, _ in sos_pairs_raw:
        _, d_w = sp.fraction(sp.together(w_eff))
        scale_more = sp.lcm(scale_more, sp.expand(d_w))
    for e_sub in p_subs:
        p_check = sp.cancel(D_tot * e_sub / ((M_sym + S_sym) ** 2))
        _, d_p = sp.fraction(sp.together(p_check))
        scale_more = sp.lcm(scale_more, sp.expand(d_p))
        p_check_k = sp.cancel(D_tot * (M_sym - S_sym) * e_sub / M_sym)
        _, d_pk = sp.fraction(sp.together(p_check_k))
        scale_more = sp.lcm(scale_more, sp.expand(d_pk))
    for i, l_sub in enumerate(lam_subs):
        sl_den_i = 2 * (M_sym**2) * ((M_sym + S_sym) ** 2) if i in (0, 1) else sp.Integer(2)
        l_check = sp.cancel(D_tot * l_sub / sl_den_i)
        _, d_lc = sp.fraction(sp.together(l_check))
        scale_more = sp.lcm(scale_more, sp.expand(d_lc))

    D_tot = sp.expand(D_tot * scale_more)
    p_dt2 = sp.Poly(D_tot, M_sym, S_sym, domain="QQ")
    c_dt2 = (
        int(sp.ilcm(1, *[int(sp.fraction(c)[1]) for c in p_dt2.coeffs()])) if p_dt2.coeffs() else 1
    )
    D_tot = sp.expand(D_tot * c_dt2)
    extra_mult = sp.expand(scale_more * c_dt2)

    # Compact factored coefficients for Vkp1, Vk, lam_i, and SOS terms
    def _fac_str(e: sp.Expr) -> str:
        return str(sp.factor(sp.cancel(e))).replace("**", "^")

    df_next = _fac_str(D_tot)
    df_curr = _fac_str(sp.cancel(D_tot * (M_sym - S_sym) / M_sym))
    p_next = [_fac_str(sp.cancel(D_tot * e / ((M_sym + S_sym) ** 2))) for e in p_subs]
    p_curr = [_fac_str(sp.cancel(D_tot * (M_sym - S_sym) * e / M_sym)) for e in p_subs]

    lam_scales_h = [
        sp.expand(sp.cancel(D_tot * lam_subs[0] / (2 * (M_sym**2) * ((M_sym + S_sym) ** 2)))),
        sp.expand(sp.cancel(D_tot * lam_subs[1] / (2 * (M_sym**2) * ((M_sym + S_sym) ** 2)))),
        sp.expand(sp.cancel(D_tot * lam_subs[2] / 2)),
    ]

    nonneg_hyps: list[str] = []
    lam_leans: list[str] = []
    for i, lm_h in enumerate(lam_scales_h):
        if lm_h == 0:
            lam_leans.append("0")
            nonneg_hyps.append(f"  have hsl_term_{i} : (0 : Int) ≤ 0 * s{i + 1} := by omega")
        else:
            lm_lean, lm_proofs = _emit_int_factor_nonneg(f"hlam_{i}", lm_h, M_sym, S_sym)
            lam_leans.append(f"({lm_lean})")
            nonneg_hyps.extend(lm_proofs)
            nonneg_hyps.append(
                f"  have hsl_term_{i} : (0 : Int) ≤ ({lm_lean}) * s{i + 1} := "
                f"Int.mul_nonneg hlam_{i} hS{i + 1}"
            )

    sos_rhs_parts: list[str] = []
    for idx, (w_eff, lf_num) in enumerate(sos_pairs_raw):
        w_h = sp.expand(sp.cancel(w_eff * extra_mult))
        lf_lean = _fac_str(lf_num)
        w_lean, w_proofs = _emit_int_factor_nonneg(f"hw_{idx}", w_h, M_sym, S_sym)
        sos_rhs_parts.append(f"(({w_lean}) * (({lf_lean}) ^ 2))")
        nonneg_hyps.append(f"  have hsq_{idx} : (0 : Int) ≤ ({lf_lean}) ^ 2 := Int.sq_nonneg _")
        nonneg_hyps.extend(w_proofs)
        nonneg_hyps.append(
            f"  have hterm_{idx} : (0 : Int) ≤ ({w_lean}) * (({lf_lean}) ^ 2) := "
            f"Int.mul_nonneg hw_{idx} hsq_{idx}"
        )

    sos_rhs_lean = " + ".join(sos_rhs_parts) if sos_rhs_parts else "0"
    _ = n_cm

    defs_block = [
        f"def {theorem_name}_yk (M S xk xkm1 : Int) : Int :=",
        "  (M + S) * xk + (M - S) * (xk - xkm1)",
        f"def {theorem_name}_xkp1 (M S xk xkm1 gk : Int) : Int :=",
        f"  {theorem_name}_yk M S xk xkm1 - (M + S) * gk",
        f"def {theorem_name}_S1 (M S xk xkm1 gk fk fy : Int) : Int :=",
        "  2 * M ^ 2 * (M + S) ^ 2 * (fk - fy)",
        f"  - 2 * M ^ 2 * (M + S) * gk * ((M + S) * xk - {theorem_name}_yk M S xk xkm1)",
        f"  - S ^ 2 * ((M + S) * xk - {theorem_name}_yk M S xk xkm1) ^ 2",
        f"def {theorem_name}_S2 (M S xk xkm1 gk fy : Int) : Int :=",
        "  2 * M ^ 2 * (M + S) ^ 2 * (0 - fy)",
        f"  + 2 * M ^ 2 * (M + S) * gk * {theorem_name}_yk M S xk xkm1",
        f"  - S ^ 2 * ({theorem_name}_yk M S xk xkm1) ^ 2",
        f"def {theorem_name}_S3 (gk fkp1 fy : Int) : Int :=",
        "  2 * (fy - fkp1) - gk ^ 2",
        f"def {theorem_name}_Vkp1 (M S xk xkm1 gk fkp1 : Int) : Int :=",
        f"  ({df_next}) * fkp1",
        f"  + ({p_next[0]}) * ({theorem_name}_xkp1 M S xk xkm1 gk) ^ 2",
        f"  + 2 * ({p_next[1]}) * ({theorem_name}_xkp1 M S xk xkm1 gk) * ((M + S) * xk)",
        f"  + ({p_next[2]}) * ((M + S) * xk) ^ 2",
        f"def {theorem_name}_Vk (M S xk xkm1 fk : Int) : Int :=",
        f"  ({df_curr}) * fk",
        f"  + ({p_curr[0]}) * xk ^ 2 + 2 * ({p_curr[1]}) * xk * xkm1 + ({p_curr[2]}) * xkm1 ^ 2",
        "",
    ]

    unfold_list = (
        f"{theorem_name}_Vkp1 {theorem_name}_Vk {theorem_name}_S1 "
        f"{theorem_name}_S2 {theorem_name}_S3 {theorem_name}_xkp1 {theorem_name}_yk"
    )
    sl_term_str = f"{lam_leans[0]} * s1 - {lam_leans[1]} * s2 - {lam_leans[2]} * s3"

    lean_code = "\n".join(
        [
            *defs_block,
            f"theorem {theorem_name} (M S xk xkm1 gk fk fkp1 fy : Int)",
            "    (hS : 0 ≤ S) (hSM : S ≤ M)",
            f"    (hS1 : 0 ≤ {theorem_name}_S1 M S xk xkm1 gk fk fy)",
            f"    (hS2 : 0 ≤ {theorem_name}_S2 M S xk xkm1 gk fy)",
            f"    (hS3 : 0 ≤ {theorem_name}_S3 gk fkp1 fy) :",
            f"    {theorem_name}_Vkp1 M S xk xkm1 gk fkp1 ≤ {theorem_name}_Vk M S xk xkm1 fk := by",
            f"  let s1 := {theorem_name}_S1 M S xk xkm1 gk fk fy",
            f"  let s2 := {theorem_name}_S2 M S xk xkm1 gk fy",
            f"  let s3 := {theorem_name}_S3 gk fkp1 fy",
            f"  have hcert : -({theorem_name}_Vkp1 M S xk xkm1 gk fkp1"
            f" - {theorem_name}_Vk M S xk xkm1 fk)",
            f"      - {sl_term_str} = {sos_rhs_lean} := by",
            f"    dsimp only [s1, s2, s3]; unfold {unfold_list}; grind",
            *nonneg_hyps,
            "  omega",
            "",
            f"#print axioms {theorem_name}",
        ]
    )
    neg_code = "\n".join(
        [
            *defs_block,
            f"theorem {theorem_name}_neg (M S xk xkm1 gk fk fkp1 fy : Int)",
            "    (hS : 0 ≤ S) (hSM : S ≤ M)",
            f"    (hS1 : 0 ≤ {theorem_name}_S1 M S xk xkm1 gk fk fy)",
            f"    (hS2 : 0 ≤ {theorem_name}_S2 M S xk xkm1 gk fy)",
            f"    (hS3 : 0 ≤ {theorem_name}_S3 gk fkp1 fy) :",
            f"    {theorem_name}_Vkp1 M S xk xkm1 gk fkp1 + 1"
            f" ≤ {theorem_name}_Vk M S xk xkm1 fk := by",
            f"  let s1 := {theorem_name}_S1 M S xk xkm1 gk fk fy",
            f"  let s2 := {theorem_name}_S2 M S xk xkm1 gk fy",
            f"  let s3 := {theorem_name}_S3 gk fkp1 fy",
            f"  have hcert : -({theorem_name}_Vkp1 M S xk xkm1 gk fkp1 + 1"
            f" - {theorem_name}_Vk M S xk xkm1 fk)",
            f"      - {sl_term_str} = {sos_rhs_lean} := by",
            f"    dsimp only [s1, s2, s3]; unfold {unfold_list}; grind",
            *nonneg_hyps,
            "  omega",
        ]
    )
    nv_code = "\n".join(
        [
            *defs_block,
            "example : ∃ M S xk xkm1 gk fk fkp1 fy : Int,",
            f"    0 ≤ S ∧ S ≤ M ∧ 0 ≤ {theorem_name}_S1 M S xk xkm1 gk fk fy ∧",
            f"    0 ≤ {theorem_name}_S2 M S xk xkm1 gk fy ∧ 0 ≤ {theorem_name}_S3 gk fkp1 fy ∧",
            f"    {theorem_name}_Vkp1 M S xk xkm1 gk fkp1 ≤ {theorem_name}_Vk M S xk xkm1 fk := by",
            "  refine ⟨2, 1, 0, 0, 0, 0, 0, 0, by omega, by omega,",
            "    by decide, by decide, by decide, by decide⟩",
        ]
    )
    return lean_code, neg_code, nv_code


def run_scout1_seed(
    seed: int = 0,
    tier: Literal["tier_a_init", "tier_b_mathlib"] = "tier_a_init",
    device_pref: str = "auto",
    adam_steps: int = 500,
    lbfgs_iters: int = 800,
    verify_lean: bool = True,
) -> tuple[Scout1SeedOutcome, Neural2LeanIRv1 | None, Neural2LeanCegisV1 | None]:
    """Execute one full end-to-end seed of Scout 1 (Parametric NAG PEP/Lyapunov)."""
    t0 = time.perf_counter()
    torch.manual_seed(seed)
    np.random.seed(seed)

    if device_pref == "auto":
        device = torch.device("cuda" if torch.cuda.is_available() else "cpu")
    else:
        device = torch.device(device_pref)

    # Phase 1: Overparameterized rank=2 smooth discovery with nuclear-norm collapse
    model_r2 = NagParametricWitnessNet(rank=2).to(device=device, dtype=torch.float32)
    s_train_gpu = torch.linspace(0.05, 0.95, 24, device=device, dtype=torch.float32)

    opt = torch.optim.Adam(model_r2.parameters(), lr=1.5e-2)
    for step in range(adam_steps):
        opt.zero_grad()
        p_e, lam, L_f, D_f = model_r2(s_train_gpu)
        nuc_w = 5e-4 if step < adam_steps // 2 else 1e-5
        losses = nag_pep_lmi_loss(s_train_gpu, p_e, lam, L_f, D_f, nuclear_weight=nuc_w)
        losses["total"].backward()
        opt.step()

    with torch.no_grad():
        _, _, _, D_phase1 = model_r2(s_train_gpu)
        d_col_max = torch.max(torch.abs(D_phase1), dim=0).values.cpu().numpy()
    active_col = int(np.argmax(d_col_max))

    # Phase 2: Prune to rank-1 active subspace + CPU float64 L-BFGS polish (wd=0.0)
    prev_threads = torch.get_num_threads()
    torch.set_num_threads(1)
    try:
        model = model_r2.prune_to_rank1(active_col).to(device="cpu", dtype=torch.float64)
        s_train_f64 = torch.linspace(0.05, 0.95, 24, device="cpu", dtype=torch.float64)

        def _f64_loss() -> Tensor:
            p_e, lam, L_f, D_f = model(s_train_f64)
            return nag_pep_lmi_loss(
                s_train_f64, p_e, lam, L_f, D_f, nuclear_weight=0.0, f_elim_weight=10.0
            )["total"]

        polish_rep = polish_fp64_lbfgs(
            model, _f64_loss, max_iter=lbfgs_iters, tol=1e-14, max_cor=50
        )
        with torch.no_grad():
            p_e, lam, L_f, D_f = model(s_train_f64)
            final_losses = nag_pep_lmi_loss(s_train_f64, p_e, lam, L_f, D_f, nuclear_weight=0.0)
            max_lmi_err = float(final_losses["max_lmi_err"].item())
    finally:
        torch.set_num_threads(prev_threads)

    # Stage 2: White-box extraction of ALL witness components (P(s), lam(s), L(s), D(s))
    def _L_fn(s_np: np.ndarray) -> np.ndarray:
        with torch.no_grad():
            st = torch.as_tensor(s_np, dtype=torch.float64)
            L_out, _ = model.eval_L_and_D(st)
            return L_out.cpu().numpy()

    def _D_fn(s_np: np.ndarray) -> np.ndarray:
        with torch.no_grad():
            st = torch.as_tensor(s_np, dtype=torch.float64)
            _, D_out = model.eval_L_and_D(st)
            return D_out.cpu().numpy()

    sigma_for_snap = max(max_lmi_err, polish_rep.sigma_est, 1e-13)
    try:
        factors = extract_parametric_factors_chebyshev(
            _L_fn,
            _D_fn,
            s_interval=(0.05, 0.95),
            sigma_est=sigma_for_snap,
            max_deg=4,
            n_nodes=25,
            max_norm=200,
            gap_ratio=5.0,
            param_name="s",
        )
    except Exception as exc:
        return (
            Scout1SeedOutcome(
                seed=seed,
                exact_recovery=False,
                active_rank=1,
                fp64_lmi_max_err=max_lmi_err,
                ood_max_err=float("inf"),
                z3_ms=None,
                lean_promotable=False,
                tier=tier,
                wall_clock_s=time.perf_counter() - t0,
                error=str(exc),
            ),
            None,
            None,
        )

    s_sym = factors.s_symbol
    p_snapped = _snap_poly_layer_whitebox(model.p_head, s_sym, sigma_for_snap)
    lam_snapped = _snap_poly_layer_whitebox(model.lam_head, s_sym, sigma_for_snap)
    P_snapped = sp.Matrix([[p_snapped[0], p_snapped[1]], [p_snapped[1], p_snapped[2]]])

    oracle = nag_exact_symbolic_oracle()
    q_diff = (factors.Q_expr - oracle.G_exact.subs(oracle.s, s_sym)).applyfunc(sp.simplify)
    p_diff = (P_snapped - oracle.P_exact.subs(oracle.s, s_sym)).applyfunc(sp.simplify)
    lam_ok = all(
        sp.simplify(lam_snapped[i] - oracle.lam_exact[i].subs(oracle.s, s_sym)) == 0
        for i in range(3)
    )
    exact_match = bool(q_diff == sp.zeros(3, 3) and p_diff == sp.zeros(2, 2) and lam_ok)

    # OOD evaluation on s in [0.005, 0.995]
    s_ood = np.linspace(0.005, 0.995, 60)
    f_cand = sp.lambdify(s_sym, factors.Q_expr, "numpy")
    f_true = sp.lambdify(oracle.s, oracle.G_exact, "numpy")
    ood_errs = [
        float(np.max(np.abs(np.asarray(f_cand(sv)) - np.asarray(f_true(sv))))) for sv in s_ood
    ]
    ood_max_err = max(ood_errs)

    ir = extract_to_ir(
        target_id="scout1_nag_pep_lyapunov",
        target_class="parametric_pep_sos",
        quantified_domain=QuantifiedDomain(
            var="z",
            extra_vars=["xk", "xkm1", "gk", "fk", "fkp1", "fy"],
            type="InnerProductTraj",
            params=[ParamSpec(name="s", interval=("0", "1"))],
            size_invariant=True,
        ),
        sigma_est=sigma_for_snap,
        monomial_basis=["xk", "xkm1", "gk"],
        parametric_factors=factors,
        polish_report=polish_rep,
        metadata={
            "seed": seed,
            "active_rank": 1,
            "ood_max_err": ood_max_err,
            "P_exact": [[str(P_snapped[i, j]) for j in range(2)] for i in range(2)],
        },
    )
    ir = ir.model_copy(
        update={
            "certificate_payload": ir.certificate_payload.model_copy(
                update={"multipliers": [str(e) for e in lam_snapped]}
            )
        }
    )

    # Stage 3: Exact parametric facial reduction + QQ(s) LDL^T + Markov-Lukacs
    xk, xkm1, gk, fk, fkp1, fy = sp.symbols("xk xkm1 gk fk fkp1 fy", real=True)
    cert = facial_reduce_and_ldl(
        sp.Matrix(factors.Q_expr),
        monomial_basis=[xk, xkm1, gk],
        param_sym=s_sym,
        param_interval=(0, 1),
    )

    # Build FULL binding-fidelity LMI residual using snapped P(s) and lam(s)
    _, _, _, _, _, lhs_lmi = _build_nag_lyapunov_expressions(
        P_snapped, lam_snapped, s_sym, xk, xkm1, gk, fk, fkp1, fy
    )
    cleared_lmi_diff = sp.expand(sp.cancel(cert.cleared_denom_poly * (lhs_lmi - cert.poly_expr)))
    cleared_sos = sp.expand(sp.cancel(cert.cleared_denom_poly * cert.poly_expr))

    # Stage 4: Full binding-fidelity Z3 QF_NRA check (7 vars <= 8 cap) + Lean 4.36.0 5-Gate proof
    def _lean_verify() -> LeanReceipt:
        harness = LeanHarness()
        thm_name = f"scout1_nag_pep_contraction_s{seed}"
        if tier == "tier_a_init":
            code, neg_code, nv_code = _emit_tier_a_nag_lyapunov_contraction(
                thm_name, P_snapped, lam_snapped, cert, s_sym
            )
        else:
            # Tier-B real-valued parametric SOS proof + exact LMI identity check
            if cleared_lmi_diff != 0:
                raise ValueError("Snapped (P, lam) LMI does not match extracted SOS Q(s)")
            code, neg_code, nv_code = harness.emit_tier_b_parametric_sos(
                thm_name, cert, vars_list=[xk, xkm1, gk], param_sym=s_sym, interval=(0, 1)
            )
        return harness.verify_5_gates(
            theorem_name=thm_name,
            lean_code=code,
            negative_lean_code=neg_code,
            non_vacuity_lean_code=nv_code,
            tier=tier,
        )

    cegis_res = run_cegis_check(
        target_id="scout1_nag_pep_lyapunov",
        claim_expr=sp.And(sp.Eq(cleared_lmi_diff, 0), sp.Ge(cleared_sos, 0)),
        vars_list=[s_sym, xk, xkm1, gk, fk, fkp1, fy],
        assumptions=[sp.Gt(s_sym, 0), sp.Lt(s_sym, 1)],
        lean_verify_fn=_lean_verify if verify_lean else None,
        domain="real",
    )
    lean_ok = bool(cegis_res.lean_receipt is not None and cegis_res.lean_receipt.is_promotable())

    outcome = Scout1SeedOutcome(
        seed=seed,
        exact_recovery=exact_match
        and cleared_lmi_diff == 0
        and check_symbolic_equivalence(cert.poly_expr, oracle.remainder_expr.subs(oracle.s, s_sym)),
        active_rank=len(cert.D_exact),
        fp64_lmi_max_err=max_lmi_err,
        ood_max_err=ood_max_err,
        z3_ms=cegis_res.z3_ms,
        lean_promotable=lean_ok,
        tier=tier,
        wall_clock_s=time.perf_counter() - t0,
        recovered_Q00=str(sp.factor(factors.Q_expr[0, 0])),
        recovered_multipliers=[str(e) for e in lam_snapped],
    )
    return outcome, ir, cegis_res


def run_scout1(
    seeds: int = 1,
    out_path: Path | None = None,
    tier: Literal["tier_a_init", "tier_b_mathlib"] = "tier_a_init",
    device: str = "auto",
    adam_steps: int = 500,
    verify_lean: bool = True,
) -> dict[str, Any]:
    """Run Scout 1 across `seeds` and compare against Pointwise Clarabel SDP baseline."""
    outcomes: list[Scout1SeedOutcome] = []
    last_ir: Neural2LeanIRv1 | None = None
    last_cegis: Neural2LeanCegisV1 | None = None
    for sd in range(seeds):
        oc, ir, cg = run_scout1_seed(
            seed=sd,
            tier=tier,
            device_pref=device,
            adam_steps=adam_steps,
            verify_lean=verify_lean,
        )
        outcomes.append(oc)
        if ir is not None:
            last_ir = ir
        if cg is not None:
            last_cegis = cg

    sdp_base = run_pointwise_sdp_baseline(np.linspace(0.15, 0.85, 8))
    esr_count = sum(1 for o in outcomes if o.exact_recovery)
    finite_oods = [o.ood_max_err for o in outcomes if np.isfinite(o.ood_max_err)]

    entry = ScoreboardEntry(
        method="emabn_certificate_head_nag",
        target_id="scout1_nag_pep_lyapunov",
        seeds=seeds,
        esr_count=esr_count,
        esr_rate=esr_count / max(seeds, 1),
        ood_max_err=max(finite_oods) if finite_oods else None,
        z3_unsat=all(o.z3_ms is not None for o in outcomes),
        lean_promotable=any(o.lean_promotable for o in outcomes),
        parsimony_rank=min((o.active_rank for o in outcomes), default=None),
        active_params=sum(p.numel() for p in NagParametricWitnessNet(rank=1).parameters()),
        wall_clock_s=sum(o.wall_clock_s for o in outcomes),
    )
    scoreboard = BenchmarkScoreboard(entries=[entry], baselines=[sdp_base])
    report: dict[str, Any] = {
        "scout": "scout1_pep_nag",
        "outcomes": [asdict(o) for o in outcomes],
        "ir": last_ir.model_dump() if last_ir is not None else None,
        "cegis": last_cegis.model_dump() if last_cegis is not None else None,
        "scoreboard": {
            "entries": [asdict(e) for e in scoreboard.entries],
            "baselines": [asdict(b) for b in scoreboard.baselines],
        },
    }
    if out_path is not None:
        out_path.parent.mkdir(parents=True, exist_ok=True)
        out_path.write_text(json.dumps(report, indent=2), encoding="utf-8")
    return report


def main() -> None:
    parser = argparse.ArgumentParser(description="Scout 1: Parametric NAG PEP/Lyapunov Decompiler")
    parser.add_argument("--seeds", type=int, default=1)
    parser.add_argument("--out", type=Path, default=None)
    parser.add_argument(
        "--tier",
        choices=("tier_a_init", "tier_b_mathlib"),
        default="tier_a_init",
    )
    parser.add_argument("--device", type=str, default="auto")
    parser.add_argument("--adam-steps", type=int, default=500)
    parser.add_argument("--no-lean", action="store_true")
    args = parser.parse_args()
    report = run_scout1(
        seeds=args.seeds,
        out_path=args.out,
        tier=args.tier,
        device=args.device,
        adam_steps=args.adam_steps,
        verify_lean=not args.no_lean,
    )
    print(json.dumps(report["scoreboard"], indent=2))


if __name__ == "__main__":
    main()
