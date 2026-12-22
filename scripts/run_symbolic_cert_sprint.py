"""Zero-GPU Wave 2 Pure-Symbolic Certification Sprint for NeuralDecompile.

Discovers, rationalizes, Z3-certifies (positive ``unsat`` + tightened/dropped-hypothesis
negative ``sat`` witness), and emits 8 genuinely distinct, zero-sorry Mathlib4 v4.36.0
theorem modules under ``formal/NeuralDecompile/Discovered/TierB/``:

  1. ``GdStrongConvexContraction.lean`` — Nesterov 2.1.12 cocoercivity + exact
     ``((L - μ) / (L + μ))^2`` optimal-stepsize GD contraction on ``InnerProductSpace ℝ E``.
  2. ``SilverStepsizeT3Mathlib.lean`` — Exact ``ℚ(√2)`` Altschuler–Parrilo ``T = 3``
     Silver Stepsize ``h = [√2, 2, √2]`` bound ``L / (8√2 + 10)`` via Clarabel SDP +
     exact ``ℚ(√2)`` nullspace & ``LDL^T`` on ``InnerProductSpace ℝ E``.
  3. ``HeavyBallQuadraticLyapunov.lean`` — Polyak Heavy-Ball quadratic Lyapunov PSD,
     exact 1-step contraction ``r^2 = ((√L - √μ)/(√L + √μ))^2``, and strict acceleration
     over optimal GD for all ``0 < μ < L``.
  4. ``PolyakPlDescentMathlib.lean`` — Non-convex Polyak–Łojasiewicz (PL) linear
     convergence ``1 - μ/L`` at ``η = 1/L``, general stepsize bound ``η ∈ (0, 2/L)``,
     and optimality of ``η = 1/L`` over any ``InnerProductSpace ℝ E``.
  5. ``BottcherWenzel2x2Mathlib.lean`` — Clarabel SDP + ``facial_reduce_and_ldl`` exact
     rational SOS proof of ``‖[A, B]‖_F^2 ≤ 2 ‖A‖_F^2 ‖B‖_F^2`` over ``Matrix (Fin 2) (Fin 2) ℝ``.
  6. ``SchurComplementPsdMathlib.lean`` — Universal Mathlib4 ``Matrix.fromBlocks`` Schur
     determinant law, 3×3 block rational binding, 2×2 Schur PSD, and 3×3 Sylvester ``LDL^T`` PSD.
  7. ``MotzkinAndNesbittSosMathlib.lean`` — Clarabel SDP + ``facial_reduce_and_ldl`` Artin
     17th-problem 3-square Motzkin rational SOS, sharp Nesbitt inequality, and Rust preorder
     e-graph compiled Lean 4 ``calc`` theorems (weighted Young & 3D Cauchy–Schwarz).
  8. ``GraphC4SpectralMathlib.lean`` — Universal ``∀ n, SimpleGraph (Fin n)`` 4-cycle walk-trace
     identity ``8 |C_4| = tr(A^4) - 2 ∑ d_v^2 + 2 |E|`` AND sharp Cauchy–Schwarz spectral
     trace lower bound ``8 |E|^2 - 2 n |E| ≤ n tr(A^4)``.

Strictly 0 B GPU VRAM (CPU-only Clarabel / SymPy / Z3 / Rust egg / cold mmap HPR2 / Lean 4).
"""

from __future__ import annotations

import json
import os
from dataclasses import asdict, dataclass
from pathlib import Path
from typing import Any, cast

import clarabel
import numpy as np
import sympy as sp
from scipy import sparse

from neural_decompile.cegis import z3_check_claim
from neural_decompile.egraph import compile_preorder_to_lean_calc
from neural_decompile.hpr2_resolver import get_default_hpr2_resolver
from neural_decompile.lean_harness import LeanHarness
from neural_decompile.rationalize import facial_reduce_and_ldl

REPO_ROOT = Path(__file__).resolve().parents[1]
FORMAL_DIR = REPO_ROOT / "formal"
TIER_B_DIR = FORMAL_DIR / "NeuralDecompile" / "Discovered" / "TierB"
NAMESPACE = "NeuralDecompile.Discovered.TierB"


@dataclass(frozen=True)
class CertifiedModuleSpec:
    """Metadata, Lean source, negative Lean control, and Z3 receipts for one module."""

    module_name: str
    file_path: Path
    primary_theorems: tuple[str, ...]
    domain_family: str
    discovery_method: str
    z3_positive_status: str
    z3_negative_status: str
    z3_negative_witness: dict[str, str] | None
    hpr2_resolved_lemmas: tuple[str, ...]
    lean_code: str
    negative_lean_code: str


def _simp_qsqrt2(expr: sp.Expr) -> sp.Expr:
    return cast(sp.Expr, sp.expand(sp.radsimp(sp.simplify(expr))))


def _solve_sos_gram_clarabel(
    poly: sp.Expr,
    vars_list: list[sp.Symbol],
    monomials: list[sp.Expr],
) -> np.ndarray:
    """Find a PSD Gram matrix Q >= 0 with m^T Q m == poly using CPU-only Clarabel."""
    d = len(monomials)
    target_poly = sp.Poly(sp.expand(poly), *vars_list)
    target_map = {mon: float(coef) for mon, coef in target_poly.terms()}

    mon_pairs: dict[tuple[int, ...], list[tuple[int, int, float]]] = {}
    for i in range(d):
        for j in range(i, d):
            prod_poly = sp.Poly(sp.expand(monomials[i] * monomials[j]), *vars_list)
            mult = 1.0 if i == j else 2.0
            for mon, coef in prod_poly.terms():
                mon_pairs.setdefault(mon, []).append((i, j, mult * float(coef)))

    all_mons = sorted(set(mon_pairs) | set(target_map))
    # Decision vars: svec of d x d upper triangle (col-major: (i, j) with i <= j)
    svec_pos: dict[tuple[int, int], int] = {}
    svec_scale: list[float] = []
    idx = 0
    rt2 = float(np.sqrt(2.0))
    for col_j in range(d):
        for row_i in range(col_j + 1):
            svec_pos[(row_i, col_j)] = idx
            svec_scale.append(1.0 if row_i == col_j else rt2)
            idx += 1
    n_var = idx

    # Minimize trace(Q) to favor low-rank clean Gram certificates
    P = sparse.csc_matrix((n_var, n_var))
    q = np.zeros(n_var)
    for k in range(d):
        q[svec_pos[(k, k)]] = 1.0

    rows: list[int] = []
    cols: list[int] = []
    vals: list[float] = []
    b: list[float] = []

    # Equality constraints: sum_{i<=j} c_{ij, mon} Q_{ij} = target_map[mon]
    for r_idx, mon in enumerate(all_mons):
        for i, j, coef in mon_pairs.get(mon, ()):
            v_idx = svec_pos[(i, j)]
            rows.append(r_idx)
            cols.append(v_idx)
            vals.append(coef / svec_scale[v_idx])
        b.append(target_map.get(mon, 0.0))

    eq_count = len(all_mons)
    # PSD cone: -x + s = 0, s in PSDTriangleConeT(d)
    for v_idx in range(n_var):
        rows.append(eq_count + v_idx)
        cols.append(v_idx)
        vals.append(-1.0)
        b.append(0.0)

    A = sparse.csc_matrix((vals, (rows, cols)), shape=(eq_count + n_var, n_var))
    cl_mod: Any = clarabel
    cones = [cl_mod.ZeroConeT(eq_count), cl_mod.PSDTriangleConeT(d)]
    settings = cl_mod.DefaultSettings()
    settings.verbose = False
    settings.tol_gap_abs = 1e-12
    settings.tol_gap_rel = 1e-12
    settings.tol_feas = 1e-12
    sol = cl_mod.DefaultSolver(P, q, A, np.array(b, dtype=float), cones, settings).solve()
    if str(sol.status) not in ("Solved", "AlmostSolved"):
        raise RuntimeError(f"Clarabel SOS SDP failed: {sol.status}")

    Q = np.zeros((d, d), dtype=float)
    for col_j in range(d):
        for row_i in range(col_j + 1):
            v_idx = svec_pos[(row_i, col_j)]
            val = float(sol.x[v_idx]) / svec_scale[v_idx]
            Q[row_i, col_j] = val
            Q[col_j, row_i] = val
    return Q


# ---------------------------------------------------------------------------
# 1. Optimal-Stepsize GD Contraction on F_{μ, L} (InnerProductSpace ℝ E)
# ---------------------------------------------------------------------------
def build_gd_strong_convex_module() -> CertifiedModuleSpec:
    mu, L, nu, ng, pug = sp.symbols("mu L nu ng pug", real=True)
    # Scalarized Gram form of F_{mu, L} cocoercivity + GD step eta = 2 / (mu + L):
    # (mu*L/(mu+L))*nu + (1/(mu+L))*ng <= pug  =>  nu - 2*eta*pug + eta^2*ng <= ((L-mu)/(L+mu))^2*nu
    eta = 2 / (mu + L)
    coco_asm = sp.Ge((mu + L) * pug, mu * L * nu + ng)
    # Positive claim (cleared of (mu+L)^2 > 0):
    lhs_cleared = (mu + L) ** 2 * nu - 4 * (mu + L) * pug + 4 * ng
    rhs_cleared = (L - mu) ** 2 * nu
    pos = z3_check_claim(
        sp.Le(lhs_cleared, rhs_cleared),
        [mu, L, nu, ng, pug],
        assumptions=[sp.Gt(mu, 0), sp.Lt(mu, L), sp.Ge(nu, 0), sp.Ge(ng, 0), coco_asm],
    )
    assert pos.status == "unsat", f"GD Z3 positive check failed: {pos}"

    # Negative falsification: tighten contraction rate by subtracting 1/100 * (L+mu)^2 * nu
    neg = z3_check_claim(
        sp.Le(lhs_cleared, rhs_cleared - sp.Rational(1, 100) * (L + mu) ** 2 * nu),
        [mu, L, nu, ng, pug],
        assumptions=[sp.Gt(mu, 0), sp.Lt(mu, L), sp.Ge(nu, 0), sp.Ge(ng, 0), coco_asm],
    )
    assert neg.status == "sat" and neg.counterexample is not None, f"GD Z3 negative failed: {neg}"
    _ = eta

    resolver = get_default_hpr2_resolver()
    hpr2_hits = tuple(
        h.qualname
        for q in ("norm_sub_rev", "inner_neg_neg")
        for h in resolver.resolve_query(q, top_k=1)
    )

    lean_code = """module

public import NeuralDecompile.CertBase

open scoped RealInnerProductSpace

namespace NeuralDecompile.Discovered.TierB

/-!
# Optimal-Stepsize Gradient Descent Contraction on `F_{μ, L}`

Proves Nesterov Theorem 2.1.12 two-sided cocoercivity and the sharp optimal-stepsize
(`η = 2 / (μ + L)`) contraction bound
`‖(x - (2 / (μ + L)) • g x) - x_star‖ ^ 2 ≤ ((L - μ) / (L + μ)) ^ 2 * ‖x - x_star‖ ^ 2`
over ANY real `InnerProductSpace ℝ E` and `IsStrongConvexSmooth μ L f g`.
Kernel-checked with standard Lean axioms only.
-/

/-- Nesterov Theorem 2.1.12 exact two-sided cocoercivity on `F_{μ, L}` over ANY real
`InnerProductSpace ℝ E`, proved by symmetrizing `cocoercive_interp_FmuL`. -/
public theorem cocoercive_grad_lower_FmuL
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {μ L : ℝ} {f : E → ℝ} {g : E → E}
    (hf : IsStrongConvexSmooth μ L f g) (x y : E) :
    (μ * L / (μ + L)) * ‖x - y‖ ^ 2 + (1 / (μ + L)) * ‖g x - g y‖ ^ 2 ≤
      ⟪g x - g y, x - y⟫ := by
  have hμ : 0 < μ := hf.μ_pos
  have hL : 0 < L := lt_trans hμ hf.μ_lt_L
  have hLm : 0 < L - μ := sub_pos.mpr hf.μ_lt_L
  have hLm_ne : L - μ ≠ 0 := ne_of_gt hLm
  have hLp : 0 < μ + L := add_pos hμ hL
  have hLp_ne : μ + L ≠ 0 := ne_of_gt hLp
  have h1 := cocoercive_interp_FmuL hf x y
  have h2 := cocoercive_interp_FmuL hf y x
  have h_nyx : ‖y - x‖ ^ 2 = ‖x - y‖ ^ 2 := by rw [norm_sub_rev]
  have h_ngyx : ‖g y - g x‖ ^ 2 = ‖g x - g y‖ ^ 2 := by rw [norm_sub_rev]
  have h_iyx : ⟪g y - g x, y - x⟫ = ⟪g x - g y, x - y⟫ := by
    rw [← neg_sub (g x) (g y), ← neg_sub x y, inner_neg_neg]
  have h_lin : ⟪g x, y - x⟫ + ⟪g y, x - y⟫ = -⟪g x - g y, x - y⟫ := by
    rw [← neg_sub x y, inner_neg_right, inner_sub_left]; ring
  rw [h_nyx, h_ngyx, h_iyx] at h2
  have h_sum :
      0 ≤ ((μ + L) / (L - μ)) * ⟪g x - g y, x - y⟫
        - (1 / (L - μ)) * ‖g x - g y‖ ^ 2
        - (μ * L / (L - μ)) * ‖x - y‖ ^ 2 := by
    have h_lin' : ⟪g x, y - x⟫ = -⟪g x - g y, x - y⟫ - ⟪g y, x - y⟫ := by linarith [h_lin]
    have h_eq :
        (f x - f y - ⟪g y, x - y⟫
          - (1 / (2 * (L - μ))) * ‖g x - g y‖ ^ 2
          - (μ * L / (2 * (L - μ))) * ‖x - y‖ ^ 2
          + (μ / (L - μ)) * ⟪g x - g y, x - y⟫) +
        (f y - f x - ⟪g x, y - x⟫
          - (1 / (2 * (L - μ))) * ‖g x - g y‖ ^ 2
          - (μ * L / (2 * (L - μ))) * ‖x - y‖ ^ 2
          + (μ / (L - μ)) * ⟪g x - g y, x - y⟫) =
        ((μ + L) / (L - μ)) * ⟪g x - g y, x - y⟫
          - (1 / (L - μ)) * ‖g x - g y‖ ^ 2
          - (μ * L / (L - μ)) * ‖x - y‖ ^ 2 := by
      rw [h_lin']
      field_simp [hLm_ne]
      ring
    linarith [h1, h2, h_eq]
  have h_mul := mul_nonneg (le_of_lt hLm) h_sum
  have h_cleared :
      0 ≤ (μ + L) * ⟪g x - g y, x - y⟫ - ‖g x - g y‖ ^ 2 - μ * L * ‖x - y‖ ^ 2 := by
    have h_id :
        (L - μ) * (((μ + L) / (L - μ)) * ⟪g x - g y, x - y⟫
          - (1 / (L - μ)) * ‖g x - g y‖ ^ 2
          - (μ * L / (L - μ)) * ‖x - y‖ ^ 2) =
        (μ + L) * ⟪g x - g y, x - y⟫ - ‖g x - g y‖ ^ 2 - μ * L * ‖x - y‖ ^ 2 := by
      field_simp [hLm_ne]
    linarith [h_mul, h_id]
  have h_div := div_nonneg h_cleared (le_of_lt hLp)
  have h_goal :
      ((μ + L) * ⟪g x - g y, x - y⟫ - ‖g x - g y‖ ^ 2 - μ * L * ‖x - y‖ ^ 2) / (μ + L) =
        ⟪g x - g y, x - y⟫ - (μ * L / (μ + L)) * ‖x - y‖ ^ 2 -
          (1 / (μ + L)) * ‖g x - g y‖ ^ 2 := by
    field_simp [hLp_ne]
    ring
  linarith [h_div, h_goal]

/-- Exact sharp optimal-stepsize (`η = 2 / (μ + L)`) gradient descent contraction over
ANY real `InnerProductSpace ℝ E` and `IsStrongConvexSmooth μ L f g`. -/
public theorem gd_strong_convex_contraction_mathlib
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {μ L : ℝ} {f : E → ℝ} {g : E → E}
    (hf : IsStrongConvexSmooth μ L f g)
    (x x_star : E) (hg_star : g x_star = 0) :
    ‖(x - (2 / (μ + L)) • g x) - x_star‖ ^ 2 ≤
      ((L - μ) / (L + μ)) ^ 2 * ‖x - x_star‖ ^ 2 := by
  have hμ : 0 < μ := hf.μ_pos
  have hL : 0 < L := lt_trans hμ hf.μ_lt_L
  have hLp : 0 < μ + L := add_pos hμ hL
  have hLp_ne : μ + L ≠ 0 := ne_of_gt hLp
  have hLμ_ne : L + μ ≠ 0 := by linarith
  have h_coco := cocoercive_grad_lower_FmuL hf x x_star
  rw [hg_star, sub_zero] at h_coco
  set η : ℝ := 2 / (μ + L)
  have hη_pos : 0 < η := div_pos (by norm_num) hLp
  have h_rearr : (x - η • g x) - x_star = (x - x_star) - η • g x := by abel
  rw [h_rearr, norm_sub_sq_real, real_inner_smul_right,
      norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, real_inner_comm (g x) (x - x_star)]
  have h_scaled :
      (2 * η) * ((μ * L / (μ + L)) * ‖x - x_star‖ ^ 2 + (1 / (μ + L)) * ‖g x‖ ^ 2) ≤
        (2 * η) * ⟪g x, x - x_star⟫ :=
    mul_le_mul_of_nonneg_left h_coco (by positivity)
  have h_id :
      ((L - μ) / (L + μ)) ^ 2 * ‖x - x_star‖ ^ 2 -
        (‖x - x_star‖ ^ 2 - 2 * (η * ⟪g x, x - x_star⟫) + η ^ 2 * ‖g x‖ ^ 2) =
      (2 * η) * ⟪g x, x - x_star⟫ -
        (2 * η) * ((μ * L / (μ + L)) * ‖x - x_star‖ ^ 2 + (1 / (μ + L)) * ‖g x‖ ^ 2) := by
    dsimp only [η]
    field_simp [hLp_ne, hLμ_ne]
    ring
  linarith [h_scaled, h_id]

end NeuralDecompile.Discovered.TierB

#print axioms NeuralDecompile.Discovered.TierB.cocoercive_grad_lower_FmuL
#print axioms NeuralDecompile.Discovered.TierB.gd_strong_convex_contraction_mathlib
"""

    neg_lean_code = lean_code.replace(
        "((L - μ) / (L + μ)) ^ 2 * ‖x - x_star‖ ^ 2 :=",
        "(((L - μ) / (L + μ)) ^ 2 - (1 / 100 : ℝ)) * ‖x - x_star‖ ^ 2 :=",
    ).replace(
        "gd_strong_convex_contraction_mathlib",
        "gd_strong_convex_contraction_mathlib_neg",
    )

    return CertifiedModuleSpec(
        module_name="GdStrongConvexContraction",
        file_path=TIER_B_DIR / "GdStrongConvexContraction.lean",
        primary_theorems=(
            f"{NAMESPACE}.cocoercive_grad_lower_FmuL",
            f"{NAMESPACE}.gd_strong_convex_contraction_mathlib",
        ),
        domain_family="Optimization / Strong-Convex Smooth GD Contraction",
        discovery_method="Symbolic F_{mu,L} cocoercivity symmetrization + Z3 QF_NRA",
        z3_positive_status=pos.status,
        z3_negative_status=neg.status,
        z3_negative_witness=neg.counterexample,
        hpr2_resolved_lemmas=hpr2_hits,
        lean_code=lean_code,
        negative_lean_code=neg_lean_code,
    )


# ---------------------------------------------------------------------------
# 2. Altschuler–Parrilo T = 3 Silver Stepsize in Exact Q(sqrt(2))
# ---------------------------------------------------------------------------
def build_silver_t3_module(harness: LeanHarness) -> CertifiedModuleSpec:
    r = sp.sqrt(2)
    hs = [r, sp.Integer(2), r]
    C = 10 + 8 * r
    # Exact Q(sqrt(2)) sparse dual multipliers discovered from Clarabel SDP + exact
    # 1D Huber nullspace v_null = [5 + 4*sqrt(2), 1, 1, 1, 1]
    mu_exact: dict[tuple[int, int], sp.Expr] = {
        (0, 1): 1 + sp.Rational(3, 2) * r,
        (1, 2): 3 + r,
        (1, 3): 3 + r,
        (2, 3): 5 + 4 * r,
        (4, 0): 1 + sp.Rational(3, 2) * r,
        (4, 1): 5 + sp.Rational(1, 2) * r,
        (4, 2): 2 + 3 * r,
        (4, 3): 2 + 3 * r,
    }
    xc = [
        sp.Matrix([1, 0, 0, 0, 0]),
        sp.Matrix([1, -hs[0], 0, 0, 0]),
        sp.Matrix([1, -hs[0], -hs[1], 0, 0]),
        sp.Matrix([1, -hs[0], -hs[1], -hs[2], 0]),
        sp.Matrix([0, 0, 0, 0, 0]),
    ]
    gc = [sp.Matrix([1 if c == k + 1 else 0 for c in range(5)]) for k in range(4)] + [
        sp.zeros(5, 1)
    ]
    G = sp.zeros(5, 5)
    G[0, 0] = sp.Integer(1)
    for (i, j), mv in mu_exact.items():
        dx = xc[i] - xc[j]
        dg = gc[i] - gc[j]
        G += mv * (
            sp.Rational(1, 2) * (gc[j] * dx.T + dx * gc[j].T)
            + sp.Rational(1, 2) * (dg * dg.T)
        )
    G = G.applyfunc(_simp_qsqrt2)

    # Exact pivoted LDL^T over Q(sqrt(2))
    M = G.copy()
    ldl_weights: list[sp.Expr] = []
    ldl_vecs: list[list[sp.Expr]] = []
    for _ in range(5):
        diags = [float(M[i, i].evalf()) for i in range(5)]
        piv = int(np.argmax(diags))
        if diags[piv] < 1e-12:
            break
        d_val = _simp_qsqrt2(M[piv, piv])
        col = [_simp_qsqrt2(M[i, piv] / d_val) for i in range(5)]
        ldl_weights.append(d_val)
        ldl_vecs.append(col)
        cm = sp.Matrix(col)
        M = (M - d_val * (cm * cm.T)).applyfunc(_simp_qsqrt2)
    assert all(M[i, j] == 0 for i in range(5) for j in range(5))

    # Z3 sharpness verification on 1D Huber worst-case family:
    # f(x) = g*x - g^2/(2*L) for x >= g/L; x_3 = x_0 - (2 + 2*r)*g/L =>
    # f(x_3) = g*x_0 - (5/2 + 2*r)*g^2/L <= L / (10 + 8*r) * x_0^2  (tight at g = L*x_0/(5 + 4*r))
    r_z, L_z, x0_z, g_z = sp.symbols("r L x0 g", real=True)
    huber_gap = L_z * x0_z**2 - (10 + 8 * r_z) * (
        g_z * x0_z - (sp.Rational(5, 2) + 2 * r_z) * g_z**2 / L_z
    )
    huber_cleared = sp.expand(L_z * huber_gap)
    pos = z3_check_claim(
        sp.Ge(huber_cleared, 0),
        [r_z, L_z, x0_z, g_z],
        assumptions=[sp.Eq(r_z**2, 2), sp.Gt(r_z, 0), sp.Gt(L_z, 0)],
    )
    assert pos.status == "unsat", f"Silver T=3 Z3 positive failed: {pos}"

    # Tightening C = 10 + 8*sqrt(2) to 11 + 8*sqrt(2) is falsified by the 1D Huber witness!
    neg_gap = sp.expand(
        L_z
        * (
            L_z * x0_z**2
            - (11 + 8 * r_z) * (g_z * x0_z - (sp.Rational(5, 2) + 2 * r_z) * g_z**2 / L_z)
        )
    )
    neg = z3_check_claim(
        sp.Ge(neg_gap, 0),
        [r_z, L_z, x0_z, g_z],
        assumptions=[sp.Eq(r_z**2, 2), sp.Gt(r_z, 0), sp.Gt(L_z, 0)],
    )
    assert neg.status == "sat" and neg.counterexample is not None, (
        f"Silver T=3 Z3 neg failed: {neg}"
    )

    lean_code, neg_lean_code, _nv = harness.emit_tier_b_silver_t3_mathlib(
        theorem_name="silver_stepsize_t3_mathlib",
        stepsizes=hs,
        rate_denom=C,
        mu_pairs=mu_exact,
        ldl_weights=ldl_weights,
        ldl_vecs=ldl_vecs,
        namespace=NAMESPACE,
    )
    resolver = get_default_hpr2_resolver()
    hpr2_hits = tuple(
        h.qualname
        for q in ("Real.sq_sqrt", "div_mul_cancel₀")
        for h in resolver.resolve_query(q, top_k=1)
    )

    return CertifiedModuleSpec(
        module_name="SilverStepsizeT3Mathlib",
        file_path=TIER_B_DIR / "SilverStepsizeT3Mathlib.lean",
        primary_theorems=(f"{NAMESPACE}.silver_stepsize_t3_mathlib",),
        domain_family="Optimization / Altschuler-Parrilo T=3 Silver Stepsize PEP",
        discovery_method="Clarabel SDP + exact Q(sqrt(2)) Huber nullspace + exact Q(sqrt(2)) LDL^T",
        z3_positive_status=pos.status,
        z3_negative_status=neg.status,
        z3_negative_witness=neg.counterexample,
        hpr2_resolved_lemmas=hpr2_hits,
        lean_code=lean_code,
        negative_lean_code=neg_lean_code,
    )


# ---------------------------------------------------------------------------
# 3. Polyak Heavy-Ball Quadratic Lyapunov Contraction & Acceleration Over GD
# ---------------------------------------------------------------------------
def build_heavy_ball_module() -> CertifiedModuleSpec:
    sqL, sqM, lam, u, v = sp.symbols("sqL sqM lam u v", real=True)
    L_s = sqL**2
    mu_s = sqM**2
    # Clear (sqL + sqM)^2 to keep pure polynomial QF_NRA in Z3
    S = sqL + sqM
    # S^2 * t = (sqL+sqM)^2 + (sqL-sqM)^2 - 4*lam = 2*(L+mu) - 4*lam
    t_num = 2 * (L_s + mu_s) - 4 * lam
    r_num = sqL - sqM
    V_num = S**2 * u**2 - t_num * u * v + r_num**2 * v**2
    pos = z3_check_claim(
        sp.Ge(V_num, 0),
        [sqL, sqM, lam, u, v],
        assumptions=[sp.Gt(sqM, 0), sp.Lt(sqM, sqL), sp.Ge(lam, mu_s), sp.Le(lam, L_s)],
    )
    assert pos.status == "unsat", f"Heavy-Ball Z3 positive failed: {pos}"

    # Drop spectral upper bound `lam <= L`: V_num can become strictly negative!
    neg = z3_check_claim(
        sp.Ge(V_num, 0),
        [sqL, sqM, lam, u, v],
        assumptions=[sp.Gt(sqM, 0), sp.Lt(sqM, sqL), sp.Ge(lam, mu_s)],
    )
    assert neg.status == "sat" and neg.counterexample is not None, (
        f"Heavy-Ball Z3 neg failed: {neg}"
    )

    resolver = get_default_hpr2_resolver()
    hpr2_hits = tuple(
        h.qualname
        for q in ("Real.sqrt_lt_sqrt", "Real.sq_sqrt")
        for h in resolver.resolve_query(q, top_k=1)
    )

    lean_code = """module

public import NeuralDecompile.CertBase

namespace NeuralDecompile.Discovered.TierB

/-!
# Polyak Heavy-Ball Quadratic Lyapunov Contraction & Strict Acceleration

Certifies three core theorems for Polyak's optimal Heavy-Ball momentum method
(`α = 4 / (√L + √μ)^2`, `β = r^2 = ((√L - √μ) / (√L + √μ))^2`) across every
eigenmode `λ ∈ [μ, L]`:
  1. `heavy_ball_lyapunov_psd_mathlib`: positive semidefiniteness of the spectral
     Lyapunov form `V(u, v) = u^2 - t(λ) u v + r^2 v^2 ≥ 0` on `λ ∈ [μ, L]`.
  2. `heavy_ball_quadratic_lyapunov_mathlib`: exact 1-step Lyapunov contraction
     `V(t(λ) u - r^2 v, u) ≤ r^2 * V(u, v)` (with exact equality!).
  3. `heavy_ball_beats_gd_rate_mathlib`: strict acceleration `r^2 < ((L - μ) / (L + μ))^2`
     over optimal gradient descent for every `0 < μ < L`.
Kernel-checked with standard Lean axioms only.
-/

/-- Positive semidefiniteness of the Polyak Heavy-Ball spectral Lyapunov quadratic form
`V(u, v) = u^2 - (1 + r^2 - α λ) u v + r^2 v^2 ≥ 0` for all `λ ∈ [μ, L]`. -/
public theorem heavy_ball_lyapunov_psd_mathlib
    {μ L lam u v : ℝ}
    (hμ : 0 < μ) (hμL : μ < L) (hlam_lo : μ ≤ lam) (hlam_hi : lam ≤ L) :
    let sqL : ℝ := Real.sqrt L
    let sqM : ℝ := Real.sqrt μ
    let α : ℝ := 4 / (sqL + sqM) ^ 2
    let r : ℝ := (sqL - sqM) / (sqL + sqM)
    let t : ℝ := 1 + r ^ 2 - α * lam
    0 ≤ u ^ 2 - t * u * v + r ^ 2 * v ^ 2 := by
  intro sqL sqM α r t
  have hL : 0 < L := lt_trans hμ hμL
  have hsqL : 0 < sqL := Real.sqrt_pos.mpr hL
  have hsqM : 0 < sqM := Real.sqrt_pos.mpr hμ
  have hL_sq : sqL ^ 2 = L := Real.sq_sqrt (le_of_lt hL)
  have hμ_sq : sqM ^ 2 = μ := Real.sq_sqrt (le_of_lt hμ)
  have hsum_ne : sqL + sqM ≠ 0 := ne_of_gt (add_pos hsqL hsqM)
  have h_id :
      4 * (u ^ 2 - t * u * v + r ^ 2 * v ^ 2) =
        (2 * u - t * v) ^ 2 + α ^ 2 * (L - lam) * (lam - μ) * v ^ 2 := by
    dsimp only [t, α, r]
    rw [← hL_sq, ← hμ_sq]
    field_simp [hsum_ne]
    ring
  have hL_lam : 0 ≤ L - lam := sub_nonneg.mpr hlam_hi
  have hlam_μ : 0 ≤ lam - μ := sub_nonneg.mpr hlam_lo
  have h_nn : 0 ≤ (2 * u - t * v) ^ 2 + α ^ 2 * (L - lam) * (lam - μ) * v ^ 2 := by positivity
  linarith [h_id, h_nn]

/-- Exact 1-step Lyapunov contraction of Polyak Heavy-Ball at rate
`r^2 = ((√L - √μ) / (√L + √μ))^2` on every spectral eigenmode `λ ∈ [μ, L]`. -/
public theorem heavy_ball_quadratic_lyapunov_mathlib
    {μ L lam u v : ℝ}
    (_hμ : 0 < μ) (_hμL : μ < L) (_hlam_lo : μ ≤ lam) (_hlam_hi : lam ≤ L) :
    let sqL : ℝ := Real.sqrt L
    let sqM : ℝ := Real.sqrt μ
    let α : ℝ := 4 / (sqL + sqM) ^ 2
    let r : ℝ := (sqL - sqM) / (sqL + sqM)
    let t : ℝ := 1 + r ^ 2 - α * lam
    let u_next : ℝ := t * u - r ^ 2 * v
    u_next ^ 2 - t * u_next * u + r ^ 2 * u ^ 2 ≤
      r ^ 2 * (u ^ 2 - t * u * v + r ^ 2 * v ^ 2) := by
  intro sqL sqM α r t u_next
  have h_eq :
      u_next ^ 2 - t * u_next * u + r ^ 2 * u ^ 2 =
        r ^ 2 * (u ^ 2 - t * u * v + r ^ 2 * v ^ 2) := by
    dsimp only [u_next]
    ring
  exact le_of_eq h_eq

/-- Polyak Heavy-Ball strictly beats optimal gradient descent contraction rate for every
`0 < μ < L`: `((√L - √μ) / (√L + √μ))^2 < ((L - μ) / (L + μ))^2`. -/
public theorem heavy_ball_beats_gd_rate_mathlib
    {μ L : ℝ} (hμ : 0 < μ) (hμL : μ < L) :
    ((Real.sqrt L - Real.sqrt μ) / (Real.sqrt L + Real.sqrt μ)) ^ 2 <
      ((L - μ) / (L + μ)) ^ 2 := by
  have hL : 0 < L := lt_trans hμ hμL
  set sqL : ℝ := Real.sqrt L
  set sqM : ℝ := Real.sqrt μ
  have hsqL : 0 < sqL := Real.sqrt_pos.mpr hL
  have hsqM : 0 < sqM := Real.sqrt_pos.mpr hμ
  have hsq_lt : sqM < sqL := Real.sqrt_lt_sqrt (le_of_lt hμ) hμL
  have h_diff_pos : 0 < sqL - sqM := sub_pos.mpr hsq_lt
  have hL_sq : sqL ^ 2 = L := Real.sq_sqrt (le_of_lt hL)
  have hμ_sq : sqM ^ 2 = μ := Real.sq_sqrt (le_of_lt hμ)
  have hsum_ne : sqL + sqM ≠ 0 := ne_of_gt (add_pos hsqL hsqM)
  have hLμ_ne : L + μ ≠ 0 := ne_of_gt (add_pos hL hμ)
  have h_id :
      ((L - μ) / (L + μ)) ^ 2 - ((sqL - sqM) / (sqL + sqM)) ^ 2 =
        4 * sqL * sqM * (sqL - sqM) ^ 2 * (sqL ^ 2 + sqL * sqM + sqM ^ 2) /
          ((sqL + sqM) ^ 2 * (sqL ^ 2 + sqM ^ 2) ^ 2) := by
    rw [← hL_sq, ← hμ_sq] at hLμ_ne ⊢
    field_simp [hsum_ne, hLμ_ne]
    ring
  have h_gap_pos :
      0 < 4 * sqL * sqM * (sqL - sqM) ^ 2 * (sqL ^ 2 + sqL * sqM + sqM ^ 2) /
            ((sqL + sqM) ^ 2 * (sqL ^ 2 + sqM ^ 2) ^ 2) := by
    positivity
  linarith [h_id, h_gap_pos]

end NeuralDecompile.Discovered.TierB

#print axioms NeuralDecompile.Discovered.TierB.heavy_ball_lyapunov_psd_mathlib
#print axioms NeuralDecompile.Discovered.TierB.heavy_ball_quadratic_lyapunov_mathlib
#print axioms NeuralDecompile.Discovered.TierB.heavy_ball_beats_gd_rate_mathlib
"""

    # Negative Lean control: drop `hlam_hi : lam ≤ L` from PSD theorem
    neg_lean_code = lean_code.replace(
        "(hμ : 0 < μ) (hμL : μ < L) (hlam_lo : μ ≤ lam) (hlam_hi : lam ≤ L) :",
        "(hμ : 0 < μ) (hμL : μ < L) (hlam_lo : μ ≤ lam) :",
    ).replace(
        "heavy_ball_lyapunov_psd_mathlib",
        "heavy_ball_lyapunov_psd_mathlib_neg",
    )

    return CertifiedModuleSpec(
        module_name="HeavyBallQuadraticLyapunov",
        file_path=TIER_B_DIR / "HeavyBallQuadraticLyapunov.lean",
        primary_theorems=(
            f"{NAMESPACE}.heavy_ball_lyapunov_psd_mathlib",
            f"{NAMESPACE}.heavy_ball_quadratic_lyapunov_mathlib",
            f"{NAMESPACE}.heavy_ball_beats_gd_rate_mathlib",
        ),
        domain_family="Optimization / Polyak Heavy-Ball Spectral Lyapunov",
        discovery_method="Symbolic SOS spectral decomposition + Z3 QF_NRA",
        z3_positive_status=pos.status,
        z3_negative_status=neg.status,
        z3_negative_witness=neg.counterexample,
        hpr2_resolved_lemmas=hpr2_hits,
        lean_code=lean_code,
        negative_lean_code=neg_lean_code,
    )


# ---------------------------------------------------------------------------
# 4. Non-Convex Polyak–Łojasiewicz (PL) Linear Descent on InnerProductSpace ℝ E
# ---------------------------------------------------------------------------
def build_polyak_pl_module() -> CertifiedModuleSpec:
    mu, L, eta, df, ng = sp.symbols("mu L eta df ng", real=True)
    # Upper smoothness at y = x - eta * g(x) gives df_next <= df - eta*(1 - L*eta/2)*ng
    # PL gives 2*mu*df <= ng  =>  df - eta*(1 - L*eta/2)*ng <= (1 - mu*eta*(2 - L*eta))*df
    pl_asm = sp.Le(2 * mu * df, ng)
    pos = z3_check_claim(
        sp.Le(df - eta * (1 - L * eta / 2) * ng, (1 - mu * eta * (2 - L * eta)) * df),
        [mu, L, eta, df, ng],
        assumptions=[
            sp.Gt(mu, 0),
            sp.Gt(L, 0),
            sp.Le(mu, L),
            sp.Gt(eta, 0),
            sp.Lt(eta * L, 2),
            sp.Ge(ng, 0),
            pl_asm,
        ],
    )
    assert pos.status == "unsat", f"PL Z3 positive failed: {pos}"

    # Negative falsification: tighten rate at eta = 1/L from (1 - mu/L) to (1 - 2*mu/L)
    neg = z3_check_claim(
        sp.Le(L * df - sp.Rational(1, 2) * ng, (L - 2 * mu) * df),
        [mu, L, df, ng],
        assumptions=[sp.Gt(mu, 0), sp.Lt(mu, L), sp.Gt(df, 0), sp.Le(2 * mu * df, ng)],
    )
    assert neg.status == "sat" and neg.counterexample is not None, f"PL Z3 neg failed: {neg}"

    resolver = get_default_hpr2_resolver()
    hpr2_hits = tuple(
        h.qualname
        for q in ("real_inner_self_eq_norm_sq", "mul_le_mul_of_nonneg_left")
        for h in resolver.resolve_query(q, top_k=1)
    )

    lean_code = """module

public import NeuralDecompile.CertBase

open scoped RealInnerProductSpace

namespace NeuralDecompile.Discovered.TierB

/-!
# Non-Convex Polyak–Łojasiewicz (PL) Linear Descent

Proves linear convergence of gradient descent for smooth **non-convex** functions
satisfying the Polyak–Łojasiewicz (PL) gradient-dominance inequality
`μ * (f x - f x_star) ≤ (1 / 2) * ‖g x‖ ^ 2` over ANY real `InnerProductSpace ℝ E`:
  1. `polyak_pl_general_stepsize_mathlib`: contraction `1 - μ η (2 - L η)` for `η ∈ (0, 2 / L)`.
  2. `polyak_pl_gd_descent_mathlib`: optimal `1 - μ / L` descent at `η = 1 / L`.
  3. `polyak_pl_optimal_stepsize_mathlib`: proves `η = 1 / L` globally minimizes the
     contraction factor `1 - μ η (2 - L η)` over all `η : ℝ`.
Kernel-checked with standard Lean axioms only.
-/

/-- `L`-smooth function satisfying the `μ`-Polyak–Łojasiewicz (PL) inequality around `x_star`
on a real `InnerProductSpace ℝ E` (no convexity assumed!). -/
public structure IsSmoothPL {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (μ L : ℝ) (f : E → ℝ) (g : E → E) (x_star : E) : Prop where
  μ_pos : 0 < μ
  L_pos : 0 < L
  μ_le_L : μ ≤ L
  upper : ∀ x y : E, f y ≤ f x + ⟪g x, y - x⟫ + (L / 2) * ‖y - x‖ ^ 2
  pl : ∀ x : E, μ * (f x - f x_star) ≤ (1 / 2) * ‖g x‖ ^ 2

/-- Non-convex Polyak–Łojasiewicz linear descent for ANY stepsize `η ∈ (0, 2 / L)` over
ANY real `InnerProductSpace ℝ E`. -/
public theorem polyak_pl_general_stepsize_mathlib
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {μ L η : ℝ} {f : E → ℝ} {g : E → E} {x_star : E}
    (hf : IsSmoothPL μ L f g x_star) (hη_pos : 0 < η) (hη_hi : η < 2 / L) (x : E) :
    f (x - η • g x) - f x_star ≤ (1 - μ * η * (2 - L * η)) * (f x - f x_star) := by
  have hL : 0 < L := hf.L_pos
  have h_up := hf.upper x (x - η • g x)
  have h_diff : (x - η • g x) - x = (-η) • g x := by rw [neg_smul]; abel
  rw [h_diff, real_inner_smul_right, real_inner_self_eq_norm_sq,
      norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] at h_up
  have h_pl := hf.pl x
  have h_step_pos : 0 < 2 - L * η := by
    have h_mul : L * η < 2 := by
      have h1 := mul_lt_mul_of_pos_left hη_hi hL
      have hL_ne : L ≠ 0 := ne_of_gt hL
      rwa [mul_div_cancel₀ _ hL_ne] at h1
    linarith
  have h_coeff_nn : 0 ≤ η * (2 - L * η) := by positivity
  have h_pl_scaled :
      η * (2 - L * η) * (μ * (f x - f x_star)) ≤
        η * (2 - L * η) * ((1 / 2) * ‖g x‖ ^ 2) :=
    mul_le_mul_of_nonneg_left h_pl h_coeff_nn
  linarith [h_up, h_pl_scaled]

/-- Optimal-stepsize (`η = 1 / L`) non-convex Polyak–Łojasiewicz linear descent
`f (x - (1 / L) • g x) - f x_star ≤ (1 - μ / L) * (f x - f x_star)` over ANY
real `InnerProductSpace ℝ E`. -/
public theorem polyak_pl_gd_descent_mathlib
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {μ L : ℝ} {f : E → ℝ} {g : E → E} {x_star : E}
    (hf : IsSmoothPL μ L f g x_star) (x : E) :
    f (x - (1 / L) • g x) - f x_star ≤ (1 - μ / L) * (f x - f x_star) := by
  have hL : 0 < L := hf.L_pos
  have hL_ne : L ≠ 0 := ne_of_gt hL
  have h_gen := polyak_pl_general_stepsize_mathlib hf
    (div_pos one_pos hL)
    (div_lt_div_of_pos_right (by norm_num : (1 : ℝ) < 2) hL)
    x
  have h_rate : 1 - μ * (1 / L) * (2 - L * (1 / L)) = 1 - μ / L := by
    field_simp [hL_ne]
    ring
  rwa [h_rate] at h_gen

/-- `η = 1 / L` globally minimizes the PL contraction factor `1 - μ η (2 - L η)`. -/
public theorem polyak_pl_optimal_stepsize_mathlib
    {μ L η : ℝ} (hμ : 0 < μ) (hL : 0 < L) :
    1 - μ / L ≤ 1 - μ * η * (2 - L * η) := by
  have hL_ne : L ≠ 0 := ne_of_gt hL
  have h_id : (1 - μ * η * (2 - L * η)) - (1 - μ / L) = (μ / L) * (L * η - 1) ^ 2 := by
    field_simp [hL_ne]
    ring
  have h_nn : 0 ≤ (μ / L) * (L * η - 1) ^ 2 := by positivity
  linarith [h_id, h_nn]

end NeuralDecompile.Discovered.TierB

#print axioms NeuralDecompile.Discovered.TierB.polyak_pl_general_stepsize_mathlib
#print axioms NeuralDecompile.Discovered.TierB.polyak_pl_gd_descent_mathlib
#print axioms NeuralDecompile.Discovered.TierB.polyak_pl_optimal_stepsize_mathlib
"""

    neg_lean_code = lean_code.replace(
        "(1 - μ / L) * (f x - f x_star) := by",
        "(1 - 2 * μ / L) * (f x - f x_star) := by",
    ).replace(
        "polyak_pl_gd_descent_mathlib",
        "polyak_pl_gd_descent_mathlib_neg",
    )

    return CertifiedModuleSpec(
        module_name="PolyakPlDescentMathlib",
        file_path=TIER_B_DIR / "PolyakPlDescentMathlib.lean",
        primary_theorems=(
            f"{NAMESPACE}.polyak_pl_general_stepsize_mathlib",
            f"{NAMESPACE}.polyak_pl_gd_descent_mathlib",
            f"{NAMESPACE}.polyak_pl_optimal_stepsize_mathlib",
        ),
        domain_family="Non-Convex Optimization / Polyak-Lojasiewicz Descent",
        discovery_method="Symbolic smoothness + PL dominance + Z3 QF_NRA",
        z3_positive_status=pos.status,
        z3_negative_status=neg.status,
        z3_negative_witness=neg.counterexample,
        hpr2_resolved_lemmas=hpr2_hits,
        lean_code=lean_code,
        negative_lean_code=neg_lean_code,
    )


# ---------------------------------------------------------------------------
# 5. Böttcher–Wenzel 2×2 Matrix Commutator Inequality via Clarabel SDP + LDL^T
# ---------------------------------------------------------------------------
def build_bottcher_wenzel_module(harness: LeanHarness) -> CertifiedModuleSpec:
    # Traceless 2x2 matrices: A = [[u, v], [w, -u]], B = [[p, q], [r, -p]]
    u, v, w, p, q, r = sp.symbols("u v w p q r", real=True)
    A = sp.Matrix([[u, v], [w, -u]])
    B = sp.Matrix([[p, q], [r, -p]])
    C_mat = A * B - B * A
    frob_A = sum(x**2 for x in A)
    frob_B = sum(x**2 for x in B)
    frob_C = sum(x**2 for x in C_mat)
    gap_poly = sp.expand(2 * frob_A * frob_B - frob_C)

    # Basis of bilinear monomials in (u,v,w) x (p,q,r)
    mons = [a_v * b_v for a_v in (u, v, w) for b_v in (p, q, r)]
    Q_num = _solve_sos_gram_clarabel(gap_poly, [u, v, w, p, q, r], mons)
    cert = facial_reduce_and_ldl(Q_num, monomial_basis=mons, p_rhs=gap_poly)
    assert cert.verified_exact_identity, "Bottcher-Wenzel Clarabel+LDL SOS did not verify exactly"

    # Z3 positive check (6 real variables <= 8 cap) + negative tightened-constant check (1.99)
    pos = z3_check_claim(sp.Ge(gap_poly, 0), [u, v, w, p, q, r])
    assert pos.status == "unsat", f"Bottcher-Wenzel Z3 positive failed: {pos}"
    neg_poly = sp.expand(sp.Rational(199, 100) * frob_A * frob_B - frob_C)
    neg = z3_check_claim(sp.Ge(neg_poly, 0), [u, v, w, p, q, r])
    assert neg.status == "sat" and neg.counterexample is not None, f"BW Z3 neg failed: {neg}"

    symbol_map = {
        "u": "A 0 0",
        "v": "A 0 1",
        "w": "A 1 0",
        "p": "B 0 0",
        "q": "B 0 1",
        "r": "B 1 0",
    }
    lean_code, neg_lean_code, _nv = harness.emit_tier_b_bottcher_wenzel_mathlib(
        theorem_name="bottcher_wenzel_2x2_mathlib",
        bound_const=sp.Rational(2),
        cert=cert,
        symbol_map=symbol_map,
        namespace=NAMESPACE,
    )
    resolver = get_default_hpr2_resolver()
    hpr2_hits = tuple(
        h.qualname
        for q in ("Matrix.trace", "Matrix.transpose_apply")
        for h in resolver.resolve_query(q, top_k=1)
    )

    return CertifiedModuleSpec(
        module_name="BottcherWenzel2x2Mathlib",
        file_path=TIER_B_DIR / "BottcherWenzel2x2Mathlib.lean",
        primary_theorems=(
            f"{NAMESPACE}.bottcher_wenzel_2x2_mathlib_traceless",
            f"{NAMESPACE}.bottcher_wenzel_2x2_mathlib",
        ),
        domain_family="Matrix Analysis / Bottcher-Wenzel Commutator Bound",
        discovery_method="Clarabel SDP Gram + facial_reduce_and_ldl exact integer SOS + Z3",
        z3_positive_status=pos.status,
        z3_negative_status=neg.status,
        z3_negative_witness=neg.counterexample,
        hpr2_resolved_lemmas=hpr2_hits,
        lean_code=lean_code,
        negative_lean_code=neg_lean_code,
    )


# ---------------------------------------------------------------------------
# 6. Universal Block Schur Complement + 2x2 Schur PSD + 3x3 Sylvester LDL^T PSD
# ---------------------------------------------------------------------------
def build_schur_sylvester_module(harness: LeanHarness) -> CertifiedModuleSpec:
    # 3x3 (2+1) block Schur complement symbolic expression
    a00, a01, a10, a11, b0, b1, c0, c1, d0 = sp.symbols("a00 a01 a10 a11 b0 b1 c0 c1 d0")
    A_m = sp.Matrix([[a00, a01], [a10, a11]])
    B_m = sp.Matrix([[b0], [b1]])
    C_m = sp.Matrix([[c0, c1]])
    D_m = sp.Matrix([[d0]])
    schur_expr = sp.cancel((D_m - C_m * A_m.inv() * B_m)[0, 0])

    # Z3 verification of 2x2 Schur PSD (5 vars <= 8) AND 3x3 Sylvester (fixed-pivot 8 vars)
    a, b, c, x, y = sp.symbols("a b c x y", real=True)
    quad2 = a * x**2 + 2 * b * x * y + c * y**2
    pos = z3_check_claim(
        sp.Ge(quad2, 0),
        [a, b, c, x, y],
        assumptions=[sp.Gt(a, 0), sp.Le(b**2, a * c)],
    )
    assert pos.status == "unsat", f"Schur 2x2 Z3 positive failed: {pos}"

    # Drop `b^2 <= a * c` (or relax to `b^2 <= a * c + 1`): Z3 finds concrete counterexample
    neg = z3_check_claim(
        sp.Ge(quad2, 0),
        [a, b, c, x, y],
        assumptions=[sp.Gt(a, 0), sp.Le(b**2, a * c + 1)],
    )
    assert neg.status == "sat" and neg.counterexample is not None, f"Schur Z3 neg failed: {neg}"

    # Also verify exact 3x3 Sylvester rational LDL^T identity in SymPy:
    sa, sb, sc, sd, se, sf, sx, sy, sz = sp.symbols("a b c d e f x y z", real=True)
    Q3 = (
        sa * sx**2
        + sd * sy**2
        + sf * sz**2
        + 2 * sb * sx * sy
        + 2 * sc * sx * sz
        + 2 * se * sy * sz
    )
    D2 = sa * sd - sb**2
    D3 = sa * (sd * sf - se**2) - sb * (sb * sf - sc * se) + sc * (sb * se - sc * sd)
    sylv_rhs = (
        D2 * (sa * sx + sb * sy + sc * sz) ** 2
        + (D2 * sy + (sa * se - sb * sc) * sz) ** 2
        + sa * D3 * sz**2
    )
    assert sp.expand(sa * D2 * Q3 - sylv_rhs) == 0, "Sylvester 3x3 algebraic identity failed"

    symbol_map = {
        "a00": "A 0 0",
        "a01": "A 0 1",
        "a10": "A 1 0",
        "a11": "A 1 1",
        "b0": "B 0 0",
        "b1": "B 1 0",
        "c0": "C 0 0",
        "c1": "C 0 1",
        "d0": "D 0 0",
    }
    base_lean, neg_lean_code, _nv = harness.emit_tier_b_schur_complement_mathlib(
        theorem_name="schur_complement_det_mathlib",
        cand_schur_expr=schur_expr,
        symbol_map=symbol_map,
        namespace=NAMESPACE,
    )

    # Append 2x2 Schur PSD and 3x3 Sylvester LDL^T PSD theorems into the same module
    extra_block = """
/-- 2×2 Schur-complement PSD quadratic certificate: `a > 0` and `b^2 ≤ a * c` imply
`0 ≤ a * x^2 + 2 * b * x * y + c * y^2` for all `x, y : ℝ`. -/
public theorem schur_2x2_psd_quad_mathlib
    {a b c x y : ℝ} (ha : 0 < a) (hdet : b ^ 2 ≤ a * c) :
    0 ≤ a * x ^ 2 + 2 * b * x * y + c * y ^ 2 := by
  have h_det_nn : 0 ≤ a * c - b ^ 2 := sub_nonneg.mpr hdet
  have h_id :
      a * (a * x ^ 2 + 2 * b * x * y + c * y ^ 2) =
        (a * x + b * y) ^ 2 + (a * c - b ^ 2) * y ^ 2 := by ring
  have h_rhs : 0 ≤ (a * x + b * y) ^ 2 + (a * c - b ^ 2) * y ^ 2 := by positivity
  exact NeuralDecompile.nonneg_of_mul_nonneg_left ha (h_id ▸ h_rhs)

/-- 3×3 Sylvester criterion / exact rational `LDL^T` PSD certificate: if the leading
principal minors satisfy `0 < a`, `0 < a * d - b^2`, and `0 ≤ det M`, then the
symmetric 3×3 quadratic form is nonnegative for all `x, y, z : ℝ`. -/
public theorem sylvester_3x3_psd_quad_mathlib
    {a b c d e f x y z : ℝ}
    (ha : 0 < a)
    (hD2 : 0 < a * d - b ^ 2)
    (hD3 : 0 ≤ a * (d * f - e ^ 2) - b * (b * f - c * e) + c * (b * e - c * d)) :
    0 ≤ a * x ^ 2 + d * y ^ 2 + f * z ^ 2 + 2 * b * x * y + 2 * c * x * z + 2 * e * y * z := by
  set D2 : ℝ := a * d - b ^ 2
  set D3 : ℝ := a * (d * f - e ^ 2) - b * (b * f - c * e) + c * (b * e - c * d)
  have hm_pos : 0 < a * D2 := mul_pos ha hD2
  have h_id :
      (a * D2) *
          (a * x ^ 2 + d * y ^ 2 + f * z ^ 2 + 2 * b * x * y + 2 * c * x * z + 2 * e * y * z) =
        D2 * (a * x + b * y + c * z) ^ 2 +
          (D2 * y + (a * e - b * c) * z) ^ 2 +
          a * D3 * z ^ 2 := by
    dsimp only [D2, D3]
    ring
  have h_rhs :
      0 ≤ D2 * (a * x + b * y + c * z) ^ 2 +
          (D2 * y + (a * e - b * c) * z) ^ 2 +
          a * D3 * z ^ 2 := by positivity
  exact NeuralDecompile.nonneg_of_mul_nonneg_left hm_pos (h_id ▸ h_rhs)
"""
    marker = f"end {NAMESPACE}"
    lean_code = base_lean.replace(marker, extra_block + "\n" + marker) + (
        f"#print axioms {NAMESPACE}.schur_complement_det_mathlib_universal\n"
        f"#print axioms {NAMESPACE}.schur_2x2_psd_quad_mathlib\n"
        f"#print axioms {NAMESPACE}.sylvester_3x3_psd_quad_mathlib\n"
    )
    resolver = get_default_hpr2_resolver()
    hpr2_hits = tuple(
        h.qualname
        for q in ("Matrix.det_fromBlocks₁₁", "Matrix.det_fin_two")
        for h in resolver.resolve_query(q, top_k=1)
    )

    return CertifiedModuleSpec(
        module_name="SchurComplementPsdMathlib",
        file_path=TIER_B_DIR / "SchurComplementPsdMathlib.lean",
        primary_theorems=(
            f"{NAMESPACE}.schur_complement_det_mathlib_universal",
            f"{NAMESPACE}.schur_complement_det_mathlib",
            f"{NAMESPACE}.schur_2x2_psd_quad_mathlib",
            f"{NAMESPACE}.sylvester_3x3_psd_quad_mathlib",
        ),
        domain_family="Matrix Analysis / Block Schur Complement & 3x3 Sylvester PSD",
        discovery_method="Symbolic block Schur + rational LDL^T + Z3 QF_NRA",
        z3_positive_status=pos.status,
        z3_negative_status=neg.status,
        z3_negative_witness=neg.counterexample,
        hpr2_resolved_lemmas=hpr2_hits,
        lean_code=lean_code,
        negative_lean_code=neg_lean_code,
    )


# ---------------------------------------------------------------------------
# 7. Artin 17th-Problem Motzkin Rational SOS + Nesbitt + Preorder Calc Proofs
# ---------------------------------------------------------------------------
def build_motzkin_nesbitt_preorder_module() -> CertifiedModuleSpec:
    x, y = sp.symbols("x y", real=True)
    motzkin = x**4 * y**2 + x**2 * y**4 - 3 * x**2 * y**2 + 1
    lifted = sp.expand((x**2 + y**2) * motzkin)
    mons = [x, y, x**3 * y, x * y**3, x**2 * y, x * y**2, x * y]
    Q_num = _solve_sos_gram_clarabel(lifted, [x, y], mons)
    cert = facial_reduce_and_ldl(Q_num, monomial_basis=mons, p_rhs=lifted)
    assert cert.verified_exact_identity, "Motzkin Clarabel+LDL SOS did not verify exactly"
    assert int(cert.cleared_denom_poly) == 1

    # Z3 verification of Motzkin (2 vars) + sharpened negative (-3.01 fails at x=y=1!)
    pos = z3_check_claim(sp.Ge(motzkin, 0), [x, y])
    assert pos.status == "unsat", f"Motzkin Z3 positive failed: {pos}"
    neg = z3_check_claim(
        sp.Ge(x**4 * y**2 + x**2 * y**4 - sp.Rational(301, 100) * x**2 * y**2 + 1, 0),
        [x, y],
    )
    assert neg.status == "sat" and neg.counterexample is not None, f"Motzkin Z3 neg failed: {neg}"

    # Z3 verification of Nesbitt's inequality (3 vars)
    a, b, c = sp.symbols("a b c", real=True)
    nesbitt_num = sp.expand(
        2 * (a * (c + a) * (a + b) + b * (b + c) * (a + b) + c * (b + c) * (c + a))
        - 3 * (b + c) * (c + a) * (a + b)
    )
    pos_nes = z3_check_claim(
        sp.Ge(nesbitt_num, 0), [a, b, c], assumptions=[sp.Gt(a, 0), sp.Gt(b, 0), sp.Gt(c, 0)]
    )
    assert pos_nes.status == "unsat", f"Nesbitt Z3 positive failed: {pos_nes}"

    # Compile two preorder e-graph calc theorems directly from Rust egg_simplifier!
    wy_proof = compile_preorder_to_lean_calc(
        "(* 2 (* a b))",
        "(+ (* eps (sq a)) (* (/ 1 eps) (sq b)))",
        theorem_name="preorder_weighted_young_calc",
        pos_vars=("eps",),
        namespace=NAMESPACE,
        allow_hpr2_fallback=True,
    )
    assert wy_proof.proved, f"Preorder weighted Young failed: {wy_proof.reason}"
    cs3_proof = compile_preorder_to_lean_calc(
        "(sq (+ (+ (* a1 b1) (* a2 b2)) (* a3 b3)))",
        "(* (+ (+ (sq a1) (sq a2)) (sq a3)) (+ (+ (sq b1) (sq b2)) (sq b3)))",
        theorem_name="preorder_cauchy_schwarz_3d_calc",
        namespace=NAMESPACE,
        allow_hpr2_fallback=True,
    )
    assert cs3_proof.proved, f"Preorder 3D Cauchy-Schwarz failed: {cs3_proof.reason}"

    def _extract_theorem_decl(full_code: str) -> str:
        lines = full_code.splitlines()
        start = next(i for i, ln in enumerate(lines) if ln.startswith("public theorem "))
        end = next(
            (i for i in range(start, len(lines)) if ln_is_end(lines[i])),
            len(lines),
        )
        return "\n".join(lines[start:end]).strip()

    def ln_is_end(line: str) -> bool:
        return line.startswith("end ") or line.startswith("#print axioms")

    wy_decl = _extract_theorem_decl(wy_proof.lean_theorem_code)
    cs3_decl = _extract_theorem_decl(cs3_proof.lean_theorem_code)

    # Render Clarabel's discovered Motzkin 3-square sum cleanly
    sos_terms = []
    for w_c, lf_c in zip(cert.cleared_weights, cert.cleared_linear_forms, strict=True):
        w_i = int(w_c)
        lf_s = str(sp.expand(lf_c)).replace("**", "^")
        sos_terms.append(f"({w_i} : ℝ) * ({lf_s}) ^ 2" if w_i != 1 else f"({lf_s}) ^ 2")
    motzkin_sos_rhs = " + ".join(sos_terms)

    lean_code = f"""module

public import NeuralDecompile.CertBase

namespace {NAMESPACE}

/-!
# Artin 17th-Problem Motzkin Rational SOS, Nesbitt Inequality & Preorder E-Graph `calc` Proofs

Combines:
  1. `motzkin_artin_rational_sos_mathlib`: Clarabel SDP + `facial_reduce_and_ldl` exact
     3-square rational SOS proof of Motzkin's non-SOS nonnegative polynomial
     `x^4 y^2 + x^2 y^4 - 3 x^2 y^2 + 1 ≥ 0`.
  2. `nesbitt_inequality_mathlib`: sharp symmetric rational inequality
     `3 / 2 ≤ a / (b + c) + b / (c + a) + c / (a + b)` for `a, b, c > 0`.
  3. `preorder_weighted_young_calc` & `preorder_cauchy_schwarz_3d_calc`: verified Lean 4
     `calc` proofs compiled directly from the Rust preorder e-graph engine.
Kernel-checked with standard Lean axioms only.
-/

/-- Motzkin polynomial nonnegativity (Artin's 17th problem canonical witness: globally
nonnegative yet not a polynomial SOS), certified via Clarabel's exact 3-square rational SOS. -/
public theorem motzkin_artin_rational_sos_mathlib (x y : ℝ) :
    0 ≤ x ^ 4 * y ^ 2 + x ^ 2 * y ^ 4 - 3 * x ^ 2 * y ^ 2 + 1 := by
  by_cases h0 : x ^ 2 + y ^ 2 = 0
  · have hx : x = 0 := by nlinarith [sq_nonneg x, sq_nonneg y]
    have hy : y = 0 := by nlinarith [sq_nonneg x, sq_nonneg y]
    subst hx; subst hy; norm_num
  · have hm_pos : 0 < x ^ 2 + y ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm h0)
    have h_id :
        (x ^ 2 + y ^ 2) * (x ^ 4 * y ^ 2 + x ^ 2 * y ^ 4 - 3 * x ^ 2 * y ^ 2 + 1) =
          {motzkin_sos_rhs} := by ring
    have h_rhs : 0 ≤ {motzkin_sos_rhs} := by positivity
    exact NeuralDecompile.nonneg_of_mul_nonneg_left hm_pos (h_id ▸ h_rhs)

/-- Nesbitt's sharp symmetric rational inequality `3 / 2 ≤ a / (b + c) + b / (c + a) + c / (a + b)`
for all `0 < a, 0 < b, 0 < c`. -/
public theorem nesbitt_inequality_mathlib {{a b c : ℝ}} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    (3 / 2 : ℝ) ≤ a / (b + c) + b / (c + a) + c / (a + b) := by
  have hbc : 0 < b + c := add_pos hb hc
  have hca : 0 < c + a := add_pos hc ha
  have hab : 0 < a + b := add_pos ha hb
  have hden_pos : 0 < 2 * (b + c) * (c + a) * (a + b) := by positivity
  have hbc_ne : b + c ≠ 0 := ne_of_gt hbc
  have hca_ne : c + a ≠ 0 := ne_of_gt hca
  have hab_ne : a + b ≠ 0 := ne_of_gt hab
  have h_id :
      2 * (b + c) * (c + a) * (a + b) *
          (a / (b + c) + b / (c + a) + c / (a + b) - (3 / 2 : ℝ)) =
        (a + b) * (a - b) ^ 2 + (b + c) * (b - c) ^ 2 + (c + a) * (c - a) ^ 2 := by
    field_simp [hbc_ne, hca_ne, hab_ne]
    ring
  have h_rhs :
      0 ≤ (a + b) * (a - b) ^ 2 + (b + c) * (b - c) ^ 2 + (c + a) * (c - a) ^ 2 := by
    positivity
  have h_gap := NeuralDecompile.nonneg_of_mul_nonneg_left hden_pos (h_id ▸ h_rhs)
  linarith

/-- Preorder e-graph compiled weighted Young inequality `calc` proof. -/
{wy_decl}

/-- Preorder e-graph compiled 3D Cauchy–Schwarz inequality `calc` proof. -/
{cs3_decl}

end {NAMESPACE}

#print axioms {NAMESPACE}.motzkin_artin_rational_sos_mathlib
#print axioms {NAMESPACE}.nesbitt_inequality_mathlib
#print axioms {NAMESPACE}.preorder_weighted_young_calc
#print axioms {NAMESPACE}.preorder_cauchy_schwarz_3d_calc
"""

    neg_lean_code = lean_code.replace(
        "0 ≤ x ^ 4 * y ^ 2 + x ^ 2 * y ^ 4 - 3 * x ^ 2 * y ^ 2 + 1",
        "0 ≤ x ^ 4 * y ^ 2 + x ^ 2 * y ^ 4 - (301 / 100 : ℝ) * x ^ 2 * y ^ 2 + 1",
    ).replace(
        "motzkin_artin_rational_sos_mathlib",
        "motzkin_artin_rational_sos_mathlib_neg",
    )
    resolver = get_default_hpr2_resolver()
    hpr2_hits = tuple(
        h.qualname
        for q in ("sq_nonneg", "two_mul_le_add_sq")
        for h in resolver.resolve_query(q, top_k=1)
    )

    return CertifiedModuleSpec(
        module_name="MotzkinAndNesbittSosMathlib",
        file_path=TIER_B_DIR / "MotzkinAndNesbittSosMathlib.lean",
        primary_theorems=(
            f"{NAMESPACE}.motzkin_artin_rational_sos_mathlib",
            f"{NAMESPACE}.nesbitt_inequality_mathlib",
            f"{NAMESPACE}.preorder_weighted_young_calc",
            f"{NAMESPACE}.preorder_cauchy_schwarz_3d_calc",
        ),
        domain_family="Algebraic / Rational SOS & Preorder E-Graph Calc Proofs",
        discovery_method="Clarabel SDP + facial_reduce_and_ldl + Rust preorder e-graph + Z3",
        z3_positive_status=pos.status,
        z3_negative_status=neg.status,
        z3_negative_witness=neg.counterexample,
        hpr2_resolved_lemmas=hpr2_hits,
        lean_code=lean_code,
        negative_lean_code=neg_lean_code,
    )


# ---------------------------------------------------------------------------
# 8. Universal Graph 4-Cycle Walk-Trace Identity + Spectral Trace Lower Bound
# ---------------------------------------------------------------------------
def build_graph_c4_spectral_module(harness: LeanHarness) -> CertifiedModuleSpec:
    # Z3 integer verification of the degree-Cauchy-Schwarz spectral bound:
    # Given tr4 = 8*c4 + 2*S2 - 2*E with c4 >= 0, n >= 0, and n*S2 >= (2*E)^2 = 4*E^2:
    # Prove 8*E^2 - 2*n*E <= n * tr4!
    n_z, E_z, S2_z, c4_z, tr4_z = sp.symbols("n E S2 c4 tr4", integer=True)
    pos = z3_check_claim(
        sp.Le(8 * E_z**2 - 2 * n_z * E_z, n_z * tr4_z),
        [n_z, E_z, S2_z, c4_z, tr4_z],
        assumptions=[
            sp.Ge(n_z, 0),
            sp.Ge(E_z, 0),
            sp.Ge(c4_z, 0),
            sp.Eq(tr4_z, 8 * c4_z + 2 * S2_z - 2 * E_z),
            sp.Ge(n_z * S2_z, 4 * E_z**2),
        ],
        domain="int",
    )
    assert pos.status == "unsat", f"Graph C4 spectral Z3 positive failed: {pos}"

    # Negative falsification: tighten 8*E^2 - 2*n*E to 8*E^2 - 2*n*E + 1
    # Counterexample is any C_4-free regular graph (e.g., C_5: n=5, E=5, S2=20, c4=0, tr4=30)!
    neg = z3_check_claim(
        sp.Le(8 * E_z**2 - 2 * n_z * E_z + 1, n_z * tr4_z),
        [n_z, E_z, S2_z, c4_z, tr4_z],
        assumptions=[
            sp.Gt(n_z, 0),
            sp.Gt(E_z, 0),
            sp.Ge(c4_z, 0),
            sp.Eq(tr4_z, 8 * c4_z + 2 * S2_z - 2 * E_z),
            sp.Ge(n_z * S2_z, 4 * E_z**2),
        ],
        domain="int",
    )
    assert neg.status == "sat" and neg.counterexample is not None, f"Graph C4 Z3 neg failed: {neg}"

    base_lean, neg_lean_code, _nv = harness.emit_tier_b_graph_c4_mathlib(
        theorem_name="graph_c4_trace_identity_mathlib",
        coeff_tr4=1,
        coeff_deg2=-2,
        coeff_edges=2,
        divisor=8,
        namespace=NAMESPACE,
    )

    spectral_extra = """
/-- Universal spectral / walk-trace lower bound for ALL finite simple graphs:
`8 * |E|^2 - 2 * n * |E| ≤ n * tr(A^4)`.
Sharp with exact equality on every `C_4`-free regular graph (e.g. `C_5` and the Petersen graph). -/
public theorem graph_c4_spectral_lower_bound_mathlib {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] :
    8 * (G.edgeFinset.card : ℤ) ^ 2 - 2 * (n : ℤ) * (G.edgeFinset.card : ℤ) ≤
      (n : ℤ) * ((G.adjMatrix ℤ) ^ 4).trace := by
  have h_id := graph_c4_trace_identity_mathlib G
  have h_c4_nn : (0 : ℤ) ≤ ((unorderedC4Finset G).card : ℤ) := Nat.cast_nonneg _
  have h_tr_ge :
      2 * (∑ v : Fin n, ((G.degree v : ℤ) ^ 2)) - 2 * (G.edgeFinset.card : ℤ) ≤
        ((G.adjMatrix ℤ) ^ 4).trace := by
    linarith [h_id, h_c4_nn]
  have h_cs :
      (∑ v : Fin n, (G.degree v : ℤ) * (1 : ℤ)) ^ 2 ≤
        (∑ v : Fin n, (G.degree v : ℤ) ^ 2) * (∑ _v : Fin n, (1 : ℤ) ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun v => (G.degree v : ℤ)) (fun _ => (1 : ℤ))
  have h_ones : (∑ _v : Fin n, (1 : ℤ) ^ 2) = (n : ℤ) := by
    simp
  have h_hs : (∑ v : Fin n, (G.degree v : ℤ) * (1 : ℤ)) = 2 * (G.edgeFinset.card : ℤ) := by
    simp only [mul_one]
    exact_mod_cast G.sum_degrees_eq_twice_card_edges
  rw [h_ones, h_hs] at h_cs
  have hn_nn : (0 : ℤ) ≤ (n : ℤ) := Nat.cast_nonneg n
  have h_mul := mul_le_mul_of_nonneg_left h_tr_ge hn_nn
  nlinarith [h_cs, h_mul]
"""
    marker = f"end {NAMESPACE}"
    lean_code = base_lean.replace(marker, spectral_extra + "\n" + marker) + (
        f"#print axioms {NAMESPACE}.graph_c4_spectral_lower_bound_mathlib\n"
    )
    resolver = get_default_hpr2_resolver()
    hpr2_hits = tuple(
        h.qualname
        for q in ("Finset.sum_mul_sq_le_sq_mul_sq", "SimpleGraph.sum_degrees_eq_twice_card_edges")
        for h in resolver.resolve_query(q, top_k=1)
    )

    return CertifiedModuleSpec(
        module_name="GraphC4SpectralMathlib",
        file_path=TIER_B_DIR / "GraphC4SpectralMathlib.lean",
        primary_theorems=(
            f"{NAMESPACE}.graph_c4_trace_identity_mathlib",
            f"{NAMESPACE}.graph_c4_spectral_lower_bound_mathlib",
        ),
        domain_family="Graph Theory / Algebraic Combinatorics & Spectral Walk Bounds",
        discovery_method="Universal Finset bijection + Cauchy-Schwarz spectral bound + Z3 QF_NIA",
        z3_positive_status=pos.status,
        z3_negative_status=neg.status,
        z3_negative_witness=neg.counterexample,
        hpr2_resolved_lemmas=hpr2_hits,
        lean_code=lean_code,
        negative_lean_code=neg_lean_code,
    )


def build_all_modules(harness: LeanHarness | None = None) -> list[CertifiedModuleSpec]:
    """Construct and Z3-verify all 8 Wave 2 symbolic certification modules."""
    h = harness or LeanHarness()
    return [
        build_gd_strong_convex_module(),
        build_silver_t3_module(h),
        build_heavy_ball_module(),
        build_polyak_pl_module(),
        build_bottcher_wenzel_module(h),
        build_schur_sylvester_module(h),
        build_motzkin_nesbitt_preorder_module(),
        build_graph_c4_spectral_module(h),
    ]


def write_modules_and_root(specs: list[CertifiedModuleSpec]) -> None:
    """Write all 8 Tier-B modules (UTF-8 no BOM, LF) and update ``formal/NeuralDecompile.lean``."""
    TIER_B_DIR.mkdir(parents=True, exist_ok=True)
    for spec in specs:
        spec.file_path.write_text(spec.lean_code, encoding="utf-8", newline="\n")

    root_imports = [
        "module",
        "",
        "public import NeuralDecompile.CertBase",
        "public import NeuralDecompile.Discovered.TierB.NagLyapunovMathlib",
        *(f"public import NeuralDecompile.Discovered.TierB.{s.module_name}" for s in specs),
        "",
    ]
    (FORMAL_DIR / "NeuralDecompile.lean").write_text(
        "\n".join(root_imports), encoding="utf-8", newline="\n"
    )


def main() -> None:
    os.environ["CUDA_VISIBLE_DEVICES"] = ""
    harness = LeanHarness()
    specs = build_all_modules(harness)
    write_modules_and_root(specs)

    summary: list[dict[str, Any]] = []
    for spec in specs:
        entry = asdict(spec)
        entry["file_path"] = str(spec.file_path)
        entry.pop("lean_code", None)
        entry.pop("negative_lean_code", None)
        summary.append(entry)
        print(
            f"[EMITTED] {spec.module_name}.lean | thms={len(spec.primary_theorems)} | "
            f"Z3 pos={spec.z3_positive_status} neg={spec.z3_negative_status} | "
            f"HPR2={list(spec.hpr2_resolved_lemmas)}"
        )
    print(f"\nTotal newly emitted Tier-B Mathlib4 modules: {len(specs)}")
    print(json.dumps(summary, indent=2))


if __name__ == "__main__":
    main()
