"""Frontier #1B: Differentiable Variable-Stepsize Convex & Non-Convex PEP BMI Discovery Engine."""

from __future__ import annotations

import math
from collections.abc import Sequence
from dataclasses import dataclass
from typing import Literal

import sympy as sp
import torch
from torch import Tensor, nn

from neural_decompile.extract import extract_to_ir
from neural_decompile.frontier.pep_bmi import ConvexSchedulePEPBMI, NonConvexPEPBMI
from neural_decompile.ir import Neural2LeanIRv1, QuantifiedDomain
from neural_decompile.lll_snap import snap_scalar_field_ladder
from neural_decompile.precision import PolishReport, polish_fp64_lbfgs


class _LowRankPSDMatrix(nn.Module):
    """Parameterizes Q = U U^T >= 0 via pivot-free Gram factor U in R^{dim x rank}.

    Avoids unpivoted unit-lower LDL^T singularities when Q* has zero diagonal entries
    on the boundary of S_+^dim.
    """

    def __init__(self, dim: int, rank: int) -> None:
        super().__init__()
        if not (1 <= rank <= dim):
            raise ValueError(f"rank ({rank}) must lie in 1..dim ({dim})")
        self.dim = dim
        self.rank = rank
        self.u_mat = nn.Parameter(torch.randn(dim, rank) * (0.3 / math.sqrt(rank)))

    def factors(self) -> tuple[Tensor, Tensor]:
        d_ones = torch.ones(self.rank, dtype=self.u_mat.dtype, device=self.u_mat.device)
        return self.u_mat, d_ones

    def forward(self) -> Tensor:
        return self.u_mat @ self.u_mat.T


class VariableStepsizeBMINet(nn.Module):
    """Jointly discovers variable stepsizes, rates, sparse multipliers, and low-rank SOS factors.

    Supports:
      - `problem_class="convex"`: F_{0, L} last-iterate or anytime multi-horizon PEP (T = 1..8)
      - `problem_class="nonconvex"`: F_{-L, L} gradient-norm minimization PEP (T = 1..8)
    """

    lam_mask: Tensor

    def __init__(
        self,
        T: int,
        problem_class: Literal["convex", "nonconvex"] = "convex",
        L: float = 1.0,
        anytime: bool = False,
        use_momentum: bool = False,
        use_fstar_descent: bool = True,
        sos_rank: int | None = None,
        fixed_h: Sequence[float] | None = None,
        init_h: Sequence[float] | None = None,
    ) -> None:
        super().__init__()
        if not (1 <= T <= 8):
            raise ValueError(f"T must lie in 1..8, got {T}")
        if anytime and problem_class != "convex":
            raise ValueError("anytime=True is supported for problem_class='convex'")
        self.T = int(T)
        self.problem_class = problem_class
        self.L = float(L)
        self.anytime = anytime
        self.use_momentum = use_momentum

        self.convex_pep: ConvexSchedulePEPBMI | None = None
        self.nonconvex_pep: NonConvexPEPBMI | None = None
        if problem_class == "convex":
            self.convex_pep = ConvexSchedulePEPBMI(T=T, L=L)
            self.basis_dim = self.convex_pep.basis_dim
            self.num_pairs = len(self.convex_pep.pairs)
        else:
            self.nonconvex_pep = NonConvexPEPBMI(T=T, L=L, use_fstar_descent=use_fstar_descent)
            self.basis_dim = self.nonconvex_pep.basis_dim
            self.num_pairs = len(self.nonconvex_pep.pairs)

        self.sos_rank = self.basis_dim if sos_rank is None else min(sos_rank, self.basis_dim)
        self.fixed_h_tensor: Tensor | None = None
        if fixed_h is not None:
            if len(fixed_h) != T:
                raise ValueError(f"fixed_h length ({len(fixed_h)}) must equal T ({T})")
            self.register_buffer("fixed_h_buf", torch.tensor(list(fixed_h), dtype=torch.float64))
            self.h_raw: nn.Parameter | None = None
        else:
            init_vals = list(init_h) if init_h is not None else [1.2] * T
            if len(init_vals) != T:
                raise ValueError(f"init_h length ({len(init_vals)}) must equal T ({T})")
            self.h_raw = nn.Parameter(torch.tensor([math.sqrt(max(v, 1e-3)) for v in init_vals]))
            self.register_buffer("fixed_h_buf", None)

        self.beta_raw: nn.Parameter | None = nn.Parameter(torch.zeros(T)) if use_momentum else None

        # Dual multipliers and low-rank SOS matrices
        # Softplus rate tau = softplus(rate_raw) avoids 0-saddle and clamp dead zones.
        n_horizons = T if anytime else 1
        self.rate_raw = nn.Parameter(torch.full((n_horizons,), -1.2))
        self.lam_raw = nn.Parameter(torch.full((n_horizons, self.num_pairs), 0.2))
        self.register_buffer("lam_mask", torch.ones((n_horizons, self.num_pairs)))
        self.q_modules = nn.ModuleList(
            [_LowRankPSDMatrix(self.basis_dim, self.sos_rank) for _ in range(n_horizons)]
        )

        # Non-convex specific simplex weights w_k and global-infimum multipliers nu_k
        self.w_logits: nn.Parameter | None = (
            nn.Parameter(torch.zeros(self.basis_dim)) if problem_class == "nonconvex" else None
        )
        self.nu_raw: nn.Parameter | None = (
            nn.Parameter(torch.full((self.basis_dim,), 0.5))
            if problem_class == "nonconvex"
            else None
        )

    def stepsizes(self) -> Tensor:
        """Positive stepsize vector h = [h_0, ..., h_{T-1}]."""
        if self.h_raw is None:
            buf = self.get_buffer("fixed_h_buf")
            return buf.to(dtype=self.rate_raw.dtype, device=self.rate_raw.device)
        return self.h_raw * self.h_raw

    def momentum(self) -> Tensor | None:
        if self.beta_raw is None:
            return None
        out = torch.tanh(self.beta_raw) * 0.95
        mask = torch.ones_like(out)
        mask[0] = 0.0
        return out * mask

    def multipliers(self) -> Tensor:
        mask = self.lam_mask.to(dtype=self.lam_raw.dtype, device=self.lam_raw.device)
        return (self.lam_raw * self.lam_raw) * mask

    def rate_scalars(self) -> Tensor:
        """Positive rate scalars: `tau = L/C_T` (convex) or `inv_C_T = 1/C_T` (nonconvex)."""
        return torch.nn.functional.softplus(self.rate_raw, beta=2.0) + 1e-9

    def prune_small_multipliers(self, threshold: float = 1e-5) -> int:
        """Zero and mask out inactive multipliers lam_{ij} < threshold; returns active count."""
        with torch.no_grad():
            lam = self.multipliers()
            keep = (lam >= threshold).to(dtype=self.lam_mask.dtype)
            self.lam_mask.copy_(keep)
            self.lam_raw.mul_(keep.to(dtype=self.lam_raw.dtype))
            return int(keep.sum().item())

    def bmi_loss(
        self,
        rate_weight: float = 1e-2,
        l1_lam_weight: float = 1e-5,
        bmi_weight: float = 1.0,
    ) -> tuple[Tensor, dict[str, float]]:
        """Differentiable BMI feasibility + rate minimization + multiplier sparsity objective."""
        h = self.stepsizes()
        beta = self.momentum()
        lams = self.multipliers()
        rates = self.rate_scalars()

        if self.problem_class == "convex":
            assert self.convex_pep is not None
            if self.anytime:
                outs = self.convex_pep.build_anytime_bmi(h, rates, lams, beta=beta)
            else:
                outs = [self.convex_pep.build_dual_bmi(h, rates[0], lams[0], beta=beta)]
            bmi_mse = torch.zeros((), dtype=h.dtype, device=h.device)
            f_mse = torch.zeros((), dtype=h.dtype, device=h.device)
            max_bmi = 0.0
            for idx, out in enumerate(outs):
                q_mod = self.q_modules[idx]
                q_mat = q_mod()
                diff = out.M_dual - q_mat
                bmi_mse = bmi_mse + torch.sum(diff * diff)
                f_mse = f_mse + torch.sum(out.f_elim_err * out.f_elim_err)
                max_bmi = max(max_bmi, float(diff.abs().max().detach().item()))
            rate_obj = torch.mean(rates)
            c_t_val = self.L / max(float(rates[-1].detach().item()), 1e-15)
        else:
            assert (
                self.nonconvex_pep is not None
                and self.w_logits is not None
                and self.nu_raw is not None
            )
            w_simplex = torch.softmax(self.w_logits, dim=0)
            nu = self.nu_raw * self.nu_raw
            out = self.nonconvex_pep.build_dual_bmi(
                h=h, inv_C_T=rates[0], w_simplex=w_simplex, nu=nu, lam=lams[0], beta=beta
            )
            q_mat = self.q_modules[0]()
            diff = out.M_dual - q_mat
            bmi_mse = torch.sum(diff * diff)
            f_mse = torch.sum(out.f_elim_err * out.f_elim_err)
            max_bmi = float(diff.abs().max().detach().item())
            rate_obj = rates[0]
            c_t_val = 1.0 / max(float(rates[0].detach().item()), 1e-15)

        loss = (
            bmi_weight * (bmi_mse + 10.0 * f_mse)
            + rate_weight * rate_obj
            + l1_lam_weight * torch.sum(lams)
        )
        metrics = {
            "loss": float(loss.detach().item()),
            "bmi_mse": float(bmi_mse.detach().item()),
            "f_elim_mse": float(f_mse.detach().item()),
            "max_bmi_err": max_bmi,
            "C_T": c_t_val,
            "active_lams": float((lams > 1e-5).sum().detach().item()),
        }
        return loss, metrics


@dataclass(frozen=True)
class ScheduleDiscoveryResult:
    """Result of differentiable PEP BMI discovery, FP64 polish, LLL snap, and SDP verification."""

    problem_class: Literal["convex", "nonconvex"]
    T: int
    h_float: tuple[float, ...]
    C_T_float: float
    h_exact: tuple[sp.Expr | None, ...]
    C_T_exact: sp.Expr | None
    bmi_residual: float
    f_elim_residual: float
    sdp_C_T: float
    sdp_gap: float
    sdp_status: str
    active_pairs: tuple[tuple[int, int], ...]
    polish_report: PolishReport
    ir: Neural2LeanIRv1


def discover_and_extract_schedule(
    T: int,
    problem_class: Literal["convex", "nonconvex"] = "convex",
    L: float = 1.0,
    fixed_h: Sequence[float] | None = None,
    init_h: Sequence[float] | None = None,
    use_fstar_descent: bool = True,
    adam_steps: int = 800,
    adam_lr: float = 2e-2,
    lbfgs_iters: int = 400,
    rate_weight: float = 2e-3,
    seed: int = 0,
) -> ScheduleDiscoveryResult:
    """End-to-end CPU discovery/certification: Adam -> prune -> FP64 L-BFGS -> LLL -> CVXPY SDP."""
    torch.manual_seed(seed)
    net = VariableStepsizeBMINet(
        T=T,
        problem_class=problem_class,
        L=L,
        use_fstar_descent=use_fstar_descent,
        fixed_h=fixed_h,
        init_h=init_h,
    ).to(dtype=torch.float64)

    opt = torch.optim.Adam(net.parameters(), lr=adam_lr)
    for _ in range(adam_steps):
        opt.zero_grad()
        loss, _ = net.bmi_loss(rate_weight=rate_weight, l1_lam_weight=1e-5, bmi_weight=10.0)
        loss.backward()
        opt.step()

    # Phase 2A: O(1)-conditioned rate-weight annealing driving |tau - tau*| -> 1e-9
    # Minimizing `(bmi_frob2 + 10 * f_l2) + rw * rate_obj` is dimension-invariant across T.
    stage_iters = max(lbfgs_iters, 300)
    for rw in (5e-3, 1e-3, 1e-4, 1e-5):
        polish_fp64_lbfgs(
            net,
            lambda r=rw: net.bmi_loss(rate_weight=r, l1_lam_weight=0.0, bmi_weight=1.0)[0],
            max_iter=stage_iters,
        )

    # Prune inactive multipliers only AFTER converging to the sharp boundary face
    net.prune_small_multipliers(threshold=1e-5)

    for rw in (1e-6, 1e-8):
        polish_fp64_lbfgs(
            net,
            lambda r=rw: net.bmi_loss(rate_weight=r, l1_lam_weight=0.0, bmi_weight=1.0)[0],
            max_iter=stage_iters,
        )

    # Phase 2B: pure feasibility polish (zero rate_weight, zero WD) to machine precision
    rep = polish_fp64_lbfgs(
        net,
        lambda: net.bmi_loss(rate_weight=0.0, l1_lam_weight=0.0, bmi_weight=1.0)[0],
        max_iter=lbfgs_iters,
    )

    with torch.no_grad():
        _, final_m = net.bmi_loss(rate_weight=0.0, l1_lam_weight=0.0)
        h_vals = tuple(float(v) for v in net.stepsizes().cpu().numpy())
        c_t_val = final_m["C_T"]
        lams_np = net.multipliers()[0].cpu().numpy()
        if net.convex_pep is not None:
            pairs = net.convex_pep.pairs
        else:
            assert net.nonconvex_pep is not None
            pairs = net.nonconvex_pep.pairs
        active_pairs = tuple(pairs[i] for i in range(len(pairs)) if lams_np[i] > 1e-6)
        q_mat_np = net.q_modules[0]().cpu().numpy()

    # Independent primal SDP verification via CVXPY + CLARABEL
    if net.convex_pep is not None:
        _, sdp_c_t, sdp_status = net.convex_pep.verify_primal_sdp_cvxpy(h_vals)
    else:
        assert net.nonconvex_pep is not None
        sdp_c_t, sdp_status = net.nonconvex_pep.verify_primal_sdp_cvxpy(h_vals)

    # Exact algebraic snapping via Q -> Q(sqrt(d)) -> Q(zeta_n) field ladder
    snap_sigma = max(abs(c_t_val - sdp_c_t), math.sqrt(max(final_m["bmi_mse"], 1e-24)), 1e-9)
    h_exact = tuple(
        snap_scalar_field_ladder(v, sigma=snap_sigma, max_norm=60, gap_ratio=5.0).expr
        for v in h_vals
    )
    c_snap = snap_scalar_field_ladder(c_t_val, sigma=snap_sigma, max_norm=100, gap_ratio=5.0)
    c_t_exact = c_snap.expr

    # Build canonical Neural2LeanIRv1 artifact
    rate_expr = c_t_exact if c_t_exact is not None else sp.Rational(c_t_val).limit_denominator(1000)
    try:
        ir = extract_to_ir(
            target_id=f"frontier1_{problem_class}_T{T}",
            target_class="sos_certificate",
            quantified_domain=QuantifiedDomain(
                var="g",
                type=f"PEPTraj_{problem_class}_T{T}",
                size_invariant=True,
            ),
            sigma_est=max(rep.sigma_est, 1e-12),
            exact_expr=rate_expr,
            q_matrix_fp64=q_mat_np,
            polish_report=rep,
            max_norm=200,
            gap_ratio=5.0,
            metadata={
                "h_float": list(h_vals),
                "h_exact": [str(e) if e is not None else None for e in h_exact],
                "C_T_float": c_t_val,
                "C_T_exact": str(c_t_exact) if c_t_exact is not None else None,
                "sdp_C_T": sdp_c_t,
            },
        )
    except ValueError:
        ir = extract_to_ir(
            target_id=f"frontier1_{problem_class}_T{T}",
            target_class="sos_certificate",
            quantified_domain=QuantifiedDomain(
                var="g",
                type=f"PEPTraj_{problem_class}_T{T}",
                size_invariant=True,
            ),
            sigma_est=max(rep.sigma_est, 1e-12),
            exact_expr=rate_expr,
            polish_report=rep,
            metadata={
                "h_float": list(h_vals),
                "h_exact": [str(e) if e is not None else None for e in h_exact],
                "C_T_float": c_t_val,
                "C_T_exact": str(c_t_exact) if c_t_exact is not None else None,
                "sdp_C_T": sdp_c_t,
            },
        )

    return ScheduleDiscoveryResult(
        problem_class=problem_class,
        T=T,
        h_float=h_vals,
        C_T_float=c_t_val,
        h_exact=h_exact,
        C_T_exact=c_t_exact,
        bmi_residual=final_m["max_bmi_err"],
        f_elim_residual=math.sqrt(max(final_m["f_elim_mse"], 0.0)),
        sdp_C_T=sdp_c_t,
        sdp_gap=abs(c_t_val - sdp_c_t),
        sdp_status=sdp_status,
        active_pairs=active_pairs,
        polish_report=rep,
        ir=ir,
    )
