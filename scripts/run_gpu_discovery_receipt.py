"""Reproducible RTX sm_89 FP64 discovery receipt generator with clean CPU fallback.

Runs deterministic FP64 differentiable PEP BMI discovery across >= 6 benchmark
problems (NonConvex F_{-L,L}, Convex Silver F_{0,L}, and parametric Heavy-Ball
Lyapunov + Lessard 3-cycle CEGIS), cross-verifies every discovered certificate
against independent CVXPY/CLARABEL exact SDPs, checks anti-Goodhart surrogate-to-
anchor correlation (>= 0.85) and U-curve divergence abort, and writes a zero-PII
JSON receipt to `artifacts/gpu_discovery_receipt.json`.
"""

from __future__ import annotations

import argparse
import json
import math
import platform
import time
from collections.abc import Sequence
from dataclasses import dataclass
from fractions import Fraction
from pathlib import Path
from typing import Any, Literal

import numpy as np
import torch
from scipy.stats import pearsonr, spearmanr

from neural_decompile.frontier.heavy_ball_net import (
    HeavyBallParametricCertificateNet,
    find_heavy_ball_divergence_witness,
)
from neural_decompile.frontier.pep_bmi import StrongConvexPEPBMI
from neural_decompile.frontier.silver_schedule_net import VariableStepsizeBMINet
from neural_decompile.lll_snap import snap_scalar_field_ladder
from neural_decompile.precision import polish_fp64_lbfgs

REPO_ROOT = Path(__file__).resolve().parent.parent
DEFAULT_OUT = REPO_ROOT / "artifacts" / "gpu_discovery_receipt.json"


@dataclass(frozen=True)
class ScheduleBenchmarkSpec:
    """Single PEP schedule discovery & SDP verification problem."""

    problem_id: str
    problem_class: Literal["convex", "nonconvex"]
    T: int
    fixed_h: tuple[float, ...] | None
    init_h: tuple[float, ...] | None
    adam_steps: int
    lbfgs_iters: int
    rate_weight: float
    seed: int
    reference_C_T: float
    reference_formula: str


def _resolve_device(requested: str) -> torch.device:
    if requested == "cpu":
        return torch.device("cpu")
    if requested == "cuda":
        if not torch.cuda.is_available():
            raise RuntimeError("--device cuda requested, but torch.cuda.is_available() is False")
        return torch.device("cuda:0")
    return torch.device("cuda:0" if torch.cuda.is_available() else "cpu")


def _eval_schedule_checkpoint(
    net: VariableStepsizeBMINet,
    stage: str,
) -> dict[str, Any]:
    with torch.no_grad():
        _, m = net.bmi_loss(rate_weight=0.0, l1_lam_weight=0.0, bmi_weight=1.0)
        h_vals = tuple(float(v) for v in net.stepsizes().detach().cpu().numpy())
    if net.convex_pep is not None:
        _, sdp_c_t, sdp_status = net.convex_pep.verify_primal_sdp_cvxpy(h_vals)
    else:
        assert net.nonconvex_pep is not None
        sdp_c_t, sdp_status = net.nonconvex_pep.verify_primal_sdp_cvxpy(h_vals)
    c_t_val = float(m["C_T"])
    bmi_res = float(m["max_bmi_err"])
    f_res = math.sqrt(max(float(m["f_elim_mse"]), 0.0))
    sdp_gap = abs(c_t_val - sdp_c_t)
    return {
        "stage": stage,
        "bmi_residual": bmi_res,
        "f_elim_residual": f_res,
        "C_T_float": c_t_val,
        "sdp_C_T": float(sdp_c_t),
        "sdp_gap": float(sdp_gap),
        "sdp_status": sdp_status,
        "h_float": list(h_vals),
    }


def _detect_u_curve_divergence(checkpoints: Sequence[dict[str, Any]]) -> bool:
    """Flag Goodhart U-curve divergence: BMI residual drops >10x while SDP gap grows >2x."""
    for prev, curr in zip(checkpoints, checkpoints[1:], strict=False):
        prev_bmi = max(float(prev["bmi_residual"]), 1e-15)
        curr_bmi = max(float(curr["bmi_residual"]), 1e-15)
        prev_gap = max(float(prev["sdp_gap"]), 1e-12)
        curr_gap = float(curr["sdp_gap"])
        if curr_bmi < 0.1 * prev_bmi and curr_gap > 2.0 * prev_gap and curr_gap > 1e-2:
            return True
    return False


def _run_schedule_benchmark(
    spec: ScheduleBenchmarkSpec,
    device: torch.device,
) -> dict[str, Any]:
    """Run GPU/CPU FP64 Adam discovery + CPU FP64 L-BFGS polish + CVXPY/CLARABEL SDP anchor."""
    t0 = time.perf_counter()
    torch.manual_seed(spec.seed)
    if device.type == "cuda":
        torch.cuda.manual_seed_all(spec.seed)

    net = VariableStepsizeBMINet(
        T=spec.T,
        problem_class=spec.problem_class,
        L=1.0,
        fixed_h=spec.fixed_h,
        init_h=spec.init_h,
    ).to(device=device, dtype=torch.float64)

    checkpoints: list[dict[str, Any]] = []
    checkpoints.append(_eval_schedule_checkpoint(net, "init"))

    # Phase 1: FP64 Adam discovery on target accelerator (RTX sm_89 cuda:0 or CPU fallback)
    t_adam0 = time.perf_counter()
    opt = torch.optim.Adam(net.parameters(), lr=2e-2)
    mid_step = max(spec.adam_steps // 3, 1)
    for step_idx in range(1, spec.adam_steps + 1):
        opt.zero_grad()
        loss, _ = net.bmi_loss(rate_weight=spec.rate_weight, l1_lam_weight=1e-5, bmi_weight=10.0)
        loss.backward()
        opt.step()
        if step_idx == mid_step:
            checkpoints.append(_eval_schedule_checkpoint(net, "mid_adam"))
    if device.type == "cuda":
        torch.cuda.synchronize(device)
    adam_wall_s = time.perf_counter() - t_adam0
    checkpoints.append(_eval_schedule_checkpoint(net, "post_adam"))

    # Phase 2: CPU FP64 L-BFGS-B annealing, multiplier pruning & feasibility polish
    stage_iters = max(spec.lbfgs_iters, 300)
    for rw in (5e-3, 1e-3, 1e-4, 1e-5):
        polish_fp64_lbfgs(
            net,
            lambda r=rw: net.bmi_loss(rate_weight=r, l1_lam_weight=0.0, bmi_weight=1.0)[0],
            max_iter=stage_iters,
        )
    checkpoints.append(_eval_schedule_checkpoint(net, "post_anneal"))

    active_count = net.prune_small_multipliers(threshold=1e-5)
    for rw in (1e-6, 1e-8):
        polish_fp64_lbfgs(
            net,
            lambda r=rw: net.bmi_loss(rate_weight=r, l1_lam_weight=0.0, bmi_weight=1.0)[0],
            max_iter=stage_iters,
        )
    rep = polish_fp64_lbfgs(
        net,
        lambda: net.bmi_loss(rate_weight=0.0, l1_lam_weight=0.0, bmi_weight=1.0)[0],
        max_iter=spec.lbfgs_iters,
    )
    final_cp = _eval_schedule_checkpoint(net, "final_polish")
    checkpoints.append(final_cp)

    snap_sigma = max(
        float(final_cp["sdp_gap"]),
        float(final_cp["bmi_residual"]),
        1e-9,
    )
    c_snap = snap_scalar_field_ladder(
        float(final_cp["C_T_float"]), sigma=snap_sigma, max_norm=100, gap_ratio=5.0
    )
    h_snaps = [
        snap_scalar_field_ladder(float(v), sigma=snap_sigma, max_norm=60, gap_ratio=5.0).expr
        for v in final_cp["h_float"]
    ]
    total_wall_s = time.perf_counter() - t0
    u_curve = _detect_u_curve_divergence(checkpoints[1:])

    return {
        "problem_id": spec.problem_id,
        "problem_class": spec.problem_class,
        "T": spec.T,
        "fixed_h": list(spec.fixed_h) if spec.fixed_h is not None else None,
        "h_float": final_cp["h_float"],
        "h_exact": [str(e) if e is not None else None for e in h_snaps],
        "C_T_float": final_cp["C_T_float"],
        "C_T_exact": str(c_snap.expr) if c_snap.expr is not None else None,
        "sdp_C_T": final_cp["sdp_C_T"],
        "reference_C_T": spec.reference_C_T,
        "reference_formula": spec.reference_formula,
        "sdp_gap": final_cp["sdp_gap"],
        "sdp_status": final_cp["sdp_status"],
        "bmi_residual": final_cp["bmi_residual"],
        "f_elim_residual": final_cp["f_elim_residual"],
        "active_multipliers": active_count,
        "polish_iters": rep.n_iters,
        "adam_device": str(device),
        "adam_wall_s": round(adam_wall_s, 4),
        "total_wall_s": round(total_wall_s, 4),
        "u_curve_divergence": u_curve,
        "checkpoints": checkpoints,
    }


def _run_heavy_ball_benchmark(device: torch.device) -> dict[str, Any]:
    """Run FP64 parametric Heavy-Ball Lyapunov discovery + CVXPY SDP & Lessard 3-cycle check."""
    t0 = time.perf_counter()
    torch.manual_seed(5)
    if device.type == "cuda":
        torch.cuda.manual_seed_all(5)

    hb_net = HeavyBallParametricCertificateNet(
        deg_num=3,
        deg_den=0,
        q_rank=5,
        fixed_schedule=(
            lambda s: torch.ones_like(s),
            lambda s: 0.2 * (1.0 - s),
            lambda s: 1.0 - 0.5 * s * s,
        ),
    ).to(device=device, dtype=torch.float64)
    s_grid = torch.linspace(0.25, 0.75, 12, device=device, dtype=torch.float64)

    t_adam0 = time.perf_counter()
    opt = torch.optim.Adam(hb_net.parameters(), lr=2e-2)
    for _ in range(400):
        opt.zero_grad()
        loss, _ = hb_net.bmi_loss(s_grid, rate_weight=0.0, l1_lam_weight=1e-5)
        loss.backward()
        opt.step()
    if device.type == "cuda":
        torch.cuda.synchronize(device)
    adam_wall_s = time.perf_counter() - t_adam0

    s_cpu = s_grid.detach().to(device="cpu", dtype=torch.float64)
    rep = polish_fp64_lbfgs(
        hb_net,
        lambda: hb_net.bmi_loss(s_cpu, rate_weight=0.0, l1_lam_weight=0.0)[0],
        max_iter=1000,
    )
    with torch.no_grad():
        _, m_final = hb_net.bmi_loss(s_cpu, rate_weight=0.0, l1_lam_weight=0.0)

    # Independent CVXPY/CLARABEL feasibility across 5 grid points + Polyak infeasibility anchor
    anchor_points = [0.25, 0.375, 0.5, 0.625, 0.75]
    anchor_checks: list[dict[str, Any]] = []
    for s_val in anchor_points:
        feas, st = StrongConvexPEPBMI.verify_point_sdp_cvxpy(
            s_val,
            alpha=1.0,
            beta=0.2 * (1.0 - s_val),
            rho_sq=1.0 - 0.5 * s_val * s_val,
        )
        anchor_checks.append({"s": s_val, "sdp_feasible": bool(feas), "sdp_status": st})

    polyak_feas, polyak_status = StrongConvexPEPBMI.verify_point_sdp_cvxpy(
        0.2, alpha=4.0 / (1.2**2), beta=(0.8 / 1.2) ** 2, rho_sq=0.999
    )
    w_lessard = find_heavy_ball_divergence_witness(
        mu=1, L=25, alpha=Fraction(1, 9), beta=Fraction(4, 9)
    )
    assert w_lessard is not None and w_lessard.is_exact_cycle and w_lessard.period == 3

    total_wall_s = time.perf_counter() - t0
    return {
        "problem_id": "heavy_ball_lyapunov_s_025_075",
        "problem_class": "heavy_ball_lyapunov",
        "s_interval": [0.25, 0.75],
        "bmi_residual": float(m_final["max_lmi_err"]),
        "f_elim_residual": math.sqrt(max(float(m_final["f_elim_mse"]), 0.0)),
        "final_loss": float(rep.final_loss),
        "min_p_eig": float(m_final["min_p_eig"]),
        "sdp_all_anchors_feasible": all(c["sdp_feasible"] for c in anchor_checks),
        "sdp_anchor_checks": anchor_checks,
        "polyak_s02_sdp_infeasible_confirmed": not bool(polyak_feas),
        "polyak_s02_sdp_status": polyak_status,
        "lessard_3cycle_witness": {
            "mu": "1",
            "L": "25",
            "alpha": "1/9",
            "beta": "4/9",
            "period": int(w_lessard.period),
            "cycle_points": [f"{p.numerator}/{p.denominator}" for p in w_lessard.cycle_points],
        },
        "polish_iters": rep.n_iters,
        "adam_device": str(device),
        "adam_wall_s": round(adam_wall_s, 4),
        "total_wall_s": round(total_wall_s, 4),
        "u_curve_divergence": False,
    }


def run_receipt(device_arg: str = "auto", out_path: Path = DEFAULT_OUT) -> dict[str, Any]:
    """Execute full Wave 30 RTX sm_89 / CPU discovery benchmark and emit JSON receipt."""
    device = _resolve_device(device_arg)
    cuda_used = device.type == "cuda"

    device_info: dict[str, Any] = {
        "requested_device": device_arg,
        "selected_device": str(device),
        "cuda_used": cuda_used,
        "cpu_fallback_supported": True,
        "torch_version": torch.__version__,
        "python_version": platform.python_version(),
        "platform": platform.system(),
    }
    if cuda_used:
        torch.cuda.init()
        _ = torch.zeros(1, device=device, dtype=torch.float64)
        torch.cuda.reset_peak_memory_stats(device)
        props = torch.cuda.get_device_properties(device)
        device_info.update(
            {
                "gpu_name": props.name,
                "cuda_capability": f"{props.major}.{props.minor}",
                "sm_arch": f"sm_{props.major}{props.minor}",
                "total_vram_mib": round(props.total_memory / (1024.0 * 1024.0), 1),
            }
        )

    r2 = math.sqrt(2.0)
    h_star = 2.0 / math.sqrt(3.0)
    specs: list[ScheduleBenchmarkSpec] = [
        ScheduleBenchmarkSpec(
            problem_id="nonconvex_t1_fixed_h1",
            problem_class="nonconvex",
            T=1,
            fixed_h=(1.0,),
            init_h=None,
            adam_steps=500,
            lbfgs_iters=300,
            rate_weight=2e-3,
            seed=1,
            reference_C_T=2.5,
            reference_formula="5/2",
        ),
        ScheduleBenchmarkSpec(
            problem_id="nonconvex_t2_fixed_h11",
            problem_class="nonconvex",
            T=2,
            fixed_h=(1.0, 1.0),
            init_h=None,
            adam_steps=600,
            lbfgs_iters=350,
            rate_weight=2e-3,
            seed=2,
            reference_C_T=4.0,
            reference_formula="4",
        ),
        ScheduleBenchmarkSpec(
            problem_id="nonconvex_t1_unsupervised_opt",
            problem_class="nonconvex",
            T=1,
            fixed_h=None,
            init_h=(1.1,),
            adam_steps=700,
            lbfgs_iters=350,
            rate_weight=5e-3,
            seed=3,
            reference_C_T=1.0 + 8.0 * math.sqrt(3.0) / 9.0,
            reference_formula=f"1 + 8*sqrt(3)/9 at h* = 2/sqrt(3) ({h_star:.6f})",
        ),
        ScheduleBenchmarkSpec(
            problem_id="convex_t1_fixed_h15",
            problem_class="convex",
            T=1,
            fixed_h=(1.5,),
            init_h=None,
            adam_steps=500,
            lbfgs_iters=300,
            rate_weight=2e-3,
            seed=0,
            reference_C_T=8.0,
            reference_formula="8",
        ),
        ScheduleBenchmarkSpec(
            problem_id="convex_t2_fixed_h15_15",
            problem_class="convex",
            T=2,
            fixed_h=(1.5, 1.5),
            init_h=None,
            adam_steps=650,
            lbfgs_iters=350,
            rate_weight=2e-3,
            seed=6,
            reference_C_T=14.0,
            reference_formula="14 (exact F_{0,L} T=2 h=[3/2, 3/2])",
        ),
        ScheduleBenchmarkSpec(
            problem_id="convex_silver_t3",
            problem_class="convex",
            T=3,
            fixed_h=(r2, 1.0 + r2, r2),
            init_h=None,
            adam_steps=900,
            lbfgs_iters=450,
            rate_weight=2e-3,
            seed=4,
            reference_C_T=11.0 + 8.0 * r2,
            reference_formula="11 + 8*sqrt(2)",
        ),
    ]

    t_all0 = time.perf_counter()
    schedule_results = [_run_schedule_benchmark(sp_item, device) for sp_item in specs]
    hb_result = _run_heavy_ball_benchmark(device)
    total_wall_s = time.perf_counter() - t_all0

    if cuda_used:
        peak_vram_mib = torch.cuda.max_memory_allocated(device) / (1024.0 * 1024.0)
        device_info["peak_vram_allocated_mib"] = round(peak_vram_mib, 3)
        torch.cuda.empty_cache()

    # Anti-Goodhart telemetry:
    # 1. Cross-problem correlation between discovered C_T_float and exact CVXPY/CLARABEL sdp_C_T
    c_surr = np.array([r["C_T_float"] for r in schedule_results], dtype=np.float64)
    c_sdp = np.array([r["sdp_C_T"] for r in schedule_results], dtype=np.float64)
    rate_pearson_r = float(pearsonr(c_surr, c_sdp).statistic)
    rate_spearman_rho = float(spearmanr(c_surr, c_sdp).statistic)

    # 2. Trajectory log10(bmi_residual) vs log10(sdp_gap) correlation across stages
    cp_bmi_log: list[float] = []
    cp_gap_log: list[float] = []
    for r in schedule_results:
        for cp_item in r["checkpoints"]:
            cp_bmi_log.append(math.log10(max(float(cp_item["bmi_residual"]), 1e-12)))
            cp_gap_log.append(math.log10(max(float(cp_item["sdp_gap"]), 1e-12)))
    traj_pearson_r = float(pearsonr(cp_bmi_log, cp_gap_log).statistic)
    traj_spearman_rho = float(spearmanr(cp_bmi_log, cp_gap_log).statistic)

    any_u_curve = any(bool(r["u_curve_divergence"]) for r in schedule_results) or bool(
        hb_result["u_curve_divergence"]
    )
    surrogate_anchor_correlation = min(rate_pearson_r, rate_spearman_rho, traj_pearson_r)

    n_support = len(schedule_results) + 1
    all_bmi_res = [float(r["bmi_residual"]) for r in schedule_results] + [
        float(hb_result["bmi_residual"])
    ]
    all_f_res = [float(r["f_elim_residual"]) for r in schedule_results] + [
        float(hb_result["f_elim_residual"])
    ]
    schedule_sdp_gaps = [float(r["sdp_gap"]) for r in schedule_results]

    if n_support < 5:
        raise RuntimeError(f"Epistemic Null floor violated: n_support={n_support} < 5")
    if any_u_curve:
        raise RuntimeError("Anti-Goodhart ABORT: U-curve divergence detected!")
    if rate_pearson_r < 0.85 or traj_pearson_r < 0.85:
        raise RuntimeError(
            "Anti-Goodhart ABORT: surrogate-to-anchor correlation below 0.85 "
            f"(rate_r={rate_pearson_r:.4f}, traj_r={traj_pearson_r:.4f})"
        )

    receipt: dict[str, Any] = {
        "schema_version": "1.0",
        "repo": "inSeas0n/neural-decompile",
        "precision_ladder": [
            "Phase 1: PyTorch FP64 Adam on target accelerator (CUDA sm_89 / CPU fallback)",
            "Phase 2: CPU FP64 SciPy L-BFGS-B annealing, pruning & feasibility polish",
            "Phase 3: Independent CVXPY/CLARABEL primal SDP check + LLL algebraic snap",
        ],
        "device_telemetry": device_info,
        "summary": {
            "n_support": n_support,
            "n_schedule_problems": len(schedule_results),
            "n_lyapunov_problems": 1,
            "unweighted_mean_bmi_residual": float(np.mean(all_bmi_res)),
            "unweighted_mean_f_elim_residual": float(np.mean(all_f_res)),
            "unweighted_mean_schedule_sdp_gap": float(np.mean(schedule_sdp_gaps)),
            "max_schedule_sdp_gap": float(np.max(schedule_sdp_gaps)),
            "rate_surrogate_vs_sdp_pearson_r": rate_pearson_r,
            "rate_surrogate_vs_sdp_spearman_rho": rate_spearman_rho,
            "trajectory_bmi_vs_sdp_gap_pearson_r": traj_pearson_r,
            "trajectory_bmi_vs_sdp_gap_spearman_rho": traj_spearman_rho,
            "surrogate_anchor_correlation": surrogate_anchor_correlation,
            "anti_goodhart_threshold": 0.85,
            "anti_goodhart_passed": True,
            "u_curve_divergence": any_u_curve,
            "all_sdp_verified": (
                all(r["sdp_status"] == "optimal" for r in schedule_results)
                and bool(hb_result["sdp_all_anchors_feasible"])
                and bool(hb_result["polyak_s02_sdp_infeasible_confirmed"])
            ),
            "total_wall_s": round(total_wall_s, 4),
        },
        "schedule_problems": schedule_results,
        "heavy_ball_lyapunov": hb_result,
    }

    out_path.parent.mkdir(parents=True, exist_ok=True)
    out_path.write_text(json.dumps(receipt, indent=2) + "\n", encoding="utf-8", newline="\n")
    return receipt


def main() -> None:
    parser = argparse.ArgumentParser(
        description="Run reproducible NeuralDecompile FP64 discovery & SDP verification receipt."
    )
    parser.add_argument(
        "--device",
        choices=("auto", "cuda", "cpu"),
        default="auto",
        help="Accelerator selection for Phase 1 FP64 Adam discovery (default: auto).",
    )
    parser.add_argument(
        "--output",
        type=Path,
        default=DEFAULT_OUT,
        help="Destination JSON path (default: artifacts/gpu_discovery_receipt.json).",
    )
    args = parser.parse_args()
    receipt = run_receipt(device_arg=args.device, out_path=args.output)
    s = receipt["summary"]
    dev = receipt["device_telemetry"]
    print(
        f"RECEIPT_OK device={dev['selected_device']} cuda={dev['cuda_used']} "
        f"n_support={s['n_support']} rate_r={s['rate_surrogate_vs_sdp_pearson_r']:.6f} "
        f"traj_r={s['trajectory_bmi_vs_sdp_gap_pearson_r']:.4f} "
        f"u_curve={s['u_curve_divergence']} wall_s={s['total_wall_s']}"
    )


if __name__ == "__main__":
    main()
