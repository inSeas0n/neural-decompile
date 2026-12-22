"""Hardware-optimal 3-tier precision ladder: CPU FP64 L-BFGS & exact-oracle mpmath polish."""

from __future__ import annotations

import math
import time
from collections.abc import Callable, Sequence
from dataclasses import dataclass
from typing import Any, Literal

import mpmath as mp
import numpy as np
import torch
from scipy.optimize import minimize
from torch import nn

type MpFloat = Any

MPMATH_GN_MAX_PARAMS = 40
MPMATH_LBFGS_MAX_PARAMS = 500


@dataclass(frozen=True)
class PolishReport:
    """Diagnostics emitted by Tier-2 FP64 or Tier-3 arbitrary-precision polishing."""

    tier: Literal["fp64_lbfgs", "mpmath_50"]
    success: bool
    initial_loss: float
    final_loss: float
    sigma_est: float
    n_params: int
    n_iters: int
    elapsed_s: float
    message: str = ""


def _pack_params(params: list[torch.nn.Parameter]) -> np.ndarray:
    return np.concatenate([p.detach().cpu().numpy().astype(np.float64).ravel() for p in params])


def _unpack_params(flat: np.ndarray, params: list[torch.nn.Parameter]) -> None:
    offset = 0
    with torch.no_grad():
        for p in params:
            numel = p.numel()
            chunk = flat[offset : offset + numel].reshape(p.shape)
            p.copy_(torch.from_numpy(chunk).to(device=p.device, dtype=p.dtype))
            offset += numel


def polish_fp64_lbfgs(
    model: nn.Module,
    loss_fn: Callable[[], torch.Tensor],
    max_iter: int = 300,
    tol: float = 1e-14,
    max_cor: int = 30,
) -> PolishReport:
    """Polish a pruned circuit in CPU float64 with zero weight decay via SciPy L-BFGS-B.

    Moves `model` to CPU `torch.float64` in place to avoid Ada `sm_89` 1:64 FP64 bottlenecks.
    """
    model.to(device="cpu", dtype=torch.float64)
    params = [p for p in model.parameters() if p.requires_grad]
    if not params:
        raise ValueError("model has no trainable parameters to polish")

    theta0 = _pack_params(params)
    n_params = int(theta0.size)

    def _eval_loss_and_grad(flat: np.ndarray) -> tuple[float, np.ndarray]:
        _unpack_params(flat, params)
        for p in params:
            if p.grad is not None:
                p.grad.zero_()
        loss_t = loss_fn()
        if loss_t.dtype != torch.float64:
            loss_t = loss_t.to(dtype=torch.float64)
        loss_t.backward()
        grads = [
            (
                p.grad.detach().cpu().numpy().astype(np.float64).ravel()
                if p.grad is not None
                else np.zeros(p.numel(), dtype=np.float64)
            )
            for p in params
        ]
        return float(loss_t.detach().item()), np.concatenate(grads)

    t0 = time.perf_counter()
    init_loss, _ = _eval_loss_and_grad(theta0)
    res = minimize(
        _eval_loss_and_grad,
        theta0,
        method="L-BFGS-B",
        jac=True,
        options={
            "ftol": 0.0,
            "gtol": tol,
            "maxiter": max_iter,
            "maxfun": max_iter * 5,
            "maxcor": max_cor,
        },
    )
    elapsed = time.perf_counter() - t0
    _unpack_params(res.x, params)
    final_loss = float(res.fun)
    sigma_est = max(math.sqrt(max(final_loss, 0.0)), 1e-15)
    return PolishReport(
        tier="fp64_lbfgs",
        success=bool(res.success or final_loss <= tol * tol),
        initial_loss=init_loss,
        final_loss=final_loss,
        sigma_est=sigma_est,
        n_params=n_params,
        n_iters=int(res.nit),
        elapsed_s=elapsed,
        message=str(res.message),
    )


def _mp_dot(a: Sequence[MpFloat], b: Sequence[MpFloat]) -> MpFloat:
    acc = mp.mpf(0)
    for x, y in zip(a, b, strict=True):
        acc += x * y
    return acc


def _mp_polish_lbfgs(
    residual_fn: Callable[[list[MpFloat]], list[MpFloat]],
    x0: list[MpFloat],
    dps: int,
    max_iter: int,
    tol: float,
    history: int = 12,
) -> tuple[list[MpFloat], float, float, int, bool, str]:
    """O(P) two-loop L-BFGS in arbitrary-precision mpmath for 40 < P <= 500."""
    p = len(x0)
    x = list(x0)
    h = mp.mpf(10) ** (-(dps // 3))

    def _loss_and_grad(vec: list[MpFloat]) -> tuple[MpFloat, list[MpFloat]]:
        r0 = residual_fn(vec)
        loss = mp.mpf("0.5") * _mp_dot(r0, r0)
        grad: list[MpFloat] = []
        for j in range(p):
            xp = list(vec)
            xm = list(vec)
            xp[j] += h
            xm[j] -= h
            rp = residual_fn(xp)
            rm = residual_fn(xm)
            dr = [(a - b) / (2 * h) for a, b in zip(rp, rm, strict=True)]
            grad.append(_mp_dot(r0, dr))
        return loss, grad

    loss, grad = _loss_and_grad(x)
    init_loss = float(loss)
    s_hist: list[list[MpFloat]] = []
    y_hist: list[list[MpFloat]] = []
    tol_mp = mp.mpf(tol)
    iters = 0

    for it in range(1, max_iter + 1):
        iters = it
        if mp.sqrt(_mp_dot(grad, grad)) <= tol_mp or loss <= tol_mp * tol_mp:
            return x, init_loss, float(loss), iters, True, "converged"
        q = list(grad)
        alphas: list[MpFloat] = []
        for s_k, y_k in zip(reversed(s_hist), reversed(y_hist), strict=True):
            rho = mp.mpf(1) / _mp_dot(y_k, s_k)
            alpha = rho * _mp_dot(s_k, q)
            alphas.append(alpha)
            q = [qi - alpha * yi for qi, yi in zip(q, y_k, strict=True)]
        if s_hist:
            sy = _mp_dot(s_hist[-1], y_hist[-1])
            yy = _mp_dot(y_hist[-1], y_hist[-1])
            gamma = sy / yy if yy > 0 else mp.mpf(1)
        else:
            gamma = mp.mpf(1)
        r = [gamma * qi for qi in q]
        for s_k, y_k, alpha in zip(s_hist, y_hist, reversed(alphas), strict=True):
            rho = mp.mpf(1) / _mp_dot(y_k, s_k)
            beta = rho * _mp_dot(y_k, r)
            r = [ri + s_i * (alpha - beta) for ri, s_i in zip(r, s_k, strict=True)]
        direction = [-ri for ri in r]
        g_dot_d = _mp_dot(grad, direction)
        if g_dot_d >= 0:
            direction = [-gi for gi in grad]
            g_dot_d = _mp_dot(grad, direction)

        step = mp.mpf(1)
        accepted = False
        new_x = x
        new_loss = loss
        for _ in range(25):
            cand = [xi + step * di for xi, di in zip(x, direction, strict=True)]
            rc = residual_fn(cand)
            lc = mp.mpf("0.5") * _mp_dot(rc, rc)
            if lc <= loss + mp.mpf("1e-4") * step * g_dot_d:
                new_x = cand
                new_loss = lc
                accepted = True
                break
            step *= mp.mpf("0.5")
        if not accepted:
            return x, init_loss, float(loss), iters, False, "line_search_failed"

        _, new_grad = _loss_and_grad(new_x)
        s_vec = [a - b for a, b in zip(new_x, x, strict=True)]
        y_vec = [a - b for a, b in zip(new_grad, grad, strict=True)]
        if _mp_dot(s_vec, y_vec) > mp.mpf("1e-45"):
            s_hist.append(s_vec)
            y_hist.append(y_vec)
            if len(s_hist) > history:
                s_hist.pop(0)
                y_hist.pop(0)
        x, loss, grad = new_x, new_loss, new_grad

    return x, init_loss, float(loss), iters, bool(loss <= tol_mp), "max_iter_reached"


def polish_mpmath_gn(
    residual_fn: Callable[[list[MpFloat]], list[MpFloat]],
    params_init: Sequence[float | MpFloat],
    dps: int = 50,
    max_iter: int = 12,
    exact_oracle: bool = False,
    method: Literal["auto", "gn", "lbfgs"] = "auto",
    damping: float = 1e-20,
    tol: float = 1e-40,
) -> tuple[list[MpFloat], PolishReport]:
    """Tier-3 arbitrary-precision Gauss-Newton / L-BFGS strictly on exact symbolic/rational oracles.

    Enforces `exact_oracle=True` and hard cap `P <= 40` for dense `mp.lu_solve` Gauss-Newton,
    switching to O(P) `mpmath` L-BFGS for `40 < P <= 500`.
    """
    if not exact_oracle:
        raise ValueError(
            "polish_mpmath_gn requires exact_oracle=True; arbitrary-precision polish on "
            "float64-truncated datasets cannot improve beyond 15.9 digits"
        )
    p = len(params_init)
    if p == 0:
        raise ValueError("params_init must be non-empty")
    if method == "gn" and p > MPMATH_GN_MAX_PARAMS:
        raise ValueError(
            f"Dense mpmath Gauss-Newton is capped at P <= {MPMATH_GN_MAX_PARAMS} "
            f"(got P={p}); use method='lbfgs' for 40 < P <= {MPMATH_LBFGS_MAX_PARAMS} "
            "or a compiled Rust backend"
        )
    if p > MPMATH_LBFGS_MAX_PARAMS:
        raise ValueError(
            f"Pure-Python mpmath polish is capped at P <= {MPMATH_LBFGS_MAX_PARAMS} "
            f"(got P={p}); use a compiled Rust backend"
        )

    use_lbfgs = method == "lbfgs" or (method == "auto" and p > MPMATH_GN_MAX_PARAMS)
    t0 = time.perf_counter()

    with mp.workdps(dps):
        x = [v if isinstance(v, mp.mpf) else mp.mpf(repr(float(v))) for v in params_init]
        if use_lbfgs:
            x_out, init_loss, final_loss, iters, ok, msg = _mp_polish_lbfgs(
                residual_fn, x, dps=dps, max_iter=max_iter, tol=tol
            )
            elapsed = time.perf_counter() - t0
            sigma_est = max(math.sqrt(max(2.0 * final_loss, 0.0)), 10.0 ** (-(dps - 2)))
            return x_out, PolishReport(
                tier="mpmath_50",
                success=ok,
                initial_loss=init_loss,
                final_loss=final_loss,
                sigma_est=sigma_est,
                n_params=p,
                n_iters=iters,
                elapsed_s=elapsed,
                message=f"mpmath_lbfgs:{msg}",
            )

        h = mp.mpf(10) ** (-(dps // 3))
        lam = mp.mpf(damping)
        tol_mp = mp.mpf(tol)

        r = residual_fn(x)
        m = len(r)
        loss = mp.mpf("0.5") * _mp_dot(r, r)
        init_loss = float(loss)
        iters = 0
        ok = False
        msg = "max_iter_reached"

        for it in range(1, max_iter + 1):
            iters = it
            rms = mp.sqrt(2 * loss / max(m, 1))
            if rms <= tol_mp:
                ok = True
                msg = "converged"
                break
            # Build m x p Jacobian via central finite differences at dps precision
            J_cols: list[list[MpFloat]] = []
            for j in range(p):
                xp = list(x)
                xm = list(x)
                xp[j] += h
                xm[j] -= h
                rp = residual_fn(xp)
                rm = residual_fn(xm)
                J_cols.append([(a - b) / (2 * h) for a, b in zip(rp, rm, strict=True)])

            # Normal equations (J^T J + lam I) delta = -J^T r
            H_mat = mp.matrix(p, p)
            g_vec = mp.matrix(p, 1)
            for i in range(p):
                g_vec[i, 0] = -_mp_dot(J_cols[i], r)
                for j in range(i, p):
                    val = _mp_dot(J_cols[i], J_cols[j])
                    if i == j:
                        val += lam
                    H_mat[i, j] = val
                    H_mat[j, i] = val

            try:
                delta = mp.lu_solve(H_mat, g_vec)
            except ZeroDivisionError:
                lam *= mp.mpf(100)
                continue

            x_cand = [x[i] + delta[i, 0] for i in range(p)]
            r_cand = residual_fn(x_cand)
            loss_cand = mp.mpf("0.5") * _mp_dot(r_cand, r_cand)
            if loss_cand < loss:
                x, r, loss = x_cand, r_cand, loss_cand
                lam = max(lam * mp.mpf("0.1"), mp.mpf(10) ** (-dps))
                if mp.sqrt(2 * loss / max(m, 1)) <= tol_mp:
                    ok = True
                    msg = "converged"
                    break
            else:
                lam *= mp.mpf(10)

        elapsed = time.perf_counter() - t0
        final_loss = float(loss)
        sigma_est = max(math.sqrt(max(2.0 * final_loss / max(m, 1), 0.0)), 10.0 ** (-(dps - 2)))
        return x, PolishReport(
            tier="mpmath_50",
            success=ok,
            initial_loss=init_loss,
            final_loss=final_loss,
            sigma_est=sigma_est,
            n_params=p,
            n_iters=iters,
            elapsed_s=elapsed,
            message=f"mpmath_gn:{msg}",
        )
