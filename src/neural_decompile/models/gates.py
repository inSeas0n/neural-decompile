"""Structured Hard-Concrete L0 gates, variational nuclear-norm WD, SLT/LLC monitor & SPD pruning."""

from __future__ import annotations

import math
from collections.abc import Callable
from dataclasses import dataclass
from typing import Any

import torch
from torch import Tensor, nn


class HardConcreteOperatorGate(nn.Module):
    """Structured Hard-Concrete L0 gate over operators or channels (Louizos et al. 2018)."""

    frozen_mask: Tensor

    def __init__(
        self,
        num_gates: int,
        beta: float = 2.0 / 3.0,
        gamma: float = -0.1,
        zeta: float = 1.1,
        init_logit: float = 2.0,
    ) -> None:
        super().__init__()
        if num_gates <= 0:
            raise ValueError("num_gates must be positive")
        self.num_gates = num_gates
        self.beta = float(beta)
        self.gamma = float(gamma)
        self.zeta = float(zeta)
        self.log_alpha = nn.Parameter(torch.full((num_gates,), float(init_logit)))
        self.register_buffer("frozen_mask", torch.ones(num_gates))
        self.is_frozen: bool = False

    def _stretched_sigmoid(self, s: Tensor) -> Tensor:
        s_bar = s * (self.zeta - self.gamma) + self.gamma
        return s_bar.clamp(0.0, 1.0)

    def deterministic_gates(self) -> Tensor:
        """Expected deterministic gate values used during eval and importance ranking."""
        if self.is_frozen:
            return self.frozen_mask.to(dtype=self.log_alpha.dtype, device=self.log_alpha.device)
        return self._stretched_sigmoid(torch.sigmoid(self.log_alpha))

    def forward(self) -> Tensor:
        if self.is_frozen:
            return self.frozen_mask.to(dtype=self.log_alpha.dtype, device=self.log_alpha.device)
        if self.training:
            u = torch.empty_like(self.log_alpha).uniform_(1e-6, 1.0 - 1e-6)
            s = torch.sigmoid((torch.log(u) - torch.log1p(-u) + self.log_alpha) / self.beta)
            return self._stretched_sigmoid(s)
        return self.deterministic_gates()

    def expected_l0(self) -> Tensor:
        """Differentiable expected number of open gates E[||g||_0]."""
        if self.is_frozen:
            return self.frozen_mask.sum().to(dtype=self.log_alpha.dtype)
        offset = self.beta * math.log(-self.gamma / self.zeta)
        return torch.sigmoid(self.log_alpha - offset).sum()

    def freeze_mask(self, mask: Tensor) -> None:
        """Lock binary hard mask for Phase-2 pruned polishing."""
        if mask.shape != (self.num_gates,):
            raise ValueError(f"Expected mask shape {(self.num_gates,)}, got {tuple(mask.shape)}")
        self.frozen_mask.copy_(
            mask.detach().to(device=self.frozen_mask.device, dtype=self.frozen_mask.dtype)
        )
        self.is_frozen = True
        self.log_alpha.requires_grad_(False)

    def unfreeze(self) -> None:
        self.is_frozen = False
        self.log_alpha.requires_grad_(True)


def variational_nuclear_wd_loss(model: nn.Module, weight_decay: float = 1e-4) -> Tensor:
    """Variational nuclear-norm weight decay forbidding border-rank divergence."""
    device = next((p.device for p in model.parameters()), torch.device("cpu"))
    dtype = next((p.dtype for p in model.parameters()), torch.float32)
    total = torch.zeros((), device=device, dtype=dtype)
    if weight_decay <= 0.0:
        return total
    for name, param in model.named_parameters():
        if not param.requires_grad:
            continue
        if "log_alpha" in name or name.endswith("bias"):
            continue
        total = total + (param * param).sum()
    return float(weight_decay) * total


@dataclass(frozen=True)
class GrokkingMetrics:
    """Phase-transition telemetry combining validation loss, LLC estimate, and effective rank."""

    step: int
    train_loss: float
    val_loss: float
    llc_est: float
    effective_rank: float
    ready_for_phase2: bool


class GrokkingMonitor:
    """Tracks SLT Local Learning Coefficient (LLC) and effective rank for Phase-1 -> Phase-2."""

    def __init__(
        self,
        val_tol: float = 1e-4,
        erank_rel_tol: float = 0.05,
        patience: int = 3,
    ) -> None:
        self.val_tol = float(val_tol)
        self.erank_rel_tol = float(erank_rel_tol)
        self.patience = int(patience)
        self.history: list[GrokkingMetrics] = []
        self._stable_streak = 0

    @staticmethod
    def effective_rank(mat: Tensor, eps: float = 1e-12) -> float:
        """Roy-Vetterli spectral entropy effective rank exp(-sum p_i log p_i)."""
        if mat.ndim < 2:
            return 1.0
        m2d = mat.detach().to(dtype=torch.float64).reshape(mat.shape[0], -1)
        svals = torch.linalg.svdvals(m2d)
        s_sum = float(svals.sum().item())
        if s_sum <= eps:
            return 0.0
        p = svals / s_sum
        p = p[p > eps]
        entropy = float(-(p * torch.log(p)).sum().item())
        return float(math.exp(entropy))

    @staticmethod
    def estimate_llc_sgld(
        model: nn.Module,
        loss_fn: Callable[[], Tensor],
        sgld_steps: int = 30,
        step_size: float = 1e-4,
        localization: float = 1.0,
        inv_temp: float = 10.0,
    ) -> float:
        """Lightweight SGLD estimator of Watanabe's Local Learning Coefficient (LLC)."""
        params = [p for p in model.parameters() if p.requires_grad]
        if not params:
            return 0.0
        orig = [p.detach().clone() for p in params]
        was_training = model.training
        model.eval()
        try:
            with torch.no_grad():
                base_loss = float(loss_fn().detach().item())
            losses: list[float] = []
            noise_scale = math.sqrt(max(step_size, 1e-12))
            for _ in range(sgld_steps):
                for p in params:
                    if p.grad is not None:
                        p.grad.zero_()
                loss_t = loss_fn()
                loss_val = float(loss_t.detach().item())
                losses.append(loss_val)
                loss_t.backward()
                with torch.no_grad():
                    for p, p0 in zip(params, orig, strict=True):
                        grad = p.grad if p.grad is not None else torch.zeros_like(p)
                        drift = -0.5 * step_size * (inv_temp * grad + localization * (p - p0))
                        p.add_(drift + noise_scale * torch.randn_like(p))
            mean_loss = sum(losses) / max(len(losses), 1)
            return float(max(inv_temp * (mean_loss - base_loss), 0.0))
        finally:
            with torch.no_grad():
                for p, p0 in zip(params, orig, strict=True):
                    p.copy_(p0)
                    if p.grad is not None:
                        p.grad.zero_()
            model.train(was_training)

    def update(
        self,
        step: int,
        train_loss: float,
        val_loss: float,
        llc_est: float,
        effective_rank: float,
    ) -> GrokkingMetrics:
        ready = False
        if self.history:
            prev = self.history[-1]
            erank_rel = abs(effective_rank - prev.effective_rank) / max(prev.effective_rank, 1e-8)
            if val_loss <= self.val_tol and erank_rel <= self.erank_rel_tol:
                self._stable_streak += 1
            else:
                self._stable_streak = 0
            ready = self._stable_streak >= self.patience
        elif val_loss <= self.val_tol and self.patience <= 1:
            ready = True

        m = GrokkingMetrics(
            step=step,
            train_loss=float(train_loss),
            val_loss=float(val_loss),
            llc_est=float(llc_est),
            effective_rank=float(effective_rank),
            ready_for_phase2=ready,
        )
        self.history.append(m)
        return m


def spd_causal_prune(
    model: nn.Module,
    val_loss_fn: Callable[[], Tensor],
    eps_val: float = 1e-5,
    gate_threshold: float = 0.1,
) -> dict[str, Any]:
    """Causal SPD-style greedy gate ablation preserving validation faithfulness <= eps_val."""
    was_training = model.training
    model.eval()
    gates: list[tuple[str, HardConcreteOperatorGate]] = [
        (name, mod)
        for name, mod in model.named_modules()
        if isinstance(mod, HardConcreteOperatorGate)
    ]

    with torch.no_grad():
        base_loss = float(val_loss_fn().detach().item())

    # Rank gates by deterministic magnitude before snapping to binary masks.
    candidates: list[tuple[float, str, int]] = []
    det_vals: dict[str, Tensor] = {}
    for name, g in gates:
        vals = g.deterministic_gates().detach().clone()
        det_vals[name] = vals
        for idx in range(g.num_gates):
            candidates.append((float(vals[idx].item()), name, idx))

    # Measure all-open binary baseline so 0.96->1.0 gate snapping never blocks dead pruning.
    masks: dict[str, Tensor] = {}
    for name, g in gates:
        ones = torch.ones(g.num_gates, device=g.frozen_mask.device, dtype=g.frozen_mask.dtype)
        masks[name] = ones
        g.freeze_mask(ones)
    with torch.no_grad():
        binary_base_loss = float(val_loss_fn().detach().item())

    # Try thresholded binary mask first; fall back to all-open if threshold drops active gate.
    thresh_masks: dict[str, Tensor] = {}
    for name, g in gates:
        vals = det_vals[name]
        mask = (vals > gate_threshold).to(dtype=g.frozen_mask.dtype)
        if float(mask.sum().item()) == 0.0:
            mask[int(torch.argmax(vals).item())] = 1.0
        thresh_masks[name] = mask
        g.freeze_mask(mask)
    with torch.no_grad():
        curr_loss = float(val_loss_fn().detach().item())
    if curr_loss - binary_base_loss <= eps_val:
        masks = thresh_masks
    else:
        for name, g in gates:
            g.freeze_mask(masks[name])
        curr_loss = binary_base_loss

    # Greedily ablate remaining open gates in ascending deterministic magnitude order.
    candidates.sort(key=lambda t: t[0])
    gate_map = dict(gates)
    for _, name, idx in candidates:
        mask = masks[name]
        if float(mask[idx].item()) == 0.0:
            continue
        trial = mask.clone()
        trial[idx] = 0.0
        gate_map[name].freeze_mask(trial)
        with torch.no_grad():
            trial_loss = float(val_loss_fn().detach().item())
        if trial_loss - binary_base_loss <= eps_val:
            masks[name] = trial
            curr_loss = trial_loss
        else:
            gate_map[name].freeze_mask(mask)

    kept = sum(int(m.sum().item()) for m in masks.values())
    total = sum(g.num_gates for _, g in gates)
    active_params = sum(p.numel() for p in model.parameters() if p.requires_grad)
    model.train(was_training)
    return {
        "base_loss": base_loss,
        "pruned_loss": curr_loss,
        "kept_gates": kept,
        "pruned_gates": total - kept,
        "total_gates": total,
        "active_params": active_params,
    }
