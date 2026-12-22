"""Regime A: Algebraic Bilinear Transformer (ABT) — zero LayerNorm/Softmax/ReLU/hardcoded ops."""

from __future__ import annotations

from collections.abc import Sequence
from typing import Literal

import torch
from torch import Tensor, nn

from neural_decompile.models.gates import HardConcreteOperatorGate


class AlgebraicBilinearMLP(nn.Module):
    """Pearce asymmetric bilinear MLP: y = W_out ((W_1 x) * (W_2 x)), avoiding Comon penalty."""

    def __init__(
        self,
        d_in: int,
        d_hidden: int,
        d_out: int,
        bias: bool = False,
        use_gate: bool = False,
    ) -> None:
        super().__init__()
        self.d_in = d_in
        self.d_hidden = d_hidden
        self.d_out = d_out
        self.has_bias = bias
        self.w1 = nn.Linear(d_in, d_hidden, bias=bias)
        self.w2 = nn.Linear(d_in, d_hidden, bias=bias)
        self.w_out = nn.Linear(d_hidden, d_out, bias=bias)
        self.gate = HardConcreteOperatorGate(d_hidden) if use_gate else None

    def forward(self, x: Tensor) -> Tensor:
        h = self.w1(x) * self.w2(x)
        if self.gate is not None:
            h = h * self.gate()
        return self.w_out(h)

    def _effective_w_out(self) -> Tensor:
        w = self.w_out.weight
        if self.gate is not None:
            w = w * self.gate().unsqueeze(0)
        return w

    def contract_interaction_tensor(self) -> Tensor:
        """Exact gauge-invariant symmetric 3-tensor B_{a,j,k} = 0.5 sum_h W_out[a,h](W1*W2+sym)."""
        if self.has_bias:
            raise ValueError("contract_interaction_tensor requires homogeneous layer (bias=False)")
        w1 = self.w1.weight
        w2 = self.w2.weight
        wo = self._effective_w_out()
        b_raw = torch.einsum("ah,hj,hk->ajk", wo, w1, w2)
        return 0.5 * (b_raw + b_raw.transpose(-1, -2))

    def contract_quadratic_form(self, readout_vec: Tensor | None = None) -> Tensor:
        """Exact gauge-invariant symmetric interaction matrix Q_u in R^{d_in x d_in}.

        Annihilates all neuron permutation and continuous scaling gauges identically.
        """
        if self.has_bias:
            raise ValueError("contract_quadratic_form requires homogeneous layer (bias=False)")
        wo = self._effective_w_out()
        if readout_vec is None:
            if self.d_out != 1:
                raise ValueError("readout_vec is required when d_out > 1")
            c = wo[0]
        else:
            if readout_vec.shape != (self.d_out,):
                raise ValueError(f"readout_vec must have shape {(self.d_out,)}")
            c = readout_vec @ wo
        w1 = self.w1.weight
        w2 = self.w2.weight
        q_raw = w1.T @ (c.unsqueeze(1) * w2)
        return 0.5 * (q_raw + q_raw.T)


class GumbelSinkhornRouting(nn.Module):
    """Temperature-annealed Sinkhorn doubly-stochastic routing -> exact P as tau -> 0."""

    def __init__(self, n_iters: int = 12, tau: float = 1.0, eps: float = 1e-12) -> None:
        super().__init__()
        self.n_iters = int(n_iters)
        self.tau = float(tau)
        self.eps = float(eps)

    def forward(self, logits: Tensor, hard: bool = False) -> Tensor:
        log_alpha = logits / max(self.tau, 1e-6)
        if self.training and not hard:
            u = torch.empty_like(log_alpha).uniform_(1e-6, 1.0 - 1e-6)
            gumbel = -torch.log(-torch.log(u))
            log_alpha = log_alpha + 0.1 * gumbel
        for _ in range(self.n_iters):
            log_alpha = log_alpha - torch.logsumexp(log_alpha, dim=-1, keepdim=True)
            log_alpha = log_alpha - torch.logsumexp(log_alpha, dim=-2, keepdim=True)
        p = torch.exp(log_alpha)
        if hard:
            idx = torch.argmax(p, dim=-1)
            p_hard = torch.zeros_like(p)
            p_hard.scatter_(-1, idx.unsqueeze(-1), 1.0)
            return p_hard + (p - p.detach())
        return p


class BilinearAttention(nn.Module):
    """Softmax-free polynomial/bilinear attention or Sinkhorn-routed token contraction."""

    def __init__(
        self,
        d_model: int,
        n_heads: int = 4,
        poly_power: int = 1,
        routing: Literal["bilinear", "sinkhorn"] = "bilinear",
        sinkhorn_iters: int = 10,
        sinkhorn_tau: float = 0.5,
        use_gate: bool = False,
    ) -> None:
        super().__init__()
        if d_model % n_heads != 0:
            raise ValueError(f"d_model ({d_model}) must be divisible by n_heads ({n_heads})")
        if poly_power not in (1, 2):
            raise ValueError("poly_power must be 1 or 2")
        self.d_model = d_model
        self.n_heads = n_heads
        self.d_head = d_model // n_heads
        self.poly_power = poly_power
        self.routing = routing

        self.w_q = nn.Linear(d_model, d_model, bias=False)
        self.w_k = nn.Linear(d_model, d_model, bias=False)
        self.w_v = nn.Linear(d_model, d_model, bias=False)
        self.w_o = nn.Linear(d_model, d_model, bias=False)
        self.sinkhorn = (
            GumbelSinkhornRouting(n_iters=sinkhorn_iters, tau=sinkhorn_tau)
            if routing == "sinkhorn"
            else None
        )
        self.head_gate = HardConcreteOperatorGate(n_heads) if use_gate else None

    def forward(self, x: Tensor, hard_routing: bool = False) -> Tensor:
        bsz, seq_len, _ = x.shape
        q = self.w_q(x).view(bsz, seq_len, self.n_heads, self.d_head).transpose(1, 2)
        k = self.w_k(x).view(bsz, seq_len, self.n_heads, self.d_head).transpose(1, 2)
        v = self.w_v(x).view(bsz, seq_len, self.n_heads, self.d_head).transpose(1, 2)

        scores = torch.matmul(q, k.transpose(-1, -2)) / (self.d_head**0.5)
        if self.sinkhorn is not None:
            attn = self.sinkhorn(scores, hard=hard_routing)
        else:
            attn = (scores * scores if self.poly_power == 2 else scores) / max(seq_len, 1)

        out = torch.matmul(attn, v)
        if self.head_gate is not None:
            out = out * self.head_gate().view(1, self.n_heads, 1, 1)
        out = out.transpose(1, 2).contiguous().view(bsz, seq_len, self.d_model)
        return self.w_o(out)


class _ABTBlock(nn.Module):
    """Single residual Algebraic Bilinear Transformer block (zero LayerNorm/Softmax/ReLU)."""

    def __init__(
        self,
        d_model: int,
        d_mlp: int,
        n_heads: int,
        routing: Literal["bilinear", "sinkhorn"],
        poly_power: int,
        use_gates: bool,
        res_scale: float = 0.5,
    ) -> None:
        super().__init__()
        self.attn = BilinearAttention(
            d_model=d_model,
            n_heads=n_heads,
            poly_power=poly_power,
            routing=routing,
            use_gate=use_gates,
        )
        self.mlp = AlgebraicBilinearMLP(
            d_in=d_model,
            d_hidden=d_mlp,
            d_out=d_model,
            bias=False,
            use_gate=use_gates,
        )
        self.alpha_attn = nn.Parameter(torch.tensor(float(res_scale)))
        self.alpha_mlp = nn.Parameter(torch.tensor(float(res_scale)))

    def forward(self, x: Tensor, hard_routing: bool = False) -> Tensor:
        x = x + self.alpha_attn * self.attn(x, hard_routing=hard_routing)
        x = x + self.alpha_mlp * self.mlp(x)
        return x


class AlgebraicBilinearTransformer(nn.Module):
    """Unstructured Regime-A decompilable transformer over raw tokens or flattened inputs.

    Strictly zero LayerNorm, zero Softmax, zero ReLU, and zero hardcoded matmul/trace ops.
    """

    def __init__(
        self,
        d_in: int,
        d_model: int,
        d_out: int,
        n_layers: int = 2,
        n_heads: int = 4,
        d_mlp: int | None = None,
        routing: Literal["bilinear", "sinkhorn"] = "bilinear",
        poly_power: int = 1,
        use_gates: bool = True,
        pyramidal_widths: Sequence[int] | None = None,
        bilinear_readout: bool = True,
    ) -> None:
        super().__init__()
        self.d_in = d_in
        self.d_model = d_model
        self.d_out = d_out
        self.n_layers = n_layers
        self.bilinear_readout = bilinear_readout

        self.in_proj = nn.Linear(d_in, d_model, bias=False)
        widths = (
            list(pyramidal_widths)
            if pyramidal_widths is not None
            else [d_mlp if d_mlp is not None else d_model for _ in range(n_layers)]
        )
        if len(widths) != n_layers:
            raise ValueError(
                f"pyramidal_widths length ({len(widths)}) must match n_layers ({n_layers})"
            )

        self.blocks = nn.ModuleList(
            [
                _ABTBlock(
                    d_model=d_model,
                    d_mlp=widths[i],
                    n_heads=n_heads,
                    routing=routing,
                    poly_power=poly_power,
                    use_gates=use_gates,
                )
                for i in range(n_layers)
            ]
        )
        self.readout_bilinear: AlgebraicBilinearMLP | None = None
        self.readout_linear: nn.Linear | None = None
        if bilinear_readout:
            self.readout_bilinear = AlgebraicBilinearMLP(
                d_in=d_model,
                d_hidden=d_model,
                d_out=d_out,
                bias=False,
                use_gate=use_gates,
            )
        else:
            self.readout_linear = nn.Linear(d_model, d_out, bias=False)

    def forward(self, x: Tensor, hard_routing: bool = False) -> Tensor:
        squeeze_seq = False
        if x.ndim == 2:
            x = x.unsqueeze(1)
            squeeze_seq = True
        h = self.in_proj(x)
        for blk in self.blocks:
            h = blk(h, hard_routing=hard_routing)
        pooled = h.mean(dim=1)
        if self.readout_bilinear is not None:
            out = self.readout_bilinear(pooled)
        elif self.readout_linear is not None:
            out = self.readout_linear(pooled)
        else:
            raise RuntimeError("ABT readout not initialized")
        return out.squeeze(-1) if (squeeze_seq and self.d_out == 1) else out

    def contract_quadratic_form(self, readout_vec: Tensor | None = None) -> Tensor:
        """Contract readout bilinear layer (input space if n_layers == 0, else d_model space)."""
        if self.readout_bilinear is None:
            raise ValueError("contract_quadratic_form requires bilinear_readout=True")
        q_model = self.readout_bilinear.contract_quadratic_form(readout_vec=readout_vec)
        if self.n_layers == 0:
            w_in = self.in_proj.weight
            q_in = w_in.T @ q_model @ w_in
            return 0.5 * (q_in + q_in.T)
        return q_model

    def expected_l0(self) -> Tensor:
        device = self.in_proj.weight.device
        dtype = self.in_proj.weight.dtype
        total = torch.zeros((), device=device, dtype=dtype)
        for mod in self.modules():
            if isinstance(mod, HardConcreteOperatorGate):
                total = total + mod.expected_l0()
        return total
