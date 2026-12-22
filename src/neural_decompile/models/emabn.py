"""Regime B: Complete 9-op S_n/O(n) Equivariant Matrix-Algebra Bilinear Network & Witness Heads."""

from __future__ import annotations

from typing import Literal

import torch
from torch import Tensor, nn

from neural_decompile.models.abt import AlgebraicBilinearMLP
from neural_decompile.models.gates import HardConcreteOperatorGate


class IGN2SymmetricLinear(nn.Module):
    """Exact 9 linearly independent S_n-equivariant linear maps S^n -> S^n + 2 biases {I, J}.

    Handles arbitrary nonzero diagonals arising after layer 1 (e.g. H^(1) = A^2), ensuring
    full expressivity for tr(A^4), sum d_v^2, and higher-order symmetric graph/matrix laws.
    """

    NUM_LINEAR_OPS: int = 9

    def __init__(
        self,
        c_in: int,
        c_out: int,
        use_bias: bool = True,
        use_gates: bool = False,
    ) -> None:
        super().__init__()
        self.c_in = c_in
        self.c_out = c_out
        self.use_bias = use_bias
        # Weight tensor over (9 linear equivariant ops, c_out, c_in)
        self.weight = nn.Parameter(
            torch.randn(self.NUM_LINEAR_OPS, c_out, c_in)
            * (1.0 / (self.NUM_LINEAR_OPS * c_in) ** 0.5)
        )
        if use_bias:
            self.bias_I = nn.Parameter(torch.zeros(c_out))
            self.bias_J = nn.Parameter(torch.zeros(c_out))
        else:
            self.register_parameter("bias_I", None)
            self.register_parameter("bias_J", None)
        self.op_gate = HardConcreteOperatorGate(self.NUM_LINEAR_OPS) if use_gates else None

    @staticmethod
    def equivariant_basis_ops(x: Tensor) -> list[Tensor]:
        """Compute all 9 linearly independent S_n-equivariant linear maps on (B, C, n, n)."""
        if x.ndim != 4 or x.shape[-1] != x.shape[-2]:
            raise ValueError(f"Expected (B, C, n, n) symmetric matrix batch, got {tuple(x.shape)}")
        n = x.shape[-1]
        eye = torch.eye(n, device=x.device, dtype=x.dtype).view(1, 1, n, n)
        ones_mat = torch.ones((1, 1, n, n), device=x.device, dtype=x.dtype)

        diag_vec = torch.diagonal(x, dim1=-2, dim2=-1)  # (B, C, n)
        row_sum = x.sum(dim=-1)  # (B, C, n)
        tr_x = diag_vec.sum(dim=-1, keepdim=True).unsqueeze(-1)  # (B, C, 1, 1)
        sum_x = row_sum.sum(dim=-1, keepdim=True).unsqueeze(-1)  # (B, C, 1, 1)

        op1_id = x
        op2_diag_diag = torch.diag_embed(diag_vec)
        op3_diag_row = torch.diag_embed(row_sum)
        op4_tr_eye = tr_x * eye
        op5_sum_eye = sum_x * eye
        op6_bcast_diag = diag_vec.unsqueeze(-1) + diag_vec.unsqueeze(-2)
        op7_bcast_row = row_sum.unsqueeze(-1) + row_sum.unsqueeze(-2)
        op8_tr_j = tr_x * ones_mat
        op9_sum_j = sum_x * ones_mat
        return [
            op1_id,
            op2_diag_diag,
            op3_diag_row,
            op4_tr_eye,
            op5_sum_eye,
            op6_bcast_diag,
            op7_bcast_row,
            op8_tr_j,
            op9_sum_j,
        ]

    @staticmethod
    def invariant_readout(x: Tensor) -> Tensor:
        """Exact 2 S_n-invariant scalar readouts per channel: [tr(X), 1^T X 1] -> shape (B, 2*C)."""
        tr_x = torch.diagonal(x, dim1=-2, dim2=-1).sum(dim=-1)
        sum_x = x.sum(dim=(-2, -1))
        return torch.cat([tr_x, sum_x], dim=-1)

    def forward(self, x: Tensor) -> Tensor:
        ops = torch.stack(self.equivariant_basis_ops(x), dim=0)  # (9, B, C_in, n, n)
        w = self.weight
        if self.op_gate is not None:
            w = w * self.op_gate().view(self.NUM_LINEAR_OPS, 1, 1)
        out = torch.einsum("koi,kbinm->bonm", w, ops)
        if self.use_bias and self.bias_I is not None and self.bias_J is not None:
            n = x.shape[-1]
            eye = torch.eye(n, device=x.device, dtype=x.dtype).view(1, 1, n, n)
            out = (
                out
                + self.bias_I.view(1, self.c_out, 1, 1) * eye
                + self.bias_J.view(1, self.c_out, 1, 1)
            )
        return out


class EquivariantMatrixBilinearBlock(nn.Module):
    """EMABN block: S_n (9-op) or O(n) equivariant linear basis + gated (@, *) bilinear ops.

    Strictly zero LayerNorm, zero Softmax, zero ReLU. Size-invariant for arbitrary n x n matrices.
    """

    def __init__(
        self,
        c_in: int,
        c_out: int,
        symmetry: Literal["Sn_sym", "On"] = "Sn_sym",
        use_matmul: bool = True,
        use_hadamard: bool = True,
        symmetrize_matmul: bool = True,
        use_gates: bool = True,
    ) -> None:
        super().__init__()
        self.c_in = c_in
        self.c_out = c_out
        self.symmetry = symmetry
        self.use_matmul = use_matmul
        self.use_hadamard = use_hadamard
        self.symmetrize_matmul = symmetrize_matmul

        self.sn_linear: IGN2SymmetricLinear | None = None
        self.on_w_id: nn.Parameter | None = None
        self.on_w_tr: nn.Parameter | None = None
        self.on_bias_I: nn.Parameter | None = None
        if symmetry == "Sn_sym":
            self.sn_linear = IGN2SymmetricLinear(c_in, c_out, use_bias=True, use_gates=use_gates)
        elif symmetry == "On":
            scale = 1.0 / (2.0 * c_in) ** 0.5
            self.on_w_id = nn.Parameter(torch.randn(c_out, c_in) * scale)
            self.on_w_tr = nn.Parameter(torch.randn(c_out, c_in) * scale)
            self.on_bias_I = nn.Parameter(torch.zeros(c_out))
        else:
            raise ValueError(f"Unsupported symmetry: {symmetry!r}")

        if use_matmul:
            scale = 1.0 / (c_in**0.5)
            self.mm_w1 = nn.Parameter(torch.randn(c_out, c_in) * scale)
            self.mm_w2 = nn.Parameter(torch.randn(c_out, c_in) * scale)
            self.mm_gate = HardConcreteOperatorGate(c_out) if use_gates else None
        else:
            self.register_parameter("mm_w1", None)
            self.register_parameter("mm_w2", None)
            self.mm_gate = None

        if use_hadamard:
            scale = 1.0 / (c_in**0.5)
            self.had_w1 = nn.Parameter(torch.randn(c_out, c_in) * scale)
            self.had_w2 = nn.Parameter(torch.randn(c_out, c_in) * scale)
            self.had_gate = HardConcreteOperatorGate(c_out) if use_gates else None
        else:
            self.register_parameter("had_w1", None)
            self.register_parameter("had_w2", None)
            self.had_gate = None

    def _linear_branch(self, x: Tensor) -> Tensor:
        if self.sn_linear is not None:
            return self.sn_linear(x)
        assert self.on_w_id is not None and self.on_w_tr is not None and self.on_bias_I is not None
        n = x.shape[-1]
        eye = torch.eye(n, device=x.device, dtype=x.dtype).view(1, 1, n, n)
        tr_x = torch.diagonal(x, dim1=-2, dim2=-1).sum(dim=-1)  # (B, C_in)
        lin_id = torch.einsum("oi,binm->bonm", self.on_w_id, x)
        lin_tr = torch.einsum("oi,bi->bo", self.on_w_tr, tr_x).unsqueeze(-1).unsqueeze(-1) * eye
        return lin_id + lin_tr + self.on_bias_I.view(1, self.c_out, 1, 1) * eye

    def forward(self, x: Tensor) -> Tensor:
        out = self._linear_branch(x)
        if self.use_matmul and self.mm_w1 is not None and self.mm_w2 is not None:
            a = torch.einsum("oi,binm->bonm", self.mm_w1, x)
            b = torch.einsum("oi,binm->bonm", self.mm_w2, x)
            mm = torch.matmul(a, b)
            if self.symmetrize_matmul:
                mm = 0.5 * (mm + mm.transpose(-1, -2))
            if self.mm_gate is not None:
                mm = mm * self.mm_gate().view(1, self.c_out, 1, 1)
            out = out + mm
        if self.use_hadamard and self.had_w1 is not None and self.had_w2 is not None:
            a = torch.einsum("oi,binm->bonm", self.had_w1, x)
            b = torch.einsum("oi,binm->bonm", self.had_w2, x)
            had = a * b
            if self.had_gate is not None:
                had = had * self.had_gate().view(1, self.c_out, 1, 1)
            out = out + had
        return out


class RationalPadeFactorLayer(nn.Module):
    """Low-degree rational Padé map s -> P(s) / Q(s) for white-box parametric factor extraction.

    Parameterizes `Q(s) = 1 + sum_{k=1}^{deg_den} q_k s^k` (normalized leading constant 1)
    to fix projective scaling gauge directly inside the factor layer.
    """

    def __init__(
        self,
        n_out: int,
        deg_num: int = 2,
        deg_den: int = 2,
        denom_eps: float = 1e-6,
        safe_denom: bool = False,
    ) -> None:
        super().__init__()
        self.n_out = n_out
        self.deg_num = deg_num
        self.deg_den = deg_den
        self.denom_eps = float(denom_eps)
        self.safe_denom = safe_denom
        self.num_coeffs = nn.Parameter(torch.zeros(n_out, deg_num + 1))
        nn.init.normal_(self.num_coeffs, mean=0.0, std=0.2)
        if deg_den > 0:
            self.den_coeffs = nn.Parameter(torch.zeros(n_out, deg_den))
        else:
            self.register_parameter("den_coeffs", None)

    def _powers(self, s: Tensor, max_deg: int) -> Tensor:
        s_flat = s.reshape(-1, 1)
        return torch.cat([s_flat**k for k in range(max_deg + 1)], dim=-1)  # (B, max_deg+1)

    def forward(self, s: Tensor) -> Tensor:
        p_basis = self._powers(s, self.deg_num)
        num = p_basis @ self.num_coeffs.T  # (B, n_out)
        if self.deg_den == 0 or self.den_coeffs is None:
            return num
        q_basis = self._powers(s, self.deg_den)[:, 1:]  # (B, deg_den)
        den = 1.0 + q_basis @ self.den_coeffs.T
        if self.safe_denom:
            den = torch.where(
                den.abs() < self.denom_eps, torch.sign(den) * self.denom_eps + self.denom_eps, den
            )
        return num / den


class CertificateHead(nn.Module):
    """Witness/Certificate-First Head supporting parametric SOS, scalar bilinear, Padé, and CP."""

    def __init__(
        self,
        d_in: int,
        mode: Literal["parametric_psd_sos", "scalar_bilinear", "rational_pade", "tensor_factor"],
        rank: int = 3,
        matrix_dim: int = 3,
        deg_num: int = 2,
        deg_den: int = 2,
        d_out: int = 1,
        use_gates: bool = False,
    ) -> None:
        super().__init__()
        self.d_in = d_in
        self.mode = mode
        self.rank = rank
        self.matrix_dim = matrix_dim
        self.d_out = d_out

        # Mode-specific submodules
        self.l_factors: RationalPadeFactorLayer | None = None
        self.d_factors: RationalPadeFactorLayer | None = None
        self.bilinear_head: AlgebraicBilinearMLP | None = None
        self.linear_head: nn.Linear | None = None
        self.scalar_bias: nn.Parameter | None = None
        self.pade_num: nn.Linear | None = None
        self.pade_den: nn.Linear | None = None
        self.cp_u: nn.Parameter | None = None
        self.cp_v: nn.Parameter | None = None
        self.cp_w: nn.Parameter | None = None

        if mode == "parametric_psd_sos":
            # Parameterize unit-lower L(s) and diagonal D(s): Q(s) = L(s) diag(D(s)) L(s)^T.
            if rank > matrix_dim:
                raise ValueError(f"rank ({rank}) cannot exceed matrix_dim ({matrix_dim})")
            self._l_indices = [(i, j) for j in range(rank) for i in range(j + 1, matrix_dim)]
            n_l = len(self._l_indices)
            self.l_factors = (
                RationalPadeFactorLayer(n_out=n_l, deg_num=deg_num, deg_den=deg_den)
                if n_l > 0
                else None
            )
            self.d_factors = RationalPadeFactorLayer(n_out=rank, deg_num=deg_num, deg_den=deg_den)
            with torch.no_grad():
                self.d_factors.num_coeffs[:, 0].fill_(1.0)
        elif mode == "scalar_bilinear":
            self.bilinear_head = AlgebraicBilinearMLP(
                d_in=d_in, d_hidden=rank, d_out=d_out, bias=False, use_gate=use_gates
            )
            self.linear_head = nn.Linear(d_in, d_out, bias=True)
        elif mode == "rational_pade":
            self.pade_num = nn.Linear(d_in, d_out, bias=True)
            self.pade_den = nn.Linear(d_in, d_out, bias=False)
        elif mode == "tensor_factor":
            scale = 1.0 / (d_in**0.5)
            self.cp_u = nn.Parameter(torch.randn(d_in, rank) * scale)
            self.cp_v = nn.Parameter(torch.randn(d_in, rank) * scale)
            self.cp_w = nn.Parameter(torch.randn(d_out, rank) * scale)
        else:
            raise ValueError(f"Unsupported CertificateHead mode: {mode!r}")

    def eval_L_and_D(self, s: Tensor, enforce_nonneg_d: bool = False) -> tuple[Tensor, Tensor]:
        """Direct white-box access to low-degree factor layers L(s) and D(s)."""
        if self.mode != "parametric_psd_sos" or self.d_factors is None:
            raise ValueError("eval_L_and_D is only valid for mode='parametric_psd_sos'")
        bsz = s.reshape(-1).shape[0]
        L = torch.zeros((bsz, self.matrix_dim, self.rank), device=s.device, dtype=s.dtype)
        for j in range(self.rank):
            L[:, j, j] = 1.0
        if self.l_factors is not None:
            l_vals = self.l_factors(s)
            for k, (i, j) in enumerate(self._l_indices):
                L[:, i, j] = l_vals[:, k]
        D = self.d_factors(s)
        if enforce_nonneg_d:
            D = D * D
        return L, D

    def contract_quadratic_form(self, readout_vec: Tensor | None = None) -> Tensor:
        if self.mode != "scalar_bilinear" or self.bilinear_head is None:
            raise ValueError("contract_quadratic_form requires mode='scalar_bilinear'")
        return self.bilinear_head.contract_quadratic_form(readout_vec=readout_vec)

    def forward(self, x: Tensor, enforce_nonneg_d: bool = False) -> Tensor:
        if self.mode == "parametric_psd_sos":
            L, D = self.eval_L_and_D(x, enforce_nonneg_d=enforce_nonneg_d)
            return torch.einsum("bir,br,bjr->bij", L, D, L)
        if self.mode == "scalar_bilinear":
            assert self.bilinear_head is not None and self.linear_head is not None
            return self.bilinear_head(x) + self.linear_head(x)
        if self.mode == "rational_pade":
            assert self.pade_num is not None and self.pade_den is not None
            return self.pade_num(x) / (1.0 + self.pade_den(x))
        if self.mode == "tensor_factor":
            assert self.cp_u is not None and self.cp_v is not None and self.cp_w is not None
            # Contract input x with CP tensor B_{a,j,k} = sum_r W[a,r] U[j,r] V[k,r]
            ux = x @ self.cp_u
            vx = x @ self.cp_v
            return (ux * vx) @ self.cp_w.T
        raise RuntimeError(f"Invalid mode {self.mode!r}")


class ExactTropicalLayer(nn.Module):
    """Exact max-plus / min-plus tropical layer for piecewise-linear polyhedral / LP-dual laws."""

    def __init__(
        self,
        d_in: int,
        d_out: int,
        mode: Literal["max_plus", "min_plus"] = "max_plus",
        smooth_tau: float | None = None,
    ) -> None:
        super().__init__()
        self.d_in = d_in
        self.d_out = d_out
        self.mode = mode
        self.smooth_tau = smooth_tau
        self.weight = nn.Parameter(torch.zeros(d_out, d_in))
        nn.init.normal_(self.weight, mean=0.0, std=0.2)

    def forward(self, x: Tensor) -> Tensor:
        # x: (..., d_in) -> sums: (..., d_out, d_in)
        sums = x.unsqueeze(-2) + self.weight
        if self.smooth_tau is not None and self.smooth_tau > 0.0:
            tau = float(self.smooth_tau)
            if self.mode == "max_plus":
                return tau * torch.logsumexp(sums / tau, dim=-1)
            return -tau * torch.logsumexp(-sums / tau, dim=-1)
        if self.mode == "max_plus":
            return sums.max(dim=-1).values
        return sums.min(dim=-1).values
