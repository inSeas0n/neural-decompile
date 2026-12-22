"""Decompilable-by-design neural substrates: Gates, ABT, and EMABN."""

from neural_decompile.models.abt import (
    AlgebraicBilinearMLP,
    AlgebraicBilinearTransformer,
    BilinearAttention,
    GumbelSinkhornRouting,
)
from neural_decompile.models.emabn import (
    CertificateHead,
    EquivariantMatrixBilinearBlock,
    ExactTropicalLayer,
    IGN2SymmetricLinear,
    RationalPadeFactorLayer,
)
from neural_decompile.models.gates import (
    GrokkingMetrics,
    GrokkingMonitor,
    HardConcreteOperatorGate,
    spd_causal_prune,
    variational_nuclear_wd_loss,
)

__all__ = [
    "AlgebraicBilinearMLP",
    "AlgebraicBilinearTransformer",
    "BilinearAttention",
    "CertificateHead",
    "EquivariantMatrixBilinearBlock",
    "ExactTropicalLayer",
    "GrokkingMetrics",
    "GrokkingMonitor",
    "GumbelSinkhornRouting",
    "HardConcreteOperatorGate",
    "IGN2SymmetricLinear",
    "RationalPadeFactorLayer",
    "spd_causal_prune",
    "variational_nuclear_wd_loss",
]
