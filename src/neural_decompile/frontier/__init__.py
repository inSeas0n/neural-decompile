"""Frontier #1 Differentiable Non-Convex PEP BMI Discovery & Certificate Engines."""

from neural_decompile.frontier.heavy_ball_net import (
    HeavyBallParametricCertificateNet,
    PiecewiseQuadraticWitness,
    find_heavy_ball_divergence_witness,
)
from neural_decompile.frontier.pep_bmi import (
    ConvexSchedulePEPBMI,
    HeavyBallLMIOutput,
    NonConvexPEPBMI,
    ScheduleBMIOutput,
    StrongConvexPEPBMI,
    interpolation_quad_form,
    sym_outer,
)
from neural_decompile.frontier.silver_schedule_net import (
    ScheduleDiscoveryResult,
    VariableStepsizeBMINet,
    discover_and_extract_schedule,
)

__all__ = [
    "ConvexSchedulePEPBMI",
    "HeavyBallLMIOutput",
    "HeavyBallParametricCertificateNet",
    "NonConvexPEPBMI",
    "PiecewiseQuadraticWitness",
    "ScheduleBMIOutput",
    "ScheduleDiscoveryResult",
    "StrongConvexPEPBMI",
    "VariableStepsizeBMINet",
    "discover_and_extract_schedule",
    "find_heavy_ball_divergence_witness",
    "interpolation_quad_form",
    "sym_outer",
]
