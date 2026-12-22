import NeuralDecompileCert

-- Negative control 03: Unrestricted scaling `c*(2ab) <= c*(a^2+b^2)` fails at `c=-1, a=1, b=0`.
example : (-1 : Int) * (2 * 1 * 0) ≤ (-1 : Int) * (1 * 1 + 0 * 0) := by
  decide
