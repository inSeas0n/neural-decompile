import NeuralDecompileCert

-- Negative control 02: Reversed Young `a^2 + b^2 <= 2*a*b` fails at `(a=1, b=0)`.
example : (1 : Int) * 1 + 0 * 0 ≤ 2 * 1 * 0 := by
  decide
