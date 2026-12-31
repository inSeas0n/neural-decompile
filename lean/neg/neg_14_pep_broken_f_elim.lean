import NeuralDecompileCert

open NeuralDecompileCert.PepCore

-- Negative control 14: Perturbing exact function-elimination residual to `[1, 0, 0]` fails `allZero`.
example : allZero [1, 0, 0] = true := by
  decide
