import NeuralDecompileCert

-- Negative control 07: `5 - 4*sqrt(2) < 0` (`25 < 32`) must NOT pass `ZSqrt2.isPos`.
example : (⟨5, -4⟩ : NeuralDecompileCert.ZSqrt2).isPos = true := by
  decide
