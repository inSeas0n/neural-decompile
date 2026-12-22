import NeuralDecompileCert

-- Negative control 06: Dropping `a > 0` breaks cleared-denominator Nesbitt at `(-2, 1, 1)`.
example : (0 : Int) ≤ NeuralDecompileCert.nesbittClearedGap (-2) 1 1 := by
  decide
