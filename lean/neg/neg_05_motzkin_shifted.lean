import NeuralDecompileCert

-- Negative control 05: Motzkin polynomial is sharp at `(1, 1)` (`motzkinPoly 1 1 = 0 < 1`).
example : (1 : Int) ≤ NeuralDecompileCert.motzkinPoly 1 1 := by
  decide
