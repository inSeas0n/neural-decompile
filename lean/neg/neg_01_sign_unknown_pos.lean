import NeuralDecompileCert

-- Negative control 01: `Unknown + Pos` must NOT evaluate to `Pos` (refuted by kernel).
example :
    NeuralDecompileCert.evalSign ⟨[0], []⟩
      (.add (.sym 0) (.sym 1)) = .pos := by
  decide
