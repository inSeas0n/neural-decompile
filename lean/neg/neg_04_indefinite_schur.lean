import NeuralDecompileCert

-- Negative control 04: Indefinite 2x2 quadratic (`a=1, b=2, c=1`, minor `-3 < 0`) fails at `(1, -1)`.
example : (0 : Int) ≤ 1 * (1 * 1) + 2 * 2 * 1 * (-1) + 1 * ((-1) * (-1)) := by
  decide
