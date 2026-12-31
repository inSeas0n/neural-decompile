import NeuralDecompileCert

open NeuralDecompileCert.PepCore
open NeuralDecompileCert.Pep.NonconvexT2Mom

private def mutatedLamList : List (Nat × Nat × Int) :=
  (0, 1, -5262063) :: lamList.drop 1

-- Negative control 13: Flipping the first PEP Lagrange multiplier negative fails `allLamNonneg`.
example : allLamNonneg mutatedLamList = true := by
  decide
