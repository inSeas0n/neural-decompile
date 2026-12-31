import NeuralDecompileCert

open NeuralDecompileCert.PepCore
open NeuralDecompileCert.Pep.NonconvexT2Mom

private def mutatedSosTerms : List (Int × List Int) :=
  (-5826623545600001, [1, 0, 0]) :: sosTerms.drop 1

-- Negative control 15: Flipping the leading SOS pivot negative fails `allTermsNonneg`.
example : allTermsNonneg mutatedSosTerms = true := by
  decide
