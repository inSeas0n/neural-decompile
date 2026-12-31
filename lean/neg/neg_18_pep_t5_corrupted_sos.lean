import NeuralDecompileCert

open NeuralDecompileCert.PepCore
open NeuralDecompileCert.Pep.NonconvexT5Mom

private def corruptedSosTerms : List (Int × List Int) :=
  (-8329156464713227080977182572000000001, [1, 0, 0, 0, 0, 0]) :: sosTerms.drop 1

-- Negative control 18: Corrupting the leading NonconvexT5Mom SOS pivot negative
-- fails `allTermsNonneg` (and breaks exact SOS matrix equality `dualMat = buildSosMat`).
example :
    allTermsNonneg corruptedSosTerms = true ∧
    dualMat = buildSosMat dim corruptedSosTerms := by
  decide
