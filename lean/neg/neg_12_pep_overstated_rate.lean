import NeuralDecompileCert

open NeuralDecompileCert.PepCore
open NeuralDecompileCert.Pep.NonconvexT2Mom

private def computeFElim0 (twoInvC nu0 : Int) (lams : List (Nat × Nat × Int)) : Int :=
  lams.foldl
    (fun acc (i, j, l) => acc - (if i == 0 then l else 0) + (if j == 0 then l else 0))
    (twoInvC - nu0)

-- Negative control 12: Overstating C_T by 5% (`twoInvCInt = 4657022 < 4902129`) breaks f_0 elimination (`-245107 != 0`).
example :
    allZero [computeFElim0 4657022 (getAt nuInt 0) lamList, 0, 0] = true := by
  decide
