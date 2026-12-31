-- Hard-Negative Control 3: Nonzero function-elimination residual must fail allZero check.
def allZero : List Int → Bool | [] => true | x :: xs => decide (x = 0) && allZero xs

theorem neg_pep_03_nonzero_f_elim : allZero [0, 0, 1, 0, 0, 0, 0] = true := by decide
