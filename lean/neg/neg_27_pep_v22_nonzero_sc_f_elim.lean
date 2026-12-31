-- Hard-Negative Control P2-3: Nonzero F_{mu,1} function-elimination residual must fail allZero.
def allZero : List Int → Bool | [] => true | x :: xs => decide (x = 0) && allZero xs

theorem neg_pep_p2_03_nonzero_sc_f_elim : allZero [0, 0, 0, -1, 0, 0] = true := by decide
