-- Hard-Negative Control P2-2: Negative SOS pivot weight must fail allTermsNonneg check.
def allTermsNonneg : List (Int × List Int) → Bool
  | [] => true
  | (c, _) :: rest => decide (0 ≤ c) && allTermsNonneg rest

theorem neg_pep_p2_02_corrupted_sc_sos :
    allTermsNonneg [(5, [1, 0]), (-1, [0, 1])] = true := by decide
