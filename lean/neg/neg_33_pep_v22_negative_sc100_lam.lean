-- Hard-Negative Control P3-3: Negative Lagrange multiplier in F_{1/100,1} dual must fail allLamNonneg.
def allLamNonneg : List (Nat × Nat × Int) → Bool
  | [] => true
  | (_, _, lam) :: rest => decide (0 ≤ lam) && allLamNonneg rest

theorem neg_pep_p3_03_negative_sc100_lam :
    allLamNonneg [(0, 1, 12), (1, 2, -1), (2, 3, 7)] = true := by decide
