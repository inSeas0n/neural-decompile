-- Hard-Negative Control 4.4g-1: Over-packed edge (weight sum 2 > dScale 1 on shared edge) must fail split check.
def k3Cov (i j : Nat) : Nat := if i = j then 0 else 2
def k3Adj (i j : Nat) : Nat := if i = j then 0 else 1

theorem neg_trop_p2_01_overpacked_edge :
    ∃ r : Nat, 1 * k3Adj 0 1 = k3Cov 0 1 + r := by
  refine ⟨0, ?_⟩
  decide
