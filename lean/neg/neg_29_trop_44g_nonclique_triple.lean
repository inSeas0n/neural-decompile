-- Hard-Negative Control 4.4g-2: Non-clique triple (missing edge (0,2) in P_3) must fail clique split check.
def p3Adj (i j : Nat) : Nat :=
  match i, j with
  | 0, 1 | 1, 0 | 1, 2 | 2, 1 => 1
  | _, _ => 0

def badCliqueCov (i j : Nat) : Nat := if i < 3 ∧ j < 3 then 1 else 0

theorem neg_trop_p2_02_nonclique_triple :
    ∀ i < 3, ∀ j < 3, i ≠ j → badCliqueCov i j ≤ 1 * p3Adj i j := by decide
