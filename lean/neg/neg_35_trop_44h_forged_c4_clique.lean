-- Hard-Negative Control 4.4h-2: Claiming a triangle exists in bipartite C_4 (forging chi(C_4) >= 3) must fail.
def c4Adj (i j : Nat) : Nat :=
  if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) ∨
     (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2) ∨ (i = 3 ∧ j = 0) ∨ (i = 0 ∧ j = 3) then 1 else 0

def fakeTri (i : Nat) : Nat := if i < 3 then 1 else 0

-- Edge (0,2) is absent in C_4 (c4Adj 0 2 = 0), so fakeTri coverage = 1 exceeds dScale * A = 0!
theorem neg_trop_p3_02_forged_c4_clique :
    Nat.ble (fakeTri 0 * fakeTri 2) (c4Adj 0 2) = true := by decide
