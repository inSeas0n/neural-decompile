-- Hard-Negative Control 4.4h-1: Invalid claimed normalized-Laplacian bound 5/4 < 4/3 on K_4 must fail.
def sumNat : Nat → (Nat → Nat) → Nat | 0, _ => 0 | n + 1, f => sumNat n f + f n
def allNatLT : Nat → (Nat → Bool) → Bool | 0, _ => true | n + 1, f => allNatLT n f && f n
def completeAdj (i j : Nat) : Nat := if i = j then 0 else 1
def degK4 (i : Nat) : Nat := sumNat 4 (fun j => completeAdj i j)

-- On K_4, M_C = 4 * I, D = 3 * I, so exact mu_max = 4/3. Claiming 5/4 (4 * 4 <= 5 * 3) is FALSE (16 > 15).
theorem neg_trop_p3_01_invalid_k4_norm_bound :
    allNatLT 4 (fun i => Nat.ble (4 * 4) (5 * degK4 i)) = true := by decide
