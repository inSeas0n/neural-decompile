-- Hard-Negative Control 2: Tightening exact upper bound 73/9 -> 72/9 = 8 at k=2 on witness A2 must fail.
def sumNat : Nat → (Nat → Nat) → Nat | 0, _ => 0 | n + 1, f => sumNat n f + f n
def matVecNat (n : Nat) (M : Nat → Nat → Nat) (v : Nat → Nat) (i : Nat) : Nat := sumNat n (fun j => M i j * v j)
def matMulNat (n : Nat) (A B : Nat → Nat → Nat) (i j : Nat) : Nat := sumNat n (fun k => A i k * B k j)
def walkIter (n : Nat) (M : Nat → Nat → Nat) (v0 : Nat → Nat) : Nat → Nat → Nat
  | 0 => v0 | k + 1 => matVecNat n M (walkIter n M v0 k)
def checkAllUpper (n : Nat) (M : Nat → Nat → Nat) (v : Nat → Nat) (p q : Nat) : Bool :=
  let rec go : Nat → Bool | 0 => true | k + 1 => decide (q * matVecNat n M v k ≤ p * v k) && go k
  go n
def adjWitnessA2 : Nat → Nat → Nat
  | 0, 1 => 1 | 0, 2 => 1 | 1, 0 => 1 | 1, 2 => 1 | 1, 4 => 1
  | 2, 0 => 1 | 2, 1 => 1 | 2, 3 => 1 | 2, 5 => 1 | 3, 2 => 1 | 3, 4 => 1
  | 4, 1 => 1 | 4, 3 => 1 | 4, 5 => 1 | 5, 2 => 1 | 5, 4 => 1 | _, _ => 0
def onesVec (_ : Nat) : Nat := 1
def a2WitnessMat : Nat → Nat → Nat := matMulNat 6 adjWitnessA2 adjWitnessA2

theorem neg_trop_02_tightened_upper :
    checkAllUpper 6 a2WitnessMat (walkIter 6 adjWitnessA2 onesVec 2) 72 9 = true := by decide
