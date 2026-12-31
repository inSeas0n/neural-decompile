-- Hard-Negative Control 3: Inflating exact lower bound 125/19 -> 126/19 at k=2 on witness Q must fail.
def sumNat : Nat → (Nat → Nat) → Nat | 0, _ => 0 | n + 1, f => sumNat n f + f n
def matVecNat (n : Nat) (M : Nat → Nat → Nat) (v : Nat → Nat) (i : Nat) : Nat := sumNat n (fun j => M i j * v j)
def degNat (n : Nat) (A : Nat → Nat → Nat) (i : Nat) : Nat := sumNat n (fun j => A i j)
def signlessQ (n : Nat) (A : Nat → Nat → Nat) (i j : Nat) : Nat := if i = j then degNat n A i else A i j
def walkIter (n : Nat) (M : Nat → Nat → Nat) (v0 : Nat → Nat) : Nat → Nat → Nat
  | 0 => v0 | k + 1 => matVecNat n M (walkIter n M v0 k)
def checkAllLower (n : Nat) (M : Nat → Nat → Nat) (v : Nat → Nat) (p q : Nat) : Bool :=
  let rec go : Nat → Bool | 0 => true | k + 1 => decide (p * v k ≤ q * matVecNat n M v k) && go k
  go n
def adjWitnessQ : Nat → Nat → Nat
  | 0, 1 => 1 | 0, 2 => 1 | 0, 3 => 1 | 0, 5 => 1 | 1, 0 => 1 | 1, 3 => 1 | 1, 5 => 1
  | 2, 0 => 1 | 2, 3 => 1 | 2, 4 => 1 | 3, 0 => 1 | 3, 1 => 1 | 3, 2 => 1 | 3, 4 => 1
  | 4, 2 => 1 | 4, 3 => 1 | 4, 5 => 1 | 5, 0 => 1 | 5, 1 => 1 | 5, 4 => 1 | _, _ => 0
def onesVec (_ : Nat) : Nat := 1
def qWitnessMat : Nat → Nat → Nat := signlessQ 6 adjWitnessQ

theorem neg_trop_03_inflated_lower :
    checkAllLower 6 qWitnessMat (walkIter 6 qWitnessMat onesVec 2) 126 19 = true := by decide
