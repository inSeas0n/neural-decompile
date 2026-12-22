/-
  NeuralDecompileCert.SignLattice — Pure-Init Lean 4.37.0 Soundness of the
  3-State Sign Abstract Domain Lattice & SignCtx Abstract Interpreter.

  Mirrors `rust/egg_simplifier/src/preorder.rs` (`Sign`, `SignCtx`, `eval_node`).
  Zero Mathlib4, zero `Classical.choice`, zero `sorryAx`, zero `native_decide`, zero `grind`.
-/

namespace NeuralDecompileCert

/-! ### Constructive Integer Arithmetic & Order Core (Zero `Classical.choice`) -/

/-- Constructive integer absolute value by pattern matching (0 axioms, no `dite`). -/
def intAbs : Int → Int
  | Int.ofNat n => Int.ofNat n
  | Int.negSucc n => Int.ofNat (n + 1)

/-- Constructive integer natural power. -/
def intPow (x : Int) : Nat → Int
  | 0 => 1
  | Nat.succ k => x * intPow x k

theorem int_sq_nonneg (x : Int) : (0 : Int) ≤ x * x := by
  cases x with
  | ofNat n =>
    change (0 : Int) ≤ Int.ofNat (n * n)
    exact Int.natCast_nonneg (n * n)
  | negSucc n =>
    change (0 : Int) ≤ Int.ofNat ((n + 1) * (n + 1))
    exact Int.natCast_nonneg ((n + 1) * (n + 1))

theorem int_mul_nonneg {x y : Int} (hx : (0 : Int) ≤ x) (hy : (0 : Int) ≤ y) :
    (0 : Int) ≤ x * y := by
  cases x with
  | ofNat m =>
    cases y with
    | ofNat n =>
      change (0 : Int) ≤ Int.ofNat (m * n)
      exact Int.natCast_nonneg (m * n)
    | negSucc n =>
      exact False.elim (Int.not_lt.mpr hy (Int.negSucc_lt_zero n))
  | negSucc m =>
    exact False.elim (Int.not_lt.mpr hx (Int.negSucc_lt_zero m))

theorem int_mul_pos {x y : Int} (hx : (0 : Int) < x) (hy : (0 : Int) < y) :
    (0 : Int) < x * y := by
  cases x with
  | ofNat m =>
    cases m with
    | zero => exact False.elim (Int.lt_irrefl 0 hx)
    | succ m' =>
      cases y with
      | ofNat n =>
        cases n with
        | zero => exact False.elim (Int.lt_irrefl 0 hy)
        | succ n' =>
          change (0 : Int) < Int.ofNat ((m' + 1) * (n' + 1))
          exact Int.ofNat_lt.mpr (Nat.mul_pos (Nat.zero_lt_succ m') (Nat.zero_lt_succ n'))
      | negSucc n =>
        exact False.elim (Int.not_lt.mpr (Int.le_of_lt (Int.negSucc_lt_zero n)) hy)
  | negSucc m =>
    exact False.elim (Int.not_lt.mpr (Int.le_of_lt (Int.negSucc_lt_zero m)) hx)

theorem int_add_le_add {a b c d : Int} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d :=
  Int.le_trans (Int.add_le_add_right h1 c) (Int.add_le_add_left h2 b)

theorem int_add_pos_nonneg {x y : Int} (hx : (0 : Int) < x) (hy : (0 : Int) ≤ y) :
    (0 : Int) < x + y := by
  have h2 : x + 0 ≤ x + y := Int.add_le_add_left hy x
  rw [Int.add_zero] at h2
  exact Int.lt_of_lt_of_le hx h2

theorem int_add_nonneg_pos {x y : Int} (hx : (0 : Int) ≤ x) (hy : (0 : Int) < y) :
    (0 : Int) < x + y := by
  rw [Int.add_comm]
  exact int_add_pos_nonneg hy hx

theorem int_add_nonneg_nonneg {x y : Int} (hx : (0 : Int) ≤ x) (hy : (0 : Int) ≤ y) :
    (0 : Int) ≤ x + y := by
  have h := int_add_le_add hx hy
  rw [Int.add_zero] at h
  exact h

theorem int_sub_nonneg_of_le {a b : Int} (h : a ≤ b) : (0 : Int) ≤ b - a := by
  have h1 := Int.add_le_add_right h (-a)
  rw [Int.add_right_neg, ← Int.sub_eq_add_neg] at h1
  exact h1

theorem int_le_of_sub_nonneg {a b : Int} (h : (0 : Int) ≤ b - a) : a ≤ b := by
  have h1 := Int.add_le_add_right h a
  rw [Int.zero_add, Int.sub_eq_add_neg, Int.add_assoc, Int.add_left_neg, Int.add_zero] at h1
  exact h1

theorem int_sub_pos_of_lt {a b : Int} (h : a < b) : (0 : Int) < b - a := by
  have h1 := Int.add_lt_add_right h (-a)
  rw [Int.add_right_neg, ← Int.sub_eq_add_neg] at h1
  exact h1

theorem int_lt_of_sub_pos {a b : Int} (h : (0 : Int) < b - a) : a < b := by
  have h1 := Int.add_lt_add_right h a
  rw [Int.zero_add, Int.sub_eq_add_neg, Int.add_assoc, Int.add_left_neg, Int.add_zero] at h1
  exact h1

theorem int_mul_le_mul_of_nonneg_left {a b c : Int} (hc : (0 : Int) ≤ c) (h : a ≤ b) :
    c * a ≤ c * b := by
  have hdiff : (0 : Int) ≤ b - a := int_sub_nonneg_of_le h
  have hprod : (0 : Int) ≤ c * (b - a) := int_mul_nonneg hc hdiff
  rw [Int.mul_sub] at hprod
  exact int_le_of_sub_nonneg hprod

theorem int_mul_le_mul_of_nonneg_right {a b c : Int} (hc : (0 : Int) ≤ c) (h : a ≤ b) :
    a * c ≤ b * c := by
  rw [Int.mul_comm a c, Int.mul_comm b c]
  exact int_mul_le_mul_of_nonneg_left hc h

private theorem int_nonneg_of_mul_nonneg_pos {x c : Int} (hc : (0 : Int) < c)
    (hxc : (0 : Int) ≤ x * c) : (0 : Int) ≤ x := by
  cases x with
  | ofNat n => exact Int.natCast_nonneg n
  | negSucc n =>
    cases c with
    | ofNat k =>
      cases k with
      | zero => exact False.elim (Int.lt_irrefl 0 hc)
      | succ k' =>
        have hlt : Int.negSucc n * Int.ofNat (k' + 1) < (0 : Int) := by
          have hpos : (0 : Int) < Int.ofNat ((n + 1) * (k' + 1)) :=
            Int.ofNat_lt.mpr (Nat.mul_pos (Nat.zero_lt_succ n) (Nat.zero_lt_succ k'))
          have hneg : Int.negSucc n * Int.ofNat (k' + 1) =
              -(Int.ofNat ((n + 1) * (k' + 1))) := by
            have h1 : Int.negSucc n = -(Int.ofNat (n + 1)) := rfl
            rw [h1, Int.neg_mul]
            rfl
          rw [hneg]
          have h2 := Int.neg_lt_neg hpos
          exact h2
        exact False.elim (Int.not_lt.mpr hxc hlt)
    | negSucc k =>
      exact False.elim (Int.not_lt.mpr (Int.le_of_lt (Int.negSucc_lt_zero k)) hc)

theorem int_le_of_mul_le_mul_right {a b c : Int} (hc : (0 : Int) < c) (h : a * c ≤ b * c) :
    a ≤ b := by
  have hsub : (0 : Int) ≤ (b - a) * c := by
    rw [Int.sub_mul]
    exact int_sub_nonneg_of_le h
  exact int_le_of_sub_nonneg (int_nonneg_of_mul_nonneg_pos hc hsub)

theorem int_le_of_mul_le_mul_left {a b c : Int} (hc : (0 : Int) < c) (h : c * a ≤ c * b) :
    a ≤ b := by
  rw [Int.mul_comm c a, Int.mul_comm c b] at h
  exact int_le_of_mul_le_mul_right hc h

theorem int_nonneg_of_mul_nonneg_left {c x : Int} (hc : (0 : Int) < c)
    (hcx : (0 : Int) ≤ c * x) : (0 : Int) ≤ x := by
  rw [Int.mul_comm] at hcx
  exact int_nonneg_of_mul_nonneg_pos hc hcx

theorem int_mul4 (a b c d : Int) : (a * b) * (c * d) = (a * c) * (b * d) := by
  rw [Int.mul_assoc a b (c * d), ← Int.mul_assoc b c d, Int.mul_comm b c,
      Int.mul_assoc c b d, ← Int.mul_assoc a c (b * d)]

/-! ### 1. Three-State `Sign` Lattice (`preorder.rs:12-17`) -/

inductive Sign where
  | pos
  | nonNeg
  | unknown
  deriving DecidableEq, Repr

def Sign.toStr : Sign → String
  | .pos => "Pos"
  | .nonNeg => "NonNeg"
  | .unknown => "Unknown"

def Sign.holds : Sign → Int → Prop
  | .pos, v => (0 : Int) < v
  | .nonNeg, v => (0 : Int) ≤ v
  | .unknown, _ => True

/-- Partial order on the 3-state sign lattice: `pos ⊑ nonNeg ⊑ unknown`. -/
def Sign.le : Sign → Sign → Bool
  | .pos, .pos => true
  | .pos, .nonNeg => true
  | .pos, .unknown => true
  | .nonNeg, .pos => false
  | .nonNeg, .nonNeg => true
  | .nonNeg, .unknown => true
  | .unknown, .pos => false
  | .unknown, .nonNeg => false
  | .unknown, .unknown => true

def Sign.join : Sign → Sign → Sign
  | .pos, .pos => .pos
  | .pos, .nonNeg => .nonNeg
  | .pos, .unknown => .unknown
  | .nonNeg, .pos => .nonNeg
  | .nonNeg, .nonNeg => .nonNeg
  | .nonNeg, .unknown => .unknown
  | .unknown, .pos => .unknown
  | .unknown, .nonNeg => .unknown
  | .unknown, .unknown => .unknown

def Sign.meet : Sign → Sign → Sign
  | .pos, .pos => .pos
  | .pos, .nonNeg => .pos
  | .pos, .unknown => .pos
  | .nonNeg, .pos => .pos
  | .nonNeg, .nonNeg => .nonNeg
  | .nonNeg, .unknown => .nonNeg
  | .unknown, .pos => .pos
  | .unknown, .nonNeg => .nonNeg
  | .unknown, .unknown => .unknown

def Sign.add : Sign → Sign → Sign
  | .pos, .pos => .pos
  | .pos, .nonNeg => .pos
  | .pos, .unknown => .unknown
  | .nonNeg, .pos => .pos
  | .nonNeg, .nonNeg => .nonNeg
  | .nonNeg, .unknown => .unknown
  | .unknown, .pos => .unknown
  | .unknown, .nonNeg => .unknown
  | .unknown, .unknown => .unknown

def Sign.mul : Sign → Sign → Sign
  | .pos, .pos => .pos
  | .pos, .nonNeg => .nonNeg
  | .pos, .unknown => .unknown
  | .nonNeg, .pos => .nonNeg
  | .nonNeg, .nonNeg => .nonNeg
  | .nonNeg, .unknown => .unknown
  | .unknown, .pos => .unknown
  | .unknown, .nonNeg => .unknown
  | .unknown, .unknown => .unknown

def Sign.sq : Sign → Sign
  | .pos => .pos
  | .nonNeg => .nonNeg
  | .unknown => .nonNeg

def Sign.abs : Sign → Sign
  | .pos => .pos
  | .nonNeg => .nonNeg
  | .unknown => .nonNeg

def Sign.ofInt : Int → Sign
  | Int.ofNat 0 => .nonNeg
  | Int.ofNat (Nat.succ _) => .pos
  | Int.negSucc _ => .unknown

/-- Constructive natural-number equality (`0` axioms). -/
def natEqb : Nat → Nat → Bool
  | 0, 0 => true
  | Nat.succ m, Nat.succ n => natEqb m n
  | 0, Nat.succ _ => false
  | Nat.succ _, 0 => false

theorem natEqb_refl : ∀ n : Nat, natEqb n n = true
  | 0 => rfl
  | Nat.succ n => natEqb_refl n

theorem natEqb_eq : ∀ {m n : Nat}, natEqb m n = true → m = n
  | 0, 0, _ => rfl
  | Nat.succ _, Nat.succ _, h => congrArg Nat.succ (natEqb_eq h)
  | 0, Nat.succ _, h => Bool.noConfusion h
  | Nat.succ _, 0, h => Bool.noConfusion h

/-- Constructive integer equality (`0` axioms). -/
def intEqb : Int → Int → Bool
  | Int.ofNat m, Int.ofNat n => natEqb m n
  | Int.negSucc m, Int.negSucc n => natEqb m n
  | Int.ofNat _, Int.negSucc _ => false
  | Int.negSucc _, Int.ofNat _ => false

theorem intEqb_refl : ∀ x : Int, intEqb x x = true
  | Int.ofNat n => natEqb_refl n
  | Int.negSucc n => natEqb_refl n

theorem intEqb_eq : ∀ {x y : Int}, intEqb x y = true → x = y
  | Int.ofNat _, Int.ofNat _, h => congrArg Int.ofNat (natEqb_eq h)
  | Int.negSucc _, Int.negSucc _, h => congrArg Int.negSucc (natEqb_eq h)
  | Int.ofNat _, Int.negSucc _, h => Bool.noConfusion h
  | Int.negSucc _, Int.ofNat _, h => Bool.noConfusion h

/-- Constructive parity predicate (`0` axioms, mirrors `k % 2 == 0`). -/
def natIsEven : Nat → Bool
  | 0 => true
  | 1 => false
  | Nat.succ (Nat.succ n) => natIsEven n

/-- Exact mirror of `preorder.rs:174-185`: even exponent -> `NonNeg`, odd -> preserves base sign. -/
def Sign.pow (s : Sign) (k : Nat) : Sign :=
  if natIsEven k then .nonNeg else s

def Sign.isPos : Sign → Bool
  | .pos => true
  | .nonNeg => false
  | .unknown => false

def Sign.isNonNeg : Sign → Bool
  | .pos => true
  | .nonNeg => true
  | .unknown => false

/-! ### 2. Sign Lattice Algebraic & Soundness Theorems (20+ Public Theorems) -/

theorem sign_le_refl (a : Sign) : Sign.le a a = true := by
  cases a <;> rfl

theorem sign_le_trans {a b c : Sign} (h1 : Sign.le a b = true) (h2 : Sign.le b c = true) :
    Sign.le a c = true := by
  cases a <;> cases b <;> cases c <;>
    first | rfl | exact Bool.noConfusion h1 | exact Bool.noConfusion h2

theorem sign_le_antisymm {a b : Sign} (h1 : Sign.le a b = true) (h2 : Sign.le b a = true) :
    a = b := by
  cases a <;> cases b <;>
    first | rfl | exact Bool.noConfusion h1 | exact Bool.noConfusion h2

theorem sign_le_sound {a b : Sign} {v : Int} (hle : Sign.le a b = true) (hv : a.holds v) :
    b.holds v := by
  cases a with
  | pos =>
    cases b with
    | pos => exact hv
    | nonNeg => exact Int.le_of_lt hv
    | unknown => exact True.intro
  | nonNeg =>
    cases b with
    | pos => exact Bool.noConfusion hle
    | nonNeg => exact hv
    | unknown => exact True.intro
  | unknown =>
    cases b with
    | pos => exact Bool.noConfusion hle
    | nonNeg => exact Bool.noConfusion hle
    | unknown => exact True.intro

theorem sign_join_comm (a b : Sign) : Sign.join a b = Sign.join b a := by
  cases a <;> cases b <;> rfl

theorem sign_join_assoc (a b c : Sign) :
    Sign.join (Sign.join a b) c = Sign.join a (Sign.join b c) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem sign_join_idem (a : Sign) : Sign.join a a = a := by
  cases a <;> rfl

theorem sign_join_unknown_right (a : Sign) : Sign.join a .unknown = .unknown := by
  cases a <;> rfl

theorem sign_join_pos_left (a : Sign) : Sign.join .pos a = a := by
  cases a <;> rfl

theorem sign_join_absorption_meet (a b : Sign) :
    Sign.join a (Sign.meet a b) = a := by
  cases a <;> cases b <;> rfl

theorem sign_meet_absorption_join (a b : Sign) :
    Sign.meet a (Sign.join a b) = a := by
  cases a <;> cases b <;> rfl

theorem sign_join_sound_left {a b : Sign} {v : Int} (h : a.holds v) :
    (Sign.join a b).holds v := by
  cases a with
  | pos =>
    cases b with
    | pos => exact h
    | nonNeg => exact Int.le_of_lt h
    | unknown => exact True.intro
  | nonNeg =>
    cases b with
    | pos => exact h
    | nonNeg => exact h
    | unknown => exact True.intro
  | unknown =>
    cases b <;> exact True.intro

theorem sign_join_sound_right {a b : Sign} {v : Int} (h : b.holds v) :
    (Sign.join a b).holds v := by
  rw [sign_join_comm]
  exact sign_join_sound_left h

theorem sign_join_mono {a1 a2 b1 b2 : Sign}
    (ha : Sign.le a1 a2 = true) (hb : Sign.le b1 b2 = true) :
    Sign.le (Sign.join a1 b1) (Sign.join a2 b2) = true := by
  cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;>
    first | rfl | exact Bool.noConfusion ha | exact Bool.noConfusion hb

theorem sign_add_comm (a b : Sign) : Sign.add a b = Sign.add b a := by
  cases a <;> cases b <;> rfl

theorem sign_add_mono {a1 a2 b1 b2 : Sign}
    (ha : Sign.le a1 a2 = true) (hb : Sign.le b1 b2 = true) :
    Sign.le (Sign.add a1 b1) (Sign.add a2 b2) = true := by
  cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;>
    first | rfl | exact Bool.noConfusion ha | exact Bool.noConfusion hb

theorem sign_add_sound {a b : Sign} {x y : Int}
    (hx : a.holds x) (hy : b.holds y) : (Sign.add a b).holds (x + y) := by
  cases a with
  | pos =>
    cases b with
    | pos => exact int_add_pos_nonneg hx (Int.le_of_lt hy)
    | nonNeg => exact int_add_pos_nonneg hx hy
    | unknown => exact True.intro
  | nonNeg =>
    cases b with
    | pos => exact int_add_nonneg_pos hx hy
    | nonNeg => exact int_add_nonneg_nonneg hx hy
    | unknown => exact True.intro
  | unknown =>
    cases b <;> exact True.intro

theorem sign_mul_comm (a b : Sign) : Sign.mul a b = Sign.mul b a := by
  cases a <;> cases b <;> rfl

theorem sign_mul_mono {a1 a2 b1 b2 : Sign}
    (ha : Sign.le a1 a2 = true) (hb : Sign.le b1 b2 = true) :
    Sign.le (Sign.mul a1 b1) (Sign.mul a2 b2) = true := by
  cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;>
    first | rfl | exact Bool.noConfusion ha | exact Bool.noConfusion hb

theorem sign_mul_sound {a b : Sign} {x y : Int}
    (hx : a.holds x) (hy : b.holds y) : (Sign.mul a b).holds (x * y) := by
  cases a with
  | pos =>
    cases b with
    | pos => exact int_mul_pos hx hy
    | nonNeg => exact int_mul_nonneg (Int.le_of_lt hx) hy
    | unknown => exact True.intro
  | nonNeg =>
    cases b with
    | pos => exact int_mul_nonneg hx (Int.le_of_lt hy)
    | nonNeg => exact int_mul_nonneg hx hy
    | unknown => exact True.intro
  | unknown =>
    cases b <;> exact True.intro

theorem sign_sq_sound {a : Sign} {x : Int} (hx : a.holds x) :
    (Sign.sq a).holds (x * x) := by
  cases a with
  | pos => exact int_mul_pos hx hx
  | nonNeg => exact int_sq_nonneg x
  | unknown => exact int_sq_nonneg x

theorem intAbs_nonneg (x : Int) : (0 : Int) ≤ intAbs x := by
  cases x with
  | ofNat n => exact Int.natCast_nonneg n
  | negSucc n => exact Int.natCast_nonneg (n + 1)

theorem sign_abs_sound {a : Sign} {x : Int} (hx : a.holds x) :
    (Sign.abs a).holds (intAbs x) := by
  cases a with
  | pos =>
    cases x with
    | ofNat n => exact hx
    | negSucc n =>
      exact False.elim (Int.not_lt.mpr (Int.le_of_lt (Int.negSucc_lt_zero n)) hx)
  | nonNeg => exact intAbs_nonneg x
  | unknown => exact intAbs_nonneg x

theorem sign_ofInt_sound (n : Int) : (Sign.ofInt n).holds n := by
  cases n with
  | ofNat k =>
    cases k with
    | zero => exact Int.le_refl 0
    | succ m => exact Int.ofNat_lt.mpr (Nat.zero_lt_succ m)
  | negSucc _ => exact True.intro

theorem intPow_even_nonneg (x : Int) : ∀ m : Nat, (0 : Int) ≤ intPow x (2 * m)
  | 0 => Int.ofNat_le.mpr (Nat.zero_le 1)
  | Nat.succ m => by
    have hstep : 2 * Nat.succ m = Nat.succ (Nat.succ (2 * m)) := by
      rw [Nat.mul_succ]
    rw [hstep]
    change (0 : Int) ≤ x * (x * intPow x (2 * m))
    rw [← Int.mul_assoc]
    exact int_mul_nonneg (int_sq_nonneg x) (intPow_even_nonneg x m)

private theorem intPow_pos {x : Int} (hx : (0 : Int) < x) : ∀ k : Nat, (0 : Int) < intPow x k
  | 0 => Int.ofNat_lt.mpr (Nat.zero_lt_succ 0)
  | Nat.succ k => int_mul_pos hx (intPow_pos hx k)

private theorem intPow_nonneg {x : Int} (hx : (0 : Int) ≤ x) : ∀ k : Nat, (0 : Int) ≤ intPow x k
  | 0 => Int.ofNat_le.mpr (Nat.zero_le 1)
  | Nat.succ k => int_mul_nonneg hx (intPow_nonneg hx k)

private theorem intPow_of_natIsEven (x : Int) :
    ∀ k : Nat, natIsEven k = true → (0 : Int) ≤ intPow x k
  | 0, _ => Int.ofNat_le.mpr (Nat.zero_le 1)
  | 1, h => Bool.noConfusion h
  | Nat.succ (Nat.succ k), h => by
    change (0 : Int) ≤ x * (x * intPow x k)
    rw [← Int.mul_assoc]
    exact int_mul_nonneg (int_sq_nonneg x) (intPow_of_natIsEven x k h)

theorem sign_pow_sound {a : Sign} {x : Int} (hx : a.holds x) (k : Nat) :
    (Sign.pow a k).holds (intPow x k) := by
  unfold Sign.pow
  cases hev : natIsEven k with
  | true => exact intPow_of_natIsEven x k hev
  | false =>
    cases a with
    | pos => exact intPow_pos hx k
    | nonNeg => exact intPow_nonneg hx k
    | unknown => exact True.intro

theorem sign_isPos_sound {s : Sign} {v : Int}
    (hs : s.isPos = true) (hv : s.holds v) : (0 : Int) < v := by
  cases s with
  | pos => exact hv
  | nonNeg => exact Bool.noConfusion hs
  | unknown => exact Bool.noConfusion hs

theorem sign_isNonNeg_sound {s : Sign} {v : Int}
    (hs : s.isNonNeg = true) (hv : s.holds v) : (0 : Int) ≤ v := by
  cases s with
  | pos => exact Int.le_of_lt hv
  | nonNeg => exact hv
  | unknown => exact Bool.noConfusion hs

/-! ### 3. `SExpr` AST & `SignCtx` Abstract Interpreter (`preorder.rs:19-189`) -/

inductive SExpr where
  | num (c : Int)
  | sym (id : Nat)
  | sq (a : SExpr)
  | abs (a : SExpr)
  | add (a b : SExpr)
  | mul (a b : SExpr)
  | pow (a : SExpr) (k : Nat)
  | neg (a : SExpr)
  | sub (a b : SExpr)
  deriving DecidableEq, Repr

/-- Exact finite-list mirror of `preorder.rs::SignCtx` (`pos_vars`, `nonneg_vars`). -/
structure SignCtx where
  posVars : List Nat
  nonnegVars : List Nat
  deriving DecidableEq, Repr

def natMem (x : Nat) : List Nat → Bool
  | [] => false
  | y :: ys => if natEqb x y then true else natMem x ys

/-- Constructive structural equality on `SExpr` (`0` axioms). -/
def sexprEqb : SExpr → SExpr → Bool
  | .num a, .num b => intEqb a b
  | .sym a, .sym b => natEqb a b
  | .sq a, .sq b => sexprEqb a b
  | .abs a, .abs b => sexprEqb a b
  | .add a1 a2, .add b1 b2 => sexprEqb a1 b1 && sexprEqb a2 b2
  | .mul a1 a2, .mul b1 b2 => sexprEqb a1 b1 && sexprEqb a2 b2
  | .pow a k1, .pow b k2 => sexprEqb a b && natEqb k1 k2
  | .neg a, .neg b => sexprEqb a b
  | .sub a1 a2, .sub b1 b2 => sexprEqb a1 b1 && sexprEqb a2 b2
  | .num _, .sym _ | .num _, .sq _ | .num _, .abs _ | .num _, .add _ _
  | .num _, .mul _ _ | .num _, .pow _ _ | .num _, .neg _ | .num _, .sub _ _ => false
  | .sym _, .num _ | .sym _, .sq _ | .sym _, .abs _ | .sym _, .add _ _
  | .sym _, .mul _ _ | .sym _, .pow _ _ | .sym _, .neg _ | .sym _, .sub _ _ => false
  | .sq _, .num _ | .sq _, .sym _ | .sq _, .abs _ | .sq _, .add _ _
  | .sq _, .mul _ _ | .sq _, .pow _ _ | .sq _, .neg _ | .sq _, .sub _ _ => false
  | .abs _, .num _ | .abs _, .sym _ | .abs _, .sq _ | .abs _, .add _ _
  | .abs _, .mul _ _ | .abs _, .pow _ _ | .abs _, .neg _ | .abs _, .sub _ _ => false
  | .add _ _, .num _ | .add _ _, .sym _ | .add _ _, .sq _ | .add _ _, .abs _
  | .add _ _, .mul _ _ | .add _ _, .pow _ _ | .add _ _, .neg _ | .add _ _, .sub _ _ => false
  | .mul _ _, .num _ | .mul _ _, .sym _ | .mul _ _, .sq _ | .mul _ _, .abs _
  | .mul _ _, .add _ _ | .mul _ _, .pow _ _ | .mul _ _, .neg _ | .mul _ _, .sub _ _ => false
  | .pow _ _, .num _ | .pow _ _, .sym _ | .pow _ _, .sq _ | .pow _ _, .abs _
  | .pow _ _, .add _ _ | .pow _ _, .mul _ _ | .pow _ _, .neg _ | .pow _ _, .sub _ _ => false
  | .neg _, .num _ | .neg _, .sym _ | .neg _, .sq _ | .neg _, .abs _
  | .neg _, .add _ _ | .neg _, .mul _ _ | .neg _, .pow _ _ | .neg _, .sub _ _ => false
  | .sub _ _, .num _ | .sub _ _, .sym _ | .sub _ _, .sq _ | .sub _ _, .abs _
  | .sub _ _, .add _ _ | .sub _ _, .mul _ _ | .sub _ _, .pow _ _ | .sub _ _, .neg _ => false

private theorem bool_and_l {a b : Bool} (h : (a && b) = true) : a = true := by
  cases a with
  | true => rfl
  | false => exact Bool.noConfusion h

private theorem bool_and_r {a b : Bool} (h : (a && b) = true) : b = true := by
  cases a with
  | true => exact h
  | false => exact Bool.noConfusion h

theorem sexprEqb_refl : ∀ e : SExpr, sexprEqb e e = true
  | .num c => intEqb_refl c
  | .sym i => natEqb_refl i
  | .sq a => sexprEqb_refl a
  | .abs a => sexprEqb_refl a
  | .add a b => by
    change sexprEqb a a && sexprEqb b b = true
    rw [sexprEqb_refl a, sexprEqb_refl b]; rfl
  | .mul a b => by
    change sexprEqb a a && sexprEqb b b = true
    rw [sexprEqb_refl a, sexprEqb_refl b]; rfl
  | .pow a k => by
    change sexprEqb a a && natEqb k k = true
    rw [sexprEqb_refl a, natEqb_refl k]; rfl
  | .neg a => sexprEqb_refl a
  | .sub a b => by
    change sexprEqb a a && sexprEqb b b = true
    rw [sexprEqb_refl a, sexprEqb_refl b]; rfl

theorem sexprEqb_eq : ∀ {e1 e2 : SExpr}, sexprEqb e1 e2 = true → e1 = e2
  | .num _, .num _, h => congrArg SExpr.num (intEqb_eq h)
  | .sym _, .sym _, h => congrArg SExpr.sym (natEqb_eq h)
  | .sq _, .sq _, h => congrArg SExpr.sq (sexprEqb_eq h)
  | .abs _, .abs _, h => congrArg SExpr.abs (sexprEqb_eq h)
  | .add _ _, .add _ _, h => by
    rw [sexprEqb_eq (bool_and_l h), sexprEqb_eq (bool_and_r h)]
  | .mul _ _, .mul _ _, h => by
    rw [sexprEqb_eq (bool_and_l h), sexprEqb_eq (bool_and_r h)]
  | .pow _ _, .pow _ _, h => by
    rw [sexprEqb_eq (bool_and_l h), natEqb_eq (bool_and_r h)]
  | .neg _, .neg _, h => congrArg SExpr.neg (sexprEqb_eq h)
  | .sub _ _, .sub _ _, h => by
    rw [sexprEqb_eq (bool_and_l h), sexprEqb_eq (bool_and_r h)]
  | .num _, .sym _, h | .num _, .sq _, h | .num _, .abs _, h | .num _, .add _ _, h
  | .num _, .mul _ _, h | .num _, .pow _ _, h | .num _, .neg _, h | .num _, .sub _ _, h => Bool.noConfusion h
  | .sym _, .num _, h | .sym _, .sq _, h | .sym _, .abs _, h | .sym _, .add _ _, h
  | .sym _, .mul _ _, h | .sym _, .pow _ _, h | .sym _, .neg _, h | .sym _, .sub _ _, h => Bool.noConfusion h
  | .sq _, .num _, h | .sq _, .sym _, h | .sq _, .abs _, h | .sq _, .add _ _, h
  | .sq _, .mul _ _, h | .sq _, .pow _ _, h | .sq _, .neg _, h | .sq _, .sub _ _, h => Bool.noConfusion h
  | .abs _, .num _, h | .abs _, .sym _, h | .abs _, .sq _, h | .abs _, .add _ _, h
  | .abs _, .mul _ _, h | .abs _, .pow _ _, h | .abs _, .neg _, h | .abs _, .sub _ _, h => Bool.noConfusion h
  | .add _ _, .num _, h | .add _ _, .sym _, h | .add _ _, .sq _, h | .add _ _, .abs _, h
  | .add _ _, .mul _ _, h | .add _ _, .pow _ _, h | .add _ _, .neg _, h | .add _ _, .sub _ _, h => Bool.noConfusion h
  | .mul _ _, .num _, h | .mul _ _, .sym _, h | .mul _ _, .sq _, h | .mul _ _, .abs _, h
  | .mul _ _, .add _ _, h | .mul _ _, .pow _ _, h | .mul _ _, .neg _, h | .mul _ _, .sub _ _, h => Bool.noConfusion h
  | .pow _ _, .num _, h | .pow _ _, .sym _, h | .pow _ _, .sq _, h | .pow _ _, .abs _, h
  | .pow _ _, .add _ _, h | .pow _ _, .mul _ _, h | .pow _ _, .neg _, h | .pow _ _, .sub _ _, h => Bool.noConfusion h
  | .neg _, .num _, h | .neg _, .sym _, h | .neg _, .sq _, h | .neg _, .abs _, h
  | .neg _, .add _ _, h | .neg _, .mul _ _, h | .neg _, .pow _ _, h | .neg _, .sub _ _, h => Bool.noConfusion h
  | .sub _ _, .num _, h | .sub _ _, .sym _, h | .sub _ _, .sq _, h | .sub _ _, .abs _, h
  | .sub _ _, .add _ _, h | .sub _ _, .mul _ _, h | .sub _ _, .pow _ _, h | .sub _ _, .neg _, h => Bool.noConfusion h

/-- Variable sign lookup mirroring `preorder.rs:86-96`: `pos_vars` checked before `nonneg_vars`. -/
def SignCtx.lookup (ctx : SignCtx) (id : Nat) : Sign :=
  if natMem id ctx.posVars then .pos
  else if natMem id ctx.nonnegVars then .nonNeg
  else .unknown

def evalExpr (env : Nat → Int) : SExpr → Int
  | .num c => c
  | .sym i => env i
  | .sq a => let v := evalExpr env a; v * v
  | .abs a => intAbs (evalExpr env a)
  | .add a b => evalExpr env a + evalExpr env b
  | .mul a b => evalExpr env a * evalExpr env b
  | .pow a k => intPow (evalExpr env a) k
  | .neg a => -(evalExpr env a)
  | .sub a b => evalExpr env a - evalExpr env b

/-- Exact mirror of `SignCtx::eval_node` in `rust/egg_simplifier/src/preorder.rs:47-189`.
    Note: `Sq(_)` and `Abs(_)` unconditionally evaluate to `.nonNeg`, and `Neg`/`Sub`
    conservatively evaluate to `.unknown`, matching Rust `preorder.rs` byte-for-byte. -/
def evalSign (ctx : SignCtx) : SExpr → Sign
  | .num c => Sign.ofInt c
  | .sym i => ctx.lookup i
  | .sq _ => .nonNeg
  | .abs _ => .nonNeg
  | .add a b => Sign.add (evalSign ctx a) (evalSign ctx b)
  | .mul a b => Sign.mul (evalSign ctx a) (evalSign ctx b)
  | .pow a k => Sign.pow (evalSign ctx a) k
  | .neg _ => .unknown
  | .sub _ _ => .unknown

def CtxSound (ctx : SignCtx) (env : Nat → Int) : Prop :=
  ∀ i, (ctx.lookup i).holds (env i)

theorem signCtx_pos_overrides_nonneg (ctx : SignCtx) (i : Nat)
    (h : natMem i ctx.posVars = true) : ctx.lookup i = .pos := by
  unfold SignCtx.lookup
  rw [h]
  rfl

theorem evalSign_sound (ctx : SignCtx) (env : Nat → Int) (hctx : CtxSound ctx env) :
    ∀ e : SExpr, (evalSign ctx e).holds (evalExpr env e)
  | .num c => sign_ofInt_sound c
  | .sym i => hctx i
  | .sq a => int_sq_nonneg (evalExpr env a)
  | .abs a => intAbs_nonneg (evalExpr env a)
  | .add a b => sign_add_sound (evalSign_sound ctx env hctx a) (evalSign_sound ctx env hctx b)
  | .mul a b => sign_mul_sound (evalSign_sound ctx env hctx a) (evalSign_sound ctx env hctx b)
  | .pow a k => sign_pow_sound (evalSign_sound ctx env hctx a) k
  | .neg _ => True.intro
  | .sub _ _ => True.intro

theorem evalSign_pos_imp_pos {ctx : SignCtx} {env : Nat → Int} {e : SExpr}
    (hctx : CtxSound ctx env) (h : evalSign ctx e = .pos) : (0 : Int) < evalExpr env e := by
  have hs := evalSign_sound ctx env hctx e
  rw [h] at hs
  exact hs

theorem evalSign_nonNeg_imp_nonNeg {ctx : SignCtx} {env : Nat → Int} {e : SExpr}
    (hctx : CtxSound ctx env) (h : evalSign ctx e = .nonNeg) : (0 : Int) ≤ evalExpr env e := by
  have hs := evalSign_sound ctx env hctx e
  rw [h] at hs
  exact hs

theorem evalSign_isNonNeg_imp_nonNeg {ctx : SignCtx} {env : Nat → Int} {e : SExpr}
    (hctx : CtxSound ctx env) (h : (evalSign ctx e).isNonNeg = true) :
    (0 : Int) ≤ evalExpr env e :=
  sign_isNonNeg_sound h (evalSign_sound ctx env hctx e)

theorem evalSign_ctx_mono {ctx1 ctx2 : SignCtx}
    (hsub : ∀ i, Sign.le (ctx1.lookup i) (ctx2.lookup i) = true) :
    ∀ e : SExpr, Sign.le (evalSign ctx1 e) (evalSign ctx2 e) = true
  | .num _ => sign_le_refl _
  | .sym i => hsub i
  | .sq _ => sign_le_refl .nonNeg
  | .abs _ => sign_le_refl .nonNeg
  | .add a b => sign_add_mono (evalSign_ctx_mono hsub a) (evalSign_ctx_mono hsub b)
  | .mul a b => sign_mul_mono (evalSign_ctx_mono hsub a) (evalSign_ctx_mono hsub b)
  | .pow a k => by
    unfold evalSign Sign.pow
    cases natIsEven k with
    | true => exact sign_le_refl .nonNeg
    | false => exact evalSign_ctx_mono hsub a
  | .neg _ => sign_le_refl .unknown
  | .sub _ _ => sign_le_refl .unknown

end NeuralDecompileCert
