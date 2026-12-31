/-
  TropicalMicroscopeV21.lean — Pure-Init Lean 4.37.0 Universal Monotone Higher-Order Tropical Microscopes
  NeuralDecompile v2.1.0 (Targets 4.4d & 4.4e).

  ZERO Mathlib. ZERO Classical.choice. ZERO Quot.sound. ZERO sorryAx. ZERO native_decide.
  Proves universal monotone convergence of infinite k-step exact integer Collatz-Wielandt towers:
    - Target 4.4d: k-step iterated A^2 tower (`... <= iterA2Bound G (k+1) <= iterA2Bound G k <= ... <= R_max <= Q_max <= S_max <= min(2m-(n-1), P_max, Delta^2)`).
    - Target 4.4e: k-step iterated Signless Laplacian `Q = D + A` tower (`... <= iterQBound G (k+1) <= iterQBound G k <= ... <= Q_3 <= Q_2 <= Merris <= 2*Delta`),
      bounding BOTH the signless Laplacian `q_1(G)` AND the combinatorial Laplacian `mu_1(G)`,
      with universal domination `min(Q_2, tri_lap) <= min(Merris, tri_lap) <= min(n, 2*Delta)`
      and concrete kernel-checked strict separation witnesses (`R_max < Q_max`, `4.4e < 4.4c`, `Q_3 < Q_2 < Merris`).
-/
import NeuralDecompileCert.TropicalMicroscope

namespace NeuralDecompileCert.TropicalMicroscopeV21

open NeuralDecompileCert.TropicalMicroscope

-- ============================================================================
-- 1. PURE-INIT INTEGER ABSOLUTE VALUE, CEILING DIVISION, AND MAX-OVER-FIN
-- ============================================================================

def absInt (x : Int) : Int :=
  match decide (0 ≤ x) with
  | true => x
  | false => -x

theorem absInt_nonneg (x : Int) : 0 ≤ absInt x := by
  dsimp only [absInt]
  cases h : decide (0 ≤ x) with
  | true => exact of_decide_eq_true h
  | false => exact Int.neg_nonneg_of_nonpos (Int.le_of_lt (Int.lt_of_not_ge (of_decide_eq_false h)))

theorem absInt_sq (x : Int) : absInt x * absInt x = x * x := by
  dsimp only [absInt]
  cases decide (0 ≤ x) with
  | true => rfl
  | false => exact Int.neg_mul_neg x x

theorem neg_mul_le_absInt_mul (a b : Int) : -(a * b) ≤ absInt a * absInt b := by
  dsimp only [absInt]
  cases ha : decide (0 ≤ a) with
  | true =>
    have ha0 : 0 ≤ a := of_decide_eq_true ha
    cases hb : decide (0 ≤ b) with
    | true =>
      have hb0 : 0 ≤ b := of_decide_eq_true hb
      have hab : 0 ≤ a * b := Int.mul_nonneg ha0 hb0
      exact Int.le_trans (Int.neg_nonpos_of_nonneg hab) hab
    | false =>
      have hbneg : 0 ≤ -b := Int.neg_nonneg_of_nonpos (Int.le_of_lt (Int.lt_of_not_ge (of_decide_eq_false hb)))
      have _ := hbneg
      rw [Int.mul_neg]
      exact Int.le_refl (-(a * b))
  | false =>
    have haneg : 0 ≤ -a := Int.neg_nonneg_of_nonpos (Int.le_of_lt (Int.lt_of_not_ge (of_decide_eq_false ha)))
    cases hb : decide (0 ≤ b) with
    | true =>
      rw [Int.neg_mul]
      exact Int.le_refl (-(a * b))
    | false =>
      have hbneg : 0 ≤ -b := Int.neg_nonneg_of_nonpos (Int.le_of_lt (Int.lt_of_not_ge (of_decide_eq_false hb)))
      have hpos : 0 ≤ (-a) * (-b) := Int.mul_nonneg haneg hbneg
      rw [Int.neg_mul_neg] at hpos
      rw [Int.neg_mul_neg]
      exact Int.le_trans (Int.neg_nonpos_of_nonneg hpos) hpos

theorem sq_sub_le_sq_abs_add (a b : Int) :
    (a - b) * (a - b) ≤ (absInt a + absInt b) * (absInt a + absInt b) := by
  have hlhs : (a - b) * (a - b) = (a * a + b * b) + 2 * (-(a * b)) := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm b a]
    rw [int_two_mul_eq_add (-(a * b))]
    rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.neg_add, Int.neg_neg]
    rw [Int.add_assoc (a * a) (-(a * b)) (-(a * b) + b * b)]
    rw [← Int.add_assoc (-(a * b)) (-(a * b)) (b * b)]
    rw [Int.add_comm (-(a * b) + -(a * b)) (b * b)]
    rw [← Int.add_assoc (a * a) (b * b) (-(a * b) + -(a * b))]
  have hrhs : (absInt a + absInt b) * (absInt a + absInt b) =
      (a * a + b * b) + 2 * (absInt a * absInt b) := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add, absInt_sq a, absInt_sq b, Int.mul_comm (absInt b) (absInt a)]
    rw [int_two_mul_eq_add (absInt a * absInt b)]
    rw [Int.add_assoc (a * a) (absInt a * absInt b) (absInt a * absInt b + b * b)]
    rw [← Int.add_assoc (absInt a * absInt b) (absInt a * absInt b) (b * b)]
    rw [Int.add_comm (absInt a * absInt b + absInt a * absInt b) (b * b)]
    rw [← Int.add_assoc (a * a) (b * b) (absInt a * absInt b + absInt a * absInt b)]
  rw [hlhs, hrhs]
  exact Int.add_le_add_left
    (Int.mul_le_mul_of_nonneg_left (neg_mul_le_absInt_mul a b) (show (0 : Int) ≤ 2 by decide))
    (a * a + b * b)

theorem sumSq_absInt (n : Nat) (x : Nat → Int) :
    sumSq n (fun u => absInt (x u)) = sumSq n x := by
  dsimp only [sumSq]
  apply sumFin_congr
  intro u _
  exact absInt_sq (x u)

/-- Exact integer ceiling division `ceil(num / den)` for `0 ≤ num` and `0 < den`. -/
def ceilDivNonneg (num den : Int) : Int :=
  Int.ofNat ((num + den - 1).toNat / den.toNat)

theorem ceilDivNonneg_nonneg (num den : Int) : 0 ≤ ceilDivNonneg num den :=
  Int.natCast_nonneg _

private theorem nat_le_ceilDiv_mul (m d' : Nat) :
    m ≤ ((m + d') / (d' + 1)) * (d' + 1) := by
  have hdm : (d' + 1) * ((m + d') / (d' + 1)) + (m + d') % (d' + 1) = m + d' :=
    Nat.div_add_mod (m + d') (d' + 1)
  have hmod : (m + d') % (d' + 1) ≤ d' :=
    Nat.le_of_lt_succ (Nat.mod_lt (m + d') (Nat.succ_pos d'))
  have hle : (d' + 1) * ((m + d') / (d' + 1)) + (m + d') % (d' + 1) ≤
      (d' + 1) * ((m + d') / (d' + 1)) + d' :=
    Nat.add_le_add_left hmod ((d' + 1) * ((m + d') / (d' + 1)))
  rw [hdm] at hle
  have h1 : m ≤ (d' + 1) * ((m + d') / (d' + 1)) := Nat.le_of_add_le_add_right hle
  rw [Nat.mul_comm] at h1
  exact h1

private theorem nat_ceilDiv_le_of_le_mul (m d' b : Nat) (hle : m ≤ b * (d' + 1)) :
    (m + d') / (d' + 1) ≤ b := by
  have h1 : m + d' ≤ b * (d' + 1) + d' := Nat.add_le_add_right hle d'
  have h2 : b * (d' + 1) + d' < (b + 1) * (d' + 1) := by
    rw [Nat.add_mul, Nat.one_mul]
    exact Nat.add_lt_add_left (Nat.lt_succ_self d') (b * (d' + 1))
  have hlt : m + d' < (b + 1) * (d' + 1) := Nat.lt_of_le_of_lt h1 h2
  have hdm : (d' + 1) * ((m + d') / (d' + 1)) ≤ m + d' := by
    have h := Nat.div_add_mod (m + d') (d' + 1)
    have hle0 := Nat.le_add_right ((d' + 1) * ((m + d') / (d' + 1))) ((m + d') % (d' + 1))
    rw [h] at hle0
    exact hle0
  have hmul : (d' + 1) * ((m + d') / (d' + 1)) < (d' + 1) * (b + 1) := by
    rw [Nat.mul_comm (d' + 1) (b + 1)]
    exact Nat.lt_of_le_of_lt hdm hlt
  have hq : (m + d') / (d' + 1) < b + 1 := by
    cases Nat.lt_or_ge ((m + d') / (d' + 1)) (b + 1) with
    | inl h => exact h
    | inr hge =>
      have hle_m : (d' + 1) * (b + 1) ≤ (d' + 1) * ((m + d') / (d' + 1)) :=
        Nat.mul_le_mul_left (d' + 1) hge
      exact False.elim (Nat.not_le_of_gt hmul hle_m)
  exact Nat.le_of_lt_succ hq

private theorem int_ofNat_add_succ_sub_one (m d' : Nat) :
    Int.ofNat m + Int.ofNat (d' + 1) - 1 = Int.ofNat (m + d') := by
  have h1 : Int.ofNat m + Int.ofNat (d' + 1) = Int.ofNat (m + (d' + 1)) := rfl
  have h2 : m + (d' + 1) = (m + d') + 1 := Nat.add_assoc m d' 1
  rw [h1, h2]
  have h3 : Int.ofNat ((m + d') + 1) = Int.ofNat (m + d') + 1 := rfl
  rw [h3, Int.sub_eq_add_neg, Int.add_assoc, Int.add_right_neg, Int.add_zero]

theorem le_ceilDivNonneg_mul {num den : Int} (hnum : 0 ≤ num) (hden : 0 < den) :
    num ≤ ceilDivNonneg num den * den := by
  cases num with
  | negSucc _ => exact False.elim (by cases hnum)
  | ofNat m =>
    cases den with
    | negSucc _ => exact False.elim (by cases hden)
    | ofNat d =>
      cases d with
      | zero => exact False.elim (by cases hden)
      | succ d' =>
        dsimp only [ceilDivNonneg]
        rw [int_ofNat_add_succ_sub_one m d']
        change Int.ofNat m ≤ Int.ofNat (((m + d') / (d' + 1)) * (d' + 1))
        exact Int.ofNat_le.mpr (nat_le_ceilDiv_mul m d')

theorem ceilDivNonneg_le_of_le_mul {num den B : Int}
    (hnum : 0 ≤ num) (hden : 0 < den) (hB : 0 ≤ B) (hle : num ≤ B * den) :
    ceilDivNonneg num den ≤ B := by
  cases num with
  | negSucc _ => exact False.elim (by cases hnum)
  | ofNat m =>
    cases den with
    | negSucc _ => exact False.elim (by cases hden)
    | ofNat d =>
      cases d with
      | zero => exact False.elim (by cases hden)
      | succ d' =>
        cases B with
        | negSucc _ => exact False.elim (by cases hB)
        | ofNat b =>
          dsimp only [ceilDivNonneg]
          rw [int_ofNat_add_succ_sub_one m d']
          have hnat : m ≤ b * (d' + 1) := Int.ofNat_le.mp hle
          exact Int.ofNat_le.mpr (nat_ceilDiv_le_of_le_mul m d' b hnat)

theorem le_ceilDivNonneg_of_lt {num den q : Int}
    (hnum : 0 ≤ num) (hden : 0 < den) (hlo : (q - 1) * den < num) :
    q ≤ ceilDivNonneg num den := by
  cases hd : decide (q ≤ ceilDivNonneg num den) with
  | true => exact of_decide_eq_true hd
  | false =>
    have hlt : ceilDivNonneg num den < q := Int.lt_of_not_ge (of_decide_eq_false hd)
    have hle1 : ceilDivNonneg num den ≤ q - 1 := by
      have hsub : 0 < q - ceilDivNonneg num den := Int.sub_pos.mpr hlt
      have h1 : 1 ≤ q - ceilDivNonneg num den := by
        cases hdiff : q - ceilDivNonneg num den with
        | negSucc _ => rw [hdiff] at hsub; exact False.elim (by cases hsub)
        | ofNat k =>
          cases k with
          | zero => rw [hdiff] at hsub; exact False.elim (by cases hsub)
          | succ k' => exact Int.ofNat_le.mpr (Nat.succ_le_succ (Nat.zero_le k'))
      have h2 : 0 ≤ (q - 1) - ceilDivNonneg num den := by
        have hrew : (q - 1) - ceilDivNonneg num den = (q - ceilDivNonneg num den) - 1 := by
          rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.sub_eq_add_neg]
          rw [Int.add_assoc, Int.add_comm (-1) (-ceilDivNonneg num den), ← Int.add_assoc]
        rw [hrew]
        exact int_sub_nonneg_of_le h1
      exact int_le_of_sub_nonneg h2
    have hmul : ceilDivNonneg num den * den ≤ (q - 1) * den :=
      Int.mul_le_mul_of_nonneg_right hle1 (Int.le_of_lt hden)
    have hnum_le : num ≤ (q - 1) * den := Int.le_trans (le_ceilDivNonneg_mul hnum hden) hmul
    exact False.elim (Int.not_le.mpr hlo hnum_le)

/-- Maximum of `f : Nat → Int` on `{0, ..., n - 1}` (0 when `n = 0`). -/
def maxFin : (n : Nat) → (Nat → Int) → Int
  | 0, _ => 0
  | k + 1, f => f (argmaxFin (k + 1) f)

theorem maxFin_nonneg {n : Nat} {f : Nat → Int} (hf : ∀ u, u < n → 0 ≤ f u) :
    0 ≤ maxFin n f := by
  cases n with
  | zero => exact Int.le_refl 0
  | succ k => exact hf (argmaxFin (k + 1) f) (argmaxFin_lt k f)

theorem le_maxFin {n : Nat} (f : Nat → Int) {u : Nat} (hu : u < n) :
    f u ≤ maxFin n f := by
  cases n with
  | zero => exact False.elim (Nat.not_lt_zero u hu)
  | succ k => exact argmaxFin_ge k f u hu

theorem maxFin_le_of_nonneg {n : Nat} {f : Nat → Int} {B : Int}
    (hB0 : 0 ≤ B) (hB : ∀ u, u < n → f u ≤ B) :
    maxFin n f ≤ B := by
  cases n with
  | zero => exact hB0
  | succ k => exact hB (argmaxFin (k + 1) f) (argmaxFin_lt k f)

theorem maxFin_le_of_pos {n : Nat} (hn : 0 < n) {f : Nat → Int} {B : Int}
    (hB : ∀ u, u < n → f u ≤ B) :
    maxFin n f ≤ B := by
  cases n with
  | zero => exact False.elim (Nat.lt_irrefl 0 hn)
  | succ k => exact hB (argmaxFin (k + 1) f) (argmaxFin_lt k f)

-- ============================================================================
-- 2. TARGET 4.4d: UNIVERSAL k-STEP ITERATED A^2 COLLATZ-WIELANDT MONOTONE TOWER
-- ============================================================================

def iterA2Vec {n : Nat} (G : SimpleGraph n) : Nat → Nat → Int
  | 0 => sVec G
  | k + 1 => matMulA2 G (iterA2Vec G k)

def iterA2Bound {n : Nat} (G : SimpleGraph n) (k : Nat) : Int :=
  maxFin n (fun u => ceilDivNonneg (matMulA2 G (iterA2Vec G k) u) (iterA2Vec G k u))

def qMaxBound {n : Nat} (G : SimpleGraph n) : Int :=
  iterA2Bound G 0

def rMaxBound {n : Nat} (G : SimpleGraph n) : Int :=
  iterA2Bound G 1

def sMaxBound {n : Nat} (G : SimpleGraph n) : Int :=
  maxFin n (sVec G)

def decompiledTarget44d (r_max : Int) : Int :=
  r_max

theorem sVec_pos {n : Nat} (G : SimpleGraph n)
    (hconn : ∀ u, u < n → 1 ≤ deg G u) (u : Nat) (hu : u < n) :
    0 < sVec G u := by
  have h1 : deg G u ≤ sVec G u := by
    dsimp only [deg, sVec]
    apply sumFin_le
    intro v hv
    have hm := Int.mul_le_mul_of_nonneg_left (hconn v hv) (adjInt_nonneg G u v)
    rw [Int.mul_one] at hm
    exact hm
  exact Int.lt_of_lt_of_le (by decide) (Int.le_trans (hconn u hu) h1)

theorem matMulA_ge_deg {n : Nat} (G : SimpleGraph n)
    (w : Nat → Int) (hw : ∀ u, u < n → 1 ≤ w u) (u : Nat) :
    deg G u ≤ matMulA G w u := by
  dsimp only [deg, matMulA]
  apply sumFin_le
  intro v hv
  have hm := Int.mul_le_mul_of_nonneg_left (hw v hv) (adjInt_nonneg G u v)
  rw [Int.mul_one] at hm
  exact hm

theorem int_one_le_of_pos {x : Int} (hx : 0 < x) : 1 ≤ x := by
  cases x with
  | negSucc _ => exact False.elim (by cases hx)
  | ofNat m =>
    cases m with
    | zero => exact False.elim (by cases hx)
    | succ m' => exact Int.ofNat_le.mpr (Nat.succ_le_succ (Nat.zero_le m'))

theorem iterA2Vec_pos {n : Nat} (G : SimpleGraph n)
    (hconn : ∀ u, u < n → 1 ≤ deg G u) :
    ∀ (k : Nat) (u : Nat), u < n → 0 < iterA2Vec G k u
  | 0, u, hu => sVec_pos G hconn u hu
  | k + 1, u, hu => by
    dsimp only [iterA2Vec, matMulA2]
    have h1 : ∀ v, v < n → 1 ≤ iterA2Vec G k v :=
      fun v hv => int_one_le_of_pos (iterA2Vec_pos G hconn k v hv)
    have h2 : ∀ v, v < n → 1 ≤ matMulA G (iterA2Vec G k) v :=
      fun v hv => Int.le_trans (hconn v hv) (matMulA_ge_deg G (iterA2Vec G k) h1 v)
    have h3 : deg G u ≤ matMulA G (matMulA G (iterA2Vec G k)) u :=
      matMulA_ge_deg G (matMulA G (iterA2Vec G k)) h2 u
    exact Int.lt_of_lt_of_le (by decide) (Int.le_trans (hconn u hu) h3)

theorem iterA2Bound_nonneg {n : Nat} (G : SimpleGraph n) (k : Nat) :
    0 ≤ iterA2Bound G k :=
  maxFin_nonneg (fun _ _ => ceilDivNonneg_nonneg _ _)

theorem iterA2Bound_spec {n : Nat} (G : SimpleGraph n)
    (hconn : ∀ u, u < n → 1 ≤ deg G u) (k : Nat) (u : Nat) (hu : u < n) :
    matMulA2 G (iterA2Vec G k) u ≤ iterA2Bound G k * iterA2Vec G k u := by
  have hwpos : 0 < iterA2Vec G k u := iterA2Vec_pos G hconn k u hu
  have hnum_nonneg : 0 ≤ matMulA2 G (iterA2Vec G k) u :=
    Int.le_of_lt (iterA2Vec_pos G hconn (k + 1) u hu)
  have h1 : matMulA2 G (iterA2Vec G k) u ≤
      ceilDivNonneg (matMulA2 G (iterA2Vec G k) u) (iterA2Vec G k u) * iterA2Vec G k u :=
    le_ceilDivNonneg_mul hnum_nonneg hwpos
  have h2 : ceilDivNonneg (matMulA2 G (iterA2Vec G k) u) (iterA2Vec G k u) ≤ iterA2Bound G k :=
    le_maxFin (fun v => ceilDivNonneg (matMulA2 G (iterA2Vec G k) v) (iterA2Vec G k v)) hu
  exact Int.le_trans h1 (Int.mul_le_mul_of_nonneg_right h2 (Int.le_of_lt hwpos))

/-- UNIVERSAL k-STEP ITERATED A^2 RAYLEIGH BOUND:
    For EVERY simple graph G with minDeg >= 1, EVERY step k : Nat, and EVERY vector x,
    `lambda_1(G)^2 <= iterA2Bound G k` in exact cleared integer Rayleigh form. -/
theorem rayleigh_iterA2_universal {n : Nat} (G : SimpleGraph n)
    (hconn : ∀ u, u < n → 1 ≤ deg G u) (k : Nat) (x : Nat → Int) :
    quadFormA G x * quadFormA G x ≤ iterA2Bound G k * (sumSq n x * sumSq n x) :=
  rayleigh_a2_weighted_bound G (iterA2Vec G k) (iterA2Vec_pos G hconn k)
    (iterA2Bound G k) (iterA2Bound_spec G hconn k) x

/-- UNIVERSAL MONOTONE TIGHTENING OF THE A^2 COLLATZ-WIELANDT TOWER:
    For EVERY simple graph G with minDeg >= 1 and EVERY step k : Nat,
    `iterA2Bound G (k + 1) <= iterA2Bound G k`. -/
theorem iterA2Bound_antitone_step {n : Nat} (G : SimpleGraph n)
    (hconn : ∀ u, u < n → 1 ≤ deg G u) (k : Nat) :
    iterA2Bound G (k + 1) ≤ iterA2Bound G k := by
  dsimp only [iterA2Bound]
  apply maxFin_le_of_nonneg (iterA2Bound_nonneg G k)
  intro u hu
  have hnum_nonneg : 0 ≤ matMulA2 G (iterA2Vec G (k + 1)) u :=
    Int.le_of_lt (iterA2Vec_pos G hconn (k + 2) u hu)
  have hden_pos : 0 < iterA2Vec G (k + 1) u := iterA2Vec_pos G hconn (k + 1) u hu
  apply ceilDivNonneg_le_of_le_mul hnum_nonneg hden_pos (iterA2Bound_nonneg G k)
  rw [matMulA2_eq_entryA2 G (iterA2Vec G (k + 1)) u]
  have hstep :
      sumFin n (fun v => entryA2 G u v * iterA2Vec G (k + 1) v) ≤
      sumFin n (fun v => entryA2 G u v * (iterA2Bound G k * iterA2Vec G k v)) := by
    apply sumFin_le
    intro v hv
    exact Int.mul_le_mul_of_nonneg_left (iterA2Bound_spec G hconn k v hv) (entryA2_nonneg G u v)
  have hrhs :
      sumFin n (fun v => entryA2 G u v * (iterA2Bound G k * iterA2Vec G k v)) =
      iterA2Bound G k * iterA2Vec G (k + 1) u := by
    dsimp only [iterA2Vec]
    rw [matMulA2_eq_entryA2 G (iterA2Vec G k) u, ← sumFin_mul_left]
    apply sumFin_congr
    intro v _
    exact Int.mul_left_comm (entryA2 G u v) (iterA2Bound G k) (iterA2Vec G k v)
  rw [← hrhs]
  exact hstep

theorem iterA2Bound_antitone {n : Nat} (G : SimpleGraph n)
    (hconn : ∀ u, u < n → 1 ≤ deg G u) {j k : Nat} (hjk : j ≤ k) :
    iterA2Bound G k ≤ iterA2Bound G j := by
  induction hjk with
  | refl => exact Int.le_refl _
  | step _ ih => exact Int.le_trans (iterA2Bound_antitone_step G hconn _) ih

theorem qMaxBound_le_sMaxBound {n : Nat} (G : SimpleGraph n)
    (hconn : ∀ u, u < n → 1 ≤ deg G u) :
    qMaxBound G ≤ sMaxBound G := by
  have hs0 : 0 ≤ sMaxBound G := maxFin_nonneg (fun u hu => Int.le_of_lt (sVec_pos G hconn u hu))
  dsimp only [qMaxBound, iterA2Bound]
  apply maxFin_le_of_nonneg hs0
  intro u hu
  have hnum_nonneg : 0 ≤ matMulA2 G (iterA2Vec G 0) u :=
    Int.le_of_lt (iterA2Vec_pos G hconn 1 u hu)
  have hden_pos : 0 < iterA2Vec G 0 u := iterA2Vec_pos G hconn 0 u hu
  apply ceilDivNonneg_le_of_le_mul hnum_nonneg hden_pos hs0
  exact qMax_dom_sMax_universal G (sMaxBound G) (fun v hv => le_maxFin (sVec G) hv) u

/-- Target 4.4d universal hierarchy:
    `R_max <= Q_max <= S_max <= min(2m - (n - 1), P_max, Delta^2)`. -/
theorem rMax_le_qMax_universal {n : Nat} (G : SimpleGraph n)
    (hn : 0 < n)
    (hconn : ∀ u, u < n → 1 ≤ deg G u)
    (Delta Pmax : Int)
    (hP : ∀ u v, u < n → v < n → G.adj u v = true → deg G u * deg G v ≤ Pmax)
    (hPD : Pmax ≤ Delta * Delta) :
    rMaxBound G ≤ qMaxBound G ∧
    qMaxBound G ≤ sMaxBound G ∧
    sMaxBound G ≤ minInt (twoM G - (Int.ofNat n - 1)) (minInt Pmax (Delta * Delta)) := by
  refine ⟨iterA2Bound_antitone_step G hconn 0, qMaxBound_le_sMaxBound G hconn, ?_⟩
  apply maxFin_le_of_pos hn
  intro u hu
  have hH : sVec G u ≤ twoM G - (Int.ofNat n - 1) := sVec_le_hong_universal G hconn u hu
  have hPm : sVec G u ≤ Pmax := sVec_le_pMax_universal G hconn Pmax hP u hu
  exact le_minInt hH (le_minInt hPm (Int.le_trans hPm hPD))

theorem decompiled_44d_sound_and_dominates_44a {n : Nat} (G : SimpleGraph n)
    (hn : 0 < n)
    (hconn : ∀ u, u < n → 1 ≤ deg G u)
    (Delta Pmax : Int)
    (hP : ∀ u v, u < n → v < n → G.adj u v = true → deg G u * deg G v ≤ Pmax)
    (hPD : Pmax ≤ Delta * Delta)
    (x : Nat → Int) :
    quadFormA G x * quadFormA G x ≤
      decompiledTarget44d (rMaxBound G) * (sumSq n x * sumSq n x) ∧
    decompiledTarget44d (rMaxBound G) ≤ qMaxBound G ∧
    qMaxBound G ≤ minInt (twoM G - (Int.ofNat n - 1)) (minInt Pmax (Delta * Delta)) := by
  have hdom := rMax_le_qMax_universal G hn hconn Delta Pmax hP hPD
  dsimp only [decompiledTarget44d]
  exact ⟨rayleigh_iterA2_universal G hconn 1 x, hdom.1, Int.le_trans hdom.2.1 hdom.2.2⟩

-- ============================================================================
-- 3. TARGET 4.4e: UNIVERSAL k-STEP SIGNLESS LAPLACIAN Q = D + A MONOTONE TOWER
-- ============================================================================

def matMulQ {n : Nat} (G : SimpleGraph n) (w : Nat → Int) (u : Nat) : Int :=
  deg G u * w u + matMulA G w u

def quadFormQ2 {n : Nat} (G : SimpleGraph n) (x : Nat → Int) : Int :=
  sumFin n (fun u => sumFin n (fun v => adjInt G u v * ((x u + x v) * (x u + x v))))

def iterQVec {n : Nat} (G : SimpleGraph n) : Nat → Nat → Int
  | 0 => deg G
  | k + 1 => matMulQ G (iterQVec G k)

def iterQBound {n : Nat} (G : SimpleGraph n) (k : Nat) : Int :=
  maxFin n (fun u => ceilDivNonneg (matMulQ G (iterQVec G k) u) (iterQVec G k u))

def merrisBound {n : Nat} (G : SimpleGraph n) : Int :=
  iterQBound G 0

def q2Bound {n : Nat} (G : SimpleGraph n) : Int :=
  iterQBound G 1

def q3Bound {n : Nat} (G : SimpleGraph n) : Int :=
  iterQBound G 2

def decompiledTarget44e (q2 tri_lap : Int) : Int :=
  let h0 := reluInt (q2 + (-tri_lap))
  (-h0) + q2

theorem decompiledTarget44e_eq_min (q2 tl : Int) :
    decompiledTarget44e q2 tl = minInt q2 tl :=
  decompiledTarget44c_eq_min 0 0 0 q2 tl

theorem quadFormQ2_eq_two_xQx {n : Nat} (G : SimpleGraph n) (x : Nat → Int) :
    quadFormQ2 G x = 2 * sumFin n (fun u => x u * matMulQ G x u) := by
  dsimp only [quadFormQ2, matMulQ, deg, matMulA]
  have h1 :
      sumFin n (fun u => sumFin n (fun v => adjInt G u v * ((x u + x v) * (x u + x v)))) =
      sumFin n (fun u => sumFin n (fun v => adjInt G u v * (x u * (x u + x v)))) +
      sumFin n (fun u => sumFin n (fun v => adjInt G u v * (x v * (x u + x v)))) := by
    rw [← sumFin_add]; apply sumFin_congr; intro u _
    rw [← sumFin_add]; apply sumFin_congr; intro v _
    rw [← Int.mul_add, ← Int.add_mul]
  have h2 :
      sumFin n (fun u => sumFin n (fun v => adjInt G u v * (x v * (x u + x v)))) =
      sumFin n (fun u => sumFin n (fun v => adjInt G u v * (x u * (x u + x v)))) := by
    rw [sumFin_swap]
    apply sumFin_congr; intro v hv
    apply sumFin_congr; intro u hu
    rw [adjInt_symm G hu hv, Int.add_comm (x u) (x v)]
  rw [h1, h2, ← int_two_mul_eq_add]
  apply congrArg (fun z => 2 * z)
  apply sumFin_congr; intro u _
  rw [Int.mul_add, ← sumFin_mul_right, ← sumFin_mul_left, ← sumFin_mul_left, ← sumFin_add]
  apply sumFin_congr; intro v _
  rw [Int.mul_add, Int.mul_add]
  have ht1 : adjInt G u v * (x u * x u) = x u * (adjInt G u v * x u) := by
    rw [Int.mul_left_comm (adjInt G u v) (x u) (x u), Int.mul_comm (adjInt G u v) (x u)]
  have ht2 : adjInt G u v * (x u * x v) = x u * (adjInt G u v * x v) := by
    rw [Int.mul_left_comm (adjInt G u v) (x u) (x v)]
  rw [ht1, ht2]

/-- UNIVERSAL COMPARISON `x^T L x <= |x|^T Q |x|` via `(a - b)^2 <= (|a| + |b|)^2`. -/
theorem quadFormL_le_quadFormQ_abs {n : Nat} (G : SimpleGraph n) (x : Nat → Int) :
    quadFormL2 G x ≤ quadFormQ2 G (fun u => absInt (x u)) := by
  dsimp only [quadFormL2, quadFormQ2]
  apply sumFin_le; intro u _
  apply sumFin_le; intro v _
  exact Int.mul_le_mul_of_nonneg_left (sq_sub_le_sq_abs_add (x u) (x v)) (adjInt_nonneg G u v)

/-- Cleared-denominator AM-GM edge inequality for Signless Laplacian `Q = D + A`:
    `D * (x_u + x_v)^2 <= (D + q_u * w_v) * x_u^2 + (D + q_v * w_u) * x_v^2`. -/
theorem cleared_signlessQ_edge {D wu wv qu qv xu xv : Int}
    (hD : 0 < D) (hqu : 0 < qu) (hqv : 0 < qv)
    (hmu : qu * wu = D) (hmv : qv * wv = D) :
    D * ((xu + xv) * (xu + xv)) ≤
    (D + qu * wv) * (xu * xu) + (D + qv * wu) * (xv * xv) := by
  have ham := cleared_amgm_pos hD hqu hqv hmu hmv (xu := xu) (xv := xv)
  have hsq : D * ((xu + xv) * (xu + xv)) =
      (D * (xu * xu) + D * (xv * xv)) + 2 * D * (xu * xv) := by
    have h1 : (xu + xv) * (xu + xv) = (xu * xu + xv * xv) + 2 * (xu * xv) := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm xv xu, int_two_mul_eq_add (xu * xv)]
      rw [Int.add_assoc (xu * xu) (xu * xv) (xu * xv + xv * xv)]
      rw [← Int.add_assoc (xu * xv) (xu * xv) (xv * xv)]
      rw [Int.add_comm (xu * xv + xu * xv) (xv * xv)]
      rw [← Int.add_assoc (xu * xu) (xv * xv) (xu * xv + xu * xv)]
    rw [h1, Int.mul_add, Int.mul_add, Int.mul_left_comm D 2 (xu * xv), ← Int.mul_assoc 2 D (xu * xv)]
  rw [hsq, Int.add_mul, Int.add_mul]
  have hrhs :
      (D * (xu * xu) + qu * wv * (xu * xu)) + (D * (xv * xv) + qv * wu * (xv * xv)) =
      (D * (xu * xu) + D * (xv * xv)) + (qu * wv * (xu * xu) + qv * wu * (xv * xv)) := by
    rw [Int.add_assoc (D * (xu * xu)) (qu * wv * (xu * xu))]
    rw [← Int.add_assoc (qu * wv * (xu * xu)) (D * (xv * xv))]
    rw [Int.add_comm (qu * wv * (xu * xu)) (D * (xv * xv))]
    rw [Int.add_assoc (D * (xv * xv)) (qu * wv * (xu * xu))]
    rw [← Int.add_assoc (D * (xu * xu)) (D * (xv * xv))]
  rw [hrhs]
  exact Int.add_le_add_left ham (D * (xu * xu) + D * (xv * xv))

/-- UNIVERSAL WEIGHTED COLLATZ-WIELANDT RAYLEIGH BOUND FOR SIGNLESS LAPLACIAN `Q = D + A`. -/
theorem rayleigh_signlessQ_weighted_bound {n : Nat} (G : SimpleGraph n)
    (w : Nat → Int) (hw : ∀ u, u < n → 0 < w u)
    (B : Int) (hB : ∀ u, u < n → matMulQ G w u ≤ B * w u)
    (x : Nat → Int) :
    quadFormQ2 G x ≤ 2 * B * sumSq n x := by
  let D := prodFin n w
  let q := fun u => prodFinSkip n w u
  have hD : 0 < D := prodFin_pos n w hw
  have hmul_le : D * quadFormQ2 G x ≤ D * (2 * B * sumSq n x) := by
    dsimp only [quadFormQ2]
    rw [← sumFin_mul_left]
    have hpush :
        sumFin n (fun u => D * sumFin n (fun v => adjInt G u v * ((x u + x v) * (x u + x v)))) =
        sumFin n (fun u => sumFin n (fun v => adjInt G u v * (D * ((x u + x v) * (x u + x v))))) := by
      apply sumFin_congr; intro u _; rw [← sumFin_mul_left]; apply sumFin_congr; intro v _; rw [Int.mul_left_comm]
    rw [hpush]
    have hstep1 :
        sumFin n (fun u => sumFin n (fun v => adjInt G u v * (D * ((x u + x v) * (x u + x v))))) ≤
        sumFin n (fun u => sumFin n (fun v => adjInt G u v * ((D + q u * w v) * (x u * x u) + (D + q v * w u) * (x v * x v)))) := by
      apply sumFin_le; intro u hu; apply sumFin_le; intro v hv
      exact Int.mul_le_mul_of_nonneg_left
        (cleared_signlessQ_edge hD (prodFinSkip_pos n w hw u) (prodFinSkip_pos n w hw v)
          (prodFinSkip_mul n w u hu) (prodFinSkip_mul n w v hv))
        (adjInt_nonneg G u v)
    have hsplit :
        sumFin n (fun u => sumFin n (fun v => adjInt G u v * ((D + q u * w v) * (x u * x u) + (D + q v * w u) * (x v * x v)))) =
        2 * sumFin n (fun u => (D * deg G u + q u * matMulA G w u) * (x u * x u)) := by
      have hrow : ∀ u,
          sumFin n (fun v => adjInt G u v * ((D + q u * w v) * (x u * x u) + (D + q v * w u) * (x v * x v))) =
          sumFin n (fun v => adjInt G u v * ((D + q u * w v) * (x u * x u))) +
          sumFin n (fun v => adjInt G u v * ((D + q v * w u) * (x v * x v))) := by
        intro u; rw [← sumFin_add]; apply sumFin_congr; intro v _; rw [Int.mul_add]
      rw [sumFin_congr n _ _ (fun u _ => hrow u), sumFin_add]
      have hsym :
          sumFin n (fun u => sumFin n (fun v => adjInt G u v * ((D + q v * w u) * (x v * x v)))) =
          sumFin n (fun u => sumFin n (fun v => adjInt G u v * ((D + q u * w v) * (x u * x u)))) := by
        rw [sumFin_swap]; apply sumFin_congr; intro v hv; apply sumFin_congr; intro u hu; rw [adjInt_symm G hu hv]
      rw [hsym, ← int_two_mul_eq_add]
      apply congrArg (fun z => 2 * z)
      apply sumFin_congr; intro u _
      have hrow2 :
          sumFin n (fun v => adjInt G u v * ((D + q u * w v) * (x u * x u))) =
          sumFin n (fun v => adjInt G u v * (D + q u * w v)) * (x u * x u) := by
        rw [← sumFin_mul_right]; apply sumFin_congr; intro v _; rw [Int.mul_assoc]
      rw [hrow2]
      apply congrArg (fun z => z * (x u * x u))
      have hrow3 :
          sumFin n (fun v => adjInt G u v * (D + q u * w v)) =
          sumFin n (fun v => D * adjInt G u v) + sumFin n (fun v => q u * (adjInt G u v * w v)) := by
        rw [← sumFin_add]; apply sumFin_congr; intro v _
        rw [Int.mul_add, Int.mul_comm (adjInt G u v) D, Int.mul_left_comm (adjInt G u v) (q u) (w v)]
      rw [hrow3, sumFin_mul_left, sumFin_mul_left]
      rfl
    have hbound :
        2 * sumFin n (fun u => (D * deg G u + q u * matMulA G w u) * (x u * x u)) ≤
        D * (2 * B * sumSq n x) := by
      have hinner :
          sumFin n (fun u => (D * deg G u + q u * matMulA G w u) * (x u * x u)) ≤
          D * B * sumSq n x := by
        dsimp only [sumSq]
        rw [← sumFin_mul_left]
        apply sumFin_le; intro u hu
        have hqu : 0 ≤ q u := Int.le_of_lt (prodFinSkip_pos n w hw u)
        have h1 : q u * matMulQ G w u ≤ q u * (B * w u) :=
          Int.mul_le_mul_of_nonneg_left (hB u hu) hqu
        dsimp only [matMulQ] at h1
        rw [Int.mul_add] at h1
        have hterm1 : q u * (deg G u * w u) = D * deg G u := by
          rw [Int.mul_comm (deg G u) (w u), ← Int.mul_assoc (q u) (w u) (deg G u),
              prodFinSkip_mul n w u hu]
        have hrhs1 : q u * (B * w u) = D * B := by
          rw [Int.mul_left_comm (q u) B (w u), prodFinSkip_mul n w u hu, Int.mul_comm B D]
        rw [hterm1, hrhs1] at h1
        exact Int.mul_le_mul_of_nonneg_right h1 (int_sq_nonneg (x u))
      have hr : D * (2 * B * sumSq n x) = 2 * (D * B * sumSq n x) := by
        rw [Int.mul_assoc 2 B (sumSq n x), Int.mul_left_comm D 2 (B * sumSq n x),
            ← Int.mul_assoc D B (sumSq n x)]
      rw [hr]
      exact Int.mul_le_mul_of_nonneg_left hinner (by decide)
    exact Int.le_trans hstep1 (by rw [hsplit]; exact hbound)
  exact int_le_of_mul_le_mul_left_pos hD hmul_le

theorem iterQVec_pos {n : Nat} (G : SimpleGraph n)
    (hconn : ∀ u, u < n → 1 ≤ deg G u) :
    ∀ (k : Nat) (u : Nat), u < n → 0 < iterQVec G k u
  | 0, u, hu => Int.lt_of_lt_of_le (by decide) (hconn u hu)
  | k + 1, u, hu => by
    dsimp only [iterQVec, matMulQ]
    have hd : 0 < deg G u := Int.lt_of_lt_of_le (by decide) (hconn u hu)
    have hw : 0 < iterQVec G k u := iterQVec_pos G hconn k u hu
    have h1 : 0 < deg G u * iterQVec G k u := Int.mul_pos hd hw
    have h2 : 0 ≤ matMulA G (iterQVec G k) u :=
      sumFin_nonneg n _ (fun v hv =>
        Int.mul_nonneg (adjInt_nonneg G u v) (Int.le_of_lt (iterQVec_pos G hconn k v hv)))
    have h3 : deg G u * iterQVec G k u ≤ deg G u * iterQVec G k u + matMulA G (iterQVec G k) u := by
      have ha := Int.add_le_add_left h2 (deg G u * iterQVec G k u)
      rw [Int.add_zero] at ha
      exact ha
    exact Int.lt_of_lt_of_le h1 h3

theorem iterQBound_nonneg {n : Nat} (G : SimpleGraph n) (k : Nat) :
    0 ≤ iterQBound G k :=
  maxFin_nonneg (fun _ _ => ceilDivNonneg_nonneg _ _)

theorem iterQBound_spec {n : Nat} (G : SimpleGraph n)
    (hconn : ∀ u, u < n → 1 ≤ deg G u) (k : Nat) (u : Nat) (hu : u < n) :
    matMulQ G (iterQVec G k) u ≤ iterQBound G k * iterQVec G k u := by
  have hwpos : 0 < iterQVec G k u := iterQVec_pos G hconn k u hu
  have hnum_nonneg : 0 ≤ matMulQ G (iterQVec G k) u :=
    Int.le_of_lt (iterQVec_pos G hconn (k + 1) u hu)
  have h1 : matMulQ G (iterQVec G k) u ≤
      ceilDivNonneg (matMulQ G (iterQVec G k) u) (iterQVec G k u) * iterQVec G k u :=
    le_ceilDivNonneg_mul hnum_nonneg hwpos
  have h2 : ceilDivNonneg (matMulQ G (iterQVec G k) u) (iterQVec G k u) ≤ iterQBound G k :=
    le_maxFin (fun v => ceilDivNonneg (matMulQ G (iterQVec G k) v) (iterQVec G k v)) hu
  exact Int.le_trans h1 (Int.mul_le_mul_of_nonneg_right h2 (Int.le_of_lt hwpos))

theorem rayleigh_signlessQ_iterQ_universal {n : Nat} (G : SimpleGraph n)
    (hconn : ∀ u, u < n → 1 ≤ deg G u) (k : Nat) (x : Nat → Int) :
    quadFormQ2 G x ≤ 2 * iterQBound G k * sumSq n x :=
  rayleigh_signlessQ_weighted_bound G (iterQVec G k) (iterQVec_pos G hconn k)
    (iterQBound G k) (iterQBound_spec G hconn k) x

/-- UNIVERSAL LAPLACIAN BOUND FROM THE k-STEP SIGNLESS LAPLACIAN TOWER:
    `mu_1(G) <= q_1(G) <= iterQBound G k` for ALL G with minDeg >= 1, ALL k : Nat, and ALL x. -/
theorem rayleigh_laplacian_le_iterQ_universal {n : Nat} (G : SimpleGraph n)
    (hconn : ∀ u, u < n → 1 ≤ deg G u) (k : Nat) (x : Nat → Int) :
    quadFormL2 G x ≤ 2 * iterQBound G k * sumSq n x := by
  have h1 := quadFormL_le_quadFormQ_abs G x
  have h2 := rayleigh_signlessQ_iterQ_universal G hconn k (fun u => absInt (x u))
  rw [sumSq_absInt n x] at h2
  exact Int.le_trans h1 h2

/-- UNIVERSAL MONOTONE TIGHTENING OF THE SIGNLESS LAPLACIAN TOWER:
    For EVERY simple graph G with minDeg >= 1 and EVERY step k : Nat,
    `iterQBound G (k + 1) <= iterQBound G k`. -/
theorem iterQBound_antitone_step {n : Nat} (G : SimpleGraph n)
    (hconn : ∀ u, u < n → 1 ≤ deg G u) (k : Nat) :
    iterQBound G (k + 1) ≤ iterQBound G k := by
  dsimp only [iterQBound]
  apply maxFin_le_of_nonneg (iterQBound_nonneg G k)
  intro u hu
  have hnum_nonneg : 0 ≤ matMulQ G (iterQVec G (k + 1)) u :=
    Int.le_of_lt (iterQVec_pos G hconn (k + 2) u hu)
  have hden_pos : 0 < iterQVec G (k + 1) u := iterQVec_pos G hconn (k + 1) u hu
  apply ceilDivNonneg_le_of_le_mul hnum_nonneg hden_pos (iterQBound_nonneg G k)
  dsimp only [matMulQ, matMulA]
  have hdiag : deg G u * iterQVec G (k + 1) u ≤ iterQBound G k * (deg G u * iterQVec G k u) := by
    have h1 := Int.mul_le_mul_of_nonneg_left (iterQBound_spec G hconn k u hu) (deg_nonneg G u)
    rw [Int.mul_left_comm (deg G u) (iterQBound G k) (iterQVec G k u)] at h1
    exact h1
  have hoff :
      sumFin n (fun v => adjInt G u v * iterQVec G (k + 1) v) ≤
      iterQBound G k * sumFin n (fun v => adjInt G u v * iterQVec G k v) := by
    rw [← sumFin_mul_left]
    apply sumFin_le
    intro v hv
    have h1 := Int.mul_le_mul_of_nonneg_left (iterQBound_spec G hconn k v hv) (adjInt_nonneg G u v)
    rw [Int.mul_left_comm (adjInt G u v) (iterQBound G k) (iterQVec G k v)] at h1
    exact h1
  have hsum := Int.add_le_add hdiag hoff
  rw [← Int.mul_add] at hsum
  exact hsum

theorem iterQBound_antitone {n : Nat} (G : SimpleGraph n)
    (hconn : ∀ u, u < n → 1 ≤ deg G u) {j k : Nat} (hjk : j ≤ k) :
    iterQBound G k ≤ iterQBound G j := by
  induction hjk with
  | refl => exact Int.le_refl _
  | step _ ih => exact Int.le_trans (iterQBound_antitone_step G hconn _) ih

/-- Target 4.4e universal hierarchy: `Q_2 <= Merris <= 2 * Delta`. -/
theorem q2Bound_le_merris_universal {n : Nat} (G : SimpleGraph n)
    (hconn : ∀ u, u < n → 1 ≤ deg G u)
    (Delta : Int) (hD0 : 0 ≤ Delta) (hD : ∀ u, u < n → deg G u ≤ Delta) :
    q2Bound G ≤ merrisBound G ∧ merrisBound G ≤ 2 * Delta := by
  refine ⟨iterQBound_antitone_step G hconn 0, ?_⟩
  have h2D0 : 0 ≤ 2 * Delta := Int.mul_nonneg (by decide) hD0
  dsimp only [merrisBound, iterQBound]
  apply maxFin_le_of_nonneg h2D0
  intro u hu
  have hnum_nonneg : 0 ≤ matMulQ G (iterQVec G 0) u :=
    Int.le_of_lt (iterQVec_pos G hconn 1 u hu)
  have hden_pos : 0 < iterQVec G 0 u := iterQVec_pos G hconn 0 u hu
  apply ceilDivNonneg_le_of_le_mul hnum_nonneg hden_pos h2D0
  dsimp only [iterQVec, matMulQ, matMulA]
  have h1 : deg G u * deg G u ≤ Delta * deg G u :=
    Int.mul_le_mul_of_nonneg_right (hD u hu) (deg_nonneg G u)
  have h2 : sumFin n (fun v => adjInt G u v * deg G v) ≤ Delta * deg G u := by
    dsimp only [deg]
    rw [← sumFin_mul_left]
    apply sumFin_le
    intro v hv
    rw [Int.mul_comm Delta (adjInt G u v)]
    exact Int.mul_le_mul_of_nonneg_left (hD v hv) (adjInt_nonneg G u v)
  have hsum := Int.add_le_add h1 h2
  rw [← Int.add_mul, ← int_two_mul_eq_add Delta] at hsum
  exact hsum

/-- Target 4.4e soundness and universal domination over Target 4.4c:
    `mu_1(G) <= min(Q_2, tri_lap) <= min(Merris, tri_lap) <= min(n, 2 * Delta)`. -/
theorem decompiled_44e_sound_and_dominates_44c {n : Nat} (G : SimpleGraph n)
    (hconn : ∀ u, u < n → 1 ≤ deg G u)
    (Delta Emax Tmax : Int)
    (hT0 : 0 ≤ Tmax)
    (hT : ∀ u v, u < n → v < n → G.adj u v = true → deg G u + deg G v - commonNbrs G u v ≤ Tmax)
    (hTn : Tmax ≤ Int.ofNat n)
    (hTD : Tmax ≤ 2 * Delta)
    (x : Nat → Int) :
    quadFormL2 G x ≤ 2 * decompiledTarget44e (q2Bound G) Tmax * sumSq n x ∧
    decompiledTarget44e (q2Bound G) Tmax ≤
      decompiledTarget44c (Int.ofNat n) (2 * Delta) Emax (merrisBound G) Tmax ∧
    decompiledTarget44c (Int.ofNat n) (2 * Delta) Emax (merrisBound G) Tmax ≤
      minInt (Int.ofNat n) (2 * Delta) := by
  rw [decompiledTarget44e_eq_min, decompiledTarget44c_eq_min]
  have hq2m : q2Bound G ≤ merrisBound G := iterQBound_antitone_step G hconn 0
  refine ⟨?_, ?_, ?_⟩
  · cases hd : decide (q2Bound G ≤ Tmax) with
    | true =>
      dsimp only [minInt]; rw [hd]
      exact rayleigh_laplacian_le_iterQ_universal G hconn 1 x
    | false =>
      dsimp only [minInt]; rw [hd]
      exact rayleigh_laplacian_le_das_trilap_universal G Tmax hT0 hT x
  · exact le_minInt (Int.le_trans (minInt_le_left (q2Bound G) Tmax) hq2m)
      (minInt_le_right (q2Bound G) Tmax)
  · exact le_minInt (Int.le_trans (minInt_le_right (merrisBound G) Tmax) hTn)
      (Int.le_trans (minInt_le_right (merrisBound G) Tmax) hTD)

-- ============================================================================
-- 4. FAST CONGRUENCE & CERTIFICATE EQUATION LEMMAS FOR CONCRETE WITNESSES
-- ============================================================================

theorem matMulA_congr {n : Nat} (G : SimpleGraph n) (w1 w2 : Nat → Int)
    (h : ∀ v, v < n → w1 v = w2 v) (u : Nat) :
    matMulA G w1 u = matMulA G w2 u := by
  dsimp only [matMulA]
  apply sumFin_congr
  intro v hv
  rw [h v hv]

theorem matMulA2_congr {n : Nat} (G : SimpleGraph n) (w1 w2 : Nat → Int)
    (h : ∀ v, v < n → w1 v = w2 v) (u : Nat) :
    matMulA2 G w1 u = matMulA2 G w2 u := by
  dsimp only [matMulA2]
  exact matMulA_congr G (matMulA G w1) (matMulA G w2) (fun v _ => matMulA_congr G w1 w2 h v) u

theorem matMulQ_congr {n : Nat} (G : SimpleGraph n) (w1 w2 : Nat → Int)
    (h : ∀ v, v < n → w1 v = w2 v) (u : Nat) (hu : u < n) :
    matMulQ G w1 u = matMulQ G w2 u := by
  dsimp only [matMulQ]
  rw [h u hu, matMulA_congr G w1 w2 h u]

theorem iterA2Bound_eq_of_cert {n : Nat} (G : SimpleGraph n)
    (hconn : ∀ u, u < n → 1 ≤ deg G u) (k : Nat) (B : Int) (hB0 : 0 ≤ B)
    (hle : ∀ u, u < n → matMulA2 G (iterA2Vec G k) u ≤ B * iterA2Vec G k u)
    (u0 : Nat) (hu0 : u0 < n)
    (hlo : (B - 1) * iterA2Vec G k u0 < matMulA2 G (iterA2Vec G k) u0) :
    iterA2Bound G k = B := by
  apply Int.le_antisymm
  · dsimp only [iterA2Bound]
    apply maxFin_le_of_nonneg hB0
    intro u hu
    exact ceilDivNonneg_le_of_le_mul (Int.le_of_lt (iterA2Vec_pos G hconn (k + 1) u hu))
      (iterA2Vec_pos G hconn k u hu) hB0 (hle u hu)
  · have hge : B ≤ ceilDivNonneg (matMulA2 G (iterA2Vec G k) u0) (iterA2Vec G k u0) :=
      le_ceilDivNonneg_of_lt (Int.le_of_lt (iterA2Vec_pos G hconn (k + 1) u0 hu0))
        (iterA2Vec_pos G hconn k u0 hu0) hlo
    exact Int.le_trans hge
      (le_maxFin (fun v => ceilDivNonneg (matMulA2 G (iterA2Vec G k) v) (iterA2Vec G k v)) hu0)

theorem iterQBound_eq_of_cert {n : Nat} (G : SimpleGraph n)
    (hconn : ∀ u, u < n → 1 ≤ deg G u) (k : Nat) (B : Int) (hB0 : 0 ≤ B)
    (hle : ∀ u, u < n → matMulQ G (iterQVec G k) u ≤ B * iterQVec G k u)
    (u0 : Nat) (hu0 : u0 < n)
    (hlo : (B - 1) * iterQVec G k u0 < matMulQ G (iterQVec G k) u0) :
    iterQBound G k = B := by
  apply Int.le_antisymm
  · dsimp only [iterQBound]
    apply maxFin_le_of_nonneg hB0
    intro u hu
    exact ceilDivNonneg_le_of_le_mul (Int.le_of_lt (iterQVec_pos G hconn (k + 1) u hu))
      (iterQVec_pos G hconn k u hu) hB0 (hle u hu)
  · have hge : B ≤ ceilDivNonneg (matMulQ G (iterQVec G k) u0) (iterQVec G k u0) :=
      le_ceilDivNonneg_of_lt (Int.le_of_lt (iterQVec_pos G hconn (k + 1) u0 hu0))
        (iterQVec_pos G hconn k u0 hu0) hlo
    exact Int.le_trans hge
      (le_maxFin (fun v => ceilDivNonneg (matMulQ G (iterQVec G k) v) (iterQVec G k v)) hu0)

-- ============================================================================
-- 5. CONCRETE KERNEL-CHECKED STRICT SEPARATION WITNESS GRAPHS
-- ============================================================================

-- Witness 4.4d (n = 6, m = 7): edges (0,1),(0,2),(0,3),(0,5),(1,2),(1,3),(1,4).
-- Connected (`minDeg = 1`): Q_max = 9, R_max = 8 < 9 (strict tightening at k = 1!).
def adjWitness44d (u v : Nat) : Bool :=
  (Nat.beq u 0 && (Nat.beq v 1 || Nat.beq v 2 || Nat.beq v 3 || Nat.beq v 5)) ||
  (Nat.beq u 1 && (Nat.beq v 0 || Nat.beq v 2 || Nat.beq v 3 || Nat.beq v 4)) ||
  ((Nat.beq u 2 || Nat.beq u 3) && (Nat.beq v 0 || Nat.beq v 1)) ||
  (Nat.beq u 4 && Nat.beq v 1) ||
  (Nat.beq u 5 && Nat.beq v 0)

def graphWitness44d : SimpleGraph 6 where
  adj := adjWitness44d
  symm := by
    intro u v hu hv
    match u, hu with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ =>
      match v, hv with
      | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ => rfl
  irrefl := by
    intro u hu
    match u, hu with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ => rfl

private def vec44d_d : Nat → Int
  | 0 => 4 | 1 => 4 | 2 => 2 | 3 => 2 | 4 => 1 | _ => 1

private def vec44d_s : Nat → Int
  | 0 => 9 | 1 => 9 | 2 => 8 | 3 => 8 | 4 => 4 | _ => 4

private def vec44d_as : Nat → Int
  | 0 => 29 | 1 => 29 | 2 => 18 | 3 => 18 | 4 => 9 | _ => 9

private def vec44d_a2s : Nat → Int
  | 0 => 74 | 1 => 74 | 2 => 58 | 3 => 58 | 4 => 29 | _ => 29

private def vec44d_a3s : Nat → Int
  | 0 => 219 | 1 => 219 | 2 => 148 | 3 => 148 | 4 => 74 | _ => 74

private def vec44d_a4s : Nat → Int
  | 0 => 589 | 1 => 589 | 2 => 438 | 3 => 438 | 4 => 219 | _ => 219

private theorem w44d_deg_eq : ∀ u, u < 6 → deg graphWitness44d u = vec44d_d u := by
  intro u hu; match u, hu with | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ => rfl

private theorem w44d_s_eq : ∀ u, u < 6 → iterA2Vec graphWitness44d 0 u = vec44d_s u := by
  intro u hu
  change sumFin 6 (fun v => adjInt graphWitness44d u v * deg graphWitness44d v) = vec44d_s u
  rw [sumFin_congr 6 _ (fun v => adjInt graphWitness44d u v * vec44d_d v)
        (fun v hv => by rw [w44d_deg_eq v hv])]
  match u, hu with | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ => rfl

private theorem w44d_as_eq : ∀ u, u < 6 → matMulA graphWitness44d (iterA2Vec graphWitness44d 0) u = vec44d_as u := by
  intro u hu
  rw [matMulA_congr graphWitness44d _ vec44d_s w44d_s_eq u]
  match u, hu with | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ => rfl

private theorem w44d_a2s_eq : ∀ u, u < 6 → iterA2Vec graphWitness44d 1 u = vec44d_a2s u := by
  intro u hu
  change matMulA graphWitness44d (matMulA graphWitness44d (iterA2Vec graphWitness44d 0)) u = vec44d_a2s u
  rw [matMulA_congr graphWitness44d _ vec44d_as w44d_as_eq u]
  match u, hu with | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ => rfl

private theorem w44d_a3s_eq : ∀ u, u < 6 → matMulA graphWitness44d (iterA2Vec graphWitness44d 1) u = vec44d_a3s u := by
  intro u hu
  rw [matMulA_congr graphWitness44d _ vec44d_a2s w44d_a2s_eq u]
  match u, hu with | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ => rfl

private theorem w44d_a4s_eq : ∀ u, u < 6 → iterA2Vec graphWitness44d 2 u = vec44d_a4s u := by
  intro u hu
  change matMulA graphWitness44d (matMulA graphWitness44d (iterA2Vec graphWitness44d 1)) u = vec44d_a4s u
  rw [matMulA_congr graphWitness44d _ vec44d_a3s w44d_a3s_eq u]
  match u, hu with | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ => rfl

theorem witness_44d_strict_improvement :
    (∀ u, u < 6 → 1 ≤ deg graphWitness44d u) ∧
    qMaxBound graphWitness44d = 9 ∧
    rMaxBound graphWitness44d = 8 ∧
    rMaxBound graphWitness44d < qMaxBound graphWitness44d := by
  have hconn : ∀ u, u < 6 → 1 ≤ deg graphWitness44d u := by
    intro u hu; rw [w44d_deg_eq u hu]
    match u, hu with | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ => decide
  have hq : qMaxBound graphWitness44d = 9 := by
    apply iterA2Bound_eq_of_cert graphWitness44d hconn 0 9 (by decide) _ 0 (by decide)
    · change (9 - 1) * iterA2Vec graphWitness44d 0 0 < iterA2Vec graphWitness44d 1 0
      rw [w44d_s_eq 0 (by decide), w44d_a2s_eq 0 (by decide)]; decide
    · intro u hu
      change iterA2Vec graphWitness44d 1 u ≤ 9 * iterA2Vec graphWitness44d 0 u
      rw [w44d_s_eq u hu, w44d_a2s_eq u hu]
      match u, hu with | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ => decide
  have hr : rMaxBound graphWitness44d = 8 := by
    apply iterA2Bound_eq_of_cert graphWitness44d hconn 1 8 (by decide) _ 0 (by decide)
    · change (8 - 1) * iterA2Vec graphWitness44d 1 0 < iterA2Vec graphWitness44d 2 0
      rw [w44d_a2s_eq 0 (by decide), w44d_a4s_eq 0 (by decide)]; decide
    · intro u hu
      change iterA2Vec graphWitness44d 2 u ≤ 8 * iterA2Vec graphWitness44d 1 u
      rw [w44d_a2s_eq u hu, w44d_a4s_eq u hu]
      match u, hu with | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ => decide
  exact ⟨hconn, hq, hr, by rw [hq, hr]; decide⟩

-- Witness 4.4e (n = 6, m = 6): triangle (1,2,3) joined to star hub 0 with leaves 4, 5.
-- Connected (`minDeg = 1`): tri_lap = 6, Merris = 6, Q_2 = 5 -> min(Q_2, tri_lap) = 5 < 6 = min(Merris, tri_lap)!
def adjWitness44eQ2 (u v : Nat) : Bool :=
  (Nat.beq u 0 && (Nat.beq v 1 || Nat.beq v 4 || Nat.beq v 5)) ||
  (Nat.beq u 1 && (Nat.beq v 0 || Nat.beq v 2 || Nat.beq v 3)) ||
  (Nat.beq u 2 && (Nat.beq v 1 || Nat.beq v 3)) ||
  (Nat.beq u 3 && (Nat.beq v 1 || Nat.beq v 2)) ||
  ((Nat.beq u 4 || Nat.beq u 5) && Nat.beq v 0)

def graphWitness44eQ2 : SimpleGraph 6 where
  adj := adjWitness44eQ2
  symm := by
    intro u v hu hv
    match u, hu with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ =>
      match v, hv with
      | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ => rfl
  irrefl := by
    intro u hu
    match u, hu with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ => rfl

private def vec44eQ2_d : Nat → Int
  | 0 => 3 | 1 => 3 | 2 => 2 | 3 => 2 | 4 => 1 | _ => 1

private def vec44eQ2_q1 : Nat → Int
  | 0 => 14 | 1 => 16 | 2 => 9 | 3 => 9 | 4 => 4 | _ => 4

private def vec44eQ2_q2 : Nat → Int
  | 0 => 66 | 1 => 80 | 2 => 43 | 3 => 43 | 4 => 18 | _ => 18

private theorem w44eQ2_d_eq : ∀ u, u < 6 → deg graphWitness44eQ2 u = vec44eQ2_d u := by
  intro u hu; match u, hu with | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ => rfl

private theorem w44eQ2_q1_eq : ∀ u, u < 6 → iterQVec graphWitness44eQ2 1 u = vec44eQ2_q1 u := by
  intro u hu
  change matMulQ graphWitness44eQ2 (deg graphWitness44eQ2) u = vec44eQ2_q1 u
  rw [matMulQ_congr graphWitness44eQ2 _ vec44eQ2_d w44eQ2_d_eq u hu]
  dsimp only [matMulQ]; rw [w44eQ2_d_eq u hu]
  match u, hu with | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ => rfl

private theorem w44eQ2_q2_eq : ∀ u, u < 6 → iterQVec graphWitness44eQ2 2 u = vec44eQ2_q2 u := by
  intro u hu
  change matMulQ graphWitness44eQ2 (iterQVec graphWitness44eQ2 1) u = vec44eQ2_q2 u
  rw [matMulQ_congr graphWitness44eQ2 _ vec44eQ2_q1 w44eQ2_q1_eq u hu]
  dsimp only [matMulQ]; rw [w44eQ2_d_eq u hu]
  match u, hu with | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ => rfl

theorem witness_44e_q2_beats_44c :
    (∀ u, u < 6 → 1 ≤ deg graphWitness44eQ2 u) ∧
    (∀ u v, u < 6 → v < 6 → graphWitness44eQ2.adj u v = true →
      deg graphWitness44eQ2 u + deg graphWitness44eQ2 v - commonNbrs graphWitness44eQ2 u v ≤ 6) ∧
    merrisBound graphWitness44eQ2 = 6 ∧
    q2Bound graphWitness44eQ2 = 5 ∧
    decompiledTarget44e (q2Bound graphWitness44eQ2) 6 <
      decompiledTarget44c 6 6 6 (merrisBound graphWitness44eQ2) 6 := by
  have hconn : ∀ u, u < 6 → 1 ≤ deg graphWitness44eQ2 u := by
    intro u hu; rw [w44eQ2_d_eq u hu]
    match u, hu with | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ => decide
  have htri : ∀ u v, u < 6 → v < 6 → graphWitness44eQ2.adj u v = true →
      deg graphWitness44eQ2 u + deg graphWitness44eQ2 v - commonNbrs graphWitness44eQ2 u v ≤ 6 := by
    intro u v hu hv huv
    match u, hu with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ =>
      match v, hv with
      | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ =>
        first | exact Bool.noConfusion huv | decide
  have hm : merrisBound graphWitness44eQ2 = 6 := by
    apply iterQBound_eq_of_cert graphWitness44eQ2 hconn 0 6 (by decide) _ 1 (by decide)
    · change (6 - 1) * deg graphWitness44eQ2 1 < iterQVec graphWitness44eQ2 1 1
      rw [w44eQ2_d_eq 1 (by decide), w44eQ2_q1_eq 1 (by decide)]; decide
    · intro u hu
      change iterQVec graphWitness44eQ2 1 u ≤ 6 * deg graphWitness44eQ2 u
      rw [w44eQ2_d_eq u hu, w44eQ2_q1_eq u hu]
      match u, hu with | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ => decide
  have hq2 : q2Bound graphWitness44eQ2 = 5 := by
    apply iterQBound_eq_of_cert graphWitness44eQ2 hconn 1 5 (by decide) _ 0 (by decide)
    · change (5 - 1) * iterQVec graphWitness44eQ2 1 0 < iterQVec graphWitness44eQ2 2 0
      rw [w44eQ2_q1_eq 0 (by decide), w44eQ2_q2_eq 0 (by decide)]; decide
    · intro u hu
      change iterQVec graphWitness44eQ2 2 u ≤ 5 * iterQVec graphWitness44eQ2 1 u
      rw [w44eQ2_q1_eq u hu, w44eQ2_q2_eq u hu]
      match u, hu with | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ => decide
  exact ⟨hconn, htri, hm, hq2, by rw [hm, hq2]; decide⟩

-- Witness 4.4e multi-step strict tower (n = 9, m = 21): Merris = 13 > Q_2 = 12 > Q_3 = 11!
def adjWitness44eQ3 (u v : Nat) : Bool :=
  (Nat.beq u 0 && (Nat.beq v 1 || Nat.beq v 2 || Nat.beq v 3 || Nat.beq v 7)) ||
  (Nat.beq u 1 && (Nat.beq v 0 || Nat.beq v 2 || Nat.beq v 3 || Nat.beq v 4 || Nat.beq v 5 || Nat.beq v 6 || Nat.beq v 7 || Nat.beq v 8)) ||
  (Nat.beq u 2 && (Nat.beq v 0 || Nat.beq v 1 || Nat.beq v 4 || Nat.beq v 5 || Nat.beq v 8)) ||
  (Nat.beq u 3 && (Nat.beq v 0 || Nat.beq v 1 || Nat.beq v 6)) ||
  (Nat.beq u 4 && (Nat.beq v 1 || Nat.beq v 2 || Nat.beq v 6 || Nat.beq v 8)) ||
  (Nat.beq u 5 && (Nat.beq v 1 || Nat.beq v 2 || Nat.beq v 6 || Nat.beq v 7)) ||
  (Nat.beq u 6 && (Nat.beq v 1 || Nat.beq v 3 || Nat.beq v 4 || Nat.beq v 5 || Nat.beq v 8)) ||
  (Nat.beq u 7 && (Nat.beq v 0 || Nat.beq v 1 || Nat.beq v 5 || Nat.beq v 8)) ||
  (Nat.beq u 8 && (Nat.beq v 1 || Nat.beq v 2 || Nat.beq v 4 || Nat.beq v 6 || Nat.beq v 7))

def graphWitness44eQ3 : SimpleGraph 9 where
  adj := adjWitness44eQ3
  symm := by
    intro u v hu hv
    match u, hu with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ =>
      match v, hv with
      | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ => rfl
  irrefl := by
    intro u hu
    match u, hu with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ => rfl

private def vec44eQ3_d : Nat → Int
  | 0 => 4 | 1 => 8 | 2 => 5 | 3 => 3 | 4 => 4 | 5 => 4 | 6 => 5 | 7 => 4 | _ => 5

private def vec44eQ3_q1 : Nat → Int
  | 0 => 36 | 1 => 98 | 2 => 50 | 3 => 26 | 4 => 39 | 5 => 38 | 6 => 49 | 7 => 37 | _ => 51

private def vec44eQ3_q2 : Nat → Int
  | 0 => 355 | 1 => 1110 | 2 => 512 | 3 => 261 | 4 => 404 | 5 => 386 | 6 => 497 | 7 => 371 | _ => 528

private def vec44eQ3_q3 : Nat → Int
  | 0 => 3674 | 1 => 12194 | 2 => 5343 | 3 => 2745 | 4 => 4263 | 5 => 4034 | 6 => 5174 | 7 => 3863 | _ => 5534

private theorem w44eQ3_d_eq : ∀ u, u < 9 → deg graphWitness44eQ3 u = vec44eQ3_d u := by
  intro u hu; match u, hu with | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ => rfl

private theorem w44eQ3_q1_eq : ∀ u, u < 9 → iterQVec graphWitness44eQ3 1 u = vec44eQ3_q1 u := by
  intro u hu
  change matMulQ graphWitness44eQ3 (deg graphWitness44eQ3) u = vec44eQ3_q1 u
  rw [matMulQ_congr graphWitness44eQ3 _ vec44eQ3_d w44eQ3_d_eq u hu]
  dsimp only [matMulQ]; rw [w44eQ3_d_eq u hu]
  match u, hu with | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ => rfl

private theorem w44eQ3_q2_eq : ∀ u, u < 9 → iterQVec graphWitness44eQ3 2 u = vec44eQ3_q2 u := by
  intro u hu
  change matMulQ graphWitness44eQ3 (iterQVec graphWitness44eQ3 1) u = vec44eQ3_q2 u
  rw [matMulQ_congr graphWitness44eQ3 _ vec44eQ3_q1 w44eQ3_q1_eq u hu]
  dsimp only [matMulQ]; rw [w44eQ3_d_eq u hu]
  match u, hu with | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ => rfl

private theorem w44eQ3_q3_eq : ∀ u, u < 9 → iterQVec graphWitness44eQ3 3 u = vec44eQ3_q3 u := by
  intro u hu
  change matMulQ graphWitness44eQ3 (iterQVec graphWitness44eQ3 2) u = vec44eQ3_q3 u
  rw [matMulQ_congr graphWitness44eQ3 _ vec44eQ3_q2 w44eQ3_q2_eq u hu]
  dsimp only [matMulQ]; rw [w44eQ3_d_eq u hu]
  match u, hu with | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ => rfl

theorem witness_44e_q3_strict_lt_q2 :
    (∀ u, u < 9 → 1 ≤ deg graphWitness44eQ3 u) ∧
    merrisBound graphWitness44eQ3 = 13 ∧
    q2Bound graphWitness44eQ3 = 12 ∧
    q3Bound graphWitness44eQ3 = 11 ∧
    q3Bound graphWitness44eQ3 < q2Bound graphWitness44eQ3 ∧
    q2Bound graphWitness44eQ3 < merrisBound graphWitness44eQ3 := by
  have hconn : ∀ u, u < 9 → 1 ≤ deg graphWitness44eQ3 u := by
    intro u hu; rw [w44eQ3_d_eq u hu]
    match u, hu with | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ => decide
  have hm : merrisBound graphWitness44eQ3 = 13 := by
    apply iterQBound_eq_of_cert graphWitness44eQ3 hconn 0 13 (by decide) _ 1 (by decide)
    · change (13 - 1) * deg graphWitness44eQ3 1 < iterQVec graphWitness44eQ3 1 1
      rw [w44eQ3_d_eq 1 (by decide), w44eQ3_q1_eq 1 (by decide)]; decide
    · intro u hu
      change iterQVec graphWitness44eQ3 1 u ≤ 13 * deg graphWitness44eQ3 u
      rw [w44eQ3_d_eq u hu, w44eQ3_q1_eq u hu]
      match u, hu with | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ => decide
  have hq2 : q2Bound graphWitness44eQ3 = 12 := by
    apply iterQBound_eq_of_cert graphWitness44eQ3 hconn 1 12 (by decide) _ 1 (by decide)
    · change (12 - 1) * iterQVec graphWitness44eQ3 1 1 < iterQVec graphWitness44eQ3 2 1
      rw [w44eQ3_q1_eq 1 (by decide), w44eQ3_q2_eq 1 (by decide)]; decide
    · intro u hu
      change iterQVec graphWitness44eQ3 2 u ≤ 12 * iterQVec graphWitness44eQ3 1 u
      rw [w44eQ3_q1_eq u hu, w44eQ3_q2_eq u hu]
      match u, hu with | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ => decide
  have hq3 : q3Bound graphWitness44eQ3 = 11 := by
    apply iterQBound_eq_of_cert graphWitness44eQ3 hconn 2 11 (by decide) _ 0 (by decide)
    · change (11 - 1) * iterQVec graphWitness44eQ3 2 0 < iterQVec graphWitness44eQ3 3 0
      rw [w44eQ3_q2_eq 0 (by decide), w44eQ3_q3_eq 0 (by decide)]; decide
    · intro u hu
      change iterQVec graphWitness44eQ3 3 u ≤ 11 * iterQVec graphWitness44eQ3 2 u
      rw [w44eQ3_q2_eq u hu, w44eQ3_q3_eq u hu]
      match u, hu with | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ => decide
  exact ⟨hconn, hm, hq2, hq3, by rw [hq2, hq3]; decide, by rw [hm, hq2]; decide⟩

end NeuralDecompileCert.TropicalMicroscopeV21
