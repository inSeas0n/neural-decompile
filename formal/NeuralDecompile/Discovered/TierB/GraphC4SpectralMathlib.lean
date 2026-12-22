module

public import NeuralDecompile.CertBase

open Matrix SimpleGraph Finset

namespace NeuralDecompile.Discovered.TierB

/-!
Auto-emitted universal `∀ n` Tier-B Mathlib4 `v4.36.0` theorem `graph_c4_trace_identity_mathlib`.
Directly bound to `SimpleGraph (Fin n)`, `SimpleGraph.adjMatrix`,
`SimpleGraph.adjMatrix_pow_apply_eq_card_walk`, and
`SimpleGraph.sum_degrees_eq_twice_card_edges`.
-/

/-- Closed 4-walks in `G` represented as vertex quadruples `(u, v, w, z)`. -/
@[expose] public def closedWalk4Finset {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] : Finset (Fin n × Fin n × Fin n × Fin n) :=
  Finset.univ.filter fun q =>
    G.Adj q.1 q.2.1 ∧ G.Adj q.2.1 q.2.2.1 ∧ G.Adj q.2.2.1 q.2.2.2 ∧ G.Adj q.2.2.2 q.1

/-- Oriented (labeled) 4-cycles in `G`: closed 4-walks with `u ≠ w` and `v ≠ z`. -/
@[expose] public def orientedC4Finset {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] : Finset (Fin n × Fin n × Fin n × Fin n) :=
  (closedWalk4Finset G).filter fun q => q.1 ≠ q.2.2.1 ∧ q.2.1 ≠ q.2.2.2

/-- Unordered 4-cycles in `G`, canonically represented as unordered pairs
`{p₁, p₂}` of two disjoint 2-element opposite-vertex sets with all 4 cross-edges. -/
@[expose] public def unorderedC4Finset {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] : Finset (Finset (Finset (Fin n))) :=
  Finset.univ.filter fun S =>
    ∃ p₁ p₂ : Finset (Fin n),
      S = {p₁, p₂} ∧ p₁.card = 2 ∧ p₂.card = 2 ∧ Disjoint p₁ p₂ ∧
      ∀ x ∈ p₁, ∀ y ∈ p₂, G.Adj x y

private lemma walk4_equiv_quad {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (u : Fin n) :
    Fintype.card { p : G.Walk u u | p.length = 4 } =
    (Finset.univ.filter fun t : Fin n × Fin n × Fin n =>
      G.Adj u t.1 ∧ G.Adj t.1 t.2.1 ∧ G.Adj t.2.1 t.2.2 ∧ G.Adj t.2.2 u).card := by
  rw [← Fintype.card_coe]
  refine Fintype.card_congr ⟨?_, ?_, ?_, ?_⟩
  · rintro ⟨p, hp⟩
    cases p with
    | nil => simp at hp
    | cons h1 p1 =>
      cases p1 with
      | nil => simp at hp
      | cons h2 p2 =>
        cases p2 with
        | nil => simp at hp
        | cons h3 p3 =>
          cases p3 with
          | nil => simp at hp
          | cons h4 p4 =>
            cases p4 with
            | nil => exact ⟨(_, _, _), Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2, h3, h4⟩⟩
            | cons _ _ => simp at hp
  · rintro ⟨⟨v, w, z⟩, ht⟩
    obtain ⟨_, h1, h2, h3, h4⟩ := Finset.mem_filter.mp ht
    exact ⟨Walk.cons h1 (Walk.cons h2 (Walk.cons h3 (Walk.cons h4 Walk.nil))), rfl⟩
  · rintro ⟨p, hp⟩
    cases p with
    | nil => simp at hp
    | cons h1 p1 =>
      cases p1 with
      | nil => simp at hp
      | cons h2 p2 =>
        cases p2 with
        | nil => simp at hp
        | cons h3 p3 =>
          cases p3 with
          | nil => simp at hp
          | cons h4 p4 =>
            cases p4 with
            | nil => rfl
            | cons _ _ => simp at hp
  · rintro ⟨⟨v, w, z⟩, ht⟩
    rfl

private lemma trace_pow4_eq_card_closedWalk4 {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] :
    ((G.adjMatrix ℤ) ^ 4).trace = ((closedWalk4Finset G).card : ℤ) := by
  rw [Matrix.trace]
  have h_diag : ∀ u : Fin n, ((G.adjMatrix ℤ) ^ 4) u u =
      ((Finset.univ.filter fun t : Fin n × Fin n × Fin n =>
        G.Adj u t.1 ∧ G.Adj t.1 t.2.1 ∧ G.Adj t.2.1 t.2.2 ∧ G.Adj t.2.2 u).card : ℤ) := by
    intro u
    rw [SimpleGraph.adjMatrix_pow_apply_eq_card_walk, walk4_equiv_quad]
  simp only [Matrix.diag, h_diag]
  norm_cast
  symm
  rw [closedWalk4Finset, Finset.card_eq_sum_card_fiberwise
      (f := fun q : Fin n × Fin n × Fin n × Fin n => q.1) (t := Finset.univ)]
  · refine Finset.sum_congr rfl fun u _ => ?_
    refine Finset.card_bij (fun q _ => q.2) ?_ ?_ ?_
    · intro q hq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
      rcases hq with ⟨⟨h1, h2, h3, h4⟩, rfl⟩
      exact ⟨h1, h2, h3, h4⟩
    · intro q1 hq1 q2 hq2 heq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq1 hq2
      exact Prod.ext (hq1.2.trans hq2.2.symm) heq
    · intro t ht
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
      exact ⟨(u, t), by simp [ht], rfl⟩
  · intro _ _; exact Finset.mem_univ _

private lemma card_closedWalk4_partition {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] :
    ((closedWalk4Finset G).card : ℤ) =
    ((orientedC4Finset G).card : ℤ) +
    2 * (∑ v : Fin n, ((G.degree v : ℤ) ^ 2)) -
    (∑ v : Fin n, (G.degree v : ℤ)) := by
  let C1 := (closedWalk4Finset G).filter fun q => q.1 = q.2.2.1
  let C2 := (closedWalk4Finset G).filter fun q => q.1 ≠ q.2.2.1 ∧ q.2.1 = q.2.2.2
  let C3 := orientedC4Finset G
  have h_part : closedWalk4Finset G = C1 ∪ (C2 ∪ C3) := by
    ext q
    simp only [C1, C2, C3, orientedC4Finset, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hq
      by_cases h1 : q.1 = q.2.2.1
      · exact Or.inl ⟨hq, h1⟩
      · by_cases h2 : q.2.1 = q.2.2.2
        · exact Or.inr (Or.inl ⟨hq, h1, h2⟩)
        · exact Or.inr (Or.inr ⟨hq, h1, h2⟩)
    · rintro (⟨hq, _⟩ | ⟨hq, _⟩ | ⟨hq, _⟩) <;> exact hq
  have h_disj23 : Disjoint C2 C3 := by
    rw [Finset.disjoint_left]
    intro q h2 h3
    simp only [C2, C3, orientedC4Finset, Finset.mem_filter] at h2 h3
    exact h3.2.2 h2.2.2
  have h_disj1 : Disjoint C1 (C2 ∪ C3) := by
    rw [Finset.disjoint_left]
    intro q h1 h23
    simp only [C1, C2, C3, orientedC4Finset, Finset.mem_union, Finset.mem_filter] at h1 h23
    rcases h23 with ⟨_, hne, _⟩ | ⟨_, hne, _⟩ <;> exact hne h1.2
  have h_card_tot : (closedWalk4Finset G).card = C1.card + C2.card + C3.card := by
    rw [h_part, Finset.card_union_of_disjoint h_disj1,
      Finset.card_union_of_disjoint h_disj23, Nat.add_assoc]
  -- Card of C1 (w = u): ∑ u, d_u^2
  have hC1 : C1.card = ∑ u : Fin n, G.degree u * G.degree u := by
    rw [Finset.card_eq_sum_card_fiberwise
        (f := fun q : Fin n × Fin n × Fin n × Fin n => q.1) (t := Finset.univ)]
    · refine Finset.sum_congr rfl fun u _ => ?_
      rw [← SimpleGraph.card_neighborFinset_eq_degree, ← Finset.card_product]
      refine Finset.card_bij (fun q _ => (q.2.1, q.2.2.2)) ?_ ?_ ?_
      · intro q hq
        simp only [C1, closedWalk4Finset, Finset.mem_filter, Finset.mem_univ,
          true_and, Finset.mem_product, SimpleGraph.mem_neighborFinset] at hq ⊢
        rcases hq with ⟨⟨⟨h1, _, _, h4⟩, _⟩, rfl⟩
        exact ⟨h1, h4.symm⟩
      · intro q1 h1 q2 h2 heq
        simp only [C1, Finset.mem_filter] at h1 h2
        have hpair := Prod.mk.inj heq
        have hv : q1.2.1 = q2.2.1 := hpair.1
        have hz : q1.2.2.2 = q2.2.2.2 := hpair.2
        have hu : q1.1 = q2.1 := h1.2.trans h2.2.symm
        have hw : q1.2.2.1 = q2.2.2.1 := h1.1.2.symm.trans (hu.trans h2.1.2)
        exact Prod.ext hu (Prod.ext hv (Prod.ext hw hz))
      · rintro ⟨v, z⟩ hvz
        simp only [Finset.mem_product, SimpleGraph.mem_neighborFinset] at hvz
        exact ⟨(u, v, u, z), by simp [C1, closedWalk4Finset, hvz.1, hvz.1.symm, hvz.2, hvz.2.symm], rfl⟩
    · intro _ _; exact Finset.mem_univ _
  -- Card of C2 (w ≠ u ∧ z = v): ∑ v, d_v * (d_v - 1)
  have hC2 : (C2.card : ℤ) = ∑ v : Fin n, ((G.degree v : ℤ) ^ 2 - (G.degree v : ℤ)) := by
    have hC2_nat : C2.card = ∑ v : Fin n, (G.neighborFinset v).offDiag.card := by
      rw [Finset.card_eq_sum_card_fiberwise
          (f := fun q : Fin n × Fin n × Fin n × Fin n => q.2.1) (t := Finset.univ)]
      · refine Finset.sum_congr rfl fun v _ => ?_
        refine Finset.card_bij (fun q _ => (q.1, q.2.2.1)) ?_ ?_ ?_
        · intro q hq
          simp only [C2, closedWalk4Finset, Finset.mem_filter, Finset.mem_univ,
            true_and, Finset.mem_offDiag, SimpleGraph.mem_neighborFinset] at hq ⊢
          rcases hq with ⟨⟨⟨h1, h2, _, _⟩, hne, _⟩, rfl⟩
          exact ⟨h1.symm, h2, hne⟩
        · intro q1 h1 q2 h2 heq
          simp only [C2, Finset.mem_filter] at h1 h2
          have hpair := Prod.mk.inj heq
          have hu : q1.1 = q2.1 := hpair.1
          have hw : q1.2.2.1 = q2.2.2.1 := hpair.2
          have hv : q1.2.1 = q2.2.1 := h1.2.trans h2.2.symm
          have hz : q1.2.2.2 = q2.2.2.2 := h1.1.2.2.symm.trans (hv.trans h2.1.2.2)
          exact Prod.ext hu (Prod.ext hv (Prod.ext hw hz))
        · rintro ⟨u, w⟩ huw
          simp only [Finset.mem_offDiag, SimpleGraph.mem_neighborFinset] at huw
          exact ⟨(u, v, w, v), by simp [C2, closedWalk4Finset, huw.1, huw.1.symm, huw.2.1, huw.2.1.symm, huw.2.2], rfl⟩
      · intro _ _; exact Finset.mem_univ _
    rw [hC2_nat]
    push_cast
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Finset.offDiag_card, SimpleGraph.card_neighborFinset_eq_degree]
    have hle : G.degree v ≤ G.degree v * G.degree v := Nat.le_mul_self (G.degree v)
    rw [Nat.cast_sub hle]
    push_cast
    ring
  have hC1_int : (C1.card : ℤ) = ∑ v : Fin n, (G.degree v : ℤ) ^ 2 := by
    rw [hC1]; push_cast; refine Finset.sum_congr rfl fun v _ => by ring
  have h_tot_int : ((closedWalk4Finset G).card : ℤ) =
      (C1.card : ℤ) + (C2.card : ℤ) + (C3.card : ℤ) := by exact_mod_cast h_card_tot
  rw [h_tot_int, hC1_int, hC2, Finset.sum_sub_distrib]
  ring

private lemma card_pair_ordered {α : Type*} [DecidableEq α] {p : Finset α}
    (hp : p.card = 2) :
    ((p ×ˢ p).filter fun ab => ab.1 ≠ ab.2).card = 2 := by
  rw [Finset.card_eq_two] at hp
  rcases hp with ⟨a, b, hab, rfl⟩
  have h_eq : (({a, b} : Finset α) ×ˢ {a, b} |>.filter fun ab => ab.1 ≠ ab.2) =
      {(a, b), (b, a)} := by
    ext ⟨x, y⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_insert,
      Finset.mem_singleton, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨rfl | rfl, rfl | rfl⟩, hne⟩
      · exact absurd rfl hne
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr ⟨rfl, rfl⟩
      · exact absurd rfl hne
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact ⟨⟨Or.inl rfl, Or.inr rfl⟩, hab⟩
      · exact ⟨⟨Or.inr rfl, Or.inl rfl⟩, hab.symm⟩
  rw [h_eq, Finset.card_pair]
  intro h; exact hab (congrArg Prod.fst h)

private lemma finset_pair_eq_pair_iff {α : Type*} [DecidableEq α] {a b c d : α} :
    ({a, b} : Finset α) = {c, d} ↔ (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  rw [← Finset.coe_inj, Finset.coe_pair, Finset.coe_pair, Set.pair_eq_pair_iff]

public theorem card_orientedC4_eq_eight_mul_unorderedC4 {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] :
    (orientedC4Finset G).card = 8 * (unorderedC4Finset G).card := by
  let proj : Fin n × Fin n × Fin n × Fin n → Finset (Finset (Fin n)) :=
    fun q => {{q.1, q.2.2.1}, {q.2.1, q.2.2.2}}
  rw [Finset.card_eq_sum_card_fiberwise (f := proj) (t := unorderedC4Finset G)]
  · have h_fib : ∀ S ∈ unorderedC4Finset G,
        ((orientedC4Finset G).filter fun q => proj q = S).card = 8 := by
      intro S hS
      simp only [unorderedC4Finset, Finset.mem_filter, Finset.mem_univ, true_and] at hS
      rcases hS with ⟨p₁, p₂, rfl, hp1, hp2, hdisj, hadj⟩
      have hp12_ne : p₁ ≠ p₂ := by
        intro heq; subst heq
        have hemp : p₁ = ∅ := Finset.bot_eq_empty ▸ disjoint_self.mp hdisj
        simp [hemp] at hp1
      let F1 := (orientedC4Finset G).filter fun q =>
        ({q.1, q.2.2.1} : Finset (Fin n)) = p₁ ∧ ({q.2.1, q.2.2.2} : Finset (Fin n)) = p₂
      let F2 := (orientedC4Finset G).filter fun q =>
        ({q.1, q.2.2.1} : Finset (Fin n)) = p₂ ∧ ({q.2.1, q.2.2.2} : Finset (Fin n)) = p₁
      have h_split : ((orientedC4Finset G).filter fun q => proj q = {p₁, p₂}) = F1 ∪ F2 := by
        ext q
        simp only [F1, F2, proj, Finset.mem_union, Finset.mem_filter]
        constructor
        · rintro ⟨hq, heq⟩
          have h_set := finset_pair_eq_pair_iff.mp heq
          rcases h_set with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Or.inl ⟨hq, h1, h2⟩
          · exact Or.inr ⟨hq, h1, h2⟩
        · rintro (⟨hq, h1, h2⟩ | ⟨hq, h1, h2⟩)
          · exact ⟨hq, by rw [h1, h2]⟩
          · exact ⟨hq, by rw [h1, h2, Finset.pair_comm]⟩
      have h_fdisj : Disjoint F1 F2 := by
        rw [Finset.disjoint_left]
        intro q h1 h2
        simp only [F1, F2, Finset.mem_filter] at h1 h2
        exact hp12_ne (h1.2.1.symm.trans h2.2.1)
      have h_half : ∀ (a b : Finset (Fin n)), a.card = 2 → b.card = 2 →
          (∀ x ∈ a, ∀ y ∈ b, G.Adj x y) →
          ((orientedC4Finset G).filter fun q =>
            ({q.1, q.2.2.1} : Finset (Fin n)) = a ∧
            ({q.2.1, q.2.2.2} : Finset (Fin n)) = b).card = 4 := by
        intro a b ha hb hab_adj
        let Pa := (a ×ˢ a).filter fun xy => xy.1 ≠ xy.2
        let Pb := (b ×ˢ b).filter fun xy => xy.1 ≠ xy.2
        have h_card_prod : (Pa ×ˢ Pb).card = 4 := by
          rw [Finset.card_product, card_pair_ordered ha, card_pair_ordered hb]
        rw [← h_card_prod]
        refine Finset.card_bij (fun q _ => ((q.1, q.2.2.1), (q.2.1, q.2.2.2))) ?_ ?_ ?_
        · intro q hq
          simp only [orientedC4Finset, closedWalk4Finset, Pa, Pb, Finset.mem_filter,
            Finset.mem_product, Finset.mem_univ, true_and] at hq ⊢
          rcases hq with ⟨⟨_, hne1, hne2⟩, hpa, hpb⟩
          have hu : q.1 ∈ a := by rw [← hpa]; simp
          have hw : q.2.2.1 ∈ a := by rw [← hpa]; simp
          have hv : q.2.1 ∈ b := by rw [← hpb]; simp
          have hz : q.2.2.2 ∈ b := by rw [← hpb]; simp
          exact ⟨⟨⟨hu, hw⟩, hne1⟩, ⟨⟨hv, hz⟩, hne2⟩⟩
        · intro q1 _ q2 _ heq
          have h1 := congrArg (fun x => x.1.1) heq
          have h2 := congrArg (fun x => x.2.1) heq
          have h3 := congrArg (fun x => x.1.2) heq
          have h4 := congrArg (fun x => x.2.2) heq
          exact Prod.ext h1 (Prod.ext h2 (Prod.ext h3 h4))
        · rintro ⟨⟨u, w⟩, ⟨v, z⟩⟩ hpab
          simp only [Pa, Pb, Finset.mem_product, Finset.mem_filter] at hpab
          rcases hpab with ⟨⟨⟨hu, hw⟩, huw⟩, ⟨⟨hv, hz⟩, hvz⟩⟩
          have hpa : ({u, w} : Finset (Fin n)) = a :=
            Finset.eq_of_subset_of_card_le (by intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption)
              (by rw [ha, Finset.card_pair huw])
          have hpb : ({v, z} : Finset (Fin n)) = b :=
            Finset.eq_of_subset_of_card_le (by intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption)
              (by rw [hb, Finset.card_pair hvz])
          refine ⟨(u, v, w, z), ?_, rfl⟩
          simp only [orientedC4Finset, closedWalk4Finset, Finset.mem_filter,
            Finset.mem_univ, true_and]
          exact ⟨⟨⟨hab_adj u hu v hv, (hab_adj w hw v hv).symm,
            hab_adj w hw z hz, (hab_adj u hu z hz).symm⟩, huw, hvz⟩, hpa, hpb⟩
      rw [h_split, Finset.card_union_of_disjoint h_fdisj,
        h_half p₁ p₂ hp1 hp2 hadj,
        h_half p₂ p₁ hp2 hp1 (fun x hx y hy => (hadj y hy x hx).symm)]
    rw [Finset.sum_congr rfl h_fib, Finset.sum_const, smul_eq_mul, mul_comm]
  · intro q hq
    simp only [Finset.mem_coe, orientedC4Finset, closedWalk4Finset, Finset.mem_filter,
      Finset.mem_univ, true_and] at hq
    rcases hq with ⟨⟨h1, h2, h3, h4⟩, hne1, hne2⟩
    simp only [Finset.mem_coe, unorderedC4Finset, proj, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨{q.1, q.2.2.1}, {q.2.1, q.2.2.2}, rfl, Finset.card_pair hne1,
      Finset.card_pair hne2, ?_, ?_⟩
    · rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx1 hx2
      rcases hx1 with rfl | rfl <;> rcases hx2 with heq | heq
      · exact h1.ne heq
      · exact h4.symm.ne heq
      · exact h2.symm.ne heq
      · exact h3.ne heq
    · intro x hx y hy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · exact h1
      · exact h4.symm
      · exact h2.symm
      · exact h3

public theorem graph_c4_trace_identity_mathlib {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] :
    (8 : ℤ) * ((unorderedC4Finset G).card : ℤ) =
    (1 : ℤ) * ((G.adjMatrix ℤ) ^ 4).trace +
    (-2 : ℤ) * (∑ v : Fin n, ((G.degree v : ℤ) ^ 2)) +
    (2 : ℤ) * (G.edgeFinset.card : ℤ) := by
  have h_tr := trace_pow4_eq_card_closedWalk4 G
  have h_part := card_closedWalk4_partition G
  have h_sym := card_orientedC4_eq_eight_mul_unorderedC4 G
  have h_hs : (∑ v : Fin n, (G.degree v : ℤ)) = 2 * (G.edgeFinset.card : ℤ) := by
    exact_mod_cast G.sum_degrees_eq_twice_card_edges
  have h_sym_z : ((orientedC4Finset G).card : ℤ) = 8 * ((unorderedC4Finset G).card : ℤ) := by
    exact_mod_cast h_sym
  rw [h_tr, h_part, h_hs, h_sym_z]
  ring


/-- Universal spectral / walk-trace lower bound for ALL finite simple graphs:
`8 * |E|^2 - 2 * n * |E| ≤ n * tr(A^4)`.
Sharp with exact equality on every `C_4`-free regular graph (e.g. `C_5` and the Petersen graph). -/
public theorem graph_c4_spectral_lower_bound_mathlib {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] :
    8 * (G.edgeFinset.card : ℤ) ^ 2 - 2 * (n : ℤ) * (G.edgeFinset.card : ℤ) ≤
      (n : ℤ) * ((G.adjMatrix ℤ) ^ 4).trace := by
  have h_id := graph_c4_trace_identity_mathlib G
  have h_c4_nn : (0 : ℤ) ≤ ((unorderedC4Finset G).card : ℤ) := Nat.cast_nonneg _
  have h_tr_ge :
      2 * (∑ v : Fin n, ((G.degree v : ℤ) ^ 2)) - 2 * (G.edgeFinset.card : ℤ) ≤
        ((G.adjMatrix ℤ) ^ 4).trace := by
    linarith [h_id, h_c4_nn]
  have h_cs :
      (∑ v : Fin n, (G.degree v : ℤ) * (1 : ℤ)) ^ 2 ≤
        (∑ v : Fin n, (G.degree v : ℤ) ^ 2) * (∑ _v : Fin n, (1 : ℤ) ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun v => (G.degree v : ℤ)) (fun _ => (1 : ℤ))
  have h_ones : (∑ _v : Fin n, (1 : ℤ) ^ 2) = (n : ℤ) := by
    simp
  have h_hs : (∑ v : Fin n, (G.degree v : ℤ) * (1 : ℤ)) = 2 * (G.edgeFinset.card : ℤ) := by
    simp only [mul_one]
    exact_mod_cast G.sum_degrees_eq_twice_card_edges
  rw [h_ones, h_hs] at h_cs
  have hn_nn : (0 : ℤ) ≤ (n : ℤ) := Nat.cast_nonneg n
  have h_mul := mul_le_mul_of_nonneg_left h_tr_ge hn_nn
  nlinarith [h_cs, h_mul]

end NeuralDecompile.Discovered.TierB

#print axioms NeuralDecompile.Discovered.TierB.graph_c4_trace_identity_mathlib
#print axioms NeuralDecompile.Discovered.TierB.graph_c4_spectral_lower_bound_mathlib
