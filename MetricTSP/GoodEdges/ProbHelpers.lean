module

public import MetricTSP.Basic.Graph
public import MetricTSP.Basic.Measures
public import MetricTSP.Basic.SpanningTrees
public import MetricTSP.Basic.BernoulliSum
public import MetricTSP.Cited.StronglyRayleigh

import MetricTSP.Cited.Proofs.Fact211
import MetricTSP.Cited.Proofs.Hurwitz
import MetricTSP.Cited.Proofs.MaxEntropy
import MetricTSP.Cited.Proofs.RankSeq
import MetricTSP.Cited.Proofs.StronglyRayleigh
import MetricTSP.Prelim.StronglyRayleigh
import MetricTSP.Prelim.BernoulliSumLaw
import MetricTSP.Prelim.BernoulliSums
import MetricTSP.Gurvits.UpDownTruncation
import MetricTSP.Gurvits.LogConcavity
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Shared probabilistic and SR conditioning helpers for Section 5.3

This file collects reusable lemmas about strongly Rayleigh measures, conditioning on maximum
cardinality or edge-exclusion events, count laws as Bernoulli sums, Markov's inequality,
spanning-tree cut connectivity, and product-measure independence (used in Lemmas 5.15–5.17):

* `isSpanningTree_cut_pos`: every nonempty proper cut of a spanning tree contains at least one edge.
* `srClosedCondOut_finset`: conditioning an SR probability measure on `(F ∩ T).card = 0` preserves SR.
* `fact_2_12_maxCard`: generalized Fact 2.12 for conditioning a `d`-homogeneous SR measure on
  `(F ∩ T).card = k` when `(F ∩ T).card ≤ k` a.s., plus SR preservation via `srClosedMaxCard`.
* `prob_maxCard_ge`: lower bound `1 - (k - E[F_T]) ≤ P[(F ∩ T).card = k]` when `F_T ≤ k` a.s.
* `isTreeOn_two_iff_union` and `isTreeOn_three_iff_union`: rewriting simultaneous tree events on
  disjoint sets as a single maximum-cardinality event on the union of their internal edge sets.
* `sr_count_isBernoulliSum` and `sr_count_logConcave`: the law of `(F ∩ T).card` under an SR
  measure is a `BS(E[F_T])` law, log-concave with no internal zeros.
* `markov_prob_le_of_ge`: Markov bound `1 - (E[F_T] - a) / m ≤ P[F_T ≤ a + m - 1]` when `F_T ≥ a` a.s.
* `expect_cond_eq_of_product`: conditioning a product measure `product ν₁ ν₂ E₁ E₂` on an event
  depending only on `E₁` leaves the expectation of any `F ⊆ E₂` unchanged.
-/

public section

namespace MetricTSP

open Finset

/-! ### Spanning-tree cut connectivity -/

/-- In any spanning tree `T` of a loopless graph `(V, E)`, every nonempty proper vertex subset
`S` has at least one edge of `T` crossing `δ(S)`. -/
theorem isSpanningTree_cut_pos {V : Type*} [Fintype V] [DecidableEq V]
    {E T : Finset (Sym2 V)} {S : Finset V}
    (hT : IsSpanningTree E T) (hne : S.Nonempty) (hproper : S ≠ univ) :
    1 ≤ (cut E S ∩ T).card := by
  classical
  obtain ⟨u, hu⟩ := hne
  have hcompl_ne : Sᶜ.Nonempty := by
    rw [nonempty_iff_ne_empty]
    intro h
    apply hproper
    ext x
    simp only [mem_univ, iff_true]
    by_contra hx
    have : x ∈ Sᶜ := mem_compl.mpr hx
    rw [h] at this
    exact notMem_empty x this
  obtain ⟨v, hv⟩ := hcompl_ne
  have hv' : v ∉ S := mem_compl.mp hv
  obtain ⟨w⟩ := hT.2.1.preconnected u v
  -- Induct along the walk `w` from `u ∈ S` to `v ∉ S` to find an edge crossing `S`.
  have hex : ∃ a b, a ∈ S ∧ b ∉ S ∧ (SimpleGraph.fromEdgeSet (T : Set (Sym2 V))).Adj a b := by
    induction w with
    | nil => exact absurd hu hv'
    | @cons x y z hadj rest ih =>
      by_cases hy : y ∈ S
      · exact ih hy hv hv'
      · exact ⟨x, y, hu, hy, hadj⟩
  obtain ⟨a, b, ha, hb, hadj⟩ := hex
  have hab_T : s(a, b) ∈ T := by
    have h1 := (SimpleGraph.fromEdgeSet_adj (s := (T : Set (Sym2 V)))).mp hadj
    exact Finset.mem_coe.mp h1.1
  have hab_E : s(a, b) ∈ E := hT.1 hab_T
  have hab_cut : s(a, b) ∈ cut E S := mem_cut.mpr ⟨hab_E, Or.inl ⟨ha, hb⟩⟩
  exact card_pos.mpr ⟨s(a, b), mem_inter.mpr ⟨hab_cut, hab_T⟩⟩

/-! ### Elementary `prob` / `cond` / `expect` helpers -/

theorem goodEdges_prob_and_eq_mul_cond {ι : Type*} [Fintype ι] [DecidableEq ι]
    {μ : Finset ι → ℝ} {P Q : Finset ι → Prop} (hpos : 0 < prob μ Q) :
    prob μ (fun S => P S ∧ Q S) = prob μ Q * prob (cond μ Q) P := by
  rw [prob_cond_eq_div, mul_div_cancel₀ _ hpos.ne']

theorem prob_and_ge_union {ι : Type*} [Fintype ι] [DecidableEq ι]
    {μ : Finset ι → ℝ} (hprob : IsProbMeasure μ) (P Q : Finset ι → Prop) :
    prob μ P + prob μ Q - 1 ≤ prob μ (fun S => P S ∧ Q S) := by
  classical
  have h1 : prob μ (fun S => P S ∧ Q S) + prob μ (fun S => P S ∧ ¬ Q S) = prob μ P := by
    simp only [prob, ← sum_add_distrib]
    refine sum_congr rfl fun S _ => by by_cases hP : P S <;> by_cases hQ : Q S <;> simp [hP, hQ]
  have h2 : prob μ (fun S => P S ∧ ¬ Q S) ≤ prob μ (fun S => ¬ Q S) :=
    prob_mono hprob fun _ h => h.2
  have h3 := prob_add_prob_not hprob Q
  linarith

theorem expect_add {ι : Type*} [Fintype ι] (μ : Finset ι → ℝ) (f g : Finset ι → ℝ) :
    expect μ (fun S => f S + g S) = expect μ f + expect μ g := by
  simp only [expect, mul_add, sum_add_distrib]

theorem expect_card_union_of_disjoint {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ : Finset ι → ℝ) {A B : Finset ι} (hdisj : Disjoint A B) :
    expect μ (fun T => (((A ∪ B) ∩ T).card : ℝ)) =
      expect μ (fun T => ((A ∩ T).card : ℝ)) + expect μ (fun T => ((B ∩ T).card : ℝ)) := by
  rw [expect_card_inter, expect_card_inter, expect_card_inter, sum_union hdisj]

theorem goodEdges_expect_card_inter_eq_sum {ι : Type*} [Fintype ι] [DecidableEq ι]
    {μ : Finset ι → ℝ} {E : Finset ι} {x : ι → ℝ}
    (hmarg : ∀ e ∈ E, marginal μ e = x e) {F : Finset ι} (hF : F ⊆ E) :
    expect μ (fun T => ((F ∩ T).card : ℝ)) = ∑ e ∈ F, x e := by
  rw [expect_card_inter]
  exact sum_congr rfl fun e he => hmarg e (hF he)

/-- Markov lower bound: if `F_T ≥ a` a.s. under `μ` and `m ≥ 1`, then
`1 - (E_μ[F_T] - a) / m ≤ P_μ[F_T ≤ a + m - 1]`. -/
theorem markov_prob_le_of_ge {ι : Type*} [Fintype ι] [DecidableEq ι]
    {μ : Finset ι → ℝ} (hprob : IsProbMeasure μ) {F : Finset ι} {a m : ℕ}
    (hm : 1 ≤ m) (hge : ∀ T, μ T ≠ 0 → a ≤ (F ∩ T).card) :
    1 - (expect μ (fun T => ((F ∩ T).card : ℝ)) - (a : ℝ)) / (m : ℝ) ≤
      prob μ (fun T => (F ∩ T).card < a + m) := by
  classical
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hpt : ∀ T : Finset ι,
      (if a + m ≤ (F ∩ T).card then (m : ℝ) * μ T else 0) ≤
        μ T * (((F ∩ T).card : ℝ) - (a : ℝ)) := by
    intro T
    by_cases hμ : μ T = 0
    · simp [hμ]
    · have hnn : 0 ≤ μ T := hprob.1 T
      have haT : a ≤ (F ∩ T).card := hge T hμ
      split_ifs with hbig
      · have hle : (a : ℝ) + (m : ℝ) ≤ ((F ∩ T).card : ℝ) := by exact_mod_cast hbig
        nlinarith
      · have hle : (a : ℝ) ≤ ((F ∩ T).card : ℝ) := by exact_mod_cast haT
        nlinarith
  have hsum := sum_le_sum fun T (_ : T ∈ univ) => hpt T
  have hLHS : (∑ T : Finset ι, if a + m ≤ (F ∩ T).card then (m : ℝ) * μ T else 0) =
      (m : ℝ) * prob μ (fun T => a + m ≤ (F ∩ T).card) := by
    simp only [prob, mul_sum]
    refine sum_congr rfl fun T _ => by split_ifs <;> ring
  have hRHS : (∑ T : Finset ι, μ T * (((F ∩ T).card : ℝ) - (a : ℝ))) =
      expect μ (fun T => ((F ∩ T).card : ℝ)) - (a : ℝ) := by
    simp only [expect, mul_sub, sum_sub_distrib, ← sum_mul, hprob.2, one_mul]
  rw [hLHS, hRHS] at hsum
  have hcompl : prob μ (fun T => (F ∩ T).card < a + m) +
      prob μ (fun T => a + m ≤ (F ∩ T).card) = 1 := by
    have h := prob_add_prob_not hprob (fun T => (F ∩ T).card < a + m)
    rw [← h]
    congr 1
    exact prob_congr fun _ _ => not_lt.symm
  have hdiv : prob μ (fun T => a + m ≤ (F ∩ T).card) ≤
      (expect μ (fun T => ((F ∩ T).card : ℝ)) - (a : ℝ)) / (m : ℝ) :=
    (le_div_iff₀ hm_pos).mpr (by linarith)
  linarith

/-! ### SR closure under `F_T = 0` and generalized maximum-cardinality conditioning -/

/-- Conditioning an SR probability measure on `(F ∩ T).card = 0` preserves SR. -/
theorem srClosedCondOut_finset {ι : Type} [Fintype ι] [DecidableEq ι]
    {μ : Finset ι → ℝ} (hprob : IsProbMeasure μ) (hSR : IsStronglyRayleigh μ)
    (F : Finset ι) (hpos : 0 < prob μ (fun T => (F ∩ T).card = 0)) :
    IsStronglyRayleigh (cond μ fun T => (F ∩ T).card = 0) := by
  classical
  induction F using Finset.induction_on generalizing μ with
  | empty =>
    have heq : cond μ (fun T => ((∅ : Finset ι) ∩ T).card = 0) = μ := by
      ext T
      simp [cond, prob_true hprob]
    rw [heq]
    exact hSR
  | @insert e s he ih =>
    have hpos_e : 0 < prob μ (fun T => e ∉ T) := by
      refine lt_of_lt_of_le hpos (prob_mono hprob fun T hT heT => ?_)
      have hne : (insert e s ∩ T).Nonempty := ⟨e, mem_inter.mpr ⟨mem_insert_self e s, heT⟩⟩
      exact (card_pos.mpr hne).ne' hT
    let μ₁ := cond μ (fun T => e ∉ T)
    have hμ₁_prob : IsProbMeasure μ₁ := isProbMeasure_cond hprob hpos_e
    have hμ₁_SR : IsStronglyRayleigh μ₁ := srClosedCondOut ι μ e hprob hSR hpos_e
    have hiff : ∀ T, ((insert e s ∩ T).card = 0) ↔ ((s ∩ T).card = 0 ∧ e ∉ T) := by
      intro T
      simp only [card_eq_zero, eq_empty_iff_forall_notMem, mem_inter, mem_insert]
      constructor
      · intro h
        exact ⟨fun x ⟨hxs, hxT⟩ => h x ⟨Or.inr hxs, hxT⟩, fun heT => h e ⟨Or.inl rfl, heT⟩⟩
      · rintro ⟨hs, hne⟩ x ⟨rfl | hxs, hxT⟩
        · exact hne hxT
        · exact hs x ⟨hxs, hxT⟩
    have hpos_and : 0 < prob μ (fun T => (s ∩ T).card = 0 ∧ e ∉ T) := by
      rwa [prob_congr fun T _ => (hiff T).symm]
    have hpos_s : 0 < prob μ₁ (fun T => (s ∩ T).card = 0) := by
      rw [prob_cond_eq_div]
      exact div_pos hpos_and hpos_e
    have hcond_eq : cond μ (fun T => (insert e s ∩ T).card = 0) =
        cond μ₁ (fun T => (s ∩ T).card = 0) := by
      rw [cond_cond hpos_and hprob]
      exact cond_congr_support fun T _ => hiff T
    rw [hcond_eq]
    exact ih hμ₁_prob hμ₁_SR hpos_s

/-- Lower bound on the probability of attaining the maximum possible intersection size `k`:
if `(F ∩ T).card ≤ k` a.s. under `μ`, then `1 - (k - E_μ[F_T]) ≤ P_μ[(F ∩ T).card = k]`. -/
theorem prob_maxCard_ge {ι : Type*} [Fintype ι] [DecidableEq ι]
    {μ : Finset ι → ℝ} (hprob : IsProbMeasure μ) {F : Finset ι} {k : ℕ}
    (hle : ∀ T, μ T ≠ 0 → (F ∩ T).card ≤ k) :
    1 - ((k : ℝ) - expect μ (fun T => ((F ∩ T).card : ℝ))) ≤
      prob μ (fun T => (F ∩ T).card = k) := by
  classical
  have hpt : ∀ T : Finset ι,
      μ T * ((F ∩ T).card : ℝ) ≤
        μ T * (k : ℝ) - if (F ∩ T).card = k then 0 else μ T := by
    intro T
    by_cases hμ : μ T = 0
    · simp [hμ]
    · have hnn : 0 ≤ μ T := hprob.1 T
      have hcard := hle T hμ
      split_ifs with heq
      · rw [heq]; linarith
      · have hlt : ((F ∩ T).card : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast (by omega : (F ∩ T).card + 1 ≤ k)
        nlinarith
  have hsum := sum_le_sum fun T (_ : T ∈ univ) => hpt T
  rw [sum_sub_distrib, ← sum_mul, hprob.2, one_mul] at hsum
  have hcomp : (∑ T : Finset ι, if (F ∩ T).card = k then 0 else μ T) =
      1 - prob μ (fun T => (F ∩ T).card = k) := by
    have htot : prob μ (fun T => (F ∩ T).card = k) +
        (∑ T : Finset ι, if (F ∩ T).card = k then 0 else μ T) = 1 := by
      rw [← hprob.2]
      simp only [prob, ← sum_add_distrib]
      refine sum_congr rfl fun T _ => by split_ifs <;> ring
    linarith
  rw [hcomp] at hsum
  change expect μ (fun T => ((F ∩ T).card : ℝ)) ≤ (k : ℝ) - (1 - prob μ (fun T => (F ∩ T).card = k)) at hsum
  linarith

/-- Generalized Fact 2.12 (`fact:e1`) for conditioning a `d`-homogeneous SR probability measure `μ`
on a maximum-cardinality event `(F ∩ T).card = k` (where `(F ∩ T).card ≤ k` a.s.):
1. `cond μ (fun T => (F ∩ T).card = k)` is SR (by `srClosedMaxCard`).
2. For `B` disjoint from `F`, `E_μ[B_T] - q ≤ E_{μ'}[B_T] ≤ E_μ[B_T]`.
3. For `A ⊆ F`, `E_μ[A_T] ≤ E_{μ'}[A_T] ≤ E_μ[A_T] + q`,
where `q = k - E_μ[F_T]`. -/
theorem fact_2_12_maxCard {ι : Type} [Fintype ι] [DecidableEq ι]
    {μ : Finset ι → ℝ} {d : ℕ} {F : Finset ι} {k : ℕ}
    (hprob : IsProbMeasure μ) (hSR : IsStronglyRayleigh μ) (hhom : IsHomogeneous μ d)
    (hle : ∀ T, μ T ≠ 0 → (F ∩ T).card ≤ k)
    (hpos : 0 < prob μ (fun T => (F ∩ T).card = k)) :
    let ν := cond μ (fun T => (F ∩ T).card = k)
    let q := (k : ℝ) - expect μ (fun T => ((F ∩ T).card : ℝ))
    IsStronglyRayleigh ν ∧
    (∀ B : Finset ι, Disjoint B F →
      expect μ (fun T => ((B ∩ T).card : ℝ)) - q ≤ expect ν (fun T => ((B ∩ T).card : ℝ)) ∧
      expect ν (fun T => ((B ∩ T).card : ℝ)) ≤ expect μ (fun T => ((B ∩ T).card : ℝ))) ∧
    (∀ A : Finset ι, A ⊆ F →
      expect μ (fun T => ((A ∩ T).card : ℝ)) ≤ expect ν (fun T => ((A ∩ T).card : ℝ)) ∧
      expect ν (fun T => ((A ∩ T).card : ℝ)) ≤ expect μ (fun T => ((A ∩ T).card : ℝ)) + q) := by
  classical
  intro ν q
  have hSR_ν : IsStronglyRayleigh ν := by
    have hcomm : (fun T => (F ∩ T).card = k) = (fun T => (T ∩ F).card = k) := by
      ext T; rw [inter_comm]
    rw [show ν = cond μ (fun T => (T ∩ F).card = k) by rw [← hcomm]]
    exact srClosedMaxCard ι μ F k hprob hSR (fun T hT => by rw [inter_comm]; exact hle T hT)
      (by rwa [← hcomm])
  have hν_prob : IsProbMeasure ν := isProbMeasure_cond hprob hpos
  have hcard : ∀ T, μ T ≠ 0 → T.card = d := isHomogeneous_support_card hprob hhom
  have hiff_ge : ∀ T, μ T ≠ 0 → ((F ∩ T).card = k ↔ k ≤ (F ∩ T).card) := fun T hT => by
    have := hle T hT; omega
  have hν_eq : ν = cond μ (fun T => k ≤ (F ∩ T).card) := cond_congr_support hiff_ge
  have hpos_ge : 0 < prob μ (fun T => k ≤ (F ∩ T).card) := by
    rwa [prob_congr fun T hT => (hiff_ge T hT).symm]
  -- Fact 2.11 gives monotonicity of marginals inside and outside `F`.
  have hdecr : ∀ e, e ∉ F → marginal ν e ≤ marginal μ e := fun e he => by
    rw [hν_eq]
    exact (fact_2_11 ι μ F e k hprob hSR).1 he hpos_ge
  have hincr : ∀ e, e ∈ F → marginal μ e ≤ marginal ν e := fun e he => by
    rw [hν_eq]
    exact (fact_2_11 ι μ F e k hprob hSR).2.2.1 he hpos_ge
  -- `E_ν[F_T] = k` and `E_ν[|T|] = d = E_μ[|T|]`.
  have hνF : expect ν (fun T => ((F ∩ T).card : ℝ)) = (k : ℝ) := by
    have h1 : expect ν (fun T => ((F ∩ T).card : ℝ)) = expect ν (fun _ => (k : ℝ)) := by
      simp only [expect]
      refine sum_congr rfl fun T _ => ?_
      by_cases hT : ν T = 0
      · simp [hT]
      · have hF : (F ∩ T).card = k := by
          by_contra hne; exact hT (by simp [ν, cond, hne])
        rw [hF]
    rw [h1]
    simp only [expect, ← sum_mul, hν_prob.2, one_mul]
  have hEμ_card : expect μ (fun T => (T.card : ℝ)) = d := by
    simp only [expect]
    have h1 : (∑ T : Finset ι, μ T * (T.card : ℝ)) = ∑ T : Finset ι, μ T * (d : ℝ) :=
      sum_congr rfl fun T _ => by by_cases hT : μ T = 0; simp [hT]; rw [hcard T hT]
    rw [h1, ← sum_mul, hprob.2, one_mul]
  have hEν_card : expect ν (fun T => (T.card : ℝ)) = d := by
    simp only [expect]
    have h1 : (∑ T : Finset ι, ν T * (T.card : ℝ)) = ∑ T : Finset ι, ν T * (d : ℝ) :=
      sum_congr rfl fun T _ => by
        by_cases hT : ν T = 0
        · simp [hT]
        · have hμT : μ T ≠ 0 := fun h0 => hT (by simp [ν, cond, h0])
          rw [hcard T hμT]
    rw [h1, ← sum_mul, hν_prob.2, one_mul]
  have htot_μ : (∑ e ∈ F, marginal μ e) + ∑ e ∈ Fᶜ, marginal μ e = d := by
    rw [sum_add_sum_compl, ← expect_card, hEμ_card]
  have htot_ν : (∑ e ∈ F, marginal ν e) + ∑ e ∈ Fᶜ, marginal ν e = d := by
    rw [sum_add_sum_compl, ← expect_card, hEν_card]
  rw [expect_card_inter] at hνF
  refine ⟨hSR_ν, ?_, ?_⟩
  · intro B hB
    rw [expect_card_inter, expect_card_inter]
    refine ⟨?_, sum_le_sum fun e he => hdecr e (disjoint_left.mp hB he)⟩
    have hBsub : B ⊆ Fᶜ := fun e he => mem_compl.mpr (disjoint_left.mp hB he)
    have hdiff_le : ∑ e ∈ B, (marginal μ e - marginal ν e) ≤
        ∑ e ∈ Fᶜ, (marginal μ e - marginal ν e) :=
      sum_le_sum_of_subset_of_nonneg hBsub fun e he _ =>
        sub_nonneg.mpr (hdecr e (mem_compl.mp he))
    rw [sum_sub_distrib, sum_sub_distrib] at hdiff_le
    dsimp only [q]; rw [expect_card_inter]
    linarith
  · intro A hA
    rw [expect_card_inter, expect_card_inter]
    refine ⟨sum_le_sum fun e he => hincr e (hA he), ?_⟩
    have hdiff_le : ∑ e ∈ A, (marginal ν e - marginal μ e) ≤
        ∑ e ∈ F, (marginal ν e - marginal μ e) :=
      sum_le_sum_of_subset_of_nonneg hA fun e he _ => sub_nonneg.mpr (hincr e he)
    rw [sum_sub_distrib, sum_sub_distrib] at hdiff_le
    dsimp only [q]; rw [expect_card_inter]
    linarith

/-! ### Simultaneous tree events on disjoint vertex sets -/

theorem disjoint_edgesIn_of_disjoint {V : Type*} [DecidableEq V]
    (E : Finset (Sym2 V)) {u v : Finset V} (hdisj : Disjoint u v) :
    Disjoint (edgesIn E u) (edgesIn E v) := by
  rw [disjoint_left]
  intro e hu hv
  induction e using Sym2.ind with
  | _ a b => exact disjoint_left.mp hdisj (mem_edgesIn.mp hu).2.1 (mem_edgesIn.mp hv).2.1

/-- For disjoint nonempty `u, v` and any spanning tree `T`,
`|((E(u) ∪ E(v)) ∩ T)| ≤ (|u| - 1) + (|v| - 1)`, with equality iff `u` and `v` are both trees. -/
theorem isTreeOn_two_iff_union {V : Type*} [Fintype V] [DecidableEq V]
    {E T : Finset (Sym2 V)} {u v : Finset V}
    (hE : ∀ e ∈ E, ¬ e.IsDiag) (hT : IsSpanningTree E T)
    (hu : u.Nonempty) (hv : v.Nonempty) (hdisj : Disjoint u v) :
    ((edgesIn E u ∪ edgesIn E v) ∩ T).card ≤ (u.card - 1) + (v.card - 1) ∧
    (((edgesIn E u ∪ edgesIn E v) ∩ T).card = (u.card - 1) + (v.card - 1) ↔
      IsTreeOn E u T ∧ IsTreeOn E v T) := by
  have hdE := disjoint_edgesIn_of_disjoint E hdisj
  have hsplit : ((edgesIn E u ∪ edgesIn E v) ∩ T).card =
      (edgesIn E u ∩ T).card + (edgesIn E v ∩ T).card := by
    rw [union_inter_distrib_right,
      card_union_of_disjoint (hdE.mono inter_subset_left inter_subset_left)]
  have h1 := isSpanningTree_edgesIn_card_le hE hT hu
  have h2 := isSpanningTree_edgesIn_card_le hE hT hv
  rw [hsplit]
  refine ⟨by omega, ?_⟩
  simp only [IsTreeOn]
  omega

/-- For pairwise disjoint nonempty `u, v, w` and any spanning tree `T`,
`|((E(u) ∪ E(v) ∪ E(w)) ∩ T)| ≤ (|u| - 1) + (|v| - 1) + (|w| - 1)`, with equality iff
`u, v, w` are all trees. -/
theorem isTreeOn_three_iff_union {V : Type*} [Fintype V] [DecidableEq V]
    {E T : Finset (Sym2 V)} {u v w : Finset V}
    (hE : ∀ e ∈ E, ¬ e.IsDiag) (hT : IsSpanningTree E T)
    (hu : u.Nonempty) (hv : v.Nonempty) (hw : w.Nonempty)
    (huv : Disjoint u v) (hvw : Disjoint v w) (huw : Disjoint u w) :
    ((edgesIn E u ∪ edgesIn E v ∪ edgesIn E w) ∩ T).card ≤
      (u.card - 1) + (v.card - 1) + (w.card - 1) ∧
    (((edgesIn E u ∪ edgesIn E v ∪ edgesIn E w) ∩ T).card =
      (u.card - 1) + (v.card - 1) + (w.card - 1) ↔
      IsTreeOn E u T ∧ IsTreeOn E v T ∧ IsTreeOn E w T) := by
  have hd_uv := disjoint_edgesIn_of_disjoint E huv
  have hd_uw := disjoint_edgesIn_of_disjoint E huw
  have hd_vw := disjoint_edgesIn_of_disjoint E hvw
  have hd_uvw : Disjoint (edgesIn E u ∪ edgesIn E v) (edgesIn E w) :=
    disjoint_union_left.mpr ⟨hd_uw, hd_vw⟩
  have hsplit : ((edgesIn E u ∪ edgesIn E v ∪ edgesIn E w) ∩ T).card =
      (edgesIn E u ∩ T).card + (edgesIn E v ∩ T).card + (edgesIn E w ∩ T).card := by
    rw [union_inter_distrib_right,
      card_union_of_disjoint (hd_uvw.mono inter_subset_left inter_subset_left),
      union_inter_distrib_right,
      card_union_of_disjoint (hd_uv.mono inter_subset_left inter_subset_left)]
  have h1 := isSpanningTree_edgesIn_card_le hE hT hu
  have h2 := isSpanningTree_edgesIn_card_le hE hT hv
  have h3 := isSpanningTree_edgesIn_card_le hE hT hw
  rw [hsplit]
  refine ⟨by omega, ?_⟩
  simp only [IsTreeOn]
  omega

/-- If `u` and `v` are disjoint nonempty sets and `T` is a spanning tree with `u` and `v` trees,
then `(edgesBetween E u v ∩ T).card ≤ 1`, with equality iff `u ∪ v` is a tree. -/
theorem isSpanningTree_edgesBetween_card_le_one {V : Type*} [Fintype V] [DecidableEq V]
    {E T : Finset (Sym2 V)} {u v : Finset V}
    (hE : ∀ e ∈ E, ¬ e.IsDiag) (hT : IsSpanningTree E T)
    (hu : u.Nonempty) (hv : v.Nonempty) (hdisj : Disjoint u v)
    (hTu : IsTreeOn E u T) (hTv : IsTreeOn E v T) :
    (edgesBetween E u v ∩ T).card ≤ 1 ∧
    ((edgesBetween E u v ∩ T).card = 1 ↔ IsTreeOn E (u ∪ v) T) := by
  have hpart : edgesIn E (u ∪ v) = edgesIn E u ∪ edgesIn E v ∪ edgesBetween E u v := by
    ext e
    induction e using Sym2.ind with
    | _ a b => simp only [mem_union, mem_edgesIn, mem_edgesBetween]; tauto
  have hd1 := disjoint_edgesIn_of_disjoint E hdisj
  have hd2 : Disjoint (edgesIn E u ∪ edgesIn E v) (edgesBetween E u v) := by
    rw [disjoint_left]
    intro e h1 h2
    induction e using Sym2.ind with
    | _ a b =>
      rcases mem_edgesBetween.mp h2 with ⟨_, ⟨ha, hb⟩ | ⟨hb, ha⟩⟩
      · rcases mem_union.mp h1 with h | h
        · exact disjoint_left.mp hdisj (mem_edgesIn.mp h).2.2 hb
        · exact disjoint_left.mp hdisj ha (mem_edgesIn.mp h).2.1
      · rcases mem_union.mp h1 with h | h
        · exact disjoint_left.mp hdisj (mem_edgesIn.mp h).2.1 ha
        · exact disjoint_left.mp hdisj hb (mem_edgesIn.mp h).2.2
  have hsplit : (edgesIn E (u ∪ v) ∩ T).card =
      (edgesIn E u ∩ T).card + (edgesIn E v ∩ T).card + (edgesBetween E u v ∩ T).card := by
    rw [hpart, union_inter_distrib_right,
      card_union_of_disjoint (hd2.mono inter_subset_left inter_subset_left),
      union_inter_distrib_right,
      card_union_of_disjoint (hd1.mono inter_subset_left inter_subset_left)]
  have hle := isSpanningTree_edgesIn_card_le hE hT (hu.mono (subset_union_left (s₂ := v)))
  have hu1 : 1 ≤ u.card := card_pos.mpr hu
  have hv1 : 1 ≤ v.card := card_pos.mpr hv
  rw [card_union_of_disjoint hdisj] at hle
  simp only [IsTreeOn] at hTu hTv ⊢
  rw [hsplit, hTu, hTv] at hle ⊢
  rw [card_union_of_disjoint hdisj]
  omega

/-! ### Count law of `(F ∩ T).card` under an SR measure -/

/-- Under an SR probability measure `μ`, the count law `X k = P_μ[(F ∩ T).card = k]` of any
subset `F` is a `BS(E_μ[F_T])` law, log-concave with no internal zeros on `[0, M]`, and satisfies
`lawProb X P = P_μ[P (F ∩ T).card]`. -/
theorem sr_count_law_props {ι : Type} [Fintype ι] [DecidableEq ι]
    {μ : Finset ι → ℝ} (hprob : IsProbMeasure μ) (hSR : IsStronglyRayleigh μ) (F : Finset ι) :
    let X : ℕ → ℝ := fun k => prob μ (fun T => (F ∩ T).card = k)
    IsBernoulliSum X (expect μ (fun T => ((F ∩ T).card : ℝ))) ∧
    (∀ M, IsLogConcave X M ∧ HasNoInternalZeros X M) ∧
    (∀ P : ℕ → Prop, lawProb X P = prob μ (fun T => P (F ∩ T).card)) := by
  classical
  intro X
  let ν := projection μ F
  have hν_prob : IsProbMeasure ν := isProbMeasure_projection hprob F
  have hν_SR : IsStronglyRayleigh ν := srClosedProjection ι μ F hprob hSR
  have hX_eq : X = rankSeq ν := by
    funext k
    dsimp only [X, ν]
    rw [rankSeq_projection]
    exact prob_congr fun T _ => by rw [inter_comm]
  have hmean_eq : expect ν (fun S => (S.card : ℝ)) = expect μ (fun T => ((F ∩ T).card : ℝ)) := by
    rw [expect_card, expect_card_inter]
    have hsub : F ⊆ univ := subset_univ F
    rw [← sum_subset hsub]
    · refine sum_congr rfl fun e he => ?_
      dsimp only [ν]
      rw [marginal, prob_projection]
      exact prob_congr fun T _ => by simp [he]
    · intro e _ heF
      dsimp only [ν]
      rw [marginal, prob_projection]
      have h0 : prob μ (fun T => e ∈ T ∩ F) = 0 := by
        rw [prob_congr (Q := fun _ => False) fun T _ => by simp [heF]]
        exact prob_false
      exact h0
  have hBS : IsBernoulliSum X (expect μ (fun T => ((F ∩ T).card : ℝ))) := by
    rw [hX_eq, ← hmean_eq]
    exact srRankSeq_isBernoulliSum srRankSeqBernoulliSum hν_prob hν_SR
  have hLC : ∀ M, IsLogConcave X M ∧ HasNoInternalZeros X M := fun M => by
    rw [hX_eq]
    exact rankSeq_logConcave_of_any_bound srRankSeqLogConcave hν_prob hν_SR M
  have hlaw : ∀ P : ℕ → Prop, lawProb X P = prob μ (fun T => P (F ∩ T).card) := fun P => by
    obtain ⟨n, _, p, _, _, hX_p⟩ := hBS
    rw [hX_p, lawProb_bernoulliSumLaw_eq_sum]
    have hsum_eq : ∑ k ∈ range (n + 1), (if P k then X k else 0) =
        prob μ (fun T => P (F ∩ T).card) := by
      have hsupp : ∀ T, μ T ≠ 0 → (F ∩ T).card ∈ range (n + 1) := by
        intro T hT
        by_contra hnot
        have hgt : n < (F ∩ T).card := by rw [mem_range] at hnot; omega
        have h0 : X (F ∩ T).card = 0 := by
          rw [hX_p]; exact bernoulliSumLaw_eq_zero_of_gt p hgt
        have hpos : 0 < X (F ∩ T).card := by
          have hnn := hprob.1 T
          have hposT : 0 < μ T := lt_of_le_of_ne hnn (Ne.symm hT)
          have hle : μ T ≤ prob μ (fun S => (F ∩ S).card = (F ∩ T).card) := by
            simp only [prob]
            calc μ T = if (F ∩ T).card = (F ∩ T).card then μ T else 0 := by simp
              _ ≤ ∑ S : Finset ι, if (F ∩ S).card = (F ∩ T).card then μ S else 0 :=
                  single_le_sum (f := fun S => if (F ∩ S).card = (F ∩ T).card then μ S else 0)
                    (fun S _ => by split_ifs; exact hprob.1 S; exact le_rfl) (mem_univ T)
              _ = _ := sum_congr rfl fun S _ => by
                  by_cases h : (F ∩ S).card = (F ∩ T).card <;> simp [h]
          linarith
        linarith
      simp only [X, prob]
      trans ∑ k ∈ range (n + 1), ∑ T : Finset ι, if P k ∧ (F ∩ T).card = k then μ T else 0
      · refine sum_congr rfl fun k _ => ?_
        by_cases hPk : P k
        · simp only [hPk, true_and, ↓reduceIte]
          exact sum_congr rfl fun T _ => by by_cases h : (F ∩ T).card = k <;> simp [h]
        · simp [hPk]
      rw [sum_comm]
      refine sum_congr rfl fun T _ => ?_
      by_cases hμT : μ T = 0
      · simp [hμT]
      · have hmem := hsupp T hμT
        by_cases hPT : P (F ∩ T).card
        · simp only [hPT, ↓reduceIte]
          rw [sum_eq_single (F ∩ T).card]
          · simp [hPT]
          · intro k _ hne; simp [Ne.symm hne]
          · intro hnot; exact absurd hmem hnot
        · simp only [hPT, ↓reduceIte]
          refine sum_eq_zero fun k _ => ?_
          by_cases heq : (F ∩ T).card = k
          · subst heq; simp [hPT]
          · simp [heq]
    simpa [← hX_p] using hsum_eq
  exact ⟨hBS, hLC, hlaw⟩

/-! ### Independence under product measures (for Fact 2.8) -/

/-- If `ν = product ν₁ ν₂ E₁ E₂` for disjoint `E₁, E₂` and probability measures `ν₁, ν₂` supported
on `E₁, E₂`, then conditioning `ν` on an event `P` depending only on `E₁` (with `P_ν[P] > 0`)
does not change the expectation of `F_T` for any `F ⊆ E₂`. -/
theorem expect_cond_eq_of_product {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ν₁ ν₂ : Finset ι → ℝ} {E₁ E₂ F : Finset ι}
    (hdisj : Disjoint E₁ E₂)
    (h₁_prob : IsProbMeasure ν₁) (h₂_prob : IsProbMeasure ν₂)
    (h₁_supp : IsSupportedOn ν₁ E₁) (h₂_supp : IsSupportedOn ν₂ E₂)
    (hF : F ⊆ E₂)
    {P : Finset ι → Prop} (hP_dep : ∀ T, P T ↔ P (T ∩ E₁))
    (hpos : 0 < prob (product ν₁ ν₂ E₁ E₂) P) :
    expect (cond (product ν₁ ν₂ E₁ E₂) P) (fun T => ((F ∩ T).card : ℝ)) =
      expect (product ν₁ ν₂ E₁ E₂) (fun T => ((F ∩ T).card : ℝ)) := by
  classical
  let ν := product ν₁ ν₂ E₁ E₂
  have hsum1 : ∑ A ∈ E₁.powerset, ν₁ A = 1 := by
    rw [← h₁_prob.2]
    refine sum_subset (subset_univ _) fun A _ hA => ?_
    by_contra hne; exact hA (mem_powerset.mpr (h₁_supp A hne))
  have hsum2 : ∑ B ∈ E₂.powerset, ν₂ B = 1 := by
    rw [← h₂_prob.2]
    refine sum_subset (subset_univ _) fun B _ hB => ?_
    by_contra hne; exact hB (mem_powerset.mpr (h₂_supp B hne))
  -- Factor sums over `(E₁ ∪ E₂).powerset` into products of sums over `E₁.powerset` and `E₂.powerset`.
  have hfactor : ∀ (f₁ f₂ : Finset ι → ℝ),
      (∑ T : Finset ι, ν T * (f₁ (T ∩ E₁) * f₂ (T ∩ E₂))) =
        (∑ A ∈ E₁.powerset, ν₁ A * f₁ A) * (∑ B ∈ E₂.powerset, ν₂ B * f₂ B) := by
    intro f₁ f₂
    have h1 : (∑ T : Finset ι, ν T * (f₁ (T ∩ E₁) * f₂ (T ∩ E₂))) =
        ∑ T ∈ (E₁ ∪ E₂).powerset, (ν₁ (T ∩ E₁) * f₁ (T ∩ E₁)) * (ν₂ (T ∩ E₂) * f₂ (T ∩ E₂)) := by
      rw [← sum_subset (subset_univ (E₁ ∪ E₂).powerset)]
      · refine sum_congr rfl fun T hT => ?_
        simp only [ν, product, mem_powerset.mp hT, ↓reduceIte]; ring
      · intro T _ hT
        have hnot : ¬ T ⊆ E₁ ∪ E₂ := by rwa [mem_powerset] at hT
        simp [ν, product, hnot]
    rw [h1, sum_mul_sum, ← sum_product']
    -- Bijection `(E₁ ∪ E₂).powerset ≃ E₁.powerset ×ˢ E₂.powerset` via `T ↦ (T ∩ E₁, T ∩ E₂)`.
    refine Finset.sum_nbij' (fun T => (T ∩ E₁, T ∩ E₂)) (fun p => p.1 ∪ p.2) ?_ ?_ ?_ ?_ ?_
    · intro T hT
      exact mem_product.mpr ⟨mem_powerset.mpr inter_subset_right, mem_powerset.mpr inter_subset_right⟩
    · intro p hp
      rcases mem_product.mp hp with ⟨h1, h2⟩
      exact mem_powerset.mpr (union_subset_union (mem_powerset.mp h1) (mem_powerset.mp h2))
    · intro T hT
      have hsub := mem_powerset.mp hT
      rw [← inter_union_distrib_left, inter_eq_left.mpr hsub]
    · intro p hp
      rcases mem_product.mp hp with ⟨h1, h2⟩
      have h1' := mem_powerset.mp h1
      have h2' := mem_powerset.mp h2
      ext : 1
      · dsimp only
        rw [union_inter_distrib_right, inter_eq_left.mpr h1',
          Finset.disjoint_iff_inter_eq_empty.mp (hdisj.mono_right h2').symm, union_empty]
      · dsimp only
        rw [union_inter_distrib_right, inter_eq_left.mpr h2',
          Finset.disjoint_iff_inter_eq_empty.mp (hdisj.mono_left h1'), empty_union]
    · intro _ _; rfl
  -- Compute `prob ν P`, `expect ν F_T`, and `expect (cond ν P) F_T` via `hfactor`.
  have hP_val : prob ν P = ∑ A ∈ E₁.powerset, ν₁ A * (if P A then 1 else 0) := by
    have h := hfactor (fun A => if P A then 1 else 0) (fun _ => 1)
    simp only [mul_one, hsum2] at h
    rw [← h]
    simp only [prob]
    refine sum_congr rfl fun T _ => ?_
    rw [hP_dep T]
    split_ifs <;> ring
  have hF_inter : ∀ T, F ∩ T = F ∩ (T ∩ E₂) := fun T => by
    ext x; simp only [mem_inter]; exact ⟨fun ⟨hxF, hxT⟩ => ⟨hxF, hxT, hF hxF⟩, fun ⟨hxF, hxT, _⟩ => ⟨hxF, hxT⟩⟩
  have hE_val : expect ν (fun T => ((F ∩ T).card : ℝ)) =
      ∑ B ∈ E₂.powerset, ν₂ B * ((F ∩ B).card : ℝ) := by
    have h := hfactor (fun _ => 1) (fun B => ((F ∩ B).card : ℝ))
    simp only [mul_one, one_mul, hsum1] at h
    rw [← h]
    simp only [expect]
    refine sum_congr rfl fun T _ => by rw [hF_inter T]
  have hcond_num : (∑ T : Finset ι, (if P T then ν T else 0) * ((F ∩ T).card : ℝ)) =
      prob ν P * expect ν (fun T => ((F ∩ T).card : ℝ)) := by
    rw [hP_val, hE_val, ← hfactor (fun A => if P A then 1 else 0) (fun B => ((F ∩ B).card : ℝ))]
    refine sum_congr rfl fun T _ => ?_
    rw [hP_dep T, hF_inter T]
    split_ifs <;> ring
  have hcond_eq : expect (cond ν P) (fun T => ((F ∩ T).card : ℝ)) =
      (∑ T : Finset ι, (if P T then ν T else 0) * ((F ∩ T).card : ℝ)) / prob ν P := by
    simp only [expect, cond, div_eq_mul_inv, sum_mul]
    refine sum_congr rfl fun T _ => by split_ifs <;> ring
  rw [hcond_eq, hcond_num, mul_div_cancel_left₀ _ hpos.ne']

end MetricTSP
