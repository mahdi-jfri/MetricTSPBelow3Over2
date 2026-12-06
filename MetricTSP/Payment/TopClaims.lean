module

public import MetricTSP.Payment.Concrete
public import MetricTSP.TwoOneOne.Defs
public import MetricTSP.MaxFlow.Event

import MetricTSP.Payment.Basic
import MetricTSP.Payment.TopCommon
import MetricTSP.MaxFlow.Corollaries510_511
import MetricTSP.MaxFlow.SRBounds
import MetricTSP.Prelim.BernoulliSums
import MetricTSP.Prelim.MaxEntropyTreeIndep
import MetricTSP.Cited.Proofs.Hoeffding
import MetricTSP.Cited.Proofs.Hurwitz
import MetricTSP.Cited.Proofs.RankSeq
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Claims 7.4 and 7.5 (`claim:211` and `claim:top`, Section 7.1)

This file proves the two probabilistic claims used in Lemma 7.3 (`lem:topedge`, `payment.tex:195–501`):

* **Claim 7.5** (`claim_7_5`, `claim:top`, `payment.tex:466–501`):
  For `u, u' ∈ ℋ` with `u'` an ancestor of `u`, under `ν = {μ | u' is a tree}`, if
  `x(δ(u) ∩ δ(u')) ∈ [ε, 1 - ε]`, then for every integer `k ≥ 0`,
  `P_ν[δ(u)_T odd | (δ(u) ∩ δ(u'))_T = k] ≤ 1 - ε + max{2 ε_η, ε²}`.
* **Product-measure generalizations** (`claim_7_5_of_dependsOn`, `claim_7_5_of_treeEvent`,
  `claim_7_5_of_ancestorTreeEvent`): the same bound when conditioning `ν = {μ | u' is a tree}` on
  any event depending only on `E \ E(u')` (covering top-edge reduction events `ℛ_{f, u'}` and
  `ℛ_{f, v'}` in Lemma 7.3 Cases 1b, 2, and 3).
* **Claim 7.4** (`claim_7_4`, `claim:211`, `payment.tex:446–463`):
  For `u ∈ ℋ` and a good top edge bundle `f = (u', v')` where `u' ∈ ℋ` is an ancestor of `u`
  with `x(δ(u) ∩ δ(u')) ≥ 1 - ε_{1/1}` and `f` is 2-1-1 good with respect to `u'`,
  `P[δ(u)_T odd | ℛ_{f, u'}] ≤ 2 ε_η + ε_{1/1}`.
-/

public section

namespace MetricTSP

open Finset

/-! ### Claim 7.5 (`claim:top`, `payment.tex:466–501`) -/

section Claim75

variable {V : Type} [Fintype V] [DecidableEq V]
variable {x₀ : Sym2 V → ℝ} {u₀ v₀ : V} {ε_η : ℝ}

private theorem prob_cond_condTree_le_one (H : Hierarchy x₀ u₀ v₀ ε_η) {μ : Finset (Sym2 V) → ℝ}
    (hmax : IsMaxEntropyDist H.E x₀ μ) (u' : Finset V) (E_out P : Finset (Sym2 V) → Prop) :
    prob (cond (condTree H μ u') E_out) P ≤ 1 := by
  by_cases hpos_t : 0 < prob μ (IsTreeOn H.E u')
  · have hν := cond_isProbMeasure hmax.1.1 hpos_t
    by_cases hpos_E : 0 < prob (condTree H μ u') E_out
    · exact prob_le_one_of_isProbMeasure (cond_isProbMeasure hν hpos_E) P
    · have h0 : prob (condTree H μ u') E_out = 0 :=
        le_antisymm (not_lt.mp hpos_E) (prob_nonneg_of_isProbMeasure hν _)
      have hcond0 : cond (condTree H μ u') E_out = 0 := by ext T; simp [cond, h0]
      have hz : prob (cond (condTree H μ u') E_out) P = 0 := by simp [hcond0, prob]
      linarith
  · have h0 : prob μ (IsTreeOn H.E u') = 0 :=
      le_antisymm (not_lt.mp hpos_t) (prob_nonneg_of_isProbMeasure hmax.1.1 _)
    have hzero : condTree H μ u' = 0 := by ext T; simp [condTree, cond, h0]
    have hz : prob (cond (condTree H μ u') E_out) P = 0 := by simp [hzero, cond, prob]
    linarith

/-- Core product-measure form of **Claim 7.5** (`claim:top`, `payment.tex:466–501`):
for `u, u' ∈ ℋ` with `u ⊆ u'` (`H.IsDescendant u u'`) and `x(δ(u) ∩ δ(u')) ∈ [ε, 1 - ε]`,
conditioning `ν = {μ | u' is a tree}` on *any* event `E_out` depending only on `E \ E(u')`
yields `P_{ν | E_out}[δ(u)_T odd] ≤ 1 - ε + max{2 ε_η, ε²}`. -/
theorem claim_7_5_of_dependsOn (H : Hierarchy x₀ u₀ v₀ ε_η) {μ : Finset (Sym2 V) → ℝ}
    (hx₀ : IsHeldKarpFeasible x₀) (hmax : IsMaxEntropyDist H.E x₀ μ)
    {u u' : Finset V} (hdesc : H.IsDescendant u u') {ε : ℝ}
    (hlo : ε ≤ ∑ e ∈ cut H.E u ∩ cut H.E u', x₀ e)
    (hhi : ∑ e ∈ cut H.E u ∩ cut H.E u', x₀ e ≤ 1 - ε)
    {E_out : Finset (Sym2 V) → Prop}
    (hdep : DependsOn (randEventOfPred E_out) (H.E \ edgesIn H.E u')) :
    prob (cond (condTree H μ u') E_out) (fun T => Odd (cut H.E u ∩ T).card) ≤
      1 - ε + max (2 * ε_η) (ε ^ 2) := by
  classical
  have hεη_nn : 0 ≤ ε_η := hierarchy_epsEta_nonneg H hx₀
  have hle1 := prob_cond_condTree_le_one H hmax u' E_out (fun T => Odd (cut H.E u ∩ T).card)
  -- Handle trivial parameter ranges where RHS ≥ 1.
  by_cases hε_pos : ε ≤ 0
  · have hmax_nn : 0 ≤ max (2 * ε_η) (ε ^ 2) := le_max_of_le_left (by linarith)
    linarith
  push Not at hε_pos
  have hε_le_half : ε ≤ 1 / 2 := by linarith
  by_cases hεη2 : 2 ≤ ε_η
  · have hmax_ge : 2 * ε_η ≤ max (2 * ε_η) (ε ^ 2) := le_max_left _ _
    linarith
  push Not at hεη2
  -- From `u ⊆ u'` and `x(δ(u) ∩ δ(u')) ≤ 1 - ε < 2 ≤ x(δ(u))`, we must have `u ⊂ u'`.
  have huu' : u ⊂ u' := by
    refine Finset.ssubset_iff_subset_ne.mpr ⟨hdesc.2.2, fun heq => ?_⟩
    subst heq
    have h2 : 2 ≤ ∑ e ∈ cut H.E u, x₀ e := H.two_le_cut_of_isHeldKarpFeasible hx₀ hdesc.1
    rw [inter_self] at hhi
    linarith
  have hpos_tree : 0 < prob μ (IsTreeOn H.E u') := prob_isTreeOn_pos hx₀ hmax hdesc.2.1 hεη2
  have hprob_ν : IsProbMeasure (condTree H μ u') := cond_isProbMeasure hmax.1.1 hpos_tree
  by_cases hpos_E : 0 < prob (condTree H μ u') E_out
  swap
  · have h0 : prob (condTree H μ u') E_out = 0 :=
      le_antisymm (not_lt.mp hpos_E) (prob_nonneg_of_isProbMeasure hprob_ν _)
    have hcond0 : cond (condTree H μ u') E_out = 0 := by
      ext T; simp [cond, h0]
    have hzero : prob (cond (condTree H μ u') E_out) (fun T => Odd (cut H.E u ∩ T).card) = 0 := by
      simp [hcond0, prob]
    have : 0 ≤ max (2 * ε_η) (ε ^ 2) := le_max_of_le_left (by linarith)
    linarith
  -- Decompose `cond (condTree H μ u') E_out` as `product ν₁ ν₂' E₁ E₂`.
  set E₁ := edgesIn H.E u'
  set E₂ := H.E \ edgesIn H.E u'
  set ν₁ := condTreeInside H μ u'
  set ν₂ := condTreeOutside H μ u'
  set ν₂' := cond ν₂ E_out
  have hfact := fact_2_8_maxEntropy (fun _ he => H.mem_E_not_isDiag he)
    (H.nonempty u' hdesc.2.1) hmax hpos_tree
  have hprod_tree : condTree H μ u' = product ν₁ ν₂ E₁ E₂ := hfact.1
  have hprob_ν₁ : IsProbMeasure ν₁ := projection_isProbMeasure hprob_ν E₁
  have hprob_ν₂ : IsProbMeasure ν₂ := projection_isProbMeasure hprob_ν E₂
  have hsupp_ν₁ : IsSupportedOn ν₁ E₁ := isSupportedOn_projection _ _
  have hsupp_ν₂ : IsSupportedOn ν₂ E₂ := isSupportedOn_projection _ _
  have hpos_E2 : 0 < prob ν₂ E_out := by
    rw [← randProb_ofPred,
      ← randProb_product_right disjoint_sdiff hprob_ν₁ hsupp_ν₁ hsupp_ν₂ hdep,
      ← hprod_tree, randProb_ofPred]
    exact hpos_E
  have hprob_ν₂' : IsProbMeasure ν₂' := cond_isProbMeasure hprob_ν₂ hpos_E2
  have hsupp_ν₂' : IsSupportedOn ν₂' E₂ := isSupportedOn_cond hsupp_ν₂
  have hprod_cond : cond (condTree H μ u') E_out = product ν₁ ν₂' E₁ E₂ := by
    rw [hprod_tree, ← condRand_ofPred,
      condRand_product_right disjoint_sdiff hprob_ν₁ hsupp_ν₁ hsupp_ν₂ hdep,
      condRand_ofPred]
  -- Split `cut H.E u = D ⊔ U` where `D = cut H.E u \ cut H.E u' ⊆ E₁` and `U = cut H.E u ∩ cut H.E u' ⊆ E₂`.
  set D := cut H.E u \ cut H.E u'
  set U := cut H.E u ∩ cut H.E u'
  have hD_sub : D ⊆ E₁ := cut_sdiff_cut_subset_edgesIn huu'.subset
  have hU_sub : U ⊆ E₂ := cut_inter_cut_subset_sdiff_edgesIn
  have hDU_disj : Disjoint D U := disjoint_sdiff_self_left.mono_right inter_subset_right
  have hDU_union : D ∪ U = cut H.E u := by
    ext e; simp only [D, U, mem_union, mem_sdiff, mem_inter]; tauto
  have hodd_iff : ∀ T, Odd (cut H.E u ∩ T).card ↔
      (Odd (D ∩ T).card ∧ Even (U ∩ T).card) ∨ (Even (D ∩ T).card ∧ Odd (U ∩ T).card) := by
    intro T
    have hcard : (cut H.E u ∩ T).card = (D ∩ T).card + (U ∩ T).card := by
      rw [← hDU_union, union_inter_distrib_right,
        card_union_of_disjoint (hDU_disj.mono inter_subset_left inter_subset_left)]
    rw [hcard, Nat.odd_add]
    constructor
    · intro h
      by_cases hD : Odd (D ∩ T).card
      · exact Or.inl ⟨hD, h.mp hD⟩
      · exact Or.inr ⟨Nat.not_odd_iff_even.mp hD, Nat.not_even_iff_odd.mp (mt h.mpr hD)⟩
    · rintro (⟨hDo, hUe⟩ | ⟨hDe, hUo⟩)
      · exact ⟨fun _ => hUe, fun _ => hDo⟩
      · exact ⟨fun hDo => absurd hDe (Nat.not_even_iff_odd.mpr hDo),
          fun hUe => absurd hUe (Nat.not_even_iff_odd.mpr hUo)⟩
  have hprob_split : prob (product ν₁ ν₂' E₁ E₂) (fun T => Odd (cut H.E u ∩ T).card) =
      prob ν₁ (fun T => Odd (D ∩ T).card) * prob ν₂' (fun T => Even (U ∩ T).card) +
      prob ν₁ (fun T => Even (D ∩ T).card) * prob ν₂' (fun T => Odd (U ∩ T).card) := by
    have hdisj_ev : prob (product ν₁ ν₂' E₁ E₂) (fun T => Odd (cut H.E u ∩ T).card) =
        prob (product ν₁ ν₂' E₁ E₂) (fun T => Odd (D ∩ T).card ∧ Even (U ∩ T).card) +
        prob (product ν₁ ν₂' E₁ E₂) (fun T => Even (D ∩ T).card ∧ Odd (U ∩ T).card) := by
      simp only [prob, ← sum_add_distrib]
      refine sum_congr rfl fun T _ => ?_
      by_cases h1 : Odd (D ∩ T).card <;> by_cases h2 : Even (U ∩ T).card
      · have hn1 : ¬ Even (D ∩ T).card := Nat.not_even_iff_odd.mpr h1
        have hn2 : ¬ Odd (U ∩ T).card := Nat.not_odd_iff_even.mpr h2
        have hc : Odd (cut H.E u ∩ T).card := (hodd_iff T).mpr (Or.inl ⟨h1, h2⟩)
        simp [hc, h1, h2, hn1, hn2]
      · have hn1 : ¬ Even (D ∩ T).card := Nat.not_even_iff_odd.mpr h1
        have h2' : Odd (U ∩ T).card := Nat.not_even_iff_odd.mp h2
        have hnc : ¬ Odd (cut H.E u ∩ T).card := by
          rw [hodd_iff T]; tauto
        simp [hnc, h1, h2, hn1, h2']
      · have h1' : Even (D ∩ T).card := Nat.not_odd_iff_even.mp h1
        have hn2 : ¬ Odd (U ∩ T).card := Nat.not_odd_iff_even.mpr h2
        have hnc : ¬ Odd (cut H.E u ∩ T).card := by
          rw [hodd_iff T]; tauto
        simp [hnc, h1, h2, h1', hn2]
      · have h1' : Even (D ∩ T).card := Nat.not_odd_iff_even.mp h1
        have h2' : Odd (U ∩ T).card := Nat.not_even_iff_odd.mp h2
        have hc : Odd (cut H.E u ∩ T).card := (hodd_iff T).mpr (Or.inr ⟨h1', h2'⟩)
        simp [hc, h1, h2, h1', h2']
    rw [hdisj_ev,
      prob_product_and_of_dependsOn disjoint_sdiff hsupp_ν₁ hsupp_ν₂'
        (dependsOn_mono (dependsOn_randEventOfPred_card D Odd) hD_sub)
        (dependsOn_mono (dependsOn_randEventOfPred_card U Even) hU_sub),
      prob_product_and_of_dependsOn disjoint_sdiff hsupp_ν₁ hsupp_ν₂'
        (dependsOn_mono (dependsOn_randEventOfPred_card D Even) hD_sub)
        (dependsOn_mono (dependsOn_randEventOfPred_card U Odd) hU_sub)]
  have hU_sum : prob ν₂' (fun T => Even (U ∩ T).card) + prob ν₂' (fun T => Odd (U ∩ T).card) = 1 := by
    rw [← hprob_ν₂'.2]; simp only [prob, ← sum_add_distrib]
    refine sum_congr rfl fun T _ => ?_
    by_cases h : Even (U ∩ T).card
    · simp [h, Nat.not_odd_iff_even.mpr h]
    · simp [h, Nat.not_even_iff_odd.mp h]
  have hU_even_nn : 0 ≤ prob ν₂' (fun T => Even (U ∩ T).card) := prob_nonneg_of_isProbMeasure hprob_ν₂' _
  have hU_odd_nn : 0 ≤ prob ν₂' (fun T => Odd (U ∩ T).card) := prob_nonneg_of_isProbMeasure hprob_ν₂' _
  have hD_sum : prob ν₁ (fun T => Odd (D ∩ T).card) + prob ν₁ (fun T => Even (D ∩ T).card) = 1 := by
    rw [← hprob_ν₁.2]; simp only [prob, ← sum_add_distrib]
    refine sum_congr rfl fun T _ => ?_
    by_cases h : Odd (D ∩ T).card
    · simp [h, Nat.not_even_iff_odd.mpr h]
    · simp [h, Nat.not_odd_iff_even.mp h]
  have hconv : prob (cond (condTree H μ u') E_out) (fun T => Odd (cut H.E u ∩ T).card) ≤
      max (prob ν₁ (fun T => Odd (D ∩ T).card)) (prob ν₁ (fun T => Even (D ∩ T).card)) := by
    rw [hprod_cond, hprob_split]
    have h1 := mul_le_mul_of_nonneg_right
      (le_max_left (prob ν₁ (fun T => Odd (D ∩ T).card)) (prob ν₁ (fun T => Even (D ∩ T).card)))
      hU_even_nn
    have h2 := mul_le_mul_of_nonneg_right
      (le_max_right (prob ν₁ (fun T => Odd (D ∩ T).card)) (prob ν₁ (fun T => Even (D ∩ T).card)))
      hU_odd_nn
    have hsum_mul : max (prob ν₁ (fun T => Odd (D ∩ T).card)) (prob ν₁ (fun T => Even (D ∩ T).card)) *
        prob ν₂' (fun T => Even (U ∩ T).card) +
        max (prob ν₁ (fun T => Odd (D ∩ T).card)) (prob ν₁ (fun T => Even (D ∩ T).card)) *
        prob ν₂' (fun T => Odd (U ∩ T).card) =
        max (prob ν₁ (fun T => Odd (D ∩ T).card)) (prob ν₁ (fun T => Even (D ∩ T).card)) := by
      rw [← mul_add, hU_sum, mul_one]
    linarith
  -- Show `D_T` under `ν₁` is `BS(qD)` with `qD ∈ [1 + ε, 2 - ε + 3/2 ε_η]` and `D_T ≥ 1` a.s.
  have hSR_ν₁ : IsStronglyRayleigh ν₁ := isStronglyRayleigh_condTreeInside hx₀ hmax hdesc.2.1 hεη2
  set πD := projection ν₁ D
  have hprob_πD : IsProbMeasure πD := projection_isProbMeasure hprob_ν₁ D
  have hSR_πD : IsStronglyRayleigh πD := srClosedProjection (Sym2 V) ν₁ D hprob_ν₁ hSR_ν₁
  set d := max D.card 1
  obtain ⟨p, hp, hsum_p, hrank⟩ :=
    srRankSeqBernoulliSum (Sym2 V) πD d hprob_πD hSR_πD (le_max_right _ _) fun S hS =>
      (card_le_card (isSupportedOn_projection ν₁ D S hS)).trans (le_max_left _ _)
  have hExp_D : expect πD (fun S => (S.card : ℝ)) =
      expect (condTree H μ u') (fun T => ((D ∩ T).card : ℝ)) := by
    dsimp only [πD, ν₁, condTreeInside]
    rw [expect_projection_card, expect_card_inter_projection hD_sub]
  set qD := expect (condTree H μ u') (fun T => ((D ∩ T).card : ℝ))
  have hBS_D : IsBernoulliSum (rankSeq πD) qD :=
    ⟨d, le_max_right _ _, p, hp, hsum_p.trans hExp_D, hrank⟩
  have hExp_D_μ : expect μ (fun T => ((D ∩ T).card : ℝ)) = ∑ e ∈ D, x₀ e :=
    expect_card_inter_maxEntropy hmax (sdiff_subset.trans (cut_subset H.E u))
  have hsum_cut_u : (∑ e ∈ D, x₀ e) + (∑ e ∈ U, x₀ e) = ∑ e ∈ cut H.E u, x₀ e := by
    rw [← sum_union hDU_disj, hDU_union]
  have hu_lo : 2 ≤ ∑ e ∈ cut H.E u, x₀ e := H.two_le_cut_of_isHeldKarpFeasible hx₀ hdesc.1
  have hu_hi : ∑ e ∈ cut H.E u, x₀ e ≤ 2 + ε_η := H.nearMinCut u hdesc.1
  have h223 := (lemma_2_23_hierarchy hx₀ hmax hdesc.2.1 hεη2).2 D ∅ hD_sub (disjoint_empty_left _)
  have hqD_lo : 1 + ε ≤ qD := by linarith [h223.1.1, hExp_D_μ]
  have hqD_hi : qD ≤ 2 - ε + (3 / 2 : ℝ) * ε_η := by linarith [h223.1.2, hExp_D_μ]
  have hD_ge1 : lawProb (rankSeq πD) (1 ≤ ·) = 1 := by
    dsimp only [πD]
    rw [lawProb_rankSeq_projection]
    rw [← hprob_ν₁.2]
    simp only [prob]
    refine sum_congr rfl fun T₁ _ => ?_
    by_cases hT₁ : ν₁ T₁ = 0
    · simp [hT₁]
    · have hOn : IsSpanningTreeOn H.E u' T₁ := hfact.2.1.1.2 T₁ hT₁
      have h1 : 1 ≤ (D ∩ T₁).card :=
        one_le_cut_sdiff_card_of_isSpanningTreeOn (H.nonempty u hdesc.1) huu' hOn
      simp [h1]
  -- Shift `D_T` by 1 to obtain a `BS(q)` law `Y` with `q = qD - 1 ∈ [ε, 1 - ε + 3/2 ε_η]`.
  obtain ⟨_, Y, hBS_Y, hshift, _⟩ := bernoulliSum_shift_of_ge hBS_D hD_ge1
  rw [Nat.cast_one] at hBS_Y
  set q := qD - 1
  by_cases hq_le : q ≤ 6 / 5
  swap
  · push Not at hq_le
    have hmax_ge : 2 * ε_η ≤ max (2 * ε_η) (ε ^ 2) := le_max_left _ _
    linarith
  -- Bound 1: `P[D_T even] ≤ 1 - ε + 2 * ε_η` (since `P[D_T odd] ≥ P[D_T = 1] = Y 0 ≥ 1 - q`).
  have hD_odd_ge : ε - 2 * ε_η ≤ prob ν₁ (fun T => Odd (D ∩ T).card) := by
    have hmarkov := lawProb_ne_zero_le_of_isBernoulliSum hBS_Y
    have hY_sum := isBernoulliSum_lawProb_add_compl hBS_Y (fun k => k ≠ 0)
    have hY0_eq : lawProb Y (fun k => ¬ k ≠ 0) = Y 0 := by
      unfold lawProb
      rw [tsum_eq_single 0]
      · simp
      · intro k hk; simp [hk]
    have hY0_ge : 1 - q ≤ Y 0 := by linarith
    have hD1_eq : prob ν₁ (fun T => (D ∩ T).card = 1) = Y 0 := by
      rw [← lawProb_rankSeq_projection ν₁ D (· = 1)]
      unfold lawProb
      rw [tsum_eq_single 1]
      · simp [← hshift 0]; rfl
      · intro k hk; simp [hk]
    have hD1_le_odd : prob ν₁ (fun T => (D ∩ T).card = 1) ≤
        prob ν₁ (fun T => Odd (D ∩ T).card) := by
      simp only [prob]
      refine sum_le_sum fun T _ => ?_
      by_cases h1 : (D ∩ T).card = 1
      · simp [h1, odd_one]
      · split_ifs; exact hprob_ν₁.1 T; exact le_rfl
    linarith
  have hD_even_le : prob ν₁ (fun T => Even (D ∩ T).card) ≤ 1 - ε + 2 * ε_η := by linarith
  -- Bound 2: `P[D_T odd] = lawProb Y Even ≤ (1 + exp (-2 q)) / 2 ≤ 1 - ε + ε²`.
  have hD_odd_eq : prob ν₁ (fun T => Odd (D ∩ T).card) = lawProb Y Even := by
    rw [← lawProb_rankSeq_projection ν₁ D Odd]
    exact lawProb_odd_eq_shift_even hBS_Y hshift
  have hD_odd_le : prob ν₁ (fun T => Odd (D ∩ T).card) ≤ 1 - ε + ε ^ 2 := by
    rw [hD_odd_eq]
    have hcor := corollary_2_17 theorem_2_15 hBS_Y (by linarith : 0 < q) hq_le
    have hexp_mon : Real.exp (-2 * q) ≤ Real.exp (-(2 * ε)) :=
      Real.exp_le_exp.mpr (by linarith)
    have hexp_quad : Real.exp (-(2 * ε)) ≤ 1 - 2 * ε + (2 * ε) ^ 2 / 2 :=
      exp_neg_le_one_sub_add_half_sq (by linarith)
    linarith
  have hmax_le : max (prob ν₁ (fun T => Odd (D ∩ T).card))
      (prob ν₁ (fun T => Even (D ∩ T).card)) ≤ 1 - ε + max (2 * ε_η) (ε ^ 2) :=
    max_le (by linarith [le_max_right (2 * ε_η) (ε ^ 2)])
      (by linarith [le_max_left (2 * ε_η) (ε ^ 2)])
  exact hconv.trans hmax_le

/-- **Claim 7.5** (`claim:top`, Section 7.1, `payment.tex:466–501`):
For `u, u' ∈ ℋ` with `u'` an ancestor of `u`, let `ν = {μ | u' is a tree}` (`condTree H μ u'`).
If `x(δ(u) ∩ δ(u')) ∈ [ε, 1 - ε]`, then for every integer `k ≥ 0`,
`P_ν[δ(u)_T odd | (δ(u) ∩ δ(u'))_T = k] ≤ 1 - ε + max{2 ε_η, ε²}`. -/
theorem claim_7_5 (H : Hierarchy x₀ u₀ v₀ ε_η) {μ : Finset (Sym2 V) → ℝ}
    (hx₀ : IsHeldKarpFeasible x₀) (hmax : IsMaxEntropyDist H.E x₀ μ)
    {u u' : Finset V} (hdesc : H.IsDescendant u u') {ε : ℝ}
    (hlo : ε ≤ ∑ e ∈ cut H.E u ∩ cut H.E u', x₀ e)
    (hhi : ∑ e ∈ cut H.E u ∩ cut H.E u', x₀ e ≤ 1 - ε) (k : ℕ) :
    prob (cond (condTree H μ u') (fun T => ((cut H.E u ∩ cut H.E u') ∩ T).card = k))
        (fun T => Odd (cut H.E u ∩ T).card) ≤
      1 - ε + max (2 * ε_η) (ε ^ 2) :=
  claim_7_5_of_dependsOn H hx₀ hmax hdesc hlo hhi
    (dependsOn_mono (dependsOn_randEventOfPred_card (cut H.E u ∩ cut H.E u') (· = k))
      cut_inter_cut_subset_sdiff_edgesIn)

/-- Specialization of Claim 7.5 to conditioning `μ` on an event `P` that implies `IsTreeOn H.E u'`
and otherwise depends only on `H.E \ edgesIn H.E u'` (such as `topRedEvent` for `(u', v')` or
`(v', u')`, used in Lemma 7.3 Cases 1b and 2). -/
theorem claim_7_5_of_treeEvent (H : Hierarchy x₀ u₀ v₀ ε_η) {μ : Finset (Sym2 V) → ℝ}
    (hx₀ : IsHeldKarpFeasible x₀) (hmax : IsMaxEntropyDist H.E x₀ μ)
    {u u' : Finset V} (hdesc : H.IsDescendant u u') {ε : ℝ}
    (hlo : ε ≤ ∑ e ∈ cut H.E u ∩ cut H.E u', x₀ e)
    (hhi : ∑ e ∈ cut H.E u ∩ cut H.E u', x₀ e ≤ 1 - ε)
    (hεη2 : ε_η < 2)
    {P Q : Finset (Sym2 V) → Prop}
    (hPQ : ∀ T, P T ↔ IsTreeOn H.E u' T ∧ Q T)
    (hdep : DependsOn (randEventOfPred Q) (H.E \ edgesIn H.E u')) :
    prob (cond μ P) (fun T => Odd (cut H.E u ∩ T).card) ≤
      1 - ε + max (2 * ε_η) (ε ^ 2) := by
  have hpos : 0 < prob μ (IsTreeOn H.E u') := prob_isTreeOn_pos hx₀ hmax hdesc.2.1 hεη2
  have heq : cond μ P = cond (condTree H μ u') Q := by
    change cond μ P = cond (cond μ (IsTreeOn H.E u')) Q
    rw [cond_cond_eq_and hpos]
    exact cond_congr_support fun T _ => hPQ T
  rw [heq]
  exact claim_7_5_of_dependsOn H hx₀ hmax hdesc hlo hhi hdep

/-- Case-3 helper of Lemma 7.3 (`payment.tex:434–440`): for `u ⊆ u' ⊆ u''` in `ℋ` with
`x(δ(u) ∩ δ(u')) ∈ [ε, 1 - ε]`, conditioning `μ` on an event `P` of the form
`IsTreeOn H.E u'' ∧ Q` (where `Q` depends only on `H.E \ edgesIn H.E u''`) yields
`P[δ(u)_T odd | P] ≤ 1 - ε + max{2 ε_η, ε²} + ε_η / 2`. -/
theorem claim_7_5_of_ancestorTreeEvent (H : Hierarchy x₀ u₀ v₀ ε_η) {μ : Finset (Sym2 V) → ℝ}
    (hx₀ : IsHeldKarpFeasible x₀) (hmax : IsMaxEntropyDist H.E x₀ μ)
    {u u' u'' : Finset V} (hdesc : H.IsDescendant u u')
    (hu'' : u'' ∈ H.cuts) (hu'u'' : u' ⊆ u'') {ε : ℝ}
    (hlo : ε ≤ ∑ e ∈ cut H.E u ∩ cut H.E u', x₀ e)
    (hhi : ∑ e ∈ cut H.E u ∩ cut H.E u', x₀ e ≤ 1 - ε)
    (hεη2 : ε_η < 2)
    {P Q : Finset (Sym2 V) → Prop}
    (hposP : 0 < prob μ P)
    (hPQ : ∀ T, P T ↔ IsTreeOn H.E u'' T ∧ Q T)
    (hdep : DependsOn (randEventOfPred Q) (H.E \ edgesIn H.E u'')) :
    prob (cond μ P) (fun T => Odd (cut H.E u ∩ T).card) ≤
      1 - ε + max (2 * ε_η) (ε ^ 2) + ε_η / 2 := by
  classical
  have hprobP : IsProbMeasure (cond μ P) := cond_isProbMeasure hmax.1.1 hposP
  -- Step 1: `P[u' is a tree | P] = P[u' is a tree | u'' is a tree] ≥ 1 - ε_η / 2`.
  have htree_prob : 1 - ε_η / 2 ≤ prob (cond μ P) (IsTreeOn H.E u') := by
    have hpos_u'' : 0 < prob μ (IsTreeOn H.E u'') := prob_isTreeOn_pos hx₀ hmax hu'' hεη2
    have hprob_ν'' : IsProbMeasure (condTree H μ u'') := cond_isProbMeasure hmax.1.1 hpos_u''
    have hcond_eq : cond μ P = cond (condTree H μ u'') Q := by
      change cond μ P = cond (cond μ (IsTreeOn H.E u'')) Q
      rw [cond_cond_eq_and hpos_u'']
      exact cond_congr_support fun T _ => hPQ T
    have hprod_u'' := condTree_eq_product H hmax hu'' hpos_u''
    have hprob_in : IsProbMeasure (condTreeInside H μ u'') := projection_isProbMeasure hprob_ν'' _
    have hprob_out : IsProbMeasure (condTreeOutside H μ u'') := projection_isProbMeasure hprob_ν'' _
    have hsupp_in : IsSupportedOn (condTreeInside H μ u'') (edgesIn H.E u'') :=
      isSupportedOn_projection _ _
    have hsupp_out : IsSupportedOn (condTreeOutside H μ u'') (H.E \ edgesIn H.E u'') :=
      isSupportedOn_projection _ _
    have hpos_Q2 : 0 < prob (condTreeOutside H μ u'') Q := by
      rw [← randProb_ofPred,
        ← randProb_product_right disjoint_sdiff hprob_in hsupp_in hsupp_out hdep,
        ← hprod_u'', randProb_ofPred]
      have hprod := prob_and_eq_mul_cond (μ := μ) (Q := Q) hpos_u''
      have hPeq : prob μ P = prob μ (fun T => IsTreeOn H.E u'' T ∧ Q T) := by
        simp only [prob]; exact sum_congr rfl fun T _ => by simp [hPQ T]
      have hmul_pos : 0 < prob μ (IsTreeOn H.E u'') * prob (condTree H μ u'') Q := by
        change 0 < prob μ (IsTreeOn H.E u'') * prob (cond μ (IsTreeOn H.E u'')) Q
        linarith
      exact pos_of_mul_pos_right hmul_pos hpos_u''.le
    have hprod_P : cond μ P =
        product (condTreeInside H μ u'') (cond (condTreeOutside H μ u'') Q)
          (edgesIn H.E u'') (H.E \ edgesIn H.E u'') := by
      rw [hcond_eq, hprod_u'', ← condRand_ofPred,
        condRand_product_right disjoint_sdiff hprob_in hsupp_in hsupp_out hdep,
        condRand_ofPred]
    have hdep_u' : DependsOn (randEventOfPred (IsTreeOn H.E u')) (edgesIn H.E u'') :=
      dependsOn_mono (dependsOn_randEventOfPred_card (edgesIn H.E u') (· = u'.card - 1))
        (edgesIn_subset_edgesIn hu'u'')
    have heq_prob : prob (cond μ P) (IsTreeOn H.E u') =
        prob (condTree H μ u'') (IsTreeOn H.E u') := by
      rw [hprod_P, prob_product_left disjoint_sdiff (cond_isProbMeasure hprob_out hpos_Q2)
        hsupp_in (isSupportedOn_cond hsupp_out) hdep_u',
        hprod_u'', prob_product_left disjoint_sdiff hprob_out hsupp_in hsupp_out hdep_u']
    rw [heq_prob]
    exact prob_isTreeOn_condTree_ge H hx₀ hmax hdesc.2.1 hu'' hu'u'' hεη2
  -- Step 2: law of total probability on `IsTreeOn H.E u'`.
  have hsum_u' : prob (cond μ P) (IsTreeOn H.E u') +
      prob (cond μ P) (fun T => ¬ IsTreeOn H.E u' T) = 1 := by
    rw [← hprobP.2]; simp only [prob, ← sum_add_distrib]
    refine sum_congr rfl fun T _ => by by_cases h : IsTreeOn H.E u' T <;> simp [h]
  have hnot_tree : prob (cond μ P) (fun T => ¬ IsTreeOn H.E u' T) ≤ ε_η / 2 := by linarith
  have hpos_tu' : 0 < prob (cond μ P) (IsTreeOn H.E u') := by linarith
  have hltp : prob (cond μ P) (fun T => Odd (cut H.E u ∩ T).card) ≤
      prob (cond μ P) (IsTreeOn H.E u') *
        prob (cond (cond μ P) (IsTreeOn H.E u')) (fun T => Odd (cut H.E u ∩ T).card) +
      prob (cond μ P) (fun T => ¬ IsTreeOn H.E u' T) := by
    rw [← prob_and_eq_mul_cond hpos_tu']
    simp only [prob, ← sum_add_distrib]
    refine sum_le_sum fun T _ => ?_
    have hnn : 0 ≤ cond μ P T := hprobP.1 T
    by_cases h1 : Odd (cut H.E u ∩ T).card <;> by_cases h2 : IsTreeOn H.E u' T
    · simp [h1, h2]
    · simp [h1, h2]
    · simp [h1, h2]
    · simp [h1, h2]; linarith
  -- Step 3: `cond (cond μ P) (IsTreeOn H.E u') = cond (condTree H μ u') Q'` where `Q'` depends on `E \ E(u')`.
  let Q' : Finset (Sym2 V) → Prop := fun T =>
    ((edgesIn H.E u'' \ edgesIn H.E u') ∩ T).card = u''.card - u'.card ∧ Q T
  have hdep_Q' : DependsOn (randEventOfPred Q') (H.E \ edgesIn H.E u') := by
    refine dependsOn_randEventOfPred_and ?_ ?_
    · exact dependsOn_mono
        (dependsOn_randEventOfPred_card (edgesIn H.E u'' \ edgesIn H.E u') (· = u''.card - u'.card))
        (sdiff_subset_sdiff (edgesIn_subset H.E u'') subset_rfl)
    · exact dependsOn_mono hdep (sdiff_subset_sdiff subset_rfl (edgesIn_subset_edgesIn hu'u''))
  have hpos_u' : 0 < prob μ (IsTreeOn H.E u') := prob_isTreeOn_pos hx₀ hmax hdesc.2.1 hεη2
  have hcond_eq' : cond (cond μ P) (IsTreeOn H.E u') = cond (condTree H μ u') Q' := by
    change cond (cond μ P) (IsTreeOn H.E u') = cond (cond μ (IsTreeOn H.E u')) Q'
    rw [cond_cond_eq_and hposP, cond_cond_eq_and hpos_u']
    refine cond_congr_support fun T _ => ?_
    rw [hPQ T]
    constructor
    · rintro ⟨⟨hu''T, hQT⟩, hu'T⟩
      exact ⟨hu'T, (isTreeOn_iff_sdiff_of_isTreeOn (H.nonempty u' hdesc.2.1) hu'u'' hu'T).mp hu''T, hQT⟩
    · rintro ⟨hu'T, hsdiff, hQT⟩
      exact ⟨⟨(isTreeOn_iff_sdiff_of_isTreeOn (H.nonempty u' hdesc.2.1) hu'u'' hu'T).mpr hsdiff, hQT⟩, hu'T⟩
  have hclaim := claim_7_5_of_dependsOn H hx₀ hmax hdesc hlo hhi hdep_Q'
  rw [← hcond_eq'] at hclaim
  have hprob_u'_le1 : prob (cond μ P) (IsTreeOn H.E u') ≤ 1 :=
    prob_le_one_of_isProbMeasure hprobP _
  have hrhs_nn : 0 ≤ 1 - ε + max (2 * ε_η) (ε ^ 2) := by
    have hε_le : ε ≤ 1 / 2 := by linarith
    have hnn : 0 ≤ max (2 * ε_η) (ε ^ 2) := le_max_of_le_right (sq_nonneg ε)
    linarith
  have hmul : prob (cond μ P) (IsTreeOn H.E u') *
      prob (cond (cond μ P) (IsTreeOn H.E u')) (fun T => Odd (cut H.E u ∩ T).card) ≤
      1 - ε + max (2 * ε_η) (ε ^ 2) := by
    calc prob (cond μ P) (IsTreeOn H.E u') *
          prob (cond (cond μ P) (IsTreeOn H.E u')) (fun T => Odd (cut H.E u ∩ T).card)
        ≤ prob (cond μ P) (IsTreeOn H.E u') * (1 - ε + max (2 * ε_η) (ε ^ 2)) :=
          mul_le_mul_of_nonneg_left hclaim hpos_tu'.le
      _ ≤ 1 * (1 - ε + max (2 * ε_η) (ε ^ 2)) :=
          mul_le_mul_of_nonneg_right hprob_u'_le1 hrhs_nn
      _ = 1 - ε + max (2 * ε_η) (ε ^ 2) := one_mul _
  linarith

end Claim75

/-! ### Claim 7.4 (`claim:211`, `payment.tex:446–463`) -/

section Claim74

variable {V : Type} [Fintype V] [DecidableEq V]
variable {x₀ : Sym2 V → ℝ} {u₀ v₀ : V} {ε_η : ℝ}

/-- **Claim 7.4** (`claim:211`, Section 7.1, `payment.tex:446–463`):
For `u ∈ ℋ` and a good top edge bundle `f = (u', v')` (children of a degree cut `S' = p(u')`)
with `u'` an ancestor of `u`, `x(δ(u) ∩ δ(u')) ≥ 1 - ε_{1/1}`, and `f` 2-1-1 good with respect to
`u'` (for a degree partitioning `(A, B, C)` of `δ(u')`),
`P[δ(u)_T odd | ℛ_{f, u'}] ≤ 2 ε_η + ε_{1/1}`.

Note: `payment.tex:449` writes "2-1-1 good" meaning 2-1-1 good with respect to `u'`. The lemma holds
for both `u ⊂ u'` and `u = u'` (in the latter case `δ(u)_T = 2` a.s. under `ℛ_{f, u'}`). -/
theorem claim_7_4 (H : Hierarchy x₀ u₀ v₀ ε_η) {μ : Finset (Sym2 V) → ℝ}
    (hx₀ : IsHeldKarpFeasible x₀) (hmax : IsMaxEntropyDist H.E x₀ μ)
    (happyTop : Finset V → Finset V → Finset (Sym2 V) → Prop)
    (case3Pair : Finset V → Option (Finset V × Finset V))
    {u u' v' : Finset V} (hdesc : H.IsDescendant u u')
    (hheavy : 1 - epsOneOne ≤ ∑ e ∈ cut H.E u ∩ cut H.E u', x₀ e)
    (hε : ε_η ≤ epsOneOne)
    {A B C : Finset (Sym2 V)} (hdeg : IsDegreePartition H epsOneOne u' A B C)
    (hpos : 0 < prob μ (topRedEvent happyTop case3Pair u' v'))
    (h211 : ∀ T, happyTop u' v' T → Is211Happy H A B C u' v' T)
    {Q : Finset (Sym2 V) → Prop}
    (hPQ : ∀ T, topRedEvent happyTop case3Pair u' v' T ↔ IsTreeOn H.E u' T ∧ Q T)
    (hdep : DependsOn (randEventOfPred Q) (H.E \ edgesIn H.E u')) :
    prob (condRand μ ((paymentSetupOfTop H μ happyTop case3Pair).redTop u' v'))
        (fun T => Odd (cut H.E u ∩ T).card) ≤
      2 * ε_η + epsOneOne := by
  classical
  have hεη_nn : 0 ≤ ε_η := hierarchy_epsEta_nonneg H hx₀
  have hsmall3 : 3 * epsOneOne + ε_η < 1 := by
    have hε' : ε_η ≤ 1 / 60000 := by rwa [epsOneOne_eq] at hε
    rw [epsOneOne_eq]; linarith
  have hsmall2 : 2 * epsOneOne + ε_η < 1 := by
    have hε' : ε_η ≤ 1 / 60000 := by rwa [epsOneOne_eq] at hε
    rw [epsOneOne_eq]; linarith
  have hεη2 : ε_η < 2 := by
    have hε' : ε_η ≤ 1 / 60000 := by rwa [epsOneOne_eq] at hε
    linarith
  have hcond_eq : condRand μ ((paymentSetupOfTop H μ happyTop case3Pair).redTop u' v') =
      cond μ (topRedEvent happyTop case3Pair u' v') :=
    condRand_redTop_ofComponents μ (maxFlowEvent H μ) happyTop case3Pair
      (canonicalMatchAmt H μ) hpos
  rw [hcond_eq]
  set E_top := topRedEvent happyTop case3Pair u' v'
  have hprobE : IsProbMeasure (cond μ E_top) := cond_isProbMeasure hmax.1.1 hpos
  have hBal := hdeg.toBalanced hx₀ hdesc.2.1 hε
  -- Case 1: `u = u'` (trivial: `δ(u')_T = A_T + B_T + C_T = 2` is even a.s.).
  by_cases heq : u = u'
  · subst heq
    have hzero : prob (cond μ E_top) (fun T => Odd (cut H.E u ∩ T).card) = 0 := by
      simp only [prob]
      refine sum_eq_zero fun T _ => ?_
      by_cases hET : E_top T
      · have ⟨hA1, hB1, hC0, _, _, _⟩ := h211 T (topRedEvent_imp_happyTop hET)
        have hcard2 : (cut H.E u ∩ T).card = 2 := by
          rw [← hBal.union_eq, union_inter_distrib_right, union_inter_distrib_right,
            card_union_of_disjoint
              ((disjoint_union_left.mpr ⟨hBal.disjoint_AC, hBal.disjoint_BC⟩).mono
                (by rw [← union_inter_distrib_right]; exact inter_subset_left) inter_subset_left),
            card_union_of_disjoint (hBal.disjoint_AB.mono inter_subset_left inter_subset_left),
            hA1, hB1, hC0]
        have hnot : ¬ Odd (cut H.E u ∩ T).card := by rw [hcard2]; decide
        simp [hnot]
      · simp [cond, hET]
    rw [hzero]
    linarith [epsOneOne_pos]
  -- Case 2: `u ⊂ u'`, so `u` is a heavy proper descendant of `u'`.
  have huu' : u ⊂ u' := Finset.ssubset_iff_subset_ne.mpr ⟨hdesc.2.2, heq⟩
  have hHeavy : IsHeavyDescendant H epsOneOne u' u :=
    ⟨⟨hdesc.1, hdesc.2.1, huu'⟩, hheavy⟩
  obtain ⟨A₀, B₀, C₀, hdeg₀, hA₀_sub, hB₀_disj⟩ :=
    exists_degreePartition_of_isHeavyDescendant H hx₀ hdesc.2.1 hHeavy hsmall2
  have huniq := isDegreePartition_unique_of_isHeavyDescendant H hx₀ hdesc.2.1 hHeavy hsmall3
    hdeg hdeg₀
  have h211₀ : ∀ T, E_top T → Is211Happy H A₀ B₀ C₀ u' v' T := by
    intro T hET
    have h := h211 T (topRedEvent_imp_happyTop hET)
    rcases huniq with ⟨hA, hB, hC⟩ | ⟨hA, hB, hC⟩
    · rw [← hA, ← hB, ← hC]; exact h
    · rw [← hB, ← hA, ← hC]; exact (is211Happy_comm_AB H A B C u' v' T).mp h
  have hBal₀ := hdeg₀.toBalanced hx₀ hdesc.2.1 hε
  set D := cut H.E u \ cut H.E u'
  have hD_sub : D ⊆ edgesIn H.E u' := cut_sdiff_cut_subset_edgesIn huu'.subset
  have hDU_disj : Disjoint D (cut H.E u ∩ cut H.E u') :=
    disjoint_sdiff_self_left.mono_right inter_subset_right
  have hDU_union : D ∪ (cut H.E u ∩ cut H.E u') = cut H.E u := by
    ext e; simp only [D, mem_union, mem_sdiff, mem_inter]; tauto
  have hmarkov : prob (cond μ E_top) (fun T => Odd (cut H.E u ∩ T).card) ≤
      expect (cond μ E_top) (fun T => ((D ∩ T).card : ℝ)) - 1 := by
    have h1 : (1 : ℝ) = ∑ T, cond μ E_top T := hprobE.2.symm
    rw [prob, expect, h1, ← sum_sub_distrib]
    refine sum_le_sum fun T _ => ?_
    by_cases hT : cond μ E_top T = 0
    · simp [hT]
    · have hμT : μ T ≠ 0 := fun h0 => hT (by simp [cond, h0])
      have hET : E_top T := by by_contra hnot; exact hT (by simp [cond, hnot])
      have ⟨hA1, _, hC0, _, hu'tree, _⟩ := h211₀ T hET
      have hCempty : C₀ ∩ T = ∅ := Finset.card_eq_zero.mp hC0
      have hU_eq : (cut H.E u ∩ cut H.E u') ∩ T = A₀ ∩ T := by
        apply Finset.Subset.antisymm
        · intro e he
          rcases mem_inter.mp he with ⟨heU, heT⟩
          rcases mem_inter.mp heU with ⟨heu, heu'⟩
          rw [← hBal₀.union_eq, mem_union, mem_union] at heu'
          rcases heu' with (heA | heB) | heC
          · exact mem_inter.mpr ⟨heA, heT⟩
          · exact absurd heu (Finset.disjoint_left.mp hB₀_disj heB)
          · exact absurd (mem_inter.mpr ⟨heC, heT⟩) (by rw [hCempty]; exact notMem_empty e)
        · exact inter_subset_inter_right hA₀_sub
      have hcut_card : (cut H.E u ∩ T).card = (D ∩ T).card + 1 := by
        rw [← hDU_union, union_inter_distrib_right,
          card_union_of_disjoint (hDU_disj.mono inter_subset_left inter_subset_left),
          hU_eq, hA1]
      have hD_ge1 : 1 ≤ (D ∩ T).card :=
        one_le_cut_sdiff_card_of_isTreeOn (fun _ he => H.mem_E_not_isDiag he)
          (H.nonempty u hdesc.1) huu' (hmax.1.2 T hμT) hu'tree
      have hnn : 0 ≤ cond μ E_top T := hprobE.1 T
      by_cases hodd : Odd (cut H.E u ∩ T).card
      · have hDeven : Even (D ∩ T).card := by
          rw [hcut_card] at hodd
          exact Nat.odd_add_one.mp hodd |> Nat.not_odd_iff_even.mp
        have hD_ge2 : 2 ≤ (D ∩ T).card := by
          rcases hDeven with ⟨m, hm⟩; omega
        have hD_ge2R : (2 : ℝ) ≤ ((D ∩ T).card : ℝ) := by exact_mod_cast hD_ge2
        simp only [hodd, ↓reduceIte]
        nlinarith
      · have hD_ge1R : (1 : ℝ) ≤ ((D ∩ T).card : ℝ) := by exact_mod_cast hD_ge1
        simp only [hodd, ↓reduceIte]
        nlinarith
  have hpos_u' : 0 < prob μ (IsTreeOn H.E u') := prob_isTreeOn_pos hx₀ hmax hdesc.2.1 hεη2
  have hprob_ν : IsProbMeasure (condTree H μ u') := cond_isProbMeasure hmax.1.1 hpos_u'
  have hprod_u' := condTree_eq_product H hmax hdesc.2.1 hpos_u'
  have hprob_in : IsProbMeasure (condTreeInside H μ u') := projection_isProbMeasure hprob_ν _
  have hprob_out : IsProbMeasure (condTreeOutside H μ u') := projection_isProbMeasure hprob_ν _
  have hsupp_in : IsSupportedOn (condTreeInside H μ u') (edgesIn H.E u') :=
    isSupportedOn_projection _ _
  have hsupp_out : IsSupportedOn (condTreeOutside H μ u') (H.E \ edgesIn H.E u') :=
    isSupportedOn_projection _ _
  have hpos_Q2 : 0 < prob (condTreeOutside H μ u') Q := by
    rw [← randProb_ofPred,
      ← randProb_product_right disjoint_sdiff hprob_in hsupp_in hsupp_out hdep,
      ← hprod_u', randProb_ofPred]
    have hprod := prob_and_eq_mul_cond (μ := μ) (Q := Q) hpos_u'
    have hEeq : prob μ E_top = prob μ (fun T => IsTreeOn H.E u' T ∧ Q T) := by
      simp only [prob]; exact sum_congr rfl fun T _ => by simp [hPQ T]
    have hmul_pos : 0 < prob μ (IsTreeOn H.E u') * prob (condTree H μ u') Q := by
      change 0 < prob μ (IsTreeOn H.E u') * prob (cond μ (IsTreeOn H.E u')) Q
      linarith
    exact pos_of_mul_pos_right hmul_pos hpos_u'.le
  have hprod_E : cond μ E_top =
      product (condTreeInside H μ u') (cond (condTreeOutside H μ u') Q)
        (edgesIn H.E u') (H.E \ edgesIn H.E u') := by
    have hcond1 : cond μ E_top = cond (condTree H μ u') Q := by
      change cond μ E_top = cond (cond μ (IsTreeOn H.E u')) Q
      rw [cond_cond_eq_and hpos_u']
      exact cond_congr_support fun T _ => hPQ T
    rw [hcond1, hprod_u', ← condRand_ofPred,
      condRand_product_right disjoint_sdiff hprob_in hsupp_in hsupp_out hdep,
      condRand_ofPred]
  have hExp_eq : expect (cond μ E_top) (fun T => ((D ∩ T).card : ℝ)) =
      expect (condTree H μ u') (fun T => ((D ∩ T).card : ℝ)) := by
    rw [hprod_E,
      expect_product_left disjoint_sdiff (cond_isProbMeasure hprob_out hpos_Q2)
        hsupp_in (isSupportedOn_cond hsupp_out)
        (dependsOn_mono (dependsOn_card_inter D) hD_sub),
      hprod_u',
      expect_product_left disjoint_sdiff hprob_out hsupp_in hsupp_out
        (dependsOn_mono (dependsOn_card_inter D) hD_sub)]
  have h223 := (lemma_2_23_hierarchy hx₀ hmax hdesc.2.1 hεη2).2 D ∅ hD_sub (disjoint_empty_left _)
  have hExp_μ : expect μ (fun T => ((D ∩ T).card : ℝ)) = ∑ e ∈ D, x₀ e :=
    expect_card_inter_maxEntropy hmax (sdiff_subset.trans (cut_subset H.E u))
  have hsum_cut_u : (∑ e ∈ D, x₀ e) + (∑ e ∈ cut H.E u ∩ cut H.E u', x₀ e) =
      ∑ e ∈ cut H.E u, x₀ e := by
    rw [← sum_union hDU_disj, hDU_union]
  have hu_hi : ∑ e ∈ cut H.E u, x₀ e ≤ 2 + ε_η := H.nearMinCut u hdesc.1
  linarith [hmarkov, hExp_eq, h223.1.2, hExp_μ, hsum_cut_u, hu_hi, hheavy]

end Claim74

end MetricTSP

end -- public section
