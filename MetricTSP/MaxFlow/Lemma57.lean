module

public import MetricTSP.Basic.Measures
public import MetricTSP.Cited.StronglyRayleigh
public import MetricTSP.Cited.Hoeffding

import MetricTSP.MaxFlow.SRBounds
import MetricTSP.Prelim.StronglyRayleigh
import MetricTSP.Gurvits.UpDownTruncation
import MetricTSP.Gurvits.CondCount
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Probability lower bound for cuts in the max-flow network (Lemma 5.7)

This file formalizes **Lemma 5.7** (`lem:A'B'ABalpha`, `maxflow.tex:18–53`) together with its
large-`α` companion bound needed for the cut lower bound in Proposition 5.6 (`lem:maxflow`; see
`corrections/paper.md`, "Proposition 5.6, the lower bound on cuts"):

* `lemma_5_7_ext`: the exact proof of Lemma 5.7 gives
  `P[A'_T = B'_T = A_T = B_T = 1] ≥ (11/100) α³` for all `100 ε < α < 5 / 1000`.
* `lemma_5_7` (`lem:A'B'ABalpha`): the printed statement (`100 ε < α < 1 / 1000`).
* `lemma_5_7_large`: the same two-case proof yields
  `P[A'_T = B'_T = A_T = B_T = 1] ≥ (2/100) α³` for all `100 ε < α ≤ 1` with `ε ≤ 1 / 1000`.
-/

public section

namespace MetricTSP

open Finset

/-! ### Shared setup and modular case bounds for Lemma 5.7 -/

/-- Shared conditioning setup of Lemma 5.7 (`lem:A'B'ABalpha`, `maxflow.tex:23–26`):
conditioning on `(A \ A')_T = (B \ B')_T = 0` happens with probability `≥ 0.98 α`, preserves SR,
and yields equation (20) (`eq:ABpTflow`). -/
private lemma lemma_5_7_setup
    (hCondOut : SRClosedCondOut) (hNA : SRNegativelyAssociated)
    (hProj : SRClosedProjection) (hSD : Theorem_2_10_Statement) (hLC : SRRankSeqLogConcave)
    {ι : Type} [Fintype ι] [DecidableEq ι]
    {μ : Finset ι → ℝ} {d : ℕ} (hprob : IsProbMeasure μ) (hSR : IsStronglyRayleigh μ)
    (hhom : IsHomogeneous μ d)
    {A B A' B' : Finset ι} (hdisj : Disjoint A B) (hA' : A' ⊆ A) (hB' : B' ⊆ B)
    {ε α : ℝ}
    (hA_lo : 1 - ε ≤ expect μ (fun T => ((A ∩ T).card : ℝ)))
    (hA_hi : expect μ (fun T => ((A ∩ T).card : ℝ)) ≤ 1 + ε)
    (hB_hi : expect μ (fun T => ((B ∩ T).card : ℝ)) ≤ 1 + ε)
    (hA'B' : 1 + α ≤ expect μ (fun T => (((A' ∪ B') ∩ T).card : ℝ)))
    (hα_lo : 100 * ε < α) :
    let C := (A \ A') ∪ (B \ B')
    let ν := cond μ (fun T => (C ∩ T).card = 0)
    0 ≤ ε ∧ 0 < α ∧
    (98 / 100 : ℝ) * α ≤ prob μ (fun T => (C ∩ T).card = 0) ∧
    IsProbMeasure ν ∧ IsStronglyRayleigh ν ∧
    (α - ε ≤ expect ν (fun T => ((A' ∩ T).card : ℝ)) ∧
      expect ν (fun T => ((A' ∩ T).card : ℝ)) ≤ 2 + 3 * ε - α) ∧
    (α - ε ≤ expect ν (fun T => ((B' ∩ T).card : ℝ)) ∧
      expect ν (fun T => ((B' ∩ T).card : ℝ)) ≤ 2 + 3 * ε - α) ∧
    (1 + α ≤ expect ν (fun T => (((A' ∪ B') ∩ T).card : ℝ)) ∧
      expect ν (fun T => (((A' ∪ B') ∩ T).card : ℝ)) ≤ 2 + 2 * ε) ∧
    prob μ (fun T => (A' ∩ T).card = 1 ∧ (B' ∩ T).card = 1 ∧
        (A ∩ T).card = 1 ∧ (B ∩ T).card = 1) =
      prob μ (fun T => (C ∩ T).card = 0) *
        prob ν (fun T => (A' ∩ T).card = 1 ∧ (B' ∩ T).card = 1) := by
  intro C ν
  have hε_nn : 0 ≤ ε := by linarith only [hA_lo, hA_hi]
  have hα_pos : 0 < α := by linarith only [hε_nn, hα_lo]
  have hdisjA'B' : Disjoint A' B' := hdisj.mono hA' hB'
  have hdisjC_A' : Disjoint C A' :=
    disjoint_union_left.mpr ⟨sdiff_disjoint, hdisj.symm.mono sdiff_subset hA'⟩
  have hdisjC_B' : Disjoint C B' :=
    disjoint_union_left.mpr ⟨hdisj.mono sdiff_subset hB', sdiff_disjoint⟩
  have hdisjC_A'B' : Disjoint C (A' ∪ B') := disjoint_union_right.mpr ⟨hdisjC_A', hdisjC_B'⟩
  have hdisj_sdiff : Disjoint (A \ A') (B \ B') := hdisj.mono sdiff_subset sdiff_subset
  have hexp_union : ∀ (X Y : Finset ι) (ρ : Finset ι → ℝ), Disjoint X Y →
      expect ρ (fun T => (((X ∪ Y) ∩ T).card : ℝ)) =
        expect ρ (fun T => ((X ∩ T).card : ℝ)) + expect ρ (fun T => ((Y ∩ T).card : ℝ)) := by
    intro X Y ρ hXY
    rw [expect_card_inter, expect_card_inter, expect_card_inter, sum_union hXY]
  have hA_split : expect μ (fun T => ((A ∩ T).card : ℝ)) =
      expect μ (fun T => ((A' ∩ T).card : ℝ)) + expect μ (fun T => (((A \ A') ∩ T).card : ℝ)) := by
    rw [← hexp_union A' (A \ A') μ disjoint_sdiff, union_sdiff_of_subset hA']
  have hB_split : expect μ (fun T => ((B ∩ T).card : ℝ)) =
      expect μ (fun T => ((B' ∩ T).card : ℝ)) + expect μ (fun T => (((B \ B') ∩ T).card : ℝ)) := by
    rw [← hexp_union B' (B \ B') μ disjoint_sdiff, union_sdiff_of_subset hB']
  have hA'B'_split := hexp_union A' B' μ hdisjA'B'
  have hC_split := hexp_union (A \ A') (B \ B') μ hdisj_sdiff
  have hEμ_C_le : expect μ (fun T => ((C ∩ T).card : ℝ)) ≤ 1 + 2 * ε - α := by
    change expect μ (fun T => ((((A \ A') ∪ (B \ B')) ∩ T).card : ℝ)) ≤ _
    linarith only [hA_hi, hB_hi, hA'B', hA_split, hB_split, hA'B'_split, hC_split]
  have hprobC_ge : (98 / 100 : ℝ) * α ≤ prob μ (fun T => (C ∩ T).card = 0) := by
    have hmark := one_sub_expect_le_prob_card_zero hprob C
    linarith only [hmark, hEμ_C_le, hα_lo]
  have hprobC_pos : 0 < prob μ (fun T => (C ∩ T).card = 0) := by linarith only [hprobC_ge, hα_pos]
  have hν_prob : IsProbMeasure ν := isProbMeasure_cond hprob hprobC_pos
  have hν_SR : IsStronglyRayleigh ν := sr_cond_card_zero hCondOut hprob hSR C hprobC_pos
  have hUpDown : Fact_2_11_Statement := fact_2_11_of_interfaces hNA hSD hProj hLC
  have h212_A' := fact_2_12_zero hUpDown hprob hSR hhom hdisjC_A' hprobC_pos
  have h212_B' := fact_2_12_zero hUpDown hprob hSR hhom hdisjC_B' hprobC_pos
  have h212_AB' := fact_2_12_zero hUpDown hprob hSR hhom hdisjC_A'B' hprobC_pos
  have hEμ_B'_le : expect μ (fun T => ((B' ∩ T).card : ℝ)) ≤ 1 + ε := by
    have hnn : 0 ≤ expect μ (fun T => (((B \ B') ∩ T).card : ℝ)) :=
      sum_nonneg fun T _ => mul_nonneg (hprob.1 T) (Nat.cast_nonneg _)
    linarith only [hB_split, hB_hi, hnn]
  have hEμ_A'_le : expect μ (fun T => ((A' ∩ T).card : ℝ)) ≤ 1 + ε := by
    have hnn : 0 ≤ expect μ (fun T => (((A \ A') ∩ T).card : ℝ)) :=
      sum_nonneg fun T _ => mul_nonneg (hprob.1 T) (Nat.cast_nonneg _)
    linarith only [hA_split, hA_hi, hnn]
  have hEμ_A'_ge : α - ε ≤ expect μ (fun T => ((A' ∩ T).card : ℝ)) := by
    linarith only [hA'B', hA'B'_split, hEμ_B'_le]
  have hEμ_B'_ge : α - ε ≤ expect μ (fun T => ((B' ∩ T).card : ℝ)) := by
    linarith only [hA'B', hA'B'_split, hEμ_A'_le]
  have hprob_factor :
      prob μ (fun T => (A' ∩ T).card = 1 ∧ (B' ∩ T).card = 1 ∧
          (A ∩ T).card = 1 ∧ (B ∩ T).card = 1) =
        prob μ (fun T => (C ∩ T).card = 0) *
          prob ν (fun T => (A' ∩ T).card = 1 ∧ (B' ∩ T).card = 1) := by
    have hiff : ∀ T : Finset ι,
        ((A' ∩ T).card = 1 ∧ (B' ∩ T).card = 1 ∧ (A ∩ T).card = 1 ∧ (B ∩ T).card = 1) ↔
        ((A' ∩ T).card = 1 ∧ (B' ∩ T).card = 1) ∧ (C ∩ T).card = 0 := by
      intro T
      have hAc : (A ∩ T).card = (A' ∩ T).card + ((A \ A') ∩ T).card := by
        rw [← card_union_of_disjoint (disjoint_sdiff.mono inter_subset_left inter_subset_left),
          ← union_inter_distrib_right, union_sdiff_of_subset hA']
      have hBc : (B ∩ T).card = (B' ∩ T).card + ((B \ B') ∩ T).card := by
        rw [← card_union_of_disjoint (disjoint_sdiff.mono inter_subset_left inter_subset_left),
          ← union_inter_distrib_right, union_sdiff_of_subset hB']
      have hCc : (C ∩ T).card = ((A \ A') ∩ T).card + ((B \ B') ∩ T).card := by
        simp only [C, union_inter_distrib_right]
        exact card_union_of_disjoint (hdisj_sdiff.mono inter_subset_left inter_subset_left)
      omega
    rw [prob_congr fun T _ => hiff T, show prob ν _ = _ from prob_cond_eq_div _ _]
    field_simp [hprobC_pos.ne']
  refine ⟨hε_nn, hα_pos, hprobC_ge, hν_prob, hν_SR,
    ⟨by linarith only [hEμ_A'_ge, h212_A'.1],
      by linarith only [h212_A'.2, hA_split, hB_split, hC_split, hA_hi, hB_hi, hEμ_B'_ge]⟩,
    ⟨by linarith only [hEμ_B'_ge, h212_B'.1],
      by linarith only [h212_B'.2, hA_split, hB_split, hC_split, hA_hi, hB_hi, hEμ_A'_ge]⟩,
    ⟨by linarith only [hA'B', h212_AB'.1],
      by linarith only [h212_AB'.2, hA_split, hB_split, hA'B'_split, hC_split, hA_hi, hB_hi]⟩,
    hprob_factor⟩

/-- Relating `P_ν[A'_T = B'_T = 1]` to `P_ν[A'_T + B'_T = 2]` and `P_ν[A'_T = 1 | A'_T + B'_T = 2]`. -/
private lemma prob_one_one_eq_mul_cond {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ν : Finset ι → ℝ) (A' B' : Finset ι)
    (hpos : 0 < prob ν (fun T => (T ∩ A').card + (T ∩ B').card = 2)) :
    prob ν (fun T => (A' ∩ T).card = 1 ∧ (B' ∩ T).card = 1) =
      prob ν (fun T => (T ∩ A').card + (T ∩ B').card = 2) *
        prob (cond ν (fun T => (T ∩ A').card + (T ∩ B').card = 2))
          (fun T => (T ∩ A').card = 1) := by
  rw [prob_cond_eq_div]
  have heq : prob ν (fun T => (A' ∩ T).card = 1 ∧ (B' ∩ T).card = 1) =
      prob ν (fun T => (T ∩ A').card = 1 ∧ (T ∩ A').card + (T ∩ B').card = 2) := by
    refine prob_congr fun T _ => ?_
    rw [inter_comm A' T, inter_comm B' T]
    omega
  rw [heq]
  field_simp [hpos.ne']

/-- Helper for `P_ν[A'_T ≥ 1]` with `T ∩ A'` order matching `corollary_5_5_one_one`. -/
private lemma prob_inter_ge_one_of_sr
    (hProj : SRClosedProjection) (hBS : SRRankSeqBernoulliSum)
    (hHoeff4 : Hoeffding_Theorem_4_Statement)
    {ι : Type} [Fintype ι] [DecidableEq ι]
    {ν : Finset ι → ℝ} (hprob : IsProbMeasure ν) (hSR : IsStronglyRayleigh ν)
    (F : Finset ι) {p₀ c : ℝ} (hp₀_pos : 0 < p₀) (hp₀_le1 : p₀ ≤ 1)
    (hp₀_le : p₀ ≤ expect ν (fun T => ((F ∩ T).card : ℝ)))
    (hc : c ≤ 1 - Real.exp (-p₀)) :
    c ≤ prob ν (fun T => 1 ≤ (T ∩ F).card) := by
  have h := prob_card_ge_one_of_sr hProj hBS hHoeff4 hprob hSR F hp₀_pos hp₀_le1 hp₀_le
  have heq : prob ν (fun T => 1 ≤ (F ∩ T).card) = prob ν (fun T => 1 ≤ (T ∩ F).card) :=
    prob_congr fun T _ => by rw [inter_comm]
  linarith only [h, heq, hc]

/-- Shared step combining `P_ν[A'_T + B'_T = 2]` and Corollary 5.5 (`corollary_5_5_one_one`)
to bound `P_ν[A'_T = B'_T = 1]`. -/
private lemma prob_one_one_of_bounds
    (hNA : SRNegativelyAssociated) (hProj : SRClosedProjection)
    (hTrunc : SRClosedTruncation) (hSD : Theorem_2_10_Statement) (hLC : SRRankSeqLogConcave)
    {ι : Type} [Fintype ι] [DecidableEq ι]
    {ν : Finset ι → ℝ} (hν_prob : IsProbMeasure ν) (hν_SR : IsStronglyRayleigh ν)
    {A' B' : Finset ι} (hdisjA'B' : Disjoint A' B')
    {p₂ ε₁ ε₂ q : ℝ} (hp₂_pos : 0 < p₂)
    (hp₂ : p₂ ≤ prob ν (fun T => (T ∩ A').card + (T ∩ B').card = 2))
    (hε₁ : 0 ≤ ε₁) (hε₂ : 0 ≤ ε₂)
    (hA'_ge1 : ε₁ ≤ prob ν (fun T => 1 ≤ (T ∩ A').card))
    (hB'_ge1 : ε₁ ≤ prob ν (fun T => 1 ≤ (T ∩ B').card))
    (hA'_le1 : ε₂ ≤ prob ν (fun T => (T ∩ A').card ≤ 1))
    (hB'_le1 : ε₂ ≤ prob ν (fun T => (T ∩ B').card ≤ 1))
    (he'_le : ε₁ * ε₂ ≤ 1 / 3)
    (hq_nn : 0 ≤ q)
    (hq : q ≤ max (ε₁ * ε₂ / 2) (ε₁ * ε₂ * (1 - ε₁ * ε₂ / (1 - 2 * (ε₁ * ε₂))))) :
    p₂ * q ≤ prob ν (fun T => (A' ∩ T).card = 1 ∧ (B' ∩ T).card = 1) := by
  have hp2_pos : 0 < prob ν (fun T => (T ∩ A').card + (T ∩ B').card = 2) :=
    lt_of_lt_of_le hp₂_pos hp₂
  have h55 := (corollary_5_5_one_one hNA hProj hTrunc hSD hLC hν_prob hν_SR hdisjA'B' hp2_pos
    hε₁ hε₂ hA'_ge1 hB'_ge1 hA'_le1 hB'_le1).2 he'_le
  have hcond : q ≤ prob (cond ν (fun T => (T ∩ A').card + (T ∩ B').card = 2))
      (fun T => (T ∩ A').card = 1) := le_trans hq h55
  rw [prob_one_one_eq_mul_cond ν A' B' hp2_pos]
  exact mul_le_mul hp₂ hcond hq_nn hp2_pos.le

/-- Core two-case bound under `ν` for the small-`α` regime (`100 ε < α < 5 / 1000`). -/
private lemma lemma_5_7_ext_nu
    (hNA : SRNegativelyAssociated) (hProj : SRClosedProjection)
    (hTrunc : SRClosedTruncation) (hSD : Theorem_2_10_Statement) (hLC : SRRankSeqLogConcave)
    (hBS : SRRankSeqBernoulliSum) (hHoeff : Theorem_2_15_Statement)
    (hHoeff4 : Hoeffding_Theorem_4_Statement)
    {ι : Type} [Fintype ι] [DecidableEq ι]
    {ν : Finset ι → ℝ} (hν_prob : IsProbMeasure ν) (hν_SR : IsStronglyRayleigh ν)
    {A' B' : Finset ι} (hdisjA'B' : Disjoint A' B')
    {ε α : ℝ} (hε_nn : 0 ≤ ε) (hα_lo : 100 * ε < α) (hα_hi : α < 5 / 1000)
    (hνA'_lo : α - ε ≤ expect ν (fun T => ((A' ∩ T).card : ℝ)))
    (hνA'_hi : expect ν (fun T => ((A' ∩ T).card : ℝ)) ≤ 2 + 3 * ε - α)
    (hνB'_lo : α - ε ≤ expect ν (fun T => ((B' ∩ T).card : ℝ)))
    (hνB'_hi : expect ν (fun T => ((B' ∩ T).card : ℝ)) ≤ 2 + 3 * ε - α)
    (hνAB'_lo : 1 + α ≤ expect ν (fun T => (((A' ∪ B') ∩ T).card : ℝ)))
    (hνAB'_hi : expect ν (fun T => (((A' ∪ B') ∩ T).card : ℝ)) ≤ 2 + 2 * ε) :
    (1125 / 10000 : ℝ) * α ^ 2 ≤ prob ν (fun T => (A' ∩ T).card = 1 ∧ (B' ∩ T).card = 1) := by
  have hα_pos : 0 < α := by linarith only [hε_nn, hα_lo]
  let p := expect ν (fun T => (((A' ∪ B') ∩ T).card : ℝ))
  have hX_bs : IsBernoulliSum (rankSeq (projection ν (A' ∪ B'))) p := by
    have h1 := srRankSeq_isBernoulliSum hBS (isProbMeasure_projection hν_prob (A' ∪ B'))
      (hProj ι ν (A' ∪ B') hν_prob hν_SR)
    rwa [expect_projection_card] at h1
  have hrank2_eq : rankSeq (projection ν (A' ∪ B')) 2 =
      prob ν (fun T => (T ∩ A').card + (T ∩ B').card = 2) := by
    rw [rankSeq, prob_projection]
    refine prob_congr fun T _ => ?_
    rw [inter_union_distrib_left,
      card_union_of_disjoint (hdisjA'B'.mono inter_subset_right inter_subset_right)]
  have hge1_common : (98 / 100 : ℝ) * α ≤ 1 - Real.exp (-(α - ε)) := by
    have h1 := div_one_add_le_one_sub_exp_neg (x := α - ε) (by linarith only [hε_nn, hα_lo])
    have h2 : (98 / 100 : ℝ) * α ≤ (α - ε) / (1 + (α - ε)) := by
      rw [le_div_iff₀ (by linarith only [hε_nn, hα_lo])]
      nlinarith only [hε_nn, hα_lo, hα_hi]
    linarith only [h1, h2]
  have hA'_ge1 := prob_inter_ge_one_of_sr hProj hBS hHoeff4 hν_prob hν_SR A'
    (by linarith only [hε_nn, hα_lo]) (by linarith only [hε_nn, hα_hi]) hνA'_lo hge1_common
  have hB'_ge1 := prob_inter_ge_one_of_sr hProj hBS hHoeff4 hν_prob hν_SR B'
    (by linarith only [hε_nn, hα_lo]) (by linarith only [hε_nn, hα_hi]) hνB'_lo hge1_common
  by_cases hcase : 3 / 2 < p
  · -- Case 1: `E_ν[A'_T + B'_T] > 1.5`
    have hp2_ge : (1 / 4 : ℝ) ≤ prob ν (fun T => (T ∩ A').card + (T ∩ B').card = 2) := by
      rw [← hrank2_eq]
      exact prob_eq_two_ge_quarter hHoeff hX_bs hcase (by linarith only [hνAB'_hi, hα_lo, hα_hi])
    have hA'_le1 : (485 / 1000 : ℝ) * α ≤ prob ν (fun T => (T ∩ A').card ≤ 1) := by
      have hm := markov_card_le_one hν_prob A'
      have heq : prob ν (fun T => (A' ∩ T).card ≤ 1) = prob ν (fun T => (T ∩ A').card ≤ 1) :=
        prob_congr fun T _ => by rw [inter_comm]
      linarith only [hm, heq, hνA'_hi, hα_lo]
    have hB'_le1 : (485 / 1000 : ℝ) * α ≤ prob ν (fun T => (T ∩ B').card ≤ 1) := by
      have hm := markov_card_le_one hν_prob B'
      have heq : prob ν (fun T => (B' ∩ T).card ≤ 1) = prob ν (fun T => (T ∩ B').card ≤ 1) :=
        prob_congr fun T _ => by rw [inter_comm]
      linarith only [hm, heq, hνB'_hi, hα_lo]
    set e' : ℝ := (98 / 100 : ℝ) * α * ((485 / 1000 : ℝ) * α)
    have he'_nn : 0 ≤ e' := mul_nonneg (by linarith only [hα_pos]) (by linarith only [hα_pos])
    have he'_hi : e' ≤ 1 / 100 := by dsimp only [e']; nlinarith only [hα_pos, hα_hi]
    have hq : (45 / 100 : ℝ) * α ^ 2 ≤ max (e' / 2) (e' * (1 - e' / (1 - 2 * e'))) := by
      refine le_trans ?_ (le_max_right _ _)
      have hdiv : e' / (1 - 2 * e') ≤ 2 / 100 := by
        rw [div_le_iff₀ (by linarith only [he'_hi])]; linarith only [he'_hi]
      have hmul : e' * (98 / 100 : ℝ) ≤ e' * (1 - e' / (1 - 2 * e')) :=
        mul_le_mul_of_nonneg_left (by linarith only [hdiv]) he'_nn
      have hsq : 0 ≤ α ^ 2 := sq_nonneg α
      have hcoef : (45 / 100 : ℝ) * α ^ 2 ≤ e' * (98 / 100 : ℝ) := by
        have heq : e' * (98 / 100 : ℝ) = (465794 / 1000000 : ℝ) * α ^ 2 := by dsimp only [e']; ring
        rw [heq]; linarith only [hsq]
      linarith only [hcoef, hmul]
    have hbound := prob_one_one_of_bounds hNA hProj hTrunc hSD hLC hν_prob hν_SR hdisjA'B'
      (by norm_num) hp2_ge (by linarith only [hα_pos]) (by linarith only [hα_pos])
      hA'_ge1 hB'_ge1 hA'_le1 hB'_le1 (show e' ≤ 1 / 3 by linarith only [he'_hi])
      (mul_nonneg (by norm_num) (sq_nonneg α)) hq
    refine le_trans ?_ hbound
    linarith only [sq_nonneg α]
  · -- Case 2: `E_ν[A'_T + B'_T] ≤ 1.5`
    push Not at hcase
    have hp2_ge : (99 / 100 : ℝ) * α ≤ prob ν (fun T => (T ∩ A').card + (T ∩ B').card = 2) := by
      rw [← hrank2_eq]
      have h1 := prob_eq_two_case2 hHoeff hX_bs hα_pos hνAB'_lo hcase
      have hleft : (99 / 100 : ℝ) * α ≤ Real.exp (-1 : ℝ) / 2 := by
        have hneg1 : (100 / 272 : ℝ) < Real.exp (-1 : ℝ) := by
          rw [Real.exp_neg, lt_inv_comm₀ (by norm_num) (Real.exp_pos _)]
          norm_num; linarith only [exp_one_lt]
        linarith only [hneg1, hα_hi]
      have hright : (99 / 100 : ℝ) * α ≤ α * Real.exp (-α) := by
        have hexp : 1 - α ≤ Real.exp (-α) := by linarith [Real.add_one_le_exp (-α)]
        nlinarith only [hexp, hα_pos, hα_hi]
      exact le_trans (le_min hleft hright) h1
    have hp_split : p = expect ν (fun T => ((A' ∩ T).card : ℝ)) +
        expect ν (fun T => ((B' ∩ T).card : ℝ)) := by
      simp only [p, expect_card_inter, sum_union hdisjA'B']
    have hEνA'_le : expect ν (fun T => ((A' ∩ T).card : ℝ)) ≤ 3 / 2 := by
      have hnn : 0 ≤ expect ν (fun T => ((B' ∩ T).card : ℝ)) :=
        sum_nonneg fun T _ => mul_nonneg (hν_prob.1 T) (Nat.cast_nonneg _)
      linarith only [hcase, hp_split, hnn]
    have hEνB'_le : expect ν (fun T => ((B' ∩ T).card : ℝ)) ≤ 3 / 2 := by
      have hnn : 0 ≤ expect ν (fun T => ((A' ∩ T).card : ℝ)) :=
        sum_nonneg fun T _ => mul_nonneg (hν_prob.1 T) (Nat.cast_nonneg _)
      linarith only [hcase, hp_split, hnn]
    have hA'_le1 : (1 / 4 : ℝ) ≤ prob ν (fun T => (T ∩ A').card ≤ 1) := by
      have hm := markov_card_le_one hν_prob A'
      have heq : prob ν (fun T => (A' ∩ T).card ≤ 1) = prob ν (fun T => (T ∩ A').card ≤ 1) :=
        prob_congr fun T _ => by rw [inter_comm]
      linarith only [hm, heq, hEνA'_le]
    have hB'_le1 : (1 / 4 : ℝ) ≤ prob ν (fun T => (T ∩ B').card ≤ 1) := by
      have hm := markov_card_le_one hν_prob B'
      have heq : prob ν (fun T => (B' ∩ T).card ≤ 1) = prob ν (fun T => (T ∩ B').card ≤ 1) :=
        prob_congr fun T _ => by rw [inter_comm]
      linarith only [hm, heq, hEνB'_le]
    set e' : ℝ := (98 / 100 : ℝ) * α * (1 / 4 : ℝ)
    have he'_nn : 0 ≤ e' := by dsimp only [e']; linarith only [hα_pos]
    have he'_hi : e' ≤ 1 / 100 := by dsimp only [e']; linarith only [hα_hi]
    have hq : (2 / 10 : ℝ) * α ≤ max (e' / 2) (e' * (1 - e' / (1 - 2 * e'))) := by
      refine le_trans ?_ (le_max_right _ _)
      have hdiv : e' / (1 - 2 * e') ≤ 2 / 100 := by
        rw [div_le_iff₀ (by linarith only [he'_hi])]; linarith only [he'_hi]
      have hmul : e' * (98 / 100 : ℝ) ≤ e' * (1 - e' / (1 - 2 * e')) :=
        mul_le_mul_of_nonneg_left (by linarith only [hdiv]) he'_nn
      dsimp only [e'] at hmul ⊢
      linarith only [hmul, hα_pos]
    have hbound := prob_one_one_of_bounds hNA hProj hTrunc hSD hLC hν_prob hν_SR hdisjA'B'
      (by linarith only [hα_pos]) hp2_ge (by linarith only [hα_pos]) (by norm_num)
      hA'_ge1 hB'_ge1 hA'_le1 hB'_le1 (show e' ≤ 1 / 3 by linarith only [he'_hi])
      (by linarith only [hα_pos]) hq
    refine le_trans ?_ hbound
    have heq : ((99 / 100 : ℝ) * α) * ((2 / 10 : ℝ) * α) = (198 / 1000 : ℝ) * α ^ 2 := by ring
    rw [heq]
    linarith only [sq_nonneg α]

/-- Core two-case bound under `ν` for the large-`α` regime (`100 ε < α ≤ 1`, `ε ≤ 1 / 1000`). -/
private lemma lemma_5_7_large_nu
    (hNA : SRNegativelyAssociated) (hProj : SRClosedProjection)
    (hTrunc : SRClosedTruncation) (hSD : Theorem_2_10_Statement) (hLC : SRRankSeqLogConcave)
    (hBS : SRRankSeqBernoulliSum) (hHoeff : Theorem_2_15_Statement)
    (hHoeff4 : Hoeffding_Theorem_4_Statement)
    {ι : Type} [Fintype ι] [DecidableEq ι]
    {ν : Finset ι → ℝ} (hν_prob : IsProbMeasure ν) (hν_SR : IsStronglyRayleigh ν)
    {A' B' : Finset ι} (hdisjA'B' : Disjoint A' B')
    {ε α : ℝ} (hε_nn : 0 ≤ ε) (hα_lo : 100 * ε < α) (hα_le1 : α ≤ 1) (hε_hi : ε ≤ 1 / 1000)
    (hνA'_lo : α - ε ≤ expect ν (fun T => ((A' ∩ T).card : ℝ)))
    (hνA'_hi : expect ν (fun T => ((A' ∩ T).card : ℝ)) ≤ 2 + 3 * ε - α)
    (hνB'_lo : α - ε ≤ expect ν (fun T => ((B' ∩ T).card : ℝ)))
    (hνB'_hi : expect ν (fun T => ((B' ∩ T).card : ℝ)) ≤ 2 + 3 * ε - α)
    (hνAB'_lo : 1 + α ≤ expect ν (fun T => (((A' ∪ B') ∩ T).card : ℝ)))
    (hνAB'_hi : expect ν (fun T => (((A' ∪ B') ∩ T).card : ℝ)) ≤ 2 + 2 * ε) :
    (216 / 10000 : ℝ) * α ^ 2 ≤ prob ν (fun T => (A' ∩ T).card = 1 ∧ (B' ∩ T).card = 1) := by
  have hα_pos : 0 < α := by linarith only [hε_nn, hα_lo]
  let p := expect ν (fun T => (((A' ∪ B') ∩ T).card : ℝ))
  have hX_bs : IsBernoulliSum (rankSeq (projection ν (A' ∪ B'))) p := by
    have h1 := srRankSeq_isBernoulliSum hBS (isProbMeasure_projection hν_prob (A' ∪ B'))
      (hProj ι ν (A' ∪ B') hν_prob hν_SR)
    rwa [expect_projection_card] at h1
  have hrank2_eq : rankSeq (projection ν (A' ∪ B')) 2 =
      prob ν (fun T => (T ∩ A').card + (T ∩ B').card = 2) := by
    rw [rankSeq, prob_projection]
    refine prob_congr fun T _ => ?_
    rw [inter_union_distrib_left,
      card_union_of_disjoint (hdisjA'B'.mono inter_subset_right inter_subset_right)]
  have hge1_common : (49 / 100 : ℝ) * α ≤ 1 - Real.exp (-(α - ε)) := by
    have h1 := div_one_add_le_one_sub_exp_neg (x := α - ε) (by linarith only [hε_nn, hα_lo])
    have h2 : (49 / 100 : ℝ) * α ≤ (α - ε) / (1 + (α - ε)) := by
      rw [le_div_iff₀ (by linarith only [hε_nn, hα_lo])]
      nlinarith only [hε_nn, hα_lo, hα_le1]
    linarith only [h1, h2]
  have hA'_ge1 := prob_inter_ge_one_of_sr hProj hBS hHoeff4 hν_prob hν_SR A'
    (by linarith only [hε_nn, hα_lo]) (by linarith only [hε_nn, hα_le1]) hνA'_lo hge1_common
  have hB'_ge1 := prob_inter_ge_one_of_sr hProj hBS hHoeff4 hν_prob hν_SR B'
    (by linarith only [hε_nn, hα_lo]) (by linarith only [hε_nn, hα_le1]) hνB'_lo hge1_common
  by_cases hcase : 3 / 2 < p
  · -- Case 1: `E_ν[A'_T + B'_T] > 1.5`
    have hp2_ge : (1 / 4 : ℝ) ≤ prob ν (fun T => (T ∩ A').card + (T ∩ B').card = 2) := by
      rw [← hrank2_eq]
      exact prob_eq_two_ge_quarter hHoeff hX_bs hcase (by linarith only [hνAB'_hi, hε_hi])
    have hA'_le1 : (485 / 1000 : ℝ) * α ≤ prob ν (fun T => (T ∩ A').card ≤ 1) := by
      have hm := markov_card_le_one hν_prob A'
      have heq : prob ν (fun T => (A' ∩ T).card ≤ 1) = prob ν (fun T => (T ∩ A').card ≤ 1) :=
        prob_congr fun T _ => by rw [inter_comm]
      linarith only [hm, heq, hνA'_hi, hα_lo]
    have hB'_le1 : (485 / 1000 : ℝ) * α ≤ prob ν (fun T => (T ∩ B').card ≤ 1) := by
      have hm := markov_card_le_one hν_prob B'
      have heq : prob ν (fun T => (B' ∩ T).card ≤ 1) = prob ν (fun T => (T ∩ B').card ≤ 1) :=
        prob_congr fun T _ => by rw [inter_comm]
      linarith only [hm, heq, hνB'_hi, hα_lo]
    have he'_le : (49 / 100 : ℝ) * α * ((485 / 1000 : ℝ) * α) ≤ 1 / 3 := by
      nlinarith only [hα_pos, hα_le1]
    have hbound := prob_one_one_of_bounds hNA hProj hTrunc hSD hLC hν_prob hν_SR hdisjA'B'
      (q := (11 / 100 : ℝ) * α ^ 2)
      (by norm_num) hp2_ge (by linarith only [hα_pos]) (by linarith only [hα_pos])
      hA'_ge1 hB'_ge1 hA'_le1 hB'_le1 he'_le (mul_nonneg (by norm_num) (sq_nonneg α))
      (le_trans (by
        have heq : ((49 / 100 : ℝ) * α * ((485 / 1000 : ℝ) * α)) / 2 =
            (23765 / 200000 : ℝ) * α ^ 2 := by ring
        rw [heq]; linarith only [sq_nonneg α]) (le_max_left _ _))
    refine le_trans ?_ hbound
    linarith only [sq_nonneg α]
  · -- Case 2: `E_ν[A'_T + B'_T] ≤ 1.5` (hence `α ≤ 1 / 2`)
    push Not at hcase
    have hα_half : α ≤ 1 / 2 := by linarith only [hνAB'_lo, hcase]
    have hp2_ge : (36 / 100 : ℝ) * α ≤ prob ν (fun T => (T ∩ A').card + (T ∩ B').card = 2) := by
      rw [← hrank2_eq]
      have h1 := prob_eq_two_case2 hHoeff hX_bs hα_pos hνAB'_lo hcase
      have hleft : (36 / 100 : ℝ) * α ≤ Real.exp (-1 : ℝ) / 2 := by
        have hneg1 : (100 / 272 : ℝ) < Real.exp (-1 : ℝ) := by
          rw [Real.exp_neg, lt_inv_comm₀ (by norm_num) (Real.exp_pos _)]
          norm_num; linarith only [exp_one_lt]
        linarith only [hneg1, hα_half]
      have hright : (36 / 100 : ℝ) * α ≤ α * Real.exp (-α) := by
        have hexp : 1 - α ≤ Real.exp (-α) := by linarith [Real.add_one_le_exp (-α)]
        nlinarith only [hexp, hα_pos, hα_half]
      exact le_trans (le_min hleft hright) h1
    have hp_split : p = expect ν (fun T => ((A' ∩ T).card : ℝ)) +
        expect ν (fun T => ((B' ∩ T).card : ℝ)) := by
      simp only [p, expect_card_inter, sum_union hdisjA'B']
    have hEνA'_le : expect ν (fun T => ((A' ∩ T).card : ℝ)) ≤ 3 / 2 := by
      have hnn : 0 ≤ expect ν (fun T => ((B' ∩ T).card : ℝ)) :=
        sum_nonneg fun T _ => mul_nonneg (hν_prob.1 T) (Nat.cast_nonneg _)
      linarith only [hcase, hp_split, hnn]
    have hEνB'_le : expect ν (fun T => ((B' ∩ T).card : ℝ)) ≤ 3 / 2 := by
      have hnn : 0 ≤ expect ν (fun T => ((A' ∩ T).card : ℝ)) :=
        sum_nonneg fun T _ => mul_nonneg (hν_prob.1 T) (Nat.cast_nonneg _)
      linarith only [hcase, hp_split, hnn]
    have hA'_le1 : (1 / 4 : ℝ) ≤ prob ν (fun T => (T ∩ A').card ≤ 1) := by
      have hm := markov_card_le_one hν_prob A'
      have heq : prob ν (fun T => (A' ∩ T).card ≤ 1) = prob ν (fun T => (T ∩ A').card ≤ 1) :=
        prob_congr fun T _ => by rw [inter_comm]
      linarith only [hm, heq, hEνA'_le]
    have hB'_le1 : (1 / 4 : ℝ) ≤ prob ν (fun T => (T ∩ B').card ≤ 1) := by
      have hm := markov_card_le_one hν_prob B'
      have heq : prob ν (fun T => (B' ∩ T).card ≤ 1) = prob ν (fun T => (T ∩ B').card ≤ 1) :=
        prob_congr fun T _ => by rw [inter_comm]
      linarith only [hm, heq, hEνB'_le]
    have hbound := prob_one_one_of_bounds hNA hProj hTrunc hSD hLC hν_prob hν_SR hdisjA'B'
      (q := (6 / 100 : ℝ) * α)
      (by linarith only [hα_pos]) hp2_ge (by linarith only [hα_pos]) (by norm_num)
      hA'_ge1 hB'_ge1 hA'_le1 hB'_le1 (by linarith only [hα_half]) (by linarith only [hα_pos])
      (le_trans (by linarith only [hα_pos]) (le_max_left _ _))
    refine le_trans ?_ hbound
    have heq : ((36 / 100 : ℝ) * α) * ((6 / 100 : ℝ) * α) = (216 / 10000 : ℝ) * α ^ 2 := by ring
    rw [heq]

/-! ### Lemma 5.7 (`lem:A'B'ABalpha`) and its large-`α` companion -/

/-- Extended range of **Lemma 5.7** (`lem:A'B'ABalpha`): the exact proof of Lemma 5.7 holds for
all `100 ε < α < 5 / 1000`. Used to prove both `lemma_5_7` (`α < 1 / 1000`) and the small-`α`
regime of Proposition 5.6 (`lem:maxflow`). -/
theorem lemma_5_7_ext
    (hCondOut : SRClosedCondOut) (hNA : SRNegativelyAssociated)
    (hProj : SRClosedProjection) (hTrunc : SRClosedTruncation)
    (hSD : Theorem_2_10_Statement) (hLC : SRRankSeqLogConcave)
    (hBS : SRRankSeqBernoulliSum) (hHoeff : Theorem_2_15_Statement)
    (hHoeff4 : Hoeffding_Theorem_4_Statement)
    {ι : Type} [Fintype ι] [DecidableEq ι]
    {μ : Finset ι → ℝ} {d : ℕ} (hprob : IsProbMeasure μ) (hSR : IsStronglyRayleigh μ)
    (hhom : IsHomogeneous μ d)
    {A B A' B' : Finset ι} (hdisj : Disjoint A B) (hA' : A' ⊆ A) (hB' : B' ⊆ B)
    {ε α : ℝ}
    (hA_lo : 1 - ε ≤ expect μ (fun T => ((A ∩ T).card : ℝ)))
    (hA_hi : expect μ (fun T => ((A ∩ T).card : ℝ)) ≤ 1 + ε)
    (_hB_lo : 1 - ε ≤ expect μ (fun T => ((B ∩ T).card : ℝ)))
    (hB_hi : expect μ (fun T => ((B ∩ T).card : ℝ)) ≤ 1 + ε)
    (hA'B' : 1 + α ≤ expect μ (fun T => (((A' ∪ B') ∩ T).card : ℝ)))
    (hα_lo : 100 * ε < α) (hα_hi : α < 5 / 1000) :
    (11 / 100 : ℝ) * α ^ 3 ≤
      prob μ (fun T => (A' ∩ T).card = 1 ∧ (B' ∩ T).card = 1 ∧
        (A ∩ T).card = 1 ∧ (B ∩ T).card = 1) := by
  obtain ⟨hε_nn, hα_pos, hprobC_ge, hν_prob, hν_SR, ⟨hνA'_lo, hνA'_hi⟩, ⟨hνB'_lo, hνB'_hi⟩,
    ⟨hνAB'_lo, hνAB'_hi⟩, hfactor⟩ :=
    lemma_5_7_setup hCondOut hNA hProj hSD hLC hprob hSR hhom hdisj hA' hB'
      hA_lo hA_hi hB_hi hA'B' hα_lo
  have hν_bound := lemma_5_7_ext_nu hNA hProj hTrunc hSD hLC hBS hHoeff hHoeff4
    hν_prob hν_SR (hdisj.mono hA' hB') hε_nn hα_lo hα_hi
    hνA'_lo hνA'_hi hνB'_lo hνB'_hi hνAB'_lo hνAB'_hi
  rw [hfactor]
  have hmul := mul_le_mul hprobC_ge hν_bound (mul_nonneg (by norm_num) (sq_nonneg α))
    (le_trans (by linarith only [hα_pos]) hprobC_ge)
  refine le_trans ?_ hmul
  have hcoeff : ((98 / 100 : ℝ) * α) * ((1125 / 10000 : ℝ) * α ^ 2) =
      (11025 / 100000 : ℝ) * α ^ 3 := by ring
  rw [hcoeff]
  linarith only [pow_nonneg hα_pos.le 3]

/-- **Lemma 5.7** (`lem:A'B'ABalpha`, `maxflow.tex:18–53`).

Let `μ` be a `d`-homogeneous SR probability distribution on `2^ι`. Let `A, B` be disjoint subsets
with `E[A_T], E[B_T] ∈ [1 - ε, 1 + ε]`, and let `A' ⊆ A`, `B' ⊆ B` satisfy
`E[(A' ∪ B')_T] ≥ 1 + α` for some `100 ε < α < 0.001`. Then
`P[A'_T = B'_T = A_T = B_T = 1] ≥ 0.11 α³`. -/
theorem lemma_5_7
    (hCondOut : SRClosedCondOut) (hNA : SRNegativelyAssociated)
    (hProj : SRClosedProjection) (hTrunc : SRClosedTruncation)
    (hSD : Theorem_2_10_Statement) (hLC : SRRankSeqLogConcave)
    (hBS : SRRankSeqBernoulliSum) (hHoeff : Theorem_2_15_Statement)
    (hHoeff4 : Hoeffding_Theorem_4_Statement)
    {ι : Type} [Fintype ι] [DecidableEq ι]
    {μ : Finset ι → ℝ} {d : ℕ} (hprob : IsProbMeasure μ) (hSR : IsStronglyRayleigh μ)
    (hhom : IsHomogeneous μ d)
    {A B A' B' : Finset ι} (hdisj : Disjoint A B) (hA' : A' ⊆ A) (hB' : B' ⊆ B)
    {ε α : ℝ}
    (hA_lo : 1 - ε ≤ expect μ (fun T => ((A ∩ T).card : ℝ)))
    (hA_hi : expect μ (fun T => ((A ∩ T).card : ℝ)) ≤ 1 + ε)
    (hB_lo : 1 - ε ≤ expect μ (fun T => ((B ∩ T).card : ℝ)))
    (hB_hi : expect μ (fun T => ((B ∩ T).card : ℝ)) ≤ 1 + ε)
    (hA'B' : 1 + α ≤ expect μ (fun T => (((A' ∪ B') ∩ T).card : ℝ)))
    (hα_lo : 100 * ε < α) (hα_hi : α < 1 / 1000) :
    (11 / 100 : ℝ) * α ^ 3 ≤
      prob μ (fun T => (A' ∩ T).card = 1 ∧ (B' ∩ T).card = 1 ∧
        (A ∩ T).card = 1 ∧ (B ∩ T).card = 1) :=
  lemma_5_7_ext hCondOut hNA hProj hTrunc hSD hLC hBS hHoeff hHoeff4
    hprob hSR hhom hdisj hA' hB' hA_lo hA_hi hB_lo hB_hi hA'B' hα_lo (by linarith only [hα_hi])

/-- Companion large-`α` bound to Lemma 5.7 (`lem:A'B'ABalpha`), used to repair the out-of-range
invocation of Lemma 5.7 in Proposition 5.6 (`lem:maxflow`, `maxflow.tex:97–101`).

By the same two-case proof as Lemma 5.7 (using `1 - e^{-x} ≥ x / (1 + x) ≥ 0.49 α` for `x ≤ 1`
and the linear bound `ε'/2` of Corollary 5.5), whenever `100 ε < α ≤ 1` and `ε ≤ 1 / 1000`,
`P[A'_T = B'_T = A_T = B_T = 1] ≥ 0.02 α³`. -/
theorem lemma_5_7_large
    (hCondOut : SRClosedCondOut) (hNA : SRNegativelyAssociated)
    (hProj : SRClosedProjection) (hTrunc : SRClosedTruncation)
    (hSD : Theorem_2_10_Statement) (hLC : SRRankSeqLogConcave)
    (hBS : SRRankSeqBernoulliSum) (hHoeff : Theorem_2_15_Statement)
    (hHoeff4 : Hoeffding_Theorem_4_Statement)
    {ι : Type} [Fintype ι] [DecidableEq ι]
    {μ : Finset ι → ℝ} {d : ℕ} (hprob : IsProbMeasure μ) (hSR : IsStronglyRayleigh μ)
    (hhom : IsHomogeneous μ d)
    {A B A' B' : Finset ι} (hdisj : Disjoint A B) (hA' : A' ⊆ A) (hB' : B' ⊆ B)
    {ε α : ℝ}
    (hA_lo : 1 - ε ≤ expect μ (fun T => ((A ∩ T).card : ℝ)))
    (hA_hi : expect μ (fun T => ((A ∩ T).card : ℝ)) ≤ 1 + ε)
    (_hB_lo : 1 - ε ≤ expect μ (fun T => ((B ∩ T).card : ℝ)))
    (hB_hi : expect μ (fun T => ((B ∩ T).card : ℝ)) ≤ 1 + ε)
    (hA'B' : 1 + α ≤ expect μ (fun T => (((A' ∪ B') ∩ T).card : ℝ)))
    (hα_lo : 100 * ε < α) (hα_le1 : α ≤ 1) (hε_hi : ε ≤ 1 / 1000) :
    (2 / 100 : ℝ) * α ^ 3 ≤
      prob μ (fun T => (A' ∩ T).card = 1 ∧ (B' ∩ T).card = 1 ∧
        (A ∩ T).card = 1 ∧ (B ∩ T).card = 1) := by
  obtain ⟨hε_nn, hα_pos, hprobC_ge, hν_prob, hν_SR, ⟨hνA'_lo, hνA'_hi⟩, ⟨hνB'_lo, hνB'_hi⟩,
    ⟨hνAB'_lo, hνAB'_hi⟩, hfactor⟩ :=
    lemma_5_7_setup hCondOut hNA hProj hSD hLC hprob hSR hhom hdisj hA' hB'
      hA_lo hA_hi hB_hi hA'B' hα_lo
  have hν_bound := lemma_5_7_large_nu hNA hProj hTrunc hSD hLC hBS hHoeff hHoeff4
    hν_prob hν_SR (hdisj.mono hA' hB') hε_nn hα_lo hα_le1 hε_hi
    hνA'_lo hνA'_hi hνB'_lo hνB'_hi hνAB'_lo hνAB'_hi
  rw [hfactor]
  have hmul := mul_le_mul hprobC_ge hν_bound (mul_nonneg (by norm_num) (sq_nonneg α))
    (le_trans (by linarith only [hα_pos]) hprobC_ge)
  refine le_trans ?_ hmul
  have hcoeff : ((98 / 100 : ℝ) * α) * ((216 / 10000 : ℝ) * α ^ 2) =
      (21168 / 1000000 : ℝ) * α ^ 3 := by ring
  rw [hcoeff]
  linarith only [pow_nonneg hα_pos.le 3]

end MetricTSP
