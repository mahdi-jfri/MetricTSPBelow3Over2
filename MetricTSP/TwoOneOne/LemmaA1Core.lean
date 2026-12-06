module

public import MetricTSP.TwoOneOne.Defs
public import MetricTSP.Prelim.StronglyRayleigh

import MetricTSP.TwoOneOne.ExpBounds
import MetricTSP.TwoOneOne.HoeffdingBounds
import MetricTSP.TwoOneOne.PoissonBounds
import MetricTSP.TwoOneOne.Lemma521
import MetricTSP.Prelim.BernoulliSums
import MetricTSP.Gurvits.UpDownTruncation
import MetricTSP.Gurvits.CondCount
import MetricTSP.MaxFlow.SRBounds
import MetricTSP.Cited.Proofs.Hurwitz
import MetricTSP.Cited.Proofs.StronglyRayleigh
import MetricTSP.Cited.Proofs.RankSeq
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Abstract SR Core for Lemma A.1 (`lem:<=1211good`)

Splits out the abstract strongly Rayleigh calculation (`lemma_A_1_core`), the `U_T = 3` lower
bound helper (`lemma_A_1_prob_U3`), and small conditioning helpers used by `LemmaA1.lean`.
-/

public section

namespace MetricTSP.TwoOneOne

open Finset

/-! ### Small conditioning helpers -/

lemma prob_cond_ge_prob_and {ι : Type} [Fintype ι] [DecidableEq ι]
    {μ : Finset ι → ℝ} (hprob : IsProbMeasure μ)
    {P Q : Finset ι → Prop} (hQ_pos : 0 < prob μ Q) :
    prob μ (fun T => P T ∧ Q T) ≤ prob (cond μ Q) P := by
  rw [prob_cond_eq_div, le_div_iff₀ hQ_pos]
  have hle1 : prob μ Q ≤ 1 := prob_le_one hprob Q
  have hnn : 0 ≤ prob μ (fun T => P T ∧ Q T) := prob_nonneg hprob _
  nlinarith only [hle1, hnn]

lemma expect_sub_bundle_cond_eq_div' {ι : Type} [Fintype ι] [DecidableEq ι]
    {μ₂ : Finset ι → ℝ} {eB S : Finset ι}
    (hS : S ⊆ eB) (hle1 : ∀ T, μ₂ T ≠ 0 → (eB ∩ T).card ≤ 1) :
    expect (cond μ₂ fun T => (eB ∩ T).card = 1) (fun T => ((S ∩ T).card : ℝ)) =
      expect μ₂ (fun T => ((S ∩ T).card : ℝ)) / expect μ₂ (fun T => ((eB ∩ T).card : ℝ)) := by
  have hprob_eq_exp : prob μ₂ (fun T => (eB ∩ T).card = 1) =
      expect μ₂ (fun T => ((eB ∩ T).card : ℝ)) := by
    classical
    unfold prob expect
    refine sum_congr rfl fun T _ => ?_
    dsimp only
    by_cases h0 : μ₂ T = 0
    · simp [h0]
    · have hle := hle1 T h0
      by_cases h1 : (eB ∩ T).card = 1
      · simp [h1]
      · have hz : (eB ∩ T).card = 0 := by omega
        simp [hz]
  rw [← hprob_eq_exp]
  unfold expect cond
  rw [Finset.sum_div]
  refine sum_congr rfl fun T _ => ?_
  dsimp only
  by_cases h0 : μ₂ T = 0
  · simp [h0]
  · have hle := hle1 T h0
    by_cases h1 : (eB ∩ T).card = 1
    · simp [h1, div_mul_eq_mul_div]
    · have hz : (eB ∩ T).card = 0 := by omega
      have hSz : (S ∩ T).card = 0 :=
        Nat.eq_zero_of_le_zero (hz ▸ card_le_card (inter_subset_inter_right hS))
      simp [h1, hSz]

/-! ### Step 4 helper: `P_ν[U_T = 3] ≥ 0.2 ε₁₂` from `P_ν[U'_T ≤ 2] ≥ 0.22 ε₁₂` -/

lemma lemma_A_1_prob_U3 {ι : Type} [Fintype ι] [DecidableEq ι]
    {ν : Finset ι → ℝ} (hprob : IsProbMeasure ν) (hSR : IsStronglyRayleigh ν)
    {U' U eBC : Finset ι} {ε₁₂ : ℝ} (hε₁₂_pos : 0 < ε₁₂) (hε₁₂ : ε₁₂ ≤ 1 / 1000)
    (hdisj : Disjoint U' eBC) (hcov : U' ∪ eBC = U)
    (hU'_ge1 : ∀ T, ν T ≠ 0 → 1 ≤ (U' ∩ T).card)
    (heBC_eq1 : ∀ T, ν T ≠ 0 → (eBC ∩ T).card = 1)
    (hν_le2 : (22 / 100 : ℝ) * ε₁₂ ≤ prob ν (fun T => (U' ∩ T).card ≤ 2))
    (hEU'_lo : (2498 / 1000 : ℝ) ≤ expect ν (fun T => ((U' ∩ T).card : ℝ)))
    (hEU'_hi : expect ν (fun T => ((U' ∩ T).card : ℝ)) ≤ 301 / 100) :
    (2 / 10 : ℝ) * ε₁₂ ≤ prob ν (fun T => (U ∩ T).card = 3) := by
  obtain ⟨hX, hX_k, hX_law⟩ := sr_card_isBernoulliSum hprob hSR U'
  have hX_ge1 : lawProb (rankSeq (projection ν U')) (1 ≤ ·) = 1 := by
    rw [hX_law (1 ≤ ·)]
    have : prob ν (fun T => 1 ≤ (U' ∩ T).card) = prob ν (fun _ => True) :=
      prob_congr fun T hT => by simp [hU'_ge1 T hT]
    rw [this, prob_true hprob]
  have hX3 : (1 / 4 : ℝ) ≤ rankSeq (projection ν U') 3 :=
    bs_prob_eq_three_of_ge_one hX hX_ge1 hEU'_lo hEU'_hi
  have hX12 : (22 / 100 : ℝ) * ε₁₂ ≤
      rankSeq (projection ν U') 1 + rankSeq (projection ν U') 2 := by
    rw [hX_k 1, hX_k 2, ← prob_or_of_disjoint (fun T ⟨h1, h2⟩ => by omega)]
    refine le_trans hν_le2 (le_of_eq (prob_congr fun T hT => ?_))
    have := hU'_ge1 T hT; omega
  have hLC_U' := isBernoulliSum_isLogConcave hX 3
  have hX2 : (2 / 10 : ℝ) * ε₁₂ ≤ rankSeq (projection ν U') 2 :=
    logConcave_prob_eq_two_of_le_two
      (isBernoulliSum_nonneg hX 1) (isBernoulliSum_nonneg hX 2)
      (hLC_U' 2 (by omega) (by omega)) hX3 hX12 hε₁₂_pos hε₁₂
  rw [hX_k 2] at hX2
  refine le_trans hX2 (le_of_eq (prob_congr fun T hT => ?_))
  have hcard_U_eq : (U ∩ T).card = (U' ∩ T).card + 1 := by
    rw [← hcov, union_inter_distrib_right,
      card_union_of_disjoint (hdisj.mono inter_subset_left inter_subset_left), heBC_eq1 T hT]
  omega

/-! ### Abstract SR core of Lemma A.1 -/

lemma lemma_A_1_core {ι : Type} [Fintype ι] [DecidableEq ι]
    {ν : Finset ι → ℝ} (hprob : IsProbMeasure ν) (hSR : IsStronglyRayleigh ν)
    {A B Vset : Finset ι}
    (hdisj_AB : Disjoint A B) (hdisj_AV : Disjoint A Vset) (hdisj_BV : Disjoint B Vset)
    {ε₁₂ : ℝ} (hε₁₂_pos : 0 < ε₁₂) (hε₁₂ : ε₁₂ ≤ 1 / 1000)
    (hAB_ge1 : ∀ T, ν T ≠ 0 → 1 ≤ ((A ∪ B) ∩ T).card)
    (hP_U3 : (2 / 10 : ℝ) * ε₁₂ ≤ prob ν (fun T => (((A ∪ B) ∪ Vset) ∩ T).card = 3))
    (hP_A_ge1 : (99 / 100 : ℝ) ≤ prob ν (fun T => 1 ≤ (A ∩ T).card))
    (hP_AV_le2 : (48 / 10 : ℝ) * ε₁₂ ≤ prob ν (fun T => ((A ∪ Vset) ∩ T).card ≤ 2))
    (hEA_hi : expect ν (fun T => ((A ∩ T).card : ℝ)) ≤ 1504 / 1000)
    (hEB_lo : (498 / 1000 : ℝ) ≤ expect ν (fun T => ((B ∩ T).card : ℝ)))
    (hEB_hi : expect ν (fun T => ((B ∩ T).card : ℝ)) ≤ 1004 / 1000)
    (hEV : (995 / 1000 : ℝ) ≤ expect ν (fun T => ((Vset ∩ T).card : ℝ)) ∧
      expect ν (fun T => ((Vset ∩ T).card : ℝ)) ≤ 1502 / 1000)
    (hEAB : (1995 / 1000 : ℝ) ≤ expect ν (fun T => (((A ∪ B) ∩ T).card : ℝ)) ∧
      expect ν (fun T => (((A ∪ B) ∩ T).card : ℝ)) ≤ 2502 / 1000)
    (hEBV : (199 / 100 : ℝ) ≤ expect ν (fun T => (((B ∪ Vset) ∩ T).card : ℝ)) ∧
      expect ν (fun T => (((B ∪ Vset) ∩ T).card : ℝ)) ≤ 251 / 100)
    (hEAV_lo : (199 / 100 : ℝ) ≤ expect ν (fun T => (((A ∪ Vset) ∩ T).card : ℝ))) :
    (2 / 10 : ℝ) * ε₁₂ * (12 / 100) * ((47 / 100) * ε₁₂) ≤
      prob ν (fun T => (A ∩ T).card = 1 ∧ (B ∩ T).card = 1 ∧ (Vset ∩ T).card = 1) := by
  let U := (A ∪ B) ∪ Vset
  have hdisj_AB_V : Disjoint (A ∪ B) Vset := Finset.disjoint_union_left.mpr ⟨hdisj_AV, hdisj_BV⟩
  have hdisj_A_BV : Disjoint A (B ∪ Vset) := Finset.disjoint_union_right.mpr ⟨hdisj_AB, hdisj_AV⟩
  have hdisj_B_AV : Disjoint B (A ∪ Vset) := Finset.disjoint_union_right.mpr ⟨hdisj_AB.symm, hdisj_BV⟩
  have hcard_U : ∀ T, (U ∩ T).card = (A ∩ T).card + (B ∩ T).card + (Vset ∩ T).card := fun T => by
    rw [union_inter_distrib_right,
      card_union_of_disjoint (hdisj_AB_V.mono inter_subset_left inter_subset_left),
      union_inter_distrib_right,
      card_union_of_disjoint (hdisj_AB.mono inter_subset_left inter_subset_left)]
  have hcard_AB_V : ∀ T, (U ∩ T).card = ((A ∪ B) ∩ T).card + (Vset ∩ T).card := fun T => by
    rw [union_inter_distrib_right,
      card_union_of_disjoint (hdisj_AB_V.mono inter_subset_left inter_subset_left)]
  have hcard_A_BV : ∀ T, (U ∩ T).card = (A ∩ T).card + ((B ∪ Vset) ∩ T).card := fun T => by
    have h1 : U = A ∪ (B ∪ Vset) := by simp [U, Finset.union_assoc]
    rw [h1, union_inter_distrib_right,
      card_union_of_disjoint (hdisj_A_BV.mono inter_subset_left inter_subset_left)]
  have hcard_B_AV : ∀ T, (U ∩ T).card = (B ∩ T).card + ((A ∪ Vset) ∩ T).card := fun T => by
    have h1 : U = B ∪ (A ∪ Vset) := by ext e; simp [U]; tauto
    rw [h1, union_inter_distrib_right,
      card_union_of_disjoint (hdisj_B_AV.mono inter_subset_left inter_subset_left)]
  have hP_U3_pos : 0 < prob ν (fun T => (U ∩ T).card = 3) := by linarith only [hP_U3, hε₁₂_pos]
  -- (a) `P_ν[(A ∪ B)_T = 2 | U_T = 3] ≥ 0.12` via `corollary_5_5_unit` (`k_A = 1, k_B = 0`).
  have hP_AB_ge2 : (63 / 100 : ℝ) ≤ prob ν (fun T => 2 ≤ ((A ∪ B) ∩ T).card) := by
    have h := sr_prob_ge_two_of_ge_one hprob hSR (A ∪ B) (p₀ := 995 / 1000) (by norm_num)
      hAB_ge1 (by linarith only [hEAB.1])
    linarith only [h, exp_neg_995_le]
  have hP_V_ge1 : (63 / 100 : ℝ) ≤ prob ν (fun T => 1 ≤ (Vset ∩ T).card) := by
    obtain ⟨hX, _, hX_law⟩ := sr_card_isBernoulliSum hprob hSR Vset
    rw [← hX_law (1 ≤ ·)]
    linarith only [bs_prob_ge_one hX (p₀ := 995 / 1000) (by norm_num) hEV.1, exp_neg_995_le]
  have hP_AB_le2 : (249 / 1000 : ℝ) ≤ prob ν (fun T => ((A ∪ B) ∩ T).card ≤ 2) := by
    have h := markov_card_le_of_ge hprob (A ∪ B) hAB_ge1 (k := 2) (by omega)
    norm_num at h; linarith only [h, hEAB.2]
  have hP_V_le1 : (249 / 1000 : ℝ) ≤ prob ν (fun T => (Vset ∩ T).card ≤ 1) := by
    have h := markov_card_le_of_ge hprob Vset (a := 0) (k := 1) (fun _ _ => Nat.zero_le _) (by omega)
    norm_num at h; linarith only [h, hEV.2]
  have hP_AB2_given_U3 : (12 / 100 : ℝ) ≤
      prob (cond ν fun T => (U ∩ T).card = 3) (fun T => ((A ∪ B) ∩ T).card = 2) := by
    have hpos : 0 < prob ν (fun T => (T ∩ (A ∪ B)).card + (T ∩ Vset).card = (1 + 1) + (0 + 1)) := by
      convert hP_U3_pos using 1
      exact prob_congr fun T _ => by rw [inter_comm T (A ∪ B), inter_comm T Vset, hcard_AB_V]
    have h55 := (corollary_5_5_unit srNegativelyAssociated srClosedProjection srClosedTruncation
      theorem_2_10 srRankSeqLogConcave hprob hSR hdisj_AB_V (k_A := 1) (k_B := 0)
      (fun T hT => by rw [inter_comm]; exact hAB_ge1 T hT)
      (fun _ _ => Nat.zero_le _)
      hpos (ε₁ := 63 / 100) (ε₂ := 249 / 1000) (by norm_num) (by norm_num)
      (by convert hP_AB_ge2 using 1; exact prob_congr fun T _ => by rw [inter_comm])
      (by convert hP_V_ge1 using 1; exact prob_congr fun T _ => by rw [inter_comm])
      (by convert hP_AB_le2 using 1; exact prob_congr fun T _ => by rw [inter_comm])
      (by convert hP_V_le1 using 1; exact prob_congr fun T _ => by rw [inter_comm])).2 (by norm_num)
    have hnum : (12 / 100 : ℝ) ≤
        max (((63 / 100 : ℝ) * (249 / 1000)) / 2)
          (((63 / 100 : ℝ) * (249 / 1000)) *
            (1 - ((63 / 100 : ℝ) * (249 / 1000)) / (1 - 2 * ((63 / 100 : ℝ) * (249 / 1000))))) :=
      le_trans (by norm_num) (le_max_right _ _)
    have hcond_eq :
        prob (cond ν fun T => (T ∩ (A ∪ B)).card + (T ∩ Vset).card = (1 + 1) + (0 + 1))
          (fun T => (T ∩ (A ∪ B)).card = 1 + 1) =
        prob (cond ν fun T => (U ∩ T).card = 3) (fun T => ((A ∪ B) ∩ T).card = 2) := by
      rw [prob_cond_eq_div, prob_cond_eq_div]
      congr 1 <;> exact prob_congr fun T _ => by
        rw [inter_comm T (A ∪ B), inter_comm T Vset, hcard_AB_V]
    linarith only [h55, hnum, hcond_eq]
  -- (b) Unconditioned tail bounds on `A, B, B ∪ Vset, A ∪ Vset` under `ν`.
  have hP_A_le1 : (434 / 1000 : ℝ) ≤ prob ν (fun T => (A ∩ T).card ≤ 1) := by
    obtain ⟨hX, _, hX_law⟩ := sr_card_isBernoulliSum hprob hSR A
    have h := bs_prob_le_one_of_mean_le hX (q_hi := 1504 / 1000) (by norm_num) (by norm_num) hEA_hi
    rw [hX_law (· ≤ 1)] at h
    linarith only [h]
  have hP_B_ge1 : (39 / 100 : ℝ) ≤ prob ν (fun T => 1 ≤ (B ∩ T).card) := by
    obtain ⟨hX, _, hX_law⟩ := sr_card_isBernoulliSum hprob hSR B
    have h := bs_prob_ge_one hX (p₀ := 498 / 1000) (by norm_num) hEB_lo
    rw [hX_law (1 ≤ ·)] at h
    have hexp498 : Real.exp (-(498 / 1000 : ℝ)) ≤ 61 / 100 := by
      have hmul : Real.exp (-(498 / 1000 : ℝ)) * Real.exp (-(2 / 1000 : ℝ)) =
          Real.exp (-(1 / 2 : ℝ)) := by rw [← Real.exp_add]; norm_num
      have h002 : (998 / 1000 : ℝ) ≤ Real.exp (-(2 / 1000 : ℝ)) := by
        linarith [Real.add_one_le_exp (-(2 / 1000 : ℝ))]
      nlinarith [hmul, h002, exp_neg_half_le, Real.exp_pos (-(498 / 1000 : ℝ))]
    linarith only [h, hexp498]
  have hP_B_le1 : (49 / 100 : ℝ) ≤ prob ν (fun T => (B ∩ T).card ≤ 1) := by
    have h := markov_card_le_of_ge hprob B (a := 0) (k := 1) (fun _ _ => Nat.zero_le _) (by omega)
    norm_num at h; linarith only [h, hEB_hi]
  have hP_BV_le2 : (16 / 100 : ℝ) ≤ prob ν (fun T => ((B ∪ Vset) ∩ T).card ≤ 2) := by
    have h := markov_card_le_of_ge hprob (B ∪ Vset) (a := 0) (k := 2) (fun _ _ => Nat.zero_le _) (by omega)
    norm_num at h; linarith only [h, hEBV.2]
  have hP_BV_ge2 : (59 / 100 : ℝ) ≤ prob ν (fun T => 2 ≤ ((B ∪ Vset) ∩ T).card) := by
    obtain ⟨hX, _, hX_law⟩ := sr_card_isBernoulliSum hprob hSR (B ∪ Vset)
    rw [← hX_law (2 ≤ ·)]
    exact bs_prob_ge_two_of_mean_ge_199 hX hEBV.1
  have hP_AV_ge2 : (59 / 100 : ℝ) ≤ prob ν (fun T => 2 ≤ ((A ∪ Vset) ∩ T).card) := by
    obtain ⟨hX, _, hX_law⟩ := sr_card_isBernoulliSum hprob hSR (A ∪ Vset)
    rw [← hX_law (2 ≤ ·)]
    exact bs_prob_ge_two_of_mean_ge_199 hX hEAV_lo
  -- (c) Apply `lemma_5_4` to move to `τ = truncation (projection ν U) 3`.
  have h54_A := lemma_5_4 srNegativelyAssociated srClosedProjection theorem_2_10 srRankSeqLogConcave
    hprob hSR hdisj_A_BV (n_A := 1) (n_B := 2)
    (by convert hP_U3_pos using 1; exact prob_congr fun T _ => by rw [inter_comm T A, inter_comm T (B ∪ Vset), hcard_A_BV])
  have h54_B := lemma_5_4 srNegativelyAssociated srClosedProjection theorem_2_10 srRankSeqLogConcave
    hprob hSR hdisj_B_AV (n_A := 1) (n_B := 2)
    (by convert hP_U3_pos using 1; exact prob_congr fun T _ => by rw [inter_comm T B, inter_comm T (A ∪ Vset), hcard_B_AV])
  let νU := projection ν U
  have hνU_prob : IsProbMeasure νU := isProbMeasure_projection hprob U
  have hνU_SR : IsStronglyRayleigh νU := srClosedProjection ι ν U hprob hSR
  have hνU_pos3 : 0 < rankSeq νU 3 := by
    rw [rankSeq_projection]; convert hP_U3_pos using 1; exact prob_congr fun T _ => by rw [inter_comm]
  let τ := truncation νU 3
  have hτ_prob : IsProbMeasure τ := isProbMeasure_truncation hνU_prob hνU_pos3
  have hτ_SR : IsStronglyRayleigh τ := srClosedTruncation ι νU 3 hνU_prob hνU_SR hνU_pos3
  have hA_sub_U : A ⊆ U := subset_union_left.trans subset_union_left
  have hB_sub_U : B ⊆ U := subset_union_right.trans subset_union_left
  have hτ_A_ge1 : (15 / 100 : ℝ) ≤ prob τ (fun T => 1 ≤ (T ∩ A).card) := by
    rw [prob_truncation_projection_eq_cond U 3 (fun T => by rw [inter_assoc, inter_eq_right.mpr hA_sub_U])]
    have hcond : prob (cond ν fun T => (U ∩ T).card = 3) (fun T => 1 ≤ (T ∩ A).card) =
        prob (cond ν fun T => (T ∩ A).card + (T ∩ (B ∪ Vset)).card = 1 + 2)
          (fun T => 1 ≤ (T ∩ A).card) := by
      rw [prob_cond_eq_div, prob_cond_eq_div]
      congr 1 <;> exact prob_congr fun T _ => by rw [inter_comm T A, inter_comm T (B ∪ Vset), hcard_A_BV]
    rw [hcond]
    have h1a : (99 / 100 : ℝ) ≤ prob ν (fun T => 1 ≤ (T ∩ A).card) := by
      convert hP_A_ge1 using 1; exact prob_congr fun T _ => by rw [inter_comm]
    have h1b : (16 / 100 : ℝ) ≤ prob ν (fun T => (T ∩ (B ∪ Vset)).card ≤ 2) := by
      convert hP_BV_le2 using 1; exact prob_congr fun T _ => by rw [inter_comm]
    exact le_trans (by norm_num)
      (le_trans (mul_le_mul h1a h1b (by norm_num) (by linarith only [h1a])) h54_A.1.2)
  have hτ_B_le1 : (289 / 1000 : ℝ) ≤ prob τ (fun T => (T ∩ B).card ≤ 1) := by
    rw [prob_truncation_projection_eq_cond U 3 (fun T => by rw [inter_assoc, inter_eq_right.mpr hB_sub_U])]
    have hcond : prob (cond ν fun T => (U ∩ T).card = 3) (fun T => (T ∩ B).card ≤ 1) =
        prob (cond ν fun T => (T ∩ B).card + (T ∩ (A ∪ Vset)).card = 1 + 2)
          (fun T => (T ∩ B).card ≤ 1) := by
      rw [prob_cond_eq_div, prob_cond_eq_div]
      congr 1 <;> exact prob_congr fun T _ => by rw [inter_comm T B, inter_comm T (A ∪ Vset), hcard_B_AV]
    rw [hcond]
    have h1a : (49 / 100 : ℝ) ≤ prob ν (fun T => (T ∩ B).card ≤ 1) := by
      convert hP_B_le1 using 1; exact prob_congr fun T _ => by rw [inter_comm]
    have h1b : (59 / 100 : ℝ) ≤ prob ν (fun T => 2 ≤ (T ∩ (A ∪ Vset)).card) := by
      convert hP_AV_ge2 using 1; exact prob_congr fun T _ => by rw [inter_comm]
    exact le_trans (by norm_num)
      (le_trans (mul_le_mul h1a h1b (by norm_num) (by linarith only [h1a])) h54_B.2.2)
  have hτ_A_le1 : (256 / 1000 : ℝ) ≤ prob τ (fun T => (T ∩ A).card ≤ 1) := by
    rw [prob_truncation_projection_eq_cond U 3 (fun T => by rw [inter_assoc, inter_eq_right.mpr hA_sub_U])]
    have hcond : prob (cond ν fun T => (U ∩ T).card = 3) (fun T => (T ∩ A).card ≤ 1) =
        prob (cond ν fun T => (T ∩ A).card + (T ∩ (B ∪ Vset)).card = 1 + 2)
          (fun T => (T ∩ A).card ≤ 1) := by
      rw [prob_cond_eq_div, prob_cond_eq_div]
      congr 1 <;> exact prob_congr fun T _ => by rw [inter_comm T A, inter_comm T (B ∪ Vset), hcard_A_BV]
    rw [hcond]
    have h1a : (434 / 1000 : ℝ) ≤ prob ν (fun T => (T ∩ A).card ≤ 1) := by
      convert hP_A_le1 using 1; exact prob_congr fun T _ => by rw [inter_comm]
    have h1b : (59 / 100 : ℝ) ≤ prob ν (fun T => 2 ≤ (T ∩ (B ∪ Vset)).card) := by
      convert hP_BV_ge2 using 1; exact prob_congr fun T _ => by rw [inter_comm]
    exact le_trans (by norm_num)
      (le_trans (mul_le_mul h1a h1b (by norm_num) (by linarith only [h1a])) h54_A.2.2)
  have hτ_B_ge1 : (187 / 100 : ℝ) * ε₁₂ ≤ prob τ (fun T => 1 ≤ (T ∩ B).card) := by
    rw [prob_truncation_projection_eq_cond U 3 (fun T => by rw [inter_assoc, inter_eq_right.mpr hB_sub_U])]
    have hcond : prob (cond ν fun T => (U ∩ T).card = 3) (fun T => 1 ≤ (T ∩ B).card) =
        prob (cond ν fun T => (T ∩ B).card + (T ∩ (A ∪ Vset)).card = 1 + 2)
          (fun T => 1 ≤ (T ∩ B).card) := by
      rw [prob_cond_eq_div, prob_cond_eq_div]
      congr 1 <;> exact prob_congr fun T _ => by rw [inter_comm T B, inter_comm T (A ∪ Vset), hcard_B_AV]
    rw [hcond]
    have h1a : (39 / 100 : ℝ) ≤ prob ν (fun T => 1 ≤ (T ∩ B).card) := by
      convert hP_B_ge1 using 1; exact prob_congr fun T _ => by rw [inter_comm]
    have h1b : (48 / 10 : ℝ) * ε₁₂ ≤ prob ν (fun T => (T ∩ (A ∪ Vset)).card ≤ 2) := by
      convert hP_AV_le2 using 1; exact prob_congr fun T _ => by rw [inter_comm]
    exact le_trans (by linarith only [hε₁₂_pos])
      (le_trans (mul_le_mul h1a h1b (by linarith only [hε₁₂_pos]) (by linarith only [h1a])) h54_B.1.2)
  -- (d) Asymmetric `lemma_5_4` on `τ` for `(A, B)` + `logConcave_mid_of_asymm_bounds`.
  have hτ_AB2 : (12 / 100 : ℝ) ≤ prob τ (fun T => (T ∩ A).card + (T ∩ B).card = 2) := by
    rw [prob_truncation_projection_eq_cond U 3 (fun T => by
      rw [inter_assoc, inter_eq_right.mpr hA_sub_U, inter_assoc, inter_eq_right.mpr hB_sub_U])]
    have hEq : prob (cond ν fun T => (U ∩ T).card = 3)
        (fun T => (T ∩ A).card + (T ∩ B).card = 2) =
        prob (cond ν fun T => (U ∩ T).card = 3) (fun T => ((A ∪ B) ∩ T).card = 2) := by
      rw [prob_cond_eq_div, prob_cond_eq_div]
      congr 1
      refine prob_congr fun T _ => ?_
      have hc : ((A ∪ B) ∩ T).card = (T ∩ A).card + (T ∩ B).card := by
        rw [union_inter_distrib_right,
          card_union_of_disjoint (hdisj_AB.mono inter_subset_left inter_subset_left),
          inter_comm T A, inter_comm T B]
      rw [hc]
    rw [hEq]; exact hP_AB2_given_U3
  have hτ_AB2_pos : 0 < prob τ (fun T => (T ∩ A).card + (T ∩ B).card = 2) := by
    linarith only [hτ_AB2]
  have h54_τ := lemma_5_4 srNegativelyAssociated srClosedProjection theorem_2_10 srRankSeqLogConcave
    hτ_prob hτ_SR hdisj_AB (n_A := 1) (n_B := 1) hτ_AB2_pos
  let τc := cond τ (fun T => (T ∩ A).card + (T ∩ B).card = 2)
  have hτc_prob : IsProbMeasure τc := isProbMeasure_cond hτ_prob hτ_AB2_pos
  have hLC := cond_count_law_logConcave srClosedProjection srClosedTruncation srRankSeqLogConcave
    hτ_prob hτ_SR hdisj_AB hτ_AB2_pos 2
  let s : ℕ → ℝ := fun k => prob τc (fun T => (T ∩ A).card = k)
  have hs_ge1 : (43 / 1000 : ℝ) ≤ s 1 + s 2 := by
    have heq : s 1 + s 2 = prob τc (fun T => 1 ≤ (T ∩ A).card) := by
      have h12 := prob_or_of_disjoint (μ := τc)
        (P := fun T => (T ∩ A).card = 1) (Q := fun T => (T ∩ A).card = 2) (fun T ⟨h1, h2⟩ => by omega)
      rw [← h12]
      refine prob_congr fun T hT => ?_
      have h2 : (T ∩ A).card + (T ∩ B).card = 2 := by
        by_contra hne; apply hT; dsimp only [τc, cond]; rw [ite_eq_right]; exact fun h => absurd h hne
      omega
    rw [heq]
    exact le_trans (by norm_num)
      (le_trans (mul_le_mul hτ_A_ge1 hτ_B_le1 (by norm_num) (by linarith only [hτ_A_ge1])) h54_τ.1.2)
  have hs_le1 : (478 / 1000 : ℝ) * ε₁₂ ≤ s 0 + s 1 := by
    have heq : s 0 + s 1 = prob τc (fun T => (T ∩ A).card ≤ 1) := by
      have h01 := prob_or_of_disjoint (μ := τc)
        (P := fun T => (T ∩ A).card = 0) (Q := fun T => (T ∩ A).card = 1) (fun T ⟨h0, h1⟩ => by omega)
      rw [← h01]; exact prob_congr fun T _ => by omega
    rw [heq]
    exact le_trans (by linarith only [hε₁₂_pos])
      (le_trans (mul_le_mul hτ_A_le1 hτ_B_ge1 (by linarith only [hε₁₂_pos]) (by linarith only [hτ_A_le1]))
        h54_τ.2.2)
  have hτ_A1_given_AB2 : (47 / 100 : ℝ) * ε₁₂ ≤ s 1 := by
    have hmid := logConcave_mid_of_asymm_bounds (s0 := s 0) (s1 := s 1) (s2 := s 2)
      (α := 43 / 1000) (β := (478 / 1000 : ℝ) * ε₁₂)
      (prob_nonneg hτc_prob _)
      (by simpa [s] using hLC.1 1 (by omega) (by omega))
      (by norm_num) (by linarith only [hε₁₂_pos]) hs_ge1 hs_le1
    have hden_pos : (0 : ℝ) < 43 / 1000 + (478 / 1000 : ℝ) * ε₁₂ := by linarith only [hε₁₂_pos]
    have hrat : (47 / 100 : ℝ) * ε₁₂ ≤
        (43 / 1000 : ℝ) * ((478 / 1000 : ℝ) * ε₁₂) / ((43 / 1000 : ℝ) + (478 / 1000 : ℝ) * ε₁₂) := by
      rw [le_div_iff₀ hden_pos]; nlinarith only [hε₁₂_pos, hε₁₂]
    linarith only [hmid, hrat]
  -- (e) Multiply the chain.
  have hτ_joint : prob τ (fun T => (T ∩ A).card = 1 ∧ (T ∩ A).card + (T ∩ B).card = 2) =
      prob (cond ν fun T => (U ∩ T).card = 3)
        (fun T => (A ∩ T).card = 1 ∧ (B ∩ T).card = 1 ∧ (Vset ∩ T).card = 1) := by
    rw [prob_truncation_projection_eq_cond U 3 (fun T => by
      rw [inter_assoc, inter_eq_right.mpr hA_sub_U, inter_assoc, inter_eq_right.mpr hB_sub_U]),
      prob_cond_eq_div, prob_cond_eq_div]
    congr 1; exact prob_congr fun T _ => by rw [hcard_U, inter_comm T A, inter_comm T B]; omega
  have h1 : prob ν (fun T => (A ∩ T).card = 1 ∧ (B ∩ T).card = 1 ∧ (Vset ∩ T).card = 1) =
      prob ν (fun T => (U ∩ T).card = 3) *
        prob (cond ν fun T => (U ∩ T).card = 3)
          (fun T => (A ∩ T).card = 1 ∧ (B ∩ T).card = 1 ∧ (Vset ∩ T).card = 1) := by
    rw [prob_cond_eq_div, mul_div_cancel₀ _ (ne_of_gt hP_U3_pos)]
    exact prob_congr fun T _ => by rw [hcard_U]; omega
  have h2 : prob (cond ν fun T => (U ∩ T).card = 3)
      (fun T => (A ∩ T).card = 1 ∧ (B ∩ T).card = 1 ∧ (Vset ∩ T).card = 1) =
      prob τ (fun T => (T ∩ A).card + (T ∩ B).card = 2) * s 1 := by
    dsimp only [s, τc]
    rw [← hτ_joint, prob_cond_eq_div, mul_div_cancel₀ _ (ne_of_gt hτ_AB2_pos)]
  rw [h1, h2]
  have hprod2 := mul_le_mul hτ_AB2 hτ_A1_given_AB2 (by linarith only [hε₁₂_pos]) (by linarith only [hτ_AB2])
  have hprod3 := mul_le_mul hP_U3 hprod2 (by positivity) (by linarith only [hP_U3, hε₁₂_pos])
  linarith only [hprod3]

end MetricTSP.TwoOneOne

end -- public section
