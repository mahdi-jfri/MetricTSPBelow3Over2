module

public import MetricTSP.TwoOneOne.Defs

import MetricTSP.TwoOneOne.SRCond
import MetricTSP.TwoOneOne.ExpBounds
import MetricTSP.TwoOneOne.HoeffdingBounds
import MetricTSP.TwoOneOne.Lemma521
import MetricTSP.Hierarchy.Basic
import MetricTSP.Prelim.BernoulliSums
import MetricTSP.Gurvits.UpDownTruncation
import MetricTSP.Gurvits.CondCount
import MetricTSP.MaxFlow.SRBounds
import MetricTSP.Cited.Proofs.Hurwitz
import MetricTSP.Cited.Proofs.StronglyRayleigh
import MetricTSP.Cited.Proofs.RankSeq
import MetricTSP.Cited.Proofs.MaxEntropy
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Lemma 5.22 (`lem:x_e>=1/2+eps_1/2`)

Formalization of **Lemma 5.22** (`lem:x_e>=1/2+eps_1/2`, `probabilistic.tex:339–341`, proof in
`probabilistic-app.tex:67–107`): if `e = (u, v)` is a top edge bundle with `x_e ≥ 1/2 + ε_{1/2}`,
`0 < ε_{1/2} ≤ 0.001`, `12 ε_{1/1} ≤ ε_{1/2}`, and `ε_η ≤ ε_{1/2}^2`, then `e` is 2-1-1 happy
with respect to `u` with probability at least `0.006 ε_{1/2}^2`.

Departure from the paper:
1. At `probabilistic-app.tex:91`, the paper claims `P_ν[B_T + V_T ≤ 2] ≥ 1.75 ε_{1/2}` by Markov's
   inequality assuming `B_T + V_T ≥ 2` almost surely, which fails because `B_T + V_T` can be `0` or
   `1`. We replace that step with Hoeffding's Theorem 2.15 (`bs_prob_le_two_of_mean_le`), giving
   `P_ν[B_T + V_T ≤ 2] ≥ 1.74 ε_{1/2}`.
2. At `probabilistic-app.tex:105`, the paper's final line computes `0.09 * 0.12 * 1 * 0.5 = 0.0054`,
   which falls short of the stated `0.006 ε_{1/2}^2`. Tightening `P_ν[A_T + B_T + V_T = 3]` via
   Hoeffding's Theorem 2.15 (`bs_prob_eq_two_of_mean_mem`) to `1.74 ε_{1/2}` yields
   `0.5 * 1.74 * 0.12 * 0.099 = 0.0103 > 0.006`, proving the exact printed statement
   `0.006 ε_{1/2}^2`. See `corrections/paper.md`, "Lemma 5.22, the bound from Markov's inequality".
-/

public section

namespace MetricTSP

open Finset TwoOneOne

/-! ### Abstract SR core of Lemma 5.22 -/

private lemma lemma_5_22_core {ι : Type} [Fintype ι] [DecidableEq ι]
    {ν : Finset ι → ℝ} (hprob : IsProbMeasure ν) (hSR : IsStronglyRayleigh ν)
    {A B Vset : Finset ι}
    (hdisj_AB : Disjoint A B) (hdisj_AV : Disjoint A Vset) (hdisj_BV : Disjoint B Vset)
    {ε₁₂ : ℝ} (hε₁₂_pos : 0 < ε₁₂) (hε₁₂ : ε₁₂ ≤ 1 / 1000)
    (hAB_ge1 : ∀ T, ν T ≠ 0 → 1 ≤ ((A ∪ B) ∩ T).card)
    (hEA : (1 / 2 : ℝ) ≤ expect ν (fun T => ((A ∩ T).card : ℝ)) ∧
      expect ν (fun T => ((A ∩ T).card : ℝ)) ≤ 3 / 2)
    (hEB : (1 / 2 : ℝ) ≤ expect ν (fun T => ((B ∩ T).card : ℝ)) ∧
      expect ν (fun T => ((B ∩ T).card : ℝ)) ≤ 3 / 2)
    (hEV : (995 / 1000 : ℝ) ≤ expect ν (fun T => ((Vset ∩ T).card : ℝ)) ∧
      expect ν (fun T => ((Vset ∩ T).card : ℝ)) ≤ 3 / 2)
    (hEAB : (1995 / 1000 : ℝ) ≤ expect ν (fun T => (((A ∪ B) ∩ T).card : ℝ)) ∧
      expect ν (fun T => (((A ∪ B) ∩ T).card : ℝ)) ≤ 5 / 2)
    (hEBV : (199 / 100 : ℝ) ≤ expect ν (fun T => (((B ∪ Vset) ∩ T).card : ℝ)) ∧
      expect ν (fun T => (((B ∪ Vset) ∩ T).card : ℝ)) ≤ 3 - (1745 / 1000 : ℝ) * ε₁₂)
    (hEAV : (199 / 100 : ℝ) ≤ expect ν (fun T => (((A ∪ Vset) ∩ T).card : ℝ)) ∧
      expect ν (fun T => (((A ∪ Vset) ∩ T).card : ℝ)) ≤ 3 - (1745 / 1000 : ℝ) * ε₁₂)
    (hEU : (299 / 100 : ℝ) ≤ expect ν (fun T => ((((A ∪ B) ∪ Vset) ∩ T).card : ℝ)) ∧
      expect ν (fun T => ((((A ∪ B) ∪ Vset) ∩ T).card : ℝ)) ≤ 4 - (175 / 100 : ℝ) * ε₁₂) :
    (174 / 100 : ℝ) * ε₁₂ * (12 / 100) * ((99 / 1000) * ε₁₂) ≤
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
  -- (a) `P_ν[U_T = 3] ≥ 1.74 ε₁₂` via `bernoulliSum_shift_of_ge` + `bs_prob_eq_two_of_mean_mem`.
  have hP_U3 : (174 / 100 : ℝ) * ε₁₂ ≤ prob ν (fun T => (U ∩ T).card = 3) := by
    obtain ⟨hX, hX_k, hX_law⟩ := sr_card_isBernoulliSum hprob hSR U
    have hU_ge1 : lawProb (rankSeq (projection ν U)) (1 ≤ ·) = 1 := by
      rw [hX_law (1 ≤ ·)]
      have : prob ν (fun T => 1 ≤ (U ∩ T).card) = prob ν (fun _ => True) := by
        refine prob_congr fun T hT => ?_
        have h1 := hAB_ge1 T hT; have hc := hcard_AB_V T
        simp only [iff_true]; omega
      rw [this, prob_true hprob]
    obtain ⟨_, Y, hY, hY_eq, _⟩ := bernoulliSum_shift_of_ge hX hU_ge1
    have h2 := bs_prob_eq_two_of_mean_mem hY (δ := (175 / 100 : ℝ) * ε₁₂)
      (by linarith only [hε₁₂_pos]) (by linarith only [hε₁₂])
      (by push_cast; linarith only [hEU.1]) (by push_cast; linarith only [hEU.2])
    have hY2 : Y 2 = prob ν (fun T => (U ∩ T).card = 3) := by
      rw [← hY_eq 2, hX_k 3]
    rw [hY2] at h2
    nlinarith only [h2, hε₁₂_pos, hε₁₂]
  have hP_U3_pos : 0 < prob ν (fun T => (U ∩ T).card = 3) := by linarith only [hP_U3, hε₁₂_pos]
  -- (b) `P_ν[(A ∪ B)_T = 2 | U_T = 3] ≥ 0.12` via `corollary_5_5_unit` (`k_A = 1, k_B = 0`).
  have hP_AB_ge2 : (63 / 100 : ℝ) ≤ prob ν (fun T => 2 ≤ ((A ∪ B) ∩ T).card) := by
    have h := sr_prob_ge_two_of_ge_one hprob hSR (A ∪ B) (p₀ := 995 / 1000) (by norm_num)
      hAB_ge1 (by linarith only [hEAB.1])
    linarith only [h, exp_neg_995_le]
  have hP_V_ge1 : (63 / 100 : ℝ) ≤ prob ν (fun T => 1 ≤ (Vset ∩ T).card) := by
    obtain ⟨hX, _, hX_law⟩ := sr_card_isBernoulliSum hprob hSR Vset
    rw [← hX_law (1 ≤ ·)]
    linarith only [bs_prob_ge_one hX (p₀ := 995 / 1000) (by norm_num) hEV.1, exp_neg_995_le]
  have hP_AB_le2 : (1 / 4 : ℝ) ≤ prob ν (fun T => ((A ∪ B) ∩ T).card ≤ 2) := by
    have h := markov_card_le_of_ge hprob (A ∪ B) hAB_ge1 (k := 2) (by omega)
    norm_num at h; linarith only [h, hEAB.2]
  have hP_V_le1 : (1 / 4 : ℝ) ≤ prob ν (fun T => (Vset ∩ T).card ≤ 1) := by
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
      hpos (ε₁ := 63 / 100) (ε₂ := 1 / 4) (by norm_num) (by norm_num)
      (by convert hP_AB_ge2 using 1; exact prob_congr fun T _ => by rw [inter_comm])
      (by convert hP_V_ge1 using 1; exact prob_congr fun T _ => by rw [inter_comm])
      (by convert hP_AB_le2 using 1; exact prob_congr fun T _ => by rw [inter_comm])
      (by convert hP_V_le1 using 1; exact prob_congr fun T _ => by rw [inter_comm])).2 (by norm_num)
    have hnum : (12 / 100 : ℝ) ≤
        max (((63 / 100 : ℝ) * (1 / 4)) / 2)
          (((63 / 100 : ℝ) * (1 / 4)) *
            (1 - ((63 / 100 : ℝ) * (1 / 4)) / (1 - 2 * ((63 / 100 : ℝ) * (1 / 4))))) :=
      le_trans (by norm_num) (le_max_right _ _)
    have hcond_eq :
        prob (cond ν fun T => (T ∩ (A ∪ B)).card + (T ∩ Vset).card = (1 + 1) + (0 + 1))
          (fun T => (T ∩ (A ∪ B)).card = 1 + 1) =
        prob (cond ν fun T => (U ∩ T).card = 3) (fun T => ((A ∪ B) ∩ T).card = 2) := by
      rw [prob_cond_eq_div, prob_cond_eq_div]
      congr 1 <;> exact prob_congr fun T _ => by
        rw [inter_comm T (A ∪ B), inter_comm T Vset, hcard_AB_V]
    linarith only [h55, hnum, hcond_eq]
  -- (c) Tail bounds for `A, B, B ∪ Vset, A ∪ Vset` and `lemma_5_4`.
  have hP_A_ge1 : (39 / 100 : ℝ) ≤ prob ν (fun T => 1 ≤ (A ∩ T).card) := by
    obtain ⟨hX, _, hX_law⟩ := sr_card_isBernoulliSum hprob hSR A
    rw [← hX_law (1 ≤ ·)]
    linarith only [bs_prob_ge_one hX (p₀ := 1 / 2) (by norm_num) hEA.1, exp_neg_half_le]
  have hP_B_ge1 : (39 / 100 : ℝ) ≤ prob ν (fun T => 1 ≤ (B ∩ T).card) := by
    obtain ⟨hX, _, hX_law⟩ := sr_card_isBernoulliSum hprob hSR B
    rw [← hX_law (1 ≤ ·)]
    linarith only [bs_prob_ge_one hX (p₀ := 1 / 2) (by norm_num) hEB.1, exp_neg_half_le]
  have hP_A_le1 : (1 / 4 : ℝ) ≤ prob ν (fun T => (A ∩ T).card ≤ 1) := by
    have h := markov_card_le_of_ge hprob A (a := 0) (k := 1) (fun _ _ => Nat.zero_le _) (by omega)
    norm_num at h; linarith only [h, hEA.2]
  have hP_B_le1 : (1 / 4 : ℝ) ≤ prob ν (fun T => (B ∩ T).card ≤ 1) := by
    have h := markov_card_le_of_ge hprob B (a := 0) (k := 1) (fun _ _ => Nat.zero_le _) (by omega)
    norm_num at h; linarith only [h, hEB.2]
  have hP_BV_ge2 : (59 / 100 : ℝ) ≤ prob ν (fun T => 2 ≤ ((B ∪ Vset) ∩ T).card) := by
    obtain ⟨hX, _, hX_law⟩ := sr_card_isBernoulliSum hprob hSR (B ∪ Vset)
    rw [← hX_law (2 ≤ ·)]
    exact bs_prob_ge_two_of_mean_ge_199 hX hEBV.1
  have hP_AV_ge2 : (59 / 100 : ℝ) ≤ prob ν (fun T => 2 ≤ ((A ∪ Vset) ∩ T).card) := by
    obtain ⟨hX, _, hX_law⟩ := sr_card_isBernoulliSum hprob hSR (A ∪ Vset)
    rw [← hX_law (2 ≤ ·)]
    exact bs_prob_ge_two_of_mean_ge_199 hX hEAV.1
  have hP_BV_le2 : (174 / 100 : ℝ) * ε₁₂ ≤ prob ν (fun T => ((B ∪ Vset) ∩ T).card ≤ 2) := by
    obtain ⟨hX, _, hX_law⟩ := sr_card_isBernoulliSum hprob hSR (B ∪ Vset)
    have h := bs_prob_le_two_of_mean_le hX (δ := (1745 / 1000 : ℝ) * ε₁₂)
      (by linarith only [hε₁₂_pos]) (by linarith only [hε₁₂]) hEBV.2
    rw [hX_law (· ≤ 2)] at h
    nlinarith only [h, hε₁₂_pos, hε₁₂]
  have hP_AV_le2 : (174 / 100 : ℝ) * ε₁₂ ≤ prob ν (fun T => ((A ∪ Vset) ∩ T).card ≤ 2) := by
    obtain ⟨hX, _, hX_law⟩ := sr_card_isBernoulliSum hprob hSR (A ∪ Vset)
    have h := bs_prob_le_two_of_mean_le hX (δ := (1745 / 1000 : ℝ) * ε₁₂)
      (by linarith only [hε₁₂_pos]) (by linarith only [hε₁₂]) hEAV.2
    rw [hX_law (· ≤ 2)] at h
    nlinarith only [h, hε₁₂_pos, hε₁₂]
  have h54_A := lemma_5_4 srNegativelyAssociated srClosedProjection theorem_2_10 srRankSeqLogConcave
    hprob hSR hdisj_A_BV (n_A := 1) (n_B := 2)
    (by convert hP_U3_pos using 1; exact prob_congr fun T _ => by rw [inter_comm T A, inter_comm T (B ∪ Vset), hcard_A_BV])
  have h54_B := lemma_5_4 srNegativelyAssociated srClosedProjection theorem_2_10 srRankSeqLogConcave
    hprob hSR hdisj_B_AV (n_A := 1) (n_B := 2)
    (by convert hP_U3_pos using 1; exact prob_congr fun T _ => by rw [inter_comm T B, inter_comm T (A ∪ Vset), hcard_B_AV])
  -- (d) Truncated SR measure `τ = truncation (projection ν U) 3` and `corollary_5_5_one_one`.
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
  have hτ_A_ge1 : (678 / 1000 : ℝ) * ε₁₂ ≤ prob τ (fun T => 1 ≤ (T ∩ A).card) := by
    rw [prob_truncation_projection_eq_cond U 3 (fun T => by rw [inter_assoc, inter_eq_right.mpr hA_sub_U])]
    have hcond : prob (cond ν fun T => (U ∩ T).card = 3) (fun T => 1 ≤ (T ∩ A).card) =
        prob (cond ν fun T => (T ∩ A).card + (T ∩ (B ∪ Vset)).card = 1 + 2)
          (fun T => 1 ≤ (T ∩ A).card) := by
      rw [prob_cond_eq_div, prob_cond_eq_div]
      congr 1 <;> exact prob_congr fun T _ => by rw [inter_comm T A, inter_comm T (B ∪ Vset), hcard_A_BV]
    rw [hcond]
    have h1a : (39 / 100 : ℝ) ≤ prob ν (fun T => 1 ≤ (T ∩ A).card) := by
      convert hP_A_ge1 using 1; exact prob_congr fun T _ => by rw [inter_comm]
    have h1b : (174 / 100 : ℝ) * ε₁₂ ≤ prob ν (fun T => (T ∩ (B ∪ Vset)).card ≤ 2) := by
      convert hP_BV_le2 using 1; exact prob_congr fun T _ => by rw [inter_comm]
    exact le_trans (by linarith only [hε₁₂_pos])
      (le_trans (mul_le_mul h1a h1b (by linarith only [hε₁₂_pos]) (by linarith only [h1a])) h54_A.1.2)
  have hτ_B_ge1 : (678 / 1000 : ℝ) * ε₁₂ ≤ prob τ (fun T => 1 ≤ (T ∩ B).card) := by
    rw [prob_truncation_projection_eq_cond U 3 (fun T => by rw [inter_assoc, inter_eq_right.mpr hB_sub_U])]
    have hcond : prob (cond ν fun T => (U ∩ T).card = 3) (fun T => 1 ≤ (T ∩ B).card) =
        prob (cond ν fun T => (T ∩ B).card + (T ∩ (A ∪ Vset)).card = 1 + 2)
          (fun T => 1 ≤ (T ∩ B).card) := by
      rw [prob_cond_eq_div, prob_cond_eq_div]
      congr 1 <;> exact prob_congr fun T _ => by rw [inter_comm T B, inter_comm T (A ∪ Vset), hcard_B_AV]
    rw [hcond]
    have h1a : (39 / 100 : ℝ) ≤ prob ν (fun T => 1 ≤ (T ∩ B).card) := by
      convert hP_B_ge1 using 1; exact prob_congr fun T _ => by rw [inter_comm]
    have h1b : (174 / 100 : ℝ) * ε₁₂ ≤ prob ν (fun T => (T ∩ (A ∪ Vset)).card ≤ 2) := by
      convert hP_AV_le2 using 1; exact prob_congr fun T _ => by rw [inter_comm]
    exact le_trans (by linarith only [hε₁₂_pos])
      (le_trans (mul_le_mul h1a h1b (by linarith only [hε₁₂_pos]) (by linarith only [h1a])) h54_B.1.2)
  have hτ_A_le1 : (147 / 1000 : ℝ) ≤ prob τ (fun T => (T ∩ A).card ≤ 1) := by
    rw [prob_truncation_projection_eq_cond U 3 (fun T => by rw [inter_assoc, inter_eq_right.mpr hA_sub_U])]
    have hcond : prob (cond ν fun T => (U ∩ T).card = 3) (fun T => (T ∩ A).card ≤ 1) =
        prob (cond ν fun T => (T ∩ A).card + (T ∩ (B ∪ Vset)).card = 1 + 2)
          (fun T => (T ∩ A).card ≤ 1) := by
      rw [prob_cond_eq_div, prob_cond_eq_div]
      congr 1 <;> exact prob_congr fun T _ => by rw [inter_comm T A, inter_comm T (B ∪ Vset), hcard_A_BV]
    rw [hcond]
    have h1a : (1 / 4 : ℝ) ≤ prob ν (fun T => (T ∩ A).card ≤ 1) := by
      convert hP_A_le1 using 1; exact prob_congr fun T _ => by rw [inter_comm]
    have h1b : (59 / 100 : ℝ) ≤ prob ν (fun T => 2 ≤ (T ∩ (B ∪ Vset)).card) := by
      convert hP_BV_ge2 using 1; exact prob_congr fun T _ => by rw [inter_comm]
    exact le_trans (by norm_num)
      (le_trans (mul_le_mul h1a h1b (by norm_num) (by linarith only [h1a])) h54_A.2.2)
  have hτ_B_le1 : (147 / 1000 : ℝ) ≤ prob τ (fun T => (T ∩ B).card ≤ 1) := by
    rw [prob_truncation_projection_eq_cond U 3 (fun T => by rw [inter_assoc, inter_eq_right.mpr hB_sub_U])]
    have hcond : prob (cond ν fun T => (U ∩ T).card = 3) (fun T => (T ∩ B).card ≤ 1) =
        prob (cond ν fun T => (T ∩ B).card + (T ∩ (A ∪ Vset)).card = 1 + 2)
          (fun T => (T ∩ B).card ≤ 1) := by
      rw [prob_cond_eq_div, prob_cond_eq_div]
      congr 1 <;> exact prob_congr fun T _ => by rw [inter_comm T B, inter_comm T (A ∪ Vset), hcard_B_AV]
    rw [hcond]
    have h1a : (1 / 4 : ℝ) ≤ prob ν (fun T => (T ∩ B).card ≤ 1) := by
      convert hP_B_le1 using 1; exact prob_congr fun T _ => by rw [inter_comm]
    have h1b : (59 / 100 : ℝ) ≤ prob ν (fun T => 2 ≤ (T ∩ (A ∪ Vset)).card) := by
      convert hP_AV_ge2 using 1; exact prob_congr fun T _ => by rw [inter_comm]
    exact le_trans (by norm_num)
      (le_trans (mul_le_mul h1a h1b (by norm_num) (by linarith only [h1a])) h54_B.2.2)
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
  have hτ_A1_given_AB2 : (99 / 1000 : ℝ) * ε₁₂ ≤
      prob (cond τ fun T => (T ∩ A).card + (T ∩ B).card = 2) (fun T => (T ∩ A).card = 1) := by
    set e55 : ℝ := (678 / 1000 : ℝ) * ε₁₂ * (147 / 1000) with he55
    have h55 := (corollary_5_5_one_one srNegativelyAssociated srClosedProjection srClosedTruncation
      theorem_2_10 srRankSeqLogConcave hτ_prob hτ_SR hdisj_AB hτ_AB2_pos
      (ε₁ := (678 / 1000 : ℝ) * ε₁₂) (ε₂ := 147 / 1000) (by linarith only [hε₁₂_pos]) (by norm_num)
      hτ_A_ge1 hτ_B_ge1 hτ_A_le1 hτ_B_le1).2 (by linarith only [hε₁₂, he55])
    have h12e : (99 / 100 : ℝ) ≤ 1 - 2 * e55 := by linarith only [hε₁₂, he55]
    have he_small : e55 ≤ 1 / 1000 := by linarith only [hε₁₂, he55]
    have hfrac : e55 / (1 - 2 * e55) ≤ 2 / 1000 := by
      rw [div_le_iff₀ (by linarith only [h12e])]; linarith only [h12e, he_small]
    have hlow : (99 / 1000 : ℝ) * ε₁₂ ≤ e55 * (1 - e55 / (1 - 2 * e55)) := by
      nlinarith only [hε₁₂_pos, hfrac, he55]
    exact le_trans hlow (le_trans (le_max_right _ _) h55)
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
      prob τ (fun T => (T ∩ A).card + (T ∩ B).card = 2) *
        prob (cond τ fun T => (T ∩ A).card + (T ∩ B).card = 2) (fun T => (T ∩ A).card = 1) := by
    rw [← hτ_joint, prob_cond_eq_div, mul_div_cancel₀ _ (ne_of_gt hτ_AB2_pos)]
  rw [h1, h2]
  have hprod2 := mul_le_mul hτ_AB2 hτ_A1_given_AB2 (by linarith only [hε₁₂_pos]) (by linarith only [hτ_AB2])
  have hprod3 := mul_le_mul hP_U3 hprod2 (by positivity) (by linarith only [hP_U3, hε₁₂_pos])
  linarith only [hprod3]

/-! ### Helper: bundle sub-expectation under `eB_T = 1` conditioning -/

/-- If `(eB ∩ T).card ≤ 1` a.s. under a probability measure `μ₂` with `0 < P[eB_T = 1]`, then for
any `S ⊆ eB`, `E_{μ₂}[S_T | eB_T = 1] = E_{μ₂}[S_T] / E_{μ₂}[eB_T]`. -/
private lemma expect_sub_bundle_cond_eq_div {ι : Type} [Fintype ι] [DecidableEq ι]
    {μ₂ : Finset ι → ℝ} (_hprob : IsProbMeasure μ₂) {eB S : Finset ι}
    (hS : S ⊆ eB) (hle1 : ∀ T, μ₂ T ≠ 0 → (eB ∩ T).card ≤ 1)
    (_hpos : 0 < prob μ₂ (fun T => (eB ∩ T).card = 1)) :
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

/-! ### Lemma 5.22 (`lem:x_e>=1/2+eps_1/2`) -/

/-- Symmetric balanced-partition version of Lemma 5.22 (`lem:x_e>=1/2+eps_1/2`). -/
theorem lemma_5_22_of_balanced {V : Type} [Fintype V] [DecidableEq V]
    {x₀ : Sym2 V → ℝ} {u₀ v₀ : V} {ε_η ε₁₁ ε₁₂ : ℝ}
    {H : Hierarchy x₀ u₀ v₀ ε_η} {μ : Finset (Sym2 V) → ℝ}
    {u v : Finset V} {A B C : Finset (Sym2 V)}
    (hx₀ : IsHeldKarpFeasible x₀)
    (hμ : IsMaxEntropyDist H.E x₀ μ)
    (hε₁₂_pos : 0 < ε₁₂) (hε₁₂ : ε₁₂ ≤ 1 / 1000)
    (_hε₁₁_nn : 0 ≤ ε₁₁) (hε₁₁ : 12 * ε₁₁ ≤ ε₁₂)
    (_hε_η_nn : 0 ≤ ε_η) (hε_η : ε_η ≤ ε₁₂ ^ 2)
    (hu : u ∈ H.cuts) (hv : v ∈ H.cuts) (huv : Disjoint u v)
    (hpart : IsBalancedCutPartition H ε₁₁ u A B C)
    (hxe : 1 / 2 + ε₁₂ ≤ H.bundleWeight (H.topBundle u v)) :
    (6 / 1000 : ℝ) * ε₁₂ ^ 2 ≤ prob211Happy H μ A B C u v := by
  have hE : ∀ e ∈ H.E, ¬ e.IsDiag := fun _ he => H.mem_E_not_isDiag he
  have hSR_μ : IsStronglyRayleigh μ := maxEntropyIsSR V H.E x₀ μ hE hμ
  have hη_small : ε_η ≤ ε₁₂ / 1000 := by nlinarith only [hε₁₂_pos, hε₁₂, hε_η]
  let eB : Finset (Sym2 V) := H.topBundle u v
  let A' : Finset (Sym2 V) := A \ eB
  let B' : Finset (Sym2 V) := B \ eB
  let Vset : Finset (Sym2 V) := cut H.E v \ eB
  let eBA : Finset (Sym2 V) := A ∩ eB
  let eBB : Finset (Sym2 V) := B ∩ eB
  have heB_eq : eB = cut H.E u ∩ cut H.E v :=
    (cut_inter_cut_eq_edgesBetween_of_disjoint H.E huv).symm
  have heB_sub_u : eB ⊆ cut H.E u := heB_eq ▸ inter_subset_left
  have heB_sub_v : eB ⊆ cut H.E v := heB_eq ▸ inter_subset_right
  have hA_sub_E : A ⊆ H.E := hpart.A_subset.trans (cut_subset H.E u)
  have hB_sub_E : B ⊆ H.E := hpart.B_subset.trans (cut_subset H.E u)
  have hC_sub_E : C ⊆ H.E := hpart.C_subset.trans (cut_subset H.E u)
  have hV_sub_E : Vset ⊆ H.E := sdiff_subset.trans (cut_subset H.E v)
  have heB_sub_E : eB ⊆ H.E := heB_sub_u.trans (cut_subset H.E u)
  -- Disjointness facts.
  have hdisj_AV : Disjoint A Vset := by
    rw [Finset.disjoint_left]; intro e heA heV
    exact (mem_sdiff.mp heV).2 (heB_eq ▸ mem_inter.mpr ⟨hpart.A_subset heA, (mem_sdiff.mp heV).1⟩)
  have hdisj_BV : Disjoint B Vset := by
    rw [Finset.disjoint_left]; intro e heB' heV
    exact (mem_sdiff.mp heV).2 (heB_eq ▸ mem_inter.mpr ⟨hpart.B_subset heB', (mem_sdiff.mp heV).1⟩)
  have hdisj_CV : Disjoint C Vset := by
    rw [Finset.disjoint_left]; intro e heC heV
    exact (mem_sdiff.mp heV).2 (heB_eq ▸ mem_inter.mpr ⟨hpart.C_subset heC, (mem_sdiff.mp heV).1⟩)
  have hdisj_cut_u_uv : Disjoint (cut H.E u) (edgesIn H.E u ∪ edgesIn H.E v) :=
    Finset.disjoint_union_right.mpr
      ⟨disjoint_cut_edgesIn_self H.E u, disjoint_cut_edgesIn_of_disjoint H.E huv⟩
  have hdisj_cut_v_uv : Disjoint (cut H.E v) (edgesIn H.E u ∪ edgesIn H.E v) :=
    Finset.disjoint_union_right.mpr
      ⟨disjoint_cut_edgesIn_of_disjoint H.E huv.symm, disjoint_cut_edgesIn_self H.E v⟩
  have hdisj_A'_euv : Disjoint A' (edgesIn H.E (u ∪ v)) := by
    rw [edgesIn_union_of_disjoint H.E huv]
    exact Finset.disjoint_union_right.mpr
      ⟨hdisj_cut_u_uv.mono_left (sdiff_subset.trans hpart.A_subset), disjoint_sdiff_self_left⟩
  have hdisj_B'_euv : Disjoint B' (edgesIn H.E (u ∪ v)) := by
    rw [edgesIn_union_of_disjoint H.E huv]
    exact Finset.disjoint_union_right.mpr
      ⟨hdisj_cut_u_uv.mono_left (sdiff_subset.trans hpart.B_subset), disjoint_sdiff_self_left⟩
  have hdisj_V_euv : Disjoint Vset (edgesIn H.E (u ∪ v)) := by
    rw [edgesIn_union_of_disjoint H.E huv]
    exact Finset.disjoint_union_right.mpr
      ⟨hdisj_cut_v_uv.mono_left sdiff_subset, disjoint_sdiff_self_left⟩
  -- LP weight bounds.
  have hx_nonneg : ∀ e, 0 ≤ x₀ e := fun e => hx₀.2.2.1 e
  have hcut_u_le : ∑ e ∈ cut H.E u, x₀ e ≤ 2 + ε_η := H.nearMinCut u hu
  have hcut_v_ge : 2 ≤ ∑ e ∈ cut H.E v, x₀ e := H.two_le_cut_of_isHeldKarpFeasible hx₀ hv
  have hcut_v_le : ∑ e ∈ cut H.E v, x₀ e ≤ 2 + ε_η := H.nearMinCut v hv
  have hxe_ge : 1 / 2 + ε₁₂ ≤ ∑ e ∈ eB, x₀ e := hxe
  have hxe_le : ∑ e ∈ eB, x₀ e ≤ 1 + ε_η := by
    have huv_ne : (u ∪ v).Nonempty := (H.nonempty u hu).mono subset_union_left
    have hu0_uv : u₀ ∉ u ∪ v := fun h =>
      (mem_union.mp h).elim (H.u₀_not_mem u hu) (H.u₀_not_mem v hv)
    have hv0_uv : v₀ ∉ u ∪ v := fun h =>
      (mem_union.mp h).elim (H.v₀_not_mem u hu) (H.v₀_not_mem v hv)
    have hhk_uv : 2 ≤ ∑ e ∈ cut H.E (u ∪ v), x₀ e :=
      (weightedGraphOfHeldKarp x₀ u₀ v₀ hx₀).two_le_cut' huv_ne hu0_uv hv0_uv
    have hcut_uv_sum : (∑ e ∈ cut H.E (u ∪ v), x₀ e) + 2 * (∑ e ∈ eB, x₀ e) =
        (∑ e ∈ cut H.E u, x₀ e) + ∑ e ∈ cut H.E v, x₀ e := by
      have hdisj_uv_cuts : Disjoint (cut H.E u \ eB) (cut H.E v \ eB) := by
        rw [Finset.disjoint_left]; intro e h1 h2
        exact (mem_sdiff.mp h1).2 (heB_eq ▸ mem_inter.mpr ⟨(mem_sdiff.mp h1).1, (mem_sdiff.mp h2).1⟩)
      have hcov_uv : cut H.E (u ∪ v) = (cut H.E u \ eB) ∪ (cut H.E v \ eB) := by
        ext e; induction e using Sym2.ind with
        | _ a b =>
          simp only [mem_union, mem_sdiff, mem_cut, heB_eq, mem_inter, mem_union]
          constructor
          · rintro ⟨he, (⟨ha | ha, hb⟩ | ⟨hb | hb, ha⟩)⟩
            · exact Or.inl ⟨⟨he, Or.inl ⟨ha, fun h => hb (Or.inl h)⟩⟩,
                fun h => absurd (Finset.disjoint_left.mp huv ha) (by
                  rcases h.2.2 with ⟨h1, _⟩ | ⟨h2, _⟩
                  · exact not_not.mpr h1
                  · exact absurd (Or.inr h2) hb)⟩
            · exact Or.inr ⟨⟨he, Or.inl ⟨ha, fun h => hb (Or.inr h)⟩⟩,
                fun h => absurd (Finset.disjoint_right.mp huv ha) (by
                  rcases h.1.2 with ⟨h1, _⟩ | ⟨h2, _⟩
                  · exact not_not.mpr h1
                  · exact absurd (Or.inl h2) hb)⟩
            · exact Or.inl ⟨⟨he, Or.inr ⟨hb, fun h => ha (Or.inl h)⟩⟩,
                fun h => absurd (Finset.disjoint_left.mp huv hb) (by
                  rcases h.2.2 with ⟨h1, _⟩ | ⟨h2, _⟩
                  · exact absurd (Or.inr h1) ha
                  · exact not_not.mpr h2)⟩
            · exact Or.inr ⟨⟨he, Or.inr ⟨hb, fun h => ha (Or.inr h)⟩⟩,
                fun h => absurd (Finset.disjoint_right.mp huv hb) (by
                  rcases h.1.2 with ⟨h1, _⟩ | ⟨h2, _⟩
                  · exact absurd (Or.inl h1) ha
                  · exact not_not.mpr h2)⟩
          · rintro (⟨⟨he, (⟨ha, hb⟩ | ⟨hb, ha⟩)⟩, hnot⟩ | ⟨⟨he, (⟨ha, hb⟩ | ⟨hb, ha⟩)⟩, hnot⟩)
            · refine ⟨he, Or.inl ⟨Or.inl ha, fun h => ?_⟩⟩
              rcases h with h | h; exact hb h
              exact hnot ⟨⟨he, Or.inl ⟨ha, hb⟩⟩, ⟨he, Or.inr ⟨h, Finset.disjoint_left.mp huv ha⟩⟩⟩
            · refine ⟨he, Or.inr ⟨Or.inl hb, fun h => ?_⟩⟩
              rcases h with h | h; exact ha h
              exact hnot ⟨⟨he, Or.inr ⟨hb, ha⟩⟩, ⟨he, Or.inl ⟨h, Finset.disjoint_left.mp huv hb⟩⟩⟩
            · refine ⟨he, Or.inl ⟨Or.inr ha, fun h => ?_⟩⟩
              rcases h with h | h
              · exact hnot ⟨⟨he, Or.inr ⟨h, Finset.disjoint_right.mp huv ha⟩⟩, ⟨he, Or.inl ⟨ha, hb⟩⟩⟩
              · exact hb h
            · refine ⟨he, Or.inr ⟨Or.inr hb, fun h => ?_⟩⟩
              rcases h with h | h
              · exact hnot ⟨⟨he, Or.inl ⟨h, Finset.disjoint_right.mp huv hb⟩⟩, ⟨he, Or.inr ⟨hb, ha⟩⟩⟩
              · exact ha h
      have hu_split : (∑ e ∈ cut H.E u \ eB, x₀ e) + ∑ e ∈ eB, x₀ e = ∑ e ∈ cut H.E u, x₀ e := by
        rw [← sum_union disjoint_sdiff_self_left, sdiff_union_of_subset heB_sub_u]
      have hv_split : (∑ e ∈ cut H.E v \ eB, x₀ e) + ∑ e ∈ eB, x₀ e = ∑ e ∈ cut H.E v, x₀ e := by
        rw [← sum_union disjoint_sdiff_self_left, sdiff_union_of_subset heB_sub_v]
      rw [hcov_uv, sum_union hdisj_uv_cuts]; linarith only [hu_split, hv_split]
    linarith only [hhk_uv, hcut_uv_sum, hcut_u_le, hcut_v_le]
  have hA_ge : 1 - ε₁₁ ≤ ∑ e ∈ A, x₀ e := hpart.weight_A_ge
  have hB_ge : 1 - ε₁₁ ≤ ∑ e ∈ B, x₀ e := hpart.weight_B_ge
  have hAC_le : (∑ e ∈ A, x₀ e) + ∑ e ∈ C, x₀ e ≤ 1 + ε₁₁ + ε_η := hpart.weight_A_add_C_le hu
  have hBC_le : (∑ e ∈ B, x₀ e) + ∑ e ∈ C, x₀ e ≤ 1 + ε₁₁ + ε_η := hpart.weight_B_add_C_le hu
  have hC_le : ∑ e ∈ C, x₀ e ≤ 2 * ε₁₁ + ε_η := hpart.weight_C_le hu
  have hV_w : ∑ e ∈ Vset, x₀ e = (∑ e ∈ cut H.E v, x₀ e) - ∑ e ∈ eB, x₀ e := by
    have h : (∑ e ∈ cut H.E v \ eB, x₀ e) + ∑ e ∈ eB, x₀ e = ∑ e ∈ cut H.E v, x₀ e := by
      rw [← sum_union disjoint_sdiff_self_left, sdiff_union_of_subset heB_sub_v]
    linarith only [h]
  -- Step 1: Condition `μ` on `{u, v are trees}` to get `μ₁`.
  let μ₁ := cond μ fun T => IsTreeOn H.E u T ∧ IsTreeOn H.E v T
  obtain ⟨hP1_ge, hTree1, hSR1, hExp1_raw⟩ :=
    sr_cond_two_trees H hx₀ hμ.1 hμ.2.1 hSR_μ hu hv huv (by linarith only [hη_small, hε₁₂])
  have hExp1 : ∀ F : Finset (Sym2 V), F ⊆ H.E → Disjoint F (edgesIn H.E u ∪ edgesIn H.E v) →
      (∑ e ∈ F, x₀ e) - ε_η ≤ expect μ₁ (fun T => ((F ∩ T).card : ℝ)) ∧
        expect μ₁ (fun T => ((F ∩ T).card : ℝ)) ≤ ∑ e ∈ F, x₀ e := fun F hFE hFuv => by
    have h := hExp1_raw F hFuv
    rw [expect_card_inter_of_hasMarginals hμ.2.1 hFE] at h; exact h
  have hP1_pos : 0 < prob μ (fun T => IsTreeOn H.E u T ∧ IsTreeOn H.E v T) := by
    linarith only [hP1_ge, hη_small, hε₁₂]
  -- Step 2: Condition `μ₁` on `C_T = 0` to get `μ₂`.
  let μ₂ := cond μ₁ fun T => (C ∩ T).card = 0
  have hExp1_C : expect μ₁ (fun T => ((C ∩ T).card : ℝ)) ≤ ∑ e ∈ C, x₀ e :=
    (hExp1 C hC_sub_E (hdisj_cut_u_uv.mono_left hpart.C_subset)).2
  have hP2_ge : 1 - (∑ e ∈ C, x₀ e) ≤ prob μ₁ (fun T => (C ∩ T).card = 0) := by
    linarith only [one_sub_expect_le_prob_card_zero hTree1.1 C, hExp1_C]
  have hP2_pos : 0 < prob μ₁ (fun T => (C ∩ T).card = 0) := by
    linarith only [hP2_ge, hC_le, hε₁₁, hη_small, hε₁₂]
  have hTree2 : IsSpanningTreeDist H.E μ₂ := isSpanningTreeDist_cond hTree1 hP2_pos
  have hSR2 : IsStronglyRayleigh μ₂ := (sr_cond_card_zero_spanningTree hTree1 hSR1 C hP2_pos).2
  have hμ₂_supp : ∀ T, μ₂ T ≠ 0 →
      IsSpanningTree H.E T ∧ IsTreeOn H.E u T ∧ IsTreeOn H.E v T ∧ (C ∩ T).card = 0 := by
    intro T hT
    have hC0 : (C ∩ T).card = 0 := by
      by_contra hne; apply hT; dsimp only [μ₂, cond]; rw [ite_eq_right]; exact fun h => absurd h hne
    have hμ₁_ne : μ₁ T ≠ 0 := fun hz => hT (by simp [μ₂, cond, hz])
    have hT0 : IsTreeOn H.E u T ∧ IsTreeOn H.E v T := by
      by_contra h; apply hμ₁_ne; simp [μ₁, cond, h]
    exact ⟨hTree2.2 T hT, hT0.1, hT0.2, hC0⟩
  have hExp2 : ∀ F : Finset (Sym2 V), F ⊆ H.E → Disjoint F C →
      Disjoint F (edgesIn H.E u ∪ edgesIn H.E v) →
      (∑ e ∈ F, x₀ e) - ε_η ≤ expect μ₂ (fun T => ((F ∩ T).card : ℝ)) ∧
        expect μ₂ (fun T => ((F ∩ T).card : ℝ)) ≤ (∑ e ∈ F, x₀ e) + ∑ e ∈ C, x₀ e := by
    intro F hFE hFC hFuv
    have h1 := hExp1 F hFE hFuv
    have h2 := cond_card_zero_expect_bounds hE hTree1 hSR1 hFC.symm hP2_pos
    exact ⟨by linarith only [h1.1, h2.1], by linarith only [h1.2, h2.2, hExp1_C]⟩
  -- Under `μ₂`, `eB_T ≤ 1` a.s., `IsTreeOn (u ∪ v) T ↔ eB_T = 1`, and `eB_T = (eBA)_T + (eBB)_T`.
  have hμ₂_eB_le1 : ∀ T, μ₂ T ≠ 0 → (eB ∩ T).card ≤ 1 := fun T hT => by
    rcases hμ₂_supp T hT with ⟨hsp, huT, hvT, _⟩
    exact (bundle_card_le_one_and_isTreeOn_union_iff hE hsp (H.nonempty u hu) (H.nonempty v hv)
      huv huT hvT).1
  have hμ₂_uv_iff : ∀ T, μ₂ T ≠ 0 → (IsTreeOn H.E (u ∪ v) T ↔ (eB ∩ T).card = 1) := fun T hT => by
    rcases hμ₂_supp T hT with ⟨hsp, huT, hvT, _⟩
    exact (bundle_card_le_one_and_isTreeOn_union_iff hE hsp (H.nonempty u hu) (H.nonempty v hv)
      huv huT hvT).2
  have heB_sdiff_C_eq : eB \ C = eBA ∪ eBB := by
    ext e; simp only [eBA, eBB, mem_sdiff, mem_union, mem_inter]
    constructor
    · rintro ⟨he, hnotC⟩
      have hu_e : e ∈ cut H.E u := heB_sub_u he
      rw [← hpart.union_eq, mem_union, mem_union] at hu_e
      rcases hu_e with (hA | hB) | hC
      · exact Or.inl ⟨hA, he⟩
      · exact Or.inr ⟨hB, he⟩
      · exact absurd hC hnotC
    · rintro (⟨hA, he⟩ | ⟨hB, he⟩)
      · exact ⟨he, Finset.disjoint_left.mp hpart.disjoint_AC hA⟩
      · exact ⟨he, Finset.disjoint_left.mp hpart.disjoint_BC hB⟩
  have hExp2_eB_eq : expect μ₂ (fun T => ((eB ∩ T).card : ℝ)) =
      expect μ₂ (fun T => ((eBA ∩ T).card : ℝ)) + expect μ₂ (fun T => ((eBB ∩ T).card : ℝ)) := by
    have h1 : expect μ₂ (fun T => ((eB ∩ T).card : ℝ)) =
        expect μ₂ (fun T => (((eB \ C) ∩ T).card : ℝ)) := by
      unfold expect
      refine sum_congr rfl fun T _ => ?_
      by_cases h0 : μ₂ T = 0
      · simp [h0]
      · have hC0 := (hμ₂_supp T h0).2.2.2
        have heBC0 : ((eB ∩ C) ∩ T).card = 0 :=
          Nat.eq_zero_of_le_zero (hC0 ▸ card_le_card (inter_subset_inter_right inter_subset_right))
        have hcov : (eB \ C) ∪ (eB ∩ C) = eB := sdiff_union_inter eB C
        have hcard : (eB ∩ T).card = ((eB \ C) ∩ T).card := by
          conv_lhs => rw [← hcov]
          rw [union_inter_distrib_right,
            card_union_of_disjoint ((disjoint_sdiff_inter eB C).mono inter_subset_left inter_subset_left),
            heBC0, add_zero]
        dsimp only; rw [hcard]
    rw [h1, heB_sdiff_C_eq,
      expect_card_inter_union_of_disjoint μ₂ (hpart.disjoint_AB.mono inter_subset_left inter_subset_left)]
  have hExp2_eB_ge : (∑ e ∈ eB, x₀ e) - (∑ e ∈ C, x₀ e) - ε_η ≤
      expect μ₂ (fun T => ((eB ∩ T).card : ℝ)) := by
    have h1 : expect μ₂ (fun T => ((eB ∩ T).card : ℝ)) =
        expect μ₂ (fun T => (((eB \ C) ∩ T).card : ℝ)) := by
      rw [hExp2_eB_eq, heB_sdiff_C_eq,
        expect_card_inter_union_of_disjoint μ₂ (hpart.disjoint_AB.mono inter_subset_left inter_subset_left)]
    have h2 := (hExp2 (eB \ C) (sdiff_subset.trans heB_sub_E) disjoint_sdiff_self_left
      (hdisj_cut_u_uv.mono_left (sdiff_subset.trans heB_sub_u))).1
    have hw : (∑ e ∈ eB, x₀ e) - ∑ e ∈ C, x₀ e ≤ ∑ e ∈ eB \ C, x₀ e := by
      have hsp : (∑ e ∈ eB \ C, x₀ e) + ∑ e ∈ eB ∩ C, x₀ e = ∑ e ∈ eB, x₀ e := by
        rw [← sum_union (disjoint_sdiff_inter eB C), sdiff_union_inter]
      have hle : ∑ e ∈ eB ∩ C, x₀ e ≤ ∑ e ∈ C, x₀ e :=
        sum_le_sum_of_subset_of_nonneg inter_subset_right fun e _ _ => hx_nonneg e
      linarith only [hsp, hle]
    linarith only [h1, h2, hw]
  have hExp2_eB_le1 : expect μ₂ (fun T => ((eB ∩ T).card : ℝ)) ≤ 1 := by
    unfold expect
    calc
      ∑ T, μ₂ T * ((eB ∩ T).card : ℝ) ≤ ∑ T, μ₂ T * 1 := by
        refine sum_le_sum fun T _ => ?_
        by_cases h0 : μ₂ T = 0
        · simp [h0]
        · have hle : ((eB ∩ T).card : ℝ) ≤ 1 := by exact_mod_cast hμ₂_eB_le1 T h0
          exact mul_le_mul_of_nonneg_left hle (hTree2.1.1 T)
      _ = 1 := by simp [hTree2.1.2]
  have hP3_eq : prob μ₂ (IsTreeOn H.E (u ∪ v)) = expect μ₂ (fun T => ((eB ∩ T).card : ℝ)) := by
    classical
    unfold prob expect
    refine sum_congr rfl fun T _ => ?_
    by_cases h0 : μ₂ T = 0
    · simp [h0]
    · have hle := hμ₂_eB_le1 T h0
      rw [hμ₂_uv_iff T h0]
      by_cases h1 : (eB ∩ T).card = 1
      · simp [h1]
      · have hz : (eB ∩ T).card = 0 := by omega
        simp [hz]
  have hP3_pos : 0 < prob μ₂ (IsTreeOn H.E (u ∪ v)) := by
    linarith only [hP3_eq, hExp2_eB_ge, hxe_ge, hC_le, hε₁₁, hη_small, hε₁₂, hε₁₂_pos]
  -- Step 3: Condition `μ₂` on `IsTreeOn H.E (u ∪ v)` to get `ν`.
  let ν := cond μ₂ (IsTreeOn H.E (u ∪ v))
  have hTree_ν : IsSpanningTreeDist H.E ν := isSpanningTreeDist_cond hTree2 hP3_pos
  have hSR_ν : IsStronglyRayleigh ν :=
    (sr_cond_isTreeOn hE hTree2 hSR2 ((H.nonempty u hu).mono subset_union_left) hP3_pos).2
  have hν_eq_eB1 : ν = cond μ₂ (fun T => (eB ∩ T).card = 1) := by
    ext T
    have hp : prob μ₂ (IsTreeOn H.E (u ∪ v)) = prob μ₂ (fun T => (eB ∩ T).card = 1) :=
      prob_congr fun T' hT' => hμ₂_uv_iff T' hT'
    dsimp only [ν, cond]
    by_cases h0 : μ₂ T = 0
    · simp [h0]
    · rw [hp, hμ₂_uv_iff T h0]
  have hν_supp : ∀ T, ν T ≠ 0 →
      IsSpanningTree H.E T ∧ IsTreeOn H.E u T ∧ IsTreeOn H.E v T ∧ (C ∩ T).card = 0 ∧
        (eB ∩ T).card = 1 := by
    intro T hT
    have hμ₂_ne : μ₂ T ≠ 0 := fun hz => hT (by simp [ν, cond, hz])
    have huvT : IsTreeOn H.E (u ∪ v) T := by
      by_contra h; apply hT; simp [ν, cond, h]
    rcases hμ₂_supp T hμ₂_ne with ⟨hsp, huT, hvT, hC0⟩
    exact ⟨hsp, huT, hvT, hC0, (hμ₂_uv_iff T hμ₂_ne).mp huvT⟩
  have hν_AB_ge1 : ∀ T, ν T ≠ 0 → 1 ≤ ((A ∪ B) ∩ T).card := fun T hT => by
    rcases hν_supp T hT with ⟨_, _, _, hC0, heB1⟩
    have heBC0 : ((eB ∩ C) ∩ T).card = 0 :=
      Nat.eq_zero_of_le_zero (hC0 ▸ card_le_card (inter_subset_inter_right inter_subset_right))
    have hcov : (eB \ C) ∪ (eB ∩ C) = eB := sdiff_union_inter eB C
    have h1 : ((eB \ C) ∩ T).card = 1 := by
      have hcard : (eB ∩ T).card = ((eB \ C) ∩ T).card := by
        conv_lhs => rw [← hcov]
        rw [union_inter_distrib_right,
          card_union_of_disjoint ((disjoint_sdiff_inter eB C).mono inter_subset_left inter_subset_left),
          heBC0, add_zero]
      omega
    have hsub : eB \ C ⊆ A ∪ B := by
      rw [heB_sdiff_C_eq]
      exact union_subset (inter_subset_left.trans subset_union_left)
        (inter_subset_left.trans subset_union_right)
    exact le_trans (le_of_eq h1.symm) (card_le_card (inter_subset_inter_right hsub))
  -- Exact bounds on `E_ν[(eBA)_T]` and `E_ν[(eBB)_T]`.
  set qA := expect μ₂ (fun T => ((eBA ∩ T).card : ℝ)) with hqA_def
  set qB := expect μ₂ (fun T => ((eBB ∩ T).card : ℝ)) with hqB_def
  set qE := expect μ₂ (fun T => ((eB ∩ T).card : ℝ)) with hqE_def
  have hqE_eq : qE = qA + qB := hExp2_eB_eq
  have hqA_nn : 0 ≤ qA := sum_nonneg fun T _ => mul_nonneg (hTree2.1.1 T) (Nat.cast_nonneg _)
  have hqB_nn : 0 ≤ qB := sum_nonneg fun T _ => mul_nonneg (hTree2.1.1 T) (Nat.cast_nonneg _)
  have hqE_pos : 0 < qE := hP3_eq ▸ hP3_pos
  have hP_eB1_pos : 0 < prob μ₂ (fun T => (eB ∩ T).card = 1) := by
    have : prob μ₂ (fun T => (eB ∩ T).card = 1) = prob μ₂ (IsTreeOn H.E (u ∪ v)) :=
      prob_congr fun T hT => (hμ₂_uv_iff T hT).symm
    linarith only [this, hP3_pos]
  have hE_eBA_eq : expect ν (fun T => ((eBA ∩ T).card : ℝ)) = qA / qE := by
    rw [hν_eq_eB1]
    exact expect_sub_bundle_cond_eq_div hTree2.1 inter_subset_right hμ₂_eB_le1 hP_eB1_pos
  have hE_eBB_eq : expect ν (fun T => ((eBB ∩ T).card : ℝ)) = qB / qE := by
    rw [hν_eq_eB1]
    exact expect_sub_bundle_cond_eq_div hTree2.1 inter_subset_right hμ₂_eB_le1 hP_eB1_pos
  have hE_eBA_bounds : qA ≤ expect ν (fun T => ((eBA ∩ T).card : ℝ)) ∧
      expect ν (fun T => ((eBA ∩ T).card : ℝ)) ≤ qA + (1 - qE) := by
    rw [hE_eBA_eq]
    constructor
    · rw [le_div_iff₀ hqE_pos]; nlinarith only [hqA_nn, hExp2_eB_le1, hqE_def]
    · rw [div_le_iff₀ hqE_pos]; nlinarith only [hqB_nn, hExp2_eB_le1, hqE_eq, hqE_def]
  have hE_eBB_bounds : qB ≤ expect ν (fun T => ((eBB ∩ T).card : ℝ)) ∧
      expect ν (fun T => ((eBB ∩ T).card : ℝ)) ≤ qB + (1 - qE) := by
    rw [hE_eBB_eq]
    constructor
    · rw [le_div_iff₀ hqE_pos]; nlinarith only [hqB_nn, hExp2_eB_le1, hqE_def]
    · rw [div_le_iff₀ hqE_pos]; nlinarith only [hqA_nn, hExp2_eB_le1, hqE_eq, hqE_def]
  have hE_eBAB_sum : expect ν (fun T => ((eBA ∩ T).card : ℝ)) +
      expect ν (fun T => ((eBB ∩ T).card : ℝ)) = 1 := by
    rw [hE_eBA_eq, hE_eBB_eq, ← add_div, ← hqE_eq, div_self (ne_of_gt hqE_pos)]
  -- Marginal shift from `μ₂` to `ν` for any `F` disjoint from `edgesIn H.E (u ∪ v)`.
  have hExp_ν_out : ∀ F : Finset (Sym2 V), Disjoint F (edgesIn H.E (u ∪ v)) →
      expect μ₂ (fun T => ((F ∩ T).card : ℝ)) - (1 - qE) ≤
        expect ν (fun T => ((F ∩ T).card : ℝ)) ∧
      expect ν (fun T => ((F ∩ T).card : ℝ)) ≤ expect μ₂ (fun T => ((F ∩ T).card : ℝ)) :=
    fun F hF => cond_isTreeOn_union_expect_bounds hE hTree2 hSR2 (H.nonempty u hu) (H.nonempty v hv)
      huv (fun T hT => ⟨(hμ₂_supp T hT).2.1, (hμ₂_supp T hT).2.2.1⟩) hP3_pos hF
  -- Decompose `A = A' ∪ eBA`, `B = B' ∪ eBB`.
  have hA_split_exp : ∀ μ' : Finset (Sym2 V) → ℝ,
      expect μ' (fun T => ((A ∩ T).card : ℝ)) =
        expect μ' (fun T => ((A' ∩ T).card : ℝ)) + expect μ' (fun T => ((eBA ∩ T).card : ℝ)) :=
    fun μ' => by
      have hcov : A' ∪ eBA = A := sdiff_union_inter A eB
      rw [← hcov, expect_card_inter_union_of_disjoint μ' (disjoint_sdiff_inter A eB)]
  have hB_split_exp : ∀ μ' : Finset (Sym2 V) → ℝ,
      expect μ' (fun T => ((B ∩ T).card : ℝ)) =
        expect μ' (fun T => ((B' ∩ T).card : ℝ)) + expect μ' (fun T => ((eBB ∩ T).card : ℝ)) :=
    fun μ' => by
      have hcov : B' ∪ eBB = B := sdiff_union_inter B eB
      rw [← hcov, expect_card_inter_union_of_disjoint μ' (disjoint_sdiff_inter B eB)]
  -- Verify all 7 expectation bounds under `ν`.
  have h1mqE : 1 - qE ≤ 1 / 2 - ε₁₂ + 2 * ε₁₁ + 2 * ε_η := by
    linarith only [hExp2_eB_ge, hxe_ge, hC_le, hqE_def]
  have hE2_A := hExp2 A hA_sub_E hpart.disjoint_AC (hdisj_cut_u_uv.mono_left hpart.A_subset)
  have hE2_B := hExp2 B hB_sub_E hpart.disjoint_BC (hdisj_cut_u_uv.mono_left hpart.B_subset)
  have hE2_V := hExp2 Vset hV_sub_E hdisj_CV.symm (hdisj_cut_v_uv.mono_left sdiff_subset)
  have hE2_AB := hExp2 (A ∪ B) (union_subset hA_sub_E hB_sub_E)
    (Finset.disjoint_union_left.mpr ⟨hpart.disjoint_AC, hpart.disjoint_BC⟩)
    (hdisj_cut_u_uv.mono_left (union_subset hpart.A_subset hpart.B_subset))
  have hE2_BV := hExp2 (B ∪ Vset) (union_subset hB_sub_E hV_sub_E)
    (Finset.disjoint_union_left.mpr ⟨hpart.disjoint_BC, hdisj_CV.symm⟩)
    (Finset.disjoint_union_left.mpr ⟨hdisj_cut_u_uv.mono_left hpart.B_subset, hdisj_cut_v_uv.mono_left sdiff_subset⟩)
  have hE2_AV := hExp2 (A ∪ Vset) (union_subset hA_sub_E hV_sub_E)
    (Finset.disjoint_union_left.mpr ⟨hpart.disjoint_AC, hdisj_CV.symm⟩)
    (Finset.disjoint_union_left.mpr ⟨hdisj_cut_u_uv.mono_left hpart.A_subset, hdisj_cut_v_uv.mono_left sdiff_subset⟩)
  have hdisj_AB_V : Disjoint (A ∪ B) Vset := Finset.disjoint_union_left.mpr ⟨hdisj_AV, hdisj_BV⟩
  have hE2_U := hExp2 ((A ∪ B) ∪ Vset) (union_subset (union_subset hA_sub_E hB_sub_E) hV_sub_E)
    (Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨hpart.disjoint_AC, hpart.disjoint_BC⟩, hdisj_CV.symm⟩)
    (Finset.disjoint_union_left.mpr
      ⟨hdisj_cut_u_uv.mono_left (union_subset hpart.A_subset hpart.B_subset),
       hdisj_cut_v_uv.mono_left sdiff_subset⟩)
  have hν_A' := hExp_ν_out A' hdisj_A'_euv
  have hν_B' := hExp_ν_out B' hdisj_B'_euv
  have hν_V := hExp_ν_out Vset hdisj_V_euv
  have hν_A'B' := hExp_ν_out (A' ∪ B') (Finset.disjoint_union_left.mpr ⟨hdisj_A'_euv, hdisj_B'_euv⟩)
  have hν_B'V := hExp_ν_out (B' ∪ Vset) (Finset.disjoint_union_left.mpr ⟨hdisj_B'_euv, hdisj_V_euv⟩)
  have hν_A'V := hExp_ν_out (A' ∪ Vset) (Finset.disjoint_union_left.mpr ⟨hdisj_A'_euv, hdisj_V_euv⟩)
  have hν_A'B'V := hExp_ν_out ((A' ∪ B') ∪ Vset)
    (Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨hdisj_A'_euv, hdisj_B'_euv⟩, hdisj_V_euv⟩)
  have hE_A_bounds : (1 / 2 : ℝ) ≤ expect ν (fun T => ((A ∩ T).card : ℝ)) ∧
      expect ν (fun T => ((A ∩ T).card : ℝ)) ≤ 3 / 2 := by
    rw [hA_split_exp ν]
    have hA2 := hA_split_exp μ₂
    constructor <;> linarith only [hν_A'.1, hν_A'.2, hE_eBA_bounds.1, hE_eBA_bounds.2, hA2,
      hE2_A.1, hE2_A.2, hA_ge, hAC_le, h1mqE, hε₁₁, hη_small, hε₁₂, hqA_def]
  have hE_B_bounds : (1 / 2 : ℝ) ≤ expect ν (fun T => ((B ∩ T).card : ℝ)) ∧
      expect ν (fun T => ((B ∩ T).card : ℝ)) ≤ 3 / 2 := by
    rw [hB_split_exp ν]
    have hB2 := hB_split_exp μ₂
    constructor <;> linarith only [hν_B'.1, hν_B'.2, hE_eBB_bounds.1, hE_eBB_bounds.2, hB2,
      hE2_B.1, hE2_B.2, hB_ge, hBC_le, h1mqE, hε₁₁, hη_small, hε₁₂, hqB_def]
  have hE_V_bounds : (995 / 1000 : ℝ) ≤ expect ν (fun T => ((Vset ∩ T).card : ℝ)) ∧
      expect ν (fun T => ((Vset ∩ T).card : ℝ)) ≤ 3 / 2 := by
    constructor
    · linarith only [hν_V.1, hE2_V.1, hV_w, hcut_v_ge, hExp2_eB_ge, hC_le, hε₁₁, hη_small, hε₁₂, hqE_def]
    · linarith only [hν_V.2, hE2_V.2, hV_w, hcut_v_le, hxe_ge, hC_le, hε₁₁, hη_small, hε₁₂, hε₁₂_pos]
  have hE_AB_bounds : (1995 / 1000 : ℝ) ≤ expect ν (fun T => (((A ∪ B) ∩ T).card : ℝ)) ∧
      expect ν (fun T => (((A ∪ B) ∩ T).card : ℝ)) ≤ 5 / 2 := by
    have hAB_eq : ∀ μ' : Finset (Sym2 V) → ℝ,
        expect μ' (fun T => (((A ∪ B) ∩ T).card : ℝ)) =
          expect μ' (fun T => (((A' ∪ B') ∩ T).card : ℝ)) +
            expect μ' (fun T => ((eBA ∩ T).card : ℝ)) + expect μ' (fun T => ((eBB ∩ T).card : ℝ)) := fun μ' => by
      rw [expect_card_inter_union_of_disjoint μ' hpart.disjoint_AB,
        expect_card_inter_union_of_disjoint μ' (hpart.disjoint_AB.mono sdiff_subset sdiff_subset),
        hA_split_exp μ', hB_split_exp μ']; ring
    have hsumAB : ∑ e ∈ A ∪ B, x₀ e = (∑ e ∈ A, x₀ e) + ∑ e ∈ B, x₀ e := sum_union hpart.disjoint_AB
    have hsumABC : (∑ e ∈ A ∪ B, x₀ e) + ∑ e ∈ C, x₀ e = ∑ e ∈ cut H.E u, x₀ e := by
      linarith only [hpart.weight_sum_eq, hsumAB]
    rw [hAB_eq ν]
    have h2 := hAB_eq μ₂
    constructor
    · linarith only [hν_A'B'.1, hE_eBAB_sum, h2, hE2_AB.1, hsumAB, hA_ge, hB_ge, hqE_eq, hqA_def, hqB_def, hε₁₁, hη_small, hε₁₂]
    · linarith only [hν_A'B'.2, hE_eBAB_sum, h2, hE2_AB.2, hsumABC, hcut_u_le, hqE_eq, hqA_def, hqB_def, h1mqE, hε₁₁, hη_small, hε₁₂, hε₁₂_pos]
  have hE_BV_bounds : (199 / 100 : ℝ) ≤ expect ν (fun T => (((B ∪ Vset) ∩ T).card : ℝ)) ∧
      expect ν (fun T => (((B ∪ Vset) ∩ T).card : ℝ)) ≤ 3 - (1745 / 1000 : ℝ) * ε₁₂ := by
    have hBV_eq : ∀ μ' : Finset (Sym2 V) → ℝ,
        expect μ' (fun T => (((B ∪ Vset) ∩ T).card : ℝ)) =
          expect μ' (fun T => (((B' ∪ Vset) ∩ T).card : ℝ)) + expect μ' (fun T => ((eBB ∩ T).card : ℝ)) := fun μ' => by
      rw [expect_card_inter_union_of_disjoint μ' hdisj_BV,
        expect_card_inter_union_of_disjoint μ' (hdisj_BV.mono_left sdiff_subset),
        hB_split_exp μ']; ring
    have hsumBV : ∑ e ∈ B ∪ Vset, x₀ e = (∑ e ∈ B, x₀ e) + ∑ e ∈ Vset, x₀ e := sum_union hdisj_BV
    rw [hBV_eq ν]
    have h2 := hBV_eq μ₂
    constructor
    · linarith only [hν_B'V.1, hE_eBB_bounds.1, h2, hE2_BV.1, hsumBV, hB_ge, hV_w, hcut_v_ge,
        hExp2_eB_ge, hC_le, hε₁₁, hη_small, hε₁₂, hqB_def, hqE_def]
    · linarith only [hν_B'V.2, hE_eBB_bounds.2, h2, hE2_BV.2, hsumBV, hBC_le, hV_w, hcut_v_le,
        hxe_ge, h1mqE, hε₁₁, hη_small, hε₁₂, hε₁₂_pos, hqB_def, hqE_def]
  have hE_AV_bounds : (199 / 100 : ℝ) ≤ expect ν (fun T => (((A ∪ Vset) ∩ T).card : ℝ)) ∧
      expect ν (fun T => (((A ∪ Vset) ∩ T).card : ℝ)) ≤ 3 - (1745 / 1000 : ℝ) * ε₁₂ := by
    have hAV_eq : ∀ μ' : Finset (Sym2 V) → ℝ,
        expect μ' (fun T => (((A ∪ Vset) ∩ T).card : ℝ)) =
          expect μ' (fun T => (((A' ∪ Vset) ∩ T).card : ℝ)) + expect μ' (fun T => ((eBA ∩ T).card : ℝ)) := fun μ' => by
      rw [expect_card_inter_union_of_disjoint μ' hdisj_AV,
        expect_card_inter_union_of_disjoint μ' (hdisj_AV.mono_left sdiff_subset),
        hA_split_exp μ']; ring
    have hsumAV : ∑ e ∈ A ∪ Vset, x₀ e = (∑ e ∈ A, x₀ e) + ∑ e ∈ Vset, x₀ e := sum_union hdisj_AV
    rw [hAV_eq ν]
    have h2 := hAV_eq μ₂
    constructor
    · linarith only [hν_A'V.1, hE_eBA_bounds.1, h2, hE2_AV.1, hsumAV, hA_ge, hV_w, hcut_v_ge,
        hExp2_eB_ge, hC_le, hε₁₁, hη_small, hε₁₂, hqA_def, hqE_def]
    · linarith only [hν_A'V.2, hE_eBA_bounds.2, h2, hE2_AV.2, hsumAV, hAC_le, hV_w, hcut_v_le,
        hxe_ge, h1mqE, hε₁₁, hη_small, hε₁₂, hε₁₂_pos, hqA_def, hqE_def]
  have hE_U_bounds : (299 / 100 : ℝ) ≤ expect ν (fun T => ((((A ∪ B) ∪ Vset) ∩ T).card : ℝ)) ∧
      expect ν (fun T => ((((A ∪ B) ∪ Vset) ∩ T).card : ℝ)) ≤ 4 - (175 / 100 : ℝ) * ε₁₂ := by
    have hU_eq : ∀ μ' : Finset (Sym2 V) → ℝ,
        expect μ' (fun T => ((((A ∪ B) ∪ Vset) ∩ T).card : ℝ)) =
          expect μ' (fun T => ((((A' ∪ B') ∪ Vset) ∩ T).card : ℝ)) +
            expect μ' (fun T => ((eBA ∩ T).card : ℝ)) + expect μ' (fun T => ((eBB ∩ T).card : ℝ)) := fun μ' => by
      rw [expect_card_inter_union_of_disjoint μ' hdisj_AB_V,
        expect_card_inter_union_of_disjoint μ' hpart.disjoint_AB,
        expect_card_inter_union_of_disjoint μ' (Finset.disjoint_union_left.mpr ⟨hdisj_AV.mono_left sdiff_subset, hdisj_BV.mono_left sdiff_subset⟩),
        expect_card_inter_union_of_disjoint μ' (hpart.disjoint_AB.mono sdiff_subset sdiff_subset),
        hA_split_exp μ', hB_split_exp μ']; ring
    have hsumU : ∑ e ∈ (A ∪ B) ∪ Vset, x₀ e = (∑ e ∈ A, x₀ e) + (∑ e ∈ B, x₀ e) + ∑ e ∈ Vset, x₀ e := by
      rw [sum_union hdisj_AB_V, sum_union hpart.disjoint_AB]
    rw [hU_eq ν]
    have h2 := hU_eq μ₂
    constructor
    · linarith only [hν_A'B'V.1, hE_eBAB_sum, h2, hE2_U.1, hsumU, hA_ge, hB_ge, hV_w, hcut_v_ge,
        hxe_le, hqE_eq, hqA_def, hqB_def, hε₁₁, hη_small, hε₁₂]
    · linarith only [hν_A'B'V.2, hE_eBAB_sum, h2, hE2_U.2, hsumU, hpart.weight_sum_eq, hcut_u_le,
        hV_w, hcut_v_le, hxe_ge, h1mqE, hqE_eq, hqA_def, hqB_def, hε₁₁, hη_small, hε₁₂, hε₁₂_pos]
  -- Step 4: Apply the SR core bound on `ν`.
  have hν_good := lemma_5_22_core hTree_ν.1 hSR_ν hpart.disjoint_AB hdisj_AV hdisj_BV
    hε₁₂_pos hε₁₂ hν_AB_ge1 hE_A_bounds hE_B_bounds hE_V_bounds hE_AB_bounds
    hE_BV_bounds hE_AV_bounds hE_U_bounds
  -- Step 5: Chain conditioning probabilities back to `prob211Happy H μ A B C u v`.
  let P1 : Finset (Sym2 V) → Prop := fun T => IsTreeOn H.E u T ∧ IsTreeOn H.E v T
  let P2 : Finset (Sym2 V) → Prop := fun T => (C ∩ T).card = 0
  let P3 : Finset (Sym2 V) → Prop := fun T => IsTreeOn H.E (u ∪ v) T
  have hP12_eq : prob μ (fun T => P2 T ∧ P1 T) = prob μ P1 * prob μ₁ P2 := by
    have hcomm : prob μ (fun T => P2 T ∧ P1 T) = prob μ (fun T => P1 T ∧ P2 T) :=
      prob_congr fun _ _ => and_comm
    rw [hcomm, prob_and_eq_mul_cond hP1_pos]
  have hP12_pos : 0 < prob μ (fun T => P2 T ∧ P1 T) := by
    rw [hP12_eq]; exact mul_pos hP1_pos hP2_pos
  have hμ₂_eq : μ₂ = cond μ (fun T => P2 T ∧ P1 T) := cond_cond hP12_pos hμ.1.1
  have hP123_eq : prob μ (fun T => P3 T ∧ (P2 T ∧ P1 T)) =
      prob μ P1 * prob μ₁ P2 * prob μ₂ P3 := by
    have hcomm : prob μ (fun T => P3 T ∧ (P2 T ∧ P1 T)) =
        prob μ (fun T => (P2 T ∧ P1 T) ∧ P3 T) := prob_congr fun _ _ => and_comm
    rw [hcomm, prob_and_eq_mul_cond hP12_pos, ← hμ₂_eq, hP12_eq]
  have hP123_ge : (1 / 2 : ℝ) ≤ prob μ (fun T => P3 T ∧ (P2 T ∧ P1 T)) := by
    rw [hP123_eq]
    have h1 : 1 - ε_η ≤ prob μ P1 := hP1_ge
    have h2 : 1 - (2 * ε₁₁ + ε_η) ≤ prob μ₁ P2 := by linarith only [hP2_ge, hC_le]
    have h3 : 1 / 2 + ε₁₂ - 2 * ε₁₁ - 2 * ε_η ≤ prob μ₂ P3 := by
      linarith only [hP3_eq, hExp2_eB_ge, hxe_ge, hC_le]
    have h12 : (1 - ε_η) * (1 - (2 * ε₁₁ + ε_η)) ≤ prob μ P1 * prob μ₁ P2 :=
      mul_le_mul h1 h2 (by linarith only [hε₁₁, hη_small, hε₁₂]) (by linarith only [h1, hη_small, hε₁₂])
    have h123 := mul_le_mul h12 h3 (by linarith only [hε₁₁, hη_small, hε₁₂, hε₁₂_pos])
      (mul_nonneg (prob_nonneg hμ.1.1 _) (prob_nonneg hTree1.1 _))
    have halg : (1 / 2 : ℝ) ≤ (1 - ε_η) * (1 - (2 * ε₁₁ + ε_η)) * (1 / 2 + ε₁₂ - 2 * ε₁₁ - 2 * ε_η) := by
      have ha : 1 - (18 / 100 : ℝ) * ε₁₂ ≤ (1 - ε_η) * (1 - (2 * ε₁₁ + ε_η)) := by
        nlinarith only [hε₁₁, hη_small, hε₁₂, hε₁₂_pos]
      have hb : 1 / 2 + (83 / 100 : ℝ) * ε₁₂ ≤ 1 / 2 + ε₁₂ - 2 * ε₁₁ - 2 * ε_η := by
        linarith only [hε₁₁, hη_small, hε₁₂, hε₁₂_pos]
      nlinarith only [ha, hb, hε₁₂_pos, hε₁₂]
    linarith only [h123, halg]
  have hP123_pos : 0 < prob μ (fun T => P3 T ∧ (P2 T ∧ P1 T)) := by linarith only [hP123_ge]
  have hν_eq_all : ν = cond μ (fun T => P3 T ∧ (P2 T ∧ P1 T)) := by
    change cond μ₂ P3 = _; rw [hμ₂_eq]; exact cond_cond hP123_pos hμ.1.1
  have hhappy_ge' :
      prob μ (fun T => P3 T ∧ (P2 T ∧ P1 T)) *
        prob ν (fun T => (A ∩ T).card = 1 ∧ (B ∩ T).card = 1 ∧ (Vset ∩ T).card = 1) ≤
      prob211Happy H μ A B C u v := by
    rw [hν_eq_all, prob_cond_eq_div, mul_div_cancel₀ _ (ne_of_gt hP123_pos)]
    have hcongr : prob μ (fun T =>
        ((A ∩ T).card = 1 ∧ (B ∩ T).card = 1 ∧ (Vset ∩ T).card = 1) ∧ (P3 T ∧ P2 T ∧ P1 T)) =
        prob μ (fun T =>
          ((A ∩ T).card = 1 ∧ (B ∩ T).card = 1 ∧ (Vset ∩ T).card = 1) ∧
            (P3 T ∧ P2 T ∧ P1 T) ∧ IsSpanningTree H.E T) :=
      prob_congr fun T hT => by simp [hμ.1.2 T hT]
    rw [hcongr]
    refine prob_mono hμ.1.1 fun T ⟨⟨hA1, hB1, hV1⟩, ⟨huvT, hC0, huT, hvT⟩, hsp⟩ => ?_
    have heB1 : (eB ∩ T).card = 1 :=
      (bundle_card_le_one_and_isTreeOn_union_iff hE hsp (H.nonempty u hu) (H.nonempty v hv)
        huv huT hvT).2.mp huvT
    have hV2 : (cut H.E v ∩ T).card = 2 := by
      have hcov : Vset ∪ eB = cut H.E v := sdiff_union_of_subset heB_sub_v
      rw [← hcov, union_inter_distrib_right,
        card_union_of_disjoint (disjoint_sdiff_self_left.mono inter_subset_left inter_subset_left),
        hV1, heB1]
    exact ⟨hA1, hB1, hC0, hV2, huT, hvT⟩
  have hfinal := mul_le_mul hP123_ge hν_good (by positivity) (by linarith only [hP123_ge])
  nlinarith only [hhappy_ge', hfinal, hε₁₂_pos]

/-- **Lemma 5.22** (`lem:x_e>=1/2+eps_1/2`, `probabilistic.tex:339–341`, proof in
`probabilistic-app.tex:67–107`): for a top edge bundle `e = (u, v)` with `x_e ≥ 1/2 + ε_{1/2}`,
degree partitioning `(A, B, C)` of `δ(u)`, `0 < ε_{1/2} ≤ 0.001`, `12 ε_{1/1} ≤ ε_{1/2}`, and
`ε_η ≤ ε_{1/2}^2`, `e` is 2-1-1 happy with respect to `u` with probability at least
`0.006 ε_{1/2}^2`.

Departure from the paper: replaces the broken Markov bound on `P_ν[B_T + V_T ≤ 2]` at
`probabilistic-app.tex:91` with Hoeffding's Theorem 2.15 (`bs_prob_le_two_of_mean_le`), and
tightens `P_ν[A_T + B_T + V_T = 3]` via Hoeffding's Theorem 2.15 (`bs_prob_eq_two_of_mean_mem`)
to `1.74 ε_{1/2}` to obtain the printed bound `0.006 ε_{1/2}^2` (see `corrections/paper.md`,
"Lemma 5.22, the bound from Markov's inequality"). -/
theorem lemma_5_22 {V : Type} [Fintype V] [DecidableEq V]
    {x₀ : Sym2 V → ℝ} {u₀ v₀ : V} {ε_η ε₁₁ ε₁₂ : ℝ}
    {H : Hierarchy x₀ u₀ v₀ ε_η} {μ : Finset (Sym2 V) → ℝ}
    {S u v : Finset V} {A B C : Finset (Sym2 V)}
    (hx₀ : IsHeldKarpFeasible x₀)
    (hμ : IsMaxEntropyDist H.E x₀ μ)
    (hε₁₂_pos : 0 < ε₁₂) (hε₁₂ : ε₁₂ ≤ 1 / 1000)
    (hε₁₁_nn : 0 ≤ ε₁₁) (hε₁₁ : 12 * ε₁₁ ≤ ε₁₂)
    (hε_η_nn : 0 ≤ ε_η) (hε_η : ε_η ≤ ε₁₂ ^ 2)
    (hu : u ∈ H.children S) (hv : v ∈ H.children S) (huv : u ≠ v)
    (hdeg : IsDegreePartition H ε₁₁ u A B C)
    (hxe : 1 / 2 + ε₁₂ ≤ H.bundleWeight (H.topBundle u v)) :
    (6 / 1000 : ℝ) * ε₁₂ ^ 2 ≤ prob211Happy H μ A B C u v := by
  have hu_cut : u ∈ H.cuts := H.children_subset_cuts S hu
  have hv_cut : v ∈ H.cuts := H.children_subset_cuts S hv
  have hdisj : Disjoint u v := H.children_pairwiseDisjoint S hu hv huv
  have hbal : IsBalancedCutPartition H (max ε₁₁ ε_η) u A B C := hdeg.toBalanced_max hx₀ hu_cut
  have hmax_nn : 0 ≤ max ε₁₁ ε_η := le_trans hε₁₁_nn (le_max_left _ _)
  have hmax_le : 12 * max ε₁₁ ε_η ≤ ε₁₂ := by
    rcases le_total ε₁₁ ε_η with h | h
    · rw [max_eq_right h]; nlinarith only [hε₁₂_pos, hε₁₂, hε_η]
    · rw [max_eq_left h]; exact hε₁₁
  exact lemma_5_22_of_balanced hx₀ hμ hε₁₂_pos hε₁₂ hmax_nn hmax_le hε_η_nn hε_η
    hu_cut hv_cut hdisj hbal hxe

end MetricTSP

end -- public section
