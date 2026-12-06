module

public import MetricTSP.Basic.Measures
public import MetricTSP.Cited.StronglyRayleigh

import MetricTSP.Cited.Proofs.Hoeffding
import MetricTSP.Cited.Proofs.Hurwitz
import MetricTSP.Cited.Proofs.RankSeq
import MetricTSP.Cited.Proofs.StronglyRayleigh
import MetricTSP.Prelim.BernoulliBounds
import MetricTSP.Prelim.BernoulliSumLaw
import MetricTSP.Prelim.BernoulliSums
import MetricTSP.Prelim.LogConcave
import MetricTSP.Prelim.Poisson
import MetricTSP.Gurvits.UpDownTruncation
import MetricTSP.Gurvits.CondCount
import MetricTSP.GoodEdges.ProbHelpers
import MetricTSP.GoodEdges.BernoulliHelpers
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Case 1 and Case 2 of Lemma 5.16 (`lem:1/2+eps_1/2sendhigher`, Section 5.3)

This file proves the abstract strongly-Rayleigh probabilistic bounds for Case 1
(`probabilistic.tex:161–170`, `lemma_5_16_case1`) and Case 2 (`probabilistic.tex:172–200`,
`lemma_5_16_case2`) of Lemma 5.16 (`lem:1/2+eps_1/2sendhigher`), factored out from
`MetricTSP/GoodEdges/Lemma516.lean` to keep both files small and fast to compile.
-/

public section

namespace MetricTSP

open Finset

/-! ### Case 1 of Lemma 5.16 (`probabilistic.tex:161–170`) -/

/-- Case 1 of Lemma 5.16 (`probabilistic.tex:161–170`):
for an SR probability measure `ν` and disjoint `F_A, F_B` with `B ≥ 1` almost surely,
`E[A] ∈ [1/2, 3/2]`, `E[B] ∈ [3/2, 5/2]`, and `P[A + B = 3] ≥ 48 ε₁₂`, we have
`P[A = 1 ∧ B = 2] ≥ 6 ε₁₂`. Uses `bernoulliSum_prob_ge_one` and `bernoulliSum_prob_ge_of_ge`
instead of Lemma 2.22 (which requires `k = ⌈p⌉`). See `corrections/paper.md`, "Lemma 5.16, large
`k` and the use of Lemma 2.22". -/
theorem lemma_5_16_case1 {ι : Type} [Fintype ι] [DecidableEq ι]
    {ν : Finset ι → ℝ} {F_A F_B : Finset ι} {ε₁₂ : ℝ}
    (hprob : IsProbMeasure ν) (hSR : IsStronglyRayleigh ν)
    (hdisj : Disjoint F_A F_B)
    (hBge1 : ∀ T, ν T ≠ 0 → 1 ≤ (F_B ∩ T).card)
    (hε₁₂_pos : 0 < ε₁₂)
    (hEA_lo : 1 / 2 ≤ expect ν (fun T => ((F_A ∩ T).card : ℝ)))
    (hEA_hi : expect ν (fun T => ((F_A ∩ T).card : ℝ)) ≤ 3 / 2)
    (hEB_lo : 3 / 2 ≤ expect ν (fun T => ((F_B ∩ T).card : ℝ)))
    (hEB_hi : expect ν (fun T => ((F_B ∩ T).card : ℝ)) ≤ 5 / 2)
    (hsum_ge : 48 * ε₁₂ ≤ prob ν (fun T => (F_A ∩ T).card + (F_B ∩ T).card = 3)) :
    6 * ε₁₂ ≤ prob ν (fun T => (F_A ∩ T).card = 1 ∧ (F_B ∩ T).card = 2) := by
  obtain ⟨hBSA, _, hlawA⟩ := sr_count_law_props hprob hSR F_A
  obtain ⟨hBSB, _, hlawB⟩ := sr_count_law_props hprob hSR F_B
  -- Lower bounds `P[A ≥ 1] ≥ 0.3934` and `P[B ≥ 2] ≥ 0.3934`.
  have hAge : (3934 / 10000 : ℝ) ≤ prob ν (fun T => 1 ≤ (F_A ∩ T).card) := by
    rw [← hlawA (1 ≤ ·)]
    have h1 := bernoulliSum_prob_ge_one hBSA
    have h2 : Real.exp (-(expect ν fun T => ((F_A ∩ T).card : ℝ))) ≤ Real.exp (-(1 / 2 : ℝ)) :=
      Real.exp_le_exp.mpr (by linarith only [hEA_lo])
    linarith only [h1, h2, exp_neg_half_le]
  have hBge1_law : lawProb (fun k => prob ν fun T => (F_B ∩ T).card = k) (1 ≤ ·) = 1 := by
    rw [hlawB (1 ≤ ·), prob_congr (Q := fun _ => True) fun T hT => by simp [hBge1 T hT]]
    exact prob_true hprob
  have hBge : (3934 / 10000 : ℝ) ≤ prob ν (fun T => 2 ≤ (F_B ∩ T).card) := by
    rw [← hlawB (2 ≤ ·)]
    have h1 := bernoulliSum_prob_ge_of_ge hBSB hBge1_law (δ := 1 / 2)
      (by push_cast; linarith only [hEB_lo])
    linarith only [h1, exp_neg_half_le]
  -- Upper bounds `P[A ≤ 1] ≥ 7/16` and `P[B ≤ 2] ≥ 7/16`.
  have hAle : (7 / 16 : ℝ) ≤ prob ν (fun T => (F_A ∩ T).card ≤ 1) := by
    rw [← hlawA (· ≤ 1)]
    exact bernoulliSum_prob_le_one_ge_seven_sixteenths hBSA hEA_hi
  have hBle : (7 / 16 : ℝ) ≤ prob ν (fun T => (F_B ∩ T).card ≤ 2) := by
    obtain ⟨_, Y, hY, hshift, hzero⟩ := bernoulliSum_shift_of_ge hBSB hBge1_law
    have hY_le1 : (7 / 16 : ℝ) ≤ lawProb Y (· ≤ 1) :=
      bernoulliSum_prob_le_one_ge_seven_sixteenths hY (by push_cast; linarith only [hEB_hi])
    have heq : lawProb Y (· ≤ 1) = prob ν (fun T => (F_B ∩ T).card ≤ 2) := by
      rw [← hlawB (· ≤ 2)]
      have hY_sum : lawProb Y (· ≤ 1) = Y 0 + Y 1 := by
        obtain ⟨nY, _, qY, _, _, hY_eq⟩ := hY
        rw [hY_eq, lawProb_bernoulliSumLaw_eq_sum]
        have hsub : ({0, 1} : Finset ℕ) ⊆ range (nY + 1) := by
          intro k hk; simp only [mem_insert, mem_singleton] at hk; rw [mem_range]; omega
        rw [← Finset.sum_subset hsub]
        · simp [← hY_eq]
        · intro k _ hk; simp only [mem_insert, mem_singleton, not_or] at hk
          simp [show ¬ k ≤ 1 by omega]
      have hB_sum : lawProb (fun k => prob ν fun T => (F_B ∩ T).card = k) (· ≤ 2) =
          prob ν (fun T => (F_B ∩ T).card = 0) + prob ν (fun T => (F_B ∩ T).card = 1) +
          prob ν (fun T => (F_B ∩ T).card = 2) := by
        obtain ⟨nB, _, qB, _, _, hB_eq⟩ := hBSB
        rw [hB_eq, lawProb_bernoulliSumLaw_eq_sum]
        have hsum_eq : ∑ k ∈ range (nB + 1), (if k ≤ 2 then bernoulliSumLaw qB k else 0) =
            ∑ k ∈ range (max nB 2 + 1), (if k ≤ 2 then bernoulliSumLaw qB k else 0) := by
          refine Finset.sum_subset (range_mono (by omega)) fun k _ hk => ?_
          rw [mem_range] at hk
          rw [bernoulliSumLaw_eq_zero_of_gt qB (by omega)]
          split_ifs <;> rfl
        rw [hsum_eq]
        have hsub : ({0, 1, 2} : Finset ℕ) ⊆ range (max nB 2 + 1) := by
          intro k hk; simp only [mem_insert, mem_singleton] at hk; rw [mem_range]; omega
        rw [← Finset.sum_subset hsub]
        · simp only [sum_insert (by decide : (0 : ℕ) ∉ ({1, 2} : Finset ℕ)),
            sum_insert (by decide : (1 : ℕ) ∉ ({2} : Finset ℕ)), sum_singleton, ← hB_eq]
          norm_num; ring
        · intro k _ hk; simp only [mem_insert, mem_singleton, not_or] at hk
          simp [show ¬ k ≤ 2 by omega]
      have h0 := hzero 0 (by omega)
      have h1 := hshift 0
      have h2 := hshift 1
      rw [hY_sum, hB_sum]
      linarith only [h0, h1, h2]
    linarith only [hY_le1, heq]
  -- Apply Corollary 5.5 (`corollary_5_5_unit` with `k_A = 0, k_B = 1`).
  have hpos_sum : 0 < prob ν (fun T => (T ∩ F_A).card + (T ∩ F_B).card = (0 + 1) + (1 + 1)) := by
    have heq : prob ν (fun T => (T ∩ F_A).card + (T ∩ F_B).card = (0 + 1) + (1 + 1)) =
        prob ν (fun T => (F_A ∩ T).card + (F_B ∩ T).card = 3) :=
      prob_congr fun T _ => by rw [inter_comm T F_A, inter_comm T F_B]
    rw [heq]; linarith only [hsum_ge, hε₁₂_pos]
  have hAge' : (3934 / 10000 : ℝ) ≤ prob ν (fun T => 0 + 1 ≤ (T ∩ F_A).card) := by
    rw [prob_congr (Q := fun T => 1 ≤ (F_A ∩ T).card) fun T _ => by rw [inter_comm]]
    exact hAge
  have hBge' : (3934 / 10000 : ℝ) ≤ prob ν (fun T => 1 + 1 ≤ (T ∩ F_B).card) := by
    rw [prob_congr (Q := fun T => 2 ≤ (F_B ∩ T).card) fun T _ => by rw [inter_comm]]
    exact hBge
  have hAle' : (7 / 16 : ℝ) ≤ prob ν (fun T => (T ∩ F_A).card ≤ 0 + 1) := by
    rw [prob_congr (Q := fun T => (F_A ∩ T).card ≤ 1) fun T _ => by rw [inter_comm]]
    exact hAle
  have hBle' : (7 / 16 : ℝ) ≤ prob ν (fun T => (T ∩ F_B).card ≤ 1 + 1) := by
    rw [prob_congr (Q := fun T => (F_B ∩ T).card ≤ 2) fun T _ => by rw [inter_comm]]
    exact hBle
  have h55 := (corollary_5_5_unit srNegativelyAssociated srClosedProjection srClosedTruncation
    theorem_2_10 srRankSeqLogConcave hprob hSR hdisj (k_A := 0) (k_B := 1)
    (fun _ _ => Nat.zero_le _) (fun T hT => by rw [inter_comm]; exact hBge1 T hT)
    hpos_sum (ε₁ := 3934 / 10000) (ε₂ := 7 / 16) (by norm_num) (by norm_num)
    hAge' hBge' hAle' hBle').2 (by norm_num)
  have hcond_ge : (1269 / 10000 : ℝ) ≤
      prob (cond ν fun T => (T ∩ F_A).card + (T ∩ F_B).card = 3) (fun T => (T ∩ F_A).card = 1) := by
    have hnum : (1269 / 10000 : ℝ) ≤
        (3934 / 10000 * (7 / 16)) *
          (1 - (3934 / 10000 * (7 / 16)) / (1 - 2 * (3934 / 10000 * (7 / 16)))) := by
      norm_num
    exact le_trans hnum (le_trans (le_max_right _ _) h55)
  have hprod : prob ν (fun T => (F_A ∩ T).card = 1 ∧ (F_B ∩ T).card = 2) =
      prob ν (fun T => (T ∩ F_A).card + (T ∩ F_B).card = 3) *
        prob (cond ν fun T => (T ∩ F_A).card + (T ∩ F_B).card = 3)
          (fun T => (T ∩ F_A).card = 1) := by
    rw [← goodEdges_prob_and_eq_mul_cond hpos_sum]
    exact prob_congr fun T _ => by
      rw [inter_comm T F_A, inter_comm T F_B]; omega
  have hsum_eq : prob ν (fun T => (T ∩ F_A).card + (T ∩ F_B).card = 3) =
      prob ν (fun T => (F_A ∩ T).card + (F_B ∩ T).card = 3) :=
    prob_congr fun T _ => by rw [inter_comm T F_A, inter_comm T F_B]
  rw [hprod, hsum_eq]
  nlinarith only [hsum_ge, hcond_ge, hε₁₂_pos]

/-! ### Lemma 2.21 numerical bounds for Case 2 of Lemma 5.16 -/

private theorem lemma_5_16_bs_sum_ge_001 {Z : ℕ → ℝ} {q : ℝ}
    (hZ : IsBernoulliSum Z q) (hq_lo : 12 / 10 ≤ q) (hq_hi : q ≤ 5 / 2) :
    (1 / 100 : ℝ) ≤ Z 2 := by
  obtain ⟨ℓ, hℓq, hℓ2, hbound⟩ :=
    lemma_2_21 theorem_2_15 hZ (k := 2) (by push_cast; linarith only [hq_lo])
      (by push_cast; linarith only [hq_hi])
  refine le_trans ?_ hbound
  have hℓ_cases : ℓ = 0 ∨ ℓ = 1 ∨ ℓ = 2 := by omega
  have hmax_le : max (q - (2 : ℕ)) 0 ≤ 1 / 2 := by
    push_cast; exact max_le (by linarith only [hq_hi]) (by norm_num)
  rcases hℓ_cases with rfl | rfl | rfl
  · by_cases hq2 : q ≤ 2
    · have hpoi : (9 / 100 : ℝ) ≤ poi (q - (0 : ℕ)) (2 - 0) := by
        unfold poi; norm_num [Nat.factorial]
        have hexp : (13 / 100 : ℝ) ≤ Real.exp (-q) :=
          le_trans exp_neg_2_ge (Real.exp_le_exp.mpr (by linarith only [hq2]))
        nlinarith only [hexp, hq_lo]
      have hmax0 : max (q - (2 : ℕ)) 0 = 0 := by push_cast; exact max_eq_right (by linarith only [hq2])
      rw [hmax0, Real.rpow_zero, mul_one]
      linarith only [hpoi]
    · push Not at hq2
      have hpoi : (16 / 100 : ℝ) ≤ poi (q - (0 : ℕ)) (2 - 0) := by
        unfold poi; norm_num [Nat.factorial]
        have hexp : (8 / 100 : ℝ) ≤ Real.exp (-q) :=
          le_trans exp_neg_25_ge (Real.exp_le_exp.mpr (by linarith only [hq_hi]))
        nlinarith only [hexp, hq2]
      have hrpow : (1 / 6 : ℝ) ≤ (1 - (q - (0 : ℕ)) / ((2 - 0 + 1 : ℕ) : ℝ)) ^ max (q - (2 : ℕ)) 0 := by
        have hbase_lo : (1 / 6 : ℝ) ≤ 1 - q / 3 := by linarith only [hq_hi]
        have hbase_le1 : 1 - q / 3 ≤ 1 := by linarith only [hq_lo]
        have h1 : (1 - q / 3) ^ (1 : ℝ) ≤ (1 - q / 3) ^ max (q - (2 : ℕ)) 0 :=
          Real.rpow_le_rpow_of_exponent_ge (by linarith only [hbase_lo]) hbase_le1
            (le_trans hmax_le (by norm_num))
        rw [Real.rpow_one] at h1
        have hsimp : (1 - (q - (0 : ℕ)) / ((2 - 0 + 1 : ℕ) : ℝ)) = 1 - q / 3 := by norm_num
        rw [hsimp]
        exact le_trans hbase_lo h1
      nlinarith only [hpoi, hrpow]
  · have hpoi : (4 / 100 : ℝ) ≤ poi (q - (1 : ℕ)) (2 - 1) := by
      unfold poi; norm_num [Nat.factorial]
      have hexp : (22 / 100 : ℝ) ≤ Real.exp (1 - q) :=
        le_trans exp_neg_15_ge (Real.exp_le_exp.mpr (by linarith only [hq_hi]))
      nlinarith only [hexp, hq_lo]
    have hrpow : (1 / 4 : ℝ) ≤ (1 - (q - (1 : ℕ)) / ((2 - 1 + 1 : ℕ) : ℝ)) ^ max (q - (2 : ℕ)) 0 := by
      have hbase_lo : (1 / 4 : ℝ) ≤ 1 - (q - 1) / 2 := by linarith only [hq_hi]
      have hbase_le1 : 1 - (q - 1) / 2 ≤ 1 := by linarith only [hq_lo]
      have h1 : (1 - (q - 1) / 2) ^ (1 : ℝ) ≤ (1 - (q - 1) / 2) ^ max (q - (2 : ℕ)) 0 :=
        Real.rpow_le_rpow_of_exponent_ge (by linarith only [hbase_lo]) hbase_le1
          (le_trans hmax_le (by norm_num))
      rw [Real.rpow_one] at h1
      have hsimp : (1 - (q - (1 : ℕ)) / ((2 - 1 + 1 : ℕ) : ℝ)) = 1 - (q - 1) / 2 := by norm_num
      rw [hsimp]
      exact le_trans hbase_lo h1
    nlinarith only [hpoi, hrpow]
  · have hpoi : (6 / 10 : ℝ) ≤ poi (q - (2 : ℕ)) (2 - 2) := by
      unfold poi; norm_num [Nat.factorial]
      have hexp := Real.exp_le_exp.mpr (show -(1 / 2 : ℝ) ≤ 2 - q by linarith only [hq_hi])
      linarith only [exp_neg_half_ge, hexp]
    have hrpow : (1 / 2 : ℝ) ≤ (1 - (q - (2 : ℕ)) / ((2 - 2 + 1 : ℕ) : ℝ)) ^ max (q - (2 : ℕ)) 0 := by
      have hbase_lo : (1 / 2 : ℝ) ≤ 1 - (q - 2) := by linarith only [hq_hi]
      have hbase_le1 : 1 - (q - 2) ≤ 1 := by
        have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hℓq
        linarith only [hq2]
      have h1 : (1 - (q - 2)) ^ (1 : ℝ) ≤ (1 - (q - 2)) ^ max (q - (2 : ℕ)) 0 :=
        Real.rpow_le_rpow_of_exponent_ge (by linarith only [hbase_lo]) hbase_le1
          (le_trans hmax_le (by norm_num))
      rw [Real.rpow_one] at h1
      have hsimp : (1 - (q - (2 : ℕ)) / ((2 - 2 + 1 : ℕ) : ℝ)) = 1 - (q - 2) := by norm_num
      rw [hsimp]
      exact le_trans hbase_lo h1
    nlinarith only [hpoi, hrpow]

private theorem lemma_5_16_bs_one_ge_025 {Z : ℕ → ℝ} {q : ℝ}
    (hZ : IsBernoulliSum Z q) (hq_lo : 1 ≤ q) (hq_hi : q ≤ 12 / 10) :
    (1 / 4 : ℝ) ≤ Z 1 := by
  obtain ⟨ℓ, hℓq, hℓ1, hbound⟩ :=
    lemma_2_21 theorem_2_15 hZ (k := 1) (by push_cast; linarith only [hq_lo])
      (by push_cast; linarith only [hq_hi])
  refine le_trans ?_ hbound
  have hℓ_cases : ℓ = 0 ∨ ℓ = 1 := by omega
  have hmax_le : max (q - (1 : ℕ)) 0 ≤ 2 / 10 := by
    push_cast; exact max_le (by linarith only [hq_hi]) (by norm_num)
  have hmax_nn : 0 ≤ max (q - (1 : ℕ)) 0 := le_max_right _ _
  rcases hℓ_cases with rfl | rfl
  · have hpoi' : (35 / 100 : ℝ) ≤ poi (q - (0 : ℕ)) (1 - 0) := by
      unfold poi; norm_num [Nat.factorial]
      have hexp_ge : Real.exp (-1) * (1 - (q - 1)) ≤ Real.exp (-q) := by
        rw [show -q = -1 + -(q - 1) by ring, Real.exp_add]
        exact mul_le_mul_of_nonneg_left (one_sub_le_exp_neg (q - 1)) (Real.exp_pos _).le
      have he1_inv : (367 / 1000 : ℝ) ≤ Real.exp (-1) := by
        rw [Real.exp_neg, le_inv_comm₀ (by norm_num) (Real.exp_pos _)]
        linarith [Real.exp_one_lt_d9]
      nlinarith only [hexp_ge, he1_inv, hq_lo, hq_hi,
        mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ q - 1 by linarith only [hq_lo])
          (show q - 12 / 10 ≤ 0 by linarith only [hq_hi])]
    have hrpow' : (8 / 10 : ℝ) ≤ (1 - (q - (0 : ℕ)) / ((1 - 0 + 1 : ℕ) : ℝ)) ^ max (q - (1 : ℕ)) 0 := by
      have ha_lo : (4 / 10 : ℝ) ≤ 1 - (q - (0 : ℕ)) / ((1 - 0 + 1 : ℕ) : ℝ) := by
        push_cast; linarith only [hq_hi]
      have hexp_le : Real.exp (-(1 : ℝ)) ≤ 1 - (q - (0 : ℕ)) / ((1 - 0 + 1 : ℕ) : ℝ) := by
        have h1 : Real.exp (-1 : ℝ) ≤ 4 / 10 := by
          have := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 1 by norm_num) 3
          simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at this
          norm_num at this
          rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
          linarith
        linarith only [h1, ha_lo]
      have h := rpow_ge_of_exp_le (by linarith only [ha_lo]) hmax_nn hexp_le
      nlinarith only [h, hmax_le]
    nlinarith only [hpoi', hrpow']
  · have hpoi : (8 / 10 : ℝ) ≤ poi (q - (1 : ℕ)) (1 - 1) := by
      unfold poi; norm_num [Nat.factorial]
      have := Real.add_one_le_exp (1 - q)
      linarith only [this, hq_hi]
    have hrpow : (8 / 10 : ℝ) ≤ (1 - (q - (1 : ℕ)) / ((1 - 1 + 1 : ℕ) : ℝ)) ^ max (q - (1 : ℕ)) 0 := by
      have hbase_lo : (8 / 10 : ℝ) ≤ 1 - (q - 1) := by linarith only [hq_hi]
      have hbase_le1 : 1 - (q - 1) ≤ 1 := by linarith only [hq_lo]
      have h1 : (1 - (q - 1)) ^ (1 : ℝ) ≤ (1 - (q - 1)) ^ max (q - (1 : ℕ)) 0 :=
        Real.rpow_le_rpow_of_exponent_ge (by linarith only [hbase_lo]) hbase_le1
          (le_trans hmax_le (by norm_num))
      rw [Real.rpow_one] at h1
      have hsimp : (1 - (q - (1 : ℕ)) / ((1 - 1 + 1 : ℕ) : ℝ)) = 1 - (q - 1) := by norm_num
      rw [hsimp]
      exact le_trans hbase_lo h1
    nlinarith only [hpoi, hrpow]

private theorem lemma_5_16_bs_one_ge_030 {Z : ℕ → ℝ} {q : ℝ}
    (hZ : IsBernoulliSum Z q) (hq_lo : 1 / 2 ≤ q) (hq_hi : q ≤ 7 / 10) :
    (3 / 10 : ℝ) ≤ Z 1 := by
  obtain ⟨ℓ, hℓq, hℓ1, hbound⟩ :=
    lemma_2_21 theorem_2_15 hZ (k := 1) (by push_cast; linarith only [hq_lo])
      (by push_cast; linarith only [hq_hi])
  have hℓ0 : ℓ = 0 := by
    have : (ℓ : ℝ) < 1 := by linarith only [hℓq, hq_hi]
    have : ℓ < 1 := by exact_mod_cast this
    omega
  subst hℓ0
  have hmax0 : max (q - (1 : ℕ)) 0 = 0 := max_eq_right (by push_cast; linarith only [hq_hi])
  rw [hmax0, Real.rpow_zero, mul_one] at hbound
  refine le_trans ?_ hbound
  unfold poi; norm_num [Nat.factorial]
  have hexp_ge : Real.exp (-(1 / 2 : ℝ)) * (1 - (q - 1 / 2)) ≤ Real.exp (-q) := by
    rw [show -q = -(1 / 2 : ℝ) + -(q - 1 / 2) by ring, Real.exp_add]
    exact mul_le_mul_of_nonneg_left (one_sub_le_exp_neg (q - 1 / 2)) (Real.exp_pos _).le
  have hprod : (3 / 10 : ℝ) ≤ (6 / 10 : ℝ) * (1 - (q - 1 / 2)) * q := by
    nlinarith only [hq_lo, hq_hi,
      mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ q - 1 / 2 by linarith only [hq_lo])
        (show q - 7 / 10 ≤ 0 by linarith only [hq_hi])]
  nlinarith only [hexp_ge, exp_neg_half_ge, hprod, hq_lo, hq_hi]

private theorem lemma_5_16_bs_two_ge_16eps {Z : ℕ → ℝ} {q ε₁₂ : ℝ}
    (hZ : IsBernoulliSum Z q) (hε₁₂_pos : 0 < ε₁₂) (hε₁₂_hi : ε₁₂ ≤ 2 / 10000)
    (hq_lo : 1 + 17 * ε₁₂ ≤ q) (hq_hi : q ≤ 12 / 10) :
    16 * ε₁₂ ≤ Z 2 := by
  obtain ⟨ℓ, hℓq, hℓ2, hbound⟩ :=
    lemma_2_21 theorem_2_15 hZ (k := 2) (by push_cast; linarith only [hq_lo, hε₁₂_pos])
      (by push_cast; linarith only [hq_hi])
  have hmax0 : max (q - (2 : ℕ)) 0 = 0 := max_eq_right (by push_cast; linarith only [hq_hi])
  rw [hmax0, Real.rpow_zero, mul_one] at hbound
  refine le_trans ?_ hbound
  have hℓ_le1 : ℓ ≤ 1 := by
    have : (ℓ : ℝ) < 2 := by linarith only [hℓq, hq_hi]
    have : ℓ < 2 := by exact_mod_cast this
    omega
  have hℓ_cases : ℓ = 0 ∨ ℓ = 1 := by omega
  rcases hℓ_cases with rfl | rfl
  · unfold poi; norm_num [Nat.factorial]
    have hexp : (3 / 10 : ℝ) ≤ Real.exp (-q) :=
      le_trans exp_neg_12_ge (Real.exp_le_exp.mpr (by linarith only [hq_hi]))
    nlinarith only [hexp, hq_lo, hε₁₂_pos, hε₁₂_hi]
  · unfold poi; norm_num [Nat.factorial]
    have ht_lo : 17 * ε₁₂ ≤ q - 1 := by linarith only [hq_lo]
    have ht_hi : q - 1 ≤ 2 / 10 := by linarith only [hq_hi]
    have hexp : 1 - (q - 1) ≤ Real.exp (1 - q) := by
      have := Real.add_one_le_exp (1 - q); linarith only [this]
    have hquad : 16 * ε₁₂ ≤ (1 - (q - 1)) * (q - 1) := by
      nlinarith only [ht_lo, ht_hi, hε₁₂_pos, hε₁₂_hi,
        mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ (q - 1) - 17 * ε₁₂ by linarith only [ht_lo])
          (show (q - 1) - 2 / 10 ≤ 0 by linarith only [ht_hi])]
    nlinarith only [hexp, hquad, ht_lo, hε₁₂_pos]

/-! ### Unnumbered claim in Case 2 (`probabilistic.tex:193–200`): `P[Z ≥ 1] ≥ 0.47` -/

private theorem lemma_5_16_prob_ge_one_ge_047 {Z : ℕ → ℝ} {q : ℝ} {N : ℕ}
    (hZ : IsBernoulliSum Z q) (hN : 2 ≤ N)
    (hq_lo : 1 / 2 ≤ q) (hq_hi : q ≤ 7 / 10)
    (hZ2_le : Z 2 ≤ 105 / 10000)
    (hZ_gt : ∀ k, N < k → Z k = 0) :
    (47 / 100 : ℝ) ≤ lawProb Z (1 ≤ ·) := by
  have hZ_nn : ∀ k, 0 ≤ Z k := isBernoulliSum_nonneg hZ
  have hZ1_ge : (3 / 10 : ℝ) ≤ Z 1 := lemma_5_16_bs_one_ge_030 hZ hq_lo hq_hi
  have hLC := isBernoulliSum_isLogConcave hZ N
  have hNIZ := isBernoulliSum_hasNoInternalZeros hZ N
  have hγ_cond : Z (1 + 1) ≤ (1 / 25 : ℝ) * Z 1 := by linarith only [hZ2_le, hZ1_ge]
  have h218 := (lemma_2_18 (p := Z) (n := N) (i := 1) (γ := 1 / 25)
    (fun j _ => hZ_nn j) hLC hNIZ hN (by linarith only [hZ1_ge]) (by norm_num) hγ_cond).2
  have htail_le : ∑ j ∈ Icc 2 N, Z j * (j : ℝ) ≤ 224 / 10000 := by
    norm_num at h218
    linarith only [h218, hZ2_le]
  have hmean_tsum := isBernoulliSum_mean hZ
  obtain ⟨nZ, hnZ, qZ, _, hsum_qZ, hZ_eq⟩ := hZ
  let M := max N nZ
  have hmean : q = ∑ k ∈ range (M + 1), (k : ℝ) * Z k := by
    have h1 := sum_mul_bernoulliSumLaw qZ
    rw [hZ_eq, ← hsum_qZ, ← h1]
    refine Finset.sum_subset (range_mono (by omega)) fun k _ hk => ?_
    rw [mem_range] at hk
    rw [bernoulliSumLaw_eq_zero_of_gt qZ (by omega), mul_zero]
  have hmean_N : q = Z 1 + ∑ j ∈ Icc 2 N, Z j * (j : ℝ) := by
    rw [hmean]
    have htrim : ∑ k ∈ range (M + 1), (k : ℝ) * Z k = ∑ k ∈ Icc 0 N, (k : ℝ) * Z k := by
      symm
      refine Finset.sum_subset (fun k hk => mem_range.mpr (by have := (mem_Icc.mp hk).2; omega))
        fun k _ hk => ?_
      have hgt : N < k := by
        by_contra hle; exact hk (mem_Icc.mpr ⟨Nat.zero_le _, by omega⟩)
      simp [hZ_gt k hgt]
    rw [htrim]
    have hsplit : Icc 0 N = {0, 1} ∪ Icc 2 N := by
      ext k; simp only [mem_Icc, mem_union, mem_insert, mem_singleton]; omega
    have hdisj : Disjoint ({0, 1} : Finset ℕ) (Icc 2 N) := by
      rw [disjoint_left]; intro k hk; simp only [mem_insert, mem_singleton] at hk
      simp only [mem_Icc]; omega
    rw [hsplit, sum_union hdisj]
    simp only [sum_insert (by decide : (0 : ℕ) ∉ ({1} : Finset ℕ)), sum_singleton,
      Nat.cast_zero, zero_mul, zero_add, Nat.cast_one, one_mul]
    congr 1
    exact sum_congr rfl fun k _ => mul_comm _ _
  have hZ1_le_ge1 : Z 1 ≤ lawProb Z (1 ≤ ·) := by
    rw [hZ_eq, lawProb_bernoulliSumLaw_eq_sum]
    have h1 : (if 1 ≤ 1 then bernoulliSumLaw qZ 1 else 0) ≤
        ∑ k ∈ range (nZ + 1), if 1 ≤ k then bernoulliSumLaw qZ k else 0 :=
      single_le_sum (f := fun k => if 1 ≤ k then bernoulliSumLaw qZ k else 0)
        (fun k _ => by split_ifs; exact hZ_eq ▸ hZ_nn k; exact le_rfl)
        (mem_range.mpr (by omega))
    simpa [← hZ_eq] using h1
  linarith only [hmean_N, htail_le, hZ1_le_ge1, hq_lo]

/-! ### Case 2 of Lemma 5.16 (`probabilistic.tex:172–200`) -/

/-- Case 2 of Lemma 5.16 (`probabilistic.tex:172–200`):
for an SR probability measure `ν` and disjoint `F_A, F_B` with `B ≥ 1` a.s.,
`0 < ε₁₂ ≤ 0.0002`, `E[A] ≥ 1/2`, `E[B] ≥ 3/2`, `2 + 17 ε₁₂ ≤ E[A] + E[B] ≤ 7/2`, and
`P[A + B = 3] < 48 ε₁₂`, we have `P[A = 1 ∧ B = 2] ≥ 6 ε₁₂`. -/
theorem lemma_5_16_case2 {ι : Type} [Fintype ι] [DecidableEq ι]
    {ν : Finset ι → ℝ} {F_A F_B : Finset ι} {ε₁₂ : ℝ}
    (hprob : IsProbMeasure ν) (hSR : IsStronglyRayleigh ν)
    (hdisj : Disjoint F_A F_B)
    (hBge1 : ∀ T, ν T ≠ 0 → 1 ≤ (F_B ∩ T).card)
    (hε₁₂_pos : 0 < ε₁₂) (hε₁₂_hi : ε₁₂ ≤ 2 / 10000)
    (hEA_lo : 1 / 2 ≤ expect ν (fun T => ((F_A ∩ T).card : ℝ)))
    (hEB_lo : 3 / 2 ≤ expect ν (fun T => ((F_B ∩ T).card : ℝ)))
    (hEsum_lo : 2 + 17 * ε₁₂ ≤ expect ν (fun T => ((F_A ∩ T).card : ℝ)) +
      expect ν (fun T => ((F_B ∩ T).card : ℝ)))
    (hEsum_hi : expect ν (fun T => ((F_A ∩ T).card : ℝ)) +
      expect ν (fun T => ((F_B ∩ T).card : ℝ)) ≤ 7 / 2)
    (hsum_lt : prob ν (fun T => (F_A ∩ T).card + (F_B ∩ T).card = 3) < 48 * ε₁₂) :
    6 * ε₁₂ ≤ prob ν (fun T => (F_A ∩ T).card = 1 ∧ (F_B ∩ T).card = 2) := by
  classical
  have hcard_union : ∀ T, ((F_A ∪ F_B) ∩ T).card = (F_A ∩ T).card + (F_B ∩ T).card := fun T => by
    rw [union_inter_distrib_right,
      card_union_of_disjoint (hdisj.mono inter_subset_left inter_subset_left)]
  obtain ⟨hBS_AB, _, hlaw_AB⟩ := sr_count_law_props hprob hSR (F_A ∪ F_B)
  have hE_AB : expect ν (fun T => (((F_A ∪ F_B) ∩ T).card : ℝ)) =
      expect ν (fun T => ((F_A ∩ T).card : ℝ)) + expect ν (fun T => ((F_B ∩ T).card : ℝ)) :=
    expect_card_union_of_disjoint ν hdisj
  have hAB_ge1 : lawProb (fun k => prob ν fun T => ((F_A ∪ F_B) ∩ T).card = k) (1 ≤ ·) = 1 := by
    rw [hlaw_AB (1 ≤ ·), prob_congr (Q := fun _ => True) fun T hT => by
      have := hBge1 T hT; rw [hcard_union T]; simp; omega]
    exact prob_true hprob
  obtain ⟨_, S_law, hBS_S_raw, hS_shift, _⟩ := bernoulliSum_shift_of_ge hBS_AB hAB_ge1
  let qS := expect ν (fun T => (((F_A ∪ F_B) ∩ T).card : ℝ)) - 1
  have hBS_S : IsBernoulliSum S_law qS := by simpa [qS] using hBS_S_raw
  have hS_eq : ∀ k, S_law k = prob ν (fun T => (F_A ∩ T).card + (F_B ∩ T).card = k + 1) := fun k => by
    rw [← hS_shift k]
    exact prob_congr fun T _ => by rw [hcard_union T]
  have hS2_lt_001 : S_law 2 < 1 / 100 := by
    rw [hS_eq 2]; linarith only [hsum_lt, hε₁₂_hi]
  -- Step 1: `qS < 1.2`.
  have hqS_lt : qS < 12 / 10 := by
    by_contra hge
    push Not at hge
    have h1 := lemma_5_16_bs_sum_ge_001 hBS_S hge (by dsimp only [qS]; linarith only [hE_AB, hEsum_hi])
    linarith only [h1, hS2_lt_001]
  -- Step 2: `P[X + Y = 2] ≥ 16 ε₁₂ > 0`.
  have hS2_ge : 16 * ε₁₂ ≤ S_law 2 :=
    lemma_5_16_bs_two_ge_16eps hBS_S hε₁₂_pos hε₁₂_hi
      (by dsimp only [qS]; linarith only [hE_AB, hEsum_lo]) hqS_lt.le
  -- Step 3: `P[X + Y = 1] ≥ 0.25` and `P[X + Y > 2] ≤ 0.00042 < 0.0005`.
  have hS1_ge : (1 / 4 : ℝ) ≤ S_law 1 :=
    lemma_5_16_bs_one_ge_025 hBS_S (by dsimp only [qS]; linarith only [hE_AB, hEsum_lo, hε₁₂_pos])
      hqS_lt.le
  let N := (F_A ∪ F_B).card + 4
  have hS_nn : ∀ k, 0 ≤ S_law k := isBernoulliSum_nonneg hBS_S
  have hS_LC := isBernoulliSum_isLogConcave hBS_S N
  have hS_NIZ := isBernoulliSum_hasNoInternalZeros hBS_S N
  have hS3_le : S_law 3 ≤ 4 / 10000 := by
    have hlc := hS_LC 2 (by omega) (by omega)
    nlinarith only [hlc, hS1_ge, hS2_lt_001, hS_nn 2, hS_nn 3]
  have hS_tail_le : prob ν (fun T => 4 ≤ (F_A ∩ T).card + (F_B ∩ T).card) ≤ 42 / 100000 := by
    have hγ : S_law (1 + 1) ≤ (1 / 25 : ℝ) * S_law 1 := by linarith only [hS2_lt_001, hS1_ge]
    have h218 := (lemma_2_18 (p := S_law) (n := N) (i := 1) (γ := 1 / 25)
      (fun j _ => hS_nn j) hS_LC hS_NIZ (by omega) (by linarith only [hS1_ge]) (by norm_num)
      hγ).1 3 (by omega) (by omega)
    have hsum_eq : ∑ k ∈ Icc 3 N, S_law k = prob ν (fun T => 4 ≤ (F_A ∩ T).card + (F_B ∩ T).card) := by
      trans ∑ k ∈ Icc 3 N, prob ν (fun T => (F_A ∩ T).card + (F_B ∩ T).card = k + 1)
      · exact sum_congr rfl fun k _ => hS_eq k
      simp only [prob]
      rw [sum_comm]
      refine sum_congr rfl fun T _ => ?_
      have hle : (F_A ∩ T).card + (F_B ∩ T).card ≤ N := by
        rw [← hcard_union T]; exact le_trans (card_le_card inter_subset_left) (Nat.le_add_right _ _)
      by_cases h4 : 4 ≤ (F_A ∩ T).card + (F_B ∩ T).card
      · simp only [h4, ↓reduceIte]
        rw [sum_eq_single ((F_A ∩ T).card + (F_B ∩ T).card - 1)]
        · have heq : (F_A ∩ T).card + (F_B ∩ T).card - 1 + 1 = (F_A ∩ T).card + (F_B ∩ T).card := by omega
          simp [heq]
        · intro k _ hne; simp [show (F_A ∩ T).card + (F_B ∩ T).card ≠ k + 1 by omega]
        · intro hnot; exact absurd (mem_Icc.mpr ⟨by omega, by omega⟩) hnot
      · simp only [h4, ↓reduceIte]
        refine sum_eq_zero fun k hk => ?_
        have hk3 := (mem_Icc.mp hk).1
        simp [show (F_A ∩ T).card + (F_B ∩ T).card ≠ k + 1 by omega]
    rw [← hsum_eq]
    have hnum : S_law 3 / (1 - (1 / 25 : ℝ)) ≤ 42 / 100000 := by
      have h1 : S_law 3 / (1 - (1 / 25 : ℝ)) ≤ (4 / 10000 : ℝ) / (1 - 1 / 25) :=
        div_le_div_of_nonneg_right hS3_le (by norm_num)
      have h2 : (4 / 10000 : ℝ) / (1 - 1 / 25) ≤ 42 / 100000 := by norm_num
      linarith only [h1, h2]
    exact le_trans h218 hnum
  -- Step 4: `P[X ≥ 1] ≥ 0.47` and `P[Y ≥ 1] ≥ 0.47`.
  have hS_ge2_le : prob ν (fun T => 3 ≤ (F_A ∩ T).card + (F_B ∩ T).card) ≤ 105 / 10000 := by
    have hdisj_ev : ∀ T : Finset ι,
        ¬ ((F_A ∩ T).card + (F_B ∩ T).card = 3 ∧ 4 ≤ (F_A ∩ T).card + (F_B ∩ T).card) :=
      fun _ h => by omega
    have hsplit : prob ν (fun T => 3 ≤ (F_A ∩ T).card + (F_B ∩ T).card) =
        S_law 2 + prob ν (fun T => 4 ≤ (F_A ∩ T).card + (F_B ∩ T).card) := by
      rw [hS_eq 2, ← prob_or_of_disjoint hdisj_ev]
      exact prob_congr fun T _ => by omega
    linarith only [hsplit, hS2_lt_001, hS_tail_le]
  have hEA_hi : expect ν (fun T => ((F_A ∩ T).card : ℝ)) ≤ 7 / 10 := by
    dsimp only [qS] at hqS_lt; linarith only [hqS_lt, hE_AB, hEB_lo]
  have hEB_hi : expect ν (fun T => ((F_B ∩ T).card : ℝ)) ≤ 17 / 10 := by
    dsimp only [qS] at hqS_lt; linarith only [hqS_lt, hE_AB, hEA_lo]
  have hX_ge1 : (47 / 100 : ℝ) ≤ prob ν (fun T => 1 ≤ (F_A ∩ T).card) := by
    obtain ⟨hBSA, _, hlawA⟩ := sr_count_law_props hprob hSR F_A
    rw [← hlawA (1 ≤ ·)]
    refine lemma_5_16_prob_ge_one_ge_047 hBSA (N := N) (by omega) hEA_lo hEA_hi ?_ ?_
    · have hA2 : prob ν (fun T => (F_A ∩ T).card = 2) =
          prob ν (fun T => (F_A ∩ T).card = 2 ∧ ν T ≠ 0) :=
        prob_congr fun T hT => by simp [hT]
      rw [hA2]
      exact le_trans (prob_mono hprob fun T ⟨hA, hT⟩ => by have := hBge1 T hT; omega) hS_ge2_le
    · intro k hk
      rw [prob_congr (Q := fun _ => False) fun T _ => by
        have : (F_A ∩ T).card ≤ (F_A ∪ F_B).card := card_le_card (inter_subset_left.trans subset_union_left)
        simp only [iff_false]; omega]
      exact prob_false
  have hY_ge1 : (47 / 100 : ℝ) ≤ prob ν (fun T => 2 ≤ (F_B ∩ T).card) := by
    obtain ⟨hBSB, _, hlawB⟩ := sr_count_law_props hprob hSR F_B
    have hBge1_law : lawProb (fun k => prob ν fun T => (F_B ∩ T).card = k) (1 ≤ ·) = 1 := by
      rw [hlawB (1 ≤ ·), prob_congr (Q := fun _ => True) fun T hT => by simp [hBge1 T hT]]
      exact prob_true hprob
    obtain ⟨_, Y_law, hBSY_raw, hY_shift, _⟩ := bernoulliSum_shift_of_ge hBSB hBge1_law
    have hBSY : IsBernoulliSum Y_law (expect ν (fun T => ((F_B ∩ T).card : ℝ)) - 1) := by
      simpa using hBSY_raw
    have hY_ge : (47 / 100 : ℝ) ≤ lawProb Y_law (1 ≤ ·) := by
      refine lemma_5_16_prob_ge_one_ge_047 hBSY (N := N) (by omega)
        (by linarith only [hEB_lo]) (by linarith only [hEB_hi]) ?_ ?_
      · rw [← hY_shift 2]
        exact le_trans (prob_mono hprob fun T hT => by omega) hS_ge2_le
      · intro k hk
        rw [← hY_shift k]
        rw [prob_congr (Q := fun _ => False) fun T _ => by
          have : (F_B ∩ T).card ≤ (F_A ∪ F_B).card := card_le_card (inter_subset_left.trans subset_union_right)
          simp only [iff_false]; omega]
        exact prob_false
    have hlaw_eq : lawProb Y_law (1 ≤ ·) = prob ν (fun T => 2 ≤ (F_B ∩ T).card) := by
      rw [← hlawB (2 ≤ ·)]
      have h1 := isBernoulliSum_lawProb_add_compl hBSY (fun k => 1 ≤ k)
      have h2 := isBernoulliSum_lawProb_add_compl hBSB (fun k => 2 ≤ k)
      have hY0 : lawProb Y_law (fun k => ¬ 1 ≤ k) = Y_law 0 := by
        obtain ⟨nY, _, qY, _, _, hY_eq⟩ := hBSY
        rw [hY_eq, lawProb_bernoulliSumLaw_eq_sum]
        rw [sum_eq_single 0]
        · simp [← hY_eq]
        · intro k _ hk; simp [show ¬ ¬ 1 ≤ k by omega]
        · intro h0; exact absurd (mem_range.mpr (Nat.zero_lt_succ nY)) h0
      have hB01 : lawProb (fun k => prob ν fun T => (F_B ∩ T).card = k) (fun k => ¬ 2 ≤ k) =
          prob ν (fun T => (F_B ∩ T).card = 0) + prob ν (fun T => (F_B ∩ T).card = 1) := by
        obtain ⟨nB, _, qB, _, _, hB_eq⟩ := hBSB
        rw [hB_eq, lawProb_bernoulliSumLaw_eq_sum]
        have hsub : ({0, 1} : Finset ℕ) ⊆ range (nB + 1) := by
          intro k hk; simp only [mem_insert, mem_singleton] at hk; rw [mem_range]; omega
        rw [← sum_subset hsub]
        · simp [← hB_eq]
        · intro k _ hk; simp only [mem_insert, mem_singleton, not_or] at hk
          simp [show ¬ ¬ 2 ≤ k by omega]
      have hB0 : prob ν (fun T => (F_B ∩ T).card = 0) = 0 := by
        rw [prob_congr (Q := fun _ => False) fun T hT => by have := hBge1 T hT; simp only [iff_false]; omega]
        exact prob_false
      have hY0_eq := hY_shift 0
      linarith only [h1, h2, hY0, hB01, hB0, hY0_eq]
    linarith only [hY_ge, hlaw_eq]
  -- Step 5: Stochastic dominance on `ν' = projection ν (F_A ∪ F_B)` + 2-Bernoulli optimization.
  let ν' := projection ν (F_A ∪ F_B)
  have hν'_prob : IsProbMeasure ν' := isProbMeasure_projection hprob (F_A ∪ F_B)
  have hν'_SR : IsStronglyRayleigh ν' := srClosedProjection ι ν (F_A ∪ F_B) hprob hSR
  have hrank3 : rankSeq ν' 3 = S_law 2 := by
    rw [rankSeq_projection, hS_eq 2]
    exact prob_congr fun T _ => by rw [inter_comm, hcard_union T]
  have hrank3_pos : 0 < rankSeq ν' 3 := by rw [hrank3]; linarith only [hS2_ge, hε₁₂_pos]
  let ν_tr := truncation ν' 3
  have hν_tr_prob : IsProbMeasure ν_tr := isProbMeasure_truncation hν'_prob hrank3_pos
  have hν_tr_SR : IsStronglyRayleigh ν_tr := srClosedTruncation ι ν' 3 hν'_prob hν'_SR hrank3_pos
  have hupA : IsUpwardEvent (fun S : Finset ι => 1 ≤ (F_A ∩ S).card) := fun A B hAB hA =>
    le_trans hA (card_le_card (inter_subset_inter_left hAB))
  have hupB : IsUpwardEvent (fun S : Finset ι => 2 ≤ (F_B ∩ S).card) := fun A B hAB hB =>
    le_trans hB (card_le_card (inter_subset_inter_left hAB))
  have hsdA : (469 / 1000 : ℝ) ≤ prob ν_tr (fun S => 1 ≤ (F_A ∩ S).card) := by
    have h1 := prob_upward_and_le_le_truncation hν'_prob hν'_SR hrank3_pos hupA
    have h2 : prob ν' (fun S => 1 ≤ (F_A ∩ S).card ∧ S.card ≤ 3) =
        prob ν (fun T => 1 ≤ (F_A ∩ T).card ∧ (F_A ∩ T).card + (F_B ∩ T).card ≤ 3) := by
      dsimp only [ν']
      rw [prob_projection]
      refine prob_congr fun T _ => ?_
      have hA_eq : F_A ∩ (T ∩ (F_A ∪ F_B)) = F_A ∩ T := by
        ext e; simp only [mem_inter, mem_union]; tauto
      rw [hA_eq, inter_comm T (F_A ∪ F_B), hcard_union T]
    have h3 : prob ν (fun T => 1 ≤ (F_A ∩ T).card) -
        prob ν (fun T => 4 ≤ (F_A ∩ T).card + (F_B ∩ T).card) ≤
        prob ν (fun T => 1 ≤ (F_A ∩ T).card ∧ (F_A ∩ T).card + (F_B ∩ T).card ≤ 3) := by
      have hu := prob_and_ge_union hprob (fun T => 1 ≤ (F_A ∩ T).card)
        (fun T => (F_A ∩ T).card + (F_B ∩ T).card ≤ 3)
      have hc := prob_add_prob_not hprob (fun T => (F_A ∩ T).card + (F_B ∩ T).card ≤ 3)
      have hnot : prob ν (fun T => ¬ (F_A ∩ T).card + (F_B ∩ T).card ≤ 3) =
          prob ν (fun T => 4 ≤ (F_A ∩ T).card + (F_B ∩ T).card) :=
        prob_congr fun _ _ => by omega
      linarith only [hu, hc, hnot]
    linarith only [h1, h2, h3, hX_ge1, hS_tail_le]
  have hsdB : (469 / 1000 : ℝ) ≤ prob ν_tr (fun S => 2 ≤ (F_B ∩ S).card) := by
    have h1 := prob_upward_and_le_le_truncation hν'_prob hν'_SR hrank3_pos hupB
    have h2 : prob ν' (fun S => 2 ≤ (F_B ∩ S).card ∧ S.card ≤ 3) =
        prob ν (fun T => 2 ≤ (F_B ∩ T).card ∧ (F_A ∩ T).card + (F_B ∩ T).card ≤ 3) := by
      dsimp only [ν']
      rw [prob_projection]
      refine prob_congr fun T _ => ?_
      have hB_eq : F_B ∩ (T ∩ (F_A ∪ F_B)) = F_B ∩ T := by
        ext e; simp only [mem_inter, mem_union]; tauto
      rw [hB_eq, inter_comm T (F_A ∪ F_B), hcard_union T]
    have h3 : prob ν (fun T => 2 ≤ (F_B ∩ T).card) -
        prob ν (fun T => 4 ≤ (F_A ∩ T).card + (F_B ∩ T).card) ≤
        prob ν (fun T => 2 ≤ (F_B ∩ T).card ∧ (F_A ∩ T).card + (F_B ∩ T).card ≤ 3) := by
      have hu := prob_and_ge_union hprob (fun T => 2 ≤ (F_B ∩ T).card)
        (fun T => (F_A ∩ T).card + (F_B ∩ T).card ≤ 3)
      have hc := prob_add_prob_not hprob (fun T => (F_A ∩ T).card + (F_B ∩ T).card ≤ 3)
      have hnot : prob ν (fun T => ¬ (F_A ∩ T).card + (F_B ∩ T).card ≤ 3) =
          prob ν (fun T => 4 ≤ (F_A ∩ T).card + (F_B ∩ T).card) :=
        prob_congr fun _ _ => by omega
      linarith only [hu, hc, hnot]
    linarith only [h1, h2, h3, hY_ge1, hS_tail_le]
  let ν₂ := projection ν_tr F_A
  have hν₂_prob : IsProbMeasure ν₂ := isProbMeasure_projection hν_tr_prob F_A
  have hν₂_SR : IsStronglyRayleigh ν₂ := srClosedProjection ι ν_tr F_A hν_tr_prob hν_tr_SR
  have hν_tr_card : ∀ S, ν_tr S ≠ 0 → S.card = 3 ∧ S ⊆ F_A ∪ F_B ∧ 1 ≤ (F_B ∩ S).card := by
    intro S hS
    have hcard3 : S.card = 3 := by by_contra hne; exact hS (by simp [ν_tr, truncation, hne])
    have hν'S : ν' S ≠ 0 := by intro h0; exact hS (by simp [ν_tr, truncation, h0])
    have hsub : S ⊆ F_A ∪ F_B := isSupportedOn_projection ν (F_A ∪ F_B) S hν'S
    have hex : ∃ T, T ∩ (F_A ∪ F_B) = S ∧ ν T ≠ 0 := by
      by_contra hall; push Not at hall
      apply hν'S
      simp only [ν', projection, hsub, ↓reduceIte]
      refine sum_eq_zero fun T _ => ?_
      split_ifs with heq
      · exact hall T heq
      · rfl
    rcases hex with ⟨T, rfl, hνT⟩
    have hB_eq : F_B ∩ (T ∩ (F_A ∪ F_B)) = F_B ∩ T := by
      ext e; simp only [mem_inter, mem_union]; tauto
    exact ⟨hcard3, hsub, hB_eq ▸ hBge1 T hνT⟩
  have hν₂_le2 : ∀ A, ν₂ A ≠ 0 → A.card ≤ 2 := by
    intro A hA
    have hsub : A ⊆ F_A := isSupportedOn_projection ν_tr F_A A hA
    have hex : ∃ S, S ∩ F_A = A ∧ ν_tr S ≠ 0 := by
      by_contra hall; push Not at hall
      apply hA
      simp only [ν₂, projection, hsub, ↓reduceIte]
      refine sum_eq_zero fun S _ => ?_
      split_ifs with heq
      · exact hall S heq
      · rfl
    rcases hex with ⟨S, rfl, hS⟩
    obtain ⟨hcard3, hSsub, hB1⟩ := hν_tr_card S hS
    have hsplit : (F_A ∩ S).card + (F_B ∩ S).card = S.card := by
      rw [← hcard_union S, inter_eq_right.mpr hSsub]
    rw [inter_comm S F_A]
    omega
  obtain ⟨p, _, _, hrank_eq⟩ := srRankSeqBernoulliSum ι ν₂ 2 hν₂_prob hν₂_SR (by omega) hν₂_le2
  have hp0 : rankSeq ν₂ 0 = (1 - p 0) * (1 - p 1) := by
    rw [hrank_eq]; unfold bernoulliSumLaw
    have hfilt : (univ : Finset (Finset (Fin 2))).filter (fun S => S.card = 0) = {∅} := by decide
    rw [hfilt, sum_singleton]
    have hcompl : (∅ : Finset (Fin 2))ᶜ = {0, 1} := by decide
    rw [hcompl, prod_empty, one_mul, prod_pair (by decide : (0 : Fin 2) ≠ 1)]
  have hp1 : rankSeq ν₂ 1 = p 0 * (1 - p 1) + (1 - p 0) * p 1 := by
    rw [hrank_eq]; unfold bernoulliSumLaw
    have hfilt : (univ : Finset (Finset (Fin 2))).filter (fun S => S.card = 1) = {{0}, {1}} := by decide
    rw [hfilt, sum_pair (by decide : ({0} : Finset (Fin 2)) ≠ {1})]
    have hc0 : ({0} : Finset (Fin 2))ᶜ = {1} := by decide
    have hc1 : ({1} : Finset (Fin 2))ᶜ = {0} := by decide
    rw [hc0, hc1]; simp [mul_comm]
  have hp2 : rankSeq ν₂ 2 = p 0 * p 1 := by
    rw [hrank_eq]; unfold bernoulliSumLaw
    have hfilt : (univ : Finset (Finset (Fin 2))).filter (fun S => S.card = 2) = {{0, 1}} := by decide
    rw [hfilt, sum_singleton]
    have hcompl : ({0, 1} : Finset (Fin 2))ᶜ = ∅ := by decide
    rw [hcompl, prod_empty, mul_one, prod_pair (by decide : (0 : Fin 2) ≠ 1)]
  have h1_ge : (469 / 1000 : ℝ) ≤ 1 - (1 - p 0) * (1 - p 1) := by
    rw [← hp0, rankSeq_projection]
    have hc := prob_add_prob_not hν_tr_prob (fun S => 1 ≤ (F_A ∩ S).card)
    have h0 : prob ν_tr (fun S => (S ∩ F_A).card = 0) =
        prob ν_tr (fun S => ¬ 1 ≤ (F_A ∩ S).card) :=
      prob_congr fun S _ => by rw [inter_comm S F_A]; omega
    linarith only [hsdA, hc, h0]
  have h2_ge : (469 / 1000 : ℝ) ≤ 1 - p 0 * p 1 := by
    rw [← hp2, rankSeq_projection]
    have hc := prob_add_prob_not hν_tr_prob (fun S => 2 ≤ (F_B ∩ S).card)
    have h2 : prob ν_tr (fun S => (S ∩ F_A).card = 2) =
        prob ν_tr (fun S => ¬ 2 ≤ (F_B ∩ S).card) := by
      refine prob_congr fun S hS => ?_
      obtain ⟨hcard3, hSsub, hB1⟩ := hν_tr_card S hS
      have hsplit : (F_A ∩ S).card + (F_B ∩ S).card = S.card := by
        rw [← hcard_union S, inter_eq_right.mpr hSsub]
      rw [inter_comm S F_A]; omega
    linarith only [hsdB, hc, h2]
  have hcond_ge : (395 / 1000 : ℝ) ≤ rankSeq ν₂ 1 := by
    rw [hp1]; exact bernoulli2_prob_eq_one_ge_0395 h1_ge h2_ge
  have hfinal_eq : prob ν (fun T => (F_A ∩ T).card = 1 ∧ (F_B ∩ T).card = 2) =
      rankSeq ν' 3 * rankSeq ν₂ 1 := by
    have hrank_ν₂ : rankSeq ν₂ 1 =
        prob ν (fun T => (F_A ∩ T).card = 1 ∧ (F_B ∩ T).card = 2) / rankSeq ν' 3 := by
      dsimp only [ν₂, ν_tr]
      rw [rankSeq_projection, truncation_eq_cond, prob_cond_eq_div]
      change prob ν' (fun S => (S ∩ F_A).card = 1 ∧ S.card = 3) / rankSeq ν' 3 = _
      congr 1
      dsimp only [ν']
      rw [prob_projection]
      refine prob_congr fun T _ => ?_
      have h1 : (T ∩ (F_A ∪ F_B)) ∩ F_A = F_A ∩ T := by
        ext e; simp only [mem_inter, mem_union]; tauto
      rw [h1, inter_comm T (F_A ∪ F_B), hcard_union T]; omega
    rw [hrank_ν₂, mul_div_cancel₀ _ hrank3_pos.ne']
  rw [hfinal_eq, hrank3]
  nlinarith only [hS2_ge, hcond_ge, hε₁₂_pos]

end MetricTSP
