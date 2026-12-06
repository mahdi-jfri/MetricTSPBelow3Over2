module

public import MetricTSP.Basic.Measures
public import MetricTSP.Basic.BernoulliSum
public import MetricTSP.Cited.StronglyRayleigh
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import MetricTSP.Cited.Proofs.Hoeffding
import MetricTSP.Cited.Proofs.RankSeq
import MetricTSP.Cited.Proofs.StronglyRayleigh
import MetricTSP.Prelim.BernoulliSumLaw
import MetricTSP.Prelim.BernoulliSums
import MetricTSP.Prelim.Poisson
import MetricTSP.Gurvits.UpDownTruncation
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Bernoulli-sum, stochastic-dominance, and numerical helpers for Section 5.3

This file provides the Bernoulli-sum lower bounds, elementary exponential/power estimates,
two-Bernoulli optimization, and stochastic-dominance truncation bound used in Lemmas 5.15–5.17:

* Exponential and `rpow` estimates: `exp_neg_half_le`, `exp_neg_04994_le`, `exp_neg_09989_le`,
  `exp_neg_half_ge`, `exp_neg_12_ge`, `exp_neg_15_ge`, `exp_neg_2_ge`, `exp_neg_2003_ge`,
  `exp_neg_25_ge`, `rpow_ge_of_exp_le`.
* `bernoulliSum_prob_ge_one` and `bernoulliSum_prob_ge_of_ge`: for `X ~ BS(p)` with `p ≥ 0`,
  `1 - exp(-p) ≤ P[X ≥ 1]` (directly from `1 - x ≤ exp(-x)`, without requiring `k = ⌈p⌉`).
* `bernoulliSum_prob_le_one_ge_seven_sixteenths`: for `X ~ BS(q)` with `q ≤ 3/2`,
  `7/16 ≤ P[X ≤ 1]` (via Theorem 2.15, `probabilistic.tex:166`).
* `bernoulliSum_prob_eq_one_ge_0582`: for `X ~ BS(q)` with `0.997 ≤ q ≤ 1.94`,
  `0.0582 ≤ P[X = 1]` (via Theorem 2.15, `probabilistic.tex:284`).
* `bernoulli2_prob_eq_one_ge_0395`: for two independent Bernoullis with parameters `p₁, p₂ ∈ [0, 1]`
  satisfying `1 - (1 - p₁)(1 - p₂) ≥ 0.469` and `1 - p₁ p₂ ≥ 0.469`, we have
  `p₁(1 - p₂) + (1 - p₁)p₂ ≥ 0.395` (`probabilistic.tex:182`).
* `prob_upward_and_le_le_truncation`: for an SR probability measure `ν`, upward event `E`, and
  `rankSeq ν n > 0`, `P_ν[E ∧ |S| ≤ n] ≤ P_ν[E | |S| = n]` (`probabilistic.tex:177–178`).
-/

public section

namespace MetricTSP

open Finset

/-! ### Elementary exponential and `rpow` numerical bounds -/

theorem one_sub_le_exp_neg (x : ℝ) : 1 - x ≤ Real.exp (-x) := by
  linarith [Real.add_one_le_exp (-x)]

private theorem exp_neg_le_of_taylor6 {x c : ℝ} (hx : 0 ≤ x) (hc : 0 < c)
    (hsum : 1 / c ≤ 1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 + x ^ 5 / 120) :
    Real.exp (-x) ≤ c := by
  have ht := Real.sum_le_exp_of_nonneg hx 6
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at ht
  norm_num at ht
  have hexp : 1 / c ≤ Real.exp x := by linarith
  rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos x) hc]
  simpa [one_div] using hexp

theorem exp_neg_half_le : Real.exp (-(1 / 2 : ℝ)) ≤ 6066 / 10000 :=
  exp_neg_le_of_taylor6 (by norm_num) (by norm_num) (by norm_num)

theorem exp_neg_04994_le : Real.exp (-(4994 / 10000 : ℝ)) ≤ 61 / 100 :=
  exp_neg_le_of_taylor6 (by norm_num) (by norm_num) (by norm_num)

theorem exp_neg_09989_le : Real.exp (-(9989 / 10000 : ℝ)) ≤ 37 / 100 :=
  exp_neg_le_of_taylor6 (by norm_num) (by norm_num) (by norm_num)

private theorem exp_pos_lt_of_pow {x b : ℝ} {n : ℕ} (hb : 0 ≤ b)
    (hpow : Real.exp ((n : ℝ) * x) < b ^ n) : Real.exp x < b := by
  have h1 : (Real.exp x) ^ n < b ^ n := by rwa [← Real.exp_nat_mul]
  by_contra hle
  push Not at hle
  exact absurd (pow_le_pow_left₀ hb hle n) (not_le.mpr h1)

theorem exp_neg_half_ge : (6 / 10 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
  have he1 : Real.exp 1 < 27183 / 10000 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hlt : Real.exp (1 / 2 : ℝ) < 10 / 6 := by
    refine exp_pos_lt_of_pow (n := 2) (by norm_num) ?_
    have hmul : ((2 : ℕ) : ℝ) * (1 / 2 : ℝ) = 1 := by norm_num
    rw [hmul]; linarith
  rw [Real.exp_neg, le_inv_comm₀ (by norm_num) (Real.exp_pos _)]
  linarith

theorem exp_neg_12_ge : (3 / 10 : ℝ) ≤ Real.exp (-(12 / 10 : ℝ)) := by
  have he1 : Real.exp 1 < 27183 / 10000 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have he6 : Real.exp 6 < (10 / 3 : ℝ) ^ 5 := by
    have h6 : Real.exp 6 = (Real.exp 1) ^ 6 := by
      rw [← Real.exp_nat_mul]; norm_num
    rw [h6]
    have hpow : (Real.exp 1) ^ 6 < (27183 / 10000 : ℝ) ^ 6 :=
      pow_lt_pow_left₀ he1 (Real.exp_pos 1).le (by omega)
    linarith [show (27183 / 10000 : ℝ) ^ 6 < (10 / 3 : ℝ) ^ 5 by norm_num]
  have hlt : Real.exp (12 / 10 : ℝ) < 10 / 3 := by
    refine exp_pos_lt_of_pow (n := 5) (by norm_num) ?_
    have hmul : ((5 : ℕ) : ℝ) * (12 / 10 : ℝ) = 6 := by norm_num
    rw [hmul]; exact he6
  rw [Real.exp_neg, le_inv_comm₀ (by norm_num) (Real.exp_pos _)]
  linarith

theorem exp_neg_15_ge : (22 / 100 : ℝ) ≤ Real.exp (-(3 / 2 : ℝ)) := by
  have he1 : Real.exp 1 < 27183 / 10000 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have he3 : Real.exp 3 < (100 / 22 : ℝ) ^ 2 := by
    have h3 : Real.exp 3 = (Real.exp 1) ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
    rw [h3]
    have hpow : (Real.exp 1) ^ 3 < (27183 / 10000 : ℝ) ^ 3 :=
      pow_lt_pow_left₀ he1 (Real.exp_pos 1).le (by omega)
    linarith [show (27183 / 10000 : ℝ) ^ 3 < (100 / 22 : ℝ) ^ 2 by norm_num]
  have hlt : Real.exp (3 / 2 : ℝ) < 100 / 22 := by
    refine exp_pos_lt_of_pow (n := 2) (by norm_num) ?_
    have hmul : ((2 : ℕ) : ℝ) * (3 / 2 : ℝ) = 3 := by norm_num
    rw [hmul]; exact he3
  rw [Real.exp_neg, le_inv_comm₀ (by norm_num) (Real.exp_pos _)]
  linarith

theorem exp_neg_2_ge : (13 / 100 : ℝ) ≤ Real.exp (-2 : ℝ) := by
  have he1 : Real.exp 1 < 27183 / 10000 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have h2 : Real.exp 2 = (Real.exp 1) ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
  have hlt : Real.exp 2 < 100 / 13 := by
    rw [h2]
    have hpow : (Real.exp 1) ^ 2 < (27183 / 10000 : ℝ) ^ 2 :=
      pow_lt_pow_left₀ he1 (Real.exp_pos 1).le (by omega)
    linarith [show (27183 / 10000 : ℝ) ^ 2 < (100 / 13 : ℝ) by norm_num]
  rw [Real.exp_neg, le_inv_comm₀ (by norm_num) (Real.exp_pos _)]
  linarith

theorem exp_neg_2003_ge : (134 / 1000 : ℝ) ≤ Real.exp (-(2003 / 1000 : ℝ)) := by
  have he1 : Real.exp 1 < 27183 / 10000 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have h2 : Real.exp 2 < (27183 / 10000 : ℝ) ^ 2 := by
    rw [show Real.exp 2 = (Real.exp 1) ^ 2 by rw [← Real.exp_nat_mul]; norm_num]
    exact pow_lt_pow_left₀ he1 (Real.exp_pos 1).le (by omega)
  have hsmall : Real.exp (3 / 1000 : ℝ) ≤ 1000 / 997 := by
    have h1 := one_sub_le_exp_neg (3 / 1000 : ℝ)
    rw [Real.exp_neg, le_inv_comm₀ (by norm_num) (Real.exp_pos _)] at h1
    linarith [show (1 - 3 / 1000 : ℝ)⁻¹ = 1000 / 997 by norm_num]
  have htot : Real.exp (2003 / 1000 : ℝ) < 1000 / 134 := by
    rw [show (2003 / 1000 : ℝ) = 2 + 3 / 1000 by norm_num, Real.exp_add]
    have hmul : Real.exp 2 * Real.exp (3 / 1000 : ℝ) <
        (27183 / 10000 : ℝ) ^ 2 * (1000 / 997 : ℝ) := by
      nlinarith [Real.exp_pos (3 / 1000 : ℝ)]
    linarith [show (27183 / 10000 : ℝ) ^ 2 * (1000 / 997 : ℝ) < 1000 / 134 by norm_num]
  rw [Real.exp_neg, le_inv_comm₀ (by norm_num) (Real.exp_pos _)]
  linarith

theorem exp_neg_25_ge : (8 / 100 : ℝ) ≤ Real.exp (-(5 / 2 : ℝ)) := by
  have he1 : Real.exp 1 < 27183 / 10000 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have he5 : Real.exp 5 < (100 / 8 : ℝ) ^ 2 := by
    have h5 : Real.exp 5 = (Real.exp 1) ^ 5 := by rw [← Real.exp_nat_mul]; norm_num
    rw [h5]
    have hpow : (Real.exp 1) ^ 5 < (27183 / 10000 : ℝ) ^ 5 :=
      pow_lt_pow_left₀ he1 (Real.exp_pos 1).le (by omega)
    linarith [show (27183 / 10000 : ℝ) ^ 5 < (100 / 8 : ℝ) ^ 2 by norm_num]
  have hlt : Real.exp (5 / 2 : ℝ) < 100 / 8 := by
    refine exp_pos_lt_of_pow (n := 2) (by norm_num) ?_
    have hmul : ((2 : ℕ) : ℝ) * (5 / 2 : ℝ) = 5 := by norm_num
    rw [hmul]; exact he5
  rw [Real.exp_neg, le_inv_comm₀ (by norm_num) (Real.exp_pos _)]
  linarith

/-- Lower bound on `a ^ t` from `exp (-c) ≤ a`: `1 - c * t ≤ a ^ t` for `a > 0, t ≥ 0`. -/
theorem rpow_ge_of_exp_le {a c t : ℝ} (ha : 0 < a) (ht : 0 ≤ t) (hexp : Real.exp (-c) ≤ a) :
    1 - c * t ≤ a ^ t := by
  rw [Real.rpow_def_of_pos ha]
  have hlog : -c ≤ Real.log a := by
    have h := Real.log_le_log (Real.exp_pos (-c)) hexp
    rwa [Real.log_exp] at h
  have h1 : -(c * t) ≤ Real.log a * t := by nlinarith
  exact le_trans (one_sub_le_exp_neg (c * t)) (Real.exp_le_exp.mpr h1)

/-! ### Bernoulli-sum lower bounds -/

/-- For any `X ~ BS(p)` with `p ≥ 0`, `P[X ≥ 1] ≥ 1 - e^{-p}`. Used in Lemma 5.16 Case 1 in place
of Lemma 2.22 (`probabilistic.tex:163`). See `corrections/paper.md`, "Lemma 5.16, large `k` and
the use of Lemma 2.22". -/
theorem bernoulliSum_prob_ge_one {X : ℕ → ℝ} {p : ℝ} (hX : IsBernoulliSum X p) :
    1 - Real.exp (-p) ≤ lawProb X (1 ≤ ·) := by
  obtain ⟨n, _, q, hq, hsum, rfl⟩ := hX
  have hcompl : lawProb (bernoulliSumLaw q) (1 ≤ ·) + bernoulliSumLaw q 0 = 1 := by
    have h1 := isBernoulliSum_lawProb_add_compl ⟨n, by omega, q, hq, hsum, rfl⟩ (fun k => 1 ≤ k)
    have hnot : lawProb (bernoulliSumLaw q) (fun k => ¬ 1 ≤ k) = bernoulliSumLaw q 0 := by
      rw [lawProb_bernoulliSumLaw_eq_sum]
      rw [Finset.sum_eq_single 0]
      · simp
      · intro k _ hk; simp [show ¬ ¬ 1 ≤ k by omega]
      · intro h0; exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ n)) h0
    linarith
  have h0 : bernoulliSumLaw q 0 = ∏ i : Fin n, (1 - q i) := by
    unfold bernoulliSumLaw
    have hfilt : (univ : Finset (Finset (Fin n))).filter (fun S => S.card = 0) = {∅} := by
      ext S; simp [Finset.card_eq_zero]
    rw [hfilt, Finset.sum_singleton]
    simp
  have hprod : ∏ i : Fin n, (1 - q i) ≤ Real.exp (-p) := by
    have hle : ∀ s : Finset (Fin n), ∏ i ∈ s, (1 - q i) ≤ ∏ i ∈ s, Real.exp (-(q i)) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a t hat ih =>
        rw [Finset.prod_insert hat, Finset.prod_insert hat]
        have h1 : 0 ≤ 1 - q a := by linarith [(hq a).2]
        have h2 : 1 - q a ≤ Real.exp (-(q a)) := one_sub_le_exp_neg (q a)
        have h3 : 0 ≤ ∏ x ∈ t, (1 - q x) := Finset.prod_nonneg fun x _ => by linarith [(hq x).2]
        exact mul_le_mul h2 ih h3 (le_trans h1 h2)
    calc ∏ i : Fin n, (1 - q i)
        ≤ ∏ i : Fin n, Real.exp (-(q i)) := hle univ
      _ = Real.exp (∑ i : Fin n, -(q i)) := (Real.exp_sum _ _).symm
      _ = Real.exp (-p) := by rw [Finset.sum_neg_distrib, hsum]
  linarith

/-- Shifted version: if `X ~ BS(p)` satisfies `X ≥ a` almost surely and `a + δ ≤ p`, then
`1 - e^{-δ} ≤ P[X ≥ a + 1]`. Used in Lemma 5.16 Case 1 in place of Lemma 2.22
(`probabilistic.tex:163`). See `corrections/paper.md`, "Lemma 5.16, large `k` and the use of
Lemma 2.22". -/
theorem bernoulliSum_prob_ge_of_ge {X : ℕ → ℝ} {p δ : ℝ} {a : ℕ}
    (hX : IsBernoulliSum X p) (hge : lawProb X (a ≤ ·) = 1) (hδ : (a : ℝ) + δ ≤ p) :
    1 - Real.exp (-δ) ≤ lawProb X (a + 1 ≤ ·) := by
  obtain ⟨_, Y, hY, hshift, hzero⟩ := bernoulliSum_shift_of_ge hX hge
  have h1 := bernoulliSum_prob_ge_one hY
  have hmono : 1 - Real.exp (-δ) ≤ 1 - Real.exp (-(p - (a : ℝ))) := by
    have := Real.exp_le_exp.mpr (by linarith : -(p - (a : ℝ)) ≤ -δ)
    linarith
  have heq : lawProb Y (1 ≤ ·) = lawProb X (a + 1 ≤ ·) := by
    obtain ⟨nX, _, qX, _, _, hX_eq⟩ := hX
    obtain ⟨nY, _, qY, _, _, hY_eq⟩ := hY
    rw [hY_eq, lawProb_bernoulliSumLaw_eq_sum, hX_eq, lawProb_bernoulliSumLaw_eq_sum]
    have hX_gt : ∀ k, nX < k → X k = 0 := fun k hk => hX_eq ▸ bernoulliSumLaw_eq_zero_of_gt qX hk
    have hY_gt : ∀ k, nY < k → Y k = 0 := fun k hk => hY_eq ▸ bernoulliSumLaw_eq_zero_of_gt qY hk
    let M := max nX (nY + a) + 1
    have hL : ∑ k ∈ range (nY + 1), (if 1 ≤ k then bernoulliSumLaw qY k else 0) =
        ∑ k ∈ range M, (if 1 ≤ k then Y k else 0) := by
      rw [← hY_eq]
      refine Finset.sum_subset (range_mono (by omega)) fun k _ hk => ?_
      have hgt : nY < k := by rw [mem_range] at hk; omega
      simp [hY_gt k hgt]
    have hR : ∑ k ∈ range (nX + 1), (if a + 1 ≤ k then bernoulliSumLaw qX k else 0) =
        ∑ k ∈ range (M + a), (if a + 1 ≤ k then X k else 0) := by
      rw [← hX_eq]
      refine Finset.sum_subset (range_mono (by omega)) fun k _ hk => ?_
      have hgt : nX < k := by rw [mem_range] at hk; omega
      simp [hX_gt k hgt]
    rw [hL, hR]
    have hsplit : ∑ k ∈ range (M + a), (if a + 1 ≤ k then X k else 0) =
        ∑ k ∈ Finset.Ico a (M + a), (if a + 1 ≤ k then X k else 0) := by
      symm
      refine Finset.sum_subset (fun k hk => mem_range.mpr (mem_Ico.mp hk).2) fun k hk hnot => ?_
      rw [mem_range] at hk
      have hlt : k < a := by
        by_contra hge'; exact hnot (mem_Ico.mpr ⟨by omega, hk⟩)
      simp [show ¬ a + 1 ≤ k by omega]
    rw [hsplit]
    refine Finset.sum_nbij' (fun k => k + a) (fun k => k - a) ?_ ?_ ?_ ?_ ?_
    · intro k hk; rw [mem_range] at hk; rw [mem_Ico]; omega
    · intro k hk; rw [mem_Ico] at hk; rw [mem_range]; omega
    · intro k _; omega
    · intro k hk; rw [mem_Ico] at hk; omega
    · intro k _
      have hiff : a + 1 ≤ k + a ↔ 1 ≤ k := by omega
      simp only [hiff, hshift k]
  linarith

/-- Helper: `(1 - q / m) ^ (m - 1) * (1 + (m - 1) * (q / m)) ≥ 7 / 16` for `m ≥ 2` and
`0 ≤ q ≤ 3 / 2`. -/
private theorem binom_le_one_ge_seven_sixteenths {m : ℕ} {q : ℝ}
    (hm : 2 ≤ m) (hq0 : 0 ≤ q) (hq15 : q ≤ 3 / 2) :
    (7 / 16 : ℝ) ≤ (1 - q / (m : ℝ)) ^ (m - 1) * (1 + ((m - 1 : ℕ) : ℝ) * (q / (m : ℝ))) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hm_sub : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
  -- First show the expression is decreasing in `q` on `[0, 3/2]`, so it suffices to check `q = 3/2`.
  have hmono : (1 - (3 / 2 : ℝ) / (m : ℝ)) ^ (m - 1) *
        (1 + ((m - 1 : ℕ) : ℝ) * ((3 / 2 : ℝ) / (m : ℝ))) ≤
      (1 - q / (m : ℝ)) ^ (m - 1) * (1 + ((m - 1 : ℕ) : ℝ) * (q / (m : ℝ))) := by
    let f : ℝ → ℝ := fun t => (1 - t / (m : ℝ)) ^ (m - 1) * (1 + ((m - 1 : ℕ) : ℝ) * (t / (m : ℝ)))
    have hderiv : ∀ t ∈ Set.Icc (0 : ℝ) (3 / 2),
        HasDerivAt f (-(((m - 1 : ℕ) : ℝ) * t / (m : ℝ)) * (1 - t / (m : ℝ)) ^ (m - 2)) t := by
      intro t _
      have h1 : HasDerivAt (fun t : ℝ => 1 - t / (m : ℝ)) (-(1 / (m : ℝ))) t := by
        have h1a := (hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_id t).div_const (m : ℝ))
        have hval : (0 : ℝ) - 1 / (m : ℝ) = -(1 / (m : ℝ)) := by ring
        rw [hval] at h1a
        exact h1a
      have h2 : HasDerivAt (fun t : ℝ => (1 - t / (m : ℝ)) ^ (m - 1))
          (((m - 1 : ℕ) : ℝ) * (1 - t / (m : ℝ)) ^ (m - 1 - 1) * (-(1 / (m : ℝ)))) t :=
        h1.pow (m - 1)
      have h3 : HasDerivAt (fun t : ℝ => 1 + ((m - 1 : ℕ) : ℝ) * (t / (m : ℝ)))
          (((m - 1 : ℕ) : ℝ) / (m : ℝ)) t := by
        have h3a := (hasDerivAt_const t (1 : ℝ)).add
          (((hasDerivAt_id t).div_const (m : ℝ)).const_mul ((m - 1 : ℕ) : ℝ))
        have hfun : (fun x : ℝ => 1 + ((m - 1 : ℕ) : ℝ) * (id x / (m : ℝ))) =
            (fun t : ℝ => 1 + ((m - 1 : ℕ) : ℝ) * (t / (m : ℝ))) := rfl
        have hval : (0 : ℝ) + ((m - 1 : ℕ) : ℝ) * (1 / (m : ℝ)) = ((m - 1 : ℕ) : ℝ) / (m : ℝ) := by
          ring
        rw [hval] at h3a
        exact h3a
      have hprod := h2.mul h3
      convert hprod using 1
      have hpow : (1 - t / (m : ℝ)) ^ (m - 1) = (1 - t / (m : ℝ)) ^ (m - 2) * (1 - t / (m : ℝ)) := by
        have heq : m - 1 = (m - 2) + 1 := by omega
        rw [heq, pow_succ]
      have hsub2 : m - 1 - 1 = m - 2 := by omega
      rw [hsub2, hpow, hm_sub]
      field_simp [hm_pos.ne']
      ring
    have hanti : AntitoneOn f (Set.Icc (0 : ℝ) (3 / 2)) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc _ _)
        (fun t ht => (hderiv t ht).continuousAt.continuousWithinAt)
        (fun t ht => (hderiv t (interior_subset ht)).differentiableAt.differentiableWithinAt) ?_
      intro t ht
      have ht' := interior_subset ht
      rw [(hderiv t ht').deriv]
      have hbase : 0 ≤ 1 - t / (m : ℝ) := by
        have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
        rw [sub_nonneg, div_le_one hm_pos]
        linarith [ht'.2]
      have hpow_nn : 0 ≤ (1 - t / (m : ℝ)) ^ (m - 2) := pow_nonneg hbase _
      have hcoef : 0 ≤ ((m - 1 : ℕ) : ℝ) * t / (m : ℝ) := by
        have h1 : (0 : ℝ) ≤ ((m - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
        exact div_nonneg (mul_nonneg h1 ht'.1) hm_pos.le
      nlinarith
    exact hanti ⟨hq0, hq15⟩ ⟨by norm_num, le_rfl⟩ hq15
  refine le_trans ?_ hmono
  -- Now prove for `q = 3 / 2`: direct check for `m ≤ 8`, Fact 2.20 for `m ≥ 9`.
  by_cases hm9 : m < 9
  · interval_cases m <;> norm_num
  · have hm_ge : 9 ≤ m := by omega
    have h220 := fact_2_20 (k := 2) (t := m) (p := 3 / 2) (by omega) (by omega)
      (by norm_num) (by norm_num)
    have hIco : Finset.Ico 1 2 = ({1} : Finset ℕ) := by decide
    rw [hIco, Finset.prod_singleton, Nat.cast_one] at h220
    have he15 : (22 / 100 : ℝ) ≤ Real.exp (-(3 / 2 : ℝ)) := exp_neg_15_ge
    have hm1_pos : (0 : ℝ) < 1 - 1 / (m : ℝ) := by
      have hmR : (9 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge
      rw [sub_pos, div_lt_one hm_pos]; linarith
    have hpow_ge : (22 / 100 : ℝ) / (1 - 1 / (m : ℝ)) ≤ (1 - (3 / 2 : ℝ) / (m : ℝ)) ^ (m - 2) := by
      rw [div_le_iff₀ hm1_pos]
      linarith [h220, he15]
    have hsplit : (1 - (3 / 2 : ℝ) / (m : ℝ)) ^ (m - 1) =
        (1 - (3 / 2 : ℝ) / (m : ℝ)) ^ (m - 2) * (1 - (3 / 2 : ℝ) / (m : ℝ)) := by
      rw [show m - 1 = (m - 2) + 1 by omega, pow_succ]
    rw [hsplit, hm_sub]
    have hmR : (9 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge
    have hfac1 : 0 ≤ 1 - (3 / 2 : ℝ) / (m : ℝ) := by
      rw [sub_nonneg, div_le_one hm_pos]; linarith
    have hfac2 : 0 ≤ 1 + ((m : ℝ) - 1) * ((3 / 2 : ℝ) / (m : ℝ)) := by
      have : (0 : ℝ) ≤ (m : ℝ) - 1 := by linarith
      positivity
    have hstep1 : (22 / 100 : ℝ) / (1 - 1 / (m : ℝ)) * (1 - (3 / 2 : ℝ) / (m : ℝ)) *
        (1 + ((m : ℝ) - 1) * ((3 / 2 : ℝ) / (m : ℝ))) ≤
        (1 - (3 / 2 : ℝ) / (m : ℝ)) ^ (m - 2) * (1 - (3 / 2 : ℝ) / (m : ℝ)) *
        (1 + ((m : ℝ) - 1) * ((3 / 2 : ℝ) / (m : ℝ))) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hpow_ge hfac1) hfac2
    refine le_trans ?_ hstep1
    have hden_pos : (0 : ℝ) < (m : ℝ) * ((m : ℝ) - 1) := by nlinarith
    have hsimp : (22 / 100 : ℝ) / (1 - 1 / (m : ℝ)) * (1 - (3 / 2 : ℝ) / (m : ℝ)) *
        (1 + ((m : ℝ) - 1) * ((3 / 2 : ℝ) / (m : ℝ))) =
        (22 / 100 : ℝ) * (((m : ℝ) - 3 / 2) * (5 / 2 * (m : ℝ) - 3 / 2)) /
          ((m : ℝ) * ((m : ℝ) - 1)) := by
      field_simp [hm_pos.ne', (show (m : ℝ) - 1 ≠ 0 by linarith)]
      ring
    rw [hsimp, le_div_iff₀ hden_pos]
    nlinarith

/-- Hoeffding bound used in Lemma 5.16 (`probabilistic.tex:166`):
for any `X ~ BS(q)` with `q ≤ 3/2`, `P[X ≤ 1] ≥ 7/16`. -/
theorem bernoulliSum_prob_le_one_ge_seven_sixteenths {X : ℕ → ℝ} {q : ℝ}
    (hX : IsBernoulliSum X q) (hq : q ≤ 3 / 2) :
    (7 / 16 : ℝ) ≤ lawProb X (· ≤ 1) := by
  obtain ⟨n, hn, p, hp, hsum, rfl⟩ := hX
  have hq0 : 0 ≤ q := hsum ▸ Finset.sum_nonneg fun i _ => (hp i).1
  have hqn : q ≤ (n : ℝ) := by
    rw [← hsum]
    calc ∑ i : Fin n, p i ≤ ∑ _i : Fin n, (1 : ℝ) := Finset.sum_le_sum fun i _ => (hp i).2
      _ = (n : ℝ) := by simp
  let g : ℕ → ℝ := fun k => if k ≤ 1 then 1 else 0
  obtain ⟨pStar, x, hx0, hx1, hpStar, hsumStar, hmin⟩ :=
    (theorem_2_15 n q hq0 hqn g).1
  have hlaw_eq : ∀ r : Fin n → ℝ,
      lawProb (bernoulliSumLaw r) (· ≤ 1) =
        ∑ k ∈ range (n + 1), bernoulliSumLaw r k * g k := fun r => by
    rw [lawProb_bernoulliSumLaw_eq_sum]
    refine Finset.sum_congr rfl fun k _ => by dsimp only [g]; split_ifs <;> ring
  rw [hlaw_eq p]
  refine le_trans ?_ (hmin p hp hsum)
  rw [← hlaw_eq pStar]
  have hlaw_val : lawProb (bernoulliSumLaw pStar) (· ≤ 1) =
      bernoulliSumLaw pStar 0 + bernoulliSumLaw pStar 1 := by
    rw [lawProb_bernoulliSumLaw_eq_sum]
    have hsub : ({0, 1} : Finset ℕ) ⊆ range (n + 1) := by
      intro k hk
      simp only [mem_insert, mem_singleton] at hk
      rw [mem_range]; omega
    rw [← Finset.sum_subset hsub]
    · simp
    · intro k _ hk
      simp only [mem_insert, mem_singleton, not_or] at hk
      have hnot : ¬ k ≤ 1 := by omega
      simp [hnot]
  rw [hlaw_val, bernoulliSumLaw_three_val hx0.ne' hx1.ne hpStar 0,
    bernoulliSumLaw_three_val hx0.ne' hx1.ne hpStar 1]
  set ℓ := (univ.filter fun i : Fin n => pStar i = 1).card
  set m := (univ.filter fun i : Fin n => pStar i = x).card
  have hq_eq : (ℓ : ℝ) + (m : ℝ) * x = q := by
    have hs := sum_three_val hx0.ne' hx1.ne hpStar
    linarith
  have hℓ_le : ℓ ≤ 1 := by
    have hm0 : (0 : ℝ) ≤ (m : ℝ) * x := mul_nonneg (Nat.cast_nonneg m) hx0.le
    have hlt2 : (ℓ : ℝ) < 2 := by linarith
    have hlt2' : ℓ < 2 := by exact_mod_cast hlt2
    omega
  have hℓ_cases : ℓ = 0 ∨ ℓ = 1 := by omega
  rcases hℓ_cases with hℓ0 | hℓ1
  · -- `ℓ = 0`: `m * x = q ≤ 3/2`.
    simp only [hℓ0, Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero, bernoulliSumLaw_const,
      Nat.choose_zero_right, Nat.cast_one, pow_zero, one_mul, Nat.choose_one_right, pow_one]
    by_cases hm0 : m = 0
    · simp [hm0]; norm_num
    · by_cases hm1 : m = 1
      · simp [hm1]; linarith
      · have hm2 : 2 ≤ m := by omega
        have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
        have hx_eq : x = q / (m : ℝ) := by
          rw [hℓ0, Nat.cast_zero, zero_add] at hq_eq
          exact eq_div_of_mul_eq hm_pos.ne' (by linarith)
        rw [hx_eq]
        have hfact : (1 - q / (m : ℝ)) ^ m + (m : ℝ) * (q / (m : ℝ)) * (1 - q / (m : ℝ)) ^ (m - 1) =
            (1 - q / (m : ℝ)) ^ (m - 1) * (1 + ((m - 1 : ℕ) : ℝ) * (q / (m : ℝ))) := by
          have hpow : (1 - q / (m : ℝ)) ^ m =
              (1 - q / (m : ℝ)) ^ (m - 1) * (1 - q / (m : ℝ)) := by
            have hm' : m = (m - 1) + 1 := by omega
            conv_lhs => rw [hm']
            rw [pow_succ, ← hm']
          rw [hpow, Nat.cast_sub (by omega), Nat.cast_one]
          ring
        rw [hfact]
        exact binom_le_one_ge_seven_sixteenths hm2 hq0 hq
  · -- `ℓ = 1`: `1 + m * x = q`, so `m * x ≤ 1/2` and `P[≤ 1] = (1 - x)^m ≥ 1 - m * x ≥ 1/2 ≥ 7/16`.
    simp only [hℓ1, Nat.zero_lt_one, ↓reduceIte, lt_self_iff_false, Nat.sub_self, zero_add,
      bernoulliSumLaw_const, Nat.choose_zero_right, Nat.cast_one, pow_zero, one_mul, Nat.sub_zero]
    have hmx : (m : ℝ) * x ≤ 1 / 2 := by
      rw [hℓ1, Nat.cast_one] at hq_eq; linarith
    have hbern : 1 - (m : ℝ) * x ≤ (1 - x) ^ m := by
      have := one_add_mul_le_pow (a := -x) (by linarith) m
      rw [← sub_eq_add_neg] at this
      linarith
    linarith

/-- Hoeffding bound used in Lemma 5.17 (`probabilistic.tex:284`):
for any `X ~ BS(q)` with `0.997 ≤ q ≤ 1.94`, `P[X = 1] ≥ 0.0582`. -/
theorem bernoulliSum_prob_eq_one_ge_0582 {X : ℕ → ℝ} {q : ℝ}
    (hX : IsBernoulliSum X q) (hq_lo : 997 / 1000 ≤ q) (hq_hi : q ≤ 194 / 100) :
    (582 / 10000 : ℝ) ≤ X 1 := by
  obtain ⟨n, hn, p, hp, hsum, rfl⟩ := hX
  have hq0 : 0 ≤ q := by linarith
  have hqn : q ≤ (n : ℝ) := by
    rw [← hsum]
    calc ∑ i : Fin n, p i ≤ ∑ _i : Fin n, (1 : ℝ) := Finset.sum_le_sum fun i _ => (hp i).2
      _ = (n : ℝ) := by simp
  let g : ℕ → ℝ := fun k => if k = 1 then 1 else 0
  obtain ⟨pStar, x, hx0, hx1, hpStar, hsumStar, hmin⟩ :=
    (theorem_2_15 n q hq0 hqn g).1
  have hval_eq : ∀ r : Fin n → ℝ,
      bernoulliSumLaw r 1 = ∑ k ∈ range (n + 1), bernoulliSumLaw r k * g k := fun r => by
    rw [Finset.sum_eq_single 1]
    · simp [g]
    · intro k _ hk; simp [g, hk]
    · intro h1; exact absurd (mem_range.mpr (by omega)) h1
  rw [hval_eq p]
  refine le_trans ?_ (hmin p hp hsum)
  rw [← hval_eq pStar, bernoulliSumLaw_three_val hx0.ne' hx1.ne hpStar 1]
  set ℓ := (univ.filter fun i : Fin n => pStar i = 1).card
  set m := (univ.filter fun i : Fin n => pStar i = x).card
  have hq_eq : (ℓ : ℝ) + (m : ℝ) * x = q := by
    have hs := sum_three_val hx0.ne' hx1.ne hpStar
    linarith
  have hℓ_le : ℓ ≤ 1 := by
    have hm0 : (0 : ℝ) ≤ (m : ℝ) * x := mul_nonneg (Nat.cast_nonneg m) hx0.le
    have hlt2 : (ℓ : ℝ) < 2 := by linarith
    have hlt2' : ℓ < 2 := by exact_mod_cast hlt2
    omega
  have hℓ_cases : ℓ = 0 ∨ ℓ = 1 := by omega
  rcases hℓ_cases with hℓ0 | hℓ1
  · -- `ℓ = 0`: `m * x = q ∈ [0.997, 1.94]`, so `m ≥ 2` (as `x < 1`).
    simp only [hℓ0, Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero, bernoulliSumLaw_const,
      Nat.choose_one_right, pow_one]
    have hmx : (m : ℝ) * x = q := by rw [hℓ0, Nat.cast_zero, zero_add] at hq_eq; exact hq_eq
    have hm0 : m ≠ 0 := by
      intro h; rw [h] at hmx; simp at hmx; linarith
    by_cases hm1 : m = 1
    · rw [hm1] at hmx ⊢; simp at hmx ⊢; linarith
    · have hm2 : 2 ≤ m := by omega
      have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
      have hx_eq : x = q / (m : ℝ) := eq_div_of_mul_eq hm_pos.ne' (by linarith)
      rw [hmx, hx_eq]
      by_cases hm_eq2 : m = 2
      · rw [hm_eq2]; norm_num; nlinarith
      · have hm3 : 3 ≤ m := by omega
        by_cases hq1 : q ≤ 1
        · -- `q ∈ [0.997, 1]`, use Fact 2.20 with `k = 1`.
          have h220 := fact_2_20 (k := 1) (t := m) (p := q) (by omega) (by omega)
            (by push_cast; linarith) (by push_cast; linarith)
          have hIco : Finset.Ico 1 1 = ∅ := by decide
          rw [hIco, Finset.prod_empty, one_mul] at h220
          have he1 : (1 / 3 : ℝ) ≤ Real.exp (-q) := by
            have h1 : Real.exp (-1) ≤ Real.exp (-q) := Real.exp_le_exp.mpr (by linarith)
            have h2 : (1 / 3 : ℝ) ≤ Real.exp (-1) := by
              rw [Real.exp_neg, le_inv_comm₀ (by norm_num) (Real.exp_pos _)]
              linarith [Real.exp_one_lt_d9]
            linarith
          nlinarith
        · -- `q ∈ (1, 1.94]` and `m ≥ 3`, use Fact 2.20 with `k = 2`.
          have hq1' : 1 ≤ q := le_of_not_ge hq1
          have h220 := fact_2_20 (k := 2) (t := m) (p := q) (by omega) (by omega)
            (by push_cast; linarith) (by push_cast; linarith)
          have hIco : Finset.Ico 1 2 = ({1} : Finset ℕ) := by decide
          rw [hIco, Finset.prod_singleton, Nat.cast_one] at h220
          have he2 : (13 / 100 : ℝ) ≤ Real.exp (-q) :=
            le_trans exp_neg_2_ge (Real.exp_le_exp.mpr (by linarith))
          have hm1_pos : (0 : ℝ) < 1 - 1 / (m : ℝ) := by
            have hmR : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm3
            rw [sub_pos, div_lt_one hm_pos]; linarith
          have hpow_ge : (13 / 100 : ℝ) / (1 - 1 / (m : ℝ)) ≤ (1 - q / (m : ℝ)) ^ (m - 2) := by
            rw [div_le_iff₀ hm1_pos]; linarith
          have hsplit : (1 - q / (m : ℝ)) ^ (m - 1) =
              (1 - q / (m : ℝ)) ^ (m - 2) * (1 - q / (m : ℝ)) := by
            rw [show m - 1 = (m - 2) + 1 by omega, pow_succ]
          rw [hsplit]
          have hmR : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm3
          have hfac : 0 ≤ 1 - q / (m : ℝ) := by rw [sub_nonneg, div_le_one hm_pos]; linarith
          have hstep1 : q * ((13 / 100 : ℝ) / (1 - 1 / (m : ℝ)) * (1 - q / (m : ℝ))) ≤
              q * ((1 - q / (m : ℝ)) ^ (m - 2) * (1 - q / (m : ℝ))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpow_ge hfac) hq0
          refine le_trans ?_ hstep1
          have hratio : (1 - q / (m : ℝ)) / (1 - 1 / (m : ℝ)) = ((m : ℝ) - q) / ((m : ℝ) - 1) := by
            field_simp [hm_pos.ne', (show (m : ℝ) - 1 ≠ 0 by linarith)]
          have hratio_ge : (53 / 100 : ℝ) ≤ ((m : ℝ) - q) / ((m : ℝ) - 1) := by
            rw [le_div_iff₀ (by linarith : (0 : ℝ) < (m : ℝ) - 1)]
            nlinarith
          have hmul_eq : q * ((13 / 100 : ℝ) / (1 - 1 / (m : ℝ)) * (1 - q / (m : ℝ))) =
              q * (13 / 100 : ℝ) * ((1 - q / (m : ℝ)) / (1 - 1 / (m : ℝ))) := by ring
          rw [hmul_eq, hratio]
          nlinarith
  · -- `ℓ = 1`: `m * x = q - 1 ≤ 0.94`, so `P[X = 1] = (1 - x)^m ≥ 1 - m * x ≥ 0.06 ≥ 0.0582`.
    simp only [hℓ1, lt_self_iff_false, ↓reduceIte, Nat.sub_self, bernoulliSumLaw_const,
      Nat.choose_zero_right, Nat.cast_one, pow_zero, one_mul, Nat.sub_zero]
    have hmx : (m : ℝ) * x ≤ 94 / 100 := by rw [hℓ1, Nat.cast_one] at hq_eq; linarith
    have hbern : 1 - (m : ℝ) * x ≤ (1 - x) ^ m := by
      have := one_add_mul_le_pow (a := -x) (by linarith) m
      rw [← sub_eq_add_neg] at this
      linarith
    linarith

/-! ### Two-Bernoulli optimization for Lemma 5.16 Case 2 (`probabilistic.tex:182`) -/

/-- Algebraic minimization of `p₁(1 - p₂) + (1 - p₁)p₂` subject to `1 - (1 - p₁)(1 - p₂) ≥ 0.469`
and `1 - p₁ p₂ ≥ 0.469` (`probabilistic.tex:182`). -/
theorem bernoulli2_prob_eq_one_ge_0395 {p₁ p₂ : ℝ}
    (h1 : 469 / 1000 ≤ 1 - (1 - p₁) * (1 - p₂))
    (h2 : 469 / 1000 ≤ 1 - p₁ * p₂) :
    (395 / 1000 : ℝ) ≤ p₁ * (1 - p₂) + (1 - p₁) * p₂ := by
  let s := p₁ + p₂
  let r := p₁ * p₂
  let r' := (1 - p₁) * (1 - p₂)
  have hr : r ≤ 531 / 1000 := by dsimp only [r]; linarith
  have hr' : r' ≤ 531 / 1000 := by dsimp only [r']; linarith
  have hrel : r' = 1 - s + r := by dsimp only [r, r', s]; ring
  have htarget : p₁ * (1 - p₂) + (1 - p₁) * p₂ = 1 - (r + r') := by dsimp only [r, r']; ring
  rw [htarget]
  have ham1 : 4 * r ≤ s ^ 2 := by dsimp only [r, s]; nlinarith [sq_nonneg (p₁ - p₂)]
  have ham2 : 4 * r' ≤ (2 - s) ^ 2 := by dsimp only [r', s]; nlinarith [sq_nonneg (p₁ - p₂)]
  by_cases hs_hi : 1457 / 1000 ≤ s
  · linarith
  · by_cases hs_lo : s ≤ 543 / 1000
    · linarith
    · push Not at hs_hi hs_lo
      have hquad : s ^ 2 + (2 - s) ^ 2 ≤ 242 / 100 := by
        nlinarith [mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ s - 543 / 1000 by linarith)
          (show s - 1457 / 1000 ≤ 0 by linarith)]
      linarith

/-! ### Stochastic dominance helper for Lemma 5.16 Case 2 (`probabilistic.tex:177–178`) -/

/-- For an SR probability measure `ν`, upward event `E`, and `n` with `rankSeq ν n > 0`:
`P_ν[E ∧ |S| ≤ n] ≤ P_ν[E | |S| = n]`. -/
theorem prob_upward_and_le_le_truncation {ι : Type} [Fintype ι] [DecidableEq ι]
    {ν : Finset ι → ℝ} (hprob : IsProbMeasure ν) (hSR : IsStronglyRayleigh ν)
    {n : ℕ} (hn : 0 < rankSeq ν n) {E : Finset ι → Prop} (hup : IsUpwardEvent E) :
    prob ν (fun S => E S ∧ S.card ≤ n) ≤ prob (truncation ν n) E := by
  have hsplit : prob ν (fun S => E S ∧ S.card ≤ n) =
      prob ν (fun S => E S ∧ S.card < n) + prob ν (fun S => E S ∧ S.card = n) := by
    have hdisj : ∀ S, ¬ ((E S ∧ S.card < n) ∧ (E S ∧ S.card = n)) := fun _ h => by omega
    rw [← prob_or_of_disjoint hdisj]
    exact prob_congr fun S _ =>
      ⟨fun ⟨hE, hle⟩ => by rcases lt_or_eq_of_le hle with hlt | heq; exact Or.inl ⟨hE, hlt⟩; exact Or.inr ⟨hE, heq⟩,
       fun h => by rcases h with ⟨hE, hlt⟩ | ⟨hE, heq⟩; exact ⟨hE, hlt.le⟩; exact ⟨hE, heq.le⟩⟩
  have heq_part : prob ν (fun S => E S ∧ S.card = n) = prob (truncation ν n) E * rankSeq ν n := by
    rw [truncation_eq_cond, prob_cond_eq_div]
    exact (div_mul_cancel₀ _ hn.ne').symm
  have hlt_part : prob ν (fun S => E S ∧ S.card < n) ≤
      prob (truncation ν n) E * prob ν (fun S => S.card < n) := by
    by_cases hlt0 : prob ν (fun S => S.card < n) = 0
    · have h0 : prob ν (fun S => E S ∧ S.card < n) = 0 :=
        le_antisymm (le_trans (prob_mono hprob fun _ h => h.2) hlt0.le) (prob_nonneg hprob _)
      rw [h0, hlt0, mul_zero]
    · have hlt_pos : 0 < prob ν (fun S => S.card < n) :=
        lt_of_le_of_ne (prob_nonneg hprob _) (Ne.symm hlt0)
      have h := prob_cond_lt_le_truncation_upward theorem_2_10 srRankSeqLogConcave hprob hSR hn
        hlt_pos hup
      rw [prob_cond_eq_div, div_le_iff₀ hlt_pos] at h
      exact h
  have hsum_le1 : prob ν (fun S => S.card < n) + rankSeq ν n ≤ 1 := by
    have hdisj : ∀ S : Finset ι, ¬ (S.card < n ∧ S.card = n) := fun _ h => by omega
    rw [rankSeq, ← prob_or_of_disjoint hdisj]
    exact prob_le_one hprob _
  have htr_nn : 0 ≤ prob (truncation ν n) E :=
    prob_nonneg (isProbMeasure_truncation hprob hn) E
  nlinarith

end MetricTSP
