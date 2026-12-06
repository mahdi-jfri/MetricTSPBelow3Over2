module

public import MetricTSP.Basic.BernoulliSum
public import Mathlib.Analysis.Complex.Exponential

import MetricTSP.Prelim.BernoulliBounds
import MetricTSP.Prelim.Poisson
import MetricTSP.Cited.Proofs.Hoeffding
import MetricTSP.TwoOneOne.ExpBounds
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Point-probability bounds via Lemma 2.21 for Section 5.4 and Appendix A

Applications of Lemma 2.21 (`lemma_2_21` and `lemma_2_21_of_ge`) used across Appendix A:

* `bs_prob_eq_four_of_ge_two`: `P[X = 4] ≥ δ e^{-δ}` for `X ~ BS(q)`, `X ≥ 2` a.s.,
  `3 + δ ≤ q ≤ 4.01`, `0 < δ ≤ 0.01` (Lemma 5.21).
* `bs_prob_eq_three_of_ge_one`: `P[X = 3] ≥ 1/4` for `X ~ BS(q)`, `X ≥ 1` a.s.,
  `2.498 ≤ q ≤ 3.01` (Lemmas A.1 and 5.24).
* `bs_prob_eq_one_of_mean_mem`: `P[BS(q) = 1] ≥ 0.237` for `0.33 ≤ q ≤ 1.32` (Lemma 5.27).
-/

public section

namespace MetricTSP.TwoOneOne

open Finset

private lemma mul_exp_neg_mono : MonotoneOn (fun t : ℝ => t * Real.exp (-t)) (Set.Icc 0 1) :=
  monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
    (by fun_prop)
    (fun t _ => ((hasDerivAt_id t).mul ((Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t))).differentiableAt.differentiableWithinAt)
    (fun t ht => by
      have hd : HasDerivAt (fun s : ℝ => s * Real.exp (-s)) ((1 - t) * Real.exp (-t)) t := by
        have h := (hasDerivAt_id t).mul ((Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t))
        have hfun : (id * (Real.exp ∘ Neg.neg)) = fun s : ℝ => s * Real.exp (-s) := rfl
        rw [hfun] at h
        convert h using 1; simp; ring
      rw [hd.deriv]
      exact mul_nonneg (by linarith [(interior_subset ht).2]) (Real.exp_pos _).le)

private lemma mul_exp_neg_anti : AntitoneOn (fun t : ℝ => t * Real.exp (-t)) (Set.Ici 1) :=
  antitoneOn_of_deriv_nonpos (convex_Ici 1)
    (by fun_prop)
    (fun t _ => ((hasDerivAt_id t).mul ((Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t))).differentiableAt.differentiableWithinAt)
    (fun t ht => by
      have hd : HasDerivAt (fun s : ℝ => s * Real.exp (-s)) ((1 - t) * Real.exp (-t)) t := by
        have h := (hasDerivAt_id t).mul ((Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t))
        have hfun : (id * (Real.exp ∘ Neg.neg)) = fun s : ℝ => s * Real.exp (-s) := rfl
        rw [hfun] at h
        convert h using 1; simp; ring
      rw [hd.deriv]
      have ht1 : (1 : ℝ) ≤ t := interior_subset ht
      nlinarith [Real.exp_pos (-t)])

private lemma rpow_100_ge_98 {b : ℝ} (hb : 33 / 100 ≤ b) :
    (98 / 100 : ℝ) ≤ b ^ (1 / 100 : ℝ) := by
  have h1 : ((98 / 100 : ℝ) ^ (100 : ℕ)) ≤ 33 / 100 := by
    have h10 : (98 / 100 : ℝ) ^ 10 ≤ 82 / 100 := by norm_num
    have h20 : (98 / 100 : ℝ) ^ 20 ≤ (82 / 100) ^ 2 := by
      rw [show (20 : ℕ) = 10 * 2 by rfl, pow_mul]; exact pow_le_pow_left₀ (by positivity) h10 2
    have h100 : (98 / 100 : ℝ) ^ 100 ≤ ((82 / 100) ^ 2) ^ 5 := by
      rw [show (100 : ℕ) = 20 * 5 by rfl, pow_mul]; exact pow_le_pow_left₀ (by positivity) h20 5
    linarith [show ((82 / 100 : ℝ) ^ 2) ^ 5 ≤ 33 / 100 by norm_num]
  have h2 : (98 / 100 : ℝ) = ((98 / 100 : ℝ) ^ (100 : ℝ)) ^ (1 / 100 : ℝ) := by
    rw [← Real.rpow_mul (by norm_num)]; norm_num
  have h3 : (98 / 100 : ℝ) ^ (100 : ℝ) ≤ b := by
    rw [show (100 : ℝ) = ((100 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    linarith
  rw [h2]
  exact Real.rpow_le_rpow (by positivity) h3 (by norm_num)

/-- For `X ~ BS(q)` with `X ≥ 2` a.s., `3 + δ ≤ q ≤ 4.01`, `0 < δ ≤ 0.01`,
`δ * e^{-δ} ≤ X 4`. (Used in Lemma 5.21.) -/
theorem bs_prob_eq_four_of_ge_two {X : ℕ → ℝ} {q δ : ℝ}
    (hX : IsBernoulliSum X q) (hge2 : lawProb X (2 ≤ ·) = 1)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 100) (hq_lo : 3 + δ ≤ q) (hq_hi : q ≤ 401 / 100) :
    δ * Real.exp (-δ) ≤ X 4 := by
  have h21 := lemma_2_21_of_ge theorem_2_15 hX (k := 4) (a := 2) hge2
    (by norm_num; linarith) (by norm_num; linarith)
  rcases h21 with ⟨ℓ, hℓa, hℓq, hℓk, hbound⟩
  refine le_trans ?_ hbound
  have hcases : ℓ = 2 ∨ ℓ = 3 ∨ ℓ = 4 := by omega
  have hδ_le : δ * Real.exp (-δ) ≤ δ := by
    have : Real.exp (-δ) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    nlinarith
  rcases hcases with rfl | rfl | rfl
  · simp only [Nat.cast_ofNat, show 4 - 2 = 2 by omega, poi, Nat.factorial]
    norm_num
    have hbase_ge : (33 / 100 : ℝ) ≤ 1 - (q - 2) / 3 := by linarith
    have hbase_le : 1 - (q - 2) / 3 ≤ 1 := by linarith
    have hrpow : (33 / 100 : ℝ) ≤ (1 - (q - 2) / 3) ^ max (q - 4) 0 := by
      calc
        (33 / 100 : ℝ) ≤ 1 - (q - 2) / 3 := hbase_ge
        _ = (1 - (q - 2) / 3) ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ (1 - (q - 2) / 3) ^ max (q - 4) 0 :=
          Real.rpow_le_rpow_of_exponent_ge (by linarith) hbase_le (max_le (by linarith) (by norm_num))
    have he201 : (13 / 100 : ℝ) ≤ Real.exp (-(q - 2)) := by
      have h1 : Real.exp (-(201 / 100 : ℝ)) ≤ Real.exp (-(q - 2)) := Real.exp_le_exp.mpr (by linarith)
      have h2 : Real.exp (-(201 / 100 : ℝ)) = Real.exp (-2 : ℝ) * Real.exp (-(1 / 100 : ℝ)) := by
        rw [← Real.exp_add]; norm_num
      have h3 : 99 / 100 ≤ Real.exp (-(1 / 100 : ℝ)) := by linarith [Real.add_one_le_exp (-(1 / 100 : ℝ))]
      nlinarith [exp_neg_2_ge, Real.exp_pos (-2 : ℝ)]
    have hq2sq : (1 : ℝ) ≤ (q - 2) ^ 2 := by nlinarith
    rw [show (2 : ℝ) - q = -(q - 2) by ring]
    have h1 : (13 / 200 : ℝ) ≤ Real.exp (-(q - 2)) * (q - 2) ^ 2 / 2 := by nlinarith
    nlinarith
  · simp only [Nat.cast_ofNat, show 4 - 3 = 1 by omega, poi, Nat.factorial, pow_one]
    norm_num
    rw [show (3 : ℝ) - q = -(q - 3) by ring]
    by_cases hq4 : q ≤ 4
    · have hmax0 : max (q - 4) 0 = 0 := max_eq_right (by linarith)
      rw [hmax0, Real.rpow_zero, mul_one]
      have := mul_exp_neg_mono ⟨hδ0.le, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith : δ ≤ q - 3)
      linarith
    · have hbase_ge : (49 / 100 : ℝ) ≤ 1 - (q - 3) / 2 := by linarith
      have hbase_le : 1 - (q - 3) / 2 ≤ 1 := by linarith
      have hrpow : (49 / 100 : ℝ) ≤ (1 - (q - 3) / 2) ^ max (q - 4) 0 := by
        calc
          (49 / 100 : ℝ) ≤ 1 - (q - 3) / 2 := hbase_ge
          _ = (1 - (q - 3) / 2) ^ (1 : ℝ) := (Real.rpow_one _).symm
          _ ≤ (1 - (q - 3) / 2) ^ max (q - 4) 0 :=
            Real.rpow_le_rpow_of_exponent_ge (by linarith) hbase_le (max_le (by linarith) (by norm_num))
      have he101 : (36 / 100 : ℝ) ≤ Real.exp (-(q - 3)) := by
        have h1 : Real.exp (-(101 / 100 : ℝ)) ≤ Real.exp (-(q - 3)) := Real.exp_le_exp.mpr (by linarith)
        have h2 : Real.exp (-(101 / 100 : ℝ)) = Real.exp (-1 : ℝ) * Real.exp (-(1 / 100 : ℝ)) := by
          rw [← Real.exp_add]; norm_num
        have hm1 : (367 / 1000 : ℝ) ≤ Real.exp (-1 : ℝ) := by
          have he : Real.exp 1 < 27182818286 / 10000000000 := by linarith [Real.exp_one_lt_d9]
          rw [Real.exp_neg, inv_eq_one_div, le_div_iff₀ (Real.exp_pos 1)]; nlinarith
        have h01 : 99 / 100 ≤ Real.exp (-(1 / 100 : ℝ)) := by linarith [Real.add_one_le_exp (-(1 / 100 : ℝ))]
        nlinarith [Real.exp_pos (-1 : ℝ)]
      have h1 : (36 / 100 : ℝ) ≤ Real.exp (-(q - 3)) * (q - 3) := by nlinarith
      nlinarith
  · simp only [Nat.cast_ofNat, Nat.sub_self, poi, pow_zero, Nat.factorial]
    norm_num
    have hq4 : (4 : ℝ) ≤ q := by simpa using hℓq
    have hbase_ge : (99 / 100 : ℝ) ≤ 1 - (q - 4) := by linarith
    have hbase_le : 1 - (q - 4) ≤ 1 := by linarith
    have hrpow : (99 / 100 : ℝ) ≤ (1 - (q - 4)) ^ max (q - 4) 0 := by
      calc
        (99 / 100 : ℝ) ≤ 1 - (q - 4) := hbase_ge
        _ = (1 - (q - 4)) ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ (1 - (q - 4)) ^ max (q - 4) 0 :=
          Real.rpow_le_rpow_of_exponent_ge (by linarith) hbase_le (max_le (by linarith) (by norm_num))
    have he : (99 / 100 : ℝ) ≤ Real.exp (-(q - 4)) := by linarith [Real.add_one_le_exp (-(q - 4))]
    rw [show (4 : ℝ) - q = -(q - 4) by ring]
    nlinarith

/-- For `X ~ BS(q)` with `X ≥ 1` a.s. and `2.498 ≤ q ≤ 3.01`, `1/4 ≤ X 3`. (Used in Lemmas A.1
and 5.24.) -/
theorem bs_prob_eq_three_of_ge_one {X : ℕ → ℝ} {q : ℝ}
    (hX : IsBernoulliSum X q) (hge1 : lawProb X (1 ≤ ·) = 1)
    (hq_lo : 2498 / 1000 ≤ q) (hq_hi : q ≤ 301 / 100) :
    (1 / 4 : ℝ) ≤ X 3 := by
  have h21 := lemma_2_21_of_ge theorem_2_15 hX (k := 3) (a := 1) hge1
    (by norm_num; linarith) (by norm_num; linarith)
  rcases h21 with ⟨ℓ, hℓa, hℓq, hℓk, hbound⟩
  refine le_trans ?_ hbound
  have hcases : ℓ = 1 ∨ ℓ = 2 ∨ ℓ = 3 := by omega
  rcases hcases with rfl | rfl | rfl
  · simp only [Nat.cast_one, show 3 - 1 = 2 by omega, poi, Nat.factorial]
    norm_num
    rw [show (1 : ℝ) - q = -(q - 1) by ring]
    by_cases hq3 : q ≤ 3
    · have hmax0 : max (q - 3) 0 = 0 := max_eq_right (by linarith)
      rw [hmax0, Real.rpow_zero, mul_one]
      have hmono : MonotoneOn (fun t : ℝ => t ^ 2 * Real.exp (-t)) (Set.Icc 0 2) :=
        monotoneOn_of_deriv_nonneg (convex_Icc 0 2)
          (by fun_prop)
          (fun t _ => ((hasDerivAt_pow 2 t).mul ((Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t))).differentiableAt.differentiableWithinAt)
          (fun t ht => by
            have hd : HasDerivAt (fun s : ℝ => s ^ 2 * Real.exp (-s)) (t * (2 - t) * Real.exp (-t)) t := by
              have h := (hasDerivAt_pow 2 t).mul ((Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t))
              have hfun : ((fun s : ℝ => s ^ 2) * (Real.exp ∘ Neg.neg)) = fun s : ℝ => s ^ 2 * Real.exp (-s) := rfl
              rw [hfun] at h
              convert h using 1; simp; ring
            rw [hd.deriv]
            exact mul_nonneg (mul_nonneg (interior_subset ht).1 (by linarith [(interior_subset ht).2]))
              (Real.exp_pos _).le)
      have hval := hmono ⟨by norm_num, by norm_num⟩ ⟨by linarith, by linarith⟩ (by linarith : (1498 / 1000 : ℝ) ≤ q - 1)
      dsimp only at hval
      have he1498 : (2231 / 10000 : ℝ) ≤ Real.exp (-(1498 / 1000 : ℝ)) :=
        le_trans exp_neg_15_ge (Real.exp_le_exp.mpr (by norm_num))
      nlinarith
    · have hbase_ge : (33 / 100 : ℝ) ≤ 1 - (q - 1) / 3 := by linarith
      have hbase_le : 1 - (q - 1) / 3 ≤ 1 := by linarith
      have hrpow : (98 / 100 : ℝ) ≤ (1 - (q - 1) / 3) ^ max (q - 3) 0 :=
        le_trans (rpow_100_ge_98 hbase_ge)
          (Real.rpow_le_rpow_of_exponent_ge (by linarith) hbase_le (max_le (by linarith) (by norm_num)))
      have he201 : (1339 / 10000 : ℝ) ≤ Real.exp (-(q - 1)) := by
        have h1 : Real.exp (-(201 / 100 : ℝ)) ≤ Real.exp (-(q - 1)) := Real.exp_le_exp.mpr (by linarith)
        have h2 : Real.exp (-(201 / 100 : ℝ)) = Real.exp (-2 : ℝ) * Real.exp (-(1 / 100 : ℝ)) := by
          rw [← Real.exp_add]; norm_num
        have h3 : 99 / 100 ≤ Real.exp (-(1 / 100 : ℝ)) := by linarith [Real.add_one_le_exp (-(1 / 100 : ℝ))]
        nlinarith [exp_neg_2_ge, Real.exp_pos (-2 : ℝ)]
      have hq1sq : (4 : ℝ) ≤ (q - 1) ^ 2 := by nlinarith
      have h1 : (2678 / 10000 : ℝ) ≤ Real.exp (-(q - 1)) * (q - 1) ^ 2 / 2 := by nlinarith
      nlinarith
  · simp only [Nat.cast_ofNat, show 3 - 2 = 1 by omega, poi, Nat.factorial, pow_one]
    norm_num
    rw [show (2 : ℝ) - q = -(q - 2) by ring]
    by_cases hq3 : q ≤ 3
    · have hmax0 : max (q - 3) 0 = 0 := max_eq_right (by linarith)
      rw [hmax0, Real.rpow_zero, mul_one]
      have hval := mul_exp_neg_mono ⟨by norm_num, by norm_num⟩ ⟨by linarith, by linarith⟩
        (by linarith : (498 / 1000 : ℝ) ≤ q - 2)
      dsimp only at hval
      have he498 : (6 / 10 : ℝ) ≤ Real.exp (-(498 / 1000 : ℝ)) := by
        have he : Real.exp 1 < 27182818286 / 10000000000 := by linarith [Real.exp_one_lt_d9]
        have hsq : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by rw [sq, ← Real.exp_add]; norm_num
        have hle : Real.exp (1 / 2 : ℝ) ≤ 165 / 100 := by nlinarith [Real.exp_pos (1 / 2 : ℝ)]
        have hm5 : (6 / 10 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
          rw [Real.exp_neg, inv_eq_one_div, le_div_iff₀ (Real.exp_pos _)]; nlinarith
        exact le_trans hm5 (Real.exp_le_exp.mpr (by norm_num))
      nlinarith
    · have hbase_ge : (33 / 100 : ℝ) ≤ 1 - (q - 2) / 2 := by linarith
      have hbase_le : 1 - (q - 2) / 2 ≤ 1 := by linarith
      have hrpow : (98 / 100 : ℝ) ≤ (1 - (q - 2) / 2) ^ max (q - 3) 0 :=
        le_trans (rpow_100_ge_98 hbase_ge)
          (Real.rpow_le_rpow_of_exponent_ge (by linarith) hbase_le (max_le (by linarith) (by norm_num)))
      have he101 : (36 / 100 : ℝ) ≤ Real.exp (-(q - 2)) := by
        have h1 : Real.exp (-(101 / 100 : ℝ)) ≤ Real.exp (-(q - 2)) := Real.exp_le_exp.mpr (by linarith)
        have h2 : Real.exp (-(101 / 100 : ℝ)) = Real.exp (-1 : ℝ) * Real.exp (-(1 / 100 : ℝ)) := by
          rw [← Real.exp_add]; norm_num
        have hm1 : (367 / 1000 : ℝ) ≤ Real.exp (-1 : ℝ) := by
          have he : Real.exp 1 < 27182818286 / 10000000000 := by linarith [Real.exp_one_lt_d9]
          rw [Real.exp_neg, inv_eq_one_div, le_div_iff₀ (Real.exp_pos 1)]; nlinarith
        have h01 : 99 / 100 ≤ Real.exp (-(1 / 100 : ℝ)) := by linarith [Real.add_one_le_exp (-(1 / 100 : ℝ))]
        nlinarith [Real.exp_pos (-1 : ℝ)]
      have h1 : (36 / 100 : ℝ) ≤ Real.exp (-(q - 2)) * (q - 2) := by nlinarith
      nlinarith
  · simp only [Nat.cast_ofNat, Nat.sub_self, poi, pow_zero, Nat.factorial]
    norm_num
    have hq3 : (3 : ℝ) ≤ q := by simpa using hℓq
    have hbase_ge : (99 / 100 : ℝ) ≤ 1 - (q - 3) := by linarith
    have hbase_le : 1 - (q - 3) ≤ 1 := by linarith
    have hrpow : (99 / 100 : ℝ) ≤ (1 - (q - 3)) ^ max (q - 3) 0 := by
      calc
        (99 / 100 : ℝ) ≤ 1 - (q - 3) := hbase_ge
        _ = (1 - (q - 3)) ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ (1 - (q - 3)) ^ max (q - 3) 0 :=
          Real.rpow_le_rpow_of_exponent_ge (by linarith) hbase_le (max_le (by linarith) (by norm_num))
    have he : (99 / 100 : ℝ) ≤ Real.exp (-(q - 3)) := by linarith [Real.add_one_le_exp (-(q - 3))]
    rw [show (3 : ℝ) - q = -(q - 3) by ring]
    nlinarith

/-- For `X ~ BS(q)` with `0.33 ≤ q ≤ 1.32`, `0.237 ≤ X 1`. (Used in Lemma 5.27.) -/
theorem bs_prob_eq_one_of_mean_mem {X : ℕ → ℝ} {q : ℝ}
    (hX : IsBernoulliSum X q) (hq_lo : 33 / 100 ≤ q) (hq_hi : q ≤ 132 / 100) :
    (237 / 1000 : ℝ) ≤ X 1 := by
  have h21 := lemma_2_21 theorem_2_15 hX (k := 1) (by norm_num; linarith) (by norm_num; linarith)
  rcases h21 with ⟨ℓ, hℓq, hℓk, hbound⟩
  refine le_trans ?_ hbound
  have hcases : ℓ = 0 ∨ ℓ = 1 := by omega
  rcases hcases with rfl | rfl
  · simp only [Nat.cast_zero, sub_zero, poi, Nat.factorial]
    norm_num
    by_cases hq1 : q ≤ 1
    · have hmax0 : max (q - 1) 0 = 0 := max_eq_right (by linarith)
      rw [hmax0, Real.rpow_zero, mul_one]
      have hval := mul_exp_neg_mono ⟨by norm_num, by norm_num⟩ ⟨by linarith, hq1⟩ hq_lo
      dsimp only at hval
      nlinarith [exp_neg_033_ge]
    · have hq_exp : (132 / 100 : ℝ) * Real.exp (-(132 / 100 : ℝ)) ≤ q * Real.exp (-q) :=
        mul_exp_neg_anti (by linarith : (1 : ℝ) ≤ q) (by norm_num) hq_hi
      have he132 : (267 / 1000 : ℝ) ≤ Real.exp (-(132 / 100 : ℝ)) := by
        have h4 : Real.exp (-(132 / 100 : ℝ)) = Real.exp (-(33 / 100 : ℝ)) ^ 4 := by
          rw [← Real.exp_nat_mul]; norm_num
        rw [h4]
        have := pow_le_pow_left₀ (by norm_num) exp_neg_033_ge 4
        linarith [show (267 / 1000 : ℝ) ≤ (7189 / 10000 : ℝ) ^ 4 by norm_num]
      have hpow69 : (69 / 100 : ℝ) ≤ (34 / 100 : ℝ) ^ (8 / 25 : ℝ) := by
        have h1 : (69 / 100 : ℝ) ^ 25 ≤ (34 / 100 : ℝ) ^ 8 := by
          have h5 : (69 / 100 : ℝ) ^ 5 ≤ 16 / 100 := by norm_num
          have h25 : (69 / 100 : ℝ) ^ 25 ≤ (16 / 100 : ℝ) ^ 5 := by
            rw [show (25 : ℕ) = 5 * 5 by rfl, pow_mul]; exact pow_le_pow_left₀ (by positivity) h5 5
          linarith [show (16 / 100 : ℝ) ^ 5 ≤ (34 / 100 : ℝ) ^ 8 by norm_num]
        have h2 : (69 / 100 : ℝ) = ((69 / 100 : ℝ) ^ (25 : ℝ)) ^ (1 / 25 : ℝ) := by
          rw [← Real.rpow_mul (by norm_num)]; norm_num
        have h3 : (34 / 100 : ℝ) ^ (8 / 25 : ℝ) = ((34 / 100 : ℝ) ^ (8 : ℝ)) ^ (1 / 25 : ℝ) := by
          rw [← Real.rpow_mul (by norm_num)]; norm_num
        have h4 : (69 / 100 : ℝ) ^ (25 : ℝ) ≤ (34 / 100 : ℝ) ^ (8 : ℝ) := by
          rw [show (25 : ℝ) = ((25 : ℕ) : ℝ) by norm_num, show (8 : ℝ) = ((8 : ℕ) : ℝ) by norm_num,
            Real.rpow_natCast, Real.rpow_natCast]
          exact h1
        rw [h2, h3]
        exact Real.rpow_le_rpow (by positivity) h4 (by norm_num)
      have hbase_ge : (34 / 100 : ℝ) ≤ 1 - q / 2 := by linarith
      have hbase_le : 1 - q / 2 ≤ 1 := by linarith
      have hrpow : (69 / 100 : ℝ) ≤ (1 - q / 2) ^ max (q - 1) 0 := by
        calc
          (69 / 100 : ℝ) ≤ (34 / 100 : ℝ) ^ (8 / 25 : ℝ) := hpow69
          _ ≤ (1 - q / 2) ^ (8 / 25 : ℝ) := Real.rpow_le_rpow (by norm_num) hbase_ge (by norm_num)
          _ ≤ (1 - q / 2) ^ max (q - 1) 0 :=
            Real.rpow_le_rpow_of_exponent_ge (by linarith) hbase_le (max_le (by linarith) (by norm_num))
      nlinarith
  · simp only [Nat.cast_one, Nat.sub_self, poi, pow_zero, Nat.factorial]
    norm_num
    have hq1 : (1 : ℝ) ≤ q := by simpa using hℓq
    have hbase_ge : (68 / 100 : ℝ) ≤ 1 - (q - 1) := by linarith
    have hbase_le : 1 - (q - 1) ≤ 1 := by linarith
    have hrpow : (68 / 100 : ℝ) ≤ (1 - (q - 1)) ^ max (q - 1) 0 := by
      calc
        (68 / 100 : ℝ) ≤ 1 - (q - 1) := hbase_ge
        _ = (1 - (q - 1)) ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ (1 - (q - 1)) ^ max (q - 1) 0 :=
          Real.rpow_le_rpow_of_exponent_ge (by linarith) hbase_le (max_le (by linarith) (by norm_num))
    have he : (7189 / 10000 : ℝ) ≤ Real.exp (-(q - 1)) :=
      le_trans exp_neg_033_ge (Real.exp_le_exp.mpr (by linarith))
    rw [show (1 : ℝ) - q = -(q - 1) by ring]
    nlinarith

end MetricTSP.TwoOneOne

end -- public section
