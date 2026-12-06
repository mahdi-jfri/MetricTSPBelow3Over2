module

public import MetricTSP.Basic.Measures
public import MetricTSP.Basic.BernoulliSum
public import Mathlib.Analysis.SpecialFunctions.Exp

import MetricTSP.Prelim.StronglyRayleigh
import MetricTSP.Prelim.BernoulliSumLaw
import MetricTSP.Prelim.BernoulliSums
import MetricTSP.Prelim.BernoulliBounds
import MetricTSP.Prelim.Poisson
import MetricTSP.Gurvits.UpDownTruncation
import MetricTSP.MaxFlow.SRBounds
import MetricTSP.Cited.Proofs.Hurwitz
import MetricTSP.Cited.Proofs.RankSeq
import MetricTSP.Cited.Proofs.Hoeffding
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exponential, tail, and log-concavity bounds for Section 5.4 and Appendix A

* Elementary `Real.exp` inequalities (`exp_neg_le_one_sub_add_sq_div_two`, `exp_neg_half_le`,
  `exp_neg_995_le`, `exp_neg_15_ge`, `exp_neg_199_le`, `exp_neg_033_ge`, `exp_neg_2_ge`,
  `exp_neg_3_ge`).
* Bridge from any SR probability measure `μ` and edge set `F` to `IsBernoulliSum`
  (`sr_card_isBernoulliSum`).
* Upper-tail bounds `bs_prob_ge_one`, `bs_prob_ge_two_of_mean_ge_199`,
  `bs_prob_ge_three_of_ge_one`.
* Log-concavity helpers `logConcave_prob_eq_two_of_le_two` and `logConcave_mid_of_asymm_bounds`.
-/

public section

namespace MetricTSP.TwoOneOne

open Finset

/-! ### Elementary numerical bounds on `Real.exp` -/

theorem exp_neg_le_one_sub_add_sq_div_two {x : ℝ} (hx : 0 ≤ x) :
    Real.exp (-x) ≤ 1 - x + x ^ 2 / 2 := by
  let f : ℝ → ℝ := fun t => 1 - t + t ^ 2 / 2 - Real.exp (-t)
  have hf_deriv : ∀ t : ℝ, HasDerivAt f (-1 + t + Real.exp (-t)) t := by
    intro t
    have ha : HasDerivAt (fun s : ℝ => (1 : ℝ) - s) (-1) t := by
      have h := (hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)
      have hfun : ((fun _ : ℝ => (1 : ℝ)) - id) = fun s : ℝ => (1 : ℝ) - s := rfl
      rw [hfun] at h
      convert h using 1; norm_num
    have hb : HasDerivAt (fun s : ℝ => s ^ 2 / 2) t t := by
      have h := (hasDerivAt_pow 2 t).div_const 2
      convert h using 1; ring
    have h2 : HasDerivAt (fun s : ℝ => Real.exp (-s)) (-Real.exp (-t)) t := by
      have h := (Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)
      have hfun : (Real.exp ∘ fun s : ℝ => -s) = fun s : ℝ => Real.exp (-s) := rfl
      rw [hfun] at h
      convert h using 1; ring
    have h12 := (ha.add hb).sub h2
    convert h12 using 1; ring
  have hmono : MonotoneOn f (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun t _ => (hf_deriv t).continuousAt.continuousWithinAt)
      (fun t _ => (hf_deriv t).differentiableAt.differentiableWithinAt)
      (fun t _ => by
        rw [(hf_deriv t).deriv]
        linarith [Real.add_one_le_exp (-t)])
  have h0le : f 0 ≤ f x := hmono (le_rfl : (0 : ℝ) ≤ 0) hx hx
  simp only [f, neg_zero, Real.exp_zero] at h0le
  linarith

theorem exp_neg_half_le : Real.exp (-(1 / 2 : ℝ)) ≤ 6066 / 10000 := by
  have he : (27182818283 / 10000000000 : ℝ) < Real.exp 1 := by
    linarith [Real.exp_one_gt_d9]
  have hpos : 0 < Real.exp (1 / 2 : ℝ) := Real.exp_pos _
  have hsq : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by
    rw [sq, ← Real.exp_add]; norm_num
  have hge : (10000 / 6066 : ℝ) ≤ Real.exp (1 / 2 : ℝ) := by
    nlinarith
  rw [Real.exp_neg, inv_eq_one_div, div_le_iff₀ hpos]
  nlinarith

theorem exp_neg_995_le : Real.exp (-(995 / 1000 : ℝ)) ≤ 3698 / 10000 := by
  have he : (27182818283 / 10000000000 : ℝ) < Real.exp 1 := by
    linarith [Real.exp_one_gt_d9]
  have h1 : Real.exp (-1 : ℝ) ≤ 10000000000 / 27182818283 := by
    rw [Real.exp_neg, inv_eq_one_div, div_le_iff₀ (Real.exp_pos 1)]
    nlinarith
  have h2 : Real.exp (5 / 1000 : ℝ) ≤ 10051 / 10000 := by
    have hneg : 1 - (5 / 1000 : ℝ) ≤ Real.exp (-(5 / 1000 : ℝ)) := by
      linarith [Real.add_one_le_exp (-(5 / 1000 : ℝ))]
    have hmul : Real.exp (5 / 1000 : ℝ) * Real.exp (-(5 / 1000 : ℝ)) = 1 := by
      rw [← Real.exp_add]; simp
    have hpos : 0 < Real.exp (5 / 1000 : ℝ) := Real.exp_pos _
    nlinarith
  have hsplit : Real.exp (-(995 / 1000 : ℝ)) = Real.exp (-1 : ℝ) * Real.exp (5 / 1000 : ℝ) := by
    rw [← Real.exp_add]; norm_num
  rw [hsplit]
  have hpos1 : 0 ≤ Real.exp (-1 : ℝ) := (Real.exp_pos _).le
  nlinarith

theorem exp_neg_15_ge : (2231 / 10000 : ℝ) ≤ Real.exp (-(3 / 2 : ℝ)) := by
  have he : Real.exp 1 < 27182818286 / 10000000000 := by
    linarith [Real.exp_one_lt_d9]
  have h3 : Real.exp 3 = Real.exp 1 ^ 3 := by
    rw [← Real.exp_nat_mul]; norm_num
  have h3_lt : Real.exp 3 < (27182818286 / 10000000000 : ℝ) ^ 3 := by
    rw [h3]
    exact pow_lt_pow_left₀ he (Real.exp_pos 1).le (by norm_num)
  have hsq : Real.exp (3 / 2 : ℝ) ^ 2 = Real.exp 3 := by
    rw [sq, ← Real.exp_add]; norm_num
  have hpos : 0 < Real.exp (3 / 2 : ℝ) := Real.exp_pos _
  have hle : Real.exp (3 / 2 : ℝ) ≤ 10000 / 2231 := by
    nlinarith
  rw [Real.exp_neg, inv_eq_one_div, le_div_iff₀ hpos]
  nlinarith

theorem exp_neg_199_le : Real.exp (-(199 / 100 : ℝ)) ≤ 1368 / 10000 := by
  have he : (27182818283 / 10000000000 : ℝ) < Real.exp 1 := by
    linarith [Real.exp_one_gt_d9]
  have h2 : (27182818283 / 10000000000 : ℝ) ^ 2 < Real.exp 2 := by
    have : Real.exp 2 = Real.exp 1 ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
    rw [this]; nlinarith
  have hm2 : Real.exp (-2 : ℝ) ≤ 1 / (27182818283 / 10000000000 : ℝ) ^ 2 := by
    rw [Real.exp_neg, inv_eq_one_div]
    exact one_div_le_one_div_of_le (by positivity) h2.le
  have h01 : Real.exp (1 / 100 : ℝ) ≤ 10102 / 10000 := by
    have hmul : Real.exp (1 / 100 : ℝ) * Real.exp (-(1 / 100 : ℝ)) = 1 := by
      rw [← Real.exp_add]; simp
    have hlb : 1 - (1 / 100 : ℝ) ≤ Real.exp (-(1 / 100 : ℝ)) := by
      linarith [Real.add_one_le_exp (-(1 / 100 : ℝ))]
    have hpos : 0 < Real.exp (1 / 100 : ℝ) := Real.exp_pos _
    nlinarith
  have hsplit : Real.exp (-(199 / 100 : ℝ)) = Real.exp (-2 : ℝ) * Real.exp (1 / 100 : ℝ) := by
    rw [← Real.exp_add]; norm_num
  rw [hsplit]
  have hnn : 0 ≤ Real.exp (-2 : ℝ) := (Real.exp_pos _).le
  nlinarith

theorem exp_neg_033_ge : (7189 / 10000 : ℝ) ≤ Real.exp (-(33 / 100 : ℝ)) := by
  have h1 : Real.exp (33 / 100 : ℝ) ≤ 10000 / 7189 := by
    have he : Real.exp 1 < 27182818286 / 10000000000 := by linarith [Real.exp_one_lt_d9]
    have hm01 : Real.exp (-(1 / 100 : ℝ)) ≤ 1 - 1 / 100 + (1 / 100 : ℝ) ^ 2 / 2 :=
      exp_neg_le_one_sub_add_sq_div_two (by norm_num)
    have h99 : Real.exp (99 / 100 : ℝ) = Real.exp 1 * Real.exp (-(1 / 100 : ℝ)) := by
      rw [← Real.exp_add]; norm_num
    have h99_lt : Real.exp (99 / 100 : ℝ) < (10000 / 7189 : ℝ) ^ 3 := by
      rw [h99]
      have hpos : 0 < Real.exp (-(1 / 100 : ℝ)) := Real.exp_pos _
      have hpos1 : 0 < Real.exp 1 := Real.exp_pos 1
      have hprod : Real.exp 1 * Real.exp (-(1 / 100 : ℝ)) <
          (27182818286 / 10000000000 : ℝ) * (1 - 1 / 100 + (1 / 100 : ℝ) ^ 2 / 2) := by
        nlinarith
      linarith [show (27182818286 / 10000000000 : ℝ) * (1 - 1 / 100 + (1 / 100 : ℝ) ^ 2 / 2) <
          (10000 / 7189 : ℝ) ^ 3 by norm_num]
    have hcube : Real.exp (33 / 100 : ℝ) ^ 3 = Real.exp (99 / 100 : ℝ) := by
      rw [← Real.exp_nat_mul]; norm_num
    by_contra hlt
    push Not at hlt
    have hpow : (10000 / 7189 : ℝ) ^ 3 < Real.exp (33 / 100 : ℝ) ^ 3 :=
      pow_lt_pow_left₀ hlt (by norm_num) (by norm_num)
    linarith
  rw [Real.exp_neg, inv_eq_one_div, le_div_iff₀ (Real.exp_pos _)]
  nlinarith

theorem exp_neg_2_ge : (1353 / 10000 : ℝ) ≤ Real.exp (-2 : ℝ) := by
  have he : Real.exp 1 < 27182818286 / 10000000000 := by linarith [Real.exp_one_lt_d9]
  have h2 : Real.exp 2 = Real.exp 1 ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
  have hlt : Real.exp 2 < (27182818286 / 10000000000 : ℝ) ^ 2 := by
    rw [h2]; exact pow_lt_pow_left₀ he (Real.exp_pos 1).le (by norm_num)
  rw [Real.exp_neg, inv_eq_one_div, le_div_iff₀ (Real.exp_pos 2)]
  nlinarith

theorem exp_neg_3_ge : (497 / 10000 : ℝ) ≤ Real.exp (-3 : ℝ) := by
  have he : Real.exp 1 < 27182818286 / 10000000000 := by linarith [Real.exp_one_lt_d9]
  have h3 : Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
  have hlt : Real.exp 3 < (27182818286 / 10000000000 : ℝ) ^ 3 := by
    rw [h3]; exact pow_lt_pow_left₀ he (Real.exp_pos 1).le (by norm_num)
  rw [Real.exp_neg, inv_eq_one_div, le_div_iff₀ (Real.exp_pos 3)]
  nlinarith

/-! ### Bridge from SR probability measures to `IsBernoulliSum` -/

/-- For any SR probability measure `μ` and subset `F`, the distribution `k ↦ P_μ[F_T = k]` is
`IsBernoulliSum` with mean `E_μ[F_T]`. -/
theorem sr_card_isBernoulliSum {ι : Type} [Fintype ι] [DecidableEq ι]
    {μ : Finset ι → ℝ} (hprob : IsProbMeasure μ) (hSR : IsStronglyRayleigh μ) (F : Finset ι) :
    IsBernoulliSum (rankSeq (projection μ F)) (expect μ (fun T => ((F ∩ T).card : ℝ))) ∧
    (∀ k, rankSeq (projection μ F) k = prob μ (fun T => (F ∩ T).card = k)) ∧
    (∀ P : ℕ → Prop, lawProb (rankSeq (projection μ F)) P = prob μ (fun T => P (F ∩ T).card)) := by
  have hproj_prob : IsProbMeasure (projection μ F) := isProbMeasure_projection hprob F
  have hproj_SR : IsStronglyRayleigh (projection μ F) := srClosedProjection ι μ F hprob hSR
  have hBS := srRankSeq_isBernoulliSum srRankSeqBernoulliSum hproj_prob hproj_SR
  have hexp : expect (projection μ F) (fun S => (S.card : ℝ)) =
      expect μ (fun T => ((F ∩ T).card : ℝ)) := expect_projection_card μ F
  rw [hexp] at hBS
  refine ⟨hBS, fun k => ?_, fun P => lawProb_rankSeq_projection μ F P⟩
  rw [rankSeq_projection]
  exact prob_congr fun T _ => by rw [inter_comm]

/-! ### Upper-tail bounds for `BS(q)` -/

/-- For any `X ~ BS(q)` with `p₀ ≤ q` (`0 ≤ p₀`), `1 - e^{-p₀} ≤ P[X ≥ 1]`. -/
theorem bs_prob_ge_one {X : ℕ → ℝ} {q p₀ : ℝ}
    (hX : IsBernoulliSum X q) (_hp₀ : 0 ≤ p₀) (hle : p₀ ≤ q) :
    1 - Real.exp (-p₀) ≤ lawProb X (1 ≤ ·) := by
  rcases hX with ⟨n, hn, p, hp, hsum, rfl⟩
  have h0 : bernoulliSumLaw p 0 = ∏ i : Fin n, (1 - p i) := by
    unfold bernoulliSumLaw
    have hf : (univ : Finset (Finset (Fin n))).filter (fun S => S.card = 0) = {∅} := by
      ext S; simp [Finset.card_eq_zero]
    rw [hf, sum_singleton]
    simp
  have hprod : ∏ i : Fin n, (1 - p i) ≤ Real.exp (-q) := by
    calc
      ∏ i : Fin n, (1 - p i) ≤ ∏ i : Fin n, Real.exp (-p i) := by
        have haux : ∀ s : Finset (Fin n),
            ∏ i ∈ s, (1 - p i) ≤ ∏ i ∈ s, Real.exp (-p i) := by
          intro s
          induction s using Finset.induction_on with
          | empty => simp
          | @insert a s ha ih =>
            rw [prod_insert ha, prod_insert ha]
            exact mul_le_mul (by linarith [Real.add_one_le_exp (-p a)]) ih
              (prod_nonneg fun i _ => by linarith [(hp i).2])
              (le_of_lt (Real.exp_pos _))
        exact haux univ
      _ = Real.exp (∑ i : Fin n, -p i) := (Real.exp_sum univ (fun i => -p i)).symm
      _ = Real.exp (-q) := by rw [sum_neg_distrib, hsum]
  have hcomp : lawProb (bernoulliSumLaw p) (1 ≤ ·) + bernoulliSumLaw p 0 = 1 := by
    have h1 := isBernoulliSum_lawProb_add_compl (X := bernoulliSumLaw p) (q := q)
      ⟨n, hn, p, hp, hsum, rfl⟩ (1 ≤ ·)
    have hnot : lawProb (bernoulliSumLaw p) (fun k => ¬ 1 ≤ k) = bernoulliSumLaw p 0 := by
      classical
      unfold lawProb
      rw [tsum_eq_single 0]
      · simp
      · intro k hk; dsimp only; rw [ite_eq_right]; omega
    linarith
  have hexp_le : Real.exp (-q) ≤ Real.exp (-p₀) := Real.exp_le_exp.mpr (by linarith)
  linarith

/-- For any `X ~ BS(q)` with `1.99 ≤ q`, `0.59 ≤ P[X ≥ 2]`. -/
theorem bs_prob_ge_two_of_mean_ge_199 {X : ℕ → ℝ} {q : ℝ}
    (hX : IsBernoulliSum X q) (hq : 199 / 100 ≤ q) :
    59 / 100 ≤ lawProb X (2 ≤ ·) := by
  have hge0 : lawProb X (0 ≤ ·) = 1 := by
    simpa [lawProb] using isBernoulliSum_tsum hX
  obtain ⟨Y, hY, _, hle⟩ := bernoulliSum_prob_ge_mono hX (p₀ := 199 / 100) (a := 0)
    hge0 (by norm_num) hq
  have hceil : 2 = Nat.ceil (199 / 100 : ℝ) :=
    (Nat.ceil_eq_iff (by norm_num)).mpr ⟨by norm_num, by norm_num⟩ |>.symm
  obtain ⟨ℓ, hℓp, hpoi⟩ := lemma_2_22 hoeffding_theorem_4 hY hceil
  have hcases : ℓ = 0 ∨ ℓ = 1 := by
    have : ℓ < 2 := by
      by_contra hge
      have h2 : (2 : ℝ) ≤ ℓ := by exact_mod_cast (show 2 ≤ ℓ by omega)
      linarith
    omega
  refine le_trans ?_ (le_trans hpoi (hle 2))
  rcases hcases with rfl | rfl
  · simp only [Nat.cast_zero, sub_zero, show 2 - 0 = 2 by rfl, poiGe, poiLe, Finset.sum_range_succ,
      Finset.sum_range_zero, zero_add, poi, pow_zero, pow_one, Nat.factorial, Nat.cast_one,
      mul_one, div_one]
    linarith [exp_neg_199_le]
  · simp only [Nat.cast_one, show 2 - 1 = 1 by rfl, poiGe, poiLe, Finset.sum_range_succ,
      Finset.sum_range_zero, zero_add, poi, pow_zero, Nat.factorial, Nat.cast_one, mul_one,
      div_one]
    have h99 : Real.exp (-(199 / 100 - 1 : ℝ)) ≤ 41 / 100 := by
      have h1 : Real.exp (-(199 / 100 - 1 : ℝ)) =
          Real.exp (-(995 / 1000 : ℝ)) * Real.exp (5 / 1000 : ℝ) := by
        rw [← Real.exp_add]; norm_num
      have h05 : Real.exp (5 / 1000 : ℝ) ≤ 101 / 100 := by
        have hmul : Real.exp (5 / 1000 : ℝ) * Real.exp (-(5 / 1000 : ℝ)) = 1 := by
          rw [← Real.exp_add]; simp
        have hlb : 1 - (5 / 1000 : ℝ) ≤ Real.exp (-(5 / 1000 : ℝ)) := by
          linarith [Real.add_one_le_exp (-(5 / 1000 : ℝ))]
        nlinarith [Real.exp_pos (5 / 1000 : ℝ)]
      rw [h1]
      nlinarith [exp_neg_995_le, Real.exp_pos (-(995 / 1000 : ℝ))]
    linarith

/-- For `X ~ BS(q)` with `X ≥ 1` a.s. and `2 + δ ≤ q` (`0 ≤ δ ≤ 0.01`), `1 - e^{-δ} ≤ P[X ≥ 3]`. -/
theorem bs_prob_ge_three_of_ge_one {X : ℕ → ℝ} {q δ : ℝ}
    (hX : IsBernoulliSum X q) (hge1 : lawProb X (1 ≤ ·) = 1)
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1 / 100) (hq : 2 + δ ≤ q) :
    1 - Real.exp (-δ) ≤ lawProb X (3 ≤ ·) := by
  by_cases hδz : δ = 0
  · subst hδz
    simp only [neg_zero, Real.exp_zero, sub_self]
    exact tsum_nonneg fun k => by split_ifs; exact isBernoulliSum_nonneg hX k; exact le_rfl
  have hδpos : 0 < δ := lt_of_le_of_ne hδ0 (Ne.symm hδz)
  obtain ⟨_, Y, hY, hY_eq, _⟩ := bernoulliSum_shift_of_ge hX hge1
  have hprob_eq : lawProb X (3 ≤ ·) = lawProb Y (2 ≤ ·) := by
    classical
    obtain ⟨nX, _, pX, _, _, hXdef⟩ := hX
    obtain ⟨nY, _, pY, _, _, hYdef⟩ := hY
    let M := max nX nY + 2
    have hX_tsum : lawProb X (3 ≤ ·) = ∑ k ∈ range (M + 1), if 3 ≤ k then X k else 0 := by
      rw [hXdef, lawProb_bernoulliSumLaw_eq_sum]
      refine sum_subset (range_mono (by omega)) fun k _ hk => ?_
      have hgt : nX < k := by rw [mem_range, not_lt] at hk; omega
      simp [bernoulliSumLaw_eq_zero_of_gt pX hgt]
    have hY_tsum : lawProb Y (2 ≤ ·) = ∑ j ∈ range M, if 2 ≤ j then Y j else 0 := by
      rw [hYdef, lawProb_bernoulliSumLaw_eq_sum]
      refine sum_subset (range_mono (by omega)) fun j _ hj => ?_
      have hgt : nY < j := by rw [mem_range, not_lt] at hj; omega
      simp [bernoulliSumLaw_eq_zero_of_gt pY hgt]
    rw [hX_tsum, hY_tsum, Finset.sum_range_succ']
    simp only [show ¬ 3 ≤ 0 by omega, ↓reduceIte, add_zero]
    refine sum_congr rfl fun j _ => ?_
    have hiff : 3 ≤ j + 1 ↔ 2 ≤ j := by omega
    by_cases h2 : 2 ≤ j
    · simp [h2, hiff.mpr h2, hY_eq j]
    · simp [h2, mt hiff.mp h2]
  rw [hprob_eq]
  have hge0 : lawProb Y (0 ≤ ·) = 1 := by
    simpa [lawProb] using isBernoulliSum_tsum hY
  obtain ⟨Z, hZ, _, hle⟩ := bernoulliSum_prob_ge_mono hY (p₀ := 1 + δ) (a := 0)
    hge0 (by norm_num; linarith) (by norm_num; linarith)
  have hceil : 2 = Nat.ceil (1 + δ) :=
    ((Nat.ceil_eq_iff (by norm_num)).mpr ⟨by norm_num; linarith, by norm_num; linarith⟩).symm
  obtain ⟨ℓ, hℓp, hpoi⟩ := lemma_2_22 hoeffding_theorem_4 hZ hceil
  have hcases : ℓ = 0 ∨ ℓ = 1 := by
    have : ℓ < 2 := by
      by_contra hge
      have h2 : (2 : ℝ) ≤ ℓ := by exact_mod_cast (show 2 ≤ ℓ by omega)
      linarith
    omega
  refine le_trans ?_ (le_trans hpoi (hle 2))
  rcases hcases with rfl | rfl
  · simp only [Nat.cast_zero, sub_zero, show 2 - 0 = 2 by rfl, poiGe, poiLe, Finset.sum_range_succ,
      Finset.sum_range_zero, zero_add, poi, pow_zero, pow_one, Nat.factorial, Nat.cast_one,
      mul_one, div_one]
    have h1 : Real.exp (-(1 + δ)) ≤ Real.exp (-1 : ℝ) := Real.exp_le_exp.mpr (by linarith)
    have hm1 : Real.exp (-1 : ℝ) ≤ 37 / 100 := by
      have he : (27182818283 / 10000000000 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      rw [Real.exp_neg, inv_eq_one_div, div_le_iff₀ (Real.exp_pos 1)]
      nlinarith
    have hδ_bound : 1 - Real.exp (-δ) ≤ δ := by linarith [Real.add_one_le_exp (-δ)]
    nlinarith [Real.exp_pos (-(1 + δ))]
  · simp only [Nat.cast_one, add_sub_cancel_left, show 2 - 1 = 1 by rfl, poiGe, poiLe,
      Finset.sum_range_succ, Finset.sum_range_zero, zero_add, poi, pow_zero, Nat.factorial,
      Nat.cast_one, mul_one, div_one]
    exact le_rfl

/-! ### Log-concavity helpers -/

/-- If `s 1, s 2 ≥ 0`, `s 1 * s 3 ≤ s 2 ^ 2`, `s 3 ≥ 1/4`, `s 1 + s 2 ≥ 0.22 * ε`, and
`0 < ε ≤ 0.001`, then `s 2 ≥ 0.2 * ε`. (Used in Lemmas A.1 and 5.24.) -/
theorem logConcave_prob_eq_two_of_le_two {s1 s2 s3 ε : ℝ}
    (hs1 : 0 ≤ s1) (hs2 : 0 ≤ s2) (hlc : s1 * s3 ≤ s2 ^ 2)
    (hs3 : 1 / 4 ≤ s3) (hsum : 22 / 100 * ε ≤ s1 + s2) (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 1000) :
    2 / 10 * ε ≤ s2 := by
  by_contra hlt
  push Not at hlt
  have hs1_le : s1 ≤ 4 * s2 ^ 2 := by nlinarith
  have hs2_sq : s2 ^ 2 ≤ (2 / 10 * ε) ^ 2 := by nlinarith
  nlinarith

/-- Asymmetric log-concavity middle-value bound: if `s0, s1, s2` satisfy `s1 ≥ 0`,
`s0 * s2 ≤ s1 ^ 2`, `s1 + s2 ≥ α > 0`, and `s0 + s1 ≥ β > 0`, then `α * β / (α + β) ≤ s1`.
Used for the conditional bound on `A_T` at the end of Lemma A.1 (see `corrections/paper.md`,
"Lemma A.1, the conditional bound on `A_T`"). -/
theorem logConcave_mid_of_asymm_bounds {s0 s1 s2 α β : ℝ}
    (hs1 : 0 ≤ s1) (hlc : s0 * s2 ≤ s1 ^ 2)
    (hα0 : 0 < α) (hβ0 : 0 < β) (hge : α ≤ s1 + s2) (hle : β ≤ s0 + s1) :
    α * β / (α + β) ≤ s1 := by
  rw [div_le_iff₀ (by linarith)]
  by_cases h1 : α ≤ s1
  · nlinarith
  · by_cases h2 : β ≤ s1
    · nlinarith
    · have hs0_ge : β - s1 ≤ s0 := by linarith
      have hs2_ge : α - s1 ≤ s2 := by linarith
      have hprod : (β - s1) * (α - s1) ≤ s0 * s2 :=
        mul_le_mul hs0_ge hs2_ge (by linarith) (by linarith)
      nlinarith

end MetricTSP.TwoOneOne

end -- public section
