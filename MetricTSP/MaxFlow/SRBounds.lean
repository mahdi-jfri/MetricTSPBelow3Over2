module

public import MetricTSP.Basic.Measures
public import MetricTSP.Basic.BernoulliSum
public import MetricTSP.Cited.StronglyRayleigh
public import MetricTSP.Cited.Hoeffding

import MetricTSP.Prelim.StronglyRayleigh
import MetricTSP.Prelim.BernoulliBounds
import MetricTSP.Prelim.BernoulliSums
import MetricTSP.Prelim.Poisson
import MetricTSP.Gurvits.UpDownTruncation
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Strongly Rayleigh and Bernoulli-sum probability bounds for Section 5.2

This file provides reusable probability and analytic helper lemmas used in the proof of Lemma 5.7
(`lem:A'B'ABalpha`):

* `sr_cond_card_zero`: conditioning an SR probability measure on `C_T = 0` preserves
  `IsStronglyRayleigh` (by induction on `C` using `SRClosedCondOut`).
* `one_sub_expect_le_prob_card_zero`, `markov_card_le_one`: Markov bounds on `|F ∩ T|`.
* `expect_projection_card`, `lawProb_rankSeq_projection`, `prob_card_ge_one_of_sr`: projecting an
  SR measure onto `F` and invoking Lemma 2.22 (`lem:SR>=`) gives `1 - e^{-p₀} ≤ P[F_T ≥ 1]`.
* `div_one_add_le_one_sub_exp_neg`, `prob_eq_two_ge_quarter`, `prob_eq_two_case2`: analytic
  consequences of Lemma 2.21 (`thm:rayleigh_expectconstprob`) for `P[X = 2]` in Cases 1 and 2 of
  Lemma 5.7.
-/

public section

namespace MetricTSP

open Finset

/-! ### Conditioning on `C_T = 0` and Markov/projection helpers -/

/-- Conditioning an SR probability measure `μ` on `(C ∩ T).card = 0` preserves `IsStronglyRayleigh`
whenever the event has positive probability (by induction on `C` using `SRClosedCondOut`). -/
theorem sr_cond_card_zero (hCondOut : SRClosedCondOut)
    {ι : Type} [Fintype ι] [DecidableEq ι]
    {μ : Finset ι → ℝ} (hprob : IsProbMeasure μ) (hSR : IsStronglyRayleigh μ)
    (C : Finset ι) (hpos : 0 < prob μ (fun T => (C ∩ T).card = 0)) :
    IsStronglyRayleigh (cond μ (fun T => (C ∩ T).card = 0)) := by
  induction C using Finset.induction_on with
  | empty =>
    have hcond : cond μ (fun T => ((∅ : Finset ι) ∩ T).card = 0) = μ := by
      ext T
      simp [cond, prob_true hprob]
    rwa [hcond]
  | @insert e C heC ih =>
    have hiff : ∀ T : Finset ι,
        ((insert e C ∩ T).card = 0) ↔ (e ∉ T ∧ (C ∩ T).card = 0) := by
      intro T
      rw [Finset.card_eq_zero, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem,
        Finset.eq_empty_iff_forall_notMem]
      constructor
      · intro h
        refine ⟨fun heT => h e (mem_inter.mpr ⟨mem_insert_self e C, heT⟩), fun x hx => ?_⟩
        rw [mem_inter] at hx
        exact h x (mem_inter.mpr ⟨mem_insert_of_mem hx.1, hx.2⟩)
      · rintro ⟨heT, hC⟩ x hx
        rw [mem_inter, mem_insert] at hx
        rcases hx.1 with rfl | hxC
        · exact heT hx.2
        · exact hC x (mem_inter.mpr ⟨hxC, hx.2⟩)
    have hpos_and : 0 < prob μ (fun T => e ∉ T ∧ (C ∩ T).card = 0) := by
      rwa [prob_congr fun T _ => (hiff T).symm]
    have hpos_C : 0 < prob μ (fun T => (C ∩ T).card = 0) :=
      lt_of_lt_of_le hpos_and (prob_mono hprob fun _ h => h.2)
    have hSR_C : IsStronglyRayleigh (cond μ (fun T => (C ∩ T).card = 0)) := ih hpos_C
    have hprob_C : IsProbMeasure (cond μ (fun T => (C ∩ T).card = 0)) :=
      isProbMeasure_cond hprob hpos_C
    have hpos_out : 0 < prob (cond μ (fun T => (C ∩ T).card = 0)) (fun T => e ∉ T) := by
      rw [prob_cond_eq_div]
      exact div_pos hpos_and hpos_C
    have hSR_both : IsStronglyRayleigh
        (cond (cond μ (fun T => (C ∩ T).card = 0)) (fun T => e ∉ T)) :=
      hCondOut ι (cond μ (fun T => (C ∩ T).card = 0)) e hprob_C hSR_C hpos_out
    have heq : cond (cond μ (fun T => (C ∩ T).card = 0)) (fun T => e ∉ T) =
        cond μ (fun T => (insert e C ∩ T).card = 0) := by
      rw [cond_cond hpos_and hprob]
      exact cond_congr_support fun T _ => (hiff T).symm
    rwa [heq] at hSR_both

/-- Markov's inequality for `|C ∩ T|`: `1 - E[C_T] ≤ P[C_T = 0]`. -/
theorem one_sub_expect_le_prob_card_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {μ : Finset ι → ℝ} (hprob : IsProbMeasure μ) (C : Finset ι) :
    1 - expect μ (fun T => ((C ∩ T).card : ℝ)) ≤ prob μ (fun T => (C ∩ T).card = 0) := by
  have hge : prob μ (fun T => 1 ≤ (C ∩ T).card) ≤ expect μ (fun T => ((C ∩ T).card : ℝ)) := by
    classical
    simp only [prob, expect]
    refine sum_le_sum fun T _ => ?_
    split_ifs with h1
    · have h1r : (1 : ℝ) ≤ ((C ∩ T).card : ℝ) := by exact_mod_cast h1
      nlinarith [hprob.1 T]
    · exact mul_nonneg (hprob.1 T) (Nat.cast_nonneg _)
  have hcompl : prob μ (fun T => (C ∩ T).card = 0) + prob μ (fun T => 1 ≤ (C ∩ T).card) = 1 := by
    have heq : prob μ (fun T => 1 ≤ (C ∩ T).card) = prob μ (fun T => ¬ (C ∩ T).card = 0) :=
      prob_congr fun T _ => by omega
    rw [heq]
    exact prob_add_prob_not hprob _
  linarith

/-- Markov's inequality for `|F ∩ T|`: `1 - E[F_T] / 2 ≤ P[F_T ≤ 1]`. -/
theorem markov_card_le_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {μ : Finset ι → ℝ} (hprob : IsProbMeasure μ) (F : Finset ι) :
    1 - expect μ (fun T => ((F ∩ T).card : ℝ)) / 2 ≤ prob μ (fun T => (F ∩ T).card ≤ 1) := by
  have hge2 : 2 * prob μ (fun T => 2 ≤ (F ∩ T).card) ≤ expect μ (fun T => ((F ∩ T).card : ℝ)) := by
    classical
    simp only [prob, expect, mul_sum]
    refine sum_le_sum fun T _ => ?_
    split_ifs with h2
    · have h2r : (2 : ℝ) ≤ ((F ∩ T).card : ℝ) := by exact_mod_cast h2
      nlinarith [hprob.1 T]
    · rw [mul_zero]
      exact mul_nonneg (hprob.1 T) (Nat.cast_nonneg _)
  have hcompl : prob μ (fun T => (F ∩ T).card ≤ 1) + prob μ (fun T => 2 ≤ (F ∩ T).card) = 1 := by
    have heq : prob μ (fun T => 2 ≤ (F ∩ T).card) = prob μ (fun T => ¬ (F ∩ T).card ≤ 1) :=
      prob_congr fun T _ => by omega
    rw [heq]
    exact prob_add_prob_not hprob _
  linarith

/-- Expectation of `|S|` under `projection ν F` equals `E_ν[|F ∩ T|]`. -/
theorem expect_projection_card {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ν : Finset ι → ℝ) (F : Finset ι) :
    expect (projection ν F) (fun S => (S.card : ℝ)) =
      expect ν (fun T => ((F ∩ T).card : ℝ)) := by
  rw [expect_card, expect_card_inter]
  have hmarg : ∀ e : ι, marginal (projection ν F) e = if e ∈ F then marginal ν e else 0 := by
    intro e
    rw [marginal, prob_projection]
    by_cases he : e ∈ F
    · simp only [he, ↓reduceIte, marginal]
      exact prob_congr fun T _ => by simp [he]
    · simp only [he, ↓reduceIte]
      have hfalse : prob ν (fun T => e ∈ T ∩ F) = prob ν (fun _ => False) :=
        prob_congr fun T _ => by simp [he]
      rw [hfalse, prob_false]
  simp_rw [hmarg]
  rw [← sum_filter]
  refine sum_congr ?_ fun _ _ => rfl
  ext e
  simp

/-- `lawProb (rankSeq (projection ν F)) P = P_ν[P (F ∩ T).card]`. -/
theorem lawProb_rankSeq_projection {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ν : Finset ι → ℝ) (F : Finset ι) (P : ℕ → Prop) :
    lawProb (rankSeq (projection ν F)) P = prob ν (fun T => P (F ∩ T).card) := by
  classical
  unfold lawProb
  rw [tsum_eq_sum (s := range (Fintype.card ι + 1))]
  · have hstep : ∀ k, (if P k then rankSeq (projection ν F) k else 0) =
        prob ν (fun T => P (F ∩ T).card ∧ (F ∩ T).card = k) := by
      intro k
      rw [rankSeq, prob_projection]
      by_cases hPk : P k
      · simp only [hPk, ↓reduceIte]
        refine prob_congr fun T _ => ?_
        rw [inter_comm F T]
        constructor
        · intro h; exact ⟨h ▸ hPk, h⟩
        · intro h; exact h.2
      · simp only [hPk, ↓reduceIte]
        symm
        have hf : prob ν (fun T => P (F ∩ T).card ∧ (F ∩ T).card = k) = prob ν (fun _ => False) :=
          prob_congr fun T _ => by
            simp only [iff_false, not_and]
            intro h1 h2; exact hPk (h2 ▸ h1)
        rw [hf, prob_false]
    simp_rw [hstep]
    rw [← prob_eq_sum_card_inter]
  · intro k hk
    have hgt : Fintype.card ι < k := by
      rw [mem_range] at hk
      omega
    simp [rankSeq_eq_zero_of_gt _ hgt]
where
  prob_eq_sum_card_inter (ν : Finset ι → ℝ) (F : Finset ι) (P : ℕ → Prop) :
      prob ν (fun T => P (F ∩ T).card) =
        ∑ k ∈ range (Fintype.card ι + 1), prob ν (fun T => P (F ∩ T).card ∧ (F ∩ T).card = k) := by
    classical
    simp only [prob]
    rw [sum_comm]
    refine sum_congr rfl fun T _ => ?_
    by_cases hP : P (F ∩ T).card
    · simp only [hP, ↓reduceIte, true_and]
      rw [sum_eq_single (F ∩ T).card]
      · simp
      · intro k _ hne; simp [Ne.symm hne]
      · intro hnot
        exact absurd (mem_range.mpr (Nat.lt_succ_of_le (card_le_univ (F ∩ T)))) hnot
    · simp [hP]

/-- Using Lemma 2.22 (`lem:SR>=`) and monotonicity in the mean (`bernoulliSum_prob_ge_mono`),
for an SR probability measure `ν`, any subset `F`, and `0 < p₀ ≤ 1` with `p₀ ≤ E_ν[F_T]`, we have
`1 - e^{-p₀} ≤ P_ν[F_T ≥ 1]`. Used in Lemma 7.11 (see `corrections/paper.md`, "Lemma 7.11, the
uses of Lemma 2.22 and Corollary 2.24"). -/
theorem prob_card_ge_one_of_sr
    (hProj : SRClosedProjection) (hBS : SRRankSeqBernoulliSum)
    (hHoeff4 : Hoeffding_Theorem_4_Statement)
    {ι : Type} [Fintype ι] [DecidableEq ι]
    {ν : Finset ι → ℝ} (hprob : IsProbMeasure ν) (hSR : IsStronglyRayleigh ν)
    (F : Finset ι) {p₀ : ℝ} (hp₀_pos : 0 < p₀) (hp₀_le1 : p₀ ≤ 1)
    (hp₀_le : p₀ ≤ expect ν (fun T => ((F ∩ T).card : ℝ))) :
    1 - Real.exp (-p₀) ≤ prob ν (fun T => 1 ≤ (F ∩ T).card) := by
  let νF := projection ν F
  have hνF_prob : IsProbMeasure νF := isProbMeasure_projection hprob F
  have hνF_SR : IsStronglyRayleigh νF := hProj ι ν F hprob hSR
  have hX : IsBernoulliSum (rankSeq νF) (expect ν (fun T => ((F ∩ T).card : ℝ))) := by
    rw [← expect_projection_card ν F]
    exact srRankSeq_isBernoulliSum hBS hνF_prob hνF_SR
  have hge0 : lawProb (rankSeq νF) (0 ≤ ·) = 1 := by
    rw [lawProb_rankSeq_projection]
    simpa using prob_true hprob
  obtain ⟨Y, hY, _, hYle⟩ :=
    bernoulliSum_prob_ge_mono hX hge0 (by simpa using hp₀_pos.le) hp₀_le
  have hceil : (1 : ℕ) = Nat.ceil p₀ :=
    le_antisymm (Nat.ceil_pos.mpr hp₀_pos) (Nat.ceil_le.mpr (by simpa using hp₀_le1))
  obtain ⟨ℓ, hℓp, hbound⟩ := lemma_2_22 hHoeff4 hY hceil
  have hℓle1 : ℓ ≤ 1 := by
    have : (ℓ : ℝ) ≤ (1 : ℕ) := by push_cast; linarith
    exact_mod_cast this
  have hpoi : 1 - Real.exp (-p₀) ≤ poiGe (p₀ - ℓ) (1 - ℓ) := by
    have hcases : ℓ = 0 ∨ ℓ = 1 := by omega
    rcases hcases with rfl | rfl
    · simp [poiGe, poiLe, poi]
    · simp only [Nat.sub_self, poiGe_zero]
      linarith [Real.exp_pos (-p₀)]
  have hprob_eq : lawProb (rankSeq νF) (1 ≤ ·) = prob ν (fun T => 1 ≤ (F ∩ T).card) :=
    lawProb_rankSeq_projection ν F (1 ≤ ·)
  linarith [hYle 1]

/-! ### Elementary analytic inequalities -/

/-- `1 - t * (1 - b) / b ≤ b ^ t` for `0 < b` and `0 ≤ t`. -/
private lemma one_sub_mul_div_le_rpow {b t : ℝ} (hb : 0 < b) (ht : 0 ≤ t) :
    1 - t * (1 - b) / b ≤ b ^ t := by
  have h1 : 1 / b ≤ Real.exp ((1 - b) / b) := by
    have h := Real.add_one_le_exp ((1 - b) / b)
    have heq : (1 - b) / b + 1 = 1 / b := by field_simp [hb.ne']; ring
    linarith
  have h2 : Real.exp (-((1 - b) / b)) ≤ b := by
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) hb]
    simpa [one_div] using h1
  have h3 : Real.exp (-(t * (1 - b) / b)) ≤ b ^ t := by
    have heq : -(t * (1 - b) / b) = (-((1 - b) / b)) * t := by ring
    rw [heq, Real.exp_mul]
    exact Real.rpow_le_rpow (Real.exp_pos _).le h2 ht
  have h4 : 1 - t * (1 - b) / b ≤ Real.exp (-(t * (1 - b) / b)) := by
    linarith [Real.add_one_le_exp (-(t * (1 - b) / b))]
  linarith

/-- `x / (1 + x) ≤ 1 - e^{-x}` for `0 ≤ x`. -/
theorem div_one_add_le_one_sub_exp_neg {x : ℝ} (hx : 0 ≤ x) :
    x / (1 + x) ≤ 1 - Real.exp (-x) := by
  have hpos : 0 < 1 + x := by linarith
  have hexp : 1 + x ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
  have hinv : Real.exp (-x) ≤ 1 / (1 + x) := by
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ hpos hexp
  have heq : 1 - 1 / (1 + x) = x / (1 + x) := by field_simp [hpos.ne']; ring
  linarith

/-- `p ↦ e^{-p} p² / 2` is nondecreasing on `[0, 2]`. -/
private lemma exp_neg_mul_sq_div_two_monoOn :
    MonotoneOn (fun p : ℝ => Real.exp (-p) * p ^ 2 / 2) (Set.Icc 0 2) := by
  refine monotoneOn_of_deriv_nonneg (convex_Icc 0 2) ?_ ?_ ?_
  · fun_prop
  · refine DifferentiableOn.div_const (DifferentiableOn.mul ?_ ?_) 2
    · exact (Real.differentiable_exp.comp differentiable_neg).differentiableOn
    · exact (differentiable_pow 2).differentiableOn
  · intro p hp
    rw [interior_Icc] at hp
    have hderiv : HasDerivAt (fun x : ℝ => Real.exp (-x) * x ^ 2 / 2)
        (Real.exp (-p) * p * (2 - p) / 2) p := by
      have h1 : HasDerivAt (fun x : ℝ => Real.exp (-x)) (Real.exp (-p) * (-1)) p :=
        (hasDerivAt_neg p).exp
      have h2 : HasDerivAt (fun x : ℝ => x ^ 2) (2 * p ^ (2 - 1)) p := hasDerivAt_pow 2 p
      have h3 := (h1.mul h2).div_const 2
      convert h3 using 1
      ring
    rw [hderiv.deriv]
    exact div_nonneg (mul_nonneg (mul_nonneg (Real.exp_pos _).le hp.1.le) (by linarith [hp.2]))
      (by norm_num)

/-- `q ↦ q e^{-q}` is nondecreasing on `[0, 1]`. -/
private lemma mul_exp_neg_monoOn :
    MonotoneOn (fun q : ℝ => q * Real.exp (-q)) (Set.Icc 0 1) := by
  refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1) ?_ ?_ ?_
  · fun_prop
  · exact (differentiable_id.mul (Real.differentiable_exp.comp differentiable_neg)).differentiableOn
  · intro q hq
    rw [interior_Icc] at hq
    have hderiv : HasDerivAt (fun x : ℝ => x * Real.exp (-x)) ((1 - q) * Real.exp (-q)) q := by
      have h1 : HasDerivAt (fun x : ℝ => Real.exp (-x)) (Real.exp (-q) * (-1)) q :=
        (hasDerivAt_neg q).exp
      have h2 := (hasDerivAt_id' q).mul h1
      convert h2 using 1
      ring
    rw [hderiv.deriv]
    exact mul_nonneg (by linarith [hq.2]) (Real.exp_pos _).le

/-- `Real.exp 1 < 2.72`. -/
theorem exp_one_lt : Real.exp 1 < 272 / 100 := by
  have h := Real.exp_one_lt_d9
  linarith

/-- `Real.exp (3 / 2) < 9 / 2`. -/
private lemma exp_three_halves_lt : Real.exp (3 / 2 : ℝ) < 9 / 2 := by
  have h1 : Real.exp 1 < 272 / 100 := exp_one_lt
  have hpos1 : 0 < Real.exp 1 := Real.exp_pos 1
  have h3 : Real.exp 3 < (9 / 2 : ℝ) ^ 2 := by
    have heq : Real.exp 3 = Real.exp 1 * Real.exp 1 * Real.exp 1 := by
      rw [← Real.exp_add, ← Real.exp_add]; norm_num
    rw [heq]
    nlinarith [sq_nonneg (Real.exp 1 - 272 / 100)]
  have hsq : Real.exp (3 / 2 : ℝ) ^ 2 = Real.exp 3 := by
    rw [sq, ← Real.exp_add]; norm_num
  have hpos : 0 < Real.exp (3 / 2 : ℝ) := Real.exp_pos _
  nlinarith

/-- `Real.exp (1 / 2) < 2`. -/
private lemma exp_half_lt : Real.exp (1 / 2 : ℝ) < 2 := by
  have h1 : Real.exp 1 < 272 / 100 := exp_one_lt
  have hsq : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by
    rw [sq, ← Real.exp_add]; norm_num
  have hpos : 0 < Real.exp (1 / 2 : ℝ) := Real.exp_pos _
  nlinarith

/-- Case 1 bound from Lemma 2.21 (`thm:rayleigh_expectconstprob`): for `X ~ BS(p)` with
`3 / 2 < p ≤ 2002 / 1000`, `1 / 4 ≤ X 2`. -/
theorem prob_eq_two_ge_quarter (hHoeff : Theorem_2_15_Statement)
    {X : ℕ → ℝ} {p : ℝ} (hX : IsBernoulliSum X p) (hlo : 3 / 2 < p) (hhi : p ≤ 2002 / 1000) :
    (1 / 4 : ℝ) ≤ X 2 := by
  obtain ⟨ℓ, hℓp, hℓ2, hbound⟩ := lemma_2_21 hHoeff hX (k := 2) (by norm_num; linarith)
    (by norm_num; linarith)
  refine le_trans ?_ hbound
  have hcases : ℓ = 0 ∨ ℓ = 1 ∨ ℓ = 2 := by omega
  rcases hcases with rfl | rfl | rfl
  · -- `ℓ = 0`
    simp only [Nat.cast_zero, sub_zero, Nat.sub_zero, Nat.reduceAdd, Nat.cast_ofNat]
    by_cases hp2 : p ≤ 2
    · have hmax : max (p - 2) 0 = 0 := max_eq_right (by linarith)
      rw [hmax, Real.rpow_zero, mul_one]
      have hmono := exp_neg_mul_sq_div_two_monoOn (show (3 / 2 : ℝ) ∈ Set.Icc 0 2 by norm_num)
        (show p ∈ Set.Icc 0 2 by constructor <;> linarith) hlo.le
      have hpoi : poi p 2 = Real.exp (-p) * p ^ 2 / 2 := by simp [poi]
      rw [hpoi]
      have h32 : (1 / 4 : ℝ) ≤ Real.exp (-(3 / 2 : ℝ)) * (3 / 2 : ℝ) ^ 2 / 2 := by
        rw [Real.exp_neg]
        have he := exp_three_halves_lt
        have hepos : 0 < Real.exp (3 / 2 : ℝ) := Real.exp_pos _
        have hinv : (2 / 9 : ℝ) < (Real.exp (3 / 2 : ℝ))⁻¹ := by
          rw [lt_inv_comm₀ (by norm_num) hepos]; norm_num; exact he
        nlinarith
      linarith
    · push Not at hp2
      have hmax : max (p - 2) 0 = p - 2 := max_eq_left (by linarith)
      rw [hmax]
      have hpoi : poi p 2 = Real.exp (-p) * p ^ 2 / 2 := by simp [poi]
      rw [hpoi]
      have hrpow : (99 / 100 : ℝ) ≤ (1 - p / 3) ^ (p - 2) := by
        have h1 := one_sub_mul_div_le_rpow (b := 1 - p / 3) (t := p - 2) (by linarith) (by linarith)
        have hfrac : (p - 2) * (1 - (1 - p / 3)) / (1 - p / 3) ≤ 1 / 100 := by
          rw [div_le_iff₀ (by linarith)]
          nlinarith
        linarith
      have hexp_ge : (13 / 100 : ℝ) ≤ Real.exp (-p) := by
        have he2 : Real.exp 2 < (272 / 100 : ℝ) ^ 2 := by
          have heq : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
          rw [heq]
          nlinarith [exp_one_lt, Real.exp_pos 1]
        have hneg2 : (10000 / 73984 : ℝ) < Real.exp (-2 : ℝ) := by
          rw [Real.exp_neg, lt_inv_comm₀ (by norm_num) (Real.exp_pos _)]
          norm_num at he2 ⊢; linarith
        have hnegd : (998 / 1000 : ℝ) ≤ Real.exp (-(p - 2)) := by
          linarith [Real.add_one_le_exp (-(p - 2))]
        have hsplit : Real.exp (-p) = Real.exp (-2 : ℝ) * Real.exp (-(p - 2)) := by
          rw [← Real.exp_add]; congr 1; ring
        rw [hsplit]
        nlinarith
      have hsq : (2 : ℝ) ≤ p ^ 2 / 2 := by nlinarith
      have hprod1 : (26 / 100 : ℝ) ≤ Real.exp (-p) * p ^ 2 / 2 := by
        have : Real.exp (-p) * p ^ 2 / 2 = Real.exp (-p) * (p ^ 2 / 2) := by ring
        rw [this]; nlinarith
      nlinarith
  · -- `ℓ = 1`
    simp only [Nat.cast_one, Nat.reduceSub, Nat.reduceAdd, Nat.cast_ofNat]
    by_cases hp2 : p ≤ 2
    · have hmax : max (p - 2) 0 = 0 := max_eq_right (by linarith)
      rw [hmax, Real.rpow_zero, mul_one]
      have hpoi : poi (p - 1) 1 = (p - 1) * Real.exp (-(p - 1)) := by simp [poi]; ring
      rw [hpoi]
      have hmono := mul_exp_neg_monoOn (show (1 / 2 : ℝ) ∈ Set.Icc 0 1 by norm_num)
        (show p - 1 ∈ Set.Icc 0 1 by constructor <;> linarith) (by linarith)
      have hhalf : (1 / 4 : ℝ) ≤ (1 / 2 : ℝ) * Real.exp (-(1 / 2 : ℝ)) := by
        rw [Real.exp_neg]
        have he := exp_half_lt
        have hepos : 0 < Real.exp (1 / 2 : ℝ) := Real.exp_pos _
        have hinv : (1 / 2 : ℝ) < (Real.exp (1 / 2 : ℝ))⁻¹ := by
          rw [lt_inv_comm₀ (by norm_num) hepos]; norm_num; exact he
        nlinarith
      linarith
    · push Not at hp2
      have hmax : max (p - 2) 0 = p - 2 := max_eq_left (by linarith)
      rw [hmax]
      have hpoi : poi (p - 1) 1 = (p - 1) * Real.exp (-(p - 1)) := by simp [poi]; ring
      rw [hpoi]
      have hrpow : (99 / 100 : ℝ) ≤ (1 - (p - 1) / 2) ^ (p - 2) := by
        have h1 := one_sub_mul_div_le_rpow (b := 1 - (p - 1) / 2) (t := p - 2)
          (by linarith) (by linarith)
        have hfrac : (p - 2) * (1 - (1 - (p - 1) / 2)) / (1 - (p - 1) / 2) ≤ 1 / 100 := by
          rw [div_le_iff₀ (by linarith)]
          nlinarith
        linarith
      have hexp_ge : (36 / 100 : ℝ) ≤ Real.exp (-(p - 1)) := by
        have hneg1 : (100 / 272 : ℝ) < Real.exp (-1 : ℝ) := by
          rw [Real.exp_neg, lt_inv_comm₀ (by norm_num) (Real.exp_pos _)]
          norm_num; linarith [exp_one_lt]
        have hnegd : (998 / 1000 : ℝ) ≤ Real.exp (-(p - 2)) := by
          linarith [Real.add_one_le_exp (-(p - 2))]
        have hsplit : Real.exp (-(p - 1)) = Real.exp (-1 : ℝ) * Real.exp (-(p - 2)) := by
          rw [← Real.exp_add]; congr 1; ring
        rw [hsplit]
        nlinarith
      have hprod1 : (36 / 100 : ℝ) ≤ (p - 1) * Real.exp (-(p - 1)) := by nlinarith
      nlinarith
  · -- `ℓ = 2`
    simp only [Nat.cast_ofNat, Nat.sub_self, zero_add, Nat.cast_one, div_one]
    have hp2 : (2 : ℝ) ≤ p := by norm_num at hℓp; exact hℓp
    have hmax : max (p - 2) 0 = p - 2 := max_eq_left (by linarith)
    rw [hmax]
    have hpoi : poi (p - 2) 0 = Real.exp (-(p - 2)) := by simp [poi]
    rw [hpoi]
    have hexp : (998 / 1000 : ℝ) ≤ Real.exp (-(p - 2)) := by
      linarith [Real.add_one_le_exp (-(p - 2))]
    have hrpow : (99 / 100 : ℝ) ≤ (1 - (p - 2)) ^ (p - 2) := by
      have h1 := one_sub_mul_div_le_rpow (b := 1 - (p - 2)) (t := p - 2)
        (by linarith) (by linarith)
      have hfrac : (p - 2) * (1 - (1 - (p - 2))) / (1 - (p - 2)) ≤ 1 / 100 := by
        rw [div_le_iff₀ (by linarith)]
        nlinarith
      linarith
    nlinarith

/-- Case 2 bound from Lemma 2.21 (`thm:rayleigh_expectconstprob`): for `X ~ BS(p)` with `0 < α`,
`1 + α ≤ p ≤ 3 / 2`, `min (e^{-1} / 2) (α e^{-α}) ≤ X 2`. -/
theorem prob_eq_two_case2 (hHoeff : Theorem_2_15_Statement)
    {X : ℕ → ℝ} {p α : ℝ} (hX : IsBernoulliSum X p)
    (hα : 0 < α) (hlo : 1 + α ≤ p) (hhi : p ≤ 3 / 2) :
    min (Real.exp (-1 : ℝ) / 2) (α * Real.exp (-α)) ≤ X 2 := by
  obtain ⟨ℓ, hℓp, hℓ2, hbound⟩ := lemma_2_21 hHoeff hX (k := 2) (by norm_num; linarith)
    (by norm_num; linarith)
  have hmax : max (p - (2 : ℕ)) 0 = 0 := max_eq_right (by norm_num; linarith)
  rw [hmax, Real.rpow_zero, mul_one] at hbound
  have hℓlt2 : ℓ < 2 := by
    have : (ℓ : ℝ) < (2 : ℕ) := by push_cast; linarith
    exact_mod_cast this
  refine le_trans ?_ hbound
  have hcases : ℓ = 0 ∨ ℓ = 1 := by omega
  rcases hcases with rfl | rfl
  · refine le_trans (min_le_left _ _) ?_
    simp only [Nat.cast_zero, sub_zero, Nat.sub_zero]
    have hpoi : poi p 2 = Real.exp (-p) * p ^ 2 / 2 := by simp [poi]
    rw [hpoi]
    have hmono := exp_neg_mul_sq_div_two_monoOn (show (1 : ℝ) ∈ Set.Icc 0 2 by norm_num)
      (show p ∈ Set.Icc 0 2 by constructor <;> linarith) (by linarith)
    simpa using hmono
  · refine le_trans (min_le_right _ _) ?_
    simp only [Nat.cast_one, Nat.reduceSub]
    have hpoi : poi (p - 1) 1 = (p - 1) * Real.exp (-(p - 1)) := by simp [poi]; ring
    rw [hpoi]
    exact mul_exp_neg_monoOn (show α ∈ Set.Icc 0 1 by constructor <;> linarith)
      (show p - 1 ∈ Set.Icc 0 1 by constructor <;> linarith) (by linarith)

end MetricTSP
