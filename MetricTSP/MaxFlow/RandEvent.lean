module

public import MetricTSP.Basic.Measures

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Randomized events on `2^ι` (Section 5.2)

In Proposition 5.6 (`lem:maxflow`) and Definition 5.8 (`def:max-flow-event`), the event
`ℰ_{A,B}(T)` is randomized: each sample `T ⊆ ι` is accepted with a probability `a T ∈ [0, 1]`
depending on `T` (using auxiliary randomness independent of any other coordinate).

This file represents a randomized event by its acceptance function `a : Finset ι → ℝ` satisfying
`IsRandEvent a` (`∀ T, 0 ≤ a T ∧ a T ≤ 1`):

* `randProb μ a`: the acceptance probability `P_μ[ℰ] = ∑ T, μ T * a T`.
* `condRand μ a`: `μ` conditioned on `ℰ`, given by `T ↦ μ T * a T / randProb μ a` (the zero
  function when `randProb μ a = 0`).
* `randEventOfPred P`: an ordinary event `P : Finset ι → Prop` viewed as a `{0, 1}`-valued
  acceptance function; `randProb` and `condRand` agree with `prob` and `cond`.
* `randEventRestrict P a`: intersecting an ordinary event `P` with a randomized event `a`,
  matching the two-step conditioning used in Definition 5.8 (`def:max-flow-event`).
* `randProb_product_right` and `condRand_product_right`: a randomized event depending only on the
  second factor `F` of `product μ ν E F` has the same probability as under `ν` and preserves the
  product decomposition.
-/

namespace MetricTSP

open Finset

@[expose] public section

variable {ι : Type*} [Fintype ι]

/-- A randomized event on `2^ι` is represented by its acceptance probability `a T ∈ [0, 1]` for
each sample `T ⊆ ι`. -/
def IsRandEvent (a : Finset ι → ℝ) : Prop :=
  ∀ T, 0 ≤ a T ∧ a T ≤ 1

/-- The probability `P_μ[ℰ] = ∑ T, μ T * a T` of a randomized event with acceptance function `a`. -/
def randProb (μ a : Finset ι → ℝ) : ℝ :=
  ∑ T, μ T * a T

/-- The measure `μ` conditioned on the randomized event `a`: `T ↦ μ T * a T / P_μ[a]`. It is the
zero function when `randProb μ a = 0`. -/
noncomputable def condRand (μ a : Finset ι → ℝ) : Finset ι → ℝ :=
  fun T => μ T * a T / randProb μ a

open Classical in
/-- An ordinary event `P : Finset ι → Prop` viewed as a deterministic randomized event
`T ↦ 1_{P T}`. -/
noncomputable def randEventOfPred (P : Finset ι → Prop) : Finset ι → ℝ :=
  fun T => if P T then 1 else 0

open Classical in
/-- The conjunction of an ordinary event `P` and a randomized event `a`: accept `T` with
probability `a T` if `P T` holds, and `0` otherwise. -/
noncomputable def randEventRestrict (P : Finset ι → Prop) (a : Finset ι → ℝ) : Finset ι → ℝ :=
  fun T => if P T then a T else 0

end

public section

variable {ι : Type*} [Fintype ι]

/-- `randProb μ a` equals the expectation `expect μ a`. -/
theorem randProb_eq_expect (μ a : Finset ι → ℝ) : randProb μ a = expect μ a :=
  rfl

/-- `0 ≤ randProb μ a` for any probability measure `μ` and randomized event `a`. -/
theorem randProb_nonneg {μ a : Finset ι → ℝ} (hprob : IsProbMeasure μ) (ha : IsRandEvent a) :
    0 ≤ randProb μ a :=
  sum_nonneg fun T _ => mul_nonneg (hprob.1 T) (ha T).1

/-- `randProb μ a ≤ 1` for any probability measure `μ` and randomized event `a`. -/
theorem randProb_le_one {μ a : Finset ι → ℝ} (hprob : IsProbMeasure μ) (ha : IsRandEvent a) :
    randProb μ a ≤ 1 := by
  calc
    randProb μ a = ∑ T, μ T * a T := rfl
    _ ≤ ∑ T, μ T * 1 := sum_le_sum fun T _ => mul_le_mul_of_nonneg_left (ha T).2 (hprob.1 T)
    _ = ∑ T, μ T := by simp
    _ = 1 := hprob.2

/-- Monotonicity of `randProb μ` in the acceptance function. -/
theorem randProb_mono {μ a b : Finset ι → ℝ} (hprob : IsProbMeasure μ) (hab : ∀ T, a T ≤ b T) :
    randProb μ a ≤ randProb μ b :=
  sum_le_sum fun T _ => mul_le_mul_of_nonneg_left (hab T) (hprob.1 T)

/-- `randProb μ a` depends only on the values of `a` on the support of `μ`. -/
theorem randProb_congr {μ a b : Finset ι → ℝ} (h : ∀ T, μ T ≠ 0 → a T = b T) :
    randProb μ a = randProb μ b := by
  refine sum_congr rfl fun T _ => ?_
  by_cases hT : μ T = 0
  · simp [hT]
  · rw [h T hT]

/-- Conditioning a probability measure `μ` on a randomized event `a` of positive probability yields
a probability measure. -/
theorem isProbMeasure_condRand {μ a : Finset ι → ℝ} (hprob : IsProbMeasure μ)
    (ha : IsRandEvent a) (hpos : 0 < randProb μ a) :
    IsProbMeasure (condRand μ a) := by
  refine ⟨fun T => div_nonneg (mul_nonneg (hprob.1 T) (ha T).1) hpos.le, ?_⟩
  simp only [condRand, ← sum_div]
  exact div_self hpos.ne'

/-- Support characterization of `condRand μ a` when `randProb μ a > 0`. -/
theorem condRand_ne_zero_iff {μ a : Finset ι → ℝ} (hpos : 0 < randProb μ a) (T : Finset ι) :
    condRand μ a T ≠ 0 ↔ μ T ≠ 0 ∧ a T ≠ 0 := by
  simp only [condRand, div_ne_zero_iff, mul_ne_zero_iff]
  exact ⟨fun h => h.1, fun h => ⟨h, hpos.ne'⟩⟩

/-- Every set in the support of `condRand μ a` lies in the support of `μ` and has strictly positive
acceptance probability. -/
theorem condRand_support {μ a : Finset ι → ℝ} (hprob : IsProbMeasure μ) (ha : IsRandEvent a)
    (hpos : 0 < randProb μ a) {T : Finset ι} (hT : condRand μ a T ≠ 0) :
    0 < μ T ∧ 0 < a T := by
  obtain ⟨hμT, haT⟩ := (condRand_ne_zero_iff hpos T).mp hT
  exact ⟨lt_of_le_of_ne (hprob.1 T) (Ne.symm hμT), lt_of_le_of_ne (ha T).1 (Ne.symm haT)⟩

/-- Formula for the probability of an event `P` under `condRand μ a`. -/
theorem prob_condRand (μ a : Finset ι → ℝ) (P : Finset ι → Prop) :
    prob (condRand μ a) P = (∑ T, by classical exact if P T then μ T * a T else 0) / randProb μ a := by
  classical
  simp only [prob, condRand, sum_div]
  refine sum_congr rfl fun T _ => ?_
  by_cases hP : P T <;> simp [hP]

/-- `P_{condRand μ a}[P] = 1` if and only if `P` holds on every sample with `μ T ≠ 0` and
`a T ≠ 0`. -/
theorem prob_condRand_eq_one_iff {μ a : Finset ι → ℝ} (hprob : IsProbMeasure μ)
    (ha : IsRandEvent a) (hpos : 0 < randProb μ a) (P : Finset ι → Prop) :
    prob (condRand μ a) P = 1 ↔ ∀ T, μ T ≠ 0 → a T ≠ 0 → P T := by
  classical
  rw [prob_condRand, div_eq_one_iff_eq hpos.ne']
  constructor
  · intro heq T hμT haT
    by_contra hnot
    have hlt : (if P T then μ T * a T else 0) < μ T * a T := by
      simp only [hnot, ↓reduceIte]
      exact mul_pos (lt_of_le_of_ne (hprob.1 T) (Ne.symm hμT))
        (lt_of_le_of_ne (ha T).1 (Ne.symm haT))
    have hsum_lt : (∑ S : Finset ι, if P S then μ S * a S else 0) < ∑ S : Finset ι, μ S * a S :=
      sum_lt_sum (fun S _ => by
        by_cases hPS : P S
        · simp [hPS]
        · simp [hPS, mul_nonneg (hprob.1 S) (ha S).1]) ⟨T, mem_univ T, hlt⟩
    exact hsum_lt.ne heq
  · intro hall
    refine sum_congr rfl fun T _ => ?_
    by_cases hμT : μ T = 0
    · simp [hμT]
    · by_cases haT : a T = 0
      · simp [haT]
      · simp [hall T hμT haT]

/-- Formula for the expectation of `f` under `condRand μ a`. -/
theorem expect_condRand (μ a f : Finset ι → ℝ) :
    expect (condRand μ a) f = (∑ T, μ T * a T * f T) / randProb μ a := by
  simp only [expect, condRand, sum_div]
  refine sum_congr rfl fun T _ => ?_
  ring

/-- Formula for the marginal of `e` under `condRand μ a`. -/
theorem marginal_condRand [DecidableEq ι] (μ a : Finset ι → ℝ) (e : ι) :
    marginal (condRand μ a) e =
      (∑ T, if e ∈ T then μ T * a T else 0) / randProb μ a := by
  simp only [marginal, prob, condRand, sum_div]
  refine sum_congr rfl fun T _ => ?_
  by_cases h : e ∈ T <;> simp [h]

omit [Fintype ι] in
/-- An ordinary event `P` yields a valid randomized event `randEventOfPred P`. -/
theorem isRandEvent_ofPred (P : Finset ι → Prop) : IsRandEvent (randEventOfPred P) := by
  classical
  intro T
  simp only [randEventOfPred]
  split_ifs <;> norm_num

/-- For an ordinary event `P`, `randProb μ (randEventOfPred P) = prob μ P`. -/
theorem randProb_ofPred (μ : Finset ι → ℝ) (P : Finset ι → Prop) :
    randProb μ (randEventOfPred P) = prob μ P := by
  classical
  simp only [randProb, randEventOfPred, prob]
  refine sum_congr rfl fun T _ => ?_
  by_cases hP : P T <;> simp [hP]

/-- For an ordinary event `P`, `condRand μ (randEventOfPred P) = cond μ P`. -/
theorem condRand_ofPred (μ : Finset ι → ℝ) (P : Finset ι → Prop) :
    condRand μ (randEventOfPred P) = cond μ P := by
  classical
  ext T
  simp only [condRand, randEventOfPred, cond, randProb_ofPred]
  by_cases hP : P T <;> simp [hP]

omit [Fintype ι] in
/-- Restricting a randomized event to an ordinary event `P` yields a valid randomized event. -/
theorem isRandEvent_restrict {a : Finset ι → ℝ} (ha : IsRandEvent a) (P : Finset ι → Prop) :
    IsRandEvent (randEventRestrict P a) := by
  classical
  intro T
  simp only [randEventRestrict]
  split_ifs
  · exact ha T
  · exact ⟨le_rfl, zero_le_one⟩

/-- Chain rule for the probability of `P` followed by a randomized event `a`. -/
theorem randProb_restrict {μ a : Finset ι → ℝ} {P : Finset ι → Prop} (hP : 0 < prob μ P) :
    randProb μ (randEventRestrict P a) = prob μ P * randProb (cond μ P) a := by
  classical
  simp only [randProb, randEventRestrict, cond, mul_sum]
  refine sum_congr rfl fun T _ => ?_
  by_cases hPT : P T
  · simp only [hPT, ↓reduceIte]
    field_simp [hP.ne']
  · simp [hPT]

/-- Conditioning on `P` and then on `a` is the same as conditioning directly on
`randEventRestrict P a`. -/
theorem condRand_restrict {μ a : Finset ι → ℝ} {P : Finset ι → Prop} (hP : 0 < prob μ P) :
    condRand (cond μ P) a = condRand μ (randEventRestrict P a) := by
  classical
  ext T
  simp only [condRand, cond, randEventRestrict, randProb_restrict hP]
  by_cases hPT : P T
  · simp only [hPT, ↓reduceIte]
    by_cases hr : randProb (cond μ P) a = 0
    · simp [hr]
    · field_simp [hP.ne', hr]
  · simp [hPT]

section Product

variable [DecidableEq ι]

/-- A randomized event depending only on `F` has the same probability under `product μ ν E F` as
under `ν`, when `E` and `F` are disjoint and `μ, ν` are supported on `E, F` with `μ` a
probability measure. -/
theorem randProb_product_right {μ ν a : Finset ι → ℝ} {E F : Finset ι}
    (hdisj : Disjoint E F) (hμ_prob : IsProbMeasure μ)
    (hμ_supp : IsSupportedOn μ E) (hν_supp : IsSupportedOn ν F) (ha_dep : DependsOn a F) :
    randProb (product μ ν E F) a = randProb ν a := by
  have hμ_sum : ∑ A ∈ E.powerset, μ A = 1 := by
    rw [← hμ_prob.2]
    refine sum_subset (subset_univ _) fun A _ hA => ?_
    by_contra hne
    exact hA (mem_powerset.mpr (hμ_supp A hne))
  have hν_sum : randProb ν a = ∑ B ∈ F.powerset, ν B * a B := by
    simp only [randProb]
    symm
    refine sum_subset (subset_univ _) fun B _ hB => ?_
    have h0 : ν B = 0 := by
      by_contra hne
      exact hB (mem_powerset.mpr (hν_supp B hne))
    simp [h0]
  have hp_sum : randProb (product μ ν E F) a =
      ∑ S ∈ (E ∪ F).powerset, μ (S ∩ E) * (ν (S ∩ F) * a (S ∩ F)) := by
    simp only [randProb, product]
    rw [← sum_subset (subset_univ (E ∪ F).powerset)]
    · refine sum_congr rfl fun S hS => ?_
      have hSF : a S = a (S ∩ F) := ha_dep S (S ∩ F) (by rw [inter_assoc, inter_self])
      simp only [mem_powerset.mp hS, ↓reduceIte, hSF]
      ring
    · intro S _ hS
      simp [mem_powerset.not.mp hS]
  rw [hp_sum, hν_sum, ← one_mul (∑ B ∈ F.powerset, ν B * a B), ← hμ_sum, sum_mul_sum,
    ← sum_product']
  refine sum_bij (fun S _ => (S ∩ E, S ∩ F)) ?_ ?_ ?_ ?_
  · intro S _
    exact mem_product.mpr ⟨mem_powerset.mpr inter_subset_right, mem_powerset.mpr inter_subset_right⟩
  · intro S₁ hS₁ S₂ hS₂ heq
    rw [Prod.mk.injEq] at heq
    rw [mem_powerset] at hS₁ hS₂
    have h1 : S₁ = (S₁ ∩ E) ∪ (S₁ ∩ F) := by
      rw [← inter_union_distrib_left, inter_eq_left.mpr hS₁]
    have h2 : S₂ = (S₂ ∩ E) ∪ (S₂ ∩ F) := by
      rw [← inter_union_distrib_left, inter_eq_left.mpr hS₂]
    rw [h1, h2, heq.1, heq.2]
  · intro p hp
    rcases mem_product.mp hp with ⟨hA, hB⟩
    rw [mem_powerset] at hA hB
    refine ⟨p.1 ∪ p.2, mem_powerset.mpr (union_subset_union hA hB), ?_⟩
    rw [Prod.mk.injEq]
    constructor
    · rw [union_inter_distrib_right, inter_eq_left.mpr hA,
        disjoint_iff_inter_eq_empty.mp (hdisj.symm.mono_left hB), union_empty]
    · rw [union_inter_distrib_right, inter_eq_left.mpr hB,
        disjoint_iff_inter_eq_empty.mp (hdisj.mono_left hA), empty_union]
  · intro S _
    rfl

/-- Conditioning `product μ ν E F` on a randomized event depending only on `F` yields
`product μ (condRand ν a) E F`. -/
theorem condRand_product_right {μ ν a : Finset ι → ℝ} {E F : Finset ι}
    (hdisj : Disjoint E F) (hμ_prob : IsProbMeasure μ)
    (hμ_supp : IsSupportedOn μ E) (hν_supp : IsSupportedOn ν F) (ha_dep : DependsOn a F) :
    condRand (product μ ν E F) a = product μ (condRand ν a) E F := by
  ext S
  simp only [condRand, product, randProb_product_right hdisj hμ_prob hμ_supp hν_supp ha_dep]
  split_ifs with hS
  · have hSF : a S = a (S ∩ F) := ha_dep S (S ∩ F) (by rw [inter_assoc, inter_self])
    rw [hSF]
    ring
  · simp

end Product

end

end MetricTSP
