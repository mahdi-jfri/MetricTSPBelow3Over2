module

public import MetricTSP.Basic.Measures
public import TSPGap.AdjacentLayers

/-!
# Bridge between `MetricTSP` and `TSPGap` strongly Rayleigh definitions

Relates `MetricTSP`'s generating polynomials, strong Rayleigh property, probabilities,
projections, and truncations to `TSPGap`'s `MvPolynomial`-based `genPoly`, `IsRealStable`,
`WeightNonneg`, `totalMass`, `weightMass`, and `projLayer`.
-/

@[expose] public section

namespace MetricTSP

open Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Evaluation of `TSPGap.genPoly μ` at `z : ι → ℂ` equals `MetricTSP.genPoly μ z`. -/
theorem eval_map_tspGenPoly_eq (μ : Finset ι → ℝ) (z : ι → ℂ) :
    MvPolynomial.eval z ((TSPGap.genPoly μ).map (algebraMap ℝ ℂ)) = genPoly μ z := by
  rw [TSPGap.eval_map_genPoly]
  rfl

/-- `MetricTSP.IsStronglyRayleigh μ` is equivalent to `TSPGap.IsRealStable (TSPGap.genPoly μ)`. -/
theorem isStronglyRayleigh_iff_isRealStable (μ : Finset ι → ℝ) :
    IsStronglyRayleigh μ ↔ TSPGap.IsRealStable (TSPGap.genPoly μ) := by
  constructor
  · intro h z hz
    rw [eval_map_tspGenPoly_eq]
    exact h z hz
  · intro h z hz
    rw [← eval_map_tspGenPoly_eq]
    exact h z hz

omit [DecidableEq ι] in
theorem IsProbMeasure.weightNonneg {μ : Finset ι → ℝ} (h : IsProbMeasure μ) :
    TSPGap.WeightNonneg μ := h.1

omit [DecidableEq ι] in
theorem IsProbMeasure.totalMass {μ : Finset ι → ℝ} (h : IsProbMeasure μ) :
    TSPGap.totalMass μ = 1 := h.2

omit [DecidableEq ι] in
/-- `MetricTSP.prob` equals `TSPGap.weightMass`. -/
theorem prob_eq_weightMass (μ : Finset ι → ℝ) (P : Finset ι → Prop) :
    prob μ P = TSPGap.weightMass μ P := by
  classical
  simp only [prob, TSPGap.weightMass]

omit [DecidableEq ι] in
/-- `MetricTSP.rankSeq μ k` equals `TSPGap.weightMass μ (fun S => S.card = k)`. -/
theorem rankSeq_eq_weightMass (μ : Finset ι → ℝ) (k : ℕ) :
    rankSeq μ k = TSPGap.weightMass μ (fun S => S.card = k) :=
  prob_eq_weightMass μ _

/-- `MetricTSP.rankSeq μ k` equals the `k`-th coefficient of `TSPGap.rankPoly μ univ`. -/
theorem coeff_rankPoly_univ (μ : Finset ι → ℝ) (k : ℕ) :
    (TSPGap.rankPoly μ Finset.univ).coeff k = rankSeq μ k := by
  rw [TSPGap.coeff_rankPoly, rankSeq_eq_weightMass]
  exact TSPGap.weightMass_congr fun S => by simp

/-- Positive coordinate scaling and nonzero overall scaling preserve `IsStronglyRayleigh`. -/
theorem isStronglyRayleigh_scale_mul {μ : Finset ι → ℝ} (hSR : IsStronglyRayleigh μ)
    {c : ι → ℝ} (hc : ∀ e, 0 < c e) {a : ℝ} (ha : a ≠ 0) :
    IsStronglyRayleigh (fun S => a * (μ S * ∏ e ∈ S, c e)) := by
  rw [isStronglyRayleigh_iff_isRealStable] at hSR ⊢
  rw [← TSPGap.const_mul_genPoly, ← TSPGap.bind₁_scale_genPoly]
  exact (hSR.scale hc).const_mul ha

omit [DecidableEq ι] in
/-- `cond μ P` is a probability measure whenever `0 < prob μ P`. -/
theorem isProbMeasure_cond {μ : Finset ι → ℝ} {P : Finset ι → Prop}
    (hprob : IsProbMeasure μ) (hpos : 0 < prob μ P) :
    IsProbMeasure (cond μ P) := by
  classical
  refine ⟨fun S => ?_, ?_⟩
  · unfold cond
    split_ifs
    · exact div_nonneg (hprob.1 S) hpos.le
    · exact le_rfl
  · unfold cond
    have hsum : ∑ S : Finset ι, (if P S then μ S / prob μ P else 0) =
        (∑ S : Finset ι, if P S then μ S else 0) / prob μ P := by
      rw [sum_div]
      refine sum_congr rfl fun S _ => ?_
      split_ifs <;> simp
    rw [hsum]
    have hp : (∑ S : Finset ι, if P S then μ S else 0) = prob μ P := by
      unfold prob
      refine sum_congr rfl fun S _ => ?_
      by_cases h : P S <;> simp [h]
    rw [hp, div_self hpos.ne']

/-- `projection μ F` is a probability measure whenever `μ` is. -/
theorem isProbMeasure_projection {μ : Finset ι → ℝ} (hprob : IsProbMeasure μ) (F : Finset ι) :
    IsProbMeasure (projection μ F) := by
  classical
  refine ⟨fun A => ?_, ?_⟩
  · unfold projection
    split_ifs
    · exact sum_nonneg fun S _ => by split_ifs <;> [exact hprob.1 S; exact le_rfl]
    · exact le_rfl
  · unfold projection
    have h1 : ∀ A : Finset ι,
        (if A ⊆ F then ∑ S : Finset ι, if S ∩ F = A then μ S else 0 else 0) =
        ∑ S ∈ univ.filter (fun S => S ∩ F = A), μ S := by
      intro A
      split_ifs with hAF
      · rw [sum_filter]
      · symm
        refine sum_eq_zero fun S hS => ?_
        have heq := (mem_filter.mp hS).2
        exact absurd (heq ▸ inter_subset_right) hAF
    rw [sum_congr rfl fun A _ => h1 A, sum_fiberwise univ (fun S : Finset ι => S ∩ F) μ]
    exact hprob.2

omit [DecidableEq ι] in
/-- `truncation μ k` is a probability measure whenever `0 < rankSeq μ k`. -/
theorem isProbMeasure_truncation {μ : Finset ι → ℝ} {k : ℕ}
    (hprob : IsProbMeasure μ) (hpos : 0 < rankSeq μ k) :
    IsProbMeasure (truncation μ k) := by
  have heq : truncation μ k = cond μ (fun S => S.card = k) := by
    classical
    funext S
    unfold truncation cond prob
    by_cases h : S.card = k
    · simp only [h, ↓reduceIte]
      congr 1
      refine sum_congr rfl fun T _ => ?_
      by_cases hT : T.card = k <;> simp [hT]
    · simp only [h, ↓reduceIte]
  rw [heq]
  exact isProbMeasure_cond hprob hpos

/-- Generating polynomial of `projection μ F` sets variables outside `F` to `1`. -/
theorem genPoly_projection (μ : Finset ι → ℝ) (F : Finset ι) (z : ι → ℂ) :
    genPoly (projection μ F) z = genPoly μ (fun e => if e ∈ F then z e else 1) := by
  classical
  unfold genPoly projection
  have h1 : ∀ A : Finset ι,
      ((if A ⊆ F then ∑ S : Finset ι, if S ∩ F = A then μ S else 0 else 0 : ℝ) : ℂ) *
        ∏ e ∈ A, z e =
      ∑ S ∈ univ.filter (fun S => S ∩ F = A), (μ S : ℂ) * ∏ e ∈ S ∩ F, z e := by
    intro A
    split_ifs with hAF
    · push_cast
      rw [sum_mul, sum_filter]
      refine sum_congr rfl fun S _ => ?_
      by_cases h : S ∩ F = A
      · simp [h]
      · simp [h]
    · simp only [Complex.ofReal_zero, zero_mul]
      symm
      refine sum_eq_zero fun S hS => ?_
      exact absurd ((mem_filter.mp hS).2 ▸ inter_subset_right) hAF
  rw [sum_congr rfl fun A _ => h1 A,
    sum_fiberwise univ (fun S : Finset ι => S ∩ F) (fun S => (μ S : ℂ) * ∏ e ∈ S ∩ F, z e)]
  refine sum_congr rfl fun S _ => ?_
  congr 1
  rw [prod_ite_mem S F z]

omit [DecidableEq ι] in
/-- Nonnegativity of `prob μ P` for a probability measure. -/
theorem prob_nonneg {μ : Finset ι → ℝ} (hprob : IsProbMeasure μ) (P : Finset ι → Prop) :
    0 ≤ prob μ P := by
  rw [prob_eq_weightMass]
  exact TSPGap.weightMass_nonneg hprob.1 P

end MetricTSP
