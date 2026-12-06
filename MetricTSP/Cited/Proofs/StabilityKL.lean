module

public import MetricTSP.Basic.SpanningTrees
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import MetricTSP.Cited.StronglyRayleigh
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# KL divergence identity and finite Pinsker's inequality

Defines the KL divergence `klDiv` on finite types and the dual objects `dualZ`, `expTreeDist`,
and `dualObj` for exponential-family spanning tree distributions, and proves:

* `kl_eq_h_sub_entropy`: for any spanning tree distribution `q` with marginals `θ` on `E`,
  `klDiv q (expTreeDist E y) = dualObj E θ y - entropy q`.
* `klDiv_nonneg`: nonnegativity of KL divergence (`0 ≤ klDiv p q`).
* `entropy_le_dualObj`: weak duality `entropy q ≤ dualObj E θ y`.
* `pinsker_finite`: Pinsker's inequality `∑ a, |p a - q a| ≤ √(2 * klDiv p q)` on finite types.
-/

@[expose] public section

namespace MetricTSP

open Finset

/-! ### Definitions -/

/-- Kullback–Leibler divergence `KL(p ‖ q) = ∑ a, p a * log (p a / q a)` on a finite type
(using Lean's convention `0 * log 0 = 0`). -/
noncomputable def klDiv {α : Type*} [Fintype α] (p q : α → ℝ) : ℝ :=
  ∑ a, p a * Real.log (p a / q a)

/-- Partition function `Z(y) = ∑_{T ∈ spanningTrees E} exp(∑_{e ∈ T} y_e)` for dual variables
`y : Sym2 V → ℝ`. -/
noncomputable def dualZ {V : Type*} [Fintype V] [DecidableEq V]
    (E : Finset (Sym2 V)) (y : Sym2 V → ℝ) : ℝ :=
  ∑ T ∈ spanningTrees E, Real.exp (∑ e ∈ T, y e)

/-- The `e^y`-uniform spanning tree distribution `q^y` on `G = (V, E)`. -/
noncomputable def expTreeDist {V : Type*} [Fintype V] [DecidableEq V]
    (E : Finset (Sym2 V)) (y : Sym2 V → ℝ) : Finset (Sym2 V) → ℝ :=
  lambdaUniform E (fun e => Real.exp (y e))

/-- Dual objective `h_θ(y) = log Z(y) - ∑_{e ∈ E} y_e θ_e`. -/
noncomputable def dualObj {V : Type*} [Fintype V] [DecidableEq V]
    (E : Finset (Sym2 V)) (θ y : Sym2 V → ℝ) : ℝ :=
  Real.log (dualZ E y) - ∑ e ∈ E, y e * θ e

/-! ### Basic properties of `dualZ` and `expTreeDist` -/

theorem treeWeight_exp {V : Type*} [DecidableEq V] (y : Sym2 V → ℝ) (T : Finset (Sym2 V)) :
    treeWeight (fun e => Real.exp (y e)) T = Real.exp (∑ e ∈ T, y e) := by
  unfold treeWeight
  exact (Real.exp_sum T y).symm

theorem dualZ_eq_sum_treeWeight {V : Type*} [Fintype V] [DecidableEq V]
    (E : Finset (Sym2 V)) (y : Sym2 V → ℝ) :
    dualZ E y = ∑ T ∈ spanningTrees E, treeWeight (fun e => Real.exp (y e)) T := by
  unfold dualZ
  exact sum_congr rfl fun T _ => (treeWeight_exp y T).symm

theorem dualZ_pos {V : Type*} [Fintype V] [DecidableEq V]
    {E : Finset (Sym2 V)} (hΩ : (spanningTrees E).Nonempty) (y : Sym2 V → ℝ) :
    0 < dualZ E y :=
  sum_pos (fun _ _ => Real.exp_pos _) hΩ

theorem spanningTrees_nonempty_of_dist {V : Type*} [Fintype V] [DecidableEq V]
    {E : Finset (Sym2 V)} {q : Finset (Sym2 V) → ℝ} (hq : IsSpanningTreeDist E q) :
    (spanningTrees E).Nonempty := by
  classical
  by_contra hemp
  rw [not_nonempty_iff_eq_empty] at hemp
  have h0 : ∑ T : Finset (Sym2 V), q T = 0 := sum_eq_zero fun T _ => by
    by_contra hne
    have hT := hq.2 T hne
    have hmem : T ∈ spanningTrees E := mem_filter.mpr ⟨mem_powerset.mpr hT.1, hT⟩
    rw [hemp] at hmem
    exact notMem_empty T hmem
  linarith [hq.1.2]

theorem expTreeDist_isLambdaUniform {V : Type*} [Fintype V] [DecidableEq V]
    {E : Finset (Sym2 V)} (hΩ : (spanningTrees E).Nonempty) (y : Sym2 V → ℝ) :
    IsLambdaUniform E (expTreeDist E y) :=
  ⟨fun e => Real.exp (y e), fun _ _ => (Real.exp_pos _).le,
    by rw [← dualZ_eq_sum_treeWeight]; exact dualZ_pos hΩ y, rfl⟩

theorem expTreeDist_isSpanningTreeDist {V : Type*} [Fintype V] [DecidableEq V]
    {E : Finset (Sym2 V)} (hΩ : (spanningTrees E).Nonempty) (y : Sym2 V → ℝ) :
    IsSpanningTreeDist E (expTreeDist E y) :=
  isLambdaUniform_isSpanningTreeDist (expTreeDist_isLambdaUniform hΩ y)

theorem expTreeDist_apply_of_mem {V : Type*} [Fintype V] [DecidableEq V]
    {E : Finset (Sym2 V)} (y : Sym2 V → ℝ) {T : Finset (Sym2 V)} (hT : T ∈ spanningTrees E) :
    expTreeDist E y T = Real.exp (∑ e ∈ T, y e) / dualZ E y := by
  classical
  have htree : IsSpanningTree E T := (mem_filter.mp hT).2
  unfold expTreeDist lambdaUniform
  simp only [htree, ↓reduceIte, treeWeight_exp, dualZ_eq_sum_treeWeight]

theorem expTreeDist_pos_of_mem {V : Type*} [Fintype V] [DecidableEq V]
    {E : Finset (Sym2 V)} (hΩ : (spanningTrees E).Nonempty) (y : Sym2 V → ℝ)
    {T : Finset (Sym2 V)} (hT : T ∈ spanningTrees E) :
    0 < expTreeDist E y T := by
  rw [expTreeDist_apply_of_mem y hT]
  exact div_pos (Real.exp_pos _) (dualZ_pos hΩ y)

/-! ### KL divergence nonnegativity and the KL identity -/

/-- Nonnegativity of KL divergence on a finite type: `0 ≤ klDiv p q` for probability distributions
`p, q` with `supp(p) ⊆ supp(q)`. -/
theorem klDiv_nonneg {α : Type*} [Fintype α] {p q : α → ℝ}
    (hp_nn : ∀ a, 0 ≤ p a) (hp_sum : ∑ a, p a = 1)
    (hq_nn : ∀ a, 0 ≤ q a) (hq_sum : ∑ a, q a = 1)
    (habs : ∀ a, p a ≠ 0 → 0 < q a) :
    0 ≤ klDiv p q := by
  unfold klDiv
  have hterm : ∀ a : α, p a - q a ≤ p a * Real.log (p a / q a) := by
    intro a
    by_cases hp0 : p a = 0
    · simp only [hp0, zero_sub, zero_mul]
      linarith [hq_nn a]
    · have hp_pos : 0 < p a := lt_of_le_of_ne (hp_nn a) (Ne.symm hp0)
      have hq_pos : 0 < q a := habs a hp0
      have hlog := Real.log_le_sub_one_of_pos (div_pos hq_pos hp_pos)
      have hinv : Real.log (q a / p a) = -Real.log (p a / q a) := by
        rw [← Real.log_inv, inv_div]
      rw [hinv] at hlog
      have hmul := mul_le_mul_of_nonneg_left hlog hp_pos.le
      have hrhs : p a * (q a / p a - 1) = q a - p a := by field_simp [hp_pos.ne']
      linarith
  have hsum := sum_le_sum fun a (_ : a ∈ univ) => hterm a
  rw [sum_sub_distrib, hp_sum, hq_sum, sub_self] at hsum
  exact hsum

/-- **KL identity.** For any spanning tree distribution `q` on `G = (V, E)` with marginals `θ`,
and any dual vector `y : Sym2 V → ℝ`,
`klDiv q (expTreeDist E y) = dualObj E θ y - entropy q`. -/
theorem kl_eq_h_sub_entropy {V : Type*} [Fintype V] [DecidableEq V]
    {E : Finset (Sym2 V)} {q : Finset (Sym2 V) → ℝ} {θ y : Sym2 V → ℝ}
    (hq : IsSpanningTreeDist E q) (hθ : HasMarginals q E θ) :
    klDiv q (expTreeDist E y) = dualObj E θ y - entropy q := by
  classical
  have hΩ : (spanningTrees E).Nonempty := spanningTrees_nonempty_of_dist hq
  have hZ_pos : 0 < dualZ E y := dualZ_pos hΩ y
  have hmem_of_ne : ∀ T, q T ≠ 0 → T ∈ spanningTrees E := fun T hne =>
    let hT := hq.2 T hne
    mem_filter.mpr ⟨mem_powerset.mpr hT.1, hT⟩
  have hq_sum_Ω : ∑ T ∈ spanningTrees E, q T = 1 := by
    rw [← hq.1.2]
    refine sum_subset (subset_univ _) fun T _ hnot => ?_
    by_contra hne
    exact hnot (hmem_of_ne T hne)
  -- Express `∑ e ∈ E, y e * θ e` as `∑ T ∈ spanningTrees E, q T * ∑ e ∈ T, y e`.
  have hinner : ∑ T ∈ spanningTrees E, q T * (∑ e ∈ T, y e) = ∑ e ∈ E, y e * θ e := by
    have h1 : ∑ T ∈ spanningTrees E, q T * (∑ e ∈ T, y e) =
        ∑ T ∈ spanningTrees E, ∑ e ∈ E, if e ∈ T then q T * y e else 0 := by
      refine sum_congr rfl fun T hT => ?_
      have hTE : T ⊆ E := (mem_filter.mp hT).2.1
      rw [mul_sum, ← sum_filter]
      have hfilt : E.filter (fun e => e ∈ T) = T := by
        ext e
        simp only [mem_filter, and_iff_right_iff_imp]
        exact fun he => hTE he
      rw [hfilt]
    rw [h1, sum_comm]
    refine sum_congr rfl fun e he => ?_
    rw [← hθ e he]
    have hmarg : marginal q e = ∑ T ∈ spanningTrees E, if e ∈ T then q T else 0 := by
      unfold marginal prob
      symm
      refine (sum_subset (subset_univ _) fun T _ hnot => ?_).trans
        (sum_congr rfl fun T _ => by by_cases h : e ∈ T <;> simp [h])
      by_cases heT : e ∈ T
      · simp only [heT, ↓reduceIte]
        by_contra hne
        exact hnot (hmem_of_ne T hne)
      · simp [heT]
    rw [hmarg, mul_sum]
    refine sum_congr rfl fun T _ => ?_
    by_cases heT : e ∈ T
    · simp only [heT, ↓reduceIte]; ring
    · simp [heT]
  -- Expand `klDiv q (expTreeDist E y)` over `spanningTrees E`.
  have hkl_Ω : klDiv q (expTreeDist E y) =
      ∑ T ∈ spanningTrees E, q T * Real.log (q T / expTreeDist E y T) := by
    unfold klDiv
    symm
    refine sum_subset (subset_univ _) fun T _ hnot => ?_
    have h0 : q T = 0 := by
      by_contra hne
      exact hnot (hmem_of_ne T hne)
    simp [h0]
  have hent_Ω : entropy q = -∑ T ∈ spanningTrees E, q T * Real.log (q T) := by
    unfold entropy
    congr 1
    symm
    refine sum_subset (subset_univ _) fun T _ hnot => ?_
    have h0 : q T = 0 := by
      by_contra hne
      exact hnot (hmem_of_ne T hne)
    simp [h0]
  have hterm : ∀ T ∈ spanningTrees E,
      q T * Real.log (q T / expTreeDist E y T) =
        q T * Real.log (q T) - q T * (∑ e ∈ T, y e) + q T * Real.log (dualZ E y) := by
    intro T hT
    by_cases h0 : q T = 0
    · simp [h0]
    · have hq_pos : 0 < q T := lt_of_le_of_ne (hq.1.1 T) (Ne.symm h0)
      have hqy_pos : 0 < expTreeDist E y T := expTreeDist_pos_of_mem hΩ y hT
      rw [Real.log_div hq_pos.ne' hqy_pos.ne', expTreeDist_apply_of_mem y hT,
        Real.log_div (Real.exp_pos _).ne' hZ_pos.ne', Real.log_exp]
      ring
  rw [hkl_Ω, sum_congr rfl hterm, sum_add_distrib, sum_sub_distrib, ← sum_mul, hq_sum_Ω, one_mul,
    hinner, hent_Ω]
  unfold dualObj
  ring

/-- Weak duality: for any spanning tree distribution `q` with marginals `θ` on `E` and any dual
vector `y`, `entropy q ≤ dualObj E θ y`. -/
theorem entropy_le_dualObj {V : Type*} [Fintype V] [DecidableEq V]
    {E : Finset (Sym2 V)} {q : Finset (Sym2 V) → ℝ} {θ y : Sym2 V → ℝ}
    (hq : IsSpanningTreeDist E q) (hθ : HasMarginals q E θ) :
    entropy q ≤ dualObj E θ y := by
  classical
  have hΩ : (spanningTrees E).Nonempty := spanningTrees_nonempty_of_dist hq
  have hqy := expTreeDist_isSpanningTreeDist hΩ y
  have hkl : 0 ≤ klDiv q (expTreeDist E y) :=
    klDiv_nonneg hq.1.1 hq.1.2 hqy.1.1 hqy.1.2 fun T hne => by
      have hT := hq.2 T hne
      exact expTreeDist_pos_of_mem hΩ y (mem_filter.mpr ⟨mem_powerset.mpr hT.1, hT⟩)
  rw [kl_eq_h_sub_entropy hq hθ] at hkl
  linarith

/-- For `q^y = expTreeDist E y` with its own marginals `θ`, the dual objective equals its entropy:
`dualObj E θ y = entropy (expTreeDist E y)`. -/
theorem dualObj_expTreeDist_eq_entropy {V : Type*} [Fintype V] [DecidableEq V]
    {E : Finset (Sym2 V)} (hΩ : (spanningTrees E).Nonempty) (y : Sym2 V → ℝ) :
    dualObj E (fun e => marginal (expTreeDist E y) e) y = entropy (expTreeDist E y) := by
  have hq := expTreeDist_isSpanningTreeDist hΩ y
  have hkl := kl_eq_h_sub_entropy (y := y) hq (fun _ _ => rfl)
  have hzero : klDiv (expTreeDist E y) (expTreeDist E y) = 0 := by
    unfold klDiv
    refine sum_eq_zero fun T _ => ?_
    by_cases h0 : expTreeDist E y T = 0
    · simp [h0]
    · rw [div_self h0, Real.log_one, mul_zero]
  linarith

/-! ### Finite Pinsker's inequality -/

private theorem log_sum_ineq {α : Type*} (s : Finset α) {p q : α → ℝ}
    (hp : ∀ a ∈ s, 0 ≤ p a) (hq : ∀ a ∈ s, 0 ≤ q a)
    (habs : ∀ a ∈ s, p a ≠ 0 → 0 < q a) :
    (∑ a ∈ s, p a) * Real.log ((∑ a ∈ s, p a) / (∑ a ∈ s, q a)) ≤
      ∑ a ∈ s, p a * Real.log (p a / q a) := by
  set P := ∑ a ∈ s, p a
  set Q := ∑ a ∈ s, q a
  have hP_nn : 0 ≤ P := sum_nonneg hp
  by_cases hP0 : P = 0
  · have hall : ∀ a ∈ s, p a = 0 := (sum_eq_zero_iff_of_nonneg hp).mp hP0
    rw [hP0, zero_mul]
    have hrhs : ∑ a ∈ s, p a * Real.log (p a / q a) = 0 :=
      sum_eq_zero fun a ha => by rw [hall a ha, zero_mul]
    rw [hrhs]
  · have hP_pos : 0 < P := lt_of_le_of_ne hP_nn (Ne.symm hP0)
    have hex : ∃ a ∈ s, p a ≠ 0 := by
      by_contra h
      push Not at h
      exact hP0 (sum_eq_zero h)
    obtain ⟨a₀, ha₀, hp₀⟩ := hex
    have hq₀ : 0 < q a₀ := habs a₀ ha₀ hp₀
    have hQ_pos : 0 < Q := lt_of_lt_of_le hq₀ (single_le_sum hq ha₀)
    have hterm : ∀ a ∈ s,
        p a * Real.log (P / Q) + (p a - (P / Q) * q a) ≤ p a * Real.log (p a / q a) := by
      intro a ha
      by_cases hpa : p a = 0
      · simp only [hpa, zero_mul, zero_sub, zero_add]
        have hnn : 0 ≤ (P / Q) * q a := mul_nonneg (div_nonneg hP_nn hQ_pos.le) (hq a ha)
        linarith
      · have hpa_pos : 0 < p a := lt_of_le_of_ne (hp a ha) (Ne.symm hpa)
        have hqa_pos : 0 < q a := habs a ha hpa
        have hlog := Real.log_le_sub_one_of_pos
          (div_pos (mul_pos hqa_pos hP_pos) (mul_pos hpa_pos hQ_pos))
        have hlog_eq : Real.log (q a * P / (p a * Q)) =
            Real.log (P / Q) - Real.log (p a / q a) := by
          have hrat : q a * P / (p a * Q) = (P / Q) / (p a / q a) := by
            field_simp [hpa_pos.ne', hqa_pos.ne', hQ_pos.ne']
          rw [hrat, Real.log_div (div_pos hP_pos hQ_pos).ne' (div_pos hpa_pos hqa_pos).ne']
        rw [hlog_eq] at hlog
        have hmul := mul_le_mul_of_nonneg_left hlog hpa_pos.le
        have hrhs : p a * (q a * P / (p a * Q) - 1) = (P / Q) * q a - p a := by
          field_simp [hpa_pos.ne', hQ_pos.ne']
        linarith
    have hsum := sum_le_sum hterm
    rw [sum_add_distrib, ← sum_mul, sum_sub_distrib, ← mul_sum] at hsum
    have hcancel : P - P / Q * Q = 0 := by field_simp [hQ_pos.ne']; ring
    linarith

private theorem binary_pinsker_one {Q : ℝ} (hQ0 : 0 < Q) (hQ1 : Q ≤ 1) :
    2 * (1 - Q) ^ 2 ≤ -Real.log Q := by
  let f : ℝ → ℝ := fun t => -Real.log t - 2 * (1 - t) ^ 2
  have hcont : ContinuousOn f (Set.Icc Q 1) := by
    refine ContinuousOn.sub ?_ ?_
    · refine ContinuousOn.neg ?_
      exact Real.continuousOn_log.mono fun t ht => ne_of_gt (lt_of_lt_of_le hQ0 ht.1)
    · exact ((continuous_const.sub continuous_id).pow 2).continuousOn.const_mul 2
  have hderiv_at : ∀ t ∈ Set.Ioo Q 1,
      HasDerivAt f (-(1 - 2 * t) ^ 2 / t) t := by
    intro t ht
    have ht0 : 0 < t := lt_trans hQ0 ht.1
    have h1 : HasDerivAt (fun x => -Real.log x) (-t⁻¹) t := (Real.hasDerivAt_log ht0.ne').neg
    have h2 : HasDerivAt (fun x => 2 * (1 - x) ^ 2) (2 * (2 * (1 - t) ^ 1 * (-1))) t := by
      have hsub : HasDerivAt (fun x : ℝ => 1 - x) (-1) t := by
        simpa using (hasDerivAt_id t).const_sub (1 : ℝ)
      exact (hsub.pow 2).const_mul 2
    have h3 := h1.sub h2
    have heq : -t⁻¹ - 2 * (2 * (1 - t) ^ 1 * (-1)) = -(1 - 2 * t) ^ 2 / t := by
      field_simp [ht0.ne']
      ring
    rwa [heq] at h3
  have hanti : AntitoneOn f (Set.Icc Q 1) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc Q 1) hcont ?_ ?_
    · rw [interior_Icc]
      exact fun t ht => (hderiv_at t ht).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro t ht
      rw [(hderiv_at t ht).deriv]
      have ht0 : 0 < t := lt_trans hQ0 ht.1
      have hnum : 0 ≤ (1 - 2 * t) ^ 2 := sq_nonneg _
      have hdiv : 0 ≤ (1 - 2 * t) ^ 2 / t := div_nonneg hnum ht0.le
      linarith [neg_div t ((1 - 2 * t) ^ 2)]
  have hle : f 1 ≤ f Q := hanti ⟨le_rfl, hQ1⟩ ⟨hQ1, le_rfl⟩ hQ1
  have hf1 : f 1 = 0 := by simp [f]
  dsimp only [f] at hle
  linarith

private theorem binary_pinsker_interior {P Q : ℝ} (hQ0 : 0 < Q) (hQP : Q ≤ P) (hP1 : P < 1) :
    2 * (P - Q) ^ 2 ≤
      P * Real.log (P / Q) + (1 - P) * Real.log ((1 - P) / (1 - Q)) := by
  let f : ℝ → ℝ := fun t =>
    P * Real.log P - P * Real.log t +
      ((1 - P) * Real.log (1 - P) - (1 - P) * Real.log (1 - t)) - 2 * (P - t) ^ 2
  have hcont : ContinuousOn f (Set.Icc Q P) := by
    have h1 : ContinuousOn (fun t => P * Real.log P - P * Real.log t) (Set.Icc Q P) :=
      continuousOn_const.sub (continuousOn_const.mul
        (Real.continuousOn_log.mono fun t ht => ne_of_gt (lt_of_lt_of_le hQ0 ht.1)))
    have h2 : ContinuousOn (fun t => (1 - P) * Real.log (1 - P) - (1 - P) * Real.log (1 - t))
        (Set.Icc Q P) := by
      refine continuousOn_const.sub (continuousOn_const.mul ?_)
      exact Real.continuousOn_log.comp (continuous_const.sub continuous_id).continuousOn
        fun t ht => ne_of_gt (by linarith [ht.2])
    have h3 : ContinuousOn (fun t => 2 * (P - t) ^ 2) (Set.Icc Q P) :=
      ((continuous_const.sub continuous_id).pow 2).continuousOn.const_mul 2
    exact (h1.add h2).sub h3
  have hderiv_at : ∀ t ∈ Set.Ioo Q P,
      HasDerivAt f (-((P - t) * (2 * t - 1) ^ 2) / (t * (1 - t))) t := by
    intro t ht
    have ht0 : 0 < t := lt_trans hQ0 ht.1
    have ht1 : 0 < 1 - t := by linarith [ht.2]
    have hd1 : HasDerivAt (fun x => P * Real.log P - P * Real.log x) (-(P * t⁻¹)) t := by
      simpa using ((Real.hasDerivAt_log ht0.ne').const_mul P).const_sub (P * Real.log P)
    have hd2 : HasDerivAt (fun x => (1 - P) * Real.log (1 - P) - (1 - P) * Real.log (1 - x))
        (-((1 - P) * (-1 / (1 - t)))) t := by
      have hsub : HasDerivAt (fun x : ℝ => 1 - x) (-1) t := by
        simpa using (hasDerivAt_id t).const_sub (1 : ℝ)
      have hlog : HasDerivAt (fun x : ℝ => Real.log (1 - x)) (-1 / (1 - t)) t :=
        hsub.log ht1.ne'
      simpa using (hlog.const_mul (1 - P)).const_sub ((1 - P) * Real.log (1 - P))
    have hd3 : HasDerivAt (fun x => 2 * (P - x) ^ 2) (2 * (2 * (P - t) ^ 1 * (-1))) t := by
      have hsub : HasDerivAt (fun x : ℝ => P - x) (-1) t := by
        simpa using (hasDerivAt_id t).const_sub P
      exact (hsub.pow 2).const_mul 2
    have hd := (hd1.add hd2).sub hd3
    have heq : -(P * t⁻¹) + -((1 - P) * (-1 / (1 - t))) - 2 * (2 * (P - t) ^ 1 * (-1)) =
        -((P - t) * (2 * t - 1) ^ 2) / (t * (1 - t)) := by
      field_simp [ht0.ne', ht1.ne']
      ring
    rwa [heq] at hd
  have hanti : AntitoneOn f (Set.Icc Q P) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc Q P) hcont ?_ ?_
    · rw [interior_Icc]
      exact fun t ht => (hderiv_at t ht).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro t ht
      rw [(hderiv_at t ht).deriv]
      have ht0 : 0 < t := lt_trans hQ0 ht.1
      have ht1 : 0 < 1 - t := by linarith [ht.2]
      have hnum : 0 ≤ (P - t) * (2 * t - 1) ^ 2 := mul_nonneg (by linarith [ht.2]) (sq_nonneg _)
      have hden : 0 < t * (1 - t) := mul_pos ht0 ht1
      have hdiv : 0 ≤ (P - t) * (2 * t - 1) ^ 2 / (t * (1 - t)) := div_nonneg hnum hden.le
      linarith [neg_div (t * (1 - t)) ((P - t) * (2 * t - 1) ^ 2)]
  have hle : f P ≤ f Q := hanti ⟨le_rfl, hQP⟩ ⟨hQP, le_rfl⟩ hQP
  have hfP : f P = 0 := by simp [f]
  have hfQ : f Q =
      P * Real.log (P / Q) + (1 - P) * Real.log ((1 - P) / (1 - Q)) - 2 * (P - Q) ^ 2 := by
    have hP0 : 0 < P := lt_of_lt_of_le hQ0 hQP
    have h1P : 0 < 1 - P := by linarith
    have h1Q : 0 < 1 - Q := by linarith
    dsimp only [f]
    rw [Real.log_div hP0.ne' hQ0.ne', Real.log_div h1P.ne' h1Q.ne']
    ring
  linarith

private theorem binary_pinsker {P Q : ℝ} (hQ0 : 0 ≤ Q) (hQP : Q ≤ P) (hP1 : P ≤ 1)
    (hQ_pos : P ≠ 0 → 0 < Q) :
    2 * (P - Q) ^ 2 ≤
      P * Real.log (P / Q) + (1 - P) * Real.log ((1 - P) / (1 - Q)) := by
  by_cases hP0 : P = 0
  · have hQ_eq : Q = 0 := le_antisymm (hP0 ▸ hQP) hQ0
    subst hP0; subst hQ_eq
    simp
  · have hQ_gt : 0 < Q := hQ_pos hP0
    by_cases hP_one : P = 1
    · subst hP_one
      simp only [sub_self, zero_mul, add_zero, one_mul, one_div, Real.log_inv]
      exact binary_pinsker_one hQ_gt hQP
    · exact binary_pinsker_interior hQ_gt hQP (lt_of_le_of_ne hP1 hP_one)

/-- **Finite Pinsker's inequality.** For any two probability distributions `p, q` on a finite type `α`
with `supp(p) ⊆ supp(q)`, `∑ a, |p a - q a| ≤ √(2 * klDiv p q)`. -/
theorem pinsker_finite {α : Type*} [Fintype α] {p q : α → ℝ}
    (hp_nn : ∀ a, 0 ≤ p a) (hp_sum : ∑ a, p a = 1)
    (hq_nn : ∀ a, 0 ≤ q a) (hq_sum : ∑ a, q a = 1)
    (habs : ∀ a, p a ≠ 0 → 0 < q a) :
    ∑ a, |p a - q a| ≤ Real.sqrt (2 * klDiv p q) := by
  classical
  let A : Finset α := univ.filter fun a => q a ≤ p a
  let B : Finset α := univ.filter fun a => ¬ q a ≤ p a
  set P := ∑ a ∈ A, p a with hP_def
  set Q := ∑ a ∈ A, q a with hQ_def
  have hP_comp : ∑ a ∈ B, p a = 1 - P := by
    have h := sum_filter_add_sum_filter_not (s := (univ : Finset α)) (p := fun a => q a ≤ p a) p
    linarith [hp_sum]
  have hQ_comp : ∑ a ∈ B, q a = 1 - Q := by
    have h := sum_filter_add_sum_filter_not (s := (univ : Finset α)) (p := fun a => q a ≤ p a) q
    linarith [hq_sum]
  have hQ_nn : 0 ≤ Q := sum_nonneg fun a _ => hq_nn a
  have hQP : Q ≤ P := sum_le_sum fun a ha => (mem_filter.mp ha).2
  have hP_le1 : P ≤ 1 := by
    have hB_nn : 0 ≤ ∑ a ∈ B, p a := sum_nonneg fun a _ => hp_nn a
    linarith [hP_comp]
  have hQ_pos : P ≠ 0 → 0 < Q := by
    intro hP0
    have hex : ∃ a ∈ A, p a ≠ 0 := by
      by_contra h
      push Not at h
      exact hP0 (sum_eq_zero h)
    obtain ⟨a₀, ha₀, hp₀⟩ := hex
    exact lt_of_lt_of_le (habs a₀ hp₀) (single_le_sum (fun a _ => hq_nn a) ha₀)
  have hl1 : ∑ a : α, |p a - q a| = 2 * (P - Q) := by
    rw [← sum_filter_add_sum_filter_not (s := (univ : Finset α)) (p := fun a => q a ≤ p a)
      (fun a => |p a - q a|)]
    have hA : ∑ a ∈ A, |p a - q a| = P - Q := by
      rw [hP_def, hQ_def, ← sum_sub_distrib]
      refine sum_congr rfl fun a ha => ?_
      exact abs_of_nonneg (sub_nonneg.mpr (mem_filter.mp ha).2)
    have hB : ∑ a ∈ B, |p a - q a| = (1 - Q) - (1 - P) := by
      rw [← hQ_comp, ← hP_comp, ← sum_sub_distrib]
      refine sum_congr rfl fun a ha => ?_
      have hlt : p a < q a := not_le.mp (mem_filter.mp ha).2
      rw [abs_of_neg (sub_neg.mpr hlt), neg_sub]
    change (∑ a ∈ A, |p a - q a|) + (∑ a ∈ B, |p a - q a|) = 2 * (P - Q)
    rw [hA, hB]
    ring
  have hkl_split : klDiv p q =
      (∑ a ∈ A, p a * Real.log (p a / q a)) + (∑ a ∈ B, p a * Real.log (p a / q a)) := by
    unfold klDiv
    exact (sum_filter_add_sum_filter_not (s := (univ : Finset α)) (p := fun a => q a ≤ p a) _).symm
  have hlsA := log_sum_ineq A (fun a _ => hp_nn a) (fun a _ => hq_nn a) (fun a _ h => habs a h)
  have hlsB := log_sum_ineq B (fun a _ => hp_nn a) (fun a _ => hq_nn a) (fun a _ h => habs a h)
  rw [hP_comp, hQ_comp] at hlsB
  have hbin := binary_pinsker hQ_nn hQP hP_le1 hQ_pos
  have hsq : (∑ a : α, |p a - q a|) ^ 2 ≤ 2 * klDiv p q := by
    rw [hl1]
    nlinarith [hkl_split, hlsA, hlsB, hbin]
  have hl1_nn : 0 ≤ ∑ a : α, |p a - q a| := sum_nonneg fun a _ => abs_nonneg _
  calc ∑ a : α, |p a - q a|
      = Real.sqrt ((∑ a : α, |p a - q a|) ^ 2) := (Real.sqrt_sq hl1_nn).symm
    _ ≤ Real.sqrt (2 * klDiv p q) := Real.sqrt_le_sqrt hsq

end MetricTSP
