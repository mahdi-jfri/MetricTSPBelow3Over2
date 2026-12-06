module

public import MetricTSP.Algorithm.AGMOSForest
public import MetricTSP.Algorithm.LambdaStep
public import MetricTSP.Basic.Polytopes
public import MetricTSP.Basic.SpanningTrees

import MetricTSP.Cited.StronglyRayleigh
import MetricTSP.Cited.Proofs.LambdaUniform
import MetricTSP.Cited.Proofs.StronglyRayleigh
import MetricTSP.Prelim.Polyhedral
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Analysis of the combinatorial algorithm (`[AGMOS10, Lemmas 7.1 and 7.3]`)

This file formalizes Lemmas 7.1 and 7.3 of `[AGMOS10, Section 7]` (`agmos_shayan.pdf`, pp. 16–19)
in multiplicative weight form `w : Sym2 V → ℝ` (positive on `E`), avoiding `Real.exp` and `Real.log`:

* `lambdaUniform_pairwise_negCorr`: pairwise negative correlation of `λ`-uniform spanning tree
  distributions, derived unconditionally from `lambdaUniformIsSR` and `srNegativelyAssociated`.
* `agmos_lemma_7_1_other` and `agmos_lemma_7_1_self` (**Lemma 7.1**): multiplying `w_e` by
  `α ∈ (0, 1]` never decreases `q_f` for `f ≠ e`, and transforms `q_e` to
  `(α Z_in) / (α Z_in + Z_out)`.
* `agmos_lemma_7_1_target`, `agmos_lemma_7_1_shrink`, and `agmos_not_bridge`: when
  `q_e > (1 + ε) z_e` (`0 < ε ≤ 1`), `e` is not a bridge (`Z_out > 0`), `t = (1 + ε/2) z_e < 1`,
  the exact ratio `α_exact = t Z_out / ((1 - t) Z_in)` satisfies `α_exact ≤ 1 - ε/4`, and any
  `α ≥ α_exact` achieves `q_e(w') ≥ t`.
* `agmos_lemma_7_3_gap_contradiction` (**Lemma 7.3** core): if every edge with `w_e < W₀` has
  `q_e ≥ (1 + ε/2) z_e`, then no edge can satisfy `w_e < W₀ / R^{|E|}` when `2^{|E|} / R < (ε/2) z_min`.
* `bernoulli_shrink`: `(1 - 1 / (8 k)) ^ (8 k) ≤ 1 / 2` via Bernoulli's inequality.
-/

@[expose] public section

namespace MetricTSP

open Finset

/-! ### Pairwise negative correlation and Lemma 7.1 -/

private lemma spanningTrees_sum_pos {V : Type*} [Fintype V] [DecidableEq V]
    {E : Finset (Sym2 V)} {w : Sym2 V → ℝ}
    (hne : (spanningTrees E).Nonempty) (hw : ∀ e ∈ E, 0 < w e) :
    0 < ∑ T ∈ spanningTrees E, treeWeight w T := by
  obtain ⟨T₀, hT₀⟩ := hne
  have hT₀sub : T₀ ⊆ E := (by simpa [spanningTrees] using hT₀ : T₀ ⊆ E ∧ IsSpanningTree E T₀).1
  have hpos : 0 < treeWeight w T₀ := prod_pos fun e he => hw e (hT₀sub he)
  have hnn : ∀ T ∈ spanningTrees E, 0 ≤ treeWeight w T := fun T hT => by
    have hsub : T ⊆ E := (by simpa [spanningTrees] using hT : T ⊆ E ∧ IsSpanningTree E T).1
    exact prod_nonneg fun e he => (hw e (hsub he)).le
  exact lt_of_lt_of_le hpos (single_le_sum hnn hT₀)

/-- Pairwise negative correlation for any `λ`-uniform spanning tree distribution on a loopless
graph `(V, E)`: for `e ≠ f`, `P[e, f ∈ T] ≤ P[e ∈ T] · P[f ∈ T]`. -/
theorem lambdaUniform_pairwise_negCorr {V : Type} [Fintype V] [DecidableEq V]
    {E : Finset (Sym2 V)} {w : Sym2 V → ℝ}
    (hE : ∀ e ∈ E, ¬ e.IsDiag) (hne : (spanningTrees E).Nonempty)
    (hw : ∀ e ∈ E, 0 < w e) {e f : Sym2 V} (hef : e ≠ f) :
    prob (lambdaUniform E w) (fun T => e ∈ T ∧ f ∈ T) ≤
      marginal (lambdaUniform E w) e * marginal (lambdaUniform E w) f := by
  classical
  have hZ : 0 < ∑ T ∈ spanningTrees E, treeWeight w T := spanningTrees_sum_pos hne hw
  have hlu : IsLambdaUniform E (lambdaUniform E w) :=
    ⟨w, fun a ha => (hw a ha).le, hZ, rfl⟩
  have hprob : IsProbMeasure (lambdaUniform E w) :=
    (isLambdaUniform_isSpanningTreeDist hlu).1
  have hSR : IsStronglyRayleigh (lambdaUniform E w) :=
    lambdaUniformIsSR V E (lambdaUniform E w) hE hlu
  have hNA : IsNegativelyAssociated (lambdaUniform E w) :=
    srNegativelyAssociated (Sym2 V) (lambdaUniform E w) hprob hSR
  let g₁ : Finset (Sym2 V) → ℝ := fun T => if e ∈ T then 1 else 0
  let g₂ : Finset (Sym2 V) → ℝ := fun T => if f ∈ T then 1 else 0
  have hdisj : Disjoint ({e} : Finset (Sym2 V)) {f} := disjoint_singleton.mpr hef
  have hdep1 : DependsOn g₁ {e} := fun A B hAB => by
    have hiff : e ∈ A ↔ e ∈ B := by
      have h1 := Finset.ext_iff.mp hAB e
      simpa using h1
    simp [g₁, hiff]
  have hdep2 : DependsOn g₂ {f} := fun A B hAB => by
    have hiff : f ∈ A ↔ f ∈ B := by
      have h1 := Finset.ext_iff.mp hAB f
      simpa using h1
    simp [g₂, hiff]
  have hinc1 : IsIncreasing g₁ := fun A B hAB => by
    dsimp only [g₁]
    by_cases he : e ∈ A
    · simp [he, hAB he]
    · simp only [he, ↓reduceIte]; split_ifs <;> norm_num
  have hinc2 : IsIncreasing g₂ := fun A B hAB => by
    dsimp only [g₂]
    by_cases hf : f ∈ A
    · simp [hf, hAB hf]
    · simp only [hf, ↓reduceIte]; split_ifs <;> norm_num
  have hna := hNA g₁ g₂ {e} {f} hdisj hdep1 hdep2 hinc1 hinc2
  have hL : expect (lambdaUniform E w) (fun T => g₁ T * g₂ T) =
      prob (lambdaUniform E w) (fun T => e ∈ T ∧ f ∈ T) := by
    unfold expect prob
    refine sum_congr rfl fun T _ => ?_
    dsimp only [g₁, g₂]
    by_cases he : e ∈ T <;> by_cases hf : f ∈ T <;> simp [he, hf]
  have hR1 : expect (lambdaUniform E w) g₁ = marginal (lambdaUniform E w) e := by
    unfold expect marginal prob
    refine sum_congr rfl fun T _ => ?_
    dsimp only [g₁]
    by_cases he : e ∈ T <;> simp [he]
  have hR2 : expect (lambdaUniform E w) g₂ = marginal (lambdaUniform E w) f := by
    unfold expect marginal prob
    refine sum_congr rfl fun T _ => ?_
    dsimp only [g₂]
    by_cases hf : f ∈ T <;> simp [hf]
  rwa [hL, hR1, hR2] at hna

/-- Weight of a tree after scaling edge `e` by `α`. -/
lemma treeWeight_update {V : Type*} [DecidableEq V] (w : Sym2 V → ℝ) (e : Sym2 V) (α : ℝ)
    (T : Finset (Sym2 V)) :
    treeWeight (Function.update w e (α * w e)) T =
      if e ∈ T then α * treeWeight w T else treeWeight w T := by
  unfold treeWeight
  by_cases he : e ∈ T
  · simp only [he, ↓reduceIte]
    rw [← prod_erase_mul _ _ he, ← prod_erase_mul _ _ he, Function.update_self]
    have hrest : ∏ a ∈ T.erase e, Function.update w e (α * w e) a = ∏ a ∈ T.erase e, w a :=
      prod_congr rfl fun a ha => Function.update_of_ne (ne_of_mem_erase ha) _ _
    rw [hrest]; ring
  · simp only [he, ↓reduceIte]
    exact prod_congr rfl fun a ha => Function.update_of_ne (fun h : a = e => he (h ▸ ha)) _ _

/-- Express `prob (lambdaUniform E w) P` as a sum over `spanningTrees E` divided by `Z`. -/
lemma prob_lambdaUniform_eq {V : Type*} [Fintype V] [DecidableEq V]
    (E : Finset (Sym2 V)) (w : Sym2 V → ℝ) (P : Finset (Sym2 V) → Prop) [DecidablePred P] :
    prob (lambdaUniform E w) P =
      (∑ T ∈ spanningTrees E, if P T then treeWeight w T else 0) /
        (∑ T ∈ spanningTrees E, treeWeight w T) := by
  classical
  unfold prob lambdaUniform
  rw [sum_div, ← sum_subset (subset_univ (spanningTrees E))]
  · refine sum_congr rfl fun T hT => ?_
    have hTree : IsSpanningTree E T :=
      (by simpa [spanningTrees] using hT : T ⊆ E ∧ IsSpanningTree E T).2
    by_cases hP : P T
    · simp only [hP, hTree, ↓reduceIte]
    · simp only [hP, ↓reduceIte, zero_div]
  · intro T _ hnot
    have hnotTree : ¬ IsSpanningTree E T := fun hT =>
      hnot (mem_filter.mpr ⟨mem_powerset.mpr hT.1, hT⟩)
    by_cases hP : P T <;> simp only [hP, hnotTree, ↓reduceIte]

/-- **Lemma 7.1(1)** (`[AGMOS10, Section 7]`, p. 16): scaling the weight of edge `e` by `α ∈ (0, 1]`
never decreases the marginal probability of any other edge `f ≠ e`. -/
theorem agmos_lemma_7_1_other {V : Type} [Fintype V] [DecidableEq V]
    {E : Finset (Sym2 V)} {w : Sym2 V → ℝ}
    (hE : ∀ e ∈ E, ¬ e.IsDiag) (hne : (spanningTrees E).Nonempty)
    (hw : ∀ a ∈ E, 0 < w a) {e f : Sym2 V} (hef : f ≠ e) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) :
    marginal (lambdaUniform E w) f ≤
      marginal (lambdaUniform E (Function.update w e (α * w e))) f := by
  classical
  let w' := Function.update w e (α * w e)
  have hw' : ∀ a ∈ E, 0 < w' a := fun a ha => by
    dsimp only [w']
    by_cases h : a = e
    · subst h; rw [Function.update_self]; exact mul_pos hα0 (hw a ha)
    · rw [Function.update_of_ne h]; exact hw a ha
  set a := ∑ T ∈ spanningTrees E, if e ∈ T ∧ f ∈ T then treeWeight w T else 0
  set b := ∑ T ∈ spanningTrees E, if e ∉ T ∧ f ∈ T then treeWeight w T else 0
  set c := ∑ T ∈ spanningTrees E, if e ∈ T then treeWeight w T else 0
  set d := ∑ T ∈ spanningTrees E, if e ∉ T then treeWeight w T else 0
  have hwt_nn : ∀ T ∈ spanningTrees E, 0 ≤ treeWeight w T := fun T hT => by
    have hsub : T ⊆ E := (by simpa [spanningTrees] using hT : T ⊆ E ∧ IsSpanningTree E T).1
    exact prod_nonneg fun x hx => (hw x (hsub hx)).le
  have ha_nn : 0 ≤ a := sum_nonneg fun T hT => by by_cases h : e ∈ T ∧ f ∈ T <;> simp [h, hwt_nn T hT]
  have hb_nn : 0 ≤ b := sum_nonneg fun T hT => by by_cases h : e ∉ T ∧ f ∈ T <;> simp [h, hwt_nn T hT]
  have hc_nn : 0 ≤ c := sum_nonneg fun T hT => by by_cases h : e ∈ T <;> simp [h, hwt_nn T hT]
  have hd_nn : 0 ≤ d := sum_nonneg fun T hT => by by_cases h : e ∉ T <;> simp [h, hwt_nn T hT]
  have hZ_eq : ∑ T ∈ spanningTrees E, treeWeight w T = c + d := by
    dsimp only [c, d]
    rw [← sum_add_distrib]
    exact sum_congr rfl fun T _ => by by_cases he : e ∈ T <;> simp [he]
  have hZ_pos : 0 < c + d := hZ_eq ▸ spanningTrees_sum_pos hne hw
  have hZ'_eq : ∑ T ∈ spanningTrees E, treeWeight w' T = α * c + d := by
    dsimp only [w', c, d]
    simp_rw [treeWeight_update, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun T _ => ?_
    by_cases he : e ∈ T <;> simp [he]
  have hZ'_pos : 0 < α * c + d := hZ'_eq ▸ spanningTrees_sum_pos hne hw'
  have hnum_eq : (∑ T ∈ spanningTrees E, if f ∈ T then treeWeight w T else 0) = a + b := by
    dsimp only [a, b]
    rw [← sum_add_distrib]
    exact sum_congr rfl fun T _ => by by_cases he : e ∈ T <;> by_cases hf : f ∈ T <;> simp [he, hf]
  have hnum'_eq : (∑ T ∈ spanningTrees E, if f ∈ T then treeWeight w' T else 0) = α * a + b := by
    dsimp only [w', a, b]
    simp_rw [treeWeight_update, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun T _ => ?_
    by_cases he : e ∈ T <;> by_cases hf : f ∈ T <;> simp [he, hf]
  -- Pairwise negative correlation gives `a * d ≤ b * c`.
  have hnc := lambdaUniform_pairwise_negCorr hE hne hw hef.symm
  rw [prob_lambdaUniform_eq, marginal, marginal, prob_lambdaUniform_eq, prob_lambdaUniform_eq,
    hZ_eq, hnum_eq] at hnc
  have had_le_bc : a * d ≤ b * c := by
    have hmul : a / (c + d) ≤ c / (c + d) * ((a + b) / (c + d)) := hnc
    rw [div_mul_div_comm, div_le_div_iff₀ hZ_pos (mul_pos hZ_pos hZ_pos)] at hmul
    nlinarith
  -- Compute `marginal w f ≤ marginal w' f`.
  change marginal (lambdaUniform E w) f ≤ marginal (lambdaUniform E w') f
  rw [marginal, marginal, prob_lambdaUniform_eq, prob_lambdaUniform_eq, hZ_eq, hZ'_eq,
    hnum_eq, hnum'_eq, div_le_div_iff₀ hZ_pos hZ'_pos]
  nlinarith

/-- **Lemma 7.1(2)** (`[AGMOS10, Section 7]`, p. 16): scaling edge `e` by `α > 0` transforms
`Z_tot` to `α * Z_in + Z_out` and `q_e` to `(α * Z_in) / (α * Z_in + Z_out)`. -/
theorem agmos_lemma_7_1_self {V : Type*} [Fintype V] [DecidableEq V]
    (E : Finset (Sym2 V)) (w : Sym2 V → ℝ) (e : Sym2 V) (α : ℝ) :
    let Z_in := ∑ T ∈ spanningTrees E, if e ∈ T then treeWeight w T else 0
    let Z_out := ∑ T ∈ spanningTrees E, if e ∉ T then treeWeight w T else 0
    (∑ T ∈ spanningTrees E, treeWeight (Function.update w e (α * w e)) T = α * Z_in + Z_out) ∧
    marginal (lambdaUniform E (Function.update w e (α * w e))) e =
      (α * Z_in) / (α * Z_in + Z_out) := by
  classical
  intro Z_in Z_out
  have hZ' : ∑ T ∈ spanningTrees E, treeWeight (Function.update w e (α * w e)) T =
      α * Z_in + Z_out := by
    dsimp only [Z_in, Z_out]
    simp_rw [treeWeight_update, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun T _ => by by_cases he : e ∈ T <;> simp [he]
  have hnum' : (∑ T ∈ spanningTrees E,
      if e ∈ T then treeWeight (Function.update w e (α * w e)) T else 0) = α * Z_in := by
    dsimp only [Z_in]
    simp_rw [treeWeight_update, mul_sum]
    exact sum_congr rfl fun T _ => by by_cases he : e ∈ T <;> simp [he]
  refine ⟨hZ', ?_⟩
  rw [marginal, prob_lambdaUniform_eq, hZ', hnum']

/-- Any scaling `α ≥ t * Z_out / ((1 - t) * Z_in)` keeps the updated marginal at least `t`. -/
theorem agmos_lemma_7_1_target {Z_in Z_out t α : ℝ}
    (hZin : 0 < Z_in) (hZout : 0 < Z_out) (ht0 : 0 < t) (ht1 : t < 1)
    (hα : t * Z_out / ((1 - t) * Z_in) ≤ α) :
    t ≤ (α * Z_in) / (α * Z_in + Z_out) := by
  have h1t : 0 < 1 - t := by linarith
  have hα_pos : 0 < α := lt_of_lt_of_le (by positivity) hα
  have hdenom : 0 < α * Z_in + Z_out := by positivity
  rw [le_div_iff₀ hdenom]
  rw [div_le_iff₀ (mul_pos h1t hZin)] at hα
  nlinarith

/-- Exact multiplicative shrink bound (`[AGMOS10, Section 7]`, after Lemma 7.1):
if `Z_in / (Z_in + Z_out) > (1 + ε) z_e` (`0 < ε ≤ 1`, `0 < z_e`), then `t = (1 + ε/2) z_e < 1`
and `t * Z_out / ((1 - t) * Z_in) ≤ 1 - ε / 4`. -/
theorem agmos_lemma_7_1_shrink {Z_in Z_out ε ze : ℝ}
    (hZin : 0 < Z_in) (hZout : 0 < Z_out) (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hz : 0 < ze)
    (hgt : (1 + ε) * ze < Z_in / (Z_in + Z_out)) :
    let t := (1 + ε / 2) * ze
    t < 1 ∧ t * Z_out / ((1 - t) * Z_in) ≤ 1 - ε / 4 := by
  intro t
  have hq_lt_one : Z_in / (Z_in + Z_out) < 1 := by
    rw [div_lt_one (by linarith)]; linarith
  have ht_lt : t < (1 + ε) * ze := by dsimp only [t]; nlinarith
  have ht1 : t < 1 := lt_trans (lt_trans ht_lt hgt) hq_lt_one
  refine ⟨ht1, ?_⟩
  have h1t : 0 < 1 - t := by linarith
  rw [div_le_iff₀ (mul_pos h1t hZin)]
  -- From `q > (1 + ε) ze`, `1 - q < 1 - t`, and `t / q < (1 + ε/2) / (1 + ε) ≤ 1 - ε/4`.
  have hq_pos : 0 < Z_in + Z_out := by linarith
  have hgt' : (1 + ε) * ze * (Z_in + Z_out) < Z_in := (lt_div_iff₀ hq_pos).mp hgt
  have h1q_lt_1t : Z_out < (1 - t) * (Z_in + Z_out) := by
    have : t * (Z_in + Z_out) < Z_in := by nlinarith
    nlinarith
  have hratio : t * (Z_in + Z_out) ≤ (1 - ε / 4) * Z_in := by
    have hfactor : (1 + ε / 2) ≤ (1 - ε / 4) * (1 + ε) := by nlinarith
    have h1 : t * (Z_in + Z_out) = (1 + ε / 2) * (ze * (Z_in + Z_out)) := by dsimp only [t]; ring
    have h2 : (1 + ε / 2) * (ze * (Z_in + Z_out)) ≤ (1 - ε / 4) * ((1 + ε) * ze * (Z_in + Z_out)) := by
      have : 0 ≤ ze * (Z_in + Z_out) := by positivity
      nlinarith
    have h3 : (1 - ε / 4) * ((1 + ε) * ze * (Z_in + Z_out)) ≤ (1 - ε / 4) * Z_in := by
      have : 0 ≤ 1 - ε / 4 := by linarith
      nlinarith
    linarith
  -- Multiply `Z_out < (1 - t)(Z_in + Z_out)` by `t > 0` and substitute `t(Z_in + Z_out) ≤ (1 - ε/4) Z_in`:
  have ht_pos : 0 < t := by dsimp only [t]; positivity
  nlinarith

/-- If `z ∈ InSpanningTreePolytope E z`, `e ∈ E`, `0 < ε`, and `q_e > (1 + ε) z_e`, then
both `Z_in > 0` and `Z_out > 0` (in particular, `e` is not a bridge of `(V, E)`). -/
theorem agmos_not_bridge {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {E : Finset (Sym2 V)} {z w : Sym2 V → ℝ} {e : Sym2 V} {ε : ℝ}
    (hE : ∀ a ∈ E, ¬ a.IsDiag) (hpoly : InSpanningTreePolytope E z)
    (hw : ∀ a ∈ E, 0 < w a) (he : e ∈ E) (hze : 0 < z e) (hε : 0 < ε)
    (hgt : (1 + ε) * z e < marginal (lambdaUniform E w) e) :
    (0 < ∑ T ∈ spanningTrees E, if e ∈ T then treeWeight w T else 0) ∧
    (0 < ∑ T ∈ spanningTrees E, if e ∉ T then treeWeight w T else 0) := by
  classical
  have hne := spanningTrees_nonempty_of_inSpanningTreePolytope hE hpoly
  have hZpos := spanningTrees_sum_pos hne hw
  set Z_in := ∑ T ∈ spanningTrees E, if e ∈ T then treeWeight w T else 0
  set Z_out := ∑ T ∈ spanningTrees E, if e ∉ T then treeWeight w T else 0
  have hmarg_eq : marginal (lambdaUniform E w) e = Z_in / ∑ T ∈ spanningTrees E, treeWeight w T := by
    rw [marginal, prob_lambdaUniform_eq]
  have hZin_pos : 0 < Z_in := by
    have hpos_m : 0 < marginal (lambdaUniform E w) e := lt_trans (by positivity) hgt
    rw [hmarg_eq, div_pos_iff_of_pos_right hZpos] at hpos_m
    exact hpos_m
  refine ⟨hZin_pos, ?_⟩
  -- Show `∃ T ∈ spanningTrees E, e ∉ T` by contradiction (otherwise `e` is a bridge, forcing `z e ≥ 1`).
  by_contra hno
  have hwt_nn : ∀ T ∈ spanningTrees E, 0 ≤ treeWeight w T := fun T hT => by
    have hsub : T ⊆ E := (by simpa [spanningTrees] using hT : T ⊆ E ∧ IsSpanningTree E T).1
    exact prod_nonneg fun a ha => (hw a (hsub ha)).le
  have hZout_nn : 0 ≤ Z_out :=
    sum_nonneg fun T hT => by by_cases h : e ∉ T <;> simp [h, hwt_nn T hT]
  have hZout_zero : Z_out = 0 := le_antisymm (le_of_not_gt hno) hZout_nn
  have hall_in : ∀ T ∈ spanningTrees E, e ∈ T := by
    intro T hT
    by_contra hnot
    have hsub : T ⊆ E := (by simpa [spanningTrees] using hT : T ⊆ E ∧ IsSpanningTree E T).1
    have hposT : 0 < treeWeight w T := prod_pos fun a ha => hw a (hsub ha)
    have hle : (if e ∉ T then treeWeight w T else 0) ≤ Z_out :=
      single_le_sum (f := fun T' => if e ∉ T' then treeWeight w T' else 0)
        (fun T' hT' => by by_cases h : e ∉ T' <;> simp [h, hwt_nn T' hT']) hT
    simp only [hnot, not_false_eq_true, ↓reduceIte] at hle
    linarith
  have hZeq : Z_in = ∑ T ∈ spanningTrees E, treeWeight w T :=
    sum_congr rfl fun T hT => by simp [hall_in T hT]
  have hmarg_one : marginal (lambdaUniform E w) e = 1 := by
    rw [hmarg_eq, hZeq, div_self hZpos.ne']
  -- Show `e` is a bridge of `graphOf E`, so `z e ≥ 1`.
  induction e using Sym2.ind with
  | _ u v =>
    have huv : u ≠ v := Sym2.mk_isDiag_iff.not.mp (hE s(u, v) he)
    let E' := E.erase s(u, v)
    have hnr : ¬ (graphOf E').Reachable u v := by
      intro hruv
      -- If `u, v` are reachable in `graphOf E'`, then `graphOf E'` is connected and has a spanning tree!
      obtain ⟨T₀, hT₀⟩ := hne
      have hT₀tree : IsSpanningTree E T₀ :=
        (by simpa [spanningTrees] using hT₀ : T₀ ⊆ E ∧ IsSpanningTree E T₀).2
      have hconn' : (graphOf E').Connected := by
        refine { preconnected := fun a b => ?_, nonempty := hT₀tree.2.connected.nonempty }
        obtain ⟨q⟩ := hT₀tree.2.connected a b
        induction q with
        | nil => exact SimpleGraph.Reachable.refl _
        | @cons x y z hxy _ ih =>
          rcases graphOf_adj_iff.mp hxy with ⟨hmT, hne_xy⟩
          have hr_xy : (graphOf E').Reachable x y := by
            by_cases hse : s(x, y) = s(u, v)
            · rcases Sym2.eq_iff.mp hse with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact hruv
              · exact hruv.symm
            · exact (graphOf_adj_iff.mpr ⟨mem_erase.mpr ⟨hse, hT₀tree.1 hmT⟩, hne_xy⟩).reachable
          exact hr_xy.trans ih
      obtain ⟨T', hT'le, hT'tree⟩ := hconn'.exists_isTree_le
      have hT'sub : T'.edgeFinset ⊆ E' := fun a ha => by
        have h := SimpleGraph.edgeSet_mono hT'le (SimpleGraph.mem_edgeFinset.mp ha)
        rw [graphOf, SimpleGraph.edgeSet_fromEdgeSet] at h
        exact h.1
      have hfrom : SimpleGraph.fromEdgeSet (T'.edgeFinset : Set (Sym2 V)) = T' := by
        rw [SimpleGraph.coe_edgeFinset, SimpleGraph.fromEdgeSet_edgeSet]
      have hT'mem : T'.edgeFinset ∈ spanningTrees E := by
        simp only [spanningTrees, mem_filter, mem_powerset]
        exact ⟨hT'sub.trans (erase_subset _ _), hT'sub.trans (erase_subset _ _), by rwa [hfrom]⟩
      have hin := hall_in T'.edgeFinset hT'mem
      exact (mem_erase.mp (hT'sub hin)).1 rfl
    -- Partition `V` into the `graphOf E'`-component `C` of `u` and `Cᶜ` (containing `v`).
    let C : Finset V := univ.filter fun x => (graphOf E').Reachable u x
    have hCne : C.Nonempty := ⟨u, mem_filter.mpr ⟨mem_univ _, SimpleGraph.Reachable.refl _⟩⟩
    have hCcne : Cᶜ.Nonempty := ⟨v, mem_compl.mpr (by simp [C, hnr])⟩
    have hsplit : E = insert s(u, v) (edgesIn E C ∪ edgesIn E Cᶜ) := by
      ext a
      induction a using Sym2.ind with
      | _ x y =>
        simp only [mem_insert, mem_union, mem_edgesIn, mem_compl]
        constructor
        · intro ha
          by_cases hse : s(x, y) = s(u, v)
          · exact Or.inl hse
          · right
            have hne_xy : x ≠ y := Sym2.mk_isDiag_iff.not.mp (hE s(x, y) ha)
            have hadj' : (graphOf E').Adj x y :=
              graphOf_adj_iff.mpr ⟨mem_erase.mpr ⟨hse, ha⟩, hne_xy⟩
            by_cases hx : x ∈ C
            · left; exact ⟨ha, hx, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2.trans hadj'.reachable⟩⟩
            · right
              refine ⟨ha, hx, fun hy => hx (mem_filter.mpr ⟨mem_univ _, ?_⟩)⟩
              exact (mem_filter.mp hy).2.trans hadj'.symm.reachable
        · rintro (hse | ⟨ha, _, _⟩ | ⟨ha, _, _⟩)
          · exact hse ▸ he
          · exact ha
          · exact ha
    have hnot_in_union : s(u, v) ∉ edgesIn E C ∪ edgesIn E Cᶜ := by
      simp only [mem_union, mem_edgesIn, mem_compl, not_or]
      refine ⟨fun h => hnr (mem_filter.mp h.2.2).2, fun h => h.2.1 (mem_filter.mpr ⟨mem_univ _, SimpleGraph.Reachable.refl _⟩)⟩
    have hdisj : Disjoint (edgesIn E C) (edgesIn E Cᶜ) := by
      rw [disjoint_left]
      intro a h1 h2
      induction a using Sym2.ind with
      | _ x y => exact (mem_compl.mp (mem_edgesIn.mp h2).2.1) (mem_edgesIn.mp h1).2.1
    have hsum : ∑ a ∈ E, z a = z s(u, v) + ∑ a ∈ edgesIn E C, z a + ∑ a ∈ edgesIn E Cᶜ, z a := by
      conv_lhs => rw [hsplit]
      rw [sum_insert hnot_in_union, sum_union hdisj, add_assoc]
    have h1 := hpoly.2.1 C hCne
    have h2 := hpoly.2.1 Cᶜ hCcne
    have hcard : (C.card : ℝ) + (Cᶜ.card : ℝ) = (Fintype.card V : ℝ) := by
      exact_mod_cast card_add_card_compl C
    have hze_ge_one : 1 ≤ z s(u, v) := by linarith [hpoly.1]
    nlinarith

/-! ### Lemma 7.3 core contradiction and Bernoulli shrink bound -/

/-- **Lemma 7.3 core** (`[AGMOS10, Section 7]`, pp. 17–19):
if `z ∈ InSpanningTreePolytope E z` on a loopless graph `(V, E)` with `2 ≤ |V|`, `w` is positive
and bounded above by `W₀` on `E`, every edge with `w_e < W₀` satisfies `q_e ≥ (1 + ε/2) z_e`,
and `R > 1` satisfies `2^{|E|} / R < (ε/2) z_min`, then no edge can satisfy `w_e < W₀ / R^{|E|}`. -/
theorem agmos_lemma_7_3_gap_contradiction {V : Type*} [Fintype V] [DecidableEq V]
    {E : Finset (Sym2 V)} {z w : Sym2 V → ℝ} {W₀ R ε z_min : ℝ}
    (hV2 : 2 ≤ Fintype.card V)
    (hE : ∀ e ∈ E, ¬ e.IsDiag) (hpoly : InSpanningTreePolytope E z)
    (hzmin : ∀ e ∈ E, z_min ≤ z e)
    (hε : 0 < ε) (hW₀ : 0 < W₀) (hR1 : 1 < R)
    (hRgap : (2 : ℝ) ^ E.card / R < (ε / 2) * z_min)
    (hw_pos : ∀ e ∈ E, 0 < w e) (hw_le : ∀ e ∈ E, w e ≤ W₀)
    (hinv : ∀ e ∈ E, w e < W₀ → (1 + ε / 2) * z e ≤ marginal (lambdaUniform E w) e)
    (hdrop : ∃ eStar ∈ E, w eStar < W₀ / R ^ E.card) :
    False := by
  classical
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hne := spanningTrees_nonempty_of_inSpanningTreePolytope hE hpoly
  have hZpos := spanningTrees_sum_pos hne hw_pos
  have hlu : IsLambdaUniform E (lambdaUniform E w) :=
    ⟨w, fun e he => (hw_pos e he).le, hZpos, rfl⟩
  have hdist : IsSpanningTreeDist E (lambdaUniform E w) := isLambdaUniform_isSpanningTreeDist hlu
  -- Step 1: Averaging yields `fStar ∈ E` with `q_{fStar} < (1 + ε/2) z_{fStar}`, hence `w fStar = W₀`.
  have hsum_q := sum_marginal_eq_card_sub_one hE hdist
  have hV_sub_pos : (0 : ℝ) < (Fintype.card V : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hV2
    linarith
  have hsum_lt : ∑ e ∈ E, marginal (lambdaUniform E w) e < ∑ e ∈ E, (1 + ε / 2) * z e := by
    rw [← mul_sum, hpoly.1, hsum_q]
    nlinarith
  have hex_f : ∃ fStar ∈ E, marginal (lambdaUniform E w) fStar < (1 + ε / 2) * z fStar := by
    by_contra hall
    push Not at hall
    linarith [sum_le_sum hall]
  obtain ⟨fStar, hfStarE, hfStar_lt⟩ := hex_f
  have hfStar_w : w fStar = W₀ := by
    by_contra hne_w
    have hlt : w fStar < W₀ := lt_of_le_of_ne (hw_le fStar hfStarE) hne_w
    linarith [hinv fStar hfStarE hlt]
  -- Step 2: Pigeonhole on buckets `Q_i = {e ∈ E | W₀ / R^i ≤ w e}` gives `j < E.card` with `Q j = Q (j + 1)`.
  obtain ⟨eStar, heStarE, heStar_lt⟩ := hdrop
  let Q : ℕ → Finset (Sym2 V) := fun i => E.filter fun e => W₀ / R ^ i ≤ w e
  have hQ_sub : ∀ i, Q i ⊆ E := fun i => filter_subset _ _
  have hQ_mono : ∀ i, Q i ⊆ Q (i + 1) := by
    intro i e he
    rcases mem_filter.mp he with ⟨heE, hge⟩
    refine mem_filter.mpr ⟨heE, le_trans ?_ hge⟩
    have hRp : 0 < R ^ i := pow_pos (by linarith) i
    have hRp1 : R ^ i ≤ R ^ (i + 1) := by
      rw [pow_succ]; nlinarith
    exact div_le_div_of_nonneg_left hW₀.le hRp hRp1
  have hfStar_Q0 : fStar ∈ Q 0 := mem_filter.mpr ⟨hfStarE, by simp [hfStar_w]⟩
  have heStar_notQm : eStar ∉ Q E.card := fun h => by
    have := (mem_filter.mp h).2; linarith
  have hex_j : ∃ j < E.card, Q j = Q (j + 1) := by
    by_contra hall
    push Not at hall
    have hgrow : ∀ i ≤ E.card, i + 1 ≤ (Q i).card := by
      intro i hi
      induction i with
      | zero => exact card_pos.mpr ⟨fStar, hfStar_Q0⟩
      | succ i ih =>
        have hlt_sub : Q i ⊂ Q (i + 1) :=
          Finset.ssubset_iff_subset_ne.mpr ⟨hQ_mono i, hall i (by omega)⟩
        have hlt_card : (Q i).card < (Q (i + 1)).card := card_lt_card hlt_sub
        have := ih (by omega)
        omega
    have hbig := hgrow E.card le_rfl
    have hle : (Q E.card).card ≤ E.card := card_le_card (hQ_sub E.card)
    omega
  obtain ⟨j, hj_lt, hQj_eq⟩ := hex_j
  set Qset := Q j
  have hQE : Qset ⊆ E := hQ_sub j
  -- Gap property: for `f ∈ Qset` and `e ∈ E \ Qset`, `w f > R * w e`.
  have hgap : ∀ f ∈ Qset, ∀ e ∈ E \ Qset, R * w e < w f := by
    intro f hf e he
    have hf_ge : W₀ / R ^ j ≤ w f := (mem_filter.mp hf).2
    have heE : e ∈ E := (mem_sdiff.mp he).1
    have he_not : e ∉ Q (j + 1) := hQj_eq ▸ (mem_sdiff.mp he).2
    have he_lt : w e < W₀ / R ^ (j + 1) := by
      by_contra hge
      push Not at hge
      exact he_not (mem_filter.mpr ⟨heE, hge⟩)
    have hRpos : 0 < R := by linarith
    have hmul : R * w e < R * (W₀ / R ^ (j + 1)) := mul_lt_mul_of_pos_left he_lt hRpos
    have hsimp : R * (W₀ / R ^ (j + 1)) = W₀ / R ^ j := by
      rw [pow_succ']
      field_simp [hRpos.ne', (pow_pos hRpos j).ne']
    linarith
  have heStar_sdiff : eStar ∈ E \ Qset := by
    refine mem_sdiff.mpr ⟨heStarE, fun h => heStar_notQm ?_⟩
    have hmono_le : ∀ a b, a ≤ b → Q a ⊆ Q b := by
      intro a b hab
      induction hab with
      | refl => exact Subset.rfl
      | step _ ih => exact ih.trans (hQ_mono _)
    exact hmono_le j E.card (by omega) h
  -- Step 3: Take `T_max` maximizing `treeWeight w` over `spanningTrees E`.
  obtain ⟨T_max, hTmax_mem, hTmax_max⟩ := exists_max_image (spanningTrees E) (treeWeight w) hne
  have hTmax_sub : T_max ⊆ E := (by simpa [spanningTrees] using hTmax_mem : T_max ⊆ E ∧ IsSpanningTree E T_max).1
  have hTmax_pos : 0 < treeWeight w T_max := prod_pos fun e he => hw_pos e (hTmax_sub he)
  -- For every `T ∈ treesLt E Qset`, `R * treeWeight w T < treeWeight w T_max`.
  have hlt_bound : ∀ T ∈ treesLt E Qset, R * treeWeight w T < treeWeight w T_max := by
    intro T hT
    obtain ⟨f, hf, e, he, hT'mem⟩ := agmos_lemma_7_2_exchange hE hQE hT
    rcases mem_sdiff.mp hf with ⟨hfQ, hfT⟩
    rcases mem_sdiff.mp he with ⟨heT, heQ⟩
    have hTtree : IsSpanningTree E T :=
      (by simpa [spanningTrees] using (mem_filter.mp hT).1 : T ⊆ E ∧ IsSpanningTree E T).2
    have heE : e ∈ E := hTtree.1 heT
    have he_sdiff : e ∈ E \ Qset := mem_sdiff.mpr ⟨heE, heQ⟩
    have hTsub : T ⊆ E := hTtree.1
    have hTpos : 0 < treeWeight w T := prod_pos fun a ha => hw_pos a (hTsub ha)
    have hT'wt : treeWeight w (insert f (T.erase e)) * w e = treeWeight w T * w f := by
      unfold treeWeight
      have hf_not_erase : f ∉ T.erase e := fun h => hfT (mem_of_mem_erase h)
      rw [prod_insert hf_not_erase]
      have hmul_e : (∏ x ∈ T.erase e, w x) * w e = ∏ x ∈ T, w x := prod_erase_mul T w heT
      calc w f * (∏ x ∈ T.erase e, w x) * w e = ((∏ x ∈ T.erase e, w x) * w e) * w f := by ring
        _ = (∏ x ∈ T, w x) * w f := by rw [hmul_e]
    have hle_max : treeWeight w (insert f (T.erase e)) ≤ treeWeight w T_max := hTmax_max _ hT'mem
    have hgap_fe : R * w e < w f := hgap f hfQ e he_sdiff
    have hwe_pos : 0 < w e := hw_pos e heE
    nlinarith
  -- In particular `T_max ∈ treesEq E Qset`.
  have hTmax_eq : T_max ∈ treesEq E Qset := by
    have hTmax_tree : IsSpanningTree E T_max :=
      (by simpa [spanningTrees] using hTmax_mem : T_max ⊆ E ∧ IsSpanningTree E T_max).2
    have hle := agmos_lemma_7_2_card_le (Q := Qset) hE hTmax_tree
    by_contra hnot
    have hne_card : (T_max ∩ Qset).card ≠ forestRank Qset := fun hc =>
      hnot (mem_filter.mpr ⟨hTmax_mem, hc⟩)
    have hlt_mem : T_max ∈ treesLt E Qset := mem_filter.mpr ⟨hTmax_mem, by omega⟩
    have hcontra := hlt_bound T_max hlt_mem
    nlinarith
  -- Step 4: Partition `spanningTrees E = treesEq E Qset ∪ treesLt E Qset`, factor `treesEq`, and average on `G/Q`.
  have hpart : spanningTrees E = treesEq E Qset ∪ treesLt E Qset := by
    ext T
    simp only [treesEq, treesLt, mem_union, mem_filter]
    constructor
    · intro hT
      have hTtree : IsSpanningTree E T :=
        (by simpa [spanningTrees] using hT : T ⊆ E ∧ IsSpanningTree E T).2
      have hle := agmos_lemma_7_2_card_le (Q := Qset) hE hTtree
      by_cases heq : (T ∩ Qset).card = forestRank Qset
      · exact Or.inl ⟨hT, heq⟩
      · exact Or.inr ⟨hT, by omega⟩
    · rintro (⟨hT, _⟩ | ⟨hT, _⟩) <;> exact hT
  have hdisj_trees : Disjoint (treesEq E Qset) (treesLt E Qset) := by
    rw [disjoint_left]
    intro T h1 h2
    have := (mem_filter.mp h1).2
    have := (mem_filter.mp h2).2
    omega
  set Z_F := ∑ F ∈ maxForests Qset, treeWeight w F
  set Z_H := ∑ H ∈ quotTrees E Qset, treeWeight w H
  have hZeq_fact : ∑ T ∈ treesEq E Qset, treeWeight w T = Z_F * Z_H := by
    have h := agmos_lemma_7_2_factor (w := w) hE hQE (fun _ => True)
    simpa only [↓reduceIte] using h
  have hZeq_pos : 0 < ∑ T ∈ treesEq E Qset, treeWeight w T := by
    have hnn : ∀ T ∈ treesEq E Qset, 0 ≤ treeWeight w T := fun T hT => by
      have hsub : T ⊆ E := (by simpa [spanningTrees] using (mem_filter.mp hT).1 : T ⊆ E ∧ IsSpanningTree E T).1
      exact prod_nonneg fun a ha => (hw_pos a (hsub ha)).le
    exact lt_of_lt_of_le hTmax_pos (single_le_sum hnn hTmax_eq)
  have hZF_nn : 0 ≤ Z_F := sum_nonneg fun F hF => by
    have hsub : F ⊆ E := (mem_powerset.mp (mem_filter.mp hF).1).trans hQE
    exact prod_nonneg fun a ha => (hw_pos a (hsub ha)).le
  have hZH_nn : 0 ≤ Z_H := sum_nonneg fun H hH => by
    have hsub : H ⊆ E := (mem_powerset.mp (mem_filter.mp hH).1).trans sdiff_subset
    exact prod_nonneg fun a ha => (hw_pos a (hsub ha)).le
  have hZF_pos : 0 < Z_F := by
    by_contra hle; have h0 : Z_F = 0 := le_antisymm (le_of_not_gt hle) hZF_nn
    rw [h0, zero_mul] at hZeq_fact; linarith
  have hZH_pos : 0 < Z_H := by
    by_contra hle; have h0 : Z_H = 0 := le_antisymm (le_of_not_gt hle) hZH_nn
    rw [h0, mul_zero] at hZeq_fact; linarith
  -- Define `qHat e` on `E \ Qset` and prove `∑ e ∈ E \ Qset, qHat e = |V| - 1 - forestRank Qset`.
  let qHat : Sym2 V → ℝ := fun e =>
    (∑ H ∈ quotTrees E Qset, if e ∈ H then treeWeight w H else 0) / Z_H
  have hsum_qHat : ∑ e ∈ E \ Qset, qHat e = ((Fintype.card V - 1 - forestRank Qset : ℕ) : ℝ) := by
    simp only [qHat, ← sum_div]
    rw [sum_comm]
    have hinner : ∀ H ∈ quotTrees E Qset,
        (∑ e ∈ E \ Qset, if e ∈ H then treeWeight w H else 0) =
          ((Fintype.card V - 1 - forestRank Qset : ℕ) : ℝ) * treeWeight w H := by
      intro H hH
      have hHsub : H ⊆ E \ Qset := mem_powerset.mp (mem_filter.mp hH).1
      rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr hHsub, sum_const, nsmul_eq_mul,
        card_of_mem_quotTrees hE hH]
    rw [sum_congr rfl hinner, ← mul_sum, mul_div_cancel_right₀ _ hZH_pos.ne']
  -- Show `∑ e ∈ E \ Qset, qHat e ≤ ∑ e ∈ E \ Qset, z e`.
  have hnc_le : numComponents Qset ≤ Fintype.card V := by
    obtain ⟨F₀, _, _, hF₀, _⟩ := exists_maxForest fun e he => hE e (hQE he)
    omega
  have hrank_le : forestRank Qset ≤ Fintype.card V - 1 := by
    have hTmax_tree : IsSpanningTree E T_max :=
      (by simpa [spanningTrees] using hTmax_mem : T_max ⊆ E ∧ IsSpanningTree E T_max).2
    have h1 := isSpanningTree_card hE hTmax_tree
    have h2 : (T_max ∩ Qset).card ≤ T_max.card := card_le_card inter_subset_left
    have h3 : (T_max ∩ Qset).card = forestRank Qset := (mem_filter.mp hTmax_eq).2
    omega
  have hz_Q_le : ∑ e ∈ Qset, z e ≤ (forestRank Qset : ℝ) := by
    have h := sum_le_rank_of_inSpanningTreePolytope hE hQE hpoly
    have hcast : ((forestRank Qset : ℕ) : ℝ) = (Fintype.card V : ℝ) - (numComponents Qset : ℝ) := by
      unfold forestRank
      rw [Nat.cast_sub hnc_le]
    linarith
  have hz_sdiff_ge : ∑ e ∈ E \ Qset, qHat e ≤ ∑ e ∈ E \ Qset, z e := by
    rw [hsum_qHat]
    have hsplit_z : ∑ e ∈ E \ Qset, z e + ∑ e ∈ Qset, z e = ∑ e ∈ E, z e :=
      sum_sdiff hQE
    have hcast : ((Fintype.card V - 1 - forestRank Qset : ℕ) : ℝ) =
        (Fintype.card V : ℝ) - 1 - (forestRank Qset : ℝ) := by
      rw [Nat.cast_sub hrank_le, Nat.cast_sub (by omega : 1 ≤ Fintype.card V), Nat.cast_one]
    rw [hcast]
    linarith [hpoly.1]
  have hex_eHat : ∃ eHat ∈ E \ Qset, qHat eHat ≤ z eHat := by
    by_contra hall
    push Not at hall
    have hlt := sum_lt_sum_of_nonempty ⟨eStar, heStar_sdiff⟩ hall
    linarith
  obtain ⟨eHat, heHat_sdiff, heHat_qHat⟩ := hex_eHat
  have heHat_E : eHat ∈ E := (mem_sdiff.mp heHat_sdiff).1
  have heHat_notQ : eHat ∉ Qset := (mem_sdiff.mp heHat_sdiff).2
  -- Step 5: Bound `marginal (lambdaUniform E w) eHat < (1 + ε/2) z eHat`.
  have hmarg_eHat : marginal (lambdaUniform E w) eHat < (1 + ε / 2) * z eHat := by
    rw [marginal, prob_lambdaUniform_eq]
    have hnum_split :
        (∑ T ∈ spanningTrees E, if eHat ∈ T then treeWeight w T else 0) =
        (∑ T ∈ treesEq E Qset, if eHat ∈ T then treeWeight w T else 0) +
        (∑ T ∈ treesLt E Qset, if eHat ∈ T then treeWeight w T else 0) := by
      conv_lhs => rw [hpart]
      exact sum_union hdisj_trees
    rw [hnum_split, add_div]
    have hZeq_le_Ztot : ∑ T ∈ treesEq E Qset, treeWeight w T ≤
        ∑ T ∈ spanningTrees E, treeWeight w T := by
      refine sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun T hT _ => ?_
      have hsub : T ⊆ E := (by simpa [spanningTrees] using hT : T ⊆ E ∧ IsSpanningTree E T).1
      exact prod_nonneg fun a ha => (hw_pos a (hsub ha)).le
    have hterm1_nn : 0 ≤ ∑ T ∈ treesEq E Qset, if eHat ∈ T then treeWeight w T else 0 :=
      sum_nonneg fun T hT => by
        split_ifs
        · have hsub : T ⊆ E := (by simpa [spanningTrees] using (mem_filter.mp hT).1 : T ⊆ E ∧ IsSpanningTree E T).1
          exact prod_nonneg fun a ha => (hw_pos a (hsub ha)).le
        · exact le_rfl
    have hterm1_le : (∑ T ∈ treesEq E Qset, if eHat ∈ T then treeWeight w T else 0) /
        (∑ T ∈ spanningTrees E, treeWeight w T) ≤ qHat eHat := by
      have h1 : (∑ T ∈ treesEq E Qset, if eHat ∈ T then treeWeight w T else 0) /
          (∑ T ∈ spanningTrees E, treeWeight w T) ≤
          (∑ T ∈ treesEq E Qset, if eHat ∈ T then treeWeight w T else 0) /
          (∑ T ∈ treesEq E Qset, treeWeight w T) :=
        div_le_div_of_nonneg_left hterm1_nn hZeq_pos hZeq_le_Ztot
      have hiff : ∀ T ∈ treesEq E Qset, (eHat ∈ T ↔ eHat ∈ T \ Qset) := fun T _ => by
        simp [mem_sdiff, heHat_notQ]
      have hnum_eq : (∑ T ∈ treesEq E Qset, if eHat ∈ T then treeWeight w T else 0) =
          Z_F * (∑ H ∈ quotTrees E Qset, if eHat ∈ H then treeWeight w H else 0) := by
        have hcongr : (∑ T ∈ treesEq E Qset, if eHat ∈ T then treeWeight w T else 0) =
            ∑ T ∈ treesEq E Qset, if eHat ∈ T \ Qset then treeWeight w T else 0 :=
          sum_congr rfl fun T hT => by
            by_cases h : eHat ∈ T
            · have h' := (hiff T hT).mp h
              simp only [h, h', ↓reduceIte]
            · have h' : eHat ∉ T \ Qset := mt (hiff T hT).mpr h
              simp only [h, h', ↓reduceIte]
        rw [hcongr]
        exact agmos_lemma_7_2_factor (w := w) hE hQE (fun H => eHat ∈ H)
      calc (∑ T ∈ treesEq E Qset, if eHat ∈ T then treeWeight w T else 0) /
            (∑ T ∈ spanningTrees E, treeWeight w T)
          ≤ (∑ T ∈ treesEq E Qset, if eHat ∈ T then treeWeight w T else 0) /
            (∑ T ∈ treesEq E Qset, treeWeight w T) := h1
        _ = qHat eHat := by
            dsimp only [qHat]
            rw [hnum_eq, hZeq_fact, mul_div_mul_left _ _ hZF_pos.ne']
    have hTmax_le_Ztot : treeWeight w T_max ≤ ∑ T ∈ spanningTrees E, treeWeight w T := by
      refine single_le_sum (fun T hT => ?_) hTmax_mem
      have hsub : T ⊆ E := (by simpa [spanningTrees] using hT : T ⊆ E ∧ IsSpanningTree E T).1
      exact prod_nonneg fun a ha => (hw_pos a (hsub ha)).le
    have hterm2_nn : 0 ≤ ∑ T ∈ treesLt E Qset, if eHat ∈ T then treeWeight w T else 0 :=
      sum_nonneg fun T hT => by
        split_ifs
        · have hsub : T ⊆ E := (by simpa [spanningTrees] using (mem_filter.mp hT).1 : T ⊆ E ∧ IsSpanningTree E T).1
          exact prod_nonneg fun a ha => (hw_pos a (hsub ha)).le
        · exact le_rfl
    have hterm2_lt : (∑ T ∈ treesLt E Qset, if eHat ∈ T then treeWeight w T else 0) /
        (∑ T ∈ spanningTrees E, treeWeight w T) < (ε / 2) * z eHat := by
      have h1 : (∑ T ∈ treesLt E Qset, if eHat ∈ T then treeWeight w T else 0) /
          (∑ T ∈ spanningTrees E, treeWeight w T) ≤
          (∑ T ∈ treesLt E Qset, treeWeight w T) / treeWeight w T_max := by
        calc (∑ T ∈ treesLt E Qset, if eHat ∈ T then treeWeight w T else 0) /
              (∑ T ∈ spanningTrees E, treeWeight w T)
            ≤ (∑ T ∈ treesLt E Qset, if eHat ∈ T then treeWeight w T else 0) /
              treeWeight w T_max := div_le_div_of_nonneg_left hterm2_nn hTmax_pos hTmax_le_Ztot
          _ ≤ (∑ T ∈ treesLt E Qset, treeWeight w T) / treeWeight w T_max := by
              refine div_le_div_of_nonneg_right (sum_le_sum fun T hT => ?_) hTmax_pos.le
              split_ifs
              · exact le_rfl
              · have hsub : T ⊆ E := (by simpa [spanningTrees] using (mem_filter.mp hT).1 : T ⊆ E ∧ IsSpanningTree E T).1
                exact prod_nonneg fun a ha => (hw_pos a (hsub ha)).le
      have h2 : (∑ T ∈ treesLt E Qset, treeWeight w T) / treeWeight w T_max ≤
          ((treesLt E Qset).card : ℝ) / R := by
        rw [div_le_div_iff₀ hTmax_pos (by linarith : 0 < R), sum_mul]
        have hsum_le : ∑ T ∈ treesLt E Qset, treeWeight w T * R ≤
            ∑ _T ∈ treesLt E Qset, treeWeight w T_max :=
          sum_le_sum fun T hT => by linarith [hlt_bound T hT]
        simpa [sum_const, nsmul_eq_mul] using hsum_le
      have hcard_le : (treesLt E Qset).card ≤ 2 ^ E.card := by
        have h1 : treesLt E Qset ⊆ E.powerset :=
          (filter_subset _ _).trans (filter_subset _ _)
        exact (card_le_card h1).trans (by rw [card_powerset])
      have hcard_leR : ((treesLt E Qset).card : ℝ) ≤ (2 : ℝ) ^ E.card := by exact_mod_cast hcard_le
      have h3 : ((treesLt E Qset).card : ℝ) / R ≤ (2 : ℝ) ^ E.card / R :=
        div_le_div_of_nonneg_right hcard_leR (by linarith)
      have h4 : (ε / 2) * z_min ≤ (ε / 2) * z eHat :=
        mul_le_mul_of_nonneg_left (hzmin eHat heHat_E) (by linarith)
      linarith
    linarith
  -- Step 6: Contradiction — `q_{eHat} < (1 + ε/2) z_{eHat}` forces `w eHat = W₀`, so `eHat ∈ Qset`.
  have heHat_w : w eHat = W₀ := by
    by_contra hne_w
    have hlt : w eHat < W₀ := lt_of_le_of_ne (hw_le eHat heHat_E) hne_w
    linarith [hinv eHat heHat_E hlt]
  have heHat_Q0 : eHat ∈ Q 0 := mem_filter.mpr ⟨heHat_E, by simp [heHat_w]⟩
  have hmono_0j : Q 0 ⊆ Qset := by
    have hmono_le : ∀ a b, a ≤ b → Q a ⊆ Q b := by
      intro a b hab
      induction hab with
      | refl => exact Subset.rfl
      | step _ ih => exact ih.trans (hQ_mono _)
    exact hmono_le 0 j (Nat.zero_le j)
  exact heHat_notQ (hmono_0j heHat_Q0)

/-- Pure algebraic shrink bound via Bernoulli's inequality (no `Real.exp`):
for every `k ≥ 1`, `(1 - 1 / (8 k)) ^ (8 k) ≤ 1 / 2`. -/
theorem bernoulli_shrink {k : ℕ} (hk : 1 ≤ k) :
    (1 - 1 / (8 * (k : ℝ))) ^ (8 * k) ≤ 1 / 2 := by
  have hkR : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have h8k : (0 : ℝ) < 8 * (k : ℝ) := by linarith
  have h8k1 : (0 : ℝ) < 8 * (k : ℝ) - 1 := by linarith
  have hbase : 1 - 1 / (8 * (k : ℝ)) = (1 + 1 / (8 * (k : ℝ) - 1))⁻¹ := by
    field_simp [h8k.ne', h8k1.ne']
    ring
  rw [hbase, inv_pow, one_div (2 : ℝ)]
  refine inv_anti₀ (by norm_num : (0 : ℝ) < 2) ?_
  have hpos_a : (0 : ℝ) ≤ 1 / (8 * (k : ℝ) - 1) := by positivity
  have hbern := one_add_mul_le_pow (a := 1 / (8 * (k : ℝ) - 1)) (by linarith) (8 * k)
  have hgt2 : (2 : ℝ) ≤ 1 + (8 * k : ℕ) * (1 / (8 * (k : ℝ) - 1)) := by
    push_cast
    rw [mul_one_div, show (2 : ℝ) = 1 + 1 by norm_num, add_le_add_iff_left, one_le_div h8k1]
    linarith
  linarith

end MetricTSP
