module

public import MetricTSP.Basic.Polytopes
public import MetricTSP.Basic.SpanningTrees
public import MetricTSP.Cited.StronglyRayleigh
public import Mathlib.Topology.Basic

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Maximum entropy spanning tree distributions (Section 1.1, Section 2.4, Theorem 3.1)

In the paper, `x` is obtained by restricting a Held–Karp solution `x⁰` to `E = E₀ \ {e₀}`.
Because `x(δ(u₀)) = 1` (and every tight cut `S` of `x⁰` with `u₀, v₀ ∉ S` satisfies
`x(E(S)) = |S| - 1`), `x` lies on the boundary of the spanning tree polytope, so in general no
finite weight vector `λ : E → ℝ≥0` yields `μ_λ` with exact marginals `x`.

Instead, the maximum entropy distribution `μ` with marginals `x` (`IsMaxEntropyDist E x μ`) is the
unique maximizer of Shannon entropy over spanning tree distributions with marginals `x`. It is a
pointwise limit of `λ`-uniform spanning tree distributions, hence strongly Rayleigh (by Hurwitz's
theorem). Its tree-conditioning independence (`Fact 2.8`) follows directly from entropy maximality
(proved in `MetricTSP/Prelim/SpanningTrees.lean`), and Lemmas 2.23, 2.26, and 2.27 apply directly
to every strongly Rayleigh spanning tree distribution.

## Cited interfaces (`Prop`s)
* `MaxEntropyExists`: for any nonempty loopless graph `(V, E)` and `x` in its spanning tree
  polytope, a maximum entropy spanning tree distribution `μ` with marginals `x` exists (follows
  from `[Edm70]` and compactness).
* `MaxEntropyIsLimitOfLambdaUniform`: every maximum entropy distribution `μ` on a loopless graph
  is a pointwise limit of `λ`-uniform spanning tree distributions (facial reduction + `[AGMOS10,
  Thm 5.1]`).
* `SRLimitClosed`: strongly Rayleigh probability measures are closed under pointwise limits
  (Hurwitz's theorem for real-stable polynomials).
* `MaxEntropyIsSR`: every maximum entropy spanning tree distribution on a loopless graph is
  strongly Rayleigh (derived in `maxEntropyIsSR_of_limit`).

## Proved directly here
* `isMaxEntropyDist_unique`: the maximum entropy distribution with marginals `x` is unique (by
  strict concavity of entropy).
* `maxEntropyIsSR_of_limit`: `MaxEntropyIsSR` follows from `LambdaUniformIsSR`,
  `MaxEntropyIsLimitOfLambdaUniform`, and `SRLimitClosed`.
* Non-vacuity examples for each interface on `K₂`.
-/

@[expose] public section

namespace MetricTSP

open Finset Filter

/-! ### Cited interfaces -/

/-- Existence of a maximum entropy spanning tree distribution with marginals `x` for any `x` in
the spanning tree polytope of a nonempty loopless graph `(V, E)` (Section 1.1, Theorem 3.1;
follows from `[Edm70]` for feasibility and compactness for attainment). -/
def MaxEntropyExists : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] [Nonempty V]
    (E : Finset (Sym2 V)) (x : Sym2 V → ℝ),
    (∀ e ∈ E, ¬ e.IsDiag) → InSpanningTreePolytope E x →
      ∃ μ, IsMaxEntropyDist E x μ

/-- Every maximum entropy spanning tree distribution on a loopless graph `(V, E)` is a pointwise
limit of `λ`-uniform spanning tree distributions (via facial reduction on the minimal face of the
spanning tree polytope containing `x`, `[AGMOS10, Theorem 5.1]`). -/
def MaxEntropyIsLimitOfLambdaUniform : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V]
    (E : Finset (Sym2 V)) (x : Sym2 V → ℝ) (μ : Finset (Sym2 V) → ℝ),
    (∀ e ∈ E, ¬ e.IsDiag) → IsMaxEntropyDist E x μ →
      ∃ seq : ℕ → Finset (Sym2 V) → ℝ,
        (∀ n, IsLambdaUniform E (seq n)) ∧
        ∀ T, Tendsto (fun n => seq n T) atTop (nhds (μ T))

/-- Closure of strongly Rayleigh probability measures under pointwise limits (Hurwitz's theorem
for multivariate real-stable polynomials; the limit polynomial is nonzero because `g_μ(1) = 1`). -/
def SRLimitClosed : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι]
    (seq : ℕ → Finset ι → ℝ) (μ : Finset ι → ℝ),
    IsProbMeasure μ → (∀ n, IsProbMeasure (seq n)) →
    (∀ n, IsStronglyRayleigh (seq n)) →
    (∀ S, Tendsto (fun n => seq n S) atTop (nhds (μ S))) →
    IsStronglyRayleigh μ

/-- Every maximum entropy spanning tree distribution on a loopless graph `(V, E)` is strongly
Rayleigh (derived from `LambdaUniformIsSR`, `MaxEntropyIsLimitOfLambdaUniform`, and
`SRLimitClosed` in `maxEntropyIsSR_of_limit`). -/
def MaxEntropyIsSR : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V]
    (E : Finset (Sym2 V)) (x : Sym2 V → ℝ) (μ : Finset (Sym2 V) → ℝ),
    (∀ e ∈ E, ¬ e.IsDiag) → IsMaxEntropyDist E x μ → IsStronglyRayleigh μ

/-! ### Derived properties of maximum entropy distributions -/

/-- `MaxEntropyIsSR` follows from `LambdaUniformIsSR`, `MaxEntropyIsLimitOfLambdaUniform`, and
`SRLimitClosed`. -/
theorem maxEntropyIsSR_of_limit
    (hLamSR : LambdaUniformIsSR)
    (hLim : MaxEntropyIsLimitOfLambdaUniform)
    (hClosed : SRLimitClosed) :
    MaxEntropyIsSR := by
  intro V _ _ E x μ hE hmax
  obtain ⟨seq, hseq_lam, hseq_lim⟩ := hLim V E x μ hE hmax
  exact hClosed (Sym2 V) seq μ hmax.1.1
    (fun n => (isLambdaUniform_isSpanningTreeDist (hseq_lam n)).1)
    (fun n => hLamSR V E (seq n) hE (hseq_lam n))
    hseq_lim

private theorem neg_mul_log_mid_ge {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    -((a * Real.log a + b * Real.log b) / 2) ≤ -((a + b) / 2 * Real.log ((a + b) / 2)) := by
  by_cases hab : a = b
  · subst hab; ring_nf; exact le_rfl
  · by_cases ha0 : a = 0
    · subst ha0
      have hbpos : 0 < b := lt_of_le_of_ne hb hab
      simp only [zero_mul, zero_add]
      rw [Real.log_div hbpos.ne' two_ne_zero]
      have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
      nlinarith
    · by_cases hb0 : b = 0
      · subst hb0
        have hapos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
        simp only [zero_mul, add_zero]
        rw [Real.log_div hapos.ne' two_ne_zero]
        have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
        nlinarith
      · have hapos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
        have hbpos : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
        set m := (a + b) / 2
        have hmpos : 0 < m := by positivity
        have h1 : Real.log (m / a) ≤ m / a - 1 :=
          Real.log_le_sub_one_of_pos (div_pos hmpos hapos)
        have h2 : Real.log (m / b) ≤ m / b - 1 :=
          Real.log_le_sub_one_of_pos (div_pos hmpos hbpos)
        rw [Real.log_div hmpos.ne' hapos.ne'] at h1
        rw [Real.log_div hmpos.ne' hbpos.ne'] at h2
        have h1' : a * (Real.log m - Real.log a) ≤ m - a := by
          have := mul_le_mul_of_nonneg_left h1 hapos.le
          have heq : a * (m / a - 1) = m - a := by field_simp [hapos.ne']
          linarith
        have h2' : b * (Real.log m - Real.log b) ≤ m - b := by
          have := mul_le_mul_of_nonneg_left h2 hbpos.le
          have heq : b * (m / b - 1) = m - b := by field_simp [hbpos.ne']
          linarith
        have hsum : (a + b) * Real.log m - (a * Real.log a + b * Real.log b) ≤ 0 := by
          have hm2 : 2 * m = a + b := by dsimp only [m]; ring
          linarith
        have hm2 : a + b = 2 * m := by dsimp only [m]; ring
        rw [hm2] at hsum
        linarith

private theorem neg_mul_log_mid_gt {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hne : a ≠ b) :
    -((a * Real.log a + b * Real.log b) / 2) < -((a + b) / 2 * Real.log ((a + b) / 2)) := by
  by_cases ha0 : a = 0
  · subst ha0
    have hbpos : 0 < b := lt_of_le_of_ne hb hne
    simp only [zero_mul, zero_add]
    rw [Real.log_div hbpos.ne' two_ne_zero]
    have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    nlinarith
  · by_cases hb0 : b = 0
    · subst hb0
      have hapos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
      simp only [zero_mul, add_zero]
      rw [Real.log_div hapos.ne' two_ne_zero]
      have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
      nlinarith
    · have hapos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
      have hbpos : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
      set m := (a + b) / 2 with hm_def
      have hmpos : 0 < m := by positivity
      have hma : m / a ≠ 1 := by
        intro h
        have : m = a := (div_eq_one_iff_eq hapos.ne').mp h
        apply hne; linarith [hm_def]
      have hmb : m / b ≠ 1 := by
        intro h
        have : m = b := (div_eq_one_iff_eq hbpos.ne').mp h
        apply hne; linarith [hm_def]
      have h1 : Real.log (m / a) < m / a - 1 :=
        Real.log_lt_sub_one_of_pos (div_pos hmpos hapos) hma
      have h2 : Real.log (m / b) < m / b - 1 :=
        Real.log_lt_sub_one_of_pos (div_pos hmpos hbpos) hmb
      rw [Real.log_div hmpos.ne' hapos.ne'] at h1
      rw [Real.log_div hmpos.ne' hbpos.ne'] at h2
      have h1' : a * (Real.log m - Real.log a) < m - a := by
        have := mul_lt_mul_of_pos_left h1 hapos
        have heq : a * (m / a - 1) = m - a := by field_simp [hapos.ne']
        linarith
      have h2' : b * (Real.log m - Real.log b) < m - b := by
        have := mul_lt_mul_of_pos_left h2 hbpos
        have heq : b * (m / b - 1) = m - b := by field_simp [hbpos.ne']
        linarith
      have hsum : (a + b) * Real.log m - (a * Real.log a + b * Real.log b) < 0 := by
        have hm2 : 2 * m = a + b := by dsimp only [m]; ring
        linarith
      have hm2 : a + b = 2 * m := by dsimp only [m]; ring
      rw [hm2] at hsum
      linarith

/-- Uniqueness of the maximum entropy spanning tree distribution with marginals `x`: if `μ₁` and
`μ₂` both satisfy `IsMaxEntropyDist E x`, then `μ₁ = μ₂` (strict concavity of Shannon entropy). -/
theorem isMaxEntropyDist_unique {V : Type*} [Fintype V] [DecidableEq V]
    {E : Finset (Sym2 V)} {x : Sym2 V → ℝ} {μ₁ μ₂ : Finset (Sym2 V) → ℝ}
    (h1 : IsMaxEntropyDist E x μ₁) (h2 : IsMaxEntropyDist E x μ₂) :
    μ₁ = μ₂ := by
  by_contra hne
  have hex : ∃ T, μ₁ T ≠ μ₂ T := by
    by_contra hall
    push Not at hall
    exact hne (funext hall)
  rcases hex with ⟨T₀, hT₀⟩
  let μ : Finset (Sym2 V) → ℝ := fun T => (μ₁ T + μ₂ T) / 2
  have hμ_tree : IsSpanningTreeDist E μ := by
    refine ⟨⟨fun T => by dsimp only [μ]; linarith [h1.1.1.1 T, h2.1.1.1 T], ?_⟩, ?_⟩
    · simp only [μ, ← sum_div, sum_add_distrib, h1.1.1.2, h2.1.1.2]
      norm_num
    · intro T hT
      by_cases h1T : μ₁ T = 0
      · have h2T : μ₂ T ≠ 0 := by
          intro h2T; exact hT (by simp [μ, h1T, h2T])
        exact h2.1.2 T h2T
      · exact h1.1.2 T h1T
  have hμ_marg : HasMarginals μ E x := by
    intro e he
    have hm : marginal μ e = (marginal μ₁ e + marginal μ₂ e) / 2 := by
      simp only [marginal, prob, μ]
      rw [← sum_add_distrib, sum_div]
      refine sum_congr rfl fun T _ => ?_
      split_ifs <;> ring
    rw [hm, h1.2.1 e he, h2.2.1 e he]
    ring
  have hent_eq : entropy μ₁ = entropy μ₂ :=
    le_antisymm (h2.2.2 μ₁ h1.1 h1.2.1) (h1.2.2 μ₂ h2.1 h2.2.1)
  have hlt : (entropy μ₁ + entropy μ₂) / 2 < entropy μ := by
    simp only [entropy, μ]
    have hL : (-(∑ S, μ₁ S * Real.log (μ₁ S)) + -(∑ S, μ₂ S * Real.log (μ₂ S))) / 2 =
        ∑ S, -((μ₁ S * Real.log (μ₁ S) + μ₂ S * Real.log (μ₂ S)) / 2) := by
      rw [← neg_add, ← sum_add_distrib, neg_div, sum_neg_distrib, sum_div]
    have hR : -(∑ S, (μ₁ S + μ₂ S) / 2 * Real.log ((μ₁ S + μ₂ S) / 2)) =
        ∑ S, -((μ₁ S + μ₂ S) / 2 * Real.log ((μ₁ S + μ₂ S) / 2)) := by
      rw [← sum_neg_distrib]
    rw [hL, hR]
    exact sum_lt_sum
      (fun S _ => neg_mul_log_mid_ge (h1.1.1.1 S) (h2.1.1.1 S))
      ⟨T₀, mem_univ T₀, neg_mul_log_mid_gt (h1.1.1.1 T₀) (h2.1.1.1 T₀) hT₀⟩
  have hle : entropy μ ≤ entropy μ₁ := h1.2.2 μ hμ_tree hμ_marg
  linarith

/-! ### Non-vacuity example on `K₂` -/

/-- Non-vacuity example for `MaxEntropyExists`, `MaxEntropyIsLimitOfLambdaUniform`,
`SRLimitClosed`, and `MaxEntropyIsSR`: the single-edge graph `K₂` on `Bool`, where `x` assigns
weight `1` to `s(false, true)` and the unique spanning tree distribution is `λ`-uniform and
maximizes entropy. -/
theorem exampleK2_maxEntropy :
    let E : Finset (Sym2 Bool) := {s(false, true)}
    let x : Sym2 Bool → ℝ := fun e => if e = s(false, true) then 1 else 0
    let μ := lambdaUniform E (fun _ => 1)
    (∀ e ∈ E, ¬ e.IsDiag) ∧
    InSpanningTreePolytope E x ∧
    IsMaxEntropyDist E x μ ∧
    IsProbMeasure μ ∧
    IsStronglyRayleigh μ ∧
    (∀ T, Tendsto (fun _ : ℕ => μ T) atTop (nhds (μ T))) := by
  classical
  intro E x μ
  obtain ⟨hE, hlam⟩ := exampleK2_isLambdaUniform
  have htree : IsSpanningTreeDist E μ := isLambdaUniform_isSpanningTreeDist hlam
  have hT_only : ∀ T, IsSpanningTree E T ↔ T = {s(false, true)} := by
    intro T
    constructor
    · intro hT
      have hcard : T.card = 1 := by
        have := isSpanningTree_card hE hT
        have hB : Fintype.card Bool = 2 := by decide
        omega
      exact eq_of_subset_of_card_le hT.1 (by simp [hcard])
    · intro hEq
      subst hEq
      have hne : (spanningTrees E).Nonempty := by
        rcases hlam with ⟨lam, _, hpos, _⟩
        by_contra hemp
        rw [not_nonempty_iff_eq_empty] at hemp
        rw [hemp, sum_empty] at hpos
        linarith
      rcases hne with ⟨T', hT'⟩
      have hT'_tree : IsSpanningTree E T' := (mem_filter.mp hT').2
      have hcard : T'.card = 1 := by
        have := isSpanningTree_card hE hT'_tree
        have hB : Fintype.card Bool = 2 := by decide
        omega
      have heq : T' = {s(false, true)} := eq_of_subset_of_card_le hT'_tree.1 (by simp [hcard])
      exact heq ▸ hT'_tree
  have hdist_eq : ∀ ν, IsSpanningTreeDist E ν → ν = fun T => if T = {s(false, true)} then 1 else 0 := by
    intro ν hν
    ext T
    by_cases hT : T = {s(false, true)}
    · subst hT
      have hsum : ∑ S : Finset (Sym2 Bool), ν S = ν {s(false, true)} := by
        rw [sum_eq_single ({s(false, true)} : Finset (Sym2 Bool))]
        · intro S _ hne
          by_contra h0
          exact hne ((hT_only S).mp (hν.2 S h0))
        · intro h; exact absurd (mem_univ _) h
      simp only [↓reduceIte]
      linarith [hν.1.2]
    · simp only [hT, ↓reduceIte]
      by_contra h0
      exact hT ((hT_only T).mp (hν.2 T h0))
  have hμ_val : μ = fun T => if T = {s(false, true)} then 1 else 0 := hdist_eq μ htree
  have hmarg : HasMarginals μ E x := by
    intro e he
    have heq : e = s(false, true) := mem_singleton.mp he
    subst heq
    simp only [marginal, prob, hμ_val, x, ↓reduceIte]
    rw [sum_eq_single ({s(false, true)} : Finset (Sym2 Bool))]
    · simp
    · intro T _ hne; simp [hne]
    · intro h; exact absurd (mem_univ _) h
  have hpoly : InSpanningTreePolytope E x := by
    refine ⟨?_, ?_, ?_⟩
    · have hB : Fintype.card Bool = 2 := by decide
      simp [E, x, hB]
      norm_num
    · intro S hS
      have hle : S.card ≤ 2 := by
        have := card_le_univ S
        have hB : Fintype.card Bool = 2 := by decide
        omega
      have hpos : 1 ≤ S.card := card_pos.mpr hS
      have hsub : edgesIn E S ⊆ E := edgesIn_subset E S
      by_cases hcard1 : S.card = 1
      · have hemp : edgesIn E S = ∅ := by
          rw [eq_empty_iff_forall_notMem]
          intro e he
          have heE : e ∈ E := hsub he
          have heq : e = s(false, true) := mem_singleton.mp heE
          subst heq
          rcases mem_edgesIn.mp he with ⟨_, hf, ht⟩
          have h2 : 2 ≤ S.card := by
            have : ({false, true} : Finset Bool) ⊆ S := by
              intro v hv
              simp only [mem_insert, mem_singleton] at hv
              rcases hv with rfl | rfl <;> assumption
            exact le_trans (by decide) (card_le_card this)
          omega
        simp [hemp, hcard1]
      · have hcard2 : S.card = 2 := by omega
        calc ∑ e ∈ edgesIn E S, x e ≤ ∑ e ∈ E, x e :=
              sum_le_sum_of_subset_of_nonneg hsub fun e _ _ => by dsimp only [x]; split_ifs <;> norm_num
          _ = 1 := by simp [E, x]
          _ = (S.card : ℝ) - 1 := by simp [hcard2]; norm_num
    · intro e _
      dsimp only [x]; split_ifs <;> norm_num
  have hmax : IsMaxEntropyDist E x μ := by
    refine ⟨htree, hmarg, fun ν hν _ => ?_⟩
    rw [hdist_eq ν hν, ← hμ_val]
  have hSR : IsStronglyRayleigh μ := by
    intro z hz
    have hgen : genPoly μ z = z s(false, true) := by
      simp only [genPoly, hμ_val]
      rw [sum_eq_single ({s(false, true)} : Finset (Sym2 Bool))]
      · simp
      · intro T _ hne; simp [hne]
      · intro h; exact absurd (mem_univ _) h
    rw [hgen]
    intro h0
    have him := congr_arg Complex.im h0
    simp only [Complex.zero_im] at him
    linarith [hz s(false, true)]
  exact ⟨hE, hpoly, hmax, htree.1, hSR, fun _ => tendsto_const_nhds⟩

end MetricTSP
