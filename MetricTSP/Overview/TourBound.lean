module

public import MetricTSP.Overview.OJoinBound
import MetricTSP.Prelim.Polyhedral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The end of the proof of Theorem 1.1 (Section 3)

This file formalizes the final part of the proof of Theorem 1.1 (`overview.tex`, lines 78–85)
that does not depend on `[AGMOS10, Theorem 5.2]` or `[SV19, Theorem 4]`, for an arbitrary
spanning tree distribution `ν` on `(V, E)`:

* `abs_expect_sub_le` and `expect_le_expect_add_of_nonneg`: total variation perturbation bounds
  for expectations of bounded functions.
* `expect_tree_cost_le_of_marginals`: if `P_ν[e ∈ T] ≤ (1 + δ) x_e` for all `e ∈ E`, then
  `E_ν[c(T)] ≤ (1 + δ) c(x)`.
* `expected_tour_cost_le`: combining `expected_matching_le_of_theorem_3_1` with
  `MatchingLeHalfCycle_Statement`, a total variation bound `Σ_T |ν(T) - μ(T)| ≤ q`, and a tree
  cost bound `E_ν[c(T)] ≤ lpCost c x0 + δ · OPT` gives
  `E_ν[c(T) + minMatchingCost c (oddVertices T)] ≤ (3/2 - ε_P β / 6 + q / 2 + δ) OPT`.
* `final_constant` and `expected_tour_cost_le_final`: exact rational arithmetic showing
  `ε_P β / 6 ≥ 3 · 10⁻³⁶`, so for `q ≤ 10⁻³⁶` and `δ ≤ 5 · 10⁻³⁷` the expected tour cost is at
  most `(3/2 - 2 · 10⁻³⁶) OPT`, with `2 · 10⁻³⁶ > 10⁻³⁶` (the constant of Theorem 1.1).
-/

public section

namespace MetricTSP

open Finset

/-! ### Total variation perturbation bounds -/

/-- If `|f T| ≤ B` on the union of the supports of `μ` and `ν`, then
`|E_ν[f] - E_μ[f]| ≤ B * Σ_T |ν(T) - μ(T)|`. -/
theorem abs_expect_sub_le {ι : Type*} [Fintype ι]
    (μ ν f : Finset ι → ℝ) {B : ℝ}
    (hf : ∀ T, μ T ≠ 0 ∨ ν T ≠ 0 → |f T| ≤ B) :
    |expect ν f - expect μ f| ≤ B * ∑ T, |ν T - μ T| := by
  have hsub : expect ν f - expect μ f = ∑ T, (ν T - μ T) * f T := by
    unfold expect
    rw [← sum_sub_distrib]
    exact sum_congr rfl fun T _ => by ring
  rw [hsub]
  calc |∑ T, (ν T - μ T) * f T|
      ≤ ∑ T, |(ν T - μ T) * f T| := abs_sum_le_sum_abs _ _
    _ = ∑ T, |ν T - μ T| * |f T| := sum_congr rfl fun T _ => abs_mul _ _
    _ ≤ ∑ T, |ν T - μ T| * B := by
        refine sum_le_sum fun T _ => ?_
        by_cases h0 : μ T = 0 ∧ ν T = 0
        · simp [h0.1, h0.2]
        · have hne : μ T ≠ 0 ∨ ν T ≠ 0 := by tauto
          exact mul_le_mul_of_nonneg_left (hf T hne) (abs_nonneg _)
    _ = B * ∑ T, |ν T - μ T| := by
        rw [mul_sum]
        exact sum_congr rfl fun T _ => mul_comm _ _

/-- The nonnegative form used in the proof of Theorem 1.1 (`overview.tex:82`):
if `0 ≤ f T ≤ B` on the union of the supports of `μ` and `ν`, then
`E_ν[f] ≤ E_μ[f] + B * Σ_T |ν(T) - μ(T)|`. -/
theorem expect_le_expect_add_of_nonneg {ι : Type*} [Fintype ι]
    (μ ν f : Finset ι → ℝ) {B : ℝ}
    (hf0 : ∀ T, μ T ≠ 0 ∨ ν T ≠ 0 → 0 ≤ f T)
    (hfB : ∀ T, μ T ≠ 0 ∨ ν T ≠ 0 → f T ≤ B) :
    expect ν f ≤ expect μ f + B * ∑ T, |ν T - μ T| := by
  have hbound : ∀ T, μ T ≠ 0 ∨ ν T ≠ 0 → |f T| ≤ B := fun T h => by
    rw [abs_of_nonneg (hf0 T h)]
    exact hfB T h
  have habs := abs_expect_sub_le μ ν f hbound
  linarith [(le_abs_self (expect ν f - expect μ f)).trans habs]

/-! ### Tree cost bound from approximate marginals -/

/-- If `ν` is supported on subsets of `E`, costs are nonnegative on `E`, and
`P_ν[e ∈ T] ≤ (1 + δ) x_e` for every `e ∈ E`, then
`E_ν[c(T)] ≤ (1 + δ) * Σ_{e ∈ E} c_e x_e` (`overview.tex:85`). -/
theorem expect_tree_cost_le_of_marginals {V : Type*} [Fintype V] [DecidableEq V]
    {E : Finset (Sym2 V)} {ν : Finset (Sym2 V) → ℝ} {x c : Sym2 V → ℝ} {δ : ℝ}
    (hsupp : IsSupportedOn ν E) (hc : ∀ e ∈ E, 0 ≤ c e)
    (hmarg : ∀ e ∈ E, marginal ν e ≤ (1 + δ) * x e) :
    expect ν (fun T => ∑ e ∈ T, c e) ≤ (1 + δ) * ∑ e ∈ E, c e * x e := by
  rw [expect_cost_eq_sum_marginal hsupp c]
  calc ∑ e ∈ E, c e * marginal ν e
      ≤ ∑ e ∈ E, c e * ((1 + δ) * x e) :=
        sum_le_sum fun e he => mul_le_mul_of_nonneg_left (hmarg e he) (hc e he)
    _ = (1 + δ) * ∑ e ∈ E, c e * x e := by
        rw [mul_sum]
        exact sum_congr rfl fun e _ => by ring

/-! ### Combined expected tour cost bound -/

private theorem minMatchingCost_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    {c : Sym2 V → ℝ} (hc : ∀ e, 0 ≤ c e) (O : Finset V) :
    0 ≤ minMatchingCost c O := by
  unfold minMatchingCost
  split_ifs with hne
  · exact le_inf' hne _ fun M _ => sum_nonneg fun e _ => hc e
  · exact le_rfl

/-- **Expected cost of `T ∪ M` under any spanning tree distribution `ν`** (`overview.tex:78-85`):
if `Σ_T |ν(T) - μ(T)| ≤ q` and `E_ν[c(T)] ≤ lpCost c x0 + δ · OPT`, then
`E_ν[c(T) + minMatchingCost c (oddVertices T)] ≤ (3/2 - ε_P β / 6 + q / 2 + δ) OPT`,
using Theorem 3.1 (`h31`), Proposition 2.3 (`h23`), `MatchingLeOJoin_Statement` (`hMJ`),
and `MatchingLeHalfCycle_Statement` (`hMH`). -/
theorem expected_tour_cost_le
    (h31 : Theorem_3_1_Statement)
    (h23 : Proposition_2_3_Statement)
    (hMJ : MatchingLeOJoin_Statement)
    (hMH : MatchingLeHalfCycle_Statement)
    {V : Type} [Fintype V] [DecidableEq V]
    {x0 c : Sym2 V → ℝ} {u₀ v₀ : V} {Estar : Finset (Sym2 V)}
    {μ ν : Finset (Sym2 V) → ℝ} {q δ : ℝ}
    (hx0 : IsHeldKarpFeasible x0) (hne : u₀ ≠ v₀) (he0 : x0 s(u₀, v₀) = 1)
    (hEstar : IsHamiltonianCycle Estar) (he0_star : s(u₀, v₀) ∈ Estar)
    (hμ : IsMaxEntropyDist (supportEdges x0 \ {s(u₀, v₀)}) x0 μ)
    (hν : IsSpanningTreeDist (supportEdges x0 \ {s(u₀, v₀)}) ν)
    (hc : IsMetricCost c) (hc0 : c s(u₀, v₀) = 0)
    (hlp_le : lpCost c x0 ≤ ∑ e ∈ Estar, c e)
    (htv : ∑ T, |ν T - μ T| ≤ q)
    (htree : expect ν (fun T => ∑ e ∈ T, c e) ≤ lpCost c x0 + δ * ∑ e ∈ Estar, c e) :
    expect ν (fun T => (∑ e ∈ T, c e) + minMatchingCost c (oddVertices T)) ≤
      (3 / 2 - epsP * betaMain / 6 + q / 2 + δ) * ∑ e ∈ Estar, c e := by
  set OPT : ℝ := ∑ e ∈ Estar, c e
  have hOPT_nn : 0 ≤ OPT := sum_nonneg fun e _ => hc.1 e
  have hmatch_μ : expect μ (fun T => minMatchingCost c (oddVertices T)) ≤
      (1 / 2 - epsP * betaMain / 6) * OPT :=
    expected_matching_le_of_theorem_3_1 h31 h23 hMJ hx0 hne he0 hEstar he0_star hμ hc hc0 hlp_le
  have hmatch_le_half : ∀ T, μ T ≠ 0 ∨ ν T ≠ 0 →
      minMatchingCost c (oddVertices T) ≤ OPT / 2 := by
    intro T hT
    have hTE : T ⊆ supportEdges x0 \ {s(u₀, v₀)} := by
      rcases hT with hμT | hνT
      · exact (hμ.1.2 T hμT).1
      · exact (hν.2 T hνT).1
    have hT_sub : T ⊆ completeEdges V :=
      Subset.trans hTE (Subset.trans sdiff_subset (supportEdges_subset_completeEdges x0))
    have hO_even : Even (oddVertices T).card := even_card_oddVertices hT_sub
    exact hMH V c (oddVertices T) Estar hc hO_even hEstar
  have hmatch_ν : expect ν (fun T => minMatchingCost c (oddVertices T)) ≤
      expect μ (fun T => minMatchingCost c (oddVertices T)) + (OPT / 2) * ∑ T, |ν T - μ T| :=
    expect_le_expect_add_of_nonneg μ ν (fun T => minMatchingCost c (oddVertices T))
      (fun T _ => minMatchingCost_nonneg hc.1 (oddVertices T)) hmatch_le_half
  have htv_mul : (OPT / 2) * ∑ T, |ν T - μ T| ≤ (OPT / 2) * q :=
    mul_le_mul_of_nonneg_left htv (by linarith)
  have hadd : expect ν (fun T => (∑ e ∈ T, c e) + minMatchingCost c (oddVertices T)) =
      expect ν (fun T => ∑ e ∈ T, c e) + expect ν (fun T => minMatchingCost c (oddVertices T)) := by
    unfold expect
    rw [← sum_add_distrib]
    exact sum_congr rfl fun T _ => by ring
  rw [hadd]
  linarith

/-! ### Exact numerical constants (`final_constant`, `expected_tour_cost_le_final`) -/

/-- **Numerical constants for Theorem 1.1** (`overview.tex:82-85`):
with `ε_P = 3.12 · 10⁻¹⁶`, `η = ε_P / 1308`, and `β = η / 4.1`,
`ε_P β / 6 = (3.12 · 10⁻¹⁶)² / 32176.8 ≈ 3.025 · 10⁻³⁶ ≥ 3 · 10⁻³⁶`.
Consequently, for `q ≤ 10⁻³⁶` and `δ ≤ 5 · 10⁻³⁷`, the approximation factor is at most
`3/2 - 2 · 10⁻³⁶`, with `2 · 10⁻³⁶ > 10⁻³⁶` (the constant claimed in Theorem 1.1).

Departure from the paper: in `overview.tex:82-85` the paper writes `q ≤ ε_P β / 100` and concludes
`3/2 - 3 · 10⁻³⁶`. With the rounded `ε_P = 3.12 · 10⁻¹⁶`, `(1/6 - 1/200) ε_P β ≈ 2.935 · 10⁻³⁶`
(and `(1/6 - 1/100) ε_P β ≈ 2.844 · 10⁻³⁶` with the paper's unhalved `ε_P β / 100` term), both
below `3 · 10⁻³⁶`. Here we prove the bound `3/2 - 2 · 10⁻³⁶ < 3/2 - 10⁻³⁶`. See
`corrections/paper.md`, "Theorem 1.1, the final constant". -/
theorem final_constant :
    3 / 10 ^ 36 ≤ epsP * betaMain / 6 ∧
    (∀ q δ : ℝ, q ≤ 1 / 10 ^ 36 → δ ≤ 5 / 10 ^ 37 →
      3 / 2 - epsP * betaMain / 6 + q / 2 + δ ≤ 3 / 2 - 2 / 10 ^ 36) ∧
    (1 : ℝ) / 10 ^ 36 < 2 / 10 ^ 36 := by
  have h1 : (3 : ℝ) / 10 ^ 36 ≤ epsP * betaMain / 6 := by
    unfold betaMain etaMain epsP
    norm_num
  refine ⟨h1, fun q δ hq hδ => by linarith, by norm_num⟩

/-- **Combined expected tour cost bound with explicit final constant** (`overview.tex:42-85`):
for `q ≤ 10⁻³⁶` and `δ ≤ 5 · 10⁻³⁷`,
`E_ν[c(T) + minMatchingCost c (oddVertices T)] ≤ (3/2 - 2 · 10⁻³⁶) OPT`,
where `2 · 10⁻³⁶ > 10⁻³⁶`. See `corrections/paper.md`, "Theorem 1.1, the final constant". -/
theorem expected_tour_cost_le_final
    (h31 : Theorem_3_1_Statement)
    (h23 : Proposition_2_3_Statement)
    (hMJ : MatchingLeOJoin_Statement)
    (hMH : MatchingLeHalfCycle_Statement)
    {V : Type} [Fintype V] [DecidableEq V]
    {x0 c : Sym2 V → ℝ} {u₀ v₀ : V} {Estar : Finset (Sym2 V)}
    {μ ν : Finset (Sym2 V) → ℝ} {q δ : ℝ}
    (hx0 : IsHeldKarpFeasible x0) (hne : u₀ ≠ v₀) (he0 : x0 s(u₀, v₀) = 1)
    (hEstar : IsHamiltonianCycle Estar) (he0_star : s(u₀, v₀) ∈ Estar)
    (hμ : IsMaxEntropyDist (supportEdges x0 \ {s(u₀, v₀)}) x0 μ)
    (hν : IsSpanningTreeDist (supportEdges x0 \ {s(u₀, v₀)}) ν)
    (hc : IsMetricCost c) (hc0 : c s(u₀, v₀) = 0)
    (hlp_le : lpCost c x0 ≤ ∑ e ∈ Estar, c e)
    (htv : ∑ T, |ν T - μ T| ≤ q)
    (htree : expect ν (fun T => ∑ e ∈ T, c e) ≤ lpCost c x0 + δ * ∑ e ∈ Estar, c e)
    (hq : q ≤ 1 / 10 ^ 36) (hδ : δ ≤ 5 / 10 ^ 37) :
    expect ν (fun T => (∑ e ∈ T, c e) + minMatchingCost c (oddVertices T)) ≤
      (3 / 2 - 2 / 10 ^ 36) * ∑ e ∈ Estar, c e := by
  have hbase := expected_tour_cost_le h31 h23 hMJ hMH hx0 hne he0 hEstar he0_star hμ hν
    hc hc0 hlp_le htv htree
  have hconst := final_constant.2.1 q δ hq hδ
  have hOPT_nn : 0 ≤ ∑ e ∈ Estar, c e := sum_nonneg fun e _ => hc.1 e
  exact le_trans hbase (mul_le_mul_of_nonneg_right hconst hOPT_nn)

end MetricTSP
