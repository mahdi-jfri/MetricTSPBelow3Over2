module

public import MetricTSP.Basic.Graph
public import MetricTSP.Basic.Measures
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Distributions of spanning trees (Sections 1.1 and 2.4)

* `IsSpanningTree E T`: `T ⊆ E` is a spanning tree of `G = (V, E)`.
* `IsSpanningTreeDist E μ`: `μ` is a probability distribution on the spanning trees of `G`.
* `HasMarginals μ E x`: `P_μ[e ∈ T] = x_e` for every `e ∈ E`.
* `lambdaUniform E λ` and `IsLambdaUniform E μ`: the `λ`-uniform distribution of Section 1.1,
  `P[T] = Π_{e ∈ T} λ_e / Σ_{T'} Π_{e ∈ T'} λ_e` over the spanning trees of `G`, for
  `λ : E → ℝ≥0`.
* `entropy μ` and `IsMaxEntropyDist E x μ`: the maximum entropy distribution with marginals `x`
  (Section 1.1 and Theorem 3.1): among the distributions of spanning trees with marginals `x`,
  one of largest entropy.
* `IsTreeOn E S T`: the event "`S` is a tree" of Section 2.4, `|E(S) ∩ T| = |S| - 1`.
-/

@[expose] public section

namespace MetricTSP

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- `T` is a spanning tree of `G = (V, E)`: `T ⊆ E`, and the graph on `V` with edges `T` is a
tree. -/
def IsSpanningTree (E T : Finset (Sym2 V)) : Prop :=
  T ⊆ E ∧ (SimpleGraph.fromEdgeSet (T : Set (Sym2 V))).IsTree

open Classical in
/-- The spanning trees of `G = (V, E)`. -/
noncomputable def spanningTrees (E : Finset (Sym2 V)) : Finset (Finset (Sym2 V)) :=
  E.powerset.filter (IsSpanningTree E)

/-- `μ` is a distribution of spanning trees of `G = (V, E)`: a probability measure on `2^E`
that gives positive probability only to spanning trees. -/
def IsSpanningTreeDist (E : Finset (Sym2 V)) (μ : Finset (Sym2 V) → ℝ) : Prop :=
  IsProbMeasure μ ∧ ∀ T, μ T ≠ 0 → IsSpanningTree E T

/-- `μ` has marginals `x` on `E`: `P_μ[e ∈ T] = x_e` for every `e ∈ E`. -/
def HasMarginals (μ : Finset (Sym2 V) → ℝ) (E : Finset (Sym2 V)) (x : Sym2 V → ℝ) : Prop :=
  ∀ e ∈ E, marginal μ e = x e

/-- The weight `λ^T = Π_{e ∈ T} λ_e` of a set of edges. -/
def treeWeight (lam : Sym2 V → ℝ) (T : Finset (Sym2 V)) : ℝ :=
  ∏ e ∈ T, lam e

open Classical in
/-- The `λ`-uniform distribution `μ_λ` over the spanning trees of `G = (V, E)` (Section 1.1):
`P[T] = Π_{e ∈ T} λ_e / Σ_{T'} Π_{e ∈ T'} λ_e` for every spanning tree `T`, and `0` for the other
sets. It is a distribution when the denominator is positive. -/
noncomputable def lambdaUniform (E : Finset (Sym2 V)) (lam : Sym2 V → ℝ) :
    Finset (Sym2 V) → ℝ :=
  fun T => if IsSpanningTree E T then
    treeWeight lam T / ∑ T' ∈ spanningTrees E, treeWeight lam T' else 0

/-- `μ` is a `λ`-uniform spanning tree distribution of `G = (V, E)` for some `λ : E → ℝ≥0` whose
normalizing sum is positive. -/
def IsLambdaUniform (E : Finset (Sym2 V)) (μ : Finset (Sym2 V) → ℝ) : Prop :=
  ∃ lam : Sym2 V → ℝ, (∀ e ∈ E, 0 ≤ lam e) ∧
    0 < ∑ T' ∈ spanningTrees E, treeWeight lam T' ∧ μ = lambdaUniform E lam

/-- The entropy `-Σ_T μ(T) log μ(T)` of `μ` (with `0 log 0 = 0`). -/
noncomputable def entropy {ι : Type*} [Fintype ι] (μ : Finset ι → ℝ) : ℝ :=
  -∑ S, μ S * Real.log (μ S)

/-- `μ` is a maximum entropy distribution with marginals `x` (Section 1.1, Theorem 3.1): a
distribution of spanning trees of `G = (V, E)` with marginals `x` whose entropy is at least that
of every other distribution of spanning trees with marginals `x`. -/
def IsMaxEntropyDist (E : Finset (Sym2 V)) (x : Sym2 V → ℝ) (μ : Finset (Sym2 V) → ℝ) : Prop :=
  IsSpanningTreeDist E μ ∧ HasMarginals μ E x ∧
    ∀ ν, IsSpanningTreeDist E ν → HasMarginals ν E x → entropy ν ≤ entropy μ

/-- The event "`S` is a tree" (Section 2.4): `|E(S) ∩ T| = |S| - 1`. -/
def IsTreeOn (E : Finset (Sym2 V)) (S : Finset V) (T : Finset (Sym2 V)) : Prop :=
  (edgesIn E S ∩ T).card = S.card - 1

end MetricTSP
