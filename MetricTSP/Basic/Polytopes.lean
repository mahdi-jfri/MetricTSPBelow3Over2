module

public import MetricTSP.Basic.Graph
public import Mathlib.Algebra.Order.Ring.Unbundled.Rat
public import Mathlib.Algebra.Group.Nat.Even

/-!
# The Held–Karp relaxation, the spanning tree polytope and the `O`-join polytope

The linear programs of Sections 1.1 and 2.2 of the paper.

* `completeEdges V`: the edges `{u, v}`, `u ≠ v`, of the complete graph on `V`.
* `IsHeldKarpFeasible x` and `IsHeldKarpOptimal c x`: the Held–Karp relaxation of
  Section 1.1 (`eq:tsplp`), over the complete graph, and its optimal solutions. `lpCost c x` is
  its objective `Σ_{u,v} x_{(u,v)} c(u,v)`, and `supportEdges x` the support of `x`.
* `InSpanningTreePolytope E z`: the description (2) (`eq:spanningtreelp`) of the spanning tree
  polytope of `G = (V, E)` [Edm70].
* `IsOJoin E O J` and `IsOJoinFeasible E O y`: an `O`-join of `G = (V, E)`, and a feasible
  solution of the `O`-join linear program (3) (`eq:tjoinlp`) of Proposition 2.3.
* `Satisfies E T y S`: Definition 2.4 (`def:satisfiedcuts`), `y` satisfies the cut `S` for the
  tree `T`.

The paper writes its constraints "for all `S ⊊ V`" (Held–Karp) and "for all `S ⊆ V`" (spanning
tree polytope). For `S = ∅` they would read `0 ≥ 2` and `0 ≤ -1`, so they are meant for nonempty
`S`, as here. A vector of the Held–Karp relaxation is indexed by the pairs `{u, v}` with `u ≠ v`;
here it is a function on `Sym2 V` that vanishes on the loops `{v, v}`.
-/

@[expose] public section

namespace MetricTSP

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The edges `{u, v}` with `u ≠ v` of the complete graph on `V`. -/
def completeEdges (V : Type*) [Fintype V] [DecidableEq V] : Finset (Sym2 V) :=
  univ.filter fun e => ¬ e.IsDiag

/-- A feasible solution of the Held–Karp relaxation (Section 1.1, `eq:tsplp`):
`Σ_u x_{(u,v)} = 2` for every `v`, `Σ_{u ∈ S, v ∉ S} x_{(u,v)} ≥ 2` for every nonempty
`S ⊊ V`, and `x ≥ 0`. The vector `x` lives on the pairs `u ≠ v`, so it vanishes on loops. -/
def IsHeldKarpFeasible (x : Sym2 V → ℝ) : Prop :=
  (∀ v : V, ∑ e ∈ cut (completeEdges V) {v}, x e = 2) ∧
  (∀ S : Finset V, S.Nonempty → S ≠ univ → 2 ≤ ∑ e ∈ cut (completeEdges V) S, x e) ∧
  (∀ e, 0 ≤ x e) ∧
  (∀ e : Sym2 V, e.IsDiag → x e = 0)

/-- The objective `Σ_{u,v} x_{(u,v)} c(u,v)` of the Held–Karp relaxation, a sum over the pairs
`{u, v}` with `u ≠ v`. -/
def lpCost (c x : Sym2 V → ℝ) : ℝ :=
  ∑ e ∈ completeEdges V, x e * c e

/-- `x` is an optimal solution of the Held–Karp relaxation for the costs `c`. -/
def IsHeldKarpOptimal (c x : Sym2 V → ℝ) : Prop :=
  IsHeldKarpFeasible x ∧ ∀ y, IsHeldKarpFeasible y → lpCost c x ≤ lpCost c y

/-- The support `{e : x_e ≠ 0}` of `x` in the complete graph on `V`. -/
noncomputable def supportEdges (x : Sym2 V → ℝ) : Finset (Sym2 V) :=
  (completeEdges V).filter fun e => x e ≠ 0

/-- `z` lies in the spanning tree polytope of `G = (V, E)` (Section 2.2, `eq:spanningtreelp`):
`z(E) = |V| - 1`, `z(E(S)) ≤ |S| - 1` for every nonempty `S ⊆ V`, and `z_e ≥ 0` for `e ∈ E`. -/
def InSpanningTreePolytope (E : Finset (Sym2 V)) (z : Sym2 V → ℝ) : Prop :=
  ∑ e ∈ E, z e = (Fintype.card V : ℝ) - 1 ∧
  (∀ S : Finset V, S.Nonempty → ∑ e ∈ edgesIn E S, z e ≤ (S.card : ℝ) - 1) ∧
  ∀ e ∈ E, 0 ≤ z e

/-- The degree of `v` in the edge set `J`: the number of edges of `J` at `v`. -/
def degreeIn (J : Finset (Sym2 V)) (v : V) : ℕ :=
  (J.filter fun e => v ∈ e).card

/-- An `O`-join of `G = (V, E)`: a set `J ⊆ E` whose odd-degree vertices are exactly the
vertices of `O` (Proposition 2.3). -/
def IsOJoin (E : Finset (Sym2 V)) (O : Finset V) (J : Finset (Sym2 V)) : Prop :=
  J ⊆ E ∧ ∀ v : V, Odd (degreeIn J v) ↔ v ∈ O

/-- A feasible solution of the `O`-join linear program (3) (`eq:tjoinlp`, Proposition 2.3):
`y(δ(S)) ≥ 1` for every `S ⊆ V` with `|S ∩ O|` odd, and `y_e ≥ 0` for `e ∈ E`. -/
def IsOJoinFeasible (E : Finset (Sym2 V)) (O : Finset V) (y : Sym2 V → ℝ) : Prop :=
  (∀ S : Finset V, Odd (S ∩ O).card → 1 ≤ ∑ e ∈ cut E S, y e) ∧ ∀ e ∈ E, 0 ≤ y e

/-- Definition 2.4 (`def:satisfiedcuts`): for a spanning tree `T`, the vector `y` satisfies the
cut `S` if `δ(S)_T = |δ(S) ∩ T|` is even or `y(δ(S)) ≥ 1`. The paper defines this for sets
`S` with `u₀, v₀ ∉ S`; statements that use it carry that hypothesis. -/
def Satisfies (E T : Finset (Sym2 V)) (y : Sym2 V → ℝ) (S : Finset V) : Prop :=
  Even (cut E S ∩ T).card ∨ 1 ≤ ∑ e ∈ cut E S, y e

end MetricTSP
