module

public import Mathlib.Data.Sym.Sym2
public import Mathlib.Data.Finset.Sym
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic

/-!
# Graphs, cuts and the graphs `G = (V, E, x)` (Section 2.1)

The notation of Section 2.1 of the paper. Vertices form a finite type `V`. An edge is an
unordered pair `Sym2 V`, and a graph is given by its set of edges `E : Finset (Sym2 V)`, whose
edges are not loops. A weight function `x : E → ℝ` is a function `x : Sym2 V → ℝ`, of which
only the values on `E` matter, and the paper's `x(A) = Σ_{e ∈ A} x_e` is written
`∑ e ∈ A, x e`.

* `edgesIn E S` is `E(S)`, the edges with both ends in `S`;
* `cut E S` is `δ(S)`, the edges with exactly one end in `S`;
* `edgesBetween E A B` is `E(A, B)`, the edges with one end in `A` and the other in `B`;
* `Crosses A B`: the sets `A ∩ B`, `A ∖ B`, `B ∖ A` and the complement of `A ∪ B` are nonempty;
* `WeightedGraph V` is `G = (V, E, x)`: a graph with special vertices `u₀, v₀` and weights
  `x ≥ 0` such that `x(δ(S)) ≥ 2` for every `S ⊊ V` with `u₀, v₀ ∉ S`;
* `IsNearMinCut E x η S`: `S` is an `η`-near min cut with respect to `x`, that is
  `x(δ(S)) ≤ 2 + η`.

The paper adds a convention: "Unless otherwise specified, in any statement about a cut
`(S, S̄)` in `G`, we assume `u₀, v₀ ∉ S`." Here this assumption is never part of a definition:
each statement that needs it has it as a hypothesis.
-/

@[expose] public section

namespace MetricTSP

open Finset

variable {V : Type*} [DecidableEq V]

/-- `E(S) = {(u, v) ∈ E : u, v ∈ S}`, the edges of `E` with both ends in `S` (Section 2.1). -/
def edgesIn (E : Finset (Sym2 V)) (S : Finset V) : Finset (Sym2 V) :=
  E.filter fun e =>
    Sym2.lift ⟨fun u v => decide (u ∈ S) && decide (v ∈ S), fun _ _ => Bool.and_comm _ _⟩ e

/-- `δ(S) = {(u, v) ∈ E : |{u, v} ∩ S| = 1}`, the edges of `E` that leave `S` (Section 2.1).
Edges are not loops, so this says that one end is in `S` and the other is not. -/
def cut (E : Finset (Sym2 V)) (S : Finset V) : Finset (Sym2 V) :=
  E.filter fun e =>
    Sym2.lift ⟨fun u v => decide (u ∈ S) != decide (v ∈ S), fun a b => by
      simp only; cases decide (a ∈ S) <;> cases decide (b ∈ S) <;> rfl⟩ e

/-- `E(A, B) = {(u, v) ∈ E : u ∈ A, v ∈ B}` for disjoint sets of vertices `A` and `B`
(Section 2.1). -/
def edgesBetween (E : Finset (Sym2 V)) (A B : Finset V) : Finset (Sym2 V) :=
  E.filter fun e =>
    Sym2.lift ⟨fun u v => (decide (u ∈ A) && decide (v ∈ B)) || (decide (v ∈ A) && decide (u ∈ B)),
      fun _ _ => Bool.or_comm _ _⟩ e

/-- `A` crosses `B` (Section 2.1): the sets `A ∩ B`, `A ∖ B`, `B ∖ A` and `V ∖ (A ∪ B)` are all
nonempty. -/
def Crosses [Fintype V] (A B : Finset V) : Prop :=
  (A ∩ B).Nonempty ∧ (A \ B).Nonempty ∧ (B \ A).Nonempty ∧ (A ∪ B)ᶜ.Nonempty

/-- `G = (V, E, x)` (Section 2.1): an undirected graph with edge set `E`, special vertices `u₀`
and `v₀`, and a weight function `x : E → ℝ≥0` such that `x(δ(S)) ≥ 2` for all `S ⊊ V` with
`u₀, v₀ ∉ S`.

The paper's condition ranges over all `S ⊊ V`; for `S = ∅` it would read `0 ≥ 2`, so it is meant
for nonempty `S`, as here. -/
structure WeightedGraph (V : Type*) [Fintype V] [DecidableEq V] where
  /-- The edges. -/
  E : Finset (Sym2 V)
  /-- The weights; only the values on `E` matter. -/
  x : Sym2 V → ℝ
  /-- The special vertex `u₀`. -/
  u₀ : V
  /-- The special vertex `v₀`. -/
  v₀ : V
  /-- Edges are not loops. -/
  not_isDiag : ∀ e ∈ E, ¬ e.IsDiag
  /-- The weights are nonnegative. -/
  x_nonneg : ∀ e ∈ E, 0 ≤ x e
  /-- Every cut that separates neither `u₀` nor `v₀` from the rest has weight at least `2`. -/
  two_le_cut : ∀ S : Finset V, S.Nonempty → S ≠ univ → u₀ ∉ S → v₀ ∉ S →
    2 ≤ ∑ e ∈ cut E S, x e

/-- `S` is an `η`-near min cut with respect to `x` (Section 2.1): `x(δ(S)) ≤ 2 + η`. -/
def IsNearMinCut (E : Finset (Sym2 V)) (x : Sym2 V → ℝ) (η : ℝ) (S : Finset V) : Prop :=
  ∑ e ∈ cut E S, x e ≤ 2 + η

/-! ### Basic facts -/

theorem mem_edgesIn {E : Finset (Sym2 V)} {S : Finset V} {u v : V} :
    s(u, v) ∈ edgesIn E S ↔ s(u, v) ∈ E ∧ u ∈ S ∧ v ∈ S := by
  simp [edgesIn]

theorem mem_cut {E : Finset (Sym2 V)} {S : Finset V} {u v : V} :
    s(u, v) ∈ cut E S ↔ s(u, v) ∈ E ∧ ((u ∈ S ∧ v ∉ S) ∨ (v ∈ S ∧ u ∉ S)) := by
  by_cases hu : u ∈ S <;> by_cases hv : v ∈ S <;> simp [cut, hu, hv]

theorem mem_edgesBetween {E : Finset (Sym2 V)} {A B : Finset V} {u v : V} :
    s(u, v) ∈ edgesBetween E A B ↔ s(u, v) ∈ E ∧ ((u ∈ A ∧ v ∈ B) ∨ (v ∈ A ∧ u ∈ B)) := by
  simp [edgesBetween]

theorem edgesIn_subset (E : Finset (Sym2 V)) (S : Finset V) : edgesIn E S ⊆ E :=
  filter_subset _ _

theorem cut_subset (E : Finset (Sym2 V)) (S : Finset V) : cut E S ⊆ E :=
  filter_subset _ _

theorem edgesBetween_subset (E : Finset (Sym2 V)) (A B : Finset V) :
    edgesBetween E A B ⊆ E :=
  filter_subset _ _

/-- `δ(S) = δ(V ∖ S)`. -/
theorem cut_compl [Fintype V] (E : Finset (Sym2 V)) (S : Finset V) : cut E Sᶜ = cut E S := by
  ext e
  induction e using Sym2.ind with
  | _ u v => simp only [mem_cut, mem_compl, not_not]; tauto

end MetricTSP
