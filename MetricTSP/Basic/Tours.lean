module

public import MetricTSP.Basic.Polytopes
public import Mathlib.Logic.Equiv.Fin.Rotate

/-!
# Metric costs, Hamiltonian cycles and matchings (Sections 1, 1.1 and 3)

* `IsMetricCost c`: costs `c : Sym2 V → ℝ` that are nonnegative and satisfy the triangle
  inequality (Section 1).
* `cycleEdges σ` and `IsHamiltonianCycle E*`: the edges of the cycle that visits the vertices in
  the order `σ 0, σ 1, …, σ (n - 1)` and returns to `σ 0`, and the edge sets of Hamiltonian
  cycles. `OPT` of the paper is a Hamiltonian cycle of least cost, with edge set `E*`.
* `oddVertices T`: the vertices of odd degree in `T` (Algorithm 1, "the odd degree vertices of
  `T`").
* `IsPerfectMatchingOn O M`, `perfectMatchings O` and `minMatchingCost c O`: perfect matchings
  of the complete graph on `O`, and the least cost of one (Algorithm 1, "the minimum cost
  matching on odd degree vertices of `T`"). If there is none (`|O|` odd), `minMatchingCost c O`
  is `0`.
-/

@[expose] public section

namespace MetricTSP

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Costs on the pairs of vertices are metric: nonnegative, and `c(u, w) ≤ c(u, v) + c(v, w)`
for all `u, v, w` (Section 1). -/
def IsMetricCost (c : Sym2 V → ℝ) : Prop :=
  (∀ e, 0 ≤ c e) ∧ ∀ u v w : V, c s(u, w) ≤ c s(u, v) + c s(v, w)

/-- The edges `{σ i, σ (i + 1)}` (indices mod `n`) of the cycle that visits the vertices in the
order `σ 0, σ 1, …, σ (n - 1)` and returns to `σ 0`. -/
def cycleEdges {n : ℕ} (σ : Fin n ≃ V) : Finset (Sym2 V) :=
  univ.image fun i => s(σ i, σ (finRotate n i))

/-- `E*` is the edge set of a Hamiltonian cycle of the complete graph on `V`: there are at least
three vertices, and `E*` is the set of edges of the cycle through all vertices in some order. -/
def IsHamiltonianCycle (Estar : Finset (Sym2 V)) : Prop :=
  3 ≤ Fintype.card V ∧ ∃ σ : Fin (Fintype.card V) ≃ V, Estar = cycleEdges σ

/-- The vertices of odd degree in the edge set `T`. -/
def oddVertices (T : Finset (Sym2 V)) : Finset V :=
  univ.filter fun v => Odd (degreeIn T v)

/-- `M` is a perfect matching on the vertex set `O`: every edge of `M` joins two distinct
vertices of `O`, and every vertex of `O` lies in exactly one edge of `M`. -/
def IsPerfectMatchingOn (O : Finset V) (M : Finset (Sym2 V)) : Prop :=
  (∀ e ∈ M, ¬ e.IsDiag ∧ ∀ v ∈ e, v ∈ O) ∧ ∀ v ∈ O, degreeIn M v = 1

open Classical in
/-- The perfect matchings on `O` (as sets of edges of the complete graph on `V`). -/
noncomputable def perfectMatchings (O : Finset V) : Finset (Finset (Sym2 V)) :=
  (completeEdges V).powerset.filter (IsPerfectMatchingOn O)

/-- The least cost `Σ_{e ∈ M} c_e` of a perfect matching `M` on `O`, and `0` if `O` has none. -/
noncomputable def minMatchingCost (c : Sym2 V → ℝ) (O : Finset V) : ℝ :=
  if h : (perfectMatchings O).Nonempty then (perfectMatchings O).inf' h fun M => ∑ e ∈ M, c e
  else 0

end MetricTSP
