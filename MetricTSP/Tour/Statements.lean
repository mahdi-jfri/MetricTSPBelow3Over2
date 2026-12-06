module

public import MetricTSP.Basic.Tours

/-!
# Statements about matchings in a metric

Two facts that the proof of Theorem 1.1 (Section 3) uses about the minimum cost matching on the
odd degree vertices of the tree, stated as `Prop`s so that the proof can take them as
hypotheses while their proofs are written (in `MetricTSP/Tour/`):

* `MatchingLeOJoin_Statement`: for metric costs, a minimum cost perfect matching on `O` costs at
  most any `O`-join. The proof of Theorem 1.1 bounds the cost of a feasible solution of the
  `O`-join linear program; with Proposition 2.3 this bounds the cost of an `O`-join, and so of the
  matching.
* `MatchingLeHalfCycle_Statement`: for metric costs and a set `O` of even size, a minimum cost
  perfect matching on `O` costs at most half of every Hamiltonian cycle (Section 3, proof of
  Theorem 1.1: "for any spanning tree the cost of the minimum cost matching on odd degree
  vertices is at most `OPT/2`").
-/

@[expose] public section

namespace MetricTSP

open Finset

/-- For metric costs `c`, a minimum cost perfect matching on `O` costs at most `c(J)` for every
`O`-join `J` of the complete graph. -/
def MatchingLeOJoin_Statement : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (c : Sym2 V → ℝ) (O : Finset V)
    (J : Finset (Sym2 V)),
    IsMetricCost c → IsOJoin (completeEdges V) O J → minMatchingCost c O ≤ ∑ e ∈ J, c e

/-- For metric costs `c` and a set `O` with an even number of vertices, a minimum cost perfect
matching on `O` costs at most half of the cost of every Hamiltonian cycle. -/
def MatchingLeHalfCycle_Statement : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (c : Sym2 V → ℝ) (O : Finset V)
    (Estar : Finset (Sym2 V)),
    IsMetricCost c → Even O.card → IsHamiltonianCycle Estar →
      minMatchingCost c O ≤ (∑ e ∈ Estar, c e) / 2

end MetricTSP
