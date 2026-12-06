module

public import Papers.arxiv_2002_10627.Blossom.Defs
public import Mathlib.Data.Sym.Sym2
public import Mathlib.Data.Finset.Dedup

/-!
# Minimum-cost perfect matching for Algorithm 1

This file defines the matching step of Algorithm 1 (Section 1.1 of Karlin–Klein–Oveis Gharan,
arXiv:2007.01409v6), which computes a minimum-cost perfect matching `M` on the set `O` of odd-degree
vertices of the sampled spanning tree `T`.

The solver uses Edmonds' primal-dual weighted blossom algorithm (`edmondsFinalState`) from the
package `arxiv-2002-10627`.

## Main definitions

* `MetricTSP.minMatchingInst`: builds a `MinWeightPMInst` from a TSP instance list `inst` and a
  filtered vertex list `verts`, with off-diagonal entry `(i, j)` set to
  `some (min c(u, v) c(v, u))`, diagonal entries set to `none`, and budget `inst.sum`.
* `MetricTSP.extractMatchedPairs`: reads a symmetric `mate` table back into a list of matched city
  pairs `(u, v)`, keeping each undirected edge once (`i < j`).
* `MetricTSP.minMatching`: given an instance list `inst` (`n`, then costs row by row) and a vertex
  list `O`, returns the list of matched city pairs `(u, v)` (returning `[]` if
  `inst.length ≠ n * n + 1`, and ignoring entries of `O` that are not `< n`).
* `MetricTSP.matchingEdges`: interprets a list of vertex pairs as a `Finset (Sym2 (Fin n))`,
  dropping any pair with an endpoint `≥ n`.
-/

@[expose] public section

namespace MetricTSP

open Papers.arxiv_2002_10627

/-- Build the `MinWeightPMInst` for the blossom solver from an instance list `inst` (`n`, then the
`n × n` distance matrix row by row) and a list `verts` of city indices. Off-diagonal entry `(i, j)`
has weight `min c(u, v) c(v, u)` read from `inst`, diagonal entries are `none`, and the budget is
`inst.sum`. -/
def minMatchingInst (inst : List ℕ) (verts : List ℕ) : MinWeightPMInst :=
  let n := inst.getD 0 0
  let cost : List (List (Option ℕ)) :=
    verts.zipIdx.map fun p =>
      verts.zipIdx.map fun q =>
        if p.2 = q.2 then none
        else some (min (inst.getD (1 + p.1 * n + q.1) 0) (inst.getD (1 + q.1 * n + p.1) 0))
  ⟨cost, inst.sum⟩

/-- Extract matched city pairs `(u, v)` from `verts` and a `mate` table, keeping each undirected
edge once by emitting `(verts[i], verts[j])` only when `mate[i] = some j` and `i < j`. -/
def extractMatchedPairs (verts : List ℕ) (mate : List (Option ℕ)) : List (ℕ × ℕ) :=
  mate.zipIdx.flatMap fun p =>
    match p.1 with
    | none => []
    | some j =>
      if p.2 < j then [(verts.getD p.2 0, verts.getD j 0)] else []

/-- Minimum-cost perfect matching on the vertex list `O` for the TSP instance list `inst`
(Algorithm 1, matching step). Returns `[]` when `inst.length ≠ n * n + 1`, ignores entries of `O`
that are not `< n`, and outputs one pair `(u, v)` per matched edge. -/
def minMatching (inst : List ℕ) (O : List ℕ) : List (ℕ × ℕ) :=
  let n := inst.getD 0 0
  if inst.length ≠ n * n + 1 then []
  else
    let verts := O.filter fun v => decide (v < n)
    let mate := (edmondsFinalState (minMatchingInst inst verts)).mate
    extractMatchedPairs verts mate

/-- Read a list of vertex pairs as a set of edges of the complete graph on `Fin n`, dropping any
pair with an endpoint `≥ n`. -/
def matchingEdges (n : ℕ) (pairs : List (ℕ × ℕ)) : Finset (Sym2 (Fin n)) :=
  (pairs.filterMap fun p =>
    if h : p.1 < n ∧ p.2 < n then some s(⟨p.1, h.1⟩, ⟨p.2, h.2⟩) else none).toFinset

end MetricTSP
