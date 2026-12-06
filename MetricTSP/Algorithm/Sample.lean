module

public import MetricTSP.Algorithm.Edges
public import CslibFrontier.Computability.Complexity.Problems.Graph.WeightedSpanningTrees
public import CslibFrontier.Foundations.Data.BitString.List.Binary

/-!
# Sequential spanning-tree sampling from random bits

Algorithm 1 of Karlin, Klein and Oveis Gharan samples a spanning tree from the `λ`-uniform
distribution `μ_λ`. Because the formal Turing machine is deterministic and reads its random bits
from the input (see `README.md`, "Where the proof departs from the paper"), this file defines a
deterministic sequential sampler `sampleTree n t w r` that consumes `t` random bits per edge of
the complete graph on `n` vertices.

## Method

1. Clear denominators of the rational edge weights `w` (in the `edgePairs n` layout) by multiplying
   every weight by the product `D` of the denominators of the `m = n(n - 1)/2` padded entries.
   Since every spanning tree has `n - 1` edges, this multiplies every tree weight by `D ^ (n - 1)`
   and leaves `μ_λ` unchanged.
2. Scan the edges `e₁, …, eₘ` of `edgePairs n` in order, maintaining the current list of active
   vertices and the remaining undecided edges with their current contracted endpoints.
3. At edge `eᵢ = (u, v)`, compute the weighted spanning tree counts `Z` of the current graph and
   `Z'` of the current graph with `eᵢ` removed (via `WeightedGraph.weightedSpanningTreeCount`,
   whose `pairWeight` automatically sums parallel edges and ignores self-loops).
4. Read the next `t` bits of `r` as `b ∈ {0, …, 2^t - 1}`. Include `eᵢ` when `u ≠ v` and
   `b * Z < 2^t * (Z - Z')`; then contract `v` into `u` in the remaining vertices and edges.
   Otherwise delete `eᵢ` and continue.

## Main definitions

* `MetricTSP.treeEdges`: decode a list of pairs `(u, v)` into a `Finset (Sym2 (Fin n))`.
* `MetricTSP.SampleState`: loop state of the sequential sampler.
* `MetricTSP.sampleTree`: deterministic sequential spanning-tree sampler returning edges `(u, v)`
  with `u < v`.
-/

@[expose] public section

namespace MetricTSP

/-- Decode a list of vertex-index pairs into edges of `Fin n`, dropping any pair with an endpoint
out of range. -/
def treeEdges (n : ℕ) (es : List (ℕ × ℕ)) : Finset (Sym2 (Fin n)) :=
  (es.filterMap fun p =>
    if h : p.1 < n ∧ p.2 < n then some s(⟨p.1, h.1⟩, ⟨p.2, h.2⟩) else none).toFinset

/-- Pad or truncate a rational weight list `w` to length `m` with zeros. -/
def padWeights (m : ℕ) (w : List ℚ) : List ℚ :=
  w.take m ++ List.replicate (m - w.length) 0

/-- Common denominator of a list of rationals: the product of their denominators. -/
def commonDenom (ws : List ℚ) : ℕ :=
  (ws.map Rat.den).prod

/-- Clear denominators of the rational edge weights `w` in the `edgePairs n` layout, returning
exact integer weights of length `(edgePairs n).length`. -/
def clearWeights (n : ℕ) (w : List ℚ) : List ℤ :=
  let ws := padWeights (edgePairs n).length w
  let D := commonDenom ws
  ws.map fun q => q.num * ((D / q.den : ℕ) : ℤ)

/-- Initial integer-weighted edges for the complete graph on `0, …, n - 1` in the `edgePairs n`
layout. -/
def initWeightedEdges (n : ℕ) (w : List ℚ) : List Cslib.Complexity.WeightedEdge :=
  ((edgePairs n).zip (clearWeights n w)).map fun p => ⟨p.1.1, p.1.2, p.2⟩

/-- Remove vertex `v` from the active vertex list when contracting `v` into `u`. -/
def contractVerts (v : ℕ) (verts : List ℕ) : List ℕ :=
  verts.filter fun x => decide (x ≠ v)

/-- Relabel endpoint `v` to `u` in every remaining weighted edge when contracting `v` into `u`. -/
def contractEdges (u v : ℕ) (edges : List Cslib.Complexity.WeightedEdge) :
    List Cslib.Complexity.WeightedEdge :=
  edges.map fun e =>
    ⟨if e.u = v then u else e.u, if e.v = v then u else e.v, e.weight⟩

/-- State maintained across the sequential edge-by-edge sampling fold. -/
structure SampleState where
  /-- Active vertex representatives of the current contracted graph. -/
  verts : List ℕ
  /-- Remaining undecided edges with their current contracted endpoints and cleared weights. -/
  remEdges : List Cslib.Complexity.WeightedEdge
  /-- Original pairs `(u, v)` selected so far (in reverse order). -/
  chosen : List (ℕ × ℕ)
  /-- Remaining unused random bits. -/
  remBits : List Bool
  deriving DecidableEq, Repr

/-- One step of sequential spanning-tree sampling: decide whether to include the next edge
`origEdge` using `t` bits from `st.remBits` and threshold `twoPowT = 2 ^ t`. -/
def sampleStep (t twoPowT : ℕ) (st : SampleState) (origEdge : ℕ × ℕ) : SampleState :=
  match st.remEdges with
  | [] => st
  | e :: rest =>
    let G : Cslib.Complexity.WeightedGraph := ⟨st.verts, e :: rest⟩
    let G' : Cslib.Complexity.WeightedGraph := ⟨st.verts, rest⟩
    let Z := G.weightedSpanningTreeCount
    let Z' := G'.weightedSpanningTreeCount
    let b := Cslib.BitString.binaryValue (st.remBits.take t)
    let nextBits := st.remBits.drop t
    if decide (e.u ≠ e.v) && decide ((b : ℤ) * Z < (twoPowT : ℤ) * (Z - Z')) then
      ⟨contractVerts e.v st.verts, contractEdges e.u e.v rest, origEdge :: st.chosen, nextBits⟩
    else
      ⟨st.verts, rest, st.chosen, nextBits⟩

/-- Deterministic sequential spanning-tree sampler: given `n` vertices, precision `t` bits per
edge, rational edge weights `w` in the `edgePairs n` layout, and random bits `r`, return the list
of edges `(u, v)` (`u < v`) of the sampled tree. -/
def sampleTree (n t : ℕ) (w : List ℚ) (r : List Bool) : List (ℕ × ℕ) :=
  let init : SampleState := ⟨List.range n, initWeightedEdges n w, [], r⟩
  let final := (edgePairs n).foldl (sampleStep t (2 ^ t)) init
  final.chosen.reverse

end MetricTSP
