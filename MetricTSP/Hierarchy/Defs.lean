module

public import MetricTSP.Basic.Graph
public import MetricTSP.Basic.Polytopes
public import MetricTSP.Cuts.Basic
public import MetricTSP.Polygons.Setting

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Hierarchy of near minimum cuts and hierarchy notation (Sections 4.5 and 4.6)

Formalization of **Definition 4.31** (`def:hierarchy`, `polygons.tex:1001–1021`) and Section 4.6
(**Definition 4.36**, `def:edgebundletopcut`, `polygons.tex:1156–1177`), which form the abstract
interface between Section 4 and Sections 5 to 7:

* `IsLaminar ℋ`: no two cuts in `ℋ` cross (`A ⊆ B ∨ B ⊆ A ∨ Disjoint A B`).
* `lpEdges x₀ u₀ v₀`: the LP edge set `E = supportEdges x₀ \ {s(u₀, v₀)}`.
* `laminarChildren ℋ S`: the immediate strict subsets `𝒜(S)` of `S` in a laminar family `ℋ`.
* `Hierarchy x₀ u₀ v₀ ε_η`: **Definition 4.31** (`def:hierarchy`), stated for an LP solution `x₀`
  with special edge `e₀ = (u₀, v₀)` and threshold `ε_η`, without mentioning `OPT` or polygons of
  Section 4.3.
  - **Leaves and "union of its children"**: Definition 4.31 states that "every cut `S` is a union
    of its children", which cannot hold literally for a leaf (a cut with no children). In the
    construction (`polygons.tex:1062`), every vertex `v ∉ {u₀, v₀}` appears in `ℋ` as a singleton
    `{v}`; conversely, requiring `{v} ∈ ℋ` for all `v ∉ {u₀, v₀}` implies that the leaves of `ℋ`
    are precisely the singletons, that every non-singleton `S ∈ ℋ` is the disjoint union of its
    children `𝒜(S)` (`biUnion_children_eq`), and that every LP edge not incident to `u₀, v₀` joins
    two distinct children of its parent cut `p(e)`.
  - **Two-child cuts**: as in the construction (`polygons.tex:1069`) and as required by the
    matching and payment arguments in Sections 6 and 7 (`matching.tex`, `payment.tex`), every cut
    with exactly two children is a polygon cut (a triangle), so every non-singleton degree cut has
    at least three children (`three_le_card_children_of_isDegreeCut`).
* Derived notions of Definition 4.31: `E`, `root`, `children` (`𝒜(S)`), `parent` (`p(S)`),
  `IsDescendant`, `IsProperDescendant`, `IsPolygonCut`, `degreeCuts`, `IsDegreeCut`, `polyFirst`,
  `polyLast`, the polygon partition `polyA`, `polyB`, `polyC`, happiness predicates `IsLeftHappy`,
  `IsRightHappy`, `IsHappy`, edge parent `edgeParent` (`p(e)`), `IsInternalEdge`, `IsBottomEdge`,
  `IsTopEdge`, `bottomEdges`, `topEdges`.
* Section 4.6 (**Definition 4.36**, `def:edgebundletopcut`, `polygons.tex:1156–1177`):
  `topBundle`, `bottomBundle`, `topBundlePairs`, `bundleOfPair`, `childContaining`, `topCuts`,
  `bundleWeight` (`x_e`), `cutUp` (`δ↑(u)`), `cutAcross` (`δ→(u)`), `edgesAcross` (`E→(S)`),
  `restrictUp` (`A↑`), and `restrictAcross` (`A→`). The paper's `F_{-e} = F \ e` and
  `F_{+e} = F ∪ e` are standard `Finset` difference and union.
* Bridges and non-vacuity: `weightedGraphOfHeldKarp` builds `G = (V, E, x)` from a Held–Karp
  solution, the `PolygonSetting` bridge equates `H.E` with `P.E` and `P.x₀` with `P.x` on `P.E`,
  and `exists_hierarchy_fin4` exhibits a concrete hierarchy on the 4-cycle.
-/

namespace MetricTSP

open Finset

@[expose] public section

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A family `ℋ` of vertex subsets is *laminar* if any two sets in `ℋ` are either nested or
disjoint (`polygons.tex:1002`). -/
def IsLaminar (ℋ : Finset (Finset V)) : Prop :=
  ∀ A ∈ ℋ, ∀ B ∈ ℋ, A ⊆ B ∨ B ⊆ A ∨ Disjoint A B

/-- The LP edge set `E = E₀ \ {e₀} = supportEdges x₀ \ {s(u₀, v₀)}` (`polygons.tex:1002`, matching
`Theorem_3_1_Statement`). -/
noncomputable def lpEdges (x₀ : Sym2 V → ℝ) (u₀ v₀ : V) : Finset (Sym2 V) :=
  supportEdges x₀ \ {s(u₀, v₀)}

/-- The immediate strict subsets (children) of `S` in a family `ℋ`: cuts `u ∈ ℋ` with `u ⊊ S`
such that no `w ∈ ℋ` lies strictly between `u` and `S`. -/
def laminarChildren (ℋ : Finset (Finset V)) (S : Finset V) : Finset (Finset V) :=
  ℋ.filter fun u => u ⊂ S ∧ ∀ w ∈ ℋ, u ⊂ w → ¬ w ⊂ S

/-- **Definition 4.31** (`def:hierarchy`, `polygons.tex:1001–1018`): a hierarchy `ℋ` of
`ε_η`-near minimum cuts of `G = (V, E, x)` for an LP solution `x₀` with special edge
`e₀ = (u₀, v₀)` and `E = supportEdges x₀ \ {e₀}` (on which `x` agrees with `x₀`).

Leaves are the singletons `{v}` for `v ∉ {u₀, v₀}`, which belong to `ℋ` (`singleton_mem`), so
every non-singleton cut `S ∈ ℋ` is the disjoint union of its children `𝒜(S)`. Every cut with
exactly two children is a polygon cut (`two_children_isPolygon`, matching `polygons.tex:1069` and
ensuring every non-singleton degree cut has at least three children, as used in Sections 6–7).
Each polygon cut `S ∈ polygonCuts` carries an explicit ordering `polyOrder S = [u₁, …, u_{m-1}]`
of its children satisfying the three conditions of Definition 4.31 (`m - 1 ≥ 2`). -/
structure Hierarchy (x₀ : Sym2 V → ℝ) (u₀ v₀ : V) (ε_η : ℝ) where
  /-- The family `ℋ` of cuts. -/
  cuts : Finset (Finset V)
  /-- `ℋ` is laminar. -/
  laminar : IsLaminar cuts
  /-- Every cut in `ℋ` is nonempty. -/
  nonempty : ∀ S ∈ cuts, S.Nonempty
  /-- No cut in `ℋ` contains `u₀`. -/
  u₀_not_mem : ∀ S ∈ cuts, u₀ ∉ S
  /-- No cut in `ℋ` contains `v₀`. -/
  v₀_not_mem : ∀ S ∈ cuts, v₀ ∉ S
  /-- Every cut in `ℋ` is an `ε_η`-near min cut of `(V, E, x)`. -/
  nearMinCut : ∀ S ∈ cuts, IsNearMinCut (lpEdges x₀ u₀ v₀) x₀ ε_η S
  /-- The root cut `V \ {u₀, v₀}` belongs to `ℋ`. -/
  root_mem : univ \ {u₀, v₀} ∈ cuts
  /-- Every vertex other than `u₀, v₀` appears as a singleton leaf in `ℋ`; consequently every
  non-singleton cut `S ∈ ℋ` is the union of its children `𝒜(S)`. -/
  singleton_mem : ∀ v : V, v ≠ u₀ → v ≠ v₀ → {v} ∈ cuts
  /-- The designated polygon cuts (including triangles). The remaining cuts in `ℋ` are the degree
  cuts. -/
  polygonCuts : Finset (Finset V)
  /-- Every polygon cut belongs to `ℋ`. -/
  polygonCuts_subset : polygonCuts ⊆ cuts
  /-- Every cut in `ℋ` with exactly two children is a polygon cut (a triangle). -/
  two_children_isPolygon : ∀ S ∈ cuts, (laminarChildren cuts S).card = 2 → S ∈ polygonCuts
  /-- For a polygon cut `S`, the ordered list `u₁, …, u_{m-1}` of its children `𝒜(S)`. -/
  polyOrder : Finset V → List (Finset V)
  /-- The ordering `polyOrder S` has no duplicates. -/
  polyOrder_nodup : ∀ S ∈ polygonCuts, (polyOrder S).Nodup
  /-- The entries of `polyOrder S` are precisely the children `𝒜(S)`. -/
  polyOrder_toFinset : ∀ S ∈ polygonCuts, (polyOrder S).toFinset = laminarChildren cuts S
  /-- Every polygon cut (including triangles) has at least two children (`m - 1 ≥ 2`). -/
  polyOrder_two_le_length : ∀ S ∈ polygonCuts, 2 ≤ (polyOrder S).length
  /-- First condition of Definition 4.31: `x(A) ≥ 1 - ε_η`, where `A = E(Sᶜ, u₁)`. -/
  poly_A_ge : ∀ S (hS : S ∈ polygonCuts),
    (1 : ℝ) - ε_η ≤ ∑ e ∈ edgesBetween (lpEdges x₀ u₀ v₀) Sᶜ
      ((polyOrder S)[0]'(by have := polyOrder_two_le_length S hS; omega)), x₀ e
  /-- First condition of Definition 4.31: `x(B) ≥ 1 - ε_η`, where `B = E(u_{m-1}, Sᶜ)`. -/
  poly_B_ge : ∀ S (hS : S ∈ polygonCuts),
    (1 : ℝ) - ε_η ≤ ∑ e ∈ edgesBetween (lpEdges x₀ u₀ v₀)
      ((polyOrder S)[(polyOrder S).length - 1]'(by have := polyOrder_two_le_length S hS; omega))
      Sᶜ, x₀ e
  /-- Second condition of Definition 4.31: `x(E(u_i, u_{i+1})) ≥ 1 - ε_η` for `1 ≤ i < m - 1`. -/
  poly_adj_ge : ∀ S ∈ polygonCuts, ∀ i (hi : i + 1 < (polyOrder S).length),
    (1 : ℝ) - ε_η ≤ ∑ e ∈ edgesBetween (lpEdges x₀ u₀ v₀)
      ((polyOrder S)[i]'(by omega)) ((polyOrder S)[i + 1]'hi), x₀ e
  /-- Third condition of Definition 4.31: `x(C) ≤ ε_η`, where
  `C = δ(S) \ (A ∪ B) = ⋃_{i=2}^{m-2} E(u_i, Sᶜ)`. -/
  poly_C_le : ∀ S (hS : S ∈ polygonCuts),
    ∑ e ∈ cut (lpEdges x₀ u₀ v₀) S \
      (edgesBetween (lpEdges x₀ u₀ v₀) Sᶜ
        ((polyOrder S)[0]'(by have := polyOrder_two_le_length S hS; omega)) ∪
       edgesBetween (lpEdges x₀ u₀ v₀)
        ((polyOrder S)[(polyOrder S).length - 1]'(by have := polyOrder_two_le_length S hS; omega))
        Sᶜ), x₀ e ≤ ε_η

namespace Hierarchy

variable {x₀ : Sym2 V → ℝ} {u₀ v₀ : V} {ε_η : ℝ}

/-- The LP edge set `E = supportEdges x₀ \ {s(u₀, v₀)}`. -/
noncomputable def E (_ : Hierarchy x₀ u₀ v₀ ε_η) : Finset (Sym2 V) := lpEdges x₀ u₀ v₀

/-- The root cut `V \ {u₀, v₀}` of `H`. -/
def root (_ : Hierarchy x₀ u₀ v₀ ε_η) : Finset V := univ \ {u₀, v₀}

/-- The children `𝒜(S)` of `S` in `H` (Definition 4.31, `polygons.tex:1006`). -/
def children (H : Hierarchy x₀ u₀ v₀ ε_η) (S : Finset V) : Finset (Finset V) :=
  laminarChildren H.cuts S

/-- The strict ancestors `{W ∈ ℋ : S ⊊ W}` of `S` in `H`. -/
def strictAncestors (H : Hierarchy x₀ u₀ v₀ ε_η) (S : Finset V) : Finset (Finset V) :=
  H.cuts.filter fun W => S ⊂ W

/-- The parent `p(S)` of a non-root cut `S ∈ ℋ` (Definition 4.31, `polygons.tex:1003`): the
smallest cut `S' ∈ ℋ` strictly containing `S`. Returns `∅` when `S` has no strict ancestor in
`ℋ` (in particular, for the root). -/
noncomputable def parent (H : Hierarchy x₀ u₀ v₀ ε_η) (S : Finset V) : Finset V :=
  if h : (H.strictAncestors S).Nonempty then
    ((H.strictAncestors S).exists_min_image Finset.card h).choose
  else ∅

/-- `S'` is a *descendant* of `S` in `H` (`S', S ∈ ℋ` and `S' ⊆ S`). -/
def IsDescendant (H : Hierarchy x₀ u₀ v₀ ε_η) (S' S : Finset V) : Prop :=
  S' ∈ H.cuts ∧ S ∈ H.cuts ∧ S' ⊆ S

/-- `S'` is a *proper descendant* of `S` in `H` (`S', S ∈ ℋ` and `S' ⊊ S`). -/
def IsProperDescendant (H : Hierarchy x₀ u₀ v₀ ε_η) (S' S : Finset V) : Prop :=
  S' ∈ H.cuts ∧ S ∈ H.cuts ∧ S' ⊂ S

/-- `S` is a *polygon cut* of `H` (Definition 4.31). -/
def IsPolygonCut (H : Hierarchy x₀ u₀ v₀ ε_η) (S : Finset V) : Prop := S ∈ H.polygonCuts

/-- The set of *degree cuts* of `H` (all cuts in `ℋ` that are not polygon cuts). -/
def degreeCuts (H : Hierarchy x₀ u₀ v₀ ε_η) : Finset (Finset V) := H.cuts \ H.polygonCuts

/-- `S` is a *degree cut* of `H` (Definition 4.31). -/
def IsDegreeCut (H : Hierarchy x₀ u₀ v₀ ε_η) (S : Finset V) : Prop :=
  S ∈ H.cuts ∧ S ∉ H.polygonCuts

/-- The first child `u₁` of a polygon cut `S` (and `∅` if `polyOrder S` is empty). -/
def polyFirst (H : Hierarchy x₀ u₀ v₀ ε_η) (S : Finset V) : Finset V :=
  (H.polyOrder S).headD ∅

/-- The last child `u_{m-1}` of a polygon cut `S` (and `∅` if `polyOrder S` is empty). -/
def polyLast (H : Hierarchy x₀ u₀ v₀ ε_η) (S : Finset V) : Finset V :=
  (H.polyOrder S).getLastD ∅

/-- Part `A = E(Sᶜ, u₁)` of the polygon partition of `δ(S)` (Definition 4.31,
`polygons.tex:1008`). -/
noncomputable def polyA (H : Hierarchy x₀ u₀ v₀ ε_η) (S : Finset V) : Finset (Sym2 V) :=
  edgesBetween H.E Sᶜ (H.polyFirst S)

/-- Part `B = E(u_{m-1}, Sᶜ)` of the polygon partition of `δ(S)` (Definition 4.31,
`polygons.tex:1008`). -/
noncomputable def polyB (H : Hierarchy x₀ u₀ v₀ ε_η) (S : Finset V) : Finset (Sym2 V) :=
  edgesBetween H.E (H.polyLast S) Sᶜ

/-- Part `C = δ(S) \ (A ∪ B) = ⋃_{i=2}^{m-2} E(u_i, Sᶜ)` of the polygon partition of `δ(S)`
(Definition 4.31, `polygons.tex:1010`). -/
noncomputable def polyC (H : Hierarchy x₀ u₀ v₀ ε_η) (S : Finset V) : Finset (Sym2 V) :=
  cut H.E S \ (H.polyA S ∪ H.polyB S)

/-- `S` is *left-happy* for tree `T`: `A_T` is odd and `C_T = 0` (Definition 4.31,
`polygons.tex:1014`). -/
def IsLeftHappy (H : Hierarchy x₀ u₀ v₀ ε_η) (S : Finset V) (T : Finset (Sym2 V)) : Prop :=
  Odd (H.polyA S ∩ T).card ∧ (H.polyC S ∩ T).card = 0

/-- `S` is *right-happy* for tree `T`: `B_T` is odd and `C_T = 0` (Definition 4.31,
`polygons.tex:1014`). -/
def IsRightHappy (H : Hierarchy x₀ u₀ v₀ ε_η) (S : Finset V) (T : Finset (Sym2 V)) : Prop :=
  Odd (H.polyB S ∩ T).card ∧ (H.polyC S ∩ T).card = 0

/-- `S` is *happy* for tree `T`: `A_T` and `B_T` are odd and `C_T = 0` (Definition 4.31,
`polygons.tex:1014`). -/
def IsHappy (H : Hierarchy x₀ u₀ v₀ ε_η) (S : Finset V) (T : Finset (Sym2 V)) : Prop :=
  Odd (H.polyA S ∩ T).card ∧ Odd (H.polyB S ∩ T).card ∧ (H.polyC S ∩ T).card = 0

/-- The cuts in `ℋ` containing both endpoints of an edge `e`. -/
noncomputable def edgeAncestors (H : Hierarchy x₀ u₀ v₀ ε_η) (e : Sym2 V) : Finset (Finset V) :=
  letI := Classical.decPred fun S : Finset V => ∀ v ∈ e, v ∈ S
  H.cuts.filter fun S => ∀ v ∈ e, v ∈ S

/-- The parent `p(e)` of an edge `e` not incident to `u₀, v₀` (Definition 4.31,
`polygons.tex:1017`): the smallest cut `S' ∈ ℋ` containing both endpoints of `e`. Returns `∅` when
no cut in `ℋ` contains both endpoints of `e` (in particular, for edges incident to `u₀` or
`v₀`). -/
noncomputable def edgeParent (H : Hierarchy x₀ u₀ v₀ ε_η) (e : Sym2 V) : Finset V :=
  if h : (H.edgeAncestors e).Nonempty then
    ((H.edgeAncestors e).exists_min_image Finset.card h).choose
  else ∅

/-- `e` is an internal LP edge: `e ∈ E \ δ({u₀, v₀})`, i.e., `e ∈ E` is not incident to `u₀` or
`v₀` (`polygons.tex:1017–1020`). -/
def IsInternalEdge (H : Hierarchy x₀ u₀ v₀ ε_η) (e : Sym2 V) : Prop :=
  e ∈ H.E \ cut H.E {u₀, v₀}

/-- `e` is a *bottom edge* of `H`: `e ∈ E \ δ({u₀, v₀})` and `p(e)` is a polygon cut
(Definition 4.31, `polygons.tex:1017`). -/
def IsBottomEdge (H : Hierarchy x₀ u₀ v₀ ε_η) (e : Sym2 V) : Prop :=
  H.IsInternalEdge e ∧ H.IsPolygonCut (H.edgeParent e)

/-- `e` is a *top edge* of `H`: `e ∈ E \ δ({u₀, v₀})` and `p(e)` is a degree cut
(Definition 4.31, `polygons.tex:1017`). -/
def IsTopEdge (H : Hierarchy x₀ u₀ v₀ ε_η) (e : Sym2 V) : Prop :=
  H.IsInternalEdge e ∧ H.IsDegreeCut (H.edgeParent e)

/-- The set of all bottom edges in `H`. -/
noncomputable def bottomEdges (H : Hierarchy x₀ u₀ v₀ ε_η) : Finset (Sym2 V) :=
  letI := Classical.decPred H.IsBottomEdge
  H.E.filter H.IsBottomEdge

/-- The set of all top edges in `H`. -/
noncomputable def topEdges (H : Hierarchy x₀ u₀ v₀ ε_η) : Finset (Sym2 V) :=
  letI := Classical.decPred H.IsTopEdge
  H.E.filter H.IsTopEdge

/-! ### Section 4.6: Edge bundles, top cuts, and hierarchy notation (`polygons.tex:1156–1177`) -/

/-- **Definition 4.36** (`def:edgebundletopcut`, `polygons.tex:1157`): the *top edge bundle*
`f = (u, v)` between two distinct children `u, v ∈ 𝒜(S)` of a degree cut `S`, equal to
`{e = (u', v') ∈ E : p(e) = S, u' ∈ u, v' ∈ v} = E(u, v)`. -/
noncomputable def topBundle (H : Hierarchy x₀ u₀ v₀ ε_η) (u v : Finset V) : Finset (Sym2 V) :=
  edgesBetween H.E u v

/-- The unordered pairs `{u, v}` of distinct children of `S`, indexing the top edge bundles of a
degree cut `S`. -/
def topBundlePairs (H : Hierarchy x₀ u₀ v₀ ε_η) (S : Finset V) : Finset (Sym2 (Finset V)) :=
  (H.children S).sym2.filter fun p => ¬ p.IsDiag

/-- The edge bundle `E(u, v)` associated to an unordered pair `p = s(u, v)` of children. -/
noncomputable def bundleOfPair (H : Hierarchy x₀ u₀ v₀ ε_η) (p : Sym2 (Finset V)) :
    Finset (Sym2 V) :=
  Sym2.lift ⟨H.topBundle, fun _ _ => edgesBetween_comm _ _ _⟩ p

/-- The unique child of `S` containing vertex `w` (or `∅` if none exists). -/
noncomputable def childContaining (H : Hierarchy x₀ u₀ v₀ ε_η) (S : Finset V) (w : V) :
    Finset V :=
  if h : ((H.children S).filter fun u => w ∈ u).Nonempty then
    h.choose
  else ∅

/-- The two *top cuts* (`overview.tex:206`, `polygons.tex:1161`) of an internal edge `e = (u', v')`
with `p(e) = S`: the pair `{u, v}` of distinct children of `S` containing `u'` and `v'`. -/
noncomputable def topCuts (H : Hierarchy x₀ u₀ v₀ ε_η) (e : Sym2 V) : Sym2 (Finset V) :=
  Sym2.map (H.childContaining (H.edgeParent e)) e

/-- The edges `E→(S)` between distinct children of `S` (`polygons.tex:1172`), equivalently
`{e ∈ E \ δ({u₀, v₀}) : p(e) = S}`. When `S` is a polygon cut, this is also the bottom edge bundle
of `S` (Definition 4.36, `polygons.tex:1162`). -/
noncomputable def edgesAcross (H : Hierarchy x₀ u₀ v₀ ε_η) (S : Finset V) : Finset (Sym2 V) :=
  (H.E \ cut H.E {u₀, v₀}).filter fun e => H.edgeParent e = S

/-- **Definition 4.36** (`def:edgebundletopcut`, `polygons.tex:1162`): for a polygon cut `S`, the
*bottom edge bundle* `{e ∈ E \ δ({u₀, v₀}) : p(e) = S}`. -/
noncomputable def bottomBundle (H : Hierarchy x₀ u₀ v₀ ε_η) (S : Finset V) : Finset (Sym2 V) :=
  H.edgesAcross S

/-- Total LP weight `x_f = ∑_{e ∈ f} x_e` of an edge bundle (or any edge set) `f`
(`polygons.tex:1164`). -/
def bundleWeight (_ : Hierarchy x₀ u₀ v₀ ε_η) (f : Finset (Sym2 V)) : ℝ :=
  ∑ e ∈ f, x₀ e

/-- `δ↑(u) := δ(u) ∩ δ(p(u))`, the edges leaving `u` that also leave its parent `p(u)`
(`polygons.tex:1170`). -/
noncomputable def cutUp (H : Hierarchy x₀ u₀ v₀ ε_η) (u : Finset V) : Finset (Sym2 V) :=
  cut H.E u ∩ cut H.E (H.parent u)

/-- `δ→(u) := δ(u) \ δ(p(u))`, the edges leaving `u` that stay inside its parent `p(u)`
(`polygons.tex:1171`). -/
noncomputable def cutAcross (H : Hierarchy x₀ u₀ v₀ ε_η) (u : Finset V) : Finset (Sym2 V) :=
  cut H.E u \ cut H.E (H.parent u)

/-- `A↑ := A ∩ δ↑(u)` (`polygons.tex:1174`). -/
noncomputable def restrictUp (H : Hierarchy x₀ u₀ v₀ ε_η) (u : Finset V)
    (A : Finset (Sym2 V)) : Finset (Sym2 V) :=
  A ∩ H.cutUp u

/-- `A→ := A ∩ δ→(u)` (`polygons.tex:1174`). -/
noncomputable def restrictAcross (H : Hierarchy x₀ u₀ v₀ ε_η) (u : Finset V)
    (A : Finset (Sym2 V)) : Finset (Sym2 V) :=
  A ∩ H.cutAcross u

end Hierarchy

/-! ### Weighted graph from a Held–Karp solution -/

/-- Build `G = (V, E, x)` as a `WeightedGraph V` from any feasible Held–Karp solution `x₀`,
where `E = lpEdges x₀ u₀ v₀` and `x = x₀`. -/
noncomputable def weightedGraphOfHeldKarp (x₀ : Sym2 V → ℝ) (u₀ v₀ : V)
    (hx₀ : IsHeldKarpFeasible x₀) : WeightedGraph V where
  E := lpEdges x₀ u₀ v₀
  x := x₀
  u₀ := u₀
  v₀ := v₀
  not_isDiag := fun _ he => (mem_filter.mp (mem_filter.mp (mem_sdiff.mp he).1).1).2
  x_nonneg := fun e _ => hx₀.2.2.1 e
  two_le_cut := fun S hne huniv hu hv => by
    have hsub : cut (lpEdges x₀ u₀ v₀) S ⊆ cut (completeEdges V) S := by
      intro e he
      induction e using Sym2.ind with
      | _ a b =>
        rw [mem_cut] at he ⊢
        exact ⟨(mem_filter.mp (mem_sdiff.mp he.1).1).1, he.2⟩
    have heq : ∑ e ∈ cut (lpEdges x₀ u₀ v₀) S, x₀ e = ∑ e ∈ cut (completeEdges V) S, x₀ e := by
      rw [← sum_subset hsub]
      intro e he hnot
      induction e using Sym2.ind with
      | _ a b =>
        rw [mem_cut] at he hnot
        have hne_e₀ : s(a, b) ≠ s(u₀, v₀) := by
          intro h
          rw [Sym2.eq_iff] at h
          rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases he.2 with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
            first | exact hu h1 | exact hv h1
        by_contra h0
        exact hnot ⟨mem_sdiff.mpr ⟨mem_filter.mpr ⟨he.1, h0⟩, by simp [hne_e₀]⟩, he.2⟩
    rw [heq]
    exact hx₀.2.1 S hne huniv

end -- @[expose] public section

public section

/-! ### Bridge from `PolygonSetting` -/

section PolygonSettingBridge

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem lpEdges_eq_polygonSetting_E (P : PolygonSetting V) :
    lpEdges P.x₀ P.u₀ P.v₀ = P.E := by
  ext e
  simp only [lpEdges, PolygonSetting.mem_E, mem_sdiff, supportEdges, mem_filter, completeEdges,
    mem_univ, true_and, mem_singleton, PolygonSetting.e₀]
  tauto

theorem hierarchy_E_eq_polygonSetting_E {P : PolygonSetting V} {ε_η : ℝ}
    (H : Hierarchy P.x₀ P.u₀ P.v₀ ε_η) : H.E = P.E :=
  lpEdges_eq_polygonSetting_E P

theorem sum_x₀_eq_sum_polygonSetting_x (P : PolygonSetting V) {F : Finset (Sym2 V)}
    (hF : F ⊆ P.E) : ∑ e ∈ F, P.x₀ e = ∑ e ∈ F, P.x e :=
  sum_congr rfl fun _ he => (P.x_eq_x₀_of_mem_E (hF he)).symm

theorem isNearMinCut_lpEdges_iff_polygonSetting (P : PolygonSetting V) (ε : ℝ) (S : Finset V) :
    IsNearMinCut (lpEdges P.x₀ P.u₀ P.v₀) P.x₀ ε S ↔ IsNearMinCut P.E P.x ε S := by
  unfold IsNearMinCut
  rw [lpEdges_eq_polygonSetting_E P, sum_x₀_eq_sum_polygonSetting_x P (cut_subset P.E S)]

end PolygonSettingBridge

/-! ### Non-vacuity check: a concrete hierarchy on the 4-cycle -/

private def cycle4Edges : Finset (Sym2 (Fin 4)) :=
  {s(0, 1), s(1, 2), s(2, 3), s(3, 0)}

/-- Non-vacuity check: there is a feasible Held–Karp solution `x₀` on `Fin 4` (the 4-cycle with
unit weights) with `x₀_{(0, 3)} = 1` and a valid `Hierarchy x₀ 0 3 0` whose root `{1, 2}` is a
triangle polygon cut with children `{1}` and `{2}`. -/
theorem exists_hierarchy_fin4 :
    ∃ x₀ : Sym2 (Fin 4) → ℝ,
      IsHeldKarpFeasible x₀ ∧ x₀ s(0, 3) = 1 ∧ Nonempty (Hierarchy x₀ 0 3 0) := by
  let x₀ : Sym2 (Fin 4) → ℝ := fun e => if e ∈ cycle4Edges then 1 else 0
  have hsum : ∀ S : Finset (Fin 4),
      ∑ e ∈ cut (completeEdges (Fin 4)) S, x₀ e = ((cut cycle4Edges S).card : ℝ) := by
    intro S
    have hsub : cut cycle4Edges S ⊆ cut (completeEdges (Fin 4)) S := by
      have : cycle4Edges ⊆ completeEdges (Fin 4) := by decide
      intro e he
      induction e using Sym2.ind with | _ a b =>
        rw [mem_cut] at he ⊢; exact ⟨this he.1, he.2⟩
    rw [← sum_subset hsub]
    · trans ∑ _e ∈ cut cycle4Edges S, (1 : ℝ)
      · refine sum_congr rfl fun e he => ?_
        simp only [x₀, cut_subset _ _ he, ↓reduceIte]
      · simp
    · intro e he hnot
      induction e using Sym2.ind with | _ a b =>
        rw [mem_cut] at he hnot
        have hnot' : s(a, b) ∉ cycle4Edges := fun hm => hnot ⟨hm, he.2⟩
        simp only [x₀, hnot', ↓reduceIte]
  have hdeg : ∀ v : Fin 4, (cut cycle4Edges {v}).card = 2 := by decide
  have hcut : ∀ S : Finset (Fin 4), S.Nonempty → S ≠ univ →
      2 ≤ (cut cycle4Edges S).card := by decide
  have hdiag : ∀ e : Sym2 (Fin 4), e.IsDiag → e ∉ cycle4Edges := by decide
  have he0 : s((0 : Fin 4), 3) ∈ cycle4Edges := by decide
  have hx₀ : IsHeldKarpFeasible x₀ :=
    ⟨fun v => by rw [hsum, hdeg]; norm_num,
     fun S hne huniv => by rw [hsum]; exact_mod_cast hcut S hne huniv,
     fun e => by dsimp only [x₀]; split_ifs <;> norm_num,
     fun e hd => by simp only [x₀, hdiag e hd, ↓reduceIte]⟩
  let E₄ : Finset (Sym2 (Fin 4)) := {s(0, 1), s(1, 2), s(2, 3)}
  have hE_eq : lpEdges x₀ 0 3 = E₄ := by
    ext e
    simp only [lpEdges, mem_sdiff, supportEdges, mem_filter, mem_singleton]
    constructor
    · rintro ⟨⟨_, hne⟩, hne0⟩
      have hmem : e ∈ cycle4Edges := by
        by_contra hnot; exact hne (by simp [x₀, hnot])
      have hmemE : e ∈ E₄ := by
        clear hne x₀ hsum hx₀
        revert e hmem hne0
        decide
      exact hmemE
    · intro he
      have h1 : e ∈ completeEdges (Fin 4) := by
        clear x₀ hsum hx₀; revert e he; decide
      have h2 : e ∈ cycle4Edges := by
        clear x₀ hsum hx₀; revert e he; decide
      have h3 : e ≠ s(0, 3) := by
        clear x₀ hsum hx₀; revert e he; decide
      exact ⟨⟨h1, by simp [x₀, h2]⟩, h3⟩
  have hsub4 : E₄ ⊆ cycle4Edges := by decide
  have hsumE : ∀ F : Finset (Sym2 (Fin 4)), F ⊆ E₄ → ∑ e ∈ F, x₀ e = (F.card : ℝ) := by
    intro F hF
    trans ∑ _e ∈ F, (1 : ℝ)
    · refine sum_congr rfl fun e he => ?_
      simp only [x₀, hsub4 (hF he), ↓reduceIte]
    · simp
  let ℋ : Finset (Finset (Fin 4)) := {{1}, {2}, {1, 2}}
  let polyC : Finset (Finset (Fin 4)) := {{1, 2}}
  let order : Finset (Fin 4) → List (Finset (Fin 4)) := fun S =>
    if S = {1, 2} then [{1}, {2}] else []
  refine ⟨x₀, hx₀, by simp only [x₀, he0, ↓reduceIte], ⟨{
    cuts := ℋ
    laminar := by unfold IsLaminar; decide
    nonempty := by decide
    u₀_not_mem := by decide
    v₀_not_mem := by decide
    nearMinCut := fun S hS => by
      unfold IsNearMinCut
      rw [hE_eq, hsumE _ (cut_subset _ _)]
      have hle : (cut E₄ S).card ≤ 2 := by
        clear x₀ hsum hx₀ hE_eq hsumE; revert S hS; decide
      have hleR : ((cut E₄ S).card : ℝ) ≤ 2 := by exact_mod_cast hle
      linarith
    root_mem := by decide
    singleton_mem := by decide
    polygonCuts := polyC
    polygonCuts_subset := by decide
    two_children_isPolygon := by decide
    polyOrder := order
    polyOrder_nodup := by decide
    polyOrder_toFinset := by
      intro S hS
      have hEq : S = {1, 2} := mem_singleton.mp hS
      subst hEq
      change ([({1} : Finset (Fin 4)), {2}]).toFinset = laminarChildren ℋ {1, 2}
      decide
    polyOrder_two_le_length := by
      intro S hS
      have hEq : S = {1, 2} := mem_singleton.mp hS
      subst hEq
      decide
    poly_A_ge := fun S hS => by
      have hEq : S = {1, 2} := mem_singleton.mp hS
      subst hEq
      rw [hE_eq, hsumE _ (edgesBetween_subset _ _ _)]
      have h1 : (edgesBetween E₄ ({1, 2} : Finset (Fin 4))ᶜ
        ((order {1, 2})[0]'(by decide))).card = 1 := by decide
      rw [h1]; norm_num
    poly_B_ge := fun S hS => by
      have hEq : S = {1, 2} := mem_singleton.mp hS
      subst hEq
      rw [hE_eq, hsumE _ (edgesBetween_subset _ _ _)]
      have h1 : (edgesBetween E₄ ((order {1, 2})[(order {1, 2}).length - 1]'(by decide))
        ({1, 2} : Finset (Fin 4))ᶜ).card = 1 := by decide
      rw [h1]; norm_num
    poly_adj_ge := fun S hS i hi => by
      have hEq : S = {1, 2} := mem_singleton.mp hS
      subst hEq
      have hi0 : i = 0 := by
        have : (order {1, 2}).length = 2 := by decide
        omega
      subst hi0
      rw [hE_eq, hsumE _ (edgesBetween_subset _ _ _)]
      have h1 : (edgesBetween E₄ ((order {1, 2})[0]'(by decide))
        ((order {1, 2})[1]'(by decide))).card = 1 := by decide
      rw [h1]; norm_num
    poly_C_le := fun S hS => by
      have hEq : S = {1, 2} := mem_singleton.mp hS
      subst hEq
      rw [hE_eq, hsumE _ (sdiff_subset.trans (cut_subset _ _))]
      have h0 : (cut E₄ ({1, 2} : Finset (Fin 4)) \
        (edgesBetween E₄ ({1, 2} : Finset (Fin 4))ᶜ ((order {1, 2})[0]'(by decide)) ∪
         edgesBetween E₄ ((order {1, 2})[(order {1, 2}).length - 1]'(by decide))
           ({1, 2} : Finset (Fin 4))ᶜ)).card = 0 := by decide
      rw [h0]; norm_num
  }⟩⟩

end -- public section

end MetricTSP
