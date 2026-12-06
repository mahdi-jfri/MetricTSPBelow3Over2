module

public import MetricTSP.Hierarchy.Defs
public import MetricTSP.Basic.SpanningTrees
public import MetricTSP.Basic.Measures

import MetricTSP.Hierarchy.Basic

/-!
# Good, bad, and half edge bundles (Section 5.3)

Formalization of **Definition 5.12** (`def:halfedges`, `probabilistic.tex:23–25`) and
**Definition 5.13** (`def:goodedges`, `probabilistic.tex:27–35`):

* `IsHalfEdge H ε₁₂ u v`: a top edge bundle `e = (u, v)` in a degree cut `S ∈ ℋ` is a *half edge*
  (with parameter `ε₁₂` standing for `ε_{1/2}`) if `|x_e - 1/2| ≤ ε₁₂`, where
  `x_e = H.bundleWeight (H.topBundle u v)`.
* `probTwoTwoCond H μ u v`: the conditional probability
  `P_μ[δ(u)_T = δ(v)_T = 2 | u, v trees]`. Under `cond` (`MetricTSP/Basic/Measures.lean`), if
  `P_μ[u, v trees] = 0` then `cond μ _` is the zero function and `probTwoTwoCond H μ u v = 0`.
  Whenever `u, v ∈ ℋ` and `ε_η < 1`, Lemma 2.23 (`lemma_2_23_prob`) ensures
  `P_μ[u, v trees] ≥ 1 - ε_η > 0`, so the conditional probability is always well-defined in the
  regime of Section 5.3.
* `IsGoodTopBundle H μ ε₁₂ u v`: a top edge bundle `e = (u, v)` is *(2-2) good* if either `e` is
  not a half edge, or `e` is a half edge and `P_μ[δ(u)_T = δ(v)_T = 2 | u, v trees] ≥ 3 ε₁₂`.
* `IsBadTopBundle H μ ε₁₂ u v`: the negation of `IsGoodTopBundle H μ ε₁₂ u v` (equivalently, `e`
  is a half edge and `P_μ[δ(u)_T = δ(v)_T = 2 | u, v trees] < 3 ε₁₂`).
* Pair-indexed versions `IsHalfEdgePair`, `IsGoodTopBundlePair`, `IsBadTopBundlePair` on
  `Sym2 (Finset V)` (matching `H.topBundlePairs S` and `H.topCuts e`).
* Conventions of Definition 5.13 (`probabilistic.tex:34–35`):
  - Every bottom edge bundle (i.e., `H.bottomBundle S` for a polygon cut `S ∈ ℋ`) is good
    (`IsGoodBottomBundle H S`).
  - Every edge incident to `u₀` or `v₀` is bad.
  - `IsGoodEdge H μ ε₁₂ e` and `IsBadEdge H μ ε₁₂ e` (and the finset `goodEdges H μ ε₁₂`) classify
    individual edges `e ∈ H.E`: a bottom edge is good, a top edge is good iff its top edge bundle
    is (2-2) good, and an edge incident to `u₀` or `v₀` is bad (matching `E_g` in `payment.tex:97`).

Following the convention of `Hierarchy` (`topBundle`, `IsNearMinCut`), the ambient hypotheses that
`S` is a degree cut and `u, v ∈ H.children S` are distinct are kept explicit at call sites rather
than bundled into `IsHalfEdge` and `IsGoodTopBundle`.
-/

@[expose] public section

namespace MetricTSP

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {x₀ : Sym2 V → ℝ} {u₀ v₀ : V} {ε_η : ℝ}

/-- **Definition 5.12** (`def:halfedges`, `probabilistic.tex:23–25`):
an edge bundle `e = (u, v)` in a degree cut `S ∈ ℋ` is a *half edge* (with threshold `ε₁₂`
standing for `ε_{1/2}`) if `|x_e - 1/2| ≤ ε₁₂`, where `x_e = H.bundleWeight (H.topBundle u v)`. -/
def IsHalfEdge (H : Hierarchy x₀ u₀ v₀ ε_η) (ε₁₂ : ℝ) (u v : Finset V) : Prop :=
  |H.bundleWeight (H.topBundle u v) - 1 / 2| ≤ ε₁₂

theorem isHalfEdge_comm (H : Hierarchy x₀ u₀ v₀ ε_η) (ε₁₂ : ℝ) (u v : Finset V) :
    IsHalfEdge H ε₁₂ u v ↔ IsHalfEdge H ε₁₂ v u := by
  simp only [IsHalfEdge, Hierarchy.topBundle, edgesBetween_comm]

/-- Pair-indexed version of `IsHalfEdge` on unordered pairs `p = s(u, v) : Sym2 (Finset V)`
(matching `H.topBundlePairs S`). -/
def IsHalfEdgePair (H : Hierarchy x₀ u₀ v₀ ε_η) (ε₁₂ : ℝ) (p : Sym2 (Finset V)) : Prop :=
  Sym2.lift ⟨IsHalfEdge H ε₁₂, fun u v => propext (isHalfEdge_comm H ε₁₂ u v)⟩ p

/-- The conditional probability `P_μ[δ(u)_T = δ(v)_T = 2 | u, v trees]` appearing in
Definition 5.13 (`probabilistic.tex:31`).

When `P_μ[u, v trees] = 0`, `cond μ _` is the zero function, so this evaluates to `0`. -/
noncomputable def probTwoTwoCond (H : Hierarchy x₀ u₀ v₀ ε_η) (μ : Finset (Sym2 V) → ℝ)
    (u v : Finset V) : ℝ :=
  prob (cond μ fun T => IsTreeOn H.E u T ∧ IsTreeOn H.E v T)
    (fun T => (cut H.E u ∩ T).card = 2 ∧ (cut H.E v ∩ T).card = 2)

theorem probTwoTwoCond_comm (H : Hierarchy x₀ u₀ v₀ ε_η) (μ : Finset (Sym2 V) → ℝ)
    (u v : Finset V) : probTwoTwoCond H μ u v = probTwoTwoCond H μ v u := by
  classical
  unfold probTwoTwoCond
  have h1 : (fun T => IsTreeOn H.E u T ∧ IsTreeOn H.E v T) =
      (fun T => IsTreeOn H.E v T ∧ IsTreeOn H.E u T) :=
    funext fun T => propext and_comm
  have h2 : (fun T => (cut H.E u ∩ T).card = 2 ∧ (cut H.E v ∩ T).card = 2) =
      (fun T => (cut H.E v ∩ T).card = 2 ∧ (cut H.E u ∩ T).card = 2) :=
    funext fun T => propext and_comm
  rw [h1, h2]

/-- **Definition 5.13** (`def:goodedges`, `probabilistic.tex:27–32`):
a top edge bundle `e = (u, v)` in a degree cut `S ∈ ℋ` is *(2-2) good* (with respect to `μ` and
threshold `ε₁₂ = ε_{1/2}`) if either:
1. `e` is not a half edge, or
2. `e` is a half edge and `P_μ[δ(u)_T = δ(v)_T = 2 | u, v trees] ≥ 3 ε₁₂`.

When `P_μ[u, v trees] = 0`, `probTwoTwoCond H μ u v = 0` by the convention of `cond`; thus for
`ε₁₂ > 0` a half edge with `P_μ[u, v trees] = 0` is not good. -/
def IsGoodTopBundle (H : Hierarchy x₀ u₀ v₀ ε_η) (μ : Finset (Sym2 V) → ℝ) (ε₁₂ : ℝ)
    (u v : Finset V) : Prop :=
  ¬ IsHalfEdge H ε₁₂ u v ∨ (IsHalfEdge H ε₁₂ u v ∧ 3 * ε₁₂ ≤ probTwoTwoCond H μ u v)

theorem isGoodTopBundle_iff (H : Hierarchy x₀ u₀ v₀ ε_η) (μ : Finset (Sym2 V) → ℝ) (ε₁₂ : ℝ)
    (u v : Finset V) :
    IsGoodTopBundle H μ ε₁₂ u v ↔
      ¬ IsHalfEdge H ε₁₂ u v ∨ 3 * ε₁₂ ≤ probTwoTwoCond H μ u v := by
  unfold IsGoodTopBundle
  tauto

theorem isGoodTopBundle_comm (H : Hierarchy x₀ u₀ v₀ ε_η) (μ : Finset (Sym2 V) → ℝ) (ε₁₂ : ℝ)
    (u v : Finset V) :
    IsGoodTopBundle H μ ε₁₂ u v ↔ IsGoodTopBundle H μ ε₁₂ v u := by
  rw [isGoodTopBundle_iff, isGoodTopBundle_iff, isHalfEdge_comm, probTwoTwoCond_comm]

/-- **Definition 5.13** (`def:goodedges`, `probabilistic.tex:33`):
a top edge bundle `e = (u, v)` is *bad* if it is not (2-2) good. -/
def IsBadTopBundle (H : Hierarchy x₀ u₀ v₀ ε_η) (μ : Finset (Sym2 V) → ℝ) (ε₁₂ : ℝ)
    (u v : Finset V) : Prop :=
  ¬ IsGoodTopBundle H μ ε₁₂ u v

theorem isBadTopBundle_iff (H : Hierarchy x₀ u₀ v₀ ε_η) (μ : Finset (Sym2 V) → ℝ) (ε₁₂ : ℝ)
    (u v : Finset V) :
    IsBadTopBundle H μ ε₁₂ u v ↔
      IsHalfEdge H ε₁₂ u v ∧ probTwoTwoCond H μ u v < 3 * ε₁₂ := by
  unfold IsBadTopBundle
  rw [isGoodTopBundle_iff, not_or, not_not, not_le]

theorem isBadTopBundle_comm (H : Hierarchy x₀ u₀ v₀ ε_η) (μ : Finset (Sym2 V) → ℝ) (ε₁₂ : ℝ)
    (u v : Finset V) :
    IsBadTopBundle H μ ε₁₂ u v ↔ IsBadTopBundle H μ ε₁₂ v u := by
  unfold IsBadTopBundle
  rw [isGoodTopBundle_comm]

/-- Pair-indexed version of `IsGoodTopBundle` on unordered pairs `p = s(u, v) : Sym2 (Finset V)`
(matching `H.topBundlePairs S`). -/
def IsGoodTopBundlePair (H : Hierarchy x₀ u₀ v₀ ε_η) (μ : Finset (Sym2 V) → ℝ) (ε₁₂ : ℝ)
    (p : Sym2 (Finset V)) : Prop :=
  Sym2.lift ⟨IsGoodTopBundle H μ ε₁₂, fun u v => propext (isGoodTopBundle_comm H μ ε₁₂ u v)⟩ p

/-- Pair-indexed version of `IsBadTopBundle` on unordered pairs `p = s(u, v) : Sym2 (Finset V)`. -/
def IsBadTopBundlePair (H : Hierarchy x₀ u₀ v₀ ε_η) (μ : Finset (Sym2 V) → ℝ) (ε₁₂ : ℝ)
    (p : Sym2 (Finset V)) : Prop :=
  ¬ IsGoodTopBundlePair H μ ε₁₂ p

/-- **Definition 5.13** (`def:goodedges`, `probabilistic.tex:34`):
every bottom edge bundle `H.bottomBundle S` (for a polygon cut `S ∈ ℋ`) is good. -/
def IsGoodBottomBundle (H : Hierarchy x₀ u₀ v₀ ε_η) (S : Finset V) : Prop :=
  H.IsPolygonCut S

/-- **Definition 5.13** (`def:goodedges`, `probabilistic.tex:27–35`) and `payment.tex:97`:
an individual LP edge `e ∈ H.E` is *good* if either:
- `e` is a bottom edge (`H.IsBottomEdge e`), or
- `e` is a top edge (`H.IsTopEdge e`) belonging to a (2-2) good top edge bundle `(u, v)` of its
  parent degree cut `p(e)`.

In particular, every bottom edge is good, and every edge incident to `u₀` or `v₀` is not internal
and hence not good (i.e., bad). -/
def IsGoodEdge (H : Hierarchy x₀ u₀ v₀ ε_η) (μ : Finset (Sym2 V) → ℝ) (ε₁₂ : ℝ)
    (e : Sym2 V) : Prop :=
  H.IsBottomEdge e ∨
    (H.IsTopEdge e ∧
      ∃ u ∈ H.children (H.edgeParent e), ∃ v ∈ H.children (H.edgeParent e),
        u ≠ v ∧ e ∈ H.topBundle u v ∧ IsGoodTopBundle H μ ε₁₂ u v)

/-- **Definition 5.13** (`def:goodedges`, `probabilistic.tex:33–35`):
an LP edge `e ∈ H.E` is *bad* if it is not good — that is, either `e` is incident to `u₀` or `v₀`,
or `e` is a top edge belonging to a bad top edge bundle. -/
def IsBadEdge (H : Hierarchy x₀ u₀ v₀ ε_η) (μ : Finset (Sym2 V) → ℝ) (ε₁₂ : ℝ)
    (e : Sym2 V) : Prop :=
  e ∈ H.E ∧ ¬ IsGoodEdge H μ ε₁₂ e

open Classical in
/-- The set `E_g` of good LP edges (`payment.tex:97`): all bottom edges together with all edges
belonging to a (2-2) good top edge bundle. -/
noncomputable def goodEdges (H : Hierarchy x₀ u₀ v₀ ε_η) (μ : Finset (Sym2 V) → ℝ)
    (ε₁₂ : ℝ) : Finset (Sym2 V) :=
  H.E.filter (IsGoodEdge H μ ε₁₂)

/-! ### Basic properties of good/bad edges and bundles -/

theorem isHalfEdgePair_mk (H : Hierarchy x₀ u₀ v₀ ε_η) (ε₁₂ : ℝ) (u v : Finset V) :
    IsHalfEdgePair H ε₁₂ s(u, v) ↔ IsHalfEdge H ε₁₂ u v :=
  Iff.rfl

theorem isGoodTopBundlePair_mk (H : Hierarchy x₀ u₀ v₀ ε_η) (μ : Finset (Sym2 V) → ℝ) (ε₁₂ : ℝ)
    (u v : Finset V) :
    IsGoodTopBundlePair H μ ε₁₂ s(u, v) ↔ IsGoodTopBundle H μ ε₁₂ u v :=
  Iff.rfl

theorem isBadTopBundlePair_mk (H : Hierarchy x₀ u₀ v₀ ε_η) (μ : Finset (Sym2 V) → ℝ) (ε₁₂ : ℝ)
    (u v : Finset V) :
    IsBadTopBundlePair H μ ε₁₂ s(u, v) ↔ IsBadTopBundle H μ ε₁₂ u v :=
  Iff.rfl

theorem isGoodEdge_of_isBottomEdge (H : Hierarchy x₀ u₀ v₀ ε_η) (μ : Finset (Sym2 V) → ℝ)
    (ε₁₂ : ℝ) {e : Sym2 V} (he : H.IsBottomEdge e) : IsGoodEdge H μ ε₁₂ e :=
  Or.inl he

theorem not_isGoodEdge_of_mem_u₀_or_v₀ (H : Hierarchy x₀ u₀ v₀ ε_η) (μ : Finset (Sym2 V) → ℝ)
    (ε₁₂ : ℝ) {e : Sym2 V} (h : u₀ ∈ e ∨ v₀ ∈ e) : ¬ IsGoodEdge H μ ε₁₂ e := by
  intro hg
  have hint : H.IsInternalEdge e := by
    rcases hg with hb | ⟨ht, _⟩
    · exact hb.1
    · exact ht.1
  rcases H.isInternalEdge_iff.mp hint with ⟨_, hu₀, hv₀⟩
  rcases h with hu | hv
  · exact hu₀ hu
  · exact hv₀ hv

theorem isBadEdge_of_mem_u₀_or_v₀ (H : Hierarchy x₀ u₀ v₀ ε_η) (μ : Finset (Sym2 V) → ℝ)
    (ε₁₂ : ℝ) {e : Sym2 V} (he : e ∈ H.E) (h : u₀ ∈ e ∨ v₀ ∈ e) : IsBadEdge H μ ε₁₂ e :=
  ⟨he, not_isGoodEdge_of_mem_u₀_or_v₀ H μ ε₁₂ h⟩

theorem mem_goodEdges (H : Hierarchy x₀ u₀ v₀ ε_η) (μ : Finset (Sym2 V) → ℝ)
    (ε₁₂ : ℝ) {e : Sym2 V} : e ∈ goodEdges H μ ε₁₂ ↔ e ∈ H.E ∧ IsGoodEdge H μ ε₁₂ e := by
  classical
  simp [goodEdges]

theorem goodEdges_subset_internal (H : Hierarchy x₀ u₀ v₀ ε_η) (μ : Finset (Sym2 V) → ℝ)
    (ε₁₂ : ℝ) : goodEdges H μ ε₁₂ ⊆ H.E \ cut H.E {u₀, v₀} := by
  intro e he
  rcases (mem_goodEdges H μ ε₁₂).mp he with ⟨_, hb | ⟨ht, _⟩⟩
  · exact hb.1
  · exact ht.1

/-- An edge `e ∈ H.topBundle u v` of a degree cut `S` (with distinct `u, v ∈ H.children S`) is
good iff the top edge bundle `(u, v)` is (2-2) good. -/
theorem isGoodEdge_iff_of_mem_topBundle (H : Hierarchy x₀ u₀ v₀ ε_η) (μ : Finset (Sym2 V) → ℝ)
    (ε₁₂ : ℝ) {S u v : Finset V} (hS : H.IsDegreeCut S)
    (hu : u ∈ H.children S) (hv : v ∈ H.children S) (huv : u ≠ v)
    {e : Sym2 V} (he : e ∈ H.topBundle u v) :
    IsGoodEdge H μ ε₁₂ e ↔ IsGoodTopBundle H μ ε₁₂ u v := by
  have ⟨hint, hpar⟩ := H.edgeParent_eq_of_mem_topBundle hS.1 hu hv huv he
  have htop : H.IsTopEdge e := ⟨hint, hpar.symm ▸ hS⟩
  have hnotbot : ¬ H.IsBottomEdge e := fun hb => hS.2 (hpar ▸ hb.2)
  constructor
  · intro hg
    rcases hg with hb | ⟨_, u', hu', v', hv', huv', he', hgood'⟩
    · exact absurd hb hnotbot
    · rw [hpar] at hu' hv'
      induction e using Sym2.ind with
      | _ a b =>
        rcases mem_edgesBetween.mp he with ⟨_, ⟨hau, hbv⟩ | ⟨hbu, hav⟩⟩ <;>
        rcases mem_edgesBetween.mp he' with ⟨_, ⟨hau', hbv'⟩ | ⟨hbu', hav'⟩⟩
        · have h1 : u = u' := by
            by_contra hne
            exact Finset.disjoint_left.mp (H.children_pairwiseDisjoint S hu hu' hne) hau hau'
          have h2 : v = v' := by
            by_contra hne
            exact Finset.disjoint_left.mp (H.children_pairwiseDisjoint S hv hv' hne) hbv hbv'
          exact h1 ▸ h2 ▸ hgood'
        · have h1 : u = v' := by
            by_contra hne
            exact Finset.disjoint_left.mp (H.children_pairwiseDisjoint S hu hv' hne) hau hav'
          have h2 : v = u' := by
            by_contra hne
            exact Finset.disjoint_left.mp (H.children_pairwiseDisjoint S hv hu' hne) hbv hbu'
          rw [h1, h2, isGoodTopBundle_comm]; exact hgood'
        · have h1 : u = v' := by
            by_contra hne
            exact Finset.disjoint_left.mp (H.children_pairwiseDisjoint S hu hv' hne) hbu hbv'
          have h2 : v = u' := by
            by_contra hne
            exact Finset.disjoint_left.mp (H.children_pairwiseDisjoint S hv hu' hne) hav hau'
          rw [h1, h2, isGoodTopBundle_comm]; exact hgood'
        · have h1 : u = u' := by
            by_contra hne
            exact Finset.disjoint_left.mp (H.children_pairwiseDisjoint S hu hu' hne) hbu hbu'
          have h2 : v = v' := by
            by_contra hne
            exact Finset.disjoint_left.mp (H.children_pairwiseDisjoint S hv hv' hne) hav hav'
          exact h1 ▸ h2 ▸ hgood'
  · intro hgood
    exact Or.inr ⟨htop, u, hpar.symm ▸ hu, v, hpar.symm ▸ hv, huv, he, hgood⟩

end MetricTSP

end -- @[expose] public section
