module

public import MetricTSP.Hierarchy.Defs
public import MetricTSP.GoodEdges.Defs
public import MetricTSP.Basic.Measures
public import MetricTSP.Basic.SpanningTrees

import MetricTSP.Hierarchy.Basic
import MetricTSP.Cuts.Basic
import MetricTSP.Gurvits.UpDownTruncation
import Mathlib.Tactic.Linarith

/-!
# Degree partitioning, 2-1-1 good, and 2-2-2 good edges (Section 5.4)

Formalization of **Definition 5.18** (`def:abcdegpartitioning`, `probabilistic.tex:299–315`),
**Definition 5.19** (`dfn:211happygood`, `probabilistic.tex:320–329`), **Remark 5.20**
(`rem:poly-and-degree-partition`, `probabilistic.tex:330`), and **Definition 5.26**
(`dfn:222happygood`, `probabilistic.tex:382–387`).

## Main definitions
* `IsHeavyDescendant H ε₁₁ u a` and `IsMinimalHeavyDescendant H ε₁₁ u a`: proper descendants
  `a ⊊ u` in `H` with `x(δ(a) ∩ δ(u)) ≥ 1 - ε₁₁`, and inclusion-minimal ones.
* `IsDegreePartition H ε₁₁ u A B C`: **Definition 5.18** (`def:abcdegpartitioning`), partitioning
  `δ(u)` into `(A, B, C)` in the three cases of the paper (two minimal heavy descendants, none,
  or exactly one).
  - Departure from the paper (Case 2, `probabilistic.tex:302`): on `Finset (Sym2 V)` (a simple
    graph without parallel edge copies), edges cannot be split, so Case 2 requires disjoint
    `A, B ⊆ δ(u)` with `x(A), x(B) ≥ 1 - ε₁₁` to already exist in `δ(u)`. Every application in
    Section 7 (`payment.tex:375`, Claim 7.4, Lemma 7.8) invokes Definition 5.18 only on cuts that
    have a heavy proper descendant (Cases 1 and 3) or are polygon cuts (Case 1), where a degree
    partitioning always exists unconditionally without splitting edges
    (`exists_degreePartition_of_isHeavyDescendant`, `exists_degreePartition_of_isPolygonCut`).
    See `README.md`, "Where the proof departs from the paper".
  - Departure from the paper (Eq. (25), `eq:ABCDegParx`, `probabilistic.tex:312`): in Case 3,
    `x(B) = x(δ(u)) - x(A) - x(C)` can reach `1 + ε₁₁ + ε_η`, exceeding the printed upper bound
    `1 + ε_η`. The valid bounds `x(A), x(B) ∈ [1 - ε₁₁, 1 + ε₁₁ + ε_η]` and `x(C) ≤ 2 ε₁₁ + ε_η`
    are proved via `IsDegreePartition.toBalanced` and `IsBalancedCutPartition`. See
    `corrections/paper.md`, "Equation (25), the upper bound on `x(A)` and `x(B)`".
* `IsBalancedCutPartition H ε₁₁ u A B C`: symmetric cut-partition interface (`A, B, C` partition
  `δ(u)` with `x(A), x(B) ≥ 1 - ε₁₁`). Every `IsDegreePartition` satisfies
  `IsBalancedCutPartition`, and all probabilistic lemmas of Section 5.4 and Appendix A rely only
  on this symmetric interface.
* `Is211Happy`, `prob211Happy`, `Is211Good`, `Is211GoodEdge`: **Definition 5.19**
  (`dfn:211happygood`), for a top edge bundle `e = (u, v)` and individual edges in `δ→(u)`.
* `Is222Happy`, `prob222Happy`, `Is222Good`: **Definition 5.26** (`dfn:222happygood`), for two
  top half edge bundles `e = (u, v)` and `f = (v, w)` sharing `v`.

## Main structural results
* `IsDegreePartition.toBalanced`: Eq. (25) (corrected) for all three cases of Definition 5.18.
* `exists_degreePartition_of_isHeavyDescendant` and
  `isDegreePartition_unique_of_isHeavyDescendant`: unconditional existence and canonical uniqueness
  (up to swapping `A, B` in Case 1) whenever `u` has a heavy proper descendant.
* `exists_degreePartition_of_isPolygonCut` and `remark_5_20` (`rem:poly-and-degree-partition`):
  every polygon cut lies in Case 1 of Definition 5.18, its degree partitioning refines its
  polygon partitioning (up to swapping `A, B`), and 2-1-1 happiness implies polygon happiness.
-/

namespace MetricTSP

open Finset

@[expose] public section

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {x₀ : Sym2 V → ℝ} {u₀ v₀ : V} {ε_η : ℝ}

/-! ### Definition 5.18: `(A, B, C)`-Degree Partitioning -/

/-- A proper descendant `a ⊊ u` in `H` is *heavy* for `u` (at threshold `ε₁₁`) if
`x(δ(a) ∩ δ(u)) ≥ 1 - ε₁₁` (Definition 5.18, `probabilistic.tex:300`). -/
def IsHeavyDescendant (H : Hierarchy x₀ u₀ v₀ ε_η) (ε₁₁ : ℝ) (u a : Finset V) : Prop :=
  H.IsProperDescendant a u ∧ 1 - ε₁₁ ≤ ∑ e ∈ cut H.E a ∩ cut H.E u, x₀ e

/-- A *minimal* heavy proper descendant `a ⊊ u` in `H` (Definition 5.18, `probabilistic.tex:300`):
`a` is heavy for `u` and no strict subset `a' ⊊ a` in `H` is also heavy for `u`. -/
def IsMinimalHeavyDescendant (H : Hierarchy x₀ u₀ v₀ ε_η) (ε₁₁ : ℝ) (u a : Finset V) : Prop :=
  IsHeavyDescendant H ε₁₁ u a ∧ ∀ a', IsHeavyDescendant H ε₁₁ u a' → a' ⊆ a → a' = a

/-- **Definition 5.18** (`def:abcdegpartitioning`, `probabilistic.tex:299–308`):
`(A, B, C)` is an `(A, B, C)`-degree partitioning of `δ(u)` (for `u ∈ ℋ` and threshold `ε₁₁`
standing for `ε_{1/1}`) if one of the three cases holds:
1. There exist two distinct minimal heavy proper descendants `a, b ⊊ u` in `ℋ`, with
   `A = δ(a) ∩ δ(u)`, `B = δ(b) ∩ δ(u)`, `C = δ(u) \ (A ∪ B)`.
2. There is no heavy proper descendant `a ⊊ u` in `ℋ`, and `A, B ⊆ δ(u)` are disjoint edge sets
   with `x(A), x(B) ≥ 1 - ε₁₁` and `C = δ(u) \ (A ∪ B)`.
3. There is a unique minimal heavy proper descendant `a ⊊ u` in `ℋ`; letting `a' ∈ 𝒜(u)` be the
   unique child of `u` containing `a`, `A = δ(a) ∩ δ(u)`, `C = (δ(a') ∩ δ(u)) \ δ(a)`, and
   `B = (δ(u) \ A) \ C`.

Departure from the paper: in Case 2, edges are not split into parallel copies (see the module
docstring and `README.md`, "Where the proof departs from the paper"). In Case 3, `x(B)` can be up
to `1 + ε₁₁ + ε_η` rather than `1 + ε_η` (see `corrections/paper.md`, "Equation (25), the upper
bound on `x(A)` and `x(B)`"). -/
def IsDegreePartition (H : Hierarchy x₀ u₀ v₀ ε_η) (ε₁₁ : ℝ) (u : Finset V)
    (A B C : Finset (Sym2 V)) : Prop :=
  (∃ a b, a ≠ b ∧ IsMinimalHeavyDescendant H ε₁₁ u a ∧ IsMinimalHeavyDescendant H ε₁₁ u b ∧
    A = cut H.E a ∩ cut H.E u ∧ B = cut H.E b ∩ cut H.E u ∧ C = cut H.E u \ (A ∪ B)) ∨
  ((∀ a, ¬ IsHeavyDescendant H ε₁₁ u a) ∧
    A ⊆ cut H.E u ∧ B ⊆ cut H.E u ∧ Disjoint A B ∧
    1 - ε₁₁ ≤ ∑ e ∈ A, x₀ e ∧ 1 - ε₁₁ ≤ ∑ e ∈ B, x₀ e ∧
    C = cut H.E u \ (A ∪ B)) ∨
  (∃ a a', IsMinimalHeavyDescendant H ε₁₁ u a ∧
    (∀ b, IsMinimalHeavyDescendant H ε₁₁ u b → b = a) ∧
    a' ∈ H.children u ∧ a ⊆ a' ∧
    A = cut H.E a ∩ cut H.E u ∧
    C = (cut H.E a' ∩ cut H.E u) \ cut H.E a ∧
    B = (cut H.E u \ A) \ C)

/-- Symmetric balanced cut-partition interface for `δ(u)`: pairwise disjoint `A, B, C ⊆ δ(u)`
covering `δ(u)` with `x(A) ≥ 1 - ε₁₁` and `x(B) ≥ 1 - ε₁₁`.

Every `IsDegreePartition` satisfies `IsBalancedCutPartition` (when `x₀` is Held–Karp feasible,
`u ∈ H.cuts`, and `ε_η ≤ ε₁₁`), and `IsBalancedCutPartition` is symmetric in `A` and `B`. -/
structure IsBalancedCutPartition (H : Hierarchy x₀ u₀ v₀ ε_η) (ε₁₁ : ℝ) (u : Finset V)
    (A B C : Finset (Sym2 V)) : Prop where
  A_subset : A ⊆ cut H.E u
  B_subset : B ⊆ cut H.E u
  C_subset : C ⊆ cut H.E u
  disjoint_AB : Disjoint A B
  disjoint_AC : Disjoint A C
  disjoint_BC : Disjoint B C
  union_eq : A ∪ B ∪ C = cut H.E u
  weight_A_ge : 1 - ε₁₁ ≤ ∑ e ∈ A, x₀ e
  weight_B_ge : 1 - ε₁₁ ≤ ∑ e ∈ B, x₀ e

/-! ### Definition 5.19: 2-1-1 Happy and 2-1-1 Good -/

/-- **Definition 5.19** (`dfn:211happygood`, `probabilistic.tex:320–325`):
for a top edge bundle `e = (u, v)` and a degree partitioning `(A, B, C)` of `δ(u)`, `e` is
*2-1-1 happy with respect to `u`* for a tree `T` if `A_T = 1`, `B_T = 1`, `C_T = 0`,
`δ(v)_T = 2`, and both `u` and `v` are trees in `T`. -/
def Is211Happy (H : Hierarchy x₀ u₀ v₀ ε_η) (A B C : Finset (Sym2 V))
    (u v : Finset V) (T : Finset (Sym2 V)) : Prop :=
  (A ∩ T).card = 1 ∧ (B ∩ T).card = 1 ∧ (C ∩ T).card = 0 ∧
    (cut H.E v ∩ T).card = 2 ∧ IsTreeOn H.E u T ∧ IsTreeOn H.E v T

/-- The probability `P_μ[e is 2-1-1 happy with respect to u]` in Definition 5.19
(`probabilistic.tex:327`). -/
noncomputable def prob211Happy (H : Hierarchy x₀ u₀ v₀ ε_η) (μ : Finset (Sym2 V) → ℝ)
    (A B C : Finset (Sym2 V)) (u v : Finset V) : ℝ :=
  prob μ (Is211Happy H A B C u v)

/-- **Definition 5.19** (`dfn:211happygood`, `probabilistic.tex:327`):
a top edge bundle `e = (u, v)` is *2-1-1 good with respect to `u`* (for degree partitioning
`(A, B, C)` of `δ(u)` and threshold `p`) if `P_μ[e is 2-1-1 happy w.r.t. u] ≥ p`. -/
def Is211Good (H : Hierarchy x₀ u₀ v₀ ε_η) (μ : Finset (Sym2 V) → ℝ) (p : ℝ)
    (A B C : Finset (Sym2 V)) (u v : Finset V) : Prop :=
  p ≤ prob211Happy H μ A B C u v

/-- An individual edge `e ∈ δ→(u)` is *2-1-1 good with respect to `u`* (for degree partitioning
`(A, B, C)` of `δ(u)` and threshold `p`) if it belongs to a top edge bundle `(u, v)` with
`v ∈ 𝒜(p(u)) \ {u}` that is 2-1-1 good with respect to `u`. -/
def Is211GoodEdge (H : Hierarchy x₀ u₀ v₀ ε_η) (μ : Finset (Sym2 V) → ℝ) (p : ℝ)
    (A B C : Finset (Sym2 V)) (u : Finset V) (e : Sym2 V) : Prop :=
  ∃ v ∈ H.children (H.parent u), v ≠ u ∧ e ∈ H.topBundle u v ∧ Is211Good H μ p A B C u v

/-! ### Definition 5.26: 2-2-2 Happy and 2-2-2 Good -/

/-- **Definition 5.26** (`dfn:222happygood`, `probabilistic.tex:382–385`):
top half edge bundles `e = (u, v)` and `f = (v, w)` (with `p(e) = p(f)`) are
*2-2-2 happy with respect to `v`* for a tree `T` if `δ(u)_T = δ(v)_T = δ(w)_T = 2` and
`u, v, w` are all trees in `T`. -/
def Is222Happy (H : Hierarchy x₀ u₀ v₀ ε_η) (u v w : Finset V) (T : Finset (Sym2 V)) : Prop :=
  (cut H.E u ∩ T).card = 2 ∧ (cut H.E v ∩ T).card = 2 ∧ (cut H.E w ∩ T).card = 2 ∧
    IsTreeOn H.E u T ∧ IsTreeOn H.E v T ∧ IsTreeOn H.E w T

/-- The probability `P_μ[e, f are 2-2-2 happy with respect to v]` in Definition 5.26
(`probabilistic.tex:386`). -/
noncomputable def prob222Happy (H : Hierarchy x₀ u₀ v₀ ε_η) (μ : Finset (Sym2 V) → ℝ)
    (u v w : Finset V) : ℝ :=
  prob μ (Is222Happy H u v w)

/-- **Definition 5.26** (`dfn:222happygood`, `probabilistic.tex:386`):
top half edge bundles `e = (u, v)` and `f = (v, w)` are *2-2-2 good with respect to `v`*
(at threshold `p`) if `P_μ[e, f are 2-2-2 happy w.r.t. v] ≥ p`. -/
def Is222Good (H : Hierarchy x₀ u₀ v₀ ε_η) (μ : Finset (Sym2 V) → ℝ) (p : ℝ)
    (u v w : Finset V) : Prop :=
  p ≤ prob222Happy H μ u v w

end -- @[expose] public section

public section

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {x₀ : Sym2 V → ℝ} {u₀ v₀ : V} {ε_η : ℝ}

/-! ### Symmetry and weight bounds for `IsBalancedCutPartition` -/

theorem IsBalancedCutPartition.symm {H : Hierarchy x₀ u₀ v₀ ε_η} {ε₁₁ : ℝ} {u : Finset V}
    {A B C : Finset (Sym2 V)} (h : IsBalancedCutPartition H ε₁₁ u A B C) :
    IsBalancedCutPartition H ε₁₁ u B A C where
  A_subset := h.B_subset
  B_subset := h.A_subset
  C_subset := h.C_subset
  disjoint_AB := h.disjoint_AB.symm
  disjoint_AC := h.disjoint_BC
  disjoint_BC := h.disjoint_AC
  union_eq := by rw [Finset.union_comm B A]; exact h.union_eq
  weight_A_ge := h.weight_B_ge
  weight_B_ge := h.weight_A_ge

theorem IsBalancedCutPartition.weight_sum_eq {H : Hierarchy x₀ u₀ v₀ ε_η} {ε₁₁ : ℝ} {u : Finset V}
    {A B C : Finset (Sym2 V)} (h : IsBalancedCutPartition H ε₁₁ u A B C) :
    (∑ e ∈ A, x₀ e) + (∑ e ∈ B, x₀ e) + (∑ e ∈ C, x₀ e) = ∑ e ∈ cut H.E u, x₀ e := by
  rw [← sum_union h.disjoint_AB, ← sum_union (Finset.disjoint_union_left.mpr ⟨h.disjoint_AC, h.disjoint_BC⟩),
    h.union_eq]

theorem IsBalancedCutPartition.weight_C_le {H : Hierarchy x₀ u₀ v₀ ε_η} {ε₁₁ : ℝ} {u : Finset V}
    {A B C : Finset (Sym2 V)} (h : IsBalancedCutPartition H ε₁₁ u A B C) (hu : u ∈ H.cuts) :
    ∑ e ∈ C, x₀ e ≤ 2 * ε₁₁ + ε_η := by
  have hsum := h.weight_sum_eq
  have hcut : ∑ e ∈ cut H.E u, x₀ e ≤ 2 + ε_η := H.nearMinCut u hu
  linarith [h.weight_A_ge, h.weight_B_ge]

theorem IsBalancedCutPartition.weight_A_add_C_le {H : Hierarchy x₀ u₀ v₀ ε_η} {ε₁₁ : ℝ}
    {u : Finset V} {A B C : Finset (Sym2 V)} (h : IsBalancedCutPartition H ε₁₁ u A B C)
    (hu : u ∈ H.cuts) :
    (∑ e ∈ A, x₀ e) + (∑ e ∈ C, x₀ e) ≤ 1 + ε₁₁ + ε_η := by
  have hsum := h.weight_sum_eq
  have hcut : ∑ e ∈ cut H.E u, x₀ e ≤ 2 + ε_η := H.nearMinCut u hu
  linarith [h.weight_B_ge]

theorem IsBalancedCutPartition.weight_B_add_C_le {H : Hierarchy x₀ u₀ v₀ ε_η} {ε₁₁ : ℝ}
    {u : Finset V} {A B C : Finset (Sym2 V)} (h : IsBalancedCutPartition H ε₁₁ u A B C)
    (hu : u ∈ H.cuts) :
    (∑ e ∈ B, x₀ e) + (∑ e ∈ C, x₀ e) ≤ 1 + ε₁₁ + ε_η :=
  h.symm.weight_A_add_C_le hu

theorem IsBalancedCutPartition.weight_A_le {H : Hierarchy x₀ u₀ v₀ ε_η} {ε₁₁ : ℝ} {u : Finset V}
    {A B C : Finset (Sym2 V)} (h : IsBalancedCutPartition H ε₁₁ u A B C)
    (hx₀ : IsHeldKarpFeasible x₀) (hu : u ∈ H.cuts) :
    ∑ e ∈ A, x₀ e ≤ 1 + ε₁₁ + ε_η := by
  have hC : 0 ≤ ∑ e ∈ C, x₀ e := sum_nonneg fun e _ => hx₀.2.2.1 e
  linarith [h.weight_A_add_C_le hu]

theorem IsBalancedCutPartition.weight_B_le {H : Hierarchy x₀ u₀ v₀ ε_η} {ε₁₁ : ℝ} {u : Finset V}
    {A B C : Finset (Sym2 V)} (h : IsBalancedCutPartition H ε₁₁ u A B C)
    (hx₀ : IsHeldKarpFeasible x₀) (hu : u ∈ H.cuts) :
    ∑ e ∈ B, x₀ e ≤ 1 + ε₁₁ + ε_η :=
  h.symm.weight_A_le hx₀ hu

/-! ### Symmetry of 2-1-1 and 2-2-2 predicates -/

theorem is211Happy_comm_AB (H : Hierarchy x₀ u₀ v₀ ε_η) (A B C : Finset (Sym2 V))
    (u v : Finset V) (T : Finset (Sym2 V)) :
    Is211Happy H A B C u v T ↔ Is211Happy H B A C u v T := by
  unfold Is211Happy
  tauto

theorem prob211Happy_comm_AB (H : Hierarchy x₀ u₀ v₀ ε_η) (μ : Finset (Sym2 V) → ℝ)
    (A B C : Finset (Sym2 V)) (u v : Finset V) :
    prob211Happy H μ A B C u v = prob211Happy H μ B A C u v :=
  prob_congr fun T _ => is211Happy_comm_AB H A B C u v T

theorem is211Good_comm_AB (H : Hierarchy x₀ u₀ v₀ ε_η) (μ : Finset (Sym2 V) → ℝ) (p : ℝ)
    (A B C : Finset (Sym2 V)) (u v : Finset V) :
    Is211Good H μ p A B C u v ↔ Is211Good H μ p B A C u v := by
  unfold Is211Good
  rw [prob211Happy_comm_AB]

theorem is211GoodEdge_comm_AB (H : Hierarchy x₀ u₀ v₀ ε_η) (μ : Finset (Sym2 V) → ℝ) (p : ℝ)
    (A B C : Finset (Sym2 V)) (u : Finset V) (e : Sym2 V) :
    Is211GoodEdge H μ p A B C u e ↔ Is211GoodEdge H μ p B A C u e := by
  unfold Is211GoodEdge
  simp_rw [is211Good_comm_AB]

theorem is222Happy_comm_uw (H : Hierarchy x₀ u₀ v₀ ε_η) (u v w : Finset V) (T : Finset (Sym2 V)) :
    Is222Happy H u v w T ↔ Is222Happy H w v u T := by
  unfold Is222Happy
  tauto

theorem prob222Happy_comm_uw (H : Hierarchy x₀ u₀ v₀ ε_η) (μ : Finset (Sym2 V) → ℝ)
    (u v w : Finset V) :
    prob222Happy H μ u v w = prob222Happy H μ w v u :=
  prob_congr fun T _ => is222Happy_comm_uw H u v w T

theorem is222Good_comm_uw (H : Hierarchy x₀ u₀ v₀ ε_η) (μ : Finset (Sym2 V) → ℝ) (p : ℝ)
    (u v w : Finset V) :
    Is222Good H μ p u v w ↔ Is222Good H μ p w v u := by
  unfold Is222Good
  rw [prob222Happy_comm_uw]

/-- An edge `e ∈ H.topBundle u v` (for distinct children `u, v ∈ 𝒜(S)` of `S = p(u)`) is
2-1-1 good with respect to `u` iff the bundle `(u, v)` is 2-1-1 good with respect to `u`. -/
theorem is211GoodEdge_iff_of_mem_topBundle (H : Hierarchy x₀ u₀ v₀ ε_η) (μ : Finset (Sym2 V) → ℝ)
    (p : ℝ) (A B C : Finset (Sym2 V)) {S u v : Finset V} (hS : S ∈ H.cuts)
    (hu : u ∈ H.children S) (hv : v ∈ H.children S) (huv : u ≠ v)
    {e : Sym2 V} (he : e ∈ H.topBundle u v) :
    Is211GoodEdge H μ p A B C u e ↔ Is211Good H μ p A B C u v := by
  have hpar : H.parent u = S := ((H.mem_children_iff hS).mp hu).2.2
  constructor
  · rintro ⟨w, hw, hwu, hew, hgood⟩
    rw [hpar] at hw
    have hvw : v = w := by
      induction e using Sym2.ind with
      | _ x y =>
        rcases mem_edgesBetween.mp he with ⟨_, ⟨hxu, hyv⟩ | ⟨hyu, hxv⟩⟩ <;>
        rcases mem_edgesBetween.mp hew with ⟨_, ⟨hxu', hyw⟩ | ⟨hyu', hxw⟩⟩
        · by_contra hne
          exact Finset.disjoint_left.mp (H.children_pairwiseDisjoint S hv hw hne) hyv hyw
        · exact absurd hyv (Finset.disjoint_left.mp (H.children_pairwiseDisjoint S hu hv huv) hyu')
        · exact absurd hxv (Finset.disjoint_left.mp (H.children_pairwiseDisjoint S hu hv huv) hxu')
        · by_contra hne
          exact Finset.disjoint_left.mp (H.children_pairwiseDisjoint S hv hw hne) hxv hxw
    exact hvw ▸ hgood
  · intro hgood
    exact ⟨v, hpar.symm ▸ hv, huv.symm, he, hgood⟩

/-! ### Cut-intersection bound and `IsDegreePartition.toBalanced` -/

/-- For any proper descendant `a ⊊ u` in `H` (`a, u ∈ ℋ`) and Held–Karp feasible `x₀`,
`x(δ(a) ∩ δ(u)) ≤ 1 + ε_η` (consequence of Lemma 2.7 / `sum_cut_add_of_disjoint`). -/
theorem cut_inter_cut_weight_le (H : Hierarchy x₀ u₀ v₀ ε_η) (hx₀ : IsHeldKarpFeasible x₀)
    {a u : Finset V} (ha : a ∈ H.cuts) (hu : u ∈ H.cuts) (hau : a ⊂ u) :
    ∑ e ∈ cut H.E a ∩ cut H.E u, x₀ e ≤ 1 + ε_η := by
  have hsub : a ⊆ u := hau.subset
  have hdisj : Disjoint a (u \ a) := Finset.disjoint_sdiff
  have hunion : a ∪ (u \ a) = u := Finset.union_sdiff_of_subset hsub
  have hne : (u \ a).Nonempty := Finset.sdiff_nonempty.mpr hau.not_subset
  have hu0 : u₀ ∉ u \ a := fun h => H.u₀_not_mem u hu (Finset.mem_sdiff.mp h).1
  have hv0 : v₀ ∉ u \ a := fun h => H.v₀_not_mem u hu (Finset.mem_sdiff.mp h).1
  have h2 : 2 ≤ ∑ e ∈ cut H.E (u \ a), x₀ e :=
    (weightedGraphOfHeldKarp x₀ u₀ v₀ hx₀).two_le_cut' hne hu0 hv0
  -- `x(δ(a)) + x(δ(u \ a)) = x(δ(u)) + 2 x(E(a, u \ a))`, and `δ(a) = (δ(a) ∩ δ(u)) ⊔ E(a, u \ a)`.
  have hadd := sum_cut_add_of_disjoint H.E x₀ hdisj
  rw [hunion] at hadd
  have hsplit : cut H.E a = (cut H.E a ∩ cut H.E u) ∪ edgesBetween H.E a (u \ a) := by
    rw [← cut_sdiff_cut_of_subset H.E hsub]
    ext e; simp only [mem_union, mem_inter, mem_sdiff]; tauto
  have hdisj_e : Disjoint (cut H.E a ∩ cut H.E u) (edgesBetween H.E a (u \ a)) := by
    rw [← cut_sdiff_cut_of_subset H.E hsub]
    exact disjoint_sdiff_self_right.mono_left inter_subset_right
  have hsum_a : ∑ e ∈ cut H.E a, x₀ e =
      (∑ e ∈ cut H.E a ∩ cut H.E u, x₀ e) + ∑ e ∈ edgesBetween H.E a (u \ a), x₀ e := by
    conv_lhs => rw [hsplit]
    exact sum_union hdisj_e
  have ha_le : ∑ e ∈ cut H.E a, x₀ e ≤ 2 + ε_η := H.nearMinCut a ha
  have hu_le : ∑ e ∈ cut H.E u, x₀ e ≤ 2 + ε_η := H.nearMinCut u hu
  linarith

/-- Two distinct minimal heavy proper descendants of `u` are disjoint. -/
theorem disjoint_of_isMinimalHeavyDescendant {H : Hierarchy x₀ u₀ v₀ ε_η} {ε₁₁ : ℝ}
    {u a b : Finset V} (hab : a ≠ b)
    (ha : IsMinimalHeavyDescendant H ε₁₁ u a) (hb : IsMinimalHeavyDescendant H ε₁₁ u b) :
    Disjoint a b := by
  rcases H.laminar a ha.1.1.1 b hb.1.1.1 with hsub | hsub | hdisj
  · exact absurd (hb.2 a ha.1 hsub) hab
  · exact absurd (ha.2 b hb.1 hsub) hab.symm
  · exact hdisj

/-- Every degree partitioning `(A, B, C)` of `δ(u)` (Definition 5.18) satisfies the balanced
cut-partition properties (`IsBalancedCutPartition`), yielding Eq. (25) (corrected):
`x(A), x(B) ∈ [1 - ε₁₁, 1 + ε₁₁ + ε_η]` and `x(C) ≤ 2 ε₁₁ + ε_η`. -/
theorem IsDegreePartition.toBalanced_max {H : Hierarchy x₀ u₀ v₀ ε_η} {ε₁₁ : ℝ} {u : Finset V}
    {A B C : Finset (Sym2 V)} (hP : IsDegreePartition H ε₁₁ u A B C)
    (hx₀ : IsHeldKarpFeasible x₀) (hu : u ∈ H.cuts) :
    IsBalancedCutPartition H (max ε₁₁ ε_η) u A B C := by
  have hle1 : 1 - max ε₁₁ ε_η ≤ 1 - ε₁₁ := by linarith [le_max_left ε₁₁ ε_η]
  have hle2 : 1 - max ε₁₁ ε_η ≤ 1 - ε_η := by linarith [le_max_right ε₁₁ ε_η]
  rcases hP with
    ⟨a, b, hab, ha, hb, rfl, rfl, rfl⟩ |
    ⟨_, hAsub, hBsub, hAB, hAw, hBw, rfl⟩ |
    ⟨a, a', ha, _, ha'_child, haa', rfl, rfl, rfl⟩
  · have hdisj_ab : Disjoint a b := disjoint_of_isMinimalHeavyDescendant hab ha hb
    have hdisj_AB : Disjoint (cut H.E a ∩ cut H.E u) (cut H.E b ∩ cut H.E u) := by
      rw [cut_inter_cut_of_subset H.E ha.1.1.2.2.subset,
        cut_inter_cut_of_subset H.E hb.1.1.2.2.subset]
      exact disjoint_edgesBetween (Or.inl hdisj_ab)
        (Or.inl (disjoint_compl_right.mono_left ha.1.1.2.2.subset))
    refine ⟨inter_subset_right, inter_subset_right, sdiff_subset, hdisj_AB,
      disjoint_sdiff_self_right.mono_left subset_union_left,
      disjoint_sdiff_self_right.mono_left subset_union_right,
      union_sdiff_of_subset (union_subset inter_subset_right inter_subset_right),
      hle1.trans ha.1.2, hle1.trans hb.1.2⟩
  · exact ⟨hAsub, hBsub, sdiff_subset, hAB,
      disjoint_sdiff_self_right.mono_left subset_union_left,
      disjoint_sdiff_self_right.mono_left subset_union_right,
      union_sdiff_of_subset (union_subset hAsub hBsub), hle1.trans hAw, hle1.trans hBw⟩
  · have ha'_cut : a' ∈ H.cuts := H.children_subset_cuts u ha'_child
    have ha'_ss : a' ⊂ u := H.child_ssubset ha'_child
    have hA_sub_a' : cut H.E a ∩ cut H.E u ⊆ cut H.E a' ∩ cut H.E u := by
      rw [cut_inter_cut_of_subset H.E ha.1.1.2.2.subset,
        cut_inter_cut_of_subset H.E ha'_ss.subset]
      exact edgesBetween_mono haa' subset_rfl
    have hdisj_AC : Disjoint (cut H.E a ∩ cut H.E u) ((cut H.E a' ∩ cut H.E u) \ cut H.E a) :=
      disjoint_sdiff_self_right.mono_left inter_subset_left
    have hB_eq : (cut H.E u \ (cut H.E a ∩ cut H.E u)) \ ((cut H.E a' ∩ cut H.E u) \ cut H.E a) =
        cut H.E u \ (cut H.E a' ∩ cut H.E u) := by
      ext e
      simp only [mem_sdiff, mem_inter]
      constructor
      · rintro ⟨⟨hu_e, hnot_a⟩, hnot_c⟩
        refine ⟨hu_e, fun ⟨ha'_e, _⟩ => ?_⟩
        by_cases ha_e : e ∈ cut H.E a
        · exact hnot_a ⟨ha_e, hu_e⟩
        · exact hnot_c ⟨⟨ha'_e, hu_e⟩, ha_e⟩
      · rintro ⟨hu_e, hnot_a'⟩
        refine ⟨⟨hu_e, fun ⟨ha_e, _⟩ =>
          hnot_a' (mem_inter.mp (hA_sub_a' (mem_inter.mpr ⟨ha_e, hu_e⟩)))⟩,
          fun ⟨ha'_e, _⟩ => hnot_a' ha'_e⟩
    have hdisj_AB : Disjoint (cut H.E a ∩ cut H.E u)
        ((cut H.E u \ (cut H.E a ∩ cut H.E u)) \ ((cut H.E a' ∩ cut H.E u) \ cut H.E a)) := by
      rw [hB_eq]; exact disjoint_sdiff_self_right.mono_left hA_sub_a'
    have hdisj_BC : Disjoint
        ((cut H.E u \ (cut H.E a ∩ cut H.E u)) \ ((cut H.E a' ∩ cut H.E u) \ cut H.E a))
        ((cut H.E a' ∩ cut H.E u) \ cut H.E a) := by
      rw [hB_eq]; exact disjoint_sdiff_self_left.mono_right sdiff_subset
    have hunion :
        (cut H.E a ∩ cut H.E u) ∪
        ((cut H.E u \ (cut H.E a ∩ cut H.E u)) \ ((cut H.E a' ∩ cut H.E u) \ cut H.E a)) ∪
        ((cut H.E a' ∩ cut H.E u) \ cut H.E a) = cut H.E u := by
      rw [hB_eq]
      ext e; simp only [mem_union, mem_sdiff, mem_inter]
      constructor
      · rintro ((⟨_, h⟩ | ⟨h, _⟩) | ⟨⟨_, h⟩, _⟩) <;> exact h
      · intro he
        by_cases ha'e : e ∈ cut H.E a'
        · by_cases hae : e ∈ cut H.E a
          · exact Or.inl (Or.inl ⟨hae, he⟩)
          · exact Or.inr ⟨⟨ha'e, he⟩, hae⟩
        · exact Or.inl (Or.inr ⟨he, fun h => ha'e h.1⟩)
    have hBw : 1 - max ε₁₁ ε_η ≤ ∑ e ∈
        ((cut H.E u \ (cut H.E a ∩ cut H.E u)) \ ((cut H.E a' ∩ cut H.E u) \ cut H.E a)), x₀ e := by
      rw [hB_eq]
      have hcut_u : 2 ≤ ∑ e ∈ cut H.E u, x₀ e := H.two_le_cut_of_isHeldKarpFeasible hx₀ hu
      have ha'_le : ∑ e ∈ cut H.E a' ∩ cut H.E u, x₀ e ≤ 1 + ε_η :=
        cut_inter_cut_weight_le H hx₀ ha'_cut hu ha'_ss
      have hsum_split : (∑ e ∈ cut H.E a' ∩ cut H.E u, x₀ e) +
          (∑ e ∈ cut H.E u \ (cut H.E a' ∩ cut H.E u), x₀ e) = ∑ e ∈ cut H.E u, x₀ e := by
        rw [← sum_union disjoint_sdiff_self_right, union_sdiff_of_subset inter_subset_right]
      linarith
    exact ⟨inter_subset_right, sdiff_subset.trans sdiff_subset, sdiff_subset.trans inter_subset_right,
      hdisj_AB, hdisj_AC, hdisj_BC, hunion, hle1.trans ha.1.2, hBw⟩

theorem IsDegreePartition.toBalanced {H : Hierarchy x₀ u₀ v₀ ε_η} {ε₁₁ : ℝ} {u : Finset V}
    {A B C : Finset (Sym2 V)} (hP : IsDegreePartition H ε₁₁ u A B C)
    (hx₀ : IsHeldKarpFeasible x₀) (hu : u ∈ H.cuts) (hη : ε_η ≤ ε₁₁) :
    IsBalancedCutPartition H ε₁₁ u A B C := by
  have h := hP.toBalanced_max hx₀ hu
  rwa [max_eq_left hη] at h

/-! ### Existence and uniqueness in Cases 1 and 3 (and for polygon cuts) -/

/-- Every heavy proper descendant `w ⊊ u` contains a minimal heavy proper descendant `a ⊆ w`. -/
theorem exists_minimalHeavyDescendant_subset {H : Hierarchy x₀ u₀ v₀ ε_η} {ε₁₁ : ℝ}
    {u w : Finset V} (hw : IsHeavyDescendant H ε₁₁ u w) :
    ∃ a, IsMinimalHeavyDescendant H ε₁₁ u a ∧ a ⊆ w := by
  classical
  let cand := H.cuts.filter fun a => IsHeavyDescendant H ε₁₁ u a ∧ a ⊆ w
  have hne : cand.Nonempty := ⟨w, mem_filter.mpr ⟨hw.1.1, hw, subset_rfl⟩⟩
  obtain ⟨a, ha_mem, ha_min⟩ := cand.exists_min_image Finset.card hne
  rcases mem_filter.mp ha_mem with ⟨_, ha_heavy, haw⟩
  refine ⟨a, ⟨ha_heavy, fun a' ha' ha'a => ?_⟩, haw⟩
  have ha'_mem : a' ∈ cand := mem_filter.mpr ⟨ha'.1.1, ha', ha'a.trans haw⟩
  exact Finset.eq_of_subset_of_card_le ha'a (ha_min a' ha'_mem)

/-- Under `3 * ε₁₁ + ε_η < 1`, a cut `u ∈ ℋ` has at most two minimal heavy proper descendants. -/
theorem minimalHeavyDescendant_eq_or_eq {H : Hierarchy x₀ u₀ v₀ ε_η} {ε₁₁ : ℝ}
    (hx₀ : IsHeldKarpFeasible x₀) {u a b c : Finset V} (hu : u ∈ H.cuts)
    (hsmall : 3 * ε₁₁ + ε_η < 1)
    (ha : IsMinimalHeavyDescendant H ε₁₁ u a)
    (hb : IsMinimalHeavyDescendant H ε₁₁ u b)
    (hc : IsMinimalHeavyDescendant H ε₁₁ u c)
    (hab : a ≠ b) : c = a ∨ c = b := by
  by_contra h
  push Not at h
  rcases h with ⟨hca, hcb⟩
  have hAB : Disjoint (cut H.E a ∩ cut H.E u) (cut H.E b ∩ cut H.E u) := by
    rw [cut_inter_cut_of_subset H.E ha.1.1.2.2.subset,
      cut_inter_cut_of_subset H.E hb.1.1.2.2.subset]
    exact disjoint_edgesBetween (Or.inl (disjoint_of_isMinimalHeavyDescendant hab ha hb))
      (Or.inl (disjoint_compl_right.mono_left ha.1.1.2.2.subset))
  have hAC : Disjoint (cut H.E a ∩ cut H.E u) (cut H.E c ∩ cut H.E u) := by
    rw [cut_inter_cut_of_subset H.E ha.1.1.2.2.subset,
      cut_inter_cut_of_subset H.E hc.1.1.2.2.subset]
    exact disjoint_edgesBetween (Or.inl (disjoint_of_isMinimalHeavyDescendant hca.symm ha hc))
      (Or.inl (disjoint_compl_right.mono_left ha.1.1.2.2.subset))
  have hBC : Disjoint (cut H.E b ∩ cut H.E u) (cut H.E c ∩ cut H.E u) := by
    rw [cut_inter_cut_of_subset H.E hb.1.1.2.2.subset,
      cut_inter_cut_of_subset H.E hc.1.1.2.2.subset]
    exact disjoint_edgesBetween (Or.inl (disjoint_of_isMinimalHeavyDescendant hcb.symm hb hc))
      (Or.inl (disjoint_compl_right.mono_left hb.1.1.2.2.subset))
  have hsub : (cut H.E a ∩ cut H.E u) ∪ (cut H.E b ∩ cut H.E u) ∪ (cut H.E c ∩ cut H.E u) ⊆
      cut H.E u :=
    union_subset (union_subset inter_subset_right inter_subset_right) inter_subset_right
  have hsum_le :
      (∑ e ∈ cut H.E a ∩ cut H.E u, x₀ e) + (∑ e ∈ cut H.E b ∩ cut H.E u, x₀ e) +
        (∑ e ∈ cut H.E c ∩ cut H.E u, x₀ e) ≤ ∑ e ∈ cut H.E u, x₀ e := by
    rw [← sum_union hAB, ← sum_union (Finset.disjoint_union_left.mpr ⟨hAC, hBC⟩)]
    exact sum_le_sum_of_subset_of_nonneg hsub fun e _ _ => hx₀.2.2.1 e
  have hu_le : ∑ e ∈ cut H.E u, x₀ e ≤ 2 + ε_η := H.nearMinCut u hu
  linarith [ha.1.2, hb.1.2, hc.1.2]

/-- Unconditional existence of a degree partitioning whenever `u ∈ ℋ` has a heavy proper
descendant `w ⊊ u` (Cases 1 and 3 of Definition 5.18). Moreover, `A ⊆ δ(w) ∩ δ(u)` and
`B` is disjoint from `δ(w)` (as used in `payment.tex:375` and Claim 7.4 `claim:211`). -/
theorem exists_degreePartition_of_isHeavyDescendant (H : Hierarchy x₀ u₀ v₀ ε_η)
    (hx₀ : IsHeldKarpFeasible x₀) {ε₁₁ : ℝ} {u w : Finset V} (hu : u ∈ H.cuts)
    (hw : IsHeavyDescendant H ε₁₁ u w) (hsmall : 2 * ε₁₁ + ε_η < 1) :
    ∃ A B C, IsDegreePartition H ε₁₁ u A B C ∧
      A ⊆ cut H.E w ∩ cut H.E u ∧ Disjoint B (cut H.E w) := by
  obtain ⟨a, ha, haw⟩ := exists_minimalHeavyDescendant_subset hw
  have hA_sub_w : cut H.E a ∩ cut H.E u ⊆ cut H.E w ∩ cut H.E u := by
    rw [cut_inter_cut_of_subset H.E ha.1.1.2.2.subset,
      cut_inter_cut_of_subset H.E hw.1.2.2.subset]
    exact edgesBetween_mono haw subset_rfl
  by_cases h2 : ∃ b, b ≠ a ∧ IsMinimalHeavyDescendant H ε₁₁ u b
  · -- Case 1: two distinct minimal heavy proper descendants `a, b`.
    obtain ⟨b, hba, hb⟩ := h2
    refine ⟨cut H.E a ∩ cut H.E u, cut H.E b ∩ cut H.E u,
      cut H.E u \ ((cut H.E a ∩ cut H.E u) ∪ (cut H.E b ∩ cut H.E u)),
      Or.inl ⟨a, b, hba.symm, ha, hb, rfl, rfl, rfl⟩, hA_sub_w, ?_⟩
    -- `b` must be disjoint from `w` (otherwise `a ⊔ b ⊆ w`, violating `x(δ(w) ∩ δ(u)) ≤ 1 + ε_η`).
    have hdisj_bw : Disjoint b w := by
      rcases H.laminar b hb.1.1.1 w hw.1.1 with hbw | hwb | hdisj
      · -- `a ⊆ w` and `b ⊆ w` with `Disjoint a b` implies `x(δ(w) ∩ δ(u)) ≥ 2 - 2 ε₁₁ > 1 + ε_η`.
        have hdisj_ab : Disjoint a b := disjoint_of_isMinimalHeavyDescendant hba.symm ha hb
        have hdisj_AB : Disjoint (cut H.E a ∩ cut H.E u) (cut H.E b ∩ cut H.E u) := by
          rw [cut_inter_cut_of_subset H.E ha.1.1.2.2.subset,
            cut_inter_cut_of_subset H.E hb.1.1.2.2.subset]
          exact disjoint_edgesBetween (Or.inl hdisj_ab)
            (Or.inl (disjoint_compl_right.mono_left ha.1.1.2.2.subset))
        have hB_sub_w : cut H.E b ∩ cut H.E u ⊆ cut H.E w ∩ cut H.E u := by
          rw [cut_inter_cut_of_subset H.E hb.1.1.2.2.subset,
            cut_inter_cut_of_subset H.E hw.1.2.2.subset]
          exact edgesBetween_mono hbw subset_rfl
        have hsum_le : (∑ e ∈ cut H.E a ∩ cut H.E u, x₀ e) +
            (∑ e ∈ cut H.E b ∩ cut H.E u, x₀ e) ≤ ∑ e ∈ cut H.E w ∩ cut H.E u, x₀ e := by
          rw [← sum_union hdisj_AB]
          exact sum_le_sum_of_subset_of_nonneg (union_subset hA_sub_w hB_sub_w)
            fun e _ _ => hx₀.2.2.1 e
        have hw_le := cut_inter_cut_weight_le H hx₀ hw.1.1 hu hw.1.2.2
        linarith [ha.1.2, hb.1.2]
      · exact absurd (hb.2 a ha.1 (haw.trans hwb)) hba.symm
      · exact hdisj
    rw [cut_inter_cut_of_subset H.E hb.1.1.2.2.subset, cut_eq_edgesBetween_compl]
    exact disjoint_edgesBetween (Or.inl hdisj_bw)
      (Or.inr (disjoint_compl_left.mono_right hw.1.2.2.subset))
  · -- Case 3: `a` is the unique minimal heavy proper descendant.
    push Not at h2
    obtain ⟨a', ⟨ha'_child, haa'⟩, ha'_uniq⟩ :=
      H.exists_unique_child_superset hu ha.1.1.1 ha.1.1.2.2
    -- Since `a ⊆ w ⊊ u`, the unique child of `u` containing `w` must equal `a'`, so `w ⊆ a'`.
    obtain ⟨w', ⟨hw'_child, hww'⟩, _⟩ :=
      H.exists_unique_child_superset hu hw.1.1 hw.1.2.2
    have hwa' : w' = a' := ha'_uniq w' ⟨hw'_child, haw.trans hww'⟩
    have hw_sub_a' : w ⊆ a' := hwa' ▸ hww'
    refine ⟨cut H.E a ∩ cut H.E u,
      (cut H.E u \ (cut H.E a ∩ cut H.E u)) \ ((cut H.E a' ∩ cut H.E u) \ cut H.E a),
      (cut H.E a' ∩ cut H.E u) \ cut H.E a,
      Or.inr (Or.inr ⟨a, a', ha, fun b hb => by_contra fun hne => h2 b hne hb,
        ha'_child, haa', rfl, rfl, rfl⟩),
      hA_sub_w, ?_⟩
    rw [Finset.disjoint_left]
    intro e heB hew
    have heu : e ∈ cut H.E u := (mem_sdiff.mp (mem_sdiff.mp heB).1).1
    have he_notA : e ∉ cut H.E a ∩ cut H.E u := (mem_sdiff.mp (mem_sdiff.mp heB).1).2
    have he_notC : e ∉ (cut H.E a' ∩ cut H.E u) \ cut H.E a := (mem_sdiff.mp heB).2
    have he_w_u : e ∈ cut H.E w ∩ cut H.E u := mem_inter.mpr ⟨hew, heu⟩
    have he_a'_u : e ∈ cut H.E a' ∩ cut H.E u := by
      rw [cut_inter_cut_of_subset H.E hw.1.2.2.subset] at he_w_u
      rw [cut_inter_cut_of_subset H.E (H.child_ssubset ha'_child).subset]
      exact edgesBetween_mono hw_sub_a' subset_rfl he_w_u
    by_cases hea : e ∈ cut H.E a
    · exact he_notA (mem_inter.mpr ⟨hea, heu⟩)
    · exact he_notC (mem_sdiff.mpr ⟨he_a'_u, hea⟩)

/-- Canonical uniqueness of degree partitioning in Cases 1 and 3: whenever `u ∈ ℋ` has a heavy
proper descendant (and `3 ε₁₁ + ε_η < 1`), any two degree partitionings of `δ(u)` agree up to
swapping `A` and `B`, and therefore induce the exact same `Is211Happy` event. -/
theorem isDegreePartition_unique_of_isHeavyDescendant (H : Hierarchy x₀ u₀ v₀ ε_η)
    (hx₀ : IsHeldKarpFeasible x₀) {ε₁₁ : ℝ} {u w : Finset V} (hu : u ∈ H.cuts)
    (hw : IsHeavyDescendant H ε₁₁ u w) (hsmall : 3 * ε₁₁ + ε_η < 1)
    {A₁ B₁ C₁ A₂ B₂ C₂ : Finset (Sym2 V)}
    (h1 : IsDegreePartition H ε₁₁ u A₁ B₁ C₁)
    (h2 : IsDegreePartition H ε₁₁ u A₂ B₂ C₂) :
    (A₁ = A₂ ∧ B₁ = B₂ ∧ C₁ = C₂) ∨ (A₁ = B₂ ∧ B₁ = A₂ ∧ C₁ = C₂) := by
  rcases h1 with
    ⟨a₁, b₁, hab₁, ha₁, hb₁, rfl, rfl, rfl⟩ | ⟨hnone, _⟩ |
    ⟨a₁, a₁', ha₁, huniq₁, ha₁'_c, ha₁a₁', rfl, rfl, rfl⟩
  · rcases h2 with
      ⟨a₂, b₂, hab₂, ha₂, hb₂, rfl, rfl, rfl⟩ | ⟨hnone, _⟩ | ⟨a₂, _, _, huniq₂, _⟩
    · rcases minimalHeavyDescendant_eq_or_eq hx₀ hu hsmall ha₁ hb₁ ha₂ hab₁ with rfl | rfl
      · rcases minimalHeavyDescendant_eq_or_eq hx₀ hu hsmall ha₁ hb₁ hb₂ hab₁ with rfl | rfl
        · exact absurd rfl hab₂
        · exact Or.inl ⟨rfl, rfl, rfl⟩
      · rcases minimalHeavyDescendant_eq_or_eq hx₀ hu hsmall ha₁ hb₁ hb₂ hab₁ with rfl | rfl
        · exact Or.inr ⟨rfl, rfl, by rw [Finset.union_comm]⟩
        · exact absurd rfl hab₂
    · exact absurd hw (hnone w)
    · exact absurd ((huniq₂ a₁ ha₁).trans (huniq₂ b₁ hb₁).symm) hab₁
  · exact absurd hw (hnone w)
  · rcases h2 with
      ⟨a₂, b₂, hab₂, ha₂, hb₂, _⟩ | ⟨hnone, _⟩ |
      ⟨a₂, a₂', ha₂, _, ha₂'_c, ha₂a₂', rfl, rfl, rfl⟩
    · exact absurd ((huniq₁ a₂ ha₂).trans (huniq₁ b₂ hb₂).symm) hab₂
    · exact absurd hw (hnone w)
    · have ha_eq : a₂ = a₁ := huniq₁ a₂ ha₂
      subst ha_eq
      have ha'_eq : a₁' = a₂' := by
        obtain ⟨_, _, huniq_c⟩ := H.exists_unique_child_superset hu ha₁.1.1.1 ha₁.1.1.2.2
        exact (huniq_c a₁' ⟨ha₁'_c, ha₁a₁'⟩).trans (huniq_c a₂' ⟨ha₂'_c, ha₂a₂'⟩).symm
      subst ha'_eq
      exact Or.inl ⟨rfl, rfl, rfl⟩

/-! ### Polygon cuts and Remark 5.20 (`rem:poly-and-degree-partition`) -/

/-- Every polygon cut `u ∈ H.polygonCuts` (when `ε_η ≤ ε₁₁`) has two distinct minimal heavy
proper descendants `a ⊆ polyFirst u` and `b ⊆ polyLast u`, so it admits a Case-1 degree
partitioning whose `(A, B, C)` refines the polygon partitioning `(polyA u, polyB u, polyC u)`. -/
theorem exists_degreePartition_of_isPolygonCut (H : Hierarchy x₀ u₀ v₀ ε_η)
    {ε₁₁ : ℝ} {u : Finset V} (hu : u ∈ H.polygonCuts) (hη : ε_η ≤ ε₁₁) :
    ∃ A B C, IsDegreePartition H ε₁₁ u A B C ∧
      A ⊆ H.polyA u ∧ B ⊆ H.polyB u ∧ H.polyC u ⊆ C := by
  have huC : u ∈ H.cuts := H.polygonCuts_subset hu
  have h1_child : H.polyFirst u ∈ H.children u := H.polyFirst_mem_children hu
  have h2_child : H.polyLast u ∈ H.children u := H.polyLast_mem_children hu
  have h1_heavy : IsHeavyDescendant H ε₁₁ u (H.polyFirst u) := by
    refine ⟨⟨H.children_subset_cuts u h1_child, huC, H.child_ssubset h1_child⟩, ?_⟩
    rw [cut_inter_cut_of_subset H.E (H.child_ssubset h1_child).subset, edgesBetween_comm]
    have hA := H.polyA_weight_ge hu
    unfold Hierarchy.polyA at hA
    linarith
  have h2_heavy : IsHeavyDescendant H ε₁₁ u (H.polyLast u) := by
    refine ⟨⟨H.children_subset_cuts u h2_child, huC, H.child_ssubset h2_child⟩, ?_⟩
    rw [cut_inter_cut_of_subset H.E (H.child_ssubset h2_child).subset]
    have hB := H.polyB_weight_ge hu
    unfold Hierarchy.polyB at hB
    linarith
  obtain ⟨a, ha, ha1⟩ := exists_minimalHeavyDescendant_subset h1_heavy
  obtain ⟨b, hb, hb2⟩ := exists_minimalHeavyDescendant_subset h2_heavy
  have hab : a ≠ b := by
    intro hEq
    subst hEq
    have hdisj := H.children_pairwiseDisjoint u h1_child h2_child (H.polyFirst_ne_polyLast hu)
    obtain ⟨v, hv⟩ := H.nonempty a ha.1.1.1
    exact Finset.disjoint_left.mp hdisj (ha1 hv) (hb2 hv)
  have hA_sub : cut H.E a ∩ cut H.E u ⊆ H.polyA u := by
    rw [cut_inter_cut_of_subset H.E ha.1.1.2.2.subset]
    unfold Hierarchy.polyA
    rw [edgesBetween_comm]
    exact edgesBetween_mono subset_rfl ha1
  have hB_sub : cut H.E b ∩ cut H.E u ⊆ H.polyB u := by
    rw [cut_inter_cut_of_subset H.E hb.1.1.2.2.subset]
    exact edgesBetween_mono hb2 subset_rfl
  have hC_sup : H.polyC u ⊆ cut H.E u \ ((cut H.E a ∩ cut H.E u) ∪ (cut H.E b ∩ cut H.E u)) := by
    unfold Hierarchy.polyC
    exact sdiff_subset_sdiff subset_rfl (union_subset_union hA_sub hB_sub)
  exact ⟨cut H.E a ∩ cut H.E u, cut H.E b ∩ cut H.E u,
    cut H.E u \ ((cut H.E a ∩ cut H.E u) ∪ (cut H.E b ∩ cut H.E u)),
    Or.inl ⟨a, b, hab, ha, hb, rfl, rfl, rfl⟩, hA_sub, hB_sub, hC_sup⟩

/-- **Remark 5.20** (`rem:poly-and-degree-partition`, `probabilistic.tex:330`):
For a polygon cut `u ∈ H.polygonCuts` with polygon partition `(polyA u, polyB u, polyC u)` and
any degree partitioning `(A', B', C')` of `δ(u)` (under `ε_η ≤ ε₁₁` and `3 ε₁₁ + ε_η < 1`):
1. Up to swapping `A'` and `B'`, `A' ⊆ polyA u`, `B' ⊆ polyB u`, and `polyC u ⊆ C'`.
2. Consequently, for any tree `T` and any `v`, if `(u, v)` is 2-1-1 happy with respect to `u`
   under `(A', B', C')`, then `u` is polygon-happy (`H.IsHappy u T`). -/
theorem remark_5_20 (H : Hierarchy x₀ u₀ v₀ ε_η) (hx₀ : IsHeldKarpFeasible x₀)
    {ε₁₁ : ℝ} {u : Finset V} (hu : u ∈ H.polygonCuts) (hη : ε_η ≤ ε₁₁)
    (hsmall : 3 * ε₁₁ + ε_η < 1)
    {A' B' C' : Finset (Sym2 V)} (hP : IsDegreePartition H ε₁₁ u A' B' C') :
    ((A' ⊆ H.polyA u ∧ B' ⊆ H.polyB u) ∨ (A' ⊆ H.polyB u ∧ B' ⊆ H.polyA u)) ∧
    H.polyC u ⊆ C' ∧
    ∀ v T, Is211Happy H A' B' C' u v T → H.IsHappy u T := by
  have huC : u ∈ H.cuts := H.polygonCuts_subset hu
  have h1_child : H.polyFirst u ∈ H.children u := H.polyFirst_mem_children hu
  have h1_heavy : IsHeavyDescendant H ε₁₁ u (H.polyFirst u) := by
    refine ⟨⟨H.children_subset_cuts u h1_child, huC, H.child_ssubset h1_child⟩, ?_⟩
    rw [cut_inter_cut_of_subset H.E (H.child_ssubset h1_child).subset, edgesBetween_comm]
    have hA := H.polyA_weight_ge hu
    unfold Hierarchy.polyA at hA
    linarith
  obtain ⟨A₀, B₀, C₀, hP₀, hA₀, hB₀, hC₀⟩ := exists_degreePartition_of_isPolygonCut H hu hη
  have huniq := isDegreePartition_unique_of_isHeavyDescendant H hx₀ huC h1_heavy hsmall hP hP₀
  have hsub : ((A' ⊆ H.polyA u ∧ B' ⊆ H.polyB u) ∨ (A' ⊆ H.polyB u ∧ B' ⊆ H.polyA u)) ∧
      H.polyC u ⊆ C' := by
    rcases huniq with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact ⟨Or.inl ⟨hA₀, hB₀⟩, hC₀⟩
    · exact ⟨Or.inr ⟨hB₀, hA₀⟩, hC₀⟩
  refine ⟨hsub.1, hsub.2, fun v T h211 => ?_⟩
  rcases h211 with ⟨hA1, hB1, hC0, _, _, _⟩
  have hBal := hP.toBalanced hx₀ huC hη
  have hCT0 : (H.polyC u ∩ T).card = 0 :=
    Nat.eq_zero_of_le_zero ((card_le_card (inter_subset_inter_right hsub.2)).trans_eq hC0)
  -- Since `A' ∪ B' ∪ C' = δ(u)` and `C' ∩ T = ∅`, we have `δ(u) ∩ T = (A' ∩ T) ∪ (B' ∩ T)`.
  have hC'empty : C' ∩ T = ∅ := Finset.card_eq_zero.mp hC0
  have hcutT : cut H.E u ∩ T = (A' ∩ T) ∪ (B' ∩ T) := by
    rw [← hBal.union_eq, union_inter_distrib_right, union_inter_distrib_right, hC'empty, union_empty]
  have hpolyA_sub : H.polyA u ⊆ cut H.E u := H.polyA_subset_cut hu
  have hpolyB_sub : H.polyB u ⊆ cut H.E u := H.polyB_subset_cut hu
  have hdisj_poly : Disjoint (H.polyA u) (H.polyB u) := H.disjoint_polyA_polyB hu
  have hodd_of_sub : ∀ {X Y : Finset (Sym2 V)},
      X ⊆ H.polyA u → Y ⊆ H.polyB u →
      cut H.E u ∩ T = (X ∩ T) ∪ (Y ∩ T) →
      (X ∩ T).card = 1 → (Y ∩ T).card = 1 →
      H.IsHappy u T := by
    intro X Y hXA hYB hcut hX1 hY1
    have hAeq : H.polyA u ∩ T = X ∩ T := by
      apply Finset.Subset.antisymm
      · intro e he
        have he_cut : e ∈ cut H.E u ∩ T := inter_subset_inter_right hpolyA_sub he
        rw [hcut, mem_union] at he_cut
        rcases he_cut with hX | hY
        · exact hX
        · exact absurd (hYB (mem_inter.mp hY).1)
            (Finset.disjoint_left.mp hdisj_poly (mem_inter.mp he).1)
      · exact inter_subset_inter_right hXA
    have hBeq : H.polyB u ∩ T = Y ∩ T := by
      apply Finset.Subset.antisymm
      · intro e he
        have he_cut : e ∈ cut H.E u ∩ T := inter_subset_inter_right hpolyB_sub he
        rw [hcut, mem_union] at he_cut
        rcases he_cut with hX | hY
        · exact absurd (hXA (mem_inter.mp hX).1)
            (Finset.disjoint_left.mp hdisj_poly.symm (mem_inter.mp he).1)
        · exact hY
      · exact inter_subset_inter_right hYB
    exact ⟨by rw [hAeq, hX1]; exact odd_one, by rw [hBeq, hY1]; exact odd_one, hCT0⟩
  rcases hsub.1 with ⟨hA, hB⟩ | ⟨hA, hB⟩
  · exact hodd_of_sub hA hB hcutT hA1 hB1
  · exact hodd_of_sub hB hA (by rw [hcutT, Finset.union_comm]) hB1 hA1

end -- public section

end MetricTSP
