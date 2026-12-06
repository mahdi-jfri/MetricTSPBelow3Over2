module

public import MetricTSP.Payment.Defs
public import MetricTSP.MaxFlow.Event
public import MetricTSP.Matching.Defs
public import MetricTSP.TwoOneOne.Defs

import MetricTSP.Payment.Basic
import MetricTSP.MaxFlow.Corollary59
import MetricTSP.Matching.Lemma62
import MetricTSP.Hierarchy.Basic
import Mathlib.Tactic.Linarith

/-!
# Concrete payment setup from Sections 5.2, 5.4, and 6, and Theorem 7.1

This file constructs the concrete Section 7 reduction events and fractional matching of
`payment.tex:30–77` (`paymentSetup H μ`) and states **Theorem 7.1** (`thm:expI`,
`Theorem_7_1_Statement`, `payment.tex:80–85`) about `paymentSetup H μ`:

* **Theorem 5.14 interface** (`Payment.BadEdgesSpecFor`, `Payment.BadEdgesSpec`): reuses
  `BadEdgeProps` from `MetricTSP/Matching/Defs.lean`.
* **Bottom-edge reduction event** (`redBotCanonical`): the uniform `p`-subsample of Definition 5.8's
  max-flow event `maxFlowEvent H μ S`, satisfying `isRandEvent_redBotCanonical`,
  `randProb_redBotCanonical` (`= pConst`), `condRand_redBotCanonical`, and `redBotCanonical_happy`.
* **Canonical matching** (`canonicalMatchingFor`, `canonicalMatchAmt`): chosen once per degree cut
  `S` via `Classical.choose` from Lemma 6.2 (`lemma_6_2`) at the Section 7 parameters
  (`eq:matching-params`, `payment.tex:72`), satisfying Equations (26)–(27)
  (`canonicalMatchAmt_eq_26`, `canonicalMatchAmt_eq_27`, `matchDenom_paymentSetupOfTop`).
* **Degree partition** (`HasDegreePartition`, `degPartition`): an `(A, B, C)`-degree partitioning
  of `δ(u)` at threshold `ε_{1/1} = epsOneOne` (Definition 5.18, `IsDegreePartition`), chosen via
  `Classical.choose` when one exists (unique up to swapping `A, B` whenever `u` has a heavy proper
  descendant; in Case 2 without edge splitting, `HasDegreePartition H u` may fail; see `README.md`,
  "Where the proof departs from the paper").
* **Top-edge happy event** (`topHappy`, `ℋ_{(u,v), u}`, `payment.tex:36–42`): for a good top edge
  bundle `(u, v)`, 2-1-1 happy with respect to `u` for `degPartition H u` when
  `HasDegreePartition H u` and `(u, v)` is 2-1-1 good with respect to `u`; otherwise 2-2 happy
  (`IsTwoTwoHappy H u v`); `False` for bad top bundles. When `¬ HasDegreePartition H u` (see
  `README.md`, "Where the proof departs from the paper"), `topHappy` falls back to 2-2 happy for
  good top bundles.
* **Three cases of Theorem 5.28 (`thm:probabilistic`) and Case-3 pair choice** (`ProbCase1For`,
  `ProbCase2For`, `ProbCase3PairFor`, `ProbCase3For`, specialized at Section 7 constants to
  `IsProbCase1`, `IsProbCase2`, `IsProbCase3Pair`, `IsProbCase3`, and `case3Pair`): chooses a
  pair `(v₁, v₂)` satisfying case (iii) when `u` is in case (iii) and not in case (i) or (ii), and
  `none` otherwise.
* **Concrete setup and Theorem 7.1** (`paymentSetupOfTop`, `paymentSetup`,
  `Theorem_7_1_Statement`): `paymentSetup H μ := paymentSetupOfTop H μ (topHappy H μ) (case3Pair H μ)`,
  and `Theorem_7_1_Statement` asserts `Theorem_7_1_For H μ β (paymentSetup H μ)` under the
  hypotheses of Theorem 4.33.
-/

namespace MetricTSP

open Finset

@[expose] public section

/-! ### Interface for Theorem 5.14 (`thm:badedges`) -/

namespace Payment

/-- Conclusion of **Theorem 5.14** (`thm:badedges`, Section 5.3, `probabilistic.tex:40–47`) at
`ε_{1/2} = epsHalf` for every degree cut of a fixed hierarchy `H` and distribution `μ`, using
`BadEdgeProps` from `MetricTSP/Matching/Defs.lean`. -/
def BadEdgesSpecFor {V : Type*} [Fintype V] [DecidableEq V]
    {x₀ : Sym2 V → ℝ} {u₀ v₀ : V} {ε_η : ℝ}
    (H : Hierarchy x₀ u₀ v₀ ε_η) (μ : Finset (Sym2 V) → ℝ) : Prop :=
  ∀ S, H.IsDegreeCut S → BadEdgeProps H μ epsHalf S

/-- Global statement of **Theorem 5.14** (`thm:badedges`, `probabilistic.tex:40–47`) specialized
to `ε_{1/2} = epsHalf` and `ε_η ≤ 10⁻¹⁰` (which implies `ε_η ≤ epsHalf ^ 2`). -/
def BadEdgesSpec : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (x₀ : Sym2 V → ℝ) (u₀ v₀ : V)
    (ε_η : ℝ) (H : Hierarchy x₀ u₀ v₀ ε_η) (μ : Finset (Sym2 V) → ℝ),
    IsHeldKarpFeasible x₀ → u₀ ≠ v₀ → x₀ s(u₀, v₀) = 1 →
    ε_η ≤ 1 / 10 ^ 10 → IsMaxEntropyDist H.E x₀ μ →
    BadEdgesSpecFor H μ

end Payment

/-! ### Concrete top-edge setup from Section 5.4 (`degPartition`, `topHappy`, `case3Pair`) -/

section TopConcreteDefs

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {x₀ : Sym2 V → ℝ} {u₀ v₀ : V} {ε_η : ℝ}

/-- Whether `δ(u)` admits an `(A, B, C)`-degree partitioning at threshold `ε_{1/1} = epsOneOne`
(Definition 5.18, `IsDegreePartition`).

This holds unconditionally whenever `u` has a heavy proper descendant
(`exists_degreePartition_of_isHeavyDescendant`) or is a polygon cut
(`exists_degreePartition_of_isPolygonCut`). In Case 2 of Definition 5.18 (no heavy proper
descendant), simple graphs without parallel edge splitting may lack a degree partitioning
(see `README.md`, "Where the proof departs from the paper"). -/
def HasDegreePartition (H : Hierarchy x₀ u₀ v₀ ε_η) (u : Finset V) : Prop :=
  ∃ p : Finset (Sym2 V) × Finset (Sym2 V) × Finset (Sym2 V),
    IsDegreePartition H epsOneOne u p.1 p.2.1 p.2.2

/-- Canonical `(A, B, C)`-degree partitioning of `δ(u)` at threshold `ε_{1/1} = epsOneOne`
(Definition 5.18, `probabilistic.tex:299–308`), chosen via `Classical.choose` when
`HasDegreePartition H u` holds and returning `(∅, ∅, ∅)` otherwise.

In Case 1 of Definition 5.18 (two minimal heavy proper descendants), the choice of `(A, B, C)` is
canonical up to swapping `A` and `B` (`isDegreePartition_unique_of_isHeavyDescendant`); in Case 3
it is unique. -/
noncomputable def degPartition (H : Hierarchy x₀ u₀ v₀ ε_η) (u : Finset V) :
    Finset (Sym2 V) × Finset (Sym2 V) × Finset (Sym2 V) := by
  classical
  exact if h : HasDegreePartition H u then Classical.choose h else (∅, ∅, ∅)

/-- The top-edge happy predicate `ℋ_{(u,v), u}` (`payment.tex:36–42`):
for a top edge bundle `(u, v)`:
- if `(u, v)` is a good top bundle (`IsGoodTopBundle H μ epsHalf u v`), `δ(u)` has a degree
  partitioning (`HasDegreePartition H u`), and `(u, v)` is 2-1-1 good with respect to `u` for
  `degPartition H u` at threshold `p = pConst`, then `topHappy H μ u v T` is
  `Is211Happy H A B C u v T`;
- if `(u, v)` is a good top bundle and either `(u, v)` is not 2-1-1 good with respect to `u` or
  `¬ HasDegreePartition H u`, then `topHappy H μ u v T` is `IsTwoTwoHappy H u v T`;
- if `(u, v)` is not a good top bundle, then `topHappy H μ u v T` is `False`.

Departure from the paper: when `δ(u)` has no degree partitioning (`¬ HasDegreePartition H u`,
possible only in Case 2 of Definition 5.18 without edge splitting), `topHappy H μ u v T` falls
back to `IsTwoTwoHappy H u v T` for every good top bundle `(u, v)`. See `README.md`, "Where the
proof departs from the paper". -/
def topHappy (H : Hierarchy x₀ u₀ v₀ ε_η) (μ : Finset (Sym2 V) → ℝ)
    (u v : Finset V) (T : Finset (Sym2 V)) : Prop :=
  let p := degPartition H u
  IsGoodTopBundle H μ epsHalf u v ∧
    ((HasDegreePartition H u ∧ Is211Good H μ pConst p.1 p.2.1 p.2.2 u v ∧
        Is211Happy H p.1 p.2.1 p.2.2 u v T) ∨
     (¬ (HasDegreePartition H u ∧ Is211Good H μ pConst p.1 p.2.1 p.2.2 u v) ∧
        IsTwoTwoHappy H u v T))

/-- Case (i) of **Theorem 5.28** (`thm:probabilistic`, `probabilistic.tex:446`) at half-edge
threshold `ε₁₂`: `δ→(u)` has at least `1 / 2 - ε₁₂` total weight of bad edges. -/
def ProbCase1For (H : Hierarchy x₀ u₀ v₀ ε_η) (μ : Finset (Sym2 V) → ℝ)
    (ε₁₂ : ℝ) (u : Finset V) : Prop :=
  1 / 2 - ε₁₂ ≤ ∑ e ∈ H.cutAcross u \ goodEdges H μ ε₁₂, x₀ e

open Classical in
/-- Case (ii) of **Theorem 5.28** (`thm:probabilistic`, `probabilistic.tex:447`) for partition
`(A, B, C)` of `δ(u)` at thresholds `ε₁₂, p`: `δ→(u)` has at least `1 / 2 - ε₁₂ - ε_η` total
weight of edges that are 2-1-1 good with respect to `u`. -/
def ProbCase2For (H : Hierarchy x₀ u₀ v₀ ε_η) (μ : Finset (Sym2 V) → ℝ)
    (ε₁₂ p : ℝ) (A B C : Finset (Sym2 V)) (u : Finset V) : Prop :=
  1 / 2 - ε₁₂ - ε_η ≤ ∑ e ∈ (H.cutAcross u).filter (Is211GoodEdge H μ p A B C u), x₀ e

/-- Witness predicate for Case (iii) of **Theorem 5.28** (`thm:probabilistic`,
`probabilistic.tex:448–449`) for partition `(A, B, C)` of `δ(u)` at thresholds `ε₁₂, p`:
`e = (u, v₁)` and `f = (u, v₂)` are two distinct top half-edge bundles in `δ→(u)` with
`x_{e(B)} ≤ ε₁₂`, `x_{f(A)} ≤ ε₁₂`, and `e, f` 2-2-2 good with respect to `u`. -/
def ProbCase3PairFor (H : Hierarchy x₀ u₀ v₀ ε_η) (μ : Finset (Sym2 V) → ℝ)
    (ε₁₂ p : ℝ) (A B : Finset (Sym2 V)) (u v₁ v₂ : Finset V) : Prop :=
  v₁ ∈ H.children (H.parent u) ∧ v₁ ≠ u ∧
  v₂ ∈ H.children (H.parent u) ∧ v₂ ≠ u ∧
  v₁ ≠ v₂ ∧
  IsHalfEdge H ε₁₂ u v₁ ∧ IsHalfEdge H ε₁₂ u v₂ ∧
  ∑ e ∈ H.topBundle u v₁ ∩ B, x₀ e ≤ ε₁₂ ∧
  ∑ e ∈ H.topBundle u v₂ ∩ A, x₀ e ≤ ε₁₂ ∧
  Is222Good H μ p v₁ u v₂

/-- Case (iii) of **Theorem 5.28** (`thm:probabilistic`, `probabilistic.tex:448–449`) for
partition `(A, B, C)` of `δ(u)` at thresholds `ε₁₂, p`. -/
def ProbCase3For (H : Hierarchy x₀ u₀ v₀ ε_η) (μ : Finset (Sym2 V) → ℝ)
    (ε₁₂ p : ℝ) (A B : Finset (Sym2 V)) (u : Finset V) : Prop :=
  ∃ v₁ v₂, ProbCase3PairFor H μ ε₁₂ p A B u v₁ v₂

/-- Case (i) of Theorem 5.28 specialized to Section 7 constants (`ε₁₂ = epsHalf`). -/
def IsProbCase1 (H : Hierarchy x₀ u₀ v₀ ε_η) (μ : Finset (Sym2 V) → ℝ) (u : Finset V) : Prop :=
  ProbCase1For H μ epsHalf u

/-- Case (ii) of Theorem 5.28 specialized to Section 7 constants (`ε₁₂ = epsHalf`, `p = pConst`)
and `degPartition H u` (requiring `HasDegreePartition H u`). -/
def IsProbCase2 (H : Hierarchy x₀ u₀ v₀ ε_η) (μ : Finset (Sym2 V) → ℝ) (u : Finset V) : Prop :=
  let p := degPartition H u
  HasDegreePartition H u ∧ ProbCase2For H μ epsHalf pConst p.1 p.2.1 p.2.2 u

/-- Witness predicate for Case (iii) of Theorem 5.28 specialized to Section 7 constants and
`degPartition H u` (requiring `HasDegreePartition H u`). -/
def IsProbCase3Pair (H : Hierarchy x₀ u₀ v₀ ε_η) (μ : Finset (Sym2 V) → ℝ)
    (u v₁ v₂ : Finset V) : Prop :=
  let p := degPartition H u
  HasDegreePartition H u ∧ ProbCase3PairFor H μ epsHalf pConst p.1 p.2.1 u v₁ v₂

/-- Case (iii) of Theorem 5.28 specialized to Section 7 constants and `degPartition H u`. -/
def IsProbCase3 (H : Hierarchy x₀ u₀ v₀ ε_η) (μ : Finset (Sym2 V) → ℝ) (u : Finset V) : Prop :=
  ∃ v₁ v₂, IsProbCase3Pair H μ u v₁ v₂

/-- Canonical Case-3 pair choice (`payment.tex:44`): if `u` is in Case (iii) of Theorem 5.28
(`IsProbCase3 H μ u`) and not in Case (i) or Case (ii) (`¬ IsProbCase1 H μ u ∧ ¬ IsProbCase2 H μ u`),
choose a pair `(v₁, v₂)` satisfying `IsProbCase3Pair H μ u v₁ v₂` via `Classical.choose`; otherwise
return `none`. -/
noncomputable def case3Pair (H : Hierarchy x₀ u₀ v₀ ε_η) (μ : Finset (Sym2 V) → ℝ)
    (u : Finset V) : Option (Finset V × Finset V) := by
  classical
  exact if h : ¬ IsProbCase1 H μ u ∧ ¬ IsProbCase2 H μ u ∧
      ∃ q : Finset V × Finset V, IsProbCase3Pair H μ u q.1 q.2 then
    some (Classical.choose h.2.2)
  else
    none

end TopConcreteDefs

/-! ### Concrete bottom-edge, matching, and full Section 7 `PaymentSetup` -/

section ConcreteDefs

variable {V : Type} [Fintype V] [DecidableEq V]
variable {x₀ : Sym2 V → ℝ} {u₀ v₀ : V} {ε_η : ℝ}

/-- Canonical bottom-edge reduction acceptance function `ℛ_S` (`payment.tex:33`, Footnote 1):
the uniform `p`-subsample of Definition 5.8's max-flow event `maxFlowEvent H μ S`. -/
noncomputable def redBotCanonical (H : Hierarchy x₀ u₀ v₀ ε_η) (μ : Finset (Sym2 V) → ℝ)
    (S : Finset V) : Finset (Sym2 V) → ℝ :=
  subsampleEvent μ (maxFlowEvent H μ S) pConst

/-- Specification of the Lemma 6.2 matching on a degree cut `S` at the Section 7 parameters
(`eq:matching-params`, `payment.tex:72`): `ε_{1/2} = epsHalf`, `ε_F = epsF`, `ε_B = epsB`,
`α = alphaMatch ε_η`. -/
def PaymentMatchingSpec (H : Hierarchy x₀ u₀ v₀ ε_η) (μ : Finset (Sym2 V) → ℝ)
    (S : Finset V) (m : Sym2 (Finset V) → Finset V → ℝ) : Prop :=
  (∀ p u, 0 ≤ m p u) ∧
  (∀ p u, ¬ (p ∈ H.topBundlePairs S ∧ u ∈ p ∧ IsGoodTopBundlePair H μ epsHalf p) → m p u = 0) ∧
  (∀ u ∈ H.children S, ∀ v ∈ H.children S, u ≠ v →
    m s(u, v) u * matchingF H epsF epsB u + m s(u, v) v * matchingF H epsF epsB v ≤
      H.bundleWeight (H.topBundle u v) * (1 + alphaMatch ε_η)) ∧
  (∀ u ∈ H.children S,
    ∑ p ∈ incidentBundlePairs H S u, m p u =
      H.bundleWeight (H.cutUp u) * matchingZ H S epsF u)

/-- Canonical matching `m_S` for a degree cut `S ∈ ℋ`, chosen once via `Classical.choose` from
Lemma 6.2 (`lemma_6_2`). -/
noncomputable def canonicalMatchingFor (H : Hierarchy x₀ u₀ v₀ ε_η) (μ : Finset (Sym2 V) → ℝ)
    (S : Finset V) : Sym2 (Finset V) → Finset V → ℝ := by
  classical
  exact if h : ∃ m, PaymentMatchingSpec H μ S m then Classical.choose h else fun _ _ => 0

/-- Canonical ordered matching amount `m_{(u,v), u}` for children `u, v` of `H.parent u`. -/
noncomputable def canonicalMatchAmt (H : Hierarchy x₀ u₀ v₀ ε_η) (μ : Finset (Sym2 V) → ℝ)
    (u v : Finset V) : ℝ :=
  canonicalMatchingFor H μ (H.parent u) s(u, v) u

/-- Concrete `PaymentSetup` instantiating `redBot` with Definition 5.8 (`maxFlowEvent`) and
`matchAmt` with Lemma 6.2 (`canonicalMatchAmt`), taking only the Section 5.4 top-happy event
`happyTop` and Case-3 pair choice `case3Pair`. -/
noncomputable def paymentSetupOfTop (H : Hierarchy x₀ u₀ v₀ ε_η) (μ : Finset (Sym2 V) → ℝ)
    (happyTop : Finset V → Finset V → Finset (Sym2 V) → Prop)
    (case3Pair : Finset V → Option (Finset V × Finset V)) : PaymentSetup V :=
  paymentSetupOfComponents μ (maxFlowEvent H μ) happyTop case3Pair (canonicalMatchAmt H μ)

/-- The concrete Section 7 `PaymentSetup` (`payment.tex:30–77`):
- `redBot S`: the uniform `p`-subsample of `maxFlowEvent H μ S` (Definition 5.8),
- `redTop u v`: the uniform `p`-subsample of `topRedEvent (topHappy H μ) (case3Pair H μ) u v`
  (Definitions 5.13, 5.18, 5.19, 5.26 and Theorem 5.28 Case 3),
- `matchAmt u v`: `canonicalMatchAmt H μ u v` (Lemma 6.2 at `eq:matching-params`). -/
noncomputable def paymentSetup (H : Hierarchy x₀ u₀ v₀ ε_η) (μ : Finset (Sym2 V) → ℝ) :
    PaymentSetup V :=
  paymentSetupOfTop H μ (topHappy H μ) (case3Pair H μ)

end ConcreteDefs

/-- **Theorem 7.1** (`thm:expI`, Section 7, `payment.tex:80–85`), the statement for the concrete
Section 7 setup `paymentSetup H μ`:
for any Held–Karp solution `x₀` with `u₀ ≠ v₀`, `x₀_{(u₀, v₀)} = 1`, hierarchy `H` with
`ε_η ≤ 10⁻¹⁰`, `β > 0`, and max-entropy spanning tree distribution `μ` on `H.E` with marginals
`x₀`, the concrete setup `paymentSetup H μ` satisfies:
- `E[I_e] ≤ (1 - ε_{1/1} / 6) p τ x_e` for every good top edge bundle `e`, and
- `E[I_S] ≤ 0.99994 β p` for every bottom edge bundle `S`. -/
def Theorem_7_1_Statement : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (x₀ : Sym2 V → ℝ) (u₀ v₀ : V)
    (ε_η β : ℝ) (H : Hierarchy x₀ u₀ v₀ ε_η) (μ : Finset (Sym2 V) → ℝ),
    IsHeldKarpFeasible x₀ → u₀ ≠ v₀ → x₀ s(u₀, v₀) = 1 →
    ε_η ≤ 1 / 10 ^ 10 → 0 < β → IsMaxEntropyDist H.E x₀ μ →
    Theorem_7_1_For H μ β (paymentSetup H μ)

end -- @[expose] public section

public section

/-! ### Properties of `degPartition`, `topHappy`, Theorem 5.28 cases, and `case3Pair` -/

section TopConcreteLemmas

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {x₀ : Sym2 V → ℝ} {u₀ v₀ : V} {ε_η : ℝ}

theorem hasDegreePartition_iff (H : Hierarchy x₀ u₀ v₀ ε_η) (u : Finset V) :
    HasDegreePartition H u ↔ ∃ A B C, IsDegreePartition H epsOneOne u A B C := by
  constructor
  · rintro ⟨⟨A, B, C⟩, h⟩; exact ⟨A, B, C, h⟩
  · rintro ⟨A, B, C, h⟩; exact ⟨(A, B, C), h⟩

theorem degPartition_spec {H : Hierarchy x₀ u₀ v₀ ε_η} {u : Finset V}
    (h : HasDegreePartition H u) :
    IsDegreePartition H epsOneOne u
      (degPartition H u).1 (degPartition H u).2.1 (degPartition H u).2.2 := by
  classical
  unfold degPartition
  simp only [h, ↓reduceDIte]
  exact Classical.choose_spec h

theorem degPartition_toBalanced {H : Hierarchy x₀ u₀ v₀ ε_η} {u : Finset V}
    (hx₀ : IsHeldKarpFeasible x₀) (hε : ε_η ≤ 1 / 10 ^ 10)
    (hu : u ∈ H.cuts) (h : HasDegreePartition H u) :
    IsBalancedCutPartition H epsOneOne u
      (degPartition H u).1 (degPartition H u).2.1 (degPartition H u).2.2 :=
  (degPartition_spec h).toBalanced hx₀ hu (by linarith [epsEta_le_epsOneOne_div_hundred hε, epsOneOne_pos])

theorem hasDegreePartition_of_isHeavyDescendant (H : Hierarchy x₀ u₀ v₀ ε_η)
    (hx₀ : IsHeldKarpFeasible x₀) (hε : ε_η ≤ 1 / 10 ^ 10)
    {u w : Finset V} (hu : u ∈ H.cuts) (hw : IsHeavyDescendant H epsOneOne u w) :
    HasDegreePartition H u := by
  obtain ⟨A, B, C, hP, _, _⟩ := exists_degreePartition_of_isHeavyDescendant H hx₀ hu hw
    (by rw [epsOneOne_eq]; linarith)
  exact ⟨(A, B, C), hP⟩

theorem hasDegreePartition_of_isPolygonCut (H : Hierarchy x₀ u₀ v₀ ε_η)
    (hε : ε_η ≤ 1 / 10 ^ 10) {u : Finset V} (hu : u ∈ H.polygonCuts) :
    HasDegreePartition H u := by
  obtain ⟨A, B, C, hP, _, _, _⟩ := exists_degreePartition_of_isPolygonCut (ε₁₁ := epsOneOne) H hu
    (by linarith [epsEta_le_epsOneOne_div_hundred hε, epsOneOne_pos])
  exact ⟨(A, B, C), hP⟩

theorem topHappy_of_not_good (H : Hierarchy x₀ u₀ v₀ ε_η) (μ : Finset (Sym2 V) → ℝ)
    {u v : Finset V} {T : Finset (Sym2 V)} (hng : ¬ IsGoodTopBundle H μ epsHalf u v) :
    ¬ topHappy H μ u v T :=
  fun h => hng h.1

theorem topHappy_iff_is211Happy (H : Hierarchy x₀ u₀ v₀ ε_η) (μ : Finset (Sym2 V) → ℝ)
    {u v : Finset V} {T : Finset (Sym2 V)}
    (hgood : IsGoodTopBundle H μ epsHalf u v) (hdp : HasDegreePartition H u)
    (h211 : Is211Good H μ pConst (degPartition H u).1 (degPartition H u).2.1
      (degPartition H u).2.2 u v) :
    topHappy H μ u v T ↔
      Is211Happy H (degPartition H u).1 (degPartition H u).2.1 (degPartition H u).2.2 u v T := by
  unfold topHappy
  dsimp only
  constructor
  · rintro ⟨_, ⟨_, _, h⟩ | ⟨hnot, _⟩⟩
    · exact h
    · exact absurd ⟨hdp, h211⟩ hnot
  · intro h
    exact ⟨hgood, Or.inl ⟨hdp, h211, h⟩⟩

theorem topHappy_iff_isTwoTwoHappy (H : Hierarchy x₀ u₀ v₀ ε_η) (μ : Finset (Sym2 V) → ℝ)
    {u v : Finset V} {T : Finset (Sym2 V)}
    (hgood : IsGoodTopBundle H μ epsHalf u v)
    (hnot : ¬ (HasDegreePartition H u ∧
      Is211Good H μ pConst (degPartition H u).1 (degPartition H u).2.1
        (degPartition H u).2.2 u v)) :
    topHappy H μ u v T ↔ IsTwoTwoHappy H u v T := by
  unfold topHappy
  dsimp only
  constructor
  · rintro ⟨_, ⟨hdp, h211, _⟩ | ⟨_, h⟩⟩
    · exact absurd ⟨hdp, h211⟩ hnot
    · exact h
  · intro h
    exact ⟨hgood, Or.inr ⟨hnot, h⟩⟩

/-- Whenever `topHappy H μ u v T` holds (for `u ∈ H.cuts`), both `u` and `v` have degree `2` and
are trees in `T` (so `IsTwoTwoHappy H u v T` holds). -/
theorem topHappy_imp_isTwoTwoHappy (H : Hierarchy x₀ u₀ v₀ ε_η) (μ : Finset (Sym2 V) → ℝ)
    (hx₀ : IsHeldKarpFeasible x₀) (hε : ε_η ≤ 1 / 10 ^ 10)
    {u v : Finset V} (hu : u ∈ H.cuts) {T : Finset (Sym2 V)}
    (h : topHappy H μ u v T) :
    IsTwoTwoHappy H u v T := by
  rcases h with ⟨_, ⟨hdp, _, h211⟩ | ⟨_, h22⟩⟩
  · rcases h211 with ⟨hA1, hB1, hC0, hv2, htu, htv⟩
    have hBal := degPartition_toBalanced hx₀ hε hu hdp
    have hAB_disj : Disjoint ((degPartition H u).1 ∩ T) ((degPartition H u).2.1 ∩ T) :=
      hBal.disjoint_AB.mono inter_subset_left inter_subset_left
    have hABC_disj : Disjoint (((degPartition H u).1 ∪ (degPartition H u).2.1) ∩ T)
        ((degPartition H u).2.2 ∩ T) :=
      (Finset.disjoint_union_left.mpr ⟨hBal.disjoint_AC, hBal.disjoint_BC⟩).mono
        inter_subset_left inter_subset_left
    have hu2 : (cut H.E u ∩ T).card = 2 := by
      rw [← hBal.union_eq, union_inter_distrib_right, card_union_of_disjoint hABC_disj,
        union_inter_distrib_right, card_union_of_disjoint hAB_disj, hA1, hB1, hC0]
    exact ⟨hu2, hv2, htu, htv⟩
  · exact h22

/-- For a polygon cut `u ∈ H.polygonCuts`, if `(u, v)` is 2-1-1 good w.r.t. `u` for
`degPartition H u`, then `topHappy H μ u v T` implies `H.IsHappy u T` (Remark 5.20,
`rem:poly-and-degree-partition`, used in Lemma 7.8 Case 2). -/
theorem topHappy_isHappy_of_isPolygonCut (H : Hierarchy x₀ u₀ v₀ ε_η) (μ : Finset (Sym2 V) → ℝ)
    (hx₀ : IsHeldKarpFeasible x₀) (hε : ε_η ≤ 1 / 10 ^ 10)
    {u v : Finset V} (hu : u ∈ H.polygonCuts)
    (h211 : Is211Good H μ pConst (degPartition H u).1 (degPartition H u).2.1
      (degPartition H u).2.2 u v)
    {T : Finset (Sym2 V)} (h : topHappy H μ u v T) :
    H.IsHappy u T := by
  have hdp : HasDegreePartition H u := hasDegreePartition_of_isPolygonCut H hε hu
  have h211_T := (topHappy_iff_is211Happy H μ h.1 hdp h211).mp h
  have hη : ε_η ≤ epsOneOne := by linarith [epsEta_le_epsOneOne_div_hundred hε, epsOneOne_pos]
  have hsmall : 3 * epsOneOne + ε_η < 1 := by rw [epsOneOne_eq]; linarith
  exact (remark_5_20 H hx₀ hu hη hsmall (degPartition_spec hdp)).2.2 v T h211_T

open Classical in
theorem cutAcross_sdiff_goodEdges_eq_filter_isBadEdge (H : Hierarchy x₀ u₀ v₀ ε_η)
    (μ : Finset (Sym2 V) → ℝ) (ε₁₂ : ℝ) (u : Finset V) :
    H.cutAcross u \ goodEdges H μ ε₁₂ = (H.cutAcross u).filter (IsBadEdge H μ ε₁₂) := by
  ext e
  simp only [mem_sdiff, mem_filter, mem_goodEdges, IsBadEdge]
  constructor
  · rintro ⟨he, hng⟩
    have heE : e ∈ H.E := Finset.filter_subset _ _ (mem_sdiff.mp he).1
    exact ⟨he, heE, fun hg => hng ⟨heE, hg⟩⟩
  · rintro ⟨he, _, hng⟩
    exact ⟨he, fun h => hng h.2⟩

theorem probCase2For_comm_AB (H : Hierarchy x₀ u₀ v₀ ε_η) (μ : Finset (Sym2 V) → ℝ)
    (ε₁₂ p : ℝ) (A B C : Finset (Sym2 V)) (u : Finset V) :
    ProbCase2For H μ ε₁₂ p A B C u ↔ ProbCase2For H μ ε₁₂ p B A C u := by
  classical
  unfold ProbCase2For
  have h : (H.cutAcross u).filter (Is211GoodEdge H μ p A B C u) =
      (H.cutAcross u).filter (Is211GoodEdge H μ p B A C u) := by
    ext e
    simp only [mem_filter, is211GoodEdge_comm_AB]
  rw [h]

theorem probCase3For_comm_AB (H : Hierarchy x₀ u₀ v₀ ε_η) (μ : Finset (Sym2 V) → ℝ)
    (ε₁₂ p : ℝ) (A B : Finset (Sym2 V)) (u : Finset V) :
    ProbCase3For H μ ε₁₂ p A B u ↔ ProbCase3For H μ ε₁₂ p B A u := by
  constructor <;>
  · rintro ⟨v₁, v₂, hv₁, hv₁u, hv₂, hv₂u, hne, hh₁, hh₂, hB, hA, h222⟩
    exact ⟨v₂, v₁, hv₂, hv₂u, hv₁, hv₁u, hne.symm, hh₂, hh₁, hA, hB,
      (is222Good_comm_uw H μ p v₁ u v₂).mp h222⟩

/-- In a degree cut `S`, every top bundle `(u, v)` is a subset of `H.cutAcross u`. -/
theorem topBundle_subset_cutAcross (H : Hierarchy x₀ u₀ v₀ ε_η) {S u v : Finset V}
    (hS : S ∈ H.cuts) (hu : u ∈ H.children S) (hv : v ∈ H.children S) (huv : u ≠ v) :
    H.topBundle u v ⊆ H.cutAcross u := by
  have ⟨huC, hune, hpar⟩ := (H.mem_children_iff hS).mp hu
  rw [hierarchy_cutAcross_eq_biUnion H huC hune, hpar]
  exact subset_biUnion_of_mem (fun w => H.topBundle u w)
    (mem_sdiff.mpr ⟨hv, fun h => huv (mem_singleton.mp h).symm⟩)

/-- If `u` is not in Case (i) of Theorem 5.28 (`¬ ProbCase1For H μ ε₁₂ u`), then every top edge
bundle `(u, v)` in `δ→(u)` is (2-2) good (`probabilistic.tex:453`). -/
theorem isGoodTopBundle_of_not_probCase1For (H : Hierarchy x₀ u₀ v₀ ε_η)
    (μ : Finset (Sym2 V) → ℝ) (hx₀ : IsHeldKarpFeasible x₀) {ε₁₂ : ℝ}
    {S u v : Finset V} (hS : H.IsDegreeCut S)
    (hu : u ∈ H.children S) (hv : v ∈ H.children S) (huv : u ≠ v)
    (hnc1 : ¬ ProbCase1For H μ ε₁₂ u) :
    IsGoodTopBundle H μ ε₁₂ u v := by
  by_contra hbad
  have hhalf : IsHalfEdge H ε₁₂ u v := (isBadTopBundle_iff H μ ε₁₂ u v).mp hbad |>.1
  have hwt : 1 / 2 - ε₁₂ ≤ H.bundleWeight (H.topBundle u v) := by
    unfold IsHalfEdge at hhalf
    linarith [(abs_le.mp hhalf).1]
  have hsub : H.topBundle u v ⊆ H.cutAcross u \ goodEdges H μ ε₁₂ := by
    intro e he
    refine mem_sdiff.mpr ⟨topBundle_subset_cutAcross H hS.1 hu hv huv he, ?_⟩
    intro hg
    exact hbad ((isGoodEdge_iff_of_mem_topBundle H μ ε₁₂ hS hu hv huv he).mp
      ((mem_goodEdges H μ ε₁₂).mp hg).2)
  have hsum : H.bundleWeight (H.topBundle u v) ≤ ∑ e ∈ H.cutAcross u \ goodEdges H μ ε₁₂, x₀ e :=
    sum_le_sum_of_subset_of_nonneg hsub fun e _ _ => hx₀.2.2.1 e
  exact hnc1 (hwt.trans hsum)

/-- If `u` is not in Case (ii) of Theorem 5.28 (`¬ ProbCase2For H μ ε₁₂ p A B C u`), then no half
edge bundle `(u, v)` in `δ→(u)` is 2-1-1 good with respect to `u` under `(A, B, C)`. -/
theorem not_is211Good_of_not_probCase2For (H : Hierarchy x₀ u₀ v₀ ε_η)
    (μ : Finset (Sym2 V) → ℝ) (hx₀ : IsHeldKarpFeasible x₀) {ε₁₂ p : ℝ}
    {A B C : Finset (Sym2 V)} {S u v : Finset V} (hS : S ∈ H.cuts)
    (hu : u ∈ H.children S) (hv : v ∈ H.children S) (huv : u ≠ v)
    (hhalf : IsHalfEdge H ε₁₂ u v) (hnc2 : ¬ ProbCase2For H μ ε₁₂ p A B C u) :
    ¬ Is211Good H μ p A B C u v := by
  classical
  intro h211
  have hε0 : 0 ≤ ε_η := by
    have h1 : 2 ≤ ∑ e ∈ cut H.E H.root, x₀ e := H.two_le_cut_of_isHeldKarpFeasible hx₀ H.root_mem
    have h2 : ∑ e ∈ cut H.E H.root, x₀ e ≤ 2 + ε_η := H.nearMinCut H.root H.root_mem
    linarith
  have hwt : 1 / 2 - ε₁₂ - ε_η ≤ H.bundleWeight (H.topBundle u v) := by
    unfold IsHalfEdge at hhalf
    linarith [(abs_le.mp hhalf).1]
  have hsub : H.topBundle u v ⊆ (H.cutAcross u).filter (Is211GoodEdge H μ p A B C u) := by
    intro e he
    refine mem_filter.mpr ⟨topBundle_subset_cutAcross H hS hu hv huv he, ?_⟩
    exact (is211GoodEdge_iff_of_mem_topBundle H μ p A B C hS hu hv huv he).mpr h211
  have hsum : H.bundleWeight (H.topBundle u v) ≤
      ∑ e ∈ (H.cutAcross u).filter (Is211GoodEdge H μ p A B C u), x₀ e :=
    sum_le_sum_of_subset_of_nonneg hsub fun e _ _ => hx₀.2.2.1 e
  exact hnc2 (hwt.trans hsum)

theorem case3Pair_isSome_iff (H : Hierarchy x₀ u₀ v₀ ε_η) (μ : Finset (Sym2 V) → ℝ)
    (u : Finset V) :
    (case3Pair H μ u).isSome ↔ ¬ IsProbCase1 H μ u ∧ ¬ IsProbCase2 H μ u ∧ IsProbCase3 H μ u := by
  classical
  unfold case3Pair
  have hex : (∃ q : Finset V × Finset V, IsProbCase3Pair H μ u q.1 q.2) ↔ IsProbCase3 H μ u := by
    constructor
    · rintro ⟨⟨v₁, v₂⟩, h⟩; exact ⟨v₁, v₂, h⟩
    · rintro ⟨v₁, v₂, h⟩; exact ⟨(v₁, v₂), h⟩
  split_ifs with h
  · exact ⟨fun _ => ⟨h.1, h.2.1, hex.mp h.2.2⟩, fun _ => rfl⟩
  · constructor
    · intro hsome; exact absurd hsome (by simp)
    · rintro ⟨h1, h2, h3⟩; exact absurd ⟨h1, h2, hex.mpr h3⟩ h

theorem case3Pair_spec (H : Hierarchy x₀ u₀ v₀ ε_η) (μ : Finset (Sym2 V) → ℝ)
    {u v₁ v₂ : Finset V} (h : case3Pair H μ u = some (v₁, v₂)) :
    ¬ IsProbCase1 H μ u ∧ ¬ IsProbCase2 H μ u ∧ IsProbCase3Pair H μ u v₁ v₂ := by
  classical
  unfold case3Pair at h
  split_ifs at h with hc
  have heq : Classical.choose hc.2.2 = (v₁, v₂) := Option.some.inj h
  have hsp := Classical.choose_spec hc.2.2
  rw [heq] at hsp
  exact ⟨hc.1, hc.2.1, hsp⟩

theorem case3Pair_eq_none_of_case1 (H : Hierarchy x₀ u₀ v₀ ε_η) (μ : Finset (Sym2 V) → ℝ)
    {u : Finset V} (h : IsProbCase1 H μ u) :
    case3Pair H μ u = none := by
  classical
  unfold case3Pair
  simp [h]

theorem case3Pair_eq_none_of_case2 (H : Hierarchy x₀ u₀ v₀ ε_η) (μ : Finset (Sym2 V) → ℝ)
    {u : Finset V} (h : IsProbCase2 H μ u) :
    case3Pair H μ u = none := by
  classical
  unfold case3Pair
  simp [h]

theorem exists_case3Pair_of_case3 (H : Hierarchy x₀ u₀ v₀ ε_η) (μ : Finset (Sym2 V) → ℝ)
    {u : Finset V} (h1 : ¬ IsProbCase1 H μ u) (h2 : ¬ IsProbCase2 H μ u)
    (h3 : IsProbCase3 H μ u) :
    ∃ v₁ v₂, case3Pair H μ u = some (v₁, v₂) ∧ IsProbCase3Pair H μ u v₁ v₂ := by
  have hsome : (case3Pair H μ u).isSome := (case3Pair_isSome_iff H μ u).mpr ⟨h1, h2, h3⟩
  rcases Option.isSome_iff_exists.mp hsome with ⟨⟨v₁, v₂⟩, heq⟩
  exact ⟨v₁, v₂, heq, (case3Pair_spec H μ heq).2.2⟩

end TopConcreteLemmas

section ConcreteLemmas

variable {V : Type} [Fintype V] [DecidableEq V]
variable {x₀ : Sym2 V → ℝ} {u₀ v₀ : V} {ε_η β : ℝ}

/-! ### Bottom-edge canonical reduction event properties -/

theorem pConst_le_randProb_maxFlowEvent (H : Hierarchy x₀ u₀ v₀ ε_η) {μ : Finset (Sym2 V) → ℝ}
    (hx₀ : IsHeldKarpFeasible x₀) (hmax : IsMaxEntropyDist H.E x₀ μ)
    (hε : ε_η ≤ 1 / 10 ^ 10) {S : Finset V} (hS : S ∈ H.polygonCuts) :
    pConst ≤ randProb μ (maxFlowEvent H μ S) :=
  pConst_le_maxFlowProb.trans (corollary_5_9_i hx₀ hmax hS (six_sixty_epsEta_lt_epsM hε))

theorem isRandEvent_redBotCanonical (H : Hierarchy x₀ u₀ v₀ ε_η) {μ : Finset (Sym2 V) → ℝ}
    (hx₀ : IsHeldKarpFeasible x₀) (hmax : IsMaxEntropyDist H.E x₀ μ)
    (hε : ε_η ≤ 1 / 10 ^ 10) {S : Finset V} (hS : S ∈ H.polygonCuts) :
    IsRandEvent (redBotCanonical H μ S) :=
  isRandEvent_subsampleEvent (isRandEvent_maxFlowEvent H μ S) pConst_pos.le
    (pConst_le_randProb_maxFlowEvent H hx₀ hmax hε hS)

theorem randProb_redBotCanonical (H : Hierarchy x₀ u₀ v₀ ε_η) {μ : Finset (Sym2 V) → ℝ}
    (hx₀ : IsHeldKarpFeasible x₀) (hmax : IsMaxEntropyDist H.E x₀ μ)
    (hε : ε_η ≤ 1 / 10 ^ 10) {S : Finset V} (hS : S ∈ H.polygonCuts) :
    randProb μ (redBotCanonical H μ S) = pConst :=
  randProb_subsampleEvent
    (lt_of_lt_of_le pConst_pos (pConst_le_randProb_maxFlowEvent H hx₀ hmax hε hS)).ne'

/-- Conditioning on `redBotCanonical H μ S` (`ℛ_S`) is identical to conditioning on
`maxFlowEvent H μ S` (`ℰ_S`), so Corollaries 5.9–5.11 apply directly (`payment.tex:268, 634`). -/
theorem condRand_redBotCanonical (H : Hierarchy x₀ u₀ v₀ ε_η) {μ : Finset (Sym2 V) → ℝ}
    (hx₀ : IsHeldKarpFeasible x₀) (hmax : IsMaxEntropyDist H.E x₀ μ)
    (hε : ε_η ≤ 1 / 10 ^ 10) {S : Finset V} (hS : S ∈ H.polygonCuts) :
    condRand μ (redBotCanonical H μ S) = condRand μ (maxFlowEvent H μ S) :=
  condRand_subsampleEvent pConst_pos
    (lt_of_lt_of_le pConst_pos (pConst_le_randProb_maxFlowEvent H hx₀ hmax hε hS)).ne'

theorem maxFlowEvent_happy (H : Hierarchy x₀ u₀ v₀ ε_η) {μ : Finset (Sym2 V) → ℝ}
    (hx₀ : IsHeldKarpFeasible x₀) (hmax : IsMaxEntropyDist H.E x₀ μ)
    (hε : ε_η ≤ 1 / 10 ^ 10) {S : Finset V} (hS : S ∈ H.polygonCuts)
    {T : Finset (Sym2 V)} (hμT : μ T ≠ 0) (hne : maxFlowEvent H μ S T ≠ 0) :
    H.IsHappy S T := by
  have hεM : 660 * ε_η < epsM := six_sixty_epsEta_lt_epsM hε
  have hpos : 0 < randProb μ (maxFlowEvent H μ S) :=
    randProb_maxFlowEvent_pos hx₀ hmax hS hεM
  have hcond : condRand μ (maxFlowEvent H μ S) T ≠ 0 :=
    (condRand_ne_zero_iff hpos T).mpr ⟨hμT, hne⟩
  have ⟨_, _, hA1, hB1, hC0⟩ := support_condRand_maxFlowEvent hx₀ hmax hS hεM hcond
  exact ⟨hA1 ▸ odd_one, hB1 ▸ odd_one, hC0⟩

theorem redBotCanonical_happy (H : Hierarchy x₀ u₀ v₀ ε_η) {μ : Finset (Sym2 V) → ℝ}
    (hx₀ : IsHeldKarpFeasible x₀) (hmax : IsMaxEntropyDist H.E x₀ μ)
    (hε : ε_η ≤ 1 / 10 ^ 10) {S : Finset V} (hS : S ∈ H.polygonCuts)
    {T : Finset (Sym2 V)} (hμT : μ T ≠ 0) (hne : redBotCanonical H μ S T ≠ 0) :
    H.IsHappy S T :=
  maxFlowEvent_happy H hx₀ hmax hε hS hμT (subsampleEvent_ne_zero_imp hne)

/-! ### Canonical matching properties from Lemma 6.2 -/

theorem canonicalMatchingFor_spec (H : Hierarchy x₀ u₀ v₀ ε_η) {μ : Finset (Sym2 V) → ℝ}
    (hx₀ : IsHeldKarpFeasible x₀) (hε : ε_η ≤ 1 / 10 ^ 10)
    {S : Finset V} (hS : H.IsDegreeCut S) (hbad : BadEdgeProps H μ epsHalf S) :
    PaymentMatchingSpec H μ S (canonicalMatchingFor H μ S) := by
  classical
  have hex : ∃ m, PaymentMatchingSpec H μ S m :=
    lemma_6_2 H hx₀ hS epsHalf_pos.le (by rw [epsHalf_eq]) (epsEta_le_epsHalf_sq hε)
      (by rw [epsF_eq]) (le_refl _) (le_refl _) hbad
  unfold canonicalMatchingFor
  simp only [hex, ↓reduceDIte]
  exact Classical.choose_spec hex

/-- Bijection between `H.children S \ {u}` and `incidentBundlePairs H S u`:
`∑ v ∈ H.children S \ {u}, f s(u, v) = ∑ p ∈ incidentBundlePairs H S u, f p`. -/
theorem sum_children_sdiff_eq_sum_incidentBundlePairs (H : Hierarchy x₀ u₀ v₀ ε_η)
    {S u : Finset V} (hu : u ∈ H.children S) (f : Sym2 (Finset V) → ℝ) :
    ∑ v ∈ H.children S \ {u}, f s(u, v) = ∑ p ∈ incidentBundlePairs H S u, f p := by
  refine sum_bij (fun v _ => s(u, v)) ?_ ?_ ?_ ?_
  · intro v hv
    rcases mem_sdiff.mp hv with ⟨hvC, hvu⟩
    have huv : u ≠ v := fun h => hvu (mem_singleton.mpr h.symm)
    exact (mem_incidentBundlePairs_iff H).mpr
      ⟨(mem_topBundlePairs_iff H).mpr ⟨u, hu, v, hvC, huv, rfl⟩, Sym2.mem_mk_left u v⟩
  · intro v₁ _ v₂ _ heq
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨_, h⟩ | ⟨rfl, rfl⟩
    · exact h
    · rfl
  · intro p hp
    rcases (mem_incidentBundlePairs_iff H).mp hp with ⟨hpT, hup⟩
    rcases (mem_topBundlePairs_iff H).mp hpT with ⟨a, ha, b, hb, hab, rfl⟩
    rcases Sym2.mem_iff.mp hup with rfl | rfl
    · exact ⟨b, mem_sdiff.mpr ⟨hb, fun h => hab (mem_singleton.mp h).symm⟩, rfl⟩
    · exact ⟨a, mem_sdiff.mpr ⟨ha, fun h => hab (mem_singleton.mp h)⟩, Sym2.eq_swap⟩
  · intro _ _; rfl

theorem canonicalMatchAmt_nonneg (H : Hierarchy x₀ u₀ v₀ ε_η) {μ : Finset (Sym2 V) → ℝ}
    (hx₀ : IsHeldKarpFeasible x₀) (hε : ε_η ≤ 1 / 10 ^ 10)
    {S u v : Finset V} (hS : H.IsDegreeCut S) (hbad : BadEdgeProps H μ epsHalf S)
    (hu : u ∈ H.children S) :
    0 ≤ canonicalMatchAmt H μ u v := by
  have ⟨_, _, hpar⟩ := (H.mem_children_iff hS.1).mp hu
  unfold canonicalMatchAmt
  rw [hpar]
  exact (canonicalMatchingFor_spec H hx₀ hε hS hbad).1 s(u, v) u

theorem canonicalMatchAmt_bad_eq_zero (H : Hierarchy x₀ u₀ v₀ ε_η) {μ : Finset (Sym2 V) → ℝ}
    (hx₀ : IsHeldKarpFeasible x₀) (hε : ε_η ≤ 1 / 10 ^ 10)
    {S u v : Finset V} (hS : H.IsDegreeCut S) (hbad : BadEdgeProps H μ epsHalf S)
    (hu : u ∈ H.children S) (hng : ¬ IsGoodTopBundle H μ epsHalf u v) :
    canonicalMatchAmt H μ u v = 0 := by
  have ⟨_, _, hpar⟩ := (H.mem_children_iff hS.1).mp hu
  unfold canonicalMatchAmt
  rw [hpar]
  exact (canonicalMatchingFor_spec H hx₀ hε hS hbad).2.1 s(u, v) u fun h =>
    hng ((isGoodTopBundlePair_mk H μ epsHalf u v).mp h.2.2)

/-- Equation (26) (`eq:uvbadematch`) for `canonicalMatchAmt`. -/
theorem canonicalMatchAmt_eq_26 (H : Hierarchy x₀ u₀ v₀ ε_η) {μ : Finset (Sym2 V) → ℝ}
    (hx₀ : IsHeldKarpFeasible x₀) (hε : ε_η ≤ 1 / 10 ^ 10)
    {S u v : Finset V} (hS : H.IsDegreeCut S) (hbad : BadEdgeProps H μ epsHalf S)
    (hu : u ∈ H.children S) (hv : v ∈ H.children S) (huv : u ≠ v) :
    canonicalMatchAmt H μ u v * matchingF H epsF epsB u +
      canonicalMatchAmt H μ v u * matchingF H epsF epsB v ≤
        H.bundleWeight (H.topBundle u v) * (1 + alphaMatch ε_η) := by
  have ⟨_, _, hparu⟩ := (H.mem_children_iff hS.1).mp hu
  have ⟨_, _, hparv⟩ := (H.mem_children_iff hS.1).mp hv
  unfold canonicalMatchAmt
  rw [hparu, hparv, Sym2.eq_swap (a := v) (b := u)]
  exact (canonicalMatchingFor_spec H hx₀ hε hS hbad).2.2.1 u hu v hv huv

/-- Equation (27) (`eq:matchedamount`) for `canonicalMatchAmt`, rewritten in terms of
`∑ v ∈ H.children S \ {u}, canonicalMatchAmt H μ u v`. -/
theorem canonicalMatchAmt_eq_27 (H : Hierarchy x₀ u₀ v₀ ε_η) {μ : Finset (Sym2 V) → ℝ}
    (hx₀ : IsHeldKarpFeasible x₀) (hε : ε_η ≤ 1 / 10 ^ 10)
    {S u : Finset V} (hS : H.IsDegreeCut S) (hbad : BadEdgeProps H μ epsHalf S)
    (hu : u ∈ H.children S) :
    ∑ v ∈ H.children S \ {u}, canonicalMatchAmt H μ u v =
      H.bundleWeight (H.cutUp u) * matchingZ H S epsF u := by
  have ⟨_, _, hpar⟩ := (H.mem_children_iff hS.1).mp hu
  have hrew : ∑ v ∈ H.children S \ {u}, canonicalMatchAmt H μ u v =
      ∑ v ∈ H.children S \ {u}, canonicalMatchingFor H μ S s(u, v) u :=
    sum_congr rfl fun v _ => by unfold canonicalMatchAmt; rw [hpar]
  rw [hrew, sum_children_sdiff_eq_sum_incidentBundlePairs H hu (fun p => canonicalMatchingFor H μ S p u)]
  exact (canonicalMatchingFor_spec H hx₀ hε hS hbad).2.2.2 u hu

/-- `matchDenom` for `paymentSetupOfTop` satisfies Equation (27) directly. -/
theorem matchDenom_paymentSetupOfTop (H : Hierarchy x₀ u₀ v₀ ε_η) {μ : Finset (Sym2 V) → ℝ}
    (hx₀ : IsHeldKarpFeasible x₀) (hε : ε_η ≤ 1 / 10 ^ 10)
    (happyTop : Finset V → Finset V → Finset (Sym2 V) → Prop)
    (case3Pair : Finset V → Option (Finset V × Finset V))
    {S u : Finset V} (hS : H.IsDegreeCut S) (hbad : BadEdgeProps H μ epsHalf S)
    (hu : u ∈ H.children S) :
    matchDenom H (paymentSetupOfTop H μ happyTop case3Pair) u =
      H.bundleWeight (H.cutUp u) * matchingZ H S epsF u := by
  have ⟨_, _, hpar⟩ := (H.mem_children_iff hS.1).mp hu
  unfold matchDenom paymentSetupOfTop paymentSetupOfComponents
  dsimp only
  rw [hpar]
  exact canonicalMatchAmt_eq_27 H hx₀ hε hS hbad hu

/-! ### Convenience lemmas for `paymentSetup` -/

theorem redBot_paymentSetup (H : Hierarchy x₀ u₀ v₀ ε_η) (μ : Finset (Sym2 V) → ℝ) (S : Finset V) :
    (paymentSetup H μ).redBot S = redBotCanonical H μ S := rfl

theorem matchAmt_paymentSetup (H : Hierarchy x₀ u₀ v₀ ε_η) (μ : Finset (Sym2 V) → ℝ)
    (u v : Finset V) :
    (paymentSetup H μ).matchAmt u v = canonicalMatchAmt H μ u v := rfl

theorem condRand_redBot_paymentSetup (H : Hierarchy x₀ u₀ v₀ ε_η) {μ : Finset (Sym2 V) → ℝ}
    (hx₀ : IsHeldKarpFeasible x₀) (hmax : IsMaxEntropyDist H.E x₀ μ)
    (hε : ε_η ≤ 1 / 10 ^ 10) {S : Finset V} (hS : S ∈ H.polygonCuts) :
    condRand μ ((paymentSetup H μ).redBot S) = condRand μ (maxFlowEvent H μ S) :=
  condRand_redBotCanonical H hx₀ hmax hε hS

theorem matchDenom_paymentSetup (H : Hierarchy x₀ u₀ v₀ ε_η) {μ : Finset (Sym2 V) → ℝ}
    (hx₀ : IsHeldKarpFeasible x₀) (hε : ε_η ≤ 1 / 10 ^ 10)
    {S u : Finset V} (hS : H.IsDegreeCut S) (hbad : BadEdgeProps H μ epsHalf S)
    (hu : u ∈ H.children S) :
    matchDenom H (paymentSetup H μ) u =
      H.bundleWeight (H.cutUp u) * matchingZ H S epsF u :=
  matchDenom_paymentSetupOfTop H hx₀ hε (topHappy H μ) (case3Pair H μ) hS hbad hu

theorem redTop_case3_eq_paymentSetup (H : Hierarchy x₀ u₀ v₀ ε_η) (μ : Finset (Sym2 V) → ℝ)
    {u v₁ v₂ : Finset V} (hc : case3Pair H μ u = some (v₁, v₂)) :
    (paymentSetup H μ).redTop u v₁ = (paymentSetup H μ).redTop u v₂ :=
  redTop_case3_eq_ofComponents μ (maxFlowEvent H μ) (topHappy H μ) (case3Pair H μ)
    (canonicalMatchAmt H μ) hc

/-! ### Validity for `paymentSetupOfTop` -/

/-- `paymentSetupOfTop` is a valid `PaymentSetup` assuming only Theorem 5.14
(`Payment.BadEdgesSpecFor H μ`) and the Section 5.4 top-happy event properties (`htop_prob`,
`htop_deg`); all bottom-edge (Section 5.2) and matching (Section 6) conditions are discharged from
`maxFlowEvent`, `corollary_5_9_i`, `support_condRand_maxFlowEvent`, and `lemma_6_2`. -/
theorem isValidPaymentSetup_ofTop (H : Hierarchy x₀ u₀ v₀ ε_η) {μ : Finset (Sym2 V) → ℝ}
    (hx₀ : IsHeldKarpFeasible x₀) (hmax : IsMaxEntropyDist H.E x₀ μ)
    (hε : ε_η ≤ 1 / 10 ^ 10) (hbad : Payment.BadEdgesSpecFor H μ)
    (happyTop : Finset V → Finset V → Finset (Sym2 V) → Prop)
    (case3Pair : Finset V → Option (Finset V × Finset V))
    (htop_prob : ∀ S ∈ H.cuts, H.IsDegreeCut S →
      ∀ u ∈ H.children S, ∀ v ∈ H.children S, u ≠ v →
        IsGoodTopBundle H μ epsHalf u v →
        pConst ≤ prob μ (topRedEvent happyTop case3Pair u v))
    (htop_deg : ∀ S ∈ H.cuts, H.IsDegreeCut S →
      ∀ u ∈ H.children S, ∀ v ∈ H.children S, u ≠ v →
        IsGoodTopBundle H μ epsHalf u v →
        ∀ T, μ T ≠ 0 → happyTop u v T →
          (cut H.E u ∩ T).card = 2 ∧ (cut H.E v ∩ T).card = 2) :
    IsValidPaymentSetup H μ (paymentSetupOfTop H μ happyTop case3Pair) := by
  refine isValidPaymentSetup_ofComponents H μ (maxFlowEvent H μ) happyTop case3Pair
    (canonicalMatchAmt H μ) (matchingF H epsF epsB)
    (fun u => matchingZ H (H.parent u) epsF u)
    (fun S _ => isRandEvent_maxFlowEvent H μ S)
    (fun S hS => pConst_le_randProb_maxFlowEvent H hx₀ hmax hε hS)
    (fun S hS T hμT hne => maxFlowEvent_happy H hx₀ hmax hε hS hμT hne)
    htop_prob htop_deg
    (fun _ _ _ u _ => matchingF_pos H epsB_lt_one u)
    (fun _ _ _ u _ => lt_of_lt_of_le zero_lt_one (one_le_matchingZ H (H.parent u) epsF u))
    (fun S _ hSd u hu v _ _ => canonicalMatchAmt_nonneg H hx₀ hε hSd (hbad S hSd) hu)
    (fun S _ hSd u hu v _ _ hng => canonicalMatchAmt_bad_eq_zero H hx₀ hε hSd (hbad S hSd) hu hng)
    (fun S _ hSd u hu v hv huv => canonicalMatchAmt_eq_26 H hx₀ hε hSd (hbad S hSd) hu hv huv)
    (fun S hSc hSd u hu => by
      have ⟨_, _, hpar⟩ := (H.mem_children_iff hSc).mp hu
      rw [hpar]
      exact canonicalMatchAmt_eq_27 H hx₀ hε hSd (hbad S hSd) hu)

end ConcreteLemmas

end -- public section

end MetricTSP
