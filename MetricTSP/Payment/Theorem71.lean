module

public import MetricTSP.Payment.Concrete

import MetricTSP.Payment.TopIncrease
import MetricTSP.Payment.BottomIncrease

/-!
# Theorem 7.1 (`thm:expI`) from Lemmas 7.2 and 7.7 (Section 7)

This file states the two Section 5.4 inputs used by Section 7 at the concrete Section 7 constants
(`epsHalf`, `epsOneOne`, `pConst`, `ε_η ≤ 10⁻¹⁰`) and deduces **Theorem 7.1** (`thm:expI`,
`Theorem_7_1_Statement`, `payment.tex:80–85`) from **Lemma 7.2** (`cor:topIncrease`, `lemma_7_2`)
and **Lemma 7.7** (`cor:botincrease`, `lemma_7_7`):

* `Lemma_5_25_PaymentStatement`: **Lemma 5.25** (`lem:Ais211good`, Section 5.4) quantified over
  the data of `Theorem_7_1_Statement`, matching the `hlem525` hypothesis of `lemma_7_2`.
* `Theorem_5_28_PaymentStatement`: **Theorem 5.28** (`thm:probabilistic`, Section 5.4) for polygon
  cuts quantified over the data of `Theorem_7_1_Statement`, matching the `h528` hypothesis of
  `lemma_7_7`.
* `theorem_7_1_of`: combines `lemma_7_2` (for good top edge bundles) and `lemma_7_7` (for polygon
  cuts, weakening `0 < β` to `0 ≤ β`) to prove `Theorem_7_1_Statement`.
-/

namespace MetricTSP

open Finset

@[expose] public section

open Classical in
/-- Statement of **Lemma 5.25** (`lem:Ais211good`, Section 5.4) specialized to the Section 7
constants (`ε_{1/2} = epsHalf`, `ε_{1/1} = epsOneOne`, `p = pConst`, `ε_η ≤ 10⁻¹⁰`), matching the
`hlem525` hypothesis of `lemma_7_2` (`MetricTSP/Payment/TopIncrease.lean`) quantified over the
data of `Theorem_7_1_Statement`. -/
def Lemma_5_25_PaymentStatement : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (x₀ : Sym2 V → ℝ) (u₀ v₀ : V)
    (ε_η : ℝ) (H : Hierarchy x₀ u₀ v₀ ε_η) (μ : Finset (Sym2 V) → ℝ),
    IsHeldKarpFeasible x₀ → u₀ ≠ v₀ → x₀ s(u₀, v₀) = 1 →
    ε_η ≤ 1 / 10 ^ 10 → IsMaxEntropyDist H.E x₀ μ →
    ∀ S' ∈ H.cuts, H.IsDegreeCut S' →
      ∀ w ∈ H.children S', ∀ A B C, IsDegreePartition H epsOneOne w A B C →
        ∑ e ∈ (A ∩ H.cutAcross w).filter (fun e =>
            IsGoodEdge H μ epsHalf e ∧ ¬ Is211GoodEdge H μ pConst A B C w e), x₀ e ≤
          1 / 2 + 4 * epsHalf

/-- Statement of **Theorem 5.28** (`thm:probabilistic`, Section 5.4) specialized to the Section 7
constants (`ε_{1/2} = epsHalf`, `ε_{1/1} = epsOneOne`, `p = pConst`, `ε_η ≤ 10⁻¹⁰`) and polygon
cuts `S ∈ H.polygonCuts`, matching the `h528` hypothesis of `lemma_7_7`
(`MetricTSP/Payment/BottomIncrease.lean`) quantified over the data of `Theorem_7_1_Statement`. -/
def Theorem_5_28_PaymentStatement : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (x₀ : Sym2 V → ℝ) (u₀ v₀ : V)
    (ε_η : ℝ) (H : Hierarchy x₀ u₀ v₀ ε_η) (μ : Finset (Sym2 V) → ℝ),
    IsHeldKarpFeasible x₀ → u₀ ≠ v₀ → x₀ s(u₀, v₀) = 1 →
    ε_η ≤ 1 / 10 ^ 10 → IsMaxEntropyDist H.E x₀ μ →
    ∀ S ∈ H.polygonCuts, S ≠ H.root → H.IsDegreeCut (H.parent S) →
      IsProbCase1 H μ S ∨ IsProbCase2 H μ S ∨ IsProbCase3 H μ S

end -- @[expose] public section

public section

/-- **Theorem 7.1** (`thm:expI`, Section 7, `payment.tex:80–85`) follows directly from
**Lemma 7.2** (`cor:topIncrease`, `lemma_7_2`) for good top edge bundles and **Lemma 7.7**
(`cor:botincrease`, `lemma_7_7`) for polygon cuts, given `Lemma_5_25_PaymentStatement` and
`Theorem_5_28_PaymentStatement`. -/
theorem theorem_7_1_of (h525 : Lemma_5_25_PaymentStatement)
    (h528 : Theorem_5_28_PaymentStatement) :
    Theorem_7_1_Statement := by
  intro V _ _ x₀ u₀ v₀ ε_η β H μ hx₀ huv he0 hε hβ hmax
  refine ⟨?_, ?_⟩
  · intro S _ hSdeg u hu v hv huv_ne hgood
    exact lemma_7_2 H hx₀ hmax hε hβ
      (h525 V x₀ u₀ v₀ ε_η H μ hx₀ huv he0 hε hmax)
      hSdeg hu hv huv_ne hgood
  · intro S hS
    exact lemma_7_7 H hx₀ hmax hε hβ.le hS
      (h528 V x₀ u₀ v₀ ε_η H μ hx₀ huv he0 hε hmax S hS)

end -- public section

end MetricTSP
