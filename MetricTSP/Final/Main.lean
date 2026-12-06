module

public import MetricTSP.Statement.Main
public import MetricTSP.Payment.Theorem71
public import MetricTSP.Polygons.Statements

import MetricTSP.Final.PolyTime
import MetricTSP.Payment.Theorem433
import MetricTSP.Payment.Basic
import MetricTSP.TwoOneOne.Lemma524
import MetricTSP.TwoOneOne.Lemma525
import MetricTSP.TwoOneOne.Lemma527
import MetricTSP.TwoOneOne.Theorem528
import Mathlib.Tactic.NormNum

/-!
# Theorem 1.1 (`ImprovedApproximationStatement`)

This file completes the assembly of **Theorem 1.1** (`ImprovedApproximationStatement` in
`MetricTSP/Statement/Main.lean`) with no remaining hypotheses:

1. Bridges `lemma_5_24` (`MetricTSP/TwoOneOne/Lemma524.lean`) and `lemma_5_27`
   (`MetricTSP/TwoOneOne/Lemma527.lean`) to `lemma_5_25_paymentStatement`
   (`MetricTSP/TwoOneOne/Lemma525.lean`) and `theorem_5_28_paymentStatement`
   (`MetricTSP/TwoOneOne/Theorem528.lean`), yielding `lemma_5_25_payment_proved` and
   `theorem_5_28_payment_proved`.
2. `theorem_7_1`: **Theorem 7.1** (`thm:expI`, `Theorem_7_1_Statement`) from `theorem_7_1_of`.
3. `theorem_4_33`: **Theorem 4.33** (`thm:payment-main`, `Theorem_4_33_Statement`) from
   `theorem_4_33_of_theorem_7_1`.
4. `theorem_1_1`: **Theorem 1.1** (`ImprovedApproximationStatement`) from
   `theorem_1_1_of_theorem_4_33`.
-/

public section

namespace MetricTSP

open Finset

/-- **Theorem 1.1** (`ImprovedApproximationStatement`, `MetricTSP/Statement/Main.lean`) from
**Lemma 5.25** (`Lemma_5_25_PaymentStatement`) and **Theorem 5.28**
(`Theorem_5_28_PaymentStatement`). -/
theorem theorem_1_1_of_section_5_4 (h525 : Lemma_5_25_PaymentStatement)
    (h528 : Theorem_5_28_PaymentStatement) :
    ImprovedApproximationStatement :=
  theorem_1_1_of_theorem_4_33 (theorem_4_33_of_theorem_7_1 (theorem_7_1_of h525 h528))

/-- Bridge from `lemma_5_24` (`MetricTSP/TwoOneOne/Lemma524.lean`) to the `hlem524` hypothesis of
`lemma_5_25_paymentStatement` and `theorem_5_28_paymentStatement`. -/
private theorem lemma_5_24_bridge (V : Type) [Fintype V] [DecidableEq V]
    (x₀ : Sym2 V → ℝ) (u₀ v₀ : V) (ε_η : ℝ) (H : Hierarchy x₀ u₀ v₀ ε_η)
    (μ : Finset (Sym2 V) → ℝ)
    (hx₀ : IsHeldKarpFeasible x₀) (hε : ε_η ≤ 1 / 10 ^ 10) (hmax : IsMaxEntropyDist H.E x₀ μ)
    (S' : Finset V) (_hS' : S' ∈ H.cuts) (hS'deg : H.IsDegreeCut S')
    (u : Finset V) (hu : u ∈ H.children S') (w : Finset V) (hw : w ∈ H.children S') (huw : u ≠ w)
    (A B C : Finset (Sym2 V)) (hdeg : IsDegreePartition H epsOneOne u A B C)
    (hhalf : IsHalfEdge H epsHalf u w) (hgood : IsGoodTopBundle H μ epsHalf u w)
    (hA : epsHalf ≤ ∑ e ∈ A ∩ H.topBundle u w, x₀ e)
    (hB : epsHalf ≤ ∑ e ∈ B ∩ H.topBundle u w, x₀ e) :
    (2 / 100 : ℝ) * epsHalf ^ 2 ≤ prob211Happy H μ A B C u w := by
  refine lemma_5_24 hx₀ hmax epsHalf_pos (by rw [epsHalf_eq]; norm_num)
    epsOneOne_pos.le (by rw [epsOneOne_eq, epsHalf_eq]; norm_num)
    (hierarchy_epsEta_nonneg H hx₀) (epsEta_le_epsHalf_sq hε)
    hS'deg hu hw huw hhalf hgood hdeg ?_ ?_
  · rw [Hierarchy.bundleWeight, inter_comm]
    exact hA
  · rw [Hierarchy.bundleWeight, inter_comm]
    exact hB

/-- Bridge from `lemma_5_27` (`MetricTSP/TwoOneOne/Lemma527.lean`) to the `hlem527` hypothesis of
`theorem_5_28_paymentStatement`. -/
private theorem lemma_5_27_bridge (V : Type) [Fintype V] [DecidableEq V]
    (x₀ : Sym2 V → ℝ) (u₀ v₀ : V) (ε_η : ℝ) (H : Hierarchy x₀ u₀ v₀ ε_η)
    (μ : Finset (Sym2 V) → ℝ)
    (hx₀ : IsHeldKarpFeasible x₀) (hε : ε_η ≤ 1 / 10 ^ 10) (hmax : IsMaxEntropyDist H.E x₀ μ)
    (S' : Finset V) (_hS' : S' ∈ H.cuts) (hS'deg : H.IsDegreeCut S')
    (u : Finset V) (hu : u ∈ H.children S')
    (v₁ : Finset V) (hv₁ : v₁ ∈ H.children S') (v₂ : Finset V) (hv₂ : v₂ ∈ H.children S')
    (huv₁ : u ≠ v₁) (huv₂ : u ≠ v₂) (hv₁₂ : v₁ ≠ v₂)
    (A B C : Finset (Sym2 V)) (hdeg : IsDegreePartition H epsOneOne u A B C)
    (hh₁ : IsHalfEdge H epsHalf u v₁) (hh₂ : IsHalfEdge H epsHalf u v₂)
    (hg₁ : IsGoodTopBundle H μ epsHalf u v₁) (hg₂ : IsGoodTopBundle H μ epsHalf u v₂)
    (hB₁ : ∑ e ∈ B ∩ H.topBundle u v₁, x₀ e ≤ epsHalf)
    (hA₂ : ∑ e ∈ A ∩ H.topBundle u v₂, x₀ e ≤ epsHalf)
    (hn₁ : ¬ ((5 / 1000 : ℝ) * epsHalf ^ 2 ≤ prob211Happy H μ A B C u v₁))
    (hn₂ : ¬ ((5 / 1000 : ℝ) * epsHalf ^ 2 ≤ prob211Happy H μ A B C u v₂)) :
    (1 / 100 : ℝ) ≤ prob222Happy H μ v₁ u v₂ := by
  refine lemma_5_27 (p := (5 / 1000 : ℝ) * epsHalf ^ 2) hx₀ hmax
    epsHalf_pos (by rw [epsHalf_eq]; norm_num)
    epsOneOne_pos.le (by rw [epsOneOne_eq, epsHalf_eq]; norm_num)
    (hierarchy_epsEta_nonneg H hx₀) (epsEta_le_epsHalf_sq hε)
    le_rfl hS'deg hv₁ hu hv₂ huv₁.symm huv₂ hv₁₂
    ((isHalfEdge_comm H epsHalf u v₁).mp hh₁)
    ((isGoodTopBundle_comm H μ epsHalf u v₁).mp hg₁)
    hh₂ hg₂ hdeg ?_ ?_ hn₁ hn₂
  · rw [Hierarchy.bundleWeight, Hierarchy.topBundle, edgesBetween_comm, inter_comm]
    exact hB₁
  · rw [Hierarchy.bundleWeight, inter_comm]
    exact hA₂

/-- **Lemma 5.25** (`lem:Ais211good`, Section 5.4) specialized to the Section 7 constants, with
all hypotheses discharged. -/
theorem lemma_5_25_payment_proved : Lemma_5_25_PaymentStatement :=
  lemma_5_25_paymentStatement lemma_5_24_bridge

/-- **Theorem 5.28** (`thm:probabilistic`, Section 5.4) for polygon cuts specialized to the
Section 7 constants, with all hypotheses discharged. -/
theorem theorem_5_28_payment_proved : Theorem_5_28_PaymentStatement :=
  theorem_5_28_paymentStatement lemma_5_24_bridge lemma_5_27_bridge

/-- **Theorem 7.1** (`thm:expI`, Section 7, `payment.tex:80–85`) for the concrete Section 7
payment setup `paymentSetup H μ`, with no remaining hypotheses. -/
theorem theorem_7_1 : Theorem_7_1_Statement :=
  theorem_7_1_of lemma_5_25_payment_proved theorem_5_28_payment_proved

/-- **Theorem 4.33** (`thm:payment-main`, Section 4.6, `polygons.tex:1098–1113`), with no
remaining hypotheses. -/
theorem theorem_4_33 : Theorem_4_33_Statement :=
  theorem_4_33_of_theorem_7_1 theorem_7_1

/-- **Theorem 1.1** (Karlin, Klein and Oveis Gharan, `introduction.tex:37–39`), formalized as
`ImprovedApproximationStatement` (`MetricTSP/Statement/Main.lean`), with no remaining
hypotheses. -/
theorem theorem_1_1 : ImprovedApproximationStatement :=
  theorem_1_1_of_theorem_4_33 theorem_4_33

end MetricTSP

end -- public section
