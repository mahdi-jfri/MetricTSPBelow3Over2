module

public import MetricTSP.Payment.BottomDegree
public import MetricTSP.Payment.BottomLeftmost
public import MetricTSP.Payment.BottomMiddle

import MetricTSP.Payment.Basic
import MetricTSP.Payment.Valid
import MetricTSP.Payment.NonVacuity
import MetricTSP.Hierarchy.Basic
import MetricTSP.MaxFlow.Corollaries510_511
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Bottom-edge increase bound (Lemma 7.7)

This file formalizes **Lemma 7.7** (`cor:botincrease`, `payment.tex:615–678`): for any polygon cut
`S ∈ ℋ` (under `ε_η ≤ ε_{1/2}²`), `E[I_S] ≤ 0.99994 β p`.

## Main results
* `expect_increaseBotUp_le` (`eq:ISup`, `payment.tex:627–646`): bounds `E[I_S↑]` for any non-root
  polygon cut `S ∈ ℋ` using Corollary 5.11 (`corollary_5_11`) on upward bottom edges and the
  trivial bound (`eq:trivialbottomupS`) on upward top edges and edges in `C↑`.
* `lemma_7_7` (`cor:botincrease`, `payment.tex:615–678`): combines `expect_increaseBotUp_le` with:
  - **Case 0 (`S = H.root`):** the printed proof (`payment.tex:655–677`) splits
    into three cases on `p(S)` without handling the root cut `S = V \ {u₀, v₀}`, which can be a
    polygon cut and has no parent. Every edge in `δ(V \ {u₀, v₀}) = δ({u₀, v₀})` is bad and has
    `r_e = 0`, so `I_S = 0` identically. See `corrections/paper.md`, "Lemma 7.7, a root that is a
    polygon cut".
  - **Case 1 (`p(S)` is a degree cut):** Lemma 7.8 (`lemma_7_8`).
  - **Case 2 (`p(S)` is a polygon cut, `S` leftmost or rightmost):** Lemma 7.9 (`lemma_7_9`).
  - **Case 3 (`p(S)` is a polygon cut, `S` middle child):** Lemma 7.11 (`lemma_7_11`).
-/

public section

namespace MetricTSP

open Finset Payment.Bottom

section BottomUp

variable {V : Type} [Fintype V] [DecidableEq V]
variable {x₀ : Sym2 V → ℝ} {u₀ v₀ : V} {ε_η β : ℝ}

/-- `increaseBotOn` on the empty edge set is `0`. -/
private theorem increaseBotOn_empty (H : Hierarchy x₀ u₀ v₀ ε_η) (μ : Finset (Sym2 V) → ℝ)
    (β : ℝ) (setup : PaymentSetup V) (S : Finset V) (T : Finset (Sym2 V)) :
    increaseBotOn H μ β setup S ∅ T = 0 := by
  classical
  simp [increaseBotOn, reductionSum]

/-- Finite subadditivity of `I_S(D)`: `I_S(D) ≤ ∑ f ∈ D, I_S({f})`. -/
private theorem increaseBotOn_le_sum_singleton (H : Hierarchy x₀ u₀ v₀ ε_η)
    (μ : Finset (Sym2 V) → ℝ) (β : ℝ) (setup : PaymentSetup V)
    (hx₀ : IsHeldKarpFeasible x₀) (S : Finset V) (D T : Finset (Sym2 V)) :
    increaseBotOn H μ β setup S D T ≤
      ∑ f ∈ D, increaseBotOn H μ β setup S {f} T := by
  induction D using Finset.induction_on with
  | empty =>
    rw [increaseBotOn_empty, sum_empty]
  | @insert f D hfD ih =>
    rw [sum_insert hfD, ← singleton_union]
    have hdisj : Disjoint ({f} : Finset (Sym2 V)) D := disjoint_singleton_left.mpr hfD
    have hun := increaseBotOn_union_le H μ β setup hx₀ S hdisj T
    linarith only [hun, ih]

/-- Any internal edge `f ∈ H.cutUp S` has `S ⊆ H.edgeParent f` (`H.IsDescendant S (H.edgeParent f)`). -/
private theorem isDescendant_edgeParent_of_mem_cutUp (H : Hierarchy x₀ u₀ v₀ ε_η)
    {S : Finset V} (hS : S ∈ H.cuts) {f : Sym2 V}
    (hf : f ∈ H.cutUp S) (hint : H.IsInternalEdge f) :
    H.IsDescendant S (H.edgeParent f) := by
  have hS'_mem : H.edgeParent f ∈ H.cuts := H.edgeParent_mem hint
  refine ⟨hS, hS'_mem, ?_⟩
  have hf_cutS : f ∈ cut H.E S := (mem_inter.mp hf).1
  induction f using Sym2.ind with
  | _ a b =>
    have haS' : a ∈ H.edgeParent s(a, b) := H.mem_edgeParent_of_mem hint (Sym2.mem_mk_left a b)
    have hbS' : b ∈ H.edgeParent s(a, b) := H.mem_edgeParent_of_mem hint (Sym2.mem_mk_right a b)
    rcases (mem_cut.mp hf_cutS).2 with ⟨haS, hbS⟩ | ⟨hbS, haS⟩
    · rcases H.laminar S hS (H.edgeParent s(a, b)) hS'_mem with hsub | hsub | hdisj
      · exact hsub
      · exact absurd (hsub hbS') hbS
      · exact absurd haS' (disjoint_left.mp hdisj haS)
    · rcases H.laminar S hS (H.edgeParent s(a, b)) hS'_mem with hsub | hsub | hdisj
      · exact hsub
      · exact absurd (hsub haS') haS
      · exact absurd hbS' (disjoint_left.mp hdisj hbS)

/-- Nonnegativity and expectation upper bound for `reduction` of any edge `f` under
`paymentSetupOfTop H μ happyTop case3Pair`. -/
private theorem reduction_expect_le_of_not_bottom (H : Hierarchy x₀ u₀ v₀ ε_η)
    {μ : Finset (Sym2 V) → ℝ} (hx₀ : IsHeldKarpFeasible x₀) (hβ : 0 ≤ β)
    {happyTop : Finset V → Finset V → Finset (Sym2 V) → Prop}
    {case3Pair : Finset V → Option (Finset V × Finset V)}
    (htop_prob : ∀ S' ∈ H.cuts, H.IsDegreeCut S' →
      ∀ u ∈ H.children S', ∀ v ∈ H.children S', u ≠ v →
        IsGoodTopBundle H μ epsHalf u v →
        pConst ≤ prob μ (topRedEvent happyTop case3Pair u v))
    {f : Sym2 V} (hnb : ¬ H.IsBottomEdge f) :
    let setup := paymentSetupOfTop H μ happyTop case3Pair
    (∀ T, 0 ≤ reduction H μ β setup T f) ∧
    expect μ (fun T => reduction H μ β setup T f) ≤ tau β * pConst * x₀ f := by
  classical
  intro setup
  by_cases htg : H.IsTopEdge f ∧ IsGoodEdge H μ epsHalf f
  · rcases htg.2 with hb' | ⟨_, u, hu, v, hv, huv, hf_bun, hgood⟩
    · exact absurd hb' hnb
    · have hS' := htg.1.2
      have h1 : pConst ≤ randProb μ (randEventOfPred (topRedEvent happyTop case3Pair u v)) := by
        rw [randProb_ofPred]
        exact htop_prob _ hS'.1 hS' u hu v hv huv hgood
      have h2 : pConst ≤ randProb μ (randEventOfPred (topRedEvent happyTop case3Pair v u)) := by
        rw [randProb_ofPred]
        exact htop_prob _ hS'.1 hS' v hv u hu huv.symm ((isGoodTopBundle_comm H μ epsHalf u v).mp hgood)
      have hr1 : IsRandEvent (setup.redTop u v) :=
        isRandEvent_subsampleEvent (isRandEvent_ofPred _) pConst_pos.le h1
      have hr2 : IsRandEvent (setup.redTop v u) :=
        isRandEvent_subsampleEvent (isRandEvent_ofPred _) pConst_pos.le h2
      have hp1 : randProb μ (setup.redTop u v) = pConst :=
        randProb_subsampleEvent (lt_of_lt_of_le pConst_pos h1).ne'
      have hp2 : randProb μ (setup.redTop v u) = pConst :=
        randProb_subsampleEvent (lt_of_lt_of_le pConst_pos h2).ne'
      have hred : ∀ T, reduction H μ β setup T f =
          (1 / 2) * tau β * x₀ f * (setup.redTop u v T + setup.redTop v u T) :=
        fun T => reduction_of_mem_topBundle_good H μ β setup T hS' hu hv huv hgood hf_bun
      refine ⟨fun T => ?_, ?_⟩
      · rw [hred T]
        exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (tau_nonneg hβ)) (hx₀.2.2.1 f))
          (add_nonneg (hr1 T).1 (hr2 T).1)
      · have hexp : expect μ (fun T => reduction H μ β setup T f) =
            (1 / 2) * tau β * x₀ f * (randProb μ (setup.redTop u v) + randProb μ (setup.redTop v u)) := by
          simp only [expect, randProb, hred, mul_add, sum_add_distrib, mul_sum]
          congr 1 <;> refine sum_congr rfl fun T _ => by ring
        rw [hexp, hp1, hp2]
        exact le_of_eq (by ring)
  · have hng : ¬ IsGoodEdge H μ epsHalf f := fun hg => by
      rcases hg with hb' | ⟨ht, u, hu, v, hv, huv, hf_bun, hgood⟩
      · exact hnb hb'
      · exact htg ⟨ht, Or.inr ⟨ht, u, hu, v, hv, huv, hf_bun, hgood⟩⟩
    have hred : ∀ T, reduction H μ β setup T f = 0 :=
      fun T => reduction_of_not_isGoodEdge H μ β setup T hng
    refine ⟨fun T => by rw [hred T], ?_⟩
    simp only [expect, hred, mul_zero, sum_const_zero]
    exact mul_nonneg (mul_nonneg (tau_nonneg hβ) pConst_pos.le) (hx₀.2.2.1 f)

/-- Equation (`eq:ISup`, `payment.tex:642–646`): for any polygon cut `S ∈ ℋ` and `ε_η ≤ 10⁻¹⁰`,
`E[I_S↑] ≤ (1 + ε_η) * tau β * p * x(δ↑(S)) + 2 * ε_η * p * β`
for the concrete Section 7 payment setup `paymentSetup H μ`. -/
theorem expect_increaseBotUp_le (H : Hierarchy x₀ u₀ v₀ ε_η) {μ : Finset (Sym2 V) → ℝ}
    (hx₀ : IsHeldKarpFeasible x₀) (hmax : IsMaxEntropyDist H.E x₀ μ)
    (hε : ε_η ≤ 1 / 10 ^ 10) (hβ : 0 ≤ β)
    {S : Finset V} (hS : S ∈ H.polygonCuts) :
    expect μ (increaseBotUp H μ β (paymentSetup H μ) S) ≤
      (1 + ε_η) * tau β * pConst * (∑ e ∈ H.cutUp S, x₀ e) + 2 * ε_η * pConst * β := by
  classical
  set setup := paymentSetup H μ
  have htop_prob : ∀ S' ∈ H.cuts, H.IsDegreeCut S' →
      ∀ u ∈ H.children S', ∀ v ∈ H.children S', u ≠ v →
        IsGoodTopBundle H μ epsHalf u v →
        pConst ≤ prob μ (topRedEvent (topHappy H μ) (case3Pair H μ) u v) :=
    fun S' hS' hSd u hu v hv huv hgood =>
      prob_topRedEvent_paymentSetup_ge H hx₀ hmax hε hS' hSd hu hv huv hgood
  have hScuts : S ∈ H.cuts := H.polygonCuts_subset hS
  have hε_nn : 0 ≤ ε_η := hierarchy_epsEta_nonneg H hx₀
  have hε_num : ε_η ≤ 1 / 25000000 := by linarith only [hε]
  have hεM : 660 * ε_η < epsM := by
    unfold epsM; linarith only [hε_num]
  -- Subadditivity over singletons `f ∈ H.cutUp S`.
  have hsubadd : expect μ (increaseBotUp H μ β setup S) ≤
      ∑ f ∈ H.cutUp S, expect μ (increaseBotOn H μ β setup S {f}) := by
    have hpt : ∀ T, increaseBotUp H μ β setup S T ≤
        ∑ f ∈ H.cutUp S, increaseBotOn H μ β setup S {f} T :=
      fun T => increaseBotOn_le_sum_singleton H μ β setup hx₀ S (H.cutUp S) T
    calc
      expect μ (increaseBotUp H μ β setup S)
          ≤ expect μ (fun T => ∑ f ∈ H.cutUp S, increaseBotOn H μ β setup S {f} T) :=
            sum_le_sum fun T _ => mul_le_mul_of_nonneg_left (hpt T) (hmax.1.1.1 T)
      _ = ∑ f ∈ H.cutUp S, expect μ (increaseBotOn H μ β setup S {f}) := by
            simp only [expect, mul_sum]; rw [sum_comm]
  -- Bound each singleton term `E[I_S({f})]` depending on whether `f ∈ A↑`, `f ∈ B↑`, or `f ∈ C↑`.
  have hA_bound : ∀ f ∈ H.restrictUp S (H.polyA S),
      expect μ (increaseBotOn H μ β setup S {f}) ≤ (1 + ε_η) * tau β * pConst * x₀ f := by
    intro f hf
    rcases mem_inter.mp hf with ⟨hfA, hfUp⟩
    have hfnotB : f ∉ H.polyB S := disjoint_left.mp (H.disjoint_polyA_polyB hS) hfA
    have hfnotC : f ∉ H.polyC S := disjoint_left.mp (H.disjoint_polyA_polyC S) hfA
    have hA_eq : H.polyA S ∩ {f} = {f} := inter_eq_right.mpr (singleton_subset_iff.mpr hfA)
    have hB_eq : H.polyB S ∩ {f} = ∅ := disjoint_iff_inter_eq_empty.mp (disjoint_singleton_right.mpr hfnotB)
    have hC_eq : H.polyC S ∩ {f} = ∅ := disjoint_iff_inter_eq_empty.mp (disjoint_singleton_right.mpr hfnotC)
    by_cases hbot : H.IsBottomEdge f
    · set S' := H.edgeParent f
      have hS'poly : S' ∈ H.polygonCuts := hbot.2
      have hdesc : H.IsDescendant S S' := isDescendant_edgeParent_of_mem_cutUp H hScuts hfUp hbot.1
      have h511 := (corollary_5_11 hx₀ hmax hS hS'poly hdesc hεM).1
      have hrb_nn : ∀ T, 0 ≤ redBotCanonical H μ S' T :=
        fun T => (isRandEvent_redBotCanonical_of_lt H hx₀ hmax hεM hS'poly T).1
      have hpt : ∀ T, increaseBotOn H μ β setup S {f} T =
          (1 + ε_η) * β * x₀ f * (if ¬ H.IsLeftHappy S T then redBotCanonical H μ S' T else 0) := by
        intro T
        unfold increaseBotOn
        rw [hA_eq, hB_eq, hC_eq]
        simp only [reductionSum, sum_empty, ite_self, add_zero, sum_singleton]
        rw [reduction_of_isBottomEdge H μ β setup T hbot]
        change (1 + ε_η) * max (if ¬ H.IsLeftHappy S T then β * x₀ f * redBotCanonical H μ S' T else 0) 0 = _
        have hnn : 0 ≤ if ¬ H.IsLeftHappy S T then β * x₀ f * redBotCanonical H μ S' T else 0 := by
          by_cases h : H.IsLeftHappy S T
          · simp [h]
          · simp only [h, not_false_eq_true, ↓reduceIte]
            exact mul_nonneg (mul_nonneg hβ (hx₀.2.2.1 f)) (hrb_nn T)
        rw [max_eq_left hnn]
        by_cases h : H.IsLeftHappy S T
        · simp [h]
        · simp only [h, not_false_eq_true, ↓reduceIte]; ring
      have hexp_eq : expect μ (increaseBotOn H μ β setup S {f}) =
          (1 + ε_η) * β * x₀ f * pConst *
            prob (condRand μ (maxFlowEvent H μ S')) (fun T => ¬ H.IsLeftHappy S T) := by
        have h1 : expect μ (increaseBotOn H μ β setup S {f}) =
            ((1 + ε_η) * β * x₀ f) *
              ∑ T, if ¬ H.IsLeftHappy S T then μ T * redBotCanonical H μ S' T else 0 := by
          simp only [expect, hpt, mul_sum]
          refine sum_congr rfl fun T _ => by
            by_cases h : H.IsLeftHappy S T
            · simp [h]
            · simp only [h, not_false_eq_true, ↓reduceIte]; ring
        have h2 : (∑ T, if ¬ H.IsLeftHappy S T then μ T * redBotCanonical H μ S' T else 0) =
            pConst * prob (condRand μ (maxFlowEvent H μ S')) (fun T => ¬ H.IsLeftHappy S T) := by
          rw [← condRand_redBotCanonical_of_lt H hx₀ hmax hεM hS'poly, prob_condRand,
            randProb_redBotCanonical_of_lt H hx₀ hmax hεM hS'poly,
            mul_div_cancel₀ _ pConst_pos.ne']
          refine sum_congr rfl fun T _ => by by_cases h : H.IsLeftHappy S T <;> simp [h]
        rw [h1, h2]; ring
      rw [hexp_eq]
      have hcoeff_nn : 0 ≤ (1 + ε_η) * β * x₀ f * pConst :=
        mul_nonneg (mul_nonneg (mul_nonneg (by linarith only [hε_nn]) hβ) (hx₀.2.2.1 f)) pConst_pos.le
      have hstep1 := mul_le_mul_of_nonneg_left h511 hcoeff_nn
      have hratio : (56797 / 100000 : ℝ) ≤ tauRatio := by unfold tauRatio; norm_num
      have hstep2 : (1 + ε_η) * β * x₀ f * pConst * (56797 / 100000) ≤
          (1 + ε_η) * tau β * pConst * x₀ f := by
        have heq : (1 + ε_η) * tau β * pConst * x₀ f =
            ((1 + ε_η) * β * x₀ f * pConst) * tauRatio := by unfold tau; ring
        rw [heq]
        exact mul_le_mul_of_nonneg_left hratio hcoeff_nn
      exact hstep1.trans hstep2
    · have ⟨hnn, hexp_le⟩ := reduction_expect_le_of_not_bottom H hx₀ hβ htop_prob hbot
      have hpt : ∀ T, increaseBotOn H μ β setup S {f} T ≤ (1 + ε_η) * reduction H μ β setup T f := by
        intro T
        unfold increaseBotOn
        rw [hA_eq, hB_eq, hC_eq]
        simp only [reductionSum, sum_empty, ite_self, add_zero, sum_singleton]
        have h1 : max (if ¬ H.IsLeftHappy S T then reduction H μ β setup T f else 0) 0 ≤
            reduction H μ β setup T f := by
          by_cases h : H.IsLeftHappy S T
          · simp only [h, not_true_eq_false, ↓reduceIte, max_self]; exact hnn T
          · simp only [h, not_false_eq_true, ↓reduceIte]; exact max_le le_rfl (hnn T)
        exact mul_le_mul_of_nonneg_left h1 (by linarith only [hε_nn])
      calc
        expect μ (increaseBotOn H μ β setup S {f})
            ≤ expect μ (fun T => (1 + ε_η) * reduction H μ β setup T f) :=
              sum_le_sum fun T _ => mul_le_mul_of_nonneg_left (hpt T) (hmax.1.1.1 T)
        _ = (1 + ε_η) * expect μ (fun T => reduction H μ β setup T f) := by
              simp only [expect, mul_sum]; refine sum_congr rfl fun T _ => by ring
        _ ≤ (1 + ε_η) * (tau β * pConst * x₀ f) :=
              mul_le_mul_of_nonneg_left hexp_le (by linarith only [hε_nn])
        _ = (1 + ε_η) * tau β * pConst * x₀ f := by ring
  have hB_bound : ∀ f ∈ H.restrictUp S (H.polyB S),
      expect μ (increaseBotOn H μ β setup S {f}) ≤ (1 + ε_η) * tau β * pConst * x₀ f := by
    intro f hf
    rcases mem_inter.mp hf with ⟨hfB, hfUp⟩
    have hfnotA : f ∉ H.polyA S := disjoint_right.mp (H.disjoint_polyA_polyB hS) hfB
    have hfnotC : f ∉ H.polyC S := disjoint_left.mp (H.disjoint_polyB_polyC S) hfB
    have hA_eq : H.polyA S ∩ {f} = ∅ := disjoint_iff_inter_eq_empty.mp (disjoint_singleton_right.mpr hfnotA)
    have hB_eq : H.polyB S ∩ {f} = {f} := inter_eq_right.mpr (singleton_subset_iff.mpr hfB)
    have hC_eq : H.polyC S ∩ {f} = ∅ := disjoint_iff_inter_eq_empty.mp (disjoint_singleton_right.mpr hfnotC)
    by_cases hbot : H.IsBottomEdge f
    · set S' := H.edgeParent f
      have hS'poly : S' ∈ H.polygonCuts := hbot.2
      have hdesc : H.IsDescendant S S' := isDescendant_edgeParent_of_mem_cutUp H hScuts hfUp hbot.1
      have h511 := (corollary_5_11 hx₀ hmax hS hS'poly hdesc hεM).2
      have hrb_nn : ∀ T, 0 ≤ redBotCanonical H μ S' T :=
        fun T => (isRandEvent_redBotCanonical_of_lt H hx₀ hmax hεM hS'poly T).1
      have hpt : ∀ T, increaseBotOn H μ β setup S {f} T =
          (1 + ε_η) * β * x₀ f * (if ¬ H.IsRightHappy S T then redBotCanonical H μ S' T else 0) := by
        intro T
        unfold increaseBotOn
        rw [hA_eq, hB_eq, hC_eq]
        simp only [reductionSum, sum_empty, ite_self, add_zero, sum_singleton]
        rw [reduction_of_isBottomEdge H μ β setup T hbot]
        change (1 + ε_η) * max 0 (if ¬ H.IsRightHappy S T then β * x₀ f * redBotCanonical H μ S' T else 0) = _
        have hnn : 0 ≤ if ¬ H.IsRightHappy S T then β * x₀ f * redBotCanonical H μ S' T else 0 := by
          by_cases h : H.IsRightHappy S T
          · simp [h]
          · simp only [h, not_false_eq_true, ↓reduceIte]
            exact mul_nonneg (mul_nonneg hβ (hx₀.2.2.1 f)) (hrb_nn T)
        rw [max_eq_right hnn]
        by_cases h : H.IsRightHappy S T
        · simp [h]
        · simp only [h, not_false_eq_true, ↓reduceIte]; ring
      have hexp_eq : expect μ (increaseBotOn H μ β setup S {f}) =
          (1 + ε_η) * β * x₀ f * pConst *
            prob (condRand μ (maxFlowEvent H μ S')) (fun T => ¬ H.IsRightHappy S T) := by
        have h1 : expect μ (increaseBotOn H μ β setup S {f}) =
            ((1 + ε_η) * β * x₀ f) *
              ∑ T, if ¬ H.IsRightHappy S T then μ T * redBotCanonical H μ S' T else 0 := by
          simp only [expect, hpt, mul_sum]
          refine sum_congr rfl fun T _ => by
            by_cases h : H.IsRightHappy S T
            · simp [h]
            · simp only [h, not_false_eq_true, ↓reduceIte]; ring
        have h2 : (∑ T, if ¬ H.IsRightHappy S T then μ T * redBotCanonical H μ S' T else 0) =
            pConst * prob (condRand μ (maxFlowEvent H μ S')) (fun T => ¬ H.IsRightHappy S T) := by
          rw [← condRand_redBotCanonical_of_lt H hx₀ hmax hεM hS'poly, prob_condRand,
            randProb_redBotCanonical_of_lt H hx₀ hmax hεM hS'poly,
            mul_div_cancel₀ _ pConst_pos.ne']
          refine sum_congr rfl fun T _ => by by_cases h : H.IsRightHappy S T <;> simp [h]
        rw [h1, h2]; ring
      rw [hexp_eq]
      have hcoeff_nn : 0 ≤ (1 + ε_η) * β * x₀ f * pConst :=
        mul_nonneg (mul_nonneg (mul_nonneg (by linarith only [hε_nn]) hβ) (hx₀.2.2.1 f)) pConst_pos.le
      have hstep1 := mul_le_mul_of_nonneg_left h511 hcoeff_nn
      have hratio : (56797 / 100000 : ℝ) ≤ tauRatio := by unfold tauRatio; norm_num
      have hstep2 : (1 + ε_η) * β * x₀ f * pConst * (56797 / 100000) ≤
          (1 + ε_η) * tau β * pConst * x₀ f := by
        have heq : (1 + ε_η) * tau β * pConst * x₀ f =
            ((1 + ε_η) * β * x₀ f * pConst) * tauRatio := by unfold tau; ring
        rw [heq]
        exact mul_le_mul_of_nonneg_left hratio hcoeff_nn
      exact hstep1.trans hstep2
    · have ⟨hnn, hexp_le⟩ := reduction_expect_le_of_not_bottom H hx₀ hβ htop_prob hbot
      have hpt : ∀ T, increaseBotOn H μ β setup S {f} T ≤ (1 + ε_η) * reduction H μ β setup T f := by
        intro T
        unfold increaseBotOn
        rw [hA_eq, hB_eq, hC_eq]
        simp only [reductionSum, sum_empty, ite_self, add_zero, sum_singleton]
        have h1 : max 0 (if ¬ H.IsRightHappy S T then reduction H μ β setup T f else 0) ≤
            reduction H μ β setup T f := by
          by_cases h : H.IsRightHappy S T
          · simp only [h, not_true_eq_false, ↓reduceIte, max_self]; exact hnn T
          · simp only [h, not_false_eq_true, ↓reduceIte]; exact max_le (hnn T) le_rfl
        exact mul_le_mul_of_nonneg_left h1 (by linarith only [hε_nn])
      calc
        expect μ (increaseBotOn H μ β setup S {f})
            ≤ expect μ (fun T => (1 + ε_η) * reduction H μ β setup T f) :=
              sum_le_sum fun T _ => mul_le_mul_of_nonneg_left (hpt T) (hmax.1.1.1 T)
        _ = (1 + ε_η) * expect μ (fun T => reduction H μ β setup T f) := by
              simp only [expect, mul_sum]; refine sum_congr rfl fun T _ => by ring
        _ ≤ (1 + ε_η) * (tau β * pConst * x₀ f) :=
              mul_le_mul_of_nonneg_left hexp_le (by linarith only [hε_nn])
        _ = (1 + ε_η) * tau β * pConst * x₀ f := by ring
  have hC_bound : ∀ f ∈ H.restrictUp S (H.polyC S),
      expect μ (increaseBotOn H μ β setup S {f}) ≤ (1 + ε_η) * β * pConst * x₀ f := by
    intro f hf
    rcases mem_inter.mp hf with ⟨hfC, _⟩
    have hfnotA : f ∉ H.polyA S := disjoint_right.mp (H.disjoint_polyA_polyC S) hfC
    have hfnotB : f ∉ H.polyB S := disjoint_right.mp (H.disjoint_polyB_polyC S) hfC
    have hA_eq : H.polyA S ∩ {f} = ∅ := disjoint_iff_inter_eq_empty.mp (disjoint_singleton_right.mpr hfnotA)
    have hB_eq : H.polyB S ∩ {f} = ∅ := disjoint_iff_inter_eq_empty.mp (disjoint_singleton_right.mpr hfnotB)
    have hC_eq : H.polyC S ∩ {f} = {f} := inter_eq_right.mpr (singleton_subset_iff.mpr hfC)
    have ⟨hnn, hexp_le⟩ : (∀ T, 0 ≤ reduction H μ β setup T f) ∧
        expect μ (fun T => reduction H μ β setup T f) ≤ β * pConst * x₀ f := by
      by_cases hbot : H.IsBottomEdge f
      · set S' := H.edgeParent f
        have hS'poly : S' ∈ H.polygonCuts := hbot.2
        have hrb_nn : ∀ T, 0 ≤ redBotCanonical H μ S' T :=
          fun T => (isRandEvent_redBotCanonical_of_lt H hx₀ hmax hεM hS'poly T).1
        refine ⟨fun T => ?_, ?_⟩
        · rw [reduction_of_isBottomEdge H μ β setup T hbot]
          exact mul_nonneg (mul_nonneg hβ (hx₀.2.2.1 f)) (hrb_nn T)
        · have hexp_eq : expect μ (fun T => reduction H μ β setup T f) =
              β * x₀ f * randProb μ (redBotCanonical H μ S') := by
            simp only [expect, randProb, reduction_of_isBottomEdge H μ β setup _ hbot, mul_sum]
            refine sum_congr rfl fun T _ => by
              change μ T * (β * x₀ f * redBotCanonical H μ S' T) =
                β * x₀ f * (μ T * redBotCanonical H μ S' T)
              ring
          rw [hexp_eq, randProb_redBotCanonical_of_lt H hx₀ hmax hεM hS'poly]
          exact le_of_eq (by ring)
      · have ⟨hnn, hle⟩ := reduction_expect_le_of_not_bottom H hx₀ hβ htop_prob hbot
        refine ⟨hnn, hle.trans ?_⟩
        have h1 : tau β * pConst * x₀ f ≤ β * pConst * x₀ f :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (tau_le_beta hβ) pConst_pos.le) (hx₀.2.2.1 f)
        exact h1
    have hpt : ∀ T, increaseBotOn H μ β setup S {f} T ≤ (1 + ε_η) * reduction H μ β setup T f := by
      intro T
      unfold increaseBotOn
      rw [hA_eq, hB_eq, hC_eq]
      simp only [reductionSum, sum_empty, ite_self, max_self, zero_add, sum_singleton]
      have h1 : (if ¬ H.IsHappy S T then reduction H μ β setup T f else 0) ≤
          reduction H μ β setup T f := by
        by_cases h : H.IsHappy S T
        · simp only [h, not_true_eq_false, ↓reduceIte]; exact hnn T
        · simp only [h, not_false_eq_true, ↓reduceIte]; exact le_rfl
      exact mul_le_mul_of_nonneg_left h1 (by linarith only [hε_nn])
    calc
      expect μ (increaseBotOn H μ β setup S {f})
          ≤ expect μ (fun T => (1 + ε_η) * reduction H μ β setup T f) :=
            sum_le_sum fun T _ => mul_le_mul_of_nonneg_left (hpt T) (hmax.1.1.1 T)
      _ = (1 + ε_η) * expect μ (fun T => reduction H μ β setup T f) := by
            simp only [expect, mul_sum]; refine sum_congr rfl fun T _ => by ring
      _ ≤ (1 + ε_η) * (β * pConst * x₀ f) :=
            mul_le_mul_of_nonneg_left hexp_le (by linarith only [hε_nn])
      _ = (1 + ε_η) * β * pConst * x₀ f := by ring
  -- Sum the bounds over `H.cutUp S = A↑ ∪ B↑ ∪ C↑`.
  have hdisjAB : Disjoint (H.restrictUp S (H.polyA S)) (H.restrictUp S (H.polyB S)) :=
    (H.disjoint_polyA_polyB hS).mono inter_subset_left inter_subset_left
  have hdisjABC : Disjoint (H.restrictUp S (H.polyA S) ∪ H.restrictUp S (H.polyB S))
      (H.restrictUp S (H.polyC S)) :=
    disjoint_union_left.mpr
      ⟨(H.disjoint_polyA_polyC S).mono inter_subset_left inter_subset_left,
       (H.disjoint_polyB_polyC S).mono inter_subset_left inter_subset_left⟩
  have hsplit_sum : ∑ f ∈ H.cutUp S, expect μ (increaseBotOn H μ β setup S {f}) =
      (∑ f ∈ H.restrictUp S (H.polyA S), expect μ (increaseBotOn H μ β setup S {f})) +
      (∑ f ∈ H.restrictUp S (H.polyB S), expect μ (increaseBotOn H μ β setup S {f})) +
      (∑ f ∈ H.restrictUp S (H.polyC S), expect μ (increaseBotOn H μ β setup S {f})) := by
    rw [cutUp_eq_restrictUp_union H hS, sum_union hdisjABC, sum_union hdisjAB]
  have hsumA := sum_le_sum hA_bound
  have hsumB := sum_le_sum hB_bound
  have hsumC := sum_le_sum hC_bound
  rw [← mul_sum] at hsumA hsumB hsumC
  have hAB_le_cutUp : (∑ e ∈ H.restrictUp S (H.polyA S), x₀ e) +
      (∑ e ∈ H.restrictUp S (H.polyB S), x₀ e) ≤ ∑ e ∈ H.cutUp S, x₀ e := by
    rw [← sum_union hdisjAB]
    exact sum_le_sum_of_subset_of_nonneg (union_subset inter_subset_right inter_subset_right)
      fun e _ _ => hx₀.2.2.1 e
  have hCup_le : ∑ e ∈ H.restrictUp S (H.polyC S), x₀ e ≤ ε_η :=
    (sum_le_sum_of_subset_of_nonneg inter_subset_left fun e _ _ => hx₀.2.2.1 e).trans
      (H.polyC_weight_le hS)
  have hcoeff_tau : 0 ≤ (1 + ε_η) * tau β * pConst :=
    mul_nonneg (mul_nonneg (by linarith only [hε_nn]) (tau_nonneg hβ)) pConst_pos.le
  have hcoeff_beta : 0 ≤ (1 + ε_η) * β * pConst :=
    mul_nonneg (mul_nonneg (by linarith only [hε_nn]) hβ) pConst_pos.le
  have hAB_mul := mul_le_mul_of_nonneg_left hAB_le_cutUp hcoeff_tau
  have hC_mul := mul_le_mul_of_nonneg_left hCup_le hcoeff_beta
  have hε_le1 : ε_η ≤ 1 := by linarith only [hε_num]
  have hC_num : (1 + ε_η) * β * pConst * ε_η ≤ 2 * ε_η * pConst * β := by
    have hβp_nn : 0 ≤ β * pConst := mul_nonneg hβ pConst_pos.le
    have h : (1 + ε_η) * ε_η ≤ 2 * ε_η := by nlinarith only [hε_nn, hε_le1]
    nlinarith only [h, hβp_nn]
  linarith only [hsubadd, hsplit_sum, hsumA, hsumB, hsumC, hAB_mul, hC_mul, hC_num]

end BottomUp

section Lemma77

variable {V : Type} [Fintype V] [DecidableEq V]
variable {x₀ : Sym2 V → ℝ} {u₀ v₀ : V} {ε_η β : ℝ}

/-- **Lemma 7.7** (`cor:botincrease`, Bottom Edge Increase, `payment.tex:615–678`):
If `ε_η ≤ 10⁻¹⁰` and `0 ≤ β`, then for any polygon cut `S ∈ ℋ` and the concrete Section 7 payment
setup `paymentSetup H μ`,
`E[I_S] ≤ 0.99994 β p`,
assuming Theorem 5.28 (`thm:probabilistic`) when `S ≠ H.root` has a degree-cut parent `H.parent S`:
`IsProbCase1 H μ S ∨ IsProbCase2 H μ S ∨ IsProbCase3 H μ S`.

Departure from the paper: handles the missing root-polygon case `S = V \ {u₀, v₀}` (`I_S = 0`
identically). See `corrections/paper.md`, "Lemma 7.7, a root that is a polygon cut". -/
theorem lemma_7_7 (H : Hierarchy x₀ u₀ v₀ ε_η) {μ : Finset (Sym2 V) → ℝ}
    (hx₀ : IsHeldKarpFeasible x₀) (hmax : IsMaxEntropyDist H.E x₀ μ)
    (hε : ε_η ≤ 1 / 10 ^ 10) (hβ : 0 ≤ β)
    {S : Finset V} (hS : S ∈ H.polygonCuts)
    (h528 : S ≠ H.root → H.IsDegreeCut (H.parent S) →
      IsProbCase1 H μ S ∨ IsProbCase2 H μ S ∨ IsProbCase3 H μ S) :
    expect μ (increaseBot H μ β (paymentSetup H μ) S) ≤
      (99994 / 100000 : ℝ) * β * pConst := by
  classical
  set setup := paymentSetup H μ
  have hScuts : S ∈ H.cuts := H.polygonCuts_subset hS
  have hε_nn : 0 ≤ ε_η := hierarchy_epsEta_nonneg H hx₀
  have hε_num : ε_η ≤ 1 / 25000000 := by linarith only [hε]
  have hεM : 660 * ε_η < epsM := by
    unfold epsM; linarith only [hε_num]
  have hβp_nn : 0 ≤ β * pConst := mul_nonneg hβ pConst_pos.le
  -- **Case 0 (`S = H.root`):** every edge in `δ(H.root)` is incident to `u₀` or `v₀`,
  -- hence bad with `r_e = 0`, so `I_S = 0` identically.
  by_cases hroot : S = H.root
  · subst hroot
    have hred0 : ∀ e ∈ cut H.E H.root, ∀ T, reduction H μ β setup T e = 0 := by
      intro e he T
      apply reduction_of_not_isGoodEdge
      apply not_isGoodEdge_of_mem_u₀_or_v₀
      induction e using Sym2.ind with
      | _ a b =>
        rcases (mem_cut.mp he).2 with ⟨_, hb⟩ | ⟨_, ha⟩
        · simp only [Hierarchy.root, mem_sdiff, mem_univ, true_and, mem_insert, mem_singleton,
            not_or, not_and_or, not_not] at hb
          rcases hb with hbu | hbv
          · rw [hbu]; exact Or.inl (Sym2.mem_mk_right a u₀)
          · rw [hbv]; exact Or.inr (Sym2.mem_mk_right a v₀)
        · simp only [Hierarchy.root, mem_sdiff, mem_univ, true_and, mem_insert, mem_singleton,
            not_or, not_and_or, not_not] at ha
          rcases ha with hau | hav
          · rw [hau]; exact Or.inl (Sym2.mem_mk_left u₀ b)
          · rw [hav]; exact Or.inr (Sym2.mem_mk_left v₀ b)
    have hI0 : ∀ T, increaseBot H μ β setup H.root T = 0 := by
      intro T
      have hA : reductionSum H μ β setup T (H.polyA H.root) = 0 :=
        sum_eq_zero fun e he => hred0 e (H.polyA_subset_cut hS he) T
      have hB : reductionSum H μ β setup T (H.polyB H.root) = 0 :=
        sum_eq_zero fun e he => hred0 e (H.polyB_subset_cut hS he) T
      have hC : reductionSum H μ β setup T (H.polyC H.root) = 0 :=
        sum_eq_zero fun e he => hred0 e (H.polyC_subset_cut H.root he) T
      simp [increaseBot, hA, hB, hC]
    simp only [expect, hI0, mul_zero, sum_const_zero]
    exact mul_nonneg (mul_nonneg (by norm_num) hβ) pConst_pos.le
  -- Non-root: split `E[I_S] ≤ E[I_S↑] + E[I_S→]`.
  have hsplit : expect μ (increaseBot H μ β setup S) ≤
      expect μ (increaseBotUp H μ β setup S) + expect μ (increaseBotAcross H μ β setup S) := by
    have h := sum_le_sum fun T (_ : T ∈ univ) =>
      mul_le_mul_of_nonneg_left (increaseBot_le_up_add_across H μ β setup hx₀ hS T) (hmax.1.1.1 T)
    simpa only [expect, mul_add, sum_add_distrib] using h
  have hUp := expect_increaseBotUp_le H hx₀ hmax hε hβ hS
  have hPC : H.parent S ∈ H.cuts := H.parent_mem hScuts hroot
  by_cases hPpoly : H.parent S ∈ H.polygonCuts
  · by_cases hlr : S = H.polyFirst (H.parent S) ∨ S = H.polyLast (H.parent S)
    · -- **Case 2:** `p(S)` is a polygon cut and `S` is its leftmost or rightmost child.
      have hAc := lemma_7_9 H hx₀ hmax hεM hβ hS hroot hPpoly hlr
      have hcutUp_le : ∑ e ∈ H.cutUp S, x₀ e ≤ 1 + ε_η :=
        cut_inter_cut_weight_le H hx₀ hScuts hPC (H.ssubset_parent hScuts hroot)
      have hcoeff_nn : 0 ≤ (1 + ε_η) * tau β * pConst :=
        mul_nonneg (mul_nonneg (by linarith only [hε_nn]) (tau_nonneg hβ)) pConst_pos.le
      have hUp2 : expect μ (increaseBotUp H μ β setup S) ≤
          (1 + ε_η) * tau β * pConst * (1 + ε_η) + 2 * ε_η * pConst * β := by
        have hm := mul_le_mul_of_nonneg_left hcutUp_le hcoeff_nn
        linarith only [hUp, hm]
      have hnum : (1 + ε_η) * tauRatio * (1 + ε_η) + 2 * ε_η + 31 / 100 ≤ 99994 / 100000 := by
        unfold tauRatio; nlinarith only [hε_num, hε_nn]
      have hcomb : (1 + ε_η) * tau β * pConst * (1 + ε_η) + 2 * ε_η * pConst * β +
          (31 / 100 : ℝ) * β * pConst ≤ (99994 / 100000 : ℝ) * β * pConst := by
        have hmul := mul_le_mul_of_nonneg_right hnum hβp_nn
        have hlhs : ((1 + ε_η) * tauRatio * (1 + ε_η) + 2 * ε_η + 31 / 100) * (β * pConst) =
            (1 + ε_η) * tau β * pConst * (1 + ε_η) + 2 * ε_η * pConst * β +
              (31 / 100 : ℝ) * β * pConst := by unfold tau; ring
        linarith only [hmul, hlhs]
      linarith only [hsplit, hUp2, hAc, hcomb]
    · -- **Case 3:** `p(S)` is a polygon cut and `S` is a middle child.
      push Not at hlr
      have hAc := lemma_7_11 H hx₀ hmax hεM hβ hS hroot hPpoly hlr.1 hlr.2
      have hcutUp_le : ∑ e ∈ H.cutUp S, x₀ e ≤ ε_η :=
        (sum_le_sum_of_subset_of_nonneg
          (cutUp_subset_polyC_of_middle H hScuts hroot hPpoly hlr.1 hlr.2)
          fun e _ _ => hx₀.2.2.1 e).trans (H.polyC_weight_le hPpoly)
      have hcoeff_nn : 0 ≤ (1 + ε_η) * tau β * pConst :=
        mul_nonneg (mul_nonneg (by linarith only [hε_nn]) (tau_nonneg hβ)) pConst_pos.le
      have hUp2 : expect μ (increaseBotUp H μ β setup S) ≤
          (1 + ε_η) * tau β * pConst * ε_η + 2 * ε_η * pConst * β := by
        have hm := mul_le_mul_of_nonneg_left hcutUp_le hcoeff_nn
        linarith only [hUp, hm]
      have hnum : (1 + ε_η) * tauRatio * ε_η + 2 * ε_η + 85 / 100 ≤ 99994 / 100000 := by
        unfold tauRatio; nlinarith only [hε_num, hε_nn]
      have hcomb : (1 + ε_η) * tau β * pConst * ε_η + 2 * ε_η * pConst * β +
          (85 / 100 : ℝ) * β * pConst ≤ (99994 / 100000 : ℝ) * β * pConst := by
        have hmul := mul_le_mul_of_nonneg_right hnum hβp_nn
        have hlhs : ((1 + ε_η) * tauRatio * ε_η + 2 * ε_η + 85 / 100) * (β * pConst) =
            (1 + ε_η) * tau β * pConst * ε_η + 2 * ε_η * pConst * β +
              (85 / 100 : ℝ) * β * pConst := by unfold tau; ring
        linarith only [hmul, hlhs]
      linarith only [hsplit, hUp2, hAc, hcomb]
  · -- **Case 1:** `p(S)` is a degree cut.
    have hPdeg : H.IsDegreeCut (H.parent S) := ⟨hPC, hPpoly⟩
    have hAc := lemma_7_8 H hx₀ hmax hε hβ hS hroot hPdeg (h528 hroot hPdeg)
    have hcut_sum : (∑ e ∈ H.cutUp S, x₀ e) + ∑ e ∈ H.cutAcross S, x₀ e = ∑ e ∈ cut H.E S, x₀ e := by
      rw [← sum_union (H.disjoint_cutUp_cutAcross S), ← H.cut_eq_cutUp_union_cutAcross S]
    have hcut_le : ∑ e ∈ cut H.E S, x₀ e ≤ 2 + ε_η := H.nearMinCut S hScuts
    have hcoeff_nn : 0 ≤ (1 + ε_η) * tau β * pConst :=
      mul_nonneg (mul_nonneg (by linarith only [hε_nn]) (tau_nonneg hβ)) pConst_pos.le
    have hsum_le :
        (1 + ε_η) * tau β * pConst * (∑ e ∈ H.cutUp S, x₀ e) +
        (1 + ε_η) * pConst * tau β * ((∑ e ∈ H.cutAcross S, x₀ e) - (1 / 4 - 6 * epsHalf)) ≤
        (1 + ε_η) * tau β * pConst * (7 / 4 + 6 * epsHalf + ε_η) := by
      have hlhs :
          (1 + ε_η) * tau β * pConst * (∑ e ∈ H.cutUp S, x₀ e) +
          (1 + ε_η) * pConst * tau β * ((∑ e ∈ H.cutAcross S, x₀ e) - (1 / 4 - 6 * epsHalf)) =
          ((1 + ε_η) * tau β * pConst) *
            ((∑ e ∈ H.cutUp S, x₀ e) + (∑ e ∈ H.cutAcross S, x₀ e) - (1 / 4 - 6 * epsHalf)) := by
        ring
      rw [hlhs, hcut_sum]
      exact mul_le_mul_of_nonneg_left (by linarith only [hcut_le]) hcoeff_nn
    have hnum : (1 + ε_η) * tauRatio * (7 / 4 + 6 * epsHalf + ε_η) + 2 * ε_η ≤
        99994 / 100000 := by
      have h1 := epsHalf_eq
      unfold tauRatio; rw [h1]; nlinarith only [hε_num, hε_nn]
    have hcomb : (1 + ε_η) * tau β * pConst * (7 / 4 + 6 * epsHalf + ε_η) + 2 * ε_η * pConst * β ≤
        (99994 / 100000 : ℝ) * β * pConst := by
      have hmul := mul_le_mul_of_nonneg_right hnum hβp_nn
      have hlhs : ((1 + ε_η) * tauRatio * (7 / 4 + 6 * epsHalf + ε_η) + 2 * ε_η) * (β * pConst) =
          (1 + ε_η) * tau β * pConst * (7 / 4 + 6 * epsHalf + ε_η) + 2 * ε_η * pConst * β := by
        unfold tau; ring
      linarith only [hmul, hlhs]
    linarith only [hsplit, hUp, hAc, hsum_le, hcomb]

/-- Non-vacuity check for `lemma_7_7`: exhibits a concrete 4-vertex hierarchy `H`, max-entropy
distribution `μ`, and polygon cut `S ∈ H.polygonCuts` satisfying all hypotheses of `lemma_7_7`
simultaneously. -/
theorem exists_lemma_7_7_hypotheses_fin4 :
    ∃ (x₀ : Sym2 (Fin 4) → ℝ) (H : Hierarchy x₀ 0 3 0) (μ : Finset (Sym2 (Fin 4)) → ℝ)
      (S : Finset (Fin 4)),
      IsHeldKarpFeasible x₀ ∧
      IsMaxEntropyDist H.E x₀ μ ∧
      (0 : ℝ) ≤ 1 / 10 ^ 10 ∧
      (0 : ℝ) ≤ 1 ∧
      S ∈ H.polygonCuts ∧
      (S ≠ H.root → H.IsDegreeCut (H.parent S) →
        IsProbCase1 H μ S ∨ IsProbCase2 H μ S ∨ IsProbCase3 H μ S) := by
  obtain ⟨x₀, H, μ, hx₀, _, hmax, _, _⟩ := exists_paymentSetup_fin4
  have hroot_eq : H.root = ({1, 2} : Finset (Fin 4)) := by
    unfold Hierarchy.root; decide
  have hch_root : H.children H.root = {{1}, {2}} := by
    ext u
    simp only [Hierarchy.children, laminarChildren, mem_filter, mem_insert, mem_singleton]
    constructor
    · rintro ⟨hu_c, hu_ss, _⟩
      have hu_ne : u.Nonempty := H.nonempty u hu_c
      have hu_sub : u ⊆ ({1, 2} : Finset (Fin 4)) := hroot_eq ▸ hu_ss.subset
      have hu_lt : u.card < 2 := by
        have h := Finset.card_lt_card hu_ss; rw [hroot_eq] at h; exact h
      have hu_card1 : u.card = 1 := by have := Finset.card_pos.mpr hu_ne; omega
      obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hu_card1
      have ha : a ∈ ({1, 2} : Finset (Fin 4)) := hu_sub (mem_singleton_self a)
      simp only [mem_insert, mem_singleton] at ha
      rcases ha with rfl | rfl <;> simp
    · rintro (rfl | rfl)
      · refine ⟨H.singleton_mem 1 (by decide) (by decide), by rw [hroot_eq]; decide, ?_⟩
        intro T _ h1T hTR
        have h1 : 1 < T.card := Finset.card_lt_card h1T
        have h2 : T.card < 2 := by have := Finset.card_lt_card hTR; rw [hroot_eq] at this; exact this
        omega
      · refine ⟨H.singleton_mem 2 (by decide) (by decide), by rw [hroot_eq]; decide, ?_⟩
        intro T _ h2T hTR
        have h1 : 1 < T.card := Finset.card_lt_card h2T
        have h2 : T.card < 2 := by have := Finset.card_lt_card hTR; rw [hroot_eq] at this; exact this
        omega
  have hroot_poly : H.root ∈ H.polygonCuts :=
    H.two_children_isPolygon H.root H.root_mem (by change (H.children H.root).card = 2; rw [hch_root]; decide)
  exact ⟨x₀, H, μ, H.root, hx₀, hmax, by norm_num, zero_le_one, hroot_poly, fun h => absurd rfl h⟩

end Lemma77

end MetricTSP

end -- public section
