module

public import MetricTSP.Payment.TopEdge

import MetricTSP.Payment.Basic
import MetricTSP.Payment.TopCommon
import MetricTSP.Payment.Valid
import MetricTSP.GoodEdges.Lemma517
import MetricTSP.Matching.Lemma62
import MetricTSP.Matching.CutInequalities
import MetricTSP.MaxFlow.Corollaries510_511
import MetricTSP.Hierarchy.Basic
import MetricTSP.Cuts.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Lemma 7.6 (`lem:xdeltau<=epsF`, Section 7.1)

This file proves **Lemma 7.6** (`lem:xdeltau<=epsF`, `payment.tex:504–598`), together with the
linearity expansion (`eq:Dec-eu`, `payment.tex:219–222`) and endpoint bounds (`eq:Ieu3exp` and
`eq:Ievexp3`, `payment.tex:512–519`) shared by Lemma 7.6 and Lemma 7.2 (`cor:topIncrease`):

* `badEdgeProps_of_theorem_5_14`: discharges `BadEdgeProps H μ epsHalf S` from Theorem 5.14
  (`theorem_5_14`) under `ε_η ≤ epsHalf ^ 2`.
* `canonicalMatchAmt_eq_26_of_epsHalf_sq`, `canonicalMatchAmt_eq_27_of_epsHalf_sq`,
  `canonicalMatchAmt_nonneg_of_epsHalf_sq`, `matchDenom_paymentSetupOfTop_of_epsHalf_sq`:
  the Lemma 6.2 matching properties under `ε_η ≤ epsHalf ^ 2` (matching the bound in
  `corrections/paper.md`, "Lemmas 7.2 and 7.6, the bound on `ε_η`").
* `expect_increaseTopEnd_eq` (`eq:Dec-eu`), `expect_increaseTopEnd_le_of_lt_epsF` (`eq:Ieu3exp`),
  `expect_increaseTopEnd_le_of_ge_epsF` (`eq:Ievexp3`).
* `bundleWeight_topBundle_le`: disjoint-cut weight bound `x(E(u, w)) ≤ 1 + ε_η` (`payment.tex:540`).
* `lemma_7_6` (`lem:xdeltau<=epsF`): handles Case 1 (`|𝒜(S)| = 3`) and Case 2 (`|𝒜(S)| ≥ 4`).

Departure from the paper:
1. **Hypothesis `ε_η ≤ ε_{1/2}²` and `ε_{1/1} = ε_{1/2} / 12`:** the printed statement of
   Lemma 7.6 omits an upper bound on `ε_η` and writes `ε_{1/1} ≤ ε_{1/2} / 10`, while Lemma 7.2
   assumes `ε_η ≤ ε_{1/1} / 100 ≈ 1.67 · 10⁻⁷`, where `payment.tex:576` fails (`2 ε_η` exceeds
   `ε_{1/1} ((1 - 1.2 ε_F)(1 - 21 ε_{1/2}) / 5 - 1 / 6) ≈ 1.43 · 10⁻⁷`). We assume
   `ε_η ≤ epsHalf ^ 2` (`= 4 · 10⁻⁸`), matching `payment.tex:574` and Lemma 6.2/6.4, and well above
   the global constant `ε_η ≤ 10⁻¹⁰` of Theorem 4.33. See `corrections/paper.md`, "Lemmas 7.2 and
   7.6, the bound on `ε_η`".
2. **Direct bound for `m_{e,v} ≥ (1 - 1.2 ε_F) x_e` in Case 1:** `payment.tex:571` writes the
   false intermediate step `x_e - ε_F - 4 ε_B ≥ (1 - 1.2 ε_F) x_e` (which fails for `x_e < 73/75`,
   for example at `x_e = 0.9`). We derive `m_{e,v} ≥ (1 - 1.2 ε_F) x_e` directly from
   `payment.tex:569`. See `corrections/paper.md`, "Lemma 7.6, the bound in Case 1".
3. **Division by zero when `x(δ↑(u)) = 0`:** handled cleanly in `expect_increaseTopEnd_le_of_lt_epsF`.
   See `corrections/paper.md`, "Section 7, the definition of `I_{e,u}` when `x(δ↑(u)) = 0`".
-/

public section

namespace MetricTSP

open Finset

section MatchingAndLinearity

variable {V : Type} [Fintype V] [DecidableEq V]
variable {x₀ : Sym2 V → ℝ} {u₀ v₀ : V} {ε_η β : ℝ}

/-- Discharging `BadEdgeProps H μ epsHalf S` directly from Theorem 5.14 (`theorem_5_14`) under
`ε_η ≤ epsHalf ^ 2`. -/
theorem badEdgeProps_of_theorem_5_14 (H : Hierarchy x₀ u₀ v₀ ε_η) {μ : Finset (Sym2 V) → ℝ}
    (hx₀ : IsHeldKarpFeasible x₀) (hmax : IsMaxEntropyDist H.E x₀ μ)
    (hε : ε_η ≤ epsHalf ^ 2) {S : Finset V} (hS : H.IsDegreeCut S) :
    BadEdgeProps H μ epsHalf S := by
  have h12 : epsHalf ≤ 2 / 10000 := by rw [epsHalf_eq]; norm_num
  refine ⟨fun u hu v hv huv hbad => ?_, fun u hu v₁ hv₁ v₂ hv₂ huv₁ huv₂ hb₁ hb₂ => ?_⟩
  · exact (theorem_5_14 hx₀ hmax hS hu hv huv h12 hε hbad).2.1
  · by_contra hne
    have hgood := (theorem_5_14 hx₀ hmax hS hu hv₁ huv₁ h12 hε hb₁).2.2.2.1
      v₂ hv₂ huv₂.symm (Ne.symm hne) ((isBadTopBundle_iff H μ epsHalf u v₂).mp hb₂).1
    exact hb₂ hgood

/-- `PaymentMatchingSpec` for `canonicalMatchingFor` under `ε_η ≤ epsHalf ^ 2` (discharging
`BadEdgeProps` via Theorem 5.14). -/
theorem canonicalMatchingFor_spec_of_epsHalf_sq (H : Hierarchy x₀ u₀ v₀ ε_η)
    {μ : Finset (Sym2 V) → ℝ} (hx₀ : IsHeldKarpFeasible x₀) (hmax : IsMaxEntropyDist H.E x₀ μ)
    (hε : ε_η ≤ epsHalf ^ 2) {S : Finset V} (hS : H.IsDegreeCut S) :
    PaymentMatchingSpec H μ S (canonicalMatchingFor H μ S) := by
  classical
  have hbad := badEdgeProps_of_theorem_5_14 H hx₀ hmax hε hS
  have hex : ∃ m, PaymentMatchingSpec H μ S m :=
    lemma_6_2 H hx₀ hS epsHalf_pos.le (by rw [epsHalf_eq]) hε
      (by rw [epsF_eq]) (le_refl _) (le_refl _) hbad
  unfold canonicalMatchingFor
  simp only [hex, ↓reduceDIte]
  exact Classical.choose_spec hex

theorem canonicalMatchAmt_nonneg_of_epsHalf_sq (H : Hierarchy x₀ u₀ v₀ ε_η)
    {μ : Finset (Sym2 V) → ℝ} (hx₀ : IsHeldKarpFeasible x₀) (hmax : IsMaxEntropyDist H.E x₀ μ)
    (hε : ε_η ≤ epsHalf ^ 2) {S u v : Finset V} (hS : H.IsDegreeCut S)
    (hu : u ∈ H.children S) : 0 ≤ canonicalMatchAmt H μ u v := by
  have ⟨_, _, hpar⟩ := (H.mem_children_iff hS.1).mp hu
  unfold canonicalMatchAmt
  rw [hpar]
  exact (canonicalMatchingFor_spec_of_epsHalf_sq H hx₀ hmax hε hS).1 s(u, v) u

theorem canonicalMatchAmt_eq_26_of_epsHalf_sq (H : Hierarchy x₀ u₀ v₀ ε_η)
    {μ : Finset (Sym2 V) → ℝ} (hx₀ : IsHeldKarpFeasible x₀) (hmax : IsMaxEntropyDist H.E x₀ μ)
    (hε : ε_η ≤ epsHalf ^ 2) {S u v : Finset V} (hS : H.IsDegreeCut S)
    (hu : u ∈ H.children S) (hv : v ∈ H.children S) (huv : u ≠ v) :
    canonicalMatchAmt H μ u v * matchingF H epsF epsB u +
      canonicalMatchAmt H μ v u * matchingF H epsF epsB v ≤
        H.bundleWeight (H.topBundle u v) * (1 + alphaMatch ε_η) := by
  have ⟨_, _, hparu⟩ := (H.mem_children_iff hS.1).mp hu
  have ⟨_, _, hparv⟩ := (H.mem_children_iff hS.1).mp hv
  unfold canonicalMatchAmt
  rw [hparu, hparv, Sym2.eq_swap (a := v) (b := u)]
  exact (canonicalMatchingFor_spec_of_epsHalf_sq H hx₀ hmax hε hS).2.2.1 u hu v hv huv

theorem canonicalMatchAmt_eq_27_of_epsHalf_sq (H : Hierarchy x₀ u₀ v₀ ε_η)
    {μ : Finset (Sym2 V) → ℝ} (hx₀ : IsHeldKarpFeasible x₀) (hmax : IsMaxEntropyDist H.E x₀ μ)
    (hε : ε_η ≤ epsHalf ^ 2) {S u : Finset V} (hS : H.IsDegreeCut S)
    (hu : u ∈ H.children S) :
    ∑ v ∈ H.children S \ {u}, canonicalMatchAmt H μ u v =
      H.bundleWeight (H.cutUp u) * matchingZ H S epsF u := by
  have ⟨_, _, hpar⟩ := (H.mem_children_iff hS.1).mp hu
  have hrew : ∑ v ∈ H.children S \ {u}, canonicalMatchAmt H μ u v =
      ∑ v ∈ H.children S \ {u}, canonicalMatchingFor H μ S s(u, v) u :=
    sum_congr rfl fun v _ => by unfold canonicalMatchAmt; rw [hpar]
  rw [hrew, sum_children_sdiff_eq_sum_incidentBundlePairs H hu (fun p => canonicalMatchingFor H μ S p u)]
  exact (canonicalMatchingFor_spec_of_epsHalf_sq H hx₀ hmax hε hS).2.2.2 u hu

theorem matchDenom_paymentSetupOfTop_of_epsHalf_sq (H : Hierarchy x₀ u₀ v₀ ε_η)
    {μ : Finset (Sym2 V) → ℝ} (hx₀ : IsHeldKarpFeasible x₀) (hmax : IsMaxEntropyDist H.E x₀ μ)
    (hε : ε_η ≤ epsHalf ^ 2)
    (happyTop : Finset V → Finset V → Finset (Sym2 V) → Prop)
    (case3Pair : Finset V → Option (Finset V × Finset V))
    {S u : Finset V} (hS : H.IsDegreeCut S) (hu : u ∈ H.children S) :
    matchDenom H (paymentSetupOfTop H μ happyTop case3Pair) u =
      H.bundleWeight (H.cutUp u) * matchingZ H S epsF u := by
  have ⟨_, _, hpar⟩ := (H.mem_children_iff hS.1).mp hu
  unfold matchDenom paymentSetupOfTop paymentSetupOfComponents
  dsimp only
  rw [hpar]
  exact canonicalMatchAmt_eq_27_of_epsHalf_sq H hx₀ hmax hε hS hu

/-- Helper: `expect μ (fun T => if P T then a T else 0) = randProb μ a * prob (condRand μ a) P`
when `randProb μ a ≠ 0`. -/
private theorem expect_ite_mul_eq_randProb_mul_prob {ι : Type*} [Fintype ι]
    {μ a : Finset ι → ℝ} (hpos : randProb μ a ≠ 0) (P : Finset ι → Prop) [DecidablePred P] :
    expect μ (fun T => if P T then a T else 0) =
      randProb μ a * prob (condRand μ a) P := by
  rw [prob_condRand, mul_div_cancel₀ _ hpos]
  unfold expect
  refine sum_congr rfl fun T _ => ?_
  by_cases hP : P T <;> simp [hP]

/-- Linearity expansion (`eq:Dec-eu`, `payment.tex:219–222`) for `expect μ (increaseTopEnd ...)`
(holds unconditionally because division by zero yields `0` on both sides). -/
theorem expect_increaseTopEnd_eq (H : Hierarchy x₀ u₀ v₀ ε_η) {μ : Finset (Sym2 V) → ℝ}
    (hx₀ : IsHeldKarpFeasible x₀) (hmax : IsMaxEntropyDist H.E x₀ μ)
    (hε : ε_η ≤ epsOneOne / 100) (β : ℝ)
    (happyTop : Finset V → Finset V → Finset (Sym2 V) → Prop)
    (case3Pair : Finset V → Option (Finset V × Finset V))
    (htop_prob : ∀ S' ∈ H.cuts, H.IsDegreeCut S' →
      ∀ u' ∈ H.children S', ∀ v' ∈ H.children S', u' ≠ v' →
        IsGoodTopBundle H μ epsHalf u' v' →
        pConst ≤ prob μ (topRedEvent happyTop case3Pair u' v'))
    {u v : Finset V} :
    expect μ (increaseTopEnd H μ β (paymentSetupOfTop H μ happyTop case3Pair) u v) =
      (canonicalMatchAmt H μ u v /
        matchDenom H (paymentSetupOfTop H μ happyTop case3Pair) u) * pConst *
        ∑ g ∈ H.cutUp u,
          topEdgeCondTerm H μ β (paymentSetupOfTop H μ happyTop case3Pair) u g := by
  classical
  set setup := paymentSetupOfTop H μ happyTop case3Pair
  have hεM : 660 * ε_η < epsM := by
    have h1 : ε_η ≤ 1 / 6000000 := by rw [epsOneOne_eq] at hε; linarith
    rw [epsM_eq]; linarith
  -- Expand `increaseTopEnd` and pull out the constant ratio `m_{u,v} / matchDenom`.
  have hstep1 : expect μ (increaseTopEnd H μ β setup u v) =
      (setup.matchAmt u v / matchDenom H setup u) *
        ∑ g ∈ H.cutUp u,
          expect μ (fun T => if Odd (cut H.E u ∩ T).card then reduction H μ β setup T g else 0) := by
    unfold expect
    rw [mul_sum]
    have hswap : ∑ g ∈ H.cutUp u,
        ∑ T, μ T * (if Odd (cut H.E u ∩ T).card then reduction H μ β setup T g else 0) =
        ∑ T, μ T * (if Odd (cut H.E u ∩ T).card then reductionSum H μ β setup T (H.cutUp u) else 0) := by
      rw [sum_comm]
      refine sum_congr rfl fun T _ => ?_
      rw [← mul_sum]
      congr 1
      by_cases hodd : Odd (cut H.E u ∩ T).card
      · simp [hodd, reductionSum]
      · simp [hodd]
    rw [← mul_sum, hswap, mul_sum]
    refine sum_congr rfl fun T _ => ?_
    rw [increaseTopEnd_eq]
    by_cases hodd : Odd (cut H.E u ∩ T).card
    · simp only [hodd, ↓reduceIte]; ring
    · simp [hodd]
  rw [hstep1]
  have hterm : ∀ g ∈ H.cutUp u,
      expect μ (fun T => if Odd (cut H.E u ∩ T).card then reduction H μ β setup T g else 0) =
        pConst * topEdgeCondTerm H μ β setup u g := by
    intro g _
    by_cases hbot : H.IsBottomEdge g
    · have hS' : H.edgeParent g ∈ H.polygonCuts := hbot.2
      have hpos_mf : 0 < randProb μ (maxFlowEvent H μ (H.edgeParent g)) :=
        randProb_maxFlowEvent_pos hx₀ hmax hS' hεM
      have hprob_bot : randProb μ (setup.redBot (H.edgeParent g)) = pConst :=
        randProb_subsampleEvent hpos_mf.ne'
      have hrew : expect μ (fun T => if Odd (cut H.E u ∩ T).card then
          reduction H μ β setup T g else 0) =
          (β * x₀ g) * expect μ (fun T => if Odd (cut H.E u ∩ T).card then
            setup.redBot (H.edgeParent g) T else 0) := by
        unfold expect
        rw [mul_sum]
        refine sum_congr rfl fun T _ => ?_
        dsimp only
        rw [reduction_of_isBottomEdge H μ β setup T hbot]
        by_cases hodd : Odd (cut H.E u ∩ T).card
        · simp only [hodd, ↓reduceIte]; ring
        · simp [hodd]
      rw [hrew, expect_ite_mul_eq_randProb_mul_prob (hprob_bot ▸ pConst_pos.ne'), hprob_bot]
      unfold topEdgeCondTerm
      simp only [hbot, ↓reduceIte]
      ring
    · by_cases htg : H.IsTopEdge g ∧ IsGoodEdge H μ epsHalf g
      · rcases htg.2 with hb' | ⟨_, u', hu', v', hv', huv', hg', hgoodB⟩
        · exact absurd hb' hbot
        · set S' := H.edgeParent g
          have hS'_deg : H.IsDegreeCut S' := htg.1.2
          have hpos1 : 0 < prob μ (topRedEvent happyTop case3Pair u' v') :=
            lt_of_lt_of_le pConst_pos
              (htop_prob S' hS'_deg.1 hS'_deg u' hu' v' hv' huv' hgoodB)
          have hpos2 : 0 < prob μ (topRedEvent happyTop case3Pair v' u') :=
            lt_of_lt_of_le pConst_pos
              (htop_prob S' hS'_deg.1 hS'_deg v' hv' u' hu' huv'.symm
                ((isGoodTopBundle_comm H μ epsHalf u' v').mp hgoodB))
          have hrp1 : randProb μ (setup.redTop u' v') = pConst := by
            dsimp only [setup, paymentSetupOfTop, paymentSetupOfComponents]
            refine randProb_subsampleEvent ?_
            rw [randProb_ofPred]; exact hpos1.ne'
          have hrp2 : randProb μ (setup.redTop v' u') = pConst := by
            dsimp only [setup, paymentSetupOfTop, paymentSetupOfComponents]
            refine randProb_subsampleEvent ?_
            rw [randProb_ofPred]; exact hpos2.ne'
          have hrew : expect μ (fun T => if Odd (cut H.E u ∩ T).card then
              reduction H μ β setup T g else 0) =
              ((1 / 2 : ℝ) * tau β * x₀ g) *
                (expect μ (fun T => if Odd (cut H.E u ∩ T).card then setup.redTop u' v' T else 0) +
                 expect μ (fun T => if Odd (cut H.E u ∩ T).card then setup.redTop v' u' T else 0)) := by
            unfold expect
            rw [← sum_add_distrib, mul_sum]
            refine sum_congr rfl fun T _ => ?_
            dsimp only
            rw [reduction_of_mem_topBundle_good H μ β setup T hS'_deg hu' hv' huv' hgoodB hg']
            by_cases hodd : Odd (cut H.E u ∩ T).card
            · simp only [hodd, ↓reduceIte]; ring
            · simp [hodd]
          rw [hrew,
            expect_ite_mul_eq_randProb_mul_prob (hrp1 ▸ pConst_pos.ne'),
            expect_ite_mul_eq_randProb_mul_prob (hrp2 ▸ pConst_pos.ne'),
            hrp1, hrp2]
          have htc : H.topCuts g = s(u', v') :=
            hierarchy_topCuts_eq_of_mem_topBundle H hS'_deg.1 hu' hv' huv' hg'
          unfold topEdgeCondTerm
          simp only [hbot, ↓reduceIte, htg.1, htg.2, and_self, htc, Sym2.lift_mk]
          ring
      · have hng : ¬ IsGoodEdge H μ epsHalf g := by
          intro hg
          rcases hg with hb' | ⟨ht, rest⟩
          · exact hbot hb'
          · exact htg ⟨ht, Or.inr ⟨ht, rest⟩⟩
        have hL0 : expect μ (fun T => if Odd (cut H.E u ∩ T).card then
            reduction H μ β setup T g else 0) = 0 := by
          unfold expect
          refine sum_eq_zero fun T _ => ?_
          dsimp only
          rw [reduction_of_not_isGoodEdge H μ β setup T hng]
          simp
        have hR0 : topEdgeCondTerm H μ β setup u g = 0 := by
          unfold topEdgeCondTerm; simp [hbot, htg]
        rw [hL0, hR0, mul_zero]
  rw [sum_congr rfl hterm, ← mul_sum]
  change (canonicalMatchAmt H μ u v / matchDenom H setup u) * (pConst * _) = _
  ring

/-- Trivial endpoint bound (`eq:Ieu3exp`, `payment.tex:512–514`, including `x(δ↑(u)) = 0`; see
`corrections/paper.md`, "Section 7, the definition of `I_{e,u}` when `x(δ↑(u)) = 0`"):
when `x(δ↑(u)) < ε_F`, `E[I_{(u,v), u}] ≤ p * τ * F_u * m_{u,v} / Z_u`. -/
theorem expect_increaseTopEnd_le_of_lt_epsF (H : Hierarchy x₀ u₀ v₀ ε_η) {μ : Finset (Sym2 V) → ℝ}
    (hx₀ : IsHeldKarpFeasible x₀) (hmax : IsMaxEntropyDist H.E x₀ μ)
    (hε : ε_η ≤ epsHalf ^ 2) (hβ : 0 < β)
    (happyTop : Finset V → Finset V → Finset (Sym2 V) → Prop)
    (case3Pair : Finset V → Option (Finset V × Finset V))
    (htop_prob : ∀ S' ∈ H.cuts, H.IsDegreeCut S' →
      ∀ u' ∈ H.children S', ∀ v' ∈ H.children S', u' ≠ v' →
        IsGoodTopBundle H μ epsHalf u' v' →
        pConst ≤ prob μ (topRedEvent happyTop case3Pair u' v'))
    {S u v : Finset V} (hS : H.IsDegreeCut S) (hu : u ∈ H.children S)
    (hlt : H.bundleWeight (H.cutUp u) < epsF) :
    expect μ (increaseTopEnd H μ β (paymentSetupOfTop H μ happyTop case3Pair) u v) ≤
      pConst * tau β * matchingF H epsF epsB u * canonicalMatchAmt H μ u v /
        matchingZ H S epsF u := by
  classical
  set setup := paymentSetupOfTop H μ happyTop case3Pair
  have hε100 : ε_η ≤ epsOneOne / 100 := by
    have : epsHalf ^ 2 ≤ epsOneOne / 100 := by rw [epsHalf_eq, epsOneOne_eq]; norm_num
    linarith
  have hεM : 660 * ε_η < epsM := by
    have : epsHalf ^ 2 < epsM / 660 := by rw [epsHalf_eq, epsM_eq]; norm_num
    linarith
  have hFu1 : matchingF H epsF epsB u = 1 :=
    matchingF_of_not_isFractional H fun hf => by linarith [hf.1]
  have hZu_pos : 0 < matchingZ H S epsF u :=
    lt_of_lt_of_le zero_lt_one (one_le_matchingZ H S epsF u)
  have hm_nn : 0 ≤ canonicalMatchAmt H μ u v :=
    canonicalMatchAmt_nonneg_of_epsHalf_sq H hx₀ hmax hε hS hu
  have hden_eq : matchDenom H setup u = H.bundleWeight (H.cutUp u) * matchingZ H S epsF u :=
    matchDenom_paymentSetupOfTop_of_epsHalf_sq H hx₀ hmax hε happyTop case3Pair hS hu
  -- Case 0: `x(δ↑(u)) = 0` gives `matchDenom = 0` and LHS = 0.
  by_cases hup0 : H.bundleWeight (H.cutUp u) = 0
  · have hden0 : matchDenom H setup u = 0 := by rw [hden_eq, hup0, zero_mul]
    have hL0 : expect μ (increaseTopEnd H μ β setup u v) = 0 := by
      unfold expect
      refine sum_eq_zero fun T _ => by simp [increaseTopEnd, hden0]
    rw [hL0]
    exact div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg pConst_pos.le (tau_pos hβ).le)
      (matchingF_pos H epsB_lt_one u).le) hm_nn) hZu_pos.le
  -- Positive case: `x(δ↑(u)) > 0`.
  have hup_pos : 0 < H.bundleWeight (H.cutUp u) :=
    lt_of_le_of_ne (bundleWeight_nonneg H hx₀ _) (Ne.symm hup0)
  have hden_pos : 0 < matchDenom H setup u := by
    rw [hden_eq]; exact mul_pos hup_pos hZu_pos
  rw [expect_increaseTopEnd_eq H hx₀ hmax hε100 β happyTop case3Pair htop_prob]
  -- Bound each summand `topEdgeCondTerm H μ β setup u g ≤ tau β * x₀ g`.
  have hsum_le : ∑ g ∈ H.cutUp u, topEdgeCondTerm H μ β setup u g ≤
      tau β * H.bundleWeight (H.cutUp u) := by
    unfold Hierarchy.bundleWeight
    rw [mul_sum]
    refine sum_le_sum fun g hg => ?_
    by_cases hbot : H.IsBottomEdge g
    · unfold topEdgeCondTerm
      simp only [hbot, ↓reduceIte]
      have hP_poly : H.edgeParent g ∈ H.polygonCuts := hbot.2
      have hdesc : H.IsDescendant u (H.edgeParent g) :=
        isDescendant_edgeParent_of_mem_cutUp_isBottomEdge H hS.1 hu hg hbot
      have hpos_mf : 0 < randProb μ (maxFlowEvent H μ (H.edgeParent g)) :=
        randProb_maxFlowEvent_pos hx₀ hmax hP_poly hεM
      have hcond_eq : condRand μ (setup.redBot (H.edgeParent g)) =
          condRand μ (maxFlowEvent H μ (H.edgeParent g)) :=
        condRand_subsampleEvent pConst_pos hpos_mf.ne'
      rw [hcond_eq]
      have h510 := corollary_5_10 hx₀ hmax hP_poly hdesc hεM
      have htau_ge : (5678 / 10000 : ℝ) * β ≤ tau β := by
        unfold tau tauRatio; linarith
      have h1 : β * x₀ g * prob (condRand μ (maxFlowEvent H μ (H.edgeParent g)))
          (fun T => Odd (cut H.E u ∩ T).card) ≤ β * x₀ g * (5678 / 10000 : ℝ) :=
        mul_le_mul_of_nonneg_left h510 (mul_nonneg hβ.le (hx₀.2.2.1 g))
      have h2 : β * x₀ g * (5678 / 10000 : ℝ) ≤ tau β * x₀ g := by
        have hxg := hx₀.2.2.1 g
        nlinarith
      linarith
    · by_cases htg : H.IsTopEdge g ∧ IsGoodEdge H μ epsHalf g
      · unfold topEdgeCondTerm
        simp only [hbot, ↓reduceIte, htg.1, htg.2, and_self]
        have havg := topEdgeOddAvg_le_one H hmax happyTop case3Pair u g
        unfold topEdgeOddAvg at havg
        have hcoeff : 0 ≤ tau β * x₀ g := mul_nonneg (tau_pos hβ).le (hx₀.2.2.1 g)
        have hrew : (1 / 2 : ℝ) * tau β * x₀ g *
            Sym2.lift ⟨fun u' v' =>
              prob (condRand μ (setup.redTop u' v')) (fun T => Odd (cut H.E u ∩ T).card) +
              prob (condRand μ (setup.redTop v' u')) (fun T => Odd (cut H.E u ∩ T).card),
              fun _ _ => add_comm _ _⟩ (H.topCuts g) =
            (tau β * x₀ g) * ((1 / 2 : ℝ) *
              Sym2.lift ⟨fun u' v' =>
                prob (condRand μ (setup.redTop u' v')) (fun T => Odd (cut H.E u ∩ T).card) +
                prob (condRand μ (setup.redTop v' u')) (fun T => Odd (cut H.E u ∩ T).card),
                fun _ _ => add_comm _ _⟩ (H.topCuts g)) := by ring
        rw [hrew]
        calc (tau β * x₀ g) * _ ≤ (tau β * x₀ g) * 1 := mul_le_mul_of_nonneg_left havg hcoeff
          _ = tau β * x₀ g := mul_one _
      · unfold topEdgeCondTerm
        simp only [hbot, ↓reduceIte, htg]
        exact mul_nonneg (tau_pos hβ).le (hx₀.2.2.1 g)
  have hpref_nn : 0 ≤ (canonicalMatchAmt H μ u v / matchDenom H setup u) * pConst :=
    mul_nonneg (div_nonneg hm_nn hden_pos.le) pConst_pos.le
  calc (canonicalMatchAmt H μ u v / matchDenom H setup u) * pConst *
        ∑ g ∈ H.cutUp u, topEdgeCondTerm H μ β setup u g
      ≤ (canonicalMatchAmt H μ u v / matchDenom H setup u) * pConst *
          (tau β * H.bundleWeight (H.cutUp u)) :=
        mul_le_mul_of_nonneg_left hsum_le hpref_nn
    _ = pConst * tau β * matchingF H epsF epsB u * canonicalMatchAmt H μ u v /
          matchingZ H S epsF u := by
        rw [hden_eq, hFu1]
        field_simp [hup_pos.ne', hZu_pos.ne']

open Classical in
/-- Main endpoint bound (`eq:Ievexp3`, `payment.tex:515–519`) from Lemma 7.3:
when `ε_F ≤ x(δ↑(v))`, `E[I_{(u,v), v}] ≤ p * τ * (1 - ε_{1/1} / 5) * F_v * m_{v,u}`. -/
theorem expect_increaseTopEnd_le_of_ge_epsF (H : Hierarchy x₀ u₀ v₀ ε_η) {μ : Finset (Sym2 V) → ℝ}
    (hx₀ : IsHeldKarpFeasible x₀) (hmax : IsMaxEntropyDist H.E x₀ μ)
    (hε : ε_η ≤ epsHalf ^ 2) (hβ : 0 < β)
    (happyTop : Finset V → Finset V → Finset (Sym2 V) → Prop)
    (case3Pair : Finset V → Option (Finset V × Finset V))
    (htop_prob : ∀ S' ∈ H.cuts, H.IsDegreeCut S' →
      ∀ u' ∈ H.children S', ∀ v' ∈ H.children S', u' ≠ v' →
        IsGoodTopBundle H μ epsHalf u' v' →
        pConst ≤ prob μ (topRedEvent happyTop case3Pair u' v'))
    (htop_tree : ∀ S' ∈ H.cuts, H.IsDegreeCut S' →
      ∀ u' ∈ H.children S', ∀ v' ∈ H.children S', u' ≠ v' →
        IsGoodTopBundle H μ epsHalf u' v' →
        ∃ Q, (∀ T, topRedEvent happyTop case3Pair u' v' T ↔
            IsTreeOn H.E u' T ∧ IsTreeOn H.E v' T ∧ Q T) ∧
          DependsOn (randEventOfPred Q) (H.E \ (edgesIn H.E u' ∪ edgesIn H.E v')))
    (htop_211 : ∀ S' ∈ H.cuts, H.IsDegreeCut S' →
      ∀ u' ∈ H.children S', ∀ v' ∈ H.children S', u' ≠ v' →
        IsGoodTopBundle H μ epsHalf u' v' →
        ∀ A B C, IsDegreePartition H epsOneOne u' A B C →
          (∃ w, IsHeavyDescendant H epsOneOne u' w) →
          Is211Good H μ pConst A B C u' v' →
          ∀ T, happyTop u' v' T → Is211Happy H A B C u' v' T)
    (hlem525 : ∀ S' ∈ H.cuts, H.IsDegreeCut S' →
      ∀ w ∈ H.children S', ∀ A B C, IsDegreePartition H epsOneOne w A B C →
        ∑ e ∈ (A ∩ H.cutAcross w).filter (fun e =>
            IsGoodEdge H μ epsHalf e ∧ ¬ Is211GoodEdge H μ pConst A B C w e), x₀ e ≤
          1 / 2 + 4 * epsHalf)
    {S u v : Finset V} (hS : H.IsDegreeCut S) (hv : v ∈ H.children S)
    (hge : epsF ≤ H.bundleWeight (H.cutUp v)) :
    expect μ (increaseTopEnd H μ β (paymentSetupOfTop H μ happyTop case3Pair) v u) ≤
      pConst * tau β * (1 - epsOneOne / 5) * matchingF H epsF epsB v *
        canonicalMatchAmt H μ v u := by
  set setup := paymentSetupOfTop H μ happyTop case3Pair
  have hε100 : ε_η ≤ epsOneOne / 100 := by
    have : epsHalf ^ 2 ≤ epsOneOne / 100 := by rw [epsHalf_eq, epsOneOne_eq]; norm_num
    linarith
  have hup_pos : 0 < H.bundleWeight (H.cutUp v) := lt_of_lt_of_le epsF_pos hge
  have hZv1 : matchingZ H S epsF v = 1 := matchingZ_of_le H hge
  have hden_eq : matchDenom H setup v = H.bundleWeight (H.cutUp v) := by
    rw [matchDenom_paymentSetupOfTop_of_epsHalf_sq H hx₀ hmax hε happyTop case3Pair hS hv,
      hZv1, mul_one]
  have hden_pos : 0 < matchDenom H setup v := by rwa [hden_eq]
  rw [expect_increaseTopEnd_eq H hx₀ hmax hε100 β happyTop case3Pair htop_prob]
  have h73 := lemma_7_3_ofTop H hx₀ hmax hε100 hβ happyTop case3Pair htop_prob htop_tree htop_211
    hlem525 hS hv hge
  have hm_nn : 0 ≤ canonicalMatchAmt H μ v u :=
    canonicalMatchAmt_nonneg_of_epsHalf_sq H hx₀ hmax hε hS hv
  have hpref_nn : 0 ≤ (canonicalMatchAmt H μ v u / matchDenom H setup v) * pConst :=
    mul_nonneg (div_nonneg hm_nn hden_pos.le) pConst_pos.le
  calc (canonicalMatchAmt H μ v u / matchDenom H setup v) * pConst *
        ∑ g ∈ H.cutUp v, topEdgeCondTerm H μ β setup v g
      ≤ (canonicalMatchAmt H μ v u / matchDenom H setup v) * pConst *
          (tau β * (1 - epsOneOne / 5) * H.bundleWeight (H.cutUp v) * matchingF H epsF epsB v) :=
        mul_le_mul_of_nonneg_left h73 hpref_nn
    _ = pConst * tau β * (1 - epsOneOne / 5) * matchingF H epsF epsB v *
          canonicalMatchAmt H μ v u := by
        rw [hden_eq]
        field_simp [hup_pos.ne']

/-- Disjoint-cut weight bound (`payment.tex:540`): for disjoint cuts `u, w ∈ H.cuts`,
`x(E(u, w)) ≤ 1 + ε_η`. -/
theorem bundleWeight_topBundle_le (H : Hierarchy x₀ u₀ v₀ ε_η) (hx₀ : IsHeldKarpFeasible x₀)
    {u w : Finset V} (hu : u ∈ H.cuts) (hw : w ∈ H.cuts) (hdisj : Disjoint u w) :
    H.bundleWeight (H.topBundle u w) ≤ 1 + ε_η := by
  have hadd := sum_cut_add_of_disjoint H.E x₀ hdisj
  have hne : (u ∪ w).Nonempty := (H.nonempty u hu).mono subset_union_left
  have hu0 : u₀ ∉ u ∪ w := by simp [H.u₀_not_mem u hu, H.u₀_not_mem w hw]
  have hv0 : v₀ ∉ u ∪ w := by simp [H.v₀_not_mem u hu, H.v₀_not_mem w hw]
  have h2 : (2 : ℝ) ≤ ∑ e ∈ cut H.E (u ∪ w), x₀ e :=
    (weightedGraphOfHeldKarp x₀ u₀ v₀ hx₀).two_le_cut' hne hu0 hv0
  have hu_le : ∑ e ∈ cut H.E u, x₀ e ≤ 2 + ε_η := H.nearMinCut u hu
  have hw_le : ∑ e ∈ cut H.E w, x₀ e ≤ 2 + ε_η := H.nearMinCut w hw
  unfold Hierarchy.bundleWeight Hierarchy.topBundle
  linarith

end MatchingAndLinearity

/-! ### Lemma 7.6 (`lem:xdeltau<=epsF`, `payment.tex:504–598`) -/

section Lemma76

variable {V : Type} [Fintype V] [DecidableEq V]
variable {x₀ : Sym2 V → ℝ} {u₀ v₀ : V} {ε_η β : ℝ}

/-- Pure algebraic core of Lemma 7.6 Case 1 (`payment.tex:547–577`; see `corrections/paper.md`,
"Lemmas 7.2 and 7.6, the bound on `ε_η`" and "Lemma 7.6, the bound in Case 1"). -/
private theorem lemma_7_6_case1_algebra
    {ε_η pt xe Fu Fv mu mv Iu Iv : ℝ}
    (hε0 : 0 ≤ ε_η) (hε : ε_η ≤ 1 / 25000000) (hpt : 0 < pt)
    (hxe_ge : 1 - epsF - ε_η ≤ xe)
    (hFv_ge : 1 - epsB ≤ Fv) (hFv_pos : 0 < Fv)
    (h26 : mu * Fu + mv * Fv ≤ xe * (1 + 2 * ε_η))
    (hmv_mul : (1 - epsB) * (2 - epsF - mv) ≤ (1 + 2 * ε_η) * (2 + 3 * ε_η - xe))
    (hIu : Iu ≤ pt * Fu * mu)
    (hIv : Iv ≤ pt * (1 - epsOneOne / 5) * Fv * mv) :
    Iu + Iv ≤ (1 - epsOneOne / 6) * pt * xe := by
  have hxe_nn : 0 ≤ xe := by rw [epsF_eq] at hxe_ge; linarith
  have hmv_ge : (1 - (12 / 10 : ℝ) * epsF) * xe ≤ mv := by
    have h1mB : 0 < 1 - epsB := by rw [epsB_eq]; norm_num
    have hcoeff : 0 ≤ (1 + 2 * ε_η) - (1 - epsB) * (1 - (12 / 10 : ℝ) * epsF) := by
      rw [epsB_eq, epsF_eq]; linarith
    have hlin : ((1 + 2 * ε_η) - (1 - epsB) * (1 - (12 / 10 : ℝ) * epsF)) * (1 - epsF - ε_η) ≤
        ((1 + 2 * ε_η) - (1 - epsB) * (1 - (12 / 10 : ℝ) * epsF)) * xe :=
      mul_le_mul_of_nonneg_left hxe_ge hcoeff
    have hnum : (1 + 2 * ε_η) * (2 + 3 * ε_η) - (1 - epsB) * (2 - epsF) ≤
        ((1 + 2 * ε_η) - (1 - epsB) * (1 - (12 / 10 : ℝ) * epsF)) * (1 - epsF - ε_η) := by
      rw [epsB_eq, epsF_eq]; nlinarith
    have hstep : (1 + 2 * ε_η) * (2 + 3 * ε_η - xe) ≤
        (1 - epsB) * (2 - epsF - (1 - (12 / 10 : ℝ) * epsF) * xe) := by linarith
    nlinarith
  have hFv_mv : (1 - epsB) * ((1 - (12 / 10 : ℝ) * epsF) * xe) ≤ Fv * mv :=
    mul_le_mul hFv_ge hmv_ge (mul_nonneg (by rw [epsF_eq]; norm_num) hxe_nn) hFv_pos.le
  have hcoeff_fin : 1 + 2 * ε_η - (epsOneOne / 5) * (1 - (12 / 10 : ℝ) * epsF) * (1 - epsB) ≤
      1 - epsOneOne / 6 := by
    rw [epsOneOne_eq, epsF_eq, epsB_eq]; linarith
  have h1 : pt * (Fu * mu + Fv * mv) ≤ pt * (xe * (1 + 2 * ε_η)) :=
    mul_le_mul_of_nonneg_left (by linarith) hpt.le
  have h2 : (epsOneOne / 5) * ((1 - epsB) * ((1 - (12 / 10 : ℝ) * epsF) * xe)) ≤
      (epsOneOne / 5) * (Fv * mv) :=
    mul_le_mul_of_nonneg_left hFv_mv (by rw [epsOneOne_eq]; norm_num)
  have h3 : pt * ((1 + 2 * ε_η) * xe - (epsOneOne / 5) * (Fv * mv)) ≤
      pt * ((1 - epsOneOne / 6) * xe) := by
    refine mul_le_mul_of_nonneg_left ?_ hpt.le
    have h4 : (1 + 2 * ε_η - (epsOneOne / 5) * (1 - (12 / 10 : ℝ) * epsF) * (1 - epsB)) * xe ≤
        (1 - epsOneOne / 6) * xe := mul_le_mul_of_nonneg_right hcoeff_fin hxe_nn
    linarith
  have hcomb : Iu + Iv ≤ pt * (Fu * mu + Fv * mv) - pt * ((epsOneOne / 5) * (Fv * mv)) := by
    linarith
  linarith

open Classical in
/-- **Lemma 7.6** (`lem:xdeltau<=epsF`, Section 7.1, `payment.tex:504–598`):
Let `S ∈ ℋ` be a degree cut and `e = (u, v)` a good top edge bundle with `p(e) = S`.
If `x(δ↑(u)) < ε_F`, `ε_η ≤ ε_{1/2}²`, and `β > 0`, then
`E[I_{e, u}] + E[I_{e, v}] ≤ (1 - ε_{1/1} / 6) * p * τ * x_e`.

Departure from the paper:
1. We strengthen the omitted `ε_η` hypothesis to `ε_η ≤ epsHalf ^ 2` (and use
   `epsOneOne = epsHalf / 12`), since `payment.tex:576` fails at `ε_η = ε_{1/1} / 100`. See
   `corrections/paper.md`, "Lemmas 7.2 and 7.6, the bound on `ε_η`".
2. In Case 1 (`|𝒜(S)| = 3`), we prove `m_{e, v} ≥ (1 - 1.2 ε_F) x_e` directly from
   `payment.tex:569`, bypassing the false intermediate bound `x_e - ε_F - 4 ε_B ≥ (1 - 1.2 ε_F) x_e`
   at `payment.tex:571`. See `corrections/paper.md`, "Lemma 7.6, the bound in Case 1".
3. We align the proof's boundary to strict `x(δ↑(u)) < ε_F` matching Lemma 6.2 so that `F_u = 1`
   holds. See `corrections/paper.md`, "Lemmas 7.2, 7.3 and 7.6, the case `x(δ↑(u)) = ε_F`". -/
theorem lemma_7_6_ofTop (H : Hierarchy x₀ u₀ v₀ ε_η) {μ : Finset (Sym2 V) → ℝ}
    (hx₀ : IsHeldKarpFeasible x₀) (hmax : IsMaxEntropyDist H.E x₀ μ)
    (hε : ε_η ≤ epsHalf ^ 2) (hβ : 0 < β)
    (happyTop : Finset V → Finset V → Finset (Sym2 V) → Prop)
    (case3Pair : Finset V → Option (Finset V × Finset V))
    (htop_prob : ∀ S' ∈ H.cuts, H.IsDegreeCut S' →
      ∀ u' ∈ H.children S', ∀ v' ∈ H.children S', u' ≠ v' →
        IsGoodTopBundle H μ epsHalf u' v' →
        pConst ≤ prob μ (topRedEvent happyTop case3Pair u' v'))
    (htop_tree : ∀ S' ∈ H.cuts, H.IsDegreeCut S' →
      ∀ u' ∈ H.children S', ∀ v' ∈ H.children S', u' ≠ v' →
        IsGoodTopBundle H μ epsHalf u' v' →
        ∃ Q, (∀ T, topRedEvent happyTop case3Pair u' v' T ↔
            IsTreeOn H.E u' T ∧ IsTreeOn H.E v' T ∧ Q T) ∧
          DependsOn (randEventOfPred Q) (H.E \ (edgesIn H.E u' ∪ edgesIn H.E v')))
    (htop_211 : ∀ S' ∈ H.cuts, H.IsDegreeCut S' →
      ∀ u' ∈ H.children S', ∀ v' ∈ H.children S', u' ≠ v' →
        IsGoodTopBundle H μ epsHalf u' v' →
        ∀ A B C, IsDegreePartition H epsOneOne u' A B C →
          (∃ w, IsHeavyDescendant H epsOneOne u' w) →
          Is211Good H μ pConst A B C u' v' →
          ∀ T, happyTop u' v' T → Is211Happy H A B C u' v' T)
    (hlem525 : ∀ S' ∈ H.cuts, H.IsDegreeCut S' →
      ∀ w ∈ H.children S', ∀ A B C, IsDegreePartition H epsOneOne w A B C →
        ∑ e ∈ (A ∩ H.cutAcross w).filter (fun e =>
            IsGoodEdge H μ epsHalf e ∧ ¬ Is211GoodEdge H μ pConst A B C w e), x₀ e ≤
          1 / 2 + 4 * epsHalf)
    {S u v : Finset V} (hS : H.IsDegreeCut S)
    (hu : u ∈ H.children S) (hv : v ∈ H.children S) (huv : u ≠ v)
    (hlt : H.bundleWeight (H.cutUp u) < epsF) :
    expect μ (increaseTopBundle H μ β (paymentSetupOfTop H μ happyTop case3Pair) u v) ≤
      (1 - epsOneOne / 6) * pConst * tau β * H.bundleWeight (H.topBundle u v) := by
  set setup := paymentSetupOfTop H μ happyTop case3Pair
  have hεη_nn : 0 ≤ ε_η := hierarchy_epsEta_nonneg H hx₀
  have hε_num : ε_η ≤ 1 / 25000000 := by
    have : epsHalf ^ 2 = 1 / 25000000 := by rw [epsHalf_eq]; norm_num
    linarith
  have hpt_pos : 0 < pConst * tau β := mul_pos pConst_pos (tau_pos hβ)
  have hxe_nn : 0 ≤ H.bundleWeight (H.topBundle u v) := bundleWeight_nonneg H hx₀ _
  have hsplit : expect μ (increaseTopBundle H μ β setup u v) =
      expect μ (increaseTopEnd H μ β setup u v) + expect μ (increaseTopEnd H μ β setup v u) := by
    unfold expect increaseTopBundle
    rw [← sum_add_distrib]
    exact sum_congr rfl fun T _ => by ring
  rw [hsplit]
  have h26 := canonicalMatchAmt_eq_26_of_epsHalf_sq H hx₀ hmax hε hS hu hv huv
  unfold alphaMatch at h26
  have hcardS : 2 ≤ S.card := by
    have h1 : 1 ≤ u.card := card_pos.mpr (H.nonempty u (H.children_subset_cuts S hu))
    have hltS := card_lt_card (H.child_ssubset hu)
    omega
  have h3le : 3 ≤ (H.children S).card := H.three_le_card_children_of_isDegreeCut hS hcardS
  have hIu := expect_increaseTopEnd_le_of_lt_epsF H hx₀ hmax hε hβ happyTop case3Pair htop_prob
    (v := v) hS hu hlt
  -- Case split on `|𝒜(S)| = 3` vs `|𝒜(S)| ≥ 4`.
  by_cases hcard3 : (H.children S).card = 3
  · -- **Case 1: `|𝒜(S)| = 3`, with `𝒜(S) = {u, v, w}`.**
    have hrem_card : ((H.children S \ {u}) \ {v}).card = 1 := by
      have h1 : ({u, v} : Finset (Finset V)) ⊆ H.children S := by
        intro z hz; rcases mem_insert.mp hz with rfl | hz
        · exact hu
        · exact (mem_singleton.mp hz) ▸ hv
      have heq : (H.children S \ {u}) \ {v} = H.children S \ {u, v} := by
        ext z; simp only [mem_sdiff, mem_insert, mem_singleton]; tauto
      rw [heq, card_sdiff_of_subset h1, card_pair huv, hcard3]
    obtain ⟨w, hw_eq⟩ := card_eq_one.mp hrem_card
    have hw_mem : w ∈ (H.children S \ {u}) \ {v} := by rw [hw_eq]; exact mem_singleton_self w
    have hw : w ∈ H.children S := (mem_sdiff.mp (mem_sdiff.mp hw_mem).1).1
    have hwu : w ≠ u := fun h => (mem_sdiff.mp (mem_sdiff.mp hw_mem).1).2 (mem_singleton.mpr h)
    have hwv : w ≠ v := fun h => (mem_sdiff.mp hw_mem).2 (mem_singleton.mpr h)
    have hchildren_eq : H.children S = {u, v, w} := by
      ext z
      simp only [mem_insert, mem_singleton]
      constructor
      · intro hz
        by_cases hzu : z = u
        · exact Or.inl hzu
        · by_cases hzv : z = v
          · exact Or.inr (Or.inl hzv)
          · have hz_rem : z ∈ (H.children S \ {u}) \ {v} :=
              mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hz, fun h => hzu (mem_singleton.mp h)⟩,
                fun h => hzv (mem_singleton.mp h)⟩
            rw [hw_eq, mem_singleton] at hz_rem
            exact Or.inr (Or.inr hz_rem)
      · rintro (rfl | rfl | rfl) <;> assumption
    have hsdiff_u : H.children S \ {u} = {v, w} := by
      ext z; rw [mem_sdiff, mem_singleton, hchildren_eq]
      simp only [mem_insert, mem_singleton]
      constructor
      · rintro ⟨rfl | rfl | rfl, hzu⟩
        · exact absurd rfl hzu
        · exact Or.inl rfl
        · exact Or.inr rfl
      · rintro (rfl | rfl)
        · exact ⟨Or.inr (Or.inl rfl), huv.symm⟩
        · exact ⟨Or.inr (Or.inr rfl), hwu⟩
    have hsdiff_v : H.children S \ {v} = {u, w} := by
      ext z; rw [mem_sdiff, mem_singleton, hchildren_eq]
      simp only [mem_insert, mem_singleton]
      constructor
      · rintro ⟨rfl | rfl | rfl, hzv⟩
        · exact Or.inl rfl
        · exact absurd rfl hzv
        · exact Or.inr rfl
      · rintro (rfl | rfl)
        · exact ⟨Or.inl rfl, huv⟩
        · exact ⟨Or.inr (Or.inr rfl), hwv⟩
    have hsdiff_w : H.children S \ {w} = {u, v} := by
      ext z; rw [mem_sdiff, mem_singleton, hchildren_eq]
      simp only [mem_insert, mem_singleton]
      constructor
      · rintro ⟨rfl | rfl | rfl, hzw⟩
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact absurd rfl hzw
      · rintro (rfl | rfl)
        · exact ⟨Or.inl rfl, hwu.symm⟩
        · exact ⟨Or.inr (Or.inl rfl), hwv.symm⟩
    -- Cut weight identities for `u, v, w, S`.
    have herase_eq : ∀ a, (H.children S).erase a = H.children S \ {a} := fun a => by
      ext z; simp [mem_erase, mem_sdiff, and_comm]
    have hdu : H.bundleWeight (cut H.E u) =
        H.bundleWeight (H.cutUp u) + H.bundleWeight (H.topBundle u v) +
        H.bundleWeight (H.topBundle u w) := by
      rw [bundleWeight_cut_eq_up_add_across, bundleWeight_cutAcross_eq_sum_incident H hS.1 hu,
        sum_incidentBundlePairs_eq_sum_erase H hu, herase_eq, hsdiff_u, sum_pair hwv.symm]
      simp [Hierarchy.bundleOfPair, add_assoc]
    have hdv : H.bundleWeight (cut H.E v) =
        H.bundleWeight (H.cutUp v) + H.bundleWeight (H.topBundle u v) +
        H.bundleWeight (H.topBundle v w) := by
      rw [bundleWeight_cut_eq_up_add_across, bundleWeight_cutAcross_eq_sum_incident H hS.1 hv,
        sum_incidentBundlePairs_eq_sum_erase H hv, herase_eq, hsdiff_v, sum_pair hwu.symm]
      simp [Hierarchy.bundleOfPair, Hierarchy.topBundle, edgesBetween_comm, add_assoc]
    have hdw : H.bundleWeight (cut H.E w) =
        H.bundleWeight (H.cutUp w) + H.bundleWeight (H.topBundle u w) +
        H.bundleWeight (H.topBundle v w) := by
      rw [bundleWeight_cut_eq_up_add_across, bundleWeight_cutAcross_eq_sum_incident H hS.1 hw,
        sum_incidentBundlePairs_eq_sum_erase H hw, herase_eq, hsdiff_w, sum_pair huv]
      simp [Hierarchy.bundleOfPair, Hierarchy.topBundle, edgesBetween_comm, add_assoc]
    have hdS : H.bundleWeight (cut H.E S) =
        H.bundleWeight (H.cutUp u) + H.bundleWeight (H.cutUp v) + H.bundleWeight (H.cutUp w) := by
      rw [← sum_bundleWeight_cutUp_children H hS.1 hcardS, hchildren_eq,
        sum_insert (by simp [huv, hwu.symm]), sum_pair hwv.symm]
      ring
    have huC : u ∈ H.cuts := H.children_subset_cuts S hu
    have hvC : v ∈ H.cuts := H.children_subset_cuts S hv
    have hwC : w ∈ H.cuts := H.children_subset_cuts S hw
    have hdu_ge : (2 : ℝ) ≤ H.bundleWeight (cut H.E u) := H.two_le_cut_of_isHeldKarpFeasible hx₀ huC
    have hdS_ge : (2 : ℝ) ≤ H.bundleWeight (cut H.E S) := H.two_le_cut_of_isHeldKarpFeasible hx₀ hS.1
    have hdu_le : H.bundleWeight (cut H.E u) ≤ 2 + ε_η := H.nearMinCut u huC
    have hdv_le : H.bundleWeight (cut H.E v) ≤ 2 + ε_η := H.nearMinCut v hvC
    have hdw_le : H.bundleWeight (cut H.E w) ≤ 2 + ε_η := H.nearMinCut w hwC
    have hxf_le : H.bundleWeight (H.topBundle u w) ≤ 1 + ε_η :=
      bundleWeight_topBundle_le H hx₀ huC hwC (H.children_pairwiseDisjoint S hu hw hwu.symm)
    have hxw_up_le : H.bundleWeight (H.cutUp w) ≤ 1 + ε_η := by
      have ⟨_, _, hparw⟩ := (H.mem_children_iff hS.1).mp hw
      unfold Hierarchy.bundleWeight Hierarchy.cutUp
      rw [hparw]
      exact cut_inter_cut_weight_le H hx₀ hwC hS.1 (H.child_ssubset hw)
    -- `eq:edeltupvlarge`: `x_e ≥ 1 - ε_F - ε_η` and `x(δ↑(v)) ≥ 1 - ε_F - ε_η ≥ ε_F`.
    have hxe_ge : 1 - epsF - ε_η ≤ H.bundleWeight (H.topBundle u v) := by linarith
    have hxv_up_ge : epsF ≤ H.bundleWeight (H.cutUp v) := by
      have : epsF ≤ 1 - epsF - ε_η := by rw [epsF_eq]; linarith
      linarith
    -- Apply `eq:Ievexp3` to `v` and combine with `hIu` (where `Z_u = 1`).
    have hZu1 : matchingZ H S epsF u = 1 := matchingZ_of_card_lt H (by omega)
    rw [hZu1, div_one] at hIu
    have hIv := expect_increaseTopEnd_le_of_ge_epsF H hx₀ hmax hε hβ happyTop case3Pair
      htop_prob htop_tree htop_211 hlem525 (u := u) hS hv hxv_up_ge
    -- Lower bound `m_{v, u}` via Equations (27) and (26) (`payment.tex:565–574`).
    have h27v := canonicalMatchAmt_eq_27_of_epsHalf_sq H hx₀ hmax hε hS hv
    have h27w := canonicalMatchAmt_eq_27_of_epsHalf_sq H hx₀ hmax hε hS hw
    have hZv1 : matchingZ H S epsF v = 1 := matchingZ_of_card_lt H (by omega)
    have hZw1 : matchingZ H S epsF w = 1 := matchingZ_of_card_lt H (by omega)
    rw [hsdiff_v, sum_pair hwu.symm, hZv1, mul_one] at h27v
    rw [hsdiff_w, sum_pair huv, hZw1, mul_one] at h27w
    have h26uw := canonicalMatchAmt_eq_26_of_epsHalf_sq H hx₀ hmax hε hS hu hw hwu.symm
    have h26vw := canonicalMatchAmt_eq_26_of_epsHalf_sq H hx₀ hmax hε hS hv hw hwv.symm
    unfold alphaMatch at h26uw h26vw
    have h1mB_pos : 0 < 1 - epsB := by rw [epsB_eq]; norm_num
    have hFu_ge : 1 - epsB ≤ matchingF H epsF epsB u := one_sub_le_matchingF H epsB_pos.le u
    have hFv_ge : 1 - epsB ≤ matchingF H epsF epsB v := one_sub_le_matchingF H epsB_pos.le v
    have hFw_ge : 1 - epsB ≤ matchingF H epsF epsB w := one_sub_le_matchingF H epsB_pos.le w
    have hmuw_nn : 0 ≤ canonicalMatchAmt H μ u w :=
      canonicalMatchAmt_nonneg_of_epsHalf_sq H hx₀ hmax hε hS hu
    have hmwu_nn : 0 ≤ canonicalMatchAmt H μ w u :=
      canonicalMatchAmt_nonneg_of_epsHalf_sq H hx₀ hmax hε hS hw
    have hmvw_nn : 0 ≤ canonicalMatchAmt H μ v w :=
      canonicalMatchAmt_nonneg_of_epsHalf_sq H hx₀ hmax hε hS hv
    have hmwv_nn : 0 ≤ canonicalMatchAmt H μ w v :=
      canonicalMatchAmt_nonneg_of_epsHalf_sq H hx₀ hmax hε hS hw
    have h1mB_wu : (1 - epsB) * canonicalMatchAmt H μ w u ≤
        H.bundleWeight (H.topBundle u w) * (1 + 2 * ε_η) := by
      have hFu_nn : 0 ≤ matchingF H epsF epsB u := (matchingF_pos H epsB_lt_one u).le
      have h0 : 0 ≤ canonicalMatchAmt H μ u w * matchingF H epsF epsB u :=
        mul_nonneg hmuw_nn hFu_nn
      have h1 : (1 - epsB) * canonicalMatchAmt H μ w u ≤
          canonicalMatchAmt H μ w u * matchingF H epsF epsB w := by
        nlinarith only [hFw_ge, hmwu_nn]
      linarith only [h0, h1, h26uw]
    have h1mB_vw : (1 - epsB) * (canonicalMatchAmt H μ v w + canonicalMatchAmt H μ w v) ≤
        H.bundleWeight (H.topBundle v w) * (1 + 2 * ε_η) := by
      have h1 : (1 - epsB) * canonicalMatchAmt H μ v w ≤
          canonicalMatchAmt H μ v w * matchingF H epsF epsB v := by
        nlinarith only [hFv_ge, hmvw_nn]
      have h2 : (1 - epsB) * canonicalMatchAmt H μ w v ≤
          canonicalMatchAmt H μ w v * matchingF H epsF epsB w := by
        nlinarith only [hFw_ge, hmwv_nn]
      linarith only [h1, h2, h26vw]
    have hfg_sum : H.bundleWeight (H.topBundle u w) + H.bundleWeight (H.topBundle v w) ≤
        2 + 3 * ε_η - H.bundleWeight (H.topBundle u v) := by
      linarith only [hdu, hdv, hdw, hdS, hdu_le, hdv_le, hdw_le, hdS_ge, hεη_nn]
    have hmv_bound_mul : (1 - epsB) * (2 - epsF - canonicalMatchAmt H μ v u) ≤
        (1 + 2 * ε_η) * (2 + 3 * ε_η - H.bundleWeight (H.topBundle u v)) := by
      have h1 : 2 - epsF - canonicalMatchAmt H μ v u ≤
          canonicalMatchAmt H μ w u + (canonicalMatchAmt H μ v w + canonicalMatchAmt H μ w v) := by
        linarith only [hdS, hdS_ge, hlt, h27v, h27w]
      have h2 : (1 - epsB) * (2 - epsF - canonicalMatchAmt H μ v u) ≤
          (1 - epsB) * (canonicalMatchAmt H μ w u +
            (canonicalMatchAmt H μ v w + canonicalMatchAmt H μ w v)) :=
        mul_le_mul_of_nonneg_left h1 h1mB_pos.le
      have h3 : (1 + 2 * ε_η) * (H.bundleWeight (H.topBundle u w) +
          H.bundleWeight (H.topBundle v w)) ≤
          (1 + 2 * ε_η) * (2 + 3 * ε_η - H.bundleWeight (H.topBundle u v)) :=
        mul_le_mul_of_nonneg_left hfg_sum (by linarith only [hεη_nn])
      linarith only [h2, h1mB_wu, h1mB_vw, h3]
    have hres := lemma_7_6_case1_algebra hεη_nn hε_num hpt_pos hxe_ge hFv_ge
      (matchingF_pos H epsB_lt_one v) h26 hmv_bound_mul hIu hIv
    linarith only [hres]
  · -- **Case 2: `|𝒜(S)| ≥ 4`, so `Z_u = 2`.**
    have h4le : 4 ≤ (H.children S).card := by omega
    have hZu2 : matchingZ H S epsF u = 2 := matchingZ_of_lt H h4le hlt
    rw [hZu2] at hIu
    by_cases hlt_v : H.bundleWeight (H.cutUp v) < epsF
    · -- Subcase 2a: `x(δ↑(v)) < ε_F`, so `Z_v = 2` too.
      have hIv := expect_increaseTopEnd_le_of_lt_epsF H hx₀ hmax hε hβ happyTop case3Pair htop_prob
        (v := u) hS hv hlt_v
      have hZv2 : matchingZ H S epsF v = 2 := matchingZ_of_lt H h4le hlt_v
      rw [hZv2] at hIv
      have h26' : matchingF H epsF epsB u * canonicalMatchAmt H μ u v +
          matchingF H epsF epsB v * canonicalMatchAmt H μ v u ≤
          H.bundleWeight (H.topBundle u v) * (1 + 2 * ε_η) := by linarith only [h26]
      have hm := mul_le_mul_of_nonneg_left h26' (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) hpt_pos.le)
      have hnum : (1 / 2 : ℝ) * (1 + 2 * ε_η) ≤ 1 - epsOneOne / 6 := by
        rw [epsOneOne_eq]; linarith only [hε_num]
      have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hnum hpt_pos.le) hxe_nn
      linarith only [hIu, hIv, hm, h2]
    · -- Subcase 2b: `ε_F ≤ x(δ↑(v))`.
      push Not at hlt_v
      have hIv := expect_increaseTopEnd_le_of_ge_epsF H hx₀ hmax hε hβ happyTop case3Pair
        htop_prob htop_tree htop_211 hlem525 (u := u) hS hv hlt_v
      have hIu' : expect μ (increaseTopEnd H μ β setup u v) ≤
          pConst * tau β * (1 - epsOneOne / 5) * matchingF H epsF epsB u *
            canonicalMatchAmt H μ u v := by
        have hhalf : (1 / 2 : ℝ) ≤ 1 - epsOneOne / 5 := by rw [epsOneOne_eq]; norm_num
        have hnn : 0 ≤ pConst * tau β * matchingF H epsF epsB u * canonicalMatchAmt H μ u v :=
          mul_nonneg (mul_nonneg hpt_pos.le (matchingF_pos H epsB_lt_one u).le)
            (canonicalMatchAmt_nonneg_of_epsHalf_sq H hx₀ hmax hε hS hu)
        nlinarith only [hIu, hhalf, hnn]
      have h1m5_nn : 0 ≤ 1 - epsOneOne / 5 := by rw [epsOneOne_eq]; norm_num
      have h26' : matchingF H epsF epsB u * canonicalMatchAmt H μ u v +
          matchingF H epsF epsB v * canonicalMatchAmt H μ v u ≤
          H.bundleWeight (H.topBundle u v) * (1 + 2 * ε_η) := by linarith only [h26]
      have hmul := mul_le_mul_of_nonneg_left h26' (mul_nonneg hpt_pos.le h1m5_nn)
      have hnum : (1 - epsOneOne / 5) * (1 + 2 * ε_η) ≤ 1 - epsOneOne / 6 := by
        rw [epsOneOne_eq]; nlinarith only [hεη_nn, hε_num]
      have hfin := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hnum hpt_pos.le) hxe_nn
      linarith only [hIu', hIv, hmul, hfin]

open Classical in
/-- **Lemma 7.6** (`lem:xdeltau<=epsF`, Section 7.1, `payment.tex:505–610`) instantiated for the
concrete Section 7 payment setup `paymentSetup H μ` (`MetricTSP/Payment/Concrete.lean`):
for any degree cut `S ∈ ℋ`, distinct children `u, v ∈ 𝒜(S)` with `x(δ↑(u)) < ε_F`,
`ε_η ≤ 10⁻¹⁰`, and `β > 0`,
`E[I_{(u,v), u} + I_{(u,v), v}] ≤ (1 - ε_{1/1} / 6) * p * τ * x_{(u,v)}`.

All concrete top-event hypotheses (`htop_prob`, `htop_tree`, `htop_211`) and Theorem 5.14 are
discharged directly; the only remaining hypothesis is Lemma 5.25 (`hlem525`).

Departure from the paper: aligns the boundary to strict `x(δ↑(u)) < ε_F` matching Lemma 6.2,
requires `ε_η ≤ 10⁻¹⁰` (which implies `ε_η ≤ ε_{1/2}²`), and derives `m_{e,v} ≥ (1 - 1.2 ε_F) x_e`
directly in Case 1. See `corrections/paper.md`, "Lemmas 7.2 and 7.6, the bound on `ε_η`",
"Lemmas 7.2, 7.3 and 7.6, the case `x(δ↑(u)) = ε_F`", and "Lemma 7.6, the bound in Case 1". -/
theorem lemma_7_6 (H : Hierarchy x₀ u₀ v₀ ε_η) {μ : Finset (Sym2 V) → ℝ}
    (hx₀ : IsHeldKarpFeasible x₀) (hmax : IsMaxEntropyDist H.E x₀ μ)
    (hε : ε_η ≤ 1 / 10 ^ 10) (hβ : 0 < β)
    (hlem525 : ∀ S' ∈ H.cuts, H.IsDegreeCut S' →
      ∀ w ∈ H.children S', ∀ A B C, IsDegreePartition H epsOneOne w A B C →
        ∑ e ∈ (A ∩ H.cutAcross w).filter (fun e =>
            IsGoodEdge H μ epsHalf e ∧ ¬ Is211GoodEdge H μ pConst A B C w e), x₀ e ≤
          1 / 2 + 4 * epsHalf)
    {S u v : Finset V} (hS : H.IsDegreeCut S)
    (hu : u ∈ H.children S) (hv : v ∈ H.children S) (huv : u ≠ v)
    (hlt : H.bundleWeight (H.cutUp u) < epsF) :
    expect μ (increaseTopBundle H μ β (paymentSetup H μ) u v) ≤
      (1 - epsOneOne / 6) * pConst * tau β * H.bundleWeight (H.topBundle u v) := by
  have hε100 : ε_η ≤ epsOneOne / 100 := by
    rw [epsOneOne_eq]; linarith
  have hε11 : ε_η ≤ epsOneOne := by
    rw [epsOneOne_eq]; linarith
  exact lemma_7_6_ofTop H hx₀ hmax (epsEta_le_epsHalf_sq hε) hβ (topHappy H μ) (case3Pair H μ)
    (fun S' hS' hS'd u' hu' v' hv' huv' hgood =>
      prob_topRedEvent_paymentSetup_ge H hx₀ hmax hε hS' hS'd hu' hv' huv' hgood)
    (fun S' hS' hS'd u' hu' v' hv' huv' hgood =>
      topRedEvent_paymentSetup_tree_split H hx₀ hε11 hS' hS'd hu' hv' huv' hgood)
    (fun _ _ _ u' hu' _ _ _ hgood _ _ _ hP hheavy h211 _ htop =>
      topHappy_paymentSetup_imp_is211Happy H hx₀ hε100 hu' hgood hP hheavy h211 htop)
    hlem525 hS hu hv huv hlt

end Lemma76

end MetricTSP

end -- public section
