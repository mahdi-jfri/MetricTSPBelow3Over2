module

public import MetricTSP.Payment.Concrete
public import MetricTSP.TwoOneOne.Defs
public import MetricTSP.MaxFlow.Event

import MetricTSP.Payment.Basic
import MetricTSP.Payment.TopCommon
import MetricTSP.Payment.Valid
import MetricTSP.MaxFlow.Corollaries510_511
import MetricTSP.Matching.Defs
import MetricTSP.Hierarchy.Basic
import MetricTSP.Cuts.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Auxiliary definitions and reductions for Lemma 7.3 (`lem:topedge`, Section 7.1)

This file sets up the ingredients shared by the four cases of Lemma 7.3 (`payment.tex:195–444`):

* `topEdgeCondTerm`: the per-edge conditional-reduction summand of (`eq:topred`, `payment.tex:199–201`).
* `cutUpBot`, `cutUpGoodTop`, `cutUpBad`, `cutUpTop`: the partition of `δ↑(u)` into bottom edges
  `δ↑_β(u)`, good top edges `δ↑_good(u)`, and bad edges `δ↑_bad(u)` (including edges incident to
  `u₀` or `v₀`; see `corrections/paper.md`, "Lemma 7.3, edges at `u₀` and `v₀`"), with
  `δ↑_top(u) = δ↑_good(u) ∪ δ↑_bad(u)`.
* `topEdgeCondTerm_reduction_to_payineq`: uses Corollary 5.10 (`corollary_5_10`) and
  `condRand_redBotCanonical` to reduce (`eq:topred`) to (`payineq`, `payment.tex:272–276`).
* `payineq_of_bottom_or_bad` (`eq:toptopgoalbottom`, `payment.tex:289–294`) and
  `payineq_of_good_top_set` (`eq:toptopgoalgoodtop`, `payment.tex:307–309`): the two sufficient
  conditions for (`payineq`).
* Ancestor-chain API (`ancCut`, `exists_ancChain`, `deltaGe`, `deltaLevel`, and the decomposition
  of every edge in `δ↑(u)` along the ancestor chain `S = S_0 ⊂ S_1 ⊂ ⋯ ⊂ S_m = H.root`).
-/

namespace MetricTSP

open Finset

@[expose] public section

section Defs

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {x₀ : Sym2 V → ℝ} {u₀ v₀ : V} {ε_η : ℝ}

open Classical in
/-- Per-edge summand of the LHS of (`eq:topred`, `payment.tex:199–201`) for an edge `g ∈ δ↑(u)`:
- `β x_g P[δ(u)_T odd | ℛ_{p(g)}]` if `g` is a bottom edge;
- `(1 / 2) τ x_g (P[δ(u)_T odd | ℛ_{f, u'}] + P[δ(u)_T odd | ℛ_{f, v'}])` if `g ∈ f = (u', v')`
  is a good top edge;
- `0` otherwise (bad top edges and edges incident to `u₀, v₀`). -/
noncomputable def topEdgeCondTerm (H : Hierarchy x₀ u₀ v₀ ε_η) (μ : Finset (Sym2 V) → ℝ)
    (β : ℝ) (setup : PaymentSetup V) (u : Finset V) (g : Sym2 V) : ℝ :=
  if H.IsBottomEdge g then
    β * x₀ g * prob (condRand μ (setup.redBot (H.edgeParent g))) (fun T => Odd (cut H.E u ∩ T).card)
  else if H.IsTopEdge g ∧ IsGoodEdge H μ epsHalf g then
    (1 / 2 : ℝ) * tau β * x₀ g *
      Sym2.lift ⟨fun u' v' =>
        prob (condRand μ (setup.redTop u' v')) (fun T => Odd (cut H.E u ∩ T).card) +
        prob (condRand μ (setup.redTop v' u')) (fun T => Odd (cut H.E u ∩ T).card),
        fun _ _ => add_comm _ _⟩ (H.topCuts g)
  else
    0

open Classical in
/-- Average conditional odd-cut probability `h(f) = (1/2) (P[δ(u)_T odd | ℛ_{f, u'}] +
P[δ(u)_T odd | ℛ_{f, v'}])` for a good top edge `g ∈ f = (u', v')` (`payment.tex:286`). -/
noncomputable def topEdgeOddAvg (H : Hierarchy x₀ u₀ v₀ ε_η) (μ : Finset (Sym2 V) → ℝ)
    (setup : PaymentSetup V) (u : Finset V) (g : Sym2 V) : ℝ :=
  (1 / 2 : ℝ) *
    Sym2.lift ⟨fun u' v' =>
      prob (condRand μ (setup.redTop u' v')) (fun T => Odd (cut H.E u ∩ T).card) +
      prob (condRand μ (setup.redTop v' u')) (fun T => Odd (cut H.E u ∩ T).card),
      fun _ _ => add_comm _ _⟩ (H.topCuts g)

open Classical in
/-- Bottom edges in `δ↑(u)` (`δ↑_β(u)` in `payment.tex:275`). -/
noncomputable def cutUpBot (H : Hierarchy x₀ u₀ v₀ ε_η) (u : Finset V) : Finset (Sym2 V) :=
  (H.cutUp u).filter H.IsBottomEdge

open Classical in
/-- Good top edges in `δ↑(u)` (`δ↑_good(u)` in `payment.tex:275`). -/
noncomputable def cutUpGoodTop (H : Hierarchy x₀ u₀ v₀ ε_η) (μ : Finset (Sym2 V) → ℝ)
    (u : Finset V) : Finset (Sym2 V) :=
  (H.cutUp u).filter fun g => H.IsTopEdge g ∧ IsGoodEdge H μ epsHalf g

open Classical in
/-- Bad edges in `δ↑(u)` (`δ↑_bad(u)` in `payment.tex:275`, including edges in `δ(u) ∩ δ({u₀, v₀})`;
see `corrections/paper.md`, "Lemma 7.3, edges at `u₀` and `v₀`"). -/
noncomputable def cutUpBad (H : Hierarchy x₀ u₀ v₀ ε_η) (μ : Finset (Sym2 V) → ℝ)
    (u : Finset V) : Finset (Sym2 V) :=
  (H.cutUp u).filter fun g => ¬ IsGoodEdge H μ epsHalf g

open Classical in
/-- Non-bottom edges in `δ↑(u)`: `δ↑_top(u) = δ↑_good(u) ∪ δ↑_bad(u)` (`payment.tex:303`). -/
noncomputable def cutUpTop (H : Hierarchy x₀ u₀ v₀ ε_η) (μ : Finset (Sym2 V) → ℝ)
    (u : Finset V) : Finset (Sym2 V) :=
  cutUpGoodTop H μ u ∪ cutUpBad H μ u

/-- The `i`-th ancestor of `S` in `H` (`S_0 = S`, `S_{i+1} = H.parent S_i`). -/
noncomputable def ancCut (H : Hierarchy x₀ u₀ v₀ ε_η) (S : Finset V) (i : ℕ) : Finset V :=
  (H.parent^[i]) S

/-- `δ^{≥ i} = δ(u) ∩ δ(S_i)` for `i ≤ m`, and `∅` for `i > m` (`payment.tex:263`). -/
noncomputable def deltaGe (H : Hierarchy x₀ u₀ v₀ ε_η) (u S : Finset V) (m i : ℕ) :
    Finset (Sym2 V) :=
  if i ≤ m then cut H.E u ∩ cut H.E (ancCut H S i) else ∅

/-- `δ^i = δ(u) ∩ δ→(S_i)` (`payment.tex:263`). -/
noncomputable def deltaLevel (H : Hierarchy x₀ u₀ v₀ ε_η) (u S : Finset V) (i : ℕ) :
    Finset (Sym2 V) :=
  cut H.E u ∩ H.cutAcross (ancCut H S i)

end Defs

end -- @[expose] public section

public section

/-! ### Partition of `δ↑(u)` and reduction to (`payineq`) -/

section PartitionAndReduction

variable {V : Type} [Fintype V] [DecidableEq V]
variable {x₀ : Sym2 V → ℝ} {u₀ v₀ : V} {ε_η β : ℝ}

theorem disjoint_cutUpGoodTop_cutUpBad (H : Hierarchy x₀ u₀ v₀ ε_η) (μ : Finset (Sym2 V) → ℝ)
    (u : Finset V) : Disjoint (cutUpGoodTop H μ u) (cutUpBad H μ u) := by
  classical
  rw [Finset.disjoint_left]
  intro g hg1 hg2
  exact (mem_filter.mp hg2).2 (mem_filter.mp hg1).2.2

theorem disjoint_cutUpTop_cutUpBot (H : Hierarchy x₀ u₀ v₀ ε_η) (μ : Finset (Sym2 V) → ℝ)
    (u : Finset V) : Disjoint (cutUpTop H μ u) (cutUpBot H u) := by
  classical
  rw [Finset.disjoint_left]
  intro g hg1 hg2
  have hbot : H.IsBottomEdge g := (mem_filter.mp hg2).2
  rcases mem_union.mp hg1 with hgt | hbad
  · exact (mem_filter.mp hgt).2.1.2.2 hbot.2
  · exact (mem_filter.mp hbad).2 (Or.inl hbot)

theorem cutUp_eq_cutUpTop_union_cutUpBot (H : Hierarchy x₀ u₀ v₀ ε_η) (μ : Finset (Sym2 V) → ℝ)
    (u : Finset V) : H.cutUp u = cutUpTop H μ u ∪ cutUpBot H u := by
  classical
  ext g
  simp only [cutUpTop, cutUpGoodTop, cutUpBad, cutUpBot, mem_union, mem_filter]
  constructor
  · intro hg
    by_cases hbot : H.IsBottomEdge g
    · exact Or.inr ⟨hg, hbot⟩
    · by_cases hgood : IsGoodEdge H μ epsHalf g
      · rcases hgood with hb | ⟨htop, rest⟩
        · exact absurd hb hbot
        · exact Or.inl (Or.inl ⟨hg, htop, Or.inr ⟨htop, rest⟩⟩)
      · exact Or.inl (Or.inr ⟨hg, hgood⟩)
  · rintro ((⟨hg, _⟩ | ⟨hg, _⟩) | ⟨hg, _⟩) <;> exact hg

theorem bundleWeight_cutUpTop_eq (H : Hierarchy x₀ u₀ v₀ ε_η) (μ : Finset (Sym2 V) → ℝ)
    (u : Finset V) :
    H.bundleWeight (cutUpTop H μ u) =
      H.bundleWeight (cutUpGoodTop H μ u) + H.bundleWeight (cutUpBad H μ u) := by
  unfold Hierarchy.bundleWeight cutUpTop
  exact sum_union (disjoint_cutUpGoodTop_cutUpBad H μ u)

theorem bundleWeight_cutUp_eq_top_add_bot (H : Hierarchy x₀ u₀ v₀ ε_η) (μ : Finset (Sym2 V) → ℝ)
    (u : Finset V) :
    H.bundleWeight (H.cutUp u) =
      H.bundleWeight (cutUpTop H μ u) + H.bundleWeight (cutUpBot H u) := by
  unfold Hierarchy.bundleWeight
  conv_lhs => rw [cutUp_eq_cutUpTop_union_cutUpBot H μ u]
  exact sum_union (disjoint_cutUpTop_cutUpBot H μ u)

/-- Every bottom edge `g ∈ δ↑(u)` has `u` as a descendant of `H.edgeParent g`. -/
theorem isDescendant_edgeParent_of_mem_cutUp_isBottomEdge (H : Hierarchy x₀ u₀ v₀ ε_η)
    {S u : Finset V} (hS : S ∈ H.cuts) (hu : u ∈ H.children S)
    {g : Sym2 V} (hg : g ∈ H.cutUp u) (hbot : H.IsBottomEdge g) :
    H.IsDescendant u (H.edgeParent g) := by
  rcases (H.mem_children_iff hS).mp hu with ⟨huC, hu_ne, hparu⟩
  have hg_cut : g ∈ cut H.E u := (mem_inter.mp hg).1
  have hP_cut : H.edgeParent g ∈ H.cuts := H.edgeParent_mem hbot.1
  refine ⟨huC, hP_cut, ?_⟩
  induction g using Sym2.ind with
  | _ a b =>
    have haP : a ∈ H.edgeParent s(a, b) := H.mem_edgeParent_of_mem hbot.1 (Sym2.mem_mk_left a b)
    have hbP : b ∈ H.edgeParent s(a, b) := H.mem_edgeParent_of_mem hbot.1 (Sym2.mem_mk_right a b)
    rcases (mem_cut.mp hg_cut).2 with ⟨hau, hbu⟩ | ⟨hbu, hau⟩
    · rcases H.laminar u huC (H.edgeParent s(a, b)) hP_cut with hsub | hsub | hdisj
      · exact hsub
      · exact absurd (hsub hbP) hbu
      · exact absurd haP (Finset.disjoint_left.mp hdisj hau)
    · rcases H.laminar u huC (H.edgeParent s(a, b)) hP_cut with hsub | hsub | hdisj
      · exact hsub
      · exact absurd (hsub haP) hau
      · exact absurd hbP (Finset.disjoint_left.mp hdisj hbu)

/-- Numerical check (`payment.tex:278`):
`τ * (1 - ε_{1/1} / 5) * (1 - ε_B) - 0.5678 * β ≥ 0.0014 * τ` for `β > 0`. -/
theorem tau_bottom_margin {β : ℝ} (hβ : 0 < β) :
    (14 / 10000 : ℝ) * tau β ≤
      tau β * (1 - epsOneOne / 5) * (1 - epsB) - (5678 / 10000 : ℝ) * β := by
  have h : (14 / 10000 : ℝ) * tauRatio ≤
      tauRatio * (1 - epsOneOne / 5) * (1 - epsB) - (5678 / 10000 : ℝ) := by
    unfold tauRatio epsOneOne epsB epsHalf; norm_num
  have hmul := mul_le_mul_of_nonneg_right h hβ.le
  unfold tau
  linarith

/-- Reducing (`eq:topred`, `payment.tex:199–201`) to (`payineq`, `payment.tex:272–276`) using
Corollary 5.10 (`corollary_5_10`) on bottom edges in `δ↑(u)`. -/
theorem topEdgeCondTerm_le_of_payineq (H : Hierarchy x₀ u₀ v₀ ε_η) {μ : Finset (Sym2 V) → ℝ}
    (hx₀ : IsHeldKarpFeasible x₀) (hmax : IsMaxEntropyDist H.E x₀ μ)
    (hε : ε_η ≤ epsOneOne / 100) (hβ : 0 < β)
    (happyTop : Finset V → Finset V → Finset (Sym2 V) → Prop)
    (case3Pair : Finset V → Option (Finset V × Finset V))
    {S u : Finset V} (hS : S ∈ H.cuts) (hu : u ∈ H.children S)
    (hpay : ∑ g ∈ cutUpGoodTop H μ u,
        x₀ g * topEdgeOddAvg H μ (paymentSetupOfTop H μ happyTop case3Pair) u g ≤
      (1 - epsOneOne / 5) * matchingF H epsF epsB u * H.bundleWeight (cutUpTop H μ u) +
        (14 / 10000 : ℝ) * H.bundleWeight (cutUpBot H u)) :
    ∑ g ∈ H.cutUp u, topEdgeCondTerm H μ β (paymentSetupOfTop H μ happyTop case3Pair) u g ≤
      tau β * (1 - epsOneOne / 5) * H.bundleWeight (H.cutUp u) * matchingF H epsF epsB u := by
  classical
  set setup := paymentSetupOfTop H μ happyTop case3Pair
  have hεM : 660 * ε_η < epsM := by
    have h1 : ε_η ≤ 1 / 6000000 := by
      have := hε; rw [epsOneOne_eq] at this; linarith
    rw [epsM_eq]; linarith
  have hε10 : ε_η ≤ 1 / 10 ^ 10 ∨ 660 * ε_η < epsM := Or.inr hεM
  -- Split the sum over `H.cutUp u = cutUpGoodTop ⊔ cutUpBad ⊔ cutUpBot`.
  have hsplit : ∑ g ∈ H.cutUp u, topEdgeCondTerm H μ β setup u g =
      (∑ g ∈ cutUpGoodTop H μ u, topEdgeCondTerm H μ β setup u g) +
      (∑ g ∈ cutUpBad H μ u, topEdgeCondTerm H μ β setup u g) +
      (∑ g ∈ cutUpBot H u, topEdgeCondTerm H μ β setup u g) := by
    conv_lhs => rw [cutUp_eq_cutUpTop_union_cutUpBot H μ u]
    rw [sum_union (disjoint_cutUpTop_cutUpBot H μ u)]
    unfold cutUpTop
    rw [sum_union (disjoint_cutUpGoodTop_cutUpBad H μ u)]
  -- Bad edges contribute 0.
  have hbad0 : ∑ g ∈ cutUpBad H μ u, topEdgeCondTerm H μ β setup u g = 0 := by
    refine sum_eq_zero fun g hg => ?_
    have hng : ¬ IsGoodEdge H μ epsHalf g := (mem_filter.mp hg).2
    have hnb : ¬ H.IsBottomEdge g := fun hb => hng (Or.inl hb)
    have hntg : ¬ (H.IsTopEdge g ∧ IsGoodEdge H μ epsHalf g) := fun h => hng h.2
    unfold topEdgeCondTerm
    simp [hnb, hntg]
  -- Good top edges give `tau β * ∑ g ∈ cutUpGoodTop, x₀ g * topEdgeOddAvg ...`.
  have hgood_eq : ∑ g ∈ cutUpGoodTop H μ u, topEdgeCondTerm H μ β setup u g =
      tau β * ∑ g ∈ cutUpGoodTop H μ u, x₀ g * topEdgeOddAvg H μ setup u g := by
    rw [mul_sum]
    refine sum_congr rfl fun g hg => ?_
    rcases (mem_filter.mp hg).2 with ⟨htop, hgood⟩
    have hnb : ¬ H.IsBottomEdge g := fun hb => htop.2.2 hb.2
    unfold topEdgeCondTerm topEdgeOddAvg
    simp only [hnb, ↓reduceIte, htop, hgood, and_self]
    ring
  -- Bottom edges are bounded by `0.5678 * β * x(cutUpBot u)` via Corollary 5.10.
  have hbot_le : ∑ g ∈ cutUpBot H u, topEdgeCondTerm H μ β setup u g ≤
      (5678 / 10000 : ℝ) * β * H.bundleWeight (cutUpBot H u) := by
    unfold Hierarchy.bundleWeight
    rw [mul_sum]
    refine sum_le_sum fun g hg => ?_
    rcases mem_filter.mp hg with ⟨hg_up, hbot⟩
    unfold topEdgeCondTerm
    simp only [hbot, ↓reduceIte]
    have hP_poly : H.edgeParent g ∈ H.polygonCuts := hbot.2
    have hdesc : H.IsDescendant u (H.edgeParent g) :=
      isDescendant_edgeParent_of_mem_cutUp_isBottomEdge H hS hu hg_up hbot
    have hpos_mf : 0 < randProb μ (maxFlowEvent H μ (H.edgeParent g)) :=
      randProb_maxFlowEvent_pos hx₀ hmax hP_poly hεM
    have hcond_eq : condRand μ (setup.redBot (H.edgeParent g)) =
        condRand μ (maxFlowEvent H μ (H.edgeParent g)) :=
      condRand_subsampleEvent pConst_pos hpos_mf.ne'
    rw [hcond_eq]
    have h510 := corollary_5_10 hx₀ hmax hP_poly hdesc hεM
    have hcoeff : 0 ≤ β * x₀ g := mul_nonneg hβ.le (hx₀.2.2.1 g)
    calc β * x₀ g * prob (condRand μ (maxFlowEvent H μ (H.edgeParent g)))
            (fun T => Odd (cut H.E u ∩ T).card)
        ≤ β * x₀ g * (5678 / 10000 : ℝ) := mul_le_mul_of_nonneg_left h510 hcoeff
      _ = (5678 / 10000 : ℝ) * β * x₀ g := by ring
  -- Combine `hpay`, `hbot_le`, and `tau_bottom_margin`.
  have hFu_ge : 1 - epsB ≤ matchingF H epsF epsB u := one_sub_le_matchingF H epsB_pos.le u
  have h1m_nn : 0 ≤ 1 - epsOneOne / 5 := by rw [epsOneOne_eq]; norm_num
  have htau_pos : 0 < tau β := tau_pos hβ
  have hmargin : (5678 / 10000 : ℝ) * β + (14 / 10000 : ℝ) * tau β ≤
      tau β * (1 - epsOneOne / 5) * matchingF H epsF epsB u := by
    have hm1 := tau_bottom_margin hβ
    have hm2 : tau β * (1 - epsOneOne / 5) * (1 - epsB) ≤
        tau β * (1 - epsOneOne / 5) * matchingF H epsF epsB u :=
      mul_le_mul_of_nonneg_left hFu_ge (mul_nonneg htau_pos.le h1m_nn)
    linarith
  have hbot_nn : 0 ≤ H.bundleWeight (cutUpBot H u) := bundleWeight_nonneg H hx₀ _
  have hpay_mul := mul_le_mul_of_nonneg_left hpay htau_pos.le
  have hbot_term := mul_le_mul_of_nonneg_right hmargin hbot_nn
  have htot := bundleWeight_cutUp_eq_top_add_bot H μ u
  rw [hsplit, hbad0, add_zero, hgood_eq, htot]
  linarith

/-- For every good top edge `g ∈ cutUpGoodTop H μ u`, `topEdgeOddAvg ≤ 1`. -/
theorem topEdgeOddAvg_le_one (H : Hierarchy x₀ u₀ v₀ ε_η) {μ : Finset (Sym2 V) → ℝ}
    (hmax : IsMaxEntropyDist H.E x₀ μ)
    (happyTop : Finset V → Finset V → Finset (Sym2 V) → Prop)
    (case3Pair : Finset V → Option (Finset V × Finset V))
    (u : Finset V) (g : Sym2 V) :
    topEdgeOddAvg H μ (paymentSetupOfTop H μ happyTop case3Pair) u g ≤ 1 := by
  classical
  have hle : ∀ u' v',
      prob (condRand μ ((paymentSetupOfTop H μ happyTop case3Pair).redTop u' v'))
        (fun T => Odd (cut H.E u ∩ T).card) ≤ 1 := by
    intro u' v'
    set a := (paymentSetupOfTop H μ happyTop case3Pair).redTop u' v'
    by_cases hp : 0 < prob μ (topRedEvent happyTop case3Pair u' v')
    · dsimp only [a, paymentSetupOfTop]
      rw [condRand_redTop_ofComponents μ (maxFlowEvent H μ) happyTop case3Pair
        (canonicalMatchAmt H μ) hp]
      exact prob_le_one_of_isProbMeasure (cond_isProbMeasure hmax.1.1 hp) _
    · have h0 : prob μ (topRedEvent happyTop case3Pair u' v') = 0 :=
        le_antisymm (not_lt.mp hp) (prob_nonneg_of_isProbMeasure hmax.1.1 _)
      have hr0 : randProb μ (randEventOfPred (topRedEvent happyTop case3Pair u' v')) = 0 := by
        rwa [randProb_ofPred]
      have ha0 : a = 0 := by
        ext T; simp [a, paymentSetupOfTop, paymentSetupOfComponents, subsampleEvent, hr0]
      have hc0 : condRand μ a = 0 := by ext T; simp [condRand, ha0]
      have hz : prob (condRand μ a) (fun T => Odd (cut H.E u ∩ T).card) = 0 := by
        simp [hc0, prob]
      linarith
  unfold topEdgeOddAvg
  induction H.topCuts g using Sym2.ind with
  | _ u' v' =>
    simp only [Sym2.lift_mk]
    linarith [hle u' v', hle v' u']

/-- Trivial upper bound on the LHS of (`payineq`):
`∑ g ∈ cutUpGoodTop u, x_g * h(g) ≤ x(cutUpGoodTop u)`. -/
theorem sum_cutUpGoodTop_le_bundleWeight (H : Hierarchy x₀ u₀ v₀ ε_η) {μ : Finset (Sym2 V) → ℝ}
    (hx₀ : IsHeldKarpFeasible x₀) (hmax : IsMaxEntropyDist H.E x₀ μ)
    (happyTop : Finset V → Finset V → Finset (Sym2 V) → Prop)
    (case3Pair : Finset V → Option (Finset V × Finset V))
    (u : Finset V) :
    ∑ g ∈ cutUpGoodTop H μ u,
        x₀ g * topEdgeOddAvg H μ (paymentSetupOfTop H μ happyTop case3Pair) u g ≤
      H.bundleWeight (cutUpGoodTop H μ u) := by
  unfold Hierarchy.bundleWeight
  refine sum_le_sum fun g _ => ?_
  calc x₀ g * topEdgeOddAvg H μ (paymentSetupOfTop H μ happyTop case3Pair) u g
      ≤ x₀ g * 1 := mul_le_mul_of_nonneg_left
        (topEdgeOddAvg_le_one H hmax happyTop case3Pair u g) (hx₀.2.2.1 g)
    _ = x₀ g := mul_one _

/-- Sufficient condition (`eq:toptopgoalbottom`, `payment.tex:289–294`) for (`payineq`):
either (a) `F_u = 1` and `x(δ↑_β(u)) ≥ 0.003`,
or (b) `x(δ↑_β(u)) ≥ (4/5) x(δ↑(u))`,
or (c) `x(δ↑_bad(u)) ≥ 0.006`. -/
theorem payineq_of_bottom_or_bad (H : Hierarchy x₀ u₀ v₀ ε_η) {μ : Finset (Sym2 V) → ℝ}
    (hx₀ : IsHeldKarpFeasible x₀) (hmax : IsMaxEntropyDist H.E x₀ μ)
    (hε : ε_η ≤ epsOneOne / 100)
    (happyTop : Finset V → Finset V → Finset (Sym2 V) → Prop)
    (case3Pair : Finset V → Option (Finset V × Finset V))
    {S u : Finset V} (hS : S ∈ H.cuts) (hu : u ∈ H.children S)
    (hcond :
      (matchingF H epsF epsB u = 1 ∧ (3 / 1000 : ℝ) ≤ H.bundleWeight (cutUpBot H u)) ∨
      (4 / 5 : ℝ) * H.bundleWeight (H.cutUp u) ≤ H.bundleWeight (cutUpBot H u) ∨
      (6 / 1000 : ℝ) ≤ H.bundleWeight (cutUpBad H μ u)) :
    ∑ g ∈ cutUpGoodTop H μ u,
        x₀ g * topEdgeOddAvg H μ (paymentSetupOfTop H μ happyTop case3Pair) u g ≤
      (1 - epsOneOne / 5) * matchingF H epsF epsB u * H.bundleWeight (cutUpTop H μ u) +
        (14 / 10000 : ℝ) * H.bundleWeight (cutUpBot H u) := by
  have htriv := sum_cutUpGoodTop_le_bundleWeight H hx₀ hmax happyTop case3Pair u
  have htop_eq := bundleWeight_cutUpTop_eq H μ u
  have hup_eq := bundleWeight_cutUp_eq_top_add_bot H μ u
  have hbad_nn : 0 ≤ H.bundleWeight (cutUpBad H μ u) := bundleWeight_nonneg H hx₀ _
  have hbot_nn : 0 ≤ H.bundleWeight (cutUpBot H u) := bundleWeight_nonneg H hx₀ _
  have htop_nn : 0 ≤ H.bundleWeight (cutUpTop H μ u) := bundleWeight_nonneg H hx₀ _
  have hup_le : H.bundleWeight (H.cutUp u) ≤ 1 + ε_η := by
    have ⟨huC, _, hpar⟩ := (H.mem_children_iff hS).mp hu
    unfold Hierarchy.bundleWeight Hierarchy.cutUp
    rw [hpar]
    exact cut_inter_cut_weight_le H hx₀ huC hS (H.child_ssubset hu)
  have htop_le : H.bundleWeight (cutUpTop H μ u) ≤ 1 + ε_η := by linarith
  have hFu_ge : 1 - epsB ≤ matchingF H epsF epsB u := one_sub_le_matchingF H epsB_pos.le u
  have h1m_nn : 0 ≤ 1 - epsOneOne / 5 := by rw [epsOneOne_eq]; norm_num
  have hε_num : ε_η ≤ 1 / 6000000 := by
    have := hε; rw [epsOneOne_eq] at this; linarith
  rcases hcond with ⟨hF1, hbot⟩ | hbot45 | hbad
  · -- Branch (a): `F_u = 1` and `x(cutUpBot u) ≥ 0.003`.
    rw [hF1, mul_one]
    have hnum : (epsOneOne / 5) * H.bundleWeight (cutUpTop H μ u) ≤
        (14 / 10000 : ℝ) * H.bundleWeight (cutUpBot H u) := by
      have h1 : (epsOneOne / 5) * H.bundleWeight (cutUpTop H μ u) ≤
          (1 / 300000 : ℝ) * (1 + 1 / 6000000) := by
        rw [epsOneOne_eq]; nlinarith
      nlinarith
    linarith
  · -- Branch (b): `x(cutUpBot u) ≥ (4/5) * x(cutUp u)`.
    have htop_le_bot : 4 * H.bundleWeight (cutUpTop H μ u) ≤ H.bundleWeight (cutUpBot H u) := by
      linarith
    have hFu_mul : (1 - epsOneOne / 5) * (1 - epsB) * H.bundleWeight (cutUpTop H μ u) ≤
        (1 - epsOneOne / 5) * matchingF H epsF epsB u * H.bundleWeight (cutUpTop H μ u) := by
      have h1 : (1 - epsOneOne / 5) * (1 - epsB) ≤ (1 - epsOneOne / 5) * matchingF H epsF epsB u :=
        mul_le_mul_of_nonneg_left hFu_ge h1m_nn
      exact mul_le_mul_of_nonneg_right h1 htop_nn
    have hnum : (1 - (1 - epsOneOne / 5) * (1 - epsB)) ≤ 4 * (14 / 10000 : ℝ) := by
      rw [epsOneOne_eq, epsB_eq]; norm_num
    nlinarith
  · -- Branch (c): `x(cutUpBad u) ≥ 0.006`.
    have hFu_mul : (1 - epsOneOne / 5) * (1 - epsB) * H.bundleWeight (cutUpTop H μ u) ≤
        (1 - epsOneOne / 5) * matchingF H epsF epsB u * H.bundleWeight (cutUpTop H μ u) := by
      have h1 : (1 - epsOneOne / 5) * (1 - epsB) ≤ (1 - epsOneOne / 5) * matchingF H epsF epsB u :=
        mul_le_mul_of_nonneg_left hFu_ge h1m_nn
      exact mul_le_mul_of_nonneg_right h1 htop_nn
    have hnum : (1 - (1 - epsOneOne / 5) * (1 - epsB)) * H.bundleWeight (cutUpTop H μ u) ≤
        6 / 1000 := by
      have h1 : 1 - (1 - epsOneOne / 5) * (1 - epsB) ≤ 5 / 1000 := by
        rw [epsOneOne_eq, epsB_eq]; norm_num
      have h2 : 0 ≤ 1 - (1 - epsOneOne / 5) * (1 - epsB) := by
        rw [epsOneOne_eq, epsB_eq]; norm_num
      nlinarith
    linarith

/-- Sufficient condition (`eq:toptopgoalgoodtop`, `payment.tex:307–309`) for (`payineq`):
if `D ⊆ cutUpTop H μ u` and `c ∈ [0, 1]` satisfy `1 - h(g) ≥ c` on `D ∩ cutUpGoodTop H μ u` and
`x(D) * c ≥ (ε_{1/1} / 5 + (1 - F_u)) * x(cutUpTop H μ u)`, then (`payineq`) holds. -/
theorem payineq_of_good_top_set (H : Hierarchy x₀ u₀ v₀ ε_η) {μ : Finset (Sym2 V) → ℝ}
    (hx₀ : IsHeldKarpFeasible x₀) (hmax : IsMaxEntropyDist H.E x₀ μ)
    (happyTop : Finset V → Finset V → Finset (Sym2 V) → Prop)
    (case3Pair : Finset V → Option (Finset V × Finset V))
    (u : Finset V) {D : Finset (Sym2 V)} {c : ℝ}
    (hDsub : D ⊆ cutUpTop H μ u) (hc1 : c ≤ 1)
    (hbound : ∀ g ∈ D ∩ cutUpGoodTop H μ u,
      c ≤ 1 - topEdgeOddAvg H μ (paymentSetupOfTop H μ happyTop case3Pair) u g)
    (hmass : (epsOneOne / 5 + (1 - matchingF H epsF epsB u)) * H.bundleWeight (cutUpTop H μ u) ≤
      H.bundleWeight D * c) :
    ∑ g ∈ cutUpGoodTop H μ u,
        x₀ g * topEdgeOddAvg H μ (paymentSetupOfTop H μ happyTop case3Pair) u g ≤
      (1 - epsOneOne / 5) * matchingF H epsF epsB u * H.bundleWeight (cutUpTop H μ u) +
        (14 / 10000 : ℝ) * H.bundleWeight (cutUpBot H u) := by
  classical
  set setup := paymentSetupOfTop H μ happyTop case3Pair
  have hbot_nn : 0 ≤ H.bundleWeight (cutUpBot H u) := bundleWeight_nonneg H hx₀ _
  -- Pointwise bound over `g ∈ cutUpTop H μ u`:
  -- `(if g ∈ cutUpGoodTop then x₀ g * h(g) else 0) ≤ x₀ g - (if g ∈ D then x₀ g * c else 0)`.
  have hsum_le : ∑ g ∈ cutUpGoodTop H μ u, x₀ g * topEdgeOddAvg H μ setup u g ≤
      H.bundleWeight (cutUpTop H μ u) - H.bundleWeight D * c := by
    have hL : ∑ g ∈ cutUpGoodTop H μ u, x₀ g * topEdgeOddAvg H μ setup u g =
        ∑ g ∈ cutUpTop H μ u,
          if g ∈ cutUpGoodTop H μ u then x₀ g * topEdgeOddAvg H μ setup u g else 0 := by
      rw [← sum_filter]
      congr 1
      ext g
      simp only [mem_filter, cutUpTop, mem_union]
      exact ⟨fun h => ⟨Or.inl h, h⟩, fun h => h.2⟩
    have hR : H.bundleWeight (cutUpTop H μ u) - H.bundleWeight D * c =
        ∑ g ∈ cutUpTop H μ u, (x₀ g - if g ∈ D then x₀ g * c else 0) := by
      rw [sum_sub_distrib, ← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr hDsub, ← sum_mul]
      rfl
    rw [hL, hR]
    refine sum_le_sum fun g _ => ?_
    have hxg : 0 ≤ x₀ g := hx₀.2.2.1 g
    by_cases hgG : g ∈ cutUpGoodTop H μ u <;> by_cases hgD : g ∈ D
    · simp only [hgG, hgD, ↓reduceIte]
      have h1 := hbound g (mem_inter.mpr ⟨hgD, hgG⟩)
      nlinarith
    · simp only [hgG, hgD, ↓reduceIte, sub_zero]
      have h1 := topEdgeOddAvg_le_one H hmax happyTop case3Pair u g
      nlinarith
    · simp only [hgG, hgD, ↓reduceIte]
      nlinarith
    · simp only [hgG, hgD, ↓reduceIte, sub_zero]
      exact hxg
  have hFu_le1 : matchingF H epsF epsB u ≤ 1 := matchingF_le_one H epsB_pos.le u
  have htop_nn : 0 ≤ H.bundleWeight (cutUpTop H μ u) := bundleWeight_nonneg H hx₀ _
  have hF_ineq : 1 - (epsOneOne / 5 + (1 - matchingF H epsF epsB u)) ≤
      (1 - epsOneOne / 5) * matchingF H epsF epsB u := by
    have h1 : 0 ≤ epsOneOne / 5 := by rw [epsOneOne_eq]; norm_num
    nlinarith
  nlinarith

end PartitionAndReduction

/-! ### Ancestor chain API for Lemma 7.3 (`payment.tex:260–265, 365–373`) -/

section AncestorChain

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {x₀ : Sym2 V → ℝ} {u₀ v₀ : V} {ε_η : ℝ}

/-- Every cut `S ∈ H.cuts` has an ancestor chain `S = S_0 ⊂ S_1 ⊂ ⋯ ⊂ S_m = H.root` given by
iterating `H.parent`. -/
theorem exists_ancChain (H : Hierarchy x₀ u₀ v₀ ε_η) {S : Finset V} (hS : S ∈ H.cuts) :
    ∃ m : ℕ,
      ancCut H S m = H.root ∧
      (∀ i ≤ m, ancCut H S i ∈ H.cuts) ∧
      (∀ i < m, ancCut H S i ≠ H.root) := by
  suffices h : ∀ d : ℕ, ∀ W ∈ H.cuts, H.root.card - W.card ≤ d →
      ∃ m : ℕ, ancCut H W m = H.root ∧
        (∀ i ≤ m, ancCut H W i ∈ H.cuts) ∧
        (∀ i < m, ancCut H W i ≠ H.root) from h (H.root.card - S.card) S hS le_rfl
  intro d
  induction d with
  | zero =>
    intro W hW hd
    have hsub : W ⊆ H.root := H.subset_root hW
    have hle : H.root.card ≤ W.card := by omega
    have heq : W = H.root := Finset.eq_of_subset_of_card_le hsub hle
    refine ⟨0, by simp [ancCut, heq], fun i hi => ?_, fun i hi => by omega⟩
    have : i = 0 := by omega
    subst this; simpa [ancCut] using hW
  | succ d ih =>
    intro W hW hd
    by_cases hWr : W = H.root
    · refine ⟨0, by simp [ancCut, hWr], fun i hi => ?_, fun i hi => by omega⟩
      have : i = 0 := by omega
      subst this; simpa [ancCut] using hW
    · have hP_mem : H.parent W ∈ H.cuts := H.parent_mem hW hWr
      have hWP : W ⊂ H.parent W := H.ssubset_parent hW hWr
      have hcard_lt : W.card < (H.parent W).card := card_lt_card hWP
      have hcard_le : (H.parent W).card ≤ H.root.card := card_le_card (H.subset_root hP_mem)
      obtain ⟨m, hm_root, hm_cuts, hm_ne⟩ := ih (H.parent W) hP_mem (by omega)
      refine ⟨m + 1, ?_, ?_, ?_⟩
      · simp only [ancCut, Function.iterate_succ_apply]
        exact hm_root
      · intro i hi
        cases i with
        | zero => simpa [ancCut] using hW
        | succ j =>
          simp only [ancCut, Function.iterate_succ_apply]
          exact hm_cuts j (by omega)
      · intro i hi
        cases i with
        | zero => simpa [ancCut] using hWr
        | succ j =>
          simp only [ancCut, Function.iterate_succ_apply]
          exact hm_ne j (by omega)

theorem ancCut_succ (H : Hierarchy x₀ u₀ v₀ ε_η) (S : Finset V) (i : ℕ) :
    ancCut H S (i + 1) = H.parent (ancCut H S i) :=
  Function.iterate_succ_apply' H.parent i S

theorem ancCut_mem_children (H : Hierarchy x₀ u₀ v₀ ε_η) {S : Finset V} {m i : ℕ}
    (hcuts : ∀ j ≤ m, ancCut H S j ∈ H.cuts) (hne : ∀ j < m, ancCut H S j ≠ H.root)
    (hi : i < m) : ancCut H S i ∈ H.children (ancCut H S (i + 1)) := by
  rw [H.mem_children_iff (hcuts (i + 1) (by omega))]
  exact ⟨hcuts i (by omega), hne i hi, (ancCut_succ H S i).symm⟩

theorem ancCut_subset_of_le (H : Hierarchy x₀ u₀ v₀ ε_η) {S : Finset V} {m i j : ℕ}
    (hcuts : ∀ k ≤ m, ancCut H S k ∈ H.cuts) (hne : ∀ k < m, ancCut H S k ≠ H.root)
    (hij : i ≤ j) (hjm : j ≤ m) : ancCut H S i ⊆ ancCut H S j := by
  induction j with
  | zero =>
    have : i = 0 := by omega
    subst this; exact subset_rfl
  | succ k ih =>
    by_cases hik : i ≤ k
    · exact (ih hik (by omega)).trans
        (H.child_ssubset (ancCut_mem_children H hcuts hne (by omega : k < m))).subset
    · have : i = k + 1 := by omega
      subst this; exact subset_rfl

theorem child_ssubset_ancCut (H : Hierarchy x₀ u₀ v₀ ε_η) {S u : Finset V} {m i : ℕ}
    (hu : u ∈ H.children S)
    (hcuts : ∀ k ≤ m, ancCut H S k ∈ H.cuts) (hne : ∀ k < m, ancCut H S k ≠ H.root)
    (hi : i ≤ m) : u ⊂ ancCut H S i :=
  lt_of_lt_of_le (H.child_ssubset hu)
    (ancCut_subset_of_le H hcuts hne (Nat.zero_le i) hi)

theorem deltaGe_zero (H : Hierarchy x₀ u₀ v₀ ε_η) {S u : Finset V} {m : ℕ}
    (hS : S ∈ H.cuts) (hu : u ∈ H.children S) :
    deltaGe H u S m 0 = H.cutUp u := by
  have hpar := ((H.mem_children_iff hS).mp hu).2.2
  simp [deltaGe, ancCut, Hierarchy.cutUp, hpar]

theorem deltaGe_succ_subset (H : Hierarchy x₀ u₀ v₀ ε_η) {S u : Finset V} {m i : ℕ}
    (hu : u ∈ H.children S)
    (hcuts : ∀ k ≤ m, ancCut H S k ∈ H.cuts) (hne : ∀ k < m, ancCut H S k ≠ H.root) :
    deltaGe H u S m (i + 1) ⊆ deltaGe H u S m i := by
  unfold deltaGe
  split_ifs with h1 h2
  · intro e he
    rw [cut_inter_cut_of_subset H.E (child_ssubset_ancCut H hu hcuts hne h1).subset] at he
    rw [cut_inter_cut_of_subset H.E (child_ssubset_ancCut H hu hcuts hne h2).subset]
    have hsub : ancCut H S i ⊆ ancCut H S (i + 1) :=
      ancCut_subset_of_le H hcuts hne (Nat.le_succ i) h1
    exact edgesBetween_mono subset_rfl (compl_subset_compl.mpr hsub) he
  · omega
  · exact empty_subset _
  · exact empty_subset _

theorem deltaGe_antitone (H : Hierarchy x₀ u₀ v₀ ε_η) {S u : Finset V} {m i j : ℕ}
    (hu : u ∈ H.children S)
    (hcuts : ∀ k ≤ m, ancCut H S k ∈ H.cuts) (hne : ∀ k < m, ancCut H S k ≠ H.root)
    (hij : i ≤ j) :
    deltaGe H u S m j ⊆ deltaGe H u S m i := by
  induction j with
  | zero =>
    have : i = 0 := by omega
    subst this; exact subset_rfl
  | succ k ih =>
    by_cases hik : i ≤ k
    · exact (deltaGe_succ_subset H hu hcuts hne).trans (ih hik)
    · have : i = k + 1 := by omega
      subst this; exact subset_rfl

theorem deltaLevel_eq_sdiff (H : Hierarchy x₀ u₀ v₀ ε_η) {S u : Finset V} {m i : ℕ}
    (hi : i < m) :
    deltaLevel H u S i = deltaGe H u S m i \ deltaGe H u S m (i + 1) := by
  unfold deltaLevel deltaGe Hierarchy.cutAcross
  have hi1 : i + 1 ≤ m := by omega
  have hi0 : i ≤ m := by omega
  simp only [hi0, hi1, ↓reduceIte, ← ancCut_succ H S i]
  ext e
  simp only [mem_inter, mem_sdiff]
  tauto

/-- Every edge in `deltaGe H u S m m` is incident to `{u₀, v₀}`, hence bad (`¬ IsGoodEdge`). -/
theorem deltaGe_top_subset_cutUpBad (H : Hierarchy x₀ u₀ v₀ ε_η) (μ : Finset (Sym2 V) → ℝ)
    {S u : Finset V} {m : ℕ} (hS : S ∈ H.cuts) (hu : u ∈ H.children S)
    (hroot : ancCut H S m = H.root)
    (hcuts : ∀ k ≤ m, ancCut H S k ∈ H.cuts) (hne : ∀ k < m, ancCut H S k ≠ H.root) :
    deltaGe H u S m m ⊆ cutUpBad H μ u := by
  classical
  intro g hg
  have hg_up : g ∈ H.cutUp u := by
    rw [← deltaGe_zero H (m := m) hS hu]
    exact deltaGe_antitone H hu hcuts hne (Nat.zero_le m) hg
  refine mem_filter.mpr ⟨hg_up, ?_⟩
  simp only [deltaGe, le_refl, ↓reduceIte, hroot] at hg
  have hg_root : g ∈ cut H.E H.root := (mem_inter.mp hg).2
  intro hgood
  have hint : H.IsInternalEdge g := by
    rcases hgood with hb | ⟨ht, _⟩
    · exact hb.1
    · exact ht.1
  rcases H.isInternalEdge_iff.mp hint with ⟨_, hu₀, hv₀⟩
  induction g using Sym2.ind with
  | _ a b =>
    rcases (mem_cut.mp hg_root).2 with ⟨_, hnb⟩ | ⟨_, hna⟩
    · simp only [Hierarchy.root, mem_sdiff, mem_univ, true_and, mem_insert, mem_singleton,
        not_or] at hnb
      exact hnb ⟨fun h => hu₀ (h ▸ Sym2.mem_mk_right a b),
        fun h => hv₀ (h ▸ Sym2.mem_mk_right a b)⟩
    · simp only [Hierarchy.root, mem_sdiff, mem_univ, true_and, mem_insert, mem_singleton,
        not_or] at hna
      exact hna ⟨fun h => hu₀ (h ▸ Sym2.mem_mk_left a b),
        fun h => hv₀ (h ▸ Sym2.mem_mk_left a b)⟩

/-- Every edge in `deltaGe H u S m a \ deltaGe H u S m b` (with `a ≤ b ≤ m + 1`) that is NOT in
`deltaGe H u S m m` lies in `deltaLevel H u S i` for some `i` with `a ≤ i < min b m`. -/
theorem exists_deltaLevel_of_mem_sdiff (H : Hierarchy x₀ u₀ v₀ ε_η) {S u : Finset V}
    {m a b : ℕ} (hu : u ∈ H.children S)
    (hcuts : ∀ k ≤ m, ancCut H S k ∈ H.cuts) (hne : ∀ k < m, ancCut H S k ≠ H.root)
    {g : Sym2 V} (hg_in : g ∈ deltaGe H u S m a) (hg_out : g ∉ deltaGe H u S m b)
    (hg_not_root : g ∉ deltaGe H u S m m) :
    ∃ i, a ≤ i ∧ i < b ∧ i < m ∧ g ∈ deltaLevel H u S i := by
  classical
  have ha_le : a ≤ m := by
    by_contra h
    simp [deltaGe, h] at hg_in
  let cand := (Finset.range (m + 1)).filter fun i => a ≤ i ∧ g ∈ deltaGe H u S m i
  have hcand_ne : cand.Nonempty :=
    ⟨a, mem_filter.mpr ⟨mem_range.mpr (by omega), le_rfl, hg_in⟩⟩
  obtain ⟨i, hi_mem, hi_max⟩ := cand.exists_max_image id hcand_ne
  rcases mem_filter.mp hi_mem with ⟨hi_rng, hai, hgi⟩
  have hi_le : i ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hi_rng)
  have hi_lt_m : i < m := by
    by_contra hge
    have heq : i = m := by omega
    exact hg_not_root (heq ▸ hgi)
  have hi_lt_b : i < b := by
    by_contra hge
    have hbi : b ≤ i := by omega
    exact hg_out (deltaGe_antitone H hu hcuts hne hbi hgi)
  have hgi1 : g ∉ deltaGe H u S m (i + 1) := by
    intro hmem
    have h1 : i + 1 ∈ cand :=
      mem_filter.mpr ⟨mem_range.mpr (by omega), by omega, hmem⟩
    have hle := hi_max (i + 1) h1
    change i + 1 ≤ i at hle
    omega
  refine ⟨i, hai, hi_lt_b, hi_lt_m, ?_⟩
  rw [deltaLevel_eq_sdiff H hi_lt_m]
  exact mem_sdiff.mpr ⟨hgi, hgi1⟩

/-- Every edge `g ∈ deltaLevel H u S i` (for `i < m`) has `H.edgeParent g = ancCut H S (i + 1)`,
and connects `ancCut H S i` to some sibling `v' ∈ H.children (ancCut H S (i + 1)) \ {ancCut H S i}`. -/
theorem mem_topBundle_of_mem_deltaLevel (H : Hierarchy x₀ u₀ v₀ ε_η) {S u : Finset V} {m i : ℕ}
    (hcuts : ∀ k ≤ m, ancCut H S k ∈ H.cuts) (hne : ∀ k < m, ancCut H S k ≠ H.root)
    (hi : i < m) {g : Sym2 V} (hg : g ∈ deltaLevel H u S i) :
    H.IsInternalEdge g ∧ H.edgeParent g = ancCut H S (i + 1) ∧
    ∃ v' ∈ H.children (ancCut H S (i + 1)), v' ≠ ancCut H S i ∧
      g ∈ H.topBundle (ancCut H S i) v' := by
  have hg_acr : g ∈ H.cutAcross (ancCut H S i) := (mem_inter.mp hg).2
  have hSi_cut : ancCut H S i ∈ H.cuts := hcuts i (by omega)
  have hSi_ne : ancCut H S i ≠ H.root := hne i hi
  have hSi_sub : H.cutAcross (ancCut H S i) =
      (H.children (H.parent (ancCut H S i)) \ {ancCut H S i}).biUnion
        (fun v' => H.topBundle (ancCut H S i) v') :=
    hierarchy_cutAcross_eq_biUnion H hSi_cut hSi_ne
  rw [hSi_sub, ← ancCut_succ H S i, mem_biUnion] at hg_acr
  rcases hg_acr with ⟨v', hv', hgv'⟩
  rcases mem_sdiff.mp hv' with ⟨hv'C, hv'ne⟩
  have hne' : v' ≠ ancCut H S i := fun h => hv'ne (mem_singleton.mpr h)
  have ⟨hint, hpar⟩ := H.edgeParent_eq_of_mem_topBundle (hcuts (i + 1) (by omega))
    (ancCut_mem_children H hcuts hne hi) hv'C hne'.symm hgv'
  exact ⟨hint, hpar, v', hv'C, hne', hgv'⟩

end AncestorChain

/-! ### Discharging the concrete `paymentSetup H μ` top-event properties -/

section ConcreteTopDischarge

variable {V : Type} [Fintype V] [DecidableEq V]
variable {x₀ : Sym2 V → ℝ} {u₀ v₀ : V} {ε_η : ℝ}

/-- For any child `w` of `S'`, every edge in `cut H.E w` lies outside `edgesIn H.E u' ∪ edgesIn H.E v'`
for any children `u', v'` of `S'`. -/
private theorem cut_child_subset_sdiff_edgesIn (H : Hierarchy x₀ u₀ v₀ ε_η)
    {S' u' v' w : Finset V} (hu' : u' ∈ H.children S') (hv' : v' ∈ H.children S')
    (hw : w ∈ H.children S') :
    cut H.E w ⊆ H.E \ (edgesIn H.E u' ∪ edgesIn H.E v') := by
  have hdisj : ∀ z ∈ H.children S', Disjoint (cut H.E w) (edgesIn H.E z) := by
    intro z hz
    by_cases hzw : z = w
    · subst hzw
      exact disjoint_cut_edgesIn H.E z
    · rw [Finset.disjoint_left]
      intro e he_cut he_in
      induction e using Sym2.ind with
      | _ a b =>
        rcases mem_cut.mp he_cut with ⟨_, ⟨haw, _⟩ | ⟨hbw, _⟩⟩ <;>
        rcases mem_edgesIn.mp he_in with ⟨_, haz, hbz⟩
        · exact Finset.disjoint_left.mp (H.children_pairwiseDisjoint S' hz hw hzw) haz haw
        · exact Finset.disjoint_left.mp (H.children_pairwiseDisjoint S' hz hw hzw) hbz hbw
  exact subset_sdiff.mpr ⟨cut_subset H.E w,
    disjoint_union_right.mpr ⟨hdisj u' hu', hdisj v' hv'⟩⟩

/-- For any child `w` of `S'` distinct from `u'` and `v'`, `edgesIn H.E w` lies outside
`edgesIn H.E u' ∪ edgesIn H.E v'`. -/
private theorem edgesIn_child_subset_sdiff_edgesIn (H : Hierarchy x₀ u₀ v₀ ε_η)
    {S' u' v' w : Finset V} (hu' : u' ∈ H.children S') (hv' : v' ∈ H.children S')
    (hw : w ∈ H.children S') (hwu : w ≠ u') (hwv : w ≠ v') :
    edgesIn H.E w ⊆ H.E \ (edgesIn H.E u' ∪ edgesIn H.E v') := by
  have hdisj : ∀ z ∈ H.children S', w ≠ z → Disjoint (edgesIn H.E w) (edgesIn H.E z) := by
    intro z hz hne
    rw [Finset.disjoint_left]
    intro e hew hez
    induction e using Sym2.ind with
    | _ a b =>
      exact Finset.disjoint_left.mp (H.children_pairwiseDisjoint S' hw hz hne)
        (mem_edgesIn.mp hew).2.1 (mem_edgesIn.mp hez).2.1
  exact subset_sdiff.mpr ⟨edgesIn_subset H.E w,
    disjoint_union_right.mpr ⟨hdisj u' hu' hwu, hdisj v' hv' hwv⟩⟩

/-- The concrete top reduction event `topRedEvent (topHappy H μ) (case3Pair H μ) u' v'` splits as
`IsTreeOn H.E u' T ∧ IsTreeOn H.E v' T ∧ Q T` where `Q` depends only on edges outside
`edgesIn H.E u' ∪ edgesIn H.E v'`. -/
theorem topRedEvent_paymentSetup_tree_split (H : Hierarchy x₀ u₀ v₀ ε_η) {μ : Finset (Sym2 V) → ℝ}
    (hx₀ : IsHeldKarpFeasible x₀) (hε : ε_η ≤ epsOneOne)
    {S' u' v' : Finset V} (hS' : S' ∈ H.cuts) (hS'd : H.IsDegreeCut S')
    (hu' : u' ∈ H.children S') (hv' : v' ∈ H.children S') (_huv' : u' ≠ v')
    (hgood : IsGoodTopBundle H μ epsHalf u' v') :
    ∃ Q, (∀ T, topRedEvent (topHappy H μ) (case3Pair H μ) u' v' T ↔
        IsTreeOn H.E u' T ∧ IsTreeOn H.E v' T ∧ Q T) ∧
      DependsOn (randEventOfPred Q) (H.E \ (edgesIn H.E u' ∪ edgesIn H.E v')) := by
  set F := H.E \ (edgesIn H.E u' ∪ edgesIn H.E v')
  have hcut_u' : cut H.E u' ⊆ F := cut_child_subset_sdiff_edgesIn H hu' hv' hu'
  have hcut_v' : cut H.E v' ⊆ F := cut_child_subset_sdiff_edgesIn H hu' hv' hv'
  have htopHappy_case : ∃ Q, (∀ T, topHappy H μ u' v' T ↔
      IsTreeOn H.E u' T ∧ IsTreeOn H.E v' T ∧ Q T) ∧ DependsOn (randEventOfPred Q) F := by
    by_cases h211 : HasDegreePartition H u' ∧
        Is211Good H μ pConst (degPartition H u').1 (degPartition H u').2.1
          (degPartition H u').2.2 u' v'
    · set p := degPartition H u'
      have hBal := (degPartition_spec h211.1).toBalanced hx₀ (H.children_subset_cuts S' hu') hε
      refine ⟨fun T => (p.1 ∩ T).card = 1 ∧ (p.2.1 ∩ T).card = 1 ∧ (p.2.2 ∩ T).card = 0 ∧
          (cut H.E v' ∩ T).card = 2, fun T => ?_, ?_⟩
      · rw [topHappy_iff_is211Happy H μ hgood h211.1 h211.2]
        unfold Is211Happy
        tauto
      · exact dependsOn_randEventOfPred_and
          (dependsOn_mono (dependsOn_randEventOfPred_card p.1 (· = 1)) (hBal.A_subset.trans hcut_u'))
          (dependsOn_randEventOfPred_and
            (dependsOn_mono (dependsOn_randEventOfPred_card p.2.1 (· = 1)) (hBal.B_subset.trans hcut_u'))
            (dependsOn_randEventOfPred_and
              (dependsOn_mono (dependsOn_randEventOfPred_card p.2.2 (· = 0)) (hBal.C_subset.trans hcut_u'))
              (dependsOn_mono (dependsOn_randEventOfPred_card (cut H.E v') (· = 2)) hcut_v')))
    · refine ⟨fun T => (cut H.E u' ∩ T).card = 2 ∧ (cut H.E v' ∩ T).card = 2, fun T => ?_, ?_⟩
      · rw [topHappy_iff_isTwoTwoHappy H μ hgood h211]
        unfold IsTwoTwoHappy
        tauto
      · exact dependsOn_randEventOfPred_and
          (dependsOn_mono (dependsOn_randEventOfPred_card (cut H.E u') (· = 2)) hcut_u')
          (dependsOn_mono (dependsOn_randEventOfPred_card (cut H.E v') (· = 2)) hcut_v')
  cases hc : case3Pair H μ u' with
  | none =>
    rcases htopHappy_case with ⟨Q, hQ, hdep⟩
    exact ⟨Q, fun T => by simp [topRedEvent, hc, hQ T], hdep⟩
  | some q =>
    rcases q with ⟨v₁, v₂⟩
    by_cases hv12 : v' = v₁ ∨ v' = v₂
    · obtain ⟨_, _, _, hv₁, hv₁u, hv₂, hv₂u, hv₁₂, _, _, _, _, _⟩ := case3Pair_spec H μ hc
      have hpar : H.parent u' = S' := ((H.mem_children_iff hS').mp hu').2.2
      rw [hpar] at hv₁ hv₂
      have hcut_v₁ : cut H.E v₁ ⊆ F := cut_child_subset_sdiff_edgesIn H hu' hv' hv₁
      have hcut_v₂ : cut H.E v₂ ⊆ F := cut_child_subset_sdiff_edgesIn H hu' hv' hv₂
      have hdep_cuts : DependsOn (randEventOfPred (fun T =>
          (cut H.E v₁ ∩ T).card = 2 ∧ (cut H.E u' ∩ T).card = 2 ∧ (cut H.E v₂ ∩ T).card = 2)) F :=
        dependsOn_randEventOfPred_and
          (dependsOn_mono (dependsOn_randEventOfPred_card (cut H.E v₁) (· = 2)) hcut_v₁)
          (dependsOn_randEventOfPred_and
            (dependsOn_mono (dependsOn_randEventOfPred_card (cut H.E u') (· = 2)) hcut_u')
            (dependsOn_mono (dependsOn_randEventOfPred_card (cut H.E v₂) (· = 2)) hcut_v₂))
      rcases hv12 with rfl | rfl
      · refine ⟨fun T => IsTreeOn H.E v₂ T ∧ (cut H.E v' ∩ T).card = 2 ∧
            (cut H.E u' ∩ T).card = 2 ∧ (cut H.E v₂ ∩ T).card = 2, fun T => ?_, ?_⟩
        · rw [topRedEvent_case3_iff_is222Happy H μ hx₀ hS' hS'd hu' hc (Or.inl rfl) T]
          unfold Is222Happy
          tauto
        · exact dependsOn_randEventOfPred_and
            (dependsOn_mono (dependsOn_randEventOfPred_card (edgesIn H.E v₂) (· = v₂.card - 1))
              (edgesIn_child_subset_sdiff_edgesIn H hu' hv' hv₂ hv₂u hv₁₂.symm))
            hdep_cuts
      · refine ⟨fun T => IsTreeOn H.E v₁ T ∧ (cut H.E v₁ ∩ T).card = 2 ∧
            (cut H.E u' ∩ T).card = 2 ∧ (cut H.E v' ∩ T).card = 2, fun T => ?_, ?_⟩
        · rw [topRedEvent_case3_iff_is222Happy H μ hx₀ hS' hS'd hu' hc (Or.inr rfl) T]
          unfold Is222Happy
          tauto
        · exact dependsOn_randEventOfPred_and
            (dependsOn_mono (dependsOn_randEventOfPred_card (edgesIn H.E v₁) (· = v₁.card - 1))
              (edgesIn_child_subset_sdiff_edgesIn H hu' hv' hv₁ hv₁u hv₁₂))
            hdep_cuts
    · rcases htopHappy_case with ⟨Q, hQ, hdep⟩
      exact ⟨Q, fun T => by simp [topRedEvent, hc, hv12, hQ T], hdep⟩

/-- Whenever `u'` has a heavy proper descendant, any degree partition `(A, B, C)` of `δ(u')`
agrees with `degPartition H u'` up to swapping `A` and `B`, so `topHappy H μ u' v'` implies
`Is211Happy H A B C u' v'` for every 2-1-1 good top bundle `(u', v')`. -/
theorem topHappy_paymentSetup_imp_is211Happy (H : Hierarchy x₀ u₀ v₀ ε_η) {μ : Finset (Sym2 V) → ℝ}
    (hx₀ : IsHeldKarpFeasible x₀) (hε : ε_η ≤ epsOneOne / 100)
    {S' u' v' : Finset V} (hu' : u' ∈ H.children S')
    (hgood : IsGoodTopBundle H μ epsHalf u' v')
    {A B C : Finset (Sym2 V)} (hP : IsDegreePartition H epsOneOne u' A B C)
    (hheavy : ∃ w, IsHeavyDescendant H epsOneOne u' w)
    (h211 : Is211Good H μ pConst A B C u' v')
    {T : Finset (Sym2 V)} (htop : topHappy H μ u' v' T) :
    Is211Happy H A B C u' v' T := by
  rcases hheavy with ⟨w, hw⟩
  have hdp : HasDegreePartition H u' := (hasDegreePartition_iff H u').mpr ⟨A, B, C, hP⟩
  have hP_can := degPartition_spec hdp
  have hsmall : 3 * epsOneOne + ε_η < 1 := by rw [epsOneOne_eq] at hε ⊢; linarith
  have huniq := isDegreePartition_unique_of_isHeavyDescendant H hx₀
    (H.children_subset_cuts S' hu') hw hsmall hP hP_can
  rcases huniq with ⟨hA, hB, hC⟩ | ⟨hA, hB, hC⟩
  · rw [hA, hB, hC] at h211 ⊢
    exact (topHappy_iff_is211Happy H μ hgood hdp h211).mp htop
  · rw [hA, hB, hC] at h211 ⊢
    have h211' : Is211Good H μ pConst (degPartition H u').1 (degPartition H u').2.1
        (degPartition H u').2.2 u' v' :=
      (is211Good_comm_AB H μ pConst _ _ _ u' v').mp h211
    exact (is211Happy_comm_AB H _ _ _ u' v' T).mp
      ((topHappy_iff_is211Happy H μ hgood hdp h211').mp htop)

end ConcreteTopDischarge

end -- public section

end MetricTSP
