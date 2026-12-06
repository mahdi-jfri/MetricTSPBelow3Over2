module

public import MetricTSP.Payment.Valid
public import MetricTSP.Polygons.Statements

import MetricTSP.Payment.Basic
import MetricTSP.Hierarchy.Basic
import MetricTSP.Cuts.Basic
import MetricTSP.Cuts.NearMinCuts
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Proof of Theorem 4.33 (`thm:payment-main`) from Theorem 7.1 (`thm:expI`) (Section 7)

This file formalizes the proof of **Theorem 4.33** (`thm:payment-main`, `Theorem_4_33_Statement` in
`MetricTSP/Polygons/Statements.lean`) from **Theorem 7.1** (`thm:expI`, `Theorem_7_1_Statement`),
**Theorem 5.14** (`thm:badedges`, parameterized here as `Payment.BadEdgesSpec`), and **Lemma 2.7**
(`lem:shared-edges`, `lemma_2_7`), following `payment.tex:87–139`:

* `payment_part_i` (`payment.tex:97–100`): for every non-root `S ∈ ℋ` whose parent is a degree
  cut, `x(δ(S) ∩ E_g) ≥ 3 / 4`, using `Payment.BadEdgesSpecFor` and `lemma_2_7`.
* `payment_part_ii` (`payment.tex:109–110`): `s_e ≥ -x_e β` for `e ∈ E_g` and `s_e = 0` for
  `e ∈ E \ E_g` pointwise for every `T`.
* `payment_part_iii` (`payment.tex:112–118`): for every polygon cut `u` that is not left-happy
  (resp. not right-happy) and every `F ⊆ E→(u)` with `x(F) ≥ 1 - ε_η / 2`,
  `s(A) + s(F) + s^-(C) ≥ 0` (resp. with `B`) pointwise for every `T` in the support of `μ`.
* `payment_part_iv` (`payment.tex:121–125`): for every non-root `S ∈ ℋ` whose parent is a degree
  cut, if `δ(S)_T` is odd, then `s(δ(S)) ≥ 0` pointwise for every `T` in the support of `μ`
  (including the corner case `∑ m_{f,S} = 0`, where `δ↑(S) = ∅`; see `corrections/paper.md`,
  "Section 7, the definition of `I_{e,u}` when `x(δ↑(u)) = 0`").
* `payment_part_v` (`payment.tex:127–138`): for every `e ∈ E_g`, `E[s_e] ≤ -ε_P β x_e` from
  `Theorem_7_1_For` and the exact constant computation (`eq:epsP`).
* `theorem_4_33_of_setup`: per-instance deduction for a fixed `PaymentSetup`.
* `theorem_4_33_of_theorem_7_1`: `Theorem_7_1_Statement → Theorem_4_33_Statement`.
* `theorem_4_33_of_components`: instantiation on `paymentSetupOfComponents`.
-/

namespace MetricTSP

open Finset

public section

section Parts

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {x₀ : Sym2 V → ℝ} {u₀ v₀ : V} {ε_η β : ℝ}

/-! ### Part (i): `x(E_g ∩ δ(S)) ≥ 3 / 4` (`payment.tex:97–100`) -/

/-- Part (i) of Theorem 4.33 (`payment.tex:97–100`): for any non-root `S ∈ ℋ` whose parent `p(S)`
is a degree cut, `x(δ(S) ∩ E_g) ≥ 3 / 4`, proved from Theorem 5.14 (`Payment.BadEdgesSpecFor`)
and Lemma 2.7 (`lemma_2_7`). -/
theorem payment_part_i (H : Hierarchy x₀ u₀ v₀ ε_η) (μ : Finset (Sym2 V) → ℝ)
    (hx₀ : IsHeldKarpFeasible x₀) (hε : ε_η ≤ 1 / 10 ^ 10)
    (hbad : Payment.BadEdgesSpecFor H μ)
    {S : Finset V} (hS : S ∈ H.cuts) (hne : S ≠ H.root) (hPdeg : H.IsDegreeCut (H.parent S)) :
    (3 / 4 : ℝ) ≤ ∑ e ∈ cut H.E S ∩ goodEdges H μ epsHalf, x₀ e := by
  let P := H.parent S
  have hPC : P ∈ H.cuts := hPdeg.1
  have hS_child : S ∈ H.children P := (H.mem_children_iff hPC).mpr ⟨hS, hne, rfl⟩
  have hsub_cut : H.cutAcross S ∩ goodEdges H μ epsHalf ⊆ cut H.E S ∩ goodEdges H μ epsHalf :=
    inter_subset_inter_right (sdiff_subset : H.cutAcross S ⊆ cut H.E S)
  have hmono : ∑ e ∈ H.cutAcross S ∩ goodEdges H μ epsHalf, x₀ e ≤
      ∑ e ∈ cut H.E S ∩ goodEdges H μ epsHalf, x₀ e :=
    sum_le_sum_of_subset_of_nonneg hsub_cut fun e _ _ => hx₀.2.2.1 e
  refine le_trans ?_ hmono
  -- Helper: if a top bundle `(S, v)` is good, every edge in it lies in `goodEdges H μ epsHalf`.
  have hbundle_good : ∀ v ∈ H.children P \ {S}, IsGoodTopBundle H μ epsHalf S v →
      H.topBundle S v ⊆ goodEdges H μ epsHalf := by
    intro v hv hgv e he
    rcases mem_sdiff.mp hv with ⟨hvC, hvS⟩
    have hSv : S ≠ v := fun h => hvS (mem_singleton.mpr h.symm)
    have heE : e ∈ H.E := edgesBetween_subset H.E S v he
    exact (mem_goodEdges H μ epsHalf).mpr
      ⟨heE, (isGoodEdge_iff_of_mem_topBundle H μ epsHalf hPdeg hS_child hvC hSv he).mpr hgv⟩
  -- Split on `x(δ↑(S)) > 1/2 + 9 ε_{1/2}` vs `≤` (`payment.tex:99`).
  by_cases hup : 1 / 2 + 9 * epsHalf < H.bundleWeight (H.cutUp S)
  · -- Case 1: every edge in `δ→(S)` is good; use Lemma 2.7 (`lem:shared-edges`).
    have hall : H.cutAcross S ⊆ goodEdges H μ epsHalf := by
      rw [hierarchy_cutAcross_eq_biUnion H hS hne]
      refine biUnion_subset.mpr fun v hv => hbundle_good v hv ?_
      rcases mem_sdiff.mp hv with ⟨hvC, hvS⟩
      have hSv : S ≠ v := fun h => hvS (mem_singleton.mpr h.symm)
      by_contra hng
      have hle := (hbad P hPdeg).1 S hS_child v hvC hSv hng
      linarith only [hup, hle]
    rw [inter_eq_left.mpr hall]
    have h27 : 1 - ε_η / 2 ≤ ∑ e ∈ H.cutAcross S, x₀ e := by
      have hG := (lemma_2_7 (weightedGraphOfHeldKarp x₀ u₀ v₀ hx₀)
        (H.nonempty S hS) (H.ssubset_parent hS hne)
        (H.u₀_not_mem P hPC) (H.v₀_not_mem P hPC)
        (H.nearMinCut S hS) (H.nearMinCut P hPC)).2.2
      exact hG
    linarith only [hε, h27]
  · -- Case 2: `x(δ↑(S)) ≤ 1/2 + 9 ε_{1/2}`, so `x(δ→(S)) ≥ 3/2 - 9 ε_{1/2}` and at most one
    -- bad half-edge bundle lies in `δ→(S)`.
    have hup_le : ∑ e ∈ H.cutUp S, x₀ e ≤ 1 / 2 + 9 * epsHalf := not_lt.mp hup
    have hcut_sum : ∑ e ∈ cut H.E S, x₀ e =
        ∑ e ∈ H.cutUp S, x₀ e + ∑ e ∈ H.cutAcross S, x₀ e := by
      rw [← sum_union (H.disjoint_cutUp_cutAcross S), ← H.cut_eq_cutUp_union_cutAcross S]
    have hcut_ge2 : 2 ≤ ∑ e ∈ cut H.E S, x₀ e := H.two_le_cut_of_isHeldKarpFeasible hx₀ hS
    have hacross_ge : 3 / 2 - 9 * epsHalf ≤ ∑ e ∈ H.cutAcross S, x₀ e := by
      linarith only [hcut_sum, hcut_ge2, hup_le]
    by_cases hex : ∃ v ∈ H.children P \ {S}, IsBadTopBundle H μ epsHalf S v
    · rcases hex with ⟨v₁, hv₁, hv₁_bad⟩
      rcases mem_sdiff.mp hv₁ with ⟨hv₁C, hv₁S⟩
      have hSv₁ : S ≠ v₁ := fun h => hv₁S (mem_singleton.mpr h.symm)
      have hbadP := hbad P hPdeg
      -- The bad bundle `(S, v₁)` is a half edge, so its weight is at most `1 / 2 + epsHalf`.
      have hv₁_le : ∑ e ∈ H.topBundle S v₁, x₀ e ≤ 1 / 2 + epsHalf := by
        have hhalf : IsHalfEdge H epsHalf S v₁ :=
          ((isBadTopBundle_iff H μ epsHalf S v₁).mp hv₁_bad).1
        have hle := (abs_le.mp hhalf).2
        change (∑ e ∈ H.topBundle S v₁, x₀ e) - 1 / 2 ≤ epsHalf at hle
        linarith only [hle]
      -- Every edge in `δ→(S) \ H.topBundle S v₁` belongs to a good bundle `(S, w)` (`w ≠ v₁`).
      have hrest_good : H.cutAcross S \ H.topBundle S v₁ ⊆
          H.cutAcross S ∩ goodEdges H μ epsHalf := by
        intro e he
        rcases mem_sdiff.mp he with ⟨heA, henot⟩
        refine mem_inter.mpr ⟨heA, ?_⟩
        rw [hierarchy_cutAcross_eq_biUnion H hS hne] at heA
        rcases mem_biUnion.mp heA with ⟨w, hw, hew⟩
        have hwne : w ≠ v₁ := fun h => henot (h ▸ hew)
        rcases mem_sdiff.mp hw with ⟨hwC, hwS⟩
        have hSw : S ≠ w := fun h => hwS (mem_singleton.mpr h.symm)
        have hwg : IsGoodTopBundle H μ epsHalf S w := by
          by_contra hwb
          exact hwne (hbadP.2 S hS_child v₁ hv₁C w hwC hSv₁ hSw hv₁_bad hwb).symm
        exact hbundle_good w hw hwg hew
      have hv₁_sub : H.topBundle S v₁ ⊆ H.cutAcross S := by
        rw [hierarchy_cutAcross_eq_biUnion H hS hne]
        exact subset_biUnion_of_mem (fun v => H.topBundle S v) hv₁
      have hdiff_sum : ∑ e ∈ H.cutAcross S \ H.topBundle S v₁, x₀ e =
          ∑ e ∈ H.cutAcross S, x₀ e - ∑ e ∈ H.topBundle S v₁, x₀ e := by
        have hadd := sum_sdiff hv₁_sub (f := x₀)
        linarith only [hadd]
      have hle_inter : ∑ e ∈ H.cutAcross S \ H.topBundle S v₁, x₀ e ≤
          ∑ e ∈ H.cutAcross S ∩ goodEdges H μ epsHalf, x₀ e :=
        sum_le_sum_of_subset_of_nonneg hrest_good fun e _ _ => hx₀.2.2.1 e
      have h34 := three_fourths_le_one_sub_ten_epsHalf
      linarith only [hacross_ge, hv₁_le, hdiff_sum, hle_inter, h34]
    · -- No bad top bundle in `δ→(S)`: every edge in `δ→(S)` is good.
      have hno : ∀ v ∈ H.children P \ {S}, ¬ IsBadTopBundle H μ epsHalf S v :=
        fun v hv hb => hex ⟨v, hv, hb⟩
      have hall : H.cutAcross S ⊆ goodEdges H μ epsHalf := by
        rw [hierarchy_cutAcross_eq_biUnion H hS hne]
        refine biUnion_subset.mpr fun v hv => hbundle_good v hv ?_
        have hnb := hno v hv
        unfold IsBadTopBundle at hnb
        exact not_not.mp hnb
      rw [inter_eq_left.mpr hall]
      have h34 := three_fourths_le_one_sub_ten_epsHalf
      have heps := epsHalf_pos
      linarith only [hacross_ge, h34, heps]

/-! ### Part (ii): `s_e ≥ -x_e β` on `E_g` and `s_e = 0` on `E \ E_g` (`payment.tex:109–110`) -/

/-- Part (ii) of Theorem 4.33 (`payment.tex:109–110`): for every `T`, `s_e(T) ≥ -x_e β` on `E_g`
and `s_e(T) = 0` on `E \ E_g`. -/
theorem payment_part_ii (H : Hierarchy x₀ u₀ v₀ ε_η) (μ : Finset (Sym2 V) → ℝ)
    (hx₀ : IsHeldKarpFeasible x₀) (hβ : 0 < β) {setup : PaymentSetup V}
    (hvalid : IsValidPaymentSetup H μ setup) (T : Finset (Sym2 V)) :
    (∀ e ∈ goodEdges H μ epsHalf, -(x₀ e * β) ≤ slack H μ β setup T e) ∧
    (∀ e ∈ H.E \ goodEdges H μ epsHalf, slack H μ β setup T e = 0) := by
  refine ⟨fun e _ => ?_, fun e he => ?_⟩
  · have h1 := neg_reduction_le_slack H μ hx₀ hβ.le hvalid T e
    have h2 := reduction_le_beta_mul_x H μ hx₀ hβ.le hvalid T e
    linarith
  · rcases mem_sdiff.mp he with ⟨heE, hng⟩
    have hnot : ¬ IsGoodEdge H μ epsHalf e := fun hg =>
      hng ((mem_goodEdges H μ epsHalf).mpr ⟨heE, hg⟩)
    exact slack_of_not_isGoodEdge H μ β setup T hnot

/-! ### Part (iii): Polygon cuts (`payment.tex:112–118`) -/

/-- Part (iii) of Theorem 4.33 (`payment.tex:112–118`): for every `T` in the support of `μ`, every
polygon cut `u ∈ ℋ` with partition `A, B, C`, and every `F ⊆ E→(u)` with `x(F) ≥ 1 - ε_η / 2`,
- if `u` is not left-happy, then `s(A) + s(F) + s^-(C) ≥ 0`;
- if `u` is not right-happy, then `s(B) + s(F) + s^-(C) ≥ 0`. -/
theorem payment_part_iii (H : Hierarchy x₀ u₀ v₀ ε_η) (μ : Finset (Sym2 V) → ℝ)
    (hx₀ : IsHeldKarpFeasible x₀) (hε : ε_η ≤ 1 / 10 ^ 10) (hβ : 0 < β)
    {setup : PaymentSetup V} (hvalid : IsValidPaymentSetup H μ setup)
    {T : Finset (Sym2 V)} (hμT : μ T ≠ 0)
    {u : Finset V} (hu : u ∈ H.polygonCuts)
    {F : Finset (Sym2 V)} (hF : F ⊆ H.edgesAcross u) (hFx : 1 - ε_η / 2 ≤ ∑ e ∈ F, x₀ e) :
    (¬ H.IsLeftHappy u T →
      0 ≤ ∑ e ∈ H.polyA u, slack H μ β setup T e + ∑ e ∈ F, slack H μ β setup T e +
        ∑ e ∈ H.polyC u, min (slack H μ β setup T e) 0) ∧
    (¬ H.IsRightHappy u T →
      0 ≤ ∑ e ∈ H.polyB u, slack H μ β setup T e + ∑ e ∈ F, slack H μ β setup T e +
        ∑ e ∈ H.polyC u, min (slack H μ β setup T e) 0) := by
  have hε0 : 0 ≤ ε_η := hierarchy_epsEta_nonneg H hx₀
  have hε1 : ε_η ≤ 1 := by linarith
  have hprod : 1 ≤ (1 + ε_η) * (1 - ε_η / 2) := one_le_one_add_mul_one_sub_half hε0 hε1
  have hI_nn : 0 ≤ increaseBot H μ β setup u T := increaseBot_nonneg H μ hx₀ hβ.le hvalid u T
  -- Common bound on `s^-(C) ≥ -r(C)`.
  have hC_ge : -reductionSum H μ β setup T (H.polyC u) ≤
      ∑ e ∈ H.polyC u, min (slack H μ β setup T e) 0 := by
    unfold reductionSum
    rw [← sum_neg_distrib]
    refine sum_le_sum fun e _ => ?_
    exact le_min (neg_reduction_le_slack H μ hx₀ hβ.le hvalid T e)
      (neg_nonpos.mpr (reduction_nonneg H μ hx₀ hβ.le hvalid T e))
  -- Common formula for `s(F)` whenever `¬ H.IsHappy u T`.
  have hF_ge_of_not_happy : ¬ H.IsHappy u T →
      increaseBot H μ β setup u T * (1 - ε_η / 2) ≤ ∑ e ∈ F, slack H μ β setup T e := by
    intro hnh
    have hred0 : setup.redBot u T = 0 := by
      by_contra hne
      exact hnh (hvalid.redBot_happy u hu T hμT hne)
    have hFeq : ∑ e ∈ F, slack H μ β setup T e = increaseBot H μ β setup u T * ∑ e ∈ F, x₀ e := by
      rw [mul_sum]
      refine sum_congr rfl fun e he => ?_
      have heA : e ∈ H.edgesAcross u := hF he
      rcases mem_filter.mp heA with ⟨hint, hpar⟩
      have hb : H.IsBottomEdge e := ⟨hint, hpar.symm ▸ hu⟩
      rw [slack_of_isBottomEdge H μ β setup T hb,
          reduction_of_isBottomEdge H μ β setup T hb, hpar, hred0]
      ring
    rw [hFeq]
    exact mul_le_mul_of_nonneg_left hFx hI_nn
  constructor
  · intro hnotL
    have hnotH : ¬ H.IsHappy u T := fun hH => hnotL (H.isHappy_iff.mp hH).1
    have hA_ge : -reductionSum H μ β setup T (H.polyA u) ≤
        ∑ e ∈ H.polyA u, slack H μ β setup T e := by
      unfold reductionSum
      rw [← sum_neg_distrib]
      exact sum_le_sum fun e _ => neg_reduction_le_slack H μ hx₀ hβ.le hvalid T e
    have hI_ge : (1 + ε_η) * (reductionSum H μ β setup T (H.polyA u) +
        reductionSum H μ β setup T (H.polyC u)) ≤ increaseBot H μ β setup u T := by
      classical
      unfold increaseBot
      simp only [hnotL, hnotH, not_false_eq_true, ↓reduceIte]
      exact mul_le_mul_of_nonneg_left
        (add_le_add (le_max_left _ _) le_rfl) (by linarith)
    have hr_nn : 0 ≤ reductionSum H μ β setup T (H.polyA u) +
        reductionSum H μ β setup T (H.polyC u) :=
      add_nonneg (reductionSum_nonneg H μ hx₀ hβ.le hvalid T _)
        (reductionSum_nonneg H μ hx₀ hβ.le hvalid T _)
    have hF_ge : reductionSum H μ β setup T (H.polyA u) +
        reductionSum H μ β setup T (H.polyC u) ≤ ∑ e ∈ F, slack H μ β setup T e := by
      calc
        reductionSum H μ β setup T (H.polyA u) + reductionSum H μ β setup T (H.polyC u)
            = 1 * (reductionSum H μ β setup T (H.polyA u) +
                reductionSum H μ β setup T (H.polyC u)) := (one_mul _).symm
        _ ≤ (1 + ε_η) * (1 - ε_η / 2) * (reductionSum H μ β setup T (H.polyA u) +
                reductionSum H μ β setup T (H.polyC u)) :=
              mul_le_mul_of_nonneg_right hprod hr_nn
        _ = (1 + ε_η) * (reductionSum H μ β setup T (H.polyA u) +
                reductionSum H μ β setup T (H.polyC u)) * (1 - ε_η / 2) := by ring
        _ ≤ increaseBot H μ β setup u T * (1 - ε_η / 2) :=
              mul_le_mul_of_nonneg_right hI_ge (by linarith)
        _ ≤ ∑ e ∈ F, slack H μ β setup T e := hF_ge_of_not_happy hnotH
    linarith
  · intro hnotR
    have hnotH : ¬ H.IsHappy u T := fun hH => hnotR (H.isHappy_iff.mp hH).2
    have hB_ge : -reductionSum H μ β setup T (H.polyB u) ≤
        ∑ e ∈ H.polyB u, slack H μ β setup T e := by
      unfold reductionSum
      rw [← sum_neg_distrib]
      exact sum_le_sum fun e _ => neg_reduction_le_slack H μ hx₀ hβ.le hvalid T e
    have hI_ge : (1 + ε_η) * (reductionSum H μ β setup T (H.polyB u) +
        reductionSum H μ β setup T (H.polyC u)) ≤ increaseBot H μ β setup u T := by
      classical
      unfold increaseBot
      simp only [hnotR, hnotH, not_false_eq_true, ↓reduceIte]
      exact mul_le_mul_of_nonneg_left
        (add_le_add (le_max_right _ _) le_rfl) (by linarith)
    have hr_nn : 0 ≤ reductionSum H μ β setup T (H.polyB u) +
        reductionSum H μ β setup T (H.polyC u) :=
      add_nonneg (reductionSum_nonneg H μ hx₀ hβ.le hvalid T _)
        (reductionSum_nonneg H μ hx₀ hβ.le hvalid T _)
    have hF_ge : reductionSum H μ β setup T (H.polyB u) +
        reductionSum H μ β setup T (H.polyC u) ≤ ∑ e ∈ F, slack H μ β setup T e := by
      calc
        reductionSum H μ β setup T (H.polyB u) + reductionSum H μ β setup T (H.polyC u)
            = 1 * (reductionSum H μ β setup T (H.polyB u) +
                reductionSum H μ β setup T (H.polyC u)) := (one_mul _).symm
        _ ≤ (1 + ε_η) * (1 - ε_η / 2) * (reductionSum H μ β setup T (H.polyB u) +
                reductionSum H μ β setup T (H.polyC u)) :=
              mul_le_mul_of_nonneg_right hprod hr_nn
        _ = (1 + ε_η) * (reductionSum H μ β setup T (H.polyB u) +
                reductionSum H μ β setup T (H.polyC u)) * (1 - ε_η / 2) := by ring
        _ ≤ increaseBot H μ β setup u T * (1 - ε_η / 2) :=
              mul_le_mul_of_nonneg_right hI_ge (by linarith)
        _ ≤ ∑ e ∈ F, slack H μ β setup T e := hF_ge_of_not_happy hnotH
    linarith

/-! ### Part (iv): Odd cuts whose parent is a degree cut (`payment.tex:121–125`) -/

/-- Part (iv) of Theorem 4.33 (`payment.tex:121–125`): for every `T` in the support of `μ` and
every non-root cut `S ∈ ℋ` whose parent `p(S)` is a degree cut, if `δ(S)_T` is odd, then
`s(δ(S)) ≥ 0`. Also handles the degenerate case `matchDenom H setup S = 0` (where `δ↑(S) = ∅`;
see `corrections/paper.md`, "Section 7, the definition of `I_{e,u}` when `x(δ↑(u)) = 0`"). -/
theorem payment_part_iv (H : Hierarchy x₀ u₀ v₀ ε_η) (μ : Finset (Sym2 V) → ℝ)
    (hx₀ : IsHeldKarpFeasible x₀) (hβ : 0 < β)
    {setup : PaymentSetup V} (hvalid : IsValidPaymentSetup H μ setup)
    {T : Finset (Sym2 V)} (hμT : μ T ≠ 0)
    {S : Finset V} (hS : S ∈ H.cuts) (hne : S ≠ H.root) (hPdeg : H.IsDegreeCut (H.parent S))
    (hodd : Odd (cut H.E S ∩ T).card) :
    0 ≤ ∑ e ∈ cut H.E S, slack H μ β setup T e := by
  set P := H.parent S
  have hPC : P ∈ H.cuts := hPdeg.1
  have hS_child : S ∈ H.children P := (H.mem_children_iff hPC).mpr ⟨hS, hne, rfl⟩
  have hne2 : (cut H.E S ∩ T).card ≠ 2 := by
    rcases hodd with ⟨k, hk⟩; omega
  -- Split `δ(S) = δ↑(S) ⊔ δ→(S)`.
  have hcut_split : ∑ e ∈ cut H.E S, slack H μ β setup T e =
      ∑ g ∈ H.cutUp S, slack H μ β setup T g +
        ∑ e ∈ H.cutAcross S, slack H μ β setup T e := by
    rw [← sum_union (H.disjoint_cutUp_cutAcross S), ← H.cut_eq_cutUp_union_cutAcross S]
  rw [hcut_split]
  -- Lower bound on `δ↑(S)`: `s(δ↑(S)) ≥ -r(δ↑(S))`.
  have hup_ge : -reductionSum H μ β setup T (H.cutUp S) ≤
      ∑ g ∈ H.cutUp S, slack H μ β setup T g := by
    unfold reductionSum
    rw [← sum_neg_distrib]
    exact sum_le_sum fun g _ => neg_reduction_le_slack H μ hx₀ hβ.le hvalid T g
  -- Decompose `δ→(S)` into top edge bundles `H.topBundle S v` (`v ∈ 𝒜(P) \ {S}`).
  have hacross_eq : ∑ e ∈ H.cutAcross S, slack H μ β setup T e =
      ∑ v ∈ H.children P \ {S}, ∑ e ∈ H.topBundle S v, slack H μ β setup T e := by
    rw [hierarchy_cutAcross_eq_biUnion H hS hne,
        sum_biUnion (hierarchy_topBundle_pairwiseDisjoint H hS_child)]
  -- On each bundle `(S, v)`, `s(H.topBundle S v) ≥ I_{(S,v), S}`.
  have hbundle_ge : ∀ v ∈ H.children P \ {S},
      increaseTopEnd H μ β setup S v T ≤ ∑ e ∈ H.topBundle S v, slack H μ β setup T e := by
    intro v hv
    rcases mem_sdiff.mp hv with ⟨hvC, hvS⟩
    have hSv : S ≠ v := fun h => hvS (mem_singleton.mpr h.symm)
    by_cases hgood : IsGoodTopBundle H μ epsHalf S v
    · by_cases hbw : H.bundleWeight (H.topBundle S v) = 0
      · have hm0 : setup.matchAmt S v = 0 :=
          hvalid.matchAmt_empty_eq_zero P hPC hPdeg S hS_child v hvC hSv hbw
        have hI0 : increaseTopEnd H μ β setup S v T = 0 := by
          rw [increaseTopEnd_eq, hm0]; simp
        have hemp : H.topBundle S v = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro e he
          have hpos : 0 < x₀ e := hierarchy_x₀_pos_of_mem_E H hx₀ (edgesBetween_subset H.E S v he)
          have hle : x₀ e ≤ ∑ f ∈ H.topBundle S v, x₀ f :=
            single_le_sum (fun f _ => hx₀.2.2.1 f) he
          change ∑ f ∈ H.topBundle S v, x₀ f = 0 at hbw
          linarith
        rw [hI0, hemp, sum_empty]
      · -- Good, nonempty top bundle: since `δ(S)_T` is odd, `ℛ_{(S,v), S} = ℛ_{(S,v), v} = 0`.
        have hredSv : setup.redTop S v T = 0 := by
          by_contra hne0
          exact hne2 (hvalid.redTop_deg_two P hPC hPdeg S hS_child v hvC hSv hgood T hμT hne0).1
        have hredvS : setup.redTop v S T = 0 := by
          by_contra hne0
          exact hne2 (hvalid.redTop_deg_two P hPC hPdeg v hvC S hS_child hSv.symm
            ((isGoodTopBundle_comm H μ epsHalf S v).mp hgood) T hμT hne0).2
        have hsum_eq : ∑ e ∈ H.topBundle S v, slack H μ β setup T e =
            increaseTopBundle H μ β setup S v T := by
          have h1 : ∑ e ∈ H.topBundle S v, slack H μ β setup T e =
              ∑ e ∈ H.topBundle S v,
                increaseTopBundle H μ β setup S v T *
                  (x₀ e / H.bundleWeight (H.topBundle S v)) := by
            refine sum_congr rfl fun e he => ?_
            rw [slack_of_mem_topBundle_good H μ β setup T hPdeg hS_child hvC hSv hgood he,
                reduction_of_mem_topBundle_good H μ β setup T hPdeg hS_child hvC hSv hgood he,
                hredSv, hredvS]
            ring
          rw [h1, ← mul_sum, ← sum_div]
          change increaseTopBundle H μ β setup S v T *
            (H.bundleWeight (H.topBundle S v) / H.bundleWeight (H.topBundle S v)) = _
          rw [div_self hbw, mul_one]
        rw [hsum_eq]
        unfold increaseTopBundle
        linarith [increaseTopEnd_nonneg H μ hx₀ hβ.le hvalid hPdeg hvC hS_child hSv.symm T]
    · -- Bad top bundle: `m_{(S,v), S} = 0` and every edge in the bundle has `s_e = 0`.
      have hm0 : setup.matchAmt S v = 0 :=
        hvalid.matchAmt_bad_eq_zero P hPC hPdeg S hS_child v hvC hSv hgood
      have hI0 : increaseTopEnd H μ β setup S v T = 0 := by
        rw [increaseTopEnd_eq, hm0]; simp
      have hs0 : ∑ e ∈ H.topBundle S v, slack H μ β setup T e = 0 := by
        refine sum_eq_zero fun e he => ?_
        have hng : ¬ IsGoodEdge H μ epsHalf e := by
          rw [isGoodEdge_iff_of_mem_topBundle H μ epsHalf hPdeg hS_child hvC hSv he]
          exact hgood
        exact slack_of_not_isGoodEdge H μ β setup T hng
      rw [hI0, hs0]
  have hacross_ge : ∑ v ∈ H.children P \ {S}, increaseTopEnd H μ β setup S v T ≤
      ∑ e ∈ H.cutAcross S, slack H μ β setup T e := by
    rw [hacross_eq]
    exact sum_le_sum hbundle_ge
  -- Evaluate `∑_{v ∈ 𝒜(P) \ {S}} I_{(S,v), S}` (handling `matchDenom H setup S = 0`).
  by_cases hden : matchDenom H setup S = 0
  · have hup0 : H.bundleWeight (H.cutUp S) = 0 :=
      hvalid.matchDenom_eq_zero_imp P hPC hPdeg S hS_child hden
    have hemp_up : H.cutUp S = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro g hg
      have hgE : g ∈ H.E := cut_subset H.E S (mem_inter.mp hg).1
      have hpos : 0 < x₀ g := hierarchy_x₀_pos_of_mem_E H hx₀ hgE
      have hle : x₀ g ≤ ∑ f ∈ H.cutUp S, x₀ f := single_le_sum (fun f _ => hx₀.2.2.1 f) hg
      change ∑ f ∈ H.cutUp S, x₀ f = 0 at hup0
      linarith
    have hr0 : reductionSum H μ β setup T (H.cutUp S) = 0 := by
      simp [reductionSum, hemp_up]
    have hI_sum0 : ∑ v ∈ H.children P \ {S}, increaseTopEnd H μ β setup S v T = 0 := by
      refine sum_eq_zero fun v _ => ?_
      rw [increaseTopEnd_eq, hden]; simp
    linarith
  · have hI_sum_eq : ∑ v ∈ H.children P \ {S}, increaseTopEnd H μ β setup S v T =
        reductionSum H μ β setup T (H.cutUp S) := by
      have h1 : ∑ v ∈ H.children P \ {S}, increaseTopEnd H μ β setup S v T =
          ∑ v ∈ H.children P \ {S},
            reductionSum H μ β setup T (H.cutUp S) *
              (setup.matchAmt S v / matchDenom H setup S) := by
        refine sum_congr rfl fun v _ => ?_
        rw [increaseTopEnd_eq]
        simp only [hodd, ↓reduceIte]
      rw [h1, ← mul_sum, ← sum_div]
      change reductionSum H μ β setup T (H.cutUp S) *
        (matchDenom H setup S / matchDenom H setup S) = _
      rw [div_self hden, mul_one]
    linarith

/-! ### Part (v): `E[s_e] ≤ -ε_P β x_e` for every `e ∈ E_g` (`payment.tex:127–138`) -/

private theorem expect_add_pay {ι : Type*} [Fintype ι] (μ f g : Finset ι → ℝ) :
    expect μ (fun T => f T + g T) = expect μ f + expect μ g := by
  unfold expect
  rw [← sum_add_distrib]
  exact sum_congr rfl fun T _ => by ring

private theorem expect_neg_pay {ι : Type*} [Fintype ι] (μ f : Finset ι → ℝ) :
    expect μ (fun T => -f T) = -expect μ f := by
  unfold expect
  rw [← sum_neg_distrib]
  exact sum_congr rfl fun T _ => by ring

private theorem expect_mul_const_pay {ι : Type*} [Fintype ι] (μ f : Finset ι → ℝ) (c : ℝ) :
    expect μ (fun T => f T * c) = expect μ f * c := by
  unfold expect
  rw [sum_mul]
  exact sum_congr rfl fun T _ => by ring

private theorem expect_const_mul_pay {ι : Type*} [Fintype ι] (μ f : Finset ι → ℝ) (c : ℝ) :
    expect μ (fun T => c * f T) = c * expect μ f := by
  unfold expect
  rw [mul_sum]
  exact sum_congr rfl fun T _ => by ring

/-- Part (v) of Theorem 4.33 (`payment.tex:127–138`): for every good edge `e ∈ E_g`,
`E[s_e] ≤ -ε_P β x_e`, proved from `Theorem_7_1_For` and the exact constant computation
(`eq:epsP`). -/
theorem payment_part_v (H : Hierarchy x₀ u₀ v₀ ε_η) (μ : Finset (Sym2 V) → ℝ)
    (hx₀ : IsHeldKarpFeasible x₀) (hβ : 0 < β)
    {setup : PaymentSetup V} (hvalid : IsValidPaymentSetup H μ setup)
    (h71 : Theorem_7_1_For H μ β setup)
    {e : Sym2 V} (he : e ∈ goodEdges H μ epsHalf) :
    expect μ (fun T => slack H μ β setup T e) ≤ -(epsP * β * x₀ e) := by
  rcases (mem_goodEdges H μ epsHalf).mp he with ⟨heE, hb | ⟨htop, u, hu, v, hv, huv, heB, hgood⟩⟩
  · -- Case 1: bottom edge `e` with `S = p(e) ∈ H.polygonCuts` (`payment.tex:129–130`).
    set S := H.edgeParent e
    have hS : S ∈ H.polygonCuts := hb.2
    have hfn : (fun T => slack H μ β setup T e) =
        fun T => -(β * x₀ e * setup.redBot S T) + increaseBot H μ β setup S T * x₀ e := by
      ext T
      rw [slack_of_isBottomEdge H μ β setup T hb, reduction_of_isBottomEdge H μ β setup T hb]
    rw [hfn, expect_add_pay, expect_neg_pay, expect_const_mul_pay, expect_mul_const_pay]
    have hprob : expect μ (setup.redBot S) = pConst := hvalid.redBot_prob S hS
    have hI : expect μ (increaseBot H μ β setup S) ≤ (99994 / 100000 : ℝ) * β * pConst :=
      h71.2 S hS
    have hx : 0 ≤ x₀ e := hx₀.2.2.1 e
    have hslack := epsP_le_bottom_slack
    rw [hprob]
    calc
      -(β * x₀ e * pConst) + expect μ (increaseBot H μ β setup S) * x₀ e
          ≤ -(β * x₀ e * pConst) + ((99994 / 100000 : ℝ) * β * pConst) * x₀ e :=
            add_le_add le_rfl (mul_le_mul_of_nonneg_right hI hx)
      _ = -(((6 / 100000 : ℝ) * pConst) * (β * x₀ e)) := by ring
      _ ≤ -(epsP * (β * x₀ e)) :=
            neg_le_neg (mul_le_mul_of_nonneg_right hslack (mul_nonneg hβ.le hx))
      _ = -(epsP * β * x₀ e) := by ring
  · -- Case 2: good top edge `e ∈ H.topBundle u v` with `S = p(e)` a degree cut
    -- (`payment.tex:127–128`).
    set S := H.edgeParent e
    have hSdeg : H.IsDegreeCut S := htop.2
    have hSC : S ∈ H.cuts := hSdeg.1
    have hfn : (fun T => slack H μ β setup T e) =
        fun T => -((1 / 2) * tau β * x₀ e * (setup.redTop u v T + setup.redTop v u T)) +
          increaseTopBundle H μ β setup u v T * (x₀ e / H.bundleWeight (H.topBundle u v)) := by
      ext T
      rw [slack_of_mem_topBundle_good H μ β setup T hSdeg hu hv huv hgood heB,
          reduction_of_mem_topBundle_good H μ β setup T hSdeg hu hv huv hgood heB]
    rw [hfn, expect_add_pay, expect_neg_pay, expect_const_mul_pay, expect_add_pay,
        expect_mul_const_pay]
    have hpu : expect μ (setup.redTop u v) = pConst :=
      hvalid.redTop_prob S hSC hSdeg u hu v hv huv hgood
    have hpv : expect μ (setup.redTop v u) = pConst :=
      hvalid.redTop_prob S hSC hSdeg v hv u hu huv.symm
        ((isGoodTopBundle_comm H μ epsHalf u v).mp hgood)
    have hI : expect μ (increaseTopBundle H μ β setup u v) ≤
        (1 - epsOneOne / 6) * pConst * tau β * H.bundleWeight (H.topBundle u v) :=
      h71.1 S hSC hSdeg u hu v hv huv hgood
    have hx_pos : 0 < x₀ e := hierarchy_x₀_pos_of_mem_E H hx₀ heE
    have hbw_pos : 0 < H.bundleWeight (H.topBundle u v) :=
      lt_of_lt_of_le hx_pos (single_le_sum (fun f _ => hx₀.2.2.1 f) heB)
    have hfrac_nn : 0 ≤ x₀ e / H.bundleWeight (H.topBundle u v) :=
      div_nonneg hx_pos.le hbw_pos.le
    rw [hpu, hpv]
    calc
      -((1 / 2) * tau β * x₀ e * (pConst + pConst)) +
          expect μ (increaseTopBundle H μ β setup u v) *
            (x₀ e / H.bundleWeight (H.topBundle u v))
          ≤ -((1 / 2) * tau β * x₀ e * (pConst + pConst)) +
              ((1 - epsOneOne / 6) * pConst * tau β * H.bundleWeight (H.topBundle u v)) *
                (x₀ e / H.bundleWeight (H.topBundle u v)) :=
            add_le_add le_rfl (mul_le_mul_of_nonneg_right hI hfrac_nn)
      _ = -(((epsOneOne / 6) * pConst * tau β) * x₀ e) := by
            field_simp [hbw_pos.ne']
            ring
      _ = -(epsPExact * (β * x₀ e)) := by
            rw [top_decrease_coeff β]
            ring
      _ ≤ -(epsP * (β * x₀ e)) :=
            neg_le_neg (mul_le_mul_of_nonneg_right epsP_le_epsPExact
              (mul_nonneg hβ.le hx_pos.le))
      _ = -(epsP * β * x₀ e) := by ring

end Parts

/-! ### Assembling Theorem 4.33 (`thm:payment-main`) -/

section Assembly

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {x₀ : Sym2 V → ℝ} {u₀ v₀ : V} {ε_η β : ℝ}

/-- Per-instance proof of **Theorem 4.33** (`thm:payment-main`, `payment.tex:87–139`) for a given
hierarchy `H`, distribution `μ`, parameter `β > 0`, and payment setup `setup` satisfying
`IsValidPaymentSetup H μ setup` and `Theorem_7_1_For H μ β setup`, assuming Theorem 5.14
(`Payment.BadEdgesSpecFor H μ`). -/
theorem theorem_4_33_of_setup (H : Hierarchy x₀ u₀ v₀ ε_η) (μ : Finset (Sym2 V) → ℝ)
    (hx₀ : IsHeldKarpFeasible x₀) (hε : ε_η ≤ 1 / 10 ^ 10) (hβ : 0 < β)
    (hbad : Payment.BadEdgesSpecFor H μ)
    {setup : PaymentSetup V} (hvalid : IsValidPaymentSetup H μ setup)
    (h71 : Theorem_7_1_For H μ β setup) :
    let Eg := goodEdges H μ epsHalf
    let s := slack H μ β setup
    Eg ⊆ H.E \ cut H.E {u₀, v₀} ∧
    (∀ e, H.IsBottomEdge e → e ∈ Eg) ∧
    (∀ S ∈ H.cuts, S ≠ H.root → H.IsDegreeCut (H.parent S) →
      (3 / 4 : ℝ) ≤ ∑ e ∈ cut H.E S ∩ Eg, x₀ e) ∧
    (∀ T, μ T ≠ 0 → ∀ e ∈ Eg, -(x₀ e * β) ≤ s T e) ∧
    (∀ T, μ T ≠ 0 → ∀ e ∈ H.E \ Eg, s T e = 0) ∧
    (∀ T, μ T ≠ 0 → ∀ u ∈ H.polygonCuts, ∀ F ⊆ H.edgesAcross u,
      (1 : ℝ) - ε_η / 2 ≤ ∑ e ∈ F, x₀ e →
      (¬ H.IsLeftHappy u T →
        0 ≤ ∑ e ∈ H.polyA u, s T e + ∑ e ∈ F, s T e + ∑ e ∈ H.polyC u, min (s T e) 0) ∧
      (¬ H.IsRightHappy u T →
        0 ≤ ∑ e ∈ H.polyB u, s T e + ∑ e ∈ F, s T e + ∑ e ∈ H.polyC u, min (s T e) 0)) ∧
    (∀ T, μ T ≠ 0 → ∀ S ∈ H.cuts, S ≠ H.root → H.IsDegreeCut (H.parent S) →
      Odd (cut H.E S ∩ T).card → 0 ≤ ∑ e ∈ cut H.E S, s T e) ∧
    (∀ e ∈ Eg, expect μ (fun T => s T e) ≤ -(epsP * β * x₀ e)) := by
  refine ⟨goodEdges_subset_internal H μ epsHalf,
    fun e hb => (mem_goodEdges H μ epsHalf).mpr ⟨(mem_sdiff.mp hb.1).1, Or.inl hb⟩,
    fun S hS hne hPdeg => payment_part_i H μ hx₀ hε hbad hS hne hPdeg,
    fun T _ => (payment_part_ii H μ hx₀ hβ hvalid T).1,
    fun T _ => (payment_part_ii H μ hx₀ hβ hvalid T).2,
    fun T hμT u hu F hF hFx => payment_part_iii H μ hx₀ hε hβ hvalid hμT hu hF hFx,
    fun T hμT S hS hne hPdeg hodd => payment_part_iv H μ hx₀ hβ hvalid hμT hS hne hPdeg hodd,
    fun e he => payment_part_v H μ hx₀ hβ hvalid h71 he⟩

/-- **Main Theorem of Section 7 setup**: **Theorem 4.33** (`thm:payment-main`,
`Theorem_4_33_Statement`) follows from **Theorem 7.1** (`thm:expI`, `Theorem_7_1_Statement` for
the concrete setup `paymentSetup`), following `payment.tex:87–139`.

All Section 5.2 bottom-edge conditions (Corollary 5.9 (i)), Section 5.3 bad-edge conditions
(Theorem 5.14, `badEdgesSpecFor_of_theorem_5_14`), Section 6 matching conditions (Lemma 6.2), and
Section 5.3–5.4 top-happy validity conditions (`isValidPaymentSetup_paymentSetup`) are discharged
directly, leaving only `Theorem_7_1_Statement`. -/
theorem theorem_4_33_of_theorem_7_1 (h71 : Theorem_7_1_Statement) :
    Theorem_4_33_Statement := by
  intro V _ _ x₀ u₀ v₀ ε_η β H μ hx₀ huv he0 hε hβ hμ
  have hbad : Payment.BadEdgesSpecFor H μ := badEdgesSpecFor_of_theorem_5_14 H hx₀ hμ hε
  have hvalid : IsValidPaymentSetup H μ (paymentSetup H μ) :=
    isValidPaymentSetup_paymentSetup H hx₀ hμ hε
  have h71_for : Theorem_7_1_For H μ β (paymentSetup H μ) :=
    h71 V x₀ u₀ v₀ ε_η β H μ hx₀ huv he0 hε hβ hμ
  exact ⟨goodEdges H μ epsHalf, slack H μ β (paymentSetup H μ),
    theorem_4_33_of_setup H μ hx₀ hε hβ hbad hvalid h71_for⟩

/-- Component-level instantiation of Theorem 4.33 (`payment.tex:26–139`): given max-flow events
`maxFlowEvt` (Definition 5.8 / Corollary 5.9 (i)), top happy events `happyTop` with optional
Case-3 shared pairs `case3Pair` (Definitions 5.13, 5.19, 5.26 and Theorem 5.28), matching amounts
`matchAmt` with positive factors `F, Z > 0` (Lemma 6.2), Theorem 5.14 (`Payment.BadEdgesSpecFor`),
and Theorem 7.1 (`Theorem_7_1_For`) on the resulting `paymentSetupOfComponents`, the conclusions
of Theorem 4.33 hold for `E_g = goodEdges H μ epsHalf` and `s = slack H μ β setup`. -/
theorem theorem_4_33_of_components (H : Hierarchy x₀ u₀ v₀ ε_η) (μ : Finset (Sym2 V) → ℝ)
    (hx₀ : IsHeldKarpFeasible x₀) (hε : ε_η ≤ 1 / 10 ^ 10) (hβ : 0 < β)
    (hbad : Payment.BadEdgesSpecFor H μ)
    (maxFlowEvt : Finset V → Finset (Sym2 V) → ℝ)
    (happyTop : Finset V → Finset V → Finset (Sym2 V) → Prop)
    (case3Pair : Finset V → Option (Finset V × Finset V))
    (matchAmt : Finset V → Finset V → ℝ)
    (F Z : Finset V → ℝ)
    (hmf_rand : ∀ S ∈ H.polygonCuts, IsRandEvent (maxFlowEvt S))
    (hmf_prob : ∀ S ∈ H.polygonCuts, pConst ≤ randProb μ (maxFlowEvt S))
    (hmf_happy : ∀ S ∈ H.polygonCuts, ∀ T, μ T ≠ 0 → maxFlowEvt S T ≠ 0 → H.IsHappy S T)
    (htop_prob : ∀ S ∈ H.cuts, H.IsDegreeCut S →
      ∀ u ∈ H.children S, ∀ v ∈ H.children S, u ≠ v →
        IsGoodTopBundle H μ epsHalf u v →
        pConst ≤ prob μ (topRedEvent happyTop case3Pair u v))
    (htop_deg : ∀ S ∈ H.cuts, H.IsDegreeCut S →
      ∀ u ∈ H.children S, ∀ v ∈ H.children S, u ≠ v →
        IsGoodTopBundle H μ epsHalf u v →
        ∀ T, μ T ≠ 0 → happyTop u v T →
          (cut H.E u ∩ T).card = 2 ∧ (cut H.E v ∩ T).card = 2)
    (hF_pos : ∀ S ∈ H.cuts, H.IsDegreeCut S → ∀ u ∈ H.children S, 0 < F u)
    (hZ_pos : ∀ S ∈ H.cuts, H.IsDegreeCut S → ∀ u ∈ H.children S, 0 < Z u)
    (hm_nn : ∀ S ∈ H.cuts, H.IsDegreeCut S →
      ∀ u ∈ H.children S, ∀ v ∈ H.children S, u ≠ v → 0 ≤ matchAmt u v)
    (hm_bad : ∀ S ∈ H.cuts, H.IsDegreeCut S →
      ∀ u ∈ H.children S, ∀ v ∈ H.children S, u ≠ v →
        ¬ IsGoodTopBundle H μ epsHalf u v → matchAmt u v = 0)
    (hm_26 : ∀ S ∈ H.cuts, H.IsDegreeCut S →
      ∀ u ∈ H.children S, ∀ v ∈ H.children S, u ≠ v →
        matchAmt u v * F u + matchAmt v u * F v ≤
          H.bundleWeight (H.topBundle u v) * (1 + alphaMatch ε_η))
    (hm_27 : ∀ S ∈ H.cuts, H.IsDegreeCut S →
      ∀ u ∈ H.children S,
        ∑ v ∈ H.children S \ {u}, matchAmt u v = H.bundleWeight (H.cutUp u) * Z u)
    (h71 : Theorem_7_1_For H μ β
      (paymentSetupOfComponents μ maxFlowEvt happyTop case3Pair matchAmt)) :
    let Eg := goodEdges H μ epsHalf
    let s := slack H μ β (paymentSetupOfComponents μ maxFlowEvt happyTop case3Pair matchAmt)
    Eg ⊆ H.E \ cut H.E {u₀, v₀} ∧
    (∀ e, H.IsBottomEdge e → e ∈ Eg) ∧
    (∀ S ∈ H.cuts, S ≠ H.root → H.IsDegreeCut (H.parent S) →
      (3 / 4 : ℝ) ≤ ∑ e ∈ cut H.E S ∩ Eg, x₀ e) ∧
    (∀ T, μ T ≠ 0 → ∀ e ∈ Eg, -(x₀ e * β) ≤ s T e) ∧
    (∀ T, μ T ≠ 0 → ∀ e ∈ H.E \ Eg, s T e = 0) ∧
    (∀ T, μ T ≠ 0 → ∀ u ∈ H.polygonCuts, ∀ F ⊆ H.edgesAcross u,
      (1 : ℝ) - ε_η / 2 ≤ ∑ e ∈ F, x₀ e →
      (¬ H.IsLeftHappy u T →
        0 ≤ ∑ e ∈ H.polyA u, s T e + ∑ e ∈ F, s T e + ∑ e ∈ H.polyC u, min (s T e) 0) ∧
      (¬ H.IsRightHappy u T →
        0 ≤ ∑ e ∈ H.polyB u, s T e + ∑ e ∈ F, s T e + ∑ e ∈ H.polyC u, min (s T e) 0)) ∧
    (∀ T, μ T ≠ 0 → ∀ S ∈ H.cuts, S ≠ H.root → H.IsDegreeCut (H.parent S) →
      Odd (cut H.E S ∩ T).card → 0 ≤ ∑ e ∈ cut H.E S, s T e) ∧
    (∀ e ∈ Eg, expect μ (fun T => s T e) ≤ -(epsP * β * x₀ e)) :=
  theorem_4_33_of_setup H μ hx₀ hε hβ hbad
    (isValidPaymentSetup_ofComponents H μ maxFlowEvt happyTop case3Pair matchAmt F Z
      hmf_rand hmf_prob hmf_happy htop_prob htop_deg hF_pos hZ_pos hm_nn hm_bad hm_26 hm_27)
    h71

end Assembly

section TopAssembly

variable {V : Type} [Fintype V] [DecidableEq V]
variable {x₀ : Sym2 V → ℝ} {u₀ v₀ : V} {ε_η β : ℝ}

/-- Concrete instantiation of Theorem 4.33 on `paymentSetupOfTop` (using `maxFlowEvent` from
Section 5.2 and `lemma_6_2` from Section 6), parameterized only by Theorem 5.14
(`Payment.BadEdgesSpecFor H μ`), the Section 5.4 top-happy event properties, and Theorem 7.1
(`Theorem_7_1_For`). -/
theorem theorem_4_33_of_top (H : Hierarchy x₀ u₀ v₀ ε_η) {μ : Finset (Sym2 V) → ℝ}
    (hx₀ : IsHeldKarpFeasible x₀) (hmax : IsMaxEntropyDist H.E x₀ μ)
    (hε : ε_η ≤ 1 / 10 ^ 10) (hβ : 0 < β)
    (hbad : Payment.BadEdgesSpecFor H μ)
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
          (cut H.E u ∩ T).card = 2 ∧ (cut H.E v ∩ T).card = 2)
    (h71 : Theorem_7_1_For H μ β (paymentSetupOfTop H μ happyTop case3Pair)) :
    let Eg := goodEdges H μ epsHalf
    let s := slack H μ β (paymentSetupOfTop H μ happyTop case3Pair)
    Eg ⊆ H.E \ cut H.E {u₀, v₀} ∧
    (∀ e, H.IsBottomEdge e → e ∈ Eg) ∧
    (∀ S ∈ H.cuts, S ≠ H.root → H.IsDegreeCut (H.parent S) →
      (3 / 4 : ℝ) ≤ ∑ e ∈ cut H.E S ∩ Eg, x₀ e) ∧
    (∀ T, μ T ≠ 0 → ∀ e ∈ Eg, -(x₀ e * β) ≤ s T e) ∧
    (∀ T, μ T ≠ 0 → ∀ e ∈ H.E \ Eg, s T e = 0) ∧
    (∀ T, μ T ≠ 0 → ∀ u ∈ H.polygonCuts, ∀ F ⊆ H.edgesAcross u,
      (1 : ℝ) - ε_η / 2 ≤ ∑ e ∈ F, x₀ e →
      (¬ H.IsLeftHappy u T →
        0 ≤ ∑ e ∈ H.polyA u, s T e + ∑ e ∈ F, s T e + ∑ e ∈ H.polyC u, min (s T e) 0) ∧
      (¬ H.IsRightHappy u T →
        0 ≤ ∑ e ∈ H.polyB u, s T e + ∑ e ∈ F, s T e + ∑ e ∈ H.polyC u, min (s T e) 0)) ∧
    (∀ T, μ T ≠ 0 → ∀ S ∈ H.cuts, S ≠ H.root → H.IsDegreeCut (H.parent S) →
      Odd (cut H.E S ∩ T).card → 0 ≤ ∑ e ∈ cut H.E S, s T e) ∧
    (∀ e ∈ Eg, expect μ (fun T => s T e) ≤ -(epsP * β * x₀ e)) :=
  theorem_4_33_of_setup H μ hx₀ hε hβ hbad
    (isValidPaymentSetup_ofTop H hx₀ hmax hε hbad happyTop case3Pair htop_prob htop_deg) h71

end TopAssembly

end -- public section

end MetricTSP
