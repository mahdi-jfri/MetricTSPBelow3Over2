module

public import MetricTSP.Payment.BottomCommon

import MetricTSP.Payment.Basic
import MetricTSP.Hierarchy.Basic
import MetricTSP.MaxFlow.Corollary59
import MetricTSP.MaxFlow.SRBounds
import MetricTSP.Gurvits.UpDownTruncation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Bottom-edge increase for leftmost and rightmost polygon children (Lemmas 7.9 and 7.10)

This file formalizes **Lemma 7.10** (`lem:uhappy`, `payment.tex:882–943`) and **Lemma 7.9**
(`lem:leftmostISright`, `payment.tex:832–877`):

* `lemma_7_10` (`lem:uhappy`): for a polygon cut `S ∈ ℋ` with polygon parent `P = H.parent S` such
  that `S` is the leftmost or rightmost child of `P`,
  `P[S is happy | ℛ_P] ≥ (1 - x(A→))² + (x(A→))² - 2 ε_M - 17 ε_η`
  (and symmetrically `lemma_7_10_B` with `B→` in place of `A→`).
  - **Departure from the paper (`payment.tex:922–935`):** the printed proof multiplies
    the lower bounds `(x(A↑) - ε'_M)` and `(x(B→) - 5 ε_η)` directly, which is invalid when either
    factor is negative (for example, `x(A→) = x(B↑) = 0` yields `0 ≥ 5 ε'_M ε_η > 0`). We instead
    keep each factor nonnegative via `max (u - a) 0 * max (v - b) 0 ≥ u * v - a * v - b * u`
    (`nonneg_trunc_mul_ge`), and bound `P[C_T = 0] * X ≥ X - (1 - P[C_T = 0])` using `X ≤ 1`. The
    extra `O(ε_M ε_η + ε_η²)` terms are absorbed by the `4.5 ε_η` slack in the stated
    `-2 ε_M - 17 ε_η` bound. See `corrections/paper.md`, "Lemma 7.10, products of lower bounds".
* `lemma_7_9` (`lem:leftmostISright`): combining `lemma_7_10` (and `lemma_7_10_B`) with the
  polynomial bound `2 a² (1 - a) ≤ 8 / 27` for `a ≥ 0` yields `E[I_S→] ≤ 0.31 β p`.
-/

public section

namespace MetricTSP

open Finset Payment.Bottom

section LeftmostRightmost

variable {V : Type} [Fintype V] [DecidableEq V]
variable {x₀ : Sym2 V → ℝ} {u₀ v₀ : V} {ε_η β : ℝ}

/-- Symmetric helper for Lemma 7.10 (`lem:uhappy`): works for `(X, Y) = (polyA S, polyB S)` and
`(X, Y) = (polyB S, polyA S)`. -/
private theorem prob_happy_cond_maxFlowEvent_ge_of_sides
    (H : Hierarchy x₀ u₀ v₀ ε_η) {μ : Finset (Sym2 V) → ℝ}
    (hx₀ : IsHeldKarpFeasible x₀) (hmax : IsMaxEntropyDist H.E x₀ μ)
    (hε : 660 * ε_η < epsM)
    {S : Finset V} (hS : S ∈ H.polygonCuts) (hne : S ≠ H.root)
    (hP : H.parent S ∈ H.polygonCuts)
    (hlr : S = H.polyFirst (H.parent S) ∨ S = H.polyLast (H.parent S))
    {X Y : Finset (Sym2 V)}
    (hXY : (X = H.polyA S ∧ Y = H.polyB S) ∨ (X = H.polyB S ∧ Y = H.polyA S)) :
    (1 - ∑ e ∈ H.restrictAcross S X, x₀ e) ^ 2 + (∑ e ∈ H.restrictAcross S X, x₀ e) ^ 2 -
      2 * epsM - 17 * ε_η ≤
      prob (condRand μ (maxFlowEvent H μ (H.parent S))) (H.IsHappy S) := by
  classical
  set P := H.parent S
  have hScuts : S ∈ H.cuts := H.polygonCuts_subset hS
  have hPC : P ∈ H.cuts := H.polygonCuts_subset hP
  have hε_nn : 0 ≤ ε_η := hierarchy_epsEta_nonneg H hx₀
  have hε1 : ε_η < 1 := by unfold epsM at hε; linarith only [hε]
  have hε2 : ε_η < 2 := by linarith only [hε1]
  -- Basic properties of `X, Y, C := H.polyC S`.
  set C := H.polyC S
  have hXsub : X ⊆ cut H.E S := by
    rcases hXY with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact H.polyA_subset_cut hS
    · exact H.polyB_subset_cut hS
  have hYsub : Y ⊆ cut H.E S := by
    rcases hXY with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact H.polyB_subset_cut hS
    · exact H.polyA_subset_cut hS
  have hCsub : C ⊆ cut H.E S := H.polyC_subset_cut S
  have hdisjXY : Disjoint X Y := by
    rcases hXY with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact H.disjoint_polyA_polyB hS
    · exact (H.disjoint_polyA_polyB hS).symm
  have hdisjXC : Disjoint X C := by
    rcases hXY with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact H.disjoint_polyA_polyC S
    · exact H.disjoint_polyB_polyC S
  have hdisjYC : Disjoint Y C := by
    rcases hXY with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact H.disjoint_polyB_polyC S
    · exact H.disjoint_polyA_polyC S
  have hcut_eq : cut H.E S = X ∪ Y ∪ C := by
    rcases hXY with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact H.cut_eq_polyA_union_polyB_union_polyC hS
    · rw [H.cut_eq_polyA_union_polyB_union_polyC hS, union_comm (H.polyA S)]
  have hX_ge : 1 - ε_η ≤ ∑ e ∈ X, x₀ e := by
    rcases hXY with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact H.polyA_weight_ge hS
    · exact H.polyB_weight_ge hS
  have hY_ge : 1 - ε_η ≤ ∑ e ∈ Y, x₀ e := by
    rcases hXY with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact H.polyB_weight_ge hS
    · exact H.polyA_weight_ge hS
  have hX_le : ∑ e ∈ X, x₀ e ≤ 1 + ε_η := by
    rcases hXY with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact polyA_weight_le H hx₀ hS
    · exact polyB_weight_le H hx₀ hS
  have hC_le : ∑ e ∈ C, x₀ e ≤ ε_η := H.polyC_weight_le hS
  have hhappy_of : ∀ T, (X ∩ T).card = 1 → (Y ∩ T).card = 1 → (C ∩ T).card = 0 → H.IsHappy S T := by
    intro T hX1 hY1 hC0
    rcases hXY with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨hX1 ▸ odd_one, hY1 ▸ odd_one, hC0⟩
    · exact ⟨hY1 ▸ odd_one, hX1 ▸ odd_one, hC0⟩
  -- Up/across restrictions of `X, Y, C`.
  let Xup := H.restrictUp S X
  let Yup := H.restrictUp S Y
  let Cup := H.restrictUp S C
  let Xac := H.restrictAcross S X
  let Yac := H.restrictAcross S Y
  let Cac := H.restrictAcross S C
  let E₁ := edgesIn H.E P
  let E₂ := H.E \ edgesIn H.E P
  have hdisjE : Disjoint E₁ E₂ := disjoint_sdiff
  have hcutUp_eq_AB : H.cutUp S = H.polyA P ∨ H.cutUp S = H.polyB P := by
    rcases hlr with hfirst | hlast
    · exact Or.inl (cutUp_eq_polyA_of_eq_polyFirst H hScuts hne hfirst)
    · exact Or.inr (cutUp_eq_polyB_of_eq_polyLast H hScuts hne hlast)
  have hcutUp_sub_cutP : H.cutUp S ⊆ cut H.E P := inter_subset_right
  have hcutUp_disj_AB : Disjoint (H.cutUp S) (H.polyA P) ∨ Disjoint (H.cutUp S) (H.polyB P) := by
    rcases hcutUp_eq_AB with hA | hB
    · exact Or.inr (hA ▸ H.disjoint_polyA_polyB hP)
    · exact Or.inl (hB ▸ (H.disjoint_polyA_polyB hP).symm)
  have hcutUp_disj_C : Disjoint (H.cutUp S) (H.polyC P) := by
    rcases hcutUp_eq_AB with hA | hB
    · exact hA ▸ H.disjoint_polyA_polyC P
    · exact hB ▸ H.disjoint_polyB_polyC P
  have hcutUp_sub_E₂ : H.cutUp S ⊆ E₂ := hcutUp_sub_cutP.trans (cut_subset_sdiff_edgesIn H.E P)
  have hcutAc_sub_E₁ : H.cutAcross S ⊆ E₁ := cutAcross_subset_edgesIn_parent H hScuts hne
  have hXup_sub_E₂ : Xup ⊆ E₂ := inter_subset_right.trans hcutUp_sub_E₂
  have hYup_sub_E₂ : Yup ⊆ E₂ := inter_subset_right.trans hcutUp_sub_E₂
  have hCup_sub_E₂ : Cup ⊆ E₂ := inter_subset_right.trans hcutUp_sub_E₂
  have hXac_sub_E₁ : Xac ⊆ E₁ := inter_subset_right.trans hcutAc_sub_E₁
  have hYac_sub_E₁ : Yac ⊆ E₁ := inter_subset_right.trans hcutAc_sub_E₁
  have hCac_sub_E₁ : Cac ⊆ E₁ := inter_subset_right.trans hcutAc_sub_E₁
  -- Set up product decomposition of `μE := condRand μ (maxFlowEvent H μ P)`.
  let μE := condRand μ (maxFlowEvent H μ P)
  let ν₁ := condTreeInside H μ P
  let ν₂ := condRand (condTreeOutsideC0 H μ P) (maxFlowEventInner H μ P)
  have hpos_tree : 0 < prob μ (IsTreeOn H.E P) := prob_isTreeOn_pos hx₀ hmax hPC hε2
  have hprob₁ : IsProbMeasure ν₁ :=
    projection_isProbMeasure (cond_isProbMeasure hmax.1.1 hpos_tree) _
  have hspec := maxFlowEventInner_spec hx₀ hmax hP hε
  have hpos_r : 0 < randProb (condTreeOutsideC0 H μ P) (maxFlowEventInner H μ P) := by
    have hge := hspec.2.2.1
    have ha : (0 : ℝ) < (246 / 10000 : ℝ) * epsM ^ 2 := by unfold epsM; norm_num
    have hb : (0 : ℝ) < 1 - epsM / (21 / 10) - 2 * ε_η := by unfold epsM at hε ⊢; linarith only [hε]
    linarith only [hge, mul_pos ha hb]
  have hprob₂ : IsProbMeasure ν₂ :=
    isProbMeasure_condRand (isProbMeasure_condTreeOutsideC0 hx₀ hmax hP hε1) hspec.1 hpos_r
  have hsupp₁ : IsSupportedOn ν₁ E₁ := isSupportedOn_projection _ _
  have hsupp_c : IsSupportedOn (condTreeOutsideC0 H μ P) E₂ :=
    isSupportedOn_cond (isSupportedOn_projection _ _)
  have hsupp₂ : IsSupportedOn ν₂ E₂ := fun T hT =>
    hsupp_c T fun h0 => hT (by simp [ν₂, condRand, h0])
  have hprod : μE = product ν₁ ν₂ E₁ E₂ := condRand_maxFlowEvent_eq_product hx₀ hmax hP hε
  have hprobE : IsProbMeasure μE := isProbMeasure_condRand_maxFlowEvent hx₀ hmax hP hε
  -- Helper: Corollary 5.9 (ii) marginal deviation bound for any `F ⊆ H.cutUp S`.
  let epsM'' : ℝ := epsM + (3 / 2 : ℝ) * ε_η
  have hmarg_dev : ∀ F ⊆ H.cutUp S,
      |(∑ e ∈ F, x₀ e) - expect μE (fun T => ((F ∩ T).card : ℝ))| ≤ epsM'' := by
    intro F hF
    rw [expect_card_inter, ← sum_sub_distrib]
    refine le_trans (abs_sum_le_sum_abs _ _) ?_
    have h59 := corollary_5_9_ii hx₀ hmax hP hε (hF.trans hcutUp_sub_cutP)
      (hcutUp_disj_AB.imp (fun h => h.mono_left hF) (fun h => h.mono_left hF))
    have hFC_empty : F ∩ H.polyC P = ∅ :=
      disjoint_iff_inter_eq_empty.mp (hcutUp_disj_C.mono_left hF)
    rw [hFC_empty, sum_empty, add_zero] at h59
    exact h59
  -- Step 1: Lower bound `P_{μE}[C_T = 0] ≥ 1 - epsM - 3 * ε_η`.
  have hC_split : C = Cup ∪ Cac := eq_restrictUp_union_restrictAcross H hCsub
  have hC_disj : Disjoint Cup Cac := disjoint_restrictUp_restrictAcross H S C C
  have hExp_Cup : expect μE (fun T => ((Cup ∩ T).card : ℝ)) ≤ (∑ e ∈ Cup, x₀ e) + epsM'' := by
    have h := (abs_le.mp (hmarg_dev Cup inter_subset_right)).1
    linarith only [h]
  have hExp_Cac_ν₁ : expect ν₁ (fun T => ((Cac ∩ T).card : ℝ)) ≤ (∑ e ∈ Cac, x₀ e) + ε_η / 2 := by
    have h223 := (lemma_2_23_hierarchy hx₀ hmax hPC hε2).2 Cac ∅ hCac_sub_E₁ (disjoint_empty_left _)
    have hExp := expect_card_inter_maxEntropy hmax (hCac_sub_E₁.trans (edgesIn_subset H.E P))
    have hproj : expect ν₁ (fun T => ((Cac ∩ T).card : ℝ)) =
        expect (condTree H μ P) (fun T => ((Cac ∩ T).card : ℝ)) :=
      expect_card_inter_projection (μ := condTree H μ P) hCac_sub_E₁
    linarith only [h223.1.2, hExp, hproj]
  have hExp_Cac : expect μE (fun T => ((Cac ∩ T).card : ℝ)) =
      expect ν₁ (fun T => ((Cac ∩ T).card : ℝ)) := by
    rw [hprod]
    exact expect_card_inter_product_left hdisjE hprob₂ hsupp₁ hsupp₂ hCac_sub_E₁
  have hExp_C : expect μE (fun T => ((C ∩ T).card : ℝ)) ≤ epsM + 3 * ε_η := by
    have hsumE : expect μE (fun T => ((C ∩ T).card : ℝ)) =
        expect μE (fun T => ((Cup ∩ T).card : ℝ)) + expect μE (fun T => ((Cac ∩ T).card : ℝ)) := by
      rw [expect_card_inter, expect_card_inter, expect_card_inter, hC_split, sum_union hC_disj]
    have hsumx : ∑ e ∈ C, x₀ e = (∑ e ∈ Cup, x₀ e) + ∑ e ∈ Cac, x₀ e := by
      rw [hC_split, sum_union hC_disj]
    dsimp only [epsM''] at hExp_Cup
    linarith only [hsumE, hsumx, hExp_Cup, hExp_Cac, hExp_Cac_ν₁, hC_le]
  have hP_C0 : 1 - (epsM + 3 * ε_η) ≤ prob μE (fun T => (C ∩ T).card = 0) := by
    have hm := one_sub_expect_le_prob_card_zero hprobE C
    linarith only [hm, hExp_C]
  have hP_C0_pos : 0 < prob μE (fun T => (C ∩ T).card = 0) := by
    unfold epsM at hε hP_C0; linarith only [hε, hP_C0]
  -- Product decomposition of `ν := cond μE (C_T = 0)`.
  let ν := cond μE (fun T => (C ∩ T).card = 0)
  let ν₁' := cond ν₁ (fun T => (Cac ∩ T).card = 0)
  let ν₂' := cond ν₂ (fun T => (Cup ∩ T).card = 0)
  have hC0_iff : ∀ T : Finset (Sym2 V),
      ((C ∩ T).card = 0) ↔ ((Cac ∩ (T ∩ E₁)).card = 0 ∧ (Cup ∩ (T ∩ E₂)).card = 0) := by
    intro T
    have h1 : Cac ∩ (T ∩ E₁) = Cac ∩ T := by
      rw [inter_comm T, ← inter_assoc, inter_eq_left.mpr hCac_sub_E₁]
    have h2 : Cup ∩ (T ∩ E₂) = Cup ∩ T := by
      rw [inter_comm T, ← inter_assoc, inter_eq_left.mpr hCup_sub_E₂]
    rw [h1, h2, hC_split, union_inter_distrib_right,
      card_union_of_disjoint (hC_disj.mono inter_subset_left inter_subset_left),
      Nat.add_eq_zero_iff, and_comm]
  have hP_C0_prod : prob μE (fun T => (C ∩ T).card = 0) =
      prob ν₁ (fun T => (Cac ∩ T).card = 0) * prob ν₂ (fun T => (Cup ∩ T).card = 0) := by
    rw [prob_congr fun T _ => hC0_iff T, hprod]
    exact prob_product_and hdisjE hsupp₁ hsupp₂
      (fun A => (Cac ∩ A).card = 0) (fun B => (Cup ∩ B).card = 0)
  have hpos_Cac : 0 < prob ν₁ (fun T => (Cac ∩ T).card = 0) := by
    by_contra hle
    have h0 : prob ν₁ (fun T => (Cac ∩ T).card = 0) = 0 :=
      le_antisymm (not_lt.mp hle) (prob_nonneg hprob₁ _)
    rw [h0, zero_mul] at hP_C0_prod
    linarith only [hP_C0_pos, hP_C0_prod]
  have hpos_Cup : 0 < prob ν₂ (fun T => (Cup ∩ T).card = 0) := by
    by_contra hle
    have h0 : prob ν₂ (fun T => (Cup ∩ T).card = 0) = 0 :=
      le_antisymm (not_lt.mp hle) (prob_nonneg hprob₂ _)
    rw [h0, mul_zero] at hP_C0_prod
    linarith only [hP_C0_pos, hP_C0_prod]
  have hν_prod : ν = product ν₁' ν₂' E₁ E₂ := by
    change cond μE (fun T => (C ∩ T).card = 0) = _
    rw [cond_congr_support fun T _ => hC0_iff T, hprod]
    exact cond_product_and hdisjE hsupp₁ hsupp₂
      (fun A => (Cac ∩ A).card = 0) (fun B => (Cup ∩ B).card = 0)
  have hprob₁' : IsProbMeasure ν₁' := cond_isProbMeasure hprob₁ hpos_Cac
  have hprob₂' : IsProbMeasure ν₂' := cond_isProbMeasure hprob₂ hpos_Cup
  have hsupp₁' : IsSupportedOn ν₁' E₁ := isSupportedOn_cond hsupp₁
  have hsupp₂' : IsSupportedOn ν₂' E₂ := isSupportedOn_cond hsupp₂
  -- Step 2: Factor `P_ν[X_T = 1 ∧ Y_T = 1]` via product independence.
  have hsupp_ν₂_cutUp : ∀ T₂, ν₂ T₂ ≠ 0 → (H.cutUp S ∩ T₂).card = 1 := by
    intro T₂ hT₂
    have ⟨hνGS_ne, haGS_ne⟩ := (condRand_ne_zero_iff hpos_r T₂).mp hT₂
    have ⟨hA1, hB1⟩ := hspec.2.2.2.2.1 T₂ hνGS_ne haGS_ne
    rcases hcutUp_eq_AB with hA | hB
    · rw [hA]; exact hA1
    · rw [hB]; exact hB1
  have hcutUp_part : H.cutUp S = Xup ∪ Yup ∪ Cup := by
    unfold Xup Yup Cup Hierarchy.restrictUp
    rw [← union_inter_distrib_right, ← union_inter_distrib_right, ← hcut_eq]
    exact (inter_eq_right.mpr (by unfold Hierarchy.cutUp; exact inter_subset_left)).symm
  have hdisj_up_XY : Disjoint Xup Yup := hdisjXY.mono inter_subset_left inter_subset_left
  have hdisj_up_C : Disjoint (Xup ∪ Yup) Cup :=
    disjoint_union_left.mpr ⟨hdisjXC.mono inter_subset_left inter_subset_left,
      hdisjYC.mono inter_subset_left inter_subset_left⟩
  have hcutUp_card_sum : ∀ T : Finset (Sym2 V),
      (H.cutUp S ∩ T).card = (Xup ∩ T).card + (Yup ∩ T).card + (Cup ∩ T).card := by
    intro T
    rw [hcutUp_part, union_inter_distrib_right, union_inter_distrib_right,
      card_union_of_disjoint (hdisj_up_C.mono (by rw [← union_inter_distrib_right]; exact inter_subset_left) inter_subset_left),
      card_union_of_disjoint (hdisj_up_XY.mono inter_subset_left inter_subset_left)]
  have hX_card_split : ∀ T : Finset (Sym2 V), (X ∩ T).card = (Xup ∩ T).card + (Xac ∩ T).card := by
    intro T
    rw [eq_restrictUp_union_restrictAcross H hXsub, union_inter_distrib_right,
      card_union_of_disjoint ((disjoint_restrictUp_restrictAcross H S X X).mono inter_subset_left inter_subset_left)]
  have hY_card_split : ∀ T : Finset (Sym2 V), (Y ∩ T).card = (Yup ∩ T).card + (Yac ∩ T).card := by
    intro T
    rw [eq_restrictUp_union_restrictAcross H hYsub, union_inter_distrib_right,
      card_union_of_disjoint ((disjoint_restrictUp_restrictAcross H S Y Y).mono inter_subset_left inter_subset_left)]
  -- Under `ν`, `X_T = 1 ∧ Y_T = 1` splits into the two disjoint product events.
  have hPν_split :
      prob ν₁' (fun A => (Xac ∩ A).card = 0 ∧ (Yac ∩ A).card = 1) *
        prob ν₂' (fun B => (Xup ∩ B).card = 1 ∧ (Yup ∩ B).card = 0) +
      prob ν₁' (fun A => (Xac ∩ A).card = 1 ∧ (Yac ∩ A).card = 0) *
        prob ν₂' (fun B => (Xup ∩ B).card = 0 ∧ (Yup ∩ B).card = 1) ≤
      prob ν (fun T => (X ∩ T).card = 1 ∧ (Y ∩ T).card = 1) := by
    rw [← prob_product_and hdisjE hsupp₁' hsupp₂', ← prob_product_and hdisjE hsupp₁' hsupp₂',
      ← hν_prod]
    simp only [prob, ← sum_add_distrib]
    refine sum_le_sum fun T _ => ?_
    have h1X : Xac ∩ (T ∩ E₁) = Xac ∩ T := by
      rw [inter_comm T, ← inter_assoc, inter_eq_left.mpr hXac_sub_E₁]
    have h1Y : Yac ∩ (T ∩ E₁) = Yac ∩ T := by
      rw [inter_comm T, ← inter_assoc, inter_eq_left.mpr hYac_sub_E₁]
    have h2X : Xup ∩ (T ∩ E₂) = Xup ∩ T := by
      rw [inter_comm T, ← inter_assoc, inter_eq_left.mpr hXup_sub_E₂]
    have h2Y : Yup ∩ (T ∩ E₂) = Yup ∩ T := by
      rw [inter_comm T, ← inter_assoc, inter_eq_left.mpr hYup_sub_E₂]
    simp only [h1X, h1Y, h2X, h2Y]
    have hnn : 0 ≤ ν T := (cond_isProbMeasure hprobE hP_C0_pos).1 T
    by_cases hA : ((Xac ∩ T).card = 0 ∧ (Yac ∩ T).card = 1) ∧ ((Xup ∩ T).card = 1 ∧ (Yup ∩ T).card = 0)
    · have hXY1 : (X ∩ T).card = 1 ∧ (Y ∩ T).card = 1 := by
        rw [hX_card_split T, hY_card_split T]; omega
      simp [hA, hXY1]
    · by_cases hB : ((Xac ∩ T).card = 1 ∧ (Yac ∩ T).card = 0) ∧ ((Xup ∩ T).card = 0 ∧ (Yup ∩ T).card = 1)
      · have hXY1 : (X ∩ T).card = 1 ∧ (Y ∩ T).card = 1 := by
          rw [hX_card_split T, hY_card_split T]; omega
        simp [hB, hXY1]
      · simp only [hA, hB, ↓reduceIte, add_zero]
        split_ifs
        · exact hnn
        · exact le_rfl
  -- Step 3: Lower bounds on the `ν₂'` factors.
  have hν₂'_X : max ((∑ e ∈ Xup, x₀ e) - epsM'') 0 ≤
      prob ν₂' (fun B => (Xup ∩ B).card = 1 ∧ (Yup ∩ B).card = 0) := by
    refine max_le ?_ (prob_nonneg hprob₂' _)
    have hcond_eq : prob ν₂' (fun B => (Xup ∩ B).card = 1 ∧ (Yup ∩ B).card = 0) =
        prob ν₂ (fun B => (Xup ∩ B).card = 1) / prob ν₂ (fun B => (Cup ∩ B).card = 0) := by
      rw [prob_cond_eq_div]
      congr 1
      refine prob_congr fun T₂ hT₂ => ?_
      have h1 := hsupp_ν₂_cutUp T₂ hT₂
      rw [hcutUp_card_sum T₂] at h1
      omega
    have hdiv_ge : prob ν₂ (fun B => (Xup ∩ B).card = 1) ≤
        prob ν₂ (fun B => (Xup ∩ B).card = 1) / prob ν₂ (fun B => (Cup ∩ B).card = 0) :=
      le_div_iff₀ hpos_Cup |>.mpr
        (mul_le_of_le_one_right (prob_nonneg hprob₂ _) (prob_le_one hprob₂ _))
    have hprob_eq_exp : prob ν₂ (fun B => (Xup ∩ B).card = 1) =
        expect ν₂ (fun B => ((Xup ∩ B).card : ℝ)) := by
      simp only [prob, expect]
      refine sum_congr rfl fun T₂ _ => ?_
      by_cases hT₂ : ν₂ T₂ = 0
      · simp [hT₂]
      · have h1 := hsupp_ν₂_cutUp T₂ hT₂
        rw [hcutUp_card_sum T₂] at h1
        have hle : (Xup ∩ T₂).card ≤ 1 := by omega
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle with h0 | h1'
        · simp [h0]
        · simp [h1']
    have hexp_eq : expect ν₂ (fun B => ((Xup ∩ B).card : ℝ)) =
        expect μE (fun T => ((Xup ∩ T).card : ℝ)) := by
      rw [hprod]
      exact (expect_card_inter_product_right hdisjE hprob₁ hsupp₁ hsupp₂ hXup_sub_E₂).symm
    have hdev := (abs_le.mp (hmarg_dev Xup inter_subset_right)).2
    linarith only [hcond_eq, hdiv_ge, hprob_eq_exp, hexp_eq, hdev]
  have hν₂'_Y : max ((∑ e ∈ Yup, x₀ e) - epsM'') 0 ≤
      prob ν₂' (fun B => (Xup ∩ B).card = 0 ∧ (Yup ∩ B).card = 1) := by
    refine max_le ?_ (prob_nonneg hprob₂' _)
    have hcond_eq : prob ν₂' (fun B => (Xup ∩ B).card = 0 ∧ (Yup ∩ B).card = 1) =
        prob ν₂ (fun B => (Yup ∩ B).card = 1) / prob ν₂ (fun B => (Cup ∩ B).card = 0) := by
      rw [prob_cond_eq_div]
      congr 1
      refine prob_congr fun T₂ hT₂ => ?_
      have h1 := hsupp_ν₂_cutUp T₂ hT₂
      rw [hcutUp_card_sum T₂] at h1
      omega
    have hdiv_ge : prob ν₂ (fun B => (Yup ∩ B).card = 1) ≤
        prob ν₂ (fun B => (Yup ∩ B).card = 1) / prob ν₂ (fun B => (Cup ∩ B).card = 0) :=
      le_div_iff₀ hpos_Cup |>.mpr
        (mul_le_of_le_one_right (prob_nonneg hprob₂ _) (prob_le_one hprob₂ _))
    have hprob_eq_exp : prob ν₂ (fun B => (Yup ∩ B).card = 1) =
        expect ν₂ (fun B => ((Yup ∩ B).card : ℝ)) := by
      simp only [prob, expect]
      refine sum_congr rfl fun T₂ _ => ?_
      by_cases hT₂ : ν₂ T₂ = 0
      · simp [hT₂]
      · have h1 := hsupp_ν₂_cutUp T₂ hT₂
        rw [hcutUp_card_sum T₂] at h1
        have hle : (Yup ∩ T₂).card ≤ 1 := by omega
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle with h0 | h1'
        · simp [h0]
        · simp [h1']
    have hexp_eq : expect ν₂ (fun B => ((Yup ∩ B).card : ℝ)) =
        expect μE (fun T => ((Yup ∩ T).card : ℝ)) := by
      rw [hprod]
      exact (expect_card_inter_product_right hdisjE hprob₁ hsupp₁ hsupp₂ hYup_sub_E₂).symm
    have hdev := (abs_le.mp (hmarg_dev Yup inter_subset_right)).2
    linarith only [hcond_eq, hdiv_ge, hprob_eq_exp, hexp_eq, hdev]
  -- Step 4: Lower bounds on the `ν₁'` factors (`payment.tex:909–925`).
  have hcutAc_part : H.cutAcross S = Xac ∪ Yac ∪ Cac := by
    unfold Xac Yac Cac Hierarchy.restrictAcross
    rw [← union_inter_distrib_right, ← union_inter_distrib_right, ← hcut_eq]
    exact (inter_eq_right.mpr (by unfold Hierarchy.cutAcross; exact sdiff_subset)).symm
  have hdisj_ac_XY : Disjoint Xac Yac := hdisjXY.mono inter_subset_left inter_subset_left
  have hdisj_ac_C : Disjoint (Xac ∪ Yac) Cac :=
    disjoint_union_left.mpr ⟨hdisjXC.mono inter_subset_left inter_subset_left,
      hdisjYC.mono inter_subset_left inter_subset_left⟩
  have hsupp_ν₁'_ge1 : ∀ T₁, ν₁' T₁ ≠ 0 → 1 ≤ (Xac ∩ T₁).card + (Yac ∩ T₁).card := by
    intro T₁ hT₁
    have hν₁_ne : ν₁ T₁ ≠ 0 := fun h0 => hT₁ (by simp [ν₁', cond, h0])
    have hCac0 : (Cac ∩ T₁).card = 0 := by
      by_contra hnot; exact hT₁ (by simp only [ν₁', cond, hnot, ↓reduceIte])
    have hge1 := one_le_cutAcross_card_of_condTreeInside H hx₀ hmax hScuts hne hε2 hν₁_ne
    rw [hcutAc_part, union_inter_distrib_right, union_inter_distrib_right,
      card_union_of_disjoint (hdisj_ac_C.mono (by rw [← union_inter_distrib_right]; exact inter_subset_left) inter_subset_left),
      card_union_of_disjoint (hdisj_ac_XY.mono inter_subset_left inter_subset_left), hCac0] at hge1
    omega
  -- Define `epsX, epsY ≥ 0` and bound `epsX + epsY ≤ 5 * ε_η`.
  let epsX : ℝ := expect ν₁' (fun T => ((Xac ∩ T).card : ℝ)) -
      prob ν₁' (fun T => (Xac ∩ T).card = 1 ∧ (Yac ∩ T).card = 0)
  let epsY : ℝ := expect ν₁' (fun T => ((Yac ∩ T).card : ℝ)) -
      prob ν₁' (fun T => (Xac ∩ T).card = 0 ∧ (Yac ∩ T).card = 1)
  have hepsX_nn : 0 ≤ epsX := by
    have hle : prob ν₁' (fun T => (Xac ∩ T).card = 1 ∧ (Yac ∩ T).card = 0) ≤
        expect ν₁' (fun T => ((Xac ∩ T).card : ℝ)) := by
      simp only [prob, expect]
      refine sum_le_sum fun T _ => ?_
      have hnn := hprob₁'.1 T
      by_cases h : (Xac ∩ T).card = 1 ∧ (Yac ∩ T).card = 0
      · simp [h]
      · simp only [h, ↓reduceIte]
        exact mul_nonneg hnn (Nat.cast_nonneg _)
    linarith only [hle]
  have hepsY_nn : 0 ≤ epsY := by
    have hle : prob ν₁' (fun T => (Xac ∩ T).card = 0 ∧ (Yac ∩ T).card = 1) ≤
        expect ν₁' (fun T => ((Yac ∩ T).card : ℝ)) := by
      simp only [prob, expect]
      refine sum_le_sum fun T _ => ?_
      have hnn := hprob₁'.1 T
      by_cases h : (Xac ∩ T).card = 0 ∧ (Yac ∩ T).card = 1
      · simp [h]
      · simp only [h, ↓reduceIte]
        exact mul_nonneg hnn (Nat.cast_nonneg _)
    linarith only [hle]
  have hsum_prob1 :
      prob ν₁' (fun T => (Xac ∩ T).card = 1 ∧ (Yac ∩ T).card = 0) +
      prob ν₁' (fun T => (Xac ∩ T).card = 0 ∧ (Yac ∩ T).card = 1) =
      prob ν₁' (fun T => (Xac ∩ T).card + (Yac ∩ T).card = 1) := by
    simp only [prob, ← sum_add_distrib]
    refine sum_congr rfl fun T _ => ?_
    by_cases h1 : (Xac ∩ T).card = 1 ∧ (Yac ∩ T).card = 0
    · simp [h1]
    · by_cases h2 : (Xac ∩ T).card = 0 ∧ (Yac ∩ T).card = 1
      · simp [h2]
      · have h3 : (Xac ∩ T).card + (Yac ∩ T).card ≠ 1 := by omega
        simp only [h1, h2, h3, ↓reduceIte, add_zero]
  have hge2_le : 1 - prob ν₁' (fun T => (Xac ∩ T).card + (Yac ∩ T).card = 1) ≤
      expect ν₁' (fun T => (((Xac ∪ Yac) ∩ T).card : ℝ)) - 1 := by
    have hcomp := prob_add_prob_not hprob₁' (fun T => (Xac ∩ T).card + (Yac ∩ T).card = 1)
    have hmark : prob ν₁' (fun T => ¬ ((Xac ∩ T).card + (Yac ∩ T).card = 1)) ≤
        expect ν₁' (fun T => (((Xac ∪ Yac) ∩ T).card : ℝ)) - 1 := by
      have h1 : expect ν₁' (fun T => (((Xac ∪ Yac) ∩ T).card : ℝ)) - 1 =
          ∑ T, ν₁' T * ((((Xac ∪ Yac) ∩ T).card : ℝ) - 1) := by
        simp only [expect, mul_sub, mul_one, sum_sub_distrib, hprob₁'.2]
      rw [h1, prob]
      refine sum_le_sum fun T _ => ?_
      by_cases hT : ν₁' T = 0
      · simp [hT]
      · have hnn := hprob₁'.1 T
        have hge1 := hsupp_ν₁'_ge1 T hT
        have hcard_eq : ((Xac ∪ Yac) ∩ T).card = (Xac ∩ T).card + (Yac ∩ T).card := by
          rw [union_inter_distrib_right,
            card_union_of_disjoint (hdisj_ac_XY.mono inter_subset_left inter_subset_left)]
        rw [hcard_eq]
        by_cases h1eq : (Xac ∩ T).card + (Yac ∩ T).card = 1
        · simp [h1eq]
        · simp only [h1eq, not_false_eq_true, ↓reduceIte]
          have hge2 : (2 : ℝ) ≤ (((Xac ∩ T).card + (Yac ∩ T).card : ℕ) : ℝ) := by
            exact_mod_cast (by omega : 2 ≤ (Xac ∩ T).card + (Yac ∩ T).card)
          nlinarith only [hnn, hge2]
    linarith only [hcomp, hmark]
  -- Upper bound `E_{ν₁'}[(Xac ∪ Yac)_T] ≤ 1 + (5/2) * ε_η`.
  have hcutUp_ge : 1 - ε_η ≤ ∑ e ∈ H.cutUp S, x₀ e := by
    rcases hcutUp_eq_AB with hA | hB
    · rw [hA]; exact H.polyA_weight_ge hP
    · rw [hB]; exact H.polyB_weight_ge hP
  have hcutUp_le : ∑ e ∈ H.cutUp S, x₀ e ≤ 1 + ε_η :=
    cut_inter_cut_weight_le H hx₀ hScuts hPC (H.ssubset_parent hScuts hne)
  have hcutS_split : ∑ e ∈ cut H.E S, x₀ e =
      (∑ e ∈ H.cutUp S, x₀ e) + ∑ e ∈ H.cutAcross S, x₀ e := by
    rw [H.cut_eq_cutUp_union_cutAcross S, sum_union (H.disjoint_cutUp_cutAcross S)]
  have hcutS_hi : ∑ e ∈ cut H.E S, x₀ e ≤ 2 + ε_η := H.nearMinCut S hScuts
  have hcutS_lo : 2 ≤ ∑ e ∈ cut H.E S, x₀ e := H.two_le_cut_of_isHeldKarpFeasible hx₀ hScuts
  have hcutAc_le : ∑ e ∈ H.cutAcross S, x₀ e ≤ 1 + 2 * ε_η := by
    linarith only [hcutS_split, hcutUp_ge, hcutS_hi]
  have hcutAc_ge : 1 - ε_η ≤ ∑ e ∈ H.cutAcross S, x₀ e := by
    linarith only [hcutS_split, hcutUp_le, hcutS_lo]
  have hXYac_expect := expect_cond_card_zero_edgesIn H hx₀ hmax hPC hε2 hCac_sub_E₁
    (union_subset hXac_sub_E₁ hYac_sub_E₁) hdisj_ac_C.symm hpos_Cac
  have hν₁_cutAc : expect ν₁ (fun T => (((Xac ∪ Yac) ∩ T).card : ℝ)) +
      expect ν₁ (fun T => ((Cac ∩ T).card : ℝ)) =
      expect ν₁ (fun T => ((H.cutAcross S ∩ T).card : ℝ)) := by
    rw [expect_card_inter, expect_card_inter, expect_card_inter, hcutAc_part, sum_union hdisj_ac_C]
  have hν₁_cutAc_le : expect ν₁ (fun T => ((H.cutAcross S ∩ T).card : ℝ)) ≤
      (∑ e ∈ H.cutAcross S, x₀ e) + ε_η / 2 := by
    have h223 := (lemma_2_23_hierarchy hx₀ hmax hPC hε2).2 (H.cutAcross S) ∅ hcutAc_sub_E₁
      (disjoint_empty_left _)
    have hExp := expect_card_inter_maxEntropy hmax (hcutAc_sub_E₁.trans (edgesIn_subset H.E P))
    have hproj : expect ν₁ (fun T => ((H.cutAcross S ∩ T).card : ℝ)) =
        expect (condTree H μ P) (fun T => ((H.cutAcross S ∩ T).card : ℝ)) :=
      expect_card_inter_projection (μ := condTree H μ P) hcutAc_sub_E₁
    linarith only [h223.1.2, hExp, hproj]
  have hXYac_sum : expect ν₁' (fun T => ((Xac ∩ T).card : ℝ)) +
      expect ν₁' (fun T => ((Yac ∩ T).card : ℝ)) =
      expect ν₁' (fun T => (((Xac ∪ Yac) ∩ T).card : ℝ)) := by
    rw [expect_card_inter, expect_card_inter, expect_card_inter, sum_union hdisj_ac_XY]
  have heps_sum_le : epsX + epsY ≤ 5 * ε_η := by
    linarith only [hsum_prob1, hge2_le, hXYac_expect.2.2.2, hν₁_cutAc, hν₁_cutAc_le,
      hcutAc_le, hXYac_sum]
  have hXac_exp_ge : ∑ e ∈ Xac, x₀ e ≤ expect ν₁' (fun T => ((Xac ∩ T).card : ℝ)) := by
    have h := expect_cond_card_zero_edgesIn H hx₀ hmax hPC hε2 hCac_sub_E₁ hXac_sub_E₁
      (hdisjXC.symm.mono inter_subset_left inter_subset_left) hpos_Cac
    linarith only [h.1, h.2.2.1]
  have hYac_exp_ge : ∑ e ∈ Yac, x₀ e ≤ expect ν₁' (fun T => ((Yac ∩ T).card : ℝ)) := by
    have h := expect_cond_card_zero_edgesIn H hx₀ hmax hPC hε2 hCac_sub_E₁ hYac_sub_E₁
      (hdisjYC.symm.mono inter_subset_left inter_subset_left) hpos_Cac
    linarith only [h.1, h.2.2.1]
  have hν₁'_X : max ((∑ e ∈ Xac, x₀ e) - 5 * ε_η) 0 ≤
      prob ν₁' (fun A => (Xac ∩ A).card = 1 ∧ (Yac ∩ A).card = 0) :=
    max_le (by linarith only [heps_sum_le, hepsY_nn, hXac_exp_ge]) (prob_nonneg hprob₁' _)
  have hν₁'_Y : max ((∑ e ∈ Yac, x₀ e) - 5 * ε_η) 0 ≤
      prob ν₁' (fun A => (Xac ∩ A).card = 0 ∧ (Yac ∩ A).card = 1) :=
    max_le (by linarith only [heps_sum_le, hepsX_nn, hYac_exp_ge]) (prob_nonneg hprob₁' _)
  -- Step 5: Combine the four nonnegative lower bounds using `nonneg_trunc_mul_ge`.
  set u₁ := ∑ e ∈ Xup, x₀ e
  set u₂ := ∑ e ∈ Yup, x₀ e
  set v₁ := ∑ e ∈ Yac, x₀ e
  set v₂ := ∑ e ∈ Xac, x₀ e
  have hu₁_nn : 0 ≤ u₁ := sum_nonneg fun e _ => hx₀.2.2.1 e
  have hu₂_nn : 0 ≤ u₂ := sum_nonneg fun e _ => hx₀.2.2.1 e
  have hv₁_nn : 0 ≤ v₁ := sum_nonneg fun e _ => hx₀.2.2.1 e
  have hv₂_nn : 0 ≤ v₂ := sum_nonneg fun e _ => hx₀.2.2.1 e
  have hepsM''_nn : 0 ≤ epsM'' := by unfold epsM'' epsM; linarith only [hε_nn]
  have hterm1 : u₁ * v₁ - epsM'' * v₁ - (5 * ε_η) * u₁ ≤
      prob ν₁' (fun A => (Xac ∩ A).card = 0 ∧ (Yac ∩ A).card = 1) *
        prob ν₂' (fun B => (Xup ∩ B).card = 1 ∧ (Yup ∩ B).card = 0) := by
    have htr := nonneg_trunc_mul_ge hu₁_nn hv₁_nn hepsM''_nn (by linarith only [hε_nn] : (0 : ℝ) ≤ 5 * ε_η)
    have hmul := mul_le_mul hν₁'_Y hν₂'_X (le_max_right _ _) (prob_nonneg hprob₁' _)
    rw [mul_comm (max (u₁ - epsM'') 0)] at htr
    linarith only [htr, hmul]
  have hterm2 : u₂ * v₂ - epsM'' * v₂ - (5 * ε_η) * u₂ ≤
      prob ν₁' (fun A => (Xac ∩ A).card = 1 ∧ (Yac ∩ A).card = 0) *
        prob ν₂' (fun B => (Xup ∩ B).card = 0 ∧ (Yup ∩ B).card = 1) := by
    have htr := nonneg_trunc_mul_ge hu₂_nn hv₂_nn hepsM''_nn (by linarith only [hε_nn] : (0 : ℝ) ≤ 5 * ε_η)
    have hmul := mul_le_mul hν₁'_X hν₂'_Y (le_max_right _ _) (prob_nonneg hprob₁' _)
    rw [mul_comm (max (u₂ - epsM'') 0)] at htr
    linarith only [htr, hmul]
  -- Algebraic bounds on `u₁, u₂, v₁` in terms of `v₂ = x(X→)`.
  have hX_split_w : ∑ e ∈ X, x₀ e = u₁ + v₂ := by
    rw [eq_restrictUp_union_restrictAcross H hXsub,
      sum_union (disjoint_restrictUp_restrictAcross H S X X)]
  have hY_split_w : ∑ e ∈ Y, x₀ e = u₂ + v₁ := by
    rw [eq_restrictUp_union_restrictAcross H hYsub,
      sum_union (disjoint_restrictUp_restrictAcross H S Y Y)]
  have hcutUp_sum_w : ∑ e ∈ H.cutUp S, x₀ e = u₁ + u₂ + ∑ e ∈ Cup, x₀ e := by
    rw [hcutUp_part, sum_union hdisj_up_C, sum_union hdisj_up_XY]
  have hcutAc_sum_w : ∑ e ∈ H.cutAcross S, x₀ e = v₂ + v₁ + ∑ e ∈ Cac, x₀ e := by
    rw [hcutAc_part, sum_union hdisj_ac_C, sum_union hdisj_ac_XY]
  have hCup_nn : 0 ≤ ∑ e ∈ Cup, x₀ e := sum_nonneg fun e _ => hx₀.2.2.1 e
  have hCac_nn : 0 ≤ ∑ e ∈ Cac, x₀ e := sum_nonneg fun e _ => hx₀.2.2.1 e
  have hCac_le : ∑ e ∈ Cac, x₀ e ≤ ε_η :=
    (sum_le_sum_of_subset_of_nonneg inter_subset_left fun e _ _ => hx₀.2.2.1 e).trans hC_le
  have hu12_le : u₁ + u₂ ≤ 1 + ε_η := by linarith only [hcutUp_sum_w, hcutUp_le, hCup_nn]
  have hv12_le : v₁ + v₂ ≤ 1 + 2 * ε_η := by linarith only [hcutAc_sum_w, hcutAc_le, hCac_nn]
  have hu₁_ge : 1 - ε_η - v₂ ≤ u₁ := by linarith only [hX_split_w, hX_ge]
  have hv₁_ge : 1 - 2 * ε_η - v₂ ≤ v₁ := by linarith only [hcutAc_sum_w, hcutAc_ge, hCac_le]
  have hu₂_ge : v₂ - 3 * ε_η ≤ u₂ := by linarith only [hY_split_w, hY_ge, hv12_le]
  have hv₂_le : v₂ ≤ 1 + ε_η := by linarith only [hX_split_w, hX_le, hu₁_nn]
  have hquad : (1 - v₂) ^ 2 + v₂ ^ 2 - 3 * ε_η - 4 * ε_η ^ 2 ≤ u₁ * v₁ + u₂ * v₂ := by
    have hu₂v₂ : v₂ ^ 2 - 3 * ε_η * v₂ ≤ u₂ * v₂ := by nlinarith only [hu₂_ge, hv₂_nn]
    by_cases hv₂1 : v₂ ≤ 1
    · have ht_nn : 0 ≤ 1 - v₂ := by linarith only [hv₂1]
      have hu₁v₁ : (1 - v₂) ^ 2 - 3 * ε_η * (1 - v₂) ≤ u₁ * v₁ := by
        have htr := nonneg_trunc_mul_ge ht_nn ht_nn hε_nn (by linarith only [hε_nn] : (0 : ℝ) ≤ 2 * ε_η)
        have h1 : max ((1 - v₂) - ε_η) 0 ≤ u₁ := max_le (by linarith only [hu₁_ge]) hu₁_nn
        have h2 : max ((1 - v₂) - 2 * ε_η) 0 ≤ v₁ := max_le (by linarith only [hv₁_ge]) hv₁_nn
        have hmul := mul_le_mul h1 h2 (le_max_right _ _) hu₁_nn
        nlinarith only [htr, hmul]
      have hsq_nn : 0 ≤ ε_η ^ 2 := sq_nonneg ε_η
      nlinarith only [hu₁v₁, hu₂v₂, hsq_nn]
    · have hu₁v₁ : 0 ≤ u₁ * v₁ := mul_nonneg hu₁_nn hv₁_nn
      have hsq : (1 - v₂) ^ 2 ≤ ε_η ^ 2 := by nlinarith only [hv₂1, hv₂_le]
      nlinarith only [hu₁v₁, hu₂v₂, hsq, hv₂_le, hε_nn]
  have hPν_ge : (1 - v₂) ^ 2 + v₂ ^ 2 - epsM'' - 8 * ε_η - 2 * epsM'' * ε_η - 9 * ε_η ^ 2 ≤
      prob ν (fun T => (X ∩ T).card = 1 ∧ (Y ∩ T).card = 1) := by
    have h1 : epsM'' * (v₁ + v₂) ≤ epsM'' * (1 + 2 * ε_η) :=
      mul_le_mul_of_nonneg_left hv12_le hepsM''_nn
    have h2 : (5 * ε_η) * (u₁ + u₂) ≤ (5 * ε_η) * (1 + ε_η) :=
      mul_le_mul_of_nonneg_left hu12_le (by linarith only [hε_nn])
    linarith only [hPν_split, hterm1, hterm2, hquad, h1, h2]
  -- Step 6: Multiply by `P_{μE}[C_T = 0]` using `P[C_T = 0] * X ≥ X - (1 - P[C_T = 0])`.
  have hhappy_ge : prob μE (fun T => (C ∩ T).card = 0) *
      prob ν (fun T => (X ∩ T).card = 1 ∧ (Y ∩ T).card = 1) ≤ prob μE (H.IsHappy S) := by
    rw [← prob_and_eq_mul_cond hP_C0_pos]
    exact prob_mono hprobE fun T ⟨hC0, hX1, hY1⟩ => hhappy_of T hX1 hY1 hC0
  have hPν_le1 : prob ν (fun T => (X ∩ T).card = 1 ∧ (Y ∩ T).card = 1) ≤ 1 :=
    prob_le_one (cond_isProbMeasure hprobE hP_C0_pos) _
  have hPν_nn : 0 ≤ prob ν (fun T => (X ∩ T).card = 1 ∧ (Y ∩ T).card = 1) :=
    prob_nonneg (cond_isProbMeasure hprobE hP_C0_pos) _
  have hstep : prob ν (fun T => (X ∩ T).card = 1 ∧ (Y ∩ T).card = 1) - (epsM + 3 * ε_η) ≤
      prob μE (fun T => (C ∩ T).card = 0) *
        prob ν (fun T => (X ∩ T).card = 1 ∧ (Y ∩ T).card = 1) := by
    have h1 : (1 - (epsM + 3 * ε_η)) * prob ν (fun T => (X ∩ T).card = 1 ∧ (Y ∩ T).card = 1) ≤
        prob μE (fun T => (C ∩ T).card = 0) *
          prob ν (fun T => (X ∩ T).card = 1 ∧ (Y ∩ T).card = 1) :=
      mul_le_mul_of_nonneg_right hP_C0 hPν_nn
    have h2 : (epsM + 3 * ε_η) * prob ν (fun T => (X ∩ T).card = 1 ∧ (Y ∩ T).card = 1) ≤
        epsM + 3 * ε_η :=
      mul_le_of_le_one_right (by unfold epsM; linarith only [hε_nn]) hPν_le1
    linarith only [h1, h2]
  have hsmall : 2 * epsM'' * ε_η + 9 * ε_η ^ 2 ≤ (9 / 2 : ℝ) * ε_η := by
    have hbound : 2 * epsM'' + 9 * ε_η ≤ 9 / 2 := by
      dsimp only [epsM'']
      unfold epsM at hε ⊢; linarith only [hε, hε_nn]
    nlinarith only [hbound, hε_nn]
  have hfinal : (1 - v₂) ^ 2 + v₂ ^ 2 - 2 * epsM - 17 * ε_η ≤
      (1 - v₂) ^ 2 + v₂ ^ 2 - epsM'' - 8 * ε_η - 2 * epsM'' * ε_η - 9 * ε_η ^ 2 -
        (epsM + 3 * ε_η) := by
    unfold epsM'' at hsmall ⊢
    linarith only [hsmall]
  linarith only [hfinal, hPν_ge, hstep, hhappy_ge]

/-- **Lemma 7.10** (`lem:uhappy`, `payment.tex:882–887`):
Let `S ∈ ℋ` be a polygon cut with polygon parent `Ŝ = H.parent S`. If `S` is the leftmost or
rightmost child of `Ŝ`, then
`P[S is happy | ℛ_{Ŝ}] ≥ (1 - x(A→))² + (x(A→))² - 2 ε_M - 17 ε_η`.

Departure from the paper: the proof repairs the invalid sign step at `payment.tex:922–935`
using `nonneg_trunc_mul_ge`. See `corrections/paper.md`, "Lemma 7.10, products of lower bounds". -/
theorem lemma_7_10 (H : Hierarchy x₀ u₀ v₀ ε_η) {μ : Finset (Sym2 V) → ℝ}
    (hx₀ : IsHeldKarpFeasible x₀) (hmax : IsMaxEntropyDist H.E x₀ μ)
    (hε : 660 * ε_η < epsM)
    {S : Finset V} (hS : S ∈ H.polygonCuts) (hne : S ≠ H.root)
    (hP : H.parent S ∈ H.polygonCuts)
    (hlr : S = H.polyFirst (H.parent S) ∨ S = H.polyLast (H.parent S)) :
    (1 - ∑ e ∈ H.restrictAcross S (H.polyA S), x₀ e) ^ 2 +
      (∑ e ∈ H.restrictAcross S (H.polyA S), x₀ e) ^ 2 - 2 * epsM - 17 * ε_η ≤
      prob (condRand μ (redBotCanonical H μ (H.parent S))) (H.IsHappy S) := by
  rw [condRand_redBotCanonical_of_lt H hx₀ hmax hε hP]
  exact prob_happy_cond_maxFlowEvent_ge_of_sides H hx₀ hmax hε hS hne hP hlr (Or.inl ⟨rfl, rfl⟩)

/-- Symmetric counterpart of Lemma 7.10 (`lem:uhappy`) with `B→` in place of `A→` (used when
`x(B→) ≥ x(A→)` in Lemma 7.9). -/
theorem lemma_7_10_B (H : Hierarchy x₀ u₀ v₀ ε_η) {μ : Finset (Sym2 V) → ℝ}
    (hx₀ : IsHeldKarpFeasible x₀) (hmax : IsMaxEntropyDist H.E x₀ μ)
    (hε : 660 * ε_η < epsM)
    {S : Finset V} (hS : S ∈ H.polygonCuts) (hne : S ≠ H.root)
    (hP : H.parent S ∈ H.polygonCuts)
    (hlr : S = H.polyFirst (H.parent S) ∨ S = H.polyLast (H.parent S)) :
    (1 - ∑ e ∈ H.restrictAcross S (H.polyB S), x₀ e) ^ 2 +
      (∑ e ∈ H.restrictAcross S (H.polyB S), x₀ e) ^ 2 - 2 * epsM - 17 * ε_η ≤
      prob (condRand μ (redBotCanonical H μ (H.parent S))) (H.IsHappy S) := by
  rw [condRand_redBotCanonical_of_lt H hx₀ hmax hε hP]
  exact prob_happy_cond_maxFlowEvent_ge_of_sides H hx₀ hmax hε hS hne hP hlr (Or.inr ⟨rfl, rfl⟩)

/-- **Lemma 7.9** (`lem:leftmostISright`, `payment.tex:832–877`):
Let `S ∈ ℋ` be a polygon cut with polygon parent `Ŝ = H.parent S`. If `S` is the leftmost or
rightmost child of `Ŝ` and `660 * ε_η < epsM` (in particular whenever `ε_η ≤ 10⁻¹⁰` since
`ε_M = 1 / 4000`), then for `paymentSetup H μ`,
`E[I_S→] ≤ 0.31 β p`. -/
theorem lemma_7_9 (H : Hierarchy x₀ u₀ v₀ ε_η) {μ : Finset (Sym2 V) → ℝ}
    (hx₀ : IsHeldKarpFeasible x₀) (hmax : IsMaxEntropyDist H.E x₀ μ)
    (hε : 660 * ε_η < epsM) (hβ : 0 ≤ β)
    {S : Finset V} (hS : S ∈ H.polygonCuts) (hne : S ≠ H.root)
    (hP : H.parent S ∈ H.polygonCuts)
    (hlr : S = H.polyFirst (H.parent S) ∨ S = H.polyLast (H.parent S)) :
    expect μ (increaseBotAcross H μ β (paymentSetup H μ) S) ≤
      (31 / 100 : ℝ) * β * pConst := by
  have hε_nn : 0 ≤ ε_η := hierarchy_epsEta_nonneg H hx₀
  set aA := ∑ e ∈ H.restrictAcross S (H.polyA S), x₀ e
  set aB := ∑ e ∈ H.restrictAcross S (H.polyB S), x₀ e
  set aC := ∑ e ∈ H.restrictAcross S (H.polyC S), x₀ e
  set a := max aA aB
  have ha_nn : 0 ≤ a := le_max_of_le_left (sum_nonneg fun e _ => hx₀.2.2.1 e)
  have haA_le : aA ≤ 1 + ε_η :=
    (sum_le_sum_of_subset_of_nonneg inter_subset_left fun e _ _ => hx₀.2.2.1 e).trans
      (polyA_weight_le H hx₀ hS)
  have haB_le : aB ≤ 1 + ε_η :=
    (sum_le_sum_of_subset_of_nonneg inter_subset_left fun e _ _ => hx₀.2.2.1 e).trans
      (polyB_weight_le H hx₀ hS)
  have ha_le : a ≤ 1 + ε_η := max_le haA_le haB_le
  have haC_le : aC ≤ ε_η :=
    (sum_le_sum_of_subset_of_nonneg inter_subset_left fun e _ _ => hx₀.2.2.1 e).trans
      (H.polyC_weight_le hS)
  have hprobE : IsProbMeasure (condRand μ (maxFlowEvent H μ (H.parent S))) :=
    isProbMeasure_condRand_maxFlowEvent hx₀ hmax hP hε
  have hhappy_ge : (1 - a) ^ 2 + a ^ 2 - 2 * epsM - 17 * ε_η ≤
      prob (condRand μ (maxFlowEvent H μ (H.parent S))) (H.IsHappy S) := by
    rw [← condRand_redBotCanonical_of_lt H hx₀ hmax hε hP]
    by_cases hAB : aB ≤ aA
    · have haeq : a = aA := max_eq_left hAB
      rw [haeq]
      exact lemma_7_10 H hx₀ hmax hε hS hne hP hlr
    · have haeq : a = aB := max_eq_right (le_of_not_ge hAB)
      rw [haeq]
      exact lemma_7_10_B H hx₀ hmax hε hS hne hP hlr
  have hnotHappy_le :
      prob (condRand μ (maxFlowEvent H μ (H.parent S))) (fun T => ¬ H.IsHappy S T) ≤
        2 * a * (1 - a) + 2 * epsM + 17 * ε_η := by
    have hcomp := prob_add_prob_not hprobE (H.IsHappy S)
    nlinarith only [hcomp, hhappy_ge]
  have hnotHappy_le1 :
      prob (condRand μ (maxFlowEvent H μ (H.parent S))) (fun T => ¬ H.IsHappy S T) ≤ 1 :=
    prob_le_one hprobE _
  have hnotHappy_nn :
      0 ≤ prob (condRand μ (maxFlowEvent H μ (H.parent S))) (fun T => ¬ H.IsHappy S T) :=
    prob_nonneg hprobE _
  -- Bound `a * P[¬ happy] ≤ 8 / 27 + 2 * epsM + 17 * ε_η` for all `0 ≤ a ≤ 1 + ε_η`.
  have ha_mul_le : a * (2 * a * (1 - a) + 2 * epsM + 17 * ε_η) ≤
      8 / 27 + 2 * epsM + 17 * ε_η := by
    have hcub : 2 * a ^ 2 * (1 - a) ≤ 8 / 27 := by
      have hfac : 8 / 27 - 2 * a ^ 2 * (1 - a) = 2 * (a - 2 / 3) ^ 2 * (a + 1 / 3) := by ring
      have hnn : 0 ≤ 2 * (a - 2 / 3) ^ 2 * (a + 1 / 3) :=
        mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (by linarith only [ha_nn])
      linarith only [hfac, hnn]
    by_cases ha1 : a ≤ 1
    · have hlin : (2 * epsM + 17 * ε_η) * a ≤ 2 * epsM + 17 * ε_η :=
        mul_le_of_le_one_right (by unfold epsM; linarith only [hε_nn]) ha1
      nlinarith only [hcub, hlin]
    · have hcub_neg : 2 * a ^ 2 * (1 - a) ≤ 0 := by nlinarith only [ha1, ha_nn]
      have hlin_err : (2 * epsM + 17 * ε_η) * (a - 1) ≤ 8 / 27 := by
        have h1 : 2 * epsM + 17 * ε_η ≤ 1 := by unfold epsM at hε ⊢; linarith only [hε, hε_nn]
        have h2 : a - 1 ≤ 8 / 27 := by unfold epsM at hε; linarith only [ha_le, hε]
        have h3 : 0 ≤ 2 * epsM + 17 * ε_η := by unfold epsM; linarith only [hε_nn]
        have h4 : 0 ≤ a - 1 := by linarith only [ha1]
        nlinarith only [h1, h2, h3, h4]
      nlinarith only [hcub_neg, hlin_err]
  have hmain := expect_increaseBotAcross_le_of_polyParent_all H hx₀ hmax hε hβ
    (setup := paymentSetup H μ) rfl hS hne hP
  have hcoeff_nn : 0 ≤ (1 + ε_η) * β * pConst :=
    mul_nonneg (mul_nonneg (by linarith only [hε_nn]) hβ) pConst_pos.le
  have hinner : (a + aC) * prob (condRand μ (maxFlowEvent H μ (H.parent S))) (fun T => ¬ H.IsHappy S T) ≤
      8 / 27 + 2 * epsM + 18 * ε_η := by
    have h1 : a * prob (condRand μ (maxFlowEvent H μ (H.parent S))) (fun T => ¬ H.IsHappy S T) ≤
        8 / 27 + 2 * epsM + 17 * ε_η :=
      (mul_le_mul_of_nonneg_left hnotHappy_le ha_nn).trans ha_mul_le
    have h2 : aC * prob (condRand μ (maxFlowEvent H μ (H.parent S))) (fun T => ¬ H.IsHappy S T) ≤
        ε_η := by
      have haC_nn : 0 ≤ aC := sum_nonneg fun e _ => hx₀.2.2.1 e
      exact (mul_le_of_le_one_right haC_nn hnotHappy_le1).trans haC_le
    linarith only [h1, h2]
  have hnum : (1 + ε_η) * (8 / 27 + 2 * epsM + 18 * ε_η) ≤ 31 / 100 := by
    unfold epsM at hε ⊢
    nlinarith only [hε, hε_nn]
  have hstep1 : (1 + ε_η) * β * pConst * (a + aC) *
      prob (condRand μ (maxFlowEvent H μ (H.parent S))) (fun T => ¬ H.IsHappy S T) ≤
      (1 + ε_η) * β * pConst * (8 / 27 + 2 * epsM + 18 * ε_η) := by
    have heq : (1 + ε_η) * β * pConst * (a + aC) *
        prob (condRand μ (maxFlowEvent H μ (H.parent S))) (fun T => ¬ H.IsHappy S T) =
        ((1 + ε_η) * β * pConst) *
          ((a + aC) * prob (condRand μ (maxFlowEvent H μ (H.parent S))) (fun T => ¬ H.IsHappy S T)) := by
      ring
    rw [heq]
    exact mul_le_mul_of_nonneg_left hinner hcoeff_nn
  have hstep2 : (1 + ε_η) * β * pConst * (8 / 27 + 2 * epsM + 18 * ε_η) ≤
      (31 / 100 : ℝ) * β * pConst := by
    have hβp_nn : 0 ≤ β * pConst := mul_nonneg hβ pConst_pos.le
    have h := mul_le_mul_of_nonneg_right hnum hβp_nn
    linarith only [h]
  exact hmain.trans (hstep1.trans hstep2)

end LeftmostRightmost

end MetricTSP

end -- public section
