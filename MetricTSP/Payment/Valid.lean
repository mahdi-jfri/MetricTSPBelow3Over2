module

public import MetricTSP.Payment.Concrete

import MetricTSP.Payment.TwoTwoProb
import MetricTSP.Payment.Basic
import MetricTSP.GoodEdges.Lemma517
import MetricTSP.Hierarchy.Basic
import MetricTSP.Prelim.StronglyRayleigh
import MetricTSP.Gurvits.UpDownTruncation
import MetricTSP.Gurvits.CondCount
import MetricTSP.MaxFlow.SRBounds
import MetricTSP.Cited.Proofs.Fact211
import MetricTSP.Cited.Proofs.Hoeffding
import MetricTSP.Cited.Proofs.Hurwitz
import MetricTSP.Cited.Proofs.RankSeq
import MetricTSP.Cited.Proofs.StronglyRayleigh
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Validity of the concrete Section 7 payment setup (`isValidPaymentSetup_paymentSetup`)

This file completes the 2-2 happiness probability lower bound for good top edge bundles and proves
that the concrete Section 7 payment setup `paymentSetup H μ` (`MetricTSP/Payment/Concrete.lean`)
satisfies `IsValidPaymentSetup H μ (paymentSetup H μ)`:

* `prob_isTwoTwoHappy_of_gt_half`: for any top edge bundle with `x_e > 1 / 2 + ε_{1/2}`,
  `pConst ≤ P_μ[IsTwoTwoHappy H u v]` (conditioning on `u, v, u ∪ v` trees).
* `prob_isTwoTwoHappy_of_not_isHalfEdge` and `prob_isTwoTwoHappy_of_isGoodTopBundle`: every good
  top edge bundle `(u, v)` satisfies `pConst ≤ P_μ[IsTwoTwoHappy H u v]`, uniformly covering
  both half and non-half edges as well as the case `¬ HasDegreePartition H u` (see `README.md`,
  "Where the proof departs from the paper").
* `topRedEvent_case3_iff_is222Happy`: when `case3Pair H μ u = some (v₁, v₂)` and `v ∈ {v₁, v₂}`,
  `¬ IsProbCase1 H μ u` and `¬ IsProbCase2 H μ u` force both `(u, v₁)` and `(u, v₂)` to be good
  and not 2-1-1 good, so `topRedEvent (topHappy H μ) (case3Pair H μ) u v T ↔ Is222Happy H v₁ u v₂ T`.
* `badEdgesSpecFor_of_theorem_5_14` and `badEdgesSpec_of_theorem_5_14`: discharge
  `Payment.BadEdgesSpecFor` and `Payment.BadEdgesSpec` from **Theorem 5.14**
  (`MetricTSP/GoodEdges/Lemma517.lean`).
* `isValidPaymentSetup_paymentSetup`: proves `IsValidPaymentSetup H μ (paymentSetup H μ)` from
  `isValidPaymentSetup_ofTop`.
-/

namespace MetricTSP

open Finset

public section

variable {V : Type} [Fintype V] [DecidableEq V]
variable {x₀ : Sym2 V → ℝ} {u₀ v₀ : V} {ε_η : ℝ}

/-! ### Non-half case 2 (`x_e > 1 / 2 + epsHalf`) and general good top bundle bound -/

/-- Case 2 of non-half 2-2 happiness (`1 / 2 + ε_{1/2} < x_e`): conditioning on `u, v` trees and
`u ∪ v` tree (`e_T = 1`) yields `pConst ≤ P_μ[IsTwoTwoHappy H u v]`. -/
theorem prob_isTwoTwoHappy_of_gt_half (H : Hierarchy x₀ u₀ v₀ ε_η)
    {μ : Finset (Sym2 V) → ℝ} (hx₀ : IsHeldKarpFeasible x₀)
    (hmax : IsMaxEntropyDist H.E x₀ μ) (hε : ε_η ≤ 1 / 10 ^ 10)
    {S u v : Finset V} (hu : u ∈ H.children S) (hv : v ∈ H.children S) (huv : u ≠ v)
    (hxe_gt : 1 / 2 + epsHalf < H.bundleWeight (H.topBundle u v)) :
    pConst ≤ prob μ (IsTwoTwoHappy H u v) := by
  have huC : u ∈ H.cuts := H.children_subset_cuts S hu
  have hvC : v ∈ H.cuts := H.children_subset_cuts S hv
  have hdisj_uv : Disjoint u v := H.children_pairwiseDisjoint S hu hv huv
  have hnotdiag : ∀ e ∈ H.E, ¬ e.IsDiag := fun _ he => H.mem_E_not_isDiag he
  let eB : Finset (Sym2 V) := H.topBundle u v
  let U : Finset (Sym2 V) := cut H.E u \ eB
  let W : Finset (Sym2 V) := cut H.E v \ eB
  have heB_eq : eB = edgesBetween H.E u v := rfl
  have heB_sub_u : eB ⊆ cut H.E u := Payment.edgesBetween_subset_cut_left H.E hdisj_uv
  have heB_sub_v : eB ⊆ cut H.E v := Payment.edgesBetween_subset_cut_right H.E hdisj_uv
  have heB_sub_E : eB ⊆ H.E := heB_sub_u.trans (Finset.filter_subset _ _)
  have hU_sub_E : U ⊆ H.E := sdiff_subset.trans (Finset.filter_subset _ _)
  have hW_sub_E : W ⊆ H.E := sdiff_subset.trans (Finset.filter_subset _ _)
  have hdisj_Ue : Disjoint U eB := disjoint_sdiff_self_left
  have hdisj_We : Disjoint W eB := disjoint_sdiff_self_left
  have hdisj_UW : Disjoint U W := by
    rw [Finset.disjoint_left]
    intro e heU heW
    rcases mem_sdiff.mp heU with ⟨heu, hneB⟩
    rcases mem_sdiff.mp heW with ⟨hev, _⟩
    exact hneB (by
      induction e using Sym2.ind with
      | _ a b =>
        rcases mem_cut.mp heu with ⟨heE, ⟨hau, hbu⟩ | ⟨hbu, hau⟩⟩ <;>
        rcases mem_cut.mp hev with ⟨_, ⟨hav, hbv⟩ | ⟨hbv, hav⟩⟩
        · exact absurd hav (Finset.disjoint_left.mp hdisj_uv hau)
        · exact mem_edgesBetween.mpr ⟨heE, Or.inl ⟨hau, hbv⟩⟩
        · exact mem_edgesBetween.mpr ⟨heE, Or.inr ⟨hbu, hav⟩⟩
        · exact absurd hbv (Finset.disjoint_left.mp hdisj_uv hbu))
  have hdisj_U_eu : Disjoint U (edgesIn H.E u) :=
    (Payment.disjoint_edgesIn_cut H.E u).symm.mono_left sdiff_subset
  have hdisj_W_ev : Disjoint W (edgesIn H.E v) :=
    (Payment.disjoint_edgesIn_cut H.E v).symm.mono_left sdiff_subset
  have hdisj_U_ev : Disjoint U (edgesIn H.E v) := by
    rw [Finset.disjoint_left]
    intro e heU hev
    rcases mem_sdiff.mp heU with ⟨heu, _⟩
    induction e using Sym2.ind with
    | _ a b =>
      rcases mem_edgesIn.mp hev with ⟨_, hav, hbv⟩
      rcases mem_cut.mp heu with ⟨_, ⟨hau, _⟩ | ⟨hbu, _⟩⟩
      · exact Finset.disjoint_left.mp hdisj_uv hau hav
      · exact Finset.disjoint_left.mp hdisj_uv hbu hbv
  have hdisj_W_eu : Disjoint W (edgesIn H.E u) := by
    rw [Finset.disjoint_left]
    intro e heW heu
    rcases mem_sdiff.mp heW with ⟨hev, _⟩
    induction e using Sym2.ind with
    | _ a b =>
      rcases mem_edgesIn.mp heu with ⟨_, hau, hbu⟩
      rcases mem_cut.mp hev with ⟨_, ⟨hav, _⟩ | ⟨hbv, _⟩⟩
      · exact Finset.disjoint_left.mp hdisj_uv hau hav
      · exact Finset.disjoint_left.mp hdisj_uv hbu hbv
  have hdisj_eB_eu : Disjoint eB (edgesIn H.E u) :=
    (Payment.disjoint_edgesIn_cut H.E u).symm.mono_left heB_sub_u
  have hdisj_eB_ev : Disjoint eB (edgesIn H.E v) :=
    (Payment.disjoint_edgesIn_cut H.E v).symm.mono_left heB_sub_v
  have hsum_u : (∑ e ∈ U, x₀ e) + ∑ e ∈ eB, x₀ e = ∑ e ∈ cut H.E u, x₀ e := by
    rw [← sum_union hdisj_Ue, sdiff_union_of_subset heB_sub_u]
  have hsum_v : (∑ e ∈ W, x₀ e) + ∑ e ∈ eB, x₀ e = ∑ e ∈ cut H.E v, x₀ e := by
    rw [← sum_union hdisj_We, sdiff_union_of_subset heB_sub_v]
  have hu_ge : 2 ≤ ∑ e ∈ cut H.E u, x₀ e := H.two_le_cut_of_isHeldKarpFeasible hx₀ huC
  have hv_ge : 2 ≤ ∑ e ∈ cut H.E v, x₀ e := H.two_le_cut_of_isHeldKarpFeasible hx₀ hvC
  have hu_le : ∑ e ∈ cut H.E u, x₀ e ≤ 2 + ε_η := H.nearMinCut u huC
  have hv_le : ∑ e ∈ cut H.E v, x₀ e ≤ 2 + ε_η := H.nearMinCut v hvC
  let μ₂ := cond μ (fun T => IsTreeOn H.E u T ∧ IsTreeOn H.E v T)
  have hpuv_ge : 1 - ε_η ≤ prob μ (fun T => IsTreeOn H.E u T ∧ IsTreeOn H.E v T) :=
    prob_both_trees_ge H hx₀ hmax hε huC hvC
  have hpuv_pos : 0 < prob μ (fun T => IsTreeOn H.E u T ∧ IsTreeOn H.E v T) := by linarith
  obtain ⟨hμ₂_tree, hμ₂_SR, _, hμ₂_exp⟩ :=
    twoTree_cond_props H hx₀ hmax hε hu hv huv
  have hμ₂_U := hμ₂_exp U hU_sub_E hdisj_U_eu hdisj_U_ev
  have hμ₂_W := hμ₂_exp W hW_sub_E hdisj_W_eu hdisj_W_ev
  have hμ₂_e := hμ₂_exp eB heB_sub_E hdisj_eB_eu hdisj_eB_ev
  have hne_uv : (u ∪ v).Nonempty := (H.nonempty u huC).mono subset_union_left
  have hdisj_eB_union : Disjoint (edgesIn H.E u ∪ edgesIn H.E v) eB :=
    Finset.disjoint_union_left.mpr ⟨hdisj_eB_eu.symm, hdisj_eB_ev.symm⟩
  have hcard_edgesIn_uv : ∀ T, μ₂ T ≠ 0 →
      (edgesIn H.E (u ∪ v) ∩ T).card = (u.card - 1) + (v.card - 1) + (eB ∩ T).card ∧
      (eB ∩ T).card ≤ 1 ∧
      (IsTreeOn H.E (u ∪ v) T ↔ (eB ∩ T).card = 1) := by
    intro T hT
    have htreesT : IsTreeOn H.E u T ∧ IsTreeOn H.E v T := by
      by_contra hne
      exact hT (by classical dsimp only [μ₂]; simp [cond, hne])
    have hsplit : (edgesIn H.E (u ∪ v) ∩ T).card =
        (edgesIn H.E u ∩ T).card + (edgesIn H.E v ∩ T).card + (eB ∩ T).card := by
      rw [Payment.edgesIn_union_eq H.E, ← heB_eq, union_inter_distrib_right,
        card_union_of_disjoint (hdisj_eB_union.mono inter_subset_left inter_subset_left),
        union_inter_distrib_right,
        card_union_of_disjoint
          ((Payment.disjoint_edgesIn_of_disjoint hdisj_uv).mono inter_subset_left inter_subset_left)]
    have htu : (edgesIn H.E u ∩ T).card = u.card - 1 := htreesT.1
    have htv : (edgesIn H.E v ∩ T).card = v.card - 1 := htreesT.2
    rw [htu, htv] at hsplit
    have hle := isSpanningTree_edgesIn_card_le hnotdiag (hμ₂_tree.2 T hT) hne_uv
    have hcu : 1 ≤ u.card := (H.nonempty u huC).card_pos
    have hcv : 1 ≤ v.card := (H.nonempty v hvC).card_pos
    have hcuv : (u ∪ v).card = u.card + v.card := card_union_of_disjoint hdisj_uv
    refine ⟨hsplit, by omega, ?_⟩
    unfold IsTreeOn
    omega
  have hprob_uv_eq : prob μ₂ (IsTreeOn H.E (u ∪ v)) = expect μ₂ (fun T => ((eB ∩ T).card : ℝ)) := by
    classical
    simp only [prob, expect]
    refine sum_congr rfl fun T _ => ?_
    by_cases hT : μ₂ T = 0
    · simp [hT]
    · have ⟨_, hle1, hiff⟩ := hcard_edgesIn_uv T hT
      by_cases h1 : (eB ∩ T).card = 1
      · simp [hiff.mpr h1, h1]
      · have h0 : (eB ∩ T).card = 0 := by omega
        simp [mt hiff.mp h1, h0]
  have hp_uv_ge : 1 / 2 + epsHalf - (3 / 2) * ε_η ≤ prob μ₂ (IsTreeOn H.E (u ∪ v)) := by
    rw [hprob_uv_eq]
    have : H.bundleWeight eB = ∑ e ∈ eB, x₀ e := rfl
    linarith [hμ₂_e.1]
  have hp_uv_pos : 0 < prob μ₂ (IsTreeOn H.E (u ∪ v)) := by
    rw [epsHalf_eq] at hp_uv_ge; linarith
  let ν := cond μ₂ (IsTreeOn H.E (u ∪ v))
  have hν_tree : IsSpanningTreeDist H.E ν := Payment.isSpanningTreeDist_cond hμ₂_tree hp_uv_pos
  have hν_SR : IsStronglyRayleigh ν := by
    have hcond_eq : ν = cond μ₂ (fun T => (T ∩ edgesIn H.E (u ∪ v)).card = (u ∪ v).card - 1) :=
      cond_congr_support fun T _ => by simp only [IsTreeOn, inter_comm]
    rw [hcond_eq]
    refine srClosedMaxCard (Sym2 V) μ₂ (edgesIn H.E (u ∪ v)) ((u ∪ v).card - 1)
      hμ₂_tree.1 hμ₂_SR ?_ ?_
    · intro T hT
      rw [inter_comm]
      exact isSpanningTree_edgesIn_card_le hnotdiag (hμ₂_tree.2 T hT) hne_uv
    · convert hp_uv_pos using 2
      ext T; simp only [IsTreeOn, inter_comm]
  have hq3_eq : ((u ∪ v).card - 1 : ℝ) - expect μ₂ (fun T => ((edgesIn H.E (u ∪ v) ∩ T).card : ℝ)) =
      1 - expect μ₂ (fun T => ((eB ∩ T).card : ℝ)) := by
    have hcu : 1 ≤ u.card := (H.nonempty u huC).card_pos
    have hcv : 1 ≤ v.card := (H.nonempty v hvC).card_pos
    have hcuv : (u ∪ v).card = u.card + v.card := card_union_of_disjoint hdisj_uv
    have hE : expect μ₂ (fun T => ((edgesIn H.E (u ∪ v) ∩ T).card : ℝ)) =
        ((u.card - 1 : ℕ) : ℝ) + ((v.card - 1 : ℕ) : ℝ) +
          expect μ₂ (fun T => ((eB ∩ T).card : ℝ)) := by
      simp only [expect]
      have h1 : ∑ T : Finset (Sym2 V), μ₂ T * ((edgesIn H.E (u ∪ v) ∩ T).card : ℝ) =
          ∑ T : Finset (Sym2 V),
            (μ₂ T * (((u.card - 1 : ℕ) : ℝ) + ((v.card - 1 : ℕ) : ℝ)) +
              μ₂ T * ((eB ∩ T).card : ℝ)) := by
        refine sum_congr rfl fun T _ => ?_
        by_cases hT : μ₂ T = 0
        · simp [hT]
        · rw [(hcard_edgesIn_uv T hT).1]; push_cast; ring
      rw [h1, sum_add_distrib, ← sum_mul, hμ₂_tree.1.2, one_mul]
    rw [hE]
    have hcast : ((u ∪ v).card : ℝ) - 1 = ((u.card - 1 : ℕ) : ℝ) + ((v.card - 1 : ℕ) : ℝ) + 1 := by
      rw [hcuv, Nat.cast_add, Nat.cast_sub hcu, Nat.cast_sub hcv]; push_cast; ring
    linarith
  have hdisj_U_euv : Disjoint U (edgesIn H.E (u ∪ v)) := by
    rw [Payment.edgesIn_union_eq H.E, ← heB_eq]
    exact Finset.disjoint_union_right.mpr
      ⟨Finset.disjoint_union_right.mpr ⟨hdisj_U_eu, hdisj_U_ev⟩, hdisj_Ue⟩
  have hdisj_W_euv : Disjoint W (edgesIn H.E (u ∪ v)) := by
    rw [Payment.edgesIn_union_eq H.E, ← heB_eq]
    exact Finset.disjoint_union_right.mpr
      ⟨Finset.disjoint_union_right.mpr ⟨hdisj_W_eu, hdisj_W_ev⟩, hdisj_We⟩
  have h12_U := (fact_2_12_tree fact_2_11 hnotdiag hμ₂_tree hμ₂_SR hne_uv hp_uv_pos
    (empty_subset _) hdisj_U_euv).1
  have h12_W := (fact_2_12_tree fact_2_11 hnotdiag hμ₂_tree hμ₂_SR hne_uv hp_uv_pos
    (empty_subset _) hdisj_W_euv).1
  have hEU_lo : 1 - 3 * ε_η ≤ expect ν (fun T => ((U ∩ T).card : ℝ)) := by
    have h1 := h12_U.1
    rw [hq3_eq] at h1
    linarith [hμ₂_U.1, hμ₂_e.1]
  have hEU_hi : expect ν (fun T => ((U ∩ T).card : ℝ)) ≤ 3 / 2 - epsHalf + ε_η := by
    have : H.bundleWeight eB = ∑ e ∈ eB, x₀ e := rfl
    linarith [h12_U.2, hμ₂_U.2]
  have hEW_lo : 1 - 3 * ε_η ≤ expect ν (fun T => ((W ∩ T).card : ℝ)) := by
    have h1 := h12_W.1
    rw [hq3_eq] at h1
    linarith [hμ₂_W.1, hμ₂_e.1]
  have hEW_hi : expect ν (fun T => ((W ∩ T).card : ℝ)) ≤ 3 / 2 - epsHalf + ε_η := by
    have : H.bundleWeight eB = ∑ e ∈ eB, x₀ e := rfl
    linarith [h12_W.2, hμ₂_W.2]
  have hEUW_eq : expect ν (fun T => (((U ∪ W) ∩ T).card : ℝ)) =
      expect ν (fun T => ((U ∩ T).card : ℝ)) + expect ν (fun T => ((W ∩ T).card : ℝ)) := by
    simp only [expect]
    rw [← sum_add_distrib]
    refine sum_congr rfl fun T _ => ?_
    have hcard : ((U ∪ W) ∩ T).card = (U ∩ T).card + (W ∩ T).card := by
      rw [union_inter_distrib_right,
        card_union_of_disjoint (hdisj_UW.mono inter_subset_left inter_subset_left)]
    rw [hcard]; push_cast; ring
  have hp2_ge : (3 / 100 : ℝ) * epsHalf ≤ prob ν (fun T => (U ∩ T).card + (W ∩ T).card = 2) := by
    let νUW := projection ν (U ∪ W)
    have hνUW_prob : IsProbMeasure νUW := isProbMeasure_projection hν_tree.1 (U ∪ W)
    have hνUW_SR : IsStronglyRayleigh νUW := srClosedProjection (Sym2 V) ν (U ∪ W) hν_tree.1 hν_SR
    have hX : IsBernoulliSum (rankSeq νUW) (expect ν (fun T => (((U ∪ W) ∩ T).card : ℝ))) := by
      rw [← expect_projection_card ν (U ∪ W)]
      exact srRankSeq_isBernoulliSum srRankSeqBernoulliSum hνUW_prob hνUW_SR
    have hX2_eq : rankSeq νUW 2 = prob ν (fun T => (U ∩ T).card + (W ∩ T).card = 2) := by
      rw [rankSeq_projection]
      refine prob_congr fun T _ => ?_
      rw [inter_comm, union_inter_distrib_right,
        card_union_of_disjoint (hdisj_UW.mono inter_subset_left inter_subset_left)]
    rw [← hX2_eq]
    let q : ℝ := expect ν (fun T => (((U ∪ W) ∩ T).card : ℝ))
    have hq_lo : 3 / 2 < q := by dsimp only [q]; rw [hEUW_eq]; linarith
    have hq_hi : q ≤ 3 - epsHalf := by
      dsimp only [q]; rw [hEUW_eq, epsHalf_eq] at *; linarith
    by_cases hq2 : q ≤ 2
    · have hqtr := prob_eq_two_ge_quarter theorem_2_15 hX hq_lo (by linarith)
      rw [epsHalf_eq]; linarith
    · exact Payment.prob_eq_two_gt_two hX epsHalf_pos (by linarith) hq_hi
  have hp2_pos : 0 < prob ν (fun T => (U ∩ T).card + (W ∩ T).card = 2) :=
    lt_of_lt_of_le (by linarith [epsHalf_pos]) hp2_ge
  have hexp910' : (4 / 10 : ℝ) ≤ 1 - Real.exp (-(9 / 10 : ℝ)) := by
    have h1 : (19 / 10 : ℝ) ≤ Real.exp (9 / 10 : ℝ) := by linarith [Real.add_one_le_exp (9 / 10 : ℝ)]
    have h2 : Real.exp (-(9 / 10 : ℝ)) ≤ 10 / 19 := by
      rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]; linarith
    linarith
  have hUge1 : (4 / 10 : ℝ) ≤ prob ν (fun T => 1 ≤ (U ∩ T).card) :=
    hexp910'.trans (prob_card_ge_one_of_sr srClosedProjection srRankSeqBernoulliSum
      hoeffding_theorem_4 hν_tree.1 hν_SR U (by norm_num) (by norm_num) (by linarith))
  have hWge1 : (4 / 10 : ℝ) ≤ prob ν (fun T => 1 ≤ (W ∩ T).card) :=
    hexp910'.trans (prob_card_ge_one_of_sr srClosedProjection srRankSeqBernoulliSum
      hoeffding_theorem_4 hν_tree.1 hν_SR W (by norm_num) (by norm_num) (by linarith))
  have hUle1 : (1 / 4 : ℝ) ≤ prob ν (fun T => (U ∩ T).card ≤ 1) := by
    have hm := markov_card_le_one hν_tree.1 U
    rw [epsHalf_eq] at hEU_hi; linarith
  have hWle1 : (1 / 4 : ℝ) ≤ prob ν (fun T => (W ∩ T).card ≤ 1) := by
    have hm := markov_card_le_one hν_tree.1 W
    rw [epsHalf_eq] at hEW_hi; linarith
  have h55 := (corollary_5_5_one_one srNegativelyAssociated srClosedProjection srClosedTruncation
    theorem_2_10 srRankSeqLogConcave hν_tree.1 hν_SR hdisj_UW
    (by convert hp2_pos using 2; ext T; simp only [inter_comm])
    (ε₁ := 4 / 10) (ε₂ := 1 / 4) (by norm_num) (by norm_num)
    (by convert hUge1 using 2; ext T; simp only [inter_comm])
    (by convert hWge1 using 2; ext T; simp only [inter_comm])
    (by convert hUle1 using 2; ext T; simp only [inter_comm])
    (by convert hWle1 using 2; ext T; simp only [inter_comm])).2 (by norm_num)
  have hcond_ge : (1 / 20 : ℝ) ≤
      prob (cond ν (fun T => (U ∩ T).card + (W ∩ T).card = 2)) (fun T => (U ∩ T).card = 1) := by
    have h1 : (1 / 20 : ℝ) ≤ (4 / 10 : ℝ) * (1 / 4) / 2 := by norm_num
    have h2 := h1.trans ((le_max_left _ _).trans h55)
    have hpred1 : (fun S : Finset (Sym2 V) => (S ∩ U).card + (S ∩ W).card = 2) =
        (fun S : Finset (Sym2 V) => (U ∩ S).card + (W ∩ S).card = 2) := by
      funext S; simp only [inter_comm]
    have hpred2 : (fun S : Finset (Sym2 V) => (S ∩ U).card = 1) =
        (fun S : Finset (Sym2 V) => (U ∩ S).card = 1) := by
      funext S; simp only [inter_comm]
    simpa only [hpred1, hpred2] using h2
  have hν_22 : (1 / 20 : ℝ) * ((3 / 100 : ℝ) * epsHalf) ≤ prob ν (IsTwoTwoHappy H u v) := by
    have hsub : prob ν (fun T => (U ∩ T).card + (W ∩ T).card = 2 ∧ (U ∩ T).card = 1) ≤
        prob ν (IsTwoTwoHappy H u v) := by
      refine Payment.prob_mono_support hν_tree.1 fun T hT ⟨hsum2, hU1⟩ => ?_
      have hμ₂T : μ₂ T ≠ 0 := fun h0 => hT (by classical simp [ν, cond, h0])
      have huvT : IsTreeOn H.E (u ∪ v) T := by
        by_contra hne
        exact hT (by classical dsimp only [ν]; simp [cond, hne])
      have htreesT : IsTreeOn H.E u T ∧ IsTreeOn H.E v T := by
        by_contra hne
        exact hμ₂T (by classical dsimp only [μ₂]; simp [cond, hne])
      have he1T : (eB ∩ T).card = 1 := (hcard_edgesIn_uv T hμ₂T).2.2.mp huvT
      have hu_card : (cut H.E u ∩ T).card = (U ∩ T).card + (eB ∩ T).card := by
        have hsp : cut H.E u = U ∪ eB := (sdiff_union_of_subset heB_sub_u).symm
        rw [hsp, union_inter_distrib_right,
          card_union_of_disjoint (hdisj_Ue.mono inter_subset_left inter_subset_left)]
      have hv_card : (cut H.E v ∩ T).card = (W ∩ T).card + (eB ∩ T).card := by
        have hsp : cut H.E v = W ∪ eB := (sdiff_union_of_subset heB_sub_v).symm
        rw [hsp, union_inter_distrib_right,
          card_union_of_disjoint (hdisj_We.mono inter_subset_left inter_subset_left)]
      exact ⟨by omega, by omega, htreesT.1, htreesT.2⟩
    rw [prob_and_eq_mul_cond hp2_pos] at hsub
    have hmul : (3 / 100 : ℝ) * epsHalf * (1 / 20 : ℝ) ≤
        prob ν (fun T => (U ∩ T).card + (W ∩ T).card = 2) *
          prob (cond ν (fun T => (U ∩ T).card + (W ∩ T).card = 2)) (fun T => (U ∩ T).card = 1) :=
      mul_le_mul hp2_ge hcond_ge (by norm_num) hp2_pos.le
    linarith
  have hμ₂_22 : (1 / 2 : ℝ) * ((1 / 20 : ℝ) * ((3 / 100 : ℝ) * epsHalf)) ≤
      prob μ₂ (IsTwoTwoHappy H u v) := by
    have hsub : prob μ₂ (fun T => IsTreeOn H.E (u ∪ v) T ∧ IsTwoTwoHappy H u v T) ≤
        prob μ₂ (IsTwoTwoHappy H u v) :=
      prob_mono hμ₂_tree.1 fun _ h => h.2
    rw [prob_and_eq_mul_cond hp_uv_pos] at hsub
    have hmul : (1 / 2 : ℝ) * ((1 / 20 : ℝ) * ((3 / 100 : ℝ) * epsHalf)) ≤
        prob μ₂ (IsTreeOn H.E (u ∪ v)) * prob ν (IsTwoTwoHappy H u v) :=
      mul_le_mul (by rw [epsHalf_eq] at hp_uv_ge; linarith) hν_22
        (by linarith [epsHalf_pos]) hp_uv_pos.le
    linarith
  have hμ_22 : (1 - ε_η) * ((1 / 2 : ℝ) * ((1 / 20 : ℝ) * ((3 / 100 : ℝ) * epsHalf))) ≤
      prob μ (IsTwoTwoHappy H u v) := by
    have hsub : prob μ (fun T => (IsTreeOn H.E u T ∧ IsTreeOn H.E v T) ∧ IsTwoTwoHappy H u v T) ≤
        prob μ (IsTwoTwoHappy H u v) :=
      prob_mono hmax.1.1 fun _ h => h.2
    rw [prob_and_eq_mul_cond hpuv_pos] at hsub
    have hmul : (1 - ε_η) * ((1 / 2 : ℝ) * ((1 / 20 : ℝ) * ((3 / 100 : ℝ) * epsHalf))) ≤
        prob μ (fun T => IsTreeOn H.E u T ∧ IsTreeOn H.E v T) * prob μ₂ (IsTwoTwoHappy H u v) :=
      mul_le_mul hpuv_ge hμ₂_22 (by linarith [epsHalf_pos]) hpuv_pos.le
    linarith
  have hfinal : pConst ≤ (1 - ε_η) * ((1 / 2 : ℝ) * ((1 / 20 : ℝ) * ((3 / 100 : ℝ) * epsHalf))) := by
    rw [pConst_eq, epsHalf_eq]; linarith
  exact hfinal.trans hμ_22

/-- For any non-half top edge bundle `(u, v)` (`¬ IsHalfEdge H epsHalf u v`),
`pConst ≤ prob μ (IsTwoTwoHappy H u v)` (`probabilistic.tex:37`), without requiring a degree
partition of `δ(u)` (see `README.md`, "Where the proof departs from the paper"). -/
theorem prob_isTwoTwoHappy_of_not_isHalfEdge (H : Hierarchy x₀ u₀ v₀ ε_η)
    {μ : Finset (Sym2 V) → ℝ} (hx₀ : IsHeldKarpFeasible x₀)
    (hmax : IsMaxEntropyDist H.E x₀ μ) (hε : ε_η ≤ 1 / 10 ^ 10)
    {S u v : Finset V} (hu : u ∈ H.children S) (hv : v ∈ H.children S) (huv : u ≠ v)
    (hnh : ¬ IsHalfEdge H epsHalf u v) :
    pConst ≤ prob μ (IsTwoTwoHappy H u v) := by
  have hcases : H.bundleWeight (H.topBundle u v) < 1 / 2 - epsHalf ∨
      1 / 2 + epsHalf < H.bundleWeight (H.topBundle u v) := by
    unfold IsHalfEdge at hnh
    rw [abs_le, not_and_or, not_le, not_le] at hnh
    rcases hnh with h1 | h2
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  rcases hcases with hlt | hgt
  · exact prob_isTwoTwoHappy_of_lt_half H hx₀ hmax hε hu hv huv hlt
  · exact prob_isTwoTwoHappy_of_gt_half H hx₀ hmax hε hu hv huv hgt

/-- Every (2-2) good top edge bundle `(u, v)` of a degree cut `S ∈ ℋ` is 2-2 happy with
probability at least `p = pConst`. -/
theorem prob_isTwoTwoHappy_of_isGoodTopBundle (H : Hierarchy x₀ u₀ v₀ ε_η)
    {μ : Finset (Sym2 V) → ℝ} (hx₀ : IsHeldKarpFeasible x₀)
    (hmax : IsMaxEntropyDist H.E x₀ μ) (hε : ε_η ≤ 1 / 10 ^ 10)
    {S u v : Finset V} (hu : u ∈ H.children S) (hv : v ∈ H.children S) (huv : u ≠ v)
    (hgood : IsGoodTopBundle H μ epsHalf u v) :
    pConst ≤ prob μ (IsTwoTwoHappy H u v) := by
  by_cases hhalf : IsHalfEdge H epsHalf u v
  · exact prob_isTwoTwoHappy_of_isGood_halfEdge H hx₀ hmax hε
      (H.children_subset_cuts S hu) (H.children_subset_cuts S hv) hhalf hgood
  · exact prob_isTwoTwoHappy_of_not_isHalfEdge H hx₀ hmax hε hu hv huv hhalf

/-! ### Validity of `paymentSetup H μ` (`isValidPaymentSetup_paymentSetup`) -/

/-- In Case 3 of Theorem 5.28 (`case3Pair H μ u = some (v₁, v₂)`), for `v ∈ {v₁, v₂}`, the shared
top reduction predicate `topRedEvent (topHappy H μ) (case3Pair H μ) u v T` is equivalent to
`Is222Happy H v₁ u v₂ T` (`payment.tex:44`). -/
theorem topRedEvent_case3_iff_is222Happy (H : Hierarchy x₀ u₀ v₀ ε_η)
    (μ : Finset (Sym2 V) → ℝ) (hx₀ : IsHeldKarpFeasible x₀)
    {S u v v₁ v₂ : Finset V} (hS : S ∈ H.cuts) (hSd : H.IsDegreeCut S)
    (hu : u ∈ H.children S) (hc : case3Pair H μ u = some (v₁, v₂))
    (hv12 : v = v₁ ∨ v = v₂) (T : Finset (Sym2 V)) :
    topRedEvent (topHappy H μ) (case3Pair H μ) u v T ↔ Is222Happy H v₁ u v₂ T := by
  obtain ⟨hnc1, hnc2, hdp, hv₁, hv₁u, hv₂, hv₂u, _, hh₁, hh₂, _, _, _⟩ := case3Pair_spec H μ hc
  have hpar : H.parent u = S := ((H.mem_children_iff hS).mp hu).2.2
  rw [hpar] at hv₁ hv₂
  have hg₁ : IsGoodTopBundle H μ epsHalf u v₁ :=
    isGoodTopBundle_of_not_probCase1For H μ hx₀ hSd hu hv₁ hv₁u.symm hnc1
  have hg₂ : IsGoodTopBundle H μ epsHalf u v₂ :=
    isGoodTopBundle_of_not_probCase1For H μ hx₀ hSd hu hv₂ hv₂u.symm hnc1
  have hnc2' : ¬ ProbCase2For H μ epsHalf pConst
      (degPartition H u).1 (degPartition H u).2.1 (degPartition H u).2.2 u :=
    fun h => hnc2 ⟨hdp, h⟩
  have hn211₁ : ¬ Is211Good H μ pConst
      (degPartition H u).1 (degPartition H u).2.1 (degPartition H u).2.2 u v₁ :=
    not_is211Good_of_not_probCase2For H μ hx₀ hS hu hv₁ hv₁u.symm hh₁ hnc2'
  have hn211₂ : ¬ Is211Good H μ pConst
      (degPartition H u).1 (degPartition H u).2.1 (degPartition H u).2.2 u v₂ :=
    not_is211Good_of_not_probCase2For H μ hx₀ hS hu hv₂ hv₂u.symm hh₂ hnc2'
  have hth₁ : topHappy H μ u v₁ T ↔ IsTwoTwoHappy H u v₁ T :=
    topHappy_iff_isTwoTwoHappy H μ hg₁ fun h => hn211₁ h.2
  have hth₂ : topHappy H μ u v₂ T ↔ IsTwoTwoHappy H u v₂ T :=
    topHappy_iff_isTwoTwoHappy H μ hg₂ fun h => hn211₂ h.2
  unfold topRedEvent
  rw [hc]
  simp only [Option.elim_some, hv12, ↓reduceIte, hth₁, hth₂]
  unfold IsTwoTwoHappy Is222Happy
  tauto

/-- Every good top edge bundle `(u, v)` in a degree cut `S` has
`pConst ≤ P_μ[topRedEvent (topHappy H μ) (case3Pair H μ) u v]`. -/
theorem prob_topRedEvent_paymentSetup_ge (H : Hierarchy x₀ u₀ v₀ ε_η)
    {μ : Finset (Sym2 V) → ℝ} (hx₀ : IsHeldKarpFeasible x₀)
    (hmax : IsMaxEntropyDist H.E x₀ μ) (hε : ε_η ≤ 1 / 10 ^ 10)
    {S u v : Finset V} (hS : S ∈ H.cuts) (hSd : H.IsDegreeCut S)
    (hu : u ∈ H.children S) (hv : v ∈ H.children S) (huv : u ≠ v)
    (hgood : IsGoodTopBundle H μ epsHalf u v) :
    pConst ≤ prob μ (topRedEvent (topHappy H μ) (case3Pair H μ) u v) := by
  cases hc : case3Pair H μ u with
  | none =>
    have heq : prob μ (topRedEvent (topHappy H μ) (case3Pair H μ) u v) =
        prob μ (topHappy H μ u v) := by
      refine prob_congr fun T _ => ?_
      simp [topRedEvent, hc]
    rw [heq]
    by_cases h211 : HasDegreePartition H u ∧
        Is211Good H μ pConst (degPartition H u).1 (degPartition H u).2.1
          (degPartition H u).2.2 u v
    · have hcongr : prob μ (topHappy H μ u v) =
          prob211Happy H μ (degPartition H u).1 (degPartition H u).2.1
            (degPartition H u).2.2 u v :=
        prob_congr fun T _ => topHappy_iff_is211Happy H μ hgood h211.1 h211.2
      rw [hcongr]
      exact h211.2
    · have hcongr : prob μ (topHappy H μ u v) = prob μ (IsTwoTwoHappy H u v) :=
        prob_congr fun T _ => topHappy_iff_isTwoTwoHappy H μ hgood h211
      rw [hcongr]
      exact prob_isTwoTwoHappy_of_isGoodTopBundle H hx₀ hmax hε hu hv huv hgood
  | some q =>
    rcases q with ⟨v₁, v₂⟩
    by_cases hv12 : v = v₁ ∨ v = v₂
    · have hcongr : prob μ (topRedEvent (topHappy H μ) (case3Pair H μ) u v) =
          prob222Happy H μ v₁ u v₂ :=
        prob_congr fun T _ =>
          topRedEvent_case3_iff_is222Happy H μ hx₀ hS hSd hu hc hv12 T
      rw [hcongr]
      exact (case3Pair_spec H μ hc).2.2.2.2.2.2.2.2.2.2.2.2
    · have heq : prob μ (topRedEvent (topHappy H μ) (case3Pair H μ) u v) =
          prob μ (topHappy H μ u v) := by
        refine prob_congr fun T _ => ?_
        simp [topRedEvent, hc, hv12]
      rw [heq]
      by_cases h211 : HasDegreePartition H u ∧
          Is211Good H μ pConst (degPartition H u).1 (degPartition H u).2.1
            (degPartition H u).2.2 u v
      · have hcongr : prob μ (topHappy H μ u v) =
            prob211Happy H μ (degPartition H u).1 (degPartition H u).2.1
              (degPartition H u).2.2 u v :=
          prob_congr fun T _ => topHappy_iff_is211Happy H μ hgood h211.1 h211.2
        rw [hcongr]
        exact h211.2
      · have hcongr : prob μ (topHappy H μ u v) = prob μ (IsTwoTwoHappy H u v) :=
          prob_congr fun T _ => topHappy_iff_isTwoTwoHappy H μ hgood h211
        rw [hcongr]
        exact prob_isTwoTwoHappy_of_isGoodTopBundle H hx₀ hmax hε hu hv huv hgood

/-- Conditioning on `(paymentSetup H μ).redTop u v` (`ℛ_{(u,v), u}`) is identical to conditioning
on the unsubsampled event `topRedEvent (topHappy H μ) (case3Pair H μ) u v` (Footnote 1 of
Section 7). -/
theorem condRand_redTop_paymentSetup (H : Hierarchy x₀ u₀ v₀ ε_η) {μ : Finset (Sym2 V) → ℝ}
    (hx₀ : IsHeldKarpFeasible x₀) (hmax : IsMaxEntropyDist H.E x₀ μ)
    (hε : ε_η ≤ 1 / 10 ^ 10) {S u v : Finset V}
    (hS : S ∈ H.cuts) (hSd : H.IsDegreeCut S)
    (hu : u ∈ H.children S) (hv : v ∈ H.children S) (huv : u ≠ v)
    (hgood : IsGoodTopBundle H μ epsHalf u v) :
    condRand μ ((paymentSetup H μ).redTop u v) =
      cond μ (topRedEvent (topHappy H μ) (case3Pair H μ) u v) :=
  condRand_redTop_ofComponents μ (maxFlowEvent H μ) (topHappy H μ) (case3Pair H μ)
    (canonicalMatchAmt H μ)
    (lt_of_lt_of_le pConst_pos (prob_topRedEvent_paymentSetup_ge H hx₀ hmax hε hS hSd hu hv huv hgood))

/-- **Theorem 5.14** (`thm:badedges`, `MetricTSP/GoodEdges/Lemma517.lean`) discharges
`Payment.BadEdgesSpecFor H μ` directly at `ε_{1/2} = epsHalf` and `ε_η ≤ 10⁻¹⁰`. -/
theorem badEdgesSpecFor_of_theorem_5_14 (H : Hierarchy x₀ u₀ v₀ ε_η) {μ : Finset (Sym2 V) → ℝ}
    (hx₀ : IsHeldKarpFeasible x₀) (hmax : IsMaxEntropyDist H.E x₀ μ)
    (hε : ε_η ≤ 1 / 10 ^ 10) :
    Payment.BadEdgesSpecFor H μ := by
  intro S hSd
  have hε₁₂ : epsHalf ≤ 2 / 10000 := by rw [epsHalf_eq]; norm_num
  have hεη : ε_η ≤ epsHalf ^ 2 := epsEta_le_epsHalf_sq hε
  refine ⟨fun u hu v hv huv hbad =>
    (theorem_5_14 hx₀ hmax hSd hu hv huv hε₁₂ hεη hbad).2.1,
    fun u hu v₁ hv₁ v₂ hv₂ huv₁ huv₂ hbad₁ hbad₂ => ?_⟩
  by_contra hne
  have h := theorem_5_14 hx₀ hmax hSd hu hv₁ huv₁ hε₁₂ hεη hbad₁
  have hhalf₂ : IsHalfEdge H epsHalf u v₂ := ((isBadTopBundle_iff H μ epsHalf u v₂).mp hbad₂).1
  exact hbad₂ (h.2.2.2.1 v₂ hv₂ huv₂.symm (Ne.symm hne) hhalf₂)

/-- Global form of `badEdgesSpecFor_of_theorem_5_14`, discharging `Payment.BadEdgesSpec`. -/
theorem badEdgesSpec_of_theorem_5_14 : Payment.BadEdgesSpec :=
  fun _ _ _ _ _ _ _ H _ hx₀ _ _ hε hmax => badEdgesSpecFor_of_theorem_5_14 H hx₀ hmax hε

/-- The concrete Section 7 payment setup `paymentSetup H μ` satisfies
`IsValidPaymentSetup H μ (paymentSetup H μ)`.

All Section 5.2 bottom-edge conditions (`maxFlowEvent`, Corollary 5.9 (i)), Section 5.3 bad-edge
conditions (Theorem 5.14), Section 6 matching conditions (Lemma 6.2), and Section 5.3–5.4
top-happy conditions (`htop_deg` via `topHappy_imp_isTwoTwoHappy`, `htop_prob` via
`prob_topRedEvent_paymentSetup_ge`) are discharged directly (including the case
`¬ HasDegreePartition H u`; see `README.md`, "Where the proof departs from the paper"). -/
theorem isValidPaymentSetup_paymentSetup (H : Hierarchy x₀ u₀ v₀ ε_η) {μ : Finset (Sym2 V) → ℝ}
    (hx₀ : IsHeldKarpFeasible x₀) (hmax : IsMaxEntropyDist H.E x₀ μ)
    (hε : ε_η ≤ 1 / 10 ^ 10) :
    IsValidPaymentSetup H μ (paymentSetup H μ) :=
  isValidPaymentSetup_ofTop H hx₀ hmax hε (badEdgesSpecFor_of_theorem_5_14 H hx₀ hmax hε)
    (topHappy H μ) (case3Pair H μ)
    (fun S hS hSd u hu v hv huv hgood =>
      prob_topRedEvent_paymentSetup_ge H hx₀ hmax hε hS hSd hu hv huv hgood)
    (fun S _ _ u hu _ _ _ _ T _ htop => by
      have h22 := topHappy_imp_isTwoTwoHappy H μ hx₀ hε (H.children_subset_cuts S hu) htop
      exact ⟨h22.1, h22.2.1⟩)

end -- public section

end MetricTSP
