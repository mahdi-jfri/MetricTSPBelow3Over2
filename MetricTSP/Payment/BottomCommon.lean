module

public import MetricTSP.Payment.Concrete
public import MetricTSP.TwoOneOne.Defs

import MetricTSP.Payment.Basic
import MetricTSP.Hierarchy.Basic
import MetricTSP.MaxFlow.Corollary59
import MetricTSP.MaxFlow.SRBounds
import MetricTSP.Gurvits.UpDownTruncation
import MetricTSP.Cited.Proofs.Fact211
import MetricTSP.Cited.Proofs.StronglyRayleigh
import MetricTSP.Cuts.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Shared helpers for bottom-edge increase bounds (Section 7.2)

This file provides reusable combinatorial, measure-theoretic, and algebraic helpers shared by the
proofs of Lemmas 7.7–7.11 (`payment.tex:612–1081`):

* Canonical bottom-reduction identities (`randProb_redBotCanonical_of_lt`,
  `condRand_redBotCanonical_of_lt`) under the general `660 * ε_η < epsM` hypothesis of Definition
  5.8 (`maxFlowEvent`).
* Polygon-cut weight and incidence identities (`polyA_weight_le`, `polyB_weight_le`,
  `cutAcross_subset_edgesIn_parent`, `cutUp_eq_polyA_of_eq_polyFirst`,
  `cutUp_eq_polyB_of_eq_polyLast`, `cutUp_subset_polyC_of_middle`).
* Product-measure conditioning and interior-tree properties (`cond_product_and`,
  `prob_product_left`, `prob_product_right`, `isHomogeneous_condTreeInside`,
  `one_le_cutAcross_card_of_condTreeInside`, `expect_cond_card_zero_edgesIn`).
* Expectation bounds for `increaseBotAcross` when the parent cut `p(S)` is a polygon cut
  (`expect_increaseBotAcross_le_of_polyParent`, `expect_increaseBotAcross_le_of_polyParent_all`),
  matching `eq:Dec-eBTu2` (`payment.tex:844, 1058`).
* Nonnegative-truncation inequality `nonneg_trunc_mul_ge` used to repair the sign step in
  Lemma 7.10 (`payment.tex:922–935`; see `corrections/paper.md`, "Lemma 7.10, products of lower
  bounds").
-/

public section

namespace MetricTSP.Payment.Bottom

open Finset

/-! ### Nonnegative truncation inequality (for Lemma 7.10) -/

/-- For `u, v, a, b ≥ 0`, `max (u - a) 0 * max (v - b) 0 ≥ u * v - a * v - b * u`. -/
theorem nonneg_trunc_mul_ge {u v a b : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    u * v - a * v - b * u ≤ max (u - a) 0 * max (v - b) 0 := by
  by_cases hua : a ≤ u
  · by_cases hvb : b ≤ v
    · rw [max_eq_left (sub_nonneg.mpr hua), max_eq_left (sub_nonneg.mpr hvb)]
      have hab : 0 ≤ a * b := mul_nonneg ha hb
      nlinarith only [hab]
    · rw [max_eq_right (by linarith only [hvb] : v - b ≤ 0), mul_zero]
      have h1 : u * (v - b) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hu (by linarith only [hvb])
      have h2 : 0 ≤ a * v := mul_nonneg ha hv
      nlinarith only [h1, h2]
  · rw [max_eq_right (by linarith only [hua] : u - a ≤ 0), zero_mul]
    have h1 : (u - a) * v ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith only [hua]) hv
    have h2 : 0 ≤ b * u := mul_nonneg hb hu
    nlinarith only [h1, h2]

/-! ### Product-measure helpers -/

section ProductHelpers

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Marginal probability of an event depending only on `E₁` under `product μ₁ μ₂ E₁ E₂`. -/
theorem prob_product_left {μ₁ μ₂ : Finset ι → ℝ} {E₁ E₂ : Finset ι}
    (hdisj : Disjoint E₁ E₂) (hprob₂ : IsProbMeasure μ₂)
    (hsupp₁ : IsSupportedOn μ₁ E₁) (hsupp₂ : IsSupportedOn μ₂ E₂)
    (P₁ : Finset ι → Prop) :
    prob (product μ₁ μ₂ E₁ E₂) (fun T => P₁ (T ∩ E₁)) = prob μ₁ P₁ := by
  have h1 : prob (product μ₁ μ₂ E₁ E₂) (fun T => P₁ (T ∩ E₁)) =
      prob (product μ₁ μ₂ E₁ E₂) (fun T => P₁ (T ∩ E₁) ∧ True) :=
    prob_congr fun _ _ => by simp
  rw [h1, prob_product_and hdisj hsupp₁ hsupp₂ P₁ (fun _ => True), prob_true hprob₂, mul_one]

/-- Marginal probability of an event depending only on `E₂` under `product μ₁ μ₂ E₁ E₂`. -/
theorem prob_product_right {μ₁ μ₂ : Finset ι → ℝ} {E₁ E₂ : Finset ι}
    (hdisj : Disjoint E₁ E₂) (hprob₁ : IsProbMeasure μ₁)
    (hsupp₁ : IsSupportedOn μ₁ E₁) (hsupp₂ : IsSupportedOn μ₂ E₂)
    (P₂ : Finset ι → Prop) :
    prob (product μ₁ μ₂ E₁ E₂) (fun T => P₂ (T ∩ E₂)) = prob μ₂ P₂ := by
  have h1 : prob (product μ₁ μ₂ E₁ E₂) (fun T => P₂ (T ∩ E₂)) =
      prob (product μ₁ μ₂ E₁ E₂) (fun T => True ∧ P₂ (T ∩ E₂)) :=
    prob_congr fun _ _ => by simp
  rw [h1, prob_product_and hdisj hsupp₁ hsupp₂ (fun _ => True) P₂, prob_true hprob₁, one_mul]

/-- Conditioning a product measure `product μ₁ μ₂ E₁ E₂` on a product event
`P₁ (T ∩ E₁) ∧ P₂ (T ∩ E₂)` yields the product of the two conditioned measures. -/
theorem cond_product_and {μ₁ μ₂ : Finset ι → ℝ} {E₁ E₂ : Finset ι}
    (hdisj : Disjoint E₁ E₂)
    (hsupp₁ : IsSupportedOn μ₁ E₁) (hsupp₂ : IsSupportedOn μ₂ E₂)
    (P₁ P₂ : Finset ι → Prop) :
    cond (product μ₁ μ₂ E₁ E₂) (fun T => P₁ (T ∩ E₁) ∧ P₂ (T ∩ E₂)) =
      product (cond μ₁ P₁) (cond μ₂ P₂) E₁ E₂ := by
  classical
  ext T
  rw [cond, prob_product_and hdisj hsupp₁ hsupp₂ P₁ P₂]
  simp only [product, cond]
  by_cases hsub : T ⊆ E₁ ∪ E₂
  · simp only [hsub, ↓reduceIte]
    by_cases h1 : P₁ (T ∩ E₁) <;> by_cases h2 : P₂ (T ∩ E₂)
    · simp only [h1, h2, and_self, ↓reduceIte]
      rw [div_mul_div_comm]
    · simp [h1, h2]
    · simp [h1, h2]
    · simp [h1, h2]
  · simp [hsub]

/-- Marginal of `product μ₁ μ₂ E₁ E₂` at `e ∈ E₁` equals `marginal μ₁ e`. -/
theorem marginal_product_left {μ₁ μ₂ : Finset ι → ℝ} {E₁ E₂ : Finset ι}
    (hdisj : Disjoint E₁ E₂) (hprob₂ : IsProbMeasure μ₂)
    (hsupp₁ : IsSupportedOn μ₁ E₁) (hsupp₂ : IsSupportedOn μ₂ E₂)
    {e : ι} (he : e ∈ E₁) :
    marginal (product μ₁ μ₂ E₁ E₂) e = marginal μ₁ e := by
  have h1 : marginal (product μ₁ μ₂ E₁ E₂) e =
      prob (product μ₁ μ₂ E₁ E₂) (fun T => e ∈ T ∩ E₁) :=
    prob_congr fun T _ => by simp [he]
  rw [h1, prob_product_left hdisj hprob₂ hsupp₁ hsupp₂ (fun A => e ∈ A)]
  rfl

/-- Expectation of `(F ∩ T).card` for `F ⊆ E₁` under `product μ₁ μ₂ E₁ E₂` equals that under `μ₁`. -/
theorem expect_card_inter_product_left {μ₁ μ₂ : Finset ι → ℝ} {E₁ E₂ F : Finset ι}
    (hdisj : Disjoint E₁ E₂) (hprob₂ : IsProbMeasure μ₂)
    (hsupp₁ : IsSupportedOn μ₁ E₁) (hsupp₂ : IsSupportedOn μ₂ E₂)
    (hF : F ⊆ E₁) :
    expect (product μ₁ μ₂ E₁ E₂) (fun T => ((F ∩ T).card : ℝ)) =
      expect μ₁ (fun T => ((F ∩ T).card : ℝ)) := by
  rw [expect_card_inter, expect_card_inter]
  exact sum_congr rfl fun e he => marginal_product_left hdisj hprob₂ hsupp₁ hsupp₂ (hF he)

/-- Expectation of `(F ∩ T).card` for `F ⊆ E₂` under `product μ₁ μ₂ E₁ E₂` equals that under `μ₂`. -/
theorem expect_card_inter_product_right {μ₁ μ₂ : Finset ι → ℝ} {E₁ E₂ F : Finset ι}
    (hdisj : Disjoint E₁ E₂) (hprob₁ : IsProbMeasure μ₁)
    (hsupp₁ : IsSupportedOn μ₁ E₁) (hsupp₂ : IsSupportedOn μ₂ E₂)
    (hF : F ⊆ E₂) :
    expect (product μ₁ μ₂ E₁ E₂) (fun T => ((F ∩ T).card : ℝ)) =
      expect μ₂ (fun T => ((F ∩ T).card : ℝ)) := by
  rw [expect_card_inter, expect_card_inter]
  exact sum_congr rfl fun e he => marginal_product_right hdisj hprob₁ hsupp₁ hsupp₂ (hF he)

end ProductHelpers

/-! ### Hierarchy and polygon-cut combinatorial helpers -/

section HierarchyPolygonHelpers

variable {V : Type} [Fintype V] [DecidableEq V]
variable {x₀ : Sym2 V → ℝ} {u₀ v₀ : V} {ε_η : ℝ}

/-- `x(polyA S) ≤ 1 + ε_η` for any polygon cut `S ∈ H.polygonCuts`. -/
theorem polyA_weight_le (H : Hierarchy x₀ u₀ v₀ ε_η) (hx₀ : IsHeldKarpFeasible x₀)
    {S : Finset V} (hS : S ∈ H.polygonCuts) :
    ∑ e ∈ H.polyA S, x₀ e ≤ 1 + ε_η := by
  have h1 := H.polyFirst_mem_children hS
  have heq : H.polyA S = cut H.E (H.polyFirst S) ∩ cut H.E S := by
    rw [cut_inter_cut_of_subset H.E (H.child_ssubset h1).subset, Hierarchy.polyA, edgesBetween_comm]
  rw [heq]
  exact cut_inter_cut_weight_le H hx₀ (H.children_subset_cuts S h1) (H.polygonCuts_subset hS)
    (H.child_ssubset h1)

/-- `x(polyB S) ≤ 1 + ε_η` for any polygon cut `S ∈ H.polygonCuts`. -/
theorem polyB_weight_le (H : Hierarchy x₀ u₀ v₀ ε_η) (hx₀ : IsHeldKarpFeasible x₀)
    {S : Finset V} (hS : S ∈ H.polygonCuts) :
    ∑ e ∈ H.polyB S, x₀ e ≤ 1 + ε_η := by
  have h1 := H.polyLast_mem_children hS
  have heq : H.polyB S = cut H.E (H.polyLast S) ∩ cut H.E S := by
    rw [cut_inter_cut_of_subset H.E (H.child_ssubset h1).subset, Hierarchy.polyB]
  rw [heq]
  exact cut_inter_cut_weight_le H hx₀ (H.children_subset_cuts S h1) (H.polygonCuts_subset hS)
    (H.child_ssubset h1)

/-- For a non-root cut `S ∈ H.cuts`, `H.cutAcross S ⊆ edgesIn H.E (H.parent S)`. -/
theorem cutAcross_subset_edgesIn_parent (H : Hierarchy x₀ u₀ v₀ ε_η)
    {S : Finset V} (hS : S ∈ H.cuts) (hne : S ≠ H.root) :
    H.cutAcross S ⊆ edgesIn H.E (H.parent S) := by
  rw [H.cutAcross_eq_edgesBetween hS hne]
  intro e he
  induction e using Sym2.ind with
  | _ a b =>
    rcases mem_edgesBetween.mp he with ⟨heE, ⟨ha, hb⟩ | ⟨hb, ha⟩⟩
    · exact mem_edgesIn.mpr ⟨heE, (H.ssubset_parent hS hne).subset ha, (mem_sdiff.mp hb).1⟩
    · exact mem_edgesIn.mpr ⟨heE, (mem_sdiff.mp ha).1, (H.ssubset_parent hS hne).subset hb⟩

/-- If `S` is the leftmost child of polygon cut `Ŝ = H.parent S`, then `H.cutUp S = H.polyA Ŝ`. -/
theorem cutUp_eq_polyA_of_eq_polyFirst (H : Hierarchy x₀ u₀ v₀ ε_η)
    {S : Finset V} (hS : S ∈ H.cuts) (hne : S ≠ H.root)
    (hfirst : S = H.polyFirst (H.parent S)) :
    H.cutUp S = H.polyA (H.parent S) := by
  rw [H.cutUp_eq_edgesBetween hS hne, Hierarchy.polyA, edgesBetween_comm]
  exact congrArg (edgesBetween H.E (H.parent S)ᶜ) hfirst

/-- If `S` is the rightmost child of polygon cut `Ŝ = H.parent S`, then `H.cutUp S = H.polyB Ŝ`. -/
theorem cutUp_eq_polyB_of_eq_polyLast (H : Hierarchy x₀ u₀ v₀ ε_η)
    {S : Finset V} (hS : S ∈ H.cuts) (hne : S ≠ H.root)
    (hlast : S = H.polyLast (H.parent S)) :
    H.cutUp S = H.polyB (H.parent S) := by
  rw [H.cutUp_eq_edgesBetween hS hne, Hierarchy.polyB]
  exact congrArg (fun X => edgesBetween H.E X (H.parent S)ᶜ) hlast

/-- If `S` is a middle child of polygon cut `Ŝ = H.parent S` (neither leftmost nor rightmost),
then `H.cutUp S ⊆ H.polyC Ŝ`. -/
theorem cutUp_subset_polyC_of_middle (H : Hierarchy x₀ u₀ v₀ ε_η)
    {S : Finset V} (hS : S ∈ H.cuts) (hne : S ≠ H.root)
    (hP : H.parent S ∈ H.polygonCuts)
    (hnotFirst : S ≠ H.polyFirst (H.parent S))
    (hnotLast : S ≠ H.polyLast (H.parent S)) :
    H.cutUp S ⊆ H.polyC (H.parent S) := by
  have hPC : H.parent S ∈ H.cuts := H.polygonCuts_subset hP
  have hS_child : S ∈ H.children (H.parent S) := (H.mem_children_iff hPC).mpr ⟨hS, hne, rfl⟩
  have hdisjA : Disjoint (H.cutUp S) (H.polyA (H.parent S)) := by
    rw [H.cutUp_eq_edgesBetween hS hne, Hierarchy.polyA, edgesBetween_comm H.E (H.parent S)ᶜ]
    exact disjoint_edgesBetween_left
      (H.children_pairwiseDisjoint _ hS_child (H.polyFirst_mem_children hP) hnotFirst)
      (disjoint_compl_right.mono_left (H.child_ssubset hS_child).subset)
  have hdisjB : Disjoint (H.cutUp S) (H.polyB (H.parent S)) := by
    rw [H.cutUp_eq_edgesBetween hS hne, Hierarchy.polyB]
    exact disjoint_edgesBetween_left
      (H.children_pairwiseDisjoint _ hS_child (H.polyLast_mem_children hP) hnotLast)
      (disjoint_compl_right.mono_left (H.child_ssubset hS_child).subset)
  intro e he
  refine mem_sdiff.mpr ⟨(mem_inter.mp he).2, fun hAB => ?_⟩
  rcases mem_union.mp hAB with hA | hB
  · exact Finset.disjoint_left.mp hdisjA he hA
  · exact Finset.disjoint_left.mp hdisjB he hB

/-- `A↑ ∪ B↑ ∪ C↑ = δ↑(S)` for a polygon cut `S`. -/
theorem cutUp_eq_restrictUp_union (H : Hierarchy x₀ u₀ v₀ ε_η)
    {S : Finset V} (hS : S ∈ H.polygonCuts) :
    H.cutUp S = H.restrictUp S (H.polyA S) ∪ H.restrictUp S (H.polyB S) ∪
      H.restrictUp S (H.polyC S) := by
  unfold Hierarchy.restrictUp Hierarchy.cutUp
  have hcut := H.cut_eq_polyA_union_polyB_union_polyC hS
  ext e
  simp only [mem_inter, mem_union]
  constructor
  · rintro ⟨heS, heP⟩
    rw [hcut] at heS
    simp only [mem_union] at heS
    rcases heS with (hA | hB) | hC
    · exact Or.inl (Or.inl ⟨hA, heS_cut hA, heP⟩)
    · exact Or.inl (Or.inr ⟨hB, H.polyB_subset_cut hS hB, heP⟩)
    · exact Or.inr ⟨hC, H.polyC_subset_cut S hC, heP⟩
  · rintro ((⟨_, h1, h2⟩ | ⟨_, h1, h2⟩) | ⟨_, h1, h2⟩) <;> exact ⟨h1, h2⟩
where
  heS_cut {e : Sym2 V} (hA : e ∈ H.polyA S) : e ∈ cut H.E S := H.polyA_subset_cut hS hA

/-- `A→ ∪ B→ ∪ C→ = δ→(S)` for a polygon cut `S`. -/
theorem cutAcross_eq_restrictAcross_union (H : Hierarchy x₀ u₀ v₀ ε_η)
    {S : Finset V} (hS : S ∈ H.polygonCuts) :
    H.cutAcross S = H.restrictAcross S (H.polyA S) ∪ H.restrictAcross S (H.polyB S) ∪
      H.restrictAcross S (H.polyC S) := by
  unfold Hierarchy.restrictAcross Hierarchy.cutAcross
  have hcut := H.cut_eq_polyA_union_polyB_union_polyC hS
  ext e
  simp only [mem_inter, mem_sdiff, mem_union]
  constructor
  · rintro ⟨heS, heP⟩
    rw [hcut] at heS
    simp only [mem_union] at heS
    rcases heS with (hA | hB) | hC
    · exact Or.inl (Or.inl ⟨hA, H.polyA_subset_cut hS hA, heP⟩)
    · exact Or.inl (Or.inr ⟨hB, H.polyB_subset_cut hS hB, heP⟩)
    · exact Or.inr ⟨hC, H.polyC_subset_cut S hC, heP⟩
  · rintro ((⟨_, h1, h2⟩ | ⟨_, h1, h2⟩) | ⟨_, h1, h2⟩) <;> exact ⟨h1, h2⟩

/-- For any edge subset `F ⊆ cut H.E S`, `F = F↑ ∪ F→` (disjoint union). -/
theorem eq_restrictUp_union_restrictAcross (H : Hierarchy x₀ u₀ v₀ ε_η)
    {S : Finset V} {F : Finset (Sym2 V)} (hF : F ⊆ cut H.E S) :
    F = H.restrictUp S F ∪ H.restrictAcross S F := by
  unfold Hierarchy.restrictUp Hierarchy.restrictAcross
  rw [← inter_union_distrib_left, ← H.cut_eq_cutUp_union_cutAcross S, inter_eq_left.mpr hF]

theorem disjoint_restrictUp_restrictAcross (H : Hierarchy x₀ u₀ v₀ ε_η)
    (S : Finset V) (F₁ F₂ : Finset (Sym2 V)) :
    Disjoint (H.restrictUp S F₁) (H.restrictAcross S F₂) :=
  (H.disjoint_cutUp_cutAcross S).mono inter_subset_right inter_subset_right

end HierarchyPolygonHelpers

/-! ### Canonical bottom reduction under `660 * ε_η < epsM` and interior tree helpers -/

section MeasureHelpers

variable {V : Type} [Fintype V] [DecidableEq V]
variable {x₀ : Sym2 V → ℝ} {u₀ v₀ : V} {ε_η β : ℝ}

/-- `pConst ≤ randProb μ (maxFlowEvent H μ S)` under the sharp hypothesis `660 * ε_η < epsM`. -/
theorem pConst_le_randProb_maxFlowEvent_of_lt (H : Hierarchy x₀ u₀ v₀ ε_η) {μ : Finset (Sym2 V) → ℝ}
    (hx₀ : IsHeldKarpFeasible x₀) (hmax : IsMaxEntropyDist H.E x₀ μ)
    (hε : 660 * ε_η < epsM) {S : Finset V} (hS : S ∈ H.polygonCuts) :
    pConst ≤ randProb μ (maxFlowEvent H μ S) :=
  pConst_le_maxFlowProb.trans (corollary_5_9_i hx₀ hmax hS hε)

/-- `randProb μ (redBotCanonical H μ S) = pConst` under `660 * ε_η < epsM`. -/
theorem randProb_redBotCanonical_of_lt (H : Hierarchy x₀ u₀ v₀ ε_η) {μ : Finset (Sym2 V) → ℝ}
    (hx₀ : IsHeldKarpFeasible x₀) (hmax : IsMaxEntropyDist H.E x₀ μ)
    (hε : 660 * ε_η < epsM) {S : Finset V} (hS : S ∈ H.polygonCuts) :
    randProb μ (redBotCanonical H μ S) = pConst :=
  randProb_subsampleEvent
    (lt_of_lt_of_le pConst_pos (pConst_le_randProb_maxFlowEvent_of_lt H hx₀ hmax hε hS)).ne'

/-- `condRand μ (redBotCanonical H μ S) = condRand μ (maxFlowEvent H μ S)` under
`660 * ε_η < epsM`. -/
theorem condRand_redBotCanonical_of_lt (H : Hierarchy x₀ u₀ v₀ ε_η) {μ : Finset (Sym2 V) → ℝ}
    (hx₀ : IsHeldKarpFeasible x₀) (hmax : IsMaxEntropyDist H.E x₀ μ)
    (hε : 660 * ε_η < epsM) {S : Finset V} (hS : S ∈ H.polygonCuts) :
    condRand μ (redBotCanonical H μ S) = condRand μ (maxFlowEvent H μ S) :=
  condRand_subsampleEvent pConst_pos
    (lt_of_lt_of_le pConst_pos (pConst_le_randProb_maxFlowEvent_of_lt H hx₀ hmax hε hS)).ne'

/-- `isRandEvent` for `redBotCanonical H μ S` under `660 * ε_η < epsM`. -/
theorem isRandEvent_redBotCanonical_of_lt (H : Hierarchy x₀ u₀ v₀ ε_η) {μ : Finset (Sym2 V) → ℝ}
    (hx₀ : IsHeldKarpFeasible x₀) (hmax : IsMaxEntropyDist H.E x₀ μ)
    (hε : 660 * ε_η < epsM) {S : Finset V} (hS : S ∈ H.polygonCuts) :
    IsRandEvent (redBotCanonical H μ S) :=
  isRandEvent_subsampleEvent (isRandEvent_maxFlowEvent H μ S) pConst_pos.le
    (pConst_le_randProb_maxFlowEvent_of_lt H hx₀ hmax hε hS)

/-- `condTreeInside H μ S` is homogeneous of degree `S.card - 1`. -/
theorem isHomogeneous_condTreeInside (H : Hierarchy x₀ u₀ v₀ ε_η) {μ : Finset (Sym2 V) → ℝ}
    {S : Finset V} :
    IsHomogeneous (condTreeInside H μ S) (S.card - 1) := by
  classical
  refine isHomogeneous_of_support_card fun T₁ hT₁ => ?_
  have hsub : T₁ ⊆ edgesIn H.E S := isSupportedOn_projection _ _ T₁ hT₁
  have hex : ∃ T, T ∩ edgesIn H.E S = T₁ ∧ condTree H μ S T ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hT₁
    simp only [condTreeInside, projection, hsub, ↓reduceIte]
    refine sum_eq_zero fun T _ => ?_
    split_ifs with heq
    · exact hall T heq
    · rfl
  rcases hex with ⟨T, rfl, hνT⟩
  have hTreeS : IsTreeOn H.E S T := by
    by_contra hnot
    exact hνT (by simp [condTree, cond, hnot])
  rw [inter_comm]
  exact hTreeS

/-- Every tree `T₁` in the support of `condTreeInside H μ P` is a spanning tree of `G[P]`. -/
theorem isSpanningTreeOn_of_condTreeInside (H : Hierarchy x₀ u₀ v₀ ε_η) {μ : Finset (Sym2 V) → ℝ}
    (hx₀ : IsHeldKarpFeasible x₀) (hmax : IsMaxEntropyDist H.E x₀ μ)
    {P : Finset V} (hP : P ∈ H.cuts) (hε : ε_η < 2)
    {T₁ : Finset (Sym2 V)} (hT₁ : condTreeInside H μ P T₁ ≠ 0) :
    IsSpanningTreeOn H.E P T₁ := by
  have hpos : 0 < prob μ (IsTreeOn H.E P) := prob_isTreeOn_pos hx₀ hmax hP hε
  have hfact := fact_2_8_maxEntropy (fun _ he => H.mem_E_not_isDiag he)
    (H.nonempty P hP) hmax hpos
  exact hfact.2.1.1.2 T₁ hT₁

/-- Every `T₁` in the support of `condTreeInside H μ Ŝ` contains at least one edge of
`H.cutAcross S` for any child `S` of `Ŝ`. -/
theorem one_le_cutAcross_card_of_condTreeInside (H : Hierarchy x₀ u₀ v₀ ε_η)
    {μ : Finset (Sym2 V) → ℝ}
    (hx₀ : IsHeldKarpFeasible x₀) (hmax : IsMaxEntropyDist H.E x₀ μ)
    {S : Finset V} (hS : S ∈ H.cuts) (hne : S ≠ H.root) (hε : ε_η < 2)
    {T₁ : Finset (Sym2 V)} (hT₁ : condTreeInside H μ (H.parent S) T₁ ≠ 0) :
    1 ≤ (H.cutAcross S ∩ T₁).card := by
  have hPC : H.parent S ∈ H.cuts := H.parent_mem hS hne
  have hST := isSpanningTreeOn_of_condTreeInside H hx₀ hmax hPC hε hT₁
  obtain ⟨a, ha⟩ := H.nonempty S hS
  obtain ⟨b, hb⟩ := Finset.sdiff_nonempty.mpr (H.ssubset_parent hS hne).not_subset
  have haP : a ∈ H.parent S := (H.ssubset_parent hS hne).subset ha
  have hbP : b ∈ H.parent S := (mem_sdiff.mp hb).1
  obtain ⟨w⟩ := hST.2.1 ⟨a, haP⟩ ⟨b, hbP⟩
  suffices h : ∃ e, e ∈ H.cutAcross S ∩ T₁ from card_pos.mpr h
  have hwalk : ∀ {x y : (H.parent S : Set V)}
      (p : ((SimpleGraph.fromEdgeSet (T₁ : Set (Sym2 V))).induce (H.parent S : Set V)).Walk x y),
      x.1 ∈ S → y.1 ∉ S → ∃ e, e ∈ H.cutAcross S ∩ T₁ := by
    intro x y p
    induction p with
    | nil => intro hx hnx; exact absurd hx hnx
    | @cons x c y hadj p' ih =>
      intro hx hny
      by_cases hc : c.1 ∈ S
      · exact ih hc hny
      · refine ⟨s(x.1, c.1), mem_inter.mpr ⟨?_, hadj.1⟩⟩
        rw [H.cutAcross_eq_edgesBetween hS hne, mem_edgesBetween]
        exact ⟨edgesIn_subset H.E (H.parent S) (hST.1 hadj.1),
          Or.inl ⟨hx, mem_sdiff.mpr ⟨c.2, hc⟩⟩⟩
  exact hwalk w ha (mem_sdiff.mp hb).2

/-- Conditioning `ν₁ = condTreeInside H μ P` on `(C₀ ∩ T).card = 0` shifts expectations of any
disjoint `F ⊆ edgesIn H.E P` within `[x(F), x(F) + x(C₀) + ε_η]`: specifically,
`E_{ν₁}[F_T] ≤ E_{ν₁'}[F_T] ≤ E_{ν₁}[F_T] + E_{ν₁}[C₀_T]`, and
`x(F) ≤ E_{ν₁}[F_T] ≤ x(F) + ε_η / 2`. -/
theorem expect_cond_card_zero_edgesIn (H : Hierarchy x₀ u₀ v₀ ε_η) {μ : Finset (Sym2 V) → ℝ}
    (hx₀ : IsHeldKarpFeasible x₀) (hmax : IsMaxEntropyDist H.E x₀ μ)
    {P : Finset V} (hP : P ∈ H.cuts) (hε : ε_η < 2)
    {C₀ F : Finset (Sym2 V)} (_hC₀ : C₀ ⊆ edgesIn H.E P) (hF : F ⊆ edgesIn H.E P)
    (hdisj : Disjoint C₀ F)
    (hpos : 0 < prob (condTreeInside H μ P) (fun T => (C₀ ∩ T).card = 0)) :
    let ν₁ := condTreeInside H μ P
    let ν₁' := cond ν₁ (fun T => (C₀ ∩ T).card = 0)
    (∑ e ∈ F, x₀ e) ≤ expect ν₁ (fun T => ((F ∩ T).card : ℝ)) ∧
    expect ν₁ (fun T => ((F ∩ T).card : ℝ)) ≤ (∑ e ∈ F, x₀ e) + ε_η / 2 ∧
    expect ν₁ (fun T => ((F ∩ T).card : ℝ)) ≤ expect ν₁' (fun T => ((F ∩ T).card : ℝ)) ∧
    expect ν₁' (fun T => ((F ∩ T).card : ℝ)) ≤
      expect ν₁ (fun T => ((F ∩ T).card : ℝ)) + expect ν₁ (fun T => ((C₀ ∩ T).card : ℝ)) := by
  intro ν₁ ν₁'
  have hpos_tree : 0 < prob μ (IsTreeOn H.E P) := prob_isTreeOn_pos hx₀ hmax hP hε
  have hprob₁ : IsProbMeasure ν₁ :=
    projection_isProbMeasure (cond_isProbMeasure hmax.1.1 hpos_tree) _
  have hSR₁ : IsStronglyRayleigh ν₁ := isStronglyRayleigh_condTreeInside hx₀ hmax hP hε
  have hhom₁ : IsHomogeneous ν₁ (P.card - 1) := isHomogeneous_condTreeInside H
  have h12 := fact_2_12_zero fact_2_11 hprob₁ hSR₁ hhom₁ hdisj hpos
  have h223 := (lemma_2_23_hierarchy hx₀ hmax hP hε).2 F ∅ hF (disjoint_empty_left _)
  have hExpF : expect μ (fun T => ((F ∩ T).card : ℝ)) = ∑ e ∈ F, x₀ e :=
    expect_card_inter_maxEntropy hmax (hF.trans (edgesIn_subset H.E P))
  have hprojF : expect ν₁ (fun T => ((F ∩ T).card : ℝ)) =
      expect (condTree H μ P) (fun T => ((F ∩ T).card : ℝ)) :=
    expect_card_inter_projection hF
  rw [hExpF, ← hprojF] at h223
  exact ⟨h223.1.1, h223.1.2, h12.1, h12.2⟩

/-! ### Expectation bound for `I_S→` when `p(S)` is a polygon cut (`eq:Dec-eBTu2`) -/

/-- When `S ∈ H.polygonCuts` has polygon parent `Ŝ = H.parent S`, every edge in `δ→(S)` is a
bottom edge with `H.edgeParent e = Ŝ`, so `I_S→` is bounded by
`(1 + ε_η) * β * p * (max(x(A→), x(B→)) + x(C→)) * P[S not happy | ℰ_{Ŝ}]` (`payment.tex:844, 1058`). -/
theorem expect_increaseBotAcross_le_of_polyParent_all
    (H : Hierarchy x₀ u₀ v₀ ε_η) {μ : Finset (Sym2 V) → ℝ}
    (hx₀ : IsHeldKarpFeasible x₀) (hmax : IsMaxEntropyDist H.E x₀ μ)
    (hε : 660 * ε_η < epsM) (hβ : 0 ≤ β)
    {setup : PaymentSetup V} {S : Finset V}
    (hredBot : setup.redBot (H.parent S) = redBotCanonical H μ (H.parent S))
    (hS : S ∈ H.polygonCuts) (hne : S ≠ H.root) (hP : H.parent S ∈ H.polygonCuts) :
    expect μ (increaseBotAcross H μ β setup S) ≤
      (1 + ε_η) * β * pConst *
        (max (∑ e ∈ H.restrictAcross S (H.polyA S), x₀ e)
             (∑ e ∈ H.restrictAcross S (H.polyB S), x₀ e) +
         ∑ e ∈ H.restrictAcross S (H.polyC S), x₀ e) *
        prob (condRand μ (maxFlowEvent H μ (H.parent S))) (fun T => ¬ H.IsHappy S T) := by
  classical
  have hScuts : S ∈ H.cuts := H.polygonCuts_subset hS
  have hε_nn : 0 ≤ ε_η := hierarchy_epsEta_nonneg H hx₀
  have hred_edge : ∀ e ∈ H.cutAcross S, ∀ T,
      reduction H μ β setup T e = β * x₀ e * redBotCanonical H μ (H.parent S) T := by
    intro e he T
    have hea : e ∈ H.edgesAcross (H.parent S) := H.cutAcross_subset_edgesAcross_parent hScuts hne he
    have hint : H.IsInternalEdge e := (mem_filter.mp hea).1
    have hpar : H.edgeParent e = H.parent S := (mem_filter.mp hea).2
    have hbot : H.IsBottomEdge e := ⟨hint, hpar.symm ▸ hP⟩
    rw [reduction_of_isBottomEdge H μ β setup T hbot, hpar, hredBot]
  have hredSum : ∀ (F : Finset (Sym2 V)), F ⊆ cut H.E S → ∀ T,
      reductionSum H μ β setup T (F ∩ H.cutAcross S) =
        β * (∑ e ∈ F ∩ H.cutAcross S, x₀ e) * redBotCanonical H μ (H.parent S) T := by
    intro F _ T
    unfold reductionSum
    have hcongr : ∑ f ∈ F ∩ H.cutAcross S, reduction H μ β setup T f =
        ∑ f ∈ F ∩ H.cutAcross S, β * x₀ f * redBotCanonical H μ (H.parent S) T :=
      sum_congr rfl fun f hf => hred_edge f (mem_inter.mp hf).2 T
    rw [hcongr, ← sum_mul, ← mul_sum]
  have hrb_nn : ∀ T, 0 ≤ redBotCanonical H μ (H.parent S) T :=
    fun T => (isRandEvent_redBotCanonical_of_lt H hx₀ hmax hε hP T).1
  let M : ℝ :=
    max (∑ e ∈ H.restrictAcross S (H.polyA S), x₀ e)
        (∑ e ∈ H.restrictAcross S (H.polyB S), x₀ e) +
    ∑ e ∈ H.restrictAcross S (H.polyC S), x₀ e
  -- Pointwise upper bound on `increaseBotAcross`.
  have hpt : ∀ T, increaseBotAcross H μ β setup S T ≤
      (1 + ε_η) * β * M *
        (if ¬ H.IsHappy S T then redBotCanonical H μ (H.parent S) T else 0) := by
    intro T
    unfold increaseBotAcross increaseBotOn
    rw [hredSum _ (H.polyA_subset_cut hS) T,
        hredSum _ (H.polyB_subset_cut hS) T,
        hredSum _ (H.polyC_subset_cut S) T]
    have hA_nn : 0 ≤ ∑ e ∈ H.polyA S ∩ H.cutAcross S, x₀ e := sum_nonneg fun e _ => hx₀.2.2.1 e
    have hB_nn : 0 ≤ ∑ e ∈ H.polyB S ∩ H.cutAcross S, x₀ e := sum_nonneg fun e _ => hx₀.2.2.1 e
    have hC_nn : 0 ≤ ∑ e ∈ H.polyC S ∩ H.cutAcross S, x₀ e := sum_nonneg fun e _ => hx₀.2.2.1 e
    by_cases hH : H.IsHappy S T
    · have hLH : H.IsLeftHappy S T := (H.isHappy_iff.mp hH).1
      have hRH : H.IsRightHappy S T := (H.isHappy_iff.mp hH).2
      simp [hH, hLH, hRH]
    · simp only [hH, not_false_eq_true, ↓reduceIte]
      have h1 : (if ¬ H.IsLeftHappy S T then
            β * (∑ e ∈ H.polyA S ∩ H.cutAcross S, x₀ e) * redBotCanonical H μ (H.parent S) T
          else 0) ≤
          β * (∑ e ∈ H.polyA S ∩ H.cutAcross S, x₀ e) * redBotCanonical H μ (H.parent S) T := by
        by_cases hLH : H.IsLeftHappy S T
        · simp only [hLH, not_true_eq_false, ↓reduceIte]
          exact mul_nonneg (mul_nonneg hβ hA_nn) (hrb_nn T)
        · simp only [hLH, not_false_eq_true, ↓reduceIte, le_rfl]
      have h2 : (if ¬ H.IsRightHappy S T then
            β * (∑ e ∈ H.polyB S ∩ H.cutAcross S, x₀ e) * redBotCanonical H μ (H.parent S) T
          else 0) ≤
          β * (∑ e ∈ H.polyB S ∩ H.cutAcross S, x₀ e) * redBotCanonical H μ (H.parent S) T := by
        by_cases hRH : H.IsRightHappy S T
        · simp only [hRH, not_true_eq_false, ↓reduceIte]
          exact mul_nonneg (mul_nonneg hβ hB_nn) (hrb_nn T)
        · simp only [hRH, not_false_eq_true, ↓reduceIte, le_rfl]
      have hmax_le :
          max (if ¬ H.IsLeftHappy S T then
                β * (∑ e ∈ H.polyA S ∩ H.cutAcross S, x₀ e) * redBotCanonical H μ (H.parent S) T
              else 0)
              (if ¬ H.IsRightHappy S T then
                β * (∑ e ∈ H.polyB S ∩ H.cutAcross S, x₀ e) * redBotCanonical H μ (H.parent S) T
              else 0) ≤
          β * max (∑ e ∈ H.restrictAcross S (H.polyA S), x₀ e)
                  (∑ e ∈ H.restrictAcross S (H.polyB S), x₀ e) *
            redBotCanonical H μ (H.parent S) T := by
        refine max_le (h1.trans ?_) (h2.trans ?_)
        · exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (le_max_left _ _) hβ) (hrb_nn T)
        · exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (le_max_right _ _) hβ) (hrb_nn T)
      have hsum_le :
          max (if ¬ H.IsLeftHappy S T then
                β * (∑ e ∈ H.polyA S ∩ H.cutAcross S, x₀ e) * redBotCanonical H μ (H.parent S) T
              else 0)
              (if ¬ H.IsRightHappy S T then
                β * (∑ e ∈ H.polyB S ∩ H.cutAcross S, x₀ e) * redBotCanonical H μ (H.parent S) T
              else 0) +
          β * (∑ e ∈ H.polyC S ∩ H.cutAcross S, x₀ e) * redBotCanonical H μ (H.parent S) T ≤
          β * M * redBotCanonical H μ (H.parent S) T := by
        change _ ≤ β * (max (∑ e ∈ H.restrictAcross S (H.polyA S), x₀ e)
                            (∑ e ∈ H.restrictAcross S (H.polyB S), x₀ e) +
                        ∑ e ∈ H.restrictAcross S (H.polyC S), x₀ e) *
                      redBotCanonical H μ (H.parent S) T
        have heq : β * (max (∑ e ∈ H.restrictAcross S (H.polyA S), x₀ e)
                            (∑ e ∈ H.restrictAcross S (H.polyB S), x₀ e) +
                        ∑ e ∈ H.restrictAcross S (H.polyC S), x₀ e) *
                      redBotCanonical H μ (H.parent S) T =
            β * max (∑ e ∈ H.restrictAcross S (H.polyA S), x₀ e)
                    (∑ e ∈ H.restrictAcross S (H.polyB S), x₀ e) *
                redBotCanonical H μ (H.parent S) T +
            β * (∑ e ∈ H.polyC S ∩ H.cutAcross S, x₀ e) * redBotCanonical H μ (H.parent S) T := by
          unfold Hierarchy.restrictAcross; ring
        linarith only [hmax_le, heq]
      have hmul := mul_le_mul_of_nonneg_left hsum_le (by linarith only [hε_nn] : (0 : ℝ) ≤ 1 + ε_η)
      linarith only [hmul]
  -- Take expectation and rewrite using `prob_condRand` + `randProb_redBotCanonical_of_lt`.
  have hexp_le : expect μ (increaseBotAcross H μ β setup S) ≤
      ((1 + ε_η) * β * M) *
        ∑ T, if ¬ H.IsHappy S T then μ T * redBotCanonical H μ (H.parent S) T else 0 := by
    calc
      expect μ (increaseBotAcross H μ β setup S)
          ≤ expect μ (fun T => (1 + ε_η) * β * M *
              (if ¬ H.IsHappy S T then redBotCanonical H μ (H.parent S) T else 0)) :=
            sum_le_sum fun T _ => mul_le_mul_of_nonneg_left (hpt T) (hmax.1.1.1 T)
      _ = ((1 + ε_η) * β * M) *
            ∑ T, if ¬ H.IsHappy S T then μ T * redBotCanonical H μ (H.parent S) T else 0 := by
          unfold expect
          rw [mul_sum]
          refine sum_congr rfl fun T _ => ?_
          by_cases hH : H.IsHappy S T
          · simp [hH]
          · simp only [hH, not_false_eq_true, ↓reduceIte]; ring
  have hprob_eq :
      ∑ T, (if ¬ H.IsHappy S T then μ T * redBotCanonical H μ (H.parent S) T else 0) =
        pConst * prob (condRand μ (maxFlowEvent H μ (H.parent S))) (fun T => ¬ H.IsHappy S T) := by
    rw [← condRand_redBotCanonical_of_lt H hx₀ hmax hε hP,
        prob_condRand, randProb_redBotCanonical_of_lt H hx₀ hmax hε hP,
        mul_div_cancel₀ _ pConst_pos.ne']
    refine sum_congr rfl fun T _ => ?_
    by_cases hH : H.IsHappy S T <;> simp [hH]
  rw [hprob_eq] at hexp_le
  have hrhs : ((1 + ε_η) * β * M) *
      (pConst * prob (condRand μ (maxFlowEvent H μ (H.parent S))) (fun T => ¬ H.IsHappy S T)) =
      (1 + ε_η) * β * pConst * M *
        prob (condRand μ (maxFlowEvent H μ (H.parent S))) (fun T => ¬ H.IsHappy S T) := by
    ring
  linarith only [hexp_le, hrhs]

end MeasureHelpers

end MetricTSP.Payment.Bottom

end -- public section
