module

public import MetricTSP.Polygons.Happy
public import MetricTSP.Basic.SpanningTrees

import MetricTSP.Cuts.Basic
import MetricTSP.Cuts.NearMinCuts
import MetricTSP.Prelim.RandomSpanningTrees
import Mathlib.Tactic.Linarith

/-!
# Even-cut probability bounds for interior cuts and atoms (Section 4.4, Lemmas 4.26 and 4.27)

Formalization of **Lemma 4.26** (`lem:Astrictpeven`, `polygons.tex:836–845`) and **Lemma 4.27**
(`lem:atoms-even-whp`, `polygons.tex:847–870`), for an arbitrary spanning tree distribution `μ` on
`(V, E)` with marginals `x`:

* `lemma_4_26` (`lem:Astrictpeven`): for every cut `A ∈ 𝒞` that is neither leftmost nor rightmost,
  `P_μ[δ(A)_T = 2] ≥ 1 - 22 η` (the union bound `5 η + 7 η + 8 η = 20 η` gives `1 - 20 η ≥ 1 - 22 η`).
* `lemma_4_27` (`lem:atoms-even-whp`): for every atom `a_i ∈ 𝒞'` that is neither the leftmost nor
  the rightmost atom (`2 ≤ i ≤ m - 2`), `P_μ[δ(a_i)_T = 2] ≥ 1 - 42 η`.
-/

namespace MetricTSP.Polygon

open Finset

public section

variable {V : Type*} [Fintype V] [DecidableEq V] {P : PolygonSetting V} {η : ℝ}
variable (poly : Polygon P η)

/-! ### Private probability helpers -/

private theorem prob_not_eq_one_sub {ι : Type*} [Fintype ι] {μ : Finset ι → ℝ}
    (hμ : IsProbMeasure μ) (Q : Finset ι → Prop) :
    prob μ (fun T => ¬ Q T) = 1 - prob μ Q := by
  have hadd : prob μ (fun T => ¬ Q T) + prob μ Q = 1 := by
    unfold prob
    rw [← sum_add_distrib, ← hμ.2]
    refine sum_congr rfl fun T _ => ?_
    by_cases h : Q T <;> simp [h]
  linarith

private theorem prob_or_le {ι : Type*} [Fintype ι] {μ : Finset ι → ℝ}
    (hμ : IsProbMeasure μ) (Q₁ Q₂ : Finset ι → Prop) :
    prob μ (fun T => Q₁ T ∨ Q₂ T) ≤ prob μ Q₁ + prob μ Q₂ := by
  unfold prob
  rw [← sum_add_distrib]
  refine sum_le_sum fun T _ => ?_
  have hnn := hμ.1 T
  by_cases h1 : Q₁ T <;> by_cases h2 : Q₂ T <;> simp [h1, h2]
  linarith

private theorem prob_mono {ι : Type*} [Fintype ι] {μ : Finset ι → ℝ}
    (hμ : IsProbMeasure μ) {Q₁ Q₂ : Finset ι → Prop} (himp : ∀ T, Q₁ T → Q₂ T) :
    prob μ Q₁ ≤ prob μ Q₂ := by
  unfold prob
  refine sum_le_sum fun T _ => ?_
  have hnn := hμ.1 T
  by_cases h1 : Q₁ T
  · simp [h1, himp T h1]
  · by_cases h2 : Q₂ T <;> simp [h1, h2, hnn]

/-- Union bound for `|(F ∩ T)| = 2` from two disjoint subsets `E₁, E₂ ⊆ F` and remainder
`F \ (E₁ ∪ E₂)`. -/
private theorem prob_card_eq_two_of_two_parts {μ : Finset (Sym2 V) → ℝ}
    (hdist : IsSpanningTreeDist P.E μ) {F E₁ E₂ : Finset (Sym2 V)}
    (h1 : E₁ ⊆ F) (h2 : E₂ ⊆ F) (hdisj : Disjoint E₁ E₂) {p₁ p₂ p₃ : ℝ}
    (hp₁ : 1 - p₁ ≤ prob μ (fun T => (E₁ ∩ T).card = 1))
    (hp₂ : 1 - p₂ ≤ prob μ (fun T => (E₂ ∩ T).card = 1))
    (hp₃ : 1 - p₃ ≤ prob μ (fun T => T ∩ (F \ (E₁ ∪ E₂)) = ∅)) :
    1 - (p₁ + p₂ + p₃) ≤ prob μ (fun T => (F ∩ T).card = 2) := by
  have hsub : ∀ T, (F ∩ T).card ≠ 2 →
      ((E₁ ∩ T).card ≠ 1 ∨ (E₂ ∩ T).card ≠ 1) ∨ T ∩ (F \ (E₁ ∪ E₂)) ≠ ∅ := by
    intro T hne
    by_contra h
    push Not at h
    rcases h with ⟨⟨he1, he2⟩, hrem⟩
    apply hne
    have hFpart : F = (E₁ ∪ E₂) ∪ (F \ (E₁ ∪ E₂)) :=
      (union_sdiff_of_subset (union_subset h1 h2)).symm
    have hrem' : (F \ (E₁ ∪ E₂)) ∩ T = ∅ := by rw [inter_comm]; exact hrem
    have hFT : F ∩ T = (E₁ ∩ T) ∪ (E₂ ∩ T) := by
      conv_lhs => rw [hFpart]
      rw [union_inter_distrib_right, union_inter_distrib_right, hrem', union_empty]
    rw [hFT, card_union_of_disjoint (hdisj.mono inter_subset_left inter_subset_left), he1, he2]
  have hb1 : prob μ (fun T => (E₁ ∩ T).card ≠ 1) ≤ p₁ := by
    rw [prob_not_eq_one_sub hdist.1]; linarith
  have hb2 : prob μ (fun T => (E₂ ∩ T).card ≠ 1) ≤ p₂ := by
    rw [prob_not_eq_one_sub hdist.1]; linarith
  have hb3 : prob μ (fun T => T ∩ (F \ (E₁ ∪ E₂)) ≠ ∅) ≤ p₃ := by
    rw [prob_not_eq_one_sub hdist.1]; linarith
  have hu1 := prob_mono hdist.1 hsub
  have hu2 := prob_or_le hdist.1 (fun T => (E₁ ∩ T).card ≠ 1 ∨ (E₂ ∩ T).card ≠ 1)
    (fun T => T ∩ (F \ (E₁ ∪ E₂)) ≠ ∅)
  have hu3 := prob_or_le hdist.1 (fun T => (E₁ ∩ T).card ≠ 1) (fun T => (E₂ ∩ T).card ≠ 1)
  have hcompl := prob_not_eq_one_sub hdist.1 (fun T => (F ∩ T).card = 2)
  linarith

/-! ### Lemma 4.26 (`lem:Astrictpeven`) -/

/-- Shared core of Lemma 4.26: given `A, B, C ∈ 𝒞` with `A ⊂ B`, `C` crossing both `A` and `B`,
and `A ∪ C` crossing both `B` and `B \ C`, we obtain `P_μ[δ(A)_T = 2] ≥ 1 - 22 η`. -/
private theorem lemma_4_26_core {μ : Finset (Sym2 V) → ℝ}
    (hdist : IsSpanningTreeDist P.E μ) (hmarg : HasMarginals μ P.E P.x)
    {A B C : Finset V} (hAC : A ∈ poly.C) (hBC : B ∈ poly.C) (hCC : C ∈ poly.C)
    (hAB : A ⊆ B) (hCA : Crosses C A) (hCB : Crosses C B)
    (hAC_B : Crosses (A ∪ C) B) (hAC_BsC : Crosses (A ∪ C) (B \ C)) :
    1 - 22 * η ≤ prob μ (fun T => (cut P.E A ∩ T).card = 2) := by
  have hη0 := poly.η_nonneg
  have huA := poly.mem_u₀_not_mem hAC
  have hvA := poly.mem_v₀_not_mem hAC
  have huB := poly.mem_u₀_not_mem hBC
  have hvB := poly.mem_v₀_not_mem hBC
  have huC := poly.mem_u₀_not_mem hCC
  have hvC := poly.mem_v₀_not_mem hCC
  have huAC : P.u₀ ∉ A ∪ C := fun h => (mem_union.mp h).elim huA huC
  have hvAC : P.v₀ ∉ A ∪ C := fun h => (mem_union.mp h).elim hvA hvC
  have huBsC : P.u₀ ∉ B \ C := fun h => huB (mem_sdiff.mp h).1
  have hvBsC : P.v₀ ∉ B \ C := fun h => hvB (mem_sdiff.mp h).1
  have hAx := poly.mem_isNearMinCut_x hAC
  have hBx := poly.mem_isNearMinCut_x hBC
  have hCx := poly.mem_isNearMinCut_x hCC
  have hdecCA := lemma_2_5 P.graphX huC hvC huA hvA hCA hCx hAx
  have hdecCB := lemma_2_5 P.graphX huC hvC huB hvB hCB hCx hBx
  have hAC_nmc : IsNearMinCut P.E P.x (4 * η) (A ∪ C) := by
    have h := hdecCA.2.1; rw [union_comm] at h; exact poly.isNearMinCut_mono (by linarith) h
  have hdecAC_B := lemma_2_5 P.graphX huAC hvAC huB hvB hAC_B hAC_nmc hBx
  have hAinterC_nmc : IsNearMinCut P.E P.x (4 * η) (A ∩ C) := by
    have h := hdecCA.1; rw [inter_comm] at h; exact poly.isNearMinCut_mono (by linarith) h
  have hCsA_nmc : IsNearMinCut P.E P.x (4 * η) (C \ A) :=
    poly.isNearMinCut_mono (by linarith) hdecCA.2.2.1
  have hU1 : (A ∩ C) ∪ (C \ A) = C := by
    ext v; simp only [mem_union, mem_inter, mem_sdiff]; tauto
  have hdisj1 : Disjoint (A ∩ C) (C \ A) := by
    rw [Finset.disjoint_left]; intro v h1 h2; exact (mem_sdiff.mp h2).2 (mem_inter.mp h1).1
  have hp1 : 1 - 5 * η ≤ prob μ (fun T => (edgesBetween P.E (A ∩ C) (C \ A) ∩ T).card = 1) := by
    have hcor := corollary_2_24 (G := P.graphX) hdist hmarg hdisj1
      (by rw [inter_comm]; exact hCA.1) hCA.2.1
      (fun h => huA (mem_inter.mp h).1) (fun h => hvA (mem_inter.mp h).1)
      (fun h => huC (mem_sdiff.mp h).1) (fun h => hvC (mem_sdiff.mp h).1)
      hAinterC_nmc hCsA_nmc (by rw [hU1]; exact hCx)
    dsimp only [PolygonSetting.graphX] at hcor
    linarith
  have hAsC_nmc : IsNearMinCut P.E P.x (4 * η) (A \ C) :=
    poly.isNearMinCut_mono (by linarith) hdecCA.2.2.2
  have hBsAC_nmc : IsNearMinCut P.E P.x (6 * η) (B \ (A ∪ C)) :=
    poly.isNearMinCut_mono (by linarith) hdecAC_B.2.2.2
  have hBsC_nmc : IsNearMinCut P.E P.x (4 * η) (B \ C) :=
    poly.isNearMinCut_mono (by linarith) hdecCB.2.2.2
  have hU2 : (A \ C) ∪ (B \ (A ∪ C)) = B \ C := by
    ext v; simp only [mem_union, mem_sdiff]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact ⟨hAB h1, h2⟩
      · exact ⟨h1, fun hvC => h2 (Or.inr hvC)⟩
    · rintro ⟨hvB, hvC⟩
      by_cases hvA : v ∈ A
      · exact Or.inl ⟨hvA, hvC⟩
      · exact Or.inr ⟨hvB, fun h => h.elim hvA hvC⟩
  have hdisj2 : Disjoint (A \ C) (B \ (A ∪ C)) := by
    rw [Finset.disjoint_left]; intro v h1 h2
    exact (mem_sdiff.mp h2).2 (mem_union_left C (mem_sdiff.mp h1).1)
  have hp2 : 1 - 7 * η ≤
      prob μ (fun T => (edgesBetween P.E (A \ C) (B \ (A ∪ C)) ∩ T).card = 1) := by
    have hcor := corollary_2_24 (G := P.graphX) hdist hmarg hdisj2
      hCA.2.2.1 hAC_B.2.2.1
      (fun h => huA (mem_sdiff.mp h).1) (fun h => hvA (mem_sdiff.mp h).1)
      (fun h => huB (mem_sdiff.mp h).1) (fun h => hvB (mem_sdiff.mp h).1)
      hAsC_nmc hBsAC_nmc (by rw [hU2]; exact hBsC_nmc)
    dsimp only [PolygonSetting.graphX] at hcor
    linarith
  have hw1 : 1 - 3 * η ≤ ∑ e ∈ edgesBetween P.E (A ∩ C) (C \ A), P.x e := by
    have h6 := (lemma_2_6 P.graphX huC hvC huA hvA hCA hCx hAx).1
    dsimp only [PolygonSetting.graphX] at h6
    rw [inter_comm] at h6
    linarith
  have hw2 : 1 - 3 * η ≤ ∑ e ∈ edgesBetween P.E (A \ C) (B \ (A ∪ C)), P.x e := by
    have h6 := (lemma_2_6 P.graphX huAC hvAC huBsC hvBsC hAC_BsC hAC_nmc hBsC_nmc).2.1
    dsimp only [PolygonSetting.graphX] at h6
    have hI : (A ∪ C) ∩ (B \ C) = A \ C := by
      ext v; simp only [mem_inter, mem_union, mem_sdiff]
      constructor
      · rintro ⟨hvA | hvC, _, hnvC⟩
        · exact ⟨hvA, hnvC⟩
        · exact absurd hvC hnvC
      · rintro ⟨hvA, hnvC⟩; exact ⟨Or.inl hvA, hAB hvA, hnvC⟩
    have hD : (B \ C) \ (A ∪ C) = B \ (A ∪ C) := by
      ext v; simp only [mem_sdiff, mem_union]; tauto
    rw [hI, hD] at h6
    linarith
  set E₁ := edgesBetween P.E (A ∩ C) (C \ A)
  set E₂ := edgesBetween P.E (A \ C) (B \ (A ∪ C))
  have hE1_sub : E₁ ⊆ cut P.E A := by
    rw [cut_eq_edgesBetween_compl]
    exact edgesBetween_mono inter_subset_left
      (fun v hv => mem_compl.mpr (mem_sdiff.mp hv).2)
  have hE2_sub : E₂ ⊆ cut P.E A := by
    rw [cut_eq_edgesBetween_compl]
    exact edgesBetween_mono sdiff_subset
      (fun v hv => mem_compl.mpr fun hvA => (mem_sdiff.mp hv).2 (mem_union_left C hvA))
  have hE12_disj : Disjoint E₁ E₂ := by
    refine disjoint_edgesBetween (Or.inl ?_) (Or.inl ?_)
    · rw [Finset.disjoint_left]; intro v h1 h2; exact (mem_sdiff.mp h2).2 (mem_inter.mp h1).2
    · rw [Finset.disjoint_left]; intro v h1 h2
      exact (mem_sdiff.mp h2).2 (mem_union_left C (mem_inter.mp h1).1)
  have hrem_w : ∑ e ∈ cut P.E A \ (E₁ ∪ E₂), P.x e ≤ 8 * η := by
    have hsplit : ∑ e ∈ cut P.E A, P.x e =
        ∑ e ∈ E₁, P.x e + ∑ e ∈ E₂, P.x e + ∑ e ∈ cut P.E A \ (E₁ ∪ E₂), P.x e := by
      have hU := sum_union (s₁ := E₁ ∪ E₂) (s₂ := cut P.E A \ (E₁ ∪ E₂))
        disjoint_sdiff_self_right (f := P.x)
      rw [union_sdiff_of_subset (union_subset hE1_sub hE2_sub), sum_union hE12_disj] at hU
      exact hU
    unfold IsNearMinCut at hAx
    linarith
  have hp3 : 1 - 8 * η ≤ prob μ (fun T => T ∩ (cut P.E A \ (E₁ ∪ E₂)) = ∅) := by
    have hrem_sub : cut P.E A \ (E₁ ∪ E₂) ⊆ P.E := sdiff_subset.trans (cut_subset P.E A)
    have hf := fact_2_25 hdist hmarg hrem_sub
    linarith
  have hcomb := prob_card_eq_two_of_two_parts hdist hE1_sub hE2_sub hE12_disj hp1 hp2 hp3
  linarith

/-- **Lemma 4.26** (`lem:Astrictpeven`, Section 4.4, `polygons.tex:836–845`).
For every cut `A ∈ 𝒞` that is not a leftmost or a rightmost cut,
`P_μ[δ(A)_T = 2] ≥ 1 - 22 η`. -/
theorem lemma_4_26 {μ : Finset (Sym2 V) → ℝ}
    (hdist : IsSpanningTreeDist P.E μ) (hmarg : HasMarginals μ P.E P.x)
    {A : Finset V} (hA : A ∈ poly.C)
    (hnotL : ¬ poly.IsLeftmostCut A) (hnotR : ¬ poly.IsRightmostCut A) :
    1 - 22 * η ≤ prob μ (fun T => (cut P.E A ∩ T).card = 2) := by
  have hU := poly.leftHierarchy_union_rightHierarchy
  have hA' := hA
  rw [← hU, mem_union] at hA'
  rcases hA' with hAL | hAR
  · have hl_gt : 1 < poly.l A := by
      have := (poly.l_bounds hA).1
      have : poly.l A ≠ 1 := fun h => hnotL ⟨hA, h⟩
      omega
    obtain ⟨B, hpar, _⟩ := poly.exists_unique_strictLeftParent hAL hl_gt
    have hBL : B ∈ poly.leftHierarchy := hpar.1.1.1
    have hBC : B ∈ poly.C := poly.leftHierarchy_subset hBL
    have hAB_sub : A ⊆ B := hpar.1.1.2.2.subset
    have hAB_arc := (poly.subset_iff_arc hA hBC).mp hAB_sub
    have hlB_lt : poly.l B < poly.l A := by have := hpar.1.2; omega
    obtain ⟨C, hCR, hCA, hCB⟩ := poly.lemma_4_12_left hpar
    have hCC : C ∈ poly.C := poly.rightHierarchy_subset hCR
    have hAC_arc : poly.l A < poly.l C ∧ poly.l C < poly.r A ∧ poly.r A < poly.r C := by
      rcases (P.crosses_iff_crossesOnLeft_or_right
        (poly.mem_isOptInterval hCC) (poly.mem_isOptInterval hA)).mp hCA with h1 | h2
      · exact absurd ⟨C, poly.mem_isZNearMinCut hCC, h1⟩ (poly.mem_leftHierarchy.mp hAL).2
      · exact (poly.crossesOnLeft_iff_arc hA hCC).mp (P.crossesOnRight_iff_crossesOnLeft_symm.mp h2)
    have hBC_arc : poly.l B < poly.l C ∧ poly.l C < poly.r B ∧ poly.r B < poly.r C := by
      rcases (P.crosses_iff_crossesOnLeft_or_right
        (poly.mem_isOptInterval hCC) (poly.mem_isOptInterval hBC)).mp hCB with h1 | h2
      · exact absurd ⟨C, poly.mem_isZNearMinCut hCC, h1⟩ (poly.mem_leftHierarchy.mp hBL).2
      · exact (poly.crossesOnLeft_iff_arc hBC hCC).mp (P.crossesOnRight_iff_crossesOnLeft_symm.mp h2)
    have hAC_span : A ∪ C = poly.span (poly.l A) (poly.r C) := by
      conv_lhs => rw [poly.cut_eq_span hA, poly.cut_eq_span hCC, poly.span_union (by omega) (by omega)]
      have h1 : min (poly.l A) (poly.l C) = poly.l A := by omega
      have h2 : max (poly.r A) (poly.r C) = poly.r C := by omega
      rw [h1, h2]
    have hBsC_span : B \ C = poly.span (poly.l B) (poly.l C) := by
      conv_lhs =>
        rw [poly.cut_eq_span hBC, poly.cut_eq_span hCC,
          poly.span_sdiff_right (poly.r_bounds hBC).2 (poly.r_bounds hCC).2
            (by omega) (by omega) (by omega)]
    have hAC_B : Crosses (A ∪ C) B := by
      rw [hAC_span, poly.cut_eq_span hBC]
      exact (poly.span_crosses (poly.l_bounds hBC).1 (poly.r_bounds hBC).2 (poly.r_bounds hCC).2
        hlB_lt (by omega) hBC_arc.2.2).symm
    have hAC_BsC : Crosses (A ∪ C) (B \ C) := by
      rw [hAC_span, hBsC_span]
      exact (poly.span_crosses (poly.l_bounds hBC).1 (by have := (poly.r_bounds hCC).2; omega)
        (poly.r_bounds hCC).2 hlB_lt hAC_arc.1 (by omega)).symm
    exact poly.lemma_4_26_core hdist hmarg hA hBC hCC hAB_sub hCA hCB hAC_B hAC_BsC
  · have hr_lt : poly.r A < poly.m := by
      have := (poly.r_bounds hA).2
      have : poly.r A ≠ poly.m := fun h => hnotR ⟨hA, h⟩
      omega
    obtain ⟨B, hpar, _⟩ := poly.exists_unique_strictRightParent hAR hr_lt
    have hBR : B ∈ poly.rightHierarchy := hpar.1.1.1
    have hBC : B ∈ poly.C := poly.rightHierarchy_subset hBR
    have hAB_sub : A ⊆ B := hpar.1.1.2.2.subset
    have hAB_arc := (poly.subset_iff_arc hA hBC).mp hAB_sub
    have hrA_lt : poly.r A < poly.r B := by have := hpar.1.2; omega
    obtain ⟨C, hCL, hCA, hCB⟩ := poly.lemma_4_12_right hpar
    have hCC : C ∈ poly.C := poly.leftHierarchy_subset hCL
    have hCA_arc : poly.l C < poly.l A ∧ poly.l A < poly.r C ∧ poly.r C < poly.r A := by
      rcases (P.crosses_iff_crossesOnLeft_or_right
        (poly.mem_isOptInterval hCC) (poly.mem_isOptInterval hA)).mp hCA with h1 | h2
      · exact (poly.crossesOnLeft_iff_arc hCC hA).mp h1
      · exact absurd ⟨C, poly.mem_isZNearMinCut hCC, h2⟩ (poly.mem_rightHierarchy.mp hAR).2
    have hCB_arc : poly.l C < poly.l B ∧ poly.l B < poly.r C ∧ poly.r C < poly.r B := by
      rcases (P.crosses_iff_crossesOnLeft_or_right
        (poly.mem_isOptInterval hCC) (poly.mem_isOptInterval hBC)).mp hCB with h1 | h2
      · exact (poly.crossesOnLeft_iff_arc hCC hBC).mp h1
      · exact absurd ⟨C, poly.mem_isZNearMinCut hCC, h2⟩ (poly.mem_rightHierarchy.mp hBR).2
    have hAC_span : A ∪ C = poly.span (poly.l C) (poly.r A) := by
      conv_lhs => rw [poly.cut_eq_span hA, poly.cut_eq_span hCC, poly.span_union (by omega) (by omega)]
      have h1 : min (poly.l A) (poly.l C) = poly.l C := by omega
      have h2 : max (poly.r A) (poly.r C) = poly.r A := by omega
      rw [h1, h2]
    have hBsC_span : B \ C = poly.span (poly.r C) (poly.r B) := by
      conv_lhs =>
        rw [poly.cut_eq_span hBC, poly.cut_eq_span hCC,
          poly.span_sdiff_left (poly.r_bounds hBC).2 (poly.r_bounds hCC).2
            (by omega) (by omega) (by omega)]
    have hAC_B : Crosses (A ∪ C) B := by
      rw [hAC_span, poly.cut_eq_span hBC]
      exact poly.span_crosses (poly.l_bounds hCC).1 (poly.r_bounds hA).2 (poly.r_bounds hBC).2
        hCB_arc.1 (by omega) hrA_lt
    have hAC_BsC : Crosses (A ∪ C) (B \ C) := by
      rw [hAC_span, hBsC_span]
      exact poly.span_crosses (poly.l_bounds hCC).1 (poly.r_bounds hA).2 (poly.r_bounds hBC).2
        (by omega) hCA_arc.2.2 hrA_lt
    exact poly.lemma_4_26_core hdist hmarg hA hBC hCC hAB_sub hCA hCB hAC_B hAC_BsC

/-! ### Lemma 4.27 (`lem:atoms-even-whp`) -/

/-- **Lemma 4.27** (`lem:atoms-even-whp`, Section 4.4, `polygons.tex:847–870`).
For any atom `a_i ∈ 𝒞'` that is neither the leftmost atom `a₁` nor the rightmost atom `a_{m-1}`
(`2 ≤ i ≤ m - 2`), `P_μ[δ(a_i)_T = 2] ≥ 1 - 42 η`. -/
theorem lemma_4_27 {μ : Finset (Sym2 V) → ℝ}
    (hdist : IsSpanningTreeDist P.E μ) (hmarg : HasMarginals μ P.E P.x)
    {i : ℕ} (hi2 : 2 ≤ i) (him : i ≤ poly.m - 2)
    (hmem : poly.atom i ∈ poly.relevantCuts) :
    1 - 42 * η ≤ prob μ (fun T => (cut P.E (poly.atom i) ∩ T).card = 2) := by
  have hm := poly.four_le_m
  have hai_Z : P.IsZNearMinCut η (poly.atom i) := poly.relevantCuts_isZNearMinCut hmem
  have hai_x : IsNearMinCut P.E P.x (2 * η) (poly.atom i) := P.isNearMinCut_x_of_isZNearMinCut hai_Z
  have hpairR := poly.lemma_4_18 (i := i) (by omega) him
  have hpairL := poly.lemma_4_18 (i := i - 1) (by omega) (by omega)
  have hsub1 : i - 1 + 1 = i := by omega
  rw [hsub1] at hpairL
  have hprev_nmc : IsNearMinCut P.E P.x (14 * η) (poly.atom (i - 1)) :=
    poly.lemma_4_19 (by omega) (by omega)
  have hnext_nmc : IsNearMinCut P.E P.x (14 * η) (poly.atom (i + 1)) :=
    poly.lemma_4_19 (by omega) (by omega)
  have hd_next : Disjoint (poly.atom i) (poly.atom (i + 1)) :=
    poly.atom_disjoint (by omega) (by omega) (by omega)
  have hd_prev : Disjoint (poly.atom (i - 1)) (poly.atom i) :=
    poly.atom_disjoint (by omega) (by omega) (by omega)
  have hpR : 1 - 14 * η ≤
      prob μ (fun T => (edgesBetween P.E (poly.atom i) (poly.atom (i + 1)) ∩ T).card = 1) := by
    have hcor := corollary_2_24 (G := P.graphX) hdist hmarg hd_next
      (poly.atom_nonempty (by omega)) (poly.atom_nonempty (by omega))
      (poly.u₀_not_mem_atom (by omega) (by omega)) (poly.v₀_not_mem_atom (by omega) (by omega))
      (poly.u₀_not_mem_atom (by omega) (by omega)) (poly.v₀_not_mem_atom (by omega) (by omega))
      hai_x hnext_nmc hpairR.1
    dsimp only [PolygonSetting.graphX] at hcor
    linarith
  have hpL : 1 - 14 * η ≤
      prob μ (fun T => (edgesBetween P.E (poly.atom (i - 1)) (poly.atom i) ∩ T).card = 1) := by
    have hcor := corollary_2_24 (G := P.graphX) hdist hmarg hd_prev
      (poly.atom_nonempty (by omega)) (poly.atom_nonempty (by omega))
      (poly.u₀_not_mem_atom (by omega) (by omega)) (poly.v₀_not_mem_atom (by omega) (by omega))
      (poly.u₀_not_mem_atom (by omega) (by omega)) (poly.v₀_not_mem_atom (by omega) (by omega))
      hprev_nmc hai_x hpairL.1
    dsimp only [PolygonSetting.graphX] at hcor
    linarith
  set E₁ := edgesBetween P.E (poly.atom (i - 1)) (poly.atom i)
  set E₂ := edgesBetween P.E (poly.atom i) (poly.atom (i + 1))
  have hE1_sub : E₁ ⊆ cut P.E (poly.atom i) := by
    dsimp only [E₁]
    rw [edgesBetween_comm, cut_eq_edgesBetween_compl]
    exact edgesBetween_mono subset_rfl
      (fun v hv => mem_compl.mpr (Finset.disjoint_left.mp hd_prev hv))
  have hE2_sub : E₂ ⊆ cut P.E (poly.atom i) := by
    dsimp only [E₂]
    rw [cut_eq_edgesBetween_compl]
    exact edgesBetween_mono subset_rfl
      (fun v hv => mem_compl.mpr (Finset.disjoint_right.mp hd_next hv))
  have hE12_disj : Disjoint E₁ E₂ := by
    dsimp only [E₁, E₂]
    rw [edgesBetween_comm P.E (poly.atom (i - 1)) (poly.atom i)]
    exact disjoint_edgesBetween_right
      (poly.atom_disjoint (by omega) (by omega) (by omega)) hd_next
  have hrem_w : ∑ e ∈ cut P.E (poly.atom i) \ (E₁ ∪ E₂), P.x e ≤ 14 * η := by
    have hsplit : ∑ e ∈ cut P.E (poly.atom i), P.x e =
        ∑ e ∈ E₁, P.x e + ∑ e ∈ E₂, P.x e +
          ∑ e ∈ cut P.E (poly.atom i) \ (E₁ ∪ E₂), P.x e := by
      have hU := sum_union (s₁ := E₁ ∪ E₂) (s₂ := cut P.E (poly.atom i) \ (E₁ ∪ E₂))
        disjoint_sdiff_self_right (f := P.x)
      rw [union_sdiff_of_subset (union_subset hE1_sub hE2_sub), sum_union hE12_disj] at hU
      exact hU
    unfold IsNearMinCut at hai_x
    linarith [hpairL.2, hpairR.2]
  have hp3 : 1 - 14 * η ≤ prob μ (fun T => T ∩ (cut P.E (poly.atom i) \ (E₁ ∪ E₂)) = ∅) := by
    have hrem_sub : cut P.E (poly.atom i) \ (E₁ ∪ E₂) ⊆ P.E :=
      sdiff_subset.trans (cut_subset P.E (poly.atom i))
    have hf := fact_2_25 hdist hmarg hrem_sub
    linarith
  have hcomb := prob_card_eq_two_of_two_parts hdist hE1_sub hE2_sub hE12_disj hpL hpR hp3
  linarith

end -- public section

end MetricTSP.Polygon
