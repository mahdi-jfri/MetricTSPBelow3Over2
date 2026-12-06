module

public import MetricTSP.Polygons.Statements

import MetricTSP.Hierarchy.Construction
import MetricTSP.Polygons.BothSides
import MetricTSP.Polygons.Triangles
import MetricTSP.Polygons.MainTechnical
import MetricTSP.Cuts.NearMinCuts
import MetricTSP.Cuts.Basic
import Mathlib.Tactic.Linarith

/-!
# Proof of Theorem 4.6 (`lem:beforetechnicalthm`, Section 4.5)

Formalizes the deduction of Theorem 4.6 (`lem:beforetechnicalthm`, Section 4.2,
`polygons.tex:309–327`) from Theorem 4.2 (`thm:cutsbothsides`, already proved in
`MetricTSP/Polygons/BothSides.lean`), Theorem 4.24 (`thm:crossed-one-side`, passed as
`Theorem_4_24_Statement`), Lemma 4.25 (`lem:trianglereduction`, proved in
`MetricTSP/Polygons/Triangles.lean`), and Theorem 4.33 (`thm:payment-main`, passed as
`Theorem_4_33_Statement`), following `polygons.tex:1116–1142`.

Departure from the paper:
1. At `polygons.tex:1119`, `s*` is written as the sum of the vector from Theorem 4.2 and a single
   vector from Theorem 4.24, omitting the sum over all non-triangle polygons and the vectors from
   Lemma 4.25 over all triangles (used in Type 5 at `polygons.tex:1141`; the text also prints "4
   groups" instead of 5). We sum `s*` from Theorem 4.2, Theorem 4.24 over all non-triangle polygon
   cuts, and Lemma 4.25 over all triangle cuts; by Observation 4.35 each OPT edge is interior to at
   most one polygon or triangle, and `87 ≤ 181`, so `E[s*_{e*}] ≤ (37 + 181) η β = 218 η β` still
   holds. See `corrections/paper.md`, "Theorem 4.6, the sum `s*` and the number of groups".
2. At `polygons.tex:1130`, Type 2 invokes `p(S)` and Theorem 4.33 (iv) for all `S ∈ ℋ` whose parent
   is not a polygon cut, leaving the root cut `S = V \ {u₀, v₀} ∈ ℋ` (which has no parent)
   unhandled. We handle `S = V \ {u₀, v₀}` directly via `card_cut_compl_u0v0_eq_two`
   (`polygons.tex:348`), which gives `δ(V \ {u₀, v₀})_T = 2` almost surely (so it is never odd).
   See `corrections/paper.md`, "Theorem 4.6, the root cut in Type 2".
-/

public section

namespace MetricTSP

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ### Expectation linearity helpers -/

private theorem expect_add {ι : Type*} [Fintype ι] (μ : Finset ι → ℝ)
    (f g : Finset ι → ℝ) :
    expect μ (fun T => f T + g T) = expect μ f + expect μ g := by
  unfold expect
  rw [← sum_add_distrib]
  refine sum_congr rfl fun T _ => by ring

private theorem expect_sum {ι α : Type*} [Fintype ι] [DecidableEq α] (μ : Finset ι → ℝ)
    (s : Finset α) (f : α → Finset ι → ℝ) :
    expect μ (fun T => ∑ a ∈ s, f a T) = ∑ a ∈ s, expect μ (f a) := by
  induction s using Finset.induction with
  | empty => simp [expect]
  | insert a s ha ih =>
    simp only [sum_insert ha]
    rw [expect_add, ih]

/-! ### Max-entropy distribution transport to the constructed hierarchy -/

private theorem isMaxEntropyDist_hierarchy_of_polygonSetting (P : PolygonSetting V)
    {ε_η : ℝ} (H : Hierarchy P.x₀ P.u₀ P.v₀ ε_η) {μ : Finset (Sym2 V) → ℝ}
    (hμ : IsMaxEntropyDist P.E P.x μ) :
    IsMaxEntropyDist H.E P.x₀ μ := by
  have hE : H.E = P.E := hierarchy_E_eq_polygonSetting_E H
  have hx_eq : ∀ e ∈ P.E, P.x e = P.x₀ e := fun _ he => P.x_eq_x₀_of_mem_E he
  have hmarg_iff : ∀ ν, HasMarginals ν H.E P.x₀ ↔ HasMarginals ν P.E P.x := by
    intro ν
    rw [hE]
    exact ⟨fun h e he => by rw [hx_eq e he]; exact h e he,
      fun h e he => by rw [← hx_eq e he]; exact h e he⟩
  refine ⟨by rw [hE]; exact hμ.1, (hmarg_iff μ).mpr hμ.2.1, fun ν hνd hνm => ?_⟩
  exact hμ.2.2 ν (by rw [← hE]; exact hνd) ((hmarg_iff ν).mp hνm)

/-! ### Structural helpers for polygon and triangle cuts in `constructedHierarchy` -/

private theorem polygon_cut_ssubset_vertexSet {P : PolygonSetting V} {η : ℝ}
    (poly : Polygon P η) {S : Finset V} (hSC : S ∈ poly.C) :
    S ⊂ poly.vertexSet := by
  have hl := poly.l_bounds hSC
  have hr := poly.r_bounds hSC
  have hm := poly.four_le_m
  have hsub : S ⊆ poly.vertexSet := by
    rw [poly.cut_eq_span hSC]
    unfold Polygon.vertexSet
    exact biUnion_subset_biUnion_of_subset_left poly.atom (Ico_subset_Ico hl.1 hr.2)
  refine Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun hEq => ?_⟩
  apply poly.not_isLeftmostCut_and_isRightmostCut (S := S)
  refine ⟨⟨hSC, ?_⟩, ⟨hSC, ?_⟩⟩
  · by_contra hne
    obtain ⟨v, hv⟩ := poly.atom_nonempty (by omega : 1 < poly.m)
    have hvV : v ∈ poly.vertexSet :=
      mem_biUnion.mpr ⟨1, mem_Ico.mpr ⟨le_refl 1, by omega⟩, hv⟩
    rw [← hEq, poly.cut_eq_span hSC] at hvV
    rcases mem_biUnion.mp hvV with ⟨i, hi, hvi⟩
    have hi' := mem_Ico.mp hi
    exact Finset.disjoint_left.mp (poly.atom_disjoint (by omega) (by omega) (by omega)) hv hvi
  · by_contra hne
    obtain ⟨v, hv⟩ := poly.atom_nonempty (by omega : poly.m - 1 < poly.m)
    have hvV : v ∈ poly.vertexSet :=
      mem_biUnion.mpr ⟨poly.m - 1, mem_Ico.mpr ⟨by omega, by omega⟩, hv⟩
    rw [← hEq, poly.cut_eq_span hSC] at hvV
    rcases mem_biUnion.mp hvV with ⟨i, hi, hvi⟩
    have hi' := mem_Ico.mp hi
    exact Finset.disjoint_left.mp (poly.atom_disjoint (by omega) (by omega) (by omega)) hv hvi

private theorem cut_sdiff_vertexSet_subset_edgesAcross {P : PolygonSetting V} {η ε_η : ℝ}
    (hη0 : 0 ≤ η) (hη : η < 1) (hε : 14 * η ≤ ε_η)
    (poly : Polygon P η) {S : Finset V} (hSC : S ∈ poly.C) :
    cut P.E S \ cut P.E poly.vertexSet ⊆
      (constructedHierarchy P hη0 hη hε).edgesAcross poly.vertexSet := by
  let H := constructedHierarchy P hη0 hη hε
  have huC : poly.vertexSet ∈ H.cuts := by
    rw [constructedHierarchy_cuts]
    exact (mem_constructedCuts_iff hη).mpr (Or.inr (Or.inl ⟨poly, rfl⟩))
  have hSu : S ⊆ poly.vertexSet := (polygon_cut_ssubset_vertexSet poly hSC).subset
  have hch : H.children poly.vertexSet = (Finset.Ico 1 poly.m).image poly.atom :=
    constructedHierarchy_children_polygon hη0 hη hε poly
  have hl := poly.l_bounds hSC
  have hr := poly.r_bounds hSC
  intro e he
  rw [cut_sdiff_cut_of_subset P.E hSu] at he
  rw [H.mem_edgesAcross_iff huC]
  induction e using Sym2.ind with
  | _ a b =>
    have hpair : ∀ x y, x ∈ S → y ∈ poly.vertexSet \ S → s(x, y) ∈ P.E →
        ∃ u ∈ H.children poly.vertexSet, ∃ v ∈ H.children poly.vertexSet,
          u ≠ v ∧ s(x, y) ∈ H.topBundle u v := by
      intro x y hx hy hxyE
      have hyV : y ∈ poly.vertexSet := (mem_sdiff.mp hy).1
      have hyS : y ∉ S := (mem_sdiff.mp hy).2
      rw [poly.cut_eq_span hSC] at hx
      rcases mem_biUnion.mp hx with ⟨i, hi, hxi⟩
      rcases mem_biUnion.mp hyV with ⟨j, hj, hyj⟩
      have hi' := mem_Ico.mp hi
      have hj' := mem_Ico.mp hj
      have hij : i ≠ j := by
        intro hEq; subst hEq; apply hyS
        rw [poly.cut_eq_span hSC]; exact mem_biUnion.mpr ⟨i, hi, hyj⟩
      have hau : poly.atom i ∈ H.children poly.vertexSet := by
        rw [hch]; exact mem_image.mpr ⟨i, mem_Ico.mpr ⟨by omega, by omega⟩, rfl⟩
      have hav : poly.atom j ∈ H.children poly.vertexSet := by
        rw [hch]; exact mem_image.mpr ⟨j, hj, rfl⟩
      have hne : poly.atom i ≠ poly.atom j := fun hEq => by
        obtain ⟨w, hw⟩ := poly.atom_nonempty (by omega : i < poly.m)
        exact Finset.disjoint_left.mp (poly.atom_disjoint (by omega) hj'.2 hij) hw (hEq ▸ hw)
      refine ⟨poly.atom i, hau, poly.atom j, hav, hne, ?_⟩
      unfold Hierarchy.topBundle
      rw [hierarchy_E_eq_polygonSetting_E]
      exact mem_edgesBetween.mpr ⟨hxyE, Or.inl ⟨hxi, hyj⟩⟩
    rcases mem_edgesBetween.mp he with ⟨heE, ⟨ha, hb⟩ | ⟨hb, ha⟩⟩
    · exact hpair a b ha hb heE
    · obtain ⟨u, hu, v, hv, huv, hmem⟩ := hpair b a hb ha (by rwa [Sym2.eq_swap])
      exact ⟨u, hu, v, hv, huv, by rwa [Sym2.eq_swap] at hmem⟩

private theorem cut_leftmost_decomp {P : PolygonSetting V} {η : ℝ} (poly : Polygon P η)
    {S : Finset V} (ha1 : poly.atom 1 ⊆ S) (hSu : S ⊂ poly.vertexSet)
    (hdisjB : Disjoint S (poly.atom (poly.m - 1))) :
    let F := cut P.E S \ cut P.E poly.vertexSet
    cut P.E S = poly.partA ∪ F ∪ (cut P.E S ∩ poly.partC) ∧
    Disjoint poly.partA F ∧
    Disjoint (poly.partA ∪ F) (cut P.E S ∩ poly.partC) := by
  intro F
  have hm := poly.four_le_m
  have hA_sub_cut : poly.partA ⊆ cut P.E S := by
    unfold Polygon.partA
    rw [← poly.vertexSet_compl]
    exact (edgesBetween_mono ha1 subset_rfl).trans
      ((cut_inter_cut_of_subset P.E hSu.subset).symm.subset.trans inter_subset_left)
  have hA_sub_u : poly.partA ⊆ cut P.E poly.vertexSet := by
    unfold Polygon.partA
    rw [← poly.vertexSet_compl, cut_eq_edgesBetween_compl]
    exact edgesBetween_mono (subset_biUnion_of_mem poly.atom (mem_Ico.mpr ⟨le_refl 1, by omega⟩))
      subset_rfl
  have hdisj_AF : Disjoint poly.partA F := disjoint_sdiff_self_right.mono_left hA_sub_u
  have hdisj_AC : Disjoint poly.partA (cut P.E S ∩ poly.partC) := by
    refine Disjoint.mono_right inter_subset_right ?_
    unfold Polygon.partC
    exact disjoint_sdiff_self_right.mono_left subset_union_left
  have hdisj_FC : Disjoint F (cut P.E S ∩ poly.partC) :=
    disjoint_sdiff_self_left.mono_right (inter_subset_right.trans sdiff_subset)
  refine ⟨?_, hdisj_AF, Finset.disjoint_union_left.mpr ⟨hdisj_AC, hdisj_FC⟩⟩
  apply Finset.Subset.antisymm
  · intro e he
    by_cases heu : e ∈ cut P.E poly.vertexSet
    · by_cases heA : e ∈ poly.partA
      · exact mem_union_left _ (mem_union_left _ heA)
      · refine mem_union_right _ (mem_inter.mpr ⟨he, ?_⟩)
        unfold Polygon.partC
        refine mem_sdiff.mpr ⟨heu, fun hAB => ?_⟩
        rcases mem_union.mp hAB with hA | hB
        · exact heA hA
        · have heS0 : e ∈ edgesBetween P.E S (poly.atom 0) := by
            rw [← poly.vertexSet_compl, ← cut_inter_cut_of_subset P.E hSu.subset]
            exact mem_inter.mpr ⟨he, heu⟩
          have hB0 : Disjoint (poly.atom (poly.m - 1)) (poly.atom 0) :=
            poly.atom_disjoint (by omega) (by omega) (by omega)
          induction e using Sym2.ind with
          | _ a b =>
            rcases mem_edgesBetween.mp heS0 with ⟨_, ⟨haS, hb0⟩ | ⟨hbS, ha0⟩⟩ <;>
              rcases mem_edgesBetween.mp hB with ⟨_, ⟨haB, _⟩ | ⟨hbB, _⟩⟩
            · exact Finset.disjoint_left.mp hdisjB haS haB
            · exact Finset.disjoint_left.mp hB0 hbB hb0
            · exact Finset.disjoint_left.mp hB0 haB ha0
            · exact Finset.disjoint_left.mp hdisjB hbS hbB
    · exact mem_union_left _ (mem_union_right _ (mem_sdiff.mpr ⟨he, heu⟩))
  · exact union_subset (union_subset hA_sub_cut sdiff_subset) inter_subset_left

private theorem cut_rightmost_decomp {P : PolygonSetting V} {η : ℝ} (poly : Polygon P η)
    {S : Finset V} (haLast : poly.atom (poly.m - 1) ⊆ S) (hSu : S ⊂ poly.vertexSet)
    (hdisjA : Disjoint S (poly.atom 1)) :
    let F := cut P.E S \ cut P.E poly.vertexSet
    cut P.E S = poly.partB ∪ F ∪ (cut P.E S ∩ poly.partC) ∧
    Disjoint poly.partB F ∧
    Disjoint (poly.partB ∪ F) (cut P.E S ∩ poly.partC) := by
  intro F
  have hm := poly.four_le_m
  have hB_sub_cut : poly.partB ⊆ cut P.E S := by
    unfold Polygon.partB
    rw [← poly.vertexSet_compl]
    exact (edgesBetween_mono haLast subset_rfl).trans
      ((cut_inter_cut_of_subset P.E hSu.subset).symm.subset.trans inter_subset_left)
  have hB_sub_u : poly.partB ⊆ cut P.E poly.vertexSet := by
    unfold Polygon.partB
    rw [← poly.vertexSet_compl, cut_eq_edgesBetween_compl]
    exact edgesBetween_mono (subset_biUnion_of_mem poly.atom (mem_Ico.mpr ⟨by omega, by omega⟩))
      subset_rfl
  have hdisj_BF : Disjoint poly.partB F := disjoint_sdiff_self_right.mono_left hB_sub_u
  have hdisj_BC : Disjoint poly.partB (cut P.E S ∩ poly.partC) := by
    refine Disjoint.mono_right inter_subset_right ?_
    unfold Polygon.partC
    exact disjoint_sdiff_self_right.mono_left subset_union_right
  have hdisj_FC : Disjoint F (cut P.E S ∩ poly.partC) :=
    disjoint_sdiff_self_left.mono_right (inter_subset_right.trans sdiff_subset)
  refine ⟨?_, hdisj_BF, Finset.disjoint_union_left.mpr ⟨hdisj_BC, hdisj_FC⟩⟩
  apply Finset.Subset.antisymm
  · intro e he
    by_cases heu : e ∈ cut P.E poly.vertexSet
    · by_cases heB : e ∈ poly.partB
      · exact mem_union_left _ (mem_union_left _ heB)
      · refine mem_union_right _ (mem_inter.mpr ⟨he, ?_⟩)
        unfold Polygon.partC
        refine mem_sdiff.mpr ⟨heu, fun hAB => ?_⟩
        rcases mem_union.mp hAB with hA | hB
        · have heS0 : e ∈ edgesBetween P.E S (poly.atom 0) := by
            rw [← poly.vertexSet_compl, ← cut_inter_cut_of_subset P.E hSu.subset]
            exact mem_inter.mpr ⟨he, heu⟩
          have hA0 : Disjoint (poly.atom 1) (poly.atom 0) :=
            poly.atom_disjoint (by omega) (by omega) (by omega)
          induction e using Sym2.ind with
          | _ a b =>
            rcases mem_edgesBetween.mp heS0 with ⟨_, ⟨haS, hb0⟩ | ⟨hbS, ha0⟩⟩ <;>
              rcases mem_edgesBetween.mp hA with ⟨_, ⟨haA, _⟩ | ⟨hbA, _⟩⟩
            · exact Finset.disjoint_left.mp hdisjA haS haA
            · exact Finset.disjoint_left.mp hA0 hbA hb0
            · exact Finset.disjoint_left.mp hA0 haA ha0
            · exact Finset.disjoint_left.mp hdisjA hbS hbA
        · exact heB hB
    · exact mem_union_left _ (mem_union_right _ (mem_sdiff.mpr ⟨he, heu⟩))
  · exact union_subset (union_subset hB_sub_cut sdiff_subset) inter_subset_left

private theorem sum_min_zero_le_sum_subset {α : Type*} [DecidableEq α]
    {A B : Finset α} (hAB : A ⊆ B) (f : α → ℝ) :
    ∑ a ∈ B, min (f a) 0 ≤ ∑ a ∈ A, f a := by
  rw [← sum_sdiff hAB]
  have h1 : ∑ a ∈ B \ A, min (f a) 0 ≤ 0 :=
    sum_nonpos fun a _ => min_le_right (f a) 0
  have h2 : ∑ a ∈ A, min (f a) 0 ≤ ∑ a ∈ A, f a :=
    sum_le_sum fun a _ => min_le_left (f a) 0
  linarith

/-! ### Unhappy-polygon and unhappy-triangle payment helpers -/

private theorem polygon_unhappy_left {P : PolygonSetting V} {η ε_η : ℝ}
    (hη0 : 0 ≤ η) (hη : η < 1) (hε : 14 * η ≤ ε_η)
    {s : Sym2 V → ℝ} {T : Finset (Sym2 V)}
    (hpoly_pay : ∀ u ∈ (constructedHierarchy P hη0 hη hε).polygonCuts,
      ∀ F ⊆ (constructedHierarchy P hη0 hη hε).edgesAcross u,
        (1 : ℝ) - ε_η / 2 ≤ ∑ e ∈ F, P.x₀ e →
        (¬ (constructedHierarchy P hη0 hη hε).IsLeftHappy u T →
          0 ≤ ∑ e ∈ (constructedHierarchy P hη0 hη hε).polyA u, s e +
              ∑ e ∈ F, s e +
              ∑ e ∈ (constructedHierarchy P hη0 hη hε).polyC u, min (s e) 0))
    (poly : Polygon P η) {S : Finset V} (hSZ : P.IsZNearMinCut η S)
    (ha1 : poly.atom 1 ⊆ S) (hSu : S ⊂ poly.vertexSet)
    (hdisjB : Disjoint S (poly.atom (poly.m - 1)))
    (hFsub : cut P.E S \ cut P.E poly.vertexSet ⊆
      (constructedHierarchy P hη0 hη hε).edgesAcross poly.vertexSet)
    (hnotLH : ¬ poly.IsLeftHappy T) :
    0 ≤ ∑ e ∈ cut P.E S, s e := by
  let H := constructedHierarchy P hη0 hη hε
  have hu_poly : poly.vertexSet ∈ H.polygonCuts := by
    rw [constructedHierarchy_polygonCuts]
    exact mem_union_left _ ((mem_nonTrianglePolygonCuts_iff hη).mpr ⟨poly, rfl⟩)
  have hu_cut : poly.vertexSet ∈ constructedCuts P η hη := by
    rw [← constructedHierarchy_cuts hη0 hη hε]
    exact H.polygonCuts_subset hu_poly
  have hSnmc : IsNearMinCut P.E P.x ε_η S := by
    have h2 := P.isNearMinCut_x_of_isZNearMinCut hSZ
    unfold IsNearMinCut at h2 ⊢; linarith
  have hunmc : IsNearMinCut P.E P.x ε_η poly.vertexSet :=
    isNearMinCut_of_mem_constructedCuts hη0 hη hε hu_cut
  have hFwt : (1 : ℝ) - ε_η / 2 ≤ ∑ e ∈ cut P.E S \ cut P.E poly.vertexSet, P.x₀ e := by
    have h27 := (lemma_2_7 P.graphX hSZ.1 hSu
      (u₀_not_mem_constructedCuts hη hu_cut) (v₀_not_mem_constructedCuts hη hu_cut)
      hSnmc hunmc).2.2
    have hsum_eq : ∑ e ∈ cut P.E S \ cut P.E poly.vertexSet, P.x e =
        ∑ e ∈ cut P.E S \ cut P.E poly.vertexSet, P.x₀ e :=
      sum_congr rfl fun e he => P.x_eq_x₀_of_mem_E (cut_subset _ _ (mem_sdiff.mp he).1)
    rw [← hsum_eq]; exact h27
  have hnotLH_H : ¬ H.IsLeftHappy poly.vertexSet T := by
    rwa [constructedHierarchy_isLeftHappy_iff hη0 hη hε poly T]
  have hpay := hpoly_pay poly.vertexSet hu_poly _ hFsub hFwt hnotLH_H
  rw [constructedHierarchy_polyA_eq hη0 hη hε poly,
    constructedHierarchy_polyC_eq hη0 hη hε poly] at hpay
  obtain ⟨hdecomp, hd1, hd2⟩ := cut_leftmost_decomp poly ha1 hSu hdisjB
  rw [hdecomp, sum_union hd2, sum_union hd1]
  have hCmin := sum_min_zero_le_sum_subset (inter_subset_right : cut P.E S ∩ poly.partC ⊆ poly.partC) s
  linarith

private theorem polygon_unhappy_right {P : PolygonSetting V} {η ε_η : ℝ}
    (hη0 : 0 ≤ η) (hη : η < 1) (hε : 14 * η ≤ ε_η)
    {s : Sym2 V → ℝ} {T : Finset (Sym2 V)}
    (hpoly_pay : ∀ u ∈ (constructedHierarchy P hη0 hη hε).polygonCuts,
      ∀ F ⊆ (constructedHierarchy P hη0 hη hε).edgesAcross u,
        (1 : ℝ) - ε_η / 2 ≤ ∑ e ∈ F, P.x₀ e →
        (¬ (constructedHierarchy P hη0 hη hε).IsRightHappy u T →
          0 ≤ ∑ e ∈ (constructedHierarchy P hη0 hη hε).polyB u, s e +
              ∑ e ∈ F, s e +
              ∑ e ∈ (constructedHierarchy P hη0 hη hε).polyC u, min (s e) 0))
    (poly : Polygon P η) {S : Finset V} (hSZ : P.IsZNearMinCut η S)
    (haLast : poly.atom (poly.m - 1) ⊆ S) (hSu : S ⊂ poly.vertexSet)
    (hdisjA : Disjoint S (poly.atom 1))
    (hFsub : cut P.E S \ cut P.E poly.vertexSet ⊆
      (constructedHierarchy P hη0 hη hε).edgesAcross poly.vertexSet)
    (hnotRH : ¬ poly.IsRightHappy T) :
    0 ≤ ∑ e ∈ cut P.E S, s e := by
  let H := constructedHierarchy P hη0 hη hε
  have hu_poly : poly.vertexSet ∈ H.polygonCuts := by
    rw [constructedHierarchy_polygonCuts]
    exact mem_union_left _ ((mem_nonTrianglePolygonCuts_iff hη).mpr ⟨poly, rfl⟩)
  have hu_cut : poly.vertexSet ∈ constructedCuts P η hη := by
    rw [← constructedHierarchy_cuts hη0 hη hε]
    exact H.polygonCuts_subset hu_poly
  have hSnmc : IsNearMinCut P.E P.x ε_η S := by
    have h2 := P.isNearMinCut_x_of_isZNearMinCut hSZ
    unfold IsNearMinCut at h2 ⊢; linarith
  have hunmc : IsNearMinCut P.E P.x ε_η poly.vertexSet :=
    isNearMinCut_of_mem_constructedCuts hη0 hη hε hu_cut
  have hFwt : (1 : ℝ) - ε_η / 2 ≤ ∑ e ∈ cut P.E S \ cut P.E poly.vertexSet, P.x₀ e := by
    have h27 := (lemma_2_7 P.graphX hSZ.1 hSu
      (u₀_not_mem_constructedCuts hη hu_cut) (v₀_not_mem_constructedCuts hη hu_cut)
      hSnmc hunmc).2.2
    have hsum_eq : ∑ e ∈ cut P.E S \ cut P.E poly.vertexSet, P.x e =
        ∑ e ∈ cut P.E S \ cut P.E poly.vertexSet, P.x₀ e :=
      sum_congr rfl fun e he => P.x_eq_x₀_of_mem_E (cut_subset _ _ (mem_sdiff.mp he).1)
    rw [← hsum_eq]; exact h27
  have hnotRH_H : ¬ H.IsRightHappy poly.vertexSet T := by
    rwa [constructedHierarchy_isRightHappy_iff hη0 hη hε poly T]
  have hpay := hpoly_pay poly.vertexSet hu_poly _ hFsub hFwt hnotRH_H
  rw [constructedHierarchy_polyB_eq hη0 hη hε poly,
    constructedHierarchy_polyC_eq hη0 hη hε poly] at hpay
  obtain ⟨hdecomp, hd1, hd2⟩ := cut_rightmost_decomp poly haLast hSu hdisjA
  rw [hdecomp, sum_union hd2, sum_union hd1]
  have hCmin := sum_min_zero_le_sum_subset (inter_subset_right : cut P.E S ∩ poly.partC ⊆ poly.partC) s
  linarith

/-! ### Good-edge weight bound (part (iv) of Theorem 4.6) -/

private theorem good_edge_weight_bound {P : PolygonSetting V} {η ε_η : ℝ}
    (hη0 : 0 ≤ η) (hη : η < 1) (hε : 14 * η ≤ ε_η) (hε_small : ε_η ≤ 1 / 2)
    {Eg : Finset (Sym2 V)}
    (hbot_mem : ∀ e, (constructedHierarchy P hη0 hη hε).IsBottomEdge e → e ∈ Eg)
    (hdeg_good : ∀ S ∈ (constructedHierarchy P hη0 hη hε).cuts,
      S ≠ (constructedHierarchy P hη0 hη hε).root →
      (constructedHierarchy P hη0 hη hε).IsDegreeCut ((constructedHierarchy P hη0 hη hε).parent S) →
      (3 / 4 : ℝ) ≤ ∑ e ∈ cut (constructedHierarchy P hη0 hη hε).E S ∩ Eg, P.x₀ e)
    {S : Finset V} (hSZ : P.IsZNearMinCut η S) (hAtMost : P.CrossedOnAtMostOneSide η S)
    (hne_root : S ≠ univ \ {P.u₀, P.v₀}) :
    (3 / 4 : ℝ) ≤ ∑ e ∈ cut P.E S ∩ Eg, P.x e := by
  let H := constructedHierarchy P hη0 hη hε
  have hHE : H.E = P.E := hierarchy_E_eq_polygonSetting_E H
  have hS1 : S ∈ P.cutsCrossedAtMostOnce η := mem_cutsCrossedAtMostOnce.mpr ⟨hSZ, hAtMost⟩
  have hcomp_ne : (compOf P η S).Nonempty := ⟨S, mem_compOf.mpr ⟨hS1, CrossingReachable.refl hS1⟩⟩
  by_cases hcard1 : (compOf P η S).card = 1
  · have hSC_c : S ∈ constructedCuts P η hη := (mem_constructedCuts_iff hη).mpr (Or.inl ⟨hS1, hcard1⟩)
    have hSC : S ∈ H.cuts := by rw [constructedHierarchy_cuts]; exact hSC_c
    have hSne_root : S ≠ H.root := hne_root
    let u := H.parent S
    have huC : u ∈ H.cuts := H.parent_mem hSC hSne_root
    have huC_c : u ∈ constructedCuts P η hη := by rw [← constructedHierarchy_cuts hη0 hη hε]; exact huC
    by_cases hu_poly : u ∈ H.polygonCuts
    · have hsub : cut P.E S \ cut P.E u ⊆ cut P.E S ∩ Eg := by
        intro e he
        refine mem_inter.mpr ⟨(mem_sdiff.mp he).1, hbot_mem e ?_⟩
        have heA : e ∈ H.edgesAcross u :=
          H.cutAcross_subset_edgesAcross_parent hSC hSne_root
            (by unfold Hierarchy.cutAcross; rw [hHE]; exact he)
        have hf := mem_filter.mp heA
        exact ⟨hf.1, hf.2.symm ▸ hu_poly⟩
      have hle : ∑ e ∈ cut P.E S \ cut P.E u, P.x e ≤ ∑ e ∈ cut P.E S ∩ Eg, P.x e :=
        sum_le_sum_of_subset_of_nonneg hsub fun e _ _ => P.x_nonneg e
      have h27 := (lemma_2_7 P.graphX hSZ.1 (H.ssubset_parent hSC hSne_root)
        (u₀_not_mem_constructedCuts hη huC_c) (v₀_not_mem_constructedCuts hη huC_c)
        (isNearMinCut_of_mem_constructedCuts hη0 hη hε hSC_c)
        (isNearMinCut_of_mem_constructedCuts hη0 hη hε huC_c)).2.2
      change 1 - ε_η / 2 ≤ ∑ e ∈ cut P.E S \ cut P.E u, P.x e at h27
      linarith
    · have hu_deg : H.IsDegreeCut u := ⟨huC, hu_poly⟩
      have h34 := hdeg_good S hSC hSne_root hu_deg
      rw [hHE] at h34
      have hsum_eq : ∑ e ∈ cut P.E S ∩ Eg, P.x e = ∑ e ∈ cut P.E S ∩ Eg, P.x₀ e :=
        sum_congr rfl fun e he => P.x_eq_x₀_of_mem_E (cut_subset _ _ (mem_inter.mp he).1)
      rw [hsum_eq]; exact h34
  · have hcard2 : 2 ≤ (compOf P η S).card := by
      have h1 : 1 ≤ (compOf P η S).card := card_pos.mpr hcomp_ne
      omega
    let poly : Polygon P η := ⟨compOf P η S, hη, isCrossingComponent_compOf hS1, hcard2⟩
    have hSC : S ∈ poly.C := mem_compOf.mpr ⟨hS1, CrossingReachable.refl hS1⟩
    have hu_poly : poly.vertexSet ∈ H.polygonCuts := by
      rw [constructedHierarchy_polygonCuts]
      exact mem_union_left _ ((mem_nonTrianglePolygonCuts_iff hη).mpr ⟨poly, rfl⟩)
    have huC_c : poly.vertexSet ∈ constructedCuts P η hη := by
      rw [← constructedHierarchy_cuts hη0 hη hε]
      exact H.polygonCuts_subset hu_poly
    have hFsub := cut_sdiff_vertexSet_subset_edgesAcross hη0 hη hε poly hSC
    have hsub : cut P.E S \ cut P.E poly.vertexSet ⊆ cut P.E S ∩ Eg := by
      intro e he
      refine mem_inter.mpr ⟨(mem_sdiff.mp he).1, hbot_mem e ?_⟩
      have hf := mem_filter.mp (hFsub he)
      exact ⟨hf.1, hf.2.symm ▸ hu_poly⟩
    have hle : ∑ e ∈ cut P.E S \ cut P.E poly.vertexSet, P.x e ≤ ∑ e ∈ cut P.E S ∩ Eg, P.x e :=
      sum_le_sum_of_subset_of_nonneg hsub fun e _ _ => P.x_nonneg e
    have hSnmc : IsNearMinCut P.E P.x ε_η S := by
      have h2 := P.isNearMinCut_x_of_isZNearMinCut hSZ
      unfold IsNearMinCut at h2 ⊢; linarith
    have h27 := (lemma_2_7 P.graphX hSZ.1 (polygon_cut_ssubset_vertexSet poly hSC)
      (u₀_not_mem_constructedCuts hη huC_c) (v₀_not_mem_constructedCuts hη huC_c)
      hSnmc (isNearMinCut_of_mem_constructedCuts hη0 hη hε huC_c)).2.2
    change 1 - ε_η / 2 ≤ ∑ e ∈ cut P.E S \ cut P.E poly.vertexSet, P.x e at h27
    linarith

/-! ### Per-polygon/triangle slack family builder -/

private theorem exists_poly_slack_family (h424 : Theorem_4_24_Statement)
    {V : Type} [Fintype V] [DecidableEq V] (P : PolygonSetting V)
    {μ : Finset (Sym2 V) → ℝ} {η β : ℝ}
    (hdist : IsSpanningTreeDist P.E μ) (hmarg : HasMarginals μ P.E P.x)
    (hη0 : 0 ≤ η) (hη1 : η < 1) (hη100 : η < 1 / 100) (h14η : 14 * η ≤ 5 / 100) (hβ : 0 < β) :
    let H := constructedHierarchy P hη0 hη1 (show 14 * η ≤ epsEta η from le_refl _)
    ∃ sstar_u : Finset V → Finset (Sym2 V) → Sym2 V → ℝ,
      (∀ u T, μ T ≠ 0 → ∀ e ∈ P.Eopt, 0 ≤ sstar_u u T e) ∧
      (∀ u e, e ∈ P.Eopt → IsInteriorOptEdge P H u e →
        expect μ (fun T => sstar_u u T e) ≤ 181 * η * β) ∧
      (∀ u e, e ∈ P.Eopt → ¬ IsInteriorOptEdge P H u e →
        expect μ (fun T => sstar_u u T e) = 0) ∧
      (∀ u (poly : Polygon P η), u = poly.vertexSet →
        ∀ T, μ T ≠ 0 → ∀ s' : Sym2 V → ℝ, (∀ e ∈ P.E, -(P.x e * β) ≤ s' e) →
          ∀ S ∈ poly.relevantCuts, Odd (cut P.E S ∩ T).card →
            (poly.IsLeftmost S → poly.IsLeftHappy T) →
            (poly.IsRightmost S → poly.IsRightHappy T) →
            0 ≤ ∑ e ∈ cut P.E S, s' e + ∑ e ∈ cut P.Eopt S, sstar_u u T e) ∧
      (∀ u, u ∈ triangleCuts P η hη1 → ∀ X Y : Finset V,
        constructedPolyOrder P η hη1 u = [X, Y] →
        ∀ T, μ T ≠ 0 → ∀ s' : Sym2 V → ℝ, (∀ e ∈ P.E, -(P.x e * β) ≤ s' e) →
          (H.IsLeftHappy u T → Odd (cut P.E X ∩ T).card →
            0 ≤ ∑ e ∈ cut P.E X, s' e + ∑ e ∈ cut P.Eopt X, sstar_u u T e) ∧
          (H.IsRightHappy u T → Odd (cut P.E Y ∩ T).card →
            0 ≤ ∑ e ∈ cut P.E Y, s' e + ∑ e ∈ cut P.Eopt Y, sstar_u u T e)) := by
  classical
  intro H
  have hε_ge : 14 * η ≤ epsEta η := le_refl (14 * η)
  have hex : ∀ u : Finset V, ∃ f : Finset (Sym2 V) → Sym2 V → ℝ,
      (∀ T, μ T ≠ 0 → ∀ e ∈ P.Eopt, 0 ≤ f T e) ∧
      (∀ e ∈ P.Eopt, IsInteriorOptEdge P H u e → expect μ (fun T => f T e) ≤ 181 * η * β) ∧
      (∀ e ∈ P.Eopt, ¬ IsInteriorOptEdge P H u e → expect μ (fun T => f T e) = 0) ∧
      (∀ poly : Polygon P η, u = poly.vertexSet →
        ∀ T, μ T ≠ 0 → ∀ s' : Sym2 V → ℝ, (∀ e ∈ P.E, -(P.x e * β) ≤ s' e) →
          ∀ S ∈ poly.relevantCuts, Odd (cut P.E S ∩ T).card →
            (poly.IsLeftmost S → poly.IsLeftHappy T) →
            (poly.IsRightmost S → poly.IsRightHappy T) →
            0 ≤ ∑ e ∈ cut P.E S, s' e + ∑ e ∈ cut P.Eopt S, f T e) ∧
      (u ∈ triangleCuts P η hη1 → ∀ X Y : Finset V, constructedPolyOrder P η hη1 u = [X, Y] →
        ∀ T, μ T ≠ 0 → ∀ s' : Sym2 V → ℝ, (∀ e ∈ P.E, -(P.x e * β) ≤ s' e) →
          (H.IsLeftHappy u T → Odd (cut P.E X ∩ T).card →
            0 ≤ ∑ e ∈ cut P.E X, s' e + ∑ e ∈ cut P.Eopt X, f T e) ∧
          (H.IsRightHappy u T → Odd (cut P.E Y ∩ T).card →
            0 ≤ ∑ e ∈ cut P.E Y, s' e + ∑ e ∈ cut P.Eopt Y, f T e)) := by
    intro u
    by_cases hnt : u ∈ nonTrianglePolygonCuts P η hη1
    · obtain ⟨poly, rfl⟩ := (mem_nonTrianglePolygonCuts_iff hη1).mp hnt
      obtain ⟨f, hf_nn, hf_cut, hf_in, hf_out⟩ := h424 V P η β poly μ hdist hmarg hη100 hβ
      refine ⟨f, hf_nn, ?_, ?_, ?_, ?_⟩
      · intro e _ hint
        exact hf_in e ((isInteriorOptEdge_polygon_iff hη0 hη1 hε_ge poly e).mp hint)
      · intro e he hint
        exact hf_out e (mem_sdiff.mpr ⟨he, fun h =>
          hint ((isInteriorOptEdge_polygon_iff hη0 hη1 hε_ge poly e).mpr h)⟩)
      · intro poly' hEq
        have hC : poly.C = poly'.C := polygon_vertexSet_injective poly poly' hEq
        obtain rfl : poly = poly' := by cases poly; cases poly'; simp at hC; subst hC; rfl
        exact hf_cut
      · intro htri
        exact absurd htri (Finset.disjoint_left.mp (disjoint_nonTrianglePolygonCuts_triangleCuts hη1) hnt)
    · by_cases htri : u ∈ triangleCuts P η hη1
      · obtain ⟨X, Y, hord, _, _, _, hunion, hXC, hYC, _, hadj⟩ :=
          triangle_order_spec hη0 hη1 htri
        have hIX := isOptInterval_of_mem_constructedCuts hη1 hXC
        have hIY := isOptInterval_of_mem_constructedCuts hη1 hYC
        have hXnmc := isNearMinCut_of_mem_constructedCuts hη0 hη1 hε_ge hXC
        have hYnmc := isNearMinCut_of_mem_constructedCuts hη0 hη1 hε_ge hYC
        have hSnmc : IsNearMinCut P.E P.x (epsEta η) (X ∪ Y) := by
          rw [hunion]
          exact isNearMinCut_of_mem_constructedCuts hη0 hη1 hε_ge (mem_filter.mp htri).1
        obtain ⟨f, hf_nn, hf_cut, hf_in, hf_out⟩ :=
          lemma_4_25 P hdist hmarg hη0 h14η hβ hIX hIY hadj hXnmc hYnmc hSnmc
        refine ⟨f, hf_nn, ?_, ?_, ?_, ?_⟩
        · intro e _ hint
          have heEB := (isInteriorOptEdge_triangle_iff hη0 hη1 hε_ge htri hord e).mp hint
          have hle := hf_in e heEB
          nlinarith
        · intro e he hint
          have hnotEB : e ∉ edgesBetween P.Eopt X Y := fun h =>
            hint ((isInteriorOptEdge_triangle_iff hη0 hη1 hε_ge htri hord e).mpr h)
          exact hf_out e (mem_sdiff.mpr ⟨he, hnotEB⟩)
        · intro poly hEq
          exact absurd ((mem_nonTrianglePolygonCuts_iff hη1).mpr ⟨poly, hEq⟩) hnt
        · intro _ X' Y' hord' T hT s' hs'
          rw [hord] at hord'
          simp only [List.cons.injEq, and_true] at hord'
          rcases hord' with ⟨rfl, rfl⟩
          have hA_eq : H.polyA u = edgesBetween P.E (X ∪ Y)ᶜ X := by
            dsimp only [H]
            rw [constructedHierarchy_triangle_polyA_eq hη0 hη1 (show 14 * η ≤ epsEta η from le_refl _) htri hord, hunion]
          have hB_eq : H.polyB u = edgesBetween P.E Y (X ∪ Y)ᶜ := by
            dsimp only [H]
            rw [constructedHierarchy_triangle_polyB_eq hη0 hη1 (show 14 * η ≤ epsEta η from le_refl _) htri hord, hunion]
          exact ⟨fun hL hodd => (hf_cut T hT s' hs').1 (hA_eq ▸ hL.1) hodd,
            fun hR hodd => (hf_cut T hT s' hs').2 (hB_eq ▸ hR.1) hodd⟩
      · refine ⟨fun _ _ => 0, fun _ _ _ _ => le_refl 0, ?_, ?_, ?_, ?_⟩
        · intro _ _ hint
          have hmem : u ∈ constructedPolygonCuts P η hη1 := by
            rw [← constructedHierarchy_polygonCuts hη0 hη1 hε_ge]; exact hint.1
          rcases mem_union.mp hmem with h1 | h2
          · exact absurd h1 hnt
          · exact absurd h2 htri
        · intro _ _ _; simp [expect]
        · intro poly hEq
          exact absurd ((mem_nonTrianglePolygonCuts_iff hη1).mpr ⟨poly, hEq⟩) hnt
        · intro h; exact absurd h htri
  choose sstar_u h1 h2 h3 h4 h5 using hex
  exact ⟨sstar_u, h1, h2, h3, h4, h5⟩

/-! ### Rescue helpers for Types 4 (polygons) and 5 (triangles) -/

private theorem rescue_polygon_relevant {P : PolygonSetting V} {η ε_η : ℝ}
    (hη0 : 0 ≤ η) (hη : η < 1) (hε : 14 * η ≤ ε_η)
    {s : Sym2 V → ℝ} {sstar sstar_u : Sym2 V → ℝ} {T : Finset (Sym2 V)}
    (hpayL : ∀ u ∈ (constructedHierarchy P hη0 hη hε).polygonCuts,
      ∀ F ⊆ (constructedHierarchy P hη0 hη hε).edgesAcross u,
        (1 : ℝ) - ε_η / 2 ≤ ∑ e ∈ F, P.x₀ e →
        ¬ (constructedHierarchy P hη0 hη hε).IsLeftHappy u T →
        0 ≤ ∑ e ∈ (constructedHierarchy P hη0 hη hε).polyA u, s e +
            ∑ e ∈ F, s e +
            ∑ e ∈ (constructedHierarchy P hη0 hη hε).polyC u, min (s e) 0)
    (hpayR : ∀ u ∈ (constructedHierarchy P hη0 hη hε).polygonCuts,
      ∀ F ⊆ (constructedHierarchy P hη0 hη hε).edgesAcross u,
        (1 : ℝ) - ε_η / 2 ≤ ∑ e ∈ F, P.x₀ e →
        ¬ (constructedHierarchy P hη0 hη hε).IsRightHappy u T →
        0 ≤ ∑ e ∈ (constructedHierarchy P hη0 hη hε).polyB u, s e +
            ∑ e ∈ F, s e +
            ∑ e ∈ (constructedHierarchy P hη0 hη hε).polyC u, min (s e) 0)
    (poly : Polygon P η) {S : Finset V} (hSZ : P.IsZNearMinCut η S)
    (hSu : S ⊂ poly.vertexSet)
    (hFsub : cut P.E S \ cut P.E poly.vertexSet ⊆
      (constructedHierarchy P hη0 hη hε).edgesAcross poly.vertexSet)
    (hres : (poly.IsLeftmost S → poly.IsLeftHappy T) →
      (poly.IsRightmost S → poly.IsRightHappy T) →
      0 ≤ ∑ e ∈ cut P.E S, s e + ∑ e ∈ cut P.Eopt S, sstar_u e)
    (hge : ∑ e ∈ cut P.Eopt S, sstar_u e ≤ ∑ e ∈ cut P.Eopt S, sstar e)
    (hst_nn : 0 ≤ ∑ e ∈ cut P.Eopt S, sstar e) :
    0 ≤ ∑ e ∈ cut P.E S, s e + ∑ e ∈ cut P.Eopt S, sstar e := by
  have hm := poly.four_le_m
  by_cases hL : poly.IsLeftmost S
  · by_cases hLH : poly.IsLeftHappy T
    · have hnotR : ¬ poly.IsRightmost S := fun hR =>
        poly.not_isLeftmost_and_isRightmost ⟨hL, hR⟩
      linarith [hres (fun _ => hLH) (fun hR => absurd hR hnotR)]
    · have hgeom : poly.atom 1 ⊆ S ∧ Disjoint S (poly.atom (poly.m - 1)) := by
        rcases hL with ⟨hSC, hl1⟩ | rfl
        · have hrm : poly.r S < poly.m := by
            have hr := poly.r_bounds hSC
            by_contra hge
            exact poly.not_isLeftmostCut_and_isRightmostCut ⟨⟨hSC, hl1⟩, ⟨hSC, by omega⟩⟩
          refine ⟨?_, ?_⟩
          · rw [poly.cut_eq_span hSC, hl1]
            unfold Polygon.span
            exact subset_biUnion_of_mem poly.atom
              (mem_Ico.mpr ⟨le_refl 1, by have := poly.l_add_two_le_r hSC; omega⟩)
          · rw [poly.cut_eq_span hSC]
            unfold Polygon.span
            rw [Finset.disjoint_biUnion_left]
            intro i hi; have hi' := mem_Ico.mp hi
            exact poly.atom_disjoint (by omega) (by omega) (by omega)
        · exact ⟨subset_rfl, poly.atom_disjoint (by omega) (by omega) (by omega)⟩
      have hs_nn := polygon_unhappy_left hη0 hη hε hpayL poly hSZ hgeom.1 hSu hgeom.2 hFsub hLH
      linarith
  · by_cases hR : poly.IsRightmost S
    · by_cases hRH : poly.IsRightHappy T
      · linarith [hres (fun h => absurd h hL) (fun _ => hRH)]
      · have hgeom : poly.atom (poly.m - 1) ⊆ S ∧ Disjoint S (poly.atom 1) := by
          rcases hR with ⟨hSC, hrm⟩ | rfl
          · have h1lt : 1 < poly.l S := by
              have hl := poly.l_bounds hSC
              by_contra hle
              exact poly.not_isLeftmostCut_and_isRightmostCut ⟨⟨hSC, by omega⟩, ⟨hSC, hrm⟩⟩
            refine ⟨?_, ?_⟩
            · rw [poly.cut_eq_span hSC, hrm]
              unfold Polygon.span
              exact subset_biUnion_of_mem poly.atom
                (mem_Ico.mpr ⟨by have := poly.l_add_two_le_r hSC; omega, by omega⟩)
            · rw [poly.cut_eq_span hSC]
              unfold Polygon.span
              rw [Finset.disjoint_biUnion_left]
              intro i hi; have hi' := mem_Ico.mp hi
              exact poly.atom_disjoint (by omega) (by omega) (by omega)
          · exact ⟨subset_rfl, poly.atom_disjoint (by omega) (by omega) (by omega)⟩
        have hs_nn := polygon_unhappy_right hη0 hη hε hpayR poly hSZ hgeom.1 hSu hgeom.2 hFsub hRH
        linarith
    · linarith [hres (fun h => absurd h hL) (fun h => absurd h hR)]

private theorem rescue_triangle_child {P : PolygonSetting V} {η ε_η : ℝ}
    (hη0 : 0 ≤ η) (hη : η < 1) (hε : 14 * η ≤ ε_η)
    {s : Sym2 V → ℝ} {sstar sstar_u : Sym2 V → ℝ} {T : Finset (Sym2 V)}
    (hpayL : ∀ u ∈ (constructedHierarchy P hη0 hη hε).polygonCuts,
      ∀ F ⊆ (constructedHierarchy P hη0 hη hε).edgesAcross u,
        (1 : ℝ) - ε_η / 2 ≤ ∑ e ∈ F, P.x₀ e →
        ¬ (constructedHierarchy P hη0 hη hε).IsLeftHappy u T →
        0 ≤ ∑ e ∈ (constructedHierarchy P hη0 hη hε).polyA u, s e +
            ∑ e ∈ F, s e +
            ∑ e ∈ (constructedHierarchy P hη0 hη hε).polyC u, min (s e) 0)
    (hpayR : ∀ u ∈ (constructedHierarchy P hη0 hη hε).polygonCuts,
      ∀ F ⊆ (constructedHierarchy P hη0 hη hε).edgesAcross u,
        (1 : ℝ) - ε_η / 2 ≤ ∑ e ∈ F, P.x₀ e →
        ¬ (constructedHierarchy P hη0 hη hε).IsRightHappy u T →
        0 ≤ ∑ e ∈ (constructedHierarchy P hη0 hη hε).polyB u, s e +
            ∑ e ∈ F, s e +
            ∑ e ∈ (constructedHierarchy P hη0 hη hε).polyC u, min (s e) 0)
    {S u : Finset V} (hSZ : P.IsZNearMinCut η S)
    (hSC_c : S ∈ constructedCuts P η hη) (huC_c : u ∈ constructedCuts P η hη)
    (htri : u ∈ triangleCuts P η hη) (hSu : S ⊂ u)
    (hS_ch : S ∈ (constructedHierarchy P hη0 hη hε).children u)
    (hFsub : cut P.E S \ cut P.E u ⊆ (constructedHierarchy P hη0 hη hε).edgesAcross u)
    (htri_res : ∀ X Y : Finset V, constructedPolyOrder P η hη u = [X, Y] →
      ((constructedHierarchy P hη0 hη hε).IsLeftHappy u T → Odd (cut P.E X ∩ T).card →
        0 ≤ ∑ e ∈ cut P.E X, s e + ∑ e ∈ cut P.Eopt X, sstar_u e) ∧
      ((constructedHierarchy P hη0 hη hε).IsRightHappy u T → Odd (cut P.E Y ∩ T).card →
        0 ≤ ∑ e ∈ cut P.E Y, s e + ∑ e ∈ cut P.Eopt Y, sstar_u e))
    (hodd : Odd (cut P.E S ∩ T).card)
    (hge : ∑ e ∈ cut P.Eopt S, sstar_u e ≤ ∑ e ∈ cut P.Eopt S, sstar e)
    (hst_nn : 0 ≤ ∑ e ∈ cut P.Eopt S, sstar e) :
    0 ≤ ∑ e ∈ cut P.E S, s e + ∑ e ∈ cut P.Eopt S, sstar e := by
  let H := constructedHierarchy P hη0 hη hε
  have hu_poly : u ∈ H.polygonCuts := by
    rw [constructedHierarchy_polygonCuts]; exact mem_union_right _ htri
  obtain ⟨X, Y, hord, hch_eq, _, _, hunion, _, _, _, _⟩ := triangle_order_spec hη0 hη htri
  have hC_empty : H.polyC u = ∅ :=
    constructedHierarchy_triangle_polyC_eq hη0 hη hε htri hord hunion
  have hFwt : (1 : ℝ) - ε_η / 2 ≤ ∑ e ∈ cut P.E S \ cut P.E u, P.x₀ e := by
    have h27 := (lemma_2_7 P.graphX hSZ.1 hSu
      (u₀_not_mem_constructedCuts hη huC_c) (v₀_not_mem_constructedCuts hη huC_c)
      (isNearMinCut_of_mem_constructedCuts hη0 hη hε hSC_c)
      (isNearMinCut_of_mem_constructedCuts hη0 hη hε huC_c)).2.2
    have hsum_eq : ∑ e ∈ cut P.E S \ cut P.E u, P.x e =
        ∑ e ∈ cut P.E S \ cut P.E u, P.x₀ e :=
      sum_congr rfl fun e he => P.x_eq_x₀_of_mem_E (cut_subset _ _ (mem_sdiff.mp he).1)
    rw [← hsum_eq]; exact h27
  have hS_xy : S = X ∨ S = Y := by
    unfold Hierarchy.children at hS_ch
    rw [constructedHierarchy_cuts, hch_eq, mem_insert, mem_singleton] at hS_ch
    exact hS_ch
  rcases hS_xy with hSX | hSY
  · by_cases hLH : H.IsLeftHappy u T
    · have hres := (htri_res X Y hord).1 hLH (hSX ▸ hodd)
      rw [← hSX] at hres
      linarith
    · have hpay := hpayL u hu_poly _ hFsub hFwt hLH
      rw [hC_empty, sum_empty, add_zero] at hpay
      have hA_eq : H.polyA u = cut P.E S ∩ cut P.E u := by
        rw [constructedHierarchy_triangle_polyA_eq hη0 hη hε htri hord,
          cut_inter_cut_of_subset P.E hSu.subset, edgesBetween_comm, hSX]
      have hsplit : cut P.E S = H.polyA u ∪ (cut P.E S \ cut P.E u) := by
        rw [hA_eq]; ext e; simp only [mem_union, mem_inter, mem_sdiff]; tauto
      have hd : Disjoint (H.polyA u) (cut P.E S \ cut P.E u) := by
        rw [hA_eq]; exact disjoint_sdiff_self_right.mono_left inter_subset_right
      have hs_nn : 0 ≤ ∑ e ∈ cut P.E S, s e := by rw [hsplit, sum_union hd]; exact hpay
      linarith
  · by_cases hRH : H.IsRightHappy u T
    · have hres := (htri_res X Y hord).2 hRH (hSY ▸ hodd)
      rw [← hSY] at hres
      linarith
    · have hpay := hpayR u hu_poly _ hFsub hFwt hRH
      rw [hC_empty, sum_empty, add_zero] at hpay
      have hB_eq : H.polyB u = cut P.E S ∩ cut P.E u := by
        rw [constructedHierarchy_triangle_polyB_eq hη0 hη hε htri hord,
          cut_inter_cut_of_subset P.E hSu.subset, hSY]
      have hsplit : cut P.E S = H.polyB u ∪ (cut P.E S \ cut P.E u) := by
        rw [hB_eq]; ext e; simp only [mem_union, mem_inter, mem_sdiff]; tauto
      have hd : Disjoint (H.polyB u) (cut P.E S \ cut P.E u) := by
        rw [hB_eq]; exact disjoint_sdiff_self_right.mono_left inter_subset_right
      have hs_nn : 0 ≤ ∑ e ∈ cut P.E S, s e := by rw [hsplit, sum_union hd]; exact hpay
      linarith

/-! ### Main Theorem 4.6 (`lem:beforetechnicalthm`) -/

/-- **Theorem 4.6** (`lem:beforetechnicalthm`, Section 4.2, proved in Section 4.5,
`polygons.tex:1116–1142`): deduction of Theorem 4.6 from Theorem 4.24 (`thm:crossed-one-side`)
and Theorem 4.33 (`thm:payment-main`), together with Theorem 4.2 (`thm:cutsbothsides`),
Lemma 4.25 (`lem:trianglereduction`), Fact 4.34, and Observation 4.35.

Departure from the paper: see the module docstring for summing `s*` over all non-triangle polygons
and all triangles (`polygons.tex:1119`; see `corrections/paper.md`, "Theorem 4.6, the sum `s*` and
the number of groups"), and for handling the root cut `V \ {u₀, v₀}` via
`card_cut_compl_u0v0_eq_two` (`polygons.tex:1130`; see `corrections/paper.md`, "Theorem 4.6, the
root cut in Type 2"). -/
theorem theorem_4_6 (h424 : Theorem_4_24_Statement) (h433 : Theorem_4_33_Statement) :
    Theorem_4_6_Statement := by
  classical
  intro V _ _ P μ η β hμ hη0 hη hβ
  have hη_nn : 0 ≤ η := le_of_lt hη0
  have hη1 : η < 1 := by linarith
  have hη100 : η < 1 / 100 := by linarith
  have h14η : 14 * η ≤ 5 / 100 := by linarith
  set ε_η : ℝ := epsEta η
  have hε_eq : ε_η = 14 * η := rfl
  have hε_le : ε_η ≤ 1 / 10 ^ 10 := by rw [hε_eq]; linarith
  have hε_small : ε_η ≤ 1 / 2 := by rw [hε_eq]; linarith
  have hε_ge : 14 * η ≤ ε_η := le_refl (14 * η)
  -- Build the hierarchy `H` via Fact 4.34 (`constructedHierarchy`).
  let H := constructedHierarchy P hη_nn hη1 hε_ge
  have hHE : H.E = P.E := hierarchy_E_eq_polygonSetting_E H
  have hμH : IsMaxEntropyDist H.E P.x₀ μ := isMaxEntropyDist_hierarchy_of_polygonSetting P H hμ
  -- Invoke Theorem 4.33 (`thm:payment-main`), Theorem 4.2 (`thm:cutsbothsides`),
  -- and Theorem 4.24 / Lemma 4.25 on each polygon / triangle cut.
  obtain ⟨Eg, s, hEg_sub, hbot_mem, hdeg_good, hs_ge, hs_zero, hpoly_pay, hdeg_pay, hs_exp⟩ :=
    h433 V P.x₀ P.u₀ P.v₀ ε_η β H μ P.hx₀ P.u₀_ne_v₀ P.hx₀_e₀ hε_le hβ hμH
  obtain ⟨sstar_both, hboth_nn, hboth_cut, hboth_exp⟩ :=
    theorem_4_2 V P μ η β hμ.1 hμ.2.1 hη_nn hη100 hβ
  obtain ⟨sstar_u, hsstar_u_nn, hsstar_u_in, hsstar_u_out, hsstar_u_poly, hsstar_u_tri⟩ :=
    exists_poly_slack_family h424 P hμ.1 hμ.2.1 hη_nn hη1 hη100 h14η hβ
  let sstar : Finset (Sym2 V) → Sym2 V → ℝ :=
    fun T e => sstar_both T e + ∑ u ∈ H.polygonCuts, sstar_u u T e
  -- Pointwise lower bounds on `s` and `sstar`.
  have hs_ge_all : ∀ T, μ T ≠ 0 → ∀ e ∈ P.E, -(P.x e * β) ≤ s T e := by
    intro T hT e he
    by_cases heg : e ∈ Eg
    · rw [P.x_eq_x₀_of_mem_E he]; exact hs_ge T hT e heg
    · rw [hs_zero T hT e (mem_sdiff.mpr ⟨hHE.symm ▸ he, heg⟩)]
      have := P.x_nonneg e; nlinarith
  have hsstar_ge_both : ∀ T, μ T ≠ 0 → ∀ e ∈ P.Eopt, sstar_both T e ≤ sstar T e := by
    intro T hT e he
    have hsum_nn : 0 ≤ ∑ u ∈ H.polygonCuts, sstar_u u T e :=
      sum_nonneg fun u _ => hsstar_u_nn u T hT e he
    dsimp only [sstar]; linarith
  have hsstar_ge_u : ∀ T, μ T ≠ 0 → ∀ u ∈ H.polygonCuts, ∀ e ∈ P.Eopt,
      sstar_u u T e ≤ sstar T e := by
    intro T hT u hu e he
    have h1 := hboth_nn T hT e he
    have h2 : sstar_u u T e ≤ ∑ w ∈ H.polygonCuts, sstar_u w T e :=
      single_le_sum (fun w _ => hsstar_u_nn w T hT e he) hu
    dsimp only [sstar]; linarith
  have hsstar_nn : ∀ T, μ T ≠ 0 → ∀ e ∈ P.Eopt, 0 ≤ sstar T e :=
    fun T hT e he => le_trans (hboth_nn T hT e he) (hsstar_ge_both T hT e he)
  -- Assemble all eight conjuncts of `Theorem_4_6_Statement`.
  refine ⟨Eg, s, sstar, ?_, ?_, ?_, hsstar_nn, ?_, ?_, ?_, ?_⟩
  · rwa [hHE] at hEg_sub
  · intro T hT e he
    have heE : e ∈ P.E := (mem_sdiff.mp ((hHE ▸ hEg_sub) he)).1
    rw [P.x_eq_x₀_of_mem_E heE]; exact hs_ge T hT e he
  · intro T hT e he
    exact hs_zero T hT e (hHE.symm ▸ he)
  · -- (ii) Odd cut rescue: `0 ≤ s(δ(S)) + s*(δ(S))` for every odd `η`-near min cut `S` of `z`.
    intro T hT S hSZ hodd
    have hpayL : ∀ u ∈ H.polygonCuts, ∀ F ⊆ H.edgesAcross u,
        (1 : ℝ) - ε_η / 2 ≤ ∑ e ∈ F, P.x₀ e → ¬ H.IsLeftHappy u T →
        0 ≤ ∑ e ∈ H.polyA u, s T e + ∑ e ∈ F, s T e + ∑ e ∈ H.polyC u, min (s T e) 0 :=
      fun u hu F hF hwt hnot => (hpoly_pay T hT u hu F hF hwt).1 hnot
    have hpayR : ∀ u ∈ H.polygonCuts, ∀ F ⊆ H.edgesAcross u,
        (1 : ℝ) - ε_η / 2 ≤ ∑ e ∈ F, P.x₀ e → ¬ H.IsRightHappy u T →
        0 ≤ ∑ e ∈ H.polyB u, s T e + ∑ e ∈ F, s T e + ∑ e ∈ H.polyC u, min (s T e) 0 :=
      fun u hu F hF hwt hnot => (hpoly_pay T hT u hu F hF hwt).2 hnot
    -- Root cut `S = V \ {u₀, v₀}`: `δ(S)_T = 2`, never odd (`polygons.tex:348`).
    by_cases hroot : S = univ \ {P.u₀, P.v₀}
    · exfalso
      rw [hroot, card_cut_compl_u0v0_eq_two P hμ.1 hμ.2.1 hT] at hodd
      exact Nat.not_odd_iff_even.mpr (by decide) hodd
    -- Type 3: `S` is crossed on both sides -> Theorem 4.2 (`thm:cutsbothsides`).
    by_cases hboth : P.CrossedOnBothSides η S
    · have h42 := hboth_cut T hT (s T) (hs_ge_all T hT) S hSZ hboth hodd
      have hge : ∑ e ∈ cut P.Eopt S, sstar_both T e ≤ ∑ e ∈ cut P.Eopt S, sstar T e :=
        sum_le_sum fun e he => hsstar_ge_both T hT e (cut_subset _ _ he)
      linarith
    -- Otherwise `S ∈ P.cutsCrossedAtMostOnce η`. Split by connected component size.
    have hS1 : S ∈ P.cutsCrossedAtMostOnce η := mem_cutsCrossedAtMostOnce.mpr ⟨hSZ, hboth⟩
    have hcomp_ne : (compOf P η S).Nonempty := ⟨S, mem_compOf.mpr ⟨hS1, CrossingReachable.refl hS1⟩⟩
    by_cases hcard1 : (compOf P η S).card = 1
    · -- `S ∈ H.cuts`, `S ≠ H.root`. Inspect parent `u := H.parent S`.
      have hSC_c : S ∈ constructedCuts P η hη1 := (mem_constructedCuts_iff hη1).mpr (Or.inl ⟨hS1, hcard1⟩)
      have hSC : S ∈ H.cuts := by rw [constructedHierarchy_cuts]; exact hSC_c
      have hSne_root : S ≠ H.root := hroot
      let u := H.parent S
      have huC : u ∈ H.cuts := H.parent_mem hSC hSne_root
      have huC_c : u ∈ constructedCuts P η hη1 := by rw [← constructedHierarchy_cuts hη_nn hη1 hε_ge]; exact huC
      have hS_ch : S ∈ H.children u := (H.mem_children_iff huC).mpr ⟨hSC, hSne_root, rfl⟩
      by_cases hu_poly : u ∈ H.polygonCuts
      · have hu_poly' : u ∈ constructedPolygonCuts P η hη1 := by
          rw [← constructedHierarchy_polygonCuts hη_nn hη1 hε_ge]; exact hu_poly
        rcases mem_union.mp hu_poly' with hnt | htri
        · -- Type 4 (atom): `u` is a non-triangle polygon cut, `S = poly.atom i`.
          obtain ⟨poly, hu_eq⟩ := (mem_nonTrianglePolygonCuts_iff hη1).mp hnt
          have hch_eq : H.children u = (Finset.Ico 1 poly.m).image poly.atom := by
            rw [hu_eq]; exact constructedHierarchy_children_polygon hη_nn hη1 hε_ge poly
          rw [hch_eq] at hS_ch
          rcases mem_image.mp hS_ch with ⟨i, hi, hSi⟩
          have hi' := mem_Ico.mp hi
          have hSrel : S ∈ poly.relevantCuts :=
            poly.mem_relevantCuts.mpr (Or.inr ⟨i, hi'.1, hi'.2, hSi.symm, hSZ⟩)
          have hFsub : cut P.E S \ cut P.E poly.vertexSet ⊆ H.edgesAcross poly.vertexSet := by
            rw [← hu_eq, ← hHE]; exact H.cutAcross_subset_edgesAcross_parent hSC hSne_root
          exact rescue_polygon_relevant hη_nn hη1 hε_ge hpayL hpayR poly hSZ
            (hu_eq ▸ H.ssubset_parent hSC hSne_root) hFsub
            (hsstar_u_poly u poly hu_eq T hT (s T) (hs_ge_all T hT) S hSrel hodd)
            (sum_le_sum fun e he => hsstar_ge_u T hT u hu_poly e (cut_subset _ _ he))
            (sum_nonneg fun e he => hsstar_nn T hT e (cut_subset _ _ he))
        · -- Type 5 (triangle): `u ∈ triangleCuts`, `H.polyOrder u = [X, Y]`, `S = X` or `S = Y`.
          have hFsub : cut P.E S \ cut P.E u ⊆ H.edgesAcross u := by
            rw [← hHE]; exact H.cutAcross_subset_edgesAcross_parent hSC hSne_root
          exact rescue_triangle_child hη_nn hη1 hε_ge hpayL hpayR hSZ hSC_c huC_c htri
            (H.ssubset_parent hSC hSne_root) hS_ch hFsub
            (fun X Y hord => hsstar_u_tri u htri X Y hord T hT (s T) (hs_ge_all T hT))
            hodd (sum_le_sum fun e he => hsstar_ge_u T hT u hu_poly e (cut_subset _ _ he))
            (sum_nonneg fun e he => hsstar_nn T hT e (cut_subset _ _ he))
      · -- Type 2: `u = H.parent S` is a degree cut -> Theorem 4.33 (iv).
        have hu_deg : H.IsDegreeCut u := ⟨huC, hu_poly⟩
        have hs_nn : 0 ≤ ∑ e ∈ cut P.E S, s T e := by
          rw [← hHE]; exact hdeg_pay T hT S hSC hSne_root hu_deg (hHE.symm ▸ hodd)
        have hst_nn : 0 ≤ ∑ e ∈ cut P.Eopt S, sstar T e :=
          sum_nonneg fun e he => hsstar_nn T hT e (cut_subset _ _ he)
        linarith
    · -- Type 4 (polygon cut): `2 ≤ (compOf P η S).card`, so `S ∈ poly.C`.
      have hcard2 : 2 ≤ (compOf P η S).card := by
        have h1 : 1 ≤ (compOf P η S).card := card_pos.mpr hcomp_ne
        omega
      let poly : Polygon P η := ⟨compOf P η S, hη1, isCrossingComponent_compOf hS1, hcard2⟩
      have hSC : S ∈ poly.C := mem_compOf.mpr ⟨hS1, CrossingReachable.refl hS1⟩
      have hSrel : S ∈ poly.relevantCuts := poly.mem_relevantCuts.mpr (Or.inl hSC)
      have hu_poly : poly.vertexSet ∈ H.polygonCuts := by
        rw [constructedHierarchy_polygonCuts]
        exact mem_union_left _ ((mem_nonTrianglePolygonCuts_iff hη1).mpr ⟨poly, rfl⟩)
      exact rescue_polygon_relevant hη_nn hη1 hε_ge hpayL hpayR poly hSZ
        (polygon_cut_ssubset_vertexSet poly hSC)
        (cut_sdiff_vertexSet_subset_edgesAcross hη_nn hη1 hε_ge poly hSC)
        (hsstar_u_poly poly.vertexSet poly rfl T hT (s T) (hs_ge_all T hT) S hSrel hodd)
        (sum_le_sum fun e he => hsstar_ge_u T hT poly.vertexSet hu_poly e (cut_subset _ _ he))
        (sum_nonneg fun e he => hsstar_nn T hT e (cut_subset _ _ he))
  · -- (iii-a) `E[s_e] ≤ -ε_P β x_e` for `e ∈ Eg`
    intro e he
    have heE : e ∈ P.E := (mem_sdiff.mp ((hHE ▸ hEg_sub) he)).1
    rw [P.x_eq_x₀_of_mem_E heE]; exact hs_exp e he
  · -- (iii-b) `E[s*_{e*}] ≤ 218 η β` for `e* ∈ E*`, using Observation 4.35 (`37 + 181 = 218`).
    intro e he
    have hexp_eq : expect μ (fun T => sstar T e) =
        expect μ (fun T => sstar_both T e) +
          ∑ u ∈ H.polygonCuts, expect μ (fun T => sstar_u u T e) := by
      dsimp only [sstar]; rw [expect_add, expect_sum]
    rw [hexp_eq]
    have h1 := hboth_exp e he
    have h2 : ∑ u ∈ H.polygonCuts, expect μ (fun T => sstar_u u T e) ≤ 181 * η * β := by
      by_cases hex : ∃ u₀ ∈ H.polygonCuts, IsInteriorOptEdge P H u₀ e
      · obtain ⟨u₀, hu₀, hint₀⟩ := hex
        have hsum_single :
            ∑ u ∈ H.polygonCuts, expect μ (fun T => sstar_u u T e) =
              expect μ (fun T => sstar_u u₀ T e) := by
          rw [← Finset.add_sum_erase _ _ hu₀]
          have hzero : ∑ u ∈ H.polygonCuts.erase u₀, expect μ (fun T => sstar_u u T e) = 0 := by
            refine sum_eq_zero fun u hu => hsstar_u_out u e he fun hint => ?_
            exact (mem_erase.mp hu).1
              ((observation_4_35 P hη_nn hη1 hε_ge).2 e u u₀ hint hint₀)
          linarith
        rw [hsum_single]
        exact hsstar_u_in u₀ e he hint₀
      · push Not at hex
        have hzero : ∑ u ∈ H.polygonCuts, expect μ (fun T => sstar_u u T e) = 0 :=
          sum_eq_zero fun u hu => hsstar_u_out u e he (hex u hu)
        rw [hzero]; nlinarith
    linarith
  · -- (iv) `x(δ(S) ∩ E_g) ≥ 3/4` for every `η`-near min cut `S ≠ V \ {u₀, v₀}` crossed on at most one side.
    intro S hSZ hAtMost hne_root
    exact good_edge_weight_bound hη_nn hη1 hε_ge hε_small hbot_mem hdeg_good hSZ hAtMost hne_root

end MetricTSP

end -- public section
