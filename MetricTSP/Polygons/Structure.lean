module

public import MetricTSP.Polygons.PairCuts

import MetricTSP.Cuts.Basic
import MetricTSP.Cuts.NearMinCuts
import Mathlib.Tactic.Linarith

/-!
# Structural theorem for polygons of cuts crossed on one side (Section 4.3, Lemmas 4.16, 4.17, 4.19 and Theorem 4.9)

Formalization of the remaining results of Section 4.3 (`polygons.tex`, lines 486–496, 678–705,
and 750–755), building on `MetricTSP.Polygons.PairCuts` (`lemma_4_18`):

* `epsEta`: the parameter `ε_η = 14η` (`def:eps-eta`, Equation (16)).
* `lemma_4_16` (`lem:NMC`, "Polygons are Near Minimum Cuts"):
  `x(δ(a₁ ∪ … ∪ a_{m-1})) ≤ 2 + 4η` (and `lemma_4_16_root`: `x(δ(a₀)) ≤ 2 + 4η`).
* `lemma_4_17` (`lem:rootedgesarebig`, "Root Neighbors"):
  `x(E(a₀, a₁)) ≥ 1 - 2η` and `x(E(a₀, a_{m-1})) ≥ 1 - 2η`.
* `lemma_4_19` (`lem:smallatoms`, "Atoms are Near Minimum Cuts"): for `1 ≤ i ≤ m - 1`,
  `x(δ(a_i)) ≤ 2 + 14η`.
* `theorem_4_9` (`thm:poly-structure`, "Polygon Structure"): for `ε_η ≥ 14η`,
  1. `x(E(a_i, a_{(i + 1) % m})) ≥ 1 - ε_η` for all `0 ≤ i < m`;
  2. `x(δ(a_i)) ≤ 2 + ε_η` for all `0 ≤ i < m`;
  3. `x(E(a₀, a₂ ∪ … ∪ a_{m-2})) ≤ ε_η`.
* `exists_polygon_fin5`: non-vacuity check exhibiting a concrete `Polygon P 0` on the 5-cycle.
-/

namespace MetricTSP

/-- The constant `ε_η = 14η` (`def:eps-eta`, Equation (16) in `polygons.tex:771`). -/
@[expose] public noncomputable def epsEta (η : ℝ) : ℝ := 14 * η

end MetricTSP

public section

namespace MetricTSP.Polygon

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V] {P : PolygonSetting V} {η : ℝ}
variable (poly : Polygon P η)

/-! ### Lemma 4.16: Polygons are near minimum cuts -/

/-- **Lemma 4.16** (`lem:NMC`, "Polygons are Near Minimum Cuts", Section 4.3).
`x(δ(a₁ ∪ … ∪ a_{m-1})) ≤ 2 + 4η`, and equivalently `x(δ(a₀)) ≤ 2 + 4η`. -/
theorem lemma_4_16 :
    ∑ e ∈ cut P.E ((Finset.Ico 1 poly.m).biUnion poly.atom), P.x e ≤ 2 + 4 * η := by
  obtain ⟨A, ⟨hA_L, hAmax⟩, _⟩ := poly.exists_unique_max_leftHierarchy
  obtain ⟨B, ⟨hB_R, hBmax⟩, _⟩ := poly.exists_unique_max_rightHierarchy
  have hAC := poly.leftHierarchy_subset hA_L
  have hBC := poly.rightHierarchy_subset hB_R
  have hA_no : ∀ A', ¬ poly.IsStrictLeftAncestor A' A := fun A' h =>
    h.1.2.2.not_subset (hAmax A' h.1.1)
  have hB_no : ∀ B', ¬ poly.IsStrictRightAncestor B' B := fun B' h =>
    h.1.2.2.not_subset (hBmax B' h.1.1)
  have hlA : poly.l A = 1 :=
    (poly.corollary_4_15 hAC
      (fun hR => absurd hR (Finset.disjoint_left.mp poly.disjoint_leftHierarchy_rightHierarchy hA_L))
      (fun _ => hA_no)).2 hA_L
  have hrB : poly.r B = poly.m :=
    (poly.corollary_4_15 hBC
      (fun _ => hB_no)
      (fun hL => absurd hL (Finset.disjoint_right.mp poly.disjoint_leftHierarchy_rightHierarchy hB_R))).1 hB_R
  obtain ⟨C, hC_R, hCA⟩ := poly.exists_crosses_on_right_of_mem_leftHierarchy hA_L
  have hCB : C ⊆ B := hBmax C hC_R
  have hCB_arc := (poly.subset_iff_arc (poly.rightHierarchy_subset hC_R) hBC).mp hCB
  have hAC_arc := (poly.crossesOnLeft_iff_arc hAC (poly.rightHierarchy_subset hC_R)).mp
    (P.crossesOnRight_iff_crossesOnLeft_symm.mp hCA)
  obtain ⟨D, hD_L, hDB⟩ := poly.exists_crosses_on_left_of_mem_rightHierarchy hB_R
  have hDB_arc := (poly.crossesOnLeft_iff_arc (poly.leftHierarchy_subset hD_L) hBC).mp hDB
  have hlD := (poly.l_bounds (poly.leftHierarchy_subset hD_L)).1
  have hcrossAB : Crosses A B :=
    (poly.crosses_iff_arc hAC hBC (by omega)).mpr (by omega)
  have hdec := lemma_2_5 P.graphX (poly.mem_u₀_not_mem hAC) (poly.mem_v₀_not_mem hAC)
    (poly.mem_u₀_not_mem hBC) (poly.mem_v₀_not_mem hBC) hcrossAB
    (poly.mem_isNearMinCut_x hAC) (poly.mem_isNearMinCut_x hBC)
  have hAB_eq : A ∪ B = (Finset.Ico 1 poly.m).biUnion poly.atom := by
    rw [poly.cut_eq_span hAC, poly.cut_eq_span hBC, poly.span_union (by omega) (by omega)]
    have hmin : min (poly.l A) (poly.l B) = 1 := by omega
    have hmax : max (poly.r A) (poly.r B) = poly.m := by omega
    rw [hmin, hmax]
    rfl
  have hU := hdec.2.1
  unfold IsNearMinCut at hU
  change ∑ e ∈ cut P.E (A ∪ B), P.x e ≤ 2 + (2 * η + 2 * η) at hU
  rw [hAB_eq] at hU
  linarith

/-- Equivalent form of Lemma 4.16 for the root atom `a₀`. -/
theorem lemma_4_16_root :
    ∑ e ∈ cut P.E (poly.atom 0), P.x e ≤ 2 + 4 * η := by
  rw [poly.atom_zero_eq_compl_biUnion, cut_compl]
  exact poly.lemma_4_16

/-! ### Lemma 4.17: Root neighbors -/

/-- **Lemma 4.17** (`lem:rootedgesarebig`, "Root Neighbors", Section 4.3).
`x(E(a₀, a₁)) ≥ 1 - 2η` and `x(E(a₀, a_{m-1})) ≥ 1 - 2η`. -/
theorem lemma_4_17 :
    1 - 2 * η ≤ ∑ e ∈ edgesBetween P.E (poly.atom 0) (poly.atom 1), P.x e ∧
    1 - 2 * η ≤ ∑ e ∈ edgesBetween P.E (poly.atom 0) (poly.atom (poly.m - 1)), P.x e := by
  have hm := poly.four_le_m
  have hη0 := poly.η_nonneg
  obtain ⟨A, ⟨hA_L, hAmax⟩, _⟩ := poly.exists_unique_max_leftHierarchy
  obtain ⟨B, ⟨hB_R, hBmax⟩, _⟩ := poly.exists_unique_max_rightHierarchy
  have hAC := poly.leftHierarchy_subset hA_L
  have hBC := poly.rightHierarchy_subset hB_R
  have hlA : poly.l A = 1 :=
    (poly.corollary_4_15 hAC
      (fun hR => absurd hR (Finset.disjoint_left.mp poly.disjoint_leftHierarchy_rightHierarchy hA_L))
      (fun _ A' h => h.1.2.2.not_subset (hAmax A' h.1.1))).2 hA_L
  have hrB : poly.r B = poly.m :=
    (poly.corollary_4_15 hBC
      (fun _ B' h => h.1.2.2.not_subset (hBmax B' h.1.1))
      (fun hL => absurd hL (Finset.disjoint_right.mp poly.disjoint_leftHierarchy_rightHierarchy hB_R))).1 hB_R
  obtain ⟨C₀, hC₀_R, hC₀A⟩ := poly.exists_crosses_on_right_of_mem_leftHierarchy hA_L
  have hC₀B_arc := (poly.subset_iff_arc (poly.rightHierarchy_subset hC₀_R) hBC).mp (hBmax C₀ hC₀_R)
  have hAC₀_arc := (poly.crossesOnLeft_iff_arc hAC (poly.rightHierarchy_subset hC₀_R)).mp
    (P.crossesOnRight_iff_crossesOnLeft_symm.mp hC₀A)
  obtain ⟨D₀, hD₀_L, hD₀B⟩ := poly.exists_crosses_on_left_of_mem_rightHierarchy hB_R
  have hD₀B_arc := (poly.crossesOnLeft_iff_arc (poly.leftHierarchy_subset hD₀_L) hBC).mp hD₀B
  have hlD₀ := (poly.l_bounds (poly.leftHierarchy_subset hD₀_L)).1
  have hA2 := poly.l_add_two_le_r hAC
  have hB2 := poly.l_add_two_le_r hBC
  have hcrossAB : Crosses A B := (poly.crosses_iff_arc hAC hBC (by omega)).mpr (by omega)
  have hAB_compl : (A ∪ B)ᶜ = poly.atom 0 := by
    rw [poly.atom_zero_eq_compl_biUnion, poly.cut_eq_span hAC, poly.cut_eq_span hBC,
      poly.span_union (by omega) (by omega)]
    have hmin : min (poly.l A) (poly.l B) = 1 := by omega
    have hmax : max (poly.r A) (poly.r B) = poly.m := by omega
    rw [hmin, hmax]
    rfl
  constructor
  · -- Part 1: x(E(a₀, a₁)) ≥ 1 - 2η
    by_cases hlB2 : poly.l B = 2
    · have h6 := (lemma_2_6 P.graphX (poly.mem_u₀_not_mem hAC) (poly.mem_v₀_not_mem hAC)
        (poly.mem_u₀_not_mem hBC) (poly.mem_v₀_not_mem hBC) hcrossAB
        (poly.mem_isNearMinCut_x hAC) (poly.mem_isNearMinCut_x hBC)).2.2.1
      have hAsB : A \ B = poly.atom 1 := by
        rw [poly.cut_eq_span hAC, poly.cut_eq_span hBC,
          poly.span_sdiff_right (poly.r_bounds hAC).2 (poly.r_bounds hBC).2 (by omega) (by omega) (by omega),
          hlA, hlB2, poly.span_singleton]
      change 1 - 2 * η / 2 ≤ ∑ e ∈ edgesBetween P.E (A ∪ B)ᶜ (A \ B), P.x e at h6
      rw [hAB_compl, hAsB] at h6
      linarith
    · have hlB_gt : 2 < poly.l B := by omega
      obtain ⟨C, hCC, hCend⟩ := poly.exists_cut_endpoint_eq (by omega : 1 ≤ 2) (by omega)
      have hlC : poly.l C = 2 := by
        rcases hCend with hl | hr
        · exact hl
        · have := poly.l_bounds hCC; have := poly.l_add_two_le_r hCC; omega
      have hC_not_R : C ∉ poly.rightHierarchy := by
        intro hCR
        have := (poly.subset_iff_arc hCC hBC).mp (hBmax C hCR)
        omega
      have hC_L : C ∈ poly.leftHierarchy := by
        have hU := poly.leftHierarchy_union_rightHierarchy
        rw [← hU, mem_union] at hCC
        exact hCC.resolve_right hC_not_R
      obtain ⟨B', hB'_R, hB'C⟩ := poly.exists_crosses_on_right_of_mem_leftHierarchy hC_L
      have hB'B_arc := (poly.subset_iff_arc (poly.rightHierarchy_subset hB'_R) hBC).mp (hBmax B' hB'_R)
      have hCB'_arc := (poly.crossesOnLeft_iff_arc hCC (poly.rightHierarchy_subset hB'_R)).mp
        (P.crossesOnRight_iff_crossesOnLeft_symm.mp hB'C)
      have hcrossCB : Crosses C B := (poly.crosses_iff_arc hCC hBC (by omega)).mpr (by omega)
      have hBC_nmc : IsNearMinCut P.E P.x (4 * η) (B ∪ C) := by
        have h := (lemma_2_5 P.graphX (poly.mem_u₀_not_mem hCC) (poly.mem_v₀_not_mem hCC)
          (poly.mem_u₀_not_mem hBC) (poly.mem_v₀_not_mem hBC) hcrossCB
          (poly.mem_isNearMinCut_x hCC) (poly.mem_isNearMinCut_x hBC)).2.1
        rw [union_comm] at h
        exact poly.isNearMinCut_mono (by linarith) h
      have hBC_span : B ∪ C = poly.span 2 poly.m := by
        rw [poly.cut_eq_span hBC, poly.cut_eq_span hCC, poly.span_union (by omega) (by omega)]
        have hmin : min (poly.l B) (poly.l C) = 2 := by omega
        have hmax : max (poly.r B) (poly.r C) = poly.m := by
          have := (poly.r_bounds hCC).2; omega
        rw [hmin, hmax]
      have hcrossA_BC : Crosses A (B ∪ C) := by
        rw [poly.cut_eq_span hAC, hBC_span]
        exact poly.span_crosses (by omega) (poly.r_bounds hAC).2 (le_refl _)
          (by omega) (by omega) (by omega)
      have hA_nmc4 : IsNearMinCut P.E P.x (4 * η) A :=
        poly.isNearMinCut_mono (by linarith) (poly.mem_isNearMinCut_x hAC)
      have h6 := (lemma_2_6 P.graphX (poly.mem_u₀_not_mem hAC) (poly.mem_v₀_not_mem hAC)
        (fun h => (mem_union.mp h).elim (poly.mem_u₀_not_mem hBC) (poly.mem_u₀_not_mem hCC))
        (fun h => (mem_union.mp h).elim (poly.mem_v₀_not_mem hBC) (poly.mem_v₀_not_mem hCC))
        hcrossA_BC hA_nmc4 hBC_nmc).2.2.1
      have hAsBC : A \ (B ∪ C) = poly.atom 1 := by
        rw [poly.cut_eq_span hAC, hBC_span,
          poly.span_sdiff_right (poly.r_bounds hAC).2 (le_refl _) (by omega) (by omega) (poly.r_bounds hAC).2,
          hlA, poly.span_singleton]
      have hABC_compl : (A ∪ (B ∪ C))ᶜ = poly.atom 0 := by
        rw [poly.atom_zero_eq_compl_biUnion, poly.cut_eq_span hAC, hBC_span,
          poly.span_union (by omega) (by omega)]
        have hmin : min (poly.l A) 2 = 1 := by omega
        have hmax : max (poly.r A) poly.m = poly.m := by have := (poly.r_bounds hAC).2; omega
        rw [hmin, hmax]
        rfl
      change 1 - 4 * η / 2 ≤ ∑ e ∈ edgesBetween P.E (A ∪ (B ∪ C))ᶜ (A \ (B ∪ C)), P.x e at h6
      rw [hABC_compl, hAsBC] at h6
      linarith
  · -- Part 2: x(E(a₀, a_{m-1})) ≥ 1 - 2η
    by_cases hrAm1 : poly.r A = poly.m - 1
    · have h6 := (lemma_2_6 P.graphX (poly.mem_u₀_not_mem hAC) (poly.mem_v₀_not_mem hAC)
        (poly.mem_u₀_not_mem hBC) (poly.mem_v₀_not_mem hBC) hcrossAB
        (poly.mem_isNearMinCut_x hAC) (poly.mem_isNearMinCut_x hBC)).2.2.2
      have hBsA : B \ A = poly.atom (poly.m - 1) := by
        rw [poly.cut_eq_span hBC, poly.cut_eq_span hAC,
          poly.span_sdiff_left (poly.r_bounds hBC).2 (poly.r_bounds hAC).2 (by omega) (by omega) (by omega),
          hrAm1, hrB]
        trans poly.span (poly.m - 1) (poly.m - 1 + 1)
        · congr 1; omega
        · exact poly.span_singleton _
      change 1 - 2 * η / 2 ≤ ∑ e ∈ edgesBetween P.E (A ∪ B)ᶜ (B \ A), P.x e at h6
      rw [hAB_compl, hBsA] at h6
      linarith
    · have hrA_lt : poly.r A < poly.m - 1 := by omega
      obtain ⟨C, hCC, hCend⟩ := poly.exists_cut_endpoint_eq (by omega : 1 ≤ poly.m - 1) (by omega)
      have hrC : poly.r C = poly.m - 1 := by
        rcases hCend with hl | hr
        · have := poly.r_bounds hCC; have := poly.l_add_two_le_r hCC; omega
        · exact hr
      have hC_not_L : C ∉ poly.leftHierarchy := by
        intro hCL
        have := (poly.subset_iff_arc hCC hAC).mp (hAmax C hCL)
        omega
      have hC_R : C ∈ poly.rightHierarchy := by
        have hU := poly.leftHierarchy_union_rightHierarchy
        rw [← hU, mem_union] at hCC
        exact hCC.resolve_left hC_not_L
      obtain ⟨A', hA'_L, hA'C⟩ := poly.exists_crosses_on_left_of_mem_rightHierarchy hC_R
      have hA'A_arc := (poly.subset_iff_arc (poly.leftHierarchy_subset hA'_L) hAC).mp (hAmax A' hA'_L)
      have hA'C_arc := (poly.crossesOnLeft_iff_arc (poly.leftHierarchy_subset hA'_L) hCC).mp hA'C
      have hcrossAC : Crosses A C := (poly.crosses_iff_arc hAC hCC (by omega)).mpr (by omega)
      have hAC_nmc : IsNearMinCut P.E P.x (4 * η) (A ∪ C) := by
        have h := (lemma_2_5 P.graphX (poly.mem_u₀_not_mem hAC) (poly.mem_v₀_not_mem hAC)
          (poly.mem_u₀_not_mem hCC) (poly.mem_v₀_not_mem hCC) hcrossAC
          (poly.mem_isNearMinCut_x hAC) (poly.mem_isNearMinCut_x hCC)).2.1
        exact poly.isNearMinCut_mono (by linarith) h
      have hAC_span : A ∪ C = poly.span 1 (poly.m - 1) := by
        rw [poly.cut_eq_span hAC, poly.cut_eq_span hCC, poly.span_union (by omega) (by omega)]
        have hmin : min (poly.l A) (poly.l C) = 1 := by have := (poly.l_bounds hCC).1; omega
        have hmax : max (poly.r A) (poly.r C) = poly.m - 1 := by omega
        rw [hmin, hmax]
      have hcrossAC_B : Crosses (A ∪ C) B := by
        rw [hAC_span, poly.cut_eq_span hBC]
        exact poly.span_crosses (le_refl 1) (by omega) (poly.r_bounds hBC).2
          (by omega) (by omega) (by omega)
      have hB_nmc4 : IsNearMinCut P.E P.x (4 * η) B :=
        poly.isNearMinCut_mono (by linarith) (poly.mem_isNearMinCut_x hBC)
      have h6 := (lemma_2_6 P.graphX
        (fun h => (mem_union.mp h).elim (poly.mem_u₀_not_mem hAC) (poly.mem_u₀_not_mem hCC))
        (fun h => (mem_union.mp h).elim (poly.mem_v₀_not_mem hAC) (poly.mem_v₀_not_mem hCC))
        (poly.mem_u₀_not_mem hBC) (poly.mem_v₀_not_mem hBC)
        hcrossAC_B hAC_nmc hB_nmc4).2.2.2
      have hBsAC : B \ (A ∪ C) = poly.atom (poly.m - 1) := by
        rw [poly.cut_eq_span hBC, hAC_span,
          poly.span_sdiff_left (poly.r_bounds hBC).2 (by omega) (by omega) (by omega) (by omega), hrB]
        trans poly.span (poly.m - 1) (poly.m - 1 + 1)
        · congr 1; omega
        · exact poly.span_singleton _
      have hACB_compl : ((A ∪ C) ∪ B)ᶜ = poly.atom 0 := by
        rw [poly.atom_zero_eq_compl_biUnion, hAC_span, poly.cut_eq_span hBC,
          poly.span_union (by omega) (by omega)]
        have hmin : min 1 (poly.l B) = 1 := by omega
        have hmax : max (poly.m - 1) (poly.r B) = poly.m := by omega
        rw [hmin, hmax]
        rfl
      change 1 - 4 * η / 2 ≤ ∑ e ∈ edgesBetween P.E ((A ∪ C) ∪ B)ᶜ (B \ (A ∪ C)), P.x e at h6
      rw [hACB_compl, hBsAC] at h6
      linarith

/-! ### Lemma 4.19: Atoms are near minimum cuts -/

/-- **Lemma 4.19** (`lem:smallatoms`, "Atoms are Near Minimum Cuts", Section 4.3).
For every `1 ≤ i ≤ m - 1`, `x(δ(a_i)) ≤ 2 + 14η`. -/
theorem lemma_4_19 {i : ℕ} (hi1 : 1 ≤ i) (him : i < poly.m) :
    ∑ e ∈ cut P.E (poly.atom i), P.x e ≤ 2 + 14 * η := by
  have hm := poly.four_le_m
  by_cases hlast : i ≤ poly.m - 2
  · have hpair : IsNearMinCut P.E P.x (12 * η) (poly.span i (i + 2)) := by
      rw [poly.span_pair i]
      exact (poly.lemma_4_18 hi1 hlast).1
    obtain ⟨C, hCC, hCend⟩ := poly.exists_cut_endpoint_eq (by omega : 1 ≤ i + 1) (by omega)
    have hC2 := poly.l_add_two_le_r hCC
    rcases hCend with hlC | hrC
    · have hcross : Crosses (poly.span i (i + 2)) C := by
        rw [poly.cut_eq_span hCC]
        exact poly.span_crosses hi1 (by omega) (poly.r_bounds hCC).2 (by omega) (by omega) (by omega)
      have hdec := (lemma_2_5 P.graphX
        (poly.span_u₀_not_mem hi1 (by omega)) (poly.span_v₀_not_mem hi1 (by omega))
        (poly.mem_u₀_not_mem hCC) (poly.mem_v₀_not_mem hCC)
        hcross hpair (poly.mem_isNearMinCut_x hCC)).2.2.1
      have hdiff : poly.span i (i + 2) \ C = poly.atom i := by
        rw [poly.cut_eq_span hCC,
          poly.span_sdiff_right (by omega) (poly.r_bounds hCC).2 (by omega) (by omega) (by omega),
          hlC, poly.span_singleton]
      rw [hdiff] at hdec
      unfold IsNearMinCut at hdec
      change ∑ e ∈ cut P.E (poly.atom i), P.x e ≤ 2 + (12 * η + 2 * η) at hdec
      linarith
    · have hcross : Crosses C (poly.span i (i + 2)) := by
        rw [poly.cut_eq_span hCC]
        exact poly.span_crosses (poly.l_bounds hCC).1 (poly.r_bounds hCC).2 (by omega)
          (by omega) (by omega) (by omega)
      have hdec := (lemma_2_5 P.graphX
        (poly.mem_u₀_not_mem hCC) (poly.mem_v₀_not_mem hCC)
        (poly.span_u₀_not_mem hi1 (by omega)) (poly.span_v₀_not_mem hi1 (by omega))
        hcross (poly.mem_isNearMinCut_x hCC) hpair).1
      have hinter : C ∩ poly.span i (i + 2) = poly.atom i := by
        rw [poly.cut_eq_span hCC, poly.span_inter (poly.r_bounds hCC).2 (by omega)]
        have h1 : max (poly.l C) i = i := by omega
        have h2 : min (poly.r C) (i + 2) = i + 1 := by omega
        rw [h1, h2, poly.span_singleton]
      rw [hinter] at hdec
      unfold IsNearMinCut at hdec
      change ∑ e ∈ cut P.E (poly.atom i), P.x e ≤ 2 + (2 * η + 12 * η) at hdec
      linarith
  · have hi_eq : i = poly.m - 1 := by omega
    subst hi_eq
    have hpair : IsNearMinCut P.E P.x (12 * η) (poly.span (poly.m - 2) poly.m) := by
      have hsp : poly.span (poly.m - 2) poly.m = poly.span (poly.m - 2) (poly.m - 2 + 2) := by
        congr 1; omega
      rw [hsp, poly.span_pair (poly.m - 2)]
      exact (poly.lemma_4_18 (by omega) (le_refl _)).1
    obtain ⟨C, hCC, hCend⟩ := poly.exists_cut_endpoint_eq (by omega : 1 ≤ poly.m - 1) (by omega)
    have hC2 := poly.l_add_two_le_r hCC
    have hrC : poly.r C = poly.m - 1 := by
      rcases hCend with hl | hr
      · have := (poly.r_bounds hCC).2; omega
      · exact hr
    have hcross : Crosses C (poly.span (poly.m - 2) poly.m) := by
      rw [poly.cut_eq_span hCC]
      exact poly.span_crosses (poly.l_bounds hCC).1 (poly.r_bounds hCC).2 (le_refl _)
        (by omega) (by omega) (by omega)
    have hdec := (lemma_2_5 P.graphX
      (poly.mem_u₀_not_mem hCC) (poly.mem_v₀_not_mem hCC)
      (poly.span_u₀_not_mem (by omega) (le_refl _)) (poly.span_v₀_not_mem (by omega) (le_refl _))
      hcross (poly.mem_isNearMinCut_x hCC) hpair).2.2.2
    have hdiff : poly.span (poly.m - 2) poly.m \ C = poly.atom (poly.m - 1) := by
      rw [poly.cut_eq_span hCC,
        poly.span_sdiff_left (le_refl _) (poly.r_bounds hCC).2 (by omega) (by omega) (by omega),
        hrC]
      trans poly.span (poly.m - 1) (poly.m - 1 + 1)
      · congr 1; omega
      · exact poly.span_singleton _
    rw [hdiff] at hdec
    unfold IsNearMinCut at hdec
    change ∑ e ∈ cut P.E (poly.atom (poly.m - 1)), P.x e ≤ 2 + (2 * η + 12 * η) at hdec
    linarith

/-! ### Theorem 4.9: Polygon Structure -/

/-- **Theorem 4.9** (`thm:poly-structure`, "Polygon Structure", Section 4.3).
For `ε_η ≥ 14η` and any polygon with atoms `a₀, …, a_{m-1}` (where `a₀` is the root):
1. For all adjacent atoms `a_i, a_{(i + 1) % m}` (`0 ≤ i < m`), `x(E(a_i, a_{(i + 1) % m})) ≥ 1 - ε_η`.
2. For all atoms `a_i` (`0 ≤ i < m`), `x(δ(a_i)) ≤ 2 + ε_η`.
3. `x(E(a₀, a₂ ∪ … ∪ a_{m-2})) ≤ ε_η`. -/
theorem theorem_4_9 {ε_η : ℝ} (hε : 14 * η ≤ ε_η) :
    (∀ i < poly.m, 1 - ε_η ≤ ∑ e ∈ edgesBetween P.E (poly.atom i) (poly.atom ((i + 1) % poly.m)), P.x e) ∧
    (∀ i < poly.m, ∑ e ∈ cut P.E (poly.atom i), P.x e ≤ 2 + ε_η) ∧
    ∑ e ∈ edgesBetween P.E (poly.atom 0) ((Finset.Ico 2 (poly.m - 1)).biUnion poly.atom), P.x e ≤ ε_η := by
  have hm := poly.four_le_m
  have hη0 := poly.η_nonneg
  have h416 := poly.lemma_4_16_root
  have h417 := poly.lemma_4_17
  refine ⟨?_, ?_, ?_⟩
  · -- Bullet 1: adjacent atoms
    intro i hi
    rcases Nat.eq_zero_or_pos i with rfl | hi1
    · have hmod : (0 + 1) % poly.m = 1 := Nat.mod_eq_of_lt (by omega)
      rw [hmod]
      linarith [h417.1]
    · by_cases hlast : i ≤ poly.m - 2
      · have hmod : (i + 1) % poly.m = i + 1 := Nat.mod_eq_of_lt (by omega)
        rw [hmod]
        linarith [(poly.lemma_4_18 hi1 hlast).2]
      · have hi_eq : i = poly.m - 1 := by omega
        subst hi_eq
        have hmod : (poly.m - 1 + 1) % poly.m = 0 := by
          rw [Nat.sub_add_cancel (by omega), Nat.mod_self]
        rw [hmod, edgesBetween_comm]
        linarith [h417.2]
  · -- Bullet 2: all atoms are ε_η-near min cuts
    intro i hi
    rcases Nat.eq_zero_or_pos i with rfl | hi1
    · linarith
    · linarith [poly.lemma_4_19 hi1 hi]
  · -- Bullet 3: x(E(a₀, {a₂, …, a_{m-2}})) ≤ ε_η
    have hsplit : Finset.Ico 1 poly.m =
        insert 1 (insert (poly.m - 1) (Finset.Ico 2 (poly.m - 1))) := by
      ext k
      simp only [mem_Ico, mem_insert]
      omega
    have hcompl : (poly.atom 0)ᶜ =
        poly.atom 1 ∪ (poly.atom (poly.m - 1) ∪ (Finset.Ico 2 (poly.m - 1)).biUnion poly.atom) := by
      rw [poly.atom_zero_eq_compl_biUnion, compl_compl, hsplit, biUnion_insert, biUnion_insert]
    have hcut0 : ∑ e ∈ cut P.E (poly.atom 0), P.x e =
        ∑ e ∈ edgesBetween P.E (poly.atom 0) (poly.atom 1), P.x e +
        ∑ e ∈ edgesBetween P.E (poly.atom 0) (poly.atom (poly.m - 1)), P.x e +
        ∑ e ∈ edgesBetween P.E (poly.atom 0) ((Finset.Ico 2 (poly.m - 1)).biUnion poly.atom), P.x e := by
      rw [cut_eq_edgesBetween_compl, hcompl, edgesBetween_union_right, edgesBetween_union_right]
      have hd_mid : Disjoint (poly.atom 0) ((Finset.Ico 2 (poly.m - 1)).biUnion poly.atom) := by
        rw [disjoint_biUnion_right]
        intro k hk
        have hk' := mem_Ico.mp hk
        exact poly.atom_disjoint (by omega) (by omega) (by omega)
      have hd_1_mid : Disjoint (poly.atom 1)
          (poly.atom (poly.m - 1) ∪ (Finset.Ico 2 (poly.m - 1)).biUnion poly.atom) := by
        rw [disjoint_union_right]
        refine ⟨poly.atom_disjoint (by omega) (by omega) (by omega), ?_⟩
        rw [disjoint_biUnion_right]
        intro k hk
        have hk' := mem_Ico.mp hk
        exact poly.atom_disjoint (by omega) (by omega) (by omega)
      have hd_0_rest : Disjoint (poly.atom 0)
          (poly.atom (poly.m - 1) ∪ (Finset.Ico 2 (poly.m - 1)).biUnion poly.atom) :=
        disjoint_union_right.mpr ⟨poly.atom_disjoint (by omega) (by omega) (by omega), hd_mid⟩
      have hd_last_mid : Disjoint (poly.atom (poly.m - 1))
          ((Finset.Ico 2 (poly.m - 1)).biUnion poly.atom) := by
        rw [disjoint_biUnion_right]
        intro k hk
        have hk' := mem_Ico.mp hk
        exact poly.atom_disjoint (by omega) (by omega) (by omega)
      have hdisj1 : Disjoint (edgesBetween P.E (poly.atom 0) (poly.atom 1))
          (edgesBetween P.E (poly.atom 0) (poly.atom (poly.m - 1)) ∪
            edgesBetween P.E (poly.atom 0) ((Finset.Ico 2 (poly.m - 1)).biUnion poly.atom)) := by
        rw [← edgesBetween_union_right]
        exact disjoint_edgesBetween_right hd_1_mid hd_0_rest
      have hdisj2 : Disjoint (edgesBetween P.E (poly.atom 0) (poly.atom (poly.m - 1)))
          (edgesBetween P.E (poly.atom 0) ((Finset.Ico 2 (poly.m - 1)).biUnion poly.atom)) :=
        disjoint_edgesBetween_right hd_last_mid hd_mid
      rw [sum_union hdisj1, sum_union hdisj2, add_assoc]
    linarith [h416, h417.1, h417.2]

/-! ### Non-vacuity check: a concrete polygon on the 5-cycle -/

private def cycle5Edges : Finset (Sym2 (Fin 5)) :=
  {s(0, 1), s(1, 2), s(2, 3), s(3, 4), s(4, 0)}

/-- Existence check: there is a `PolygonSetting (Fin 5)` (the 5-cycle with unit weights) and a
`Polygon P 0` with `𝒞 = {{1, 2}, {2, 3}}` and `4` atoms. -/
theorem exists_polygon_fin5 : ∃ P : PolygonSetting (Fin 5), Nonempty (Polygon P 0) := by
  let x₀ : Sym2 (Fin 5) → ℝ := fun e => if e ∈ cycle5Edges then 1 else 0
  have hsum : ∀ S : Finset (Fin 5),
      ∑ e ∈ cut (completeEdges (Fin 5)) S, x₀ e = ((cut cycle5Edges S).card : ℝ) := by
    intro S
    have hsub : cut cycle5Edges S ⊆ cut (completeEdges (Fin 5)) S := by
      have : cycle5Edges ⊆ completeEdges (Fin 5) := by decide
      intro e he
      induction e using Sym2.ind with | _ a b =>
        rw [mem_cut] at he ⊢; exact ⟨this he.1, he.2⟩
    rw [← sum_subset hsub]
    · trans ∑ _e ∈ cut cycle5Edges S, (1 : ℝ)
      · refine sum_congr rfl fun e he => ?_
        simp only [x₀, cut_subset _ _ he, ↓reduceIte]
      · simp
    · intro e he hnot
      induction e using Sym2.ind with | _ a b =>
        rw [mem_cut] at he hnot
        have hnot' : s(a, b) ∉ cycle5Edges := fun hm => hnot ⟨hm, he.2⟩
        simp only [x₀, hnot', ↓reduceIte]
  have hdeg : ∀ v : Fin 5, (cut cycle5Edges {v}).card = 2 := by decide
  have hcut : ∀ S : Finset (Fin 5), S.Nonempty → S ≠ univ → 2 ≤ (cut cycle5Edges S).card := by decide
  have hdiag : ∀ e : Sym2 (Fin 5), e.IsDiag → e ∉ cycle5Edges := by decide
  have he0 : s((0 : Fin 5), 4) ∈ cycle5Edges := by decide
  let P : PolygonSetting (Fin 5) :=
    { x₀ := x₀
      u₀ := 0
      v₀ := 4
      hx₀ := ⟨fun v => by rw [hsum, hdeg]; norm_num,
        fun S hne huniv => by rw [hsum]; exact_mod_cast hcut S hne huniv,
        fun e => by dsimp only [x₀]; split_ifs <;> norm_num,
        fun e hd => by simp only [x₀, hdiag e hd, ↓reduceIte]⟩
      hx₀_e₀ := by simp only [x₀, he0, ↓reduceIte]
      pos := Equiv.refl _
      pos_u₀ := rfl
      pos_v₀ := rfl }
  have hEopt : P.Eopt = cycle5Edges := by
    change Finset.univ.image (fun i : Fin 5 =>
      s(i, (⟨(i.val + 1) % 5, Nat.mod_lt _ (by omega)⟩ : Fin 5))) = cycle5Edges
    decide
  have hI13 : P.interval 1 3 = ({1, 2} : Finset (Fin 5)) := by
    change (Finset.univ.filter fun v : Fin 5 => 1 ≤ v.val ∧ v.val < 3) = {1, 2}
    decide
  have hI24 : P.interval 2 4 = ({2, 3} : Finset (Fin 5)) := by
    change (Finset.univ.filter fun v : Fin 5 => 2 ≤ v.val ∧ v.val < 4) = {2, 3}
    decide
  have hZ_iff : ∀ S : Finset (Fin 5),
      P.IsZNearMinCut 0 S ↔ S.Nonempty ∧ (0 : Fin 5) ∉ S ∧ (4 : Fin 5) ∉ S ∧
        (cut cycle5Edges S).card ≤ 2 := by
    intro S
    unfold PolygonSetting.IsZNearMinCut IsNearMinCut
    constructor
    · rintro ⟨hne, hu, hv, hz⟩
      rw [P.sum_cut_z_eq S, P.sum_cut_E_eq_completeEdges hu hv, hsum, hEopt] at hz
      refine ⟨hne, hu, hv, ?_⟩
      have : ((cut cycle5Edges S).card : ℝ) ≤ 2 := by linarith
      exact_mod_cast this
    · rintro ⟨hne, hu, hv, hle⟩
      refine ⟨hne, hu, hv, ?_⟩
      rw [P.sum_cut_z_eq S, P.sum_cut_E_eq_completeEdges hu hv, hsum, hEopt]
      have : ((cut cycle5Edges S).card : ℝ) ≤ 2 := by exact_mod_cast hle
      linarith
  have hA_Z : P.IsZNearMinCut 0 ({1, 2} : Finset (Fin 5)) := (hZ_iff _).mpr (by decide)
  have hB_Z : P.IsZNearMinCut 0 ({2, 3} : Finset (Fin 5)) := (hZ_iff _).mpr (by decide)
  have hcard : Fintype.card (Fin 5) = 5 := Fintype.card_fin 5
  have hcrossAB : Crosses ({1, 2} : Finset (Fin 5)) ({2, 3} : Finset (Fin 5)) := by
    rw [← hI13, ← hI24, P.interval_crosses_iff (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega)]
    omega
  have hno_both : ∀ S : Finset (Fin 5), P.IsZNearMinCut 0 S → P.CrossedOnAtMostOneSide 0 S := by
    intro S hS ⟨⟨S₁, hS₁, hL⟩, ⟨S₂, hS₂, hR⟩⟩
    obtain ⟨a, b, ha, hab, hb, hSeq⟩ := P.isOptInterval_of_isZNearMinCut (by norm_num) hS
    obtain ⟨a₁, b₁, ha₁, ha₁b₁, hb₁, hS₁eq⟩ := P.isOptInterval_of_isZNearMinCut (by norm_num) hS₁
    obtain ⟨a₂, b₂, ha₂, ha₂b₂, hb₂, hS₂eq⟩ := P.isOptInterval_of_isZNearMinCut (by norm_num) hS₂
    rw [hS₁eq, hSeq] at hL
    rw [hS₂eq, hSeq] at hR
    have h1 := (P.interval_crossesOnLeft_iff ha₁ ha₁b₁ hb₁ ha hab hb).mp hL
    have h2 := (P.interval_crossesOnRight_iff ha₂ ha₂b₂ hb₂ ha hab hb).mp hR
    omega
  let 𝒞 : Finset (Finset (Fin 5)) := {{1, 2}, {2, 3}}
  have h𝒞_card : 2 ≤ 𝒞.card := by decide
  refine ⟨P, ⟨⟨𝒞, by norm_num, ?_, h𝒞_card⟩⟩⟩
  refine ⟨by decide, ?_, ?_, ?_⟩
  · intro S hS
    rw [mem_cutsCrossedAtMostOnce]
    simp only [𝒞, mem_insert, mem_singleton] at hS
    rcases hS with rfl | rfl
    · exact ⟨hA_Z, hno_both _ hA_Z⟩
    · exact ⟨hB_Z, hno_both _ hB_Z⟩
  · intro X hX Y hY
    simp only [𝒞, mem_insert, mem_singleton] at hX hY
    rcases hX with rfl | rfl <;> rcases hY with rfl | rfl
    · exact CrossingReachable.refl (by simp [𝒞])
    · exact ⟨[{1, 2}, {2, 3}], ⟨List.cons_ne_nil _ _,
        fun Z hZ => by simp at hZ; rcases hZ with rfl | rfl <;> simp [𝒞],
        List.isChain_pair.mpr hcrossAB⟩, rfl, rfl⟩
    · exact ⟨[{2, 3}, {1, 2}], ⟨List.cons_ne_nil _ _,
        fun Z hZ => by simp at hZ; rcases hZ with rfl | rfl <;> simp [𝒞],
        List.isChain_pair.mpr hcrossAB.symm⟩, rfl, rfl⟩
    · exact CrossingReachable.refl (by simp [𝒞])
  · intro X hX Y hY hcr
    have hYZ : P.IsZNearMinCut 0 Y := (mem_cutsCrossedAtMostOnce.mp hY).1
    obtain ⟨a, b, ha, hab, hb, hYeq⟩ := P.isOptInterval_of_isZNearMinCut (by norm_num) hYZ
    simp only [𝒞, mem_insert, mem_singleton] at hX ⊢
    rcases hX with rfl | rfl
    · rw [← hI13, hYeq, P.interval_crosses_iff (by omega) (by omega) (by omega) ha hab hb] at hcr
      have ha2 : a = 2 := by omega
      have hb4 : b = 4 := by omega
      right; rw [hYeq, ha2, hb4, hI24]
    · rw [← hI24, hYeq, P.interval_crosses_iff (by omega) (by omega) (by omega) ha hab hb] at hcr
      have ha1 : a = 1 := by omega
      have hb3 : b = 3 := by omega
      left; rw [hYeq, ha1, hb3, hI13]

end MetricTSP.Polygon

end -- public section
