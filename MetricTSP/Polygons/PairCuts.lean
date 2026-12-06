module

public import MetricTSP.Polygons.Hierarchy

import MetricTSP.Cuts.Basic
import MetricTSP.Cuts.NearMinCuts
import Mathlib.Tactic.Linarith

/-!
# Adjacent atom pairs in polygons (Section 4.3, Lemma 4.18)

Contiguous atom-span helpers (`Polygon.span`) and the proof of **Lemma 4.18**
(`lem:polygonedgesarebig`, `polygons.tex:708–748`): for every `1 ≤ i ≤ m - 2`,
`x(δ(a_i ∪ a_{i+1})) ≤ 2 + 12η` and `x(E(a_i, a_{i+1})) ≥ 1 - 6η`.
-/

namespace MetricTSP.Polygon

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V] {P : PolygonSetting V} {η : ℝ}

/-- The contiguous union of non-root atoms `a_a ∪ … ∪ a_{b-1}` (`1 ≤ a ≤ b ≤ m`). -/
@[expose] public def span (poly : Polygon P η) (a b : ℕ) : Finset V :=
  (Finset.Ico a b).biUnion poly.atom

public section

variable (poly : Polygon P η)

/-! ### Helper API for contiguous spans of non-root atoms -/

theorem η_nonneg (poly : Polygon P η) : 0 ≤ η := by
  obtain ⟨A, hA⟩ := poly.isComp.1
  have h2 : 2 ≤ ∑ e ∈ cut P.Ez A, P.z e :=
    P.graphZ.two_le_cut' (poly.mem_nonempty hA) (poly.mem_u₀_not_mem hA) (poly.mem_v₀_not_mem hA)
  have hle : ∑ e ∈ cut P.Ez A, P.z e ≤ 2 + η := (poly.mem_isZNearMinCut hA).2.2.2
  linarith

theorem cut_eq_span {A : Finset V} (hA : A ∈ poly.C) :
    A = poly.span (poly.l A) (poly.r A) :=
  poly.cut_eq_biUnion_atoms hA

theorem span_singleton (i : ℕ) : poly.span i (i + 1) = poly.atom i := by
  unfold span
  rw [Nat.Ico_succ_singleton, Finset.singleton_biUnion]

theorem span_pair (i : ℕ) :
    poly.span i (i + 2) = poly.atom i ∪ poly.atom (i + 1) := by
  unfold span
  have hIco : Finset.Ico i (i + 2) = {i, i + 1} := by
    ext k; simp only [mem_Ico, mem_insert, mem_singleton]; omega
  rw [hIco, biUnion_insert, Finset.singleton_biUnion]

theorem atom_disjoint {i j : ℕ} (hi : i < poly.m) (hj : j < poly.m) (hij : i ≠ j) :
    Disjoint (poly.atom i) (poly.atom j) :=
  poly.atom_pairwiseDisjoint hi hj hij

theorem span_u₀_not_mem {a b : ℕ} (ha : 1 ≤ a) (hb : b ≤ poly.m) :
    P.u₀ ∉ poly.span a b := by
  intro hu
  rcases mem_biUnion.mp hu with ⟨k, hk, huk⟩
  rw [mem_Ico] at hk
  exact poly.u₀_not_mem_atom (by omega) (by omega) huk

theorem span_v₀_not_mem {a b : ℕ} (ha : 1 ≤ a) (hb : b ≤ poly.m) :
    P.v₀ ∉ poly.span a b := by
  intro hv
  rcases mem_biUnion.mp hv with ⟨k, hk, hvk⟩
  rw [mem_Ico] at hk
  exact poly.v₀_not_mem_atom (by omega) (by omega) hvk

theorem span_nonempty {a b : ℕ} (hab : a < b) (hb : b ≤ poly.m) :
    (poly.span a b).Nonempty := by
  obtain ⟨v, hv⟩ := poly.atom_nonempty (by omega : a < poly.m)
  exact ⟨v, mem_biUnion.mpr ⟨a, mem_Ico.mpr ⟨le_refl a, hab⟩, hv⟩⟩

theorem mem_span_iff_atom {a b k : ℕ} (hb : b ≤ poly.m) (hk : k < poly.m) {v : V}
    (hv : v ∈ poly.atom k) :
    v ∈ poly.span a b ↔ a ≤ k ∧ k < b := by
  unfold span
  rw [mem_biUnion]
  constructor
  · rintro ⟨j, hj, hvj⟩
    have hj' := mem_Ico.mp hj
    have hjk : j = k := by
      by_contra hne
      exact Finset.disjoint_left.mp (poly.atom_disjoint (by omega) hk hne) hvj hv
    rwa [← hjk]
  · intro h
    exact ⟨k, mem_Ico.mpr h, hv⟩

theorem span_union {a b c d : ℕ} (h1 : a ≤ d) (h2 : c ≤ b) :
    poly.span a b ∪ poly.span c d = poly.span (min a c) (max b d) := by
  unfold span
  rw [← Finset.union_biUnion]
  congr 1
  ext k
  simp only [mem_union, mem_Ico]
  omega

theorem span_inter {a b c d : ℕ} (hb : b ≤ poly.m) (hd : d ≤ poly.m) :
    poly.span a b ∩ poly.span c d = poly.span (max a c) (min b d) := by
  ext v
  have hv_all : v ∈ (Finset.range poly.m).biUnion poly.atom := by
    rw [poly.biUnion_all_atoms]; exact mem_univ v
  rcases mem_biUnion.mp hv_all with ⟨k, hk, hvk⟩
  rw [mem_range] at hk
  simp only [mem_inter, poly.mem_span_iff_atom hb hk hvk, poly.mem_span_iff_atom hd hk hvk,
    poly.mem_span_iff_atom (min_le_of_left_le hb) hk hvk]
  omega

theorem span_sdiff_right {a b c d : ℕ} (hb : b ≤ poly.m) (hd : d ≤ poly.m)
    (_h1 : a ≤ c) (h2 : c ≤ b) (h3 : b ≤ d) :
    poly.span a b \ poly.span c d = poly.span a c := by
  ext v
  have hv_all : v ∈ (Finset.range poly.m).biUnion poly.atom := by
    rw [poly.biUnion_all_atoms]; exact mem_univ v
  rcases mem_biUnion.mp hv_all with ⟨k, hk, hvk⟩
  rw [mem_range] at hk
  simp only [mem_sdiff, poly.mem_span_iff_atom hb hk hvk, poly.mem_span_iff_atom hd hk hvk,
    poly.mem_span_iff_atom (by omega : c ≤ poly.m) hk hvk]
  omega

theorem span_sdiff_left {a b c d : ℕ} (hb : b ≤ poly.m) (hd : d ≤ poly.m)
    (h1 : c ≤ a) (h2 : a ≤ d) (_h3 : d ≤ b) :
    poly.span a b \ poly.span c d = poly.span d b := by
  ext v
  have hv_all : v ∈ (Finset.range poly.m).biUnion poly.atom := by
    rw [poly.biUnion_all_atoms]; exact mem_univ v
  rcases mem_biUnion.mp hv_all with ⟨k, hk, hvk⟩
  rw [mem_range] at hk
  simp only [mem_sdiff, poly.mem_span_iff_atom hb hk hvk, poly.mem_span_iff_atom hd hk hvk]
  omega

theorem span_crosses {a b c d : ℕ} (ha : 1 ≤ a) (hb : b ≤ poly.m) (hd : d ≤ poly.m)
    (h1 : a < c) (h2 : c < b) (h3 : b < d) :
    Crosses (poly.span a b) (poly.span c d) := by
  refine ⟨?_, ?_, ?_, ⟨P.u₀, mem_compl.mpr fun hu => ?_⟩⟩
  · rw [poly.span_inter hb hd]
    exact poly.span_nonempty (by omega) (by omega)
  · rw [poly.span_sdiff_right hb hd (le_of_lt h1) (le_of_lt h2) (le_of_lt h3)]
    exact poly.span_nonempty h1 (by omega)
  · rw [poly.span_sdiff_left hd hb (le_of_lt h1) (le_of_lt h2) (le_of_lt h3)]
    exact poly.span_nonempty h3 hd
  · rcases mem_union.mp hu with h | h
    · exact poly.span_u₀_not_mem ha hb h
    · exact poly.span_u₀_not_mem (by omega) hd h

theorem isNearMinCut_mono (poly : Polygon P η) {S : Finset V} {ε₁ ε₂ : ℝ} (hle : ε₁ ≤ ε₂)
    (h : IsNearMinCut P.E P.x ε₁ S) : IsNearMinCut P.E P.x ε₂ S := by
  have _ := poly
  unfold IsNearMinCut at h ⊢
  linarith

/-! ### Lemma 4.18: Adjacent non-root atom pairs are `12η`-near min cuts -/

/-- Left-side subclaim of Lemma 4.18 (`polygons.tex:712`): for `1 ≤ i ≤ m - 2`, there exists
`1 ≤ j ≤ i` such that `a_j ∪ … ∪ a_{i+1}` is a `6η`-near min cut with respect to `x`. -/
private theorem lemma_4_18_left_subclaim {i : ℕ} (hi1 : 1 ≤ i) (him : i ≤ poly.m - 2) :
    ∃ j, 1 ≤ j ∧ j ≤ i ∧ IsNearMinCut P.E P.x (6 * η) (poly.span j (i + 2)) := by
  have hm := poly.four_le_m
  have hη0 := poly.η_nonneg
  obtain ⟨A, hAC, hAend⟩ := poly.exists_cut_endpoint_eq (by omega : 1 ≤ i + 2) (by omega)
  rcases hAend with hlA | hrA
  · -- l(A) = i + 2
    have hU := poly.leftHierarchy_union_rightHierarchy
    have hAC' := hAC
    rw [← hU, mem_union] at hAC'
    rcases hAC' with hA_L | hA_R
    · -- Case 1: A ∈ ℒ
      obtain ⟨L, hLpar, _⟩ := poly.exists_unique_strictLeftParent hA_L (by omega)
      have hL_L : L ∈ poly.leftHierarchy := hLpar.1.1.1
      have hLC : L ∈ poly.C := poly.leftHierarchy_subset hL_L
      have hAL_arc := (poly.subset_iff_arc hAC hLC).mp hLpar.1.1.2.2.subset
      have hlL_lt : poly.l L < i + 2 := by have := hLpar.1.2; omega
      obtain ⟨R, hR_R, hRA, hRL⟩ := poly.lemma_4_12_left hLpar
      have hRC : R ∈ poly.C := poly.rightHierarchy_subset hR_R
      have hAR_arc : poly.l A < poly.l R ∧ poly.l R < poly.r A ∧ poly.r A < poly.r R := by
        rcases (P.crosses_iff_crossesOnLeft_or_right
          (poly.mem_isOptInterval hRC) (poly.mem_isOptInterval hAC)).mp hRA with hL' | hR'
        · exact absurd ⟨R, poly.mem_isZNearMinCut hRC, hL'⟩ (poly.mem_leftHierarchy.mp hA_L).2
        · exact (poly.crossesOnLeft_iff_arc hAC hRC).mp (P.crossesOnRight_iff_crossesOnLeft_symm.mp hR')
      have hLR_arc : poly.l L < poly.l R ∧ poly.l R < poly.r L ∧ poly.r L < poly.r R := by
        rcases (P.crosses_iff_crossesOnLeft_or_right
          (poly.mem_isOptInterval hRC) (poly.mem_isOptInterval hLC)).mp hRL with hL' | hR'
        · exact absurd ⟨R, poly.mem_isZNearMinCut hRC, hL'⟩ (poly.mem_leftHierarchy.mp hL_L).2
        · exact (poly.crossesOnLeft_iff_arc hLC hRC).mp (P.crossesOnRight_iff_crossesOnLeft_symm.mp hR')
      by_cases hlL_le : poly.l L ≤ i
      · -- Subcase 1a: l(L) ≤ i; take L \ (A ∪ R)
        have hAR_nmc : IsNearMinCut P.E P.x (4 * η) (A ∪ R) := by
          have h := (lemma_2_5 P.graphX (poly.mem_u₀_not_mem hAC) (poly.mem_v₀_not_mem hAC)
            (poly.mem_u₀_not_mem hRC) (poly.mem_v₀_not_mem hRC) hRA.symm
            (poly.mem_isNearMinCut_x hAC) (poly.mem_isNearMinCut_x hRC)).2.1
          exact poly.isNearMinCut_mono (by linarith) h
        have hAR_span : A ∪ R = poly.span (i + 2) (poly.r R) := by
          conv_lhs => rw [poly.cut_eq_span hAC, poly.cut_eq_span hRC, poly.span_union (by omega) (by omega)]
          have h1 : min (poly.l A) (poly.l R) = i + 2 := by omega
          have h2 : max (poly.r A) (poly.r R) = poly.r R := by omega
          rw [h1, h2]
        have hcross_L_AR : Crosses L (A ∪ R) := by
          rw [poly.cut_eq_span hLC, hAR_span]
          exact poly.span_crosses (poly.l_bounds hLC).1 (poly.r_bounds hLC).2 (poly.r_bounds hRC).2
            (by omega) (by omega) (by omega)
        have hLsAR := (lemma_2_5 P.graphX (poly.mem_u₀_not_mem hLC) (poly.mem_v₀_not_mem hLC)
          (fun h => (mem_union.mp h).elim (poly.mem_u₀_not_mem hAC) (poly.mem_u₀_not_mem hRC))
          (fun h => (mem_union.mp h).elim (poly.mem_v₀_not_mem hAC) (poly.mem_v₀_not_mem hRC))
          hcross_L_AR (poly.mem_isNearMinCut_x hLC) hAR_nmc).2.2.1
        have hLsAR_span : L \ (A ∪ R) = poly.span (poly.l L) (i + 2) := by
          conv_lhs =>
            rw [poly.cut_eq_span hLC, hAR_span,
              poly.span_sdiff_right (poly.r_bounds hLC).2 (poly.r_bounds hRC).2
                (by omega) (by omega) (by omega)]
        rw [hLsAR_span] at hLsAR
        exact ⟨poly.l L, (poly.l_bounds hLC).1, hlL_le, poly.isNearMinCut_mono (by linarith) hLsAR⟩
      · -- Subcase 1b: l(L) = i + 1; take strict parent L' of L and R* = max(R, R')
        have hlL_eq : poly.l L = i + 1 := by omega
        obtain ⟨L', hL'par, _⟩ := poly.exists_unique_strictLeftParent hL_L (by omega)
        have hL'_L : L' ∈ poly.leftHierarchy := hL'par.1.1.1
        have hL'C : L' ∈ poly.C := poly.leftHierarchy_subset hL'_L
        have hLL'_arc := (poly.subset_iff_arc hLC hL'C).mp hL'par.1.1.2.2.subset
        have hlL'_le : poly.l L' ≤ i := by have := hL'par.1.2; omega
        obtain ⟨R', hR'_R, hR'L, hR'L'⟩ := poly.lemma_4_12_left hL'par
        have hR'C : R' ∈ poly.C := poly.rightHierarchy_subset hR'_R
        have hLR'_arc : poly.l L < poly.l R' ∧ poly.l R' < poly.r L ∧ poly.r L < poly.r R' := by
          rcases (P.crosses_iff_crossesOnLeft_or_right
            (poly.mem_isOptInterval hR'C) (poly.mem_isOptInterval hLC)).mp hR'L with hL' | hR'
          · exact absurd ⟨R', poly.mem_isZNearMinCut hR'C, hL'⟩ (poly.mem_leftHierarchy.mp hL_L).2
          · exact (poly.crossesOnLeft_iff_arc hLC hR'C).mp (P.crossesOnRight_iff_crossesOnLeft_symm.mp hR')
        have hL'R'_arc : poly.l L' < poly.l R' ∧ poly.l R' < poly.r L' ∧ poly.r L' < poly.r R' := by
          rcases (P.crosses_iff_crossesOnLeft_or_right
            (poly.mem_isOptInterval hR'C) (poly.mem_isOptInterval hL'C)).mp hR'L' with hL' | hR'
          · exact absurd ⟨R', poly.mem_isZNearMinCut hR'C, hL'⟩ (poly.mem_leftHierarchy.mp hL'_L).2
          · exact (poly.crossesOnLeft_iff_arc hL'C hR'C).mp (P.crossesOnRight_iff_crossesOnLeft_symm.mp hR')
        have hnotDisj : ¬ Disjoint R R' := by
          rw [poly.disjoint_iff_arc hRC hR'C]
          omega
        have hRstar : ∃ Rstar ∈ poly.C, poly.l L < poly.l Rstar ∧ poly.l Rstar < poly.r A ∧
            poly.r L' < poly.r Rstar := by
          rcases poly.laminar_rightHierarchy hR_R hR'_R with hsub | hsub | hdisj
          · have harc := (poly.subset_iff_arc hRC hR'C).mp hsub
            exact ⟨R', hR'C, hLR'_arc.1, by omega, hL'R'_arc.2.2⟩
          · have harc := (poly.subset_iff_arc hR'C hRC).mp hsub
            exact ⟨R, hRC, hLR_arc.1, hAR_arc.2.1, by omega⟩
          · exact absurd hdisj hnotDisj
        obtain ⟨Rstar, hRsC, hlRs_gt, hlRs_lt, hrRs_gt⟩ := hRstar
        have hARs_nmc : IsNearMinCut P.E P.x (4 * η) (A ∪ Rstar) := by
          by_cases hleq : poly.l Rstar = i + 2
          · have hA_sub : A ⊆ Rstar :=
              (poly.subset_iff_arc hAC hRsC).mpr ⟨by omega, by omega⟩
            rw [union_eq_right.mpr hA_sub]
            exact poly.isNearMinCut_mono (by linarith) (poly.mem_isNearMinCut_x hRsC)
          · have hcross_ARs : Crosses A Rstar :=
              (poly.crosses_iff_arc hAC hRsC (by omega)).mpr (by omega)
            have h := (lemma_2_5 P.graphX (poly.mem_u₀_not_mem hAC) (poly.mem_v₀_not_mem hAC)
              (poly.mem_u₀_not_mem hRsC) (poly.mem_v₀_not_mem hRsC) hcross_ARs
              (poly.mem_isNearMinCut_x hAC) (poly.mem_isNearMinCut_x hRsC)).2.1
            exact poly.isNearMinCut_mono (by linarith) h
        have hARs_span : A ∪ Rstar = poly.span (i + 2) (poly.r Rstar) := by
          conv_lhs => rw [poly.cut_eq_span hAC, poly.cut_eq_span hRsC, poly.span_union (by omega) (by omega)]
          have h1 : min (poly.l A) (poly.l Rstar) = i + 2 := by omega
          have h2 : max (poly.r A) (poly.r Rstar) = poly.r Rstar := by omega
          rw [h1, h2]
        have hcross_L'_ARs : Crosses L' (A ∪ Rstar) := by
          rw [poly.cut_eq_span hL'C, hARs_span]
          exact poly.span_crosses (poly.l_bounds hL'C).1 (poly.r_bounds hL'C).2 (poly.r_bounds hRsC).2
            (by omega) (by omega) hrRs_gt
        have hL's := (lemma_2_5 P.graphX (poly.mem_u₀_not_mem hL'C) (poly.mem_v₀_not_mem hL'C)
          (fun h => (mem_union.mp h).elim (poly.mem_u₀_not_mem hAC) (poly.mem_u₀_not_mem hRsC))
          (fun h => (mem_union.mp h).elim (poly.mem_v₀_not_mem hAC) (poly.mem_v₀_not_mem hRsC))
          hcross_L'_ARs (poly.mem_isNearMinCut_x hL'C) hARs_nmc).2.2.1
        have hL's_span : L' \ (A ∪ Rstar) = poly.span (poly.l L') (i + 2) := by
          conv_lhs =>
            rw [poly.cut_eq_span hL'C, hARs_span,
              poly.span_sdiff_right (poly.r_bounds hL'C).2 (poly.r_bounds hRsC).2
                (by omega) (by omega) (le_of_lt hrRs_gt)]
        rw [hL's_span] at hL's
        exact ⟨poly.l L', (poly.l_bounds hL'C).1, hlL'_le, poly.isNearMinCut_mono (by linarith) hL's⟩
    · -- Case 2: A ∈ ℛ
      obtain ⟨L, hL_L, hLA⟩ := poly.exists_crosses_on_left_of_mem_rightHierarchy hA_R
      have hLC : L ∈ poly.C := poly.leftHierarchy_subset hL_L
      have hLA_arc := (poly.crossesOnLeft_iff_arc hLC hAC).mp hLA
      by_cases hlL_le : poly.l L ≤ i
      · -- Subcase 2a: l(L) ≤ i; take L \ A
        have hLsA := (lemma_2_5 P.graphX (poly.mem_u₀_not_mem hLC) (poly.mem_v₀_not_mem hLC)
          (poly.mem_u₀_not_mem hAC) (poly.mem_v₀_not_mem hAC) hLA.1
          (poly.mem_isNearMinCut_x hLC) (poly.mem_isNearMinCut_x hAC)).2.2.1
        have hLsA_span : L \ A = poly.span (poly.l L) (i + 2) := by
          conv_lhs =>
            rw [poly.cut_eq_span hLC, poly.cut_eq_span hAC,
              poly.span_sdiff_right (poly.r_bounds hLC).2 (poly.r_bounds hAC).2
                (by omega) (by omega) (by omega), hlA]
        rw [hLsA_span] at hLsA
        exact ⟨poly.l L, (poly.l_bounds hLC).1, hlL_le, poly.isNearMinCut_mono (by linarith) hLsA⟩
      · -- Subcase 2b: l(L) = i + 1; take strict parent L' of L
        have hlL_eq : poly.l L = i + 1 := by omega
        obtain ⟨L', hL'par, _⟩ := poly.exists_unique_strictLeftParent hL_L (by omega)
        have hL'_L : L' ∈ poly.leftHierarchy := hL'par.1.1.1
        have hL'C : L' ∈ poly.C := poly.leftHierarchy_subset hL'_L
        have hLL'_arc := (poly.subset_iff_arc hLC hL'C).mp hL'par.1.1.2.2.subset
        have hlL'_le : poly.l L' ≤ i := by have := hL'par.1.2; omega
        by_cases hrL'_lt : poly.r L' < poly.r A
        · -- Subcase 2b(i): L' crosses A; take L' \ A
          have hcross : Crosses L' A := (poly.crosses_iff_arc hL'C hAC (by omega)).mpr (by omega)
          have hL'sA := (lemma_2_5 P.graphX (poly.mem_u₀_not_mem hL'C) (poly.mem_v₀_not_mem hL'C)
            (poly.mem_u₀_not_mem hAC) (poly.mem_v₀_not_mem hAC) hcross
            (poly.mem_isNearMinCut_x hL'C) (poly.mem_isNearMinCut_x hAC)).2.2.1
          have hL'sA_span : L' \ A = poly.span (poly.l L') (i + 2) := by
            conv_lhs =>
              rw [poly.cut_eq_span hL'C, poly.cut_eq_span hAC,
                poly.span_sdiff_right (poly.r_bounds hL'C).2 (poly.r_bounds hAC).2
                  (by omega) (by omega) (by omega), hlA]
          rw [hL'sA_span] at hL'sA
          exact ⟨poly.l L', (poly.l_bounds hL'C).1, hlL'_le, poly.isNearMinCut_mono (by linarith) hL'sA⟩
        · -- Subcase 2b(ii): r(A) ≤ r(L'); pick R ∈ ℛ crossing L and L'
          obtain ⟨R, hR_R, hRL, hRL'⟩ := poly.lemma_4_12_left hL'par
          have hRC : R ∈ poly.C := poly.rightHierarchy_subset hR_R
          have hLR_arc : poly.l L < poly.l R ∧ poly.l R < poly.r L ∧ poly.r L < poly.r R := by
            rcases (P.crosses_iff_crossesOnLeft_or_right
              (poly.mem_isOptInterval hRC) (poly.mem_isOptInterval hLC)).mp hRL with hL' | hR'
            · exact absurd ⟨R, poly.mem_isZNearMinCut hRC, hL'⟩ (poly.mem_leftHierarchy.mp hL_L).2
            · exact (poly.crossesOnLeft_iff_arc hLC hRC).mp (P.crossesOnRight_iff_crossesOnLeft_symm.mp hR')
          have hL'R_arc : poly.l L' < poly.l R ∧ poly.l R < poly.r L' ∧ poly.r L' < poly.r R := by
            rcases (P.crosses_iff_crossesOnLeft_or_right
              (poly.mem_isOptInterval hRC) (poly.mem_isOptInterval hL'C)).mp hRL' with hL' | hR'
            · exact absurd ⟨R, poly.mem_isZNearMinCut hRC, hL'⟩ (poly.mem_leftHierarchy.mp hL'_L).2
            · exact (poly.crossesOnLeft_iff_arc hL'C hRC).mp (P.crossesOnRight_iff_crossesOnLeft_symm.mp hR')
          have hlR_eq : poly.l R = i + 2 := by
            have hnc := poly.not_crosses_of_mem_rightHierarchy hA_R hR_R
            by_contra hne
            exact hnc ((poly.crosses_iff_arc hAC hRC (by omega)).mpr (by omega))
          have hL'sR := (lemma_2_5 P.graphX (poly.mem_u₀_not_mem hL'C) (poly.mem_v₀_not_mem hL'C)
            (poly.mem_u₀_not_mem hRC) (poly.mem_v₀_not_mem hRC) hRL'.symm
            (poly.mem_isNearMinCut_x hL'C) (poly.mem_isNearMinCut_x hRC)).2.2.1
          have hL'sR_span : L' \ R = poly.span (poly.l L') (i + 2) := by
            conv_lhs =>
              rw [poly.cut_eq_span hL'C, poly.cut_eq_span hRC,
                poly.span_sdiff_right (poly.r_bounds hL'C).2 (poly.r_bounds hRC).2
                  (by omega) (by omega) (by omega), hlR_eq]
          rw [hL'sR_span] at hL'sR
          exact ⟨poly.l L', (poly.l_bounds hL'C).1, hlL'_le, poly.isNearMinCut_mono (by linarith) hL'sR⟩
  · -- r(A) = i + 2: A itself works
    have h2 := poly.l_add_two_le_r hAC
    refine ⟨poly.l A, (poly.l_bounds hAC).1, by omega, ?_⟩
    rw [← hrA, ← poly.cut_eq_span hAC]
    exact poly.isNearMinCut_mono (by linarith) (poly.mem_isNearMinCut_x hAC)

/-- Right-side mirror of `lemma_4_18_left_subclaim` (`polygons.tex:713`): for `1 ≤ i ≤ m - 2`,
there exists `i + 2 ≤ j' ≤ m` such that `a_i ∪ … ∪ a_{j' - 1}` is a `6η`-near min cut with
respect to `x`. -/
private theorem lemma_4_18_right_subclaim {i : ℕ} (hi1 : 1 ≤ i) (him : i ≤ poly.m - 2) :
    ∃ j', i + 2 ≤ j' ∧ j' ≤ poly.m ∧ IsNearMinCut P.E P.x (6 * η) (poly.span i j') := by
  have hm := poly.four_le_m
  have hη0 := poly.η_nonneg
  obtain ⟨A, hAC, hAend⟩ := poly.exists_cut_endpoint_eq hi1 (by omega)
  rcases hAend with hlA | hrA
  · -- l(A) = i: A itself works
    have h2 := poly.l_add_two_le_r hAC
    refine ⟨poly.r A, by omega, (poly.r_bounds hAC).2, ?_⟩
    rw [← hlA, ← poly.cut_eq_span hAC]
    exact poly.isNearMinCut_mono (by linarith) (poly.mem_isNearMinCut_x hAC)
  · -- r(A) = i
    have hU := poly.leftHierarchy_union_rightHierarchy
    have hAC' := hAC
    rw [← hU, mem_union] at hAC'
    rcases hAC' with hA_L | hA_R
    · -- Case 2 (mirror): A ∈ ℒ
      obtain ⟨R, hR_R, hRA⟩ := poly.exists_crosses_on_right_of_mem_leftHierarchy hA_L
      have hRC : R ∈ poly.C := poly.rightHierarchy_subset hR_R
      have hAR_arc := (poly.crossesOnLeft_iff_arc hAC hRC).mp
        (P.crossesOnRight_iff_crossesOnLeft_symm.mp hRA)
      by_cases hrR_ge : i + 2 ≤ poly.r R
      · -- Subcase 2a: r(R) ≥ i + 2; take R \ A
        have hRsA := (lemma_2_5 P.graphX (poly.mem_u₀_not_mem hAC) (poly.mem_v₀_not_mem hAC)
          (poly.mem_u₀_not_mem hRC) (poly.mem_v₀_not_mem hRC) hRA.1.symm
          (poly.mem_isNearMinCut_x hAC) (poly.mem_isNearMinCut_x hRC)).2.2.2
        have hRsA_span : R \ A = poly.span i (poly.r R) := by
          conv_lhs =>
            rw [poly.cut_eq_span hRC, poly.cut_eq_span hAC,
              poly.span_sdiff_left (poly.r_bounds hRC).2 (poly.r_bounds hAC).2
                (by omega) (by omega) (by omega), hrA]
        rw [hRsA_span] at hRsA
        exact ⟨poly.r R, hrR_ge, (poly.r_bounds hRC).2, poly.isNearMinCut_mono (by linarith) hRsA⟩
      · -- Subcase 2b: r(R) = i + 1; take strict parent R' of R
        have hrR_eq : poly.r R = i + 1 := by omega
        obtain ⟨R', hR'par, _⟩ := poly.exists_unique_strictRightParent hR_R (by omega)
        have hR'_R : R' ∈ poly.rightHierarchy := hR'par.1.1.1
        have hR'C : R' ∈ poly.C := poly.rightHierarchy_subset hR'_R
        have hRR'_arc := (poly.subset_iff_arc hRC hR'C).mp hR'par.1.1.2.2.subset
        have hrR'_ge : i + 2 ≤ poly.r R' := by have := hR'par.1.2; omega
        by_cases hlA_lt : poly.l A < poly.l R'
        · -- Subcase 2b(i): A crosses R'; take R' \ A
          have hcross : Crosses A R' := (poly.crosses_iff_arc hAC hR'C (by omega)).mpr (by omega)
          have hR'sA := (lemma_2_5 P.graphX (poly.mem_u₀_not_mem hAC) (poly.mem_v₀_not_mem hAC)
            (poly.mem_u₀_not_mem hR'C) (poly.mem_v₀_not_mem hR'C) hcross
            (poly.mem_isNearMinCut_x hAC) (poly.mem_isNearMinCut_x hR'C)).2.2.2
          have hR'sA_span : R' \ A = poly.span i (poly.r R') := by
            conv_lhs =>
              rw [poly.cut_eq_span hR'C, poly.cut_eq_span hAC,
                poly.span_sdiff_left (poly.r_bounds hR'C).2 (poly.r_bounds hAC).2
                  (by omega) (by omega) (by omega), hrA]
          rw [hR'sA_span] at hR'sA
          exact ⟨poly.r R', hrR'_ge, (poly.r_bounds hR'C).2, poly.isNearMinCut_mono (by linarith) hR'sA⟩
        · -- Subcase 2b(ii): l(R') ≤ l(A); pick L ∈ ℒ crossing R and R'
          obtain ⟨L, hL_L, hLR, hLR'⟩ := poly.lemma_4_12_right hR'par
          have hLC : L ∈ poly.C := poly.leftHierarchy_subset hL_L
          have hLR_arc : poly.l L < poly.l R ∧ poly.l R < poly.r L ∧ poly.r L < poly.r R := by
            rcases (P.crosses_iff_crossesOnLeft_or_right
              (poly.mem_isOptInterval hLC) (poly.mem_isOptInterval hRC)).mp hLR with hL' | hR'
            · exact (poly.crossesOnLeft_iff_arc hLC hRC).mp hL'
            · exact absurd ⟨L, poly.mem_isZNearMinCut hLC, hR'⟩ (poly.mem_rightHierarchy.mp hR_R).2
          have hLR'_arc : poly.l L < poly.l R' ∧ poly.l R' < poly.r L ∧ poly.r L < poly.r R' := by
            rcases (P.crosses_iff_crossesOnLeft_or_right
              (poly.mem_isOptInterval hLC) (poly.mem_isOptInterval hR'C)).mp hLR' with hL' | hR'
            · exact (poly.crossesOnLeft_iff_arc hLC hR'C).mp hL'
            · exact absurd ⟨L, poly.mem_isZNearMinCut hLC, hR'⟩ (poly.mem_rightHierarchy.mp hR'_R).2
          have hrL_eq : poly.r L = i := by
            have hnc := poly.not_crosses_of_mem_leftHierarchy hL_L hA_L
            by_contra hne
            exact hnc ((poly.crosses_iff_arc hLC hAC (by omega)).mpr (by omega))
          have hR'sL := (lemma_2_5 P.graphX (poly.mem_u₀_not_mem hLC) (poly.mem_v₀_not_mem hLC)
            (poly.mem_u₀_not_mem hR'C) (poly.mem_v₀_not_mem hR'C) hLR'
            (poly.mem_isNearMinCut_x hLC) (poly.mem_isNearMinCut_x hR'C)).2.2.2
          have hR'sL_span : R' \ L = poly.span i (poly.r R') := by
            conv_lhs =>
              rw [poly.cut_eq_span hR'C, poly.cut_eq_span hLC,
                poly.span_sdiff_left (poly.r_bounds hR'C).2 (poly.r_bounds hLC).2
                  (by omega) (by omega) (by omega), hrL_eq]
          rw [hR'sL_span] at hR'sL
          exact ⟨poly.r R', hrR'_ge, (poly.r_bounds hR'C).2, poly.isNearMinCut_mono (by linarith) hR'sL⟩
    · -- Case 1 (mirror): A ∈ ℛ
      obtain ⟨R, hRpar, _⟩ := poly.exists_unique_strictRightParent hA_R (by omega)
      have hR_R : R ∈ poly.rightHierarchy := hRpar.1.1.1
      have hRC : R ∈ poly.C := poly.rightHierarchy_subset hR_R
      have hAR_arc := (poly.subset_iff_arc hAC hRC).mp hRpar.1.1.2.2.subset
      have hrR_gt : i < poly.r R := by have := hRpar.1.2; omega
      obtain ⟨L, hL_L, hLA, hLR⟩ := poly.lemma_4_12_right hRpar
      have hLC : L ∈ poly.C := poly.leftHierarchy_subset hL_L
      have hLA_arc : poly.l L < poly.l A ∧ poly.l A < poly.r L ∧ poly.r L < poly.r A := by
        rcases (P.crosses_iff_crossesOnLeft_or_right
          (poly.mem_isOptInterval hLC) (poly.mem_isOptInterval hAC)).mp hLA with hL' | hR'
        · exact (poly.crossesOnLeft_iff_arc hLC hAC).mp hL'
        · exact absurd ⟨L, poly.mem_isZNearMinCut hLC, hR'⟩ (poly.mem_rightHierarchy.mp hA_R).2
      have hLR_arc : poly.l L < poly.l R ∧ poly.l R < poly.r L ∧ poly.r L < poly.r R := by
        rcases (P.crosses_iff_crossesOnLeft_or_right
          (poly.mem_isOptInterval hLC) (poly.mem_isOptInterval hRC)).mp hLR with hL' | hR'
        · exact (poly.crossesOnLeft_iff_arc hLC hRC).mp hL'
        · exact absurd ⟨L, poly.mem_isZNearMinCut hLC, hR'⟩ (poly.mem_rightHierarchy.mp hR_R).2
      by_cases hrR_ge : i + 2 ≤ poly.r R
      · -- Subcase 1a: r(R) ≥ i + 2; take R \ (A ∪ L)
        have hAL_nmc : IsNearMinCut P.E P.x (4 * η) (A ∪ L) := by
          have h := (lemma_2_5 P.graphX (poly.mem_u₀_not_mem hAC) (poly.mem_v₀_not_mem hAC)
            (poly.mem_u₀_not_mem hLC) (poly.mem_v₀_not_mem hLC) hLA.symm
            (poly.mem_isNearMinCut_x hAC) (poly.mem_isNearMinCut_x hLC)).2.1
          exact poly.isNearMinCut_mono (by linarith) h
        have hAL_span : A ∪ L = poly.span (poly.l L) i := by
          conv_lhs => rw [poly.cut_eq_span hAC, poly.cut_eq_span hLC, poly.span_union (by omega) (by omega)]
          have h1 : min (poly.l A) (poly.l L) = poly.l L := by omega
          have h2 : max (poly.r A) (poly.r L) = i := by omega
          rw [h1, h2]
        have hcross_AL_R : Crosses (A ∪ L) R := by
          rw [hAL_span, poly.cut_eq_span hRC]
          exact poly.span_crosses (poly.l_bounds hLC).1 (by omega) (poly.r_bounds hRC).2
            (by omega) (by omega) hrR_gt
        have hRsAL := (lemma_2_5 P.graphX
          (fun h => (mem_union.mp h).elim (poly.mem_u₀_not_mem hAC) (poly.mem_u₀_not_mem hLC))
          (fun h => (mem_union.mp h).elim (poly.mem_v₀_not_mem hAC) (poly.mem_v₀_not_mem hLC))
          (poly.mem_u₀_not_mem hRC) (poly.mem_v₀_not_mem hRC)
          hcross_AL_R hAL_nmc (poly.mem_isNearMinCut_x hRC)).2.2.2
        have hRsAL_span : R \ (A ∪ L) = poly.span i (poly.r R) := by
          conv_lhs =>
            rw [poly.cut_eq_span hRC, hAL_span,
              poly.span_sdiff_left (poly.r_bounds hRC).2 (by omega)
                (by omega) (by omega) (by omega)]
        rw [hRsAL_span] at hRsAL
        exact ⟨poly.r R, hrR_ge, (poly.r_bounds hRC).2, poly.isNearMinCut_mono (by linarith) hRsAL⟩
      · -- Subcase 1b: r(R) = i + 1; take strict parent R' of R and L* = max(L, L')
        have hrR_eq : poly.r R = i + 1 := by omega
        obtain ⟨R', hR'par, _⟩ := poly.exists_unique_strictRightParent hR_R (by omega)
        have hR'_R : R' ∈ poly.rightHierarchy := hR'par.1.1.1
        have hR'C : R' ∈ poly.C := poly.rightHierarchy_subset hR'_R
        have hRR'_arc := (poly.subset_iff_arc hRC hR'C).mp hR'par.1.1.2.2.subset
        have hrR'_ge : i + 2 ≤ poly.r R' := by have := hR'par.1.2; omega
        obtain ⟨L', hL'_L, hL'R, hL'R'⟩ := poly.lemma_4_12_right hR'par
        have hL'C : L' ∈ poly.C := poly.leftHierarchy_subset hL'_L
        have hL'R_arc : poly.l L' < poly.l R ∧ poly.l R < poly.r L' ∧ poly.r L' < poly.r R := by
          rcases (P.crosses_iff_crossesOnLeft_or_right
            (poly.mem_isOptInterval hL'C) (poly.mem_isOptInterval hRC)).mp hL'R with hL' | hR'
          · exact (poly.crossesOnLeft_iff_arc hL'C hRC).mp hL'
          · exact absurd ⟨L', poly.mem_isZNearMinCut hL'C, hR'⟩ (poly.mem_rightHierarchy.mp hR_R).2
        have hL'R'_arc : poly.l L' < poly.l R' ∧ poly.l R' < poly.r L' ∧ poly.r L' < poly.r R' := by
          rcases (P.crosses_iff_crossesOnLeft_or_right
            (poly.mem_isOptInterval hL'C) (poly.mem_isOptInterval hR'C)).mp hL'R' with hL' | hR'
          · exact (poly.crossesOnLeft_iff_arc hL'C hR'C).mp hL'
          · exact absurd ⟨L', poly.mem_isZNearMinCut hL'C, hR'⟩ (poly.mem_rightHierarchy.mp hR'_R).2
        have hnotDisj : ¬ Disjoint L L' := by
          rw [poly.disjoint_iff_arc hLC hL'C]
          omega
        have hLstar : ∃ Lstar ∈ poly.C, poly.l Lstar < poly.l R' ∧ poly.l A < poly.r Lstar ∧
            poly.r Lstar < poly.r R := by
          rcases poly.laminar_leftHierarchy hL_L hL'_L with hsub | hsub | hdisj
          · have harc := (poly.subset_iff_arc hLC hL'C).mp hsub
            exact ⟨L', hL'C, hL'R'_arc.1, by omega, hL'R_arc.2.2⟩
          · have harc := (poly.subset_iff_arc hL'C hLC).mp hsub
            exact ⟨L, hLC, by omega, hLA_arc.2.1, hLR_arc.2.2⟩
          · exact absurd hdisj hnotDisj
        obtain ⟨Lstar, hLsC, hlLs_lt, hrLs_gt, hrLs_lt⟩ := hLstar
        have hALs_nmc : IsNearMinCut P.E P.x (4 * η) (A ∪ Lstar) := by
          by_cases hreq : poly.r Lstar = i
          · have hA_sub : A ⊆ Lstar :=
              (poly.subset_iff_arc hAC hLsC).mpr ⟨by omega, by omega⟩
            rw [union_eq_right.mpr hA_sub]
            exact poly.isNearMinCut_mono (by linarith) (poly.mem_isNearMinCut_x hLsC)
          · have hcross_LsA : Crosses Lstar A :=
              (poly.crosses_iff_arc hLsC hAC (by omega)).mpr (by omega)
            have h := (lemma_2_5 P.graphX (poly.mem_u₀_not_mem hLsC) (poly.mem_v₀_not_mem hLsC)
              (poly.mem_u₀_not_mem hAC) (poly.mem_v₀_not_mem hAC) hcross_LsA
              (poly.mem_isNearMinCut_x hLsC) (poly.mem_isNearMinCut_x hAC)).2.1
            rw [union_comm] at h
            exact poly.isNearMinCut_mono (by linarith) h
        have hALs_span : A ∪ Lstar = poly.span (poly.l Lstar) i := by
          conv_lhs => rw [poly.cut_eq_span hAC, poly.cut_eq_span hLsC, poly.span_union (by omega) (by omega)]
          have h1 : min (poly.l A) (poly.l Lstar) = poly.l Lstar := by omega
          have h2 : max (poly.r A) (poly.r Lstar) = i := by omega
          rw [h1, h2]
        have hcross_ALs_R' : Crosses (A ∪ Lstar) R' := by
          rw [hALs_span, poly.cut_eq_span hR'C]
          exact poly.span_crosses (poly.l_bounds hLsC).1 (by omega) (poly.r_bounds hR'C).2
            hlLs_lt (by omega) (by omega)
        have hR's := (lemma_2_5 P.graphX
          (fun h => (mem_union.mp h).elim (poly.mem_u₀_not_mem hAC) (poly.mem_u₀_not_mem hLsC))
          (fun h => (mem_union.mp h).elim (poly.mem_v₀_not_mem hAC) (poly.mem_v₀_not_mem hLsC))
          (poly.mem_u₀_not_mem hR'C) (poly.mem_v₀_not_mem hR'C)
          hcross_ALs_R' hALs_nmc (poly.mem_isNearMinCut_x hR'C)).2.2.2
        have hR's_span : R' \ (A ∪ Lstar) = poly.span i (poly.r R') := by
          conv_lhs =>
            rw [poly.cut_eq_span hR'C, hALs_span,
              poly.span_sdiff_left (poly.r_bounds hR'C).2 (by omega)
                (by omega) (by omega) (by omega)]
        rw [hR's_span] at hR's
        exact ⟨poly.r R', hrR'_ge, (poly.r_bounds hR'C).2, poly.isNearMinCut_mono (by linarith) hR's⟩

/-- **Lemma 4.18** (`lem:polygonedgesarebig`, Section 4.3).
For any pair of adjacent non-root atoms `a_i, a_{i+1}` (`1 ≤ i ≤ m - 2`),
`x(δ(a_i ∪ a_{i+1})) ≤ 2 + 12η` and `x(E(a_i, a_{i+1})) ≥ 1 - 6η`.

Departure from the paper: in Case 1 (`polygons.tex:730–732`), the paper claims without loss of
generality that `R'` (crossing `L, L'`) is an ancestor of `R` (crossing `A, L`) and then takes
`L' \ (A ∪ R)`. Because `R` and `R'` are not symmetric (`R` need not cross `L'`, and `R'` need
not contain `R`), we instead let `R*` be the larger of `R` and `R'` under Fact 4.11
(`R, R' ⊆ R*`) and take `L' \ (A ∪ R*)`. See `corrections/paper.md`, "Lemma 4.18, the choice of
`R` and `R'` in Case 1". We also handle the degenerate cases `j = i` or `j' = i + 2` where the
two subclaim intervals do not cross because one already equals `a_i ∪ a_{i+1}`. -/
theorem lemma_4_18 {i : ℕ} (hi1 : 1 ≤ i) (him : i ≤ poly.m - 2) :
    ∑ e ∈ cut P.E (poly.atom i ∪ poly.atom (i + 1)), P.x e ≤ 2 + 12 * η ∧
    1 - 6 * η ≤ ∑ e ∈ edgesBetween P.E (poly.atom i) (poly.atom (i + 1)), P.x e := by
  have hm := poly.four_le_m
  have hη0 := poly.η_nonneg
  obtain ⟨j, hj1, hji, hX⟩ := poly.lemma_4_18_left_subclaim hi1 him
  obtain ⟨j', hj'1, hj'm, hY⟩ := poly.lemma_4_18_right_subclaim hi1 him
  have hcut : ∑ e ∈ cut P.E (poly.atom i ∪ poly.atom (i + 1)), P.x e ≤ 2 + 12 * η := by
    rw [← poly.span_pair i]
    by_cases hji_eq : j = i
    · rw [hji_eq] at hX
      exact poly.isNearMinCut_mono (by linarith) hX
    · by_cases hj'_eq : j' = i + 2
      · rw [hj'_eq] at hY
        exact poly.isNearMinCut_mono (by linarith) hY
      · have hcross : Crosses (poly.span j (i + 2)) (poly.span i j') :=
          poly.span_crosses hj1 (by omega) hj'm (by omega) (by omega) (by omega)
        have hinter := (lemma_2_5 P.graphX
          (poly.span_u₀_not_mem hj1 (by omega)) (poly.span_v₀_not_mem hj1 (by omega))
          (poly.span_u₀_not_mem hi1 hj'm) (poly.span_v₀_not_mem hi1 hj'm)
          hcross hX hY).1
        rw [poly.span_inter (by omega) hj'm] at hinter
        have hmax : max j i = i := by omega
        have hmin : min (i + 2) j' = i + 2 := by omega
        rw [hmax, hmin] at hinter
        unfold IsNearMinCut at hinter
        change ∑ e ∈ cut P.E (poly.span i (i + 2)), P.x e ≤ 2 + (6 * η + 6 * η) at hinter
        linarith
  refine ⟨hcut, ?_⟩
  have hdisj : Disjoint (poly.atom i) (poly.atom (i + 1)) :=
    poly.atom_disjoint (by omega) (by omega) (by omega)
  have hid := sum_cut_add_of_disjoint P.E P.x hdisj
  have h2i : 2 ≤ ∑ e ∈ cut P.E (poly.atom i), P.x e :=
    P.graphX.two_le_cut' (poly.atom_nonempty (by omega))
      (poly.u₀_not_mem_atom hi1 (by omega)) (poly.v₀_not_mem_atom hi1 (by omega))
  have h2i1 : 2 ≤ ∑ e ∈ cut P.E (poly.atom (i + 1)), P.x e :=
    P.graphX.two_le_cut' (poly.atom_nonempty (by omega))
      (poly.u₀_not_mem_atom (by omega) (by omega)) (poly.v₀_not_mem_atom (by omega) (by omega))
  linarith

end -- public section

end MetricTSP.Polygon
