module

public import MetricTSP.Polygons.Defs

import MetricTSP.Cuts.Basic

/-!
# Combinatorial structure of the left and right hierarchies (Section 4.3, Fact 4.11 – Corollary 4.15)

Formalization of the hierarchy lemmas in Section 4.3 (`polygons.tex`, lines 599–675):

* `fact_4_11` (`lem:same-hieararchy-no-cross`): two distinct cuts in the same hierarchy (`ℒ` or
  `ℛ`) that are not ancestors of each other are disjoint; hence `ℒ` and `ℛ` are laminar families.
* `lemma_4_12` (`lem:ABcommoncross`): if `B` is the strict parent of `A` in `ℛ` (resp. `ℒ`),
  there exists `C ∈ ℒ` (resp. `C ∈ ℛ`) crossing both `A` and `B`.
* `lemma_4_13` (`lem:ABcommonancestor`): any two disjoint cuts in `ℛ` (resp. `ℒ`) have a common
  ancestor in `ℛ` (resp. `ℒ`); consequently each of `ℒ` and `ℛ` has a unique maximal cut with no
  ancestors (`exists_unique_max_leftHierarchy`, `exists_unique_max_rightHierarchy`).
* `lemma_4_14` (`lem:strictparentexists`): if `A ∈ ℛ` has `r(A) < m` (resp. `A ∈ ℒ` has
  `ℓ(A) > 1`), then `A` has a strict ancestor (and hence a unique strict parent).
* `corollary_4_15` (`cor:leftmostrightmostancestor`): if `A ∈ 𝒞` has no strict ancestor, then
  `r(A) = m` when `A ∈ ℛ` and `ℓ(A) = 1` when `A ∈ ℒ`.
-/

public section

namespace MetricTSP.Polygon

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V] {P : PolygonSetting V} {η : ℝ}
variable (poly : Polygon P η)

/-! ### Fact 4.11: Laminarity of `ℒ` and `ℛ` -/

theorem not_crosses_of_mem_leftHierarchy {A B : Finset V}
    (hA : A ∈ poly.leftHierarchy) (hB : B ∈ poly.leftHierarchy) : ¬ Crosses A B := by
  intro hcross
  have hAC := poly.leftHierarchy_subset hA
  have hBC := poly.leftHierarchy_subset hB
  rcases (P.crosses_iff_crossesOnLeft_or_right
    (poly.mem_isOptInterval hAC) (poly.mem_isOptInterval hBC)).mp hcross with hL | hR
  · exact (poly.mem_leftHierarchy.mp hB).2 ⟨A, poly.mem_isZNearMinCut hAC, hL⟩
  · exact (poly.mem_leftHierarchy.mp hA).2
      ⟨B, poly.mem_isZNearMinCut hBC, P.crossesOnRight_iff_crossesOnLeft_symm.mp hR⟩

theorem not_crosses_of_mem_rightHierarchy {A B : Finset V}
    (hA : A ∈ poly.rightHierarchy) (hB : B ∈ poly.rightHierarchy) : ¬ Crosses A B := by
  intro hcross
  have hAC := poly.rightHierarchy_subset hA
  have hBC := poly.rightHierarchy_subset hB
  rcases (P.crosses_iff_crossesOnLeft_or_right
    (poly.mem_isOptInterval hAC) (poly.mem_isOptInterval hBC)).mp hcross with hL | hR
  · exact (poly.mem_rightHierarchy.mp hA).2
      ⟨B, poly.mem_isZNearMinCut hBC, P.crossesOnRight_iff_crossesOnLeft_symm.mpr hL⟩
  · exact (poly.mem_rightHierarchy.mp hB).2 ⟨A, poly.mem_isZNearMinCut hAC, hR⟩

theorem laminar_of_not_crosses {A B : Finset V} (hA : A ∈ poly.C) (hB : B ∈ poly.C)
    (hnc : ¬ Crosses A B) :
    A ⊆ B ∨ B ⊆ A ∨ Disjoint A B := by
  rw [poly.subset_iff_arc hA hB, poly.subset_iff_arc hB hA, poly.disjoint_iff_arc hA hB]
  by_contra h
  push Not at h
  rcases h with ⟨h1, h2, h3, h4⟩
  have hlrA := poly.l_lt_r hA
  have hlrB := poly.l_lt_r hB
  rcases le_or_gt (poly.l A) (poly.l B) with hle | hgt
  · exact hnc ((poly.crosses_iff_arc hA hB hle).mpr (by omega))
  · exact hnc (((poly.crosses_iff_arc hB hA (le_of_lt hgt)).mpr (by omega)).symm)

theorem laminar_leftHierarchy {A B : Finset V}
    (hA : A ∈ poly.leftHierarchy) (hB : B ∈ poly.leftHierarchy) :
    A ⊆ B ∨ B ⊆ A ∨ Disjoint A B :=
  poly.laminar_of_not_crosses (poly.leftHierarchy_subset hA) (poly.leftHierarchy_subset hB)
    (poly.not_crosses_of_mem_leftHierarchy hA hB)

theorem laminar_rightHierarchy {A B : Finset V}
    (hA : A ∈ poly.rightHierarchy) (hB : B ∈ poly.rightHierarchy) :
    A ⊆ B ∨ B ⊆ A ∨ Disjoint A B :=
  poly.laminar_of_not_crosses (poly.rightHierarchy_subset hA) (poly.rightHierarchy_subset hB)
    (poly.not_crosses_of_mem_rightHierarchy hA hB)

/-- **Fact 4.11** (`lem:same-hieararchy-no-cross`, Section 4.3, left hierarchy). -/
theorem fact_4_11_left {A B : Finset V}
    (hA : A ∈ poly.leftHierarchy) (hB : B ∈ poly.leftHierarchy) (hne : A ≠ B)
    (hnAB : ¬ poly.IsLeftAncestor A B) (hnBA : ¬ poly.IsLeftAncestor B A) :
    A ∩ B = ∅ := by
  rcases poly.laminar_leftHierarchy hA hB with hsub | hsub | hdisj
  · exact absurd ⟨hB, hA, Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hne⟩⟩ hnBA
  · exact absurd ⟨hA, hB, Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hne.symm⟩⟩ hnAB
  · exact disjoint_iff_inter_eq_empty.mp hdisj

/-- **Fact 4.11** (`lem:same-hieararchy-no-cross`, Section 4.3, right hierarchy). -/
theorem fact_4_11_right {A B : Finset V}
    (hA : A ∈ poly.rightHierarchy) (hB : B ∈ poly.rightHierarchy) (hne : A ≠ B)
    (hnAB : ¬ poly.IsRightAncestor A B) (hnBA : ¬ poly.IsRightAncestor B A) :
    A ∩ B = ∅ := by
  rcases poly.laminar_rightHierarchy hA hB with hsub | hsub | hdisj
  · exact absurd ⟨hB, hA, Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hne⟩⟩ hnBA
  · exact absurd ⟨hA, hB, Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hne.symm⟩⟩ hnAB
  · exact disjoint_iff_inter_eq_empty.mp hdisj

/-- **Fact 4.11** (`lem:same-hieararchy-no-cross`, Section 4.3).
If two distinct cuts `A, B` lie in the same hierarchy (`ℒ` or `ℛ`) and neither is an ancestor of
the other, then `A ∩ B = ∅`. -/
theorem fact_4_11 {A B : Finset V} (hne : A ≠ B)
    (hsame : (A ∈ poly.leftHierarchy ∧ B ∈ poly.leftHierarchy ∧
        ¬ poly.IsLeftAncestor A B ∧ ¬ poly.IsLeftAncestor B A) ∨
      (A ∈ poly.rightHierarchy ∧ B ∈ poly.rightHierarchy ∧
        ¬ poly.IsRightAncestor A B ∧ ¬ poly.IsRightAncestor B A)) :
    A ∩ B = ∅ := by
  rcases hsame with ⟨hA, hB, h1, h2⟩ | ⟨hA, hB, h1, h2⟩
  · exact poly.fact_4_11_left hA hB hne h1 h2
  · exact poly.fact_4_11_right hA hB hne h1 h2

/-! ### Helper: shortening a crossing path -/

private theorem crossingPath_cons_drop {ℱ : Finset (Finset V)} {L : List (Finset V)}
    {A B : Finset V} (hL : IsCrossingPath ℱ L) (hhead : L.head? = some A)
    (hlast : L.getLast? = some B) {i : ℕ} (hi : i < L.length)
    (hcross : Crosses A (L[i]'hi)) :
    IsCrossingPath ℱ (A :: L.drop i) ∧ (A :: L.drop i).head? = some A ∧
      (A :: L.drop i).getLast? = some B := by
  have hdrop_ne : L.drop i ≠ [] := by
    intro h
    have := List.length_drop (i := i) (l := L)
    rw [h, List.length_nil] at this
    omega
  have hdrop_head : (L.drop i).head? = some (L[i]'hi) := by
    rw [List.head?_drop, List.getElem?_eq_getElem hi]
  have hdrop_chain : (L.drop i).IsChain Crosses := hL.2.2.drop i
  have hA_mem : A ∈ ℱ := by
    have := hL.head_eq hhead
    rw [← this]
    exact hL.2.1 _ (List.getElem_mem _)
  refine ⟨⟨List.cons_ne_nil _ _, ?_, ?_⟩, rfl, ?_⟩
  · intro X hX
    rcases List.mem_cons.mp hX with rfl | hX'
    · exact hA_mem
    · exact hL.2.1 X (List.mem_of_mem_drop hX')
  · cases hd : L.drop i with
    | nil => exact absurd hd hdrop_ne
    | cons x xs =>
      rw [hd] at hdrop_head hdrop_chain
      simp only [List.head?_cons, Option.some.injEq] at hdrop_head
      subst hdrop_head
      exact List.isChain_cons_cons.mpr ⟨hcross, hdrop_chain⟩
  · rw [List.getLast?_cons_of_ne_nil hdrop_ne, List.getLast?_eq_some_getLast hdrop_ne]
    rw [List.getLast?_eq_some_getLast hL.1] at hlast
    rw [List.getLast_drop]
    exact hlast

private theorem exists_shortest_crossingPath {A B : Finset V} (hA : A ∈ poly.C) (hB : B ∈ poly.C) :
    ∃ L, IsCrossingPath poly.C L ∧ L.head? = some A ∧ L.getLast? = some B ∧
      ∀ L', IsCrossingPath poly.C L' → L'.head? = some A → L'.getLast? = some B →
        L.length ≤ L'.length := by
  classical
  have hex : ∃ n : ℕ, ∃ L, IsCrossingPath poly.C L ∧ L.head? = some A ∧ L.getLast? = some B ∧
      L.length = n := by
    obtain ⟨L, hL, hh, hl⟩ := poly.isComp.2.2.1 A hA B hB
    exact ⟨L.length, L, hL, hh, hl, rfl⟩
  obtain ⟨L, hL, hh, hl, hlen⟩ := Nat.find_spec hex
  refine ⟨L, hL, hh, hl, fun L' hL' hh' hl' => ?_⟩
  rw [hlen]
  exact Nat.find_min' hex ⟨L', hL', hh', hl', rfl⟩

/-! ### Lemma 4.12: Common crossing cut for a cut and its strict parent -/

/-- **Lemma 4.12** (`lem:ABcommoncross`, right hierarchy).
For `A, B ∈ ℛ` where `B` is the strict parent of `A`, there exists `C ∈ ℒ` crossing both `A`
and `B`. -/
theorem lemma_4_12_right {A B : Finset V} (hpar : poly.IsStrictRightParent B A) :
    ∃ C ∈ poly.leftHierarchy, Crosses C A ∧ Crosses C B := by
  have hB_R : B ∈ poly.rightHierarchy := hpar.1.1.1
  have hA_R : A ∈ poly.rightHierarchy := hpar.1.1.2.1
  have hAB_ss : A ⊂ B := hpar.1.1.2.2
  have hAB_r_ne : poly.r B ≠ poly.r A := hpar.1.2
  have hAC : A ∈ poly.C := poly.rightHierarchy_subset hA_R
  have hBC : B ∈ poly.C := poly.rightHierarchy_subset hB_R
  have hAB_arc := (poly.subset_iff_arc hAC hBC).mp hAB_ss.subset
  have hrA_lt_rB : poly.r A < poly.r B := by omega
  obtain ⟨L, hL, hhead, hlast, hmin⟩ := poly.exists_shortest_crossingPath hAC hBC
  have hlen3 : 3 ≤ L.length := by
    have hpos : 0 < L.length := List.length_pos_of_ne_nil hL.1
    by_contra hlt
    have hcases : L.length = 1 ∨ L.length = 2 := by omega
    rcases hcases with h1 | h2
    · have h0 := hL.head_eq hhead
      have hl := hL.last_eq hlast
      have hEq : A = B := by rw [← h0, ← hl]; congr 1; omega
      exact hAB_ss.ne hEq
    · have hcross := hL.getElem_crosses (i := 0) (by omega)
      have h0 : L[0]'(by omega) = A := hL.head_eq hhead
      have h1' : L[1]'(by omega) = B := by convert hL.last_eq hlast using 2; omega
      rw [h0, h1'] at hcross
      exact poly.not_crosses_of_mem_rightHierarchy hA_R hB_R hcross
  let C₁ := L[1]'(by omega)
  have hC₁C : C₁ ∈ poly.C := hL.2.1 _ (List.getElem_mem _)
  have hC₁_cross_A : Crosses C₁ A := by
    have h01 := hL.getElem_crosses (i := 0) (by omega)
    rw [hL.head_eq hhead] at h01
    exact h01.symm
  have hC₁_left_A : P.CrossesOnLeft C₁ A := by
    rcases (P.crosses_iff_crossesOnLeft_or_right
      (poly.mem_isOptInterval hC₁C) (poly.mem_isOptInterval hAC)).mp hC₁_cross_A with hL' | hR'
    · exact hL'
    · exact absurd ⟨C₁, poly.mem_isZNearMinCut hC₁C, hR'⟩ (poly.mem_rightHierarchy.mp hA_R).2
  have hC₁_L : C₁ ∈ poly.leftHierarchy :=
    (poly.mem_leftHierarchy_iff_crossedOnRight hC₁C).mpr
      ⟨A, poly.mem_isZNearMinCut hAC, P.crossesOnRight_iff_crossesOnLeft_symm.mpr hC₁_left_A⟩
  have hC₁A_arc : poly.l C₁ < poly.l A ∧ poly.l A < poly.r C₁ ∧ poly.r C₁ < poly.r A :=
    (poly.crossesOnLeft_iff_arc hC₁C hAC).mp hC₁_left_A
  -- Find the first index i with an endpoint outside I = [l(C₁), r(A)]
  have hex : ∃ idx : ℕ, ∃ hidx : idx < L.length,
      ¬ (poly.l C₁ ≤ poly.l (L[idx]'hidx) ∧ poly.r (L[idx]'hidx) ≤ poly.r A) := by
    refine ⟨L.length - 1, by omega, ?_⟩
    rw [hL.last_eq hlast]
    omega
  let i := Nat.find hex
  obtain ⟨hi_lt, hi_out⟩ := Nat.find_spec hex
  have hi_ge2 : 2 ≤ i := by
    by_contra hlt
    have hcases : i = 0 ∨ i = 1 := by omega
    rcases hcases with hi0 | hi1
    · have hEq : L[i]'hi_lt = A := by convert hL.head_eq hhead using 2
      rw [hEq] at hi_out
      exact hi_out ⟨le_of_lt hC₁A_arc.1, le_refl _⟩
    · have hEq : L[i]'hi_lt = C₁ := by congr 1
      rw [hEq] at hi_out
      exact hi_out ⟨le_refl _, le_of_lt hC₁A_arc.2.2⟩
  have hprev_lt : i - 1 < L.length := by omega
  have hprev_in : poly.l C₁ ≤ poly.l (L[i - 1]'hprev_lt) ∧
      poly.r (L[i - 1]'hprev_lt) ≤ poly.r A := by
    have hm := Nat.find_min hex (m := i - 1) (by omega)
    push Not at hm
    exact hm hprev_lt
  let Cprev := L[i - 1]'hprev_lt
  let Ci := L[i]'hi_lt
  have hprev_in' : poly.l C₁ ≤ poly.l Cprev ∧ poly.r Cprev ≤ poly.r A := hprev_in
  have hCprevC : Cprev ∈ poly.C := hL.2.1 _ (List.getElem_mem _)
  have hCiC : Ci ∈ poly.C := hL.2.1 _ (List.getElem_mem _)
  have hcross_prev : Crosses Cprev Ci := by
    convert hL.getElem_crosses (i := i - 1) (by omega) using 2
    omega
  have hi_out' : ¬ (poly.l C₁ ≤ poly.l Ci ∧ poly.r Ci ≤ poly.r A) := hi_out
  rcases (P.crosses_iff_crossesOnLeft_or_right
    (poly.mem_isOptInterval hCprevC) (poly.mem_isOptInterval hCiC)).mp hcross_prev with hL' | hR'
  · -- Case 1: Cprev crosses Ci on the left, so r(Ci) > r(A) and Ci ∈ ℛ
    have hcr := (poly.crossesOnLeft_iff_arc hCprevC hCiC).mp hL'
    have hrCi_gt : poly.r A < poly.r Ci := by omega
    have hCi_R : Ci ∈ poly.rightHierarchy :=
      (poly.mem_rightHierarchy_iff_crossedOnLeft hCiC).mpr ⟨Cprev, poly.mem_isZNearMinCut hCprevC, hL'⟩
    have hnc := poly.not_crosses_of_mem_rightHierarchy hA_R hCi_R
    have hlCi_le : poly.l Ci ≤ poly.l A := by
      by_contra hgt
      exact hnc ((poly.crosses_iff_arc hAC hCiC (by omega)).mpr (by omega))
    have hCi_strict : poly.IsStrictRightAncestor Ci A := by
      refine ⟨⟨hCi_R, hA_R, Finset.ssubset_iff_subset_ne.mpr ⟨(poly.subset_iff_arc hAC hCiC).mpr ⟨hlCi_le, le_of_lt hrCi_gt⟩, ?_⟩⟩, by omega⟩
      intro hEq
      rw [hEq] at hrCi_gt
      exact lt_irrefl _ hrCi_gt
    have hB_sub_Ci : B ⊆ Ci := hpar.2 Ci hCi_strict
    have hB_arc := (poly.subset_iff_arc hBC hCiC).mp hB_sub_Ci
    refine ⟨C₁, hC₁_L, hC₁_cross_A, ?_⟩
    exact (poly.crosses_iff_arc hC₁C hBC (by omega)).mpr (by omega)
  · -- Case 2: Ci crosses Cprev on the left, so l(Ci) < l(C₁) and Ci ∈ ℒ, contradicting shortest path
    have hcr := (poly.crossesOnLeft_iff_arc hCiC hCprevC).mp
      (P.crossesOnRight_iff_crossesOnLeft_symm.mp hR')
    have hlCi_lt : poly.l Ci < poly.l C₁ := by omega
    have hCi_L : Ci ∈ poly.leftHierarchy :=
      (poly.mem_leftHierarchy_iff_crossedOnRight hCiC).mpr ⟨Cprev, poly.mem_isZNearMinCut hCprevC, hR'⟩
    have hnc := poly.not_crosses_of_mem_leftHierarchy hCi_L hC₁_L
    have hrC₁_le : poly.r C₁ ≤ poly.r Ci := by
      by_contra hlt
      exact hnc ((poly.crosses_iff_arc hCiC hC₁C (le_of_lt hlCi_lt)).mpr (by omega))
    have hCi_cross_A : Crosses A Ci :=
      ((poly.crosses_iff_arc hCiC hAC (by omega)).mpr (by omega)).symm
    obtain ⟨hP', hh', hl'⟩ := crossingPath_cons_drop hL hhead hlast hi_lt hCi_cross_A
    have hle := hmin (A :: L.drop i) hP' hh' hl'
    simp only [List.length_cons, List.length_drop] at hle
    omega

/-- **Lemma 4.12** (`lem:ABcommoncross`, left hierarchy).
For `A, B ∈ ℒ` where `B` is the strict parent of `A`, there exists `C ∈ ℛ` crossing both `A`
and `B`. -/
theorem lemma_4_12_left {A B : Finset V} (hpar : poly.IsStrictLeftParent B A) :
    ∃ C ∈ poly.rightHierarchy, Crosses C A ∧ Crosses C B := by
  have hB_L : B ∈ poly.leftHierarchy := hpar.1.1.1
  have hA_L : A ∈ poly.leftHierarchy := hpar.1.1.2.1
  have hAB_ss : A ⊂ B := hpar.1.1.2.2
  have hAB_l_ne : poly.l B ≠ poly.l A := hpar.1.2
  have hAC : A ∈ poly.C := poly.leftHierarchy_subset hA_L
  have hBC : B ∈ poly.C := poly.leftHierarchy_subset hB_L
  have hAB_arc := (poly.subset_iff_arc hAC hBC).mp hAB_ss.subset
  have hlB_lt_lA : poly.l B < poly.l A := by omega
  obtain ⟨L, hL, hhead, hlast, hmin⟩ := poly.exists_shortest_crossingPath hAC hBC
  have hlen3 : 3 ≤ L.length := by
    have hpos : 0 < L.length := List.length_pos_of_ne_nil hL.1
    by_contra hlt
    have hcases : L.length = 1 ∨ L.length = 2 := by omega
    rcases hcases with h1 | h2
    · have h0 := hL.head_eq hhead
      have hl := hL.last_eq hlast
      have hEq : A = B := by rw [← h0, ← hl]; congr 1; omega
      exact hAB_ss.ne hEq
    · have hcross := hL.getElem_crosses (i := 0) (by omega)
      have h0 : L[0]'(by omega) = A := hL.head_eq hhead
      have h1' : L[1]'(by omega) = B := by convert hL.last_eq hlast using 2; omega
      rw [h0, h1'] at hcross
      exact poly.not_crosses_of_mem_leftHierarchy hA_L hB_L hcross
  let C₁ := L[1]'(by omega)
  have hC₁C : C₁ ∈ poly.C := hL.2.1 _ (List.getElem_mem _)
  have hC₁_cross_A : Crosses C₁ A := by
    have h01 := hL.getElem_crosses (i := 0) (by omega)
    rw [hL.head_eq hhead] at h01
    exact h01.symm
  have hC₁_right_A : P.CrossesOnRight C₁ A := by
    rcases (P.crosses_iff_crossesOnLeft_or_right
      (poly.mem_isOptInterval hC₁C) (poly.mem_isOptInterval hAC)).mp hC₁_cross_A with hL' | hR'
    · exact absurd ⟨C₁, poly.mem_isZNearMinCut hC₁C, hL'⟩ (poly.mem_leftHierarchy.mp hA_L).2
    · exact hR'
  have hC₁_R : C₁ ∈ poly.rightHierarchy :=
    (poly.mem_rightHierarchy_iff_crossedOnLeft hC₁C).mpr
      ⟨A, poly.mem_isZNearMinCut hAC, P.crossesOnRight_iff_crossesOnLeft_symm.mp hC₁_right_A⟩
  have hAC₁_arc : poly.l A < poly.l C₁ ∧ poly.l C₁ < poly.r A ∧ poly.r A < poly.r C₁ :=
    (poly.crossesOnLeft_iff_arc hAC hC₁C).mp (P.crossesOnRight_iff_crossesOnLeft_symm.mp hC₁_right_A)
  -- Find the first index i with an endpoint outside I = [l(A), r(C₁)]
  have hex : ∃ idx : ℕ, ∃ hidx : idx < L.length,
      ¬ (poly.l A ≤ poly.l (L[idx]'hidx) ∧ poly.r (L[idx]'hidx) ≤ poly.r C₁) := by
    refine ⟨L.length - 1, by omega, ?_⟩
    rw [hL.last_eq hlast]
    omega
  let i := Nat.find hex
  obtain ⟨hi_lt, hi_out⟩ := Nat.find_spec hex
  have hi_ge2 : 2 ≤ i := by
    by_contra hlt
    have hcases : i = 0 ∨ i = 1 := by omega
    rcases hcases with hi0 | hi1
    · have hEq : L[i]'hi_lt = A := by convert hL.head_eq hhead using 2
      rw [hEq] at hi_out
      exact hi_out ⟨le_refl _, le_of_lt hAC₁_arc.2.2⟩
    · have hEq : L[i]'hi_lt = C₁ := by congr 1
      rw [hEq] at hi_out
      exact hi_out ⟨le_of_lt hAC₁_arc.1, le_refl _⟩
  have hprev_lt : i - 1 < L.length := by omega
  have hprev_in : poly.l A ≤ poly.l (L[i - 1]'hprev_lt) ∧
      poly.r (L[i - 1]'hprev_lt) ≤ poly.r C₁ := by
    have hm := Nat.find_min hex (m := i - 1) (by omega)
    push Not at hm
    exact hm hprev_lt
  let Cprev := L[i - 1]'hprev_lt
  let Ci := L[i]'hi_lt
  have hprev_in' : poly.l A ≤ poly.l Cprev ∧ poly.r Cprev ≤ poly.r C₁ := hprev_in
  have hCprevC : Cprev ∈ poly.C := hL.2.1 _ (List.getElem_mem _)
  have hCiC : Ci ∈ poly.C := hL.2.1 _ (List.getElem_mem _)
  have hcross_prev : Crosses Cprev Ci := by
    convert hL.getElem_crosses (i := i - 1) (by omega) using 2
    omega
  have hi_out' : ¬ (poly.l A ≤ poly.l Ci ∧ poly.r Ci ≤ poly.r C₁) := hi_out
  rcases (P.crosses_iff_crossesOnLeft_or_right
    (poly.mem_isOptInterval hCprevC) (poly.mem_isOptInterval hCiC)).mp hcross_prev with hL' | hR'
  · -- Case 2 (mirror): Cprev crosses Ci on the left, so r(Ci) > r(C₁) and Ci ∈ ℛ, shorter path
    have hcr := (poly.crossesOnLeft_iff_arc hCprevC hCiC).mp hL'
    have hrCi_gt : poly.r C₁ < poly.r Ci := by omega
    have hCi_R : Ci ∈ poly.rightHierarchy :=
      (poly.mem_rightHierarchy_iff_crossedOnLeft hCiC).mpr ⟨Cprev, poly.mem_isZNearMinCut hCprevC, hL'⟩
    have hnc := poly.not_crosses_of_mem_rightHierarchy hC₁_R hCi_R
    have hlCi_le : poly.l Ci ≤ poly.l C₁ := by
      by_contra hgt
      exact hnc ((poly.crosses_iff_arc hC₁C hCiC (by omega)).mpr (by omega))
    have hCi_cross_A : Crosses A Ci :=
      (poly.crosses_iff_arc hAC hCiC (by omega)).mpr (by omega)
    obtain ⟨hP', hh', hl'⟩ := crossingPath_cons_drop hL hhead hlast hi_lt hCi_cross_A
    have hle := hmin (A :: L.drop i) hP' hh' hl'
    simp only [List.length_cons, List.length_drop] at hle
    omega
  · -- Case 1 (mirror): Ci crosses Cprev on the left, so l(Ci) < l(A) and Ci ∈ ℒ
    have hcr := (poly.crossesOnLeft_iff_arc hCiC hCprevC).mp
      (P.crossesOnRight_iff_crossesOnLeft_symm.mp hR')
    have hlCi_lt : poly.l Ci < poly.l A := by omega
    have hCi_L : Ci ∈ poly.leftHierarchy :=
      (poly.mem_leftHierarchy_iff_crossedOnRight hCiC).mpr ⟨Cprev, poly.mem_isZNearMinCut hCprevC, hR'⟩
    have hnc := poly.not_crosses_of_mem_leftHierarchy hCi_L hA_L
    have hrA_le : poly.r A ≤ poly.r Ci := by
      by_contra hlt
      exact hnc ((poly.crosses_iff_arc hCiC hAC (le_of_lt hlCi_lt)).mpr (by omega))
    have hCi_strict : poly.IsStrictLeftAncestor Ci A := by
      refine ⟨⟨hCi_L, hA_L, Finset.ssubset_iff_subset_ne.mpr ⟨(poly.subset_iff_arc hAC hCiC).mpr ⟨le_of_lt hlCi_lt, hrA_le⟩, ?_⟩⟩, by omega⟩
      intro hEq
      rw [hEq] at hlCi_lt
      exact lt_irrefl _ hlCi_lt
    have hB_sub_Ci : B ⊆ Ci := hpar.2 Ci hCi_strict
    have hB_arc := (poly.subset_iff_arc hBC hCiC).mp hB_sub_Ci
    refine ⟨C₁, hC₁_R, hC₁_cross_A, ?_⟩
    exact ((poly.crosses_iff_arc hBC hC₁C (by omega)).mpr (by omega)).symm

/-- **Lemma 4.12** (`lem:ABcommoncross`, Section 4.3).
Both the right-hierarchy and left-hierarchy cases. -/
theorem lemma_4_12 :
    (∀ A B, poly.IsStrictRightParent B A → ∃ C ∈ poly.leftHierarchy, Crosses C A ∧ Crosses C B) ∧
    (∀ A B, poly.IsStrictLeftParent B A → ∃ C ∈ poly.rightHierarchy, Crosses C A ∧ Crosses C B) :=
  ⟨fun _ _ h => poly.lemma_4_12_right h, fun _ _ h => poly.lemma_4_12_left h⟩

/-! ### Lemma 4.13: Common ancestors and unique maximal cuts -/

omit [Fintype V] in
private theorem exists_maximal_superset {ℱ : Finset (Finset V)} {A : Finset V} (hA : A ∈ ℱ) :
    ∃ C ∈ ℱ, A ⊆ C ∧ ∀ C' ∈ ℱ, ¬ C ⊂ C' := by
  let sups := ℱ.filter fun C => A ⊆ C
  have hne : sups.Nonempty := ⟨A, mem_filter.mpr ⟨hA, subset_refl A⟩⟩
  obtain ⟨C, hCmem, hCmax⟩ := sups.exists_max_image Finset.card hne
  have hCF : C ∈ ℱ := (mem_filter.mp hCmem).1
  have hAC : A ⊆ C := (mem_filter.mp hCmem).2
  refine ⟨C, hCF, hAC, fun C' hC' hss => ?_⟩
  have hC's : C' ∈ sups := mem_filter.mpr ⟨hC', hAC.trans hss.subset⟩
  have hle : C'.card ≤ C.card := hCmax C' hC's
  have hlt : C.card < C'.card := card_lt_card hss
  omega

/-- **Lemma 4.13** (`lem:ABcommonancestor`, right hierarchy).
For disjoint `A, B ∈ ℛ`, there exists `C ∈ ℛ` with `A ⊆ C` and `B ⊆ C`. -/
theorem lemma_4_13_right {A B : Finset V}
    (hA : A ∈ poly.rightHierarchy) (hB : B ∈ poly.rightHierarchy) (hdisj : Disjoint A B) :
    ∃ C ∈ poly.rightHierarchy, A ⊆ C ∧ B ⊆ C := by
  have hordered : ∀ X Y : Finset V, X ∈ poly.rightHierarchy → Y ∈ poly.rightHierarchy →
      Disjoint X Y → poly.r X ≤ poly.l Y → ∃ C ∈ poly.rightHierarchy, X ⊆ C ∧ Y ⊆ C := by
    intro X Y hX hY _ hXY
    obtain ⟨C, hC_R, hXC, hCmax⟩ := exists_maximal_superset hX
    have hXC_C := poly.rightHierarchy_subset hX
    have hYC_C := poly.rightHierarchy_subset hY
    have hCC := poly.rightHierarchy_subset hC_R
    rcases poly.laminar_rightHierarchy hC_R hY with hCY | hYC | hdisjCY
    · rcases eq_or_ssubset_of_subset hCY with rfl | hss
      · exact ⟨C, hC_R, hXC, subset_refl C⟩
      · exact absurd hss (hCmax Y hY)
    · exact ⟨C, hC_R, hXC, hYC⟩
    · -- Contradiction via a crossing path from C to Y
      exfalso
      have hXC_arc := (poly.subset_iff_arc hXC_C hCC).mp hXC
      have hlrX := poly.l_lt_r hXC_C
      have hlrY := poly.l_lt_r hYC_C
      have hrC_le_lY : poly.r C ≤ poly.l Y := by
        rcases (poly.disjoint_iff_arc hCC hYC_C).mp hdisjCY with h1 | h2
        · exact h1
        · omega
      obtain ⟨L, hL, hhead, hlast⟩ := poly.isComp.2.2.1 C hCC Y hYC_C
      have hex : ∃ idx : ℕ, ∃ hidx : idx < L.length, poly.r C < poly.r (L[idx]'hidx) := by
        refine ⟨L.length - 1, by have := List.length_pos_of_ne_nil hL.1; omega, ?_⟩
        rw [hL.last_eq hlast]
        omega
      let i := Nat.find hex
      obtain ⟨hi_lt, hi_gt⟩ := Nat.find_spec hex
      have hi_pos : 0 < i := by
        by_contra h0
        have hi0 : i = 0 := by omega
        have hEq : L[i]'hi_lt = C := by convert hL.head_eq hhead using 2
        rw [hEq] at hi_gt
        exact lt_irrefl _ hi_gt
      have hprev_lt : i - 1 < L.length := by omega
      have hprev_le : poly.r (L[i - 1]'hprev_lt) ≤ poly.r C := by
        have hm := Nat.find_min hex (m := i - 1) (by omega)
        push Not at hm
        exact hm hprev_lt
      let Cprev := L[i - 1]'hprev_lt
      let Ci := L[i]'hi_lt
      have hprev_le' : poly.r Cprev ≤ poly.r C := hprev_le
      have hCprevC : Cprev ∈ poly.C := hL.2.1 _ (List.getElem_mem _)
      have hCiC : Ci ∈ poly.C := hL.2.1 _ (List.getElem_mem _)
      have hcross : Crosses Cprev Ci := by
        convert hL.getElem_crosses (i := i - 1) (by omega) using 2
        omega
      have hi_gt' : poly.r C < poly.r Ci := hi_gt
      have hL' : P.CrossesOnLeft Cprev Ci := by
        rcases (P.crosses_iff_crossesOnLeft_or_right
          (poly.mem_isOptInterval hCprevC) (poly.mem_isOptInterval hCiC)).mp hcross with h1 | h2
        · exact h1
        · have := (poly.crossesOnLeft_iff_arc hCiC hCprevC).mp
            (P.crossesOnRight_iff_crossesOnLeft_symm.mp h2)
          omega
      have hcr := (poly.crossesOnLeft_iff_arc hCprevC hCiC).mp hL'
      have hCi_R : Ci ∈ poly.rightHierarchy :=
        (poly.mem_rightHierarchy_iff_crossedOnLeft hCiC).mpr
          ⟨Cprev, poly.mem_isZNearMinCut hCprevC, hL'⟩
      have hnc := poly.not_crosses_of_mem_rightHierarchy hC_R hCi_R
      have hlCi_le : poly.l Ci ≤ poly.l C := by
        by_contra hgt
        exact hnc ((poly.crosses_iff_arc hCC hCiC (by omega)).mpr (by omega))
      have hC_sub : C ⊆ Ci := (poly.subset_iff_arc hCC hCiC).mpr ⟨hlCi_le, le_of_lt hi_gt'⟩
      have hC_ne : C ≠ Ci := by intro h; rw [h] at hi_gt'; exact lt_irrefl _ hi_gt'
      exact hCmax Ci hCi_R (Finset.ssubset_iff_subset_ne.mpr ⟨hC_sub, hC_ne⟩)
  rcases (poly.disjoint_iff_arc (poly.rightHierarchy_subset hA) (poly.rightHierarchy_subset hB)).mp
      hdisj with h1 | h2
  · exact hordered A B hA hB hdisj h1
  · obtain ⟨C, hC, hBC, hAC⟩ := hordered B A hB hA hdisj.symm h2
    exact ⟨C, hC, hAC, hBC⟩

/-- **Lemma 4.13** (`lem:ABcommonancestor`, left hierarchy).
For disjoint `A, B ∈ ℒ`, there exists `C ∈ ℒ` with `A ⊆ C` and `B ⊆ C`. -/
theorem lemma_4_13_left {A B : Finset V}
    (hA : A ∈ poly.leftHierarchy) (hB : B ∈ poly.leftHierarchy) (hdisj : Disjoint A B) :
    ∃ C ∈ poly.leftHierarchy, A ⊆ C ∧ B ⊆ C := by
  have hordered : ∀ X Y : Finset V, X ∈ poly.leftHierarchy → Y ∈ poly.leftHierarchy →
      Disjoint X Y → poly.r Y ≤ poly.l X → ∃ C ∈ poly.leftHierarchy, X ⊆ C ∧ Y ⊆ C := by
    intro X Y hX hY _ hYX
    obtain ⟨C, hC_L, hXC, hCmax⟩ := exists_maximal_superset hX
    have hXC_C := poly.leftHierarchy_subset hX
    have hYC_C := poly.leftHierarchy_subset hY
    have hCC := poly.leftHierarchy_subset hC_L
    rcases poly.laminar_leftHierarchy hC_L hY with hCY | hYC | hdisjCY
    · rcases eq_or_ssubset_of_subset hCY with rfl | hss
      · exact ⟨C, hC_L, hXC, subset_refl C⟩
      · exact absurd hss (hCmax Y hY)
    · exact ⟨C, hC_L, hXC, hYC⟩
    · exfalso
      have hXC_arc := (poly.subset_iff_arc hXC_C hCC).mp hXC
      have hlrX := poly.l_lt_r hXC_C
      have hlrY := poly.l_lt_r hYC_C
      have hrY_le_lC : poly.r Y ≤ poly.l C := by
        rcases (poly.disjoint_iff_arc hCC hYC_C).mp hdisjCY with h1 | h2
        · omega
        · exact h2
      obtain ⟨L, hL, hhead, hlast⟩ := poly.isComp.2.2.1 C hCC Y hYC_C
      have hex : ∃ idx : ℕ, ∃ hidx : idx < L.length, poly.l (L[idx]'hidx) < poly.l C := by
        refine ⟨L.length - 1, by have := List.length_pos_of_ne_nil hL.1; omega, ?_⟩
        rw [hL.last_eq hlast]
        omega
      let i := Nat.find hex
      obtain ⟨hi_lt, hi_lt_lC⟩ := Nat.find_spec hex
      have hi_pos : 0 < i := by
        by_contra h0
        have hi0 : i = 0 := by omega
        have hEq : L[i]'hi_lt = C := by convert hL.head_eq hhead using 2
        rw [hEq] at hi_lt_lC
        exact lt_irrefl _ hi_lt_lC
      have hprev_lt : i - 1 < L.length := by omega
      have hprev_ge : poly.l C ≤ poly.l (L[i - 1]'hprev_lt) := by
        have hm := Nat.find_min hex (m := i - 1) (by omega)
        push Not at hm
        exact hm hprev_lt
      let Cprev := L[i - 1]'hprev_lt
      let Ci := L[i]'hi_lt
      have hprev_ge' : poly.l C ≤ poly.l Cprev := hprev_ge
      have hCprevC : Cprev ∈ poly.C := hL.2.1 _ (List.getElem_mem _)
      have hCiC : Ci ∈ poly.C := hL.2.1 _ (List.getElem_mem _)
      have hcross : Crosses Cprev Ci := by
        convert hL.getElem_crosses (i := i - 1) (by omega) using 2
        omega
      have hi_lt' : poly.l Ci < poly.l C := hi_lt_lC
      have hR' : P.CrossesOnRight Cprev Ci := by
        rcases (P.crosses_iff_crossesOnLeft_or_right
          (poly.mem_isOptInterval hCprevC) (poly.mem_isOptInterval hCiC)).mp hcross with h1 | h2
        · have := (poly.crossesOnLeft_iff_arc hCprevC hCiC).mp h1
          omega
        · exact h2
      have hcr := (poly.crossesOnLeft_iff_arc hCiC hCprevC).mp
        (P.crossesOnRight_iff_crossesOnLeft_symm.mp hR')
      have hCi_L : Ci ∈ poly.leftHierarchy :=
        (poly.mem_leftHierarchy_iff_crossedOnRight hCiC).mpr
          ⟨Cprev, poly.mem_isZNearMinCut hCprevC, hR'⟩
      have hnc := poly.not_crosses_of_mem_leftHierarchy hCi_L hC_L
      have hrC_le : poly.r C ≤ poly.r Ci := by
        by_contra hlt
        exact hnc ((poly.crosses_iff_arc hCiC hCC (le_of_lt hi_lt')).mpr (by omega))
      have hC_sub : C ⊆ Ci := (poly.subset_iff_arc hCC hCiC).mpr ⟨le_of_lt hi_lt', hrC_le⟩
      have hC_ne : C ≠ Ci := by intro h; rw [h] at hi_lt'; exact lt_irrefl _ hi_lt'
      exact hCmax Ci hCi_L (Finset.ssubset_iff_subset_ne.mpr ⟨hC_sub, hC_ne⟩)
  rcases (poly.disjoint_iff_arc (poly.leftHierarchy_subset hA) (poly.leftHierarchy_subset hB)).mp
      hdisj with h1 | h2
  · obtain ⟨C, hC, hBC, hAC⟩ := hordered B A hB hA hdisj.symm h1
    exact ⟨C, hC, hAC, hBC⟩
  · exact hordered A B hA hB hdisj h2

/-- **Lemma 4.13** (`lem:ABcommonancestor`, Section 4.3).
Both the right-hierarchy and left-hierarchy cases. -/
theorem lemma_4_13 :
    (∀ A ∈ poly.rightHierarchy, ∀ B ∈ poly.rightHierarchy, Disjoint A B →
      ∃ C ∈ poly.rightHierarchy, A ⊆ C ∧ B ⊆ C) ∧
    (∀ A ∈ poly.leftHierarchy, ∀ B ∈ poly.leftHierarchy, Disjoint A B →
      ∃ C ∈ poly.leftHierarchy, A ⊆ C ∧ B ⊆ C) :=
  ⟨fun _ hA _ hB hd => poly.lemma_4_13_right hA hB hd,
   fun _ hA _ hB hd => poly.lemma_4_13_left hA hB hd⟩

/-- Consequence of Lemma 4.13 (`polygons.tex:660`): the right hierarchy `ℛ` has a unique cut
with no ancestors (equivalently, a unique maximum element under inclusion). -/
theorem exists_unique_max_rightHierarchy :
    ∃! B : Finset V, B ∈ poly.rightHierarchy ∧ ∀ B' ∈ poly.rightHierarchy, B' ⊆ B := by
  obtain ⟨B₀, hB₀⟩ := poly.rightHierarchy_nonempty
  obtain ⟨B, hB_R, _, hBmax⟩ := exists_maximal_superset hB₀
  refine ⟨B, ⟨hB_R, fun B' hB' => ?_⟩, fun C ⟨hC_R, hCmax⟩ => ?_⟩
  · rcases poly.laminar_rightHierarchy hB_R hB' with hBB' | hB'B | hdisj
    · rcases eq_or_ssubset_of_subset hBB' with rfl | hss
      · exact subset_refl B
      · exact absurd hss (hBmax B' hB')
    · exact hB'B
    · obtain ⟨C, hC_R, hBC, hB'C⟩ := poly.lemma_4_13_right hB_R hB' hdisj
      rcases eq_or_ssubset_of_subset hBC with rfl | hss
      · exact hB'C
      · exact absurd hss (hBmax C hC_R)
  · exact subset_antisymm (by
      rcases poly.laminar_rightHierarchy hB_R hC_R with hBC | hCB | hdisj
      · rcases eq_or_ssubset_of_subset hBC with rfl | hss
        · exact subset_refl B
        · exact absurd hss (hBmax C hC_R)
      · exact hCB
      · exact absurd (subset_refl B) fun _ =>
          (Finset.disjoint_left.mp hdisj) (poly.mem_nonempty (poly.rightHierarchy_subset hB_R)).choose_spec
            (hCmax B hB_R (poly.mem_nonempty (poly.rightHierarchy_subset hB_R)).choose_spec))
      (hCmax B hB_R)

/-- Consequence of Lemma 4.13 (`polygons.tex:660`): the left hierarchy `ℒ` has a unique cut
with no ancestors (equivalently, a unique maximum element under inclusion). -/
theorem exists_unique_max_leftHierarchy :
    ∃! A : Finset V, A ∈ poly.leftHierarchy ∧ ∀ A' ∈ poly.leftHierarchy, A' ⊆ A := by
  obtain ⟨A₀, hA₀⟩ := poly.leftHierarchy_nonempty
  obtain ⟨A, hA_L, _, hAmax⟩ := exists_maximal_superset hA₀
  refine ⟨A, ⟨hA_L, fun A' hA' => ?_⟩, fun C ⟨hC_L, hCmax⟩ => ?_⟩
  · rcases poly.laminar_leftHierarchy hA_L hA' with hAA' | hA'A | hdisj
    · rcases eq_or_ssubset_of_subset hAA' with rfl | hss
      · exact subset_refl A
      · exact absurd hss (hAmax A' hA')
    · exact hA'A
    · obtain ⟨C, hC_L, hAC, hA'C⟩ := poly.lemma_4_13_left hA_L hA' hdisj
      rcases eq_or_ssubset_of_subset hAC with rfl | hss
      · exact hA'C
      · exact absurd hss (hAmax C hC_L)
  · exact subset_antisymm (by
      rcases poly.laminar_leftHierarchy hA_L hC_L with hAC | hCA | hdisj
      · rcases eq_or_ssubset_of_subset hAC with rfl | hss
        · exact subset_refl A
        · exact absurd hss (hAmax C hC_L)
      · exact hCA
      · exact absurd (subset_refl A) fun _ =>
          (Finset.disjoint_left.mp hdisj) (poly.mem_nonempty (poly.leftHierarchy_subset hA_L)).choose_spec
            (hCmax A hA_L (poly.mem_nonempty (poly.leftHierarchy_subset hA_L)).choose_spec))
      (hCmax A hA_L)

/-! ### Lemma 4.14 and Corollary 4.15: Existence of strict ancestors and strict parents -/

/-- **Lemma 4.14** (`lem:strictparentexists`, right hierarchy).
If `A ∈ ℛ` satisfies `r(A) < m`, then `A` has a strict ancestor in `ℛ`. -/
theorem lemma_4_14_right {A : Finset V} (hA : A ∈ poly.rightHierarchy) (hr : poly.r A < poly.m) :
    ∃ B, poly.IsStrictRightAncestor B A := by
  have hAC := poly.rightHierarchy_subset hA
  by_cases hex : ∃ B ∈ poly.rightHierarchy, poly.r A < poly.r B
  · obtain ⟨B, hB_R, hrB⟩ := hex
    have hBC := poly.rightHierarchy_subset hB_R
    rcases poly.laminar_rightHierarchy hA hB_R with hAB | hBA | hdisj
    · have hne : A ≠ B := by intro h; rw [h] at hrB; exact lt_irrefl _ hrB
      exact ⟨B, ⟨hB_R, hA, Finset.ssubset_iff_subset_ne.mpr ⟨hAB, hne⟩⟩, by omega⟩
    · have := (poly.subset_iff_arc hBC hAC).mp hBA
      omega
    · obtain ⟨C, hC_R, hAC_sub, hBC_sub⟩ := poly.lemma_4_13_right hA hB_R hdisj
      have hCC := poly.rightHierarchy_subset hC_R
      have hrC := (poly.subset_iff_arc hBC hCC).mp hBC_sub
      have hne : A ≠ C := by intro h; rw [← h] at hrC; omega
      exact ⟨C, ⟨hC_R, hA, Finset.ssubset_iff_subset_ne.mpr ⟨hAC_sub, hne⟩⟩, by omega⟩
  · push Not at hex
    have hm := poly.four_le_m
    obtain ⟨B, hBC, hBend⟩ := poly.exists_cut_endpoint_eq (by omega : 1 ≤ poly.m) (le_refl poly.m)
    have hrB : poly.r B = poly.m := by
      rcases hBend with hl | hr'
      · have := poly.l_bounds hBC; omega
      · exact hr'
    have hB_not_R : B ∉ poly.rightHierarchy := by
      intro hBR; have := hex B hBR; omega
    have hB_L : B ∈ poly.leftHierarchy := by
      have hu := poly.leftHierarchy_union_rightHierarchy
      rw [← hu, mem_union] at hBC
      exact hBC.resolve_right hB_not_R
    obtain ⟨C, hC_R, hCB⟩ := poly.exists_crosses_on_right_of_mem_leftHierarchy hB_L
    have hcr := (poly.crossesOnLeft_iff_arc (poly.leftHierarchy_subset hB_L)
      (poly.rightHierarchy_subset hC_R)).mp (P.crossesOnRight_iff_crossesOnLeft_symm.mp hCB)
    have := hex C hC_R
    omega

/-- **Lemma 4.14** (`lem:strictparentexists`, left hierarchy).
If `A ∈ ℒ` satisfies `ℓ(A) > 1`, then `A` has a strict ancestor in `ℒ`. -/
theorem lemma_4_14_left {A : Finset V} (hA : A ∈ poly.leftHierarchy) (hl : 1 < poly.l A) :
    ∃ B, poly.IsStrictLeftAncestor B A := by
  have hAC := poly.leftHierarchy_subset hA
  by_cases hex : ∃ B ∈ poly.leftHierarchy, poly.l B < poly.l A
  · obtain ⟨B, hB_L, hlB⟩ := hex
    have hBC := poly.leftHierarchy_subset hB_L
    rcases poly.laminar_leftHierarchy hA hB_L with hAB | hBA | hdisj
    · have hne : A ≠ B := by intro h; rw [h] at hlB; exact lt_irrefl _ hlB
      exact ⟨B, ⟨hB_L, hA, Finset.ssubset_iff_subset_ne.mpr ⟨hAB, hne⟩⟩, by omega⟩
    · have := (poly.subset_iff_arc hBC hAC).mp hBA
      omega
    · obtain ⟨C, hC_L, hAC_sub, hBC_sub⟩ := poly.lemma_4_13_left hA hB_L hdisj
      have hCC := poly.leftHierarchy_subset hC_L
      have hlC := (poly.subset_iff_arc hBC hCC).mp hBC_sub
      have hne : A ≠ C := by intro h; rw [← h] at hlC; omega
      exact ⟨C, ⟨hC_L, hA, Finset.ssubset_iff_subset_ne.mpr ⟨hAC_sub, hne⟩⟩, by omega⟩
  · push Not at hex
    have hm := poly.four_le_m
    obtain ⟨B, hBC, hBend⟩ := poly.exists_cut_endpoint_eq (le_refl 1) (by omega)
    have hlB : poly.l B = 1 := by
      rcases hBend with hl' | hr
      · exact hl'
      · have := poly.r_bounds hBC; omega
    have hB_not_L : B ∉ poly.leftHierarchy := by
      intro hBL; have := hex B hBL; omega
    have hB_R : B ∈ poly.rightHierarchy := by
      have hu := poly.leftHierarchy_union_rightHierarchy
      rw [← hu, mem_union] at hBC
      exact hBC.resolve_left hB_not_L
    obtain ⟨C, hC_L, hCB⟩ := poly.exists_crosses_on_left_of_mem_rightHierarchy hB_R
    have hcr := (poly.crossesOnLeft_iff_arc (poly.leftHierarchy_subset hC_L)
      (poly.rightHierarchy_subset hB_R)).mp hCB
    have := hex C hC_L
    omega

/-- **Lemma 4.14** (`lem:strictparentexists`, Section 4.3). -/
theorem lemma_4_14 :
    (∀ A ∈ poly.rightHierarchy, poly.r A < poly.m → ∃ B, poly.IsStrictRightAncestor B A) ∧
    (∀ A ∈ poly.leftHierarchy, 1 < poly.l A → ∃ B, poly.IsStrictLeftAncestor B A) :=
  ⟨fun _ hA hr => poly.lemma_4_14_right hA hr, fun _ hA hl => poly.lemma_4_14_left hA hl⟩

/-- Whenever `A ∈ ℛ` has `r(A) < m`, it has a unique strict parent in `ℛ`. -/
theorem exists_unique_strictRightParent {A : Finset V} (hA : A ∈ poly.rightHierarchy)
    (hr : poly.r A < poly.m) :
    ∃! B, poly.IsStrictRightParent B A := by
  classical
  let ancs := poly.rightHierarchy.filter fun B => poly.IsStrictRightAncestor B A
  obtain ⟨B₀, hB₀⟩ := poly.lemma_4_14_right hA hr
  have hne : ancs.Nonempty := ⟨B₀, mem_filter.mpr ⟨hB₀.1.1, hB₀⟩⟩
  obtain ⟨B, hBmem, hBmin⟩ := ancs.exists_min_image Finset.card hne
  have hBA : poly.IsStrictRightAncestor B A := (mem_filter.mp hBmem).2
  have hBpar : poly.IsStrictRightParent B A := by
    refine ⟨hBA, fun B' hB' => ?_⟩
    rcases poly.laminar_rightHierarchy hBA.1.1 hB'.1.1 with hsub | hsub | hdisj
    · exact hsub
    · rcases eq_or_ssubset_of_subset hsub with rfl | hss
      · exact subset_refl _
      · have hle : B.card ≤ B'.card := hBmin B' (mem_filter.mpr ⟨hB'.1.1, hB'⟩)
        have hlt : B'.card < B.card := card_lt_card hss
        omega
    · exfalso
      obtain ⟨v, hv⟩ := poly.mem_nonempty (poly.rightHierarchy_subset hA)
      exact Finset.disjoint_left.mp hdisj (hBA.1.2.2.subset hv) (hB'.1.2.2.subset hv)
  exact ⟨B, hBpar, fun B' hB' => subset_antisymm (hB'.2 B hBA) (hBpar.2 B' hB'.1)⟩

/-- Whenever `A ∈ ℒ` has `ℓ(A) > 1`, it has a unique strict parent in `ℒ`. -/
theorem exists_unique_strictLeftParent {A : Finset V} (hA : A ∈ poly.leftHierarchy)
    (hl : 1 < poly.l A) :
    ∃! B, poly.IsStrictLeftParent B A := by
  classical
  let ancs := poly.leftHierarchy.filter fun B => poly.IsStrictLeftAncestor B A
  obtain ⟨B₀, hB₀⟩ := poly.lemma_4_14_left hA hl
  have hne : ancs.Nonempty := ⟨B₀, mem_filter.mpr ⟨hB₀.1.1, hB₀⟩⟩
  obtain ⟨B, hBmem, hBmin⟩ := ancs.exists_min_image Finset.card hne
  have hBA : poly.IsStrictLeftAncestor B A := (mem_filter.mp hBmem).2
  have hBpar : poly.IsStrictLeftParent B A := by
    refine ⟨hBA, fun B' hB' => ?_⟩
    rcases poly.laminar_leftHierarchy hBA.1.1 hB'.1.1 with hsub | hsub | hdisj
    · exact hsub
    · rcases eq_or_ssubset_of_subset hsub with rfl | hss
      · exact subset_refl _
      · have hle : B.card ≤ B'.card := hBmin B' (mem_filter.mpr ⟨hB'.1.1, hB'⟩)
        have hlt : B'.card < B.card := card_lt_card hss
        omega
    · exfalso
      obtain ⟨v, hv⟩ := poly.mem_nonempty (poly.leftHierarchy_subset hA)
      exact Finset.disjoint_left.mp hdisj (hBA.1.2.2.subset hv) (hB'.1.2.2.subset hv)
  exact ⟨B, hBpar, fun B' hB' => subset_antisymm (hB'.2 B hBA) (hBpar.2 B' hB'.1)⟩

/-- **Corollary 4.15** (`cor:leftmostrightmostancestor`, Section 4.3).
If `A ∈ 𝒞` has no strict ancestor in its hierarchy, then `r(A) = m` if `A ∈ ℛ`, and `ℓ(A) = 1`
if `A ∈ ℒ`. -/
theorem corollary_4_15 {A : Finset V} (hA : A ∈ poly.C)
    (hnoR : A ∈ poly.rightHierarchy → ∀ B, ¬ poly.IsStrictRightAncestor B A)
    (hnoL : A ∈ poly.leftHierarchy → ∀ B, ¬ poly.IsStrictLeftAncestor B A) :
    (A ∈ poly.rightHierarchy → poly.r A = poly.m) ∧
    (A ∈ poly.leftHierarchy → poly.l A = 1) := by
  constructor
  · intro hAR
    have hrb := (poly.r_bounds hA).2
    by_contra hne
    obtain ⟨B, hB⟩ := poly.lemma_4_14_right hAR (by omega)
    exact hnoR hAR B hB
  · intro hAL
    have hlb := (poly.l_bounds hA).1
    by_contra hne
    obtain ⟨B, hB⟩ := poly.lemma_4_14_left hAL (by omega)
    exact hnoL hAL B hB

end MetricTSP.Polygon
