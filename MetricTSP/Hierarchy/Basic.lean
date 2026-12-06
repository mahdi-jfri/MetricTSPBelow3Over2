module

public import MetricTSP.Hierarchy.Defs

import MetricTSP.Cuts.Basic

/-!
# Basic properties of a hierarchy of near minimum cuts (Sections 4.5 and 4.6)

Structural lemmas about `Hierarchy x₀ u₀ v₀ ε_η` (`MetricTSP/Hierarchy/Defs.lean`):

* Root, parent, and children: `subset_root`, `parent_mem`, `ssubset_parent`, `parent_eq_iff`,
  `parent_root`, `mem_children_iff`, `children_pairwiseDisjoint`, `exists_unique_child_superset`,
  `biUnion_children_eq`, `children_singleton_eq_empty`, `two_le_card_children`,
  `three_le_card_children_of_isDegreeCut`.
* Polygon partition `A, B, C`: `polyFirst_eq_getElem`, `polyLast_eq_getElem`,
  `polyFirst_mem_children`, `polyLast_mem_children`, `polyFirst_ne_polyLast`,
  `polyA_subset_cut`, `polyB_subset_cut`, `disjoint_polyA_polyB`,
  `cut_eq_polyA_union_polyB_union_polyC`, `polyA_weight_ge`, `polyB_weight_ge`,
  `polyC_weight_le`, `isHappy_iff`.
* Edge parents, bundles, and Section 4.6 notation: `isInternalEdge_iff`, `edgeParent_mem`,
  `mem_edgeParent_of_mem`, `edgeParent_eq_iff`, `isBottomEdge_or_isTopEdge`,
  `edgeParent_eq_of_mem_topBundle`, `mem_edgesAcross_iff`, `cutUp_eq_edgesBetween`,
  `cutAcross_eq_edgesBetween`, `cut_eq_cutUp_union_cutAcross`, `disjoint_cutUp_cutAcross`,
  `cutAcross_subset_edgesAcross_parent`, `two_le_cut_of_isHeldKarpFeasible`.
-/

public section

namespace MetricTSP.Hierarchy

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {x₀ : Sym2 V → ℝ} {u₀ v₀ : V} {ε_η : ℝ} (H : Hierarchy x₀ u₀ v₀ ε_η)

/-! ### Basic properties of cuts, root, parent, and children -/

theorem subset_root {S : Finset V} (hS : S ∈ H.cuts) : S ⊆ H.root := by
  intro v hv
  simp only [root, mem_sdiff, mem_univ, true_and, mem_insert, mem_singleton, not_or]
  exact ⟨fun h => H.u₀_not_mem S hS (h ▸ hv), fun h => H.v₀_not_mem S hS (h ▸ hv)⟩

theorem ssubset_root_of_ne_root {S : Finset V} (hS : S ∈ H.cuts) (hne : S ≠ H.root) :
    S ⊂ H.root :=
  Finset.ssubset_iff_subset_ne.mpr ⟨H.subset_root hS, hne⟩

theorem mem_strictAncestors {S W : Finset V} :
    W ∈ H.strictAncestors S ↔ W ∈ H.cuts ∧ S ⊂ W := by
  simp [strictAncestors]

theorem strictAncestors_nonempty {S : Finset V} (hS : S ∈ H.cuts) (hne : S ≠ H.root) :
    (H.strictAncestors S).Nonempty :=
  ⟨H.root, H.mem_strictAncestors.mpr ⟨H.root_mem, H.ssubset_root_of_ne_root hS hne⟩⟩

theorem strictAncestors_total {S W₁ W₂ : Finset V} (hS : S ∈ H.cuts)
    (h1 : W₁ ∈ H.strictAncestors S) (h2 : W₂ ∈ H.strictAncestors S) :
    W₁ ⊆ W₂ ∨ W₂ ⊆ W₁ := by
  rcases H.mem_strictAncestors.mp h1 with ⟨hW₁, hSW₁⟩
  rcases H.mem_strictAncestors.mp h2 with ⟨hW₂, hSW₂⟩
  rcases H.laminar W₁ hW₁ W₂ hW₂ with hsub | hsub | hdisj
  · exact Or.inl hsub
  · exact Or.inr hsub
  · obtain ⟨v, hv⟩ := H.nonempty S hS
    exact absurd (hSW₂.subset hv) (Finset.disjoint_left.mp hdisj (hSW₁.subset hv))

theorem parent_mem {S : Finset V} (hS : S ∈ H.cuts) (hne : S ≠ H.root) :
    H.parent S ∈ H.cuts := by
  have hne' := H.strictAncestors_nonempty hS hne
  unfold parent
  simp only [hne', ↓reduceDIte]
  exact (H.mem_strictAncestors.mp
    ((H.strictAncestors S).exists_min_image Finset.card hne').choose_spec.1).1

theorem ssubset_parent {S : Finset V} (hS : S ∈ H.cuts) (hne : S ≠ H.root) :
    S ⊂ H.parent S := by
  have hne' := H.strictAncestors_nonempty hS hne
  unfold parent
  simp only [hne', ↓reduceDIte]
  exact (H.mem_strictAncestors.mp
    ((H.strictAncestors S).exists_min_image Finset.card hne').choose_spec.1).2

theorem parent_subset_of_ssubset {S W : Finset V} (hS : S ∈ H.cuts) (hW : W ∈ H.cuts)
    (hSW : S ⊂ W) : H.parent S ⊆ W := by
  have hne : (H.strictAncestors S).Nonempty := ⟨W, H.mem_strictAncestors.mpr ⟨hW, hSW⟩⟩
  unfold parent
  simp only [hne, ↓reduceDIte]
  set P := ((H.strictAncestors S).exists_min_image Finset.card hne).choose
  have hPspec := ((H.strictAncestors S).exists_min_image Finset.card hne).choose_spec
  have hWanc : W ∈ H.strictAncestors S := H.mem_strictAncestors.mpr ⟨hW, hSW⟩
  rcases H.strictAncestors_total hS hPspec.1 hWanc with hPW | hWP
  · exact hPW
  · have hle : P.card ≤ W.card := hPspec.2 W hWanc
    exact (Finset.eq_of_subset_of_card_le hWP hle).symm.subset

theorem parent_eq_iff {S W : Finset V} (hS : S ∈ H.cuts) (hne : S ≠ H.root) :
    H.parent S = W ↔ W ∈ H.cuts ∧ S ⊂ W ∧ ∀ W' ∈ H.cuts, S ⊂ W' → W ⊆ W' := by
  constructor
  · rintro rfl
    exact ⟨H.parent_mem hS hne, H.ssubset_parent hS hne,
      fun W' hW' hSW' => H.parent_subset_of_ssubset hS hW' hSW'⟩
  · rintro ⟨hW, hSW, hmin⟩
    exact Finset.Subset.antisymm (H.parent_subset_of_ssubset hS hW hSW)
      (hmin (H.parent S) (H.parent_mem hS hne) (H.ssubset_parent hS hne))

theorem parent_root : H.parent H.root = ∅ := by
  have hnot : ¬ (H.strictAncestors H.root).Nonempty := by
    rintro ⟨W, hW⟩
    rcases H.mem_strictAncestors.mp hW with ⟨hWc, hRW⟩
    exact hRW.not_subset (H.subset_root hWc)
  unfold parent
  simp only [hnot, ↓reduceDIte]

theorem mem_children_iff {S u : Finset V} (hS : S ∈ H.cuts) :
    u ∈ H.children S ↔ u ∈ H.cuts ∧ u ≠ H.root ∧ H.parent u = S := by
  unfold children laminarChildren
  rw [mem_filter]
  constructor
  · rintro ⟨hu, huS, hno⟩
    have hne : u ≠ H.root := by
      intro hEq; rw [hEq] at huS; exact huS.not_subset (H.subset_root hS)
    refine ⟨hu, hne, (H.parent_eq_iff hu hne).mpr ⟨hS, huS, fun W hW huW => ?_⟩⟩
    rcases H.strictAncestors_total hu (H.mem_strictAncestors.mpr ⟨hS, huS⟩)
      (H.mem_strictAncestors.mpr ⟨hW, huW⟩) with hSW | hWS
    · exact hSW
    · by_cases hEq : W = S
      · exact hEq.symm.subset
      · exact absurd (Finset.ssubset_iff_subset_ne.mpr ⟨hWS, hEq⟩) (hno W hW huW)
  · rintro ⟨hu, hne, hp⟩
    refine ⟨hu, hp ▸ H.ssubset_parent hu hne, fun W hW huW hWS => ?_⟩
    have hsub : S ⊆ W := hp ▸ H.parent_subset_of_ssubset hu hW huW
    exact hWS.not_subset hsub

theorem children_subset_cuts (S : Finset V) : H.children S ⊆ H.cuts :=
  filter_subset _ _

theorem child_ssubset {S u : Finset V} (hu : u ∈ H.children S) : u ⊂ S :=
  (mem_filter.mp hu).2.1

theorem children_pairwiseDisjoint (S : Finset V) :
    (H.children S : Set (Finset V)).PairwiseDisjoint id := by
  intro u hu v hv huv
  change Disjoint u v
  rcases mem_filter.mp hu with ⟨huC, huS, huno⟩
  rcases mem_filter.mp hv with ⟨hvC, hvS, hvno⟩
  rcases H.laminar u huC v hvC with hsub | hsub | hdisj
  · exact absurd hvS (huno v hvC (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, huv⟩))
  · exact absurd huS (hvno u huC (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, huv.symm⟩))
  · exact hdisj

/-- Every proper descendant `S'` of `S ∈ ℋ` is contained in a unique child of `S`. -/
theorem exists_unique_child_superset {S S' : Finset V} (_hS : S ∈ H.cuts)
    (hS' : S' ∈ H.cuts) (hss : S' ⊂ S) :
    ∃! u, u ∈ H.children S ∧ S' ⊆ u := by
  let cand := H.cuts.filter fun W => S' ⊆ W ∧ W ⊂ S
  have hcand_ne : cand.Nonempty := ⟨S', mem_filter.mpr ⟨hS', subset_rfl, hss⟩⟩
  obtain ⟨u, hu_mem, hu_max⟩ := cand.exists_max_image Finset.card hcand_ne
  rcases mem_filter.mp hu_mem with ⟨huC, hS'u, huS⟩
  have hu_child : u ∈ H.children S := by
    refine mem_filter.mpr ⟨huC, huS, fun W hW huW hWS => ?_⟩
    have hWcand : W ∈ cand := mem_filter.mpr ⟨hW, hS'u.trans huW.subset, hWS⟩
    have hle := hu_max W hWcand
    have hlt := Finset.card_lt_card huW
    omega
  refine ⟨u, ⟨hu_child, hS'u⟩, ?_⟩
  rintro v ⟨hv_child, hS'v⟩
  by_contra hne
  have hdisj := H.children_pairwiseDisjoint S hv_child hu_child hne
  obtain ⟨x, hx⟩ := H.nonempty S' hS'
  exact Finset.disjoint_left.mp hdisj (hS'v hx) (hS'u hx)

/-- Every non-singleton cut `S ∈ ℋ` is the union of its children `𝒜(S)` (Definition 4.31). -/
theorem biUnion_children_eq {S : Finset V} (hS : S ∈ H.cuts) (hcard : 2 ≤ S.card) :
    (H.children S).biUnion id = S := by
  apply Finset.Subset.antisymm
  · intro v hv
    rcases mem_biUnion.mp hv with ⟨u, hu, hvu⟩
    exact (H.child_ssubset hu).subset hvu
  · intro v hv
    have hvu₀ : v ≠ u₀ := fun h => H.u₀_not_mem S hS (h ▸ hv)
    have hvv₀ : v ≠ v₀ := fun h => H.v₀_not_mem S hS (h ▸ hv)
    have hvC : ({v} : Finset V) ∈ H.cuts := H.singleton_mem v hvu₀ hvv₀
    have hvss : ({v} : Finset V) ⊂ S := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨singleton_subset_iff.mpr hv, fun hEq => ?_⟩
      rw [← hEq, card_singleton] at hcard
      omega
    obtain ⟨u, ⟨hu_child, hvu⟩, _⟩ := H.exists_unique_child_superset hS hvC hvss
    exact mem_biUnion.mpr ⟨u, hu_child, singleton_subset_iff.mp hvu⟩

theorem children_singleton_eq_empty {v : V} : H.children {v} = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro u hu
  have hss := H.child_ssubset hu
  have hne := H.nonempty u (H.children_subset_cuts _ hu)
  have h1 : 1 ≤ u.card := card_pos.mpr hne
  have h2 : u.card < ({v} : Finset V).card := card_lt_card hss
  rw [card_singleton] at h2
  omega

/-- Every non-singleton cut `S ∈ ℋ` has at least two children. -/
theorem two_le_card_children {S : Finset V} (hS : S ∈ H.cuts) (hcard : 2 ≤ S.card) :
    2 ≤ (H.children S).card := by
  by_contra hlt
  have hU := H.biUnion_children_eq hS hcard
  have hlt' : (H.children S).card = 0 ∨ (H.children S).card = 1 := by omega
  rcases hlt' with h0 | h1
  · rw [card_eq_zero.mp h0, biUnion_empty] at hU
    rw [← hU, card_empty] at hcard
    omega
  · obtain ⟨u, hu⟩ := card_eq_one.mp h1
    rw [hu, singleton_biUnion] at hU
    have hu_mem : u ∈ H.children S := by rw [hu]; exact mem_singleton_self u
    exact (H.child_ssubset hu_mem).ne hU

/-- Every non-singleton degree cut `S ∈ ℋ` has at least three children. -/
theorem three_le_card_children_of_isDegreeCut {S : Finset V} (hdeg : H.IsDegreeCut S)
    (hcard : 2 ≤ S.card) : 3 ≤ (H.children S).card := by
  have h2 := H.two_le_card_children hdeg.1 hcard
  by_contra hlt
  have hEq : (H.children S).card = 2 := by omega
  exact hdeg.2 (H.two_children_isPolygon S hdeg.1 hEq)

/-! ### Polygon partition `A, B, C` and happiness properties -/

theorem polyOrder_ne_nil {S : Finset V} (hS : S ∈ H.polygonCuts) : H.polyOrder S ≠ [] := by
  intro h
  have := H.polyOrder_two_le_length S hS
  simp [h] at this

theorem polyFirst_eq_getElem {S : Finset V} (hS : S ∈ H.polygonCuts) :
    H.polyFirst S = (H.polyOrder S)[0]'(by have := H.polyOrder_two_le_length S hS; omega) := by
  have hlt : 0 < (H.polyOrder S).length := by have := H.polyOrder_two_le_length S hS; omega
  unfold polyFirst
  rw [List.headD_eq_head?, List.head?_eq_getElem?, List.getElem?_eq_getElem hlt]
  rfl

theorem polyLast_eq_getElem {S : Finset V} (hS : S ∈ H.polygonCuts) :
    H.polyLast S = (H.polyOrder S)[(H.polyOrder S).length - 1]'(by
      have := H.polyOrder_two_le_length S hS; omega) := by
  unfold polyLast
  rw [List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast (H.polyOrder_ne_nil hS)]
  simp only [Option.getD_some, List.getLast_eq_getElem]

theorem polyFirst_mem_children {S : Finset V} (hS : S ∈ H.polygonCuts) :
    H.polyFirst S ∈ H.children S := by
  rw [H.polyFirst_eq_getElem hS, children, ← H.polyOrder_toFinset S hS, List.mem_toFinset]
  exact List.getElem_mem _

theorem polyLast_mem_children {S : Finset V} (hS : S ∈ H.polygonCuts) :
    H.polyLast S ∈ H.children S := by
  rw [H.polyLast_eq_getElem hS, children, ← H.polyOrder_toFinset S hS, List.mem_toFinset]
  exact List.getElem_mem _

theorem polyFirst_ne_polyLast {S : Finset V} (hS : S ∈ H.polygonCuts) :
    H.polyFirst S ≠ H.polyLast S := by
  rw [H.polyFirst_eq_getElem hS, H.polyLast_eq_getElem hS]
  have hlen := H.polyOrder_two_le_length S hS
  intro hEq
  have := (List.Nodup.getElem_inj_iff (H.polyOrder_nodup S hS)).mp hEq
  omega

theorem polyA_subset_cut {S : Finset V} (hS : S ∈ H.polygonCuts) : H.polyA S ⊆ cut H.E S := by
  rw [cut_eq_edgesBetween_compl, edgesBetween_comm]
  exact edgesBetween_mono subset_rfl (H.child_ssubset (H.polyFirst_mem_children hS)).subset

theorem polyB_subset_cut {S : Finset V} (hS : S ∈ H.polygonCuts) : H.polyB S ⊆ cut H.E S := by
  rw [cut_eq_edgesBetween_compl]
  exact edgesBetween_mono (H.child_ssubset (H.polyLast_mem_children hS)).subset subset_rfl

theorem polyC_subset_cut (S : Finset V) : H.polyC S ⊆ cut H.E S :=
  sdiff_subset

theorem disjoint_polyA_polyB {S : Finset V} (hS : S ∈ H.polygonCuts) :
    Disjoint (H.polyA S) (H.polyB S) := by
  unfold polyA polyB
  rw [edgesBetween_comm H.E (H.polyLast S) Sᶜ]
  refine disjoint_edgesBetween_right
    (H.children_pairwiseDisjoint S (H.polyFirst_mem_children hS) (H.polyLast_mem_children hS)
      (H.polyFirst_ne_polyLast hS)) ?_
  exact disjoint_compl_left.mono_right (H.child_ssubset (H.polyLast_mem_children hS)).subset

theorem disjoint_polyA_polyC (S : Finset V) : Disjoint (H.polyA S) (H.polyC S) :=
  disjoint_sdiff_self_right.mono_left subset_union_left

theorem disjoint_polyB_polyC (S : Finset V) : Disjoint (H.polyB S) (H.polyC S) :=
  disjoint_sdiff_self_right.mono_left subset_union_right

theorem cut_eq_polyA_union_polyB_union_polyC {S : Finset V} (hS : S ∈ H.polygonCuts) :
    cut H.E S = H.polyA S ∪ H.polyB S ∪ H.polyC S := by
  unfold polyC
  exact (union_sdiff_of_subset (union_subset (H.polyA_subset_cut hS) (H.polyB_subset_cut hS))).symm

theorem polyA_weight_ge {S : Finset V} (hS : S ∈ H.polygonCuts) :
    (1 : ℝ) - ε_η ≤ ∑ e ∈ H.polyA S, x₀ e := by
  unfold polyA E
  rw [H.polyFirst_eq_getElem hS]
  exact H.poly_A_ge S hS

theorem polyB_weight_ge {S : Finset V} (hS : S ∈ H.polygonCuts) :
    (1 : ℝ) - ε_η ≤ ∑ e ∈ H.polyB S, x₀ e := by
  unfold polyB E
  rw [H.polyLast_eq_getElem hS]
  exact H.poly_B_ge S hS

theorem polyC_weight_le {S : Finset V} (hS : S ∈ H.polygonCuts) :
    ∑ e ∈ H.polyC S, x₀ e ≤ ε_η := by
  unfold polyC polyA polyB E
  rw [H.polyFirst_eq_getElem hS, H.polyLast_eq_getElem hS]
  exact H.poly_C_le S hS

theorem isHappy_iff {S : Finset V} {T : Finset (Sym2 V)} :
    H.IsHappy S T ↔ H.IsLeftHappy S T ∧ H.IsRightHappy S T := by
  unfold IsHappy IsLeftHappy IsRightHappy
  tauto

/-! ### Edge parent `p(e)`, internal edges, top/bottom edges, and Section 4.6 identities -/

theorem mem_E_not_isDiag {e : Sym2 V} (he : e ∈ H.E) : ¬ e.IsDiag :=
  (mem_filter.mp (mem_filter.mp (mem_sdiff.mp he).1).1).2

theorem isInternalEdge_iff {e : Sym2 V} :
    H.IsInternalEdge e ↔ e ∈ H.E ∧ u₀ ∉ e ∧ v₀ ∉ e := by
  unfold IsInternalEdge
  rw [mem_sdiff]
  induction e using Sym2.ind with
  | _ a b =>
    simp only [mem_cut, mem_insert, mem_singleton, Sym2.mem_iff, not_or]
    constructor
    · rintro ⟨he, hnot⟩
      refine ⟨he, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
      · rintro rfl
        by_cases hb : b = v₀
        · subst hb
          exact (mem_sdiff.mp he).2 (mem_singleton_self _)
        · exact hnot ⟨he, Or.inl ⟨Or.inl rfl,
            fun h' => H.mem_E_not_isDiag he (Sym2.mk_isDiag_iff.mpr h'.symm), hb⟩⟩
      · rintro rfl
        by_cases ha : a = v₀
        · subst ha
          exact (mem_sdiff.mp he).2 (by simp [Sym2.eq_swap])
        · exact hnot ⟨he, Or.inr ⟨Or.inl rfl,
            fun h' => H.mem_E_not_isDiag he (Sym2.mk_isDiag_iff.mpr h'), ha⟩⟩
      · rintro rfl
        by_cases hb : b = u₀
        · subst hb
          exact (mem_sdiff.mp he).2 (by simp [Sym2.eq_swap])
        · exact hnot ⟨he, Or.inl ⟨Or.inr rfl, hb,
            fun h' => H.mem_E_not_isDiag he (Sym2.mk_isDiag_iff.mpr h'.symm)⟩⟩
      · rintro rfl
        by_cases ha : a = u₀
        · subst ha
          exact (mem_sdiff.mp he).2 (mem_singleton_self _)
        · exact hnot ⟨he, Or.inr ⟨Or.inr rfl, ha,
            fun h' => H.mem_E_not_isDiag he (Sym2.mk_isDiag_iff.mpr h')⟩⟩
    · rintro ⟨he, ⟨hau, hbu⟩, ⟨hav, hbv⟩⟩
      refine ⟨he, fun h => ?_⟩
      rcases h.2 with ⟨h1 | h1, _⟩ | ⟨h1 | h1, _⟩
      · exact hau h1.symm
      · exact hav h1.symm
      · exact hbu h1.symm
      · exact hbv h1.symm

theorem mem_edgeAncestors {e : Sym2 V} {S : Finset V} :
    S ∈ H.edgeAncestors e ↔ S ∈ H.cuts ∧ ∀ v ∈ e, v ∈ S := by
  simp [edgeAncestors]

theorem edgeAncestors_nonempty {e : Sym2 V} (he : H.IsInternalEdge e) :
    (H.edgeAncestors e).Nonempty := by
  rcases H.isInternalEdge_iff.mp he with ⟨_, hu, hv⟩
  refine ⟨H.root, H.mem_edgeAncestors.mpr ⟨H.root_mem, fun w hw => ?_⟩⟩
  simp only [root, mem_sdiff, mem_univ, true_and, mem_insert, mem_singleton, not_or]
  exact ⟨fun h => hu (h ▸ hw), fun h => hv (h ▸ hw)⟩

theorem edgeAncestors_total {e : Sym2 V} {W₁ W₂ : Finset V}
    (h1 : W₁ ∈ H.edgeAncestors e) (h2 : W₂ ∈ H.edgeAncestors e) :
    W₁ ⊆ W₂ ∨ W₂ ⊆ W₁ := by
  rcases H.mem_edgeAncestors.mp h1 with ⟨hW₁, he₁⟩
  rcases H.mem_edgeAncestors.mp h2 with ⟨hW₂, he₂⟩
  rcases H.laminar W₁ hW₁ W₂ hW₂ with hsub | hsub | hdisj
  · exact Or.inl hsub
  · exact Or.inr hsub
  · induction e using Sym2.ind with
    | _ a b =>
      exact absurd (he₂ a (Sym2.mem_mk_left a b))
        (Finset.disjoint_left.mp hdisj (he₁ a (Sym2.mem_mk_left a b)))

theorem edgeParent_mem {e : Sym2 V} (he : H.IsInternalEdge e) : H.edgeParent e ∈ H.cuts := by
  have hne := H.edgeAncestors_nonempty he
  unfold edgeParent
  simp only [hne, ↓reduceDIte]
  exact (H.mem_edgeAncestors.mp
    ((H.edgeAncestors e).exists_min_image Finset.card hne).choose_spec.1).1

theorem mem_edgeParent_of_mem {e : Sym2 V} (he : H.IsInternalEdge e) {v : V} (hv : v ∈ e) :
    v ∈ H.edgeParent e := by
  have hne := H.edgeAncestors_nonempty he
  unfold edgeParent
  simp only [hne, ↓reduceDIte]
  exact (H.mem_edgeAncestors.mp
    ((H.edgeAncestors e).exists_min_image Finset.card hne).choose_spec.1).2 v hv

theorem edgeParent_subset_of_mem_all {e : Sym2 V} {W : Finset V}
    (hW : W ∈ H.cuts) (heW : ∀ v ∈ e, v ∈ W) : H.edgeParent e ⊆ W := by
  have hWanc : W ∈ H.edgeAncestors e := H.mem_edgeAncestors.mpr ⟨hW, heW⟩
  have hne : (H.edgeAncestors e).Nonempty := ⟨W, hWanc⟩
  unfold edgeParent
  simp only [hne, ↓reduceDIte]
  set P := ((H.edgeAncestors e).exists_min_image Finset.card hne).choose
  have hPspec := ((H.edgeAncestors e).exists_min_image Finset.card hne).choose_spec
  rcases H.edgeAncestors_total hPspec.1 hWanc with hPW | hWP
  · exact hPW
  · have hle : P.card ≤ W.card := hPspec.2 W hWanc
    exact (Finset.eq_of_subset_of_card_le hWP hle).symm.subset

theorem edgeParent_eq_iff {e : Sym2 V} (he : H.IsInternalEdge e) {W : Finset V} :
    H.edgeParent e = W ↔ W ∈ H.cuts ∧ (∀ v ∈ e, v ∈ W) ∧
      ∀ W' ∈ H.cuts, (∀ v ∈ e, v ∈ W') → W ⊆ W' := by
  constructor
  · rintro rfl
    exact ⟨H.edgeParent_mem he, fun v hv => H.mem_edgeParent_of_mem he hv,
      fun W' hW' heW' => H.edgeParent_subset_of_mem_all hW' heW'⟩
  · rintro ⟨hW, heW, hmin⟩
    exact Finset.Subset.antisymm (H.edgeParent_subset_of_mem_all hW heW)
      (hmin (H.edgeParent e) (H.edgeParent_mem he) (fun v hv => H.mem_edgeParent_of_mem he hv))

/-- Every internal LP edge is either a bottom edge or a top edge (and not both). -/
theorem isBottomEdge_or_isTopEdge {e : Sym2 V} (he : H.IsInternalEdge e) :
    (H.IsBottomEdge e ∧ ¬ H.IsTopEdge e) ∨ (¬ H.IsBottomEdge e ∧ H.IsTopEdge e) := by
  have hp := H.edgeParent_mem he
  by_cases hpoly : H.edgeParent e ∈ H.polygonCuts
  · exact Or.inl ⟨⟨he, hpoly⟩, fun h => h.2.2 hpoly⟩
  · exact Or.inr ⟨fun h => hpoly h.2, ⟨he, hp, hpoly⟩⟩

/-- For any cut `S ∈ ℋ` and distinct children `u, v ∈ 𝒜(S)`, every edge in `E(u, v)` is an
internal LP edge with `p(e) = S`. -/
theorem edgeParent_eq_of_mem_topBundle {S u v : Finset V} (hS : S ∈ H.cuts)
    (hu : u ∈ H.children S) (hv : v ∈ H.children S) (huv : u ≠ v)
    {e : Sym2 V} (he : e ∈ H.topBundle u v) :
    H.IsInternalEdge e ∧ H.edgeParent e = S := by
  induction e using Sym2.ind with
  | _ a b =>
    rcases mem_edgesBetween.mp he with ⟨heE, ⟨ha, hb⟩ | ⟨hb, ha⟩⟩
    · have haS : a ∈ S := (H.child_ssubset hu).subset ha
      have hbS : b ∈ S := (H.child_ssubset hv).subset hb
      have hint : H.IsInternalEdge s(a, b) := H.isInternalEdge_iff.mpr ⟨heE,
        fun h => by rcases Sym2.mem_iff.mp h with rfl | rfl <;> exact H.u₀_not_mem S hS ‹_›,
        fun h => by rcases Sym2.mem_iff.mp h with rfl | rfl <;> exact H.v₀_not_mem S hS ‹_›⟩
      refine ⟨hint, (H.edgeParent_eq_iff hint).mpr ⟨hS, fun w hw => by
        rcases Sym2.mem_iff.mp hw with rfl | rfl <;> assumption, fun W hW heW => ?_⟩⟩
      rcases H.laminar S hS W hW with hSW | hWS | hdisj
      · exact hSW
      · by_cases hEq : W = S
        · exact hEq.symm.subset
        · obtain ⟨w, ⟨hw_child, hWw⟩, _⟩ :=
            H.exists_unique_child_superset hS hW (Finset.ssubset_iff_subset_ne.mpr ⟨hWS, hEq⟩)
          have hwu : w = u := by
            by_contra hne
            exact Finset.disjoint_left.mp (H.children_pairwiseDisjoint S hw_child hu hne)
              (hWw (heW a (Sym2.mem_mk_left a b))) ha
          have hwv : w = v := by
            by_contra hne
            exact Finset.disjoint_left.mp (H.children_pairwiseDisjoint S hw_child hv hne)
              (hWw (heW b (Sym2.mem_mk_right a b))) hb
          exact absurd (hwu.symm.trans hwv) huv
      · exact absurd (heW a (Sym2.mem_mk_left a b)) (Finset.disjoint_left.mp hdisj haS)
    · have haS : a ∈ S := (H.child_ssubset hv).subset ha
      have hbS : b ∈ S := (H.child_ssubset hu).subset hb
      have hint : H.IsInternalEdge s(a, b) := H.isInternalEdge_iff.mpr ⟨heE,
        fun h => by rcases Sym2.mem_iff.mp h with rfl | rfl <;> exact H.u₀_not_mem S hS ‹_›,
        fun h => by rcases Sym2.mem_iff.mp h with rfl | rfl <;> exact H.v₀_not_mem S hS ‹_›⟩
      refine ⟨hint, (H.edgeParent_eq_iff hint).mpr ⟨hS, fun w hw => by
        rcases Sym2.mem_iff.mp hw with rfl | rfl <;> assumption, fun W hW heW => ?_⟩⟩
      rcases H.laminar S hS W hW with hSW | hWS | hdisj
      · exact hSW
      · by_cases hEq : W = S
        · exact hEq.symm.subset
        · obtain ⟨w, ⟨hw_child, hWw⟩, _⟩ :=
            H.exists_unique_child_superset hS hW (Finset.ssubset_iff_subset_ne.mpr ⟨hWS, hEq⟩)
          have hwu : w = u := by
            by_contra hne
            exact Finset.disjoint_left.mp (H.children_pairwiseDisjoint S hw_child hu hne)
              (hWw (heW b (Sym2.mem_mk_right a b))) hb
          have hwv : w = v := by
            by_contra hne
            exact Finset.disjoint_left.mp (H.children_pairwiseDisjoint S hw_child hv hne)
              (hWw (heW a (Sym2.mem_mk_left a b))) ha
          exact absurd (hwu.symm.trans hwv) huv
      · exact absurd (heW a (Sym2.mem_mk_left a b)) (Finset.disjoint_left.mp hdisj haS)

/-- Characterization of `E→(S)` (`polygons.tex:1172`): an edge lies in `H.edgesAcross S` iff it
connects two distinct children `u, v ∈ 𝒜(S)`. -/
theorem mem_edgesAcross_iff {S : Finset V} (hS : S ∈ H.cuts) {e : Sym2 V} :
    e ∈ H.edgesAcross S ↔
      ∃ u ∈ H.children S, ∃ v ∈ H.children S, u ≠ v ∧ e ∈ H.topBundle u v := by
  unfold edgesAcross
  rw [mem_filter]
  constructor
  · rintro ⟨hint, hp⟩
    induction e using Sym2.ind with
    | _ a b =>
      have heE : s(a, b) ∈ H.E := (mem_sdiff.mp hint).1
      have hab : a ≠ b := Sym2.mk_isDiag_iff.not.mp (H.mem_E_not_isDiag heE)
      have haS : a ∈ S := hp ▸ H.mem_edgeParent_of_mem hint (Sym2.mem_mk_left a b)
      have hbS : b ∈ S := hp ▸ H.mem_edgeParent_of_mem hint (Sym2.mem_mk_right a b)
      have hcard : 2 ≤ S.card := by
        have hsub : ({a, b} : Finset V) ⊆ S := by
          intro w hw; rcases mem_insert.mp hw with rfl | hw
          · exact haS
          · exact (mem_singleton.mp hw) ▸ hbS
        have h2 : ({a, b} : Finset V).card = 2 := card_pair hab
        exact h2 ▸ card_le_card hsub
      rw [← H.biUnion_children_eq hS hcard] at haS hbS
      rcases mem_biUnion.mp haS with ⟨u, hu, hau⟩
      rcases mem_biUnion.mp hbS with ⟨v, hv, hbv⟩
      have huv : u ≠ v := by
        intro hEq
        subst hEq
        have hsub := H.edgeParent_subset_of_mem_all (e := s(a, b)) (H.children_subset_cuts S hu)
          (fun w hw => by rcases Sym2.mem_iff.mp hw with rfl | rfl <;> assumption)
        rw [hp] at hsub
        exact (H.child_ssubset hu).not_subset hsub
      exact ⟨u, hu, v, hv, huv, mem_edgesBetween.mpr ⟨heE, Or.inl ⟨hau, hbv⟩⟩⟩
  · rintro ⟨u, hu, v, hv, huv, he⟩
    exact H.edgeParent_eq_of_mem_topBundle hS hu hv huv he

/-- For a non-root cut `u ∈ ℋ` with parent `S = p(u)`, `δ↑(u) = E(u, Sᶜ)` (`polygons.tex:1170`). -/
theorem cutUp_eq_edgesBetween {u : Finset V} (hu : u ∈ H.cuts) (hne : u ≠ H.root) :
    H.cutUp u = edgesBetween H.E u (H.parent u)ᶜ :=
  cut_inter_cut_of_subset H.E (H.ssubset_parent hu hne).subset

/-- For a non-root cut `u ∈ ℋ` with parent `S = p(u)`, `δ→(u) = E(u, S \ u)`
(`polygons.tex:1171`). -/
theorem cutAcross_eq_edgesBetween {u : Finset V} (hu : u ∈ H.cuts) (hne : u ≠ H.root) :
    H.cutAcross u = edgesBetween H.E u (H.parent u \ u) :=
  cut_sdiff_cut_of_subset H.E (H.ssubset_parent hu hne).subset

/-- `δ(u) = δ↑(u) ⊔ δ→(u)` (`polygons.tex:1170–1171`). -/
theorem cut_eq_cutUp_union_cutAcross (u : Finset V) :
    cut H.E u = H.cutUp u ∪ H.cutAcross u := by
  unfold cutUp cutAcross
  ext e; simp only [mem_union, mem_inter, mem_sdiff]; tauto

theorem disjoint_cutUp_cutAcross (u : Finset V) :
    Disjoint (H.cutUp u) (H.cutAcross u) := by
  unfold cutUp cutAcross
  exact disjoint_sdiff_self_right.mono_left inter_subset_right

/-- Every edge in `δ→(u)` has edge parent `p(u)` (so `δ→(u) ⊆ E→(p(u))`). -/
theorem cutAcross_subset_edgesAcross_parent {u : Finset V} (hu : u ∈ H.cuts) (hne : u ≠ H.root) :
    H.cutAcross u ⊆ H.edgesAcross (H.parent u) := by
  have hpC : H.parent u ∈ H.cuts := H.parent_mem hu hne
  have hu_child : u ∈ H.children (H.parent u) := (H.mem_children_iff hpC).mpr ⟨hu, hne, rfl⟩
  have hcard : 2 ≤ (H.parent u).card := by
    have h1 : 1 ≤ u.card := card_pos.mpr (H.nonempty u hu)
    have hlt := card_lt_card (H.ssubset_parent hu hne)
    omega
  intro e he
  rw [H.cutAcross_eq_edgesBetween hu hne] at he
  rw [H.mem_edgesAcross_iff hpC]
  induction e using Sym2.ind with
  | _ a b =>
    rcases mem_edgesBetween.mp he with ⟨heE, ⟨ha, hb⟩ | ⟨hb, ha⟩⟩
    · rcases mem_sdiff.mp hb with ⟨hbP, hbu⟩
      rw [← H.biUnion_children_eq hpC hcard] at hbP
      rcases mem_biUnion.mp hbP with ⟨v, hv, hbv⟩
      have huv : u ≠ v := fun hEq => hbu (hEq ▸ hbv)
      exact ⟨u, hu_child, v, hv, huv, mem_edgesBetween.mpr ⟨heE, Or.inl ⟨ha, hbv⟩⟩⟩
    · rcases mem_sdiff.mp ha with ⟨haP, hau⟩
      rw [← H.biUnion_children_eq hpC hcard] at haP
      rcases mem_biUnion.mp haP with ⟨v, hv, hav⟩
      have huv : u ≠ v := fun hEq => hau (hEq ▸ hav)
      exact ⟨u, hu_child, v, hv, huv, mem_edgesBetween.mpr ⟨heE, Or.inr ⟨hb, hav⟩⟩⟩

/-- Every cut in `ℋ` has cut weight at least `2` when `x₀` is Held–Karp feasible. -/
theorem two_le_cut_of_isHeldKarpFeasible (hx₀ : IsHeldKarpFeasible x₀) {S : Finset V}
    (hS : S ∈ H.cuts) : 2 ≤ ∑ e ∈ cut H.E S, x₀ e :=
  (weightedGraphOfHeldKarp x₀ u₀ v₀ hx₀).two_le_cut' (H.nonempty S hS)
    (H.u₀_not_mem S hS) (H.v₀_not_mem S hS)

/-! ### Observation 4.32 (`obs:childofSD`) -/

/-- **Observation 4.32** (`obs:childofSD`, Section 4.5, `polygons.tex:1023–1025`):
For any polygon cut `S ∈ ℋ` with polygon partition `(A, B, C)` and any proper descendant `S' ∈ ℋ`
of `S` (`S' ⊊ S`), let `D = δ(S') ∩ δ(S)`. If `D` is nonempty, then `D` is contained in *exactly
one* of `A`, `B`, `C`.

Note: the printed text says "a descendant of `S`", meaning a proper descendant `S' ⊊ S` (for
`S' = S`, `D = δ(S) = A ∪ B ∪ C` is not contained in any single part). -/
theorem observation_4_32 {S S' : Finset V} (hS : S ∈ H.polygonCuts)
    (hdesc : H.IsProperDescendant S' S)
    (hD : (cut H.E S' ∩ cut H.E S).Nonempty) :
    let D := cut H.E S' ∩ cut H.E S
    (D ⊆ H.polyA S ∧ ¬ D ⊆ H.polyB S ∧ ¬ D ⊆ H.polyC S) ∨
    (¬ D ⊆ H.polyA S ∧ D ⊆ H.polyB S ∧ ¬ D ⊆ H.polyC S) ∨
    (¬ D ⊆ H.polyA S ∧ ¬ D ⊆ H.polyB S ∧ D ⊆ H.polyC S) := by
  intro D
  have hSC : S ∈ H.cuts := H.polygonCuts_subset hS
  obtain ⟨u, ⟨hu_child, hS'u⟩, _⟩ := H.exists_unique_child_superset hSC hdesc.1 hdesc.2.2
  have hD_eq : D = edgesBetween H.E S' Sᶜ := cut_inter_cut_of_subset H.E hdesc.2.2.subset
  have hD_sub_u : D ⊆ edgesBetween H.E u Sᶜ := by
    rw [hD_eq]
    exact edgesBetween_mono hS'u subset_rfl
  obtain ⟨e₀, he₀⟩ := hD
  have hnot_of_disj : ∀ {X Y : Finset (Sym2 V)}, D ⊆ X → Disjoint X Y → ¬ D ⊆ Y :=
    fun hDX hXY hDY => Finset.disjoint_left.mp hXY (hDX he₀) (hDY he₀)
  by_cases huA : u = H.polyFirst S
  · left
    have hDA : D ⊆ H.polyA S := by
      unfold polyA; rw [edgesBetween_comm, ← huA]; exact hD_sub_u
    exact ⟨hDA, hnot_of_disj hDA (H.disjoint_polyA_polyB hS),
      hnot_of_disj hDA (H.disjoint_polyA_polyC S)⟩
  · by_cases huB : u = H.polyLast S
    · right; left
      have hDB : D ⊆ H.polyB S := by
        unfold polyB; rw [← huB]; exact hD_sub_u
      exact ⟨hnot_of_disj hDB (H.disjoint_polyA_polyB hS).symm, hDB,
        hnot_of_disj hDB (H.disjoint_polyB_polyC S)⟩
    · right; right
      have hdisj_uA : Disjoint (edgesBetween H.E u Sᶜ) (H.polyA S) := by
        unfold polyA; rw [edgesBetween_comm H.E Sᶜ (H.polyFirst S)]
        exact disjoint_edgesBetween_left
          (H.children_pairwiseDisjoint S hu_child (H.polyFirst_mem_children hS) huA)
          (disjoint_compl_right.mono_left (H.child_ssubset hu_child).subset)
      have hdisj_uB : Disjoint (edgesBetween H.E u Sᶜ) (H.polyB S) := by
        unfold polyB
        exact disjoint_edgesBetween_left
          (H.children_pairwiseDisjoint S hu_child (H.polyLast_mem_children hS) huB)
          (disjoint_compl_right.mono_left (H.child_ssubset hu_child).subset)
      have hDC : D ⊆ H.polyC S := by
        intro e he
        unfold polyC
        refine mem_sdiff.mpr ⟨(mem_inter.mp he).2, fun hAB => ?_⟩
        rcases mem_union.mp hAB with hA | hB
        · exact Finset.disjoint_left.mp hdisj_uA (hD_sub_u he) hA
        · exact Finset.disjoint_left.mp hdisj_uB (hD_sub_u he) hB
      exact ⟨hnot_of_disj hDC (H.disjoint_polyA_polyC S).symm,
        hnot_of_disj hDC (H.disjoint_polyB_polyC S).symm, hDC⟩

end MetricTSP.Hierarchy

end -- public section
