module

public import MetricTSP.Hierarchy.Components
public import MetricTSP.Cuts.NearMinCuts

import MetricTSP.Cuts.Basic
import Mathlib.Tactic.Linarith

/-!
# Hierarchy construction, Fact 4.34, and Observation 4.35 (Section 4.5)

Formalization of the hierarchy construction (`polygons.tex:1059–1070`), **Fact 4.34**
(`polygons.tex:1089–1097`), and **Observation 4.35** (`polygons.tex:1102–1107`):

* `nonTrianglePolygonCuts P η hη`: vertex sets `poly.vertexSet` of all polygon components
  (`|𝒞| ≥ 2`).
* `triangleCuts P η hη`: cuts `S ∈ constructedCuts P η hη` with exactly two children in `ℋ`.
* `constructedPolygonCuts P η hη` and `constructedPolyOrder P η hη`: the polygon cuts (non-triangle
  polygons plus triangles) and their left-to-right child orderings along `OPT`.
* `constructedHierarchy` and `fact_4_34`: for `0 ≤ η < 1` and `14 η ≤ ε_η`, the constructed
  family is a valid `Hierarchy P.x₀ P.u₀ P.v₀ ε_η` (using Lemmas 4.16 and 4.19, Theorem 4.9,
  Lemma 2.7, and the laminarity and child-structure results of `MetricTSP/Hierarchy/Components.lean`).
* Bridge lemmas connecting `constructedHierarchy` with each `poly : Polygon P η` (`polyA = partA`,
  `polyB = partB`, `polyC = partC`, happiness equivalence) and with each triangle cut `S = X ∪ Y`.
* `IsInteriorOptEdge` and `observation_4_35`: every cut in the constructed hierarchy is a
  contiguous `OPT`-interval, and every `OPT` edge is interior to at most one polygon or triangle
  cut in the hierarchy.
-/

namespace MetricTSP

open Finset

@[expose] public section

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The vertex sets `poly.vertexSet` of all non-triangle polygon components (`|𝒞| ≥ 2`). -/
noncomputable def nonTrianglePolygonCuts (P : PolygonSetting V) (η : ℝ) (hη : η < 1) :
    Finset (Finset V) :=
  (polygonComponents P η).attach.image fun ⟨𝒞, h𝒞⟩ => (polygonOfComp P η hη 𝒞 h𝒞).vertexSet

/-- The triangle cuts: cuts in `constructedCuts P η hη` with exactly two children
(`polygons.tex:1069`). -/
noncomputable def triangleCuts (P : PolygonSetting V) (η : ℝ) (hη : η < 1) :
    Finset (Finset V) :=
  (constructedCuts P η hη).filter fun S =>
    (laminarChildren (constructedCuts P η hη) S).card = 2

/-- All polygon cuts (non-triangle polygons and triangles) of the constructed hierarchy
(`polygons.tex:1068–1069`). -/
noncomputable def constructedPolygonCuts (P : PolygonSetting V) (η : ℝ) (hη : η < 1) :
    Finset (Finset V) :=
  nonTrianglePolygonCuts P η hη ∪ triangleCuts P η hη

/-- Ordered list of children for a polygon or triangle cut in the constructed hierarchy:
* for a non-triangle polygon cut `S = poly.vertexSet`, the atoms `[a₁, …, a_{m-1}]`;
* for a triangle cut `S` with two children `{X, Y}`, `[X, Y]` ordered left-to-right along `OPT`;
* `[]` otherwise. -/
noncomputable def constructedPolyOrder (P : PolygonSetting V) (η : ℝ) (hη : η < 1)
    (S : Finset V) : List (Finset V) := by
  classical
  exact if hpoly : ∃ poly : Polygon P η, S = poly.vertexSet then
    let poly := hpoly.choose
    (List.range' 1 (poly.m - 1)).map poly.atom
  else if htri : (laminarChildren (constructedCuts P η hη) S).card = 2 then
    let h2 := Finset.card_eq_two.mp htri
    let X := h2.choose
    let Y := h2.choose_spec.choose
    if P.leftEnd X ≤ P.leftEnd Y then [X, Y] else [Y, X]
  else []

/-- **Observation 4.35** (`polygons.tex:1105`): an `OPT` edge `e` is *interior* to a polygon (or
triangle) cut `S ∈ H.polygonCuts` with ordered children `u₁, …, u_{m-1}` if `e` lies in
`E*(u_i, u_{i+1})` for some `1 ≤ i < m - 1`. -/
def IsInteriorOptEdge (P : PolygonSetting V) {ε_η : ℝ}
    (H : Hierarchy P.x₀ P.u₀ P.v₀ ε_η) (S : Finset V) (e : Sym2 V) : Prop :=
  S ∈ H.polygonCuts ∧
    ∃ (i : ℕ) (hi : i + 1 < (H.polyOrder S).length),
      e ∈ edgesBetween P.Eopt ((H.polyOrder S)[i]'(by omega)) ((H.polyOrder S)[i + 1]'hi)

end -- @[expose] public section

public section

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ### Helper lemmas for the polygon and triangle child orderings -/

theorem mem_nonTrianglePolygonCuts_iff {P : PolygonSetting V} {η : ℝ} (hη : η < 1)
    {S : Finset V} :
    S ∈ nonTrianglePolygonCuts P η hη ↔ ∃ poly : Polygon P η, S = poly.vertexSet := by
  unfold nonTrianglePolygonCuts
  simp only [mem_image, mem_attach, true_and, Subtype.exists]
  constructor
  · rintro ⟨𝒞, h𝒞, rfl⟩
    exact ⟨polygonOfComp P η hη 𝒞 h𝒞, rfl⟩
  · rintro ⟨poly, rfl⟩
    have h𝒞 : poly.C ∈ polygonComponents P η :=
      mem_filter.mpr ⟨isCrossingComponent_iff_mem_crossingComponents.mp poly.isComp, poly.two_le_card⟩
    exact ⟨poly.C, h𝒞, rfl⟩

theorem disjoint_nonTrianglePolygonCuts_triangleCuts {P : PolygonSetting V} {η : ℝ} (hη : η < 1) :
    Disjoint (nonTrianglePolygonCuts P η hη) (triangleCuts P η hη) := by
  rw [Finset.disjoint_left]
  intro S hpoly htri
  obtain ⟨poly, rfl⟩ := (mem_nonTrianglePolygonCuts_iff hη).mp hpoly
  have hcard2 : (laminarChildren (constructedCuts P η hη) poly.vertexSet).card = 2 :=
    (mem_filter.mp htri).2
  rw [children_polygon_vertexSet hη poly] at hcard2
  have hinj : Set.InjOn poly.atom (Finset.Ico 1 poly.m : Set ℕ) := by
    intro i hi j hj hEq
    have hi' := mem_Ico.mp hi
    have hj' := mem_Ico.mp hj
    by_contra hne
    obtain ⟨v, hv⟩ := poly.atom_nonempty hi'.2
    exact Finset.disjoint_left.mp (poly.atom_disjoint hi'.2 hj'.2 hne) hv (hEq ▸ hv)
  rw [card_image_of_injOn hinj, Nat.card_Ico] at hcard2
  have := poly.four_le_m
  omega

theorem constructedPolyOrder_of_polygon {P : PolygonSetting V} {η : ℝ} (hη : η < 1)
    (poly : Polygon P η) :
    constructedPolyOrder P η hη poly.vertexSet = (List.range' 1 (poly.m - 1)).map poly.atom := by
  have hex : ∃ p : Polygon P η, poly.vertexSet = p.vertexSet := ⟨poly, rfl⟩
  unfold constructedPolyOrder
  rw [dite_eq_left_of_eq_true (eq_true hex)]
  have hC : hex.choose.C = poly.C := polygon_vertexSet_injective _ _ hex.choose_spec.symm
  have hp : hex.choose = poly := by
    cases h1 : hex.choose; cases poly
    simp only [h1] at hC
    subst hC
    rfl
  rw [hp]

private theorem biUnion_laminarChildren_constructedCuts {P : PolygonSetting V} {η : ℝ}
    (hη0 : 0 ≤ η) (hη : η < 1) {S : Finset V} (hS : S ∈ constructedCuts P η hη)
    (hcard : 2 ≤ S.card) :
    (laminarChildren (constructedCuts P η hη) S).biUnion id = S := by
  apply Finset.Subset.antisymm
  · intro v hv
    rcases mem_biUnion.mp hv with ⟨u, hu, hvu⟩
    exact (mem_filter.mp hu).2.1.subset hvu
  · intro v hv
    have hvu₀ : v ≠ P.u₀ := fun h => u₀_not_mem_constructedCuts hη hS (h ▸ hv)
    have hvv₀ : v ≠ P.v₀ := fun h => v₀_not_mem_constructedCuts hη hS (h ▸ hv)
    have hvC : ({v} : Finset V) ∈ constructedCuts P η hη :=
      singleton_mem_constructedCuts hη0 hη hvu₀ hvv₀
    have hvss : ({v} : Finset V) ⊂ S := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨singleton_subset_iff.mpr hv, fun hEq => ?_⟩
      rw [← hEq, card_singleton] at hcard; omega
    let cand := (constructedCuts P η hη).filter fun W => ({v} : Finset V) ⊆ W ∧ W ⊂ S
    have hcand_ne : cand.Nonempty := ⟨{v}, mem_filter.mpr ⟨hvC, subset_rfl, hvss⟩⟩
    obtain ⟨u, hu_mem, hu_max⟩ := cand.exists_max_image Finset.card hcand_ne
    rcases mem_filter.mp hu_mem with ⟨huC, hvu, huS⟩
    have hu_child : u ∈ laminarChildren (constructedCuts P η hη) S := by
      refine mem_filter.mpr ⟨huC, huS, fun W hW huW hWS => ?_⟩
      have hle := hu_max W (mem_filter.mpr ⟨hW, hvu.trans huW.subset, hWS⟩)
      have hlt := card_lt_card huW
      omega
    exact mem_biUnion.mpr ⟨u, hu_child, singleton_subset_iff.mp hvu⟩

/-- Structure of a triangle cut `S ∈ triangleCuts P η hη`: its `constructedPolyOrder` is `[X, Y]`
where `X, Y` are its two disjoint children with `X ∪ Y = S`, `P.rightEnd X = P.leftEnd Y`, and
`X, Y, S` are contiguous OPT-intervals. -/
theorem triangle_order_spec {P : PolygonSetting V} {η : ℝ} (hη0 : 0 ≤ η) (hη : η < 1)
    {S : Finset V} (hS : S ∈ triangleCuts P η hη) :
    ∃ X Y : Finset V,
      constructedPolyOrder P η hη S = [X, Y] ∧
      laminarChildren (constructedCuts P η hη) S = {X, Y} ∧
      X ≠ Y ∧ Disjoint X Y ∧ X ∪ Y = S ∧
      X ∈ constructedCuts P η hη ∧ Y ∈ constructedCuts P η hη ∧
      P.leftEnd X < P.leftEnd Y ∧ P.rightEnd X = P.leftEnd Y := by
  have hSC : S ∈ constructedCuts P η hη := (mem_filter.mp hS).1
  have hcard2 : (laminarChildren (constructedCuts P η hη) S).card = 2 := (mem_filter.mp hS).2
  have hnot_poly : ¬ ∃ poly : Polygon P η, S = poly.vertexSet := by
    intro hex
    have hmem := (mem_nonTrianglePolygonCuts_iff hη).mpr hex
    exact Finset.disjoint_left.mp (disjoint_nonTrianglePolygonCuts_triangleCuts hη) hmem hS
  have h2 := Finset.card_eq_two.mp hcard2
  set A := h2.choose
  set B := h2.choose_spec.choose
  have hAB_ne : A ≠ B := h2.choose_spec.choose_spec.1
  have hch_eq : laminarChildren (constructedCuts P η hη) S = {A, B} := h2.choose_spec.choose_spec.2
  have hA_ch : A ∈ laminarChildren (constructedCuts P η hη) S := by rw [hch_eq]; simp
  have hB_ch : B ∈ laminarChildren (constructedCuts P η hη) S := by rw [hch_eq]; simp
  have hAC : A ∈ constructedCuts P η hη := (mem_filter.mp hA_ch).1
  have hBC : B ∈ constructedCuts P η hη := (mem_filter.mp hB_ch).1
  have hdisjAB : Disjoint A B := by
    rcases laminar_constructedCuts hη A hAC B hBC with hsub | hsub | hdisj
    · exact absurd (mem_filter.mp hB_ch).2.1
        ((mem_filter.mp hA_ch).2.2 B hBC (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hAB_ne⟩))
    · exact absurd (mem_filter.mp hA_ch).2.1
        ((mem_filter.mp hB_ch).2.2 A hAC (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hAB_ne.symm⟩))
    · exact hdisj
  have hScard : 2 ≤ S.card := by
    have h1 : 1 ≤ A.card := card_pos.mpr (nonempty_of_mem_constructedCuts hη hAC)
    have hlt := card_lt_card (mem_filter.mp hA_ch).2.1
    omega
  have hunionAB : A ∪ B = S := by
    have hU := biUnion_laminarChildren_constructedCuts hη0 hη hSC hScard
    rw [hch_eq, biUnion_insert, singleton_biUnion] at hU
    exact hU
  -- Interval endpoint facts for disjoint OPT-intervals `X, Y` with `X ∪ Y = S`
  have h_adj : ∀ {X Y : Finset V},
      P.IsOptInterval X → P.IsOptInterval Y → P.IsOptInterval S →
      Disjoint X Y → X ∪ Y = S → P.leftEnd X ≤ P.leftEnd Y →
      P.leftEnd X < P.leftEnd Y ∧ P.rightEnd X = P.leftEnd Y := by
    intro X Y hIX hIY hIS hd hU hle
    have hX := P.eq_interval_leftEnd_rightEnd hIX
    have hY := P.eq_interval_leftEnd_rightEnd hIY
    have hS' := P.eq_interval_leftEnd_rightEnd hIS
    have h3 := P.three_le_card
    have hd_int : P.rightEnd X ≤ P.leftEnd Y ∨ P.rightEnd Y ≤ P.leftEnd X ∨
        P.rightEnd X ≤ P.leftEnd X ∨ P.rightEnd Y ≤ P.leftEnd Y := by
      have := (P.interval_disjoint_iff (a := P.leftEnd X) (b := P.rightEnd X)
        (c := P.leftEnd Y) (d := P.rightEnd Y) (by omega)).mp
        (by rw [← hX.2.2.2, ← hY.2.2.2]; exact hd)
      exact this
    have hle_rx_ly : P.rightEnd X ≤ P.leftEnd Y := by omega
    refine ⟨by omega, ?_⟩
    by_contra hne
    have hlt : P.rightEnd X < P.leftEnd Y := by omega
    have hsubX : P.leftEnd S ≤ P.leftEnd X ∧ P.rightEnd X ≤ P.rightEnd S :=
      (P.interval_subset_iff (c := P.leftEnd S) (d := P.rightEnd S) hX.2.1 (by omega)).mp
        (by rw [← hX.2.2.2, ← hS'.2.2.2, ← hU]; exact subset_union_left)
    have hsubY : P.leftEnd S ≤ P.leftEnd Y ∧ P.rightEnd Y ≤ P.rightEnd S :=
      (P.interval_subset_iff (c := P.leftEnd S) (d := P.rightEnd S) hY.2.1 (by omega)).mp
        (by rw [← hY.2.2.2, ← hS'.2.2.2, ← hU]; exact subset_union_right)
    let v := P.pos.symm ⟨P.rightEnd X, by omega⟩
    have hvS : v ∈ S := by
      rw [hS'.2.2.2, P.mem_interval]; simp [v]; omega
    rw [← hU, mem_union] at hvS
    rcases hvS with hvX | hvY
    · rw [hX.2.2.2, P.mem_interval] at hvX; simp [v] at hvX
    · rw [hY.2.2.2, P.mem_interval] at hvY; simp [v] at hvY; omega
  have hord : constructedPolyOrder P η hη S =
      if P.leftEnd A ≤ P.leftEnd B then [A, B] else [B, A] := by
    unfold constructedPolyOrder
    rw [dite_eq_right_of_eq_false (eq_false hnot_poly),
      dite_eq_left_of_eq_true (eq_true hcard2)]
  have hIA := isOptInterval_of_mem_constructedCuts hη hAC
  have hIB := isOptInterval_of_mem_constructedCuts hη hBC
  have hIS := isOptInterval_of_mem_constructedCuts hη hSC
  by_cases hle : P.leftEnd A ≤ P.leftEnd B
  · obtain ⟨hlt, hadj⟩ := h_adj hIA hIB hIS hdisjAB hunionAB hle
    exact ⟨A, B, by rw [hord, ite_eq_left_iff.mpr fun h => absurd hle h],
      hch_eq, hAB_ne, hdisjAB, hunionAB, hAC, hBC, hlt, hadj⟩
  · have hle' : P.leftEnd B ≤ P.leftEnd A := by omega
    obtain ⟨hlt, hadj⟩ := h_adj hIB hIA hIS hdisjAB.symm (by rw [union_comm]; exact hunionAB) hle'
    exact ⟨B, A, by rw [hord, ite_eq_right_iff.mpr fun h => absurd h hle],
      by rw [hch_eq, pair_comm], hAB_ne.symm, hdisjAB.symm,
      by rw [union_comm]; exact hunionAB, hBC, hAC, hlt, hadj⟩

/-! ### Fact 4.34: the constructed hierarchy is a valid `Hierarchy` -/

/-- **Fact 4.34** (`polygons.tex:1059–1097`): for `0 ≤ η < 1` and `14 η ≤ ε_η`, the hierarchy
constructed from the connected components of `P.cutsCrossedAtMostOnce η` and the triangles is a
valid `Hierarchy P.x₀ P.u₀ P.v₀ ε_η`. -/
noncomputable def constructedHierarchy (P : PolygonSetting V) {η ε_η : ℝ}
    (hη0 : 0 ≤ η) (hη : η < 1) (hε : 14 * η ≤ ε_η) :
    Hierarchy P.x₀ P.u₀ P.v₀ ε_η where
  cuts := constructedCuts P η hη
  laminar := laminar_constructedCuts hη
  nonempty := fun _ hS => nonempty_of_mem_constructedCuts hη hS
  u₀_not_mem := fun _ hS => u₀_not_mem_constructedCuts hη hS
  v₀_not_mem := fun _ hS => v₀_not_mem_constructedCuts hη hS
  nearMinCut := fun S hS =>
    (isNearMinCut_lpEdges_iff_polygonSetting P ε_η S).mpr
      (isNearMinCut_of_mem_constructedCuts hη0 hη hε hS)
  root_mem := root_mem_constructedCuts hη0 hη
  singleton_mem := fun _ hu hv => singleton_mem_constructedCuts hη0 hη hu hv
  polygonCuts := constructedPolygonCuts P η hη
  polygonCuts_subset := by
    intro S hS
    rcases mem_union.mp hS with hpoly | htri
    · obtain ⟨poly, rfl⟩ := (mem_nonTrianglePolygonCuts_iff hη).mp hpoly
      exact (mem_constructedCuts_iff hη).mpr (Or.inr (Or.inl ⟨poly, rfl⟩))
    · exact (mem_filter.mp htri).1
  two_children_isPolygon := fun S hS h2 =>
    mem_union_right _ (mem_filter.mpr ⟨hS, h2⟩)
  polyOrder := constructedPolyOrder P η hη
  polyOrder_nodup := by
    intro S hS
    rcases mem_union.mp hS with hpoly | htri
    · obtain ⟨poly, rfl⟩ := (mem_nonTrianglePolygonCuts_iff hη).mp hpoly
      rw [constructedPolyOrder_of_polygon hη poly, List.nodup_map_iff_inj_on (List.nodup_range')]
      intro i hi j hj hEq
      have hi' := List.mem_range'_1.mp hi
      have hj' := List.mem_range'_1.mp hj
      have hm := poly.four_le_m
      by_contra hne
      obtain ⟨v, hv⟩ := poly.atom_nonempty (by omega : i < poly.m)
      exact Finset.disjoint_left.mp (poly.atom_disjoint (by omega) (by omega) hne) hv (hEq ▸ hv)
    · obtain ⟨X, Y, hord, _, hne, _, _, _, _, _, _⟩ := triangle_order_spec hη0 hη htri
      rw [hord]
      simp [hne]
  polyOrder_toFinset := by
    intro S hS
    rcases mem_union.mp hS with hpoly | htri
    · obtain ⟨poly, rfl⟩ := (mem_nonTrianglePolygonCuts_iff hη).mp hpoly
      have hm := poly.four_le_m
      rw [constructedPolyOrder_of_polygon hη poly, children_polygon_vertexSet hη poly]
      ext u
      simp only [List.mem_toFinset, List.mem_map, List.mem_range'_1, mem_image, mem_Ico]
      constructor
      · rintro ⟨i, ⟨hi1, hi2⟩, rfl⟩; exact ⟨i, ⟨hi1, by omega⟩, rfl⟩
      · rintro ⟨i, ⟨hi1, hi2⟩, rfl⟩; exact ⟨i, ⟨hi1, by omega⟩, rfl⟩
    · obtain ⟨X, Y, hord, hch, _, _, _, _, _, _, _⟩ := triangle_order_spec hη0 hη htri
      rw [hord, hch]
      ext u; simp
  polyOrder_two_le_length := by
    intro S hS
    rcases mem_union.mp hS with hpoly | htri
    · obtain ⟨poly, rfl⟩ := (mem_nonTrianglePolygonCuts_iff hη).mp hpoly
      have hm := poly.four_le_m
      rw [constructedPolyOrder_of_polygon hη poly, List.length_map, List.length_range']
      omega
    · obtain ⟨X, Y, hord, _, _, _, _, _, _, _, _⟩ := triangle_order_spec hη0 hη htri
      rw [hord]; simp
  poly_A_ge := by
    intro S hS
    rw [lpEdges_eq_polygonSetting_E P, sum_x₀_eq_sum_polygonSetting_x P (edgesBetween_subset _ _ _)]
    rcases mem_union.mp hS with hpoly | htri
    · obtain ⟨poly, rfl⟩ := (mem_nonTrianglePolygonCuts_iff hη).mp hpoly
      have hm := poly.four_le_m
      have h0 : (constructedPolyOrder P η hη poly.vertexSet)[0]'(by
          rw [constructedPolyOrder_of_polygon hη poly, List.length_map, List.length_range']; omega) =
          poly.atom 1 := by
        simp [constructedPolyOrder_of_polygon hη poly]
      rw [h0, poly.vertexSet_compl]
      have h49 := (poly.theorem_4_9 hε).1 0 (by omega)
      have hmod : (0 + 1) % poly.m = 1 := Nat.mod_eq_of_lt (by omega)
      rw [hmod] at h49
      exact h49
    · obtain ⟨X, Y, hord, _, _, hdisj, hunion, hXC, hYC, _, _⟩ := triangle_order_spec hη0 hη htri
      have h0 : (constructedPolyOrder P η hη S)[0]'(by rw [hord]; simp) = X := by
        simp [hord]
      rw [h0]
      have hSC : S ∈ constructedCuts P η hη := (mem_filter.mp htri).1
      have hS_ge : 2 ≤ ∑ e ∈ cut P.E S, P.x e :=
        P.graphX.two_le_cut' (nonempty_of_mem_constructedCuts hη hSC)
          (u₀_not_mem_constructedCuts hη hSC) (v₀_not_mem_constructedCuts hη hSC)
      have hY_ss : Y ⊂ S := by
        refine Finset.ssubset_iff_subset_ne.mpr ⟨by rw [← hunion]; exact subset_union_right, ?_⟩
        intro hEq
        obtain ⟨v, hv⟩ := nonempty_of_mem_constructedCuts hη hXC
        exact Finset.disjoint_left.mp hdisj hv (hEq.symm ▸ (hunion ▸ mem_union_left Y hv))
      have h27 := (lemma_2_7 P.graphX (nonempty_of_mem_constructedCuts hη hYC) hY_ss
        (u₀_not_mem_constructedCuts hη hSC) (v₀_not_mem_constructedCuts hη hSC)
        (isNearMinCut_of_mem_constructedCuts hη0 hη hε hYC)
        (isNearMinCut_of_mem_constructedCuts hη0 hη hε hSC)).2.1
      change ∑ e ∈ edgesBetween P.E Y Sᶜ, P.x e ≤ 1 + ε_η at h27
      have hcut_split : ∑ e ∈ cut P.E S, P.x e =
          ∑ e ∈ edgesBetween P.E X Sᶜ, P.x e + ∑ e ∈ edgesBetween P.E Y Sᶜ, P.x e := by
        rw [cut_eq_edgesBetween_compl, ← hunion, edgesBetween_union_left, sum_union]
        exact disjoint_edgesBetween_left hdisj
          (disjoint_compl_right.mono_left subset_union_left)
      rw [edgesBetween_comm]
      linarith
  poly_B_ge := by
    intro S hS
    rw [lpEdges_eq_polygonSetting_E P, sum_x₀_eq_sum_polygonSetting_x P (edgesBetween_subset _ _ _)]
    rcases mem_union.mp hS with hpoly | htri
    · obtain ⟨poly, rfl⟩ := (mem_nonTrianglePolygonCuts_iff hη).mp hpoly
      have hm := poly.four_le_m
      have hlast : (constructedPolyOrder P η hη poly.vertexSet)[
          (constructedPolyOrder P η hη poly.vertexSet).length - 1]'(by
          rw [constructedPolyOrder_of_polygon hη poly, List.length_map, List.length_range']; omega) =
          poly.atom (poly.m - 1) := by
        simp only [constructedPolyOrder_of_polygon hη poly, List.length_map, List.length_range',
          List.getElem_map, List.getElem_range']
        congr 1; omega
      rw [hlast, poly.vertexSet_compl]
      have h49 := (poly.theorem_4_9 hε).1 (poly.m - 1) (by omega)
      have hmod : (poly.m - 1 + 1) % poly.m = 0 := by
        rw [Nat.sub_add_cancel (by omega), Nat.mod_self]
      rw [hmod] at h49
      exact h49
    · obtain ⟨X, Y, hord, _, _, hdisj, hunion, hXC, hYC, _, _⟩ := triangle_order_spec hη0 hη htri
      have hlast : (constructedPolyOrder P η hη S)[
          (constructedPolyOrder P η hη S).length - 1]'(by rw [hord]; simp) = Y := by
        simp [hord]
      rw [hlast]
      have hSC : S ∈ constructedCuts P η hη := (mem_filter.mp htri).1
      have hS_ge : 2 ≤ ∑ e ∈ cut P.E S, P.x e :=
        P.graphX.two_le_cut' (nonempty_of_mem_constructedCuts hη hSC)
          (u₀_not_mem_constructedCuts hη hSC) (v₀_not_mem_constructedCuts hη hSC)
      have hX_ss : X ⊂ S := by
        refine Finset.ssubset_iff_subset_ne.mpr ⟨by rw [← hunion]; exact subset_union_left, ?_⟩
        intro hEq
        obtain ⟨v, hv⟩ := nonempty_of_mem_constructedCuts hη hYC
        exact Finset.disjoint_right.mp hdisj hv (hEq.symm ▸ (hunion ▸ mem_union_right X hv))
      have h27 := (lemma_2_7 P.graphX (nonempty_of_mem_constructedCuts hη hXC) hX_ss
        (u₀_not_mem_constructedCuts hη hSC) (v₀_not_mem_constructedCuts hη hSC)
        (isNearMinCut_of_mem_constructedCuts hη0 hη hε hXC)
        (isNearMinCut_of_mem_constructedCuts hη0 hη hε hSC)).2.1
      change ∑ e ∈ edgesBetween P.E X Sᶜ, P.x e ≤ 1 + ε_η at h27
      have hcut_split : ∑ e ∈ cut P.E S, P.x e =
          ∑ e ∈ edgesBetween P.E X Sᶜ, P.x e + ∑ e ∈ edgesBetween P.E Y Sᶜ, P.x e := by
        rw [cut_eq_edgesBetween_compl, ← hunion, edgesBetween_union_left, sum_union]
        exact disjoint_edgesBetween_left hdisj
          (disjoint_compl_right.mono_left subset_union_left)
      linarith
  poly_adj_ge := by
    intro S hS i hi
    rw [lpEdges_eq_polygonSetting_E P, sum_x₀_eq_sum_polygonSetting_x P (edgesBetween_subset _ _ _)]
    rcases mem_union.mp hS with hpoly | htri
    · obtain ⟨poly, rfl⟩ := (mem_nonTrianglePolygonCuts_iff hη).mp hpoly
      have hm := poly.four_le_m
      have hlen : (constructedPolyOrder P η hη poly.vertexSet).length = poly.m - 1 := by
        rw [constructedPolyOrder_of_polygon hη poly, List.length_map, List.length_range']
      have hi_lt : i + 1 < poly.m - 1 := by omega
      have h1 : (constructedPolyOrder P η hη poly.vertexSet)[i]'(by omega) = poly.atom (1 + i) := by
        simp [constructedPolyOrder_of_polygon hη poly]
      have h2 : (constructedPolyOrder P η hη poly.vertexSet)[i + 1]'hi =
          poly.atom (1 + (i + 1)) := by
        simp [constructedPolyOrder_of_polygon hη poly]
      rw [h1, h2]
      have h49 := (poly.theorem_4_9 hε).1 (1 + i) (by omega)
      have hmod : (1 + i + 1) % poly.m = 1 + (i + 1) := Nat.mod_eq_of_lt (by omega)
      rw [hmod] at h49
      exact h49
    · obtain ⟨X, Y, hord, _, _, hdisj, hunion, hXC, hYC, _, _⟩ := triangle_order_spec hη0 hη htri
      have hlen : (constructedPolyOrder P η hη S).length = 2 := by rw [hord]; simp
      have hi0 : i = 0 := by omega
      subst hi0
      have h1 : (constructedPolyOrder P η hη S)[0]'(by omega) = X := by simp [hord]
      have h2 : (constructedPolyOrder P η hη S)[1]'hi = Y := by simp [hord]
      rw [h1, h2]
      have hSC : S ∈ constructedCuts P η hη := (mem_filter.mp htri).1
      have hX2 : 2 ≤ ∑ e ∈ cut P.E X, P.x e :=
        P.graphX.two_le_cut' (nonempty_of_mem_constructedCuts hη hXC)
          (u₀_not_mem_constructedCuts hη hXC) (v₀_not_mem_constructedCuts hη hXC)
      have hY2 : 2 ≤ ∑ e ∈ cut P.E Y, P.x e :=
        P.graphX.two_le_cut' (nonempty_of_mem_constructedCuts hη hYC)
          (u₀_not_mem_constructedCuts hη hYC) (v₀_not_mem_constructedCuts hη hYC)
      have hSnmc : ∑ e ∈ cut P.E S, P.x e ≤ 2 + ε_η :=
        isNearMinCut_of_mem_constructedCuts hη0 hη hε hSC
      have hid := sum_cut_add_of_disjoint P.E P.x hdisj
      rw [hunion] at hid
      linarith
  poly_C_le := by
    intro S hS
    rw [lpEdges_eq_polygonSetting_E P,
      sum_x₀_eq_sum_polygonSetting_x P (sdiff_subset.trans (cut_subset _ _))]
    rcases mem_union.mp hS with hpoly | htri
    · obtain ⟨poly, rfl⟩ := (mem_nonTrianglePolygonCuts_iff hη).mp hpoly
      have hm := poly.four_le_m
      have h0 : (constructedPolyOrder P η hη poly.vertexSet)[0]'(by
          rw [constructedPolyOrder_of_polygon hη poly, List.length_map, List.length_range']; omega) =
          poly.atom 1 := by
        simp [constructedPolyOrder_of_polygon hη poly]
      have hlast : (constructedPolyOrder P η hη poly.vertexSet)[
          (constructedPolyOrder P η hη poly.vertexSet).length - 1]'(by
          rw [constructedPolyOrder_of_polygon hη poly, List.length_map, List.length_range']; omega) =
          poly.atom (poly.m - 1) := by
        simp only [constructedPolyOrder_of_polygon hη poly, List.length_map, List.length_range',
          List.getElem_map, List.getElem_range']
        congr 1; omega
      rw [h0, hlast, poly.vertexSet_compl, edgesBetween_comm P.E (poly.atom 0) (poly.atom 1)]
      change ∑ e ∈ poly.partC, P.x e ≤ ε_η
      rw [poly.partC_eq_edgesBetween_mid, edgesBetween_comm]
      exact (poly.theorem_4_9 hε).2.2
    · obtain ⟨X, Y, hord, _, _, _, hunion, _, _, _, _⟩ := triangle_order_spec hη0 hη htri
      have h0 : (constructedPolyOrder P η hη S)[0]'(by rw [hord]; simp) = X := by simp [hord]
      have hlast : (constructedPolyOrder P η hη S)[
          (constructedPolyOrder P η hη S).length - 1]'(by rw [hord]; simp) = Y := by
        simp [hord]
      rw [h0, hlast]
      have hempty : cut P.E S \ (edgesBetween P.E Sᶜ X ∪ edgesBetween P.E Y Sᶜ) = ∅ := by
        rw [cut_eq_edgesBetween_compl, ← hunion, edgesBetween_union_left,
          edgesBetween_comm P.E (X ∪ Y)ᶜ X, sdiff_self]; rfl
      rw [hempty, sum_empty]
      linarith

/-- **Fact 4.34** (`polygons.tex:1089–1097`): for `0 ≤ η < 1` and `ε_η ≥ 14 η`, the construction
produces a valid hierarchy `H : Hierarchy P.x₀ P.u₀ P.v₀ ε_η` whose cuts, polygon cuts, and
polygon child orderings are `constructedCuts`, `constructedPolygonCuts`, and
`constructedPolyOrder`. -/
theorem fact_4_34 (P : PolygonSetting V) {η ε_η : ℝ}
    (hη0 : 0 ≤ η) (hη : η < 1) (hε : 14 * η ≤ ε_η) :
    ∃ H : Hierarchy P.x₀ P.u₀ P.v₀ ε_η,
      H.cuts = constructedCuts P η hη ∧
      H.polygonCuts = constructedPolygonCuts P η hη ∧
      H.polyOrder = constructedPolyOrder P η hη :=
  ⟨constructedHierarchy P hη0 hη hε, rfl, rfl, rfl⟩

/-! ### Field equations and bridge lemmas between `constructedHierarchy` and polygons / triangles -/

theorem constructedHierarchy_cuts {P : PolygonSetting V} {η ε_η : ℝ}
    (hη0 : 0 ≤ η) (hη : η < 1) (hε : 14 * η ≤ ε_η) :
    (constructedHierarchy P hη0 hη hε).cuts = constructedCuts P η hη := by rfl

theorem constructedHierarchy_polygonCuts {P : PolygonSetting V} {η ε_η : ℝ}
    (hη0 : 0 ≤ η) (hη : η < 1) (hε : 14 * η ≤ ε_η) :
    (constructedHierarchy P hη0 hη hε).polygonCuts = constructedPolygonCuts P η hη := by rfl

theorem constructedHierarchy_polyOrder {P : PolygonSetting V} {η ε_η : ℝ}
    (hη0 : 0 ≤ η) (hη : η < 1) (hε : 14 * η ≤ ε_η) :
    (constructedHierarchy P hη0 hη hε).polyOrder = constructedPolyOrder P η hη := by rfl

theorem constructedHierarchy_children_polygon {P : PolygonSetting V} {η ε_η : ℝ}
    (hη0 : 0 ≤ η) (hη : η < 1) (hε : 14 * η ≤ ε_η) (poly : Polygon P η) :
    (constructedHierarchy P hη0 hη hε).children poly.vertexSet =
      (Finset.Ico 1 poly.m).image poly.atom := by
  exact children_polygon_vertexSet hη poly

theorem constructedHierarchy_triangle_polyA_eq {P : PolygonSetting V} {η ε_η : ℝ}
    (hη0 : 0 ≤ η) (hη : η < 1) (hε : 14 * η ≤ ε_η)
    {u X Y : Finset V} (htri : u ∈ triangleCuts P η hη)
    (hord : constructedPolyOrder P η hη u = [X, Y]) :
    (constructedHierarchy P hη0 hη hε).polyA u = edgesBetween P.E uᶜ X := by
  have hmem : u ∈ (constructedHierarchy P hη0 hη hε).polygonCuts := mem_union_right _ htri
  unfold Hierarchy.polyA
  rw [hierarchy_E_eq_polygonSetting_E, (constructedHierarchy P hη0 hη hε).polyFirst_eq_getElem hmem]
  change edgesBetween P.E uᶜ ((constructedPolyOrder P η hη u)[0]'(by rw [hord]; simp)) = _
  simp [hord]

theorem constructedHierarchy_triangle_polyB_eq {P : PolygonSetting V} {η ε_η : ℝ}
    (hη0 : 0 ≤ η) (hη : η < 1) (hε : 14 * η ≤ ε_η)
    {u X Y : Finset V} (htri : u ∈ triangleCuts P η hη)
    (hord : constructedPolyOrder P η hη u = [X, Y]) :
    (constructedHierarchy P hη0 hη hε).polyB u = edgesBetween P.E Y uᶜ := by
  have hmem : u ∈ (constructedHierarchy P hη0 hη hε).polygonCuts := mem_union_right _ htri
  unfold Hierarchy.polyB
  rw [hierarchy_E_eq_polygonSetting_E, (constructedHierarchy P hη0 hη hε).polyLast_eq_getElem hmem]
  change edgesBetween P.E ((constructedPolyOrder P η hη u)[
    (constructedPolyOrder P η hη u).length - 1]'(by rw [hord]; simp)) uᶜ = _
  simp [hord]

theorem constructedHierarchy_triangle_polyC_eq {P : PolygonSetting V} {η ε_η : ℝ}
    (hη0 : 0 ≤ η) (hη : η < 1) (hε : 14 * η ≤ ε_η)
    {u X Y : Finset V} (htri : u ∈ triangleCuts P η hη)
    (hord : constructedPolyOrder P η hη u = [X, Y]) (hunion : X ∪ Y = u) :
    (constructedHierarchy P hη0 hη hε).polyC u = ∅ := by
  unfold Hierarchy.polyC
  rw [hierarchy_E_eq_polygonSetting_E,
    constructedHierarchy_triangle_polyA_eq hη0 hη hε htri hord,
    constructedHierarchy_triangle_polyB_eq hη0 hη hε htri hord,
    cut_eq_edgesBetween_compl, ← hunion, edgesBetween_union_left,
    edgesBetween_comm P.E (X ∪ Y)ᶜ X, sdiff_self]; rfl

theorem isInteriorOptEdge_triangle_iff {P : PolygonSetting V} {η ε_η : ℝ}
    (hη0 : 0 ≤ η) (hη : η < 1) (hε : 14 * η ≤ ε_η)
    {u X Y : Finset V} (htri : u ∈ triangleCuts P η hη)
    (hord : constructedPolyOrder P η hη u = [X, Y]) (e : Sym2 V) :
    IsInteriorOptEdge P (constructedHierarchy P hη0 hη hε) u e ↔
      e ∈ edgesBetween P.Eopt X Y := by
  have hmem : u ∈ (constructedHierarchy P hη0 hη hε).polygonCuts := mem_union_right _ htri
  unfold IsInteriorOptEdge
  change (u ∈ (constructedHierarchy P hη0 hη hε).polygonCuts ∧
    ∃ (i : ℕ) (hi : i + 1 < (constructedPolyOrder P η hη u).length),
      e ∈ edgesBetween P.Eopt ((constructedPolyOrder P η hη u)[i]'(by omega))
        ((constructedPolyOrder P η hη u)[i + 1]'hi)) ↔ _
  simp only [hmem, true_and, hord, List.length_cons, List.length_nil]
  constructor
  · rintro ⟨i, hi, he⟩
    have hi0 : i = 0 := by omega
    subst hi0
    simpa using he
  · intro he
    exact ⟨0, by omega, by simpa using he⟩

theorem constructedHierarchy_polyA_eq {P : PolygonSetting V} {η ε_η : ℝ}
    (hη0 : 0 ≤ η) (hη : η < 1) (hε : 14 * η ≤ ε_η) (poly : Polygon P η) :
    (constructedHierarchy P hη0 hη hε).polyA poly.vertexSet = poly.partA := by
  have hm := poly.four_le_m
  have hmem : poly.vertexSet ∈ (constructedHierarchy P hη0 hη hε).polygonCuts :=
    mem_union_left _ ((mem_nonTrianglePolygonCuts_iff hη).mpr ⟨poly, rfl⟩)
  unfold Hierarchy.polyA Polygon.partA
  rw [hierarchy_E_eq_polygonSetting_E, (constructedHierarchy P hη0 hη hε).polyFirst_eq_getElem hmem]
  change edgesBetween P.E poly.vertexSetᶜ
    ((constructedPolyOrder P η hη poly.vertexSet)[0]'(by
      rw [constructedPolyOrder_of_polygon hη poly, List.length_map, List.length_range']; omega)) =
    edgesBetween P.E (poly.atom 1) (poly.atom 0)
  simp only [constructedPolyOrder_of_polygon hη poly, List.getElem_map, List.getElem_range',
    poly.vertexSet_compl, edgesBetween_comm]

theorem constructedHierarchy_polyB_eq {P : PolygonSetting V} {η ε_η : ℝ}
    (hη0 : 0 ≤ η) (hη : η < 1) (hε : 14 * η ≤ ε_η) (poly : Polygon P η) :
    (constructedHierarchy P hη0 hη hε).polyB poly.vertexSet = poly.partB := by
  have hm := poly.four_le_m
  have hmem : poly.vertexSet ∈ (constructedHierarchy P hη0 hη hε).polygonCuts :=
    mem_union_left _ ((mem_nonTrianglePolygonCuts_iff hη).mpr ⟨poly, rfl⟩)
  unfold Hierarchy.polyB Polygon.partB
  rw [hierarchy_E_eq_polygonSetting_E, (constructedHierarchy P hη0 hη hε).polyLast_eq_getElem hmem]
  change edgesBetween P.E
    ((constructedPolyOrder P η hη poly.vertexSet)[
      (constructedPolyOrder P η hη poly.vertexSet).length - 1]'(by
      rw [constructedPolyOrder_of_polygon hη poly, List.length_map, List.length_range']; omega))
    poly.vertexSetᶜ =
    edgesBetween P.E (poly.atom (poly.m - 1)) (poly.atom 0)
  simp only [constructedPolyOrder_of_polygon hη poly, List.length_map, List.length_range',
    List.getElem_map, List.getElem_range', poly.vertexSet_compl]
  congr 2; omega

theorem constructedHierarchy_polyC_eq {P : PolygonSetting V} {η ε_η : ℝ}
    (hη0 : 0 ≤ η) (hη : η < 1) (hε : 14 * η ≤ ε_η) (poly : Polygon P η) :
    (constructedHierarchy P hη0 hη hε).polyC poly.vertexSet = poly.partC := by
  unfold Hierarchy.polyC Polygon.partC
  rw [hierarchy_E_eq_polygonSetting_E,
    constructedHierarchy_polyA_eq hη0 hη hε poly,
    constructedHierarchy_polyB_eq hη0 hη hε poly]

theorem constructedHierarchy_isLeftHappy_iff {P : PolygonSetting V} {η ε_η : ℝ}
    (hη0 : 0 ≤ η) (hη : η < 1) (hε : 14 * η ≤ ε_η) (poly : Polygon P η)
    (T : Finset (Sym2 V)) :
    (constructedHierarchy P hη0 hη hε).IsLeftHappy poly.vertexSet T ↔ poly.IsLeftHappy T := by
  unfold Hierarchy.IsLeftHappy Polygon.IsLeftHappy
  rw [constructedHierarchy_polyA_eq hη0 hη hε poly,
    constructedHierarchy_polyC_eq hη0 hη hε poly]

theorem constructedHierarchy_isRightHappy_iff {P : PolygonSetting V} {η ε_η : ℝ}
    (hη0 : 0 ≤ η) (hη : η < 1) (hε : 14 * η ≤ ε_η) (poly : Polygon P η)
    (T : Finset (Sym2 V)) :
    (constructedHierarchy P hη0 hη hε).IsRightHappy poly.vertexSet T ↔ poly.IsRightHappy T := by
  unfold Hierarchy.IsRightHappy Polygon.IsRightHappy
  rw [constructedHierarchy_polyB_eq hη0 hη hε poly,
    constructedHierarchy_polyC_eq hη0 hη hε poly]

theorem isInteriorOptEdge_polygon_iff {P : PolygonSetting V} {η ε_η : ℝ}
    (hη0 : 0 ≤ η) (hη : η < 1) (hε : 14 * η ≤ ε_η) (poly : Polygon P η) (e : Sym2 V) :
    IsInteriorOptEdge P (constructedHierarchy P hη0 hη hε) poly.vertexSet e ↔
      e ∈ poly.interiorOptEdges := by
  have hm := poly.four_le_m
  have hmem : poly.vertexSet ∈ (constructedHierarchy P hη0 hη hε).polygonCuts :=
    mem_union_left _ ((mem_nonTrianglePolygonCuts_iff hη).mpr ⟨poly, rfl⟩)
  rw [poly.mem_interiorOptEdges_iff]
  unfold IsInteriorOptEdge
  change (poly.vertexSet ∈ (constructedHierarchy P hη0 hη hε).polygonCuts ∧
      ∃ (i : ℕ) (hi : i + 1 < (constructedPolyOrder P η hη poly.vertexSet).length),
        e ∈ edgesBetween P.Eopt ((constructedPolyOrder P η hη poly.vertexSet)[i]'(by omega))
          ((constructedPolyOrder P η hη poly.vertexSet)[i + 1]'hi)) ↔ _
  simp only [hmem, true_and, constructedPolyOrder_of_polygon hη poly, List.length_map,
    List.length_range', List.getElem_map, List.getElem_range']
  constructor
  · rintro ⟨i, hi, he⟩
    refine ⟨1 + i, by omega, by omega, ?_⟩
    have h1 : 1 + 1 * i = 1 + i := by omega
    have h2 : 1 + 1 * (i + 1) = 1 + i + 1 := by omega
    rwa [h1, h2] at he
  · rintro ⟨j, hj1, hjm, he⟩
    refine ⟨j - 1, by omega, ?_⟩
    have h1 : 1 + 1 * (j - 1) = j := by omega
    have h2 : 1 + 1 * (j - 1 + 1) = j + 1 := by omega
    rwa [h1, h2]

/-! ### Observation 4.35 -/

/-- **Observation 4.35** (`polygons.tex:1102–1107`):
1. Every cut `S ∈ H.cuts` of the constructed hierarchy `H` is a contiguous `OPT`-interval.
2. Every `OPT` edge `e` is interior to at most one polygon or triangle cut in `H`. -/
theorem observation_4_35 (P : PolygonSetting V) {η ε_η : ℝ}
    (hη0 : 0 ≤ η) (hη : η < 1) (hε : 14 * η ≤ ε_η) :
    let H := constructedHierarchy P hη0 hη hε
    (∀ S ∈ H.cuts, P.IsOptInterval S) ∧
    (∀ e : Sym2 V, ∀ S₁ S₂ : Finset V,
      IsInteriorOptEdge P H S₁ e → IsInteriorOptEdge P H S₂ e → S₁ = S₂) := by
  intro H
  refine ⟨fun S hS => isOptInterval_of_mem_constructedCuts hη hS, ?_⟩
  intro e S₁ S₂ h1 h2
  rcases h1 with ⟨hS₁p, i, hi, he₁⟩
  rcases h2 with ⟨hS₂p, j, hj, he₂⟩
  have hS₁ : S₁ ∈ H.cuts := H.polygonCuts_subset hS₁p
  have hS₂ : S₂ ∈ H.cuts := H.polygonCuts_subset hS₂p
  let u₁ := (H.polyOrder S₁)[i]'(by omega)
  let u₂ := (H.polyOrder S₁)[i + 1]'hi
  let v₁ := (H.polyOrder S₂)[j]'(by omega)
  let v₂ := (H.polyOrder S₂)[j + 1]'hj
  have hu₁_ch : u₁ ∈ H.children S₁ := by
    rw [Hierarchy.children, ← H.polyOrder_toFinset S₁ hS₁p, List.mem_toFinset]
    exact List.getElem_mem _
  have hu₂_ch : u₂ ∈ H.children S₁ := by
    rw [Hierarchy.children, ← H.polyOrder_toFinset S₁ hS₁p, List.mem_toFinset]
    exact List.getElem_mem _
  have hv₁_ch : v₁ ∈ H.children S₂ := by
    rw [Hierarchy.children, ← H.polyOrder_toFinset S₂ hS₂p, List.mem_toFinset]
    exact List.getElem_mem _
  have hv₂_ch : v₂ ∈ H.children S₂ := by
    rw [Hierarchy.children, ← H.polyOrder_toFinset S₂ hS₂p, List.mem_toFinset]
    exact List.getElem_mem _
  have hu_ne : u₁ ≠ u₂ := fun hEq => by
    have := (List.Nodup.getElem_inj_iff (H.polyOrder_nodup S₁ hS₁p)).mp hEq
    omega
  have hv_ne : v₁ ≠ v₂ := fun hEq => by
    have := (List.Nodup.getElem_inj_iff (H.polyOrder_nodup S₂ hS₂p)).mp hEq
    omega
  induction e using Sym2.ind with
  | _ a b =>
    have hab_S₁ : a ∈ S₁ ∧ b ∈ S₁ := by
      rcases mem_edgesBetween.mp he₁ with ⟨_, ⟨ha, hb⟩ | ⟨hb, ha⟩⟩
      · exact ⟨(H.child_ssubset hu₁_ch).subset ha, (H.child_ssubset hu₂_ch).subset hb⟩
      · exact ⟨(H.child_ssubset hu₂_ch).subset ha, (H.child_ssubset hu₁_ch).subset hb⟩
    have hab_S₂ : a ∈ S₂ ∧ b ∈ S₂ := by
      rcases mem_edgesBetween.mp he₂ with ⟨_, ⟨ha, hb⟩ | ⟨hb, ha⟩⟩
      · exact ⟨(H.child_ssubset hv₁_ch).subset ha, (H.child_ssubset hv₂_ch).subset hb⟩
      · exact ⟨(H.child_ssubset hv₂_ch).subset ha, (H.child_ssubset hv₁_ch).subset hb⟩
    by_contra hne
    rcases H.laminar S₁ hS₁ S₂ hS₂ with hsub | hsub | hdisj
    · obtain ⟨w, ⟨hw_ch, hS₁w⟩, _⟩ :=
        H.exists_unique_child_superset hS₂ hS₁ (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hne⟩)
      have ha_w : a ∈ w := hS₁w hab_S₁.1
      have hb_w : b ∈ w := hS₁w hab_S₁.2
      rcases mem_edgesBetween.mp he₂ with ⟨_, ⟨ha, hb⟩ | ⟨hb, ha⟩⟩
      · have hw1 : w = v₁ := by
          by_contra h
          exact Finset.disjoint_left.mp (H.children_pairwiseDisjoint S₂ hw_ch hv₁_ch h) ha_w ha
        have hw2 : w = v₂ := by
          by_contra h
          exact Finset.disjoint_left.mp (H.children_pairwiseDisjoint S₂ hw_ch hv₂_ch h) hb_w hb
        exact hv_ne (hw1.symm.trans hw2)
      · have hw1 : w = v₁ := by
          by_contra h
          exact Finset.disjoint_left.mp (H.children_pairwiseDisjoint S₂ hw_ch hv₁_ch h) hb_w hb
        have hw2 : w = v₂ := by
          by_contra h
          exact Finset.disjoint_left.mp (H.children_pairwiseDisjoint S₂ hw_ch hv₂_ch h) ha_w ha
        exact hv_ne (hw1.symm.trans hw2)
    · obtain ⟨w, ⟨hw_ch, hS₂w⟩, _⟩ :=
        H.exists_unique_child_superset hS₁ hS₂ (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, Ne.symm hne⟩)
      have ha_w : a ∈ w := hS₂w hab_S₂.1
      have hb_w : b ∈ w := hS₂w hab_S₂.2
      rcases mem_edgesBetween.mp he₁ with ⟨_, ⟨ha, hb⟩ | ⟨hb, ha⟩⟩
      · have hw1 : w = u₁ := by
          by_contra h
          exact Finset.disjoint_left.mp (H.children_pairwiseDisjoint S₁ hw_ch hu₁_ch h) ha_w ha
        have hw2 : w = u₂ := by
          by_contra h
          exact Finset.disjoint_left.mp (H.children_pairwiseDisjoint S₁ hw_ch hu₂_ch h) hb_w hb
        exact hu_ne (hw1.symm.trans hw2)
      · have hw1 : w = u₁ := by
          by_contra h
          exact Finset.disjoint_left.mp (H.children_pairwiseDisjoint S₁ hw_ch hu₁_ch h) hb_w hb
        have hw2 : w = u₂ := by
          by_contra h
          exact Finset.disjoint_left.mp (H.children_pairwiseDisjoint S₁ hw_ch hu₂_ch h) ha_w ha
        exact hu_ne (hw1.symm.trans hw2)
    · exact Finset.disjoint_left.mp hdisj hab_S₁.1 hab_S₂.1

end -- public section

end MetricTSP
