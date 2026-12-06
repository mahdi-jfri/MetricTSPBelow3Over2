module

public import MetricTSP.Polygons.Setting
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.List.Chain
public import Mathlib.Order.Interval.Finset.Nat

import MetricTSP.Cuts.Basic

/-!
# Polygons, atoms, arcs, and left/right hierarchies (Definitions 4.7, 4.8, 4.10)

Formalization of the definitions in Section 4.3 (`polygons.tex`, "Structure of Polygons of Cuts
Crossed on One Side") that are shared with the rest of Section 4:

* **Definition 4.7**: `cutsCrossedAtMostOnce`, `IsCrossingPath`, `CrossingReachable`, and
  `IsCrossingComponent` (maximal connected components of the crossing graph on cuts crossed on
  at most one side).
* **Definition 4.8** (`def:polygon`): `Polygon P η`, its sorted cut endpoints `endpoints`,
  number of atoms `m`, atoms `atom i` (`a₀, …, a_{m-1}` with root `a₀` containing `u₀, v₀`),
  and arc indices `l A` (`ℓ(A)`) and `r A` (`r(A)`).
  We prove all claims made in Definition 4.8 and `polygons.tex:481`:
  - `atom_coarsest_partition`: `{a₀, …, a_{m-1}}` is the coarsest partition of `V` refined by
    every cut in `𝒞` (two vertices lie in the same atom iff they agree on every `A ∈ 𝒞`);
  - `atom_isOptInterval`: every non-root atom `a₁, …, a_{m-1}` is a contiguous OPT-interval;
  - `cut_eq_biUnion_atoms`: every `A ∈ 𝒞` equals `⋃_{k ∈ [ℓ(A), r(A))} a_k`;
  - `exists_cut_endpoint_eq`: for every arc `1 ≤ i ≤ m`, some `A ∈ 𝒞` has `ℓ(A) = i` or
    `r(A) = i`;
  - `crosses_iff_arc`: for `A, B ∈ 𝒞` with `ℓ(A) ≤ ℓ(B)`, `A` and `B` cross iff
    `ℓ(A) < ℓ(B) < r(A) < r(B)`.
* **Definition 4.10**: `leftHierarchy` (`ℒ`), `rightHierarchy` (`ℛ`), ancestors
  (`IsLeftAncestor`, `IsRightAncestor`), strict ancestors (`IsStrictLeftAncestor`,
  `IsStrictRightAncestor`), and strict parents (`IsStrictLeftParent`, `IsStrictRightParent`).
-/

namespace MetricTSP

open Finset

@[expose] public section

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ### Definition 4.7: Connected components of crossing cuts -/

/-- The family of nonempty `η`-near minimum cuts of `z` (avoiding `u₀, v₀`) that are crossed on
at most one side (`polygons.tex:398`). -/
noncomputable def PolygonSetting.cutsCrossedAtMostOnce (P : PolygonSetting V) (η : ℝ) :
    Finset (Finset V) :=
  letI := Classical.decPred fun S : Finset V =>
    P.IsZNearMinCut η S ∧ P.CrossedOnAtMostOneSide η S
  Finset.univ.filter fun S => P.IsZNearMinCut η S ∧ P.CrossedOnAtMostOneSide η S

/-- A *path of crossing cuts* in a family `ℱ` (Definition 4.7, `polygons.tex:399`): a nonempty
list of cuts in `ℱ` in which every two consecutive cuts cross. -/
def IsCrossingPath (ℱ : Finset (Finset V)) (L : List (Finset V)) : Prop :=
  L ≠ [] ∧ (∀ A ∈ L, A ∈ ℱ) ∧ L.IsChain Crosses

/-- `B` is reachable from `A` by a path of crossing cuts inside `ℱ`. -/
def CrossingReachable (ℱ : Finset (Finset V)) (A B : Finset V) : Prop :=
  ∃ L, IsCrossingPath ℱ L ∧ L.head? = some A ∧ L.getLast? = some B

/-- **Definition 4.7** (`polygons.tex:397–402`): `𝒞` is a maximal connected component of the
crossing graph on `P.cutsCrossedAtMostOnce η`. -/
def IsCrossingComponent (P : PolygonSetting V) (η : ℝ) (𝒞 : Finset (Finset V)) : Prop :=
  𝒞.Nonempty ∧
  𝒞 ⊆ P.cutsCrossedAtMostOnce η ∧
  (∀ A ∈ 𝒞, ∀ B ∈ 𝒞, CrossingReachable 𝒞 A B) ∧
  (∀ A ∈ 𝒞, ∀ B ∈ P.cutsCrossedAtMostOnce η, Crosses A B → B ∈ 𝒞)

/-! ### Definition 4.8: Polygon, atoms, root, and arcs -/

/-- The set of all OPT-interval endpoints (`leftEnd` and `rightEnd`) of cuts in `𝒞`. -/
def cutEndpoints (P : PolygonSetting V) (𝒞 : Finset (Finset V)) : Finset ℕ :=
  𝒞.image P.leftEnd ∪ 𝒞.image P.rightEnd

/-- **Definition 4.8** (`def:polygon`, `polygons.tex:468–479`): a polygon associated to a
connected component `𝒞` of crossing `η`-near min cuts (with `|𝒞| ≥ 2`, so every cut in `𝒞` is
crossed on one side, and `η < 1`, so every cut in `𝒞` is an OPT-interval). -/
structure Polygon (P : PolygonSetting V) (η : ℝ) where
  /-- The connected component `𝒞` of crossing cuts. -/
  C : Finset (Finset V)
  /-- Standing bound `η < 1` ensuring every `η`-near min cut of `z` is an OPT-interval. -/
  hη : η < 1
  /-- `𝒞` is a maximal connected component of cuts crossed on at most one side. -/
  isComp : IsCrossingComponent P η C
  /-- `𝒞` contains at least two cuts (equivalently, every cut in `𝒞` is crossed on one side). -/
  two_le_card : 2 ≤ C.card

namespace Polygon

variable {P : PolygonSetting V} {η : ℝ} (poly : Polygon P η)

/-- The strictly increasing list of cut endpoints of `poly.C` along `OPT`. -/
def endpoints : List ℕ := (cutEndpoints P poly.C).sort (· ≤ ·)

/-- The number of atoms `m` of the polygon (`a₀, …, a_{m-1}`). -/
def m : ℕ := poly.endpoints.length

/-- The `i`-th atom `a_i` of the polygon (Definition 4.8):
* `a₀` is the root atom, equal to the complement of the span of `poly.C` along `OPT`
  (and containing `u₀, v₀`);
* for `1 ≤ i < m`, `a_i` is the OPT-interval between consecutive cut endpoints
  `endpoints[i - 1]` and `endpoints[i]`;
* for `i ≥ m`, `a_i = ∅`. -/
def atom (i : ℕ) : Finset V :=
  if i = 0 then
    (P.interval (poly.endpoints.headD 0) (poly.endpoints.getLastD 0))ᶜ
  else if h : i < poly.m then
    P.interval (poly.endpoints[i - 1]'(by unfold m at h; omega)) (poly.endpoints[i]'h)
  else
    ∅

/-- The left arc `ℓ(A) ∈ {1, …, m}` of a cut `A ∈ poly.C` (Definition 4.8). -/
def l (A : Finset V) : ℕ := poly.endpoints.idxOf (P.leftEnd A) + 1

/-- The right arc `r(A) ∈ {1, …, m}` of a cut `A ∈ poly.C` (Definition 4.8). -/
def r (A : Finset V) : ℕ := poly.endpoints.idxOf (P.rightEnd A) + 1

/-! ### Definition 4.10: Left and right hierarchies, ancestors, strict parents -/

/-- **Definition 4.10** (`polygons.tex:586–597`): the *left hierarchy* `ℒ`, consisting of all
cuts in `poly.C` that are not crossed on the left (open on the left). -/
noncomputable def leftHierarchy : Finset (Finset V) :=
  letI := Classical.decPred fun A : Finset V => ¬ P.CrossedOnLeft η A
  poly.C.filter fun A => ¬ P.CrossedOnLeft η A

/-- **Definition 4.10** (`polygons.tex:586–597`): the *right hierarchy* `ℛ`, consisting of all
cuts in `poly.C` that are not crossed on the right (open on the right). -/
noncomputable def rightHierarchy : Finset (Finset V) :=
  letI := Classical.decPred fun A : Finset V => ¬ P.CrossedOnRight η A
  poly.C.filter fun A => ¬ P.CrossedOnRight η A

/-- `A` is an *ancestor* of `B` in the left hierarchy `ℒ` (`A, B ∈ ℒ` and `B ⊂ A`, Definition
4.10). -/
def IsLeftAncestor (A B : Finset V) : Prop :=
  A ∈ poly.leftHierarchy ∧ B ∈ poly.leftHierarchy ∧ B ⊂ A

/-- `A` is an *ancestor* of `B` in the right hierarchy `ℛ` (`A, B ∈ ℛ` and `B ⊂ A`, Definition
4.10). -/
def IsRightAncestor (A B : Finset V) : Prop :=
  A ∈ poly.rightHierarchy ∧ B ∈ poly.rightHierarchy ∧ B ⊂ A

/-- `A` is a *strict ancestor* of `B` in `ℒ` (`A` is an ancestor of `B` in `ℒ` and
`ℓ(A) ≠ ℓ(B)`, Definition 4.10). -/
def IsStrictLeftAncestor (A B : Finset V) : Prop :=
  poly.IsLeftAncestor A B ∧ poly.l A ≠ poly.l B

/-- `A` is a *strict ancestor* of `B` in `ℛ` (`A` is an ancestor of `B` in `ℛ` and
`r(A) ≠ r(B)`, Definition 4.10). -/
def IsStrictRightAncestor (A B : Finset V) : Prop :=
  poly.IsRightAncestor A B ∧ poly.r A ≠ poly.r B

/-- `B` is a *strict parent* of `A` in `ℒ` (the inclusion-minimal strict ancestor of `A` in
`ℒ`, Definition 4.10). -/
def IsStrictLeftParent (B A : Finset V) : Prop :=
  poly.IsStrictLeftAncestor B A ∧ ∀ B', poly.IsStrictLeftAncestor B' A → B ⊆ B'

/-- `B` is a *strict parent* of `A` in `ℛ` (the inclusion-minimal strict ancestor of `A` in
`ℛ`, Definition 4.10). -/
def IsStrictRightParent (B A : Finset V) : Prop :=
  poly.IsStrictRightAncestor B A ∧ ∀ B', poly.IsStrictRightAncestor B' A → B ⊆ B'

end Polygon

end -- @[expose] public section

public section

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ### Properties of crossing paths and components (Definition 4.7) -/

theorem mem_cutsCrossedAtMostOnce {P : PolygonSetting V} {η : ℝ} {S : Finset V} :
    S ∈ P.cutsCrossedAtMostOnce η ↔ P.IsZNearMinCut η S ∧ P.CrossedOnAtMostOneSide η S := by
  simp [PolygonSetting.cutsCrossedAtMostOnce]

theorem CrossingReachable.refl {ℱ : Finset (Finset V)} {A : Finset V} (hA : A ∈ ℱ) :
    CrossingReachable ℱ A A :=
  ⟨[A], ⟨List.cons_ne_nil _ _, fun _ h => by simp at h; rwa [h], List.isChain_singleton _⟩,
    rfl, rfl⟩

theorem CrossingReachable.symm {ℱ : Finset (Finset V)} {A B : Finset V}
    (h : CrossingReachable ℱ A B) : CrossingReachable ℱ B A := by
  rcases h with ⟨L, ⟨hne, hmem, hchain⟩, hhead, hlast⟩
  refine ⟨L.reverse, ⟨List.reverse_ne_nil_iff.mpr hne,
    fun C hC => hmem C (List.mem_reverse.mp hC), ?_⟩, ?_, ?_⟩
  · exact List.isChain_reverse.mpr (hchain.imp fun _ _ h => h.symm)
  · rw [List.head?_reverse]; exact hlast
  · rw [List.getLast?_reverse]; exact hhead

theorem IsCrossingPath.getElem_crosses {ℱ : Finset (Finset V)} {L : List (Finset V)}
    (hL : IsCrossingPath ℱ L) {i : ℕ} (hi : i + 1 < L.length) :
    Crosses L[i] L[i + 1] :=
  List.isChain_iff_getElem.mp hL.2.2 i hi

theorem IsCrossingPath.head_eq {ℱ : Finset (Finset V)} {L : List (Finset V)} {A : Finset V}
    (hL : IsCrossingPath ℱ L) (hhead : L.head? = some A) :
    L[0]'(List.length_pos_of_ne_nil hL.1) = A := by
  cases L with
  | nil => exact absurd rfl hL.1
  | cons x xs => simp at hhead; exact hhead

theorem IsCrossingPath.last_eq {ℱ : Finset (Finset V)} {L : List (Finset V)} {B : Finset V}
    (hL : IsCrossingPath ℱ L) (hlast : L.getLast? = some B) :
    L[L.length - 1]'(by have := List.length_pos_of_ne_nil hL.1; omega) = B := by
  rw [List.getLast?_eq_some_getLast hL.1] at hlast
  have heq : L.getLast hL.1 = B := Option.some.inj hlast
  rwa [List.getLast_eq_getElem] at heq

namespace Polygon

variable {P : PolygonSetting V} {η : ℝ} (poly : Polygon P η)

theorem mem_isZNearMinCut {A : Finset V} (hA : A ∈ poly.C) : P.IsZNearMinCut η A :=
  (mem_cutsCrossedAtMostOnce.mp (poly.isComp.2.1 hA)).1

theorem mem_crossedOnAtMostOneSide {A : Finset V} (hA : A ∈ poly.C) :
    P.CrossedOnAtMostOneSide η A :=
  (mem_cutsCrossedAtMostOnce.mp (poly.isComp.2.1 hA)).2

theorem mem_isOptInterval {A : Finset V} (hA : A ∈ poly.C) : P.IsOptInterval A :=
  P.isOptInterval_of_isZNearMinCut poly.hη (poly.mem_isZNearMinCut hA)

theorem mem_isNearMinCut_x {A : Finset V} (hA : A ∈ poly.C) :
    IsNearMinCut P.E P.x (2 * η) A :=
  P.isNearMinCut_x_of_isZNearMinCut (poly.mem_isZNearMinCut hA)

theorem mem_u₀_not_mem {A : Finset V} (hA : A ∈ poly.C) : P.u₀ ∉ A :=
  (poly.mem_isZNearMinCut hA).2.1

theorem mem_v₀_not_mem {A : Finset V} (hA : A ∈ poly.C) : P.v₀ ∉ A :=
  (poly.mem_isZNearMinCut hA).2.2.1

theorem mem_nonempty {A : Finset V} (hA : A ∈ poly.C) : A.Nonempty :=
  (poly.mem_isZNearMinCut hA).1

/-- Every cut in a polygon (`|𝒞| ≥ 2`) is crossed by some other cut in `𝒞`. -/
theorem exists_crossing_in_C {A : Finset V} (hA : A ∈ poly.C) :
    ∃ B ∈ poly.C, Crosses B A := by
  obtain ⟨B', hB', hne⟩ : ∃ B' ∈ poly.C, B' ≠ A := by
    by_contra h
    push Not at h
    have hsub : poly.C ⊆ {A} := fun x hx => mem_singleton.mpr (h x hx)
    have := card_le_card hsub
    rw [card_singleton] at this
    have := poly.two_le_card
    omega
  obtain ⟨L, hL, hhead, hlast⟩ := poly.isComp.2.2.1 A hA B' hB'
  have hlen : 2 ≤ L.length := by
    by_contra hlt
    have hpos : 0 < L.length := List.length_pos_of_ne_nil hL.1
    have h1 : L.length = 1 := by omega
    have h0 := hL.head_eq hhead
    have hl := hL.last_eq hlast
    have heq : A = B' := by
      rw [← h0, ← hl]
      congr 1; omega
    exact hne heq.symm
  refine ⟨L[1], hL.2.1 _ (List.getElem_mem _), ?_⟩
  have h01 := hL.getElem_crosses (i := 0) (by omega)
  rw [hL.head_eq hhead] at h01
  exact h01.symm

/-- Every cut in a polygon is crossed on exactly one side. -/
theorem mem_crossedOnOneSide {A : Finset V} (hA : A ∈ poly.C) : P.CrossedOnOneSide η A := by
  obtain ⟨B, hB, hcross⟩ := poly.exists_crossing_in_C hA
  have hnotBoth := poly.mem_crossedOnAtMostOneSide hA
  have hLR := (P.crosses_iff_crossesOnLeft_or_right
    (poly.mem_isOptInterval hB) (poly.mem_isOptInterval hA)).mp hcross
  unfold PolygonSetting.CrossedOnOneSide
  rcases hLR with hL | hR
  · have hleft : P.CrossedOnLeft η A := ⟨B, poly.mem_isZNearMinCut hB, hL⟩
    exact Or.inl ⟨hleft, fun hright => hnotBoth ⟨hleft, hright⟩⟩
  · have hright : P.CrossedOnRight η A := ⟨B, poly.mem_isZNearMinCut hB, hR⟩
    exact Or.inr ⟨fun hleft => hnotBoth ⟨hleft, hright⟩, hright⟩

/-- In a polygon, being crossed on the left globally coincides with being crossed on the left
by a cut inside `poly.C`. -/
theorem crossedOnLeft_iff_exists_in_C {A : Finset V} (hA : A ∈ poly.C) :
    P.CrossedOnLeft η A ↔ ∃ B ∈ poly.C, P.CrossesOnLeft B A := by
  constructor
  · intro hL
    have hnotR : ¬ P.CrossedOnRight η A := fun hR => poly.mem_crossedOnAtMostOneSide hA ⟨hL, hR⟩
    obtain ⟨B, hB, hcross⟩ := poly.exists_crossing_in_C hA
    rcases (P.crosses_iff_crossesOnLeft_or_right
      (poly.mem_isOptInterval hB) (poly.mem_isOptInterval hA)).mp hcross with hBL | hBR
    · exact ⟨B, hB, hBL⟩
    · exact absurd ⟨B, poly.mem_isZNearMinCut hB, hBR⟩ hnotR
  · rintro ⟨B, hB, hBL⟩
    exact ⟨B, poly.mem_isZNearMinCut hB, hBL⟩

/-- In a polygon, being crossed on the right globally coincides with being crossed on the right
by a cut inside `poly.C`. -/
theorem crossedOnRight_iff_exists_in_C {A : Finset V} (hA : A ∈ poly.C) :
    P.CrossedOnRight η A ↔ ∃ B ∈ poly.C, P.CrossesOnRight B A := by
  constructor
  · intro hR
    have hnotL : ¬ P.CrossedOnLeft η A := fun hL => poly.mem_crossedOnAtMostOneSide hA ⟨hL, hR⟩
    obtain ⟨B, hB, hcross⟩ := poly.exists_crossing_in_C hA
    rcases (P.crosses_iff_crossesOnLeft_or_right
      (poly.mem_isOptInterval hB) (poly.mem_isOptInterval hA)).mp hcross with hBL | hBR
    · exact absurd ⟨B, poly.mem_isZNearMinCut hB, hBL⟩ hnotL
    · exact ⟨B, hB, hBR⟩
  · rintro ⟨B, hB, hBR⟩
    exact ⟨B, poly.mem_isZNearMinCut hB, hBR⟩

/-! ### Properties of `endpoints`, `m`, `l`, and `r` -/

theorem endpoints_nodup : poly.endpoints.Nodup :=
  Finset.sort_nodup _ _

theorem endpoints_pairwise_lt : poly.endpoints.Pairwise (· < ·) := by
  have hle : poly.endpoints.Pairwise (· ≤ ·) := Finset.pairwise_sort _ _
  have hnd : poly.endpoints.Nodup := poly.endpoints_nodup
  exact (List.pairwise_and_iff.mpr ⟨hle, hnd⟩).imp fun h => lt_of_le_of_ne h.1 h.2

theorem endpoints_getElem_lt_iff {i j : ℕ} (hi : i < poly.m) (hj : j < poly.m) :
    poly.endpoints[i] < poly.endpoints[j] ↔ i < j := by
  have hpw := List.pairwise_iff_getElem.mp poly.endpoints_pairwise_lt
  constructor
  · intro hlt
    by_contra hge
    rcases Nat.eq_or_lt_of_le (Nat.le_of_not_lt hge) with rfl | hji
    · exact lt_irrefl _ hlt
    · exact lt_asymm hlt (hpw j i hj hi hji)
  · exact hpw i j hi hj

theorem endpoints_getElem_le_iff {i j : ℕ} (hi : i < poly.m) (hj : j < poly.m) :
    poly.endpoints[i] ≤ poly.endpoints[j] ↔ i ≤ j := by
  rw [← not_lt, ← not_lt, poly.endpoints_getElem_lt_iff hj hi]

theorem mem_endpoints {p : ℕ} : p ∈ poly.endpoints ↔ p ∈ cutEndpoints P poly.C :=
  Finset.mem_sort _

theorem leftEnd_mem_endpoints {A : Finset V} (hA : A ∈ poly.C) :
    P.leftEnd A ∈ poly.endpoints :=
  poly.mem_endpoints.mpr (mem_union_left _ (mem_image_of_mem _ hA))

theorem rightEnd_mem_endpoints {A : Finset V} (hA : A ∈ poly.C) :
    P.rightEnd A ∈ poly.endpoints :=
  poly.mem_endpoints.mpr (mem_union_right _ (mem_image_of_mem _ hA))

theorem endpoints_bounds {p : ℕ} (hp : p ∈ poly.endpoints) :
    1 ≤ p ∧ p ≤ Fintype.card V - 1 := by
  rw [poly.mem_endpoints, cutEndpoints, mem_union] at hp
  rcases hp with h | h <;> rcases mem_image.mp h with ⟨A, hA, rfl⟩ <;>
    have hI := P.eq_interval_leftEnd_rightEnd (poly.mem_isOptInterval hA) <;> omega

theorem four_le_m : 4 ≤ poly.m := by
  obtain ⟨A, hA⟩ := poly.isComp.1
  obtain ⟨B, hB, hcross⟩ := poly.exists_crossing_in_C hA
  have hIA := P.eq_interval_leftEnd_rightEnd (poly.mem_isOptInterval hA)
  have hIB := P.eq_interval_leftEnd_rightEnd (poly.mem_isOptInterval hB)
  have hcr : (P.leftEnd A < P.leftEnd B ∧ P.leftEnd B < P.rightEnd A ∧ P.rightEnd A < P.rightEnd B) ∨
      (P.leftEnd B < P.leftEnd A ∧ P.leftEnd A < P.rightEnd B ∧ P.rightEnd B < P.rightEnd A) := by
    have := (P.interval_crosses_iff hIA.1 hIA.2.1 hIA.2.2.1 hIB.1 hIB.2.1 hIB.2.2.1).mp
      (by rw [← hIA.2.2.2, ← hIB.2.2.2]; exact hcross.symm)
    exact this
  have h4 : ({P.leftEnd A, P.leftEnd B, P.rightEnd A, P.rightEnd B} : Finset ℕ).card = 4 := by
    rw [card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem, card_singleton] <;>
      simp <;> omega
  have hsub : {P.leftEnd A, P.leftEnd B, P.rightEnd A, P.rightEnd B} ⊆ cutEndpoints P poly.C := by
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact poly.mem_endpoints.mp (poly.leftEnd_mem_endpoints hA)
    · exact poly.mem_endpoints.mp (poly.leftEnd_mem_endpoints hB)
    · exact poly.mem_endpoints.mp (poly.rightEnd_mem_endpoints hA)
    · exact poly.mem_endpoints.mp (poly.rightEnd_mem_endpoints hB)
  have hcard : 4 ≤ (cutEndpoints P poly.C).card := h4 ▸ card_le_card hsub
  simpa [m, endpoints, Finset.length_sort] using hcard

theorem endpoints_ne_nil : poly.endpoints ≠ [] := by
  intro h
  have := poly.four_le_m
  simp [m, h] at this

theorem headD_endpoints_eq :
    poly.endpoints.headD 0 = poly.endpoints[0]'(by have := poly.four_le_m; unfold m at this; omega) := by
  have hlt : 0 < poly.endpoints.length := by have := poly.four_le_m; unfold m at this; omega
  rw [List.headD_eq_head?, List.head?_eq_getElem?, List.getElem?_eq_getElem hlt]
  rfl

theorem getLastD_endpoints_eq :
    poly.endpoints.getLastD 0 =
      poly.endpoints[poly.m - 1]'(by have := poly.four_le_m; unfold m at this ⊢; omega) := by
  rw [List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast poly.endpoints_ne_nil]
  simp only [Option.getD_some, List.getLast_eq_getElem]
  rfl

theorem endpoints_idxOf_lt_m {p : ℕ} (hp : p ∈ poly.endpoints) :
    poly.endpoints.idxOf p < poly.m :=
  List.idxOf_lt_length_iff.mpr hp

theorem endpoints_getElem_idxOf {p : ℕ} (hp : p ∈ poly.endpoints) :
    poly.endpoints[poly.endpoints.idxOf p]'(poly.endpoints_idxOf_lt_m hp) = p :=
  List.getElem_idxOf (poly.endpoints_idxOf_lt_m hp)

theorem idxOf_endpoints_getElem {i : ℕ} (hi : i < poly.m) :
    poly.endpoints.idxOf (poly.endpoints[i]'hi) = i :=
  poly.endpoints_nodup.idxOf_getElem i hi

theorem idxOf_lt_idxOf_iff {p q : ℕ} (hp : p ∈ poly.endpoints) (hq : q ∈ poly.endpoints) :
    poly.endpoints.idxOf p < poly.endpoints.idxOf q ↔ p < q := by
  have h := poly.endpoints_getElem_lt_iff (poly.endpoints_idxOf_lt_m hp) (poly.endpoints_idxOf_lt_m hq)
  rw [poly.endpoints_getElem_idxOf hp, poly.endpoints_getElem_idxOf hq] at h
  exact h.symm

theorem idxOf_le_idxOf_iff {p q : ℕ} (hp : p ∈ poly.endpoints) (hq : q ∈ poly.endpoints) :
    poly.endpoints.idxOf p ≤ poly.endpoints.idxOf q ↔ p ≤ q := by
  rw [← not_lt, ← not_lt, poly.idxOf_lt_idxOf_iff hq hp]

theorem idxOf_eq_idxOf_iff {p q : ℕ} (hp : p ∈ poly.endpoints) (hq : q ∈ poly.endpoints) :
    poly.endpoints.idxOf p = poly.endpoints.idxOf q ↔ p = q := by
  constructor
  · intro h
    have h1 := poly.endpoints_getElem_idxOf hp
    have h2 := poly.endpoints_getElem_idxOf hq
    rw [← h1, ← h2]
    congr 1
  · intro h; rw [h]

theorem l_bounds {A : Finset V} (hA : A ∈ poly.C) : 1 ≤ poly.l A ∧ poly.l A < poly.m := by
  have h1 := poly.endpoints_idxOf_lt_m (poly.leftEnd_mem_endpoints hA)
  have h2 := poly.endpoints_idxOf_lt_m (poly.rightEnd_mem_endpoints hA)
  have hI := P.eq_interval_leftEnd_rightEnd (poly.mem_isOptInterval hA)
  have hlt := (poly.idxOf_lt_idxOf_iff (poly.leftEnd_mem_endpoints hA)
    (poly.rightEnd_mem_endpoints hA)).mpr hI.2.1
  unfold l
  omega

theorem r_bounds {A : Finset V} (hA : A ∈ poly.C) : 2 ≤ poly.r A ∧ poly.r A ≤ poly.m := by
  have h1 := poly.endpoints_idxOf_lt_m (poly.leftEnd_mem_endpoints hA)
  have h2 := poly.endpoints_idxOf_lt_m (poly.rightEnd_mem_endpoints hA)
  have hI := P.eq_interval_leftEnd_rightEnd (poly.mem_isOptInterval hA)
  have hlt := (poly.idxOf_lt_idxOf_iff (poly.leftEnd_mem_endpoints hA)
    (poly.rightEnd_mem_endpoints hA)).mpr hI.2.1
  unfold r
  omega

theorem l_lt_r {A : Finset V} (hA : A ∈ poly.C) : poly.l A < poly.r A := by
  have hI := P.eq_interval_leftEnd_rightEnd (poly.mem_isOptInterval hA)
  have hlt := (poly.idxOf_lt_idxOf_iff (poly.leftEnd_mem_endpoints hA)
    (poly.rightEnd_mem_endpoints hA)).mpr hI.2.1
  unfold l r
  omega

theorem endpoints_l {A : Finset V} (hA : A ∈ poly.C) :
    poly.endpoints[poly.l A - 1]'(by have := poly.l_bounds hA; unfold m at this; omega) =
      P.leftEnd A := by
  simp only [l, Nat.add_sub_cancel]
  exact poly.endpoints_getElem_idxOf (poly.leftEnd_mem_endpoints hA)

theorem endpoints_r {A : Finset V} (hA : A ∈ poly.C) :
    poly.endpoints[poly.r A - 1]'(by have := poly.r_bounds hA; unfold m at this; omega) =
      P.rightEnd A := by
  simp only [r, Nat.add_sub_cancel]
  exact poly.endpoints_getElem_idxOf (poly.rightEnd_mem_endpoints hA)

/-- **Definition 4.8, first claim** (`polygons.tex:476`): for every arc `1 ≤ i ≤ m`, there exists
a cut `A ∈ 𝒞` with `ℓ(A) = i` or `r(A) = i`. -/
theorem exists_cut_endpoint_eq {i : ℕ} (hi1 : 1 ≤ i) (him : i ≤ poly.m) :
    ∃ A ∈ poly.C, poly.l A = i ∨ poly.r A = i := by
  have hlt : i - 1 < poly.m := by omega
  have hmem : poly.endpoints[i - 1]'hlt ∈ cutEndpoints P poly.C :=
    poly.mem_endpoints.mp (List.getElem_mem _)
  rw [cutEndpoints, mem_union] at hmem
  rcases hmem with h | h
  · rcases mem_image.mp h with ⟨A, hA, heq⟩
    refine ⟨A, hA, Or.inl ?_⟩
    unfold l
    rw [heq, poly.idxOf_endpoints_getElem hlt]
    omega
  · rcases mem_image.mp h with ⟨A, hA, heq⟩
    refine ⟨A, hA, Or.inr ?_⟩
    unfold r
    rw [heq, poly.idxOf_endpoints_getElem hlt]
    omega

/-- In `𝒞`, `A` crosses `B` on the left iff `ℓ(A) < ℓ(B) < r(A) < r(B)`. -/
theorem crossesOnLeft_iff_arc {A B : Finset V} (hA : A ∈ poly.C) (hB : B ∈ poly.C) :
    P.CrossesOnLeft A B ↔ poly.l A < poly.l B ∧ poly.l B < poly.r A ∧ poly.r A < poly.r B := by
  have hIA := P.eq_interval_leftEnd_rightEnd (poly.mem_isOptInterval hA)
  have hIB := P.eq_interval_leftEnd_rightEnd (poly.mem_isOptInterval hB)
  have h1 := poly.idxOf_lt_idxOf_iff (poly.leftEnd_mem_endpoints hA) (poly.leftEnd_mem_endpoints hB)
  have h2 := poly.idxOf_lt_idxOf_iff (poly.leftEnd_mem_endpoints hB) (poly.rightEnd_mem_endpoints hA)
  have h3 := poly.idxOf_lt_idxOf_iff (poly.rightEnd_mem_endpoints hA) (poly.rightEnd_mem_endpoints hB)
  conv_lhs => rw [hIA.2.2.2, hIB.2.2.2]
  rw [P.interval_crossesOnLeft_iff hIA.1 hIA.2.1 hIA.2.2.1 hIB.1 hIB.2.1 hIB.2.2.1]
  unfold l r
  omega

/-- **Definition 4.8, second claim** (`polygons.tex:476`): for `A, B ∈ 𝒞` with `ℓ(A) ≤ ℓ(B)`,
`A` and `B` cross iff `ℓ(A) < ℓ(B) < r(A) < r(B)`. -/
theorem crosses_iff_arc {A B : Finset V} (hA : A ∈ poly.C) (hB : B ∈ poly.C)
    (hle : poly.l A ≤ poly.l B) :
    Crosses A B ↔ poly.l A < poly.l B ∧ poly.l B < poly.r A ∧ poly.r A < poly.r B := by
  rw [P.crosses_iff_crossesOnLeft_or_right (poly.mem_isOptInterval hA) (poly.mem_isOptInterval hB),
    P.crossesOnRight_iff_crossesOnLeft_symm,
    poly.crossesOnLeft_iff_arc hA hB, poly.crossesOnLeft_iff_arc hB hA]
  omega

/-- Every cut in a polygon spans at least two atoms: `ℓ(A) + 2 ≤ r(A)`. -/
theorem l_add_two_le_r {A : Finset V} (hA : A ∈ poly.C) : poly.l A + 2 ≤ poly.r A := by
  obtain ⟨B, hB, hcross⟩ := poly.exists_crossing_in_C hA
  rcases (P.crosses_iff_crossesOnLeft_or_right
    (poly.mem_isOptInterval hB) (poly.mem_isOptInterval hA)).mp hcross with hL | hR
  · have := (poly.crossesOnLeft_iff_arc hB hA).mp hL; omega
  · have := (poly.crossesOnLeft_iff_arc hA hB).mp (P.crossesOnRight_iff_crossesOnLeft_symm.mp hR)
    omega

theorem subset_iff_arc {A B : Finset V} (hA : A ∈ poly.C) (hB : B ∈ poly.C) :
    A ⊆ B ↔ poly.l B ≤ poly.l A ∧ poly.r A ≤ poly.r B := by
  have hIA := P.eq_interval_leftEnd_rightEnd (poly.mem_isOptInterval hA)
  have hIB := P.eq_interval_leftEnd_rightEnd (poly.mem_isOptInterval hB)
  have h1 := poly.idxOf_le_idxOf_iff (poly.leftEnd_mem_endpoints hB) (poly.leftEnd_mem_endpoints hA)
  have h2 := poly.idxOf_le_idxOf_iff (poly.rightEnd_mem_endpoints hA) (poly.rightEnd_mem_endpoints hB)
  conv_lhs => rw [hIA.2.2.2, hIB.2.2.2]
  rw [P.interval_subset_iff hIA.2.1 (by omega)]
  unfold l r
  omega

theorem eq_iff_arc {A B : Finset V} (hA : A ∈ poly.C) (hB : B ∈ poly.C) :
    A = B ↔ poly.l A = poly.l B ∧ poly.r A = poly.r B := by
  rw [Finset.Subset.antisymm_iff, poly.subset_iff_arc hA hB, poly.subset_iff_arc hB hA]
  omega

theorem disjoint_iff_arc {A B : Finset V} (hA : A ∈ poly.C) (hB : B ∈ poly.C) :
    Disjoint A B ↔ poly.r A ≤ poly.l B ∨ poly.r B ≤ poly.l A := by
  have hIA := P.eq_interval_leftEnd_rightEnd (poly.mem_isOptInterval hA)
  have hIB := P.eq_interval_leftEnd_rightEnd (poly.mem_isOptInterval hB)
  have h1 := poly.idxOf_le_idxOf_iff (poly.rightEnd_mem_endpoints hA) (poly.leftEnd_mem_endpoints hB)
  have h2 := poly.idxOf_le_idxOf_iff (poly.rightEnd_mem_endpoints hB) (poly.leftEnd_mem_endpoints hA)
  conv_lhs => rw [hIA.2.2.2, hIB.2.2.2]
  rw [P.interval_disjoint_iff (by omega)]
  unfold l r
  omega

/-! ### Properties of atoms: partition, OPT-intervals, and coarsest refinement -/

/-- Every non-root atom `a_i` (`1 ≤ i < m`) is a nonempty contiguous OPT-interval
(`polygons.tex:481`). -/
theorem atom_isOptInterval {i : ℕ} (hi1 : 1 ≤ i) (him : i < poly.m) :
    P.IsOptInterval (poly.atom i) := by
  have hi0 : i ≠ 0 := by omega
  have hlt : poly.endpoints[i - 1]'(by unfold m at him; omega) < poly.endpoints[i]'him :=
    (poly.endpoints_getElem_lt_iff (by omega) him).mpr (by omega)
  have hb1 := poly.endpoints_bounds (List.getElem_mem (l := poly.endpoints) (n := i - 1)
    (by unfold m at him; omega))
  have hb2 := poly.endpoints_bounds (List.getElem_mem (l := poly.endpoints) (n := i) him)
  refine ⟨poly.endpoints[i - 1]'(by unfold m at him; omega), poly.endpoints[i]'him,
    hb1.1, hlt, hb2.2, ?_⟩
  unfold atom
  simp only [hi0, ↓reduceIte, him, ↓reduceDIte]

theorem atom_nonempty {i : ℕ} (hi : i < poly.m) : (poly.atom i).Nonempty := by
  rcases Nat.eq_zero_or_pos i with rfl | hpos
  · refine ⟨P.u₀, ?_⟩
    unfold atom
    simp only [↓reduceIte, mem_compl, poly.headD_endpoints_eq]
    have hb := poly.endpoints_bounds (List.getElem_mem (l := poly.endpoints) (n := 0)
      (by have := poly.four_le_m; unfold m at this; omega))
    exact P.u₀_not_mem_interval hb.1
  · rcases poly.atom_isOptInterval hpos hi with ⟨a, b, _, hab, hb, heq⟩
    rw [heq]
    exact P.interval_nonempty hab (by omega)

theorem u₀_mem_atom_zero : P.u₀ ∈ poly.atom 0 := by
  unfold atom
  simp only [↓reduceIte, mem_compl, poly.headD_endpoints_eq]
  have hb := poly.endpoints_bounds (List.getElem_mem (l := poly.endpoints) (n := 0)
    (by have := poly.four_le_m; unfold m at this; omega))
  exact P.u₀_not_mem_interval hb.1

theorem v₀_mem_atom_zero : P.v₀ ∈ poly.atom 0 := by
  unfold atom
  simp only [↓reduceIte, mem_compl, poly.getLastD_endpoints_eq]
  have hb := poly.endpoints_bounds (List.getElem_mem (l := poly.endpoints) (n := poly.m - 1)
    (by have := poly.four_le_m; unfold m at this ⊢; omega))
  exact P.v₀_not_mem_interval hb.2

theorem u₀_not_mem_atom {i : ℕ} (hi1 : 1 ≤ i) (him : i < poly.m) : P.u₀ ∉ poly.atom i := by
  rcases poly.atom_isOptInterval hi1 him with ⟨a, b, ha, _, _, heq⟩
  rw [heq]
  exact P.u₀_not_mem_interval ha

theorem v₀_not_mem_atom {i : ℕ} (hi1 : 1 ≤ i) (him : i < poly.m) : P.v₀ ∉ poly.atom i := by
  rcases poly.atom_isOptInterval hi1 him with ⟨a, b, _, _, hb, heq⟩
  rw [heq]
  exact P.v₀_not_mem_interval hb

theorem atom_pairwiseDisjoint : (Set.Iio poly.m).PairwiseDisjoint poly.atom := by
  intro i hi j hj hij
  change i < poly.m at hi
  change j < poly.m at hj
  rw [Function.onFun, Finset.disjoint_left]
  intro v hvi hvj
  unfold atom at hvi hvj
  by_cases hi0 : i = 0
  · subst hi0
    have hj0 : j ≠ 0 := hij.symm
    simp only [↓reduceIte, mem_compl, poly.headD_endpoints_eq, poly.getLastD_endpoints_eq,
      P.mem_interval] at hvi
    simp only [hj0, ↓reduceIte, hj, ↓reduceDIte, P.mem_interval] at hvj
    have h0le := (poly.endpoints_getElem_le_iff (i := 0) (j := j - 1)
      (by have := poly.four_le_m; omega) (by omega)).mpr (by omega)
    have hlelast := (poly.endpoints_getElem_le_iff (i := j) (j := poly.m - 1)
      hj (by have := poly.four_le_m; omega)).mpr (by omega)
    exact hvi ⟨le_trans h0le hvj.1, lt_of_lt_of_le hvj.2 hlelast⟩
  · by_cases hj0 : j = 0
    · subst hj0
      simp only [↓reduceIte, mem_compl, poly.headD_endpoints_eq, poly.getLastD_endpoints_eq,
        P.mem_interval] at hvj
      simp only [hi0, ↓reduceIte, hi, ↓reduceDIte, P.mem_interval] at hvi
      have h0le := (poly.endpoints_getElem_le_iff (i := 0) (j := i - 1)
        (by have := poly.four_le_m; omega) (by omega)).mpr (by omega)
      have hlelast := (poly.endpoints_getElem_le_iff (i := i) (j := poly.m - 1)
        hi (by have := poly.four_le_m; omega)).mpr (by omega)
      exact hvj ⟨le_trans h0le hvi.1, lt_of_lt_of_le hvi.2 hlelast⟩
    · simp only [hi0, ↓reduceIte, hi, ↓reduceDIte, P.mem_interval] at hvi
      simp only [hj0, ↓reduceIte, hj, ↓reduceDIte, P.mem_interval] at hvj
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · have hle := (poly.endpoints_getElem_le_iff hi (by omega : j - 1 < poly.m)).mpr (by omega)
        omega
      · have hle := (poly.endpoints_getElem_le_iff hj (by omega : i - 1 < poly.m)).mpr (by omega)
        omega

/-- A contiguous union of non-root atoms `a_a ∪ … ∪ a_{b-1}` equals the OPT-interval
`[endpoints[a - 1], endpoints[b - 1])`. -/
theorem biUnion_atoms_Ico {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ poly.m) :
    (Finset.Ico a b).biUnion poly.atom =
      P.interval (poly.endpoints[a - 1]'(by unfold m at hb; omega))
        (poly.endpoints[b - 1]'(by unfold m at hb; omega)) := by
  ext v
  simp only [mem_biUnion, mem_Ico, P.mem_interval]
  constructor
  · rintro ⟨k, ⟨hak, hkb⟩, hvk⟩
    have hk0 : k ≠ 0 := by omega
    have hkm : k < poly.m := by omega
    unfold atom at hvk
    simp only [hk0, ↓reduceIte, hkm, ↓reduceDIte, P.mem_interval] at hvk
    have h1 := (poly.endpoints_getElem_le_iff (i := a - 1) (j := k - 1)
      (by omega) (by omega)).mpr (by omega)
    have h2 := (poly.endpoints_getElem_le_iff (i := k) (j := b - 1)
      hkm (by omega)).mpr (by omega)
    omega
  · rintro ⟨hlo, hhi⟩
    suffices ∀ d, (hd : a + d ≤ b) →
        (P.pos v).val < poly.endpoints[a + d - 1]'(by unfold m at hb; omega) →
        ∃ k, (a ≤ k ∧ k < a + d) ∧ v ∈ poly.atom k by
      obtain ⟨k, ⟨h1, h2⟩, hvk⟩ := this (b - a) (by omega)
        (by convert hhi using 2; omega)
      exact ⟨k, ⟨h1, by omega⟩, hvk⟩
    intro d
    induction d with
    | zero =>
      intro _ hlt
      have : poly.endpoints[a + 0 - 1]'(by unfold m at hb; omega) =
          poly.endpoints[a - 1]'(by unfold m at hb; omega) := by congr 1
      omega
    | succ d ih =>
      intro hle hlt
      by_cases hmid : (P.pos v).val < poly.endpoints[a + d - 1]'(by unfold m at hb; omega)
      · obtain ⟨k, ⟨h1, h2⟩, hvk⟩ := ih (by omega) hmid
        exact ⟨k, ⟨h1, by omega⟩, hvk⟩
      · refine ⟨a + d, ⟨by omega, by omega⟩, ?_⟩
        unfold atom
        have hne0 : a + d ≠ 0 := by omega
        have hltm : a + d < poly.m := by omega
        simp only [hne0, ↓reduceIte, hltm, ↓reduceDIte, P.mem_interval]
        have hlt' : (P.pos v).val < poly.endpoints[a + d]'hltm :=
          lt_of_lt_of_eq hlt (by congr 1)
        exact ⟨Nat.le_of_not_lt hmid, hlt'⟩

/-- Every cut `A ∈ 𝒞` is the union of the atoms `a_{ℓ(A)}, …, a_{r(A) - 1}` (Definition 4.8). -/
theorem cut_eq_biUnion_atoms {A : Finset V} (hA : A ∈ poly.C) :
    A = (Finset.Ico (poly.l A) (poly.r A)).biUnion poly.atom := by
  have hl := poly.l_bounds hA
  have hr := poly.r_bounds hA
  have hlr := poly.l_lt_r hA
  rw [poly.biUnion_atoms_Ico hl.1 (le_of_lt hlr) hr.2, poly.endpoints_l hA, poly.endpoints_r hA]
  exact (P.eq_interval_leftEnd_rightEnd (poly.mem_isOptInterval hA)).2.2.2

/-- The complement of the root atom `a₀` is the union of all non-root atoms `a₁, …, a_{m-1}`. -/
theorem atom_zero_eq_compl_biUnion :
    poly.atom 0 = ((Finset.Ico 1 poly.m).biUnion poly.atom)ᶜ := by
  have hm := poly.four_le_m
  rw [poly.biUnion_atoms_Ico (le_refl 1) (by omega) (le_refl poly.m)]
  unfold atom
  simp only [↓reduceIte, poly.headD_endpoints_eq, poly.getLastD_endpoints_eq, Nat.sub_self]

theorem biUnion_all_atoms : (Finset.range poly.m).biUnion poly.atom = Finset.univ := by
  have hm := poly.four_le_m
  have hsplit : Finset.range poly.m = insert 0 (Finset.Ico 1 poly.m) := by
    ext k; simp only [mem_range, mem_insert, mem_Ico]; omega
  rw [hsplit, biUnion_insert, poly.atom_zero_eq_compl_biUnion]
  ext v
  simp only [mem_union, mem_compl, mem_univ, iff_true]
  exact Classical.em _ |>.symm

/-- Every cut `A ∈ 𝒞` is disjoint from the root atom `a₀`. -/
theorem disjoint_atom_zero {A : Finset V} (hA : A ∈ poly.C) : Disjoint A (poly.atom 0) := by
  rw [poly.cut_eq_biUnion_atoms hA, poly.atom_zero_eq_compl_biUnion]
  exact disjoint_compl_right.mono_left
    (biUnion_subset_biUnion_of_subset_left _ (Ico_subset_Ico (poly.l_bounds hA).1 (poly.r_bounds hA).2))

/-- For a vertex `v` in atom `a_i` (`i < m`), `v ∈ A` iff `ℓ(A) ≤ i < r(A)`. -/
theorem mem_cut_iff_of_mem_atom {i : ℕ} (hi : i < poly.m) {v : V} (hv : v ∈ poly.atom i)
    {A : Finset V} (hA : A ∈ poly.C) :
    v ∈ A ↔ poly.l A ≤ i ∧ i < poly.r A := by
  conv_lhs => rw [poly.cut_eq_biUnion_atoms hA, mem_biUnion]
  constructor
  · rintro ⟨k, hk, hvk⟩
    have hk' : poly.l A ≤ k ∧ k < poly.r A := mem_Ico.mp hk
    have hkm : k < poly.m := by
      have := (poly.r_bounds hA).2
      omega
    have hki : k = i := by
      by_contra hne
      exact Finset.disjoint_left.mp (poly.atom_pairwiseDisjoint hkm hi hne) hvk hv
    rwa [← hki]
  · intro h
    exact ⟨i, mem_Ico.mpr h, hv⟩

/-- Every cut `A ∈ 𝒞` either contains `a_i` or is disjoint from `a_i`. -/
theorem atom_subset_or_disjoint {i : ℕ} (hi : i < poly.m) {A : Finset V} (hA : A ∈ poly.C) :
    poly.atom i ⊆ A ∨ Disjoint (poly.atom i) A := by
  by_cases hmem : i ∈ Finset.Ico (poly.l A) (poly.r A)
  · left
    rw [poly.cut_eq_biUnion_atoms hA]
    exact subset_biUnion_of_mem poly.atom hmem
  · right
    rw [poly.cut_eq_biUnion_atoms hA, disjoint_biUnion_right]
    intro k hk
    have hkm : k < poly.m := by
      have := (mem_Ico.mp hk).2
      have := (poly.r_bounds hA).2
      omega
    have hne : i ≠ k := fun h => hmem (h ▸ hk)
    exact poly.atom_pairwiseDisjoint hi hkm hne

/-- The union of all cuts in `𝒞` is precisely `a₁ ∪ … ∪ a_{m-1}` (the complement of `a₀`). -/
theorem biUnion_C_eq_nonroot_atoms :
    poly.C.biUnion id = (Finset.Ico 1 poly.m).biUnion poly.atom := by
  have hm := poly.four_le_m
  apply subset_antisymm
  · intro v hv
    rcases mem_biUnion.mp hv with ⟨A, hA, hvA⟩
    rw [poly.cut_eq_biUnion_atoms hA] at hvA
    exact biUnion_subset_biUnion_of_subset_left _
      (Ico_subset_Ico (poly.l_bounds hA).1 (poly.r_bounds hA).2) hvA
  · intro v hv
    -- Find A₀ with l(A₀) = 1 and A₁ with r(A₁) = m, and walk along a crossing path
    obtain ⟨A₀, hA₀, hA₀_end⟩ := poly.exists_cut_endpoint_eq (le_refl 1) (by omega)
    have hA₀_l : poly.l A₀ = 1 := by
      rcases hA₀_end with h | h
      · exact h
      · have := poly.r_bounds hA₀; omega
    obtain ⟨A₁, hA₁, hA₁_end⟩ := poly.exists_cut_endpoint_eq (by omega) (le_refl poly.m)
    have hA₁_r : poly.r A₁ = poly.m := by
      rcases hA₁_end with h | h
      · have := poly.l_bounds hA₁; omega
      · exact h
    rcases mem_biUnion.mp hv with ⟨k, hk, hvk⟩
    rw [mem_Ico] at hk
    obtain ⟨L, hL, hhead, hlast⟩ := poly.isComp.2.2.1 A₀ hA₀ A₁ hA₁
    have hex : ∃ idx : ℕ, ∃ hidx : idx < L.length, k < poly.r (L[idx]'hidx) := by
      refine ⟨L.length - 1, by have := List.length_pos_of_ne_nil hL.1; omega, ?_⟩
      rw [hL.last_eq hlast, hA₁_r]
      exact hk.2
    let s := Nat.find hex
    have hs_spec : ∃ hidx : s < L.length, k < poly.r (L[s]'hidx) := Nat.find_spec hex
    obtain ⟨hs_lt, hkr⟩ := hs_spec
    have hCs : L[s]'hs_lt ∈ poly.C := hL.2.1 _ (List.getElem_mem _)
    have hkl : poly.l (L[s]'hs_lt) ≤ k := by
      rcases Nat.eq_zero_or_pos s with hs0 | hspos
      · have h0 : L[s]'hs_lt = A₀ := by
          convert hL.head_eq hhead using 2
        rw [h0, hA₀_l]; exact hk.1
      · have hprev_lt : s - 1 < L.length := by omega
        have hnot := Nat.find_min hex (m := s - 1) (by omega)
        push Not at hnot
        have hprev_r : poly.r (L[s - 1]'hprev_lt) ≤ k := hnot hprev_lt
        have hprev_C : L[s - 1]'hprev_lt ∈ poly.C := hL.2.1 _ (List.getElem_mem _)
        have hcross := hL.getElem_crosses (i := s - 1) (by omega)
        have hcross' : Crosses (L[s - 1]'hprev_lt) (L[s]'hs_lt) := by
          convert hcross using 2; omega
        rcases (P.crosses_iff_crossesOnLeft_or_right
          (poly.mem_isOptInterval hprev_C) (poly.mem_isOptInterval hCs)).mp hcross' with hL' | hR'
        · have := (poly.crossesOnLeft_iff_arc hprev_C hCs).mp hL'; omega
        · have := (poly.crossesOnLeft_iff_arc hCs hprev_C).mp
            (P.crossesOnRight_iff_crossesOnLeft_symm.mp hR')
          omega
    exact mem_biUnion.mpr ⟨L[s]'hs_lt, hCs, by
      rw [poly.cut_eq_biUnion_atoms hCs]
      exact mem_biUnion.mpr ⟨k, mem_Ico.mpr ⟨hkl, hkr⟩, hvk⟩⟩

private theorem atom_sep_pos {a b : ℕ} (ha1 : 1 ≤ a) (hab : a < b) (hbm : b < poly.m)
    (hcut_iff : ∀ A ∈ poly.C,
      (poly.l A ≤ a ∧ a < poly.r A) ↔ (poly.l A ≤ b ∧ b < poly.r A)) : False := by
  -- Arc a + 1 sits strictly between a and b; pick A ∈ 𝒞 with endpoint a + 1
  obtain ⟨A, hA, hAend⟩ := poly.exists_cut_endpoint_eq (by omega : 1 ≤ a + 1) (by omega)
  have hA_in : a + 1 ≤ poly.l A ∧ poly.r A ≤ b := by
    have hI := hcut_iff A hA
    have hlr := poly.l_lt_r hA
    rcases hAend with hl | hr
    · refine ⟨by omega, ?_⟩
      by_contra hgt
      have : poly.l A ≤ b ∧ b < poly.r A := ⟨by omega, by omega⟩
      have := hI.mpr this
      omega
    · have : poly.l A ≤ a ∧ a < poly.r A := ⟨by omega, by omega⟩
      have := hI.mp this
      omega
  -- Pick B ∈ 𝒞 containing atom a (hence l(B) ≤ a)
  obtain ⟨x, hxa⟩ := poly.atom_nonempty (by omega : a < poly.m)
  have hxU : x ∈ poly.C.biUnion id := by
    rw [poly.biUnion_C_eq_nonroot_atoms]
    exact mem_biUnion.mpr ⟨a, mem_Ico.mpr ⟨ha1, by omega⟩, hxa⟩
  rcases mem_biUnion.mp hxU with ⟨B, hB, hxB⟩
  have hB_l : poly.l B ≤ a :=
    ((poly.mem_cut_iff_of_mem_atom (by omega : a < poly.m) hxa hB).mp hxB).1
  -- Walk along a crossing path from A to B; take first cut leaving [a + 1, b]
  obtain ⟨L, hL, hhead, hlast⟩ := poly.isComp.2.2.1 A hA B hB
  have hex : ∃ idx : ℕ, ∃ hidx : idx < L.length,
      ¬ (a + 1 ≤ poly.l (L[idx]'hidx) ∧ poly.r (L[idx]'hidx) ≤ b) := by
    refine ⟨L.length - 1, by have := List.length_pos_of_ne_nil hL.1; omega, ?_⟩
    rw [hL.last_eq hlast]
    omega
  let s := Nat.find hex
  obtain ⟨hs_lt, hs_out⟩ := Nat.find_spec hex
  have hs_pos : 0 < s := by
    by_contra h0
    have hs0 : s = 0 := by omega
    have hEq : L[s]'hs_lt = A := by convert hL.head_eq hhead using 2
    rw [hEq] at hs_out
    exact hs_out hA_in
  have hprev_lt : s - 1 < L.length := by omega
  have hprev_in : a + 1 ≤ poly.l (L[s - 1]'hprev_lt) ∧ poly.r (L[s - 1]'hprev_lt) ≤ b := by
    have hmin := Nat.find_min hex (m := s - 1) (by omega)
    push Not at hmin
    exact hmin hprev_lt
  have hCprev : L[s - 1]'hprev_lt ∈ poly.C := hL.2.1 _ (List.getElem_mem _)
  have hCs : L[s]'hs_lt ∈ poly.C := hL.2.1 _ (List.getElem_mem _)
  have hcross : Crosses (L[s - 1]'hprev_lt) (L[s]'hs_lt) := by
    convert hL.getElem_crosses (i := s - 1) (by omega) using 2
    omega
  have hI_s := hcut_iff (L[s]'hs_lt) hCs
  have hs_out' : ¬ (a + 1 ≤ poly.l (L[s]'hs_lt) ∧ poly.r (L[s]'hs_lt) ≤ b) := hs_out
  rcases (P.crosses_iff_crossesOnLeft_or_right
    (poly.mem_isOptInterval hCprev) (poly.mem_isOptInterval hCs)).mp hcross with hL' | hR'
  · have hcr := (poly.crossesOnLeft_iff_arc hCprev hCs).mp hL'
    have h1 : poly.l (L[s]'hs_lt) ≤ b ∧ b < poly.r (L[s]'hs_lt) := by omega
    have h2 := hI_s.mpr h1
    omega
  · have hcr := (poly.crossesOnLeft_iff_arc hCs hCprev).mp
      (P.crossesOnRight_iff_crossesOnLeft_symm.mp hR')
    have h1 : poly.l (L[s]'hs_lt) ≤ a ∧ a < poly.r (L[s]'hs_lt) := by omega
    have h2 := hI_s.mp h1
    omega

/-- **Definition 4.8 (coarsest partition)**: two vertices `u, v ∈ V` belong to the same cuts of
`𝒞` iff they lie in the same atom `a_i`. -/
theorem atom_coarsest_partition (u v : V) :
    (∀ A ∈ poly.C, u ∈ A ↔ v ∈ A) ↔ ∃ i < poly.m, u ∈ poly.atom i ∧ v ∈ poly.atom i := by
  constructor
  · intro heq
    have hu_all : u ∈ (Finset.range poly.m).biUnion poly.atom := by
      rw [poly.biUnion_all_atoms]; exact mem_univ u
    have hv_all : v ∈ (Finset.range poly.m).biUnion poly.atom := by
      rw [poly.biUnion_all_atoms]; exact mem_univ v
    rcases mem_biUnion.mp hu_all with ⟨i, hi, hui⟩
    rcases mem_biUnion.mp hv_all with ⟨j, hj, hvj⟩
    rw [mem_range] at hi hj
    suffices i = j by exact ⟨i, hi, hui, this ▸ hvj⟩
    by_contra hne
    have hsep_root : ∀ {k : ℕ} {x y : V}, 1 ≤ k → k < poly.m →
        x ∈ poly.atom 0 → y ∈ poly.atom k → (∀ A ∈ poly.C, x ∈ A ↔ y ∈ A) → False := by
      intro k x y hk1 hkm hx0 hyk hxy
      have hyU : y ∈ poly.C.biUnion id := by
        rw [poly.biUnion_C_eq_nonroot_atoms]
        exact mem_biUnion.mpr ⟨k, mem_Ico.mpr ⟨hk1, hkm⟩, hyk⟩
      rcases mem_biUnion.mp hyU with ⟨A, hA, hyA⟩
      have hxA : x ∈ A := (hxy A hA).mpr hyA
      exact Finset.disjoint_left.mp (poly.disjoint_atom_zero hA) hxA hx0
    rcases Nat.eq_zero_or_pos i with rfl | hi1
    · exact hsep_root (by omega) hj hui hvj heq
    rcases Nat.eq_zero_or_pos j with rfl | hj1
    · exact hsep_root hi1 hi hvj hui (fun A hA => (heq A hA).symm)
    have hcut_iff : ∀ A ∈ poly.C,
        (poly.l A ≤ i ∧ i < poly.r A) ↔ (poly.l A ≤ j ∧ j < poly.r A) := by
      intro A hA
      rw [← poly.mem_cut_iff_of_mem_atom hi hui hA, ← poly.mem_cut_iff_of_mem_atom hj hvj hA]
      exact heq A hA
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact poly.atom_sep_pos hi1 hlt hj hcut_iff
    · exact poly.atom_sep_pos hj1 hgt hi (fun A hA => (hcut_iff A hA).symm)
  · rintro ⟨i, hi, hui, hvj⟩ A hA
    rcases poly.atom_subset_or_disjoint hi hA with hsub | hdisj
    · exact ⟨fun _ => hsub hvj, fun _ => hsub hui⟩
    · exact ⟨fun hu => absurd hu (Finset.disjoint_left.mp hdisj hui),
             fun hv => absurd hv (Finset.disjoint_left.mp hdisj hvj)⟩

/-! ### Basic properties of left and right hierarchies (Definition 4.10) -/

theorem mem_leftHierarchy {A : Finset V} :
    A ∈ poly.leftHierarchy ↔ A ∈ poly.C ∧ ¬ P.CrossedOnLeft η A := by
  simp [leftHierarchy]

theorem mem_rightHierarchy {A : Finset V} :
    A ∈ poly.rightHierarchy ↔ A ∈ poly.C ∧ ¬ P.CrossedOnRight η A := by
  simp [rightHierarchy]

theorem leftHierarchy_subset : poly.leftHierarchy ⊆ poly.C :=
  fun _ h => (poly.mem_leftHierarchy.mp h).1

theorem rightHierarchy_subset : poly.rightHierarchy ⊆ poly.C :=
  fun _ h => (poly.mem_rightHierarchy.mp h).1

/-- `ℒ` and `ℛ` are disjoint. -/
theorem disjoint_leftHierarchy_rightHierarchy :
    Disjoint poly.leftHierarchy poly.rightHierarchy := by
  rw [Finset.disjoint_left]
  intro A hL hR
  rcases poly.mem_leftHierarchy.mp hL with ⟨hA, hnotL⟩
  rcases poly.mem_rightHierarchy.mp hR with ⟨_, hnotR⟩
  rcases poly.mem_crossedOnOneSide hA with ⟨hCL, _⟩ | ⟨_, hCR⟩
  · exact hnotL hCL
  · exact hnotR hCR

/-- `ℒ ∪ ℛ = 𝒞`: the left and right hierarchies partition `𝒞` (Definition 4.10). -/
theorem leftHierarchy_union_rightHierarchy :
    poly.leftHierarchy ∪ poly.rightHierarchy = poly.C := by
  ext A
  simp only [mem_union, poly.mem_leftHierarchy, poly.mem_rightHierarchy]
  constructor
  · rintro (⟨hA, _⟩ | ⟨hA, _⟩) <;> exact hA
  · intro hA
    rcases poly.mem_crossedOnOneSide hA with ⟨_, hnotR⟩ | ⟨hnotL, _⟩
    · exact Or.inr ⟨hA, hnotR⟩
    · exact Or.inl ⟨hA, hnotL⟩

theorem mem_leftHierarchy_iff_crossedOnRight {A : Finset V} (hA : A ∈ poly.C) :
    A ∈ poly.leftHierarchy ↔ P.CrossedOnRight η A := by
  rw [poly.mem_leftHierarchy]
  have h1 := poly.mem_crossedOnOneSide hA
  unfold PolygonSetting.CrossedOnOneSide at h1
  tauto

theorem mem_rightHierarchy_iff_crossedOnLeft {A : Finset V} (hA : A ∈ poly.C) :
    A ∈ poly.rightHierarchy ↔ P.CrossedOnLeft η A := by
  rw [poly.mem_rightHierarchy]
  have h1 := poly.mem_crossedOnOneSide hA
  unfold PolygonSetting.CrossedOnOneSide at h1
  tauto

theorem exists_crosses_on_right_of_mem_leftHierarchy {A : Finset V}
    (hA : A ∈ poly.leftHierarchy) :
    ∃ B ∈ poly.rightHierarchy, P.CrossesOnRight B A := by
  have hAC := poly.leftHierarchy_subset hA
  obtain ⟨B, hB, hBA⟩ := (poly.crossedOnRight_iff_exists_in_C hAC).mp
    ((poly.mem_leftHierarchy_iff_crossedOnRight hAC).mp hA)
  have hBL : P.CrossedOnLeft η B :=
    ⟨A, poly.mem_isZNearMinCut hAC, P.crossesOnRight_iff_crossesOnLeft_symm.mp hBA⟩
  exact ⟨B, (poly.mem_rightHierarchy_iff_crossedOnLeft hB).mpr hBL, hBA⟩

theorem exists_crosses_on_left_of_mem_rightHierarchy {A : Finset V}
    (hA : A ∈ poly.rightHierarchy) :
    ∃ B ∈ poly.leftHierarchy, P.CrossesOnLeft B A := by
  have hAC := poly.rightHierarchy_subset hA
  obtain ⟨B, hB, hBA⟩ := (poly.crossedOnLeft_iff_exists_in_C hAC).mp
    ((poly.mem_rightHierarchy_iff_crossedOnLeft hAC).mp hA)
  have hBR : P.CrossedOnRight η B :=
    ⟨A, poly.mem_isZNearMinCut hAC, P.crossesOnRight_iff_crossesOnLeft_symm.mpr hBA⟩
  exact ⟨B, (poly.mem_leftHierarchy_iff_crossedOnRight hB).mpr hBR, hBA⟩

theorem leftHierarchy_nonempty : poly.leftHierarchy.Nonempty := by
  obtain ⟨A, hA⟩ := poly.isComp.1
  rw [← poly.leftHierarchy_union_rightHierarchy, mem_union] at hA
  rcases hA with hL | hR
  · exact ⟨A, hL⟩
  · obtain ⟨B, hB, _⟩ := poly.exists_crosses_on_left_of_mem_rightHierarchy hR
    exact ⟨B, hB⟩

theorem rightHierarchy_nonempty : poly.rightHierarchy.Nonempty := by
  obtain ⟨A, hA⟩ := poly.leftHierarchy_nonempty
  obtain ⟨B, hB, _⟩ := poly.exists_crosses_on_right_of_mem_leftHierarchy hA
  exact ⟨B, hB⟩

end Polygon

end -- public section

end MetricTSP
