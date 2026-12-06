module

public import MetricTSP.Polygons.Happy

import MetricTSP.Polygons.BothSidesDefs
import MetricTSP.Cuts.Basic

/-!
# Mapping relevant polygon cuts to interior OPT edges (Section 4.4, Lemma 4.28)

Formalization of **Lemma 4.28** (`lem:4cutmapping`, `polygons.tex:872–895`): for a polygon `poly`
with atoms `a₀, …, a_{m-1}` and interior `OPT` edges `e₂*, …, e_{m-1}*`, we define the families
`𝒞'_ℛ = ℛ ∪ {a_i : 1 ≤ i ≤ m - 1, z(δ(a_i)) ≤ 2 + η}` and
`𝒞'_ℒ = ℒ ∪ {a_i : 1 ≤ i ≤ m - 1, z(δ(a_i)) ≤ 2 + η}`, prove that both are laminar, and define
the explicit arc-assignment maps `mapR` on `𝒞'_ℛ` and `mapL` on `𝒞'_ℒ` following the `argmax`
construction of `polygons.tex:883–894`:

* `arcOptEdge_injOn` and `cut_Eopt_relevantCuts`: `e₁*, …, e_m*` are distinct and every relevant
  cut `S ∈ 𝒞'` has `δ_{E*}(S) = {e_{ℓ(S)}*, e_{r(S)}*}`.
* `relevantAtoms`, `rightRelevantCuts` (`𝒞'_ℛ`), `leftRelevantCuts` (`𝒞'_ℒ`), and their
  laminarity (`laminar_rightRelevantCuts`, `laminar_leftRelevantCuts`).
* `mapR`, `mapL`, `cutsMappedR`, `cutsMappedL`, `IsMappedTo`, `IsDoublyMapped`: each cut in `𝒞'_ℛ`
  (resp. `𝒞'_ℒ`) is assigned to `ℓ(S)` or `r(S)` in `{2, …, m - 1}`, preferring the endpoint where
  it attains maximum cardinality in its hierarchy; every interior edge `e_i*` receives at most two
  cuts from `𝒞'_ℛ` and at most two from `𝒞'_ℒ` (at most four in total), every mapped edge lies in
  `δ_{E*}(S)`, every non-atom cut `S ∈ 𝒞` is mapped to one interior `OPT` edge, and every atom in
  `𝒞'` is mapped to two (not necessarily distinct) interior `OPT` edges (with `a₁` doubly-mapped
  to `e₂*` and `a_{m-1}` doubly-mapped to `e_{m-1}*`).
* `lemma_4_28` (`lem:4cutmapping`): combines these properties in the exact statement of Lemma 4.28.
-/

namespace MetricTSP.Polygon

open Finset

@[expose] public section

variable {V : Type*} [Fintype V] [DecidableEq V] {P : PolygonSetting V} {η : ℝ}
variable (poly : Polygon P η)

/-- The non-root atoms of `poly` that are `η`-near minimum cuts with respect to `z`:
`{a_i : 1 ≤ i ≤ m - 1, z(δ(a_i)) ≤ 2 + η}` (`polygons.tex:795, 877`). -/
noncomputable def relevantAtoms : Finset (Finset V) :=
  letI := Classical.decPred fun S : Finset V => IsNearMinCut P.Ez P.z η S
  ((Finset.Ico 1 poly.m).image poly.atom).filter fun S => IsNearMinCut P.Ez P.z η S

/-- The extended right hierarchy `𝒞'_ℛ = ℛ ∪ {a_i : 1 ≤ i ≤ m - 1, z(δ(a_i)) ≤ 2 + η}`
(`polygons.tex:877`). -/
noncomputable def rightRelevantCuts : Finset (Finset V) :=
  poly.rightHierarchy ∪ poly.relevantAtoms

/-- The extended left hierarchy `𝒞'_ℒ = ℒ ∪ {a_i : 1 ≤ i ≤ m - 1, z(δ(a_i)) ≤ 2 + η}`
(`polygons.tex:877`). -/
noncomputable def leftRelevantCuts : Finset (Finset V) :=
  poly.leftHierarchy ∪ poly.relevantAtoms

/-- Arc-index map on `𝒞'_ℛ` for Lemma 4.28 (`polygons.tex:883–894`): if `ℓ(S) ≥ 2` and `S` has
maximum cardinality among cuts in `𝒞'_ℛ` sharing left arc `ℓ(S)`, map `S` to `ℓ(S)`; otherwise map
`S` to `r(S)`. -/
noncomputable def mapR (S : Finset V) : ℕ :=
  if 2 ≤ poly.l S ∧ ∀ A ∈ poly.rightRelevantCuts, poly.l A = poly.l S → A.card ≤ S.card then
    poly.l S
  else
    poly.r S

/-- Arc-index map on `𝒞'_ℒ` for Lemma 4.28 (`polygons.tex:883–894`): if `r(S) ≤ m - 1` and `S` has
maximum cardinality among cuts in `𝒞'_ℒ` sharing right arc `r(S)`, map `S` to `r(S)`; otherwise map
`S` to `ℓ(S)`. -/
noncomputable def mapL (S : Finset V) : ℕ :=
  if poly.r S ≤ poly.m - 1 ∧ ∀ A ∈ poly.leftRelevantCuts, poly.r A = poly.r S → A.card ≤ S.card then
    poly.r S
  else
    poly.l S

/-- The cuts of `𝒞'_ℛ` mapped to interior arc `i` (`2 ≤ i < m`). -/
noncomputable def cutsMappedR (i : ℕ) : Finset (Finset V) :=
  poly.rightRelevantCuts.filter fun S => poly.mapR S = i

/-- The cuts of `𝒞'_ℒ` mapped to interior arc `i` (`2 ≤ i < m`). -/
noncomputable def cutsMappedL (i : ℕ) : Finset (Finset V) :=
  poly.leftRelevantCuts.filter fun S => poly.mapL S = i

/-- Cut `S` is mapped to interior arc `i` (i.e., to `e_i*`) in either hierarchy. -/
def IsMappedTo (i : ℕ) (S : Finset V) : Prop :=
  S ∈ poly.cutsMappedR i ∨ S ∈ poly.cutsMappedL i

/-- Cut `S` is doubly-mapped to interior arc `i` (`polygons.tex:947`): it is mapped to `e_i*` in
both `𝒞'_ℛ` and `𝒞'_ℒ`. -/
def IsDoublyMapped (i : ℕ) (S : Finset V) : Prop :=
  S ∈ poly.cutsMappedR i ∧ S ∈ poly.cutsMappedL i

end -- @[expose] public section

public section

variable {V : Type*} [Fintype V] [DecidableEq V] {P : PolygonSetting V} {η : ℝ}
variable (poly : Polygon P η)

/-! ### Basic properties of `arcOptEdge`, atoms, and `relevantAtoms` -/

theorem arcOptEdge_injOn :
    Set.InjOn poly.arcOptEdge (Set.Icc 1 poly.m) := by
  intro i hi j hj hij
  have hi1 : 1 ≤ i := hi.1
  have him : i ≤ poly.m := hi.2
  have hj1 : 1 ≤ j := hj.1
  have hjm : j ≤ poly.m := hj.2
  have hi_lt : i - 1 < poly.m := by omega
  have hj_lt : j - 1 < poly.m := by omega
  unfold arcOptEdge at hij
  simp only [hi1, him, hj1, hjm, and_self, ↓reduceDIte] at hij
  have hfin := P.optEdge_injective hij
  have hval : poly.endpoints[i - 1]'hi_lt - 1 =
      poly.endpoints[j - 1]'hj_lt - 1 := congrArg Fin.val hfin
  have hbi := poly.endpoints_bounds (List.getElem_mem (l := poly.endpoints) (n := i - 1) hi_lt)
  have hbj := poly.endpoints_bounds (List.getElem_mem (l := poly.endpoints) (n := j - 1) hj_lt)
  have heq : poly.endpoints[i - 1]'hi_lt = poly.endpoints[j - 1]'hj_lt := by omega
  have hidx1 := poly.idxOf_endpoints_getElem hi_lt
  have hidx2 := poly.idxOf_endpoints_getElem hj_lt
  rw [heq] at hidx1
  omega

theorem l_atom {k : ℕ} (hk1 : 1 ≤ k) (hkm : k < poly.m) :
    poly.l (poly.atom k) = k := by
  have hk0 : k ≠ 0 := by omega
  have hk_lt : k - 1 < poly.m := by omega
  have ha : poly.atom k = P.interval (poly.endpoints[k - 1]'hk_lt) (poly.endpoints[k]'hkm) := by
    unfold atom; simp only [hk0, ↓reduceIte, hkm, ↓reduceDIte]; rfl
  have hlt : poly.endpoints[k - 1]'hk_lt < poly.endpoints[k]'hkm :=
    (poly.endpoints_getElem_lt_iff hk_lt hkm).mpr (by omega)
  have hb := poly.endpoints_bounds (List.getElem_mem (l := poly.endpoints) (n := k) hkm)
  unfold l
  rw [ha, P.leftEnd_interval hlt (by have := P.three_le_card; omega),
    poly.idxOf_endpoints_getElem hk_lt]
  omega

theorem r_atom {k : ℕ} (hk1 : 1 ≤ k) (hkm : k < poly.m) :
    poly.r (poly.atom k) = k + 1 := by
  have hk0 : k ≠ 0 := by omega
  have hk_lt : k - 1 < poly.m := by omega
  have ha : poly.atom k = P.interval (poly.endpoints[k - 1]'hk_lt) (poly.endpoints[k]'hkm) := by
    unfold atom; simp only [hk0, ↓reduceIte, hkm, ↓reduceDIte]; rfl
  have hlt : poly.endpoints[k - 1]'hk_lt < poly.endpoints[k]'hkm :=
    (poly.endpoints_getElem_lt_iff hk_lt hkm).mpr (by omega)
  have hb := poly.endpoints_bounds (List.getElem_mem (l := poly.endpoints) (n := k) hkm)
  unfold r
  rw [ha, P.rightEnd_interval hlt (by have := P.three_le_card; omega),
    poly.idxOf_endpoints_getElem hkm]

theorem mem_relevantAtoms {S : Finset V} :
    S ∈ poly.relevantAtoms ↔
      ∃ k, 1 ≤ k ∧ k < poly.m ∧ S = poly.atom k ∧ P.IsZNearMinCut η S := by
  unfold relevantAtoms
  simp only [mem_filter, mem_image, mem_Ico]
  constructor
  · rintro ⟨⟨k, ⟨hk1, hkm⟩, rfl⟩, hnmc⟩
    exact ⟨k, hk1, hkm, rfl, poly.atom_nonempty hkm,
      poly.u₀_not_mem_atom hk1 hkm, poly.v₀_not_mem_atom hk1 hkm, hnmc⟩
  · rintro ⟨k, hk1, hkm, rfl, hZ⟩
    exact ⟨⟨k, ⟨hk1, hkm⟩, rfl⟩, hZ.2.2.2⟩

theorem relevantCuts_eq_union :
    poly.relevantCuts = poly.C ∪ poly.relevantAtoms := rfl

theorem disjoint_C_relevantAtoms : Disjoint poly.C poly.relevantAtoms := by
  rw [Finset.disjoint_left]
  intro S hSC hSA
  rcases poly.mem_relevantAtoms.mp hSA with ⟨k, hk1, hkm, rfl, _⟩
  exact poly.not_mem_C_of_eq_atom hk1 hkm hSC

theorem rightRelevantCuts_subset_relevantCuts :
    poly.rightRelevantCuts ⊆ poly.relevantCuts :=
  union_subset_union poly.rightHierarchy_subset subset_rfl

theorem leftRelevantCuts_subset_relevantCuts :
    poly.leftRelevantCuts ⊆ poly.relevantCuts :=
  union_subset_union poly.leftHierarchy_subset subset_rfl

theorem rightRelevantCuts_union_leftRelevantCuts :
    poly.rightRelevantCuts ∪ poly.leftRelevantCuts = poly.relevantCuts := by
  unfold rightRelevantCuts leftRelevantCuts relevantCuts relevantAtoms
  rw [← poly.leftHierarchy_union_rightHierarchy]
  ext S; simp only [mem_union]; tauto

theorem rightRelevantCuts_inter_leftRelevantCuts :
    poly.rightRelevantCuts ∩ poly.leftRelevantCuts = poly.relevantAtoms := by
  unfold rightRelevantCuts leftRelevantCuts
  ext S
  simp only [mem_inter, mem_union]
  constructor
  · rintro ⟨hR | hA, hL | hA⟩
    · exact absurd hL (Finset.disjoint_right.mp poly.disjoint_leftHierarchy_rightHierarchy hR)
    · exact hA
    · exact hA
    · exact hA
  · intro hA; exact ⟨Or.inr hA, Or.inr hA⟩

/-! ### Span, endpoint bounds, and boundary `OPT` edges of relevant cuts -/

theorem relevantCuts_eq_span {S : Finset V} (hS : S ∈ poly.relevantCuts) :
    S = poly.span (poly.l S) (poly.r S) := by
  rcases poly.mem_relevantCuts.mp hS with hC | ⟨k, hk1, hkm, rfl, _⟩
  · exact poly.cut_eq_span hC
  · rw [poly.l_atom hk1 hkm, poly.r_atom hk1 hkm, poly.span_singleton]

theorem relevantCuts_arc_bounds {S : Finset V} (hS : S ∈ poly.relevantCuts) :
    1 ≤ poly.l S ∧ poly.l S < poly.r S ∧ poly.r S ≤ poly.m := by
  rcases poly.mem_relevantCuts.mp hS with hC | ⟨k, hk1, hkm, rfl, _⟩
  · exact ⟨(poly.l_bounds hC).1, poly.l_lt_r hC, (poly.r_bounds hC).2⟩
  · rw [poly.l_atom hk1 hkm, poly.r_atom hk1 hkm]; omega

theorem relevantCuts_subset_iff_arc {A B : Finset V}
    (hA : A ∈ poly.relevantCuts) (hB : B ∈ poly.relevantCuts) :
    A ⊆ B ↔ poly.l B ≤ poly.l A ∧ poly.r A ≤ poly.r B := by
  have hbA := poly.relevantCuts_arc_bounds hA
  have hbB := poly.relevantCuts_arc_bounds hB
  have hAeq := poly.relevantCuts_eq_span hA
  have hBeq := poly.relevantCuts_eq_span hB
  constructor
  · intro hsub
    obtain ⟨v1, hv1⟩ := poly.atom_nonempty (by omega : poly.l A < poly.m)
    obtain ⟨v2, hv2⟩ := poly.atom_nonempty (by omega : poly.r A - 1 < poly.m)
    have hv1A : v1 ∈ A := by
      rw [hAeq]; exact mem_biUnion.mpr ⟨poly.l A, mem_Ico.mpr ⟨le_refl _, hbA.2.1⟩, hv1⟩
    have hv2A : v2 ∈ A := by
      rw [hAeq]; exact mem_biUnion.mpr ⟨poly.r A - 1, mem_Ico.mpr ⟨by omega, by omega⟩, hv2⟩
    have hv1B : v1 ∈ poly.span (poly.l B) (poly.r B) := hBeq ▸ hsub hv1A
    have hv2B : v2 ∈ poly.span (poly.l B) (poly.r B) := hBeq ▸ hsub hv2A
    have h1 := (poly.mem_span_iff_atom hbB.2.2 (by omega) hv1).mp hv1B
    have h2 := (poly.mem_span_iff_atom hbB.2.2 (by omega) hv2).mp hv2B
    omega
  · rintro ⟨hl, hr⟩
    rw [hAeq, hBeq]
    exact biUnion_subset_biUnion_of_subset_left _ (Ico_subset_Ico hl hr)

theorem cut_Eopt_relevantCuts {S : Finset V} (hS : S ∈ poly.relevantCuts) :
    cut P.Eopt S = {poly.arcOptEdge (poly.l S), poly.arcOptEdge (poly.r S)} := by
  have hb := poly.relevantCuts_arc_bounds hS
  have hl_lt : poly.l S - 1 < poly.m := by omega
  have hr_lt : poly.r S - 1 < poly.m := by omega
  have hspan : S = P.interval (poly.endpoints[poly.l S - 1]'hl_lt)
      (poly.endpoints[poly.r S - 1]'hr_lt) := by
    conv_lhs => rw [poly.relevantCuts_eq_span hS]
    exact poly.biUnion_atoms_Ico hb.1 (le_of_lt hb.2.1) hb.2.2
  have hbl := poly.endpoints_bounds (List.getElem_mem (l := poly.endpoints) (n := poly.l S - 1) hl_lt)
  have hbr := poly.endpoints_bounds (List.getElem_mem (l := poly.endpoints) (n := poly.r S - 1) hr_lt)
  have hlt : poly.endpoints[poly.l S - 1]'hl_lt < poly.endpoints[poly.r S - 1]'hr_lt :=
    (poly.endpoints_getElem_lt_iff hl_lt hr_lt).mpr (by omega)
  have hcut : cut P.Eopt S =
      {P.optEdge ⟨poly.endpoints[poly.l S - 1]'hl_lt - 1, by have := P.three_le_card; omega⟩,
       P.optEdge ⟨poly.endpoints[poly.r S - 1]'hr_lt - 1, by have := P.three_le_card; omega⟩} := by
    conv_lhs => rw [hspan]
    exact P.cut_Eopt_interval hbl.1 hlt hbr.2
  rw [hcut]
  have hl_cond : 1 ≤ poly.l S ∧ poly.l S ≤ poly.m := ⟨hb.1, by omega⟩
  have hr_cond : 1 ≤ poly.r S ∧ poly.r S ≤ poly.m := ⟨by omega, hb.2.2⟩
  unfold arcOptEdge
  simp only [hl_cond, hr_cond, and_self, ↓reduceDIte]
  rfl

/-! ### Laminarity of `𝒞'_ℛ` and `𝒞'_ℒ` -/

theorem laminar_rightRelevantCuts {A B : Finset V}
    (hA : A ∈ poly.rightRelevantCuts) (hB : B ∈ poly.rightRelevantCuts) :
    A ⊆ B ∨ B ⊆ A ∨ Disjoint A B := by
  rcases mem_union.mp hA with hAR | hAA <;> rcases mem_union.mp hB with hBR | hBA
  · exact poly.laminar_rightHierarchy hAR hBR
  · rcases poly.mem_relevantAtoms.mp hBA with ⟨k, _, hkm, rfl, _⟩
    rcases poly.atom_subset_or_disjoint hkm (poly.rightHierarchy_subset hAR) with hsub | hdisj
    · exact Or.inr (Or.inl hsub)
    · exact Or.inr (Or.inr hdisj.symm)
  · rcases poly.mem_relevantAtoms.mp hAA with ⟨k, _, hkm, rfl, _⟩
    rcases poly.atom_subset_or_disjoint hkm (poly.rightHierarchy_subset hBR) with hsub | hdisj
    · exact Or.inl hsub
    · exact Or.inr (Or.inr hdisj)
  · rcases poly.mem_relevantAtoms.mp hAA with ⟨i, _, him, rfl, _⟩
    rcases poly.mem_relevantAtoms.mp hBA with ⟨j, _, hjm, rfl, _⟩
    by_cases hij : i = j
    · subst hij; exact Or.inl (subset_refl _)
    · exact Or.inr (Or.inr (poly.atom_disjoint him hjm hij))

theorem laminar_leftRelevantCuts {A B : Finset V}
    (hA : A ∈ poly.leftRelevantCuts) (hB : B ∈ poly.leftRelevantCuts) :
    A ⊆ B ∨ B ⊆ A ∨ Disjoint A B := by
  rcases mem_union.mp hA with hAL | hAA <;> rcases mem_union.mp hB with hBL | hBA
  · exact poly.laminar_leftHierarchy hAL hBL
  · rcases poly.mem_relevantAtoms.mp hBA with ⟨k, _, hkm, rfl, _⟩
    rcases poly.atom_subset_or_disjoint hkm (poly.leftHierarchy_subset hAL) with hsub | hdisj
    · exact Or.inr (Or.inl hsub)
    · exact Or.inr (Or.inr hdisj.symm)
  · rcases poly.mem_relevantAtoms.mp hAA with ⟨k, _, hkm, rfl, _⟩
    rcases poly.atom_subset_or_disjoint hkm (poly.leftHierarchy_subset hBL) with hsub | hdisj
    · exact Or.inl hsub
    · exact Or.inr (Or.inr hdisj)
  · rcases poly.mem_relevantAtoms.mp hAA with ⟨i, _, him, rfl, _⟩
    rcases poly.mem_relevantAtoms.mp hBA with ⟨j, _, hjm, rfl, _⟩
    by_cases hij : i = j
    · subst hij; exact Or.inl (subset_refl _)
    · exact Or.inr (Or.inr (poly.atom_disjoint him hjm hij))

private theorem not_disjoint_of_eq_l {A B : Finset V}
    (hA : A ∈ poly.relevantCuts) (hB : B ∈ poly.relevantCuts) (hl : poly.l A = poly.l B) :
    ¬ Disjoint A B := by
  have hbA := poly.relevantCuts_arc_bounds hA
  have hbB := poly.relevantCuts_arc_bounds hB
  obtain ⟨v, hv⟩ := poly.atom_nonempty (by omega : poly.l A < poly.m)
  have hvA : v ∈ A := by
    rw [poly.relevantCuts_eq_span hA]
    exact mem_biUnion.mpr ⟨poly.l A, mem_Ico.mpr ⟨le_refl _, hbA.2.1⟩, hv⟩
  have hvB : v ∈ B := by
    rw [poly.relevantCuts_eq_span hB, ← hl]
    exact mem_biUnion.mpr ⟨poly.l A, mem_Ico.mpr ⟨le_refl _, by omega⟩, hv⟩
  exact fun hd => Finset.disjoint_left.mp hd hvA hvB

private theorem not_disjoint_of_eq_r {A B : Finset V}
    (hA : A ∈ poly.relevantCuts) (hB : B ∈ poly.relevantCuts) (hr : poly.r A = poly.r B) :
    ¬ Disjoint A B := by
  have hbA := poly.relevantCuts_arc_bounds hA
  have hbB := poly.relevantCuts_arc_bounds hB
  obtain ⟨v, hv⟩ := poly.atom_nonempty (by omega : poly.r A - 1 < poly.m)
  have hvA : v ∈ A := by
    rw [poly.relevantCuts_eq_span hA]
    exact mem_biUnion.mpr ⟨poly.r A - 1, mem_Ico.mpr ⟨by omega, by omega⟩, hv⟩
  have hvB : v ∈ B := by
    rw [poly.relevantCuts_eq_span hB, ← hr]
    exact mem_biUnion.mpr ⟨poly.r A - 1, mem_Ico.mpr ⟨by omega, by omega⟩, hv⟩
  exact fun hd => Finset.disjoint_left.mp hd hvA hvB

theorem two_le_l_of_mem_rightHierarchy {S : Finset V} (hS : S ∈ poly.rightHierarchy) :
    2 ≤ poly.l S := by
  obtain ⟨L, hL, hLS⟩ := poly.exists_crosses_on_left_of_mem_rightHierarchy hS
  have hcr := (poly.crossesOnLeft_iff_arc (poly.leftHierarchy_subset hL)
    (poly.rightHierarchy_subset hS)).mp hLS
  have hlL := (poly.l_bounds (poly.leftHierarchy_subset hL)).1
  omega

theorem r_lt_m_of_mem_leftHierarchy {S : Finset V} (hS : S ∈ poly.leftHierarchy) :
    poly.r S < poly.m := by
  obtain ⟨R, hR, hRS⟩ := poly.exists_crosses_on_right_of_mem_leftHierarchy hS
  have hcr := (poly.crossesOnLeft_iff_arc (poly.leftHierarchy_subset hS)
    (poly.rightHierarchy_subset hR)).mp (P.crossesOnRight_iff_crossesOnLeft_symm.mp hRS)
  have hrR := (poly.r_bounds (poly.rightHierarchy_subset hR)).2
  omega

theorem mem_leftHierarchy_of_isLeftmostCut {S : Finset V} (hS : poly.IsLeftmostCut S) :
    S ∈ poly.leftHierarchy := by
  have hU := poly.leftHierarchy_union_rightHierarchy
  have hSC := hS.1
  rw [← hU, mem_union] at hSC
  rcases hSC with hL | hR
  · exact hL
  · have := poly.two_le_l_of_mem_rightHierarchy hR
    have := hS.2
    omega

theorem mem_rightHierarchy_of_isRightmostCut {S : Finset V} (hS : poly.IsRightmostCut S) :
    S ∈ poly.rightHierarchy := by
  have hU := poly.leftHierarchy_union_rightHierarchy
  have hSC := hS.1
  rw [← hU, mem_union] at hSC
  rcases hSC with hL | hR
  · have := poly.r_lt_m_of_mem_leftHierarchy hL
    have := hS.2
    omega
  · exact hR

/-! ### Properties of `mapR` and `mapL` (Lemma 4.28) -/

theorem mapR_eq_l_or_r (S : Finset V) : poly.mapR S = poly.l S ∨ poly.mapR S = poly.r S := by
  unfold mapR; split_ifs <;> simp

theorem mapL_eq_r_or_l (S : Finset V) : poly.mapL S = poly.r S ∨ poly.mapL S = poly.l S := by
  unfold mapL; split_ifs <;> simp

/-- For `S ∈ 𝒞'_ℛ`, `mapR S` lies in `{2, …, m - 1}`, and `S` maximizes cardinality among all cuts
in `𝒞'_ℛ` sharing that left or right arc (`polygons.tex:883–894`). -/
theorem mapR_spec {S : Finset V} (hS : S ∈ poly.rightRelevantCuts) :
    2 ≤ poly.mapR S ∧ poly.mapR S < poly.m ∧
    ((poly.mapR S = poly.l S ∧
        ∀ A ∈ poly.rightRelevantCuts, poly.l A = poly.mapR S → A.card ≤ S.card) ∨
     (poly.mapR S = poly.r S ∧
        ∀ A ∈ poly.rightRelevantCuts, poly.r A = poly.mapR S → A.card ≤ S.card)) := by
  have hSrel := poly.rightRelevantCuts_subset_relevantCuts hS
  have hbS := poly.relevantCuts_arc_bounds hSrel
  have hm := poly.four_le_m
  unfold mapR
  split_ifs with hcond
  · -- Case 1: mapped to l(S)
    refine ⟨hcond.1, by omega, Or.inl ⟨rfl, hcond.2⟩⟩
  · -- Case 2: mapped to r(S)
    push Not at hcond
    by_cases hl1 : poly.l S = 1
    · -- S must be atom a₁ (no cut in ℛ has l = 1)
      have hSa1 : S = poly.atom 1 := by
        rcases mem_union.mp hS with hSR | hSA
        · have := poly.two_le_l_of_mem_rightHierarchy hSR; omega
        · rcases poly.mem_relevantAtoms.mp hSA with ⟨k, hk1, hkm, rfl, _⟩
          rw [poly.l_atom hk1 hkm] at hl1; subst hl1; rfl
      have hr2 : poly.r S = 2 := by rw [hSa1, poly.r_atom (le_refl 1) (by omega)]
      refine ⟨by omega, by omega, Or.inr ⟨rfl, fun A hA hrA => ?_⟩⟩
      rw [hr2] at hrA
      have hAa1 : A = poly.atom 1 := by
        rcases mem_union.mp hA with hAR | hAA
        · have := poly.l_add_two_le_r (poly.rightHierarchy_subset hAR)
          have := (poly.l_bounds (poly.rightHierarchy_subset hAR)).1
          omega
        · rcases poly.mem_relevantAtoms.mp hAA with ⟨k, hk1, hkm, rfl, _⟩
          rw [poly.r_atom hk1 hkm] at hrA
          have hk : k = 1 := by omega
          subst hk; rfl
      rw [hAa1, hSa1]
    · -- 2 ≤ l(S), so some B ∈ 𝒞'_ℛ with l(B) = l(S) has S.card < B.card
      obtain ⟨B, hB, hlB, hSB_card⟩ := hcond (by omega)
      have hBrel := poly.rightRelevantCuts_subset_relevantCuts hB
      have hbB := poly.relevantCuts_arc_bounds hBrel
      have hS_sub_B : S ⊆ B := by
        rcases poly.laminar_rightRelevantCuts hS hB with h1 | h2 | hdisj
        · exact h1
        · have := card_le_card h2; omega
        · exact absurd hdisj (poly.not_disjoint_of_eq_l hSrel hBrel hlB.symm)
      have hSB_arc := (poly.relevantCuts_subset_iff_arc hSrel hBrel).mp hS_sub_B
      have hrS_lt_rB : poly.r S < poly.r B := by
        by_contra hge
        have hreq : poly.r S = poly.r B := by omega
        have hEq : S = B := by
          rw [poly.relevantCuts_eq_span hSrel, poly.relevantCuts_eq_span hBrel, hlB, hreq]
        rw [hEq] at hSB_card; omega
      refine ⟨by omega, by omega, Or.inr ⟨rfl, fun C hC hrC => ?_⟩⟩
      by_contra hlt
      push Not at hlt
      have hCrel := poly.rightRelevantCuts_subset_relevantCuts hC
      have hbC := poly.relevantCuts_arc_bounds hCrel
      have hS_sub_C : S ⊆ C := by
        rcases poly.laminar_rightRelevantCuts hS hC with h1 | h2 | hdisj
        · exact h1
        · have := card_le_card h2; omega
        · exact absurd hdisj (poly.not_disjoint_of_eq_r hSrel hCrel hrC.symm)
      have hSC_arc := (poly.relevantCuts_subset_iff_arc hSrel hCrel).mp hS_sub_C
      have hlC_lt_lS : poly.l C < poly.l S := by
        by_contra hge
        have hleq : poly.l C = poly.l S := by omega
        have hEq : S = C := by
          rw [poly.relevantCuts_eq_span hSrel, poly.relevantCuts_eq_span hCrel, hleq, hrC]
        rw [hEq] at hlt; omega
      -- Now C and B cross, contradicting laminarity of 𝒞'_ℛ
      have hcr : Crosses C B := by
        rw [poly.relevantCuts_eq_span hCrel, poly.relevantCuts_eq_span hBrel]
        exact poly.span_crosses hbC.1 hbC.2.2 hbB.2.2 (by omega) (by omega) (by omega)
      rcases poly.laminar_rightRelevantCuts hC hB with hsub | hsub | hdisj
      · exact hcr.2.1.ne_empty (sdiff_eq_empty_iff_subset.mpr hsub)
      · exact hcr.2.2.1.ne_empty (sdiff_eq_empty_iff_subset.mpr hsub)
      · exact hcr.1.ne_empty (disjoint_iff_inter_eq_empty.mp hdisj)

/-- Symmetric specification of `mapL` on `𝒞'_ℒ` (`polygons.tex:883–894`). -/
theorem mapL_spec {S : Finset V} (hS : S ∈ poly.leftRelevantCuts) :
    2 ≤ poly.mapL S ∧ poly.mapL S < poly.m ∧
    ((poly.mapL S = poly.r S ∧
        ∀ A ∈ poly.leftRelevantCuts, poly.r A = poly.mapL S → A.card ≤ S.card) ∨
     (poly.mapL S = poly.l S ∧
        ∀ A ∈ poly.leftRelevantCuts, poly.l A = poly.mapL S → A.card ≤ S.card)) := by
  have hSrel := poly.leftRelevantCuts_subset_relevantCuts hS
  have hbS := poly.relevantCuts_arc_bounds hSrel
  have hm := poly.four_le_m
  unfold mapL
  split_ifs with hcond
  · -- Case 1: mapped to r(S)
    refine ⟨by omega, by omega, Or.inl ⟨rfl, hcond.2⟩⟩
  · -- Case 2: mapped to l(S)
    push Not at hcond
    by_cases hrm : poly.r S = poly.m
    · -- S must be atom a_{m-1} (no cut in ℒ has r = m)
      have hSam : S = poly.atom (poly.m - 1) := by
        rcases mem_union.mp hS with hSL | hSA
        · have := poly.r_lt_m_of_mem_leftHierarchy hSL; omega
        · rcases poly.mem_relevantAtoms.mp hSA with ⟨k, hk1, hkm, rfl, _⟩
          rw [poly.r_atom hk1 hkm] at hrm
          have hk : k = poly.m - 1 := by omega
          subst hk; rfl
      have hlm : poly.l S = poly.m - 1 := by
        rw [hSam, poly.l_atom (by omega) (by omega)]
      refine ⟨by omega, by omega, Or.inr ⟨rfl, fun A hA hlA => ?_⟩⟩
      rw [hlm] at hlA
      have hAam : A = poly.atom (poly.m - 1) := by
        rcases mem_union.mp hA with hAL | hAA
        · have := poly.l_add_two_le_r (poly.leftHierarchy_subset hAL)
          have := (poly.r_bounds (poly.leftHierarchy_subset hAL)).2
          omega
        · rcases poly.mem_relevantAtoms.mp hAA with ⟨k, hk1, hkm, rfl, _⟩
          rw [poly.l_atom hk1 hkm] at hlA
          subst hlA; rfl
      rw [hAam, hSam]
    · -- r(S) ≤ m - 1, so some C ∈ 𝒞'_ℒ with r(C) = r(S) has S.card < C.card
      obtain ⟨C, hC, hrC, hSC_card⟩ := hcond (by omega)
      have hCrel := poly.leftRelevantCuts_subset_relevantCuts hC
      have hbC := poly.relevantCuts_arc_bounds hCrel
      have hS_sub_C : S ⊆ C := by
        rcases poly.laminar_leftRelevantCuts hS hC with h1 | h2 | hdisj
        · exact h1
        · have := card_le_card h2; omega
        · exact absurd hdisj (poly.not_disjoint_of_eq_r hSrel hCrel hrC.symm)
      have hSC_arc := (poly.relevantCuts_subset_iff_arc hSrel hCrel).mp hS_sub_C
      have hlC_lt_lS : poly.l C < poly.l S := by
        by_contra hge
        have hleq : poly.l C = poly.l S := by omega
        have hEq : S = C := by
          rw [poly.relevantCuts_eq_span hSrel, poly.relevantCuts_eq_span hCrel, hleq, hrC]
        rw [hEq] at hSC_card; omega
      refine ⟨by omega, by omega, Or.inr ⟨rfl, fun B hB hlB => ?_⟩⟩
      by_contra hlt
      push Not at hlt
      have hBrel := poly.leftRelevantCuts_subset_relevantCuts hB
      have hbB := poly.relevantCuts_arc_bounds hBrel
      have hS_sub_B : S ⊆ B := by
        rcases poly.laminar_leftRelevantCuts hS hB with h1 | h2 | hdisj
        · exact h1
        · have := card_le_card h2; omega
        · exact absurd hdisj (poly.not_disjoint_of_eq_l hSrel hBrel hlB.symm)
      have hSB_arc := (poly.relevantCuts_subset_iff_arc hSrel hBrel).mp hS_sub_B
      have hrS_lt_rB : poly.r S < poly.r B := by
        by_contra hge
        have hreq : poly.r S = poly.r B := by omega
        have hEq : S = B := by
          rw [poly.relevantCuts_eq_span hSrel, poly.relevantCuts_eq_span hBrel, hlB, hreq]
        rw [hEq] at hlt; omega
      have hcr : Crosses C B := by
        rw [poly.relevantCuts_eq_span hCrel, poly.relevantCuts_eq_span hBrel]
        exact poly.span_crosses hbC.1 hbC.2.2 hbB.2.2 (by omega) (by omega) (by omega)
      rcases poly.laminar_leftRelevantCuts hC hB with hsub | hsub | hdisj
      · exact hcr.2.1.ne_empty (sdiff_eq_empty_iff_subset.mpr hsub)
      · exact hcr.2.2.1.ne_empty (sdiff_eq_empty_iff_subset.mpr hsub)
      · exact hcr.1.ne_empty (disjoint_iff_inter_eq_empty.mp hdisj)

theorem arcOptEdge_mapR_mem_cut {S : Finset V} (hS : S ∈ poly.rightRelevantCuts) :
    poly.arcOptEdge (poly.mapR S) ∈ cut P.Eopt S := by
  rw [poly.cut_Eopt_relevantCuts (poly.rightRelevantCuts_subset_relevantCuts hS)]
  rcases poly.mapR_eq_l_or_r S with h | h <;> rw [h] <;> simp

theorem arcOptEdge_mapL_mem_cut {S : Finset V} (hS : S ∈ poly.leftRelevantCuts) :
    poly.arcOptEdge (poly.mapL S) ∈ cut P.Eopt S := by
  rw [poly.cut_Eopt_relevantCuts (poly.leftRelevantCuts_subset_relevantCuts hS)]
  rcases poly.mapL_eq_r_or_l S with h | h <;> rw [h] <;> simp

theorem arcOptEdge_mapR_mem_interior {S : Finset V} (hS : S ∈ poly.rightRelevantCuts) :
    poly.arcOptEdge (poly.mapR S) ∈ poly.interiorOptEdges := by
  have hs := poly.mapR_spec hS
  exact mem_image.mpr ⟨poly.mapR S, mem_Ico.mpr ⟨hs.1, hs.2.1⟩, rfl⟩

theorem arcOptEdge_mapL_mem_interior {S : Finset V} (hS : S ∈ poly.leftRelevantCuts) :
    poly.arcOptEdge (poly.mapL S) ∈ poly.interiorOptEdges := by
  have hs := poly.mapL_spec hS
  exact mem_image.mpr ⟨poly.mapL S, mem_Ico.mpr ⟨hs.1, hs.2.1⟩, rfl⟩

theorem card_cutsMappedR_le_two (i : ℕ) : (poly.cutsMappedR i).card ≤ 2 := by
  let Fₗ := (poly.cutsMappedR i).filter fun S => poly.l S = i
  let Fᵣ := (poly.cutsMappedR i).filter fun S => poly.r S = i
  have hsub : poly.cutsMappedR i ⊆ Fₗ ∪ Fᵣ := by
    intro S hS
    have hm : poly.mapR S = i := (mem_filter.mp hS).2
    rw [mem_union]
    rcases poly.mapR_eq_l_or_r S with h | h
    · exact Or.inl (mem_filter.mpr ⟨hS, h.symm.trans hm⟩)
    · exact Or.inr (mem_filter.mpr ⟨hS, h.symm.trans hm⟩)
  have hFl_card : Fₗ.card ≤ 1 := by
    rw [card_le_one]
    intro A hA B hB
    have hAm := mem_filter.mp hA
    have hBm := mem_filter.mp hB
    have hAR := (mem_filter.mp hAm.1).1
    have hBR := (mem_filter.mp hBm.1).1
    have hAmap := (mem_filter.mp hAm.1).2
    have hBmap := (mem_filter.mp hBm.1).2
    have hArel := poly.rightRelevantCuts_subset_relevantCuts hAR
    have hBrel := poly.rightRelevantCuts_subset_relevantCuts hBR
    have hAmax : ∀ X ∈ poly.rightRelevantCuts, poly.l X = i → X.card ≤ A.card := by
      rcases (poly.mapR_spec hAR).2.2 with ⟨_, hmax⟩ | ⟨hr, _⟩
      · simpa [hAmap] using hmax
      · have := (poly.relevantCuts_arc_bounds hArel).2.1; omega
    have hBmax : ∀ X ∈ poly.rightRelevantCuts, poly.l X = i → X.card ≤ B.card := by
      rcases (poly.mapR_spec hBR).2.2 with ⟨_, hmax⟩ | ⟨hr, _⟩
      · simpa [hBmap] using hmax
      · have := (poly.relevantCuts_arc_bounds hBrel).2.1; omega
    have hAB_le : B.card ≤ A.card := hAmax B hBR hBm.2
    have hBA_le : A.card ≤ B.card := hBmax A hAR hAm.2
    rcases poly.laminar_rightRelevantCuts hAR hBR with h1 | h2 | hdisj
    · exact eq_of_subset_of_card_le h1 hAB_le
    · exact (eq_of_subset_of_card_le h2 hBA_le).symm
    · exact absurd hdisj (poly.not_disjoint_of_eq_l hArel hBrel (hAm.2.trans hBm.2.symm))
  have hFr_card : Fᵣ.card ≤ 1 := by
    rw [card_le_one]
    intro A hA B hB
    have hAm := mem_filter.mp hA
    have hBm := mem_filter.mp hB
    have hAR := (mem_filter.mp hAm.1).1
    have hBR := (mem_filter.mp hBm.1).1
    have hAmap := (mem_filter.mp hAm.1).2
    have hBmap := (mem_filter.mp hBm.1).2
    have hArel := poly.rightRelevantCuts_subset_relevantCuts hAR
    have hBrel := poly.rightRelevantCuts_subset_relevantCuts hBR
    have hAmax : ∀ X ∈ poly.rightRelevantCuts, poly.r X = i → X.card ≤ A.card := by
      rcases (poly.mapR_spec hAR).2.2 with ⟨hl, _⟩ | ⟨_, hmax⟩
      · have := (poly.relevantCuts_arc_bounds hArel).2.1; omega
      · simpa [hAmap] using hmax
    have hBmax : ∀ X ∈ poly.rightRelevantCuts, poly.r X = i → X.card ≤ B.card := by
      rcases (poly.mapR_spec hBR).2.2 with ⟨hl, _⟩ | ⟨_, hmax⟩
      · have := (poly.relevantCuts_arc_bounds hBrel).2.1; omega
      · simpa [hBmap] using hmax
    have hAB_le : B.card ≤ A.card := hAmax B hBR hBm.2
    have hBA_le : A.card ≤ B.card := hBmax A hAR hAm.2
    rcases poly.laminar_rightRelevantCuts hAR hBR with h1 | h2 | hdisj
    · exact eq_of_subset_of_card_le h1 hAB_le
    · exact (eq_of_subset_of_card_le h2 hBA_le).symm
    · exact absurd hdisj (poly.not_disjoint_of_eq_r hArel hBrel (hAm.2.trans hBm.2.symm))
  calc (poly.cutsMappedR i).card ≤ (Fₗ ∪ Fᵣ).card := card_le_card hsub
    _ ≤ Fₗ.card + Fᵣ.card := card_union_le _ _
    _ ≤ 2 := by omega

theorem card_cutsMappedL_le_two (i : ℕ) : (poly.cutsMappedL i).card ≤ 2 := by
  let Fₗ := (poly.cutsMappedL i).filter fun S => poly.l S = i
  let Fᵣ := (poly.cutsMappedL i).filter fun S => poly.r S = i
  have hsub : poly.cutsMappedL i ⊆ Fₗ ∪ Fᵣ := by
    intro S hS
    have hm : poly.mapL S = i := (mem_filter.mp hS).2
    rw [mem_union]
    rcases poly.mapL_eq_r_or_l S with h | h
    · exact Or.inr (mem_filter.mpr ⟨hS, h.symm.trans hm⟩)
    · exact Or.inl (mem_filter.mpr ⟨hS, h.symm.trans hm⟩)
  have hFl_card : Fₗ.card ≤ 1 := by
    rw [card_le_one]
    intro A hA B hB
    have hAm := mem_filter.mp hA
    have hBm := mem_filter.mp hB
    have hAL := (mem_filter.mp hAm.1).1
    have hBL := (mem_filter.mp hBm.1).1
    have hAmap := (mem_filter.mp hAm.1).2
    have hBmap := (mem_filter.mp hBm.1).2
    have hArel := poly.leftRelevantCuts_subset_relevantCuts hAL
    have hBrel := poly.leftRelevantCuts_subset_relevantCuts hBL
    have hAmax : ∀ X ∈ poly.leftRelevantCuts, poly.l X = i → X.card ≤ A.card := by
      rcases (poly.mapL_spec hAL).2.2 with ⟨hr, _⟩ | ⟨_, hmax⟩
      · have := (poly.relevantCuts_arc_bounds hArel).2.1; omega
      · simpa [hAmap] using hmax
    have hBmax : ∀ X ∈ poly.leftRelevantCuts, poly.l X = i → X.card ≤ B.card := by
      rcases (poly.mapL_spec hBL).2.2 with ⟨hr, _⟩ | ⟨_, hmax⟩
      · have := (poly.relevantCuts_arc_bounds hBrel).2.1; omega
      · simpa [hBmap] using hmax
    have hAB_le : B.card ≤ A.card := hAmax B hBL hBm.2
    have hBA_le : A.card ≤ B.card := hBmax A hAL hAm.2
    rcases poly.laminar_leftRelevantCuts hAL hBL with h1 | h2 | hdisj
    · exact eq_of_subset_of_card_le h1 hAB_le
    · exact (eq_of_subset_of_card_le h2 hBA_le).symm
    · exact absurd hdisj (poly.not_disjoint_of_eq_l hArel hBrel (hAm.2.trans hBm.2.symm))
  have hFr_card : Fᵣ.card ≤ 1 := by
    rw [card_le_one]
    intro A hA B hB
    have hAm := mem_filter.mp hA
    have hBm := mem_filter.mp hB
    have hAL := (mem_filter.mp hAm.1).1
    have hBL := (mem_filter.mp hBm.1).1
    have hAmap := (mem_filter.mp hAm.1).2
    have hBmap := (mem_filter.mp hBm.1).2
    have hArel := poly.leftRelevantCuts_subset_relevantCuts hAL
    have hBrel := poly.leftRelevantCuts_subset_relevantCuts hBL
    have hAmax : ∀ X ∈ poly.leftRelevantCuts, poly.r X = i → X.card ≤ A.card := by
      rcases (poly.mapL_spec hAL).2.2 with ⟨_, hmax⟩ | ⟨hl, _⟩
      · simpa [hAmap] using hmax
      · have := (poly.relevantCuts_arc_bounds hArel).2.1; omega
    have hBmax : ∀ X ∈ poly.leftRelevantCuts, poly.r X = i → X.card ≤ B.card := by
      rcases (poly.mapL_spec hBL).2.2 with ⟨_, hmax⟩ | ⟨hl, _⟩
      · simpa [hBmap] using hmax
      · have := (poly.relevantCuts_arc_bounds hBrel).2.1; omega
    have hAB_le : B.card ≤ A.card := hAmax B hBL hBm.2
    have hBA_le : A.card ≤ B.card := hBmax A hAL hAm.2
    rcases poly.laminar_leftRelevantCuts hAL hBL with h1 | h2 | hdisj
    · exact eq_of_subset_of_card_le h1 hAB_le
    · exact (eq_of_subset_of_card_le h2 hBA_le).symm
    · exact absurd hdisj (poly.not_disjoint_of_eq_r hArel hBrel (hAm.2.trans hBm.2.symm))
  calc (poly.cutsMappedL i).card ≤ (Fₗ ∪ Fᵣ).card := card_le_card hsub
    _ ≤ Fₗ.card + Fᵣ.card := card_union_le _ _
    _ ≤ 2 := by omega

theorem isDoublyMapped_mem_relevantAtoms {i : ℕ} {S : Finset V}
    (h : poly.IsDoublyMapped i S) : S ∈ poly.relevantAtoms := by
  have h1 : S ∈ poly.rightRelevantCuts := (mem_filter.mp h.1).1
  have h2 : S ∈ poly.leftRelevantCuts := (mem_filter.mp h.2).1
  rw [← poly.rightRelevantCuts_inter_leftRelevantCuts]
  exact mem_inter.mpr ⟨h1, h2⟩

theorem isDoublyMapped_not_mem_C {i : ℕ} {S : Finset V}
    (h : poly.IsDoublyMapped i S) : S ∉ poly.C :=
  Finset.disjoint_right.mp poly.disjoint_C_relevantAtoms (poly.isDoublyMapped_mem_relevantAtoms h)

theorem mapR_leftmostAtom (ha : poly.atom 1 ∈ poly.relevantAtoms) :
    poly.mapR (poly.atom 1) = 2 := by
  have hm := poly.four_le_m
  have hspec := poly.mapR_spec (mem_union_right _ ha)
  rcases poly.mapR_eq_l_or_r (poly.atom 1) with h | h
  · rw [poly.l_atom (le_refl 1) (by omega)] at h; omega
  · rw [h, poly.r_atom (le_refl 1) (by omega)]

theorem mapL_leftmostAtom (ha : poly.atom 1 ∈ poly.relevantAtoms) :
    poly.mapL (poly.atom 1) = 2 := by
  have hm := poly.four_le_m
  have hspec := poly.mapL_spec (mem_union_right _ ha)
  rcases poly.mapL_eq_r_or_l (poly.atom 1) with h | h
  · rw [h, poly.r_atom (le_refl 1) (by omega)]
  · rw [poly.l_atom (le_refl 1) (by omega)] at h; omega

theorem mapR_rightmostAtom (ha : poly.atom (poly.m - 1) ∈ poly.relevantAtoms) :
    poly.mapR (poly.atom (poly.m - 1)) = poly.m - 1 := by
  have hm := poly.four_le_m
  have hspec := poly.mapR_spec (mem_union_right _ ha)
  rcases poly.mapR_eq_l_or_r (poly.atom (poly.m - 1)) with h | h
  · rw [h, poly.l_atom (by omega) (by omega)]
  · rw [poly.r_atom (by omega) (by omega)] at h; omega

theorem mapL_rightmostAtom (ha : poly.atom (poly.m - 1) ∈ poly.relevantAtoms) :
    poly.mapL (poly.atom (poly.m - 1)) = poly.m - 1 := by
  have hm := poly.four_le_m
  have hspec := poly.mapL_spec (mem_union_right _ ha)
  rcases poly.mapL_eq_r_or_l (poly.atom (poly.m - 1)) with h | h
  · rw [poly.r_atom (by omega) (by omega)] at h; omega
  · rw [h, poly.l_atom (by omega) (by omega)]

/-- **Lemma 4.28** (`lem:4cutmapping`, Section 4.4, `polygons.tex:873–894`).
The maps `arcOptEdge ∘ mapR` (on `𝒞'_ℛ`) and `arcOptEdge ∘ mapL` (on `𝒞'_ℒ`) assign every cut
in `𝒞'` to interior `OPT` edges `e₂*, …, e_{m-1}*` such that:
1. every interior `OPT` edge `e_i*` (`2 ≤ i < m`) has at most `4` cuts mapped to it (at most `2`
   from `𝒞'_ℛ` and at most `2` from `𝒞'_ℒ`);
2. whenever a cut `S` is mapped to `e_i*`, `e_i* ∈ δ_{E*}(S)`;
3. every non-atom cut `S ∈ 𝒞` is mapped to an interior `OPT` edge in `δ_{E*}(S)`;
4. every atom `a_k ∈ 𝒞'` is mapped to two (not necessarily distinct) interior `OPT` edges in
   `δ_{E*}(a_k)`, namely `e_{mapR(a_k)}*` and `e_{mapL(a_k)}*`. -/
theorem lemma_4_28 :
    (∀ i, 2 ≤ i → i < poly.m → (poly.cutsMappedR i).card + (poly.cutsMappedL i).card ≤ 4) ∧
    (∀ i S, poly.IsMappedTo i S →
      poly.arcOptEdge i ∈ poly.interiorOptEdges ∧ poly.arcOptEdge i ∈ cut P.Eopt S) ∧
    (∀ S ∈ poly.C, ∃ i, 2 ≤ i ∧ i < poly.m ∧ poly.IsMappedTo i S ∧
      poly.arcOptEdge i ∈ cut P.Eopt S) ∧
    (∀ S ∈ poly.relevantAtoms,
      2 ≤ poly.mapR S ∧ poly.mapR S < poly.m ∧
      2 ≤ poly.mapL S ∧ poly.mapL S < poly.m ∧
      S ∈ poly.cutsMappedR (poly.mapR S) ∧ S ∈ poly.cutsMappedL (poly.mapL S) ∧
      poly.arcOptEdge (poly.mapR S) ∈ cut P.Eopt S ∧
      poly.arcOptEdge (poly.mapL S) ∈ cut P.Eopt S) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i _ _
    have hR := poly.card_cutsMappedR_le_two i
    have hL := poly.card_cutsMappedL_le_two i
    omega
  · intro i S hS
    rcases hS with hR | hL
    · have hRm := mem_filter.mp hR
      rw [← hRm.2]
      exact ⟨poly.arcOptEdge_mapR_mem_interior hRm.1, poly.arcOptEdge_mapR_mem_cut hRm.1⟩
    · have hLm := mem_filter.mp hL
      rw [← hLm.2]
      exact ⟨poly.arcOptEdge_mapL_mem_interior hLm.1, poly.arcOptEdge_mapL_mem_cut hLm.1⟩
  · intro S hSC
    have hU := poly.leftHierarchy_union_rightHierarchy
    rw [← hU, mem_union] at hSC
    rcases hSC with hSL | hSR
    · have hS' : S ∈ poly.leftRelevantCuts := mem_union_left _ hSL
      have hs := poly.mapL_spec hS'
      exact ⟨poly.mapL S, hs.1, hs.2.1, Or.inr (mem_filter.mpr ⟨hS', rfl⟩),
        poly.arcOptEdge_mapL_mem_cut hS'⟩
    · have hS' : S ∈ poly.rightRelevantCuts := mem_union_left _ hSR
      have hs := poly.mapR_spec hS'
      exact ⟨poly.mapR S, hs.1, hs.2.1, Or.inl (mem_filter.mpr ⟨hS', rfl⟩),
        poly.arcOptEdge_mapR_mem_cut hS'⟩
  · intro S hSA
    have hSR : S ∈ poly.rightRelevantCuts := mem_union_right _ hSA
    have hSL : S ∈ poly.leftRelevantCuts := mem_union_right _ hSA
    have hsR := poly.mapR_spec hSR
    have hsL := poly.mapL_spec hSL
    exact ⟨hsR.1, hsR.2.1, hsL.1, hsL.2.1,
      mem_filter.mpr ⟨hSR, rfl⟩, mem_filter.mpr ⟨hSL, rfl⟩,
      poly.arcOptEdge_mapR_mem_cut hSR, poly.arcOptEdge_mapL_mem_cut hSL⟩

end -- public section

end MetricTSP.Polygon
