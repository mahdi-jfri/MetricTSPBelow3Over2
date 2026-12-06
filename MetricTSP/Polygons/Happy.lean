module

public import MetricTSP.Polygons.Defs
public import MetricTSP.Polygons.Structure

import MetricTSP.Cuts.Basic
import Mathlib.Tactic.Linarith

/-!
# Happy polygons and relevant cuts (Section 4.4, Definitions 4.20–4.23)

Formalization of the definitions in Section 4.4 (`polygons.tex:761–798`) for a `Polygon P η`:

* `vertexSet`: the non-root vertex set `u = a₁ ∪ … ∪ a_{m-1} = a₀ᶜ` of a polygon.
* `arcOptEdge i` (`e_i*` for `1 ≤ i ≤ m`) and `interiorOptEdges` (`{e₂*, …, e_{m-1}*}`): the
  `OPT` edges corresponding to the arcs of the polygon (`polygons.tex:809, 872`).
* **Definition 4.20** (`def:abcpolygonpartitioning`, `polygons.tex:763–768`): the `A, B, C`-polygon
  partition `partA = E(a₁, a₀)`, `partB = E(a_{m-1}, a₀)`, `partC = δ(u) \ (A ∪ B)` of `δ(u)`,
  together with the bounds `x(A), x(B) ≥ 1 - ε_η` and `x(C) ≤ ε_η` from Theorem 4.9 (`epsEta η`).
* **Definition 4.21** (`polygons.tex:774–778`): `IsLeftmostCut` (`ℓ(C) = 1`), `IsRightmostCut`
  (`r(C) = m`), `leftmostAtom` (`a₁`), `rightmostAtom` (`a_{m-1}`), `IsLeftmost`, and
  `IsRightmost`.
* **Definition 4.22** (`polygons.tex:781–790`): `IsHappy` (`A_T` odd, `B_T` odd, `C_T = 0`),
  `IsLeftHappy` (`A_T` odd, `C_T = 0`), and `IsRightHappy` (`B_T` odd, `C_T = 0`).
* **Definition 4.23** (`polygons.tex:793–797`): `relevantCuts`
  `𝒞' = 𝒞 ∪ {a_i : 1 ≤ i ≤ m - 1, z(δ(a_i)) ≤ 2 + η}`.
-/

namespace MetricTSP.Polygon

open Finset

@[expose] public section

variable {V : Type*} [Fintype V] [DecidableEq V] {P : PolygonSetting V} {η : ℝ}
variable (poly : Polygon P η)

/-- The vertex set `u = a₁ ∪ … ∪ a_{m-1}` of the polygon (complement of the root atom `a₀`). -/
def vertexSet : Finset V :=
  (Finset.Ico 1 poly.m).biUnion poly.atom

/-- The `OPT` edge `e_i*` corresponding to arc `i` (`1 ≤ i ≤ m`) of the polygon
(`polygons.tex:809, 872`): for `i = 1` it joins `a₀` and `a₁`, for `2 ≤ i ≤ m - 1` it joins
`a_{i-1}` and `a_i`, and for `i = m` it joins `a_{m-1}` and `a₀`. Returns `P.e₀` outside
`1 ≤ i ≤ m`. -/
def arcOptEdge (i : ℕ) : Sym2 V :=
  if h : 1 ≤ i ∧ i ≤ poly.m then
    P.optEdge ⟨poly.endpoints[i - 1]'(by unfold m at h; omega) - 1, by
      have hb := poly.endpoints_bounds (List.getElem_mem (l := poly.endpoints) (n := i - 1)
        (by unfold m at h; omega))
      have h3 := P.three_le_card
      omega⟩
  else P.e₀

/-- The interior `OPT` edges `{e₂*, …, e_{m-1}*}` of the polygon (`polygons.tex:809`). -/
def interiorOptEdges : Finset (Sym2 V) :=
  (Finset.Ico 2 poly.m).image poly.arcOptEdge

/-! ### Definition 4.20: `A, B, C`-Polygon Partition -/

/-- **Definition 4.20** (`def:abcpolygonpartitioning`, `polygons.tex:763–768`):
`A = E(a₁, a₀)` of the `A, B, C`-polygon partition of `δ(u)`. -/
noncomputable def partA : Finset (Sym2 V) :=
  edgesBetween P.E (poly.atom 1) (poly.atom 0)

/-- **Definition 4.20** (`def:abcpolygonpartitioning`, `polygons.tex:763–768`):
`B = E(a_{m-1}, a₀)` of the `A, B, C`-polygon partition of `δ(u)`. -/
noncomputable def partB : Finset (Sym2 V) :=
  edgesBetween P.E (poly.atom (poly.m - 1)) (poly.atom 0)

/-- **Definition 4.20** (`def:abcpolygonpartitioning`, `polygons.tex:763–768`):
`C = δ(u) \ (A ∪ B)` of the `A, B, C`-polygon partition of `δ(u)`. -/
noncomputable def partC : Finset (Sym2 V) :=
  cut P.E poly.vertexSet \ (poly.partA ∪ poly.partB)

/-! ### Definition 4.21: Leftmost and Rightmost cuts and atoms -/

/-- **Definition 4.21** (`polygons.tex:774–778`): a cut `S ∈ 𝒞` is *leftmost* if `ℓ(S) = 1`. -/
def IsLeftmostCut (S : Finset V) : Prop :=
  S ∈ poly.C ∧ poly.l S = 1

/-- **Definition 4.21** (`polygons.tex:774–778`): a cut `S ∈ 𝒞` is *rightmost* if `r(S) = m`. -/
def IsRightmostCut (S : Finset V) : Prop :=
  S ∈ poly.C ∧ poly.r S = poly.m

/-- **Definition 4.21** (`polygons.tex:776`): the *leftmost atom* `a₁` of `u`. -/
def leftmostAtom : Finset V := poly.atom 1

/-- **Definition 4.21** (`polygons.tex:776`): the *rightmost atom* `a_{m-1}` of `u`. -/
def rightmostAtom : Finset V := poly.atom (poly.m - 1)

/-- `S` is either a leftmost cut of `u` or the leftmost atom `a₁` of `u`. -/
def IsLeftmost (S : Finset V) : Prop :=
  poly.IsLeftmostCut S ∨ S = poly.leftmostAtom

/-- `S` is either a rightmost cut of `u` or the rightmost atom `a_{m-1}` of `u`. -/
def IsRightmost (S : Finset V) : Prop :=
  poly.IsRightmostCut S ∨ S = poly.rightmostAtom

/-! ### Definition 4.22: Happy Polygon -/

/-- **Definition 4.22** (`polygons.tex:781–790`): `u` is *left-happy* for tree `T` if
`A_T` is odd and `C_T = 0`. -/
def IsLeftHappy (T : Finset (Sym2 V)) : Prop :=
  Odd (poly.partA ∩ T).card ∧ (poly.partC ∩ T).card = 0

/-- **Definition 4.22** (`polygons.tex:781–790`): `u` is *right-happy* for tree `T` if
`B_T` is odd and `C_T = 0`. -/
def IsRightHappy (T : Finset (Sym2 V)) : Prop :=
  Odd (poly.partB ∩ T).card ∧ (poly.partC ∩ T).card = 0

/-- **Definition 4.22** (`polygons.tex:781–790`): `u` is *happy* for tree `T` if
`A_T` and `B_T` are odd and `C_T = 0`. -/
def IsHappy (T : Finset (Sym2 V)) : Prop :=
  Odd (poly.partA ∩ T).card ∧ Odd (poly.partB ∩ T).card ∧ (poly.partC ∩ T).card = 0

/-! ### Definition 4.23: Relevant Cuts -/

/-- **Definition 4.23** (`polygons.tex:793–797`): the family of *relevant cuts*
`𝒞' = 𝒞 ∪ {a_i : 1 ≤ i ≤ m - 1, z(δ(a_i)) ≤ 2 + η}`. -/
noncomputable def relevantCuts : Finset (Finset V) :=
  letI := Classical.decPred fun S : Finset V => IsNearMinCut P.Ez P.z η S
  poly.C ∪ ((Finset.Ico 1 poly.m).image poly.atom).filter fun S => IsNearMinCut P.Ez P.z η S

end -- @[expose] public section

public section

variable {V : Type*} [Fintype V] [DecidableEq V] {P : PolygonSetting V} {η : ℝ}
variable (poly : Polygon P η)

/-! ### Basic properties of `vertexSet`, `partA`, `partB`, `partC`, and arcs -/

theorem vertexSet_eq_span : poly.vertexSet = poly.span 1 poly.m := rfl

theorem vertexSet_compl : poly.vertexSetᶜ = poly.atom 0 :=
  poly.atom_zero_eq_compl_biUnion.symm

theorem atom_zero_compl : (poly.atom 0)ᶜ = poly.vertexSet := by
  rw [← poly.vertexSet_compl, compl_compl]

theorem vertexSet_nonempty : poly.vertexSet.Nonempty :=
  poly.span_nonempty (by have := poly.four_le_m; omega) (le_refl _)

theorem u₀_not_mem_vertexSet : P.u₀ ∉ poly.vertexSet :=
  poly.span_u₀_not_mem (le_refl 1) (le_refl _)

theorem v₀_not_mem_vertexSet : P.v₀ ∉ poly.vertexSet :=
  poly.span_v₀_not_mem (le_refl 1) (le_refl _)

theorem vertexSet_isOptInterval : P.IsOptInterval poly.vertexSet := by
  have hm := poly.four_le_m
  have h1 := poly.endpoints_bounds (List.getElem_mem (l := poly.endpoints) (n := 0) (by unfold m at hm; omega))
  have h2 := poly.endpoints_bounds (List.getElem_mem (l := poly.endpoints) (n := poly.m - 1)
    (by unfold m at hm ⊢; omega))
  have hlt := (poly.endpoints_getElem_lt_iff (i := 0) (j := poly.m - 1)
    (by omega) (by omega)).mpr (by omega)
  refine ⟨poly.endpoints[0]'(by unfold m at hm; omega),
    poly.endpoints[poly.m - 1]'(by unfold m at hm ⊢; omega), h1.1, hlt, h2.2, ?_⟩
  exact poly.biUnion_atoms_Ico (le_refl 1) (by omega) (le_refl _)

theorem partA_subset_cut : poly.partA ⊆ cut P.E poly.vertexSet := by
  rw [cut_eq_edgesBetween_compl, poly.vertexSet_compl]
  have hm := poly.four_le_m
  exact edgesBetween_mono (subset_biUnion_of_mem poly.atom (mem_Ico.mpr ⟨le_refl 1, by omega⟩))
    subset_rfl

theorem partB_subset_cut : poly.partB ⊆ cut P.E poly.vertexSet := by
  rw [cut_eq_edgesBetween_compl, poly.vertexSet_compl]
  have hm := poly.four_le_m
  exact edgesBetween_mono (subset_biUnion_of_mem poly.atom (mem_Ico.mpr ⟨by omega, by omega⟩))
    subset_rfl

theorem partC_subset_cut : poly.partC ⊆ cut P.E poly.vertexSet :=
  sdiff_subset

theorem disjoint_partA_partB : Disjoint poly.partA poly.partB := by
  have hm := poly.four_le_m
  exact disjoint_edgesBetween_left
    (poly.atom_disjoint (by omega) (by omega) (by omega))
    (poly.atom_disjoint (by omega) (by omega) (by omega))

theorem disjoint_partA_partC : Disjoint poly.partA poly.partC :=
  disjoint_sdiff_self_right.mono_left subset_union_left

theorem disjoint_partB_partC : Disjoint poly.partB poly.partC :=
  disjoint_sdiff_self_right.mono_left subset_union_right

theorem cut_vertexSet_eq_union :
    cut P.E poly.vertexSet = poly.partA ∪ poly.partB ∪ poly.partC := by
  unfold partC
  exact (union_sdiff_of_subset (union_subset poly.partA_subset_cut poly.partB_subset_cut)).symm

theorem partC_eq_edgesBetween_mid :
    poly.partC = edgesBetween P.E ((Finset.Ico 2 (poly.m - 1)).biUnion poly.atom) (poly.atom 0) := by
  have hm := poly.four_le_m
  have hsplit : Finset.Ico 1 poly.m =
      insert 1 (insert (poly.m - 1) (Finset.Ico 2 (poly.m - 1))) := by
    ext k; simp only [mem_Ico, mem_insert]; omega
  have hcut : cut P.E poly.vertexSet =
      (poly.partA ∪ poly.partB) ∪
        edgesBetween P.E ((Finset.Ico 2 (poly.m - 1)).biUnion poly.atom) (poly.atom 0) := by
    rw [cut_eq_edgesBetween_compl, poly.vertexSet_compl, vertexSet, hsplit,
      biUnion_insert, biUnion_insert, edgesBetween_union_left, edgesBetween_union_left,
      ← union_assoc]
    rfl
  have hdisj : Disjoint (poly.partA ∪ poly.partB)
      (edgesBetween P.E ((Finset.Ico 2 (poly.m - 1)).biUnion poly.atom) (poly.atom 0)) := by
    rw [disjoint_union_left]
    refine ⟨disjoint_edgesBetween_left ?_ (poly.atom_disjoint (by omega) (by omega) (by omega)),
      disjoint_edgesBetween_left ?_ (poly.atom_disjoint (by omega) (by omega) (by omega))⟩
    · rw [disjoint_biUnion_right]
      intro k hk; have := mem_Ico.mp hk
      exact poly.atom_disjoint (by omega) (by omega) (by omega)
    · rw [disjoint_biUnion_right]
      intro k hk; have := mem_Ico.mp hk
      exact poly.atom_disjoint (by omega) (by omega) (by omega)
  unfold partC
  rw [hcut, union_sdiff_cancel_left hdisj]

theorem partA_weight_ge : 1 - epsEta η ≤ ∑ e ∈ poly.partA, P.x e := by
  have h49 := (poly.theorem_4_9 (le_refl (epsEta η))).1 0 (by have := poly.four_le_m; omega)
  have hmod : (0 + 1) % poly.m = 1 := Nat.mod_eq_of_lt (by have := poly.four_le_m; omega)
  rw [hmod, edgesBetween_comm] at h49
  exact h49

theorem partB_weight_ge : 1 - epsEta η ≤ ∑ e ∈ poly.partB, P.x e := by
  have hm := poly.four_le_m
  have h49 := (poly.theorem_4_9 (le_refl (epsEta η))).1 (poly.m - 1) (by omega)
  have hmod : (poly.m - 1 + 1) % poly.m = 0 := by
    rw [Nat.sub_add_cancel (by omega), Nat.mod_self]
  rw [hmod] at h49
  exact h49

theorem partC_weight_le : ∑ e ∈ poly.partC, P.x e ≤ epsEta η := by
  rw [poly.partC_eq_edgesBetween_mid, edgesBetween_comm]
  exact (poly.theorem_4_9 (le_refl (epsEta η))).2.2

theorem isHappy_iff {T : Finset (Sym2 V)} :
    poly.IsHappy T ↔ poly.IsLeftHappy T ∧ poly.IsRightHappy T := by
  unfold IsHappy IsLeftHappy IsRightHappy
  tauto

/-! ### Arc OPT edges and interior OPT edges -/

theorem arcOptEdge_mem_Eopt {i : ℕ} (hi1 : 1 ≤ i) (him : i ≤ poly.m) :
    poly.arcOptEdge i ∈ P.Eopt := by
  unfold arcOptEdge
  simp only [hi1, him, and_self, ↓reduceDIte]
  exact mem_image_of_mem _ (mem_univ _)

theorem interiorOptEdges_subset_Eopt : poly.interiorOptEdges ⊆ P.Eopt := by
  intro e he
  rcases mem_image.mp he with ⟨i, hi, rfl⟩
  have hi' := mem_Ico.mp hi
  exact poly.arcOptEdge_mem_Eopt (by omega) (by omega)

theorem arcOptEdge_mem_edgesBetween_Eopt {i : ℕ} (hi2 : 2 ≤ i) (him : i < poly.m) :
    poly.arcOptEdge i ∈ edgesBetween P.Eopt (poly.atom (i - 1)) (poly.atom i) := by
  have h3 := P.three_le_card
  have hm := poly.four_le_m
  have hi1 : 1 ≤ i := by omega
  have him' : i ≤ poly.m := le_of_lt him
  have hlt1 : i - 1 < poly.m := by omega
  have hlt2 : i - 2 < poly.m := by omega
  have hb := poly.endpoints_bounds (List.getElem_mem (l := poly.endpoints) (n := i - 1) hlt1)
  have hprev_lt : poly.endpoints[i - 2]'hlt2 < poly.endpoints[i - 1]'hlt1 :=
    (poly.endpoints_getElem_lt_iff hlt2 hlt1).mpr (by omega)
  have hnext_lt : poly.endpoints[i - 1]'hlt1 < poly.endpoints[i]'him :=
    (poly.endpoints_getElem_lt_iff hlt1 him).mpr (by omega)
  unfold arcOptEdge
  simp only [hi1, him', and_self, ↓reduceDIte]
  unfold PolygonSetting.optEdge
  rw [mem_edgesBetween]
  refine ⟨mem_image_of_mem _ (mem_univ _), Or.inl ⟨?_, ?_⟩⟩
  · unfold atom
    have hne0 : i - 1 ≠ 0 := by omega
    simp only [hne0, ↓reduceIte, hlt1, ↓reduceDIte, P.mem_interval, Equiv.apply_symm_apply]
    have heq : poly.endpoints[i - 1 - 1]'(by unfold m at hlt1; omega) =
        poly.endpoints[i - 2]'hlt2 := by congr 1
    rw [heq]
    omega
  · unfold atom
    have hne0 : i ≠ 0 := by omega
    simp only [hne0, ↓reduceIte, him, ↓reduceDIte, P.mem_interval, Equiv.apply_symm_apply]
    have hmod : (poly.endpoints[i - 1]'hlt1 - 1 + 1) % Fintype.card V =
        poly.endpoints[i - 1]'hlt1 := by
      rw [Nat.sub_add_cancel hb.1, Nat.mod_eq_of_lt (by omega)]
    exact ⟨le_of_eq hmod.symm, lt_of_eq_of_lt hmod hnext_lt⟩

theorem mem_interiorOptEdges_iff {e : Sym2 V} :
    e ∈ poly.interiorOptEdges ↔
      ∃ i, 1 ≤ i ∧ i + 1 < poly.m ∧
        e ∈ edgesBetween P.Eopt (poly.atom i) (poly.atom (i + 1)) := by
  constructor
  · intro he
    rcases mem_image.mp he with ⟨j, hj, rfl⟩
    have hj' := mem_Ico.mp hj
    refine ⟨j - 1, by omega, by omega, ?_⟩
    have h := poly.arcOptEdge_mem_edgesBetween_Eopt hj'.1 hj'.2
    rwa [show j - 1 + 1 = j by omega]
  · rintro ⟨i, hi1, him, he⟩
    -- The unique OPT edge between `a_i` and `a_{i+1}` is `arcOptEdge (i + 1)`
    have h1 := poly.atom_isOptInterval hi1 (by omega)
    have h2 := poly.atom_isOptInterval (by omega : 1 ≤ i + 1) him
    have he_cut : e ∈ cut P.Eopt (poly.atom i) := by
      induction e using Sym2.ind with | _ a b =>
        rcases mem_edgesBetween.mp he with ⟨heO, ⟨ha, hb⟩ | ⟨hb, ha⟩⟩
        · exact mem_cut.mpr ⟨heO, Or.inl ⟨ha,
            fun hb' => Finset.disjoint_left.mp (poly.atom_disjoint (by omega) him (by omega)) hb' hb⟩⟩
        · exact mem_cut.mpr ⟨heO, Or.inr ⟨hb,
            fun ha' => Finset.disjoint_left.mp (poly.atom_disjoint (by omega) him (by omega)) ha' ha⟩⟩
    have hne0 : i ≠ 0 := by omega
    have hlt_i : i < poly.m := by omega
    have ha_eq : poly.atom i =
        P.interval (poly.endpoints[i - 1]'(by unfold m at hlt_i; omega))
          (poly.endpoints[i]'hlt_i) := by
      unfold atom; simp only [hne0, ↓reduceIte, hlt_i, ↓reduceDIte]
    have hba := poly.endpoints_bounds (List.getElem_mem (l := poly.endpoints) (n := i - 1)
      (by unfold m at hlt_i; omega))
    have hbb := poly.endpoints_bounds (List.getElem_mem (l := poly.endpoints) (n := i) hlt_i)
    have hlt_ab := (poly.endpoints_getElem_lt_iff (i := i - 1) (j := i)
      (by omega) hlt_i).mpr (by omega)
    rw [ha_eq, P.cut_Eopt_interval hba.1 hlt_ab hbb.2, mem_insert, mem_singleton] at he_cut
    rcases he_cut with rfl | rfl
    · -- `optEdge (endpoints[i - 1] - 1)` has no endpoint in `atom (i + 1)`
      exfalso
      have h3 := P.three_le_card
      have hne1 : i + 1 ≠ 0 := by omega
      have hlt_next := (poly.endpoints_getElem_lt_iff hlt_i him).mpr (by omega)
      have ha1_eq : poly.atom (i + 1) =
          P.interval (poly.endpoints[i]'hlt_i) (poly.endpoints[i + 1]'him) := by
        unfold atom; simp only [hne1, ↓reduceIte, him, ↓reduceDIte]; rfl
      unfold PolygonSetting.optEdge at he
      rw [mem_edgesBetween, ha1_eq] at he
      have hmod : (poly.endpoints[i - 1]'(by unfold m at hlt_i; omega) - 1 + 1) % Fintype.card V =
          poly.endpoints[i - 1]'(by unfold m at hlt_i; omega) := by
        rw [Nat.sub_add_cancel hba.1, Nat.mod_eq_of_lt (by omega)]
      rcases he.2 with ⟨_, h⟩ | ⟨_, h⟩
      · rw [P.mem_interval, Equiv.apply_symm_apply] at h; dsimp at h; rw [hmod] at h; omega
      · rw [P.mem_interval, Equiv.apply_symm_apply] at h; dsimp at h; omega
    · refine mem_image.mpr ⟨i + 1, mem_Ico.mpr ⟨by omega, him⟩, ?_⟩
      unfold arcOptEdge
      have hcond : 1 ≤ i + 1 ∧ i + 1 ≤ poly.m := ⟨by omega, le_of_lt him⟩
      simp only [hcond, and_self, ↓reduceDIte]
      rfl

/-! ### Leftmost/rightmost cuts and relevant cuts (Definitions 4.21 and 4.23) -/

theorem not_isLeftmostCut_and_isRightmostCut {S : Finset V} :
    ¬ (poly.IsLeftmostCut S ∧ poly.IsRightmostCut S) := by
  rintro ⟨⟨hSC, hl⟩, ⟨_, hr⟩⟩
  obtain ⟨B, hBC, hcross⟩ := poly.exists_crossing_in_C hSC
  have hlB := poly.l_bounds hBC
  have hrB := poly.r_bounds hBC
  have hcr := (poly.crosses_iff_arc hSC hBC (by omega)).mp hcross.symm
  omega

theorem not_mem_C_of_eq_atom {i : ℕ} (_hi1 : 1 ≤ i) (him : i < poly.m) :
    poly.atom i ∉ poly.C := by
  intro hC
  have h2 := poly.l_add_two_le_r hC
  have hspan := poly.cut_eq_span hC
  have hdisj : Disjoint (poly.atom (poly.l (poly.atom i))) (poly.atom (poly.l (poly.atom i) + 1)) :=
    poly.atom_disjoint (by have := poly.r_bounds hC; omega) (by have := poly.r_bounds hC; omega)
      (by omega)
  have hsub1 : poly.atom (poly.l (poly.atom i)) ⊆ poly.atom i := by
    conv_rhs => rw [hspan]
    exact subset_biUnion_of_mem poly.atom (mem_Ico.mpr ⟨le_refl _, by omega⟩)
  have hsub2 : poly.atom (poly.l (poly.atom i) + 1) ⊆ poly.atom i := by
    conv_rhs => rw [hspan]
    exact subset_biUnion_of_mem poly.atom (mem_Ico.mpr ⟨by omega, by omega⟩)
  obtain ⟨v1, hv1⟩ := poly.atom_nonempty (by have := poly.r_bounds hC; omega : poly.l (poly.atom i) < poly.m)
  obtain ⟨v2, hv2⟩ := poly.atom_nonempty (by have := poly.r_bounds hC; omega : poly.l (poly.atom i) + 1 < poly.m)
  have h1eq : poly.l (poly.atom i) = i := by
    by_contra hne
    exact Finset.disjoint_left.mp
      (poly.atom_disjoint (by have := poly.r_bounds hC; omega) him hne) hv1 (hsub1 hv1)
  have h2eq : poly.l (poly.atom i) + 1 = i := by
    by_contra hne
    exact Finset.disjoint_left.mp
      (poly.atom_disjoint (by have := poly.r_bounds hC; omega) him hne) hv2 (hsub2 hv2)
  omega

theorem not_isLeftmost_and_isRightmost {S : Finset V} :
    ¬ (poly.IsLeftmost S ∧ poly.IsRightmost S) := by
  have hm := poly.four_le_m
  rintro ⟨hL | rfl, hR | hEq⟩
  · exact poly.not_isLeftmostCut_and_isRightmostCut ⟨hL, hR⟩
  · rw [hEq] at hL
    exact poly.not_mem_C_of_eq_atom (by omega) (by omega) hL.1
  · exact poly.not_mem_C_of_eq_atom (le_refl 1) (by omega) hR.1
  · obtain ⟨v, hv⟩ := poly.atom_nonempty (by omega : 1 < poly.m)
    have hdisj := poly.atom_disjoint (by omega : 1 < poly.m) (by omega : poly.m - 1 < poly.m) (by omega)
    unfold leftmostAtom rightmostAtom at hEq
    exact Finset.disjoint_left.mp hdisj hv (hEq ▸ hv)

theorem mem_relevantCuts {S : Finset V} :
    S ∈ poly.relevantCuts ↔
      S ∈ poly.C ∨ ∃ i, 1 ≤ i ∧ i < poly.m ∧ S = poly.atom i ∧ P.IsZNearMinCut η S := by
  unfold relevantCuts
  simp only [mem_union, mem_filter, mem_image, mem_Ico]
  constructor
  · rintro (h | ⟨⟨i, ⟨hi1, him⟩, rfl⟩, hnmc⟩)
    · exact Or.inl h
    · exact Or.inr ⟨i, hi1, him, rfl,
        poly.atom_nonempty him, poly.u₀_not_mem_atom hi1 him, poly.v₀_not_mem_atom hi1 him, hnmc⟩
  · rintro (h | ⟨i, hi1, him, rfl, hZ⟩)
    · exact Or.inl h
    · exact Or.inr ⟨⟨i, ⟨hi1, him⟩, rfl⟩, hZ.2.2.2⟩

theorem relevantCuts_isZNearMinCut {S : Finset V} (hS : S ∈ poly.relevantCuts) :
    P.IsZNearMinCut η S := by
  rcases poly.mem_relevantCuts.mp hS with hC | ⟨_, _, _, _, hZ⟩
  · exact poly.mem_isZNearMinCut hC
  · exact hZ

end -- public section

end MetricTSP.Polygon
