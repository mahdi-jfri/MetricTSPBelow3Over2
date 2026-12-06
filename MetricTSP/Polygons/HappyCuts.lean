module

public import MetricTSP.Polygons.Happy
public import MetricTSP.Polygons.HappyMapping
public import MetricTSP.Basic.SpanningTrees

import MetricTSP.Polygons.BothSidesDefs
import MetricTSP.Cuts.Basic
import MetricTSP.Cuts.NearMinCuts
import MetricTSP.Prelim.RandomSpanningTrees
import Mathlib.Tactic.Linarith

/-!
# Happy cuts and Lemma 4.30 (Section 4.4, Definition 4.29 and Lemma 4.30)

Formalization of **Definition 4.29** and **Lemma 4.30** (`lem:even-cuts-cond-on-happy`,
`polygons.tex:900–934`) for an arbitrary spanning tree distribution `μ` on `(V, E)` with marginals
`x`:

* **Definition 4.29** (`IsHappyCut`, `polygons.tex:900–906`): a leftmost/rightmost cut or
  leftmost/rightmost atom `S` is *happy* if `E(S, (a₀ ∪ S)ᶜ)_T = 1`.
* `even_cut_of_isLeftmost_isLeftHappy_isHappyCut` and
  `even_cut_of_isRightmost_isRightHappy_isHappyCut` (`polygons.tex:907`): if `S ∈ 𝒞'` is leftmost
  (resp. rightmost), `u` is left-happy (resp. right-happy), and `S` is happy, then `δ(S)_T` is
  even.
* `lemma_4_30` (`lem:even-cuts-cond-on-happy`, `polygons.tex:909–934`): for every leftmost or
  rightmost cut `A ∈ 𝒞`, `P_μ[A happy] ≥ 1 - 10 η`; for the leftmost atom `a₁` (resp. rightmost
  atom `a_{m-1}`), if it is an `η`-near min cut w.r.t. `z`, then `P_μ[a₁ happy] ≥ 1 - 24 η`
  (resp. `P_μ[a_{m-1} happy] ≥ 1 - 24 η`).

Notes on two details in `polygons.tex`:
* At `polygons.tex:907`, the parenthetical "i.e., `δ(L)_T = 2`" is slightly too strong because
  left-happy only requires `A_T` to be odd (not `1`), so `δ(L)_T = A_T + 1` is even but need not
  equal `2`; only evenness is used in Theorem 4.24.
* At `polygons.tex:917`, `L_R = P.cutRight η L` from Definition 4.3 indeed satisfies
  `Disjoint L_R (poly.atom 0)` (proved below in `disjoint_cutRight_atom_zero`, using the unique
  maximal cut `B ∈ ℛ` and tie-breaking by cardinality), so the subtraction on line 921 and the
  implication on line 924 hold as written.
-/

namespace MetricTSP.Polygon

open Finset

@[expose] public section

variable {V : Type*} [Fintype V] [DecidableEq V] {P : PolygonSetting V} {η : ℝ}
variable (poly : Polygon P η)

/-- **Definition 4.29** (Happy Cut, `polygons.tex:900–906`): a leftmost cut, leftmost atom `a₁`,
rightmost cut, or rightmost atom `a_{m-1}` `S` of `u` is *happy* for spanning tree `T` if
`E(S, (a₀ ∪ S)ᶜ)_T = 1`. -/
noncomputable def IsHappyCut (S : Finset V) (T : Finset (Sym2 V)) : Prop :=
  (edgesBetween P.E S (poly.atom 0 ∪ S)ᶜ ∩ T).card = 1

end -- @[expose] public section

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

/-- Union bound for `|(F ∩ T)| = 1` from a subset `E₁ ⊆ F` and remainder `F \ E₁`. -/
private theorem prob_card_eq_one_of_part {μ : Finset (Sym2 V) → ℝ}
    (hdist : IsSpanningTreeDist P.E μ) {F E₁ : Finset (Sym2 V)}
    (h1 : E₁ ⊆ F) {p₁ p₂ : ℝ}
    (hp₁ : 1 - p₁ ≤ prob μ (fun T => (E₁ ∩ T).card = 1))
    (hp₂ : 1 - p₂ ≤ prob μ (fun T => T ∩ (F \ E₁) = ∅)) :
    1 - (p₁ + p₂) ≤ prob μ (fun T => (F ∩ T).card = 1) := by
  have hsub : ∀ T, (F ∩ T).card ≠ 1 → (E₁ ∩ T).card ≠ 1 ∨ T ∩ (F \ E₁) ≠ ∅ := by
    intro T hne
    by_contra h
    push Not at h
    rcases h with ⟨he1, hrem⟩
    apply hne
    have hFpart : F = E₁ ∪ (F \ E₁) := (union_sdiff_of_subset h1).symm
    have hrem' : (F \ E₁) ∩ T = ∅ := by rw [inter_comm]; exact hrem
    have hFT : F ∩ T = E₁ ∩ T := by
      conv_lhs => rw [hFpart]
      rw [union_inter_distrib_right, hrem', union_empty]
    rw [hFT, he1]
  have hb1 : prob μ (fun T => (E₁ ∩ T).card ≠ 1) ≤ p₁ := by
    rw [prob_not_eq_one_sub hdist.1]; linarith
  have hb2 : prob μ (fun T => T ∩ (F \ E₁) ≠ ∅) ≤ p₂ := by
    rw [prob_not_eq_one_sub hdist.1]; linarith
  have hu1 := prob_mono hdist.1 hsub
  have hu2 := prob_or_le hdist.1 (fun T => (E₁ ∩ T).card ≠ 1) (fun T => T ∩ (F \ E₁) ≠ ∅)
  have hcompl := prob_not_eq_one_sub hdist.1 (fun T => (F ∩ T).card = 1)
  linarith

/-! ### Definition 4.29: happy cuts are even under left-happy / right-happy (`polygons.tex:907`) -/

private theorem cut_partition_atom_zero {S : Finset V} (hdisj : Disjoint S (poly.atom 0)) :
    cut P.E S = edgesBetween P.E S (poly.atom 0) ∪ edgesBetween P.E S (poly.atom 0 ∪ S)ᶜ ∧
    Disjoint (edgesBetween P.E S (poly.atom 0)) (edgesBetween P.E S (poly.atom 0 ∪ S)ᶜ) := by
  have hcompl : Sᶜ = poly.atom 0 ∪ (poly.atom 0 ∪ S)ᶜ := by
    ext v; simp only [mem_compl, mem_union]
    by_cases hvS : v ∈ S
    · simp [hvS, Finset.disjoint_left.mp hdisj hvS]
    · simp [hvS]; exact Classical.em _
  refine ⟨?_, ?_⟩
  · rw [cut_eq_edgesBetween_compl, hcompl, edgesBetween_union_right]
  · refine disjoint_edgesBetween_right ?_ ?_
    · rw [Finset.disjoint_left]; intro v hv0 hvc
      exact (mem_compl.mp hvc) (mem_union_left S hv0)
    · rw [Finset.disjoint_left]; intro v hvS hvc
      exact (mem_compl.mp hvc) (mem_union_right _ hvS)

/-- Unnumbered observation after Definition 4.29 (`polygons.tex:907`): if `S ∈ 𝒞'` is leftmost
(a leftmost cut or `a₁`), `u` is left-happy, and `S` is happy, then `δ(S)_T` is even. -/
theorem even_cut_of_isLeftmost_isLeftHappy_isHappyCut {S : Finset V} {T : Finset (Sym2 V)}
    (hS : S ∈ poly.relevantCuts) (hL : poly.IsLeftmost S)
    (hLH : poly.IsLeftHappy T) (hH : poly.IsHappyCut S T) :
    Even (cut P.E S ∩ T).card := by
  have hm := poly.four_le_m
  have hb := poly.relevantCuts_arc_bounds hS
  have hdisj0 : Disjoint S (poly.atom 0) := by
    rw [poly.relevantCuts_eq_span hS, poly.atom_zero_eq_compl_biUnion]
    exact disjoint_compl_right.mono_left
      (biUnion_subset_biUnion_of_subset_left _ (Ico_subset_Ico hb.1 hb.2.2))
  have hl1 : poly.l S = 1 := by
    rcases hL with ⟨_, hl⟩ | rfl
    · exact hl
    · exact poly.l_atom (le_refl 1) (by omega)
  have hrm : poly.r S ≤ poly.m - 1 := by
    rcases hL with hLC | rfl
    · exact Nat.le_sub_one_of_lt
        (poly.r_lt_m_of_mem_leftHierarchy (poly.mem_leftHierarchy_of_isLeftmostCut hLC))
    · rw [leftmostAtom, poly.r_atom (le_refl 1) (by omega)]; omega
  have hS_decomp : S = poly.atom 1 ∪ poly.span 2 (poly.r S) := by
    conv_lhs => rw [poly.relevantCuts_eq_span hS, hl1]
    unfold span
    have hIco : Finset.Ico 1 (poly.r S) = insert 1 (Finset.Ico 2 (poly.r S)) := by
      ext k; simp only [mem_Ico, mem_insert]; omega
    rw [hIco, biUnion_insert]
  have hmid_sub : poly.span 2 (poly.r S) ⊆ (Finset.Ico 2 (poly.m - 1)).biUnion poly.atom :=
    biUnion_subset_biUnion_of_subset_left _ (Ico_subset_Ico (le_refl 2) hrm)
  have hE0_sub : edgesBetween P.E (poly.span 2 (poly.r S)) (poly.atom 0) ⊆ poly.partC := by
    rw [poly.partC_eq_edgesBetween_mid]
    exact edgesBetween_mono hmid_sub subset_rfl
  have hE0_empty : edgesBetween P.E (poly.span 2 (poly.r S)) (poly.atom 0) ∩ T = ∅ := by
    have hle : (edgesBetween P.E (poly.span 2 (poly.r S)) (poly.atom 0) ∩ T).card ≤
        (poly.partC ∩ T).card := card_le_card (inter_subset_inter_right hE0_sub)
    have h0 := hLH.2
    exact card_eq_zero.mp (by omega)
  have hSa0 : edgesBetween P.E S (poly.atom 0) ∩ T = poly.partA ∩ T := by
    conv_lhs => rw [hS_decomp]
    rw [edgesBetween_union_left, union_inter_distrib_right, hE0_empty, union_empty]
    rfl
  obtain ⟨hpart, hdisj⟩ := poly.cut_partition_atom_zero hdisj0
  rw [hpart, union_inter_distrib_right,
    card_union_of_disjoint (hdisj.mono inter_subset_left inter_subset_left), hSa0]
  unfold IsHappyCut at hH
  rw [hH]
  exact hLH.1.add_one

/-- Symmetric observation after Definition 4.29 (`polygons.tex:907`): if `S ∈ 𝒞'` is rightmost
(a rightmost cut or `a_{m-1}`), `u` is right-happy, and `S` is happy, then `δ(S)_T` is even. -/
theorem even_cut_of_isRightmost_isRightHappy_isHappyCut {S : Finset V} {T : Finset (Sym2 V)}
    (hS : S ∈ poly.relevantCuts) (hR : poly.IsRightmost S)
    (hRH : poly.IsRightHappy T) (hH : poly.IsHappyCut S T) :
    Even (cut P.E S ∩ T).card := by
  have hm := poly.four_le_m
  have hb := poly.relevantCuts_arc_bounds hS
  have hdisj0 : Disjoint S (poly.atom 0) := by
    rw [poly.relevantCuts_eq_span hS, poly.atom_zero_eq_compl_biUnion]
    exact disjoint_compl_right.mono_left
      (biUnion_subset_biUnion_of_subset_left _ (Ico_subset_Ico hb.1 hb.2.2))
  have hrm : poly.r S = poly.m := by
    rcases hR with ⟨_, hr⟩ | rfl
    · exact hr
    · rw [rightmostAtom, poly.r_atom (by omega) (by omega)]; omega
  have hl2 : 2 ≤ poly.l S := by
    rcases hR with hRC | rfl
    · exact poly.two_le_l_of_mem_rightHierarchy (poly.mem_rightHierarchy_of_isRightmostCut hRC)
    · rw [rightmostAtom, poly.l_atom (by omega) (by omega)]; omega
  have hS_decomp : S = poly.atom (poly.m - 1) ∪ poly.span (poly.l S) (poly.m - 1) := by
    conv_lhs => rw [poly.relevantCuts_eq_span hS, hrm]
    unfold span
    have hIco : Finset.Ico (poly.l S) poly.m =
        insert (poly.m - 1) (Finset.Ico (poly.l S) (poly.m - 1)) := by
      ext k; simp only [mem_Ico, mem_insert]; omega
    rw [hIco, biUnion_insert]
  have hmid_sub : poly.span (poly.l S) (poly.m - 1) ⊆
      (Finset.Ico 2 (poly.m - 1)).biUnion poly.atom :=
    biUnion_subset_biUnion_of_subset_left _ (Ico_subset_Ico hl2 (le_refl _))
  have hE0_sub : edgesBetween P.E (poly.span (poly.l S) (poly.m - 1)) (poly.atom 0) ⊆
      poly.partC := by
    rw [poly.partC_eq_edgesBetween_mid]
    exact edgesBetween_mono hmid_sub subset_rfl
  have hE0_empty : edgesBetween P.E (poly.span (poly.l S) (poly.m - 1)) (poly.atom 0) ∩ T = ∅ := by
    have hle : (edgesBetween P.E (poly.span (poly.l S) (poly.m - 1)) (poly.atom 0) ∩ T).card ≤
        (poly.partC ∩ T).card := card_le_card (inter_subset_inter_right hE0_sub)
    have h0 := hRH.2
    exact card_eq_zero.mp (by omega)
  have hSa0 : edgesBetween P.E S (poly.atom 0) ∩ T = poly.partB ∩ T := by
    conv_lhs => rw [hS_decomp]
    rw [edgesBetween_union_left, union_inter_distrib_right, hE0_empty, union_empty]
    rfl
  obtain ⟨hpart, hdisj⟩ := poly.cut_partition_atom_zero hdisj0
  rw [hpart, union_inter_distrib_right,
    card_union_of_disjoint (hdisj.mono inter_subset_left inter_subset_left), hSa0]
  unfold IsHappyCut at hH
  rw [hH]
  exact hRH.1.add_one

/-! ### Lemma 4.30 (`lem:even-cuts-cond-on-happy`) -/

/-- For a leftmost cut `L` of `poly`, `L_R = P.cutRight η L` (Definition 4.3) is disjoint from the
root atom `a₀`. This justifies the subtraction and happy-cut implication in the proof of Lemma 4.30
(`polygons.tex:917–924`). -/
private theorem disjoint_cutRight_atom_zero {L : Finset V} (hL : poly.IsLeftmostCut L) :
    Disjoint (P.cutRight η L) (poly.atom 0) := by
  have hm := poly.four_le_m
  have hLL : L ∈ poly.leftHierarchy := poly.mem_leftHierarchy_of_isLeftmostCut hL
  have hLC : L ∈ poly.C := hL.1
  have hlL1 : poly.l L = 1 := hL.2
  have hL_crR : P.CrossedOnRight η L := (poly.mem_leftHierarchy_iff_crossedOnRight hLC).mp hLL
  obtain ⟨hLR_Z, hLR_cr, hLR_minI, hLR_minC⟩ := P.cutRight_spec hL_crR
  have hLi := poly.mem_isOptInterval hLC
  have hLRi := P.isOptInterval_of_isZNearMinCut poly.hη hLR_Z
  have hLR_ends := (P.crossesOnRight_iff_ends hLRi hLi).mp hLR_cr
  obtain ⟨B, ⟨hBR, hBmax⟩, _⟩ := poly.exists_unique_max_rightHierarchy
  have hBC := poly.rightHierarchy_subset hBR
  have hrB : poly.r B = poly.m :=
    (poly.corollary_4_15 hBC
      (fun _ B' h => h.1.2.2.not_subset (hBmax B' h.1.1))
      (fun h => absurd h (Finset.disjoint_right.mp poly.disjoint_leftHierarchy_rightHierarchy hBR))).1 hBR
  obtain ⟨R₀, hR₀R, hR₀L⟩ := poly.exists_crosses_on_right_of_mem_leftHierarchy hLL
  have hR₀B_arc := (poly.subset_iff_arc (poly.rightHierarchy_subset hR₀R) hBC).mp (hBmax R₀ hR₀R)
  have hLR₀_arc := (poly.crossesOnLeft_iff_arc hLC (poly.rightHierarchy_subset hR₀R)).mp
    (P.crossesOnRight_iff_crossesOnLeft_symm.mp hR₀L)
  have hlB2 := poly.two_le_l_of_mem_rightHierarchy hBR
  have hB_cr_L : P.CrossesOnRight B L :=
    P.crossesOnRight_iff_crossesOnLeft_symm.mpr
      ((poly.crossesOnLeft_iff_arc hLC hBC).mpr ⟨by omega, by omega, by omega⟩)
  have hBi := poly.mem_isOptInterval hBC
  have hB_ends := (P.crossesOnRight_iff_ends hBi hLi).mp hB_cr_L
  have h0_lt : 0 < poly.m := by omega
  have hm1_lt : poly.m - 1 < poly.m := by omega
  have hlL_eq : P.leftEnd L = poly.endpoints[0]'h0_lt := by
    rw [← poly.endpoints_l hLC]; congr 1; omega
  have hrB_eq : P.rightEnd B = poly.endpoints[poly.m - 1]'hm1_lt := by
    rw [← poly.endpoints_r hBC]; congr 1; omega
  have hrLR_le : P.rightEnd (P.cutRight η L) ≤ P.rightEnd B := by
    by_contra hgt
    push Not at hgt
    rcases lt_trichotomy (P.leftEnd B) (P.leftEnd (P.cutRight η L)) with h1 | h1 | h1
    · have hcrB : P.CrossesOnRight (P.cutRight η L) B :=
        (P.crossesOnRight_iff_ends hLRi hBi).mpr ⟨h1, by omega, hgt⟩
      exact (poly.mem_rightHierarchy.mp hBR).2 ⟨P.cutRight η L, hLR_Z, hcrB⟩
    · have hIeq : (B ∩ L).card = (P.cutRight η L ∩ L).card := by
        rw [P.card_inter_of_crossesOnRight hBi hLi hB_cr_L,
          P.card_inter_of_crossesOnRight hLRi hLi hLR_cr, h1]
      have hcle := hLR_minC B (poly.mem_isZNearMinCut hBC) hB_cr_L hIeq
      have hBcard : B.card = P.rightEnd B - P.leftEnd B := by
        have hI := P.eq_interval_leftEnd_rightEnd hBi
        conv_lhs => rw [hI.2.2.2]
        exact P.card_interval (by omega)
      have hLRcard : (P.cutRight η L).card = P.rightEnd (P.cutRight η L) - P.leftEnd (P.cutRight η L) := by
        have hI := P.eq_interval_leftEnd_rightEnd hLRi
        conv_lhs => rw [hI.2.2.2]
        exact P.card_interval (by omega)
      omega
    · have hIle := hLR_minI B (poly.mem_isZNearMinCut hBC) hB_cr_L
      rw [P.card_inter_of_crossesOnRight hLRi hLi hLR_cr,
        P.card_inter_of_crossesOnRight hBi hLi hB_cr_L] at hIle
      omega
  rw [Finset.disjoint_left]
  intro v hvLR hv0
  have hI := P.eq_interval_leftEnd_rightEnd hLRi
  rw [hI.2.2.2, P.mem_interval] at hvLR
  unfold atom at hv0
  simp only [↓reduceIte, mem_compl, poly.headD_endpoints_eq, poly.getLastD_endpoints_eq,
    P.mem_interval] at hv0
  exact hv0 ⟨by omega, by omega⟩

/-- Symmetric to `disjoint_cutRight_atom_zero`: for a rightmost cut `R` of `poly`,
`R_L = P.cutLeft η R` (Definition 4.3) is disjoint from the root atom `a₀`. -/
private theorem disjoint_cutLeft_atom_zero {R : Finset V} (hR : poly.IsRightmostCut R) :
    Disjoint (P.cutLeft η R) (poly.atom 0) := by
  have hm := poly.four_le_m
  have hRR : R ∈ poly.rightHierarchy := poly.mem_rightHierarchy_of_isRightmostCut hR
  have hRC : R ∈ poly.C := hR.1
  have hrRm : poly.r R = poly.m := hR.2
  have hR_crL : P.CrossedOnLeft η R := (poly.mem_rightHierarchy_iff_crossedOnLeft hRC).mp hRR
  obtain ⟨hRL_Z, hRL_cr, hRL_minI, hRL_minC⟩ := P.cutLeft_spec hR_crL
  have hRi := poly.mem_isOptInterval hRC
  have hRLi := P.isOptInterval_of_isZNearMinCut poly.hη hRL_Z
  have hRL_ends := (P.crossesOnLeft_iff_ends hRLi hRi).mp hRL_cr
  obtain ⟨A, ⟨hAL, hAmax⟩, _⟩ := poly.exists_unique_max_leftHierarchy
  have hAC := poly.leftHierarchy_subset hAL
  have hlA : poly.l A = 1 :=
    (poly.corollary_4_15 hAC
      (fun h => absurd h (Finset.disjoint_left.mp poly.disjoint_leftHierarchy_rightHierarchy hAL))
      (fun _ A' h => h.1.2.2.not_subset (hAmax A' h.1.1))).2 hAL
  obtain ⟨L₀, hL₀L, hL₀R⟩ := poly.exists_crosses_on_left_of_mem_rightHierarchy hRR
  have hL₀A_arc := (poly.subset_iff_arc (poly.leftHierarchy_subset hL₀L) hAC).mp (hAmax L₀ hL₀L)
  have hL₀R_arc := (poly.crossesOnLeft_iff_arc (poly.leftHierarchy_subset hL₀L) hRC).mp hL₀R
  have hrA_lt := poly.r_lt_m_of_mem_leftHierarchy hAL
  have hA_cr_R : P.CrossesOnLeft A R :=
    (poly.crossesOnLeft_iff_arc hAC hRC).mpr ⟨by have := poly.two_le_l_of_mem_rightHierarchy hRR; omega,
      by omega, by omega⟩
  have hAi := poly.mem_isOptInterval hAC
  have hA_ends := (P.crossesOnLeft_iff_ends hAi hRi).mp hA_cr_R
  have h0_lt : 0 < poly.m := by omega
  have hm1_lt : poly.m - 1 < poly.m := by omega
  have hlA_eq : P.leftEnd A = poly.endpoints[0]'h0_lt := by
    rw [← poly.endpoints_l hAC]; congr 1; omega
  have hrR_eq : P.rightEnd R = poly.endpoints[poly.m - 1]'hm1_lt := by
    rw [← poly.endpoints_r hRC]; congr 1; omega
  have hlRL_ge : P.leftEnd A ≤ P.leftEnd (P.cutLeft η R) := by
    by_contra hlt
    push Not at hlt
    rcases lt_trichotomy (P.rightEnd (P.cutLeft η R)) (P.rightEnd A) with h1 | h1 | h1
    · have hcrA : P.CrossesOnLeft (P.cutLeft η R) A :=
        (P.crossesOnLeft_iff_ends hRLi hAi).mpr ⟨hlt, by omega, h1⟩
      exact (poly.mem_leftHierarchy.mp hAL).2 ⟨P.cutLeft η R, hRL_Z, hcrA⟩
    · have hIeq : (A ∩ R).card = (P.cutLeft η R ∩ R).card := by
        rw [P.card_inter_of_crossesOnLeft hAi hRi hA_cr_R,
          P.card_inter_of_crossesOnLeft hRLi hRi hRL_cr, h1]
      have hcle := hRL_minC A (poly.mem_isZNearMinCut hAC) hA_cr_R hIeq
      have hAcard : A.card = P.rightEnd A - P.leftEnd A := by
        have hI := P.eq_interval_leftEnd_rightEnd hAi
        conv_lhs => rw [hI.2.2.2]
        exact P.card_interval (by omega)
      have hRLcard : (P.cutLeft η R).card = P.rightEnd (P.cutLeft η R) - P.leftEnd (P.cutLeft η R) := by
        have hI := P.eq_interval_leftEnd_rightEnd hRLi
        conv_lhs => rw [hI.2.2.2]
        exact P.card_interval (by omega)
      omega
    · have hIle := hRL_minI A (poly.mem_isZNearMinCut hAC) hA_cr_R
      rw [P.card_inter_of_crossesOnLeft hRLi hRi hRL_cr,
        P.card_inter_of_crossesOnLeft hAi hRi hA_cr_R] at hIle
      omega
  rw [Finset.disjoint_left]
  intro v hvRL hv0
  have hI := P.eq_interval_leftEnd_rightEnd hRLi
  rw [hI.2.2.2, P.mem_interval] at hvRL
  unfold atom at hv0
  simp only [↓reduceIte, mem_compl, poly.headD_endpoints_eq, poly.getLastD_endpoints_eq,
    P.mem_interval] at hv0
  exact hv0 ⟨by omega, by omega⟩

/-- Shared core for leftmost/rightmost cuts in Lemma 4.30: given `S ∈ 𝒞`, a crossing `η`-near min
cut `Q` disjoint from `a₀`, and `x(E(S, a₀)) ≥ 1 - 2η`, `P_μ[S happy] ≥ 1 - 10 η`. -/
private theorem lemma_4_30_cut_core {μ : Finset (Sym2 V) → ℝ}
    (hdist : IsSpanningTreeDist P.E μ) (hmarg : HasMarginals μ P.E P.x)
    {S Q : Finset V} (hSC : S ∈ poly.C) (hQZ : P.IsZNearMinCut η Q)
    (hcross : Crosses Q S) (hQ0 : Disjoint Q (poly.atom 0))
    (hEa0 : 1 - 2 * η ≤ ∑ e ∈ edgesBetween P.E S (poly.atom 0), P.x e) :
    1 - 10 * η ≤ prob μ (poly.IsHappyCut S) := by
  have hSx := poly.mem_isNearMinCut_x hSC
  have hQx := P.isNearMinCut_x_of_isZNearMinCut hQZ
  have hdec := lemma_2_5 P.graphX hQZ.2.1 hQZ.2.2.1
    (poly.mem_u₀_not_mem hSC) (poly.mem_v₀_not_mem hSC) hcross hQx hSx
  have hI_nmc : IsNearMinCut P.E P.x (4 * η) (Q ∩ S) :=
    poly.isNearMinCut_mono (by linarith) hdec.1
  have hD_nmc : IsNearMinCut P.E P.x (4 * η) (Q \ S) :=
    poly.isNearMinCut_mono (by linarith) hdec.2.2.1
  have hU : (Q ∩ S) ∪ (Q \ S) = Q := by
    ext v; simp only [mem_union, mem_inter, mem_sdiff]; tauto
  have hdisj : Disjoint (Q ∩ S) (Q \ S) := by
    rw [Finset.disjoint_left]; intro v h1 h2; exact (mem_sdiff.mp h2).2 (mem_inter.mp h1).2
  have hp1 : 1 - 5 * η ≤ prob μ (fun T => (edgesBetween P.E (Q ∩ S) (Q \ S) ∩ T).card = 1) := by
    have hcor := corollary_2_24 (G := P.graphX) hdist hmarg hdisj
      hcross.1 hcross.2.1
      (fun h => hQZ.2.1 (mem_inter.mp h).1) (fun h => hQZ.2.2.1 (mem_inter.mp h).1)
      (fun h => hQZ.2.1 (mem_sdiff.mp h).1) (fun h => hQZ.2.2.1 (mem_sdiff.mp h).1)
      hI_nmc hD_nmc (by rw [hU]; exact hQx)
    dsimp only [PolygonSetting.graphX] at hcor
    linarith
  have hw1 : 1 - η ≤ ∑ e ∈ edgesBetween P.E (Q ∩ S) (Q \ S), P.x e := by
    have h6 := (lemma_2_6 P.graphX hQZ.2.1 hQZ.2.2.1
      (poly.mem_u₀_not_mem hSC) (poly.mem_v₀_not_mem hSC) hcross hQx hSx).1
    dsimp only [PolygonSetting.graphX] at h6
    linarith
  set F := edgesBetween P.E S (poly.atom 0 ∪ S)ᶜ
  set E₁ := edgesBetween P.E (Q ∩ S) (Q \ S)
  have hE1_sub_F : E₁ ⊆ F := by
    refine edgesBetween_mono inter_subset_right fun v hv => ?_
    rw [mem_compl, mem_union]
    rintro (hv0 | hvS)
    · exact Finset.disjoint_left.mp hQ0 (mem_sdiff.mp hv).1 hv0
    · exact (mem_sdiff.mp hv).2 hvS
  obtain ⟨hpart, hdisj_cut⟩ := poly.cut_partition_atom_zero (poly.disjoint_atom_zero hSC)
  have hrem_w : ∑ e ∈ F \ E₁, P.x e ≤ 5 * η := by
    have h1 : ∑ e ∈ cut P.E S, P.x e =
        ∑ e ∈ edgesBetween P.E S (poly.atom 0), P.x e + ∑ e ∈ F, P.x e := by
      rw [hpart, sum_union hdisj_cut]
    have h2 : ∑ e ∈ F, P.x e = ∑ e ∈ E₁, P.x e + ∑ e ∈ F \ E₁, P.x e := by
      have hU' := sum_union (s₁ := E₁) (s₂ := F \ E₁) disjoint_sdiff_self_right (f := P.x)
      rwa [union_sdiff_of_subset hE1_sub_F] at hU'
    unfold IsNearMinCut at hSx
    linarith
  have hp2 : 1 - 5 * η ≤ prob μ (fun T => T ∩ (F \ E₁) = ∅) := by
    have hFE : F \ E₁ ⊆ P.E := sdiff_subset.trans (edgesBetween_subset P.E _ _)
    have hf := fact_2_25 hdist hmarg hFE
    linarith
  have hcomb := prob_card_eq_one_of_part hdist hE1_sub_F hp1 hp2
  unfold IsHappyCut
  linarith

/-- **Lemma 4.30** (`lem:even-cuts-cond-on-happy`, leftmost cuts):
for every leftmost cut `L` of `u`, `P_μ[L happy] ≥ 1 - 10 η`. -/
theorem lemma_4_30_leftmost {μ : Finset (Sym2 V) → ℝ}
    (hdist : IsSpanningTreeDist P.E μ) (hmarg : HasMarginals μ P.E P.x)
    {L : Finset V} (hL : poly.IsLeftmostCut L) :
    1 - 10 * η ≤ prob μ (poly.IsHappyCut L) := by
  have hLL := poly.mem_leftHierarchy_of_isLeftmostCut hL
  have hL_crR : P.CrossedOnRight η L := (poly.mem_leftHierarchy_iff_crossedOnRight hL.1).mp hLL
  obtain ⟨hLR_Z, hLR_cr, _, _⟩ := P.cutRight_spec hL_crR
  have ha1_sub : poly.atom 1 ⊆ L := by
    have hlr := poly.l_lt_r hL.1
    have hl1 := hL.2
    rw [poly.cut_eq_span hL.1, hl1]
    exact subset_biUnion_of_mem poly.atom (mem_Ico.mpr ⟨le_refl 1, by omega⟩)
  have hEa0 : 1 - 2 * η ≤ ∑ e ∈ edgesBetween P.E L (poly.atom 0), P.x e := by
    have h417 := poly.lemma_4_17.1
    rw [edgesBetween_comm] at h417
    exact le_trans h417 (sum_le_sum_of_subset_of_nonneg (edgesBetween_mono ha1_sub subset_rfl)
      fun e _ _ => P.x_nonneg e)
  exact poly.lemma_4_30_cut_core hdist hmarg hL.1 hLR_Z hLR_cr.1
    (poly.disjoint_cutRight_atom_zero hL) hEa0

/-- **Lemma 4.30** (`lem:even-cuts-cond-on-happy`, rightmost cuts):
for every rightmost cut `R` of `u`, `P_μ[R happy] ≥ 1 - 10 η`. -/
theorem lemma_4_30_rightmost {μ : Finset (Sym2 V) → ℝ}
    (hdist : IsSpanningTreeDist P.E μ) (hmarg : HasMarginals μ P.E P.x)
    {R : Finset V} (hR : poly.IsRightmostCut R) :
    1 - 10 * η ≤ prob μ (poly.IsHappyCut R) := by
  have hRR := poly.mem_rightHierarchy_of_isRightmostCut hR
  have hR_crL : P.CrossedOnLeft η R := (poly.mem_rightHierarchy_iff_crossedOnLeft hR.1).mp hRR
  obtain ⟨hRL_Z, hRL_cr, _, _⟩ := P.cutLeft_spec hR_crL
  have ham1_sub : poly.atom (poly.m - 1) ⊆ R := by
    rw [poly.cut_eq_span hR.1, hR.2]
    exact subset_biUnion_of_mem poly.atom (mem_Ico.mpr ⟨by have := (poly.l_bounds hR.1).2; omega,
      by have := poly.four_le_m; omega⟩)
  have hEa0 : 1 - 2 * η ≤ ∑ e ∈ edgesBetween P.E R (poly.atom 0), P.x e := by
    have h417 := poly.lemma_4_17.2
    rw [edgesBetween_comm] at h417
    exact le_trans h417 (sum_le_sum_of_subset_of_nonneg (edgesBetween_mono ham1_sub subset_rfl)
      fun e _ _ => P.x_nonneg e)
  exact poly.lemma_4_30_cut_core hdist hmarg hR.1 hRL_Z hRL_cr.1
    (poly.disjoint_cutLeft_atom_zero hR) hEa0

/-- **Lemma 4.30** (`lem:even-cuts-cond-on-happy`, leftmost atom `a₁`):
if `a₁` is an `η`-near min cut w.r.t. `z`, then `P_μ[a₁ happy] ≥ 1 - 24 η`. -/
theorem lemma_4_30_leftmostAtom {μ : Finset (Sym2 V) → ℝ}
    (hdist : IsSpanningTreeDist P.E μ) (hmarg : HasMarginals μ P.E P.x)
    (hZ : P.IsZNearMinCut η poly.leftmostAtom) :
    1 - 24 * η ≤ prob μ (poly.IsHappyCut poly.leftmostAtom) := by
  have hm := poly.four_le_m
  have ha1_x : IsNearMinCut P.E P.x (2 * η) (poly.atom 1) := P.isNearMinCut_x_of_isZNearMinCut hZ
  have hpair := poly.lemma_4_18 (i := 1) (le_refl 1) (by omega)
  have ha2_nmc : IsNearMinCut P.E P.x (14 * η) (poly.atom 2) :=
    poly.lemma_4_19 (by omega) (by omega)
  have hd12 : Disjoint (poly.atom 1) (poly.atom 2) :=
    poly.atom_disjoint (by omega) (by omega) (by omega)
  have hp1 : 1 - 14 * η ≤
      prob μ (fun T => (edgesBetween P.E (poly.atom 1) (poly.atom 2) ∩ T).card = 1) := by
    have hcor := corollary_2_24 (G := P.graphX) hdist hmarg hd12
      (poly.atom_nonempty (by omega)) (poly.atom_nonempty (by omega))
      (poly.u₀_not_mem_atom (le_refl 1) (by omega)) (poly.v₀_not_mem_atom (le_refl 1) (by omega))
      (poly.u₀_not_mem_atom (by omega) (by omega)) (poly.v₀_not_mem_atom (by omega) (by omega))
      ha1_x ha2_nmc hpair.1
    dsimp only [PolygonSetting.graphX] at hcor
    linarith
  set F := edgesBetween P.E (poly.atom 1) (poly.atom 0 ∪ poly.atom 1)ᶜ
  set E₁ := edgesBetween P.E (poly.atom 1) (poly.atom 2)
  have hE1_sub_F : E₁ ⊆ F := by
    refine edgesBetween_mono subset_rfl fun v hv => ?_
    rw [mem_compl, mem_union]
    rintro (hv0 | hv1)
    · exact Finset.disjoint_right.mp (poly.atom_disjoint (i := 0) (j := 2) (by omega) (by omega) (by omega)) hv hv0
    · exact Finset.disjoint_right.mp hd12 hv hv1
  obtain ⟨hpart, hdisj_cut⟩ :=
    poly.cut_partition_atom_zero (poly.atom_disjoint (i := 1) (j := 0) (by omega) (by omega) (by omega))
  have hEa0 : 1 - 2 * η ≤ ∑ e ∈ edgesBetween P.E (poly.atom 1) (poly.atom 0), P.x e := by
    have h := poly.lemma_4_17.1; rw [edgesBetween_comm] at h; exact h
  have hrem_w : ∑ e ∈ F \ E₁, P.x e ≤ 10 * η := by
    have h1 : ∑ e ∈ cut P.E (poly.atom 1), P.x e =
        ∑ e ∈ edgesBetween P.E (poly.atom 1) (poly.atom 0), P.x e + ∑ e ∈ F, P.x e := by
      rw [hpart, sum_union hdisj_cut]
    have h2 : ∑ e ∈ F, P.x e = ∑ e ∈ E₁, P.x e + ∑ e ∈ F \ E₁, P.x e := by
      have hU' := sum_union (s₁ := E₁) (s₂ := F \ E₁) disjoint_sdiff_self_right (f := P.x)
      rwa [union_sdiff_of_subset hE1_sub_F] at hU'
    unfold IsNearMinCut at ha1_x
    linarith [hpair.2]
  have hp2 : 1 - 10 * η ≤ prob μ (fun T => T ∩ (F \ E₁) = ∅) := by
    have hFE : F \ E₁ ⊆ P.E := sdiff_subset.trans (edgesBetween_subset P.E _ _)
    have hf := fact_2_25 hdist hmarg hFE
    linarith
  have hcomb := prob_card_eq_one_of_part hdist hE1_sub_F hp1 hp2
  unfold IsHappyCut leftmostAtom
  linarith

/-- **Lemma 4.30** (`lem:even-cuts-cond-on-happy`, rightmost atom `a_{m-1}`):
if `a_{m-1}` is an `η`-near min cut w.r.t. `z`, then `P_μ[a_{m-1} happy] ≥ 1 - 24 η`. -/
theorem lemma_4_30_rightmostAtom {μ : Finset (Sym2 V) → ℝ}
    (hdist : IsSpanningTreeDist P.E μ) (hmarg : HasMarginals μ P.E P.x)
    (hZ : P.IsZNearMinCut η poly.rightmostAtom) :
    1 - 24 * η ≤ prob μ (poly.IsHappyCut poly.rightmostAtom) := by
  have hm := poly.four_le_m
  have ham1_x : IsNearMinCut P.E P.x (2 * η) (poly.atom (poly.m - 1)) :=
    P.isNearMinCut_x_of_isZNearMinCut hZ
  have hpair := poly.lemma_4_18 (i := poly.m - 2) (by omega) (le_refl _)
  have hadd1 : poly.m - 2 + 1 = poly.m - 1 := by omega
  rw [hadd1] at hpair
  have ham2_nmc : IsNearMinCut P.E P.x (14 * η) (poly.atom (poly.m - 2)) :=
    poly.lemma_4_19 (by omega) (by omega)
  have hd : Disjoint (poly.atom (poly.m - 2)) (poly.atom (poly.m - 1)) :=
    poly.atom_disjoint (by omega) (by omega) (by omega)
  have hp1 : 1 - 14 * η ≤
      prob μ (fun T => (edgesBetween P.E (poly.atom (poly.m - 1)) (poly.atom (poly.m - 2)) ∩ T).card = 1) := by
    have hcor := corollary_2_24 (G := P.graphX) hdist hmarg hd
      (poly.atom_nonempty (by omega)) (poly.atom_nonempty (by omega))
      (poly.u₀_not_mem_atom (by omega) (by omega)) (poly.v₀_not_mem_atom (by omega) (by omega))
      (poly.u₀_not_mem_atom (by omega) (by omega)) (poly.v₀_not_mem_atom (by omega) (by omega))
      ham2_nmc ham1_x hpair.1
    dsimp only [PolygonSetting.graphX] at hcor
    rw [edgesBetween_comm] at hcor
    linarith
  set F := edgesBetween P.E (poly.atom (poly.m - 1)) (poly.atom 0 ∪ poly.atom (poly.m - 1))ᶜ
  set E₁ := edgesBetween P.E (poly.atom (poly.m - 1)) (poly.atom (poly.m - 2))
  have hE1_sub_F : E₁ ⊆ F := by
    refine edgesBetween_mono subset_rfl fun v hv => ?_
    rw [mem_compl, mem_union]
    rintro (hv0 | hv1)
    · exact Finset.disjoint_right.mp (poly.atom_disjoint (i := 0) (j := poly.m - 2) (by omega) (by omega) (by omega)) hv hv0
    · exact Finset.disjoint_left.mp hd hv hv1
  obtain ⟨hpart, hdisj_cut⟩ :=
    poly.cut_partition_atom_zero (poly.atom_disjoint (i := poly.m - 1) (j := 0) (by omega) (by omega) (by omega))
  have hEa0 : 1 - 2 * η ≤ ∑ e ∈ edgesBetween P.E (poly.atom (poly.m - 1)) (poly.atom 0), P.x e := by
    have h := poly.lemma_4_17.2; rw [edgesBetween_comm] at h; exact h
  have hpair_comm : 1 - 6 * η ≤ ∑ e ∈ E₁, P.x e := by
    have h := hpair.2; rw [edgesBetween_comm] at h; exact h
  have hrem_w : ∑ e ∈ F \ E₁, P.x e ≤ 10 * η := by
    have h1 : ∑ e ∈ cut P.E (poly.atom (poly.m - 1)), P.x e =
        ∑ e ∈ edgesBetween P.E (poly.atom (poly.m - 1)) (poly.atom 0), P.x e + ∑ e ∈ F, P.x e := by
      rw [hpart, sum_union hdisj_cut]
    have h2 : ∑ e ∈ F, P.x e = ∑ e ∈ E₁, P.x e + ∑ e ∈ F \ E₁, P.x e := by
      have hU' := sum_union (s₁ := E₁) (s₂ := F \ E₁) disjoint_sdiff_self_right (f := P.x)
      rwa [union_sdiff_of_subset hE1_sub_F] at hU'
    unfold IsNearMinCut at ham1_x
    linarith
  have hp2 : 1 - 10 * η ≤ prob μ (fun T => T ∩ (F \ E₁) = ∅) := by
    have hFE : F \ E₁ ⊆ P.E := sdiff_subset.trans (edgesBetween_subset P.E _ _)
    have hf := fact_2_25 hdist hmarg hFE
    linarith
  have hcomb := prob_card_eq_one_of_part hdist hE1_sub_F hp1 hp2
  unfold IsHappyCut rightmostAtom
  linarith

/-- **Lemma 4.30** (`lem:even-cuts-cond-on-happy`, Section 4.4, `polygons.tex:909–934`).
For every leftmost or rightmost cut `A` in `u`, `P_μ[A happy] ≥ 1 - 10 η`, and for the leftmost
atom `a₁` (resp. rightmost atom `a_{m-1}`), if it is an `η`-near min cut w.r.t. `z`, then
`P_μ[a₁ happy] ≥ 1 - 24 η` (resp. `P_μ[a_{m-1} happy] ≥ 1 - 24 η`). -/
theorem lemma_4_30 {μ : Finset (Sym2 V) → ℝ}
    (hdist : IsSpanningTreeDist P.E μ) (hmarg : HasMarginals μ P.E P.x) :
    (∀ A, (poly.IsLeftmostCut A ∨ poly.IsRightmostCut A) → 1 - 10 * η ≤ prob μ (poly.IsHappyCut A)) ∧
    (P.IsZNearMinCut η poly.leftmostAtom → 1 - 24 * η ≤ prob μ (poly.IsHappyCut poly.leftmostAtom)) ∧
    (P.IsZNearMinCut η poly.rightmostAtom → 1 - 24 * η ≤ prob μ (poly.IsHappyCut poly.rightmostAtom)) :=
  ⟨fun _ h => h.elim (poly.lemma_4_30_leftmost hdist hmarg) (poly.lemma_4_30_rightmost hdist hmarg),
   poly.lemma_4_30_leftmostAtom hdist hmarg,
   poly.lemma_4_30_rightmostAtom hdist hmarg⟩

end -- public section

end MetricTSP.Polygon
