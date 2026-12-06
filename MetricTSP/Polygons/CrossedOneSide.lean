module

public import MetricTSP.Polygons.Statements
public import MetricTSP.Polygons.HappyMapping
public import MetricTSP.Polygons.HappyLemmas
public import MetricTSP.Polygons.HappyCuts

import MetricTSP.Cuts.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Proof of Theorem 4.24: happy polygons and cuts crossed on one side (Section 4.4)

Formalization of **Theorem 4.24** (`thm:crossed-one-side`, `polygons.tex:799–812, 939–979`),
assembling Lemmas 4.26, 4.27, 4.28, Definition 4.29, and Lemma 4.30:

* `Polygon.isBadCut`: combines events (i)–(iii) of `polygons.tex:943–945` for a cut `S ∈ 𝒞'`
  (not happy when `S` is leftmost or rightmost; odd cut size otherwise).
* `Polygon.eventI1` (`ℐ₁(e_i*)`) and `Polygon.isFullIncrease`: the increase events of
  `polygons.tex:950–956`.
* `Polygon.sstarAtArc` and `Polygon.sstar`: the random vector `s* : E* → ℝ≥0` setting
  `s*_{e_i*} = 2.05 β` when `isFullIncrease i T` holds, `2.05 β / 2` when only a singly-mapped
  atom triggers `ℐ₁(e_i*)`, and `0` otherwise (and `0` outside `interiorOptEdges`).
* Pointwise rescue (`Polygon.sstar_rescue`, `polygons.tex:959–966`): for any `s ≥ -β x` and any
  odd `S ∈ 𝒞'` (under `IsLeftHappy` when leftmost and `IsRightHappy` when rightmost),
  `s(δ(S)) + s*(δ(S)) ≥ 0` for `η < 1 / 100`.
* Expectation bounds (`polygons.tex:968–979`):
  - `Polygon.expect_sstarAtArc_le_177_of_one_doublyMapped`: `≤ 177 η β` when one atom is
    doubly-mapped to `e_i*`;
  - `Polygon.expect_sstarAtArc_le_173_of_two_doublyMapped`: `≤ 173 η β` when two atoms are
    doubly-mapped to `e_i*`;
  - `Polygon.expect_sstarAtArc_le_181_of_zero_doublyMapped`: `≤ 181 η β` when no atom is
    doubly-mapped to `e_i*`;
  - `Polygon.expect_sstar_interior_le`: `E[s*_{e*}] ≤ 181 η β` for all `e* ∈ interiorOptEdges`.
* `theorem_4_24 : Theorem_4_24_Statement`: unconditional proof of Theorem 4.24.

Note on minor typos in `polygons.tex:970–978` (none affect any statement):
* Lines 970 and 975 write "at most `1 - 24 η`" for the probability of an unhappiness event
  where Lemma 4.30 gives "at most `24 η`" (used correctly in the formulas right after).
* Line 978 writes `4 · 22 η · 2.05 β = 181 η β` instead of `≤ 181 η β` (since `4 · 22 · 2.05 = 180.4`).
-/

namespace MetricTSP

open Finset

namespace Polygon

@[expose] public section

variable {V : Type*} [Fintype V] [DecidableEq V] {P : PolygonSetting V} {η : ℝ}
variable (poly : Polygon P η)

/-- Combined failure event (i)–(iii) of `polygons.tex:943–945` for a cut `S ∈ 𝒞'` and tree `T`:
if `S` is leftmost or rightmost, `S` is not happy; otherwise `δ(S)_T` is odd. -/
noncomputable def isBadCut (S : Finset V) (T : Finset (Sym2 V)) : Prop :=
  ((poly.IsLeftmost S ∨ poly.IsRightmost S) ∧ ¬ poly.IsHappyCut S T) ∨
  (¬ poly.IsLeftmost S ∧ ¬ poly.IsRightmost S ∧ Odd (cut P.E S ∩ T).card)

/-- The increase event `ℐ₁(e_i*)` (`polygons.tex:950`): at least one cut mapped to `e_i*`
triggers event (i), (ii), or (iii). -/
noncomputable def eventI1 (i : ℕ) (T : Finset (Sym2 V)) : Prop :=
  ∃ S, poly.IsMappedTo i S ∧ poly.isBadCut S T

/-- The full-increase condition (`polygons.tex:952`): event (i), (ii), or (iii) occurs at arc `i`
for at least one non-atom cut `S ∈ 𝒞` mapped to `e_i*`, or for an atom doubly-mapped to `e_i*`. -/
noncomputable def isFullIncrease (i : ℕ) (T : Finset (Sym2 V)) : Prop :=
  ∃ S, ((S ∈ poly.C ∧ poly.IsMappedTo i S) ∨ poly.IsDoublyMapped i S) ∧ poly.isBadCut S T

open Classical in
/-- Value of `s*_{e_i*}` at interior arc `i` (`polygons.tex:951–956`): `2.05 β` under
`isFullIncrease`, `2.05 β / 2` under `eventI1` otherwise, and `0` when `ℐ₁(e_i*)` fails. -/
noncomputable def sstarAtArc (β : ℝ) (i : ℕ) (T : Finset (Sym2 V)) : ℝ :=
  if poly.isFullIncrease i T then (205 / 100 : ℝ) * β
  else if poly.eventI1 i T then (205 / 200 : ℝ) * β
  else 0

open Classical in
/-- The random slack vector `s* : E* → ℝ≥0` of Theorem 4.24 (`polygons.tex:951–956`), supported
on `poly.interiorOptEdges`. -/
noncomputable def sstar (β : ℝ) (T : Finset (Sym2 V)) (e : Sym2 V) : ℝ :=
  if h : ∃ i ∈ Finset.Ico 2 poly.m, poly.arcOptEdge i = e then
    poly.sstarAtArc β h.choose T
  else 0

/-- The set of cuts doubly-mapped to interior arc `i` (all of which are atoms in `𝒞'`). -/
noncomputable def doublyMappedCuts (i : ℕ) : Finset (Finset V) :=
  poly.cutsMappedR i ∩ poly.cutsMappedL i

end -- @[expose] public section

public section

variable {V : Type*} [Fintype V] [DecidableEq V] {P : PolygonSetting V} {η : ℝ}
variable (poly : Polygon P η)

/-! ### Basic properties of `sstar` and `sstarAtArc` -/

theorem sstar_arcOptEdge (β : ℝ) (T : Finset (Sym2 V)) {i : ℕ} (hi2 : 2 ≤ i) (him : i < poly.m) :
    poly.sstar β T (poly.arcOptEdge i) = poly.sstarAtArc β i T := by
  unfold sstar
  have hex : ∃ j ∈ Finset.Ico 2 poly.m, poly.arcOptEdge j = poly.arcOptEdge i :=
    ⟨i, mem_Ico.mpr ⟨hi2, him⟩, rfl⟩
  rw [dite_eq_left_of_eq_true (eq_true hex)]
  have hspec := hex.choose_spec
  have hj := mem_Ico.mp hspec.1
  have hEq : hex.choose = i :=
    poly.arcOptEdge_injOn ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ hspec.2
  rw [hEq]

theorem sstar_eq_zero_of_not_mem_interior (β : ℝ) (T : Finset (Sym2 V)) {e : Sym2 V}
    (he : e ∉ poly.interiorOptEdges) : poly.sstar β T e = 0 := by
  unfold sstar
  have hnot : ¬ ∃ i ∈ Finset.Ico 2 poly.m, poly.arcOptEdge i = e := by
    rintro ⟨i, hi, rfl⟩
    exact he (mem_image.mpr ⟨i, hi, rfl⟩)
  rw [dite_eq_right_of_eq_false (eq_false hnot)]

theorem sstarAtArc_nonneg {β : ℝ} (hβ : 0 ≤ β) (i : ℕ) (T : Finset (Sym2 V)) :
    0 ≤ poly.sstarAtArc β i T := by
  unfold sstarAtArc
  split_ifs <;> linarith

theorem sstar_nonneg {β : ℝ} (hβ : 0 ≤ β) (T : Finset (Sym2 V)) (e : Sym2 V) :
    0 ≤ poly.sstar β T e := by
  unfold sstar
  split_ifs
  · exact poly.sstarAtArc_nonneg hβ _ T
  · exact le_refl 0

theorem sstarAtArc_ge_half_of_eventI1 {β : ℝ} (hβ : 0 ≤ β) {i : ℕ} {T : Finset (Sym2 V)}
    (hI : poly.eventI1 i T) : (205 / 200 : ℝ) * β ≤ poly.sstarAtArc β i T := by
  unfold sstarAtArc
  split_ifs with h1
  · linarith
  · exact le_refl _

theorem sstarAtArc_eq_full_of_isFullIncrease (β : ℝ) {i : ℕ} {T : Finset (Sym2 V)}
    (hF : poly.isFullIncrease i T) : poly.sstarAtArc β i T = (205 / 100 : ℝ) * β := by
  unfold sstarAtArc
  split_ifs
  rfl

/-! ### Pointwise rescue (`polygons.tex:959–966`) -/

theorem sstar_rescue {β : ℝ} (hη : η < 1 / 100) (hβ : 0 < β)
    (T : Finset (Sym2 V)) (s : Sym2 V → ℝ) (hs : ∀ e ∈ P.E, -(P.x e * β) ≤ s e)
    {S : Finset V} (hS : S ∈ poly.relevantCuts) (hodd : Odd (cut P.E S ∩ T).card)
    (hL : poly.IsLeftmost S → poly.IsLeftHappy T)
    (hR : poly.IsRightmost S → poly.IsRightHappy T) :
    0 ≤ ∑ e ∈ cut P.E S, s e + ∑ e ∈ cut P.Eopt S, poly.sstar β T e := by
  -- Lower bound on s(δ(S))
  have hSx : ∑ e ∈ cut P.E S, P.x e ≤ 2 + 2 * η :=
    P.isNearMinCut_x_of_isZNearMinCut (poly.relevantCuts_isZNearMinCut hS)
  have hs_ge : -((2 + 2 * η) * β) ≤ ∑ e ∈ cut P.E S, s e := by
    have h1 : ∑ e ∈ cut P.E S, -(P.x e * β) ≤ ∑ e ∈ cut P.E S, s e :=
      sum_le_sum fun e he => hs e (cut_subset P.E S he)
    have h2 : ∑ e ∈ cut P.E S, -(P.x e * β) = -((∑ e ∈ cut P.E S, P.x e) * β) := by
      rw [sum_neg_distrib, sum_mul]
    rw [h2] at h1
    nlinarith
  -- Show S triggers isBadCut S T
  have hbad : poly.isBadCut S T := by
    by_cases hLm : poly.IsLeftmost S
    · left
      refine ⟨Or.inl hLm, fun hH => ?_⟩
      exact (Nat.not_odd_iff_even.mpr
        (poly.even_cut_of_isLeftmost_isLeftHappy_isHappyCut hS hLm (hL hLm) hH)) hodd
    · by_cases hRm : poly.IsRightmost S
      · left
        refine ⟨Or.inr hRm, fun hH => ?_⟩
        exact (Nat.not_odd_iff_even.mpr
          (poly.even_cut_of_isRightmost_isRightHappy_isHappyCut hS hRm (hR hRm) hH)) hodd
      · right
        exact ⟨hLm, hRm, hodd⟩
  -- Lower bound on s*(δ_{E*}(S)) ≥ 2.05 β
  have hsstar_ge : (205 / 100 : ℝ) * β ≤ ∑ e ∈ cut P.Eopt S, poly.sstar β T e := by
    have h428 := poly.lemma_4_28
    rw [poly.relevantCuts_eq_union, mem_union] at hS
    rcases hS with hSC | hSA
    · -- Non-atom cut S ∈ 𝒞
      obtain ⟨i, hi2, him, hmap, hcut⟩ := h428.2.2.1 S hSC
      have hfull : poly.isFullIncrease i T := ⟨S, Or.inl ⟨hSC, hmap⟩, hbad⟩
      have hval : poly.sstar β T (poly.arcOptEdge i) = (205 / 100 : ℝ) * β := by
        rw [poly.sstar_arcOptEdge β T hi2 him, poly.sstarAtArc_eq_full_of_isFullIncrease β hfull]
      rw [← hval]
      exact single_le_sum (fun e _ => poly.sstar_nonneg (le_of_lt hβ) T e) hcut
    · -- Atom cut S ∈ relevantAtoms
      obtain ⟨hiR2, hiRm, hiL2, hiLm, hmR, hmL, hcutR, hcutL⟩ := h428.2.2.2 S hSA
      by_cases heq : poly.mapR S = poly.mapL S
      · -- Doubly-mapped atom
        have hdm : poly.IsDoublyMapped (poly.mapR S) S := ⟨hmR, heq ▸ hmL⟩
        have hfull : poly.isFullIncrease (poly.mapR S) T := ⟨S, Or.inr hdm, hbad⟩
        have hval : poly.sstar β T (poly.arcOptEdge (poly.mapR S)) = (205 / 100 : ℝ) * β := by
          rw [poly.sstar_arcOptEdge β T hiR2 hiRm,
            poly.sstarAtArc_eq_full_of_isFullIncrease β hfull]
        rw [← hval]
        exact single_le_sum (fun e _ => poly.sstar_nonneg (le_of_lt hβ) T e) hcutR
      · -- Singly-mapped to two distinct interior OPT edges
        have hne : poly.arcOptEdge (poly.mapR S) ≠ poly.arcOptEdge (poly.mapL S) :=
          fun h => heq (poly.arcOptEdge_injOn ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ h)
        have hpair_sub : {poly.arcOptEdge (poly.mapR S), poly.arcOptEdge (poly.mapL S)} ⊆
            cut P.Eopt S := by
          intro e he
          simp only [mem_insert, mem_singleton] at he
          rcases he with rfl | rfl <;> assumption
        have hsum_le := sum_le_sum_of_subset_of_nonneg hpair_sub
          (fun e _ _ => poly.sstar_nonneg (le_of_lt hβ) T e)
        rw [sum_pair hne, poly.sstar_arcOptEdge β T hiR2 hiRm,
          poly.sstar_arcOptEdge β T hiL2 hiLm] at hsum_le
        have h1 : (205 / 200 : ℝ) * β ≤ poly.sstarAtArc β (poly.mapR S) T :=
          poly.sstarAtArc_ge_half_of_eventI1 (le_of_lt hβ) ⟨S, Or.inl hmR, hbad⟩
        have h2 : (205 / 200 : ℝ) * β ≤ poly.sstarAtArc β (poly.mapL S) T :=
          poly.sstarAtArc_ge_half_of_eventI1 (le_of_lt hβ) ⟨S, Or.inr hmL, hbad⟩
        linarith
  nlinarith

/-! ### Probability bounds on `isBadCut` and expectation bounds (`polygons.tex:968–979`) -/

private theorem prob_not_eq_one_sub {ι : Type*} [Fintype ι] {μ : Finset ι → ℝ}
    (hμ : IsProbMeasure μ) (Q : Finset ι → Prop) :
    prob μ (fun T => ¬ Q T) = 1 - prob μ Q := by
  have hadd : prob μ (fun T => ¬ Q T) + prob μ Q = 1 := by
    unfold prob
    rw [← sum_add_distrib, ← hμ.2]
    refine sum_congr rfl fun T _ => ?_
    by_cases h : Q T <;> simp [h]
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

private theorem expect_ite_const {ι : Type*} [Fintype ι] (μ : Finset ι → ℝ)
    (Q : Finset ι → Prop) [DecidablePred Q] (c : ℝ) :
    expect μ (fun T => if Q T then c else 0) = c * prob μ Q := by
  unfold expect prob
  rw [mul_sum]
  refine sum_congr rfl fun T _ => ?_
  by_cases h : Q T <;> simp [h, mul_comm]

theorem prob_isBadCut_nonatom_le {μ : Finset (Sym2 V) → ℝ}
    (hdist : IsSpanningTreeDist P.E μ) (hmarg : HasMarginals μ P.E P.x)
    {S : Finset V} (hSC : S ∈ poly.C) :
    prob μ (poly.isBadCut S) ≤ 22 * η := by
  have hη0 := poly.η_nonneg
  have hm := poly.four_le_m
  by_cases hLm : poly.IsLeftmostCut S
  · have h430 := poly.lemma_4_30_leftmost hdist hmarg hLm
    have hsub : ∀ T, poly.isBadCut S T → ¬ poly.IsHappyCut S T := by
      intro T hT
      rcases hT with ⟨_, hnh⟩ | ⟨hnl, _, _⟩
      · exact hnh
      · exact absurd (Or.inl hLm) hnl
    have hle := prob_mono hdist.1 hsub
    rw [prob_not_eq_one_sub hdist.1] at hle
    linarith
  · by_cases hRm : poly.IsRightmostCut S
    · have h430 := poly.lemma_4_30_rightmost hdist hmarg hRm
      have hsub : ∀ T, poly.isBadCut S T → ¬ poly.IsHappyCut S T := by
        intro T hT
        rcases hT with ⟨_, hnh⟩ | ⟨_, hnr, _⟩
        · exact hnh
        · exact absurd (Or.inl hRm) hnr
      have hle := prob_mono hdist.1 hsub
      rw [prob_not_eq_one_sub hdist.1] at hle
      linarith
    · have hnotL : ¬ poly.IsLeftmost S := by
        rintro (h | rfl)
        · exact hLm h
        · exact poly.not_mem_C_of_eq_atom (le_refl 1) (by omega) hSC
      have hnotR : ¬ poly.IsRightmost S := by
        rintro (h | rfl)
        · exact hRm h
        · exact poly.not_mem_C_of_eq_atom (by omega) (by omega) hSC
      have h426 := poly.lemma_4_26 hdist hmarg hSC hLm hRm
      have hsub : ∀ T, poly.isBadCut S T → (cut P.E S ∩ T).card ≠ 2 := by
        intro T hT
        rcases hT with ⟨hLR, _⟩ | ⟨_, _, hodd⟩
        · exact hLR.elim (fun h => absurd h hnotL) (fun h => absurd h hnotR)
        · intro h2; rw [h2] at hodd; exact (by decide : ¬ Odd 2) hodd
      have hle := prob_mono hdist.1 hsub
      rw [prob_not_eq_one_sub hdist.1] at hle
      linarith

theorem prob_isBadCut_atom_le {μ : Finset (Sym2 V) → ℝ}
    (hdist : IsSpanningTreeDist P.E μ) (hmarg : HasMarginals μ P.E P.x)
    {S : Finset V} (hSA : S ∈ poly.relevantAtoms) :
    prob μ (poly.isBadCut S) ≤ 42 * η := by
  have hη0 := poly.η_nonneg
  have hm := poly.four_le_m
  rcases poly.mem_relevantAtoms.mp hSA with ⟨k, hk1, hkm, rfl, hZ⟩
  by_cases hk_eq1 : k = 1
  · subst hk_eq1
    have h430 := poly.lemma_4_30_leftmostAtom hdist hmarg hZ
    have hsub : ∀ T, poly.isBadCut (poly.atom 1) T → ¬ poly.IsHappyCut (poly.atom 1) T := by
      intro T hT
      rcases hT with ⟨_, hnh⟩ | ⟨hnl, _, _⟩
      · exact hnh
      · exact absurd (Or.inr rfl) hnl
    have hle := prob_mono hdist.1 hsub
    rw [prob_not_eq_one_sub hdist.1] at hle
    unfold leftmostAtom at h430
    linarith
  · by_cases hk_last : k = poly.m - 1
    · subst hk_last
      have h430 := poly.lemma_4_30_rightmostAtom hdist hmarg hZ
      have hsub : ∀ T, poly.isBadCut (poly.atom (poly.m - 1)) T →
          ¬ poly.IsHappyCut (poly.atom (poly.m - 1)) T := by
        intro T hT
        rcases hT with ⟨_, hnh⟩ | ⟨_, hnr, _⟩
        · exact hnh
        · exact absurd (Or.inr rfl) hnr
      have hle := prob_mono hdist.1 hsub
      rw [prob_not_eq_one_sub hdist.1] at hle
      unfold rightmostAtom at h430
      linarith
    · have hnotL : ¬ poly.IsLeftmost (poly.atom k) := by
        rintro (hLC | hEq)
        · exact poly.not_mem_C_of_eq_atom hk1 hkm hLC.1
        · obtain ⟨v, hv⟩ := poly.atom_nonempty hkm
          unfold leftmostAtom at hEq
          exact Finset.disjoint_left.mp (poly.atom_disjoint hkm (by omega) hk_eq1) hv (hEq ▸ hv)
      have hnotR : ¬ poly.IsRightmost (poly.atom k) := by
        rintro (hRC | hEq)
        · exact poly.not_mem_C_of_eq_atom hk1 hkm hRC.1
        · obtain ⟨v, hv⟩ := poly.atom_nonempty hkm
          unfold rightmostAtom at hEq
          exact Finset.disjoint_left.mp (poly.atom_disjoint hkm (by omega) hk_last) hv (hEq ▸ hv)
      have hrel : poly.atom k ∈ poly.relevantCuts := mem_union_right _ hSA
      have h427 := poly.lemma_4_27 hdist hmarg (by omega) (by omega) hrel
      have hsub : ∀ T, poly.isBadCut (poly.atom k) T → (cut P.E (poly.atom k) ∩ T).card ≠ 2 := by
        intro T hT
        rcases hT with ⟨hLR, _⟩ | ⟨_, _, hodd⟩
        · exact hLR.elim (fun h => absurd h hnotL) (fun h => absurd h hnotR)
        · intro h2; rw [h2] at hodd; exact (by decide : ¬ Odd 2) hodd
      have hle := prob_mono hdist.1 hsub
      rw [prob_not_eq_one_sub hdist.1] at hle
      linarith

/-- Per-slot charge for cut `S` at tree `T`: `2.05 β` if `S ∈ 𝒞`, `2.05 β / 2` if `S` is an atom,
when `isBadCut S T` holds, and `0` otherwise. -/
private noncomputable def slotCharge (β : ℝ) (S : Finset V) (T : Finset (Sym2 V)) : ℝ :=
  open Classical in
  if poly.isBadCut S T then
    if S ∈ poly.C then (205 / 100 : ℝ) * β else (205 / 200 : ℝ) * β
  else 0

private theorem slotCharge_nonneg {β : ℝ} (hβ : 0 ≤ β) (S : Finset V) (T : Finset (Sym2 V)) :
    0 ≤ poly.slotCharge β S T := by
  unfold slotCharge; split_ifs <;> linarith

/-- Pointwise decomposition of `sstarAtArc` across the `ℛ`- and `ℒ`-slots at arc `i`. -/
private theorem sstarAtArc_le_sum_slots {β : ℝ} (hβ : 0 ≤ β) (i : ℕ) (T : Finset (Sym2 V)) :
    poly.sstarAtArc β i T ≤
      (∑ S ∈ poly.cutsMappedR i, poly.slotCharge β S T) +
      (∑ S ∈ poly.cutsMappedL i, poly.slotCharge β S T) := by
  have hnnR : 0 ≤ ∑ S ∈ poly.cutsMappedR i, poly.slotCharge β S T :=
    sum_nonneg fun S _ => poly.slotCharge_nonneg hβ S T
  have hnnL : 0 ≤ ∑ S ∈ poly.cutsMappedL i, poly.slotCharge β S T :=
    sum_nonneg fun S _ => poly.slotCharge_nonneg hβ S T
  unfold sstarAtArc
  split_ifs with hF hI
  · rcases hF with ⟨S, (⟨hSC, hR | hL⟩ | ⟨hR, hL⟩), hbad⟩
    · have hval : poly.slotCharge β S T = (205 / 100 : ℝ) * β := by
        unfold slotCharge; simp only [hbad, hSC, ↓reduceIte]
      have h1 := single_le_sum (fun A _ => poly.slotCharge_nonneg hβ A T) hR
      linarith
    · have hval : poly.slotCharge β S T = (205 / 100 : ℝ) * β := by
        unfold slotCharge; simp only [hbad, hSC, ↓reduceIte]
      have h1 := single_le_sum (fun A _ => poly.slotCharge_nonneg hβ A T) hL
      linarith
    · have hnotC : S ∉ poly.C := poly.isDoublyMapped_not_mem_C ⟨hR, hL⟩
      have hval : poly.slotCharge β S T = (205 / 200 : ℝ) * β := by
        unfold slotCharge; simp only [hbad, hnotC, ↓reduceIte]
      have h1 := single_le_sum (fun A _ => poly.slotCharge_nonneg hβ A T) hR
      have h2 := single_le_sum (fun A _ => poly.slotCharge_nonneg hβ A T) hL
      linarith
  · rcases hI with ⟨S, hR | hL, hbad⟩
    · have hval : (205 / 200 : ℝ) * β ≤ poly.slotCharge β S T := by
        unfold slotCharge; simp only [hbad, ↓reduceIte]; split_ifs <;> linarith
      have h1 := single_le_sum (fun A _ => poly.slotCharge_nonneg hβ A T) hR
      linarith
    · have hval : (205 / 200 : ℝ) * β ≤ poly.slotCharge β S T := by
        unfold slotCharge; simp only [hbad, ↓reduceIte]; split_ifs <;> linarith
      have h1 := single_le_sum (fun A _ => poly.slotCharge_nonneg hβ A T) hL
      linarith
  · linarith

private theorem expect_slotCharge_le {μ : Finset (Sym2 V) → ℝ} {β : ℝ}
    (hdist : IsSpanningTreeDist P.E μ) (hmarg : HasMarginals μ P.E P.x) (hβ : 0 ≤ β)
    {S : Finset V} (hS : S ∈ poly.relevantCuts) :
    expect μ (fun T => poly.slotCharge β S T) ≤
      (if S ∈ poly.C then 22 else 21) * η * ((205 / 100 : ℝ) * β) := by
  classical
  have hη0 := poly.η_nonneg
  rw [poly.relevantCuts_eq_union, mem_union] at hS
  by_cases hSC : S ∈ poly.C
  · have heq : (fun T => poly.slotCharge β S T) =
        fun T => if poly.isBadCut S T then (205 / 100 : ℝ) * β else 0 := by
      funext T; unfold slotCharge; simp only [hSC, ↓reduceIte]
    rw [heq, expect_ite_const]
    simp only [hSC, ↓reduceIte]
    have hp := poly.prob_isBadCut_nonatom_le hdist hmarg hSC
    nlinarith
  · have hSA : S ∈ poly.relevantAtoms := hS.resolve_left hSC
    have heq : (fun T => poly.slotCharge β S T) =
        fun T => if poly.isBadCut S T then (205 / 200 : ℝ) * β else 0 := by
      funext T; unfold slotCharge; simp only [hSC, ↓reduceIte]
    rw [heq, expect_ite_const]
    simp only [hSC, ↓reduceIte]
    have hp := poly.prob_isBadCut_atom_le hdist hmarg hSA
    nlinarith

private theorem expect_slotCharge_le_22 {μ : Finset (Sym2 V) → ℝ} {β : ℝ}
    (hdist : IsSpanningTreeDist P.E μ) (hmarg : HasMarginals μ P.E P.x) (hβ : 0 ≤ β)
    {S : Finset V} (hS : S ∈ poly.relevantCuts) :
    expect μ (fun T => poly.slotCharge β S T) ≤ 22 * η * ((205 / 100 : ℝ) * β) := by
  have hη0 := poly.η_nonneg
  have h := poly.expect_slotCharge_le hdist hmarg hβ hS
  split_ifs at h <;> nlinarith

/-- Unified decomposition of `E[s*_{e_i*}]` in terms of the number `d` of doubly-mapped atoms at
arc `i` (`polygons.tex:968–979`):
`E[s*_{e_i*}] ≤ (42 d + 22 (4 - 2 d)) η · 2.05 β`. -/
private theorem expect_sstarAtArc_le_of_doublyMapped {μ : Finset (Sym2 V) → ℝ} {β : ℝ}
    (hdist : IsSpanningTreeDist P.E μ) (hmarg : HasMarginals μ P.E P.x) (hβ : 0 ≤ β)
    (i : ℕ) :
    expect μ (fun T => poly.sstarAtArc β i T) ≤
      (42 * ((poly.doublyMappedCuts i).card : ℝ) +
        22 * ((4 - 2 * (poly.doublyMappedCuts i).card : ℕ) : ℝ)) *
        η * ((205 / 100 : ℝ) * β) := by
  have hη0 := poly.η_nonneg
  set D := poly.doublyMappedCuts i
  set R₁ := poly.cutsMappedR i \ D
  set L₁ := poly.cutsMappedL i \ D
  have hDR : D ⊆ poly.cutsMappedR i := inter_subset_left
  have hDL : D ⊆ poly.cutsMappedL i := inter_subset_right
  have hcardR : (poly.cutsMappedR i).card ≤ 2 := poly.card_cutsMappedR_le_two i
  have hcardL : (poly.cutsMappedL i).card ≤ 2 := poly.card_cutsMappedL_le_two i
  have hcardD : D.card ≤ 2 := le_trans (card_le_card hDR) hcardR
  have hcardR1 : R₁.card = (poly.cutsMappedR i).card - D.card := card_sdiff_of_subset hDR
  have hcardL1 : L₁.card = (poly.cutsMappedL i).card - D.card := card_sdiff_of_subset hDL
  have hsum_pt : expect μ (fun T => poly.sstarAtArc β i T) ≤
      (∑ S ∈ poly.cutsMappedR i, expect μ (fun T => poly.slotCharge β S T)) +
      (∑ S ∈ poly.cutsMappedL i, expect μ (fun T => poly.slotCharge β S T)) := by
    have h1 : expect μ (fun T => poly.sstarAtArc β i T) ≤
        expect μ (fun T =>
          (∑ S ∈ poly.cutsMappedR i, poly.slotCharge β S T) +
          (∑ S ∈ poly.cutsMappedL i, poly.slotCharge β S T)) := by
      unfold expect
      refine sum_le_sum fun T _ => ?_
      exact mul_le_mul_of_nonneg_left (poly.sstarAtArc_le_sum_slots hβ i T) (hdist.1.1 T)
    have hlin : ∀ (F : Finset (Finset V)),
        expect μ (fun T => ∑ S ∈ F, poly.slotCharge β S T) =
          ∑ S ∈ F, expect μ (fun T => poly.slotCharge β S T) := fun F => by
      unfold expect
      simp_rw [mul_sum]
      exact sum_comm
    have hadd : expect μ (fun T =>
          (∑ S ∈ poly.cutsMappedR i, poly.slotCharge β S T) +
          (∑ S ∈ poly.cutsMappedL i, poly.slotCharge β S T)) =
        expect μ (fun T => ∑ S ∈ poly.cutsMappedR i, poly.slotCharge β S T) +
        expect μ (fun T => ∑ S ∈ poly.cutsMappedL i, poly.slotCharge β S T) := by
      unfold expect
      simp_rw [mul_add, sum_add_distrib]
    rw [hadd, hlin, hlin] at h1
    exact h1
  -- Split cutsMappedR i = D ⊔ R₁ and cutsMappedL i = D ⊔ L₁
  have hsplitR : ∑ S ∈ poly.cutsMappedR i, expect μ (fun T => poly.slotCharge β S T) =
      (∑ S ∈ D, expect μ (fun T => poly.slotCharge β S T)) +
      (∑ S ∈ R₁, expect μ (fun T => poly.slotCharge β S T)) := by
    rw [← sum_union disjoint_sdiff_self_right, union_sdiff_of_subset hDR]
  have hsplitL : ∑ S ∈ poly.cutsMappedL i, expect μ (fun T => poly.slotCharge β S T) =
      (∑ S ∈ D, expect μ (fun T => poly.slotCharge β S T)) +
      (∑ S ∈ L₁, expect μ (fun T => poly.slotCharge β S T)) := by
    rw [← sum_union disjoint_sdiff_self_right, union_sdiff_of_subset hDL]
  -- Bound each sum: D consists of atoms (≤ 21 η · 2.05 β per slot), R₁ and L₁ have ≤ 22 η · 2.05 β
  have hD_le : ∑ S ∈ D, expect μ (fun T => poly.slotCharge β S T) ≤
      (D.card : ℝ) * (21 * η * ((205 / 100 : ℝ) * β)) := by
    calc ∑ S ∈ D, expect μ (fun T => poly.slotCharge β S T)
        ≤ ∑ _S ∈ D, (21 * η * ((205 / 100 : ℝ) * β)) := by
          refine sum_le_sum fun S hSD => ?_
          have hdm : poly.IsDoublyMapped i S := mem_inter.mp hSD
          have hnotC := poly.isDoublyMapped_not_mem_C hdm
          have hrel := poly.rightRelevantCuts_subset_relevantCuts (mem_filter.mp hdm.1).1
          have h := poly.expect_slotCharge_le hdist hmarg hβ hrel
          simpa only [hnotC, ↓reduceIte] using h
      _ = (D.card : ℝ) * (21 * η * ((205 / 100 : ℝ) * β)) := by simp
  have hR1_le : ∑ S ∈ R₁, expect μ (fun T => poly.slotCharge β S T) ≤
      (R₁.card : ℝ) * (22 * η * ((205 / 100 : ℝ) * β)) := by
    calc ∑ S ∈ R₁, expect μ (fun T => poly.slotCharge β S T)
        ≤ ∑ _S ∈ R₁, (22 * η * ((205 / 100 : ℝ) * β)) := by
          refine sum_le_sum fun S hSR => ?_
          have hrel := poly.rightRelevantCuts_subset_relevantCuts
            (mem_filter.mp (sdiff_subset hSR)).1
          exact poly.expect_slotCharge_le_22 hdist hmarg hβ hrel
      _ = (R₁.card : ℝ) * (22 * η * ((205 / 100 : ℝ) * β)) := by simp
  have hL1_le : ∑ S ∈ L₁, expect μ (fun T => poly.slotCharge β S T) ≤
      (L₁.card : ℝ) * (22 * η * ((205 / 100 : ℝ) * β)) := by
    calc ∑ S ∈ L₁, expect μ (fun T => poly.slotCharge β S T)
        ≤ ∑ _S ∈ L₁, (22 * η * ((205 / 100 : ℝ) * β)) := by
          refine sum_le_sum fun S hSL => ?_
          have hrel := poly.leftRelevantCuts_subset_relevantCuts
            (mem_filter.mp (sdiff_subset hSL)).1
          exact poly.expect_slotCharge_le_22 hdist hmarg hβ hrel
      _ = (L₁.card : ℝ) * (22 * η * ((205 / 100 : ℝ) * β)) := by simp
  have hRL_card : (R₁.card : ℝ) + (L₁.card : ℝ) ≤ ((4 - 2 * D.card : ℕ) : ℝ) := by
    have hnat : R₁.card + L₁.card ≤ 4 - 2 * D.card := by omega
    exact_mod_cast hnat
  have h22_nn : 0 ≤ 22 * η * ((205 / 100 : ℝ) * β) := by nlinarith
  have hRL_mul : ((R₁.card : ℝ) + (L₁.card : ℝ)) * (22 * η * ((205 / 100 : ℝ) * β)) ≤
      ((4 - 2 * D.card : ℕ) : ℝ) * (22 * η * ((205 / 100 : ℝ) * β)) :=
    mul_le_mul_of_nonneg_right hRL_card h22_nn
  rw [hsplitR, hsplitL] at hsum_pt
  nlinarith

/-- Expectation bound of `polygons.tex:971`: if exactly one atom is doubly-mapped to `e_i*`,
`E[s*_{e_i*}] ≤ 177 η β`. -/
theorem expect_sstarAtArc_le_177_of_one_doublyMapped {μ : Finset (Sym2 V) → ℝ} {β : ℝ}
    (hdist : IsSpanningTreeDist P.E μ) (hmarg : HasMarginals μ P.E P.x) (hβ : 0 ≤ β)
    {i : ℕ} (hd : (poly.doublyMappedCuts i).card = 1) :
    expect μ (fun T => poly.sstarAtArc β i T) ≤ 177 * η * β := by
  have hη0 := poly.η_nonneg
  have h := poly.expect_sstarAtArc_le_of_doublyMapped hdist hmarg hβ i
  rw [hd] at h
  norm_num at h
  nlinarith

/-- Expectation bound of `polygons.tex:973`: if two atoms are doubly-mapped to `e_i*`,
`E[s*_{e_i*}] ≤ 173 η β`. -/
theorem expect_sstarAtArc_le_173_of_two_doublyMapped {μ : Finset (Sym2 V) → ℝ} {β : ℝ}
    (hdist : IsSpanningTreeDist P.E μ) (hmarg : HasMarginals μ P.E P.x) (hβ : 0 ≤ β)
    {i : ℕ} (hd : (poly.doublyMappedCuts i).card = 2) :
    expect μ (fun T => poly.sstarAtArc β i T) ≤ 173 * η * β := by
  have hη0 := poly.η_nonneg
  have h := poly.expect_sstarAtArc_le_of_doublyMapped hdist hmarg hβ i
  rw [hd] at h
  norm_num at h
  nlinarith

/-- Expectation bound of `polygons.tex:978`: if no atom is doubly-mapped to `e_i*`,
`E[s*_{e_i*}] ≤ 181 η β`. -/
theorem expect_sstarAtArc_le_181_of_zero_doublyMapped {μ : Finset (Sym2 V) → ℝ} {β : ℝ}
    (hdist : IsSpanningTreeDist P.E μ) (hmarg : HasMarginals μ P.E P.x) (hβ : 0 ≤ β)
    {i : ℕ} (hd : (poly.doublyMappedCuts i).card = 0) :
    expect μ (fun T => poly.sstarAtArc β i T) ≤ 181 * η * β := by
  have hη0 := poly.η_nonneg
  have h := poly.expect_sstarAtArc_le_of_doublyMapped hdist hmarg hβ i
  rw [hd] at h
  norm_num at h
  nlinarith

/-- Overall expectation bound for every interior `OPT` edge (`polygons.tex:968–979`):
`E[s*_{e_i*}] ≤ 181 η β`. -/
theorem expect_sstarAtArc_le {μ : Finset (Sym2 V) → ℝ} {β : ℝ}
    (hdist : IsSpanningTreeDist P.E μ) (hmarg : HasMarginals μ P.E P.x) (hβ : 0 ≤ β)
    (i : ℕ) :
    expect μ (fun T => poly.sstarAtArc β i T) ≤ 181 * η * β := by
  have hη0 := poly.η_nonneg
  have hle2 : (poly.doublyMappedCuts i).card ≤ 2 :=
    le_trans (card_le_card inter_subset_left) (poly.card_cutsMappedR_le_two i)
  have hcases : (poly.doublyMappedCuts i).card = 0 ∨
      (poly.doublyMappedCuts i).card = 1 ∨ (poly.doublyMappedCuts i).card = 2 := by omega
  rcases hcases with h0 | h1 | h2
  · exact poly.expect_sstarAtArc_le_181_of_zero_doublyMapped hdist hmarg hβ h0
  · linarith [poly.expect_sstarAtArc_le_177_of_one_doublyMapped hdist hmarg hβ h1,
      mul_nonneg hη0 hβ]
  · linarith [poly.expect_sstarAtArc_le_173_of_two_doublyMapped hdist hmarg hβ h2,
      mul_nonneg hη0 hβ]

theorem expect_sstar_interior_le {μ : Finset (Sym2 V) → ℝ} {β : ℝ}
    (hdist : IsSpanningTreeDist P.E μ) (hmarg : HasMarginals μ P.E P.x) (hβ : 0 ≤ β)
    {e : Sym2 V} (he : e ∈ poly.interiorOptEdges) :
    expect μ (fun T => poly.sstar β T e) ≤ 181 * η * β := by
  rcases mem_image.mp he with ⟨i, hi, rfl⟩
  have hi' := mem_Ico.mp hi
  have heq : (fun T => poly.sstar β T (poly.arcOptEdge i)) = fun T => poly.sstarAtArc β i T :=
    funext fun T => poly.sstar_arcOptEdge β T hi'.1 hi'.2
  rw [heq]
  exact poly.expect_sstarAtArc_le hdist hmarg hβ i

theorem expect_sstar_not_interior (μ : Finset (Sym2 V) → ℝ) (β : ℝ)
    {e : Sym2 V} (he : e ∉ poly.interiorOptEdges) :
    expect μ (fun T => poly.sstar β T e) = 0 := by
  unfold expect
  refine sum_eq_zero fun T _ => ?_
  dsimp only
  rw [poly.sstar_eq_zero_of_not_mem_interior β T he, mul_zero]

end -- public section

end Polygon

public section

/-- **Theorem 4.24** (`thm:crossed-one-side`, Section 4.4, `polygons.tex:799–812, 939–979`):
for a polygon `poly : Polygon P η` with `η < 1 / 100`, an arbitrary spanning tree distribution `μ`
with marginals `x`, and `β > 0`, the random vector `poly.sstar β` on `E*` rescues every odd cut
`S ∈ 𝒞'` (under `IsLeftHappy` when `S` is leftmost and `IsRightHappy` when `S` is rightmost)
against any `s ≥ -β x`, and satisfies `E[s*_{e*}] ≤ 181 η β` on `poly.interiorOptEdges` and
`E[s*_{e*}] = 0` on all other `OPT` edges.

Departure from the paper: see the docstring of `Theorem_4_24_Statement`. We add the omitted
hypothesis `η < 1 / 100`, and state bullet 1 in the left-happy / right-happy form proved in
`polygons.tex:965–966`. See `corrections/paper.md`, "Theorem 4.24, the hypothesis `η < 1/100`" and
"Theorem 4.24, left-happy and right-happy cuts". -/
theorem theorem_4_24 : Theorem_4_24_Statement := by
  intro V _ _ P η β poly μ hdist hmarg hη hβ
  refine ⟨poly.sstar β, ?_, ?_, ?_, ?_⟩
  · intro T _ e _
    exact poly.sstar_nonneg (le_of_lt hβ) T e
  · intro T _ s hs S hS hodd hL hR
    exact poly.sstar_rescue hη hβ T s hs hS hodd hL hR
  · intro e he
    exact poly.expect_sstar_interior_le hdist hmarg (le_of_lt hβ) he
  · intro e he
    exact poly.expect_sstar_not_interior μ β (mem_sdiff.mp he).2

end -- public section

end MetricTSP
