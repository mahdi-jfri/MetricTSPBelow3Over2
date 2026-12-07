module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Kempe, Sixie Yu, Yevgeniy
   Vorobeychik, "Inducing Equilibria in Networked Public Goods Games through Network Structure
   Modification", arXiv:2002.10627, https://arxiv.org/abs/2002.10627. Original paper copyright
   (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2002_10627.Blossom.Invariant

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith

/-!
# Dual Updates and Odd-Set Infeasibility for Edmonds' Blossom Algorithm

This module proves:

* `HasStructuralMove`: predicate capturing existence of a zero-dual Inner blossom or an
  inter-surface tight Outer–Outer / Outer–Free edge.
* `infeasible_of_computeDelta_none`: when `computeDelta = none`, every Inner surface blossom is a
  singleton and the Outer surface blossoms form a Tutte–Berge odd-set obstruction (`|U| < |I|`),
  ruling out any perfect matching.
* `blossomInv_doDualUpdate`: when no structural move is available and `computeDelta = some d`,
  `d ≥ 1`, `doDualUpdate` preserves `BlossomRunningInv`, and creates a structural move.
-/

public section

namespace Papers.arxiv_2002_10627

/-! ### Infeasibility Certificate When `computeDelta = none` -/

/-- Structural moves checked before invoking `computeDelta` in `blossomStep`. -/
@[expose] def HasStructuralMove (inst : MinWeightPMInst) (s : BlossomState) : Prop :=
  let n := inst.cost.length
  (∃ k : Fin n, s.label.getD (n + k.1) 0 = 2 ∧
    ∃ r : BlossomRec, s.blossoms.getD k.1 none = some r ∧ r.z = 0) ∨
  (∃ u v : Fin n,
    let bu := s.surface.getD u.1 u.1
    let bv := s.surface.getD v.1 v.1
    s.label.getD bu 0 = 1 ∧ (s.label.getD bv 0 = 1 ∨ s.label.getD bv 0 = 0) ∧
    bu ≠ bv ∧ isTightEdge inst.cost s.y u.1 v.1 = true)

/-- When `computeDelta inst.cost s = none` in a running state, every Inner surface blossom is a
singleton, every neighbor of every Outer blossom outside itself is Inner, and `|U| < |I|`;
by `not_hasPerfectMatching_of_odd_obstruction`, `inst` has no perfect matching. -/
theorem infeasible_of_computeDelta_none {inst : MinWeightPMInst} {s : BlossomState}
    (hrun : BlossomRunningInv inst s) (hnone : computeDelta inst.cost s = none) :
    ¬ HasPerfectMatchingOfCostLe inst := by
  classical
  set n := inst.cost.length
  obtain ⟨_, _, _, ⟨vExp, hvExp⟩, hrec, hlam, _, ⟨hlabB, ⟨depth, hdepth⟩⟩⟩ := hrun
  have hAllNone : ∀ x ∈ deltaCandidates inst.cost s, x = none :=
    (optMinList_eq_none_iff _).mp hnone
  have hNoInnerBlossom : ∀ k : Fin n, s.label.getD (n + k.1) 0 = 2 →
      s.blossoms.getD k.1 none = none := by
    intro k hlb
    cases hk : s.blossoms.getD k.1 none with
    | none => rfl
    | some r =>
      exfalso
      have hmem : some (halfNonneg r.z) ∈ deltaCandidates inst.cost s := by
        simp only [deltaCandidates_eq]
        apply List.mem_append_right
        rw [List.mem_map]
        refine ⟨k.1, List.mem_range.mpr k.isLt, ?_⟩
        rw [ite_eq_left_of_eq_true _ _ (eq_true hlb), hk]
      have := hAllNone _ hmem
      cases this
  let U : Finset (Fin n) := Finset.univ.filter fun v ↦
    s.label.getD (s.surface.getD v.1 v.1) 0 = 2
  let I : Finset (Fin (2 * n)) := Finset.univ.filter fun b ↦
    IsSurfaceBlossom n s b.1 ∧ s.label.getD b.1 0 = 1
  have hU_sing : ∀ u ∈ U, s.surface.getD u.1 u.1 = u.1 := by
    intro u hu
    have hlb : s.label.getD (s.surface.getD u.1 u.1) 0 = 2 := (Finset.mem_filter.mp hu).2
    have hact := (hlam.2.2 u).1
    rcases hact with hlt | ⟨hge, hlt2, hsome⟩
    · exact ((mem_blossomVertSet_of_lt hlt u).mp (hlam.2.2 u).2.1).symm
    · exfalso
      have hklt : s.surface.getD u.1 u.1 - n < n := by omega
      have hnoneK := hNoInnerBlossom ⟨s.surface.getD u.1 u.1 - n, hklt⟩ (by
        have heq : n + (s.surface.getD u.1 u.1 - n) = s.surface.getD u.1 u.1 := by omega
        rw [heq]; exact hlb)
      rw [hnoneK] at hsome; cases hsome
  refine not_hasPerfectMatching_of_odd_obstruction inst U I
    (fun b ↦ blossomVertSet n s.blossoms b.1) ?_ ?_ ?_ ?_
  · intro b hb
    have hbSurf := (Finset.mem_filter.mp hb).2.1
    rcases isActiveBlossom_of_surface hlam hbSurf with hlt | ⟨hge, hlt2, hsome⟩
    · rw [blossomVertSet_singleton hlt]; exact ⟨0, by simp⟩
    · obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp hsome
      rw [blossomVertSet_of_some hge hr]
      exact (hrec ⟨b.1 - n, by omega⟩ r hr).2.2.2.1
  · intro b1 hb1 b2 hb2 hne
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    obtain ⟨v1, hv1s⟩ := (Finset.mem_filter.mp hb1).2.1
    obtain ⟨v2, hv2s⟩ := (Finset.mem_filter.mp hb2).2.1
    have h1 := (hlam.2.2 v1).2.2.2 v (hv1s.symm ▸ hv1)
    have h2 := (hlam.2.2 v2).2.2.2 v (hv2s.symm ▸ hv2)
    exact hne (Fin.ext (by rw [← hv1s, ← h1, h2, hv2s]))
  · intro b hb u huB v hadj
    obtain ⟨hbSurf, hlb⟩ := (Finset.mem_filter.mp hb).2
    obtain ⟨v0, hv0⟩ := hbSurf
    have hsu : s.surface.getD u.1 u.1 = b.1 := by
      have := (hlam.2.2 v0).2.2.2 u (hv0.symm ▸ huB); rw [this, hv0]
    by_cases hsame : s.surface.getD v.1 v.1 = b.1
    · left; exact hsame ▸ (hlam.2.2 v).2.1
    · right
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ v, ?_⟩
      have hbvLt : s.surface.getD v.1 v.1 < 2 * n := lt_two_mul_of_isActiveBlossom (hlam.2.2 v).1
      have hle2 := (hlabB _ hbvLt).1
      obtain ⟨sl, hsl⟩ : ∃ sl, edgeSlack inst.cost s.y u.1 v.1 = some sl :=
        ⟨_, (edgeSlack_eq_some_iff inst s.y u v _).mpr ⟨hadj, rfl⟩⟩
      have hne' : b.1 ≠ s.surface.getD v.1 v.1 := fun h ↦ hsame h.symm
      have hnot1 : s.label.getD (s.surface.getD v.1 v.1) 0 ≠ 1 := by
        intro hl1
        have hmem : some (halfNonneg sl) ∈ deltaCandidates inst.cost s := by
          simp only [deltaCandidates_eq]
          apply List.mem_append_left
          rw [List.mem_flatMap]
          refine ⟨u.1, List.mem_range.mpr u.isLt, ?_⟩
          rw [hsu, ite_eq_left_of_eq_true _ _ (eq_true hlb), List.mem_map]
          refine ⟨v.1, List.mem_range.mpr v.isLt, ?_⟩
          rw [ite_eq_right_of_eq_false _ _ (eq_false hne'), hsl]
          dsimp only; rw [ite_eq_left_of_eq_true _ _ (eq_true hl1)]
        have := hAllNone _ hmem; cases this
      have hnot0 : s.label.getD (s.surface.getD v.1 v.1) 0 ≠ 0 := by
        intro hl0
        have hmem : some sl ∈ deltaCandidates inst.cost s := by
          simp only [deltaCandidates_eq]
          apply List.mem_append_left
          rw [List.mem_flatMap]
          refine ⟨u.1, List.mem_range.mpr u.isLt, ?_⟩
          rw [hsu, ite_eq_left_of_eq_true _ _ (eq_true hlb), List.mem_map]
          refine ⟨v.1, List.mem_range.mpr v.isLt, ?_⟩
          rw [ite_eq_right_of_eq_false _ _ (eq_false hne'), hsl]
          dsimp only
          rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega)),
            ite_eq_left_of_eq_true _ _ (eq_true hl0)]
        have := hAllNone _ hmem; cases this
      omega
  · have hU_child : ∀ u ∈ U, ∃ bm : Fin (2 * n), bm ∈ I ∧
        ∃ m : Fin n, s.parentEdge.getD bm.1 none = some (u.1, m.1) := by
      intro u hu
      have hsu := hU_sing u hu
      have huSurf : IsSurfaceBlossom n s u.1 := ⟨u, hsu⟩
      have hlu : s.label.getD u.1 0 = 2 := by rw [← hsu]; exact (Finset.mem_filter.mp hu).2
      have hbaseU : blossomBase n s.blossoms u.1 = u.1 := by simp [blossomBase_eq, u.isLt]
      obtain ⟨_, ⟨m, _, _, hlbm, _, hpe⟩⟩ := (hdepth u.1 huSurf).2.2.2.2 hlu
      rw [hbaseU] at hpe
      have hbmLt : s.surface.getD m.1 m.1 < 2 * n := lt_two_mul_of_isActiveBlossom (hlam.2.2 m).1
      refine ⟨⟨s.surface.getD m.1 m.1, hbmLt⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨m, rfl⟩, hlbm⟩, m, hpe⟩
    set bExp := s.surface.getD vExp.1 vExp.1
    have hbExpLt : bExp < 2 * n := lt_two_mul_of_isActiveBlossom (hlam.2.2 vExp).1
    have hbExpSurf : IsSurfaceBlossom n s bExp := ⟨vExp, rfl⟩
    have hvExpBase : vExp.1 = blossomBase n s.blossoms bExp := by
      rcases (hlam.2.2 vExp).1 with hlt | ⟨hge, _, hsome⟩
      · have heq := (mem_blossomVertSet_of_lt hlt vExp).mp (hlam.2.2 vExp).2.1
        simp only [blossomBase_eq]; rw [ite_eq_left_of_eq_true _ _ (eq_true hlt)]; exact heq
      · obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp hsome
        have hvr := hrec ⟨bExp - n, by omega⟩ r hr
        have hvR : vExp ∈ blossomVertFinset n r :=
          (blossomVertSet_of_some hge hr) ▸ (hlam.2.2 vExp).2.1
        have hbaseEq : blossomBase n s.blossoms bExp = r.base := by
          simp only [blossomBase_eq]; rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega)), hr]
        rw [hbaseEq]
        by_contra hne
        obtain ⟨w, _, hmw⟩ := hvr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 vExp hvR hne
        rw [hvExp] at hmw; cases hmw
    have hExpNone : s.mate.getD (blossomBase n s.blossoms bExp) none = none := by
      rw [← hvExpBase]; exact hvExp
    obtain ⟨hlExp, hpeExp, _, _⟩ := (hdepth bExp hbExpSurf).2.1 hExpNone
    have hbExpMem : (⟨bExp, hbExpLt⟩ : Fin (2 * n)) ∈ I :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbExpSurf, hlExp⟩
    have hleErase : U.card ≤ (I.erase ⟨bExp, hbExpLt⟩).card := by
      refine Finset.card_le_card_of_injOn
        (fun u ↦ if hu : u ∈ U then (hU_child u hu).choose else ⟨bExp, hbExpLt⟩) ?_ ?_
      · intro u hu
        simp only [Finset.mem_coe] at hu ⊢
        simp only [hu, ↓reduceDIte, Finset.mem_erase]
        refine ⟨?_, (hU_child u hu).choose_spec.1⟩
        intro heq
        obtain ⟨m, hpe⟩ := (hU_child u hu).choose_spec.2
        rw [heq, hpeExp] at hpe; cases hpe
      · intro u1 hu1 u2 hu2 heq
        simp only [Finset.mem_coe] at hu1 hu2
        simp only [hu1, hu2, ↓reduceDIte] at heq
        obtain ⟨m1, hpe1⟩ := (hU_child u1 hu1).choose_spec.2
        obtain ⟨m2, hpe2⟩ := (hU_child u2 hu2).choose_spec.2
        rw [heq] at hpe1
        rw [hpe1] at hpe2
        injection hpe2 with hp
        exact Fin.ext (congrArg Prod.fst hp)
    have hcardErase := Finset.card_erase_add_one hbExpMem
    omega

/-! ### Preservation of `BlossomRunningInv` under `doDualUpdate` -/

/-- When no structural move is available and `computeDelta inst.cost s = some d`, we have `d ≥ 1`,
`doDualUpdate` preserves `BlossomRunningInv`, and the resulting state has a structural move. -/
theorem blossomInv_doDualUpdate {inst : MinWeightPMInst} {s : BlossomState} {d : ℤ}
    (hrun : BlossomRunningInv inst s)
    (hnoMove : ¬ HasStructuralMove inst s)
    (hdel : computeDelta inst.cost s = some d) :
    1 ≤ d ∧
    BlossomRunningInv inst (doDualUpdate inst.cost.length s d) ∧
    HasStructuralMove inst (doDualUpdate inst.cost.length s d) := by
  let n := inst.cost.length
  obtain ⟨hnEven, hlen, hmValid, hexV, hrec, hlam,
    ⟨hdual, htightM, hsamePar, ⟨pPar, hpar⟩⟩, ⟨hlabB, ⟨depth, hdepth⟩⟩⟩ := hrun
  obtain ⟨hdMem, hdMin⟩ := (optMinList_eq_some_iff _ d).mp hdel
  set s' := doDualUpdate n s d
  have hs'Mate : s'.mate = s.mate := rfl
  have hs'Surf : s'.surface = s.surface := rfl
  have hs'Lbl : s'.label = s.label := rfl
  have hs'Pe : s'.parentEdge = s.parentEdge := rfl
  have hs'Rt : s'.root = s.root := rfl
  have hblGet : ∀ k < n, s'.blossoms.getD k none =
      match s.blossoms.getD k none with
      | none => none
      | some r =>
        let lb := s.label.getD (n + k) 0
        if lb = 1 then some { r with z := r.z + 2 * d }
        else if lb = 2 then some { r with z := r.z - 2 * d }
        else some r := fun k hk ↦ by
    unfold s'; simp only [doDualUpdate_eq]; exact list_getD_range_map _ _ _ hk
  have hyGet : ∀ v < n, s'.y.getD v 0 =
      let lb := s.label.getD (s.surface.getD v v) 0
      if lb = 1 then s.y.getD v 0 + d
      else if lb = 2 then s.y.getD v 0 - d
      else s.y.getD v 0 := fun v hv ↦ by
    unfold s'; simp only [doDualUpdate_eq]; exact list_getD_range_map _ _ _ hv
  have hvertsEq : ∀ b v, blossomVerts n s'.blossoms b v = blossomVerts n s.blossoms b v := by
    intro b v
    simp only [blossomVerts_eq]
    split_ifs with hlt
    · rfl
    · by_cases hbn : b - n < n
      · rw [hblGet (b - n) hbn]
        cases s.blossoms.getD (b - n) none with
        | none => rfl
        | some r => dsimp only; split_ifs <;> rfl
      · have h1 : s'.blossoms.getD (b - n) none = none :=
          List.getD_eq_default _ _ (by simp [s', doDualUpdate_eq]; omega)
        have h2 : s.blossoms.getD (b - n) none = none :=
          List.getD_eq_default _ _ (by rw [hlen.2.2.1]; omega)
        rw [h1, h2]
  have hvertSetEq : ∀ b, blossomVertSet n s'.blossoms b = blossomVertSet n s.blossoms b :=
    fun b ↦ by
    ext v; simp [blossomVertSet_eq, hvertsEq]
  have hbaseEq : ∀ b, blossomBase n s'.blossoms b = blossomBase n s.blossoms b := by
    intro b
    simp only [blossomBase_eq]
    split_ifs with hlt
    · rfl
    · by_cases hbn : b - n < n
      · rw [hblGet (b - n) hbn]
        cases s.blossoms.getD (b - n) none with
        | none => rfl
        | some r => dsimp only; split_ifs <;> rfl
      · have h1 : s'.blossoms.getD (b - n) none = none :=
          List.getD_eq_default _ _ (by simp [s', doDualUpdate_eq]; omega)
        have h2 : s.blossoms.getD (b - n) none = none :=
          List.getD_eq_default _ _ (by rw [hlen.2.2.1]; omega)
        rw [h1, h2]
  have hactEq : ∀ b, IsActiveBlossom n s'.blossoms b ↔ IsActiveBlossom n s.blossoms b := by
    intro b
    simp only [isActiveBlossom_iff]
    refine or_congr_right (and_congr_right fun hge ↦ and_congr_right fun hlt2 ↦ ?_)
    rw [hblGet (b - n) (by omega)]
    cases s.blossoms.getD (b - n) none with
    | none => simp
    | some r => dsimp only; split_ifs <;> simp
  -- 1. Prove `1 ≤ d`:
  have hcandPos : ∀ v : ℤ, some v ∈ deltaCandidates inst.cost s → 1 ≤ v := by
    intro val hval
    simp only [deltaCandidates_eq] at hval
    rcases List.mem_append.mp hval with h12 | h3
    · obtain ⟨u, hu, h12'⟩ := List.mem_flatMap.mp h12
      have hult : u < n := List.mem_range.mp hu
      split_ifs at h12' with hlbu
      · obtain ⟨v, hv, hvEq⟩ := List.mem_map.mp h12'
        have hvlt : v < n := List.mem_range.mp hv
        by_cases hsame : s.surface.getD u u = s.surface.getD v v
        · rw [ite_eq_left_of_eq_true _ _ (eq_true hsame)] at hvEq; cases hvEq
        · rw [ite_eq_right_of_eq_false _ _ (eq_false hsame)] at hvEq
          cases hsl : edgeSlack inst.cost s.y u v with
          | none => rw [hsl] at hvEq; cases hvEq
          | some sl =>
            rw [hsl] at hvEq
            obtain ⟨hadj, hslEq⟩ := (edgeSlack_eq_some_iff inst s.y ⟨u, hult⟩ ⟨v, hvlt⟩ sl).mp hsl
            have hbi0 := blossomInternalSum_eq_zero_of_surface_ne hlam
              (u := ⟨u, hult⟩) (v := ⟨v, hvlt⟩) hsame
            have hfeas := hdual.2 ⟨u, hult⟩ ⟨v, hvlt⟩ hadj
            rw [hbi0, sub_zero] at hfeas
            have hslNonneg : 0 ≤ sl := by omega
            have hslNe0 : sl ≠ 0 := by
              intro h0
              have htightUV : isTightEdge inst.cost s.y u v = true := by
                simp only [isTightEdge_eq]; rw [hsl, h0]; rfl
              split_ifs at hvEq with hlbv1 hlbv0
              · exact hnoMove (Or.inr ⟨⟨u, hult⟩, ⟨v, hvlt⟩, hlbu, Or.inl hlbv1, hsame, htightUV⟩)
              · exact hnoMove (Or.inr ⟨⟨u, hult⟩, ⟨v, hvlt⟩, hlbu, Or.inr hlbv0, hsame, htightUV⟩)
            split_ifs at hvEq with hlbv1 hlbv0
            · injection hvEq with hveq; subst hveq
              have hpu := hpar ⟨u, hult⟩ (Or.inl hlbu)
              have hpv := hpar ⟨v, hvlt⟩ (Or.inl hlbv1)
              have hslEven : 2 ∣ sl := by
                obtain ⟨a, ha⟩ := hpu; obtain ⟨b, hb⟩ := hpv
                refine ⟨(pmEdgeWeight inst s(⟨u, hult⟩, ⟨v, hvlt⟩) : ℤ) - pPar - a - b, ?_⟩
                omega
              have h2 := two_mul_halfNonneg hslNonneg hslEven
              omega
            · injection hvEq with hveq; subst hveq; omega
      · cases h12'
    · obtain ⟨k, hk, hkEq⟩ := List.mem_map.mp h3
      have hklt : k < n := List.mem_range.mp hk
      by_cases hlbk : s.label.getD (n + k) 0 = 2
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hlbk)] at hkEq
        cases hget : s.blossoms.getD k none with
        | none => rw [hget] at hkEq; cases hkEq
        | some r =>
          rw [hget] at hkEq; injection hkEq with hveq; subst hveq
          have hvr := hrec ⟨k, hklt⟩ r hget
          have hzne : r.z ≠ 0 := fun h0 ↦ hnoMove (Or.inl ⟨⟨k, hklt⟩, hlbk, r, hget, h0⟩)
          have hrz0 := hvr.1
          have h2 := two_mul_halfNonneg hrz0 hvr.2.1
          omega
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hlbk)] at hkEq; cases hkEq
  have hdPos : 1 ≤ d := hcandPos d hdMem
  -- 2. Invariance of slack inside any surface blossom (`u ≠ v`):
  have hslack_same : ∀ u v : Fin n, u ≠ v → s.surface.getD u.1 u.1 = s.surface.getD v.1 v.1 →
      s'.y.getD u.1 0 + s'.y.getD v.1 0 - blossomInternalSum n s'.blossoms u v =
        s.y.getD u.1 0 + s.y.getD v.1 0 - blossomInternalSum n s.blossoms u v := by
    intro u v hneUV hsame
    set b := s.surface.getD u.1 u.1
    have hbv : s.surface.getD v.1 v.1 = b := hsame.symm
    have hbn : ¬ b < n := by
      intro hlt
      have hu1 := (mem_blossomVertSet_of_lt hlt u).mp (hlam.2.2 u).2.1
      have hv1 := (mem_blossomVertSet_of_lt hlt v).mp (hbv ▸ (hlam.2.2 v).2.1)
      exact hneUV (Fin.ext (hu1.trans hv1.symm))
    have hbLt2 : b < 2 * n := lt_two_mul_of_isActiveBlossom (hlam.2.2 u).1
    have hdiff : blossomInternalSum n s'.blossoms u v - blossomInternalSum n s.blossoms u v =
        if s.label.getD b 0 = 1 then 2 * d
        else if s.label.getD b 0 = 2 then -(2 * d)
        else 0 := by
      simp only [blossomInternalSum_eq]
      rw [← Finset.sum_sub_distrib]
      have hterm : ∀ k : Fin n,
          (match s'.blossoms.getD k.1 none with
            | none => (0 : ℤ)
            | some r => if u ∈ blossomVertFinset n r ∧ v ∈ blossomVertFinset n r then r.z else 0) -
          (match s.blossoms.getD k.1 none with
            | none => (0 : ℤ)
            | some r => if u ∈ blossomVertFinset n r ∧ v ∈ blossomVertFinset n r then r.z else 0) =
          if n + k.1 = b then
            if s.label.getD b 0 = 1 then 2 * d
            else if s.label.getD b 0 = 2 then -(2 * d)
            else 0
          else 0 := by
        intro k
        rw [hblGet k.1 k.isLt]
        cases hk : s.blossoms.getD k.1 none with
        | none =>
          simp only [sub_self]
          by_cases heq : n + k.1 = b
          · exfalso
            have hact : IsActiveBlossom n s.blossoms b := (hlam.2.2 u).1
            rw [← heq] at hact
            rcases hact with hlt | ⟨_, _, hsome⟩
            · omega
            · have hkSub : n + k.1 - n = k.1 := by omega
              rw [hkSub, hk] at hsome; cases hsome
          · rw [ite_eq_right_of_eq_false _ _ (eq_false heq)]
        | some r =>
          dsimp only
          by_cases heq : n + k.1 = b
          · have hkSub : n + k.1 - n = k.1 := by omega
            have huR : u ∈ blossomVertFinset n r :=
              (blossomVertSet_of_some (Nat.le_add_right n k.1) (by rw [hkSub]; exact hk)) ▸
                (heq.symm ▸ (hlam.2.2 u).2.1)
            have hvR : v ∈ blossomVertFinset n r :=
              (blossomVertSet_of_some (Nat.le_add_right n k.1) (by rw [hkSub]; exact hk)) ▸
                (heq.symm ▸ (hbv ▸ (hlam.2.2 v).2.1))
            have hboth : u ∈ blossomVertFinset n r ∧ v ∈ blossomVertFinset n r := ⟨huR, hvR⟩
            rw [ite_eq_left_of_eq_true _ _ (eq_true heq), heq]
            by_cases h1 : s.label.getD b 0 = 1
            · rw [ite_eq_left_of_eq_true _ _ (eq_true h1),
                ite_eq_left_of_eq_true _ _ (eq_true h1)]
              dsimp only
              have hfin : blossomVertFinset n { r with z := r.z + 2 * d } =
                  blossomVertFinset n r := rfl
              rw [hfin, ite_eq_left_of_eq_true _ _ (eq_true hboth),
                ite_eq_left_of_eq_true _ _ (eq_true hboth)]
              omega
            · rw [ite_eq_right_of_eq_false _ _ (eq_false h1),
                ite_eq_right_of_eq_false _ _ (eq_false h1)]
              by_cases h2 : s.label.getD b 0 = 2
              · rw [ite_eq_left_of_eq_true _ _ (eq_true h2),
                  ite_eq_left_of_eq_true _ _ (eq_true h2)]
                dsimp only
                have hfin : blossomVertFinset n { r with z := r.z - 2 * d } =
                    blossomVertFinset n r := rfl
                rw [hfin, ite_eq_left_of_eq_true _ _ (eq_true hboth),
                  ite_eq_left_of_eq_true _ _ (eq_true hboth)]
                omega
              · rw [ite_eq_right_of_eq_false _ _ (eq_false h2),
                  ite_eq_right_of_eq_false _ _ (eq_false h2), sub_self]
          · by_cases hsurfK : IsSurfaceBlossom n s (n + k.1)
            · have hkSub : n + k.1 - n = k.1 := by omega
              have huNot : ¬ (u ∈ blossomVertFinset n r) := by
                intro huR
                obtain ⟨w, hw⟩ := hsurfK
                have huW := (blossomVertSet_of_some (Nat.le_add_right n k.1)
                  (by rw [hkSub]; exact hk)).symm ▸ huR
                have hsu' := (hlam.2.2 w).2.2.2 u (hw.symm ▸ huW)
                exact heq (by rw [← hw, ← hsu'])
              have hnotBoth : ¬ (u ∈ blossomVertFinset n r ∧ v ∈ blossomVertFinset n r) :=
                fun h ↦ huNot h.1
              rw [ite_eq_right_of_eq_false _ _ (eq_false heq)]
              by_cases h1 : s.label.getD (n + k.1) 0 = 1
              · rw [ite_eq_left_of_eq_true _ _ (eq_true h1)]; dsimp only
                have hfin : blossomVertFinset n { r with z :=
                  r.z + 2 * d } = blossomVertFinset n r := rfl
                rw [hfin, ite_eq_right_of_eq_false _ _ (eq_false hnotBoth),
                  ite_eq_right_of_eq_false _ _ (eq_false hnotBoth), sub_self]
              · rw [ite_eq_right_of_eq_false _ _ (eq_false h1)]
                by_cases h2 : s.label.getD (n + k.1) 0 = 2
                · rw [ite_eq_left_of_eq_true _ _ (eq_true h2)]; dsimp only
                  have hfin : blossomVertFinset n { r with z :=
                    r.z - 2 * d } = blossomVertFinset n r := rfl
                  rw [hfin, ite_eq_right_of_eq_false _ _ (eq_false hnotBoth),
                    ite_eq_right_of_eq_false _ _ (eq_false hnotBoth), sub_self]
                · rw [ite_eq_right_of_eq_false _ _ (eq_false h2), sub_self]
            · have hl0 : s.label.getD (n + k.1) 0 = 0 := (hlabB (n + k.1) (by omega)).2 hsurfK
              rw [ite_eq_right_of_eq_false _ _ (eq_false heq),
                ite_eq_right_of_eq_false _ _ (eq_false (by omega)),
                ite_eq_right_of_eq_false _ _ (eq_false (by omega)), sub_self]
      have hsum :
          (∑ k : Fin n,
            ((match s'.blossoms.getD k.1 none with
              | none => (0 : ℤ)
              | some r =>
                if u ∈ blossomVertFinset n r ∧ v ∈ blossomVertFinset n r then r.z else 0) -
             (match s.blossoms.getD k.1 none with
              | none => (0 : ℤ)
              | some r =>
                if u ∈ blossomVertFinset n r ∧ v ∈ blossomVertFinset n r then r.z else 0))) =
          ∑ k : Fin n,
            if n + k.1 = b then
              if s.label.getD b 0 = 1 then 2 * d
              else if s.label.getD b 0 = 2 then -(2 * d)
              else 0
            else 0 := Finset.sum_congr rfl fun k _ ↦ hterm k
      change (∑ k : Fin n,
        ((match s'.blossoms.getD k.1 none with
          | none => (0 : ℤ)
          | some r =>
            if u ∈ blossomVertFinset n r ∧ v ∈ blossomVertFinset n r then r.z else 0) -
         (match s.blossoms.getD k.1 none with
          | none => (0 : ℤ)
          | some r =>
            if u ∈ blossomVertFinset n r ∧ v ∈ blossomVertFinset n r then r.z else 0))) = _
      rw [hsum]
      rw [Finset.sum_eq_single ⟨b - n, by omega⟩]
      · have hbnEq : n + (b - n) = b := by omega
        simp [hbnEq]
      · intro k _ hne
        rw [ite_eq_right_of_eq_false _ _
          (eq_false (fun heq ↦ hne (Fin.ext (by dsimp only; omega))))]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hyGet u.1 u.isLt, hyGet v.1 v.isLt, hbv]
    dsimp only
    split_ifs at hdiff ⊢ <;> omega
  -- 3. Laminarity preserved:
  have hlam' : LaminarSurface n s' := by
    refine ⟨?_, ?_, ?_⟩
    · intro b1 b2 h1 h2
      rw [hactEq] at h1 h2
      simpa only [hvertSetEq] using hlam.1 b1 b2 h1 h2
    · intro b1 b2 h1 h2 heq
      rw [hactEq] at h1 h2
      rw [hvertSetEq, hvertSetEq] at heq
      exact hlam.2.1 b1 b2 h1 h2 heq
    · intro v
      have hv := hlam.2.2 v
      rw [hs'Surf]
      refine ⟨(hactEq _).mpr hv.1, (hvertSetEq _).symm ▸ hv.2.1, ?_, ?_⟩
      · intro b hb hvB
        rw [hactEq] at hb
        rw [hvertSetEq] at hvB
        rw [hvertSetEq, hvertSetEq]
        exact hv.2.2.1 b hb hvB
      · intro w hw
        rw [hvertSetEq] at hw
        exact hv.2.2.2 w hw
  -- 4. Inner blossom dual bound `2 * d ≤ r.z`:
  have hblZ' : ∀ k : Fin n, ∀ r : BlossomRec, s.blossoms.getD k.1 none = some r →
      (s.label.getD (n + k.1) 0 = 2 → 2 * d ≤ r.z) := by
    intro k r hr hlb
    have hmem : some (halfNonneg r.z) ∈ deltaCandidates inst.cost s := by
      simp only [deltaCandidates_eq]
      apply List.mem_append_right
      rw [List.mem_map]
      refine ⟨k.1, List.mem_range.mpr k.isLt, ?_⟩
      rw [ite_eq_left_of_eq_true _ _ (eq_true hlb), hr]
    have hle := hdMin (halfNonneg r.z) hmem
    have hvr := hrec k r hr
    have h2 := two_mul_halfNonneg hvr.1 hvr.2.1
    omega
  -- 5. Dual feasibility of `s'`:
  have hdual' : DualFeasible inst s'.y s'.blossoms := by
    constructor
    · intro k r' hr'
      rw [hblGet k.1 k.isLt] at hr'
      cases hk : s.blossoms.getD k.1 none with
      | none => rw [hk] at hr'; cases hr'
      | some r =>
        rw [hk] at hr'
        have hvr := hrec k r hk
        dsimp only at hr'
        split_ifs at hr' with h1 h2
        · injection hr' with hre; subst hre
          have hrz0 := hvr.1
          exact ⟨by dsimp only; omega, hvr.2.2.2.1⟩
        · injection hr' with hre; subst hre
          have h2le := hblZ' k r hk h2
          exact ⟨by dsimp only; omega, hvr.2.2.2.1⟩
        · injection hr' with hre; subst hre
          exact ⟨hvr.1, hvr.2.2.2.1⟩
    · intro u v hadj
      by_cases hsame : s.surface.getD u.1 u.1 = s.surface.getD v.1 v.1
      · rw [hslack_same u v hadj.ne hsame]
        exact hdual.2 u v hadj
      · have hbi0 : blossomInternalSum n s.blossoms u v = 0 :=
          blossomInternalSum_eq_zero_of_surface_ne hlam hsame
        have hbi0' : blossomInternalSum n s'.blossoms u v = 0 :=
          blossomInternalSum_eq_zero_of_surface_ne hlam' hsame
        have hfeas := hdual.2 u v hadj
        rw [hbi0, sub_zero] at hfeas
        rw [hbi0', sub_zero, hyGet u.1 u.isLt, hyGet v.1 v.isLt]
        dsimp only
        have hslSome : edgeSlack inst.cost s.y u.1 v.1 =
            some ((2 * pmEdgeWeight inst s(u, v) : ℤ) - s.y.getD u.1 0 - s.y.getD v.1 0) :=
          (edgeSlack_eq_some_iff inst s.y u v _).mpr ⟨hadj, rfl⟩
        have hne' : s.surface.getD v.1 v.1 ≠ s.surface.getD u.1 u.1 := fun h ↦ hsame h.symm
        split_ifs with hu1 hv1 hv2 hv1' hv2' hu2 hv1'' hv2''
        · have hmem : some (halfNonneg ((2 * pmEdgeWeight inst s(u, v) : ℤ) -
              s.y.getD u.1 0 - s.y.getD v.1 0)) ∈ deltaCandidates inst.cost s := by
            simp only [deltaCandidates_eq]; apply List.mem_append_left; rw [List.mem_flatMap]
            refine ⟨u.1, List.mem_range.mpr u.isLt, ?_⟩
            rw [ite_eq_left_of_eq_true _ _ (eq_true hu1), List.mem_map]
            refine ⟨v.1, List.mem_range.mpr v.isLt, ?_⟩
            rw [ite_eq_right_of_eq_false _ _ (eq_false hsame), hslSome]
            dsimp only; rw [ite_eq_left_of_eq_true _ _ (eq_true hv1)]
          have hle := hdMin _ hmem
          have h2 := two_mul_halfNonneg_le (by omega : 0 ≤ (2 * pmEdgeWeight inst s(u, v) : ℤ) -
              s.y.getD u.1 0 - s.y.getD v.1 0)
          omega
        · omega
        · have hbvLt : s.surface.getD v.1 v.1 < 2 * n :=
          lt_two_mul_of_isActiveBlossom (hlam.2.2 v).1
          have hbv0 : s.label.getD (s.surface.getD v.1 v.1) 0 = 0 := by
            have := (hlabB _ hbvLt).1; omega
          have hmem : some ((2 * pmEdgeWeight inst s(u, v) : ℤ) -
              s.y.getD u.1 0 - s.y.getD v.1 0) ∈ deltaCandidates inst.cost s := by
            simp only [deltaCandidates_eq]; apply List.mem_append_left; rw [List.mem_flatMap]
            refine ⟨u.1, List.mem_range.mpr u.isLt, ?_⟩
            rw [ite_eq_left_of_eq_true _ _ (eq_true hu1), List.mem_map]
            refine ⟨v.1, List.mem_range.mpr v.isLt, ?_⟩
            rw [ite_eq_right_of_eq_false _ _ (eq_false hsame), hslSome]
            dsimp only
            rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega)),
              ite_eq_left_of_eq_true _ _ (eq_true hbv0)]
          have hle := hdMin _ hmem
          omega
        · omega
        · omega
        · omega
        · have hbuLt : s.surface.getD u.1 u.1 < 2 * n :=
          lt_two_mul_of_isActiveBlossom (hlam.2.2 u).1
          have hbu0 : s.label.getD (s.surface.getD u.1 u.1) 0 = 0 := by
            have := (hlabB _ hbuLt).1; omega
          have hslVU : edgeSlack inst.cost s.y v.1 u.1 =
              some ((2 * pmEdgeWeight inst s(v, u) : ℤ) - s.y.getD v.1 0 - s.y.getD u.1 0) :=
            (edgeSlack_eq_some_iff inst s.y v u _).mpr ⟨hadj.symm, rfl⟩
          have hmem : some ((2 * pmEdgeWeight inst s(v, u) : ℤ) -
              s.y.getD v.1 0 - s.y.getD u.1 0) ∈ deltaCandidates inst.cost s := by
            simp only [deltaCandidates_eq]; apply List.mem_append_left; rw [List.mem_flatMap]
            refine ⟨v.1, List.mem_range.mpr v.isLt, ?_⟩
            rw [ite_eq_left_of_eq_true _ _ (eq_true hv1''), List.mem_map]
            refine ⟨u.1, List.mem_range.mpr u.isLt, ?_⟩
            rw [ite_eq_right_of_eq_false _ _ (eq_false hne'), hslVU]
            dsimp only
            rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega)),
              ite_eq_left_of_eq_true _ _ (eq_true hbu0)]
          have hle := hdMin _ hmem
          have hsymW : pmEdgeWeight inst s(v, u) = pmEdgeWeight inst s(u, v) := by
            rw [Sym2.eq_swap]
          omega
        · omega
        · omega
  -- 6. Tightness of all matched edges preserved:
  have htightM' : ∀ u v : Fin n, s.mate.getD u.1 none = some v.1 →
      s'.y.getD u.1 0 + s'.y.getD v.1 0 - blossomInternalSum n s'.blossoms u v =
        (2 * pmEdgeWeight inst s(u, v) : ℤ) := by
    intro u v hmuv
    obtain ⟨_, hadj, _⟩ := hmValid.2 u v.1 hmuv
    by_cases hsame : s.surface.getD u.1 u.1 = s.surface.getD v.1 v.1
    · rw [hslack_same u v hadj.ne hsame]; exact htightM u v hmuv
    · have hbi0 := blossomInternalSum_eq_zero_of_surface_ne hlam hsame
      have hbi0' := blossomInternalSum_eq_zero_of_surface_ne hlam' hsame
      have hOld := htightM u v hmuv
      rw [hbi0, sub_zero] at hOld
      rw [hbi0', sub_zero, hyGet u.1 u.isLt, hyGet v.1 v.isLt]
      dsimp only
      set bu := s.surface.getD u.1 u.1
      set bv := s.surface.getD v.1 v.1
      have hbuBase : u.1 = blossomBase n s.blossoms bu := by
        rcases (hlam.2.2 u).1 with hlt | ⟨hge, _, hsome⟩
        · have heq := (mem_blossomVertSet_of_lt hlt u).mp (hlam.2.2 u).2.1
          simp only [blossomBase_eq]; rw [ite_eq_left_of_eq_true _ _ (eq_true hlt)]; exact heq
        · obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp hsome
          have hvr := hrec ⟨bu - n, by omega⟩ r hr
          have huR : u ∈ blossomVertFinset n r :=
            (blossomVertSet_of_some hge hr) ▸ (hlam.2.2 u).2.1
          have hbaseEq : blossomBase n s.blossoms bu = r.base := by
            simp only [blossomBase_eq]; rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega)), hr]
          rw [hbaseEq]
          by_contra hne
          obtain ⟨w, hwR, hmw⟩ := hvr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 u huR hne
          rw [hmuv] at hmw
          have hvw : v = w := Fin.ext (Option.some.inj hmw)
          have hvBu : v ∈ blossomVertSet n s.blossoms bu :=
            (blossomVertSet_of_some hge hr).symm ▸ (hvw ▸ hwR)
          exact hsame ((hlam.2.2 u).2.2.2 v hvBu).symm
      have hbuLt : bu < 2 * n := lt_two_mul_of_isActiveBlossom (hlam.2.2 u).1
      have hle2 := (hlabB bu hbuLt).1
      have hbuDepth := hdepth bu ⟨u, rfl⟩
      by_cases hl1 : s.label.getD bu 0 = 1
      · obtain ⟨m, hm, _, hlbm, _, _, _, _⟩ := hbuDepth.2.2.2.1 hl1 (by rw [← hbuBase, hmuv]; rfl)
        rw [← hbuBase, hmuv] at hm
        have hvm : v = m := Fin.ext (Option.some.inj hm)
        have hlv2 : s.label.getD bv 0 = 2 := by dsimp only [bv]; rw [hvm]; exact hlbm
        rw [ite_eq_left_of_eq_true _ _ (eq_true hl1),
          ite_eq_right_of_eq_false _ _ (eq_false (by omega)),
          ite_eq_left_of_eq_true _ _ (eq_true hlv2)]; omega
      · by_cases hl2 : s.label.getD bu 0 = 2
        · obtain ⟨_, ⟨m, hm, _, hlbm, _, _⟩⟩ := hbuDepth.2.2.2.2 hl2
          rw [← hbuBase, hmuv] at hm
          have hvm : v = m := Fin.ext (Option.some.inj hm)
          have hlv1 : s.label.getD bv 0 = 1 := by dsimp only [bv]; rw [hvm]; exact hlbm
          rw [ite_eq_right_of_eq_false _ _ (eq_false hl1),
            ite_eq_left_of_eq_true _ _ (eq_true hl2),
            ite_eq_left_of_eq_true _ _ (eq_true hlv1)]; omega
        · have hl0 : s.label.getD bu 0 = 0 := by omega
          obtain ⟨_, _, m, hm, _, hlbm, _⟩ := hbuDepth.2.2.1 hl0
          rw [← hbuBase, hmuv] at hm
          have hvm : v = m := Fin.ext (Option.some.inj hm)
          have hlv0 : s.label.getD bv 0 = 0 := by dsimp only [bv]; rw [hvm]; exact hlbm
          rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega)),
            ite_eq_right_of_eq_false _ _ (eq_false (by omega)),
            ite_eq_right_of_eq_false _ _ (eq_false (by omega)),
            ite_eq_right_of_eq_false _ _ (eq_false (by omega))]
          exact hOld
  -- 7. Build `BlossomRunningInv inst s'`:
  have hrun' : BlossomRunningInv inst s' := by
    refine ⟨hnEven, ⟨hlen.1,
      by unfold s'; simp only [doDualUpdate_eq, List.length_map, List.length_range]; rfl,
      by unfold s'; simp only [doDualUpdate_eq, List.length_map, List.length_range]; rfl,
      hlen.2.2.2.1, hlen.2.2.2.2.1, hlen.2.2.2.2.2.1, hlen.2.2.2.2.2.2⟩,
      hmValid, hexV, ?_, hlam', ?_, ?_⟩
    · intro k r' hr'
      rw [hblGet k.1 k.isLt] at hr'
      cases hk : s.blossoms.getD k.1 none with
      | none => rw [hk] at hr'; cases hr'
      | some r =>
        rw [hk] at hr'
        have hvr := hrec k r hk
        obtain ⟨hz0, hzeven, hvlen, hoddV, hgeV, hgeS, hoddS, hndS, hbrLen, hsubAct,
          hsubDisj, hpart, hmaxSub, hbridges, hbase0, hbaseP, hinnerP, hnotSelf⟩ := hvr
        have hsameFields : r'.sub = r.sub ∧ r'.bridge = r.bridge ∧ r'.verts = r.verts ∧
            r'.base = r.base ∧ 0 ≤ r'.z ∧ 2 ∣ r'.z := by
          dsimp only at hr'
          split_ifs at hr' with h1 h2
          · injection hr' with hre; subst hre
            exact ⟨rfl, rfl, rfl, rfl, by dsimp only; omega,
              by obtain ⟨m, hm⟩ := hzeven; exact ⟨m + d, by dsimp only; omega⟩⟩
          · injection hr' with hre; subst hre
            have h2le := hblZ' k r hk h2
            exact ⟨rfl, rfl, rfl, rfl, by dsimp only; omega,
              by obtain ⟨m, hm⟩ := hzeven; exact ⟨m - d, by dsimp only; omega⟩⟩
          · injection hr' with hre; subst hre
            exact ⟨rfl, rfl, rfl, rfl, hz0, hzeven⟩
        obtain ⟨hsubEq, hbrEq, hvEq, hbEq, hz0', hzeven'⟩ := hsameFields
        have hVfinEq : blossomVertFinset n r' = blossomVertFinset n r := by
          ext v; simp [blossomVertFinset_eq, hvEq]
        refine ⟨hz0', hzeven', hvEq ▸ hvlen, hVfinEq ▸ hoddV, hVfinEq ▸ hgeV,
          hsubEq ▸ hgeS, hsubEq ▸ hoddS, hsubEq ▸ hndS, hbrEq ▸ hsubEq ▸ hbrLen, ?_, ?_, ?_, ?_,
          ?_, ?_, ?_, ?_, hsubEq ▸ hnotSelf⟩
        · intro c hc
          rw [hsubEq] at hc
          have ⟨h1, h2⟩ := hsubAct c hc
          exact ⟨(hactEq c).mpr h1, by rw [hvertSetEq, hVfinEq]; exact h2⟩
        · intro i hi j hj hij
          rw [hvertSetEq, hvertSetEq]
          simp only [hsubEq]
          exact hsubDisj i (hsubEq ▸ hi) j (hsubEq ▸ hj) hij
        · intro v; rw [hVfinEq, hsubEq, hpart v]
          exact exists_congr fun c ↦ and_congr_right fun _ ↦ by rw [hvertSetEq]
        · intro d0 hd0 hss
          rw [hactEq] at hd0
          rw [hvertSetEq, hVfinEq] at hss
          obtain ⟨c, hc, hsub⟩ := hmaxSub d0 hd0 hss
          exact ⟨c, hsubEq ▸ hc, by rw [hvertSetEq, hvertSetEq]; exact hsub⟩
        · intro t ht
          rw [hsubEq] at ht
          obtain ⟨hu, hv, h1, h2, hadj, htigh, hoddT⟩ := hbridges t ht
          rw [hbrEq, hsubEq]
          refine ⟨hu, hv, by rw [hvertSetEq]; exact h1, by rw [hvertSetEq]; exact h2, hadj, ?_, ?_⟩
          · have huR : (⟨(r.bridge.getD t (0, 0)).1, hu⟩ : Fin n) ∈ blossomVertFinset n r := by
              rw [hpart]; refine ⟨r.sub.getD t 0, ?_, h1⟩
              rw [List.getD_eq_getElem _ _ ht]; exact List.getElem_mem ht
            have hvR : (⟨(r.bridge.getD t (0, 0)).2, hv⟩ : Fin n) ∈ blossomVertFinset n r := by
              rw [hpart]; refine ⟨r.sub.getD ((t + 1) % r.sub.length) 0, ?_, h2⟩
              have hmod := Nat.mod_lt (t + 1) (by omega : 0 < r.sub.length)
              rw [List.getD_eq_getElem _ _ hmod]; exact List.getElem_mem hmod
            have hkSub : n + k.1 - n = k.1 := by omega
            have hactK : IsActiveBlossom n s.blossoms (n + k.1) :=
              Or.inr ⟨Nat.le_add_right n k.1, by omega, by rw [hkSub, hk]; rfl⟩
            have hsubK := (hlam.2.2 ⟨(r.bridge.getD t (0, 0)).1, hu⟩).2.2.1 (n + k.1) hactK
              ((blossomVertSet_of_some (Nat.le_add_right n k.1)
                (by rw [hkSub]; exact hk)).symm ▸ huR)
            have hvSu : (⟨(r.bridge.getD t (0, 0)).2, hv⟩ : Fin n) ∈
                blossomVertSet n s.blossoms
                  (s.surface.getD (r.bridge.getD t (0, 0)).1 (r.bridge.getD t (0, 0)).1) :=
              hsubK ((blossomVertSet_of_some (Nat.le_add_right n k.1)
                (by rw [hkSub]; exact hk)).symm ▸ hvR)
            have hsameS : s.surface.getD (r.bridge.getD t (0, 0)).1 (r.bridge.getD t (0, 0)).1 =
                s.surface.getD (r.bridge.getD t (0, 0)).2 (r.bridge.getD t (0, 0)).2 :=
              ((hlam.2.2 ⟨(r.bridge.getD t (0, 0)).1, hu⟩).2.2.2 _ hvSu).symm
            rw [hslack_same ⟨_, hu⟩ ⟨_, hv⟩ hadj.ne hsameS]
            exact htigh
          · intro hodd1
            rw [hbaseEq, hbaseEq, hs'Mate]
            exact hoddT hodd1
        · rw [hbEq, hsubEq, hbaseEq]; exact hbase0
        · rw [hbEq, hVfinEq, hs'Mate]; exact hbaseP
        · intro v hv hne; rw [hVfinEq] at hv; rw [hbEq] at hne
          rw [hVfinEq, hs'Mate]; exact hinnerP v hv hne
    · refine ⟨hdual', htightM', ?_, ⟨pPar + d, ?_⟩⟩
      · intro u v hsame
        rw [hs'Surf] at hsame
        rw [hyGet u.1 u.isLt, hyGet v.1 v.isLt, hsame]
        have hsp := hsamePar u v hsame
        dsimp only; split_ifs <;> simpa using hsp
      · intro v hlb
        rw [hs'Lbl, hs'Surf] at hlb
        rw [hyGet v.1 v.isLt]
        have hp := hpar v hlb
        dsimp only
        rcases hlb with hl1 | hl2
        · rw [ite_eq_left_of_eq_true _ _ (eq_true hl1)]
          obtain ⟨m, hm⟩ := hp; exact ⟨m, by omega⟩
        · rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega)),
            ite_eq_left_of_eq_true _ _ (eq_true hl2)]
          obtain ⟨m, hm⟩ := hp; exact ⟨m - d, by omega⟩
    · refine ⟨hlabB, ⟨depth, ?_⟩⟩
      intro b hb
      obtain ⟨v0, hv0⟩ := hb
      rw [hs'Surf] at hv0
      obtain ⟨h1, h2, h3, h4, h5⟩ := hdepth b ⟨v0, hv0⟩
      rw [hbaseEq, hvertSetEq, hs'Mate, hs'Lbl, hs'Pe, hs'Rt, hs'Surf]
      refine ⟨h1, h2, ?_, ?_, ?_⟩
      · intro h0
        obtain ⟨a1, a2, m, hm, hne, hlbm, hmBase⟩ := h3 h0
        exact ⟨a1, a2, m, hm, hne, hlbm, by rw [hbaseEq]; exact hmBase⟩
      · intro hl1 hsome
        obtain ⟨m, hm, hne, hlbm, hpe, hrt, hd, hev⟩ := h4 hl1 hsome
        exact ⟨m, hm, hne, hlbm, hpe, hrt, hd, hev⟩
      · intro hl2
        obtain ⟨⟨p, q, hpe, hne, hqB, hlbp, hadj, htightPQ, hrt, hdeq, hoddD⟩, hmatch⟩ := h5 hl2
        refine ⟨⟨p, q, hpe, hne, hqB, hlbp, hadj, ?_, hrt, hdeq, hoddD⟩, ?_⟩
        · obtain ⟨_, hOldPQ⟩ := (isTightEdge_eq_true_iff inst s.y p q).mp htightPQ
          rw [isTightEdge_eq_true_iff]
          refine ⟨hadj, ?_⟩
          have hsq : s.surface.getD q.1 q.1 = b := by
            have := (hlam.2.2 v0).2.2.2 q (hv0.symm ▸ hqB); rw [this, hv0]
          rw [hyGet p.1 p.isLt, hyGet q.1 q.isLt, hsq]
          dsimp only
          rw [ite_eq_left_of_eq_true _ _ (eq_true hlbp),
            ite_eq_right_of_eq_false _ _ (eq_false (by omega)),
            ite_eq_left_of_eq_true _ _ (eq_true hl2)]
          omega
        · obtain ⟨m, hm, hne, hlbm, hmBase, hpeM⟩ := hmatch
          exact ⟨m, hm, hne, hlbm, by rw [hbaseEq]; exact hmBase, hpeM⟩
  -- 8. Prove `HasStructuralMove inst s'`:
  have hmove' : HasStructuralMove inst s' := by
    simp only [deltaCandidates_eq] at hdMem
    rcases List.mem_append.mp hdMem with h12 | h3
    · obtain ⟨u, hu, h12'⟩ := List.mem_flatMap.mp h12
      have hult : u < n := List.mem_range.mp hu
      split_ifs at h12' with hlbu
      · obtain ⟨v, hv, hvEq⟩ := List.mem_map.mp h12'
        have hvlt : v < n := List.mem_range.mp hv
        by_cases hsame : s.surface.getD u u = s.surface.getD v v
        · rw [ite_eq_left_of_eq_true _ _ (eq_true hsame)] at hvEq; cases hvEq
        · rw [ite_eq_right_of_eq_false _ _ (eq_false hsame)] at hvEq
          cases hsl : edgeSlack inst.cost s.y u v with
          | none => rw [hsl] at hvEq; cases hvEq
          | some sl =>
            rw [hsl] at hvEq
            obtain ⟨hadj, hslEq⟩ := (edgeSlack_eq_some_iff inst s.y ⟨u, hult⟩ ⟨v, hvlt⟩ sl).mp hsl
            have hbi0 := blossomInternalSum_eq_zero_of_surface_ne hlam
              (u := ⟨u, hult⟩) (v := ⟨v, hvlt⟩) hsame
            have hfeas := hdual.2 ⟨u, hult⟩ ⟨v, hvlt⟩ hadj
            rw [hbi0, sub_zero] at hfeas
            split_ifs at hvEq with hlbv1 hlbv0
            · injection hvEq with hdEq
              have hpu := hpar ⟨u, hult⟩ (Or.inl hlbu)
              have hpv := hpar ⟨v, hvlt⟩ (Or.inl hlbv1)
              have hslEven : 2 ∣ sl := by
                obtain ⟨a, ha⟩ := hpu; obtain ⟨b, hb⟩ := hpv
                refine ⟨(pmEdgeWeight inst s(⟨u, hult⟩, ⟨v, hvlt⟩) : ℤ) - pPar - a - b, ?_⟩
                omega
              have h2d : 2 * d = sl := by
                rw [← hdEq]; exact two_mul_halfNonneg (by omega) hslEven
              refine Or.inr ⟨⟨u, hult⟩, ⟨v, hvlt⟩, hlbu, Or.inl hlbv1, hsame, ?_⟩
              rw [isTightEdge_eq_true_iff]
              refine ⟨hadj, ?_⟩
              dsimp only at hslEq ⊢
              rw [hyGet u hult, hyGet v hvlt]
              dsimp only; rw [ite_eq_left_of_eq_true _ _ (eq_true hlbu),
                ite_eq_left_of_eq_true _ _ (eq_true hlbv1)]; omega
            · injection hvEq with hdEq
              refine Or.inr ⟨⟨u, hult⟩, ⟨v, hvlt⟩, hlbu, Or.inr hlbv0, hsame, ?_⟩
              rw [isTightEdge_eq_true_iff]
              refine ⟨hadj, ?_⟩
              dsimp only at hslEq ⊢
              rw [hyGet u hult, hyGet v hvlt]
              dsimp only; rw [ite_eq_left_of_eq_true _ _ (eq_true hlbu),
                ite_eq_right_of_eq_false _ _ (eq_false (by omega)),
                ite_eq_right_of_eq_false _ _ (eq_false (by omega))]; omega
      · cases h12'
    · obtain ⟨k, hk, hkEq⟩ := List.mem_map.mp h3
      have hklt : k < n := List.mem_range.mp hk
      by_cases hlbk : s.label.getD (n + k) 0 = 2
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hlbk)] at hkEq
        cases hget : s.blossoms.getD k none with
        | none => rw [hget] at hkEq; cases hkEq
        | some r =>
          rw [hget] at hkEq; injection hkEq with hdEq
          have hvr := hrec ⟨k, hklt⟩ r hget
          have h2d : 2 * d = r.z := by
            rw [← hdEq]; exact two_mul_halfNonneg hvr.1 hvr.2.1
          have hzZero : ({ r with z := r.z - 2 * d } : BlossomRec).z = 0 := by
            dsimp only; omega
          refine Or.inl ⟨⟨k, hklt⟩, hlbk, { r with z := r.z - 2 * d }, ?_, hzZero⟩
          rw [hblGet k hklt, hget]
          dsimp only; rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega)),
            ite_eq_left_of_eq_true _ _ (eq_true hlbk)]
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hlbk)] at hkEq; cases hkEq
  exact ⟨hdPos, hrun', hmove'⟩

end Papers.arxiv_2002_10627
