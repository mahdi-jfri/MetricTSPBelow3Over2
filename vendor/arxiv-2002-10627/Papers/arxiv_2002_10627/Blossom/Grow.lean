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

import Mathlib.Data.Finset.Card
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith

/-!
# Phase Potential and Preservation for `doGrow`

This module defines the phase potential `phasePhi` (number of non-Outer vertices plus number of
active non-trivial blossoms not contained in an Outer surface blossom) and the exposed-vertex
count `exposedCard`, and proves that `doGrow` preserves `BlossomRunningInv`, keeps `exposedCard`
unchanged, and strictly decreases `phasePhi`.
-/

public section

namespace Papers.arxiv_2002_10627

/-! ### Phase Potential and Exposed-Vertex Count -/

/-- Number of exposed (unmatched) vertices in `Fin n`. -/
@[expose] def exposedCard (n : ℕ) (mate : List (Option ℕ)) : ℕ :=
  (Finset.univ.filter fun v : Fin n ↦ mate.getD v.1 none = none).card

/-- Characterization of `exposedCard`. -/
theorem exposedCard_eq (n : ℕ) (mate : List (Option ℕ)) :
    exposedCard n mate =
      (Finset.univ.filter fun v : Fin n ↦ mate.getD v.1 none = none).card :=
  rfl

/-- Number of vertices currently belonging to an Outer (`label = 1`) surface blossom. -/
@[expose] def outerVertsCard (n : ℕ) (s : BlossomState) : ℕ :=
  (Finset.univ.filter fun v : Fin n ↦ s.label.getD (s.surface.getD v.1 v.1) 0 = 1).card

/-- Characterization of `outerVertsCard`. -/
theorem outerVertsCard_eq (n : ℕ) (s : BlossomState) :
    outerVertsCard n s =
      (Finset.univ.filter fun v : Fin n ↦ s.label.getD (s.surface.getD v.1 v.1) 0 = 1).card :=
  rfl

/-- Number of active non-trivial blossoms whose enclosing surface blossom is not Outer. -/
@[expose] def nonOuterBlossomsCard (n : ℕ) (s : BlossomState) : ℕ :=
  (Finset.univ.filter fun k : Fin n ↦
    (match s.blossoms.getD k.1 none with
    | none => false
    | some r => decide (s.label.getD (s.surface.getD r.base r.base) 0 ≠ 1)) = true).card

/-- Characterization of `nonOuterBlossomsCard`. -/
theorem nonOuterBlossomsCard_eq (n : ℕ) (s : BlossomState) :
    nonOuterBlossomsCard n s =
      (Finset.univ.filter fun k : Fin n ↦
        (match s.blossoms.getD k.1 none with
        | none => false
        | some r => decide (s.label.getD (s.surface.getD r.base r.base) 0 ≠ 1)) = true).card :=
  rfl

/-- Phase progress potential `(n - outerVertsCard) + nonOuterBlossomsCard ≤ 2 * n`. -/
@[expose] def phasePhi (n : ℕ) (s : BlossomState) : ℕ :=
  (n - outerVertsCard n s) + nonOuterBlossomsCard n s

/-- Characterization of `phasePhi`. -/
theorem phasePhi_eq (n : ℕ) (s : BlossomState) :
    phasePhi n s = (n - outerVertsCard n s) + nonOuterBlossomsCard n s :=
  rfl

/-- Upper bound `phasePhi n s ≤ 2 * n`. -/
theorem phasePhi_le (n : ℕ) (s : BlossomState) : phasePhi n s ≤ 2 * n := by
  have h1 : outerVertsCard n s ≤ n := by
    unfold outerVertsCard; exact (Finset.card_filter_le _ _).trans (by simp)
  have h2 : nonOuterBlossomsCard n s ≤ n := by
    unfold nonOuterBlossomsCard; exact (Finset.card_filter_le _ _).trans (by simp)
  unfold phasePhi; omega

/-- Helper: `exposedCard` is invariant under changing only non-`mate` fields. -/
theorem exposedCard_eq_of_mate {n : ℕ} {m1 m2 : List (Option ℕ)} (h : m1 = m2) :
    exposedCard n m1 = exposedCard n m2 := by
  rw [h]

/-! ### Preservation and Strict Potential Decrease for `doGrow` -/

/-- `doGrow` across a tight Outer–Free edge `(u, v)` preserves `BlossomRunningInv`, preserves
`exposedCard`, and strictly decreases `phasePhi`. -/
theorem blossomInv_doGrow {inst : MinWeightPMInst} {s : BlossomState} {u v : Fin inst.cost.length}
    (hrun : BlossomRunningInv inst s)
    (hlu : s.label.getD (s.surface.getD u.1 u.1) 0 = 1)
    (hlv : s.label.getD (s.surface.getD v.1 v.1) 0 = 0)
    (htight : isTightEdge inst.cost s.y u.1 v.1 = true) :
    BlossomRunningInv inst (doGrow inst.cost.length s u.1 v.1) ∧
    exposedCard inst.cost.length (doGrow inst.cost.length s u.1 v.1).mate =
      exposedCard inst.cost.length s.mate ∧
    phasePhi inst.cost.length (doGrow inst.cost.length s u.1 v.1) + 1 ≤
      phasePhi inst.cost.length s := by
  let n := inst.cost.length
  obtain ⟨hnEven, hlen, hmValid, hexV, hrec, hlam,
    ⟨hdual, htightM, hsamePar, ⟨pPar, hpar⟩⟩, ⟨hlabB, ⟨depth, hdepth⟩⟩⟩ := hrun
  set bu := s.surface.getD u.1 u.1
  set bv := s.surface.getD v.1 v.1
  set r := blossomBase n s.blossoms bv
  set m := (s.mate.getD r none).getD r
  set bm := s.surface.getD m m
  set rt := s.root.getD bu bu
  set s' := doGrow n s u.1 v.1
  have hbuSurf : IsSurfaceBlossom n s bu := ⟨u, rfl⟩
  have hbvSurf : IsSurfaceBlossom n s bv := ⟨v, rfl⟩
  have hbuLt : bu < 2 * n := lt_two_mul_of_isActiveBlossom (hlam.2.2 u).1
  have hbvLt : bv < 2 * n := lt_two_mul_of_isActiveBlossom (hlam.2.2 v).1
  have hbuNeBv : bu ≠ bv := fun h ↦ by
    have h1 : s.label.getD bu 0 = 1 := hlu
    have h2 : s.label.getD bv 0 = 0 := hlv
    rw [h] at h1; omega
  obtain ⟨⟨hrLt, hrInBv, _⟩, _, hbvFree, _, _⟩ := hdepth bv hbvSurf
  obtain ⟨hbvPe, hbvRt, mFin, hmEq, hbmNeBv, hlbm, hmBase⟩ := hbvFree hlv
  have hmVal : m = mFin.1 := by dsimp only [m, r]; rw [hmEq]; rfl
  have hbmEq : bm = s.surface.getD mFin.1 mFin.1 := by dsimp only [bm]; rw [hmVal]
  have hbmSurf : IsSurfaceBlossom n s bm := ⟨mFin, hbmEq.symm⟩
  have hbmLt : bm < 2 * n := hbmEq ▸ lt_two_mul_of_isActiveBlossom (hlam.2.2 mFin).1
  have hbuNeBm : bu ≠ bm := fun h ↦ by
    have h1 : s.label.getD bu 0 = 1 := hlu
    rw [h, hbmEq] at h1; omega
  have hbmNeBv' : bm ≠ bv := hbmEq ▸ hbmNeBv
  have hlv' : ∀ b < 2 * n, s'.label.getD b 0 =
      if b = bm then 1 else if b = bv then 2 else s.label.getD b 0 := by
    intro b hb
    dsimp only [s', doGrow_eq]
    rw [listSet_getD _ _ _ _ _ (by rw [listSet_length]; exact hlen.2.2.2.2.1.symm ▸ hb)]
    rw [listSet_getD _ _ _ _ _ (hlen.2.2.2.2.1.symm ▸ hb)]
  have hpe' : ∀ b < 2 * n, s'.parentEdge.getD b none =
      if b = bm then some (r, m)
      else if b = bv then some (u.1, v.1)
      else s.parentEdge.getD b none := by
    intro b hb
    dsimp only [s', doGrow_eq]
    rw [listSet_getD _ _ _ _ _ (by rw [listSet_length]; exact hlen.2.2.2.2.2.1.symm ▸ hb)]
    rw [listSet_getD _ _ _ _ _ (hlen.2.2.2.2.2.1.symm ▸ hb)]
  have hrt' : ∀ b < 2 * n, s'.root.getD b b =
      if b = bm then rt else if b = bv then rt else s.root.getD b b := by
    intro b hb
    dsimp only [s', doGrow_eq]
    rw [listSet_getD_self _ _ _ _ (by rw [listSet_length]; exact hlen.2.2.2.2.2.2.symm ▸ hb)]
    rw [listSet_getD_self _ _ _ _ (hlen.2.2.2.2.2.2.symm ▸ hb)]
  have hdepthBuEven : Even (depth bu) := by
    cases hmBu : s.mate.getD (blossomBase n s.blossoms bu) none with
    | none =>
      have hd0 := ((hdepth bu hbuSurf).2.1 hmBu).2.2.2
      rw [hd0]; exact ⟨0, rfl⟩
    | some _ =>
      obtain ⟨_, _, _, _, _, _, _, hev⟩ := (hdepth bu hbuSurf).2.2.2.1 hlu (by rw [hmBu]; rfl)
      exact hev
  obtain ⟨hadjUV, htightUVeq⟩ := (isTightEdge_eq_true_iff inst s.y u v).mp htight
  have hparV : 2 ∣ (s.y.getD v.1 0 - pPar) := by
    obtain ⟨a, ha⟩ := hpar u (Or.inl hlu)
    refine ⟨(pmEdgeWeight inst s(u, v) : ℤ) - pPar - a, ?_⟩
    omega
  have hparR : 2 ∣ (s.y.getD r 0 - pPar) := by
    have hsr : s.surface.getD r r = bv := (hlam.2.2 v).2.2.2 ⟨r, hrLt⟩ hrInBv
    obtain ⟨a, ha⟩ := hsamePar ⟨r, hrLt⟩ v hsr
    dsimp only at ha
    obtain ⟨b, hb⟩ := hparV
    exact ⟨a + b, by omega⟩
  have hparM : 2 ∣ (s.y.getD mFin.1 0 - pPar) := by
    have hrmTight := htightM ⟨r, hrLt⟩ mFin hmEq
    dsimp only at hrmTight
    have hsr : s.surface.getD r r = bv := (hlam.2.2 v).2.2.2 ⟨r, hrLt⟩ hrInBv
    have hbi0 := blossomInternalSum_eq_zero_of_surface_ne hlam
      (u := ⟨r, hrLt⟩) (v := mFin) (by dsimp only; rw [hsr]; exact hbmNeBv.symm)
    rw [hbi0, sub_zero] at hrmTight
    obtain ⟨a, ha⟩ := hparR
    exact ⟨(pmEdgeWeight inst s(⟨r, hrLt⟩, mFin) : ℤ) - pPar - a, by omega⟩
  have hs'Mate : s'.mate = s.mate := rfl
  have hs'Y : s'.y = s.y := rfl
  have hs'Surf : s'.surface = s.surface := rfl
  have hs'Bl : s'.blossoms = s.blossoms := rfl
  have hrun' : BlossomRunningInv inst s' := by
    refine ⟨hnEven, ⟨hlen.1, hlen.2.1, hlen.2.2.1, hlen.2.2.2.1,
      by simp [s', doGrow_eq, listSet_length, hlen.2.2.2.2.1],
      by simp [s', doGrow_eq, listSet_length, hlen.2.2.2.2.2.1],
      by simp [s', doGrow_eq, listSet_length, hlen.2.2.2.2.2.2]⟩,
      hmValid, hexV, hrec, hlam, ?_, ?_⟩
    · refine ⟨hdual, htightM, hsamePar, ⟨pPar, fun x hlbx ↦ ?_⟩⟩
      rw [hs'Surf] at hlbx
      rw [hs'Y]
      have hsxLt : s.surface.getD x.1 x.1 < 2 * n := lt_two_mul_of_isActiveBlossom (hlam.2.2 x).1
      rw [hlv' _ hsxLt] at hlbx
      split_ifs at hlbx with hxm hxv
      · obtain ⟨a, ha⟩ := hsamePar x mFin (by rw [hxm, hbmEq])
        obtain ⟨b, hb⟩ := hparM
        exact ⟨a + b, by omega⟩
      · obtain ⟨a, ha⟩ := hsamePar x v hxv
        obtain ⟨b, hb⟩ := hparV
        exact ⟨a + b, by omega⟩
      · exact hpar x hlbx
    · refine ⟨?_, ⟨fun b ↦ if b = bm then depth bu + 2 else if b = bv then depth bu + 1
        else depth b, ?_⟩⟩
      · intro b hb
        rw [hlv' b hb]
        refine ⟨by split_ifs <;> first | omega | exact (hlabB b hb).1, fun hnot ↦ ?_⟩
        split_ifs with h1 h2
        · exact absurd (h1 ▸ hbmSurf) hnot
        · exact absurd (h2 ▸ hbvSurf) hnot
        · exact (hlabB b hb).2 hnot
      · intro b hb
        have hbLt : b < 2 * n := lt_two_mul_of_isActiveBlossom (isActiveBlossom_of_surface hlam hb)
        obtain ⟨h1, h2, h3, h4, h5⟩ := hdepth b hb
        rw [hs'Mate, hs'Y, hs'Surf, hs'Bl]
        by_cases hbm_eq : b = bm
        · subst hbm_eq
          have hrtBm : s'.root.getD bm bm = rt := by
            rw [hrt' bm hbmLt]; simp only [↓reduceIte]
          have hrtBv : s'.root.getD bv bv = rt := by
            rw [hrt' bv hbvLt]; simp only [hbmNeBv'.symm, ↓reduceIte]
          have hpeBm : s'.parentEdge.getD bm none = some (r, m) := by
            rw [hpe' bm hbmLt]; simp only [↓reduceIte]
          have hlblBm : s'.label.getD bm 0 = 1 := by
            rw [hlv' bm hbmLt]; simp only [↓reduceIte]
          have hlblBv : s'.label.getD bv 0 = 2 := by
            rw [hlv' bv hbvLt]; simp only [hbmNeBv'.symm, ↓reduceIte]
          have hbaseBm : blossomBase n s.blossoms bm = m := by rw [hbmEq, ← hmBase, hmVal]
          obtain ⟨_, _, hsym⟩ := hmValid.2 ⟨r, hrLt⟩ mFin.1 hmEq
          have hmateBm : s.mate.getD (blossomBase n s.blossoms bm) none = some r := by
            rw [hbaseBm, hmVal]; exact hsym
          refine ⟨h1, fun hnone ↦ (by rw [hmateBm] at hnone; cases hnone),
            fun h0 ↦ (by omega), fun _ _ ↦ ?_, fun h2' ↦ (by omega)⟩
          refine ⟨⟨r, hrLt⟩, hmateBm, ?_⟩
          have hsr : s.surface.getD r r = bv := (hlam.2.2 v).2.2.2 ⟨r, hrLt⟩ hrInBv
          dsimp only; rw [hsr]
          refine ⟨hbmNeBv'.symm, hlblBv, ?_, by rw [hrtBm, hrtBv], ?_, ?_⟩
          · rw [hpeBm, hbaseBm]
          · simp only [hbmNeBv'.symm, ↓reduceIte]
          · simp only [↓reduceIte]; obtain ⟨k, hk⟩ := hdepthBuEven; exact ⟨k + 1, by omega⟩
        · by_cases hbv_eq : b = bv
          · subst hbv_eq
            have hlblBv : s'.label.getD bv 0 = 2 := by
              rw [hlv' bv hbvLt]; simp only [hbmNeBv'.symm, ↓reduceIte]
            have hlblBu : s'.label.getD bu 0 = 1 := by
              rw [hlv' bu hbuLt]; simp only [hbuNeBm, hbuNeBv, ↓reduceIte]; exact hlu
            have hlblBm : s'.label.getD bm 0 = 1 := by
              rw [hlv' bm hbmLt]; simp only [↓reduceIte]
            have hpeBv : s'.parentEdge.getD bv none = some (u.1, v.1) := by
              rw [hpe' bv hbvLt]; simp only [hbmNeBv'.symm, ↓reduceIte]
            have hpeBm : s'.parentEdge.getD bm none = some (r, m) := by
              rw [hpe' bm hbmLt]; simp only [↓reduceIte]
            have hrtBv : s'.root.getD bv bv = rt := by
              rw [hrt' bv hbvLt]; simp only [hbmNeBv'.symm, ↓reduceIte]
            have hrtBu : s'.root.getD bu bu = rt := by
              rw [hrt' bu hbuLt]; simp only [hbuNeBm, hbuNeBv, ↓reduceIte]; rfl
            refine ⟨h1, fun hnone ↦ (by rw [hmEq] at hnone; cases hnone),
              fun h0 ↦ (by omega), fun h1' _ ↦ (by omega), fun _ ↦ ?_⟩
            refine ⟨⟨u, v, hpeBv, hbuNeBv, (hlam.2.2 v).2.1, hlblBu, hadjUV, htight,
              by rw [hrtBv, hrtBu],
              by change (if bv = bm then _ else if bv = bv then _ else _) =
                   (if bu = bm then _ else if bu = bv then _ else _) + 1
                 simp only [hbmNeBv'.symm, hbuNeBm, hbuNeBv, ↓reduceIte]; rfl,
              by simp only [hbmNeBv'.symm, ↓reduceIte]; obtain ⟨k, hk⟩ := hdepthBuEven
                 exact ⟨k, by omega⟩⟩,
              ⟨mFin, hmEq, hbmNeBv, hbmEq ▸ hlblBm, hmBase, ?_⟩⟩
            rw [← hbmEq, hpeBm, hmVal]
          · have hlblB : s'.label.getD b 0 = s.label.getD b 0 := by
              rw [hlv' b hbLt]; simp only [hbm_eq, hbv_eq, ↓reduceIte]
            have hpeB : s'.parentEdge.getD b none = s.parentEdge.getD b none := by
              rw [hpe' b hbLt]; simp only [hbm_eq, hbv_eq, ↓reduceIte]
            have hrtB : s'.root.getD b b = s.root.getD b b := by
              rw [hrt' b hbLt]; simp only [hbm_eq, hbv_eq, ↓reduceIte]
            refine ⟨h1, ?_, ?_, ?_, ?_⟩
            · intro hnone
              obtain ⟨a1, a2, a3, a4⟩ := h2 hnone
              exact ⟨hlblB.trans a1, hpeB.trans a2, hrtB.trans a3,
                by simp only [hbm_eq, hbv_eq, ↓reduceIte]; exact a4⟩
            · intro h0
              rw [hlblB] at h0
              obtain ⟨hbLt', hbIn', _⟩ := h1
              obtain ⟨a1, a2, m0, hm0, hne0, hlbm0, hmBase0⟩ := h3 h0
              have hneBm0 : s.surface.getD m0.1 m0.1 ≠ bm := by
                intro heq
                have hbaseEq : m0.1 = mFin.1 := by rw [hmBase0, heq, hbmEq, ← hmBase]
                obtain ⟨_, _, hsym⟩ := hmValid.2 ⟨blossomBase n s.blossoms b, hbLt'⟩ m0.1 hm0
                obtain ⟨_, _, hsym2⟩ := hmValid.2 ⟨r, hrLt⟩ mFin.1 hmEq
                rw [hbaseEq, hsym2] at hsym
                have hrb : r = blossomBase n s.blossoms b := Option.some.inj hsym
                have hsr := (hlam.2.2 v).2.2.2 ⟨r, hrLt⟩ hrInBv
                dsimp only at hsr
                obtain ⟨vb, hvb⟩ := hb
                rw [hs'Surf] at hvb
                have hsb := (hlam.2.2 vb).2.2.2 ⟨blossomBase n s.blossoms b,
                  hbLt'⟩ (hvb.symm ▸ hbIn')
                dsimp only at hsb
                exact hbv_eq (by rw [← hvb, ← hsb, ← hrb, hsr])
              have hneBv0 : s.surface.getD m0.1 m0.1 ≠ bv := by
                intro heq
                have hbaseEq : m0.1 = r := by rw [hmBase0, heq]
                obtain ⟨_, _, hsym⟩ := hmValid.2 ⟨blossomBase n s.blossoms b, hbLt'⟩ m0.1 hm0
                rw [hbaseEq, hmEq] at hsym
                have hmb : mFin.1 = blossomBase n s.blossoms b := Option.some.inj hsym
                obtain ⟨vb, hvb⟩ := hb
                rw [hs'Surf] at hvb
                have hsb := (hlam.2.2 vb).2.2.2 ⟨blossomBase n s.blossoms b,
                  hbLt'⟩ (hvb.symm ▸ hbIn')
                dsimp only at hsb
                exact hbm_eq (by rw [← hvb, ← hsb, ← hmb, ← hbmEq])
              have hbm0Lt : s.surface.getD m0.1 m0.1 < 2 * n :=
                lt_two_mul_of_isActiveBlossom (hlam.2.2 m0).1
              refine ⟨hpeB.trans a1, hrtB.trans a2, m0, hm0, hne0, ?_, hmBase0⟩
              rw [hlv' _ hbm0Lt]; simp only [hneBm0, hneBv0, ↓reduceIte]; exact hlbm0
            · intro h1' hsome
              rw [hlblB] at h1'
              obtain ⟨m0, hm0, hne0, hlbm0, hpe0, hrt0, hd0, heven0⟩ := h4 h1' hsome
              have hbm0Lt : s.surface.getD m0.1 m0.1 < 2 * n :=
                lt_two_mul_of_isActiveBlossom (hlam.2.2 m0).1
              have hneBm0 : s.surface.getD m0.1 m0.1 ≠ bm := fun heq ↦ by
                rw [heq, hbmEq] at hlbm0; omega
              have hneBv0 : s.surface.getD m0.1 m0.1 ≠ bv := fun heq ↦ by
                rw [heq] at hlbm0; omega
              refine ⟨m0, hm0, hne0,
                by rw [hlv' _ hbm0Lt]; simp only [hneBm0, hneBv0, ↓reduceIte]; exact hlbm0,
                hpeB.trans hpe0,
                by rw [hrtB, hrt' _ hbm0Lt]; simp only [hneBm0, hneBv0, ↓reduceIte]; exact hrt0,
                by simp only [hbm_eq, hbv_eq, hneBm0, hneBv0, ↓reduceIte]; exact hd0,
                by simp only [hbm_eq, hbv_eq, ↓reduceIte]; exact heven0⟩
            · intro h2'
              rw [hlblB] at h2'
              obtain ⟨⟨p0, q0, hpe0, hne0, hqB, hlbp0, hadj0, htight0, hrt0, hd0, hodd0⟩,
                ⟨m0, hm0, hneM, hlbm0, hmBase0, hpeM⟩⟩ := h5 h2'
              have hbp0Lt : s.surface.getD p0.1 p0.1 < 2 * n :=
                lt_two_mul_of_isActiveBlossom (hlam.2.2 p0).1
              have hbm0Lt : s.surface.getD m0.1 m0.1 < 2 * n :=
                lt_two_mul_of_isActiveBlossom (hlam.2.2 m0).1
              have hbpNeBm : s.surface.getD p0.1 p0.1 ≠ bm := fun heq ↦ by
                rw [heq, hbmEq] at hlbp0; omega
              have hbpNeBv : s.surface.getD p0.1 p0.1 ≠ bv := fun heq ↦ by
                rw [heq] at hlbp0; omega
              have hbmNeBm0 : s.surface.getD m0.1 m0.1 ≠ bm := fun heq ↦ by
                rw [heq, hbmEq] at hlbm0; omega
              have hbmNeBv0 : s.surface.getD m0.1 m0.1 ≠ bv := fun heq ↦ by
                rw [heq] at hlbm0; omega
              refine ⟨⟨p0, q0, hpeB.trans hpe0, hne0, hqB,
                by rw [hlv' _ hbp0Lt]; simp only [hbpNeBm, hbpNeBv, ↓reduceIte]; exact hlbp0,
                hadj0, htight0,
                by rw [hrtB, hrt' _ hbp0Lt]; simp only [hbpNeBm, hbpNeBv, ↓reduceIte]; exact hrt0,
                by simp only [hbm_eq, hbv_eq, hbpNeBm, hbpNeBv, ↓reduceIte]; exact hd0,
                by simp only [hbm_eq, hbv_eq, ↓reduceIte]; exact hodd0⟩,
                ⟨m0, hm0, hneM,
                  by rw [hlv' _ hbm0Lt]; simp only [hbmNeBm0, hbmNeBv0, ↓reduceIte]; exact hlbm0,
                  hmBase0,
                  by rw [hpe' _ hbm0Lt]; simp only [hbmNeBm0, hbmNeBv0, ↓reduceIte]; exact hpeM⟩⟩
  have hOuterGt : outerVertsCard n s + 1 ≤ outerVertsCard n s' := by
    unfold outerVertsCard
    rw [hs'Surf]
    let A := Finset.univ.filter fun x : Fin n ↦ s.label.getD (s.surface.getD x.1 x.1) 0 = 1
    let A' := Finset.univ.filter fun x : Fin n ↦ s'.label.getD (s.surface.getD x.1 x.1) 0 = 1
    have hsub : A ⊂ A' := by
      rw [Finset.ssubset_iff_of_subset]
      · refine ⟨mFin, ?_, ?_⟩
        · simp only [A', Finset.mem_filter, Finset.mem_univ, true_and]
          rw [hlv' _ (lt_two_mul_of_isActiveBlossom (hlam.2.2 mFin).1), ← hbmEq]
          simp only [↓reduceIte]
        · simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]; omega
      · intro x hx
        simp only [A, A', Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
        have hsxLt : s.surface.getD x.1 x.1 < 2 * n := lt_two_mul_of_isActiveBlossom (hlam.2.2 x).1
        rw [hlv' _ hsxLt]
        split_ifs with h1 h2
        · rfl
        · rw [h2] at hx; omega
        · exact hx
    exact Finset.card_lt_card hsub
  have hOuterLe : outerVertsCard n s' ≤ n := by
    unfold outerVertsCard
    simpa [Fintype.card_fin] using Finset.card_filter_le (Finset.univ : Finset (Fin n)) _
  have hNonOuterLe : nonOuterBlossomsCard n s' ≤ nonOuterBlossomsCard n s := by
    unfold nonOuterBlossomsCard
    rw [hs'Bl, hs'Surf]
    refine Finset.card_le_card fun k hk ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
    cases hget : s.blossoms.getD k.1 none with
    | none => rw [hget] at hk; cases hk
    | some r0 =>
      simp only [hget, decide_eq_true_eq] at hk ⊢
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, ⟨hr0Lt, _, _⟩, _, _⟩ := hrec k r0 hget
      have hsr0Lt : s.surface.getD r0.base r0.base < 2 * n :=
        lt_two_mul_of_isActiveBlossom (hlam.2.2 ⟨r0.base, hr0Lt⟩).1
      rw [hlv' _ hsr0Lt] at hk
      intro hl1
      split_ifs at hk with h1 h2
      · exact hk rfl
      · rw [h2] at hl1; omega
      · exact hk hl1
  exact ⟨hrun', rfl, by unfold phasePhi; dsimp only [n] at hOuterGt hOuterLe hNonOuterLe; omega⟩

/-! ### Helper for Ancestor/Descendant Relation via `pathFromRoot` -/

/-- Membership of `b ≠ c` in `pathFromRoot` coincides with membership in the parent path. -/
theorem pathFromRoot_mem_iff_parent {inst : MinWeightPMInst} {s : BlossomState}
    {depth : ℕ → ℕ}
    (hdepth : ∀ b, IsSurfaceBlossom inst.cost.length s b →
      let baseB := blossomBase inst.cost.length s.blossoms b
      (∃ hb : baseB < inst.cost.length,
        (⟨baseB, hb⟩ : Fin inst.cost.length) ∈ blossomVertSet inst.cost.length s.blossoms b ∧
        ∀ w : Fin inst.cost.length, w ∈ blossomVertSet inst.cost.length s.blossoms b →
          s.mate.getD baseB none ≠ some w.1) ∧
      (s.mate.getD baseB none = none →
        s.label.getD b 0 = 1 ∧ s.parentEdge.getD b none = none ∧
        s.root.getD b b = b ∧ depth b = 0) ∧
      (s.label.getD b 0 = 0 →
        s.parentEdge.getD b none = none ∧ s.root.getD b b = b ∧
        ∃ m : Fin inst.cost.length, s.mate.getD baseB none = some m.1 ∧
          let bm := s.surface.getD m.1 m.1
          bm ≠ b ∧ s.label.getD bm 0 = 0 ∧
          m.1 = blossomBase inst.cost.length s.blossoms bm) ∧
      (s.label.getD b 0 = 1 → (s.mate.getD baseB none).isSome →
        ∃ m : Fin inst.cost.length, s.mate.getD baseB none = some m.1 ∧
          let bm := s.surface.getD m.1 m.1
          bm ≠ b ∧ s.label.getD bm 0 = 2 ∧ s.parentEdge.getD b none = some (m.1, baseB) ∧
          s.root.getD b b = s.root.getD bm bm ∧ depth b = depth bm + 1 ∧ Even (depth b)) ∧
      (s.label.getD b 0 = 2 →
        (∃ p q : Fin inst.cost.length, s.parentEdge.getD b none = some (p.1, q.1) ∧
          let bp := s.surface.getD p.1 p.1
          bp ≠ b ∧ q ∈ blossomVertSet inst.cost.length s.blossoms b ∧ s.label.getD bp 0 = 1 ∧
          (pmGraph inst).Adj p q ∧ isTightEdge inst.cost s.y p.1 q.1 = true ∧
          s.root.getD b b = s.root.getD bp bp ∧ depth b = depth bp + 1 ∧ Odd (depth b)) ∧
        (∃ m : Fin inst.cost.length, s.mate.getD baseB none = some m.1 ∧
          let bm := s.surface.getD m.1 m.1
          bm ≠ b ∧ s.label.getD bm 0 = 1 ∧
          m.1 = blossomBase inst.cost.length s.blossoms bm ∧
          s.parentEdge.getD bm none = some (baseB, m.1))))
    {c p b : ℕ}
    (hc : IsSurfaceBlossom inst.cost.length s c)
    (hlc : s.label.getD c 0 = 1 ∨ s.label.getD c 0 = 2)
    (hp : IsSurfaceBlossom inst.cost.length s p)
    (hlp : s.label.getD p 0 = 1 ∨ s.label.getD p 0 = 2)
    (hpar : parentBlossom s c = some p)
    (hd : depth c = depth p + 1)
    (hne : b ≠ c) :
    b ∈ pathFromRoot inst.cost.length s c ↔ b ∈ pathFromRoot inst.cost.length s p := by
  set n := inst.cost.length
  obtain ⟨_, hlenC, _, hlastC, _, _, hconC⟩ := pathFromRoot_spec hdepth hc hlc
  obtain ⟨_, hlenP, _, hlastP, _, _, hconP⟩ := pathFromRoot_spec hdepth hp hlp
  set Pc := pathFromRoot n s c
  set Pp := pathFromRoot n s p
  have hPcLast : Pc[depth c]'(by omega) = c := by
    rw [← List.getD_eq_getElem _ 0 (by omega)]; exact hlastC
  have hPpLast : Pp[depth p]'(by omega) = p := by
    rw [← List.getD_eq_getElem _ 0 (by omega)]; exact hlastP
  have hPcParent : Pc[depth p]'(by omega) = p := by
    have h1 := hconC (depth p) (by omega)
    have hidx : depth p + 1 = depth c := by omega
    have hget : Pc[depth p + 1]'(by omega) = c := by
      simpa only [hidx] using hPcLast
    rw [hget, hpar] at h1
    exact (Option.some.inj h1).symm
  have hagree : ∀ t ≤ depth p, Pc[depth p - t]'(by omega) = Pp[depth p - t]'(by omega) := by
    intro t
    induction t with
    | zero => intro _; simp only [Nat.sub_zero]; rw [hPcParent, hPpLast]
    | succ k ih =>
      intro hk
      have hprev := ih (by omega)
      have h1 := hconC (depth p - (k + 1)) (by omega)
      have h2 := hconP (depth p - (k + 1)) (by omega)
      have hidx : depth p - (k + 1) + 1 = depth p - k := by omega
      have h1' : parentBlossom s (Pc[depth p - k]'(by omega)) =
          some (Pc[depth p - (k + 1)]'(by omega)) := by
        simpa only [hidx] using h1
      have h2' : parentBlossom s (Pp[depth p - k]'(by omega)) =
          some (Pp[depth p - (k + 1)]'(by omega)) := by
        simpa only [hidx] using h2
      rw [hprev, h2'] at h1'
      exact (Option.some.inj h1').symm
  have hEq : ∀ i (hi : i < Pp.length), Pc[i]'(by omega) = Pp[i]'hi := fun i hi ↦ by
    have h := hagree (depth p - i) (by omega)
    have hidx : depth p - (depth p - i) = i := by omega
    simpa only [hidx] using h
  constructor
  · intro hb
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hb
    by_cases hlt : i < Pp.length
    · rw [hEq i hlt]; exact List.getElem_mem hlt
    · have hiEq : i = depth c := by omega
      subst hiEq; exact absurd hPcLast hne
  · intro hb
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hb
    rw [← hEq i hi]; exact List.getElem_mem (by omega)

/-- Every tree surface blossom appears in its own `pathFromRoot`. -/
theorem self_mem_pathFromRoot {inst : MinWeightPMInst} {s : BlossomState}
    {depth : ℕ → ℕ}
    (hdepth : ∀ b, IsSurfaceBlossom inst.cost.length s b →
      let baseB := blossomBase inst.cost.length s.blossoms b
      (∃ hb : baseB < inst.cost.length,
        (⟨baseB, hb⟩ : Fin inst.cost.length) ∈ blossomVertSet inst.cost.length s.blossoms b ∧
        ∀ w : Fin inst.cost.length, w ∈ blossomVertSet inst.cost.length s.blossoms b →
          s.mate.getD baseB none ≠ some w.1) ∧
      (s.mate.getD baseB none = none →
        s.label.getD b 0 = 1 ∧ s.parentEdge.getD b none = none ∧
        s.root.getD b b = b ∧ depth b = 0) ∧
      (s.label.getD b 0 = 0 →
        s.parentEdge.getD b none = none ∧ s.root.getD b b = b ∧
        ∃ m : Fin inst.cost.length, s.mate.getD baseB none = some m.1 ∧
          let bm := s.surface.getD m.1 m.1
          bm ≠ b ∧ s.label.getD bm 0 = 0 ∧
          m.1 = blossomBase inst.cost.length s.blossoms bm) ∧
      (s.label.getD b 0 = 1 → (s.mate.getD baseB none).isSome →
        ∃ m : Fin inst.cost.length, s.mate.getD baseB none = some m.1 ∧
          let bm := s.surface.getD m.1 m.1
          bm ≠ b ∧ s.label.getD bm 0 = 2 ∧ s.parentEdge.getD b none = some (m.1, baseB) ∧
          s.root.getD b b = s.root.getD bm bm ∧ depth b = depth bm + 1 ∧ Even (depth b)) ∧
      (s.label.getD b 0 = 2 →
        (∃ p q : Fin inst.cost.length, s.parentEdge.getD b none = some (p.1, q.1) ∧
          let bp := s.surface.getD p.1 p.1
          bp ≠ b ∧ q ∈ blossomVertSet inst.cost.length s.blossoms b ∧ s.label.getD bp 0 = 1 ∧
          (pmGraph inst).Adj p q ∧ isTightEdge inst.cost s.y p.1 q.1 = true ∧
          s.root.getD b b = s.root.getD bp bp ∧ depth b = depth bp + 1 ∧ Odd (depth b)) ∧
        (∃ m : Fin inst.cost.length, s.mate.getD baseB none = some m.1 ∧
          let bm := s.surface.getD m.1 m.1
          bm ≠ b ∧ s.label.getD bm 0 = 1 ∧
          m.1 = blossomBase inst.cost.length s.blossoms bm ∧
          s.parentEdge.getD bm none = some (baseB, m.1))))
    {b : ℕ} (hb : IsSurfaceBlossom inst.cost.length s b)
    (hlb : s.label.getD b 0 = 1 ∨ s.label.getD b 0 = 2) :
    b ∈ pathFromRoot inst.cost.length s b := by
  obtain ⟨_, hlen, _, hlast, _, _, _⟩ := pathFromRoot_spec hdepth hb hlb
  have hget : (pathFromRoot inst.cost.length s b)[depth b]'(by omega) = b := by
    rw [← List.getD_eq_getElem _ 0 (by omega)]; exact hlast
  have hmem : (pathFromRoot inst.cost.length s b)[depth b]'(by omega) ∈
      pathFromRoot inst.cost.length s b :=
    List.getElem_mem (l := pathFromRoot inst.cost.length s b) (by omega)
  rwa [hget] at hmem


end Papers.arxiv_2002_10627
