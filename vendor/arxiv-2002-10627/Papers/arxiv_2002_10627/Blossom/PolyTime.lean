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

public import Papers.arxiv_2002_10627.Blossom.PolyTimeEnc

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith

/-!
# Polynomial-Time Computability of Edmonds' Weighted Blossom Algorithm

This module proves that `blossomStep`, `edmondsFinalState`, `matchingDoubleCost`, and
`decideMinWeightPM` are all `ComputableInPolyTime` on `encMinWeightPMInst`, using linear bit-size
growth (`+ 4` bits per dual update) over the `2n² + 6n + 2` iterations of `edmondsFinalState`.
-/

public section

namespace Papers.arxiv_2002_10627

open Turing.MultiTapeTM
open Turing.MultiTapeTM.ComputableInPolyTime

/-! ### Poly-Time Computability of the Remaining Primal-Dual Operations -/

/-- `doShrink` is poly-time. -/
theorem cpt_doShrink :
    ComputableInPolyTime
      (fun p : (ℕ × BlossomState) × (ℕ × ℕ) ↦ doShrink p.1.1 p.1.2 p.2.1 p.2.2)
      (encPair (encPair encUnary encBlossomState) (encPair encUnary encUnary))
      encBlossomState := by
  simp only [doShrink_eq]
  let encNS := encPair encUnary encBlossomState
  let encE := encPair encUnary encUnary
  let encP := encPair encNS encE
  have hNS := fst encNS encE
  have hUV := snd encNS encE
  have hN := (fst encUnary encBlossomState).comp hNS
  have h2N := unary_mul.comp ((const 2).prod hN)
  have hS := (snd encUnary encBlossomState).comp hNS
  have hU := (fst encUnary encUnary).comp hUV
  have hV := (snd encUnary encUnary).comp hUV
  have hSurf := cpt_state_surface.comp hS
  have hBu := cpt_listGetD_self hSurf hU
  have hBv := cpt_listGetD_self hSurf hV
  have hPathU := cpt_pathFromRoot.comp (hNS.prod hBu)
  have hPathV := cpt_pathFromRoot.comp (hNS.prod hBv)
  have hL := cpt_commonPrefixLen hPathU hPathV
  have hLm1 := unary_sub.comp (hL.prod (const 1))
  have hA : ComputableInPolyTime
      (fun p : (ℕ × BlossomState) × (ℕ × ℕ) ↦
        (pathFromRoot p.1.1 p.1.2 (p.1.2.surface.getD p.2.1 p.2.1)).getD
          (commonPrefixLen (pathFromRoot p.1.1 p.1.2 (p.1.2.surface.getD p.2.1 p.2.1))
            (pathFromRoot p.1.1 p.1.2 (p.1.2.surface.getD p.2.2 p.2.2)) - 1)
          (p.1.2.surface.getD p.2.1 p.2.1)) encP encUnary := by
    have hlt := unary_lt.comp (hLm1.prod ((length_list encUnary).comp hPathU))
    have h := cpt_iteP hlt (listGetDWithInput hPathU hLm1 0) hBu
    refine cpt_congr h fun p ↦ ?_
    dsimp only [Function.comp_apply]
    by_cases hc : commonPrefixLen (pathFromRoot p.1.1 p.1.2 (p.1.2.surface.getD p.2.1 p.2.1))
        (pathFromRoot p.1.1 p.1.2 (p.1.2.surface.getD p.2.2 p.2.2)) - 1 <
        (pathFromRoot p.1.1 p.1.2 (p.1.2.surface.getD p.2.1 p.2.1)).length
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hc),
        List.getD_eq_getElem _ _ hc, List.getD_eq_getElem _ _ hc]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hc),
        List.getD_eq_default _ _ (Nat.le_of_not_lt hc)]
  have hDownU := listDropWithInput hPathU hLm1
  have hDownV := listDropWithInput hPathV hL
  have hDownVRev := (listReverse encUnary).comp hDownV
  have hCycle := (listAppend encUnary).comp (hDownU.prod hDownVRev)
  have hBrU := cpt_mapWithInput' (listDropWithInput hDownU (const 1))
    (optionGetDWithInput
      (listGetDWithInput (cpt_state_parentEdge.comp (hS.comp (fst encP encUnary)))
        (snd encP encUnary) none) (const (0, 0)))
  have hBrV :=
    let he := optionGetDWithInput
      (listGetDWithInput (cpt_state_parentEdge.comp (hS.comp (fst encP encUnary)))
        (snd encP encUnary) none) (const (0, 0))
    cpt_mapWithInput' hDownVRev
      (((snd encUnary encUnary).comp he).prod ((fst encUnary encUnary).comp he))
  have hCycleBr := (listAppend encE).comp
    (((listAppend encE).comp (hBrU.prod ((cons encE).comp (hUV.prod (const []))))).prod hBrV)
  have hSlot := cpt_allocBlossomSlot.comp (hN.prod (cpt_state_blossoms.comp hS))
  have hNewId := unary_add.comp (hN.prod hSlot)
  have hVerts := cpt_mapWithInput' (range.comp hN)
    (cpt_natMem (hCycle.comp (fst encP encUnary))
      (cpt_listGetD_self (hSurf.comp (fst encP encUnary)) (snd encP encUnary)))
  have hBase := cpt_blossomBase.comp ((hN.prod (cpt_state_blossoms.comp hS)).prod hA)
  have hRecB := cpt_blossomRec_mk (const (0 : ℤ)) hCycle hCycleBr hVerts hBase
  have hBl' := cpt_listSet (cpt_state_blossoms.comp hS) hSlot
    ((optionSome encBlossomRec).comp hRecB)
  have hSurf' := cpt_mapWithInput' (range.comp hN)
    (ComputableInPolyTime.ite (listGetDWithInput (hVerts.comp (fst encP encUnary))
        (snd encP encUnary) false)
      (hNewId.comp (fst encP encUnary))
      (cpt_listGetD_self (hSurf.comp (fst encP encUnary)) (snd encP encUnary)))
  have hLbl' := cpt_mapWithInput' (range.comp h2N)
    (cpt_iteP ((snd encP encUnary).decide_eq' (hNewId.comp (fst encP encUnary))) (const 1)
      (ComputableInPolyTime.ite (cpt_natMem (hCycle.comp (fst encP encUnary)) (snd encP encUnary))
        (const 0)
        (listGetDWithInput (cpt_state_label.comp (hS.comp (fst encP encUnary)))
          (snd encP encUnary) 0)))
  have hPe' := cpt_listSet (cpt_state_parentEdge.comp hS) hNewId
    (listGetDWithInput (cpt_state_parentEdge.comp hS) hA none)
  have hRootA := cpt_listGetD_self (cpt_state_root.comp hS) hA
  have hRoot1 :=
    let hr := cpt_listGetD_self (cpt_state_root.comp (hS.comp (fst encP encUnary)))
      (snd encP encUnary)
    cpt_mapWithInput' (range.comp h2N)
      (ComputableInPolyTime.ite
        (bool_or.comp ((hr.decide_eq' (hA.comp (fst encP encUnary))).prod
          ((snd encP encUnary).decide_eq' (hNewId.comp (fst encP encUnary)))))
        (hNewId.comp (fst encP encUnary)) hr)
  have hRoot' := cpt_iteP (hRootA.decide_eq' hA) hRoot1
    (cpt_listSet (cpt_state_root.comp hS) hNewId hRootA)
  have hAll := cpt_blossomState_mk (cpt_state_mate.comp hS) (cpt_state_y.comp hS)
    hBl' hSurf' hLbl' hPe' hRoot' (cpt_state_done.comp hS)
  refine cpt_congr hAll fun ⟨⟨n, s⟩, ⟨u, v⟩⟩ ↦ rfl

/-- `doExpand` is poly-time. -/
theorem cpt_doExpand :
    ComputableInPolyTime
      (fun p : (ℕ × BlossomState) × ℕ ↦ doExpand p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary encBlossomState) encUnary) encBlossomState := by
  let encNS := encPair encUnary encBlossomState
  let encP := encPair encNS encUnary
  let encE := encPair encUnary encUnary
  let encU3 := encPair (encOption encE) encUnary
  let encU2 := encPair encUnary encU3
  let encU := encPair encUnary encU2
  have hNS := fst encNS encUnary
  have hN := (fst encUnary encBlossomState).comp hNS
  have hS := (snd encUnary encBlossomState).comp hNS
  have hB := snd encNS encUnary
  have hSlot := listGetDWithInput (cpt_state_blossoms.comp hS) (unary_sub.comp (hB.prod hN)) none
  let encQ := encPair encP encBlossomRec
  have hQp := fst encP encBlossomRec
  have hQr := snd encP encBlossomRec
  have hQn := hN.comp hQp
  have hQ2n := unary_mul.comp ((const 2).prod hQn)
  have hQs := hS.comp hQp
  have hQb := hB.comp hQp
  have hRsub := cpt_blossomRec_sub.comp hQr
  have hRbr := cpt_blossomRec_bridge.comp hQr
  have hL := (length_list encUnary).comp hRsub
  have hEntry := optionGetDWithInput
    (listGetDWithInput (cpt_state_parentEdge.comp hQs) hQb none) (const (0, 0))
  have hRt := cpt_listGetD_self (cpt_state_root.comp hQs) hQb
  have hJ := cpt_findIdxDefault' hRsub
    (cpt_blossomVerts.comp
      ((((hQn.comp (fst encQ encUnary)).prod
        ((cpt_state_blossoms.comp hQs).comp (fst encQ encUnary))).prod (snd encQ encUnary)).prod
        (((snd encUnary encUnary).comp hEntry).comp (fst encQ encUnary))))
  have hFirst := (cons encU).comp
    (((listGetDWithInput hRsub hJ 0).prod
      ((const 2).prod (((optionSome encE).comp hEntry).prod hRt))).prod (const []))
  have hFwd :=
    let hT := unary_add.comp ((hJ.comp (fst encQ encUnary)).prod (snd encQ encUnary))
    let hNext := listGetDWithInput (hRsub.comp (fst encQ encUnary))
      (unary_mod.comp ((unary_add.comp (hT.prod (const 1))).prod (hL.comp (fst encQ encUnary)))) 0
    let hE := listGetDWithInput (hRbr.comp (fst encQ encUnary)) hT (0, 0)
    let hLbl := cpt_iteP
      ((unary_mod.comp ((snd encQ encUnary).prod (const 2))).decide_eq' (const 0))
      (const (encOut := encUnary) 1) (const (encOut := encUnary) 2)
    cpt_mapWithInput' (range.comp (unary_sub.comp (hL.prod hJ)))
      (hNext.prod (hLbl.prod (((optionSome encE).comp hE).prod (hRt.comp (fst encQ encUnary)))))
  have hBwd :=
    let hT := unary_sub.comp
      ((unary_sub.comp ((hJ.comp (fst encQ encUnary)).prod (const 1))).prod (snd encQ encUnary))
    let hNext := listGetDWithInput (hRsub.comp (fst encQ encUnary)) hT 0
    let hE := listGetDWithInput (hRbr.comp (fst encQ encUnary)) hT (0, 0)
    let hErev := ((snd encUnary encUnary).comp hE).prod ((fst encUnary encUnary).comp hE)
    let hLbl := cpt_iteP
      ((unary_mod.comp ((snd encQ encUnary).prod (const 2))).decide_eq' (const 0))
      (const (encOut := encUnary) 1) (const (encOut := encUnary) 2)
    cpt_mapWithInput' (range.comp hJ)
      (hNext.prod (hLbl.prod (((optionSome encE).comp hErev).prod (hRt.comp (fst encQ encUnary)))))
  have hUpdates := cpt_iteP (hJ.decide_eq' (const 0)) hFirst
    (cpt_iteP ((unary_mod.comp (hJ.prod (const 2))).decide_eq' (const 1))
      ((listAppend encU).comp (hFirst.prod hFwd))
      ((listAppend encU).comp (hFirst.prod hBwd)))
  have hBl' := cpt_listSet (cpt_state_blossoms.comp hQs) (unary_sub.comp (hQb.prod hQn))
    (const none)
  have hSurf' :=
    let hcur := cpt_listGetD_self ((cpt_state_surface.comp hQs).comp (fst encQ encUnary))
      (snd encQ encUnary)
    let hfind := cpt_findWithInput' (hRsub.comp (fst encQ encUnary))
      (cpt_blossomVerts.comp
        ((((hQn.comp ((fst encQ encUnary).comp (fst (encPair encQ encUnary) encUnary))).prod
          (hBl'.comp ((fst encQ encUnary).comp (fst (encPair encQ encUnary) encUnary)))).prod
          (snd (encPair encQ encUnary) encUnary)).prod
          ((snd encQ encUnary).comp (fst (encPair encQ encUnary) encUnary))))
    cpt_mapWithInput' (range.comp hQn)
      (cpt_iteP (hcur.decide_eq' (hQb.comp (fst encQ encUnary)))
        (optionGetDWithInput hfind (snd encQ encUnary)) hcur)
  have hFindU := cpt_findWithInput' (hUpdates.comp (fst encQ encUnary))
    (((fst encUnary encU2).comp (snd (encPair encQ encUnary) encU)).decide_eq'
      ((snd encQ encUnary).comp (fst (encPair encQ encUnary) encU)))
  have hCondReset := bool_or.comp
    (((snd encQ encUnary).decide_eq' (hQb.comp (fst encQ encUnary))).prod
      (cpt_natMem (hRsub.comp (fst encQ encUnary)) (snd encQ encUnary)))
  have hLbl' := cpt_mapWithInput' (range.comp hQ2n)
    (cpt_optionMatch' hFindU
      (ComputableInPolyTime.ite hCondReset (const 0)
        (listGetDWithInput ((cpt_state_label.comp hQs).comp (fst encQ encUnary))
          (snd encQ encUnary) 0))
      ((fst encUnary encU3).comp ((snd encUnary encU2).comp (snd (encPair encQ encUnary) encU))))
  have hPe' := cpt_mapWithInput' (range.comp hQ2n)
    (cpt_optionMatch' hFindU
      (ComputableInPolyTime.ite hCondReset (const none)
        (listGetDWithInput ((cpt_state_parentEdge.comp hQs).comp (fst encQ encUnary))
          (snd encQ encUnary) none))
      ((fst (encOption encE) encUnary).comp
        ((snd encUnary encU3).comp ((snd encUnary encU2).comp (snd (encPair encQ encUnary) encU)))))
  have hRt' := cpt_mapWithInput' (range.comp hQ2n)
    (cpt_optionMatch' hFindU
      (ComputableInPolyTime.ite hCondReset (snd encQ encUnary)
        (cpt_listGetD_self ((cpt_state_root.comp hQs).comp (fst encQ encUnary))
          (snd encQ encUnary)))
      ((snd (encOption encE) encUnary).comp
        ((snd encUnary encU3).comp ((snd encUnary encU2).comp (snd (encPair encQ encUnary) encU)))))
  have hBody := cpt_blossomState_mk (cpt_state_mate.comp hQs) (cpt_state_y.comp hQs)
    hBl' hSurf' hLbl' hPe' hRt' (cpt_state_done.comp hQs)
  have hAll := cpt_optionMatch' hSlot hS hBody
  refine cpt_congr hAll fun ⟨⟨n, s⟩, b⟩ ↦ ?_
  simp only [doExpand_eq]
  dsimp only [Function.comp_apply]
  cases s.blossoms.getD (b - n) none with
  | none => rfl
  | some r =>
    dsimp only
    congr 1
    · apply List.map_congr_left; intro c _
      cases List.find? _ _ <;> rfl
    · apply List.map_congr_left; intro c _
      cases List.find? _ _ <;> rfl
    · apply List.map_congr_left; intro c _
      cases List.find? _ _ <;> rfl

/-- `deltaCandidates` is poly-time. -/
theorem cpt_deltaCandidates :
    ComputableInPolyTime
      (fun p : List (List (Option ℕ)) × BlossomState ↦ deltaCandidates p.1 p.2)
      (encPair (encList (encList (encOption encNat))) encBlossomState)
      (encList (encOption encIntBin)) := by
  let encC := encList (encList (encOption encNat))
  let encP := encPair encC encBlossomState
  have hCost := fst encC encBlossomState
  have hS := snd encC encBlossomState
  have hN := (length_list (encList (encOption encNat))).comp hCost
  have hC12 :=
    let encPU := encPair encP encUnary
    let hP' := fst encP encUnary
    let hU := snd encP encUnary
    let hBu := cpt_listGetD_self (cpt_state_surface.comp (hS.comp hP')) hU
    let hLbu := listGetDWithInput (cpt_state_label.comp (hS.comp hP')) hBu 0
    let encPUV := encPair encPU encUnary
    let hPU' := fst encPU encUnary
    let hV := snd encPU encUnary
    let hBu' := hBu.comp hPU'
    let hBv := cpt_listGetD_self (cpt_state_surface.comp (hS.comp (hP'.comp hPU'))) hV
    let hSl := cpt_edgeSlack.comp
      ((((hCost.comp (hP'.comp hPU')).prod (cpt_state_y.comp (hS.comp (hP'.comp hPU')))).prod
        (hU.comp hPU')).prod hV)
    let hLbv := listGetDWithInput
      (cpt_state_label.comp (hS.comp (hP'.comp (hPU'.comp (fst encPUV encIntBin)))))
      (hBv.comp (fst encPUV encIntBin)) 0
    let hSlBody := cpt_iteP (hLbv.decide_eq' (const 1))
      ((optionSome encIntBin).comp (cpt_halfNonneg.comp (snd encPUV encIntBin)))
      (cpt_iteP (hLbv.decide_eq' (const 0))
        ((optionSome encIntBin).comp (snd encPUV encIntBin)) (const none))
    let hInner := cpt_mapWithInput' (range.comp (hN.comp hP'))
      (cpt_iteP (hBu'.decide_eq' hBv) (const none)
        (cpt_optionMatch' hSl (const none) hSlBody))
    cpt_flatMapWithInput' (range.comp hN) (cpt_iteP (hLbu.decide_eq' (const 1)) hInner (const []))
  have hC3 :=
    let encPK := encPair encP encUnary
    let hP' := fst encP encUnary
    let hK := snd encP encUnary
    let hNK := unary_add.comp ((hN.comp hP').prod hK)
    let hLb := listGetDWithInput (cpt_state_label.comp (hS.comp hP')) hNK 0
    let hSlot := listGetDWithInput (cpt_state_blossoms.comp (hS.comp hP')) hK none
    let hBody := (optionSome encIntBin).comp
      (cpt_halfNonneg.comp (cpt_blossomRec_z.comp (snd encPK encBlossomRec)))
    cpt_mapWithInput' (range.comp hN)
      (cpt_iteP (hLb.decide_eq' (const 2)) (cpt_optionMatch' hSlot (const none) hBody) (const none))
  have hAll := (listAppend (encOption encIntBin)).comp (hC12.prod hC3)
  refine cpt_congr hAll fun ⟨cost, s⟩ ↦ ?_
  simp only [deltaCandidates_eq]
  dsimp only [Function.comp_apply]
  congr 1
  · apply List.flatMap_congr; intro u _
    by_cases hbu : s.label.getD (s.surface.getD u u) 0 = 1
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hbu), ite_eq_left_of_eq_true _ _ (eq_true hbu)]
      apply List.map_congr_left; intro v _
      by_cases hsame : s.surface.getD u u = s.surface.getD v v
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hsame),
          ite_eq_left_of_eq_true _ _ (eq_true hsame)]
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hsame),
          ite_eq_right_of_eq_false _ _ (eq_false hsame)]
        cases edgeSlack cost s.y u v with
        | none => rfl
        | some sl => rfl
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hbu),
        ite_eq_right_of_eq_false _ _ (eq_false hbu)]
  · apply List.map_congr_left; intro k _
    by_cases hk : s.label.getD (cost.length + k) 0 = 2
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hk), ite_eq_left_of_eq_true _ _ (eq_true hk)]
      cases s.blossoms.getD k none <;> rfl
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hk),
        ite_eq_right_of_eq_false _ _ (eq_false hk)]

/-- `computeDelta` is poly-time. -/
theorem cpt_computeDelta :
    ComputableInPolyTime
      (fun p : List (List (Option ℕ)) × BlossomState ↦ computeDelta p.1 p.2)
      (encPair (encList (encList (encOption encNat))) encBlossomState)
      (encOption encIntBin) :=
  cpt_optMinList.comp cpt_deltaCandidates

/-- `doDualUpdate` is poly-time. -/
theorem cpt_doDualUpdate :
    ComputableInPolyTime
      (fun p : (ℕ × BlossomState) × ℤ ↦ doDualUpdate p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary encBlossomState) encIntBin) encBlossomState := by
  let encNS := encPair encUnary encBlossomState
  let encP := encPair encNS encIntBin
  have hNS := fst encNS encIntBin
  have hN := (fst encUnary encBlossomState).comp hNS
  have hS := (snd encUnary encBlossomState).comp hNS
  have hD := snd encNS encIntBin
  have hY' :=
    let hP' := fst encP encUnary
    let hV := snd encP encUnary
    let hLb := listGetDWithInput (cpt_state_label.comp (hS.comp hP'))
      (cpt_listGetD_self (cpt_state_surface.comp (hS.comp hP')) hV) 0
    let hYv := listGetDWithInput (cpt_state_y.comp (hS.comp hP')) hV (0 : ℤ)
    cpt_mapWithInput' (range.comp hN)
      (cpt_iteP (hLb.decide_eq' (const 1)) (intBin_add' hYv (hD.comp hP'))
        (cpt_iteP (hLb.decide_eq' (const 2)) (intBin_sub' hYv (hD.comp hP')) hYv))
  have hBl' :=
    let encPK := encPair encP encUnary
    let hP' := fst encP encUnary
    let hK := snd encP encUnary
    let hSlot := listGetDWithInput (cpt_state_blossoms.comp (hS.comp hP')) hK none
    let encPKR := encPair encPK encBlossomRec
    let hPK' := fst encPK encBlossomRec
    let hR := snd encPK encBlossomRec
    let hNK := unary_add.comp (((hN.comp hP').comp hPK').prod (hK.comp hPK'))
    let hLb := listGetDWithInput (cpt_state_label.comp ((hS.comp hP').comp hPK')) hNK 0
    let h2D := intBin_mul' (const (encIn := encPKR) (encOut := encIntBin) (2 : ℤ))
      ((hD.comp hP').comp hPK')
    let hRz := cpt_blossomRec_z.comp hR
    let hRsub := cpt_blossomRec_sub.comp hR
    let hRbr := cpt_blossomRec_bridge.comp hR
    let hRv := cpt_blossomRec_verts.comp hR
    let hRbase := cpt_blossomRec_base.comp hR
    let hBody := cpt_iteP (hLb.decide_eq' (const 1))
      ((optionSome encBlossomRec).comp
        (cpt_blossomRec_mk (intBin_add' hRz h2D) hRsub hRbr hRv hRbase))
      (cpt_iteP (hLb.decide_eq' (const 2))
        ((optionSome encBlossomRec).comp
          (cpt_blossomRec_mk (intBin_sub' hRz h2D) hRsub hRbr hRv hRbase))
        ((optionSome encBlossomRec).comp hR))
    cpt_mapWithInput' (range.comp hN) (cpt_optionMatch' hSlot (const none) hBody)
  have hAll := cpt_blossomState_mk (cpt_state_mate.comp hS) hY' hBl'
    (cpt_state_surface.comp hS) (cpt_state_label.comp hS)
    (cpt_state_parentEdge.comp hS) (cpt_state_root.comp hS) (cpt_state_done.comp hS)
  refine cpt_congr hAll fun ⟨⟨n, s⟩, d⟩ ↦ ?_
  simp only [doDualUpdate_eq]
  dsimp only [Function.comp_apply]
  congr 1
  apply List.map_congr_left; intro k _
  cases s.blossoms.getD k none <;> rfl

/-- `blossomStep` is poly-time. -/
theorem cpt_blossomStep :
    ComputableInPolyTime
      (fun p : List (List (Option ℕ)) × BlossomState ↦ blossomStep p.1 p.2)
      (encPair (encList (encList (encOption encNat))) encBlossomState) encBlossomState := by
  let encC := encList (encList (encOption encNat))
  let encP := encPair encC encBlossomState
  let encE := encPair encUnary encUnary
  have hCost := fst encC encBlossomState
  have hS := snd encC encBlossomState
  have hN := (length_list (encList (encOption encNat))).comp hCost
  have hExpFind :=
    let encPK := encPair encP encUnary
    let hP' := fst encP encUnary
    let hK := snd encP encUnary
    let hLb := listGetDWithInput (cpt_state_label.comp (hS.comp hP'))
      (unary_add.comp ((hN.comp hP').prod hK)) 0
    let hSlot := listGetDWithInput (cpt_state_blossoms.comp (hS.comp hP')) hK none
    let hZ0 := cpt_optionMatch' hSlot (const false)
      (intBin_isZero.comp (cpt_blossomRec_z.comp (snd encPK encBlossomRec)))
    cpt_findWithInput' (range.comp hN) (bool_and.comp ((hLb.decide_eq' (const 2)).prod hZ0))
  have hAugFind :=
    let encPU := encPair encP encUnary
    let hP' := (fst encP encUnary).comp (fst encPU encUnary)
    let hU := (snd encP encUnary).comp (fst encPU encUnary)
    let hV := snd encPU encUnary
    let hBu := cpt_listGetD_self (cpt_state_surface.comp (hS.comp hP')) hU
    let hBv := cpt_listGetD_self (cpt_state_surface.comp (hS.comp hP')) hV
    let hLbu := listGetDWithInput (cpt_state_label.comp (hS.comp hP')) hBu 0
    let hLbv := listGetDWithInput (cpt_state_label.comp (hS.comp hP')) hBv 0
    let hRu := cpt_listGetD_self (cpt_state_root.comp (hS.comp hP')) hBu
    let hRv := cpt_listGetD_self (cpt_state_root.comp (hS.comp hP')) hBv
    let hNe := bool_not.comp (hRu.decide_eq' hRv)
    let hT := cpt_isTightEdge.comp
      ((((hCost.comp hP').prod (cpt_state_y.comp (hS.comp hP'))).prod hU).prod hV)
    cpt_findPair' hN (bool_and.comp
      ((bool_and.comp ((bool_and.comp ((hLbu.decide_eq' (const 1)).prod
        (hLbv.decide_eq' (const 1)))).prod hNe)).prod hT))
  have hShrFind :=
    let encPU := encPair encP encUnary
    let hP' := (fst encP encUnary).comp (fst encPU encUnary)
    let hU := (snd encP encUnary).comp (fst encPU encUnary)
    let hV := snd encPU encUnary
    let hBu := cpt_listGetD_self (cpt_state_surface.comp (hS.comp hP')) hU
    let hBv := cpt_listGetD_self (cpt_state_surface.comp (hS.comp hP')) hV
    let hLbu := listGetDWithInput (cpt_state_label.comp (hS.comp hP')) hBu 0
    let hLbv := listGetDWithInput (cpt_state_label.comp (hS.comp hP')) hBv 0
    let hRu := cpt_listGetD_self (cpt_state_root.comp (hS.comp hP')) hBu
    let hRv := cpt_listGetD_self (cpt_state_root.comp (hS.comp hP')) hBv
    let hNe := bool_not.comp (hBu.decide_eq' hBv)
    let hT := cpt_isTightEdge.comp
      ((((hCost.comp hP').prod (cpt_state_y.comp (hS.comp hP'))).prod hU).prod hV)
    cpt_findPair' hN (bool_and.comp
      ((bool_and.comp ((bool_and.comp ((bool_and.comp ((hLbu.decide_eq' (const 1)).prod
        (hLbv.decide_eq' (const 1)))).prod hNe)).prod (hRu.decide_eq' hRv))).prod hT))
  have hGrwFind :=
    let encPU := encPair encP encUnary
    let hP' := (fst encP encUnary).comp (fst encPU encUnary)
    let hU := (snd encP encUnary).comp (fst encPU encUnary)
    let hV := snd encPU encUnary
    let hBu := cpt_listGetD_self (cpt_state_surface.comp (hS.comp hP')) hU
    let hBv := cpt_listGetD_self (cpt_state_surface.comp (hS.comp hP')) hV
    let hLbu := listGetDWithInput (cpt_state_label.comp (hS.comp hP')) hBu 0
    let hLbv := listGetDWithInput (cpt_state_label.comp (hS.comp hP')) hBv 0
    let hT := cpt_isTightEdge.comp
      ((((hCost.comp hP').prod (cpt_state_y.comp (hS.comp hP'))).prod hU).prod hV)
    cpt_findPair' hN (bool_and.comp
      ((bool_and.comp ((hLbu.decide_eq' (const 1)).prod (hLbv.decide_eq' (const 0)))).prod hT))
  have hFail := cpt_blossomState_mk (cpt_state_mate.comp hS) (cpt_state_y.comp hS)
    (cpt_state_blossoms.comp hS) (cpt_state_surface.comp hS) (cpt_state_label.comp hS)
    (cpt_state_parentEdge.comp hS) (cpt_state_root.comp hS) (const (some false))
  have hStep4 := cpt_optionMatch' cpt_computeDelta hFail
    (cpt_doDualUpdate.comp (((hN.comp (fst encP encIntBin)).prod
      (hS.comp (fst encP encIntBin))).prod (snd encP encIntBin)))
  have hStep3 := cpt_optionMatch' hGrwFind hStep4
    (cpt_doGrow.comp (((hN.comp (fst encP encE)).prod (hS.comp (fst encP encE))).prod
      (snd encP encE)))
  have hStep2 := cpt_optionMatch' hShrFind hStep3
    (cpt_doShrink.comp (((hN.comp (fst encP encE)).prod (hS.comp (fst encP encE))).prod
      (snd encP encE)))
  have hStep1 := cpt_optionMatch' hAugFind hStep2
    (cpt_doAugment.comp (((hN.comp (fst encP encE)).prod (hS.comp (fst encP encE))).prod
      (snd encP encE)))
  have hStep0 := cpt_optionMatch' hExpFind hStep1
    (cpt_doExpand.comp (((hN.comp (fst encP encUnary)).prod (hS.comp (fst encP encUnary))).prod
      (unary_add.comp ((hN.comp (fst encP encUnary)).prod (snd encP encUnary)))))
  have hAll := ComputableInPolyTime.ite (optionIsSome (cpt_state_done.comp hS)) hS hStep0
  refine cpt_congr hAll fun ⟨cost, s⟩ ↦ ?_
  simp only [blossomStep_eq]
  dsimp only [Function.comp_apply]
  split_ifs
  · rfl
  · have hEqAug : findPair cost.length (fun u v ↦
        decide (s.label.getD (s.surface.getD u u) 0 = 1) &&
          decide (s.label.getD (s.surface.getD v v) 0 = 1) &&
          !decide (s.root.getD (s.surface.getD u u) (s.surface.getD u u) =
            s.root.getD (s.surface.getD v v) (s.surface.getD v v)) &&
          isTightEdge cost s.y u v) =
        findPair cost.length (fun u v ↦
          decide (s.label.getD (s.surface.getD u u) 0 = 1) &&
            decide (s.label.getD (s.surface.getD v v) 0 = 1) &&
            decide (s.root.getD (s.surface.getD u u) (s.surface.getD u u) ≠
              s.root.getD (s.surface.getD v v) (s.surface.getD v v)) &&
            isTightEdge cost s.y u v) :=
      congrArg (findPair cost.length) (by funext u v; simp only [ne_eq, decide_not])
    have hEqShr : findPair cost.length (fun u v ↦
        decide (s.label.getD (s.surface.getD u u) 0 = 1) &&
          decide (s.label.getD (s.surface.getD v v) 0 = 1) &&
          !decide (s.surface.getD u u = s.surface.getD v v) &&
          decide (s.root.getD (s.surface.getD u u) (s.surface.getD u u) =
            s.root.getD (s.surface.getD v v) (s.surface.getD v v)) &&
          isTightEdge cost s.y u v) =
        findPair cost.length (fun u v ↦
          decide (s.label.getD (s.surface.getD u u) 0 = 1) &&
            decide (s.label.getD (s.surface.getD v v) 0 = 1) &&
            decide (s.surface.getD u u ≠ s.surface.getD v v) &&
            decide (s.root.getD (s.surface.getD u u) (s.surface.getD u u) =
              s.root.getD (s.surface.getD v v) (s.surface.getD v v)) &&
            isTightEdge cost s.y u v) :=
      congrArg (findPair cost.length) (by funext u v; simp only [ne_eq, decide_not])
    split
    · rename_i hnone1
      symm; split
      · rename_i k hsome2
        have hbad : (none : Option ℕ) = some k := by
          rw [← hnone1, ← hsome2]
          congr 1; funext x; cases s.blossoms.getD x none <;> rfl
        cases hbad
      · symm; split
        · rename_i hnoneA1
          rw [hEqAug] at hnoneA1
          rw [hnoneA1]
          split
          · rename_i hnoneS1
            rw [hEqShr] at hnoneS1
            rw [hnoneS1]
            split
            · rename_i hnoneG1
              rw [hnoneG1]
              cases computeDelta cost s <;> rfl
            · rename_i p hsomeG1
              rw [hsomeG1]
          · rename_i p hsomeS1
            rw [hEqShr] at hsomeS1
            rw [hsomeS1]
        · rename_i p hsomeA1
          rw [hEqAug] at hsomeA1
          rw [hsomeA1]
    · rename_i k1 hsome1
      symm; split
      · rename_i k2 hsome2
        have hEq : some k1 = some k2 := by
          rw [← hsome1, ← hsome2]
          congr 1; funext x; cases s.blossoms.getD x none <;> rfl
        injection hEq with hk; subst hk; rfl
      · rename_i hnone2
        have hbad : some k1 = (none : Option ℕ) := by
          rw [← hsome1, ← hnone2]
          congr 1; funext x; cases s.blossoms.getD x none <;> rfl
        cases hbad

/-! ### Orbit Bit-Size Bound and Polynomial-Time Decidability -/

/-- Structural and bit-size bound on `BlossomState` along the orbit of `blossomStep`:
all unary values and list lengths are bounded by `N := 2 * n + 2`, and all integer duals have
`.natAbs.size ≤ B`. -/
private def BlossomOrbitBound (n B : ℕ) (s : BlossomState) : Prop :=
  let N := 2 * n + 2
  s.mate.length ≤ N ∧ (∀ o ∈ s.mate, ∀ v, o = some v → v ≤ N) ∧
  s.y.length ≤ N ∧ (∀ z ∈ s.y, z.natAbs.size ≤ B) ∧
  s.blossoms.length ≤ N ∧ (∀ o ∈ s.blossoms, ∀ r : BlossomRec, o = some r →
    r.z.natAbs.size ≤ B ∧ r.sub.length ≤ N ∧ (∀ c ∈ r.sub, c ≤ N) ∧
    r.bridge.length ≤ N ∧ (∀ e ∈ r.bridge, e.1 ≤ N ∧ e.2 ≤ N) ∧
    r.verts.length ≤ N ∧ r.base ≤ N) ∧
  s.surface.length ≤ N ∧ (∀ x ∈ s.surface, x ≤ N) ∧
  s.label.length ≤ N ∧ (∀ x ∈ s.label, x ≤ N) ∧
  s.parentEdge.length ≤ N ∧ (∀ o ∈ s.parentEdge, ∀ e, o = some e → e.1 ≤ N ∧ e.2 ≤ N) ∧
  s.root.length ≤ N ∧ (∀ x ∈ s.root, x ≤ N)

private theorem listSet_mem_or {α : Type*} {l : List α} {idx : ℕ} {val x : α}
    (hx : x ∈ listSet l idx val) : x = val ∨ x ∈ l := by
  simp only [listSet_eq] at hx
  obtain ⟨p, hp, hpeq⟩ := List.mem_map.mp hx
  split_ifs at hpeq
  · exact Or.inl hpeq.symm
  · have hget' : l[p.2]? = some p.1 := by simpa using List.mem_zipIdx_iff_getElem?.mp hp
    have hklt : p.2 < l.length := by
      by_contra hge; rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hget'; cases hget'
    rw [List.getElem?_eq_getElem hklt] at hget'
    exact Or.inr (hpeq ▸ (Option.some.inj hget') ▸ List.getElem_mem hklt)

private theorem orbitBound_initState (inst : MinWeightPMInst) (B : ℕ) :
    BlossomOrbitBound inst.cost.length B (initState inst) := by
  unfold BlossomOrbitBound; simp only [initState_eq]
  refine ⟨by simp; omega, by simp, by simp; omega, ?_, by simp; omega, by simp, by simp; omega,
    ?_, by simp, ?_, by simp, by simp, by simp, ?_⟩
  · intro z hz; rw [List.mem_replicate] at hz; rw [hz.2]; simp
  · intro x hx; rw [List.mem_range] at hx; omega
  · intro x hx
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp hx; split_ifs <;> omega
  · intro x hx; rw [List.mem_range] at hx; omega

private theorem getD_le_of_mem_le {l : List ℕ} {N i : ℕ}
    (hl : ∀ x ∈ l, x ≤ N) (hi : i ≤ N) : l.getD i i ≤ N := by
  by_cases h : i < l.length
  · rw [List.getD_eq_getElem _ _ h]; exact hl _ (List.getElem_mem h)
  · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt h)]; exact hi

private theorem getD0_le_of_mem_le {l : List ℕ} {N i : ℕ}
    (hl : ∀ x ∈ l, x ≤ N) : l.getD i 0 ≤ N := by
  by_cases h : i < l.length
  · rw [List.getD_eq_getElem _ _ h]; exact hl _ (List.getElem_mem h)
  · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt h)]; exact Nat.zero_le _

private theorem pathFromRoot_bound {n B : ℕ} {s : BlossomState} (hs : BlossomOrbitBound n B s)
    {b : ℕ} (hb : b ≤ 2 * n + 2) :
    (pathFromRoot n s b).length ≤ n + 1 ∧ ∀ x ∈ pathFromRoot n s b, x ≤ 2 * n + 2 := by
  obtain ⟨_, _, _, _, _, _, _, hsfV, _, _, _, hpeV, _, _⟩ := hs
  have hpb : ∀ cur q, parentBlossom s cur = some q → q ≤ 2 * n + 2 := by
    intro cur q hq
    simp only [parentBlossom_eq] at hq
    cases hpe : s.parentEdge.getD cur none with
    | none => rw [hpe] at hq; cases hq
    | some e =>
      rw [hpe] at hq
      injection hq with hq'; subst hq'
      have he1 : e.1 ≤ 2 * n + 2 := by
        by_cases hlt : cur < s.parentEdge.length
        · rw [List.getD_eq_getElem _ _ hlt] at hpe
          exact (hpeV _ (List.getElem_mem hlt) e hpe).1
        · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hlt)] at hpe; cases hpe
      exact getD_le_of_mem_le hsfV he1
  have hiter : ∀ t, ((pathStep s)^[t] (b, [b])).1 ≤ 2 * n + 2 ∧
      ((pathStep s)^[t] (b, [b])).2.length ≤ t + 1 ∧
      ∀ x ∈ ((pathStep s)^[t] (b, [b])).2, x ≤ 2 * n + 2 := by
    intro t
    induction t with
    | zero => simp [hb]
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      set st := (pathStep s)^[k] (b, [b])
      dsimp only [pathStep_eq]
      cases hq : parentBlossom s st.1 with
      | none => dsimp only; exact ⟨ih.1, by omega, ih.2.2⟩
      | some q =>
        have hq' := hpb _ _ hq
        dsimp only
        refine ⟨hq', by simp only [List.length_cons]; omega, fun x hx ↦ ?_⟩
        rcases List.mem_cons.mp hx with rfl | hmem
        · exact hq'
        · exact ih.2.2 x hmem
  exact ⟨(hiter n).2.1, (hiter n).2.2⟩

private theorem blossomBase_le {n B : ℕ} {s : BlossomState} (hs : BlossomOrbitBound n B s)
    {b : ℕ} (hb : b ≤ 2 * n + 2) : blossomBase n s.blossoms b ≤ 2 * n + 2 := by
  obtain ⟨_, _, _, _, _, hblV, _, _, _, _, _, _, _, _⟩ := hs
  simp only [blossomBase_eq]
  split_ifs
  · exact hb
  · cases hget : s.blossoms.getD (b - n) none with
    | none => exact hb
    | some r =>
      by_cases hlt : b - n < s.blossoms.length
      · rw [List.getD_eq_getElem _ _ hlt] at hget
        exact (hblV _ (List.getElem_mem hlt) r hget).2.2.2.2.2.2
      · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hlt)] at hget; cases hget

private theorem rerootStep_orbit {n B : ℕ}
    {mate : List (Option ℕ)} {bl : List (Option BlossomRec)} {tasks : List (ℕ × ℕ)}
    (hmL : mate.length ≤ 2 * n + 2) (hmV : ∀ o ∈ mate, ∀ v, o = some v → v ≤ 2 * n + 2)
    (hblL : bl.length ≤ 2 * n + 2)
    (hblV : ∀ o ∈ bl, ∀ r : BlossomRec, o = some r →
      r.z.natAbs.size ≤ B ∧ r.sub.length ≤ 2 * n + 2 ∧ (∀ c ∈ r.sub, c ≤ 2 * n + 2) ∧
      r.bridge.length ≤ 2 * n + 2 ∧ (∀ e ∈ r.bridge, e.1 ≤ 2 * n + 2 ∧ e.2 ≤ 2 * n + 2) ∧
      r.verts.length ≤ 2 * n + 2 ∧ r.base ≤ 2 * n + 2)
    (htV : ∀ q ∈ tasks, q.1 ≤ 2 * n + 2 ∧ q.2 ≤ 2 * n + 2) :
    let st' := rerootStep n ((mate, bl), tasks)
    st'.1.1.length ≤ 2 * n + 2 ∧ (∀ o ∈ st'.1.1, ∀ v, o = some v → v ≤ 2 * n + 2) ∧
    st'.1.2.length ≤ 2 * n + 2 ∧
    (∀ o ∈ st'.1.2, ∀ r : BlossomRec, o = some r →
      r.z.natAbs.size ≤ B ∧ r.sub.length ≤ 2 * n + 2 ∧ (∀ c ∈ r.sub, c ≤ 2 * n + 2) ∧
      r.bridge.length ≤ 2 * n + 2 ∧ (∀ e ∈ r.bridge, e.1 ≤ 2 * n + 2 ∧ e.2 ≤ 2 * n + 2) ∧
      r.verts.length ≤ 2 * n + 2 ∧ r.base ≤ 2 * n + 2) ∧
    (∀ q ∈ st'.2, q.1 ≤ 2 * n + 2 ∧ q.2 ≤ 2 * n + 2) := by
  cases tasks with
  | nil => exact ⟨hmL, hmV, hblL, hblV, htV⟩
  | cons q rest =>
    rcases q with ⟨b, w⟩
    have hw : w ≤ 2 * n + 2 := (htV (b, w) (List.mem_cons_self ..)).2
    have hrestV : ∀ q' ∈ rest, q'.1 ≤ 2 * n + 2 ∧ q'.2 ≤ 2 * n + 2 := fun q' hq' ↦
      htV q' (List.mem_cons_of_mem _ hq')
    simp only [rerootStep_eq]
    split_ifs
    · exact ⟨hmL, hmV, hblL, hblV, hrestV⟩
    · cases hget : bl.getD (b - n) none with
      | none => exact ⟨hmL, hmV, hblL, hblV, hrestV⟩
      | some r =>
        have hrMem : some r ∈ bl := by
          by_cases hlt : b - n < bl.length
          · rw [List.getD_eq_getElem _ _ hlt] at hget; exact hget ▸ List.getElem_mem hlt
          · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hlt)] at hget; cases hget
        obtain ⟨hrz, hrsubL, hrsubV, hrbrL, hrbrV, hrvL, _⟩ := hblV (some r) hrMem r rfl
        have hbrGet : ∀ i, (r.bridge.getD i (0, 0)).1 ≤ 2 * n + 2 ∧
            (r.bridge.getD i (0, 0)).2 ≤ 2 * n + 2 := fun i ↦ by
          by_cases hlt : i < r.bridge.length
          · rw [List.getD_eq_getElem _ _ hlt]; exact hrbrV _ (List.getElem_mem hlt)
          · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hlt)]
            exact ⟨Nat.zero_le _, Nat.zero_le _⟩
        dsimp only
        by_cases hj0 : findIdxDefault r.sub (fun c ↦ blossomVerts n bl c w) = 0
        · simp only [hj0, ↓reduceIte]
          refine ⟨hmL, hmV, by rw [listSet_length]; exact hblL, ?_, ?_⟩
          · intro o ho r' hr'; subst hr'
            rcases listSet_mem_or ho with h1 | h2
            · injection h1 with hre; subst hre
              exact ⟨hrz, hrsubL, hrsubV, hrbrL, hrbrV, hrvL, hw⟩
            · exact hblV _ h2 r' rfl
          · intro q' hq'
            have hq'' := List.mem_of_mem_take hq'
            split_ifs at hq''
            · exact hrestV q' hq''
            · rcases List.mem_cons.mp hq'' with rfl | hm
              · exact ⟨getD0_le_of_mem_le hrsubV, hw⟩
              · exact hrestV q' hm
        · simp only [hj0, ↓reduceIte]
          refine ⟨by simp [applyMatchPairs_eq, hmL], ?_, by rw [listSet_length]; exact hblL, ?_, ?_⟩
          · intro o ho v hv; subst hv
            simp only [applyMatchPairs_eq] at ho
            obtain ⟨x, _, hxeq⟩ := List.mem_map.mp ho
            cases hfind : List.find? _ _ with
            | none =>
              rw [hfind] at hxeq
              by_cases hlt : x < mate.length
              · rw [List.getD_eq_getElem _ _ hlt] at hxeq; exact hmV _ (List.getElem_mem hlt) v hxeq
              · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hlt)] at hxeq; cases hxeq
            | some e =>
              rw [hfind] at hxeq; injection hxeq with hveq; subst hveq
              obtain ⟨t, _, rfl⟩ := List.mem_map.mp (List.mem_of_find?_eq_some hfind)
              have ⟨h1, h2⟩ := hbrGet t; split_ifs <;> assumption
          · intro o ho r' hr'; subst hr'
            rcases listSet_mem_or ho with h1 | h2
            · injection h1 with hre; subst hre
              have hrotLen : ∀ {α} (l : List α) k, (rotateList l k).length = l.length := by
                intro α l k; simp only [rotateList_eq]; simp; omega
              have hrotMem : ∀ {α} (l : List α) k a, a ∈ rotateList l k → a ∈ l := by
                intro α l k a ha; simp only [rotateList_eq] at ha
                rcases List.mem_append.mp ha with h1' | h2'
                · exact List.mem_of_mem_drop h1'
                · exact List.mem_of_mem_take h2'
              exact ⟨hrz, by rw [hrotLen]; exact hrsubL, fun c hc ↦ hrsubV c (hrotMem _ _ c hc),
                by rw [hrotLen]; exact hrbrL, fun e he ↦ hrbrV e (hrotMem _ _ e he), hrvL, hw⟩
            · exact hblV _ h2 r' rfl
          · intro q' hq'
            have hq'' := List.mem_of_mem_take hq'
            rcases List.mem_append.mp hq'' with h1 | hrest
            · rcases List.mem_append.mp h1 with hhead | hch
              · split_ifs at hhead
                · cases hhead
                · simp only [List.mem_singleton] at hhead; subst hhead
                  exact ⟨getD0_le_of_mem_le hrsubV, hw⟩
              · obtain ⟨t, _, htmem⟩ := List.mem_flatMap.mp hch
                rcases List.mem_append.mp htmem with h1' | h2'
                · split_ifs at h1'
                  · cases h1'
                  · simp only [List.mem_singleton] at h1'; subst h1'
                    exact ⟨getD0_le_of_mem_le hrsubV, (hbrGet t).1⟩
                · split_ifs at h2'
                  · cases h2'
                  · simp only [List.mem_singleton] at h2'; subst h2'
                    exact ⟨getD0_le_of_mem_le hrsubV, (hbrGet t).2⟩
            · exact hrestV q' hrest

private theorem orbitBound_mono {n B B' : ℕ} {s : BlossomState}
    (h : BlossomOrbitBound n B s) (hle : B ≤ B') : BlossomOrbitBound n B' s := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14⟩ := h
  refine ⟨a1, a2, a3, fun z hz ↦ (a4 z hz).trans hle, a5, fun o ho r hr ↦ ?_,
    a7, a8, a9, a10, a11, a12, a13, a14⟩
  obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := a6 o ho r hr
  exact ⟨b1.trans hle, b2, b3, b4, b5, b6, b7⟩

private theorem orbitBound_blossomStep {cost : List (List (Option ℕ))} {B : ℕ} {s : BlossomState}
    (hcostB : ∀ u v c, pmCost2 cost u v = some c → c.natAbs.size ≤ B)
    (hs : BlossomOrbitBound cost.length B s) :
    BlossomOrbitBound cost.length (B + 4) (blossomStep cost s) := by
  set n := cost.length
  simp only [blossomStep_eq]
  split_ifs
  · exact orbitBound_mono hs (by omega)
  · cases hExp : List.find? _ (List.range n) with
    | some k =>
      dsimp only
      have hklt : k < n := List.mem_range.mp (List.mem_of_find?_eq_some hExp)
      refine orbitBound_mono (B := B) ?_ (by omega)
      simp only [doExpand_eq]
      cases hget : s.blossoms.getD (n + k - n) none with
      | none => exact hs
      | some r =>
        dsimp only
        obtain ⟨hmL, hmV, hyL, hyV, hblL, hblV, hsfL, hsfV, hlbL, hlbV, hpeL, hpeV,
          hrtL, hrtV⟩ := hs
        have hrMem : some r ∈ s.blossoms := by
          by_cases hlt : n + k - n < s.blossoms.length
          · rw [List.getD_eq_getElem _ _ hlt] at hget; exact hget ▸ List.getElem_mem hlt
          · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hlt)] at hget; cases hget
        obtain ⟨_, _, hrsubV, _, hrbrV, _, _⟩ := hblV (some r) hrMem r rfl
        have hEntryB : ((s.parentEdge.getD (n + k) none).getD (0, 0)).1 ≤ 2 * n + 2 ∧
            ((s.parentEdge.getD (n + k) none).getD (0, 0)).2 ≤ 2 * n + 2 := by
          cases hpe : s.parentEdge.getD (n + k) none with
          | none => simp
          | some e =>
            by_cases hlt : n + k < s.parentEdge.length
            · rw [List.getD_eq_getElem _ _ hlt] at hpe
              simpa using hpeV _ (List.getElem_mem hlt) e hpe
            · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hlt)] at hpe; cases hpe
        have hRtB : s.root.getD (n + k) (n + k) ≤ 2 * n + 2 :=
          getD_le_of_mem_le hrtV (by omega)
        have hbrGet : ∀ i, (r.bridge.getD i (0, 0)).1 ≤ 2 * n + 2 ∧
            (r.bridge.getD i (0, 0)).2 ≤ 2 * n + 2 := fun i ↦ by
          by_cases hlt : i < r.bridge.length
          · rw [List.getD_eq_getElem _ _ hlt]; exact hrbrV _ (List.getElem_mem hlt)
          · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hlt)]
            exact ⟨Nat.zero_le _, Nat.zero_le _⟩
        have hUpdB : ∀ u ∈ (let L := r.sub.length
            let entry := (s.parentEdge.getD (n + k) none).getD (0, 0)
            let rt := s.root.getD (n + k) (n + k)
            let j := findIdxDefault r.sub fun c ↦ blossomVerts n s.blossoms c entry.2
            let first := [(r.sub.getD j 0, 2, some entry, rt)]
            if j = 0 then first
            else if j % 2 = 1 then
              first ++ ((List.range (L - j)).map fun step ↦
                let t := j + step
                (r.sub.getD ((t + 1) % L) 0, if step % 2 = 0 then 1 else 2,
                  some (r.bridge.getD t (0, 0)), rt))
            else
              first ++ ((List.range j).map fun step ↦
                let t := j - 1 - step
                let e := r.bridge.getD t (0, 0)
                (r.sub.getD t 0, if step % 2 = 0 then 1 else 2, some (e.2, e.1), rt))),
            u.2.1 ≤ 2 * n + 2 ∧ (∀ e, u.2.2.1 = some e → e.1 ≤ 2 * n + 2 ∧ e.2 ≤ 2 * n + 2) ∧
            u.2.2.2 ≤ 2 * n + 2 := by
          intro u hu
          dsimp only at hu
          split_ifs at hu
          · simp only [List.mem_singleton] at hu; subst hu
            exact ⟨by dsimp only; omega,
              fun e he ↦ by injection he with h; subst h; exact hEntryB, hRtB⟩
          · rcases List.mem_append.mp hu with h1 | h2
            · simp only [List.mem_singleton] at h1; subst h1
              exact ⟨by dsimp only; omega,
                fun e he ↦ by injection he with h; subst h; exact hEntryB, hRtB⟩
            · obtain ⟨step, _, rfl⟩ := List.mem_map.mp h2
              exact ⟨by dsimp only; split_ifs <;> omega,
                fun e he ↦ by injection he with h; subst h; exact hbrGet _, hRtB⟩
          · rcases List.mem_append.mp hu with h1 | h2
            · simp only [List.mem_singleton] at h1; subst h1
              exact ⟨by dsimp only; omega,
                fun e he ↦ by injection he with h; subst h; exact hEntryB, hRtB⟩
            · obtain ⟨step, _, rfl⟩ := List.mem_map.mp h2
              exact ⟨by dsimp only; split_ifs <;> omega,
                fun e he ↦ by injection he with h; subst h; exact (hbrGet _).symm, hRtB⟩
        refine ⟨hmL, hmV, hyL, hyV, by rw [listSet_length]; exact hblL, ?_,
          by simp; omega, ?_, by simp; omega, ?_, by simp; omega, ?_, by simp; omega, ?_⟩
        · intro o ho r' hr'; subst hr'
          rcases listSet_mem_or ho with h1 | h2
          · cases h1
          · exact hblV _ h2 r' rfl
        · intro x hx
          obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hx
          have hvlt : v < n := List.mem_range.mp hv
          split_ifs
          · cases hfind : List.find? _ r.sub with
            | none => simp; omega
            | some c => simp [hrsubV c (List.mem_of_find?_eq_some hfind)]
          · exact getD_le_of_mem_le hsfV (by omega)
        · intro x hx
          obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hx
          cases hf : List.find? _ _ with
          | some u => exact (hUpdB u (List.mem_of_find?_eq_some hf)).1
          | none =>
            dsimp only
            split_ifs; · omega
            · exact getD0_le_of_mem_le hlbV
        · intro o ho e he; subst he
          obtain ⟨c, _, hceq⟩ := List.mem_map.mp ho
          cases hf : List.find? _ _ with
          | some u =>
            rw [hf] at hceq
            exact (hUpdB u (List.mem_of_find?_eq_some hf)).2.1 e hceq
          | none =>
            rw [hf] at hceq; dsimp only at hceq
            by_cases hcb : (decide (c = n + k) || natMem r.sub c) = true
            · rw [ite_eq_left_of_eq_true _ _ (eq_true hcb)] at hceq; cases hceq
            · rw [ite_eq_right_of_eq_false _ _ (eq_false hcb)] at hceq
              by_cases hlt : c < s.parentEdge.length
              · rw [List.getD_eq_getElem _ _ hlt] at hceq
                exact hpeV _ (List.getElem_mem hlt) e hceq
              · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hlt)] at hceq; cases hceq
        · intro x hx
          obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hx
          have hclt : c < 2 * n := List.mem_range.mp hc
          cases hf : List.find? _ _ with
          | some u => exact (hUpdB u (List.mem_of_find?_eq_some hf)).2.2
          | none =>
            dsimp only
            split_ifs; · omega
            · exact getD_le_of_mem_le hrtV (by omega)
    | none =>
      cases hAug : findPair n _ with
      | some uv =>
        rcases uv with ⟨u, v⟩
        have huv : u < n ∧ v < n := by
          simp only [findPair_eq] at hAug
          have hmem := List.mem_of_find?_eq_some hAug
          obtain ⟨u', hu', hmem2⟩ := List.mem_flatMap.mp hmem
          obtain ⟨v', hv', heq⟩ := List.mem_map.mp hmem2
          injection heq with h1 h2; subst h1; subst h2
          exact ⟨List.mem_range.mp hu', List.mem_range.mp hv'⟩
        refine orbitBound_mono (B := B) ?_ (by omega)
        obtain ⟨hmL, hmV, hyL, hyV, hblL, hblV, hsfL, hsfV, hlbL, hlbV, hpeL, hpeV,
          hrtL, hrtV⟩ := hs
        simp only [doAugment_eq]
        have hNewEB : ∀ e ∈ (((List.range (pathFromRoot n s (s.surface.getD u u)).length).filter
              fun idx ↦ decide (idx % 2 = 1)).map fun idx ↦
              (s.parentEdge.getD ((pathFromRoot n s (s.surface.getD u u)).getD idx 0) none).getD
                (0, 0)) ++ [(u, v)] ++
            (((List.range (pathFromRoot n s (s.surface.getD v v)).length).filter
              fun idx ↦ decide (idx % 2 = 1)).map fun idx ↦
              (s.parentEdge.getD ((pathFromRoot n s (s.surface.getD v v)).getD idx 0) none).getD
                (0, 0)), e.1 ≤ 2 * n + 2 ∧ e.2 ≤ 2 * n + 2 := by
          intro e he
          have hpeGet : ∀ idx, ((s.parentEdge.getD idx none).getD (0, 0)).1 ≤ 2 * n + 2 ∧
              ((s.parentEdge.getD idx none).getD (0, 0)).2 ≤ 2 * n + 2 := fun idx ↦ by
            cases hpe : s.parentEdge.getD idx none with
            | none => simp
            | some e' =>
              by_cases hlt : idx < s.parentEdge.length
              · rw [List.getD_eq_getElem _ _ hlt] at hpe
                simpa using hpeV _ (List.getElem_mem hlt) e' hpe
              · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hlt)] at hpe; cases hpe
          rcases List.mem_append.mp he with h1 | h2
          · rcases List.mem_append.mp h1 with h1a | h1b
            · obtain ⟨_, _, rfl⟩ := List.mem_map.mp h1a; exact hpeGet _
            · simp only [List.mem_singleton] at h1b; subst h1b; omega
          · obtain ⟨_, _, rfl⟩ := List.mem_map.mp h2; exact hpeGet _
        have hTasksB : ∀ (es : List (ℕ × ℕ)),
            (∀ e ∈ es, e.1 ≤ 2 * n + 2 ∧ e.2 ≤ 2 * n + 2) →
            ∀ q ∈ (List.flatMap (fun e : ℕ × ℕ ↦
              (if s.surface.getD e.1 e.1 < n then [] else [(s.surface.getD e.1 e.1, e.1)]) ++
              (if s.surface.getD e.2 e.2 < n then [] else [(s.surface.getD e.2 e.2, e.2)])) es),
            q.1 ≤ 2 * n + 2 ∧ q.2 ≤ 2 * n + 2 := by
          intro es hes q hq
          obtain ⟨e, he, hqe⟩ := List.mem_flatMap.mp hq
          have ⟨he1, he2⟩ := hes e he
          rcases List.mem_append.mp hqe with h1 | h2
          · split_ifs at h1
            · cases h1
            · simp only [List.mem_singleton] at h1; subst h1
              exact ⟨getD_le_of_mem_le hsfV he1, he1⟩
          · split_ifs at h2
            · cases h2
            · simp only [List.mem_singleton] at h2; subst h2
              exact ⟨getD_le_of_mem_le hsfV he2, he2⟩
        have hRR : ∀ (tasks : List (ℕ × ℕ)),
            (∀ q ∈ tasks, q.1 ≤ 2 * n + 2 ∧ q.2 ≤ 2 * n + 2) → ∀ t,
            let st' := (rerootStep n)^[t] ((s.mate, s.blossoms), tasks)
            st'.1.1.length ≤ 2 * n + 2 ∧ (∀ o ∈ st'.1.1, ∀ v, o = some v → v ≤ 2 * n + 2) ∧
            st'.1.2.length ≤ 2 * n + 2 ∧
            (∀ o ∈ st'.1.2, ∀ r : BlossomRec, o = some r →
              r.z.natAbs.size ≤ B ∧ r.sub.length ≤ 2 * n + 2 ∧ (∀ c ∈ r.sub, c ≤ 2 * n + 2) ∧
              r.bridge.length ≤ 2 * n + 2 ∧ (∀ e ∈ r.bridge, e.1 ≤ 2 * n + 2 ∧ e.2 ≤ 2 * n + 2) ∧
              r.verts.length ≤ 2 * n + 2 ∧ r.base ≤ 2 * n + 2) ∧
            (∀ q ∈ st'.2, q.1 ≤ 2 * n + 2 ∧ q.2 ≤ 2 * n + 2) := by
          intro tasks htB t; induction t with
          | zero => exact ⟨hmL, hmV, hblL, hblV, htB⟩
          | succ k ih =>
            rw [Function.iterate_succ_apply']
            exact rerootStep_orbit ih.1 ih.2.1 ih.2.2.1 ih.2.2.2.1 ih.2.2.2.2
        obtain ⟨hm1L, hm1V, hbl1L, hbl1V, _⟩ := hRR _ (hTasksB _ hNewEB) n
        simp only [runReroot_eq, resetForest_eq]
        refine ⟨by
          simp only [applyMatchPairs_eq, List.length_map, List.length_range]; exact hm1L,
          ?_, hyL, hyV, hbl1L, hbl1V, hsfL, hsfV,
          by simp; omega, ?_, by simp; omega, by simp, by simp; omega, ?_⟩
        · intro o ho w hw; subst hw
          simp only [applyMatchPairs_eq] at ho
          obtain ⟨x, hx, hxeq⟩ := List.mem_map.mp ho
          cases hf : List.find? _ _ with
          | none =>
            rw [hf] at hxeq
            have hlt := List.mem_range.mp hx
            rw [List.getD_eq_getElem _ _ hlt] at hxeq; exact hm1V _ (List.getElem_mem hlt) w hxeq
          | some e =>
            rw [hf] at hxeq; injection hxeq with hweq; subst hweq
            have ⟨h1, h2⟩ := hNewEB e (List.mem_of_find?_eq_some hf)
            split_ifs <;> assumption
        · intro x hx; obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx; split_ifs <;> omega
        · intro x hx; rw [List.mem_range] at hx; omega
      | none =>
        cases hShr : findPair n _ with
        | some uv =>
          rcases uv with ⟨u, v⟩
          have huv : u < n ∧ v < n := by
            simp only [findPair_eq] at hShr
            have hmem := List.mem_of_find?_eq_some hShr
            obtain ⟨u', hu', hmem2⟩ := List.mem_flatMap.mp hmem
            obtain ⟨v', hv', heq⟩ := List.mem_map.mp hmem2
            injection heq with h1 h2; subst h1; subst h2
            exact ⟨List.mem_range.mp hu', List.mem_range.mp hv'⟩
          refine orbitBound_mono (B := B) ?_ (by omega)
          obtain ⟨hmL, hmV, hyL, hyV, hblL, hblV, hsfL, hsfV, hlbL, hlbV, hpeL, hpeV,
          hrtL, hrtV⟩ := hs
          have hsfB : BlossomOrbitBound n B s :=
            ⟨hmL, hmV, hyL, hyV, hblL, hblV, hsfL, hsfV, hlbL, hlbV, hpeL, hpeV, hrtL, hrtV⟩
          simp only [doShrink_eq]
          have hBu : s.surface.getD u u ≤ 2 * n + 2 := getD_le_of_mem_le hsfV (by omega)
          have hBv : s.surface.getD v v ≤ 2 * n + 2 := getD_le_of_mem_le hsfV (by omega)
          have ⟨hpUL, hpUV⟩ := pathFromRoot_bound hsfB hBu
          have ⟨hpVL, hpVV⟩ := pathFromRoot_bound hsfB hBv
          have hSlot : allocBlossomSlot n s.blossoms ≤ n := by
            simp only [allocBlossomSlot_eq]
            cases hf : List.find? _ (List.range n) with
            | none => simp
            | some k => simp [Nat.le_of_lt (List.mem_range.mp (List.mem_of_find?_eq_some hf))]
          have hNewId : n + allocBlossomSlot n s.blossoms ≤ 2 * n + 2 := by omega
          have hAB : ∀ idx, (pathFromRoot n s (s.surface.getD u u)).getD idx
              (s.surface.getD u u) ≤ 2 * n + 2 := fun idx ↦ by
            by_cases hlt : idx < (pathFromRoot n s (s.surface.getD u u)).length
            · rw [List.getD_eq_getElem _ _ hlt]; exact hpUV _ (List.getElem_mem hlt)
            · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hlt)]; exact hBu
          have hpeGet : ∀ idx, ((s.parentEdge.getD idx none).getD (0, 0)).1 ≤ 2 * n + 2 ∧
              ((s.parentEdge.getD idx none).getD (0, 0)).2 ≤ 2 * n + 2 := fun idx ↦ by
            cases hpe : s.parentEdge.getD idx none with
            | none => simp
            | some e' =>
              by_cases hlt : idx < s.parentEdge.length
              · rw [List.getD_eq_getElem _ _ hlt] at hpe
                simpa using hpeV _ (List.getElem_mem hlt) e' hpe
              · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hlt)] at hpe; cases hpe
          refine ⟨hmL, hmV, hyL, hyV, by rw [listSet_length]; exact hblL, ?_,
            by simp; omega, ?_, by simp; omega, ?_, by rw [listSet_length]; exact hpeL, ?_,
            ?_, ?_⟩
          · intro o ho r' hr'; subst hr'
            rcases listSet_mem_or ho with h1 | h2
            · injection h1 with hre; subst hre
              have hlenU : (pathFromRoot cost.length s (s.surface.getD u u)).length ≤
                  cost.length + 1 := hpUL
              have hlenV : (pathFromRoot cost.length s (s.surface.getD v v)).length ≤
                  cost.length + 1 := hpVL
              refine ⟨by simp,
                by dsimp only; simp only [List.length_append, List.length_drop,
                  List.length_reverse]; omega, ?_,
                by dsimp only; simp only [List.length_append, List.length_map, List.length_drop,
                  List.length_reverse, List.length_singleton]; omega, ?_,
                by simp; omega, blossomBase_le hsfB (hAB _)⟩
              · intro c hc
                rcases List.mem_append.mp hc with h1' | h2'
                · exact hpUV c (List.mem_of_mem_drop h1')
                · exact hpVV c (List.mem_of_mem_drop (List.mem_reverse.mp h2'))
              · intro e he
                rcases List.mem_append.mp he with h1' | h2'
                · rcases List.mem_append.mp h1' with h1a | h1b
                  · obtain ⟨_, _, rfl⟩ := List.mem_map.mp h1a; exact hpeGet _
                  · simp only [List.mem_singleton] at h1b; subst h1b; omega
                · obtain ⟨_, _, rfl⟩ := List.mem_map.mp h2'; exact (hpeGet _).symm
            · exact hblV _ h2 r' rfl
          · intro x hx
            obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
            have hilt : i < n := List.mem_range.mp hi
            split_ifs
            · exact hNewId
            · exact getD_le_of_mem_le hsfV (by omega)
          · intro x hx
            obtain ⟨b, _, rfl⟩ := List.mem_map.mp hx
            split_ifs
            · omega
            · omega
            · exact getD0_le_of_mem_le hlbV
          · intro o ho e he; subst he
            rcases listSet_mem_or ho with h1 | h2
            · set idxA := (pathFromRoot n s (s.surface.getD u u)).getD
                (commonPrefixLen (pathFromRoot n s (s.surface.getD u u))
                  (pathFromRoot n s (s.surface.getD v v)) - 1) (s.surface.getD u u)
              by_cases hlt : idxA < s.parentEdge.length
              · rw [List.getD_eq_getElem _ _ hlt] at h1
                exact hpeV _ (List.getElem_mem hlt) e h1.symm
              · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hlt)] at h1; cases h1
            · exact hpeV _ h2 e rfl
          · split_ifs
            · simp; omega
            · rw [listSet_length]; exact hrtL
          · intro x hx
            split_ifs at hx
            · obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hx
              have hblt : b < 2 * n := List.mem_range.mp hb
              split_ifs
              · exact hNewId
              · exact getD_le_of_mem_le hrtV (by omega)
            · rcases listSet_mem_or hx with rfl | h2
              · exact getD_le_of_mem_le hrtV (hAB _)
              · exact hrtV x h2
        | none =>
          cases hGrw : findPair n _ with
          | some uv =>
            rcases uv with ⟨u, v⟩
            have huv : u < n ∧ v < n := by
              simp only [findPair_eq] at hGrw
              have hmem := List.mem_of_find?_eq_some hGrw
              obtain ⟨u', hu', hmem2⟩ := List.mem_flatMap.mp hmem
              obtain ⟨v', hv', heq⟩ := List.mem_map.mp hmem2
              injection heq with h1 h2; subst h1; subst h2
              exact ⟨List.mem_range.mp hu', List.mem_range.mp hv'⟩
            refine orbitBound_mono (B := B) ?_ (by omega)
            obtain ⟨hmL, hmV, hyL, hyV, hblL, hblV, hsfL, hsfV, hlbL, hlbV, hpeL, hpeV,
          hrtL, hrtV⟩ := hs
            have hsfB : BlossomOrbitBound n B s :=
              ⟨hmL, hmV, hyL, hyV, hblL, hblV, hsfL, hsfV, hlbL, hlbV, hpeL, hpeV, hrtL, hrtV⟩
            simp only [doGrow_eq]
            have hBu : s.surface.getD u u ≤ 2 * n + 2 := getD_le_of_mem_le hsfV (by omega)
            have hBv : s.surface.getD v v ≤ 2 * n + 2 := getD_le_of_mem_le hsfV (by omega)
            have hR : blossomBase n s.blossoms (s.surface.getD v v) ≤ 2 * n + 2 :=
              blossomBase_le hsfB hBv
            have hM : (s.mate.getD (blossomBase n s.blossoms (s.surface.getD v v)) none).getD
                (blossomBase n s.blossoms (s.surface.getD v v)) ≤ 2 * n + 2 := by
              cases hm : s.mate.getD (blossomBase n s.blossoms (s.surface.getD v v)) none with
              | none => exact hR
              | some m =>
                by_cases hlt : blossomBase n s.blossoms (s.surface.getD v v) < s.mate.length
                · rw [List.getD_eq_getElem _ _ hlt] at hm
                  exact hmV _ (List.getElem_mem hlt) m hm
                · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hlt)] at hm; cases hm
            have hRt : s.root.getD (s.surface.getD u u) (s.surface.getD u u) ≤ 2 * n + 2 :=
              getD_le_of_mem_le hrtV hBu
            refine ⟨hmL, hmV, hyL, hyV, hblL, hblV, hsfL, hsfV,
              by rw [listSet_length, listSet_length]; exact hlbL, ?_,
              by rw [listSet_length, listSet_length]; exact hpeL, ?_,
              by rw [listSet_length, listSet_length]; exact hrtL, ?_⟩
            · intro x hx
              rcases listSet_mem_or hx with rfl | h2
              · omega
              · rcases listSet_mem_or h2 with rfl | h3
                · omega
                · exact hlbV x h3
            · intro o ho e he; subst he
              rcases listSet_mem_or ho with h1 | h2
              · injection h1 with h; subst h; exact ⟨hR, hM⟩
              · rcases listSet_mem_or h2 with h3 | h4
                · injection h3 with h; subst h; omega
                · exact hpeV _ h4 e rfl
            · intro x hx
              rcases listSet_mem_or hx with rfl | h2
              · exact hRt
              · rcases listSet_mem_or h2 with rfl | h3
                · exact hRt
                · exact hrtV x h3
          | none =>
            cases hDel : computeDelta cost s with
            | none => exact orbitBound_mono hs (by omega)
            | some d =>
              obtain ⟨hmL, hmV, hyL, hyV, hblL, hblV, hsfL, hsfV, hlbL, hlbV, hpeL, hpeV,
          hrtL, hrtV⟩ := hs
              have hyGet : ∀ v, (s.y.getD v 0).natAbs.size ≤ B := fun v ↦ by
                by_cases hlt : v < s.y.length
                · rw [List.getD_eq_getElem _ _ hlt]; exact hyV _ (List.getElem_mem hlt)
                · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hlt)]; simp
              have hHalf : ∀ z : ℤ, (halfNonneg z).natAbs.size ≤ z.natAbs.size := fun z ↦ by
                have h1 : (halfNonneg z).natAbs = z.toNat >>> 1 := by
                  simp only [halfNonneg_eq]; exact Int.natAbs_natCast _
                have hle : z.toNat >>> 1 ≤ z.natAbs := by
                  rw [Nat.shiftRight_eq_div_pow]; omega
                rw [h1]; exact Nat.size_le_size hle
              have hdB : d.natAbs.size ≤ B + 2 := by
                have hmem := ((optMinList_eq_some_iff _ d).mp hDel).1
                simp only [deltaCandidates_eq] at hmem
                rcases List.mem_append.mp hmem with h12 | h3
                · obtain ⟨u, _, h12'⟩ := List.mem_flatMap.mp h12
                  split_ifs at h12'
                  · obtain ⟨v, _, hvEq⟩ := List.mem_map.mp h12'
                    by_cases hsame : s.surface.getD u u = s.surface.getD v v
                    · rw [ite_eq_left_of_eq_true _ _ (eq_true hsame)] at hvEq; cases hvEq
                    · rw [ite_eq_right_of_eq_false _ _ (eq_false hsame)] at hvEq
                      cases hsl : edgeSlack cost s.y u v with
                      | none => rw [hsl] at hvEq; cases hvEq
                      | some sl =>
                        rw [hsl] at hvEq
                        simp only [edgeSlack_eq] at hsl
                        cases hc : pmCost2 cost u v with
                        | none => rw [hc] at hsl; cases hsl
                        | some c =>
                          rw [hc] at hsl; simp only [Option.map_some, Option.some.injEq] at hsl
                          have hcB := hcostB u v c hc
                          have hslB : sl.natAbs.size ≤ B + 2 := by
                            rw [← hsl]
                            have h1 := Int.size_natAbs_sub_le c (s.y.getD u 0)
                            have h2 := Int.size_natAbs_sub_le (c - s.y.getD u 0) (s.y.getD v 0)
                            have hu' := hyGet u; have hv' := hyGet v
                            omega
                          split_ifs at hvEq
                          · injection hvEq with hdEq; subst hdEq
                            exact (hHalf sl).trans hslB
                          · injection hvEq with hdEq; subst hdEq; exact hslB
                  · cases h12'
                · obtain ⟨k, _, hkEq⟩ := List.mem_map.mp h3
                  by_cases hlbk : s.label.getD (cost.length + k) 0 = 2
                  · rw [ite_eq_left_of_eq_true _ _ (eq_true hlbk)] at hkEq
                    cases hget : s.blossoms.getD k none with
                    | none => rw [hget] at hkEq; cases hkEq
                    | some r =>
                      rw [hget] at hkEq; injection hkEq with hdEq; subst hdEq
                      have hrB : r.z.natAbs.size ≤ B := by
                        by_cases hlt : k < s.blossoms.length
                        · rw [List.getD_eq_getElem _ _ hlt] at hget
                          exact (hblV _ (List.getElem_mem hlt) r hget).1
                        · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hlt)] at hget; cases hget
                      exact (hHalf r.z).trans (by omega)
                  · rw [ite_eq_right_of_eq_false _ _ (eq_false hlbk)] at hkEq; cases hkEq
              simp only [doDualUpdate_eq]
              refine ⟨hmL, hmV, by simp; omega, ?_, by simp; omega, ?_,
                hsfL, hsfV, hlbL, hlbV, hpeL, hpeV, hrtL, hrtV⟩
              · intro z hz
                obtain ⟨v, _, rfl⟩ := List.mem_map.mp hz
                have hyv := hyGet v
                split_ifs
                · have := Int.size_natAbs_add_le (s.y.getD v 0) d; omega
                · have := Int.size_natAbs_sub_le (s.y.getD v 0) d; omega
                · omega
              · intro o ho r' hr'; subst hr'
                obtain ⟨k, _, hkEq⟩ := List.mem_map.mp ho
                cases hget : s.blossoms.getD k none with
                | none => rw [hget] at hkEq; cases hkEq
                | some r =>
                  rw [hget] at hkEq
                  have hrMem : some r ∈ s.blossoms := by
                    by_cases hlt : k < s.blossoms.length
                    · rw [List.getD_eq_getElem _ _ hlt] at hget; exact hget ▸ List.getElem_mem hlt
                    · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hlt)] at hget; cases hget
                  obtain ⟨hrz, b2, b3, b4, b5, b6, b7⟩ := hblV _ hrMem r rfl
                  have h2d : (2 * d).natAbs.size ≤ B + 3 := by
                    have h1 : 2 * d = d + d := by omega
                    rw [h1]; have := Int.size_natAbs_add_le d d; omega
                  dsimp only at hkEq
                  split_ifs at hkEq
                  · injection hkEq with hre; subst hre
                    have := Int.size_natAbs_add_le r.z (2 * d)
                    exact ⟨by dsimp only; omega, b2, b3, b4, b5, b6, b7⟩
                  · injection hkEq with hre; subst hre
                    have := Int.size_natAbs_sub_le r.z (2 * d)
                    exact ⟨by dsimp only; omega, b2, b3, b4, b5, b6, b7⟩
                  · injection hkEq with hre; subst hre
                    exact ⟨by omega, b2, b3, b4, b5, b6, b7⟩

private theorem length_encBlossomState_of_orbit {n B : ℕ} {s : BlossomState}
    (hs : BlossomOrbitBound n B s) :
    (encBlossomState s).length ≤ 30000 * (n + B + 2) ^ 3 := by
  obtain ⟨hmL, hmV, hyL, hyV, hblL, hblV, hsfL, hsfV, hlbL, hlbV, hpeL, hpeV, hrtL, hrtV⟩ := hs
  set N := 2 * n + 2
  set K := n + B + 2
  have hNK : N ≤ 2 * K := by omega
  have hBK : B ≤ K := by omega
  have hEncM : (encList (encOption encUnary) s.mate).length ≤ N * (2 * (N + 1) + 1) := by
    refine (length_encList_le _ _ fun o ho ↦ ?_).trans (Nat.mul_le_mul_right _ hmL)
    cases o with
    | none => simp [encOption_none]
    | some v =>
      simp only [encOption_some, List.length_cons, length_encUnary_eq]
      have := hmV _ ho v rfl; omega
  have hEncY : (encList encIntBin s.y).length ≤ N * (2 * (B + 1) + 1) := by
    refine (length_encList_le _ _ fun z hz ↦ ?_).trans (Nat.mul_le_mul_right _ hyL)
    rw [length_encIntBin]; have := hyV z hz; omega
  have hEncBl : (encList (encOption encBlossomRec) s.blossoms).length ≤
      N * (2 * (64 * (N + B + 1) ^ 2 + 1) + 1) := by
    refine (length_encList_le _ _ fun o ho ↦ ?_).trans (Nat.mul_le_mul_right _ hblL)
    cases o with
    | none => simp [encOption_none]
    | some r =>
      obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := hblV _ ho r rfl
      have hrl := length_encBlossomRec_le (B := N + B) (by omega) (by omega)
        (fun c hc ↦ (b3 c hc).trans (by omega)) (by omega)
        (fun e he ↦ ⟨(b5 e he).1.trans (by omega), (b5 e he).2.trans (by omega)⟩)
        (by omega) (by omega)
      simp only [encOption_some, List.length_cons]; omega
  have hEncSf : (encList encUnary s.surface).length ≤ N * (2 * N + 1) :=
    (length_encList_unary_le s.surface hsfV).trans (Nat.mul_le_mul_right _ hsfL)
  have hEncLb : (encList encUnary s.label).length ≤ N * (2 * N + 1) :=
    (length_encList_unary_le s.label hlbV).trans (Nat.mul_le_mul_right _ hlbL)
  have hEncPe : (encList (encOption (encPair encUnary encUnary)) s.parentEdge).length ≤
      N * (2 * (3 * N + 2) + 1) := by
    refine (length_encList_le _ _ fun o ho ↦ ?_).trans (Nat.mul_le_mul_right _ hpeL)
    cases o with
    | none => simp [encOption_none]
    | some e =>
      have ⟨h1, h2⟩ := hpeV _ ho e rfl
      simp only [encOption_some, List.length_cons, length_encPair, length_encUnary_eq]; omega
  have hEncRt : (encList encUnary s.root).length ≤ N * (2 * N + 1) :=
    (length_encList_unary_le s.root hrtV).trans (Nat.mul_le_mul_right _ hrtL)
  have hEncDone : (encOption encBool s.done).length ≤ 2 := by
    cases s.done with
    | none => simp [encOption_none]
    | some b => simp only [encOption_some, List.length_cons, length_encBool_eq]; omega
  rw [length_encBlossomState_eq]
  have hNB : N + B + 1 ≤ 3 * K := by omega
  have hK1 : 1 ≤ K := by omega
  have hK2 : K ≤ K ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_right K (by omega)
  have hK3 : K ^ 2 ≤ K ^ 3 := by rw [pow_succ]; exact Nat.le_mul_of_pos_right _ (by omega)
  have h1 : (N + B + 1) ^ 2 ≤ 9 * K ^ 2 := by
    calc (N + B + 1) ^ 2 = (N + B + 1) * (N + B + 1) := sq _
      _ ≤ (3 * K) * (3 * K) := Nat.mul_le_mul hNB hNB
      _ = 9 * K ^ 2 := by ring
  have h2 : N * (2 * (64 * (N + B + 1) ^ 2 + 1) + 1) ≤ 2500 * K ^ 3 := by
    have ha : 2 * (64 * (N + B + 1) ^ 2 + 1) + 1 ≤ 1250 * K ^ 2 := by omega
    calc N * (2 * (64 * (N + B + 1) ^ 2 + 1) + 1)
        ≤ (2 * K) * (1250 * K ^ 2) := Nat.mul_le_mul hNK ha
      _ = 2500 * K ^ 3 := by ring
  have h3 : N * (2 * (3 * N + 2) + 1) ≤ 60 * K ^ 2 := by
    have ha : 2 * (3 * N + 2) + 1 ≤ 30 * K := by omega
    calc N * (2 * (3 * N + 2) + 1) ≤ (2 * K) * (30 * K) := Nat.mul_le_mul hNK ha
      _ = 60 * K ^ 2 := by ring
  have h4 : N * (2 * N + 1) ≤ 20 * K ^ 2 := by
    have ha : 2 * N + 1 ≤ 10 * K := by omega
    calc N * (2 * N + 1) ≤ (2 * K) * (10 * K) := Nat.mul_le_mul hNK ha
      _ = 20 * K ^ 2 := by ring
  have h5 : N * (2 * (B + 1) + 1) ≤ 20 * K ^ 2 := by
    have ha : 2 * (B + 1) + 1 ≤ 10 * K := by omega
    calc N * (2 * (B + 1) + 1) ≤ (2 * K) * (10 * K) := Nat.mul_le_mul hNK ha
      _ = 20 * K ^ 2 := by ring
  have h6 : N * (2 * (N + 1) + 1) ≤ 30 * K ^ 2 := by
    have ha : 2 * (N + 1) + 1 ≤ 15 * K := by omega
    calc N * (2 * (N + 1) + 1) ≤ (2 * K) * (15 * K) := Nat.mul_le_mul hNK ha
      _ = 30 * K ^ 2 := by ring
  omega

/-- `edmondsFinalState` is poly-time. -/
theorem cpt_edmondsFinalState :
    ComputableInPolyTime edmondsFinalState encMinWeightPMInst encBlossomState := by
  change ComputableInPolyTime (fun x ↦ edmondsFinalState x) encMinWeightPMInst encBlossomState
  simp only [edmondsFinalState_eq, edmondsSteps_eq]
  have hn : ComputableInPolyTime (fun x : MinWeightPMInst ↦ x.cost.length)
      encMinWeightPMInst encUnary :=
    (length_list (encList (encOption encNat))).comp cpt_pmInst_cost
  have hcount : ComputableInPolyTime
      (fun x : MinWeightPMInst ↦ 2 * x.cost.length * x.cost.length + 6 * x.cost.length + 2)
      encMinWeightPMInst encUnary :=
    unary_add.comp
      ((unary_add.comp
        ((unary_mul.comp ((unary_mul.comp ((const 2).prod hn)).prod hn)).prod
          (unary_mul.comp ((const 6).prod hn)))).prod (const 2))
  refine iterateWith cpt_pmInst_cost hcount cpt_initState cpt_blossomStep
    (bound := fun x ↦ 2000000000 * ((encMinWeightPMInst x).length + 1) ^ 6)
    (PolyBounded.of_forall_le 2000000000 6 fun _ ↦ le_rfl)
    fun x i hi ↦ ?_
  set L := (encMinWeightPMInst x).length
  have hListLen : ∀ {α} (e : α ↪ List Bool) (l : List α), l.length ≤ (encList e l).length := by
    intro α e l; induction l with
    | nil => simp [encList_nil]
    | cons _ _ ih => rw [encList_cons, List.length_append, length_frame]; simp; omega
  have hL_cost : (encList (encList (encOption encNat)) x.cost).length ≤ L := by
    have hLdef : L = 2 * (encList (encList (encOption encNat)) x.cost).length + 1 +
        (encNat x.budget).length := by
      change (encPair (encList (encList (encOption encNat))) encNat (x.cost, x.budget)).length = _
      exact length_encPair (x.cost, x.budget)
    omega
  have hL_n : x.cost.length ≤ L := (hListLen _ _).trans hL_cost
  have hcostB : ∀ u v c, pmCost2 x.cost u v = some c → c.natAbs.size ≤ L + 1 := by
    intro u v c hc
    obtain ⟨_, w, hw, rfl⟩ := (pmCost2_eq_some_iff x.cost u v c).mp hc
    have hwL : w.size ≤ L := by
      have hget : ∀ a b, costTableGet x.cost a b = some w → w.size ≤ L := fun a b hab ↦ by
        have hrow : ∃ row ∈ x.cost, some w ∈ row := by
          by_cases hle : a ≤ b
          · rw [costTableGet_of_le _ hle] at hab
            by_cases ha : a < x.cost.length
            · rw [List.getD_eq_getElem _ _ ha] at hab
              by_cases hb : b < x.cost[a].length
              · rw [List.getD_eq_getElem _ _ hb] at hab
                exact ⟨x.cost[a], List.getElem_mem ha, hab ▸ List.getElem_mem hb⟩
              · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hb)] at hab; cases hab
            · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt ha)] at hab; simp at hab
          · rw [costTableGet_of_gt _ (by omega)] at hab
            by_cases hb : b < x.cost.length
            · rw [List.getD_eq_getElem _ _ hb] at hab
              by_cases ha : a < x.cost[b].length
              · rw [List.getD_eq_getElem _ _ ha] at hab
                exact ⟨x.cost[b], List.getElem_mem hb, hab ▸ List.getElem_mem ha⟩
              · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt ha)] at hab; cases hab
            · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hb)] at hab; simp at hab
        obtain ⟨row, hrow, hwrow⟩ := hrow
        have h1 : (encOption encNat (some w)).length ≤ (encList (encOption encNat) row).length :=
          (List.le_sum_of_mem (List.mem_map_of_mem
            (f := fun a ↦ (encOption encNat a).length) hwrow)).trans
            (sum_length_le_length_encList _ row)
        have h2 : (encList (encOption encNat) row).length ≤
            (encList (encList (encOption encNat)) x.cost).length :=
          (List.le_sum_of_mem (List.mem_map_of_mem
            (f := fun a ↦ (encList (encOption encNat) a).length) hrow)).trans
            (sum_length_le_length_encList _ x.cost)
        have h3 : (encNat w).length = w.size := by
          change (Nat.bits w).length = w.size
          exact Nat.size_eq_bits_len w
        simp only [encOption_some, List.length_cons, h3] at h1
        omega
      exact hget u v hw
    have h2 : (2 * (w : ℤ)) = (w : ℤ) + (w : ℤ) := by omega
    rw [h2]
    have hadd := Int.size_natAbs_add_le (w : ℤ) (w : ℤ)
    simp only [Int.natAbs_natCast] at hadd
    omega
  have horb : ∀ t, BlossomOrbitBound x.cost.length (L + 1 + 4 * t)
      ((blossomStep x.cost)^[t] (initState x)) := by
    intro t; induction t with
    | zero => exact orbitBound_initState x (L + 1)
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      have h' := orbitBound_blossomStep
        (fun u v c hc ↦ (hcostB u v c hc).trans (by omega)) ih
      exact orbitBound_mono h' (by omega)
  have hlen := length_encBlossomState_of_orbit (horb i)
  have hK : x.cost.length + (L + 1 + 4 * i) + 2 ≤ 36 * (L + 1) ^ 2 := by
    have : i ≤ 2 * L * L + 6 * L + 2 := hi.trans (by nlinarith)
    nlinarith
  have hpow : (x.cost.length + (L + 1 + 4 * i) + 2) ^ 3 ≤ (36 * (L + 1) ^ 2) ^ 3 :=
    Nat.pow_le_pow_left hK 3
  have hcalc : 30000 * (36 * (L + 1) ^ 2) ^ 3 ≤ 2000000000 * (L + 1) ^ 6 := by
    have h1 : (36 * (L + 1) ^ 2) ^ 3 = 46656 * (L + 1) ^ 6 := by ring
    rw [h1]; omega
  exact hlen.trans ((Nat.mul_le_mul_left 30000 hpow).trans hcalc)

/-- `matchingDoubleCost` is poly-time. -/
theorem cpt_matchingDoubleCost :
    ComputableInPolyTime
      (fun p : List (List (Option ℕ)) × List (Option ℕ) ↦ matchingDoubleCost p.1 p.2)
      (encPair (encList (encList (encOption encNat))) (encList (encOption encUnary))) encNat := by
  let encC := encList (encList (encOption encNat))
  let encM := encList (encOption encUnary)
  let encP := encPair encC encM
  let encPU := encPair encP encUnary
  have hget := listGetDWithInput ((snd encC encM).comp (fst encP encUnary))
    (snd encP encUnary) none
  have hc := computableInPolyTime_costTableGet.comp
    ((((fst encC encM).comp ((fst encP encUnary).comp (fst encPU encUnary))).prod
      ((snd encP encUnary).comp (fst encPU encUnary))).prod (snd encPU encUnary))
  have hTerms := cpt_mapWithInput' (range.comp ((length_list (encList (encOption encNat))).comp
    (fst encC encM))) (cpt_optionMatch' hget (const 0) (optionGetDWithInput hc (const 0)))
  have hAll := binary_sum.comp hTerms
  refine cpt_congr hAll fun ⟨cost, mate⟩ ↦ ?_
  simp only [matchingDoubleCost_eq]
  dsimp only [Function.comp_apply]
  congr 1
  apply List.map_congr_left; intro u _
  cases mate.getD u none <;> rfl

/-- `decideMinWeightPM` is computable in polynomial time. -/
theorem computableInPolyTime_decideMinWeightPM :
    ComputableInPolyTime decideMinWeightPM encMinWeightPMInst encBool := by
  have hDone := cpt_state_done.comp cpt_edmondsFinalState
  have hCost := cpt_matchingDoubleCost.comp
    (cpt_pmInst_cost.prod (cpt_state_mate.comp cpt_edmondsFinalState))
  have h2B := binary_mul.comp ((const 2).prod cpt_pmInst_budget)
  have hLe := binary_le.comp (hCost.prod h2B)
  have h := cpt_optionMatch' hDone (const false)
    (ComputableInPolyTime.ite (snd encMinWeightPMInst encBool)
      (hLe.comp (fst encMinWeightPMInst encBool)) (const false))
  refine cpt_congr h fun x ↦ ?_
  simp only [decideMinWeightPM_eq]
  dsimp only [Function.comp_apply]
  cases (edmondsFinalState x).done with
  | none => rfl
  | some b => cases b <;> rfl

end Papers.arxiv_2002_10627
