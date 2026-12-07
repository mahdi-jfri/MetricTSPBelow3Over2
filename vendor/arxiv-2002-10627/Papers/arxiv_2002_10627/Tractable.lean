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

public import CslibFrontier.Computability.Complexity.Classes.P
public import CslibFrontier.Computability.Complexity.Reduction
public import Papers.arxiv_2002_10627.Blossom.Correctness
public import Papers.arxiv_2002_10627.HardnessConcave
public import Papers.arxiv_2002_10627.TractableExact
public import Papers.arxiv_2002_10627.TutteGadget

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Iteration
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Nodup
import Mathlib.Tactic.Linarith
import Papers.arxiv_2002_10627.Blossom.PolyTimeEnc

/-!
# Polynomial-Time Algorithms for Tractable NDDS Variants (Section 4 & Formalization Note)

Combines the generalized Tutte gadget reduction (`TutteGadget.lean`, Theorem 4.1), the exact-subset
reduction (`TractableExact.lean`, Theorem 4.2), and the unconditional polynomial-time Edmonds
Blossom algorithm (`Blossom/Correctness.lean`) to prove membership in `P` for every tractable entry
in Table 1 of `arXiv:2002.10627`:

- **Section 4.1 (`all`)**: `nddsSigmoidAll_mem_P`, `nddsConvexAll_mem_P`, `nddsConcaveAll_mem_P`.
- **Section 4.2 (`= S`, Theorem 4.2 `th:sigmoid-S-poly`)**:
  `polyTimeReducible_NDDSSigmoidExact_NDDSSigmoidAll`, `nddsSigmoidExact_mem_P`,
  `nddsConvexExact_mem_P`, `nddsConcaveExact_mem_P`.
- **Section 3 Formalization Note (`main.tex:639`, fixed-graph convex `≥ r`)**:
  `nddsConvexAtLeastFixedGraph_mem_P` via monotone best-response iteration to the unique maximum
  PSNE.
-/

public section

namespace Papers.arxiv_2002_10627

open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

/-! ### Section 4.1: Polynomial-Time Solvability of `NDDS(sigmoid/convex/concave, all)` -/

/-- **Section 4.1 (Theorem 4.1 + Edmonds 1965)**: `NDDS(sigmoid, all)` is in `P`. -/
theorem nddsSigmoidAll_mem_P : NDDSSigmoidAll ∈ P encNDDSBase :=
  polyTimeReducible_NDDSSigmoidAll_MinWeightPerfectMatching.mem_P minWeightPerfectMatching_mem_P

/-- **Table 1 (`convex, all`)**: `NDDS(convex, all)` is in `P`. -/
theorem nddsConvexAll_mem_P : NDDSConvexAll ∈ P encNDDSBase := by
  rw [mem_P]
  refine ⟨fun x ↦ isConvexBool x && decideMinWeightPM (nddsAllToMinWeightPM x),
    bool_and.comp (computableInPolyTime_isConvexBool.prod
      (computableInPolyTime_decideMinWeightPM.comp computableInPolyTime_nddsAllToMinWeightPM)),
    fun x ↦ ?_⟩
  rw [mem_NDDSConvexAll_iff, Bool.and_eq_true, isConvexBool_eq_true_iff,
    ← decideMinWeightPM_eq_true_iff, ← nddsAllToMinWeightPM_mem_iff, mem_NDDSSigmoidAll_iff]
  exact ⟨fun ⟨hc, hs⟩ ↦ ⟨hc, hc.isSigmoid, hs⟩, fun ⟨hc, _, hs⟩ ↦ ⟨hc, hs⟩⟩

/-- **Table 1 (`concave, all`)**: `NDDS(concave, all)` is in `P`. -/
theorem nddsConcaveAll_mem_P : NDDSConcaveAll ∈ P encNDDSBase := by
  rw [mem_P]
  refine ⟨fun x ↦ isConcaveBool x && decideMinWeightPM (nddsAllToMinWeightPM x),
    bool_and.comp (computableInPolyTime_isConcaveBool.prod
      (computableInPolyTime_decideMinWeightPM.comp computableInPolyTime_nddsAllToMinWeightPM)),
    fun x ↦ ?_⟩
  rw [mem_NDDSConcaveAll_iff, Bool.and_eq_true, isConcaveBool_eq_true_iff,
    ← decideMinWeightPM_eq_true_iff, ← nddsAllToMinWeightPM_mem_iff, mem_NDDSSigmoidAll_iff]
  exact ⟨fun ⟨hc, hs⟩ ↦ ⟨hc, hc.isSigmoid, hs⟩, fun ⟨hc, _, hs⟩ ↦ ⟨hc, hs⟩⟩

/-! ### Section 4.2: Polynomial-Time Computability of `nddsExactToAll` and Theorem 4.2 -/

private theorem cpt_degMin_base :
    ComputableInPolyTime (fun p : NDDSBase × ℕ ↦ degMin p.1 p.2)
      (encPair encNDDSBase encUnary) encUnary := by
  simp only [degMin_eq, NDDSBase.numPlayers_eq]
  have hf : ComputableInPolyTime
      (fun p : NDDSBase × ℕ ↦
        (List.range p.1.adj.length).find? fun d ↦ (p.1.degSets.getD p.2 []).getD d false)
      (encPair encNDDSBase encUnary) (encOption encUnary) := by
    apply findWithInput (by fun_prop)
    have hrow : ComputableInPolyTime
        (fun q : (NDDSBase × ℕ) × ℕ ↦ q.1.1.degSets.getD q.1.2 [])
        (encPair (encPair encNDDSBase encUnary) encUnary) (encList encBool) := by fun_prop
    exact listGetDWithInput hrow (snd _ _) false
  exact optionGetDWithInput hf (const 0)

private theorem cpt_degMax_base :
    ComputableInPolyTime (fun p : NDDSBase × ℕ ↦ degMax p.1 p.2)
      (encPair encNDDSBase encUnary) encUnary := by
  simp only [degMax_eq, NDDSBase.numPlayers_eq]
  have hrev : ComputableInPolyTime
      (fun p : NDDSBase × ℕ ↦ (List.range p.1.adj.length).reverse)
      (encPair encNDDSBase encUnary) (encList encUnary) :=
    (listReverse encUnary).comp (by fun_prop)
  have hf : ComputableInPolyTime
      (fun p : NDDSBase × ℕ ↦
        ((List.range p.1.adj.length).reverse).find? fun d ↦ (p.1.degSets.getD p.2 []).getD d false)
      (encPair encNDDSBase encUnary) (encOption encUnary) := by
    apply findWithInput hrev
    have hrow : ComputableInPolyTime
        (fun q : (NDDSBase × ℕ) × ℕ ↦ q.1.1.degSets.getD q.1.2 [])
        (encPair (encPair encNDDSBase encUnary) encUnary) (encList encBool) := by fun_prop
    exact listGetDWithInput hrow (snd _ _) false
  exact optionGetDWithInput hf (const 0)

private theorem cpt_optMinNat :
    ComputableInPolyTime (fun p : Option ℕ × Option ℕ ↦ optMinNat p.1 p.2)
      (encPair (encOption encNat) (encOption encNat)) (encOption encNat) := by
  let encP := encPair (encOption encNat) (encOption encNat)
  have hmin : ComputableInPolyTime (fun q : ℕ × ℕ ↦ min q.1 q.2)
      (encPair encNat encNat) encNat :=
    cpt_congr
      (ComputableInPolyTime.ite binary_le (fst encNat encNat) (snd encNat encNat))
      fun ⟨a, b⟩ ↦ by
        by_cases h : a ≤ b
        · simp [h]
        · simp [h, le_of_not_ge h]
  have hinner : ComputableInPolyTime
      (fun q : (Option ℕ × Option ℕ) × ℕ ↦
        match q.1.2 with | none => some q.2 | some y => some (min q.2 y))
      (encPair encP encNat) (encOption encNat) :=
    cpt_congr
      (cpt_optionMatch'
        ((snd (encOption encNat) (encOption encNat)).comp (fst encP encNat))
        ((optionSome encNat).comp (snd encP encNat))
        ((optionSome encNat).comp
          (hmin.comp (((snd encP encNat).comp (fst (encPair encP encNat) encNat)).prod
            (snd (encPair encP encNat) encNat)))))
      fun ⟨⟨_, b⟩, x⟩ ↦ by cases b <;> rfl
  have h := cpt_optionMatch' (fst (encOption encNat) (encOption encNat))
    (snd (encOption encNat) (encOption encNat)) hinner
  exact cpt_congr h fun ⟨a, b⟩ ↦ by cases a <;> cases b <;> rfl

private theorem cpt_targetVerts :
    ComputableInPolyTime targetVerts encNDDSSubsetInstance (encList encUnary) := by
  change ComputableInPolyTime (fun x ↦ targetVerts x) encNDDSSubsetInstance (encList encUnary)
  simp only [targetVerts_eq, NDDSBase.numPlayers_eq]
  exact cpt_filterWithInput'
    (range.comp ((length_list (encList encBool)).comp computableInPolyTime_nddsSubset_adj))
    (listGetDWithInput
      (computableInPolyTime_nddsSubset_target.comp (fst encNDDSSubsetInstance encUnary))
      (snd encNDDSSubsetInstance encUnary) false)

private theorem cpt_outsideMinCost :
    ComputableInPolyTime (fun p : NDDSSubsetInstance × ℕ ↦ outsideMinCost p.1 p.2)
      (encPair encNDDSSubsetInstance encUnary) (encOption encNat) := by
  simp only [outsideMinCost_eq]
  let encP := encPair encNDDSSubsetInstance encUnary
  let encPJ := encPair encP encUnary
  have hx : ComputableInPolyTime (fun p : NDDSSubsetInstance × ℕ ↦ p.1)
      encP encNDDSSubsetInstance := fst _ _
  have hi : ComputableInPolyTime (fun p : NDDSSubsetInstance × ℕ ↦ p.2)
      encP encUnary := snd _ _
  have hbase : ComputableInPolyTime (fun p : NDDSSubsetInstance × ℕ ↦ p.1.base)
      encP encNDDSBase := computableInPolyTime_nddsSubset_base.comp hx
  have hsList : ComputableInPolyTime (fun p : NDDSSubsetInstance × ℕ ↦ targetVerts p.1)
      encP (encList encUnary) := cpt_targetVerts.comp hx
  have hadjJ : ComputableInPolyTime
      (fun q : (NDDSSubsetInstance × ℕ) × ℕ ↦ adjTableBool q.1.1.base.adj q.1.2 q.2)
      encPJ encBool :=
    computableInPolyTime_adjTableBool.comp
      ((((computableInPolyTime_nddsBase_adj.comp hbase).comp (fst encP encUnary)).prod
        (hi.comp (fst encP encUnary))).prod (snd encP encUnary))
  have hcostJ : ComputableInPolyTime
      (fun q : (NDDSSubsetInstance × ℕ) × ℕ ↦ costTableGet q.1.1.base.cost q.1.2 q.2)
      encPJ (encOption encNat) :=
    computableInPolyTime_costTableGet.comp
      ((((computableInPolyTime_nddsBase_cost.comp hbase).comp (fst encP encUnary)).prod
        (hi.comp (fst encP encUnary))).prod (snd encP encUnary))
  have hdS : ComputableInPolyTime
      (fun p : NDDSSubsetInstance × ℕ ↦
        (targetVerts p.1).countP fun j ↦ adjTableBool p.1.base.adj p.2 j)
      encP encUnary :=
    countPWithInput hsList hadjJ
  have hdegRow : ComputableInPolyTime
      (fun p : NDDSSubsetInstance × ℕ ↦ p.1.base.degSets.getD p.2 [])
      encP (encList encBool) :=
    listGetDWithInput (computableInPolyTime_nddsBase_degSets.comp hbase) hi []
  have hcond0 : ComputableInPolyTime
      (fun p : NDDSSubsetInstance × ℕ ↦
        !(p.1.base.degSets.getD p.2 []).getD
          ((targetVerts p.1).countP fun j ↦ adjTableBool p.1.base.adj p.2 j) false)
      encP encBool :=
    bool_not.comp (listGetDWithInput hdegRow hdS false)
  have hlo : ComputableInPolyTime (fun p : NDDSSubsetInstance × ℕ ↦ degMin p.1.base p.2)
      encP encUnary := cpt_degMin_base.comp (hbase.prod hi)
  have hhi : ComputableInPolyTime (fun p : NDDSSubsetInstance × ℕ ↦ degMax p.1.base p.2)
      encP encUnary := cpt_degMax_base.comp (hbase.prod hi)
  have hkPlus : ComputableInPolyTime
      (fun p : NDDSSubsetInstance × ℕ ↦
        degMax p.1.base p.2 + 1 -
          ((targetVerts p.1).countP fun j ↦ adjTableBool p.1.base.adj p.2 j))
      encP encUnary :=
    unary_sub.comp ((unary_add.comp (hhi.prod (const 1))).prod hdS)
  have hkMinus : ComputableInPolyTime
      (fun p : NDDSSubsetInstance × ℕ ↦
        ((targetVerts p.1).countP fun j ↦ adjTableBool p.1.base.adj p.2 j) + 1 -
          degMin p.1.base p.2)
      encP encUnary :=
    unary_sub.comp ((unary_add.comp (hdS.prod (const 1))).prod hlo)
  have haddFilt : ComputableInPolyTime
      (fun p : NDDSSubsetInstance × ℕ ↦
        (targetVerts p.1).filter fun j ↦
          !adjTableBool p.1.base.adj p.2 j && (costTableGet p.1.base.cost p.2 j).isSome)
      encP (encList encUnary) :=
    cpt_filterWithInput' hsList (bool_and.comp ((bool_not.comp hadjJ).prod hcostJ.optionIsSome))
  have haddCosts : ComputableInPolyTime
      (fun p : NDDSSubsetInstance × ℕ ↦
        ((targetVerts p.1).filter fun j ↦
          !adjTableBool p.1.base.adj p.2 j && (costTableGet p.1.base.cost p.2 j).isSome).map
          fun j ↦ (costTableGet p.1.base.cost p.2 j).getD 0)
      encP (encList encNat) :=
    cpt_mapWithInput' haddFilt (optionGetDWithInput hcostJ (const 0))
  have hoptA : ComputableInPolyTime
      (fun p : NDDSSubsetInstance × ℕ ↦
        let dS := (targetVerts p.1).countP fun j ↦ adjTableBool p.1.base.adj p.2 j
        let kPlus := degMax p.1.base p.2 + 1 - dS
        let addCosts := ((targetVerts p.1).filter fun j ↦
          !adjTableBool p.1.base.adj p.2 j && (costTableGet p.1.base.cost p.2 j).isSome).map
          fun j ↦ (costTableGet p.1.base.cost p.2 j).getD 0
        if decide (kPlus ≤ addCosts.length) then
          some ((sortNatList addCosts).take kPlus).sum else none)
      encP (encOption encNat) :=
    ComputableInPolyTime.ite
      (unary_le.comp (hkPlus.prod ((length_list encNat).comp haddCosts)))
      ((optionSome encNat).comp
        (binary_sum.comp
          (listTakeWithInput (computableInPolyTime_sortNatList.comp haddCosts) hkPlus)))
      (const none)
  have hremFilt : ComputableInPolyTime
      (fun p : NDDSSubsetInstance × ℕ ↦
        (targetVerts p.1).filter fun j ↦
          adjTableBool p.1.base.adj p.2 j && (costTableGet p.1.base.cost p.2 j).isSome)
      encP (encList encUnary) :=
    cpt_filterWithInput' hsList (bool_and.comp (hadjJ.prod hcostJ.optionIsSome))
  have hremCosts : ComputableInPolyTime
      (fun p : NDDSSubsetInstance × ℕ ↦
        ((targetVerts p.1).filter fun j ↦
          adjTableBool p.1.base.adj p.2 j && (costTableGet p.1.base.cost p.2 j).isSome).map
          fun j ↦ (costTableGet p.1.base.cost p.2 j).getD 0)
      encP (encList encNat) :=
    cpt_mapWithInput' hremFilt (optionGetDWithInput hcostJ (const 0))
  have hoptB : ComputableInPolyTime
      (fun p : NDDSSubsetInstance × ℕ ↦
        let dS := (targetVerts p.1).countP fun j ↦ adjTableBool p.1.base.adj p.2 j
        let lo := degMin p.1.base p.2
        let kMinus := dS + 1 - lo
        let remCosts := ((targetVerts p.1).filter fun j ↦
          adjTableBool p.1.base.adj p.2 j && (costTableGet p.1.base.cost p.2 j).isSome).map
          fun j ↦ (costTableGet p.1.base.cost p.2 j).getD 0
        if decide (1 ≤ lo) && decide (kMinus ≤ remCosts.length) then
          some ((sortNatList remCosts).take kMinus).sum else none)
      encP (encOption encNat) :=
    ComputableInPolyTime.ite
      (bool_and.comp ((unary_le.comp ((const 1).prod hlo)).prod
        (unary_le.comp (hkMinus.prod ((length_list encNat).comp hremCosts)))))
      ((optionSome encNat).comp
        (binary_sum.comp
          (listTakeWithInput (computableInPolyTime_sortNatList.comp hremCosts) hkMinus)))
      (const none)
  exact ComputableInPolyTime.ite hcond0 (const (some 0)) (cpt_optMinNat.comp (hoptA.prod hoptB))

private theorem cpt_outsideValid :
    ComputableInPolyTime outsideValid encNDDSSubsetInstance encBool := by
  change ComputableInPolyTime (fun x ↦ outsideValid x) encNDDSSubsetInstance encBool
  simp only [outsideValid_eq, NDDSBase.numPlayers_eq]
  have hr : ComputableInPolyTime (fun x : NDDSSubsetInstance ↦ List.range x.base.adj.length)
      encNDDSSubsetInstance (encList encUnary) :=
    range.comp ((length_list (encList encBool)).comp computableInPolyTime_nddsSubset_adj)
  exact allWithInput hr
    (bool_or.comp ((listGetDWithInput
      (computableInPolyTime_nddsSubset_target.comp (fst encNDDSSubsetInstance encUnary))
      (snd encNDDSSubsetInstance encUnary) false).prod cpt_outsideMinCost.optionIsSome))

private theorem cpt_outsideCost :
    ComputableInPolyTime outsideCost encNDDSSubsetInstance encNat := by
  change ComputableInPolyTime (fun x ↦ outsideCost x) encNDDSSubsetInstance encNat
  simp only [outsideCost_eq, NDDSBase.numPlayers_eq]
  have hr : ComputableInPolyTime (fun x : NDDSSubsetInstance ↦ List.range x.base.adj.length)
      encNDDSSubsetInstance (encList encUnary) :=
    range.comp ((length_list (encList encBool)).comp computableInPolyTime_nddsSubset_adj)
  have hterms : ComputableInPolyTime
      (fun x : NDDSSubsetInstance ↦ (List.range x.base.adj.length).map fun i ↦
        if x.target.getD i false then 0 else (outsideMinCost x i).getD 0)
      encNDDSSubsetInstance (encList encNat) :=
    cpt_mapWithInput' hr
      (ComputableInPolyTime.ite
        (listGetDWithInput
          (computableInPolyTime_nddsSubset_target.comp (fst encNDDSSubsetInstance encUnary))
          (snd encNDDSSubsetInstance encUnary) false)
        (const 0)
        (optionGetDWithInput cpt_outsideMinCost (const 0)))
  exact binary_sum.comp hterms

private theorem cpt_inducedTargetBase :
    ComputableInPolyTime (fun p : NDDSSubsetInstance × ℕ ↦ inducedTargetBase p.1 p.2)
      (encPair encNDDSSubsetInstance encNat) encNDDSBase := by
  simp only [inducedTargetBase_eq]
  let encP := encPair encNDDSSubsetInstance encNat
  let encPU := encPair encP encUnary
  have hx : ComputableInPolyTime (fun p : NDDSSubsetInstance × ℕ ↦ p.1)
      encP encNDDSSubsetInstance := fst _ _
  have hb : ComputableInPolyTime (fun p : NDDSSubsetInstance × ℕ ↦ p.2) encP encNat := snd _ _
  have hs : ComputableInPolyTime (fun p : NDDSSubsetInstance × ℕ ↦ targetVerts p.1)
      encP (encList encUnary) := cpt_targetVerts.comp hx
  have hadjRow : ComputableInPolyTime
      (fun q : (NDDSSubsetInstance × ℕ) × ℕ ↦
        (targetVerts q.1.1).map fun v ↦ adjTableBool q.1.1.base.adj q.2 v)
      encPU (encList encBool) :=
    cpt_mapWithInput' (hs.comp (fst encP encUnary))
      (computableInPolyTime_adjTableBool.comp
        ((((computableInPolyTime_nddsSubset_adj.comp hx).comp (fst encP encUnary)).comp
          (fst encPU encUnary)).prod ((snd encP encUnary).comp (fst encPU encUnary)) |>.prod
          (snd encPU encUnary)))
  have hadj : ComputableInPolyTime
      (fun p : NDDSSubsetInstance × ℕ ↦
        (targetVerts p.1).map fun u ↦ (targetVerts p.1).map fun v ↦ adjTableBool p.1.base.adj u v)
      encP (encList (encList encBool)) :=
    cpt_mapWithInput' hs hadjRow
  have hcostSub : ComputableInPolyTime
      (fun p : NDDSSubsetInstance × ℕ ↦ p.1.base.cost)
      encP (encList (encList (encOption encNat))) :=
    (computableInPolyTime_nddsBase_cost.comp computableInPolyTime_nddsSubset_base).comp hx
  have hcostRow : ComputableInPolyTime
      (fun q : (NDDSSubsetInstance × ℕ) × ℕ ↦
        (targetVerts q.1.1).map fun v ↦ costTableGet q.1.1.base.cost q.2 v)
      encPU (encList (encOption encNat)) :=
    cpt_mapWithInput' (hs.comp (fst encP encUnary))
      (computableInPolyTime_costTableGet.comp
        (((hcostSub.comp (fst encP encUnary)).comp (fst encPU encUnary)).prod
          ((snd encP encUnary).comp (fst encPU encUnary)) |>.prod (snd encPU encUnary)))
  have hcost : ComputableInPolyTime
      (fun p : NDDSSubsetInstance × ℕ ↦
        (targetVerts p.1).map fun u ↦ (targetVerts p.1).map fun v ↦ costTableGet p.1.base.cost u v)
      encP (encList (encList (encOption encNat))) :=
    cpt_mapWithInput' hs hcostRow
  have hdegSub : ComputableInPolyTime
      (fun p : NDDSSubsetInstance × ℕ ↦ p.1.base.degSets)
      encP (encList (encList encBool)) :=
    (computableInPolyTime_nddsBase_degSets.comp computableInPolyTime_nddsSubset_base).comp hx
  have hdegRow : ComputableInPolyTime
      (fun q : (NDDSSubsetInstance × ℕ) × ℕ ↦
        (List.range (targetVerts q.1.1).length).map fun d ↦
          (q.1.1.base.degSets.getD q.2 []).getD d false)
      encPU (encList encBool) :=
    cpt_mapWithInput' (range.comp ((length_list encUnary).comp (hs.comp (fst encP encUnary))))
      (listGetDWithInput
        (listGetDWithInput
          ((hdegSub.comp (fst encP encUnary)).comp (fst encPU encUnary))
          ((snd encP encUnary).comp (fst encPU encUnary)) [])
        (snd encPU encUnary) false)
  have hdeg : ComputableInPolyTime
      (fun p : NDDSSubsetInstance × ℕ ↦
        (targetVerts p.1).map fun u ↦
          (List.range (targetVerts p.1).length).map fun d ↦
            (p.1.base.degSets.getD u []).getD d false)
      encP (encList (encList encBool)) :=
    cpt_mapWithInput' hs hdegRow
  exact computableInPolyTime_nddsBase_mk hadj hcost hdeg hb

/-- `nddsExactToAll` is computable in polynomial time. -/
theorem computableInPolyTime_nddsExactToAll :
    ComputableInPolyTime nddsExactToAll encNDDSSubsetInstance encNDDSBase := by
  change ComputableInPolyTime (fun x ↦ nddsExactToAll x) encNDDSSubsetInstance encNDDSBase
  simp only [nddsExactToAll_eq]
  have hbud : ComputableInPolyTime (fun x : NDDSSubsetInstance ↦ x.base.budget)
      encNDDSSubsetInstance encNat :=
    computableInPolyTime_nddsBase_budget.comp computableInPolyTime_nddsSubset_base
  have hcond : ComputableInPolyTime
      (fun x : NDDSSubsetInstance ↦
        isSigmoidBool x.base && outsideValid x && decide (outsideCost x ≤ x.base.budget))
      encNDDSSubsetInstance encBool :=
    bool_and.comp
      ((bool_and.comp ((computableInPolyTime_isSigmoidBool.comp
        computableInPolyTime_nddsSubset_base).prod cpt_outsideValid)).prod
        (binary_le.comp (cpt_outsideCost.prod hbud)))
  exact ComputableInPolyTime.ite hcond
    (cpt_inducedTargetBase.comp ((id' (encIn := encNDDSSubsetInstance)).prod
      (binary_sub.comp (hbud.prod cpt_outsideCost))))
    (const (encOut := encNDDSBase) ⟨[[false]], [[none]], [[false]], 0⟩)

/-- `NDDSSigmoidExact` polynomial-time many-one reduces to `NDDSSigmoidAll`. -/
theorem polyTimeReducible_NDDSSigmoidExact_NDDSSigmoidAll :
    PolyTimeReducible encNDDSSubsetInstance encNDDSBase NDDSSigmoidExact NDDSSigmoidAll :=
  ⟨nddsExactToAll, computableInPolyTime_nddsExactToAll, nddsExactToAll_mem_iff⟩

/-- **Theorem 4.2 (`th:sigmoid-S-poly`)**: `NDDS(sigmoid, = S)` is in `P`. -/
theorem nddsSigmoidExact_mem_P : NDDSSigmoidExact ∈ P encNDDSSubsetInstance :=
  polyTimeReducible_NDDSSigmoidExact_NDDSSigmoidAll.mem_P nddsSigmoidAll_mem_P

/-- **Table 1 (`convex, = S`)**: `NDDS(convex, = S)` is in `P`. -/
theorem nddsConvexExact_mem_P : NDDSConvexExact ∈ P encNDDSSubsetInstance := by
  rw [mem_P]
  refine ⟨fun x ↦ isConvexBool x.base &&
      decideMinWeightPM (nddsAllToMinWeightPM (nddsExactToAll x)),
    bool_and.comp ((computableInPolyTime_isConvexBool.comp
      computableInPolyTime_nddsSubset_base).prod
      (computableInPolyTime_decideMinWeightPM.comp
        (computableInPolyTime_nddsAllToMinWeightPM.comp computableInPolyTime_nddsExactToAll))),
    fun x ↦ ?_⟩
  rw [mem_NDDSConvexExact_iff, Bool.and_eq_true, isConvexBool_eq_true_iff,
    ← decideMinWeightPM_eq_true_iff, ← nddsAllToMinWeightPM_mem_iff, ← nddsExactToAll_mem_iff,
    mem_NDDSSigmoidExact_iff]
  exact ⟨fun ⟨hc, hs⟩ ↦ ⟨hc, hc.isSigmoid, hs⟩, fun ⟨hc, _, hs⟩ ↦ ⟨hc, hs⟩⟩

/-- **Table 1 (`concave, = S`)**: `NDDS(concave, = S)` is in `P`. -/
theorem nddsConcaveExact_mem_P : NDDSConcaveExact ∈ P encNDDSSubsetInstance := by
  rw [mem_P]
  refine ⟨fun x ↦ isConcaveBool x.base &&
      decideMinWeightPM (nddsAllToMinWeightPM (nddsExactToAll x)),
    bool_and.comp ((computableInPolyTime_isConcaveBool.comp
      computableInPolyTime_nddsSubset_base).prod
      (computableInPolyTime_decideMinWeightPM.comp
        (computableInPolyTime_nddsAllToMinWeightPM.comp computableInPolyTime_nddsExactToAll))),
    fun x ↦ ?_⟩
  rw [mem_NDDSConcaveExact_iff, Bool.and_eq_true, isConcaveBool_eq_true_iff,
    ← decideMinWeightPM_eq_true_iff, ← nddsAllToMinWeightPM_mem_iff, ← nddsExactToAll_mem_iff,
    mem_NDDSSigmoidExact_iff]
  exact ⟨fun ⟨hc, hs⟩ ↦ ⟨hc, hc.isSigmoid, hs⟩, fun ⟨hc, _, hs⟩ ↦ ⟨hc, hs⟩⟩

/-! ### Formalization Note (`main.tex:639`): Fixed-Graph `NDDS(convex, ≥ r)` is in `P` -/

/-- One simultaneous best-response update step on a fixed graph for convex degree sets. -/
@[expose] def convexBRStep (x : NDDSBase) (mask : List Bool) : List Bool :=
  (List.range x.numPlayers).map fun i ↦
    (x.degSets.getD i []).getD
      ((List.range x.numPlayers).countP fun j ↦ adjTableBool x.adj i j && mask.getD j false) false

/-- `n`-fold best-response iteration from the all-investing profile; for convex degree sets this
converges to the unique maximum PSNE of `x.initGraph`. -/
@[expose] def convexMaxPSNE (x : NDDSBase) : List Bool :=
  (convexBRStep x)^[x.numPlayers] (List.replicate x.numPlayers true)

/-- Polynomial-time decider for fixed-graph `NDDS(convex, ≥ r)`. -/
@[expose] def decideConvexAtLeastFixedGraph (x : NDDSCardInstance) : Bool :=
  isConvexBool x.base && isFixedGraphBool x.base &&
    decide (x.threshold ≤ (convexMaxPSNE x.base).countP id)

private def maskToFinset (n : ℕ) (mask : List Bool) : Finset (Fin n) :=
  Finset.univ.filter fun i ↦ mask.getD i.1 false = true

private def brOp (x : NDDSBase) (I : Finset (Fin x.numPlayers)) : Finset (Fin x.numPlayers) :=
  Finset.univ.filter fun i ↦ investingNeighbors x.initGraph I i ∈ x.degSet i

private theorem brOp_mono {x : NDDSBase} (hconv : x.IsConvex)
    {I J : Finset (Fin x.numPlayers)} (hIJ : I ⊆ J) : brOp x I ⊆ brOp x J := by
  intro i hi
  have hmem : investingNeighbors x.initGraph I i ∈ x.degSet i := (Finset.mem_filter.mp hi).2
  have hle : investingNeighbors x.initGraph I i ≤ investingNeighbors x.initGraph J i := by
    classical
    rw [investingNeighbors_eq_card_filter, investingNeighbors_eq_card_filter]
    exact Finset.card_le_card (Finset.filter_subset_filter _ hIJ)
  have hlt : investingNeighbors x.initGraph J i < x.numPlayers := by
    classical
    rw [investingNeighbors_eq_card_filter]
    have hsub : J.filter (x.initGraph.Adj i) ⊆ Finset.univ.erase i := fun j hj ↦
      Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hj).2.ne.symm, Finset.mem_univ _⟩
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin] at hcard
    have hpos : 0 < x.numPlayers := Nat.zero_lt_of_lt i.2
    omega
  exact Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, (isUpwardClosed_iff.mp ((NDDSBase.isConvex_iff x).mp hconv i)).2
      _ _ hle hlt hmem⟩

private theorem maskToFinset_convexBRStep (x : NDDSBase) (mask : List Bool) :
    maskToFinset x.numPlayers (convexBRStep x mask) =
      brOp x (maskToFinset x.numPlayers mask) := by
  ext i
  rw [show (i ∈ maskToFinset x.numPlayers (convexBRStep x mask)) ↔
      (convexBRStep x mask).getD i.1 false = true by simp [maskToFinset]]
  simp only [brOp, Finset.mem_filter, Finset.mem_univ, true_and, NDDSBase.mem_degSet_iff]
  dsimp only [convexBRStep]
  rw [list_getD_range_map _ _ _ i.2]
  have hcnt : ((List.range x.numPlayers).countP fun j ↦
      adjTableBool x.adj i.1 j && mask.getD j false) =
      investingNeighbors x.initGraph (maskToFinset x.numPlayers mask) i := by
    classical
    rw [investingNeighbors_eq_card_filter, List.countP_eq_length_filter]
    rw [← List.toFinset_card_of_nodup (List.nodup_range.filter _)]
    refine Finset.card_bij (fun j hj ↦
        ⟨j, List.mem_range.mp (List.mem_filter.mp (List.mem_toFinset.mp hj)).1⟩) ?_ ?_ ?_
    · intro j hj
      obtain ⟨hjR, hcond⟩ := List.mem_filter.mp (List.mem_toFinset.mp hj)
      rw [Bool.and_eq_true] at hcond
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcond.2⟩,
        (adjTableBool_eq_true_iff x.adj i ⟨j, List.mem_range.mp hjR⟩).mp hcond.1⟩
    · intro a _ b _ h; exact congrArg Fin.val h
    · intro j hj
      obtain ⟨hjM, hadj⟩ := Finset.mem_filter.mp hj
      refine ⟨j.1, List.mem_toFinset.mpr (List.mem_filter.mpr
        ⟨List.mem_range.mpr j.2, (Bool.and_eq_true _ _).mpr
          ⟨(adjTableBool_eq_true_iff x.adj i j).mpr hadj, (Finset.mem_filter.mp hjM).2⟩⟩),
        Fin.ext rfl⟩
  have hlt : investingNeighbors x.initGraph (maskToFinset x.numPlayers mask) i < x.numPlayers := by
    classical
    rw [investingNeighbors_eq_card_filter]
    have hsub : (maskToFinset x.numPlayers mask).filter (x.initGraph.Adj i) ⊆
        Finset.univ.erase i := fun j hj ↦
      Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hj).2.ne.symm, Finset.mem_univ _⟩
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin] at hcard
    have hpos : 0 < x.numPlayers := Nat.zero_lt_of_lt i.2
    omega
  rw [hcnt]; simp [hlt]

private theorem brOp_iter_antitone {x : NDDSBase} (hconv : x.IsConvex) :
    ∀ t : ℕ, (brOp x)^[t + 1] Finset.univ ⊆ (brOp x)^[t] Finset.univ
  | 0 => Finset.subset_univ _
  | t + 1 => by
    have h := brOp_mono hconv (brOp_iter_antitone hconv t)
    simpa only [← Function.iterate_succ_apply'] using h

private theorem brOp_iter_fixed_of_eq {x : NDDSBase} {t : ℕ}
    (heq : (brOp x)^[t + 1] Finset.univ = (brOp x)^[t] Finset.univ) :
    ∀ k : ℕ, (brOp x)^[t + k] Finset.univ = (brOp x)^[t] Finset.univ
  | 0 => rfl
  | k + 1 => by
    rw [← Nat.add_assoc, Function.iterate_succ_apply', brOp_iter_fixed_of_eq heq k]
    simpa [Function.iterate_succ_apply'] using heq

private theorem brOp_iter_numPlayers_fixed {x : NDDSBase} (hconv : x.IsConvex) :
    brOp x ((brOp x)^[x.numPlayers] Finset.univ) = (brOp x)^[x.numPlayers] Finset.univ := by
  by_contra hne
  have hstrict : ∀ t ≤ x.numPlayers,
      ((brOp x)^[t + 1] Finset.univ).card < ((brOp x)^[t] Finset.univ).card := by
    intro t ht
    refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨brOp_iter_antitone hconv t, ?_⟩)
    intro heq
    apply hne
    have h1 := brOp_iter_fixed_of_eq heq (x.numPlayers - t)
    have h2 := brOp_iter_fixed_of_eq heq (x.numPlayers - t + 1)
    have ha : t + (x.numPlayers - t) = x.numPlayers := by omega
    have hb : t + (x.numPlayers - t + 1) = x.numPlayers + 1 := by omega
    rw [ha] at h1; rw [hb, Function.iterate_succ_apply'] at h2
    exact h2.trans h1.symm
  have hdrop : ∀ t ≤ x.numPlayers + 1,
      ((brOp x)^[t] Finset.univ).card + t ≤ x.numPlayers := by
    intro t ht
    induction t with
    | zero => simp
    | succ k ih =>
      have h1 := ih (by omega)
      have h2 := hstrict k (by omega)
      omega
  have := hdrop (x.numPlayers + 1) le_rfl
  omega

private theorem psne_subset_brOp_iter {x : NDDSBase} (hconv : x.IsConvex)
    {I : Finset (Fin x.numPlayers)} (hpsne : IsDegreeSetEquilibrium x.initGraph x.degSet I) :
    ∀ t : ℕ, I ⊆ (brOp x)^[t] Finset.univ
  | 0 => Finset.subset_univ _
  | t + 1 => by
    have hpsne' := (isDegreeSetEquilibrium_iff x.initGraph x.degSet I).mp hpsne
    rw [Function.iterate_succ_apply']
    have hIeq : brOp x I = I := by
      ext i
      simp only [brOp, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h ↦ by by_contra hi; exact hpsne'.2 i hi h, fun hi ↦ hpsne'.1 i hi⟩
    rw [← hIeq]
    exact brOp_mono hconv (psne_subset_brOp_iter hconv hpsne t)

private theorem maskToFinset_convexMaxPSNE (x : NDDSBase) :
    maskToFinset x.numPlayers (convexMaxPSNE x) = (brOp x)^[x.numPlayers] Finset.univ := by
  have hiter : ∀ t : ℕ,
      maskToFinset x.numPlayers ((convexBRStep x)^[t] (List.replicate x.numPlayers true)) =
        (brOp x)^[t] Finset.univ := by
    intro t
    induction t with
    | zero =>
      change maskToFinset x.numPlayers (List.replicate x.numPlayers true) = Finset.univ
      ext i
      simp only [maskToFinset, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact list_getD_replicate x.numPlayers true false i.2
    | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', maskToFinset_convexBRStep, ih]
  exact hiter x.numPlayers

private theorem countP_convexMaxPSNE (x : NDDSBase) :
    (convexMaxPSNE x).countP id = (maskToFinset x.numPlayers (convexMaxPSNE x)).card := by
  have hlen : (convexMaxPSNE x).length = x.numPlayers := by
    unfold convexMaxPSNE
    cases hn : x.numPlayers with
    | zero => simp
    | succ k =>
      rw [Function.iterate_succ_apply']
      simp [convexBRStep, hn]
  have h1 : ∀ (l : List Bool), l.length = x.numPlayers →
      l.countP id = (maskToFinset x.numPlayers l).card := by
    intro l hl
    rw [List.countP_eq_length_filter]
    have h2 : (l.filter id).length =
        ((List.range x.numPlayers).filter fun i ↦ l.getD i false).length := by
      rw [← hl]
      have hlEq : l = (List.range l.length).map fun i ↦ l.getD i false := by
        apply List.ext_getElem (by simp)
        intro i hi _; simp [List.getElem?_eq_getElem hi]
      conv_lhs => rw [hlEq]
      rw [List.filter_map, List.length_map]; rfl
    rw [h2, ← List.toFinset_card_of_nodup (List.nodup_range.filter _)]
    refine Finset.card_bij (fun i hi ↦
        ⟨i, List.mem_range.mp (List.mem_filter.mp (List.mem_toFinset.mp hi)).1⟩) ?_ ?_ ?_
    · intro i hi
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, (List.mem_filter.mp (List.mem_toFinset.mp hi)).2⟩
    · intro a _ b _ h; exact congrArg Fin.val h
    · intro i hi
      exact ⟨i.1, List.mem_toFinset.mpr
        (List.mem_filter.mpr ⟨List.mem_range.mpr i.2, (Finset.mem_filter.mp hi).2⟩), Fin.ext rfl⟩
  exact h1 _ hlen

/-- Exact correctness of `decideConvexAtLeastFixedGraph`. -/
theorem decideConvexAtLeastFixedGraph_eq_true_iff (x : NDDSCardInstance) :
    x ∈ NDDSConvexAtLeastFixedGraph ↔ decideConvexAtLeastFixedGraph x = true := by
  rw [mem_NDDSConvexAtLeastFixedGraph_iff]
  unfold decideConvexAtLeastFixedGraph
  simp only [Bool.and_eq_true, isConvexBool_eq_true_iff, isFixedGraphBool_eq_true_iff,
    decide_eq_true_eq, countP_convexMaxPSNE, maskToFinset_convexMaxPSNE,
    NDDSBase.hasSolution_iff, hasNDDSDesign_iff, mem_psneAtLeast_iff]
  constructor
  · rintro ⟨hconv, hfix, G, hcost, I, hcard, hpsne⟩
    refine ⟨⟨hconv, hfix⟩, ?_⟩
    have hGeq : G = x.base.initGraph := eq_initGraph_of_isFixedGraph hfix hcost
    subst hGeq
    have hpsne' : IsDegreeSetEquilibrium x.base.initGraph x.base.degSet I :=
      (@isDegreeSetEquilibrium_congr _ _ _ rfl (Classical.decRel _) _ x.base.degSet I).mp hpsne
    exact hcard.trans (Finset.card_le_card (psne_subset_brOp_iter hconv hpsne' x.base.numPlayers))
  · rintro ⟨⟨hconv, hfix⟩, hcard⟩
    have hcost0 : modCost x.base.initGraph x.base.initGraph x.base.edgeCost ≤
        (x.base.budget : ENNReal) := by
      rw [modCost_eq_sum_symmDiff, symmDiff_self, Finset.bot_eq_empty, Finset.sum_empty]
      exact zero_le
    refine ⟨hconv, hfix, x.base.initGraph, hcost0,
      (brOp x.base)^[x.base.numPlayers] Finset.univ, hcard, ?_⟩
    have hfixPt := brOp_iter_numPlayers_fixed hconv
    refine (@isDegreeSetEquilibrium_congr _ _ _ rfl _ (Classical.decRel _) x.base.degSet _).mp ?_
    refine (isDegreeSetEquilibrium_iff x.base.initGraph x.base.degSet _).mpr
      ⟨fun i hi ↦ ?_, fun i hi hmem ↦ ?_⟩
    · rw [← hfixPt] at hi
      exact (Finset.mem_filter.mp hi).2
    · apply hi
      rw [← hfixPt]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩

/-- `decideConvexAtLeastFixedGraph` is computable in polynomial time. -/
theorem computableInPolyTime_decideConvexAtLeastFixedGraph :
    ComputableInPolyTime decideConvexAtLeastFixedGraph encNDDSCardInstance encBool := by
  have hbase : ComputableInPolyTime NDDSCardInstance.base encNDDSCardInstance encNDDSBase :=
    computableInPolyTime_nddsCard_base
  have hstep : ComputableInPolyTime (fun p : NDDSBase × List Bool ↦ convexBRStep p.1 p.2)
      (encPair encNDDSBase (encList encBool)) (encList encBool) := by
    unfold convexBRStep; simp only [NDDSBase.numPlayers_eq]
    let encP := encPair encNDDSBase (encList encBool)
    let encPI := encPair encP encUnary
    have hr : ComputableInPolyTime (fun p : NDDSBase × List Bool ↦ List.range p.1.adj.length)
        encP (encList encUnary) :=
      range.comp ((length_list (encList encBool)).comp
        (computableInPolyTime_nddsBase_adj.comp (fst encNDDSBase (encList encBool))))
    have hdegRow : ComputableInPolyTime
        (fun q : (NDDSBase × List Bool) × ℕ ↦ q.1.1.degSets.getD q.2 [])
        encPI (encList encBool) :=
      listGetDWithInput
        ((computableInPolyTime_nddsBase_degSets.comp (fst encNDDSBase (encList encBool))).comp
          (fst encP encUnary))
        (snd encP encUnary) []
    have hcnt : ComputableInPolyTime
        (fun q : (NDDSBase × List Bool) × ℕ ↦
          (List.range q.1.1.adj.length).countP fun j ↦
            adjTableBool q.1.1.adj q.2 j && q.1.2.getD j false)
        encPI encUnary :=
      countPWithInput (hr.comp (fst encP encUnary))
        (bool_and.comp
          ((computableInPolyTime_adjTableBool.comp
            ((((computableInPolyTime_nddsBase_adj.comp (fst encNDDSBase (encList encBool))).comp
              (fst encP encUnary)).comp (fst encPI encUnary)).prod
              ((snd encP encUnary).comp (fst encPI encUnary)) |>.prod
              (snd encPI encUnary))).prod
            (listGetDWithInput
              (((snd encNDDSBase (encList encBool)).comp (fst encP encUnary)).comp
                (fst encPI encUnary))
              (snd encPI encUnary) false)))
    exact cpt_mapWithInput' hr (listGetDWithInput hdegRow hcnt false)
  have hmax : ComputableInPolyTime (fun x : NDDSCardInstance ↦ convexMaxPSNE x.base)
      encNDDSCardInstance (encList encBool) := by
    have hn : ComputableInPolyTime (fun x : NDDSCardInstance ↦ x.base.adj.length)
        encNDDSCardInstance encUnary :=
      (length_list (encList encBool)).comp (computableInPolyTime_nddsBase_adj.comp hbase)
    have hinit : ComputableInPolyTime
        (fun x : NDDSCardInstance ↦ List.replicate x.base.adj.length true)
        encNDDSCardInstance (encList encBool) :=
      replicate hn (const true)
    have hiter := iterateWith hbase hn hinit hstep
      (bound := fun x ↦ 4 * (encNDDSCardInstance x).length + 4)
      (PolyBounded.of_forall_le 4 1 fun _ ↦ by ring_nf; omega)
      fun x i _ ↦ by
        have hlen : ((convexBRStep x.base)^[i] (List.replicate x.base.numPlayers true)).length =
            x.base.numPlayers := by
          cases i with
          | zero => simp
          | succ k => rw [Function.iterate_succ_apply']; simp [convexBRStep]
        have h1 : ∀ l : List Bool, (encList encBool l).length ≤ 4 * l.length + 1 := by
          intro l
          induction l with
          | nil => simp [encList_nil]
          | cons b t ih =>
            rw [encList_cons, List.length_append, length_frame, List.length_cons]
            have hb : (encBool b).length = 1 := by cases b <;> rfl
            omega
        have h2 := h1 ((convexBRStep x.base)^[i] (List.replicate x.base.numPlayers true))
        rw [hlen] at h2
        have h3 := x.numPlayers_le_encLength
        dsimp only [NDDSBase.numPlayers_eq] at h2 h3 ⊢
        omega
    exact cpt_congr hiter fun _ ↦ rfl
  have hcnt : ComputableInPolyTime
      (fun x : NDDSCardInstance ↦ (convexMaxPSNE x.base).countP id)
      encNDDSCardInstance encUnary :=
    countPWithInput hmax (snd encNDDSCardInstance encBool)
  have hthresh : ComputableInPolyTime (fun x : NDDSCardInstance ↦ x.threshold)
      encNDDSCardInstance encNat := by fun_prop
  exact bool_and.comp
    ((bool_and.comp ((computableInPolyTime_isConvexBool.comp hbase).prod
      (computableInPolyTime_isFixedGraphBool.comp hbase))).prod
      (binary_le.comp (hthresh.prod (unary_to_binary.comp hcnt))))

/-- **Formalization Note (`main.tex:639`)**: Fixed-graph `NDDS(convex, ≥ r)` is solvable in
polynomial time (contrasting with the fixed-graph remark in Section 3, whereas the unit-addition
and free-removal variant `NDDSConvexAtLeastUnitAddFreeRemove` is `NP`-complete). -/
theorem nddsConvexAtLeastFixedGraph_mem_P :
    NDDSConvexAtLeastFixedGraph ∈ P encNDDSCardInstance :=
  mem_P.mpr ⟨decideConvexAtLeastFixedGraph, computableInPolyTime_decideConvexAtLeastFixedGraph,
    decideConvexAtLeastFixedGraph_eq_true_iff⟩

end Papers.arxiv_2002_10627
