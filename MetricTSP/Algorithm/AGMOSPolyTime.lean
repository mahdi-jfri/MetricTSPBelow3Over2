module

public import MetricTSP.Algorithm.AGMOSAlgo
public import MetricTSP.Cited.MaxEntropyAlgorithm
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Rat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair

import MetricTSP.Algorithm.LambdaStep
import MetricTSP.Algorithm.MatrixTreeBridge
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeOptionPrimitives

/-!
# Polynomial-time bound for `[AGMOS10, Section 7]` and proof of `AGMOS_Theorem_5_2_Statement`

Proves that `agmosSolve` (`MetricTSP/Algorithm/AGMOSAlgo.lean`) is computable in polynomial time
(`Turing.MultiTapeTM.ComputableInPolyTime`), using `iterateWith_of_bounded_growth` with zero
state-size growth (`length_encList_agmosStep_le`) and cslib-frontier's weighted Matrix–Tree
certificate (`computableInPolyTime_treeCount`). Combining `agmosSolve_polyTime` with
`agmosSolve_spec` yields `agmos_theorem_5_2 : AGMOS_Theorem_5_2_Statement`.
-/

@[expose] public section

namespace MetricTSP

open Turing.MultiTapeTM Cslib.Complexity

/-! ### Small polytime helpers -/

private theorem computableInPolyTime_unary_sum :
    ComputableInPolyTime List.sum (encList encUnary) encUnary := by
  have hq := ComputableInPolyTime.fst (encPair (encList encUnary) encUnary) encUnary
  have h := ComputableInPolyTime.foldlWith_of_bounded_growth
    (encA := encUnary) (encL := encList encUnary) (encB := encUnary)
    (par := fun l : List ℕ => l) (list := fun l => l)
    (step := fun _ s a => s + a)
    ComputableInPolyTime.id' ComputableInPolyTime.id' (ComputableInPolyTime.const 0)
    (ComputableInPolyTime.unary_add.comp' (hq.snd'.prod (ComputableInPolyTime.snd _ _)))
    (growth := fun l => (encList encUnary l).length) .self
    (fun l s a ha => by
      have hmem := length_le_encList_of_mem encUnary ha
      simp only [encUnary_apply, List.length_replicate] at hmem ⊢
      omega)
  simpa only [← List.sum_eq_foldl_nat] using h

attribute [local irreducible] encUnary encNat encIntBin encRat encList encPair encOption

private theorem computableInPolyTime_binary_max :
    ComputableInPolyTime (fun p : ℕ × ℕ => max p.1 p.2)
      (encPair encNat encNat) encNat := by
  have h := ComputableInPolyTime.ite_decide
    (ComputableInPolyTime.binary_le' (ComputableInPolyTime.fst encNat encNat)
      (ComputableInPolyTime.snd encNat encNat))
    (ComputableInPolyTime.snd encNat encNat)
    (ComputableInPolyTime.fst encNat encNat)
  exact h.of_enc_eq fun p => congrArg encNat (by
    by_cases hle : p.1 ≤ p.2 <;> simp [hle, Nat.le_of_not_le])

private theorem computableInPolyTime_binary_min :
    ComputableInPolyTime (fun p : ℕ × ℕ => min p.1 p.2)
      (encPair encNat encNat) encNat := by
  have h := ComputableInPolyTime.ite_decide
    (ComputableInPolyTime.binary_le' (ComputableInPolyTime.fst encNat encNat)
      (ComputableInPolyTime.snd encNat encNat))
    (ComputableInPolyTime.fst encNat encNat)
    (ComputableInPolyTime.snd encNat encNat)
  exact h.of_enc_eq fun p => congrArg encNat (by
    by_cases hle : p.1 ≤ p.2 <;> simp [hle, Nat.le_of_not_le])

private theorem computableInPolyTime_rat_max :
    ComputableInPolyTime (fun p : ℚ × ℚ => max p.1 p.2)
      (encPair encRat encRat) encRat := by
  have h := ComputableInPolyTime.ite_decide
    (ComputableInPolyTime.rat_le' (ComputableInPolyTime.fst encRat encRat)
      (ComputableInPolyTime.snd encRat encRat))
    (ComputableInPolyTime.snd encRat encRat)
    (ComputableInPolyTime.fst encRat encRat)
  exact h.of_enc_eq fun p => congrArg encRat (by
    by_cases hle : p.1 ≤ p.2
    · simp [hle]
    · simp [hle, max_eq_left (le_of_not_ge hle)])

private theorem computableInPolyTime_ratCeilNat :
    ComputableInPolyTime ratCeilNat encRat encNat := by
  unfold ratCeilNat
  exact ComputableInPolyTime.intBin_toNat.comp'
    (ComputableInPolyTime.intBin_neg.comp'
      (ComputableInPolyTime.rat_floor.comp' ComputableInPolyTime.rat_neg))

/-! ### Polytime certificates for `agmosSolve` building blocks -/

private theorem computableInPolyTime_agmosM :
    ComputableInPolyTime agmosM encUnary encUnary := by
  unfold agmosM
  exact (ComputableInPolyTime.length_list (encPair encUnary encUnary)).comp'
    computableInPolyTime_edgePairs

private theorem computableInPolyTime_zEntries :
    ComputableInPolyTime (fun p : ℕ × List ℚ => zEntries p.1 p.2)
      (encPair encUnary (encList encRat)) (encList encRat) := by
  unfold zEntries
  have hrange : ComputableInPolyTime (fun p : ℕ × List ℚ => List.range (edgePairs p.1).length)
      (encPair encUnary (encList encRat)) (encList encUnary) :=
    ComputableInPolyTime.range.comp'
      (computableInPolyTime_agmosM.comp' (ComputableInPolyTime.fst encUnary (encList encRat)))
  refine ComputableInPolyTime.mapWithInput hrange ?_
  exact ComputableInPolyTime.listGetDWithInput
    ((ComputableInPolyTime.snd encUnary (encList encRat)).comp' (ComputableInPolyTime.fst _ _))
    (ComputableInPolyTime.snd _ _) 0

private theorem computableInPolyTime_agmosBz :
    ComputableInPolyTime agmosBz (encList encRat) encUnary := by
  unfold agmosBz
  exact computableInPolyTime_unary_sum.comp'
    (ComputableInPolyTime.map (ComputableInPolyTime.binary_size.comp' ComputableInPolyTime.rat_den))

private abbrev encPar : ((ℕ × ℕ) × List ℚ) ↪ List Bool :=
  encPair (encPair encUnary encUnary) (encList encRat)

private theorem computableInPolyTime_agmosD :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × List ℚ => agmosD p.1.1 p.1.2 p.2) encPar encUnary := by
  unfold agmosD
  have hn := (ComputableInPolyTime.fst encUnary encUnary).comp'
    (ComputableInPolyTime.fst (encPair encUnary encUnary) (encList encRat))
  have hk := (ComputableInPolyTime.snd encUnary encUnary).comp'
    (ComputableInPolyTime.fst (encPair encUnary encUnary) (encList encRat))
  have hzs := ComputableInPolyTime.snd (encPair encUnary encUnary) (encList encRat)
  have hM := computableInPolyTime_agmosM.comp' hn
  have hBz := computableInPolyTime_agmosBz.comp' hzs
  exact ComputableInPolyTime.unary_add'
    (ComputableInPolyTime.unary_add' (ComputableInPolyTime.unary_add' hM hBz) hk)
    (ComputableInPolyTime.const 2)

private theorem computableInPolyTime_agmosTau :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × List ℚ => agmosTau p.1.1 p.1.2 p.2)
      encPar encUnary := by
  unfold agmosTau
  have hn := (ComputableInPolyTime.fst encUnary encUnary).comp'
    (ComputableInPolyTime.fst (encPair encUnary encUnary) (encList encRat))
  have hk := (ComputableInPolyTime.snd encUnary encUnary).comp'
    (ComputableInPolyTime.fst (encPair encUnary encUnary) (encList encRat))
  have hM := computableInPolyTime_agmosM.comp' hn
  have hD := computableInPolyTime_agmosD
  exact ComputableInPolyTime.unary_mul'
    (ComputableInPolyTime.unary_mul'
      (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 8) hk) hM)
    (ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_mul' hM hD) (ComputableInPolyTime.const 1))

private theorem computableInPolyTime_agmosB :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × List ℚ => agmosB p.1.1 p.1.2 p.2) encPar encUnary := by
  unfold agmosB
  have hk := (ComputableInPolyTime.snd encUnary encUnary).comp'
    (ComputableInPolyTime.fst (encPair encUnary encUnary) (encList encRat))
  exact ComputableInPolyTime.unary_add'
    (ComputableInPolyTime.unary_add' computableInPolyTime_agmosTau hk)
    (ComputableInPolyTime.const 4)

private theorem computableInPolyTime_agmosInit :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × List ℚ => agmosInit p.1.1 p.1.2 p.2)
      encPar (encList encNat) := by
  unfold agmosInit
  have hzs := ComputableInPolyTime.snd (encPair encUnary encUnary) (encList encRat)
  refine ComputableInPolyTime.mapWithInput hzs ?_
  have hW0 : ComputableInPolyTime (fun x : ((ℕ × ℕ) × List ℚ) × ℚ => 2 ^ agmosB x.1.1.1 x.1.1.2 x.1.2)
      (encPair encPar encRat) encNat :=
    ComputableInPolyTime.binary_two_pow.comp'
      (computableInPolyTime_agmosB.comp' (ComputableInPolyTime.fst encPar encRat))
  have hcond := ComputableInPolyTime.rat_lt'
    (ComputableInPolyTime.const (0 : ℚ))
    (ComputableInPolyTime.snd encPar encRat)
  exact ComputableInPolyTime.ite_decide hcond hW0 (ComputableInPolyTime.const (0 : ℕ))

private abbrev encStepIn : (((ℕ × ℕ) × List ℚ) × List ℕ) ↪ List Bool :=
  encPair encPar (encList encNat)

private theorem computableInPolyTime_agmosViolated :
    ComputableInPolyTime
      (fun x : (((ℕ × ℕ) × List ℚ) × List ℕ) × ℕ =>
        agmosViolated x.1.1.1.1 x.1.1.1.2 x.1.1.2 x.1.2
          (wgOfWeights x.1.1.1.1 x.1.2).weightedSpanningTreeCount x.2)
      (encPair encStepIn encUnary) encBool := by
  unfold agmosViolated
  have hstep := ComputableInPolyTime.fst encStepIn encUnary
  have hpar := (ComputableInPolyTime.fst encPar (encList encNat)).comp' hstep
  have hnk := (ComputableInPolyTime.fst (encPair encUnary encUnary) (encList encRat)).comp' hpar
  have hn := (ComputableInPolyTime.fst encUnary encUnary).comp' hnk
  have hk := (ComputableInPolyTime.snd encUnary encUnary).comp' hnk
  have hzs := (ComputableInPolyTime.snd (encPair encUnary encUnary) (encList encRat)).comp' hpar
  have hws := (ComputableInPolyTime.snd encPar (encList encNat)).comp' hstep
  have hi := ComputableInPolyTime.snd encStepIn encUnary
  have hzi := ComputableInPolyTime.listGetDWithInput hzs hi (0 : ℚ)
  have hZ := computableInPolyTime_treeCount.comp' (hn.prod hws)
  have hws0 := computableInPolyTime_listSet.comp'
    ((hws.prod hi).prod (ComputableInPolyTime.const 0))
  have hZout := computableInPolyTime_treeCount.comp' (hn.prod hws0)
  have hkQ := ComputableInPolyTime.rat_natCast.comp'
    (ComputableInPolyTime.unary_to_binary.comp' hk)
  have hlhs := ComputableInPolyTime.rat_mul'
    (ComputableInPolyTime.rat_add' (ComputableInPolyTime.const (1 : ℚ))
      (ComputableInPolyTime.rat_div' (ComputableInPolyTime.const (1 : ℚ)) hkQ))
    hzi
  have hZinQ := ComputableInPolyTime.rat_intCast.comp'
    (ComputableInPolyTime.intBin_sub' hZ hZout)
  have hZQ := ComputableInPolyTime.rat_intCast.comp' hZ
  have hrhs := ComputableInPolyTime.rat_div' hZinQ hZQ
  have hcond := ComputableInPolyTime.rat_lt' (ComputableInPolyTime.const (0 : ℚ)) hzi
  have htest := ComputableInPolyTime.rat_lt' hlhs hrhs
  exact ComputableInPolyTime.ite_decide hcond htest (ComputableInPolyTime.const false)

private theorem computableInPolyTime_agmosStepBody :
    ComputableInPolyTime
      (fun x : (((ℕ × ℕ) × List ℚ) × List ℕ) × ℕ =>
        let n := x.1.1.1.1
        let k := x.1.1.1.2
        let zs := x.1.1.2
        let ws := x.1.2
        let i := x.2
        let Z := (wgOfWeights n ws).weightedSpanningTreeCount
        let zi := zs.getD i 0
        let wi := ws.getD i 0
        let Zout := (wgOfWeights n (listSet ws i 0)).weightedSpanningTreeCount
        let Zin := Z - Zout
        let t : ℚ := (1 + 1 / (2 * (k : ℚ))) * zi
        let alphaExact : ℚ := (t * (Zout : ℚ)) / ((1 - t) * (Zin : ℚ))
        let alpha : ℚ := max (1 / 2 : ℚ) alphaExact
        let wNewRaw : ℕ := ratCeilNat (alpha * (wi : ℚ))
        let wNew : ℕ := min wi (max 1 wNewRaw)
        listSet ws i wNew)
      (encPair encStepIn encUnary) (encList encNat) := by
  have hstep := ComputableInPolyTime.fst encStepIn encUnary
  have hpar := (ComputableInPolyTime.fst encPar (encList encNat)).comp' hstep
  have hnk := (ComputableInPolyTime.fst (encPair encUnary encUnary) (encList encRat)).comp' hpar
  have hn := (ComputableInPolyTime.fst encUnary encUnary).comp' hnk
  have hk := (ComputableInPolyTime.snd encUnary encUnary).comp' hnk
  have hzs := (ComputableInPolyTime.snd (encPair encUnary encUnary) (encList encRat)).comp' hpar
  have hws := (ComputableInPolyTime.snd encPar (encList encNat)).comp' hstep
  have hi := ComputableInPolyTime.snd encStepIn encUnary
  have hZ := computableInPolyTime_treeCount.comp' (hn.prod hws)
  have hzi := ComputableInPolyTime.listGetDWithInput hzs hi (0 : ℚ)
  have hwi := ComputableInPolyTime.listGetDWithInput hws hi (0 : ℕ)
  have hws0 := computableInPolyTime_listSet.comp'
    ((hws.prod hi).prod (ComputableInPolyTime.const 0))
  have hZout := computableInPolyTime_treeCount.comp' (hn.prod hws0)
  have hZin := ComputableInPolyTime.intBin_sub' hZ hZout
  have hkQ := ComputableInPolyTime.rat_natCast.comp'
    (ComputableInPolyTime.unary_to_binary.comp' hk)
  have ht := ComputableInPolyTime.rat_mul'
    (ComputableInPolyTime.rat_add' (ComputableInPolyTime.const (1 : ℚ))
      (ComputableInPolyTime.rat_div' (ComputableInPolyTime.const (1 : ℚ))
        (ComputableInPolyTime.rat_mul' (ComputableInPolyTime.const (2 : ℚ)) hkQ)))
    hzi
  have hZoutQ := ComputableInPolyTime.rat_intCast.comp' hZout
  have hZinQ := ComputableInPolyTime.rat_intCast.comp' hZin
  have halphaExact := ComputableInPolyTime.rat_div'
    (ComputableInPolyTime.rat_mul' ht hZoutQ)
    (ComputableInPolyTime.rat_mul'
      (ComputableInPolyTime.rat_sub' (ComputableInPolyTime.const (1 : ℚ)) ht) hZinQ)
  have halpha := computableInPolyTime_rat_max.comp'
    ((ComputableInPolyTime.const (1 / 2 : ℚ)).prod halphaExact)
  have hwiQ := ComputableInPolyTime.rat_natCast.comp' hwi
  have hwNewRaw := computableInPolyTime_ratCeilNat.comp'
    (ComputableInPolyTime.rat_mul' halpha hwiQ)
  have hwNewMax := computableInPolyTime_binary_max.comp'
    ((ComputableInPolyTime.const (1 : ℕ)).prod hwNewRaw)
  have hwNew := computableInPolyTime_binary_min.comp' (hwi.prod hwNewMax)
  exact computableInPolyTime_listSet_bin.comp' ((hws.prod hi).prod hwNew)

private theorem computableInPolyTime_agmosStep :
    ComputableInPolyTime (fun p : ((ℕ × ℕ) × List ℚ) × List ℕ =>
      agmosStep p.1.1.1 p.1.1.2 p.1.2 p.2)
      encStepIn (encList encNat) := by
  have hpar := ComputableInPolyTime.fst encPar (encList encNat)
  have hnk := (ComputableInPolyTime.fst (encPair encUnary encUnary) (encList encRat)).comp' hpar
  have hn := (ComputableInPolyTime.fst encUnary encUnary).comp' hnk
  have hk := (ComputableInPolyTime.snd encUnary encUnary).comp' hnk
  have hzs := (ComputableInPolyTime.snd (encPair encUnary encUnary) (encList encRat)).comp' hpar
  have hws := ComputableInPolyTime.snd encPar (encList encNat)
  have hZ := computableInPolyTime_treeCount.comp' (hn.prod hws)
  have hZle0 : ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × List ℚ) × List ℕ =>
        decide ((wgOfWeights p.1.1.1 p.2).weightedSpanningTreeCount ≤ 0))
      encStepIn encBool :=
    ComputableInPolyTime.intBin_le.comp' (hZ.prod (ComputableInPolyTime.const (0 : ℤ)))
  have hkeq0 : ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × List ℚ) × List ℕ => decide (p.1.1.2 = 0))
      encStepIn encBool :=
    (ComputableInPolyTime.unary_beq hk (ComputableInPolyTime.const 0)).of_enc_eq fun p =>
      congrArg encBool (by by_cases h : p.1.1.2 = 0 <;> simp [h])
  have hguard : ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × List ℚ) × List ℕ =>
        decide ((wgOfWeights p.1.1.1 p.2).weightedSpanningTreeCount ≤ 0 ∨ p.1.1.2 = 0))
      encStepIn encBool :=
    (ComputableInPolyTime.bool_or.comp' (hZle0.prod hkeq0)).of_enc_eq fun p =>
      congrArg encBool (by
        by_cases h1 : (wgOfWeights p.1.1.1 p.2).weightedSpanningTreeCount ≤ 0 <;>
        by_cases h2 : p.1.1.2 = 0 <;> simp [h1, h2])
  have hrange : ComputableInPolyTime (fun p : ((ℕ × ℕ) × List ℚ) × List ℕ => List.range p.1.2.length)
      encStepIn (encList encUnary) :=
    ComputableInPolyTime.range.comp' ((ComputableInPolyTime.length_list encRat).comp' hzs)
  have hfind := ComputableInPolyTime.findWithInput
    (test := fun (p : ((ℕ × ℕ) × List ℚ) × List ℕ) (i : ℕ) =>
      agmosViolated p.1.1.1 p.1.1.2 p.1.2 p.2
        (wgOfWeights p.1.1.1 p.2).weightedSpanningTreeCount i)
    hrange computableInPolyTime_agmosViolated
  have helse := ComputableInPolyTime.optionElimWithInput
    (body := fun (p : ((ℕ × ℕ) × List ℚ) × List ℕ) (i : ℕ) =>
      let n := p.1.1.1
      let k := p.1.1.2
      let zs := p.1.2
      let ws := p.2
      let Z := (wgOfWeights n ws).weightedSpanningTreeCount
      let zi := zs.getD i 0
      let wi := ws.getD i 0
      let Zout := (wgOfWeights n (listSet ws i 0)).weightedSpanningTreeCount
      let Zin := Z - Zout
      let t : ℚ := (1 + 1 / (2 * (k : ℚ))) * zi
      let alphaExact : ℚ := (t * (Zout : ℚ)) / ((1 - t) * (Zin : ℚ))
      let alpha : ℚ := max (1 / 2 : ℚ) alphaExact
      let wNewRaw : ℕ := ratCeilNat (alpha * (wi : ℚ))
      let wNew : ℕ := min wi (max 1 wNewRaw)
      listSet ws i wNew)
    hfind hws computableInPolyTime_agmosStepBody
  have hfull := ComputableInPolyTime.ite_decide hguard hws helse
  refine hfull.of_enc_eq fun p => congrArg (encList encNat) ?_
  unfold agmosStep
  dsimp only
  split_ifs
  · rfl
  · cases (List.range p.1.2.length).find?
        (agmosViolated p.1.1.1 p.1.1.2 p.1.2 p.2
          (wgOfWeights p.1.1.1 p.2).weightedSpanningTreeCount) <;> rfl

/-! ### Full algorithm polytime bound and proof of `AGMOS_Theorem_5_2_Statement` -/

attribute [local irreducible] zEntries agmosTau agmosInit agmosStep

private theorem computableInPolyTime_agmosLoop :
    ComputableInPolyTime
      (fun p : (ℕ × List ℚ) × ℕ =>
        let zs := zEntries p.1.1 p.1.2
        (agmosStep p.1.1 p.2 zs)^[agmosTau p.1.1 p.2 zs] (agmosInit p.1.1 p.2 zs))
      (encPair (encPair encUnary (encList encRat)) encUnary)
      (encList encNat) := by
  have hnz := ComputableInPolyTime.fst (encPair encUnary (encList encRat)) encUnary
  have hn := (ComputableInPolyTime.fst encUnary (encList encRat)).comp' hnz
  have hk := ComputableInPolyTime.snd (encPair encUnary (encList encRat)) encUnary
  have hzs := computableInPolyTime_zEntries.comp' hnz
  have hpar : ComputableInPolyTime (fun p : (ℕ × List ℚ) × ℕ => ((p.1.1, p.2), zEntries p.1.1 p.1.2))
      (encPair (encPair encUnary (encList encRat)) encUnary) encPar :=
    (hn.prod hk).prod hzs
  have hcount := computableInPolyTime_agmosTau.comp' hpar
  have hinit := computableInPolyTime_agmosInit.comp' hpar
  exact ComputableInPolyTime.iterateWith_of_bounded_growth
    (step := fun (par : (ℕ × ℕ) × List ℚ) (ws : List ℕ) => agmosStep par.1.1 par.1.2 par.2 ws)
    hpar hcount hinit computableInPolyTime_agmosStep
    (growth := fun _ => 0) (.const 0)
    (fun p ws => by
      simpa only [Nat.add_zero] using length_encList_agmosStep_le p.1.1 p.2 (zEntries p.1.1 p.1.2) ws)

/-- **`agmosSolve` is computable in polynomial time** under unary `(n, k)` and binary rational
list `z`. -/
theorem agmosSolve_polyTime :
    ComputableInPolyTime (fun p : (ℕ × List ℚ) × ℕ => agmosSolve p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary (encList encRat)) encUnary)
      (encList encRat) := by
  have hnz := ComputableInPolyTime.fst (encPair encUnary (encList encRat)) encUnary
  have hn := (ComputableInPolyTime.fst encUnary (encList encRat)).comp' hnz
  have hk := ComputableInPolyTime.snd (encPair encUnary (encList encRat)) encUnary
  have hnle1 := ComputableInPolyTime.unary_le.comp' (hn.prod (ComputableInPolyTime.const 1))
  have hkeq0 : ComputableInPolyTime (fun p : (ℕ × List ℚ) × ℕ => decide (p.2 = 0))
      (encPair (encPair encUnary (encList encRat)) encUnary) encBool :=
    (ComputableInPolyTime.unary_beq hk (ComputableInPolyTime.const 0)).of_enc_eq fun p =>
      congrArg encBool (by by_cases h : p.2 = 0 <;> simp [h])
  have hguard : ComputableInPolyTime (fun p : (ℕ × List ℚ) × ℕ => decide (p.1.1 ≤ 1 ∨ p.2 = 0))
      (encPair (encPair encUnary (encList encRat)) encUnary) encBool :=
    (ComputableInPolyTime.bool_or.comp' (hnle1.prod hkeq0)).of_enc_eq fun p =>
      congrArg encBool (by by_cases h1 : p.1.1 ≤ 1 <;> by_cases h2 : p.2 = 0 <;> simp [h1, h2])
  have hcast := (ComputableInPolyTime.map ComputableInPolyTime.rat_natCast).comp'
    computableInPolyTime_agmosLoop
  have hfull := ComputableInPolyTime.ite_decide hguard (ComputableInPolyTime.const ([] : List ℚ)) hcast
  exact hfull.of_enc_eq fun p => congrArg (encList encRat) (by unfold agmosSolve; rfl)

/-- **Proof of `[AGMOS10, Theorem 5.2]`** (and Section 7, `agmos_shayan.pdf`, pp. 11, 15–19):
there is a polynomial-time algorithm computing positive edge weights `λ` whose `λ`-uniform
spanning tree distribution satisfies `P_{μ_λ}[e ∈ T] ≤ (1 + 1 / k) z_e` for every `e ∈ E`. -/
theorem agmos_theorem_5_2 : AGMOS_Theorem_5_2_Statement :=
  ⟨fun p => agmosSolve p.1.1 p.1.2 p.2, agmosSolve_polyTime,
    fun n z k hk hpoly => agmosSolve_spec n z k hk hpoly⟩

end MetricTSP
