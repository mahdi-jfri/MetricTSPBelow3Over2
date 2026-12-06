module

public import MetricTSP.Final.Helpers
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Rat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
import MetricTSP.Algorithm.LambdaStep
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size

/-!
# Polynomial-time computability of the list-level helpers for Algorithm 1

This file proves `Turing.MultiTapeTM.ComputableInPolyTime` for every list-level helper introduced
in `MetricTSP/Final/Helpers.lean` and for `removeV0`:

* `hkNumCities_polyTime`: computing `n = hkNumCities inst` in unary from `encList encNat`.
* `algT_polyTime`, `algQ_polyTime`: computing `algT n` and `algQ n` in unary.
* `splitVecList_polyTime`: computing `splitVecList n x` in layout `edgePairs (n + 1)`.
* `splitInstanceList_polyTime`: computing `splitInstanceList inst` in `instanceList` layout.
* `canonEdges_polyTime`: computing the deduplicated canonical edge list `canonEdges n edges`.
* `oddVerticesList_polyTime`: computing the sorted list of odd-degree vertices
  `oddVerticesList n edges`.
* `removeV0_polyTime`: computing `removeV0 n t' = t'.erase n`.
-/

public section

namespace MetricTSP

open Turing.MultiTapeTM ComputableInPolyTime

/-! ## `hkNumCities`, `algT`, `algQ` -/

/-- `hkNumCities` is computable in polynomial time (returning `n` in unary). -/
theorem hkNumCities_polyTime :
    ComputableInPolyTime hkNumCities (encList encNat) encUnary := by
  have hbin : ComputableInPolyTime hkNumCities (encList encNat) encNat := by
    have hhead : ComputableInPolyTime (fun inst : List ℕ => inst.headD 0)
        (encList encNat) encNat :=
      headD (encA := encNat) (encL := encList encNat) 0
    have hlen_b : ComputableInPolyTime (fun inst : List ℕ => inst.length)
        (encList encNat) encNat :=
      unary_to_binary.comp (length (enc := encNat))
    have hsq : ComputableInPolyTime (fun inst : List ℕ => inst.headD 0 * inst.headD 0 + 1)
        (encList encNat) encNat :=
      binary_add.comp ((binary_mul.comp (hhead.prod hhead)).prod (const 1))
    have hcond : ComputableInPolyTime
        (fun inst : List ℕ => inst.length == inst.headD 0 * inst.headD 0 + 1)
        (encList encNat) encBool :=
      ComputableInPolyTime.beq hlen_b hsq
    unfold hkNumCities
    exact ComputableInPolyTime.ite hcond hhead (const 0)
  exact binary_to_unary_bounded hbin (length (enc := encNat)) hkNumCities_le_length

/-- `algT n = 2 * n + 200` is computable in polynomial time in unary. -/
theorem algT_polyTime :
    ComputableInPolyTime algT encUnary encUnary := by
  unfold algT
  fun_prop

/-- `algQ n = 10 ^ 36 * n` is computable in polynomial time in unary. -/
theorem algQ_polyTime :
    ComputableInPolyTime algQ encUnary encUnary := by
  unfold algQ
  exact unary_mul.comp ((const (10 ^ 36)).prod id')

/-! ## `splitVecList` -/

private theorem edgePos_polyTime :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => edgePos p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary encUnary) encUnary) encUnary := by
  unfold edgePos edgeBlockOffset
  have h1 : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × ℕ => p.1.2 * (2 * p.1.1 - p.1.2 - 1))
      (encPair (encPair encUnary encUnary) encUnary) encUnary := by
    fun_prop
  have hdiv : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × ℕ => p.1.2 * (2 * p.1.1 - p.1.2 - 1) / 2)
      (encPair (encPair encUnary encUnary) encUnary) encUnary :=
    (unary_div_const 2).comp h1
  have h2 : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × ℕ => p.2 - p.1.2 - 1)
      (encPair (encPair encUnary encUnary) encUnary) encUnary := by
    fun_prop
  exact unary_add' hdiv h2

/-- `splitVecList` is computable in polynomial time. -/
theorem splitVecList_polyTime :
    ComputableInPolyTime (fun p : ℕ × List ℚ => splitVecList p.1 p.2)
      (encPair encUnary (encList encRat)) (encList encRat) := by
  unfold splitVecList
  have hep : ComputableInPolyTime (fun p : ℕ × List ℚ => edgePairs (p.1 + 1))
      (encPair encUnary (encList encRat)) (encList (encPair encUnary encUnary)) :=
    computableInPolyTime_edgePairs.comp (unary_add' (fst encUnary (encList encRat)) (const 1))
  refine mapWithInput hep ?_
  let encS := encPair (encPair encUnary (encList encRat)) (encPair encUnary encUnary)
  have hn : ComputableInPolyTime (fun s : (ℕ × List ℚ) × (ℕ × ℕ) => s.1.1) encS encUnary :=
    (fst encUnary (encList encRat)).comp (fst _ _)
  have hx : ComputableInPolyTime (fun s : (ℕ × List ℚ) × (ℕ × ℕ) => s.1.2) encS (encList encRat) :=
    (snd encUnary (encList encRat)).comp (fst _ _)
  have hu : ComputableInPolyTime (fun s : (ℕ × List ℚ) × (ℕ × ℕ) => s.2.1) encS encUnary :=
    (fst encUnary encUnary).comp (snd _ _)
  have hv : ComputableInPolyTime (fun s : (ℕ × List ℚ) × (ℕ × ℕ) => s.2.2) encS encUnary :=
    (snd encUnary encUnary).comp (snd _ _)
  have hc1 : ComputableInPolyTime
      (fun s : (ℕ × List ℚ) × (ℕ × ℕ) => (s.2.1 == 0) && (s.2.2 == s.1.1)) encS encBool :=
    bool_and' (ComputableInPolyTime.beq hu (const 0)) (ComputableInPolyTime.beq hv hn)
  have hc2 : ComputableInPolyTime
      (fun s : (ℕ × List ℚ) × (ℕ × ℕ) => s.2.1 == 0) encS encBool :=
    ComputableInPolyTime.beq hu (const 0)
  have hc3 : ComputableInPolyTime
      (fun s : (ℕ × List ℚ) × (ℕ × ℕ) => s.2.2 == s.1.1) encS encBool :=
    ComputableInPolyTime.beq hv hn
  have hpos0v : ComputableInPolyTime
      (fun s : (ℕ × List ℚ) × (ℕ × ℕ) => edgePos s.1.1 0 s.2.2) encS encUnary :=
    edgePos_polyTime.comp ((hn.prod (const 0)).prod hv)
  have hpos0u : ComputableInPolyTime
      (fun s : (ℕ × List ℚ) × (ℕ × ℕ) => edgePos s.1.1 0 s.2.1) encS encUnary :=
    edgePos_polyTime.comp ((hn.prod (const 0)).prod hu)
  have hposuv : ComputableInPolyTime
      (fun s : (ℕ × List ℚ) × (ℕ × ℕ) => edgePos s.1.1 s.2.1 s.2.2) encS encUnary :=
    edgePos_polyTime.comp ((hn.prod hu).prod hv)
  have hb2 : ComputableInPolyTime
      (fun s : (ℕ × List ℚ) × (ℕ × ℕ) => s.1.2.getD (edgePos s.1.1 0 s.2.2) 0 / 2) encS encRat :=
    rat_div' (listGetDWithInput hx hpos0v 0) (const 2)
  have hb3 : ComputableInPolyTime
      (fun s : (ℕ × List ℚ) × (ℕ × ℕ) => s.1.2.getD (edgePos s.1.1 0 s.2.1) 0 / 2) encS encRat :=
    rat_div' (listGetDWithInput hx hpos0u 0) (const 2)
  have hb4 : ComputableInPolyTime
      (fun s : (ℕ × List ℚ) × (ℕ × ℕ) => s.1.2.getD (edgePos s.1.1 s.2.1 s.2.2) 0) encS encRat :=
    listGetDWithInput hx hposuv 0
  exact ComputableInPolyTime.ite hc1 (const (1 : ℚ))
    (ComputableInPolyTime.ite hc2 hb2 (ComputableInPolyTime.ite hc3 hb3 hb4))

/-! ## `splitInstanceList` -/

/-- `splitInstanceList` is computable in polynomial time. -/
theorem splitInstanceList_polyTime :
    ComputableInPolyTime splitInstanceList (encList encNat) (encList encNat) := by
  have hn := hkNumCities_polyTime
  have hn1 : ComputableInPolyTime (fun inst : List ℕ => hkNumCities inst + 1)
      (encList encNat) encUnary :=
    unary_add' hn (const 1)
  have hhead : ComputableInPolyTime (fun inst : List ℕ => hkNumCities inst + 1)
      (encList encNat) encNat :=
    unary_to_binary.comp hn1
  have hrange : ComputableInPolyTime (fun inst : List ℕ => List.range (hkNumCities inst + 1))
      (encList encNat) (encList encUnary) :=
    range.comp hn1
  have hbody : ComputableInPolyTime
      (fun inst : List ℕ =>
        (List.range (hkNumCities inst + 1)).flatMap fun u =>
          (List.range (hkNumCities inst + 1)).map fun v =>
            let pu := if u < hkNumCities inst then u else 0
            let pv := if v < hkNumCities inst then v else 0
            if pu == pv then 0 else inst.getD (1 + pu * hkNumCities inst + pv) 0)
      (encList encNat) (encList encNat) := by
    refine flatMapWithInput hrange ?_
    have hrange' : ComputableInPolyTime
        (fun p : List ℕ × ℕ => List.range (hkNumCities p.1 + 1))
        (encPair (encList encNat) encUnary) (encList encUnary) :=
      hrange.comp (fst (encList encNat) encUnary)
    refine mapWithInput hrange' ?_
    let encT := encPair (encPair (encList encNat) encUnary) encUnary
    have hinst : ComputableInPolyTime (fun t : (List ℕ × ℕ) × ℕ => t.1.1) encT (encList encNat) :=
      (fst (encList encNat) encUnary).comp (fst _ _)
    have htn : ComputableInPolyTime (fun t : (List ℕ × ℕ) × ℕ => hkNumCities t.1.1) encT encUnary :=
      hn.comp hinst
    have hu : ComputableInPolyTime (fun t : (List ℕ × ℕ) × ℕ => t.1.2) encT encUnary :=
      (snd (encList encNat) encUnary).comp (fst _ _)
    have hv : ComputableInPolyTime (fun t : (List ℕ × ℕ) × ℕ => t.2) encT encUnary :=
      snd _ _
    have hpu : ComputableInPolyTime
        (fun t : (List ℕ × ℕ) × ℕ => if t.1.2 < hkNumCities t.1.1 then t.1.2 else 0)
        encT encUnary :=
      ite_decide (unary_lt' hu htn) hu (const 0)
    have hpv : ComputableInPolyTime
        (fun t : (List ℕ × ℕ) × ℕ => if t.2 < hkNumCities t.1.1 then t.2 else 0)
        encT encUnary :=
      ite_decide (unary_lt' hv htn) hv (const 0)
    have hidx : ComputableInPolyTime
        (fun t : (List ℕ × ℕ) × ℕ =>
          1 + (if t.1.2 < hkNumCities t.1.1 then t.1.2 else 0) * hkNumCities t.1.1 +
            (if t.2 < hkNumCities t.1.1 then t.2 else 0))
        encT encUnary :=
      unary_add' (unary_add' (const 1) (unary_mul' hpu htn)) hpv
    have hcond : ComputableInPolyTime
        (fun t : (List ℕ × ℕ) × ℕ =>
          (if t.1.2 < hkNumCities t.1.1 then t.1.2 else 0) ==
            (if t.2 < hkNumCities t.1.1 then t.2 else 0))
        encT encBool :=
      ComputableInPolyTime.beq hpu hpv
    exact ComputableInPolyTime.ite hcond (const 0) (listGetDWithInput hinst hidx 0)
  unfold splitInstanceList
  exact (cons encNat).comp (hhead.prod hbody)

/-! ## `hasUndirectedEdge`, `canonEdges`, `degreeInPairs`, `oddVerticesList` -/

private theorem hasUndirectedEdge_polyTime :
    ComputableInPolyTime (fun p : List (ℕ × ℕ) × (ℕ × ℕ) => hasUndirectedEdge p.1 p.2.1 p.2.2)
      (encPair (encList (encPair encNat encNat)) (encPair encNat encNat)) encBool := by
  unfold hasUndirectedEdge
  refine anyWithInput (fst _ _) ?_
  let encE := encPair (encPair (encList (encPair encNat encNat)) (encPair encNat encNat))
    (encPair encNat encNat)
  have hu : ComputableInPolyTime
      (fun s : (List (ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ) => s.1.2.1) encE encNat :=
    (fst encNat encNat).comp ((snd _ _).comp (fst _ _))
  have hv : ComputableInPolyTime
      (fun s : (List (ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ) => s.1.2.2) encE encNat :=
    (snd encNat encNat).comp ((snd _ _).comp (fst _ _))
  have hq1 : ComputableInPolyTime
      (fun s : (List (ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ) => s.2.1) encE encNat :=
    (fst encNat encNat).comp (snd _ _)
  have hq2 : ComputableInPolyTime
      (fun s : (List (ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ) => s.2.2) encE encNat :=
    (snd encNat encNat).comp (snd _ _)
  exact bool_or'
    (bool_and' (ComputableInPolyTime.beq hq1 hu) (ComputableInPolyTime.beq hq2 hv))
    (bool_and' (ComputableInPolyTime.beq hq1 hv) (ComputableInPolyTime.beq hq2 hu))

/-- `canonEdges` is computable in polynomial time. -/
theorem canonEdges_polyTime :
    ComputableInPolyTime (fun p : ℕ × List (ℕ × ℕ) => canonEdges p.1 p.2)
      (encPair encUnary (encList (encPair encNat encNat)))
      (encList (encPair encNat encNat)) := by
  unfold canonEdges
  have hep_u : ComputableInPolyTime (fun p : ℕ × List (ℕ × ℕ) => edgePairs p.1)
      (encPair encUnary (encList (encPair encNat encNat)))
      (encList (encPair encUnary encUnary)) :=
    computableInPolyTime_edgePairs.comp (fst _ _)
  have hp2b : ComputableInPolyTime (fun q : ℕ × ℕ => q)
      (encPair encUnary encUnary) (encPair encNat encNat) :=
    (unary_to_binary.comp (fst encUnary encUnary)).prod
      (unary_to_binary.comp (snd encUnary encUnary))
  have hep_b : ComputableInPolyTime (fun p : ℕ × List (ℕ × ℕ) => edgePairs p.1)
      (encPair encUnary (encList (encPair encNat encNat)))
      (encList (encPair encNat encNat)) := by
    have h := (map hp2b).comp hep_u
    simpa only [Function.comp_def, List.map_id'] using h
  refine filterWithInput hep_b ?_
  have hedges : ComputableInPolyTime
      (fun s : (ℕ × List (ℕ × ℕ)) × (ℕ × ℕ) => s.1.2)
      (encPair (encPair encUnary (encList (encPair encNat encNat))) (encPair encNat encNat))
      (encList (encPair encNat encNat)) :=
    (snd _ _).comp (fst _ _)
  exact hasUndirectedEdge_polyTime.comp (hedges.prod (snd _ _))

private theorem degreeInPairs_polyTime :
    ComputableInPolyTime (fun p : (ℕ × List (ℕ × ℕ)) × ℕ => degreeInPairs p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary (encList (encPair encNat encNat))) encUnary) encUnary := by
  unfold degreeInPairs
  let encD := encPair (encPair encUnary (encList (encPair encNat encNat))) encUnary
  have hrange : ComputableInPolyTime
      (fun p : (ℕ × List (ℕ × ℕ)) × ℕ => List.range p.1.1) encD (encList encUnary) :=
    range.comp ((fst _ _).comp (fst _ _))
  have hfilt : ComputableInPolyTime
      (fun p : (ℕ × List (ℕ × ℕ)) × ℕ =>
        (List.range p.1.1).filter fun w => decide (w ≠ p.2) && hasUndirectedEdge p.1.2 p.2 w)
      encD (encList encUnary) := by
    refine filterWithInput hrange ?_
    let encF := encPair encD encUnary
    have hedges : ComputableInPolyTime
        (fun s : ((ℕ × List (ℕ × ℕ)) × ℕ) × ℕ => s.1.1.2) encF
        (encList (encPair encNat encNat)) :=
      (snd _ _).comp ((fst _ _).comp (fst _ _))
    have hv_u : ComputableInPolyTime
        (fun s : ((ℕ × List (ℕ × ℕ)) × ℕ) × ℕ => s.1.2) encF encUnary :=
      (snd _ _).comp (fst _ _)
    have hw_u : ComputableInPolyTime
        (fun s : ((ℕ × List (ℕ × ℕ)) × ℕ) × ℕ => s.2) encF encUnary :=
      snd _ _
    have hne : ComputableInPolyTime
        (fun s : ((ℕ × List (ℕ × ℕ)) × ℕ) × ℕ => decide (s.2 ≠ s.1.2)) encF encBool := by
      have h := bool_not.comp (ComputableInPolyTime.beq hw_u hv_u)
      refine h.of_enc_eq fun s => congrArg encBool ?_
      by_cases h' : s.2 = s.1.2 <;> simp [h']
    have hhas : ComputableInPolyTime
        (fun s : ((ℕ × List (ℕ × ℕ)) × ℕ) × ℕ => hasUndirectedEdge s.1.1.2 s.1.2 s.2)
        encF encBool :=
      hasUndirectedEdge_polyTime.comp
        (hedges.prod ((unary_to_binary.comp hv_u).prod (unary_to_binary.comp hw_u)))
    exact bool_and' hne hhas
  exact (length (enc := encUnary)).comp hfilt

/-- `oddVerticesList` is computable in polynomial time (outputting binary city numbers). -/
theorem oddVerticesList_polyTime :
    ComputableInPolyTime (fun p : ℕ × List (ℕ × ℕ) => oddVerticesList p.1 p.2)
      (encPair encUnary (encList (encPair encNat encNat))) (encList encNat) := by
  unfold oddVerticesList
  have hrange : ComputableInPolyTime (fun p : ℕ × List (ℕ × ℕ) => List.range p.1)
      (encPair encUnary (encList (encPair encNat encNat))) (encList encUnary) :=
    range.comp (fst _ _)
  have hfilt_u : ComputableInPolyTime
      (fun p : ℕ × List (ℕ × ℕ) =>
        (List.range p.1).filter fun v => decide (degreeInPairs p.1 p.2 v % 2 = 1))
      (encPair encUnary (encList (encPair encNat encNat))) (encList encUnary) := by
    refine filterWithInput hrange ?_
    have hmod : ComputableInPolyTime
        (fun s : (ℕ × List (ℕ × ℕ)) × ℕ => degreeInPairs s.1.1 s.1.2 s.2 % 2)
        (encPair (encPair encUnary (encList (encPair encNat encNat))) encUnary) encUnary :=
      unary_mod' degreeInPairs_polyTime (const 2)
    have hbeq := ComputableInPolyTime.beq hmod (const 1)
    exact hbeq.of_enc_eq fun s => congrArg encBool (by
      by_cases h : degreeInPairs s.1.1 s.1.2 s.2 % 2 = 1 <;> simp [h])
  have hmap := (map unary_to_binary).comp hfilt_u
  simpa only [Function.comp_def, List.map_id'] using hmap

/-! ## `removeV0` (`List.erase`) -/

private def eraseStep (n : ℕ) (st : Bool × List ℕ) (x : ℕ) : Bool × List ℕ :=
  if !st.1 && (x == n) then (true, st.2) else (st.1, st.2 ++ [x])

private theorem foldl_eraseStep_eq (n : ℕ) (l : List ℕ) (erased : Bool) (acc : List ℕ) :
    (l.foldl (eraseStep n) (erased, acc)).2 =
      acc ++ if erased then l else l.erase n := by
  induction l generalizing erased acc with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, eraseStep]
    cases erased with
    | true =>
      simp only [Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte, ih,
        List.append_assoc, List.singleton_append]
    | false =>
      by_cases hx : x = n
      · subst hx
        simp only [Bool.not_false, beq_self_eq_true, Bool.and_self, ↓reduceIte, ih,
          List.erase_cons_head, Bool.false_eq_true]
      · have hbeq : (x == n) = false := beq_false_of_ne hx
        have htail : (x :: xs).erase n = x :: xs.erase n := List.erase_cons_tail (by simpa using hbeq)
        simp only [Bool.not_false, hbeq, Bool.and_false, Bool.false_eq_true, ↓reduceIte, ih,
          htail, List.append_assoc, List.singleton_append]

private theorem removeV0_eq_foldl (n : ℕ) (l : List ℕ) :
    removeV0 n l = (l.foldl (eraseStep n) (false, [])).2 := by
  rw [foldl_eraseStep_eq]
  simp [removeV0]

/-- `removeV0 n t' = t'.erase n` is computable in polynomial time. -/
theorem removeV0_polyTime :
    ComputableInPolyTime (fun p : ℕ × List ℕ => removeV0 p.1 p.2)
      (encPair encNat (encList encNat)) (encList encNat) := by
  let encSt := encPair encBool (encList encNat)
  have hstep : ComputableInPolyTime
      (fun q : (ℕ × (Bool × List ℕ)) × ℕ => eraseStep q.1.1 q.1.2 q.2)
      (encPair (encPair encNat encSt) encNat) encSt := by
    unfold eraseStep
    let encQ := encPair (encPair encNat encSt) encNat
    have hn : ComputableInPolyTime (fun q : (ℕ × (Bool × List ℕ)) × ℕ => q.1.1) encQ encNat :=
      (fst encNat encSt).comp (fst _ _)
    have hb : ComputableInPolyTime (fun q : (ℕ × (Bool × List ℕ)) × ℕ => q.1.2.1) encQ encBool :=
      (fst encBool (encList encNat)).comp ((snd encNat encSt).comp (fst _ _))
    have hacc : ComputableInPolyTime (fun q : (ℕ × (Bool × List ℕ)) × ℕ => q.1.2.2) encQ
        (encList encNat) :=
      (snd encBool (encList encNat)).comp ((snd encNat encSt).comp (fst _ _))
    have hx : ComputableInPolyTime (fun q : (ℕ × (Bool × List ℕ)) × ℕ => q.2) encQ encNat :=
      snd _ _
    have hcond : ComputableInPolyTime
        (fun q : (ℕ × (Bool × List ℕ)) × ℕ => !q.1.2.1 && (q.2 == q.1.1)) encQ encBool :=
      bool_and' (bool_not.comp hb) (ComputableInPolyTime.beq hx hn)
    have hthen : ComputableInPolyTime
        (fun q : (ℕ × (Bool × List ℕ)) × ℕ => (true, q.1.2.2)) encQ encSt :=
      (const true).prod hacc
    have hsing : ComputableInPolyTime
        (fun q : (ℕ × (Bool × List ℕ)) × ℕ => [q.2]) encQ (encList encNat) := by
      have h := (cons encNat).comp' (hx.prod (const []))
      exact h
    have helse : ComputableInPolyTime
        (fun q : (ℕ × (Bool × List ℕ)) × ℕ => (q.1.2.1, q.1.2.2 ++ [q.2])) encQ encSt :=
      hb.prod ((listAppend encNat).comp (hacc.prod hsing))
    exact ComputableInPolyTime.ite hcond hthen helse
  have hpoly : PolyBounded (fun p : ℕ × List ℕ => (encPair encNat (encList encNat) p).length)
      (fun p : ℕ × List ℕ => 2 * (encPair encNat (encList encNat) p).length + 1) :=
    ((PolyBounded.const 2).mul PolyBounded.self).add (PolyBounded.const 1)
  have hgrowth : ∀ (p : ℕ × List ℕ) (st : Bool × List ℕ) (x : ℕ), x ∈ p.2 →
      (encSt (eraseStep p.1 st x)).length ≤
        (encSt st).length + (2 * (encPair encNat (encList encNat) p).length + 1) := by
    intro p st x hx
    have hx_le_list : (encNat x).length ≤ (encList encNat p.2).length :=
      SizedListEncoding.length_elem_le (encA := encNat) (encL := encList encNat) p.2 x hx
    have hlist_le_pair : (encList encNat p.2).length ≤ (encPair encNat (encList encNat) p).length := by
      simp [encPair_apply, List.length_append]
    unfold eraseStep
    split_ifs
    · simp only [encSt, encPair_apply, List.length_append, length_frame, encBool_apply,
        List.length_singleton]
      omega
    · simp only [encSt, encPair_apply, encList_append, encList_cons, encList_nil,
        List.length_append, List.length_nil, length_frame, encBool_apply, List.length_singleton]
      omega
  have hfold : ComputableInPolyTime
      (fun p : ℕ × List ℕ => p.2.foldl (eraseStep p.1) (false, []))
      (encPair encNat (encList encNat)) encSt :=
    foldlWith_of_bounded_growth (encA := encNat) (encL := encList encNat) (encB := encSt)
      (fst encNat (encList encNat)) (snd encNat (encList encNat)) (const (false, []))
      hstep hpoly hgrowth
  have hsnd : ComputableInPolyTime
      (fun p : ℕ × List ℕ => (p.2.foldl (eraseStep p.1) (false, [])).2)
      (encPair encNat (encList encNat)) (encList encNat) :=
    (snd encBool (encList encNat)).comp hfold
  exact hsnd.of_enc_eq fun p => congrArg (encList encNat) (removeV0_eq_foldl p.1 p.2)

end MetricTSP
