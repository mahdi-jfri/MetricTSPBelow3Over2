module

public import MetricTSP.Algorithm.Matching
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat
import Papers.arxiv_2002_10627.Blossom.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryOrder

/-!
# Polynomial-time computability of `minMatching`

This file proves `MetricTSP.minMatching_polyTime`: `minMatching` is computable in polynomial time
on a deterministic multi-tape Turing machine (`Turing.MultiTapeTM.ComputableInPolyTime`) from
`encPair (encList encNat) (encList encNat)` to `encList (encPair encNat encNat)`, on all inputs
(including malformed instance lists and out-of-range vertex lists).

## Proof outline

1. `minMatchingInst_polyTime`: constructing the `MinWeightPMInst` (an `|verts| × |verts|` matrix
   of `Option ℕ` using capped binary list lookup `listGetD_binary` and `binary_min'`, together
   with `budget := inst.sum` via `binary_sum`) is polynomial-time.
2. `extractMatchedPairs_polyTime`: reading the unary-indexed `mate` table back into a list of
   binary city pairs `(u, v)` is polynomial-time via `flatMapWithInput`, `cpt_optionMatch`,
   `cpt_iteP`, and `listGetDWithInput`.
3. `minMatching_polyTime`: combines the input length guard `inst.length ≠ n * n + 1`, filtering
   `O` to vertices `< n`, `cpt_state_mate.comp cpt_edmondsFinalState`, and
   `extractMatchedPairs_polyTime`.
-/

namespace MetricTSP

open Papers.arxiv_2002_10627
open Turing.MultiTapeTM
open Turing.MultiTapeTM.ComputableInPolyTime

private abbrev encNatList := encList encNat
private abbrev encPairNatList := encPair encNatList encNatList
private abbrev encIdxNat := encPair encNat encUnary
private abbrev encOuter := encPair encPairNatList encIdxNat
private abbrev encInner := encPair encOuter encIdxNat

/-- Building `minMatchingInst inst verts` is polynomial-time on arbitrary `(inst, verts)`. -/
private theorem minMatchingInst_polyTime :
    ComputableInPolyTime
      (fun p : List ℕ × List ℕ => minMatchingInst p.1 p.2)
      encPairNatList encMinWeightPMInst := by
  have hInst : ComputableInPolyTime (fun p : List ℕ × List ℕ => p.1) encPairNatList encNatList :=
    fst encNatList encNatList
  have hVerts : ComputableInPolyTime (fun p : List ℕ × List ℕ => p.2) encPairNatList encNatList :=
    snd encNatList encNatList
  have hZip : ComputableInPolyTime (fun p : List ℕ × List ℕ => p.2.zipIdx)
      encPairNatList (encList encIdxNat) :=
    (zipIdx encNat).comp hVerts
  -- Outer map over `p ∈ verts.zipIdx`; state type `(List ℕ × List ℕ) × (ℕ × ℕ)`.
  have hCost : ComputableInPolyTime
      (fun x : List ℕ × List ℕ => (minMatchingInst x.1 x.2).cost)
      encPairNatList (encList (encList (encOption encNat))) := by
    unfold minMatchingInst
    dsimp only
    apply mapWithInput hZip
    apply mapWithInput (hZip.comp (fst encPairNatList encIdxNat))
    -- Now the input is `r : ((List ℕ × List ℕ) × (ℕ × ℕ)) × (ℕ × ℕ)` with encoding `encInner`.
    have hrInst : ComputableInPolyTime
        (fun r : ((List ℕ × List ℕ) × (ℕ × ℕ)) × (ℕ × ℕ) => r.1.1.1) encInner encNatList :=
      hInst.comp ((fst encPairNatList encIdxNat).comp (fst encOuter encIdxNat))
    have hrN : ComputableInPolyTime
        (fun r : ((List ℕ × List ℕ) × (ℕ × ℕ)) × (ℕ × ℕ) => r.1.1.1.getD 0 0) encInner encNat :=
      listGetDWithInput hrInst (const 0) 0
    have hrP1 : ComputableInPolyTime
        (fun r : ((List ℕ × List ℕ) × (ℕ × ℕ)) × (ℕ × ℕ) => r.1.2.1) encInner encNat :=
      (fst encNat encUnary).comp ((snd encPairNatList encIdxNat).comp (fst encOuter encIdxNat))
    have hrP2 : ComputableInPolyTime
        (fun r : ((List ℕ × List ℕ) × (ℕ × ℕ)) × (ℕ × ℕ) => r.1.2.2) encInner encUnary :=
      (snd encNat encUnary).comp ((snd encPairNatList encIdxNat).comp (fst encOuter encIdxNat))
    have hrQ1 : ComputableInPolyTime
        (fun r : ((List ℕ × List ℕ) × (ℕ × ℕ)) × (ℕ × ℕ) => r.2.1) encInner encNat :=
      (fst encNat encUnary).comp (snd encOuter encIdxNat)
    have hrQ2 : ComputableInPolyTime
        (fun r : ((List ℕ × List ℕ) × (ℕ × ℕ)) × (ℕ × ℕ) => r.2.2) encInner encUnary :=
      (snd encNat encUnary).comp (snd encOuter encIdxNat)
    have hIdx1 : ComputableInPolyTime
        (fun r : ((List ℕ × List ℕ) × (ℕ × ℕ)) × (ℕ × ℕ) => 1 + r.1.2.1 * r.1.1.1.getD 0 0 + r.2.1)
        encInner encNat :=
      binary_add' (binary_add' (const 1) (binary_mul' hrP1 hrN)) hrQ1
    have hIdx2 : ComputableInPolyTime
        (fun r : ((List ℕ × List ℕ) × (ℕ × ℕ)) × (ℕ × ℕ) => 1 + r.2.1 * r.1.1.1.getD 0 0 + r.1.2.1)
        encInner encNat :=
      binary_add' (binary_add' (const 1) (binary_mul' hrQ1 hrN)) hrP1
    have hVal1 : ComputableInPolyTime
        (fun r : ((List ℕ × List ℕ) × (ℕ × ℕ)) × (ℕ × ℕ) =>
          r.1.1.1.getD (1 + r.1.2.1 * r.1.1.1.getD 0 0 + r.2.1) 0)
        encInner encNat :=
      listGetD_binary 0 hrInst hIdx1
    have hVal2 : ComputableInPolyTime
        (fun r : ((List ℕ × List ℕ) × (ℕ × ℕ)) × (ℕ × ℕ) =>
          r.1.1.1.getD (1 + r.2.1 * r.1.1.1.getD 0 0 + r.1.2.1) 0)
        encInner encNat :=
      listGetD_binary 0 hrInst hIdx2
    exact cpt_iteP (hrP2.decide_eq' hrQ2) (const none)
      ((optionSome encNat).comp (binary_min' hVal1 hVal2))
  have hBudget : ComputableInPolyTime
      (fun x : List ℕ × List ℕ => (minMatchingInst x.1 x.2).budget)
      encPairNatList encNat :=
    binary_sum.comp hInst
  exact (hCost.prod hBudget).of_enc_eq
    (g := fun p : List ℕ × List ℕ => minMatchingInst p.1 p.2)
    (encD := encMinWeightPMInst) fun _ => rfl

private theorem singleton_pair_polyTime :
    ComputableInPolyTime (fun p : ℕ × ℕ => [p])
      (encPair encNat encNat) (encList (encPair encNat encNat)) := by
  have h1 : ComputableInPolyTime (fun p : ℕ × ℕ => p)
      (encPair encNat encNat) (encPair encNat encNat) := id'
  have h2 : ComputableInPolyTime (fun _ : ℕ × ℕ => ([] : List (ℕ × ℕ)))
      (encPair encNat encNat) (encList (encPair encNat encNat)) := const []
  have h3 := h1.prod h2
  have h4 := (cons (encPair encNat encNat)).comp' h3
  exact h4

/-- Single step of `extractMatchedPairs`: emit `[(verts[i], verts[j])]` when `opt = some j` and
`i < j`, otherwise `[]`. -/
private theorem extractStep_polyTime :
    ComputableInPolyTime
      (fun p : List ℕ × (Option ℕ × ℕ) =>
        match p.2.1 with
        | none => []
        | some j => if p.2.2 < j then [(p.1.getD p.2.2 0, p.1.getD j 0)] else [])
      (encPair encNatList (encPair (encOption encUnary) encUnary))
      (encList (encPair encNat encNat)) := by
  have hOpt : ComputableInPolyTime
      (fun s : List ℕ × (Option ℕ × ℕ) => s.2.1)
      (encPair encNatList (encPair (encOption encUnary) encUnary))
      (encOption encUnary) :=
    (fst (encOption encUnary) encUnary).comp'
      (snd encNatList (encPair (encOption encUnary) encUnary))
  have hBody : ComputableInPolyTime
      (fun t : (List ℕ × (Option ℕ × ℕ)) × ℕ =>
        if t.1.2.2 < t.2 then [(t.1.1.getD t.1.2.2 0, t.1.1.getD t.2 0)] else [])
      (encPair (encPair encNatList (encPair (encOption encUnary) encUnary)) encUnary)
      (encList (encPair encNat encNat)) := by
    have htVerts : ComputableInPolyTime
        (fun t : (List ℕ × (Option ℕ × ℕ)) × ℕ => t.1.1)
        (encPair (encPair encNatList (encPair (encOption encUnary) encUnary)) encUnary)
        encNatList :=
      (fst encNatList (encPair (encOption encUnary) encUnary)).comp'
        (fst (encPair encNatList (encPair (encOption encUnary) encUnary)) encUnary)
    have htI : ComputableInPolyTime
        (fun t : (List ℕ × (Option ℕ × ℕ)) × ℕ => t.1.2.2)
        (encPair (encPair encNatList (encPair (encOption encUnary) encUnary)) encUnary)
        encUnary :=
      (snd (encOption encUnary) encUnary).comp'
        ((snd encNatList (encPair (encOption encUnary) encUnary)).comp'
          (fst (encPair encNatList (encPair (encOption encUnary) encUnary)) encUnary))
    have htJ : ComputableInPolyTime
        (fun t : (List ℕ × (Option ℕ × ℕ)) × ℕ => t.2)
        (encPair (encPair encNatList (encPair (encOption encUnary) encUnary)) encUnary)
        encUnary :=
      snd (encPair encNatList (encPair (encOption encUnary) encUnary)) encUnary
    have hU := listGetDWithInput htVerts htI 0
    have hV := listGetDWithInput htVerts htJ 0
    have hSingle := singleton_pair_polyTime.comp' (hU.prod hV)
    exact cpt_iteP (unary_lt' htI htJ) hSingle (const [])
  exact cpt_congr
    (cpt_optionMatch (encC := encList (encPair encNat encNat))
      (body := fun a j => if a.2.2 < j then [(a.1.getD a.2.2 0, a.1.getD j 0)] else [])
      hOpt (const []) hBody)
    fun a => by cases a.2.1 <;> rfl

/-- Extracting matched city pairs from `(verts, mate)` is polynomial-time. -/
private theorem extractMatchedPairs_polyTime :
    ComputableInPolyTime
      (fun p : List ℕ × List (Option ℕ) => extractMatchedPairs p.1 p.2)
      (encPair encNatList (encList (encOption encUnary)))
      (encList (encPair encNat encNat)) := by
  unfold extractMatchedPairs
  exact flatMapWith extractStep_polyTime
    (fst encNatList (encList (encOption encUnary)))
    ((zipIdx (encOption encUnary)).comp' (snd encNatList (encList (encOption encUnary))))

public section

/-- **Polynomial-time computability of `minMatching`** (Algorithm 1, matching step): `minMatching`
runs in polynomial time on a multi-tape Turing machine for all inputs `(inst, O)`, including
malformed instances. -/
theorem minMatching_polyTime :
    ComputableInPolyTime (fun p : List ℕ × List ℕ => minMatching p.1 p.2)
      (encPair (encList encNat) (encList encNat))
      (encList (encPair encNat encNat)) := by
  have hInst : ComputableInPolyTime (fun p : List ℕ × List ℕ => p.1) encPairNatList encNatList :=
    fst encNatList encNatList
  have hO : ComputableInPolyTime (fun p : List ℕ × List ℕ => p.2) encPairNatList encNatList :=
    snd encNatList encNatList
  have hN : ComputableInPolyTime (fun p : List ℕ × List ℕ => p.1.getD 0 0) encPairNatList encNat :=
    listGetDWithInput hInst (const 0) 0
  have hLenBin : ComputableInPolyTime (fun p : List ℕ × List ℕ => p.1.length) encPairNatList encNat :=
    unary_to_binary.comp ((length_list encNat).comp hInst)
  have hExpected : ComputableInPolyTime
      (fun p : List ℕ × List ℕ => p.1.getD 0 0 * p.1.getD 0 0 + 1) encPairNatList encNat :=
    binary_add' (binary_mul' hN hN) (const 1)
  have hNe : ComputableInPolyTime
      (fun p : List ℕ × List ℕ => decide (p.1.length ≠ p.1.getD 0 0 * p.1.getD 0 0 + 1))
      encPairNatList encBool := by
    have h := bool_not.comp (hLenBin.decide_eq' hExpected)
    simpa only [Function.comp_def, ne_eq, decide_not] using h
  have hVerts : ComputableInPolyTime
      (fun p : List ℕ × List ℕ => p.2.filter fun v => decide (v < p.1.getD 0 0))
      encPairNatList encNatList :=
    filterWithInput hO (binary_lt' (snd encPairNatList encNat) (hN.comp (fst encPairNatList encNat)))
  have hMate : ComputableInPolyTime
      (fun p : List ℕ × List ℕ =>
        (edmondsFinalState (minMatchingInst p.1 (p.2.filter fun v => decide (v < p.1.getD 0 0)))).mate)
      encPairNatList (encList (encOption encUnary)) :=
    (cpt_state_mate.comp cpt_edmondsFinalState).comp
      (minMatchingInst_polyTime.comp (hInst.prod hVerts))
  have hElse : ComputableInPolyTime
      (fun p : List ℕ × List ℕ =>
        let verts := p.2.filter fun v => decide (v < p.1.getD 0 0)
        extractMatchedPairs verts (edmondsFinalState (minMatchingInst p.1 verts)).mate)
      encPairNatList (encList (encPair encNat encNat)) :=
    extractMatchedPairs_polyTime.comp (hVerts.prod hMate)
  unfold minMatching
  exact cpt_iteP hNe (const []) hElse

end

end MetricTSP
