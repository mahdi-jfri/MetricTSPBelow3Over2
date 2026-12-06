module

public import MetricTSP.Algorithm.Sample
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Rat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeListPrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeNatFrontends
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.ListProd
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary

/-!
# Polynomial-time computability of sequential spanning-tree sampling

This file proves that `MetricTSP.sampleTree` is computable in polynomial time on a deterministic
multi-tape Turing machine (`Turing.MultiTapeTM.ComputableInPolyTime`), with `n` and `t` in unary
(`encUnary`), `w` as a framed list of rationals (`encList encRat`), `r` as a raw bit string
(`encBits`, matching `MetricTSP.encIn`), and the output as a framed list of pairs of binary
naturals (`encList (encPair encNat encNat)`).

## Main result

* `MetricTSP.sampleTree_polyTime`: `sampleTree` runs in polynomial time.
-/

namespace MetricTSP

open Turing MultiTapeTM
open scoped Cslib.Complexity

/-! ### Encoding of `SampleState` -/

private enc_structure encSampleState : SampleState where
  verts : (encList encNat),
  remEdges : (encList Cslib.Complexity.encWeightedEdge),
  chosen : (encList (encPair encNat encNat)),
  remBits : encBits

/-! ### Encoding-length bounds along the fold -/

private lemma mem_edgePairs_lt {n u v : ℕ} (h : (u, v) ∈ edgePairs n) : u < n ∧ v < n := by
  simp only [edgePairs, List.mem_flatMap, List.mem_range, List.mem_map, List.mem_filter,
    decide_eq_true_eq, Prod.mk.injEq] at h
  rcases h with ⟨a, ha, b, ⟨hb, _⟩, rfl, rfl⟩
  exact ⟨ha, hb⟩

private lemma length_encNat_le_of_lt {u n : ℕ} (hu : u < n) : (encNat u).length ≤ n :=
  length_encNat_le_of_lt_two_pow (lt_of_lt_of_le hu Nat.lt_two_pow_self.le)

private lemma length_encWeightedEdge_le {n W : ℕ} {e : Cslib.Complexity.WeightedEdge}
    (hu : e.u < n) (hv : e.v < n) (hw : (encIntBin e.weight).length ≤ W) :
    (Cslib.Complexity.encWeightedEdge e).length ≤ 6 * n + W + 3 := by
  rw [Cslib.Complexity.encWeightedEdge_apply]
  simp only [Cslib.Complexity.encWeightedEdgeFields, length_encPair]
  have h1 := length_encNat_le_of_lt hu
  have h2 := length_encNat_le_of_lt hv
  omega

private lemma length_encSampleState_le {n m W R : ℕ} {st : SampleState}
    (hvlen : st.verts.length ≤ n) (hvlt : ∀ v ∈ st.verts, v < n)
    (helen : st.remEdges.length ≤ m)
    (helt : ∀ e ∈ st.remEdges, e.u < n ∧ e.v < n ∧ (encIntBin e.weight).length ≤ W)
    (hclen : st.chosen.length ≤ m) (hclt : ∀ e ∈ st.chosen, e.1 < n ∧ e.2 < n)
    (hblen : st.remBits.length ≤ R) :
    (encSampleState st).length ≤
      8 * (n * (2 * n + 1)) +
      4 * (m * (2 * (6 * n + W + 3) + 1)) +
      2 * (m * (2 * (3 * n + 1) + 1)) + R + 7 := by
  rw [encSampleState_apply]
  simp only [encSampleStateFields, length_encPair, encBits_apply]
  have h1 : (encList encNat st.verts).length ≤ n * (2 * n + 1) :=
    (length_encList_le encNat st.verts fun v hv => length_encNat_le_of_lt (hvlt v hv)).trans
      (Nat.mul_le_mul_right _ hvlen)
  have h2 : (encList Cslib.Complexity.encWeightedEdge st.remEdges).length ≤
      m * (2 * (6 * n + W + 3) + 1) :=
    (length_encList_le Cslib.Complexity.encWeightedEdge st.remEdges fun e he => by
      rcases helt e he with ⟨hu, hv, hw⟩
      exact length_encWeightedEdge_le hu hv hw).trans (Nat.mul_le_mul_right _ helen)
  have h3 : (encList (encPair encNat encNat) st.chosen).length ≤ m * (2 * (3 * n + 1) + 1) :=
    (length_encList_le (encPair encNat encNat) st.chosen fun e he => by
      rcases hclt e he with ⟨h1, h2⟩
      simp only [length_encPair]
      have ha := length_encNat_le_of_lt h1
      have hb := length_encNat_le_of_lt h2
      omega).trans (Nat.mul_le_mul_right _ hclen)
  omega

/-! ### Helper polynomial-time certificates -/

attribute [local irreducible] encSampleState encRat encIntBin encNat encUnary encBits
  Cslib.Complexity.encWeightedEdge Cslib.Complexity.encWeightedGraph

private lemma range_binary_polyTime :
    ComputableInPolyTime List.range encUnary (encList encNat) :=
  ((ComputableInPolyTime.map ComputableInPolyTime.unary_to_binary).comp
    ComputableInPolyTime.range).of_enc_eq fun n => by simp

private lemma edgePairs_polyTime :
    ComputableInPolyTime edgePairs encUnary (encList (encPair encNat encNat)) := by
  have hinner : ComputableInPolyTime
      (fun p : ℕ × ℕ => ((List.range p.1).filter (p.2 < ·)).map fun v => (p.2, v))
      (encPair encUnary encNat) (encList (encPair encNat encNat)) := by
    have hfilt : ComputableInPolyTime
        (fun p : ℕ × ℕ => (List.range p.1).filter fun v => decide (p.2 < v))
        (encPair encUnary encNat) (encList encNat) := by
      refine ComputableInPolyTime.filterWithInput
        (range_binary_polyTime.comp (ComputableInPolyTime.fst encUnary encNat)) ?_
      fun_prop
    refine ComputableInPolyTime.mapWithInput hfilt ?_
    fun_prop
  unfold edgePairs
  exact ComputableInPolyTime.flatMapWithInput range_binary_polyTime hinner

private lemma padWeights_polyTime :
    ComputableInPolyTime (fun p : ℕ × List ℚ => padWeights p.1 p.2)
      (encPair encUnary (encList encRat)) (encList encRat) := by
  unfold padWeights
  have htake : ComputableInPolyTime (fun p : ℕ × List ℚ => p.2.take p.1)
      (encPair encUnary (encList encRat)) (encList encRat) :=
    ComputableInPolyTime.listTakeWithInput
      (ComputableInPolyTime.snd encUnary (encList encRat))
      (ComputableInPolyTime.fst encUnary (encList encRat))
  have hlen : ComputableInPolyTime (fun p : ℕ × List ℚ => p.2.length)
      (encPair encUnary (encList encRat)) encUnary :=
    (ComputableInPolyTime.length_list encRat).comp
      (ComputableInPolyTime.snd encUnary (encList encRat))
  have hrep : ComputableInPolyTime (fun p : ℕ × List ℚ => List.replicate (p.1 - p.2.length) (0 : ℚ))
      (encPair encUnary (encList encRat)) (encList encRat) :=
    ComputableInPolyTime.replicate
      (ComputableInPolyTime.unary_sub'
        (ComputableInPolyTime.fst encUnary (encList encRat)) hlen)
      (ComputableInPolyTime.const (0 : ℚ))
  exact (ComputableInPolyTime.listAppend encRat).comp (htake.prod hrep)

private lemma commonDenom_polyTime :
    ComputableInPolyTime commonDenom (encList encRat) encNat := by
  unfold commonDenom
  exact ComputableInPolyTime.binary_prod.comp
    (ComputableInPolyTime.map ComputableInPolyTime.rat_den)

private lemma clearWeights_polyTime :
    ComputableInPolyTime (fun p : ℕ × List ℚ => clearWeights p.1 p.2)
      (encPair encUnary (encList encRat)) (encList encIntBin) := by
  have hm : ComputableInPolyTime (fun p : ℕ × List ℚ => (edgePairs p.1).length)
      (encPair encUnary (encList encRat)) encUnary :=
    (ComputableInPolyTime.length_list (encPair encNat encNat)).comp
      (edgePairs_polyTime.comp (ComputableInPolyTime.fst encUnary (encList encRat)))
  have hws : ComputableInPolyTime
      (fun p : ℕ × List ℚ => padWeights (edgePairs p.1).length p.2)
      (encPair encUnary (encList encRat)) (encList encRat) :=
    padWeights_polyTime.comp (hm.prod (ComputableInPolyTime.snd encUnary (encList encRat)))
  have hD : ComputableInPolyTime
      (fun p : ℕ × List ℚ => commonDenom (padWeights (edgePairs p.1).length p.2))
      (encPair encUnary (encList encRat)) encNat :=
    commonDenom_polyTime.comp hws
  have hstep : ComputableInPolyTime
      (fun p : ℕ × ℚ => p.2.num * ((p.1 / p.2.den : ℕ) : ℤ))
      (encPair encNat encRat) encIntBin := by
    fun_prop
  unfold clearWeights
  exact ComputableInPolyTime.mapWith hstep hD hws

private lemma initWeightedEdges_polyTime :
    ComputableInPolyTime (fun p : ℕ × List ℚ => initWeightedEdges p.1 p.2)
      (encPair encUnary (encList encRat)) (encList Cslib.Complexity.encWeightedEdge) := by
  have hzip : ComputableInPolyTime
      (fun p : ℕ × List ℚ => (edgePairs p.1).zip (clearWeights p.1 p.2))
      (encPair encUnary (encList encRat))
      (encList (encPair (encPair encNat encNat) encIntBin)) :=
    (ComputableInPolyTime.zip (encPair encNat encNat) encIntBin).comp
      ((edgePairs_polyTime.comp (ComputableInPolyTime.fst encUnary (encList encRat))).prod
        clearWeights_polyTime)
  have hmk : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × ℤ => Cslib.Complexity.WeightedEdge.mk p.1.1 p.1.2 p.2)
      (encPair (encPair encNat encNat) encIntBin) Cslib.Complexity.encWeightedEdge :=
    Cslib.Complexity.encWeightedEdge_mk_polyTime
      ((ComputableInPolyTime.fst encNat encNat).comp
        (ComputableInPolyTime.fst (encPair encNat encNat) encIntBin))
      ((ComputableInPolyTime.snd encNat encNat).comp
        (ComputableInPolyTime.fst (encPair encNat encNat) encIntBin))
      (ComputableInPolyTime.snd (encPair encNat encNat) encIntBin)
  unfold initWeightedEdges
  exact (ComputableInPolyTime.map hmk).comp hzip

private lemma contractVerts_polyTime :
    ComputableInPolyTime (fun p : ℕ × List ℕ => contractVerts p.1 p.2)
      (encPair encNat (encList encNat)) (encList encNat) := by
  unfold contractVerts
  exact Cslib.Complexity.computableInPolyTime_filter_ne
    (ComputableInPolyTime.snd encNat (encList encNat))
    (ComputableInPolyTime.fst encNat (encList encNat))

private lemma contractEdges_polyTime :
    ComputableInPolyTime
      (fun p : (ℕ × ℕ) × List Cslib.Complexity.WeightedEdge => contractEdges p.1.1 p.1.2 p.2)
      (encPair (encPair encNat encNat) (encList Cslib.Complexity.encWeightedEdge))
      (encList Cslib.Complexity.encWeightedEdge) := by
  let encStep := encPair (encPair encNat encNat) Cslib.Complexity.encWeightedEdge
  have hpar1 : ComputableInPolyTime (fun q : (ℕ × ℕ) × Cslib.Complexity.WeightedEdge => q.1.1)
      encStep encNat :=
    (ComputableInPolyTime.fst encNat encNat).comp
      (ComputableInPolyTime.fst (encPair encNat encNat) Cslib.Complexity.encWeightedEdge)
  have hpar2 : ComputableInPolyTime (fun q : (ℕ × ℕ) × Cslib.Complexity.WeightedEdge => q.1.2)
      encStep encNat :=
    (ComputableInPolyTime.snd encNat encNat).comp
      (ComputableInPolyTime.fst (encPair encNat encNat) Cslib.Complexity.encWeightedEdge)
  have hed : ComputableInPolyTime (fun q : (ℕ × ℕ) × Cslib.Complexity.WeightedEdge => q.2)
      encStep Cslib.Complexity.encWeightedEdge :=
    ComputableInPolyTime.snd (encPair encNat encNat) Cslib.Complexity.encWeightedEdge
  have hqu : ComputableInPolyTime (fun q : (ℕ × ℕ) × Cslib.Complexity.WeightedEdge => q.2.u)
      encStep encNat :=
    Cslib.Complexity.encWeightedEdge_u_polyTime hed
  have hqv : ComputableInPolyTime (fun q : (ℕ × ℕ) × Cslib.Complexity.WeightedEdge => q.2.v)
      encStep encNat :=
    Cslib.Complexity.encWeightedEdge_v_polyTime hed
  have hqw : ComputableInPolyTime (fun q : (ℕ × ℕ) × Cslib.Complexity.WeightedEdge => q.2.weight)
      encStep encIntBin :=
    Cslib.Complexity.encWeightedEdge_weight_polyTime hed
  have hu : ComputableInPolyTime
      (fun q : (ℕ × ℕ) × Cslib.Complexity.WeightedEdge => if q.2.u = q.1.2 then q.1.1 else q.2.u)
      encStep encNat :=
    ComputableInPolyTime.ite_decide (hqu.decide_eq' hpar2) hpar1 hqu
  have hv : ComputableInPolyTime
      (fun q : (ℕ × ℕ) × Cslib.Complexity.WeightedEdge => if q.2.v = q.1.2 then q.1.1 else q.2.v)
      encStep encNat :=
    ComputableInPolyTime.ite_decide (hqv.decide_eq' hpar2) hpar1 hqv
  unfold contractEdges
  exact ComputableInPolyTime.mapWith
    (Cslib.Complexity.encWeightedEdge_mk_polyTime hu hv hqw)
    (ComputableInPolyTime.fst (encPair encNat encNat) (encList Cslib.Complexity.encWeightedEdge))
    (ComputableInPolyTime.snd (encPair encNat encNat) (encList Cslib.Complexity.encWeightedEdge))

private lemma sampleStep_eq_if (t twoPowT : ℕ) (st : SampleState) (origEdge : ℕ × ℕ) :
    sampleStep t twoPowT st origEdge =
      if st.remEdges.isEmpty then st
      else
        let e := st.remEdges.headD ⟨0, 0, 0⟩
        let rest := st.remEdges.tail
        let G : Cslib.Complexity.WeightedGraph := ⟨st.verts, st.remEdges⟩
        let G' : Cslib.Complexity.WeightedGraph := ⟨st.verts, rest⟩
        let Z := G.weightedSpanningTreeCount
        let Z' := G'.weightedSpanningTreeCount
        let b := Cslib.BitString.binaryValue (st.remBits.take t)
        let nextBits := st.remBits.drop t
        if decide (e.u ≠ e.v) && decide ((b : ℤ) * Z < (twoPowT : ℤ) * (Z - Z')) then
          ⟨contractVerts e.v st.verts, contractEdges e.u e.v rest, origEdge :: st.chosen, nextBits⟩
        else
          ⟨st.verts, rest, st.chosen, nextBits⟩ := by
  cases h : st.remEdges with
  | nil => simp [sampleStep, h]
  | cons e rest => dsimp only [sampleStep]; rw [h]; rfl

private lemma sampleStep_polyTime :
    ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × SampleState) × (ℕ × ℕ) => sampleStep p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair encUnary encNat) encSampleState) (encPair encNat encNat))
      encSampleState := by
  let encP := encPair encUnary encNat
  let encPS := encPair encP encSampleState
  let encE := encPair encNat encNat
  let encDom := encPair encPS encE
  have hps : ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × SampleState) × (ℕ × ℕ) => p.1) encDom encPS :=
    ComputableInPolyTime.fst encPS encE
  have hpar : ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × SampleState) × (ℕ × ℕ) => p.1.1) encDom encP :=
    (ComputableInPolyTime.fst encP encSampleState).comp hps
  have ht : ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × SampleState) × (ℕ × ℕ) => p.1.1.1) encDom encUnary :=
    (ComputableInPolyTime.fst encUnary encNat).comp hpar
  have h2t : ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × SampleState) × (ℕ × ℕ) => p.1.1.2) encDom encNat :=
    (ComputableInPolyTime.snd encUnary encNat).comp hpar
  have hst : ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × SampleState) × (ℕ × ℕ) => p.1.2) encDom encSampleState :=
    (ComputableInPolyTime.snd encP encSampleState).comp hps
  have horig : ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × SampleState) × (ℕ × ℕ) => p.2) encDom encE :=
    ComputableInPolyTime.snd encPS encE
  have hverts := encSampleState_verts_polyTime hst
  have hrem := encSampleState_remEdges_polyTime hst
  have hchosen := encSampleState_chosen_polyTime hst
  have hbits := encSampleState_remBits_polyTime hst
  have hempty := (ComputableInPolyTime.listIsEmpty' Cslib.Complexity.encWeightedEdge).comp hrem
  have he := (ComputableInPolyTime.headD (encA := Cslib.Complexity.encWeightedEdge)
    (encL := encList Cslib.Complexity.encWeightedEdge) ⟨0, 0, 0⟩).comp hrem
  have hrest := (ComputableInPolyTime.listTail Cslib.Complexity.encWeightedEdge).comp hrem
  have heu := Cslib.Complexity.encWeightedEdge_u_polyTime he
  have hev := Cslib.Complexity.encWeightedEdge_v_polyTime he
  have hG := Cslib.Complexity.encWeightedGraph_mk_polyTime hverts hrem
  have hG' := Cslib.Complexity.encWeightedGraph_mk_polyTime hverts hrest
  have hZ := Cslib.Complexity.WeightedGraph.computableInPolyTime_weightedSpanningTreeCount.comp hG
  have hZ' := Cslib.Complexity.WeightedGraph.computableInPolyTime_weightedSpanningTreeCount.comp hG'
  have hb := ComputableInPolyTime.bitsBinaryValue.comp
    (ComputableInPolyTime.bitsTakeWithInput hbits ht)
  have hnextBits := ComputableInPolyTime.bitsDropWithInput hbits ht
  have hne := ComputableInPolyTime.decide_ne heu hev
  have hbi := ComputableInPolyTime.intBin_natCast.comp hb
  have h2ti := ComputableInPolyTime.intBin_natCast.comp h2t
  have hlhs := ComputableInPolyTime.intBin_mul.comp (hbi.prod hZ)
  have hdiff := ComputableInPolyTime.intBin_sub.comp (hZ.prod hZ')
  have hrhs := ComputableInPolyTime.intBin_mul.comp (h2ti.prod hdiff)
  have hlt := ComputableInPolyTime.intBin_lt.comp (hlhs.prod hrhs)
  have hcond := ComputableInPolyTime.bool_and' hne hlt
  have hyes := encSampleState_mk_polyTime
    (contractVerts_polyTime.comp (hev.prod hverts))
    (contractEdges_polyTime.comp ((heu.prod hev).prod hrest))
    ((ComputableInPolyTime.cons encE).comp (horig.prod hchosen))
    hnextBits
  have hno := encSampleState_mk_polyTime hverts hrest hchosen hnextBits
  have hmain := ComputableInPolyTime.ite hempty hst (ComputableInPolyTime.ite hcond hyes hno)
  exact hmain.of_enc_eq fun p => congrArg encSampleState (sampleStep_eq_if _ _ _ _)

private def sampleInv (n m W R : ℕ) (consumed : List (ℕ × ℕ)) (st : SampleState) : Prop :=
  st.verts.length ≤ n ∧
  (∀ v ∈ st.verts, v < n) ∧
  st.remEdges.length ≤ m ∧
  (∀ e ∈ st.remEdges, e.u < n ∧ e.v < n ∧ (encIntBin e.weight).length ≤ W) ∧
  st.chosen.length ≤ consumed.length ∧
  (∀ e ∈ st.chosen, e.1 < n ∧ e.2 < n) ∧
  st.remBits.length ≤ R

private lemma sampleInv_init (n : ℕ) (w : List ℚ) (r : List Bool) :
    sampleInv n (edgePairs n).length (encList encIntBin (clearWeights n w)).length r.length []
      ⟨List.range n, initWeightedEdges n w, [], r⟩ := by
  refine ⟨by simp, fun v hv => by simpa using hv, ?_, ?_, by simp, by simp, le_rfl⟩
  · simp [initWeightedEdges]
  · intro e he
    simp only [initWeightedEdges, List.mem_map] at he
    rcases he with ⟨⟨⟨u, v⟩, wt⟩, hmem, rfl⟩
    have hpair : (u, v) ∈ edgePairs n := (List.of_mem_zip hmem).1
    have hwt : wt ∈ clearWeights n w := (List.of_mem_zip hmem).2
    rcases mem_edgePairs_lt hpair with ⟨hu, hv⟩
    exact ⟨hu, hv, SizedListEncoding.length_elem_le (encA := encIntBin)
      (encL := encList encIntBin) _ _ hwt⟩

private lemma sampleInv_step {n m W R t twoPowT : ℕ} {consumed : List (ℕ × ℕ)}
    {st : SampleState} {origEdge : ℕ × ℕ}
    (hou : origEdge.1 < n) (hov : origEdge.2 < n)
    (hinv : sampleInv n m W R consumed st) :
    sampleInv n m W R (consumed ++ [origEdge]) (sampleStep t twoPowT st origEdge) := by
  rcases hinv with ⟨hvlen, hvlt, helen, helt, hclen, hclt, hblen⟩
  cases hrem : st.remEdges with
  | nil =>
    simp only [sampleStep, hrem]
    refine ⟨hvlen, hvlt, by simp [hrem], by simp [hrem], ?_, hclt, hblen⟩
    simp only [List.length_append, List.length_singleton]
    omega
  | cons e rest =>
    simp only [sampleStep, hrem]
    have he_mem : e ∈ st.remEdges := by simp [hrem]
    rcases helt e he_mem with ⟨heu, hev, hew⟩
    have hrest_lt : ∀ f ∈ rest, f.u < n ∧ f.v < n ∧ (encIntBin f.weight).length ≤ W :=
      fun f hf => helt f (by simp [hrem, hf])
    have hrest_len : rest.length ≤ m := by
      have : (e :: rest).length ≤ m := hrem ▸ helen
      simp only [List.length_cons] at this
      omega
    by_cases hcond : (decide (e.u ≠ e.v) &&
        decide ((Cslib.BitString.binaryValue (st.remBits.take t) : ℤ) *
          (Cslib.Complexity.WeightedGraph.mk st.verts (e :: rest)).weightedSpanningTreeCount <
          (twoPowT : ℤ) *
            ((Cslib.Complexity.WeightedGraph.mk st.verts (e :: rest)).weightedSpanningTreeCount -
              (Cslib.Complexity.WeightedGraph.mk st.verts rest).weightedSpanningTreeCount))) = true
    · simp only [hcond, ↓reduceIte]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · exact (List.length_filter_le _ _).trans hvlen
      · intro v hv
        exact hvlt v (List.mem_of_mem_filter hv)
      · simpa [contractEdges] using hrest_len
      · intro f hf
        simp only [contractEdges, List.mem_map] at hf
        rcases hf with ⟨g, hg, rfl⟩
        rcases hrest_lt g hg with ⟨hgu, hgv, hgw⟩
        refine ⟨?_, ?_, hgw⟩ <;> split_ifs <;> assumption
      · simp only [List.length_cons, List.length_append]
        omega
      · intro f hf
        simp only [List.mem_cons] at hf
        rcases hf with rfl | hf
        · exact ⟨hou, hov⟩
        · exact hclt f hf
      · simp only [List.length_drop]
        omega
    · simp only [hcond, Bool.false_eq_true, ↓reduceIte]
      refine ⟨hvlen, hvlt, hrest_len, hrest_lt, ?_, hclt, ?_⟩
      · simp only [List.length_append, List.length_singleton]
        omega
      · simp only [List.length_drop]
        omega

/-! ### Main polynomial-time theorem -/

public section

attribute [local irreducible] edgePairs clearWeights initWeightedEdges sampleStep

/-- **Polynomial-time computability of `sampleTree`.**
With `n` and `t` in unary (`encUnary`), `w` as a framed list of rationals (`encList encRat`),
and the random bits `r` in `encBits` (matching `MetricTSP.encIn`), `sampleTree` runs in polynomial
time on a deterministic multi-tape Turing machine. -/
theorem sampleTree_polyTime :
    ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × List ℚ) × List Bool => sampleTree p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair encUnary encUnary) (encList encRat)) encBits)
      (encList (encPair encNat encNat)) := by
  let encNT := encPair encUnary encUnary
  let encNTW := encPair encNT (encList encRat)
  let encDom := encPair encNTW encBits
  have hntw : ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × List ℚ) × List Bool => p.1) encDom encNTW :=
    ComputableInPolyTime.fst encNTW encBits
  have hnt : ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × List ℚ) × List Bool => p.1.1) encDom encNT :=
    (ComputableInPolyTime.fst encNT (encList encRat)).comp hntw
  have hn : ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × List ℚ) × List Bool => p.1.1.1) encDom encUnary :=
    (ComputableInPolyTime.fst encUnary encUnary).comp hnt
  have ht : ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × List ℚ) × List Bool => p.1.1.2) encDom encUnary :=
    (ComputableInPolyTime.snd encUnary encUnary).comp hnt
  have hw : ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × List ℚ) × List Bool => p.1.2) encDom (encList encRat) :=
    (ComputableInPolyTime.snd encNT (encList encRat)).comp hntw
  have hr : ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × List ℚ) × List Bool => p.2) encDom encBits :=
    ComputableInPolyTime.snd encNTW encBits
  have hpar : ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × List ℚ) × List Bool => (p.1.1.2, 2 ^ p.1.1.2))
      encDom (encPair encUnary encNat) :=
    ht.prod (ComputableInPolyTime.binary_two_pow.comp ht)
  have hlist : ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × List ℚ) × List Bool => edgePairs p.1.1.1)
      encDom (encList (encPair encNat encNat)) :=
    edgePairs_polyTime.comp hn
  have hinitEdges : ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × List ℚ) × List Bool => initWeightedEdges p.1.1.1 p.1.2)
      encDom (encList Cslib.Complexity.encWeightedEdge) :=
    initWeightedEdges_polyTime.comp (hn.prod hw)
  have hclear : ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × List ℚ) × List Bool => clearWeights p.1.1.1 p.1.2)
      encDom (encList encIntBin) :=
    clearWeights_polyTime.comp (hn.prod hw)
  have hinit : ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × List ℚ) × List Bool =>
        SampleState.mk (List.range p.1.1.1) (initWeightedEdges p.1.1.1 p.1.2) [] p.2)
      encDom encSampleState :=
    encSampleState_mk_polyTime
      (range_binary_polyTime.comp hn) hinitEdges (ComputableInPolyTime.const []) hr
  let W : (((ℕ × ℕ) × List ℚ) × List Bool) → ℕ :=
    fun p => (encList encIntBin (clearWeights p.1.1.1 p.1.2)).length
  let m : (((ℕ × ℕ) × List ℚ) × List Bool) → ℕ := fun p => (edgePairs p.1.1.1).length
  let size : (((ℕ × ℕ) × List ℚ) × List Bool) → ℕ := fun p =>
    8 * (p.1.1.1 * (2 * p.1.1.1 + 1)) +
    4 * (m p * (2 * (6 * p.1.1.1 + W p + 3) + 1)) +
    2 * (m p * (2 * (3 * p.1.1.1 + 1) + 1)) + p.2.length + 7
  have hpn : PolyBounded (fun p => (encDom p).length) (fun p => p.1.1.1) := hn.polyBounded
  have hpm : PolyBounded (fun p => (encDom p).length) m :=
    ((ComputableInPolyTime.length_list (encPair encNat encNat)).comp hlist).polyBounded
  have hpW : PolyBounded (fun p => (encDom p).length) W := hclear.polyBounded_length
  have hpR : PolyBounded (fun p => (encDom p).length) (fun p => p.2.length) := by
    simpa only [encBits_apply] using hr.polyBounded_length
  have hsize : PolyBounded (fun p => (encDom p).length) size := by
    have h1 : PolyBounded (fun p => (encDom p).length)
        (fun p => 8 * (p.1.1.1 * (2 * p.1.1.1 + 1))) :=
      (PolyBounded.const 8).mul (hpn.mul (((PolyBounded.const 2).mul hpn).add (PolyBounded.const 1)))
    have h2 : PolyBounded (fun p => (encDom p).length)
        (fun p => 4 * (m p * (2 * (6 * p.1.1.1 + W p + 3) + 1))) :=
      (PolyBounded.const 4).mul (hpm.mul (((PolyBounded.const 2).mul
        ((((PolyBounded.const 6).mul hpn).add hpW).add (PolyBounded.const 3))).add
        (PolyBounded.const 1)))
    have h3 : PolyBounded (fun p => (encDom p).length)
        (fun p => 2 * (m p * (2 * (3 * p.1.1.1 + 1) + 1))) :=
      (PolyBounded.const 2).mul (hpm.mul (((PolyBounded.const 2).mul
        (((PolyBounded.const 3).mul hpn).add (PolyBounded.const 1))).add (PolyBounded.const 1)))
    exact (((h1.add h2).add h3).add hpR).add (PolyBounded.const 7)
  have hfold : ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × List ℚ) × List Bool =>
        (edgePairs p.1.1.1).foldl (fun st e => sampleStep p.1.1.2 (2 ^ p.1.1.2) st e)
          ⟨List.range p.1.1.1, initWeightedEdges p.1.1.1 p.1.2, [], p.2⟩)
      encDom encSampleState := by
    refine (ComputableInPolyTime.foldlWith_spec
      (par := fun p : ((ℕ × ℕ) × List ℚ) × List Bool => (p.1.1.2, 2 ^ p.1.1.2))
      (list := fun p => edgePairs p.1.1.1)
      (init := fun p => ⟨List.range p.1.1.1, initWeightedEdges p.1.1.1 p.1.2, [], p.2⟩)
      (step := fun par st e => sampleStep par.1 par.2 st e)
      hpar hlist hinit sampleStep_polyTime
      (fun p consumed st => sampleInv p.1.1.1 (m p) (W p) p.2.length consumed st)
      (fun p => sampleInv_init p.1.1.1 p.1.2 p.2)
      (fun p consumed st origEdge hpref hinv => by
        rcases origEdge with ⟨ou, ov⟩
        have hmem : (ou, ov) ∈ edgePairs p.1.1.1 := hpref.subset (by simp)
        rcases mem_edgePairs_lt hmem with ⟨hou, hov⟩
        exact sampleInv_step hou hov hinv)
      hsize
      (fun p consumed st hpref hinv => by
        rcases hinv with ⟨hvlen, hvlt, helen, helt, hclen, hclt, hblen⟩
        exact length_encSampleState_le hvlen hvlt helen helt (hclen.trans hpref.length_le)
          hclt hblen)).1
  have hres := (ComputableInPolyTime.listReverse (encPair encNat encNat)).comp
    (encSampleState_chosen_polyTime hfold)
  exact hres.of_enc_eq fun p => by dsimp only [sampleTree, Function.comp_apply]

end

end MetricTSP
