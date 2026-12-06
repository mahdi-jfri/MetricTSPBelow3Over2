module

public import MetricTSP.Final.CostBound
public import MetricTSP.Machine.Encodings
public import MetricTSP.Algorithm.AGMOSAlgo
public import MetricTSP.Algorithm.Euler
public import MetricTSP.Algorithm.Sample
import MetricTSP.Final.HelpersPolyTime
import MetricTSP.Algorithm.AGMOSPolyTime
import MetricTSP.Algorithm.EulerCorrect
import MetricTSP.Algorithm.EulerPolyTime
import MetricTSP.Algorithm.HeldKarpPolyTime
import MetricTSP.Algorithm.MatchingPolyTime
import MetricTSP.Algorithm.SampleCorrect
import MetricTSP.Algorithm.SampleDist
import MetricTSP.Algorithm.SamplePolyTime
import MetricTSP.Cited.Proofs.Stability
import MetricTSP.Polygons.BeforeTechnical
import MetricTSP.Polygons.CrossedOneSide
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import Mathlib.Tactic.NormNum

/-!
# Concrete Algorithm 1, polynomial-time computability, and Theorem 1.1

This file proves polynomial-time computability for `algorithm1With`, instantiates all algorithmic
components (`agmosSolve`, `sampleTree`, `eulerShortcut`, and `sv19_theorem_10`), defines the
concrete Algorithm 1 function `algorithm1`, and proves Theorem 1.1 from `Theorem_4_6_Statement`
and from `Theorem_4_33_Statement` alone:

* `algorithm1With_polyTime`, `algorithm1With_tm2PolyTime`: multi-tape and Mathlib TM2 polynomial
  time for the parameterized pipeline.
* `eulerShortcut_correctSpec`, `eulerShortcut_polyTimeSpec`: `eulerShortcut` satisfies
  `EulerCorrectSpec` and `EulerPolyTimeSpec`.
* `sampleTree_treeSpec`, `sampleTree_tvSpec`, `sampleTree_polyTimeSpec`: `sampleTree` satisfies
  `SamplerTreeSpec`, `SamplerTVSpec`, and `SamplerPolyTimeSpec`.
* `algorithm1`: concrete Algorithm 1 as a single function `List ℕ × List Bool → List ℕ`, with
  `algorithm1_isTour`, `algorithm1_average_cost_le`, `algorithm1_polyTime`, and
  `algorithm1_tm2PolyTime`.
* `theorem_1_1_of_theorem_4_6`, `theorem_1_1_of_theorem_4_33`: proofs of
  `ImprovedApproximationStatement` (`MetricTSP/Statement/Main.lean`) witnessed by `algorithm1`.
-/

public section

namespace MetricTSP

open Turing Turing.MultiTapeTM ComputableInPolyTime

/-! ## Polynomial-time computability -/

section PolyTime

attribute [local irreducible] heldKarpSolve splitVecList splitInstanceList computeLambda
  canonEdges oddVerticesList minMatching removeV0 algT algQ hkNumCities edgePairs

/-- **Multi-tape polynomial time**: `algorithm1With fA fSamp fEuler` is computable in
polynomial time from `encIn` to `encOut` whenever `fA`, `fSamp`, and `fEuler` are computable in
polynomial time. -/
theorem algorithm1With_polyTime
    {fA : (ℕ × List ℚ) × ℕ → List ℚ}
    (hfA : ComputableInPolyTime fA
      (encPair (encPair encUnary (encList encRat)) encUnary)
      (encList encRat))
    {fSamp : ℕ → ℕ → List ℚ → List Bool → List (ℕ × ℕ)}
    (hfSamp : SamplerPolyTimeSpec fSamp)
    {fEuler : ℕ → List (ℕ × ℕ) → List ℕ}
    (hfEuler : EulerPolyTimeSpec fEuler) :
    ComputableInPolyTime (algorithm1With fA fSamp fEuler) encIn encOut := by
  have hinst : ComputableInPolyTime (fun p : List ℕ × List Bool => p.1) encIn (encList encNat) :=
    fst (encList encNat) encBits
  have hr : ComputableInPolyTime (fun p : List ℕ × List Bool => p.2) encIn encBits :=
    snd (encList encNat) encBits
  have hn : ComputableInPolyTime (fun p : List ℕ × List Bool => hkNumCities p.1) encIn encUnary :=
    hkNumCities_polyTime.comp hinst
  have hn_bin : ComputableInPolyTime (fun p : List ℕ × List Bool => hkNumCities p.1) encIn encNat :=
    unary_to_binary.comp hn
  have hn1 : ComputableInPolyTime (fun p : List ℕ × List Bool => hkNumCities p.1 + 1)
      encIn encUnary :=
    unary_add' hn (const 1)
  have hn1_bin : ComputableInPolyTime (fun p : List ℕ × List Bool => hkNumCities p.1 + 1)
      encIn encNat :=
    unary_to_binary.comp hn1
  have hcond : ComputableInPolyTime (fun p : List ℕ × List Bool => decide (hkNumCities p.1 < 3))
      encIn encBool :=
    unary_lt' hn (const 3)
  have hsmall : ComputableInPolyTime (fun p : List ℕ × List Bool => List.range (hkNumCities p.1))
      encIn (encList encNat) := by
    have h := (map unary_to_binary).comp (range.comp hn)
    simpa only [Function.comp_def, List.map_id'] using h
  -- Main branch (`3 ≤ n`).
  have hx : ComputableInPolyTime (fun p : List ℕ × List Bool => heldKarpSolve p.1)
      encIn (encList encRat) :=
    heldKarpSolve_polyTime.comp hinst
  have hx' : ComputableInPolyTime
      (fun p : List ℕ × List Bool => splitVecList (hkNumCities p.1) (heldKarpSolve p.1))
      encIn (encList encRat) :=
    splitVecList_polyTime.comp (hn.prod hx)
  have hsplitInst : ComputableInPolyTime
      (fun p : List ℕ × List Bool => splitInstanceList p.1) encIn (encList encNat) :=
    splitInstanceList_polyTime.comp hinst
  have hQ : ComputableInPolyTime (fun p : List ℕ × List Bool => algQ (hkNumCities p.1))
      encIn encUnary :=
    algQ_polyTime.comp hn
  have hlam0 : ComputableInPolyTime
      (fun p : List ℕ × List Bool =>
        computeLambda fA (hkNumCities p.1) (splitVecList (hkNumCities p.1) (heldKarpSolve p.1))
          (algQ (hkNumCities p.1)))
      encIn (encList encRat) :=
    (computeLambda_polyTime hfA).comp ((hn.prod hx').prod hQ)
  have hmlen : ComputableInPolyTime
      (fun p : List ℕ × List Bool => (edgePairs (hkNumCities p.1 + 1)).length)
      encIn encUnary :=
    (length (enc := encPair encUnary encUnary)).comp (computableInPolyTime_edgePairs.comp hn1)
  have hlam : ComputableInPolyTime
      (fun p : List ℕ × List Bool =>
        (computeLambda fA (hkNumCities p.1) (splitVecList (hkNumCities p.1) (heldKarpSolve p.1))
          (algQ (hkNumCities p.1))).take (edgePairs (hkNumCities p.1 + 1)).length)
      encIn (encList encRat) :=
    listTakeWithInput hlam0 hmlen
  have hT : ComputableInPolyTime (fun p : List ℕ × List Bool => algT (hkNumCities p.1))
      encIn encUnary :=
    algT_polyTime.comp hn
  have hrawT : ComputableInPolyTime
      (fun p : List ℕ × List Bool =>
        fSamp (hkNumCities p.1 + 1) (algT (hkNumCities p.1))
          ((computeLambda fA (hkNumCities p.1) (splitVecList (hkNumCities p.1) (heldKarpSolve p.1))
            (algQ (hkNumCities p.1))).take (edgePairs (hkNumCities p.1 + 1)).length)
          p.2)
      encIn (encList (encPair encNat encNat)) :=
    hfSamp.comp (((hn1.prod hT).prod hlam).prod hr)
  have htPairs : ComputableInPolyTime
      (fun p : List ℕ × List Bool =>
        canonEdges (hkNumCities p.1 + 1)
          (fSamp (hkNumCities p.1 + 1) (algT (hkNumCities p.1))
            ((computeLambda fA (hkNumCities p.1) (splitVecList (hkNumCities p.1) (heldKarpSolve p.1))
              (algQ (hkNumCities p.1))).take (edgePairs (hkNumCities p.1 + 1)).length)
            p.2))
      encIn (encList (encPair encNat encNat)) :=
    canonEdges_polyTime.comp (hn1.prod hrawT)
  have hO : ComputableInPolyTime
      (fun p : List ℕ × List Bool =>
        oddVerticesList (hkNumCities p.1 + 1)
          (canonEdges (hkNumCities p.1 + 1)
            (fSamp (hkNumCities p.1 + 1) (algT (hkNumCities p.1))
              ((computeLambda fA (hkNumCities p.1) (splitVecList (hkNumCities p.1) (heldKarpSolve p.1))
                (algQ (hkNumCities p.1))).take (edgePairs (hkNumCities p.1 + 1)).length)
              p.2)))
      encIn (encList encNat) :=
    oddVerticesList_polyTime.comp (hn1.prod htPairs)
  have hmPairs : ComputableInPolyTime
      (fun p : List ℕ × List Bool =>
        minMatching (splitInstanceList p.1)
          (oddVerticesList (hkNumCities p.1 + 1)
            (canonEdges (hkNumCities p.1 + 1)
              (fSamp (hkNumCities p.1 + 1) (algT (hkNumCities p.1))
                ((computeLambda fA (hkNumCities p.1) (splitVecList (hkNumCities p.1) (heldKarpSolve p.1))
                  (algQ (hkNumCities p.1))).take (edgePairs (hkNumCities p.1 + 1)).length)
                p.2))))
      encIn (encList (encPair encNat encNat)) :=
    minMatching_polyTime.comp (hsplitInst.prod hO)
  have hallPairs : ComputableInPolyTime
      (fun p : List ℕ × List Bool =>
        canonEdges (hkNumCities p.1 + 1)
          (fSamp (hkNumCities p.1 + 1) (algT (hkNumCities p.1))
            ((computeLambda fA (hkNumCities p.1) (splitVecList (hkNumCities p.1) (heldKarpSolve p.1))
              (algQ (hkNumCities p.1))).take (edgePairs (hkNumCities p.1 + 1)).length)
            p.2) ++
        minMatching (splitInstanceList p.1)
          (oddVerticesList (hkNumCities p.1 + 1)
            (canonEdges (hkNumCities p.1 + 1)
              (fSamp (hkNumCities p.1 + 1) (algT (hkNumCities p.1))
                ((computeLambda fA (hkNumCities p.1) (splitVecList (hkNumCities p.1) (heldKarpSolve p.1))
                  (algQ (hkNumCities p.1))).take (edgePairs (hkNumCities p.1 + 1)).length)
                p.2))))
      encIn (encList (encPair encNat encNat)) :=
    (listAppend (encPair encNat encNat)).comp (htPairs.prod hmPairs)
  have htour' : ComputableInPolyTime
      (fun p : List ℕ × List Bool =>
        fEuler (hkNumCities p.1 + 1)
          (canonEdges (hkNumCities p.1 + 1)
            (fSamp (hkNumCities p.1 + 1) (algT (hkNumCities p.1))
              ((computeLambda fA (hkNumCities p.1) (splitVecList (hkNumCities p.1) (heldKarpSolve p.1))
                (algQ (hkNumCities p.1))).take (edgePairs (hkNumCities p.1 + 1)).length)
              p.2) ++
          minMatching (splitInstanceList p.1)
            (oddVerticesList (hkNumCities p.1 + 1)
              (canonEdges (hkNumCities p.1 + 1)
                (fSamp (hkNumCities p.1 + 1) (algT (hkNumCities p.1))
                  ((computeLambda fA (hkNumCities p.1) (splitVecList (hkNumCities p.1) (heldKarpSolve p.1))
                    (algQ (hkNumCities p.1))).take (edgePairs (hkNumCities p.1 + 1)).length)
                  p.2)))))
      encIn (encList encNat) :=
    hfEuler.comp (hn1_bin.prod hallPairs)
  have hout : ComputableInPolyTime
      (fun p : List ℕ × List Bool =>
        removeV0 (hkNumCities p.1)
          (fEuler (hkNumCities p.1 + 1)
            (canonEdges (hkNumCities p.1 + 1)
              (fSamp (hkNumCities p.1 + 1) (algT (hkNumCities p.1))
                ((computeLambda fA (hkNumCities p.1) (splitVecList (hkNumCities p.1) (heldKarpSolve p.1))
                  (algQ (hkNumCities p.1))).take (edgePairs (hkNumCities p.1 + 1)).length)
                p.2) ++
            minMatching (splitInstanceList p.1)
              (oddVerticesList (hkNumCities p.1 + 1)
                (canonEdges (hkNumCities p.1 + 1)
                  (fSamp (hkNumCities p.1 + 1) (algT (hkNumCities p.1))
                    ((computeLambda fA (hkNumCities p.1) (splitVecList (hkNumCities p.1) (heldKarpSolve p.1))
                      (algQ (hkNumCities p.1))).take (edgePairs (hkNumCities p.1 + 1)).length)
                    p.2))))))
      encIn (encList encNat) :=
    removeV0_polyTime.comp (hn_bin.prod htour')
  have hite := ite_decide hcond hsmall hout
  exact hite.of_enc_eq fun p => by rw [algorithm1With]; rfl

/-- **TM2 polynomial time**: `algorithm1With fA fSamp fEuler` is computable in polynomial time by a
Mathlib `TM2` machine under `inputEncoding.encode` and `natsEncoding.encode`. -/
theorem algorithm1With_tm2PolyTime
    {fA : (ℕ × List ℚ) × ℕ → List ℚ}
    (hfA : ComputableInPolyTime fA
      (encPair (encPair encUnary (encList encRat)) encUnary)
      (encList encRat))
    {fSamp : ℕ → ℕ → List ℚ → List Bool → List (ℕ × ℕ)}
    (hfSamp : SamplerPolyTimeSpec fSamp)
    {fEuler : ℕ → List (ℕ × ℕ) → List ℕ}
    (hfEuler : EulerPolyTimeSpec fEuler) :
    Nonempty (TM2ComputableInPolyTime inputEncoding.encode natsEncoding.encode
      (algorithm1With fA fSamp fEuler)) :=
  tm2ComputableInPolyTime_of_computableInPolyTime (algorithm1With_polyTime hfA hfSamp hfEuler)

end PolyTime

/-! ## Component specifications: `eulerShortcut`, `sampleTree`, and `agmosSolve` -/

private theorem filterMap_map_sym2_val {N : ℕ} (pairs : List (ℕ × ℕ))
    (hbounds : ∀ p ∈ pairs, p.1 < N ∧ p.2 < N) :
    (pairs.filterMap fun p =>
      if h : p.1 < N ∧ p.2 < N then
        some (s(⟨p.1, h.1⟩, ⟨p.2, h.2⟩) : Sym2 (Fin N))
      else none).map (Sym2.map Fin.val) =
      pairs.map fun e => s(e.1, e.2) := by
  induction pairs with
  | nil => rfl
  | cons p ps ih =>
    have hp := hbounds p (List.mem_cons_self ..)
    simp only [List.filterMap_cons, hp, and_self, ↓reduceDIte, List.map_cons]
    exact congrArg₂ List.cons rfl (ih fun q hq => hbounds q (List.mem_cons_of_mem _ hq))

private theorem map_sym2_eq_matchingEdges_val {N : ℕ} {pairs : List (ℕ × ℕ)}
    (hvalid : ValidEdgePairs N pairs) :
    (pairs.map fun e => s(e.1, e.2) : Multiset (Sym2 ℕ)) =
      (matchingEdges N pairs).val.map (Sym2.map Fin.val) := by
  unfold matchingEdges
  rw [List.toFinset_val, List.Nodup.dedup hvalid.2, Multiset.map_coe,
    filterMap_map_sym2_val pairs fun p hp => ⟨(hvalid.1 p hp).1, (hvalid.1 p hp).2.1⟩]

/-- `eulerShortcut` satisfies `EulerCorrectSpec`. -/
theorem eulerShortcut_correctSpec : EulerCorrectSpec eulerShortcut := by
  intro N c E T M tPairs mPairs hN hc hE hT hM htV hmV htEq hmEq
  have hE_noloop : ∀ e ∈ E, ¬ e.IsDiag := fun e he => mem_completeEdges.mp (hE he)
  have hedges : ((tPairs ++ mPairs).map fun e => s(e.1, e.2) : Multiset (Sym2 ℕ)) =
      (T.val + M.val).map (Sym2.map Fin.val) := by
    rw [List.map_append, ← Multiset.coe_add, map_sym2_eq_matchingEdges_val htV,
      map_sym2_eq_matchingEdges_val hmV, htEq, hmEq, Multiset.map_add]
  exact eulerShortcut_tourCost_le hN hc hE_noloop hT hM hedges

/-- `eulerShortcut` satisfies `EulerPolyTimeSpec`. -/
theorem eulerShortcut_polyTimeSpec : EulerPolyTimeSpec eulerShortcut :=
  eulerShortcut_polyTime

/-- `sampleTree` satisfies `SamplerTreeSpec`. -/
theorem sampleTree_treeSpec : SamplerTreeSpec sampleTree := by
  intro N t E w r hE htrees _ hpos hzero _
  obtain ⟨T, hT⟩ := htrees
  have hconn : ∃ T, IsSpanningTree E T :=
    ⟨T, (by simpa [spanningTrees] using hT : T ⊆ E ∧ IsSpanningTree E T).2⟩
  exact sampleTree_isSpanningTree hE hpos (fun e _ he => hzero e he) hconn r

/-- `sampleTree` satisfies `SamplerTVSpec`. -/
theorem sampleTree_tvSpec : SamplerTVSpec sampleTree := by
  intro N t L E w hE htrees _ hpos hzero hL
  obtain ⟨T, hT⟩ := htrees
  have hconn : ∃ T, IsSpanningTree E T :=
    ⟨T, (by simpa [spanningTrees] using hT : T ⊆ E ∧ IsSpanningTree E T).2⟩
  have hdist : ∀ T, empiricalTreeDist sampleTree N t L w T = sampleTreeDist N t L w T :=
    fun _ => by unfold empiricalTreeDist sampleTreeDist; congr 2
  simp_rw [hdist]
  exact sampleTree_dist_error hE hpos (fun e _ he => hzero e he) hconn hL

/-- `sampleTree` satisfies `SamplerPolyTimeSpec`. -/
theorem sampleTree_polyTimeSpec : SamplerPolyTimeSpec sampleTree :=
  sampleTree_polyTime

private theorem agmosSolve_correctSpec :
    AGMOSCorrectSpec (fun p => agmosSolve p.1.1 p.1.2 p.2) :=
  fun n z k hk hpoly => agmosSolve_spec n z k hk hpoly

/-! ## Concrete Algorithm 1 -/

/-- **Algorithm 1** (Karlin–Klein–Oveis Gharan, Section 1.1) as a single concrete function
`List ℕ × List Bool → List ℕ`, combining `heldKarpSolve`, vertex splitting, `computeLambda` with
`agmosSolve`, `sampleTree`, `minMatching`, `eulerShortcut`, and `removeV0`. -/
@[expose] def algorithm1 : List ℕ × List Bool → List ℕ :=
  algorithm1With (fun p => agmosSolve p.1.1 p.1.2 p.2) sampleTree eulerShortcut

/-- **Tour correctness of `algorithm1`**: for every `n : ℕ`, metric `c` on `Fin n`, and random
string `r : Fin (n ^ algK) → Bool`, `algorithm1` outputs a tour of `Fin n`. -/
theorem algorithm1_isTour {n : ℕ} (c : Fin n → Fin n → ℕ) (hc : IsMetric c)
    (r : Fin (n ^ algK) → Bool) :
    IsTour n (algorithm1 (instanceList c, List.ofFn r)) :=
  algorithm1With_isTour agmosSolve_correctSpec sampleTree_treeSpec eulerShortcut_correctSpec c hc r

/-- **Expected cost bound of `algorithm1`**: given `Theorem_4_6_Statement`, for every metric
instance `c` on `n` cities, the average tour cost of `algorithm1` over all `2 ^ (n ^ algK)` random
strings is at most `(3 / 2 - 2 / 10 ^ 36) * optCost c`. -/
theorem algorithm1_average_cost_le (h46 : Theorem_4_6_Statement)
    {n : ℕ} (c : Fin n → Fin n → ℕ) (hc : IsMetric c) :
    (∑ r : Fin (n ^ algK) → Bool,
        (tourCost c (algorithm1 (instanceList c, List.ofFn r)) : ℝ)) /
        (2 : ℝ) ^ (n ^ algK) ≤
      (3 / 2 - 2 / (10 : ℝ) ^ 36) * (optCost c : ℝ) :=
  algorithm1With_average_cost_le h46 sv19_theorem_10 agmosSolve_correctSpec
    sampleTree_treeSpec sampleTree_tvSpec eulerShortcut_correctSpec c hc

/-- **Multi-tape polynomial-time computability of `algorithm1`** from `encIn` to `encOut`. -/
theorem algorithm1_polyTime :
    ComputableInPolyTime algorithm1 encIn encOut :=
  algorithm1With_polyTime agmosSolve_polyTime sampleTree_polyTimeSpec eulerShortcut_polyTimeSpec

/-- **Mathlib TM2 polynomial-time computability of `algorithm1`** under `inputEncoding.encode` and
`natsEncoding.encode`. -/
theorem algorithm1_tm2PolyTime :
    Nonempty (TM2ComputableInPolyTime inputEncoding.encode natsEncoding.encode algorithm1) :=
  algorithm1With_tm2PolyTime agmosSolve_polyTime sampleTree_polyTimeSpec eulerShortcut_polyTimeSpec

/-! ## Theorem 1.1 from Theorem 4.6 and from Theorem 4.33 -/

/-- **Theorem 1.1** (`MetricTSP/Statement/Main.lean`) from `Theorem_4_6_Statement`, witnessed by
`algorithm1`. -/
theorem theorem_1_1_of_theorem_4_6 (h46 : Theorem_4_6_Statement) :
    ImprovedApproximationStatement := by
  refine ⟨2 / (10 : ℝ) ^ 36, by norm_num, algK, algorithm1, algorithm1_tm2PolyTime, ?_⟩
  intro n c hc
  exact ⟨algorithm1_isTour c hc, algorithm1_average_cost_le h46 c hc⟩

/-- **Theorem 1.1** (`MetricTSP/Statement/Main.lean`) from `Theorem_4_33_Statement` alone
(through `theorem_4_6 theorem_4_24 h433`), witnessed by `algorithm1`. -/
theorem theorem_1_1_of_theorem_4_33 (h433 : Theorem_4_33_Statement) :
    ImprovedApproximationStatement :=
  theorem_1_1_of_theorem_4_6 (theorem_4_6 theorem_4_24 h433)

end MetricTSP
