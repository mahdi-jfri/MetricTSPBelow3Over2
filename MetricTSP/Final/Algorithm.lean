module

public import MetricTSP.Final.Helpers
public import MetricTSP.Algorithm.HeldKarpCorrect
public import MetricTSP.Algorithm.LambdaStep
public import MetricTSP.Algorithm.MatchingCorrect
public import MetricTSP.Cited.MaxEntropyAlgorithm
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Rat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
import MetricTSP.Prelim.Polyhedral

/-!
# Algorithm 1 as one function and tour correctness

This file defines the complete Algorithm 1 pipeline as a single function `algorithm1With`
(parameterized by the `[AGMOS10, Theorem 5.2]` weight solver `fA`, the spanning-tree sampler
`fSamp`, and the Euler-walk shortcutting procedure `fEuler`), states the minimal specifications for
these tools (`AGMOSCorrectSpec`, `SamplerTreeSpec`, `SamplerTVSpec`, `SamplerPolyTimeSpec`,
`EulerCorrectSpec`, `EulerPolyTimeSpec`), and proves per-run correctness:

* `algorithm1With_run_spec`: for `3 ≤ n`, metric `c`, and every random string `r : Fin (n ^ algK) → Bool`,
  `algorithm1With` outputs a tour of `Fin n` whose cost is at most
  `∑ e ∈ T, symCost c' e + minMatchingCost (symCost c') (oddVertices T)`, where `T` is the
  sampled spanning tree on the split graph `(Fin (n + 1), E)`.
* `algorithm1With_isTour`: for every `n : ℕ`, metric `c`, and random string `r : Fin (n ^ algK) → Bool`,
  `algorithm1With` outputs a tour (`IsTour n`).
-/

@[expose] public section

namespace MetricTSP

open Finset Turing.MultiTapeTM

/-! ## Tool specifications -/

/-- The mathematical correctness part of `AGMOS_Theorem_5_2_Statement` for a fixed solver `fA`. -/
def AGMOSCorrectSpec (fA : (ℕ × List ℚ) × ℕ → List ℚ) : Prop :=
  ∀ (n : ℕ) (z : List ℚ) (k : ℕ),
    let E := posSupportEdges (edgeVec n z)
    let lam := edgeVec n (fA ((n, z), k))
    1 ≤ k →
    InSpanningTreePolytope E (edgeVec n z) →
    (∀ e ∈ E, 0 < lam e) ∧
    (∀ e ∉ E, lam e = 0) ∧
    (∀ e ∈ E, marginal (lambdaUniform E lam) e ≤ (1 + 1 / (k : ℝ)) * edgeVec n z e)

/-- Empirical spanning-tree distribution produced by `fSamp N t w` on uniform random strings of
length `L`. -/
noncomputable def empiricalTreeDist
    (fSamp : ℕ → ℕ → List ℚ → List Bool → List (ℕ × ℕ))
    (N t L : ℕ) (w : List ℚ) (T : Finset (Sym2 (Fin N))) : ℝ :=
  ((Finset.univ.filter fun r : Fin L → Bool =>
      matchingEdges N (fSamp N t w (List.ofFn r)) = T).card : ℝ) / (2 : ℝ) ^ L

/-- Spanning-tree correctness of the sequential sampler: on every random string of at least
`m * t` bits, `fSamp` outputs the edges of a spanning tree of `E`. -/
def SamplerTreeSpec (fSamp : ℕ → ℕ → List ℚ → List Bool → List (ℕ × ℕ)) : Prop :=
  ∀ (N t : ℕ) (E : Finset (Sym2 (Fin N))) (w : List ℚ) (r : List Bool),
    E ⊆ completeEdges (Fin N) →
    (spanningTrees E).Nonempty →
    (∀ q ∈ w, 0 ≤ q) →
    (∀ e ∈ E, 0 < edgeVec N w e) →
    (∀ e ∉ E, edgeVec N w e = 0) →
    (edgePairs N).length * t ≤ r.length →
    IsSpanningTree E (matchingEdges N (fSamp N t w r))

/-- Total-variation accuracy of the sequential sampler: under uniform random strings of length
`L ≥ m * t`, the output distribution is within `2 * m / 2 ^ t` of `lambdaUniform E (edgeVec N w)`. -/
def SamplerTVSpec (fSamp : ℕ → ℕ → List ℚ → List Bool → List (ℕ × ℕ)) : Prop :=
  ∀ (N t L : ℕ) (E : Finset (Sym2 (Fin N))) (w : List ℚ),
    E ⊆ completeEdges (Fin N) →
    (spanningTrees E).Nonempty →
    (∀ q ∈ w, 0 ≤ q) →
    (∀ e ∈ E, 0 < edgeVec N w e) →
    (∀ e ∉ E, edgeVec N w e = 0) →
    (edgePairs N).length * t ≤ L →
    ∑ T, |empiricalTreeDist fSamp N t L w T - lambdaUniform E (edgeVec N w) T| ≤
      2 * ((edgePairs N).length : ℝ) / (2 : ℝ) ^ t

/-- Polynomial-time computability of the spanning-tree sampler. -/
def SamplerPolyTimeSpec (fSamp : ℕ → ℕ → List ℚ → List Bool → List (ℕ × ℕ)) : Prop :=
  ComputableInPolyTime
    (fun p : ((ℕ × ℕ) × List ℚ) × List Bool => fSamp p.1.1.1 p.1.1.2 p.1.2 p.2)
    (encPair (encPair (encPair encUnary encUnary) (encList encRat)) encBits)
    (encList (encPair encNat encNat))

/-- A list of vertex pairs represents a simple edge set on `Fin N` without loops or duplicates. -/
def ValidEdgePairs (N : ℕ) (pairs : List (ℕ × ℕ)) : Prop :=
  (∀ p ∈ pairs, p.1 < N ∧ p.2 < N ∧ p.1 ≠ p.2) ∧
  (pairs.filterMap fun p =>
    if h : p.1 < N ∧ p.2 < N then
      some (s(⟨p.1, h.1⟩, ⟨p.2, h.2⟩) : Sym2 (Fin N))
    else none).Nodup

/-- Correctness of the Euler-walk and shortcutting step on `T ++ M` for a spanning tree `T` and a
perfect matching `M` on `oddVertices T`. -/
def EulerCorrectSpec (fEuler : ℕ → List (ℕ × ℕ) → List ℕ) : Prop :=
  ∀ (N : ℕ) (c : Fin N → Fin N → ℕ)
    (E T M : Finset (Sym2 (Fin N))) (tPairs mPairs : List (ℕ × ℕ)),
    2 ≤ N →
    IsMetric c →
    E ⊆ completeEdges (Fin N) →
    IsSpanningTree E T →
    IsPerfectMatchingOn (oddVertices T) M →
    ValidEdgePairs N tPairs →
    ValidEdgePairs N mPairs →
    matchingEdges N tPairs = T →
    matchingEdges N mPairs = M →
    IsTour N (fEuler N (tPairs ++ mPairs)) ∧
    (tourCost c (fEuler N (tPairs ++ mPairs)) : ℝ) ≤
      (∑ e ∈ T, symCost c e) + (∑ e ∈ M, symCost c e)

/-- Polynomial-time computability of the Euler-walk and shortcutting step. -/
def EulerPolyTimeSpec (fEuler : ℕ → List (ℕ × ℕ) → List ℕ) : Prop :=
  ComputableInPolyTime
    (fun p : ℕ × List (ℕ × ℕ) => fEuler p.1 p.2)
    (encPair encNat (encList (encPair encNat encNat)))
    (encList encNat)

/-! ## Algorithm 1 as one function -/

/-- The full Algorithm 1 pipeline (Karlin–Klein–Oveis Gharan, Section 1.1) with the vertex split,
Held–Karp LP, `λ`-computation, spanning-tree sampling, minimum-cost perfect matching on odd-degree
vertices, Euler-walk shortcutting, and removal of `v₀ = n`. Small instances (`n < 3`) return
`List.range n` directly. -/
def algorithm1With
    (fA : (ℕ × List ℚ) × ℕ → List ℚ)
    (fSamp : ℕ → ℕ → List ℚ → List Bool → List (ℕ × ℕ))
    (fEuler : ℕ → List (ℕ × ℕ) → List ℕ)
    (input : List ℕ × List Bool) : List ℕ :=
  let inst := input.1
  let r := input.2
  let n := hkNumCities inst
  if n < 3 then
    List.range n
  else
    let x := heldKarpSolve inst
    let x' := splitVecList n x
    let splitInst := splitInstanceList inst
    let lam := (computeLambda fA n x' (algQ n)).take (edgePairs (n + 1)).length
    let rawT := fSamp (n + 1) (algT n) lam r
    let tPairs := canonEdges (n + 1) rawT
    let O := oddVerticesList (n + 1) tPairs
    let mPairs := minMatching splitInst O
    let tour' := fEuler (n + 1) (tPairs ++ mPairs)
    removeV0 n tour'

/-! ## Helper lemmas for the pipeline -/

/-- If `edgeVec N w` is nonnegative on every edge, then every entry of `w.take (edgePairs N).length`
is nonnegative. -/
theorem forall_nonneg_take_of_edgeVec_nonneg {N : ℕ} {w : List ℚ}
    (hnn : ∀ e : Sym2 (Fin N), 0 ≤ edgeVec N w e) :
    ∀ q ∈ w.take (edgePairs N).length, 0 ≤ q := by
  intro q hq
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hq
  have hj_lt : j < (edgePairs N).length := by
    have := List.length_take_le (edgePairs N).length w
    omega
  have hj_w : j < w.length := by
    have := List.length_take_le' (edgePairs N).length w
    omega
  rw [List.getElem_take]
  have hvec := hnn (edgeOfIdx N ⟨j, hj_lt⟩)
  rw [edgeVec_edgeOfIdx N w ⟨j, hj_lt⟩, List.getD_eq_getElem _ _ hj_w] at hvec
  exact_mod_cast hvec

theorem canonEdges_validEdgePairs (N : ℕ) (edges : List (ℕ × ℕ)) :
    ValidEdgePairs N (canonEdges N edges) := by
  refine ⟨fun p hp => ?_, canonEdges_sym2_nodup N edges⟩
  have hb := canonEdges_mem_bounds edges hp
  exact ⟨by omega, hb.2, by omega⟩

/-- Key properties of the split LP vector and `λ` weights produced inside `algorithm1With` on a
metric instance `c` with `3 ≤ n`. -/
theorem algorithm1With_lambda_setup
    {fA : (ℕ × List ℚ) × ℕ → List ℚ} (hfA : AGMOSCorrectSpec fA)
    {n : ℕ} (hn : 3 ≤ n) {c : Fin n → Fin n → ℕ} (hc : IsMetric c) :
    let x := heldKarpSolve (instanceList c)
    let x' := splitVecList n x
    let x0 := edgeVec (n + 1) x'
    let E := supportEdges x0 \ {splitEdge n}
    let lamList := (computeLambda fA n x' (algQ n)).take (edgePairs (n + 1)).length
    let lam := edgeVec (n + 1) lamList
    IsHeldKarpOptimal (symCost c) (edgeVec n x) ∧
    x0 = splitVec (by omega) (edgeVec n x) ∧
    IsHeldKarpFeasible x0 ∧
    x0 (splitEdge n) = 1 ∧
    E ⊆ completeEdges (Fin (n + 1)) ∧
    InSpanningTreePolytope E x0 ∧
    (spanningTrees E).Nonempty ∧
    (∀ q ∈ lamList, 0 ≤ q) ∧
    (∀ e ∈ E, 0 < lam e) ∧
    (∀ e ∉ E, lam e = 0) ∧
    (∀ e ∈ E, marginal (lambdaUniform E lam) e ≤
      (1 + 1 / (agmosPrecision (n + 1) (algQ n) : ℝ)) * x0 e) := by
  intro x x' x0 E lamList lam
  have hn0 : 0 < n := by omega
  have hx_opt : IsHeldKarpOptimal (symCost c) (edgeVec n x) :=
    heldKarpSolve_optimal hn c hc
  have hx0_eq : x0 = splitVec hn0 (edgeVec n x) :=
    edgeVec_splitVecList hn0 x
  have hx0_feas : IsHeldKarpFeasible x0 := by
    rw [hx0_eq]
    exact isHeldKarpFeasible_splitVec (by omega) hx_opt.1
  have he0 : x0 (splitEdge n) = 1 := by
    rw [hx0_eq]
    exact splitVec_splitEdge hn0 _
  have hE_sub : E ⊆ completeEdges (Fin (n + 1)) :=
    Subset.trans sdiff_subset (supportEdges_subset_completeEdges x0)
  have hE_noloop : ∀ e ∈ E, ¬ e.IsDiag := fun e he => mem_completeEdges.mp (hE_sub he)
  have hpoly_x0 : InSpanningTreePolytope E x0 :=
    fact_2_1 hx0_feas (splitU0_ne_splitV0 hn0) he0
  have htrees_ne : (spanningTrees E).Nonempty :=
    spanningTrees_nonempty_of_inSpanningTreePolytope hE_noloop hpoly_x0
  -- Apply `hfA` to `zeroSplitEdge n x'`.
  let zList := zeroSplitEdge n x'
  let zVec := edgeVec (n + 1) zList
  have hzVec : ∀ e, zVec e = if e = splitEdge n then 0 else x0 e :=
    edgeVec_zeroSplitEdge hn0 x'
  have hzVec_fun : zVec = fun e => if e = splitEdge n then 0 else x0 e := funext hzVec
  have hzero := inSpanningTreePolytope_zeroEdge hx0_feas (splitU0_ne_splitV0 hn0) he0
  change posSupportEdges (fun e => if e = splitEdge n then 0 else x0 e) = E ∧
    InSpanningTreePolytope (posSupportEdges (fun e => if e = splitEdge n then 0 else x0 e))
      (fun e => if e = splitEdge n then 0 else x0 e) at hzero
  rw [← hzVec_fun] at hzero
  have hE_eq : posSupportEdges zVec = E := hzero.1
  have hpoly_z : InSpanningTreePolytope (posSupportEdges zVec) zVec := hzero.2
  have hk1 : 1 ≤ agmosPrecision (n + 1) (algQ n) := le_max_left _ _
  have hag := hfA (n + 1) zList (agmosPrecision (n + 1) (algQ n)) hk1 hpoly_z
  have hlam_eq : lam = edgeVec (n + 1) (computeLambda fA n x' (algQ n)) :=
    edgeVec_take le_rfl
  have hlam_pos : ∀ e ∈ E, 0 < lam e := by
    intro e he
    rw [hlam_eq]
    exact hag.1 e (hE_eq.symm ▸ he)
  have hlam_zero : ∀ e ∉ E, lam e = 0 := by
    intro e he
    rw [hlam_eq]
    exact hag.2.1 e (hE_eq.symm ▸ he)
  have hlam_nn : ∀ e : Sym2 (Fin (n + 1)), 0 ≤ edgeVec (n + 1) (computeLambda fA n x' (algQ n)) e := by
    intro e
    by_cases he : e ∈ E
    · exact (hlam_eq ▸ hlam_pos e he).le
    · rw [← hlam_eq, hlam_zero e he]
  have hq_nn : ∀ q ∈ lamList, 0 ≤ q :=
    forall_nonneg_take_of_edgeVec_nonneg hlam_nn
  have hmarg : ∀ e ∈ E, marginal (lambdaUniform E lam) e ≤
      (1 + 1 / (agmosPrecision (n + 1) (algQ n) : ℝ)) * x0 e := by
    intro e he
    have h := hag.2.2 e (hE_eq.symm ▸ he)
    have hne : e ≠ splitEdge n := by simpa using (mem_sdiff.mp he).2
    have hze : edgeVec (n + 1) zList e = x0 e := by
      change zVec e = x0 e; rw [hzVec e]; simp only [hne, ↓reduceIte]
    rw [hE_eq, hze] at h
    rw [hlam_eq]
    exact h
  exact ⟨hx_opt, hx0_eq, hx0_feas, he0, hE_sub, hpoly_x0, htrees_ne, hq_nn, hlam_pos, hlam_zero, hmarg⟩

/-! ## Per-run correctness and `algorithm1With_isTour` -/

/-- Per-run specification of `algorithm1With` on metric instances with `3 ≤ n`: for every random
string `r : Fin (n ^ algK) → Bool`, the output is a tour of `Fin n`, and its cost is at most
`c'(T) + minMatchingCost c' (oddVertices T)` where `T` is the sampled spanning tree on the split
graph. -/
theorem algorithm1With_run_spec
    {fA : (ℕ × List ℚ) × ℕ → List ℚ} (hfA : AGMOSCorrectSpec fA)
    {fSamp : ℕ → ℕ → List ℚ → List Bool → List (ℕ × ℕ)} (hfSamp : SamplerTreeSpec fSamp)
    {fEuler : ℕ → List (ℕ × ℕ) → List ℕ} (hfEuler : EulerCorrectSpec fEuler)
    {n : ℕ} (hn : 3 ≤ n) {c : Fin n → Fin n → ℕ} (hc : IsMetric c)
    (r : Fin (n ^ algK) → Bool) :
    let x' := splitVecList n (heldKarpSolve (instanceList c))
    let lamList := (computeLambda fA n x' (algQ n)).take (edgePairs (n + 1)).length
    let T := matchingEdges (n + 1) (fSamp (n + 1) (algT n) lamList (List.ofFn r))
    let c' := splitDist (by omega) c
    IsTour n (algorithm1With fA fSamp fEuler (instanceList c, List.ofFn r)) ∧
    (tourCost c (algorithm1With fA fSamp fEuler (instanceList c, List.ofFn r)) : ℝ) ≤
      (∑ e ∈ T, symCost c' e) + minMatchingCost (symCost c') (oddVertices T) := by
  intro x' lamList T c'
  have hn0 : 0 < n := by omega
  obtain ⟨-, -, -, -, hE_sub, -, htrees_ne, hq_nn, hlam_pos, hlam_zero, -⟩ :=
    algorithm1With_lambda_setup hfA hn hc
  have hr_len : (edgePairs (n + 1)).length * algT n ≤ (List.ofFn r).length := by
    rw [List.length_ofFn]
    exact edgePairs_mul_algT_le_pow_algK hn
  have hT_tree : IsSpanningTree (supportEdges (edgeVec (n + 1) x') \ {splitEdge n}) T :=
    hfSamp (n + 1) (algT n) (supportEdges (edgeVec (n + 1) x') \ {splitEdge n})
      lamList (List.ofFn r) hE_sub htrees_ne hq_nn hlam_pos hlam_zero hr_len
  have hT_sub : T ⊆ completeEdges (Fin (n + 1)) := Subset.trans hT_tree.1 hE_sub
  set rawT := fSamp (n + 1) (algT n) lamList (List.ofFn r)
  set tPairs := canonEdges (n + 1) rawT
  have htPairs_valid : ValidEdgePairs (n + 1) tPairs := canonEdges_validEdgePairs (n + 1) rawT
  have htPairs_eq : matchingEdges (n + 1) tPairs = T := matchingEdges_canonEdges hT_sub
  have hT_sub' : matchingEdges (n + 1) tPairs ⊆ completeEdges (Fin (n + 1)) := by
    rw [htPairs_eq]; exact hT_sub
  obtain ⟨lO, hlO_nd, hlO_fin, hlO_map⟩ := oddVerticesList_spec hT_sub'
  rw [htPairs_eq] at hlO_fin
  have hO_even : Even (oddVertices T).card := even_card_oddVertices hT_sub
  have hsplitInst : splitInstanceList (instanceList c) = instanceList c' :=
    splitInstanceList_instanceList hn0 c
  set mPairs := minMatching (splitInstanceList (instanceList c)) (oddVerticesList (n + 1) tPairs)
  have hmPairs_eq_def : mPairs = minMatching (instanceList c') (lO.map Fin.val) := by
    simp only [mPairs, hsplitInst, hlO_map]
  have hmatch := minMatching_spec c' hO_even hlO_nd hlO_fin
  have hmatch_valid := minMatching_pairs_valid c' hO_even hlO_nd hlO_fin
  rw [← hmPairs_eq_def] at hmatch hmatch_valid
  set M := matchingEdges (n + 1) mPairs
  have hmPairs_valid : ValidEdgePairs (n + 1) mPairs := hmatch_valid
  have heuler := hfEuler (n + 1) c' (supportEdges (edgeVec (n + 1) x') \ {splitEdge n})
    T M tPairs mPairs (by omega) (isMetric_splitDist hn0 hc) hE_sub hT_tree
    hmatch.1 htPairs_valid hmPairs_valid htPairs_eq rfl
  have halg_eq : algorithm1With fA fSamp fEuler (instanceList c, List.ofFn r) =
      removeV0 n (fEuler (n + 1) (tPairs ++ mPairs)) := by
    unfold algorithm1With
    dsimp only
    rw [hkNumCities_instanceList, ite_eq_right_iff.mpr (by omega)]
  rw [halg_eq]
  refine ⟨isTour_removeV0 heuler.1, ?_⟩
  have hrem_le : (tourCost c (removeV0 n (fEuler (n + 1) (tPairs ++ mPairs))) : ℝ) ≤
      (tourCost c' (fEuler (n + 1) (tPairs ++ mPairs)) : ℝ) := by
    exact_mod_cast tourCost_removeV0_le (by omega) hc heuler.1
  calc (tourCost c (removeV0 n (fEuler (n + 1) (tPairs ++ mPairs))) : ℝ)
      ≤ (tourCost c' (fEuler (n + 1) (tPairs ++ mPairs)) : ℝ) := hrem_le
    _ ≤ (∑ e ∈ T, symCost c' e) + (∑ e ∈ M, symCost c' e) := heuler.2
    _ = (∑ e ∈ T, symCost c' e) + minMatchingCost (symCost c') (oddVertices T) := by
        rw [hmatch.2]

/-- **Tour correctness**: for every `n : ℕ`, metric `c` on `Fin n`, and random string
`r : Fin (n ^ algK) → Bool`, `algorithm1With` outputs a tour of `Fin n`. -/
theorem algorithm1With_isTour
    {fA : (ℕ × List ℚ) × ℕ → List ℚ} (hfA : AGMOSCorrectSpec fA)
    {fSamp : ℕ → ℕ → List ℚ → List Bool → List (ℕ × ℕ)} (hfSamp : SamplerTreeSpec fSamp)
    {fEuler : ℕ → List (ℕ × ℕ) → List ℕ} (hfEuler : EulerCorrectSpec fEuler)
    {n : ℕ} (c : Fin n → Fin n → ℕ) (hc : IsMetric c)
    (r : Fin (n ^ algK) → Bool) :
    IsTour n (algorithm1With fA fSamp fEuler (instanceList c, List.ofFn r)) := by
  by_cases hn : n < 3
  · unfold algorithm1With
    dsimp only
    rw [hkNumCities_instanceList, ite_eq_left_iff.mpr (fun h => absurd hn h)]
    exact List.Perm.refl _
  · exact (algorithm1With_run_spec hfA hfSamp hfEuler (by omega) hc r).1

end MetricTSP
