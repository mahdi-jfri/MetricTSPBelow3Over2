module

public import MetricTSP.Algorithm.MatrixTreeBridge
public import MetricTSP.Algorithm.AGMOSMath
public import MetricTSP.Cited.MaxEntropyAlgorithm
public import MetricTSP.Algorithm.Edges

import MetricTSP.Algorithm.LambdaStep
import MetricTSP.Prelim.Polyhedral
import Mathlib.Data.Rat.Floor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# The combinatorial algorithm of `[AGMOS10, Section 7]` and its correctness

Implements the multiplicative-update algorithm of `[AGMOS10, Section 7]` (`agmos_shayan.pdf`,
pp. 15–19) on scaled integer weights `ws : List ℕ` (equivalently dyadic rationals `w_e / 2^B`)
using exact Matrix–Tree marginals (`wgOfWeights`), capped step factor `α = max (1/2) α_exact`,
and upward integer rounding `w'_e = ⌈α w_e⌉` clamped to `[1, w_e]`:

* `zEntries`, `agmosBz`, `agmosM`, `agmosD`, `agmosTau`, `agmosB`, `agmosInit`: input normalization
  and polynomial-size parameters (no `Real.log` or `Real.exp`).
* `agmosViolated`, `agmosStep`: one multiplicative-update step on `ws : List ℕ`.
* `length_encList_agmosStep_le`: unconditional non-increase of binary encoding length on every
  input (even malformed ones), giving zero state growth in `iterateWith_of_bounded_growth`.
* `agmosSolve`: iterates `agmosStep` for `agmosTau` steps and casts the resulting integer weights
  to `List ℚ`.
* `agmosSolve_spec`: proves the correctness half of `AGMOS_Theorem_5_2_Statement` via Lemmas 7.1–7.3
  (`AGMOSMath.lean`) and the Matrix–Tree bridge (`MatrixTreeBridge.lean`).
-/

@[expose] public section

namespace MetricTSP

open Finset Turing.MultiTapeTM Cslib.Complexity

/-! ### Algorithm definitions -/

/-- Normalize `z : List ℚ` to length `(edgePairs n).length`, padding with `0`. -/
def zEntries (n : ℕ) (z : List ℚ) : List ℚ :=
  (List.range (edgePairs n).length).map fun i => z.getD i 0

/-- Bit-size upper bound `B_z = ∑_{q ∈ zs} q.den.size` so `q > 2^{-B_z}` for every positive
`q ∈ zs`. -/
def agmosBz (zs : List ℚ) : ℕ :=
  (zs.map fun q => q.den.size).sum

/-- Number of edge slots `(edgePairs n).length`. -/
def agmosM (n : ℕ) : ℕ :=
  (edgePairs n).length

/-- Bit gap per bucket: `D = M + B_z + k + 2`. -/
def agmosD (n k : ℕ) (zs : List ℚ) : ℕ :=
  agmosM n + agmosBz zs + k + 2

/-- Maximum iteration count: `τ = 8 * k * M * (M * D + 1)`. -/
def agmosTau (n k : ℕ) (zs : List ℚ) : ℕ :=
  8 * k * agmosM n * (agmosM n * agmosD n k zs + 1)

/-- Initial exponent `B = τ + k + 4`, guaranteeing `w_e ≥ 2^{k + 4} > 8 k` throughout all `τ`
iterations. -/
def agmosB (n k : ℕ) (zs : List ℚ) : ℕ :=
  agmosTau n k zs + k + 4

/-- Initial integer weights: `2^B` on edges with `z_i > 0`, and `0` elsewhere. -/
def agmosInit (n k : ℕ) (zs : List ℚ) : List ℕ :=
  let W0 := 2 ^ agmosB n k zs
  zs.map fun q => if 0 < q then W0 else 0

/-- Test whether edge index `i` violates `q_i ≤ (1 + 1/k) z_i`. -/
def agmosViolated (n k : ℕ) (zs : List ℚ) (ws : List ℕ) (Z : ℤ) (i : ℕ) : Bool :=
  let zi := zs.getD i 0
  if 0 < zi then
    let Zout := (wgOfWeights n (listSet ws i 0)).weightedSpanningTreeCount
    decide ((1 + 1 / (k : ℚ)) * zi < ((Z - Zout : ℤ) : ℚ) / (Z : ℚ))
  else false

/-- Ceiling of a rational number as a natural number (clamped at `0` for negative inputs). -/
def ratCeilNat (q : ℚ) : ℕ :=
  (-((-q).floor)).toNat

/-- One multiplicative-update step of `[AGMOS10, Section 7]` on integer weights `ws`. -/
def agmosStep (n k : ℕ) (zs : List ℚ) (ws : List ℕ) : List ℕ :=
  let Z := (wgOfWeights n ws).weightedSpanningTreeCount
  if Z ≤ 0 ∨ k = 0 then ws
  else
    match (List.range zs.length).find? (agmosViolated n k zs ws Z) with
    | none => ws
    | some i =>
      let zi := zs.getD i 0
      let wi := ws.getD i 0
      let Zout := (wgOfWeights n (listSet ws i 0)).weightedSpanningTreeCount
      let Zin := Z - Zout
      let t : ℚ := (1 + 1 / (2 * (k : ℚ))) * zi
      let alphaExact : ℚ := (t * (Zout : ℚ)) / ((1 - t) * (Zin : ℚ))
      let alpha : ℚ := max (1 / 2 : ℚ) alphaExact
      let wNewRaw : ℕ := ratCeilNat (alpha * (wi : ℚ))
      let wNew : ℕ := min wi (max 1 wNewRaw)
      listSet ws i wNew

/-- Complete combinatorial algorithm of `[AGMOS10, Section 7]`: outputs rational edge weights
in the layout `edgePairs n`. -/
def agmosSolve (n : ℕ) (z : List ℚ) (k : ℕ) : List ℚ :=
  if n ≤ 1 ∨ k = 0 then []
  else
    let zs := zEntries n z
    let wsFinal := (agmosStep n k zs)^[agmosTau n k zs] (agmosInit n k zs)
    wsFinal.map (Nat.cast : ℕ → ℚ)

/-! ### Basic lemmas on `zEntries`, `agmosBz`, `ratCeilNat`, and non-growth -/

@[simp]
lemma zEntries_length (n : ℕ) (z : List ℚ) :
    (zEntries n z).length = (edgePairs n).length := by
  simp [zEntries]

lemma zEntries_getD (n : ℕ) (z : List ℚ) (i : ℕ) (hi : i < (edgePairs n).length) :
    (zEntries n z).getD i 0 = z.getD i 0 := by
  have hi' : i < (zEntries n z).length := by simp [hi]
  rw [List.getD_eq_getElem _ _ hi']
  simp [zEntries]

lemma edgeVec_zEntries (n : ℕ) (z : List ℚ) :
    edgeVec n (zEntries n z) = edgeVec n z := by
  funext e
  by_cases he : e ∈ completeEdges (Fin n)
  · obtain ⟨j, rfl⟩ := exists_edgeOfIdx_eq he
    rw [edgeVec_edgeOfIdx, edgeVec_edgeOfIdx, zEntries_getD n z j.val j.isLt]
  · have hdiag : e.IsDiag := by
      rw [mem_completeEdges] at he
      exact Classical.not_not.mp he
    rw [edgeVec_of_isDiag _ _ hdiag, edgeVec_of_isDiag _ _ hdiag]

lemma den_size_le_agmosBz {zs : List ℚ} {q : ℚ} (hq : q ∈ zs) :
    q.den.size ≤ agmosBz zs := by
  unfold agmosBz
  exact List.le_sum_of_mem (List.mem_map.mpr ⟨q, hq, rfl⟩)

lemma inv_two_pow_agmosBz_lt {n : ℕ} {z : List ℚ} {j : Fin (edgePairs n).length}
    (hpos : 0 < edgeVec n z (edgeOfIdx n j)) :
    (1 : ℝ) / (2 : ℝ) ^ agmosBz (zEntries n z) < edgeVec n z (edgeOfIdx n j) := by
  rw [edgeVec_edgeOfIdx] at hpos ⊢
  set q : ℚ := z.getD j.val 0
  have hq_pos : (0 : ℚ) < q := by exact_mod_cast hpos
  have hq_mem : q ∈ zEntries n z := by
    have hlt : j.val < (zEntries n z).length := by simp
    have hget : (zEntries n z)[j.val]'hlt = q := by simp [zEntries, q]
    rw [← hget]
    exact List.getElem_mem hlt
  have hsz : q.den.size ≤ agmosBz (zEntries n z) := den_size_le_agmosBz hq_mem
  have hden_lt : q.den < 2 ^ agmosBz (zEntries n z) :=
    (Nat.lt_size_self q.den).trans_le (Nat.pow_le_pow_right (by omega) hsz)
  have hden_ltR : (q.den : ℝ) < (2 : ℝ) ^ agmosBz (zEntries n z) := by exact_mod_cast hden_lt
  have hnum_ge1 : (1 : ℝ) ≤ (q.num : ℝ) := by
    have : (0 : ℤ) < q.num := Rat.num_pos.mpr hq_pos
    exact_mod_cast (show (1 : ℤ) ≤ q.num by omega)
  have hq_eq : (q : ℝ) = (q.num : ℝ) / (q.den : ℝ) := Rat.cast_def q
  rw [hq_eq]
  have hden_pos : (0 : ℝ) < (q.den : ℝ) := by exact_mod_cast q.pos
  have h2_pos : (0 : ℝ) < (2 : ℝ) ^ agmosBz (zEntries n z) := by positivity
  calc (1 : ℝ) / (2 : ℝ) ^ agmosBz (zEntries n z)
      < 1 / (q.den : ℝ) := one_div_lt_one_div_of_lt hden_pos hden_ltR
    _ ≤ (q.num : ℝ) / (q.den : ℝ) := div_le_div_of_nonneg_right hnum_ge1 hden_pos.le

lemma ratCeilNat_bounds {q : ℚ} (hq : 0 ≤ q) :
    (q : ℝ) ≤ (ratCeilNat q : ℝ) ∧ (ratCeilNat q : ℝ) < (q : ℝ) + 1 := by
  unfold ratCeilNat
  have hfl1 : ((-q).floor : ℚ) ≤ -q := Int.floor_le (-q)
  have hfl2 : -q < ((-q).floor : ℚ) + 1 := Int.lt_floor_add_one (-q)
  have hneg_nn : (0 : ℤ) ≤ -((-q).floor) := by
    have : ((-q).floor : ℚ) ≤ 0 := hfl1.trans (by linarith)
    have : (-q).floor ≤ 0 := by exact_mod_cast this
    omega
  have htoNat : ((-((-q).floor)).toNat : ℤ) = -((-q).floor) := Int.toNat_of_nonneg hneg_nn
  have hcast : (((-((-q).floor)).toNat : ℕ) : ℝ) = -(((-q).floor : ℤ) : ℝ) := by
    have h1 : (((-((-q).floor)).toNat : ℕ) : ℝ) = ((-((-q).floor) : ℤ) : ℝ) := by
      exact_mod_cast htoNat
    rw [h1, Int.cast_neg]
  have hfl1R : (((-q).floor : ℤ) : ℝ) ≤ -(q : ℝ) := by exact_mod_cast hfl1
  have hfl2R : -(q : ℝ) < (((-q).floor : ℤ) : ℝ) + 1 := by exact_mod_cast hfl2
  rw [hcast]
  constructor <;> linarith

/-- **Unconditional non-growth of state size**: `agmosStep` never increases the binary encoding
length `encList encNat` of `ws`, even on arbitrary (possibly malformed) inputs. -/
theorem length_encList_agmosStep_le (n k : ℕ) (zs : List ℚ) (ws : List ℕ) :
    (encList encNat (agmosStep n k zs ws)).length ≤ (encList encNat ws).length := by
  unfold agmosStep
  dsimp only
  split_ifs
  · exact le_rfl
  · cases hfind : (List.range zs.length).find? (agmosViolated n k zs ws
        (wgOfWeights n ws).weightedSpanningTreeCount) with
    | none => exact le_rfl
    | some i => exact length_encList_listSet_le ws i _ (Nat.min_le_left _ _)

/-! ### Correctness proof via loop invariant and Lemmas 7.1–7.3 -/

/-- Loop invariant after `t` iterations of `agmosStep` on a valid input. -/
private def AGMOSInv (n k : ℕ) (z : List ℚ) (t : ℕ) (ws : List ℕ) : Prop :=
  let E := posSupportEdges (edgeVec n z)
  let B := agmosB n k (zEntries n z)
  let w := natEdgeVec n ws
  ws.length = (edgePairs n).length ∧
  (∀ j : Fin (edgePairs n).length, edgeOfIdx n j ∉ E → ws.getD j.val 0 = 0) ∧
  (∀ j : Fin (edgePairs n).length, edgeOfIdx n j ∈ E →
    2 ^ (B - t) ≤ ws.getD j.val 0 ∧ ws.getD j.val 0 ≤ 2 ^ B) ∧
  (∀ e ∈ E, w e < (2 : ℝ) ^ B →
    (1 + 1 / (2 * (k : ℝ))) * edgeVec n z e ≤ marginal (lambdaUniform E w) e) ∧
  ((∀ e ∈ E, marginal (lambdaUniform E w) e ≤ (1 + 1 / (k : ℝ)) * edgeVec n z e) ∨
    ∃ cnt : Fin (edgePairs n).length → ℕ,
      (∑ j, cnt j = t) ∧
      (∀ j, edgeOfIdx n j ∉ E → cnt j = 0) ∧
      (∀ j, edgeOfIdx n j ∈ E →
        (ws.getD j.val 0 : ℝ) ≤ (2 : ℝ) ^ B * (1 - 1 / (8 * (k : ℝ))) ^ (cnt j)))

private lemma agmosInv_zero {n k : ℕ} {z : List ℚ} :
    AGMOSInv n k z 0 (agmosInit n k (zEntries n z)) := by
  let E := posSupportEdges (edgeVec n z)
  let B := agmosB n k (zEntries n z)
  have hlen : (agmosInit n k (zEntries n z)).length = (edgePairs n).length := by
    simp [agmosInit]
  have hget : ∀ j : Fin (edgePairs n).length,
      (agmosInit n k (zEntries n z)).getD j.val 0 =
        if 0 < z.getD j.val 0 then 2 ^ B else 0 := by
    intro j
    have hlt : j.val < (agmosInit n k (zEntries n z)).length := by omega
    rw [List.getD_eq_getElem _ _ hlt]
    simp only [agmosInit, List.getElem_map]
    have hgetz : (zEntries n z)[j.val]'(by simp) = z.getD j.val 0 := by simp [zEntries]
    rw [hgetz]
  have hmem_iff : ∀ j : Fin (edgePairs n).length,
      edgeOfIdx n j ∈ E ↔ (0 : ℚ) < z.getD j.val 0 := by
    intro j
    simp only [E, mem_posSupportEdges, edgeVec_edgeOfIdx]
    have hnd : ¬ (edgeOfIdx n j).IsDiag := mem_completeEdges.mp (edgeOfIdx_mem_completeEdges n j)
    constructor
    · intro h; exact_mod_cast h.2
    · intro h; exact ⟨hnd, by exact_mod_cast h⟩
  refine ⟨hlen, ?_, ?_, ?_, Or.inr ⟨fun _ => 0, by simp, fun _ _ => rfl, ?_⟩⟩
  · intro j hnot
    rw [hget j]
    have hle : ¬ (0 : ℚ) < z.getD j.val 0 := mt (hmem_iff j).mpr hnot
    simp only [hle, ↓reduceIte]
  · intro j hmem
    rw [hget j, Nat.sub_zero]
    have hpos : (0 : ℚ) < z.getD j.val 0 := (hmem_iff j).mp hmem
    simp only [hpos, ↓reduceIte, B, le_refl, and_self]
  · intro e he hlt
    exfalso
    obtain ⟨j, rfl⟩ := exists_edgeOfIdx_eq (posSupportEdges_subset_completeEdges _ he)
    rw [natEdgeVec_edgeOfIdx, hget j] at hlt
    have hpos : (0 : ℚ) < z.getD j.val 0 := (hmem_iff j).mp he
    simp only [hpos, ↓reduceIte, Nat.cast_pow, Nat.cast_ofNat] at hlt
    exact lt_irrefl _ hlt
  · intro j hmem
    rw [hget j]
    have hpos : (0 : ℚ) < z.getD j.val 0 := (hmem_iff j).mp hmem
    simp only [hpos, ↓reduceIte, B, pow_zero, mul_one, Nat.cast_pow, Nat.cast_ofNat, le_refl]

private lemma agmosInv_step {n k t : ℕ} {z : List ℚ} {ws : List ℕ}
    (hn : 2 ≤ n) (hk : 1 ≤ k)
    (hpoly : InSpanningTreePolytope (posSupportEdges (edgeVec n z)) (edgeVec n z))
    (ht : t < agmosTau n k (zEntries n z))
    (hinv : AGMOSInv n k z t ws) :
    AGMOSInv n k z (t + 1) (agmosStep n k (zEntries n z) ws) := by
  classical
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  set zs := zEntries n z
  set E := posSupportEdges (edgeVec n z)
  set B := agmosB n k zs
  set w := natEdgeVec n ws
  rcases hinv with ⟨hlen, hzero_idx, hbounds, hmarg_inv, hterm_or_cnt⟩
  have hE_sub : E ⊆ completeEdges (Fin n) := posSupportEdges_subset_completeEdges _
  have hE_noloop : ∀ e ∈ E, ¬ e.IsDiag := fun e he => mem_completeEdges.mp (hE_sub he)
  have hzero_vec : ∀ e ∉ E, w e = 0 := by
    intro e he
    by_cases hc : e ∈ completeEdges (Fin n)
    · obtain ⟨j, rfl⟩ := exists_edgeOfIdx_eq hc
      dsimp only [w]
      rw [natEdgeVec_edgeOfIdx, hzero_idx j he, Nat.cast_zero]
    · have hdiag : e.IsDiag := Classical.not_not.mp (mt mem_completeEdges.mpr hc)
      exact edgeVec_of_isDiag _ _ hdiag
  have hw_pos : ∀ e ∈ E, 0 < w e := by
    intro e he
    obtain ⟨j, rfl⟩ := exists_edgeOfIdx_eq (hE_sub he)
    dsimp only [w]
    rw [natEdgeVec_edgeOfIdx]
    have h1 : 1 ≤ ws.getD j.val 0 := (Nat.one_le_pow _ 2 (by omega)).trans (hbounds j he).1
    exact_mod_cast (show 0 < ws.getD j.val 0 by omega)
  have hne : (spanningTrees E).Nonempty :=
    spanningTrees_nonempty_of_inSpanningTreePolytope hE_noloop hpoly
  -- Relate `Z` and `Zout` to `spanningTrees E` sums.
  set Z := (wgOfWeights n ws).weightedSpanningTreeCount
  have hZ_eq : (Z : ℝ) = ∑ T ∈ spanningTrees E, treeWeight w T :=
    wgOfWeights_spanningTreeCount_eq hlen hE_sub hzero_vec
  have hZ_posR : (0 : ℝ) < (Z : ℝ) := by
    rw [hZ_eq]
    obtain ⟨T₀, hT₀⟩ := hne
    have hT₀sub : T₀ ⊆ E := (by simpa [spanningTrees] using hT₀ : T₀ ⊆ E ∧ IsSpanningTree E T₀).1
    have hpos : 0 < treeWeight w T₀ := prod_pos fun e he => hw_pos e (hT₀sub he)
    have hnn : ∀ T ∈ spanningTrees E, 0 ≤ treeWeight w T := fun T hT => by
      have hsub : T ⊆ E := (by simpa [spanningTrees] using hT : T ⊆ E ∧ IsSpanningTree E T).1
      exact prod_nonneg fun e he => (hw_pos e (hsub he)).le
    exact lt_of_lt_of_le hpos (single_le_sum hnn hT₀)
  have hZ_pos : (0 : ℤ) < Z := by exact_mod_cast hZ_posR
  have hk_ne0 : k ≠ 0 := by omega
  have hnot_guard : ¬ (Z ≤ 0 ∨ k = 0) := by omega
  -- Helper: relate `agmosViolated n k zs ws Z i` to `marginal (lambdaUniform E w) (edgeOfIdx n j)`.
  have hviol_iff : ∀ j : Fin (edgePairs n).length,
      agmosViolated n k zs ws Z j.val = true ↔
        edgeOfIdx n j ∈ E ∧
        (1 + 1 / (k : ℝ)) * edgeVec n z (edgeOfIdx n j) <
          marginal (lambdaUniform E w) (edgeOfIdx n j) := by
    intro j
    unfold agmosViolated
    have hzi_eq : zs.getD j.val 0 = z.getD j.val 0 := zEntries_getD n z j.val j.isLt
    have hmem_iff : edgeOfIdx n j ∈ E ↔ (0 : ℚ) < zs.getD j.val 0 := by
      rw [hzi_eq]
      simp only [E, mem_posSupportEdges, edgeVec_edgeOfIdx]
      have hnd : ¬ (edgeOfIdx n j).IsDiag := mem_completeEdges.mp (edgeOfIdx_mem_completeEdges n j)
      exact ⟨fun h => by exact_mod_cast h.2, fun h => ⟨hnd, by exact_mod_cast h⟩⟩
    by_cases hpos : (0 : ℚ) < zs.getD j.val 0
    · have hjE : edgeOfIdx n j ∈ E := hmem_iff.mpr hpos
      simp only [hpos, ↓reduceIte, decide_eq_true_eq, hjE, true_and]
      have hZout_eq : ((wgOfWeights n (listSet ws j.val 0)).weightedSpanningTreeCount : ℝ) =
          ∑ T ∈ spanningTrees E, if edgeOfIdx n j ∉ T then treeWeight w T else 0 :=
        wgOfWeights_delete_eq hlen hE_sub hzero_vec j
      have hZin_eq : ((Z - (wgOfWeights n (listSet ws j.val 0)).weightedSpanningTreeCount : ℤ) : ℝ) =
          ∑ T ∈ spanningTrees E, if edgeOfIdx n j ∈ T then treeWeight w T else 0 := by
        rw [Int.cast_sub, hZ_eq, hZout_eq]
        have hsplit : ∑ T ∈ spanningTrees E, treeWeight w T =
            (∑ T ∈ spanningTrees E, if edgeOfIdx n j ∈ T then treeWeight w T else 0) +
            (∑ T ∈ spanningTrees E, if edgeOfIdx n j ∉ T then treeWeight w T else 0) := by
          rw [← sum_add_distrib]
          exact sum_congr rfl fun T _ => by by_cases h : edgeOfIdx n j ∈ T <;> simp [h]
        linarith
      have hmarg_eq : marginal (lambdaUniform E w) (edgeOfIdx n j) =
          ((Z - (wgOfWeights n (listSet ws j.val 0)).weightedSpanningTreeCount : ℤ) : ℝ) / (Z : ℝ) := by
        rw [marginal, prob_lambdaUniform_eq, ← hZ_eq, ← hZin_eq]
      rw [hmarg_eq, edgeVec_edgeOfIdx, ← hzi_eq]
      have hcast_lhs : (((1 + 1 / (k : ℚ)) * zs.getD j.val 0 : ℚ) : ℝ) =
          (1 + 1 / (k : ℝ)) * (zs.getD j.val 0 : ℝ) := by push_cast; ring
      have hcast_rhs : ((((Z - (wgOfWeights n (listSet ws j.val 0)).weightedSpanningTreeCount : ℤ) : ℚ) /
          (Z : ℚ) : ℚ) : ℝ) =
          ((Z - (wgOfWeights n (listSet ws j.val 0)).weightedSpanningTreeCount : ℤ) : ℝ) / (Z : ℝ) := by
        push_cast; rfl
      rw [← hcast_lhs, ← hcast_rhs]
      exact Rat.cast_lt.symm
    · have hnotE : edgeOfIdx n j ∉ E := mt hmem_iff.mp hpos
      simp only [hpos, ↓reduceIte, Bool.false_eq_true, hnotE, false_and]
  -- Split on `find?`.
  unfold agmosStep
  dsimp only
  split_ifs with hguard
  · exact absurd hguard hnot_guard
  cases hfind : (List.range zs.length).find? (agmosViolated n k zs ws Z) with
  | none =>
    -- No violated edge: `ws` is unchanged and satisfies the termination condition!
    have hall_le : ∀ e ∈ E, marginal (lambdaUniform E w) e ≤ (1 + 1 / (k : ℝ)) * edgeVec n z e := by
      intro e he
      obtain ⟨j, rfl⟩ := exists_edgeOfIdx_eq (hE_sub he)
      have hj_mem : j.val ∈ List.range zs.length := List.mem_range.mpr (by simp [zs])
      have hfalse : agmosViolated n k zs ws Z j.val = false :=
        List.find?_eq_none.mp hfind j.val hj_mem |> Bool.eq_false_iff.mpr
      by_contra hgt
      push Not at hgt
      have htrue := (hviol_iff j).mpr ⟨he, hgt⟩
      rw [hfalse] at htrue
      exact Bool.false_ne_true htrue
    refine ⟨hlen, hzero_idx, fun j hj => ⟨?_, (hbounds j hj).2⟩, hmarg_inv, Or.inl hall_le⟩
    exact (Nat.pow_le_pow_right (by omega) (by omega)).trans (hbounds j hj).1
  | some i =>
    have hi_mem : i ∈ List.range zs.length := List.mem_of_find?_eq_some hfind
    have hi_lt : i < (edgePairs n).length := by simpa [zs] using List.mem_range.mp hi_mem
    have hi_viol : agmosViolated n k zs ws Z i = true := List.find?_some hfind
    let j₀ : Fin (edgePairs n).length := ⟨i, hi_lt⟩
    obtain ⟨hj₀E, hj₀_gt⟩ := (hviol_iff j₀).mp hi_viol
    -- Since a violated edge exists, `hterm_or_cnt` MUST be the `cnt` branch!
    have hcnt_ex : ∃ cnt : Fin (edgePairs n).length → ℕ,
        (∑ j, cnt j = t) ∧ (∀ j, edgeOfIdx n j ∉ E → cnt j = 0) ∧
        (∀ j, edgeOfIdx n j ∈ E →
          (ws.getD j.val 0 : ℝ) ≤ (2 : ℝ) ^ B * (1 - 1 / (8 * (k : ℝ))) ^ (cnt j)) := by
      rcases hterm_or_cnt with hall | hcnt
      · exfalso; linarith [hall (edgeOfIdx n j₀) hj₀E]
      · exact hcnt
    obtain ⟨cnt, hcnt_sum, hcnt_zero, hcnt_bound⟩ := hcnt_ex
    -- Compute `Zout`, `Zin`, `t_target`, `alphaExact`, `alpha`, `wNewRaw`, `wNew`.
    set e₀ := edgeOfIdx n j₀
    set zi := zs.getD i 0
    set wi := ws.getD i 0
    set Zout := (wgOfWeights n (listSet ws i 0)).weightedSpanningTreeCount
    set Zin := Z - Zout
    set tQ : ℚ := (1 + 1 / (2 * (k : ℚ))) * zi
    set alphaExact : ℚ := (tQ * (Zout : ℚ)) / ((1 - tQ) * (Zin : ℚ))
    set alpha : ℚ := max (1 / 2 : ℚ) alphaExact
    set wNewRaw : ℕ := ratCeilNat (alpha * (wi : ℚ))
    set wNew : ℕ := min wi (max 1 wNewRaw)
    have hzi_eq_real : (zi : ℝ) = edgeVec n z e₀ := by
      rw [edgeVec_edgeOfIdx]
      change (zs.getD j₀.val 0 : ℝ) = (z.getD j₀.val 0 : ℝ)
      rw [zEntries_getD n z j₀.val j₀.isLt]
    have hze₀_pos : 0 < edgeVec n z e₀ := (mem_posSupportEdges.mp hj₀E).2
    have hε_pos : (0 : ℝ) < 1 / (k : ℝ) := by positivity
    have hε_le1 : 1 / (k : ℝ) ≤ 1 := by
      rw [div_le_one (by positivity)]; exact_mod_cast hk
    have hZout_eq : (Zout : ℝ) = ∑ T ∈ spanningTrees E, if e₀ ∉ T then treeWeight w T else 0 :=
      wgOfWeights_delete_eq hlen hE_sub hzero_vec j₀
    have hZin_eq : (Zin : ℝ) = ∑ T ∈ spanningTrees E, if e₀ ∈ T then treeWeight w T else 0 := by
      change ((Z - Zout : ℤ) : ℝ) = _
      rw [Int.cast_sub, hZ_eq, hZout_eq]
      have hsplit : ∑ T ∈ spanningTrees E, treeWeight w T =
          (∑ T ∈ spanningTrees E, if e₀ ∈ T then treeWeight w T else 0) +
          (∑ T ∈ spanningTrees E, if e₀ ∉ T then treeWeight w T else 0) := by
        rw [← sum_add_distrib]
        exact sum_congr rfl fun T _ => by by_cases h : e₀ ∈ T <;> simp [h]
      linarith
    have hnot_br := agmos_not_bridge hE_noloop hpoly hw_pos hj₀E hze₀_pos hε_pos hj₀_gt
    have hZin_posR : (0 : ℝ) < (Zin : ℝ) := hZin_eq.symm ▸ hnot_br.1
    have hZout_posR : (0 : ℝ) < (Zout : ℝ) := hZout_eq.symm ▸ hnot_br.2
    have hZtot_eq : (Zin : ℝ) + (Zout : ℝ) = ∑ T ∈ spanningTrees E, treeWeight w T := by
      rw [← hZ_eq]; change ((Z - Zout : ℤ) : ℝ) + (Zout : ℝ) = (Z : ℝ); push_cast; ring
    have hgt_div : (1 + 1 / (k : ℝ)) * edgeVec n z e₀ < (Zin : ℝ) / ((Zin : ℝ) + (Zout : ℝ)) := by
      rw [hZtot_eq, hZin_eq, ← prob_lambdaUniform_eq]
      exact hj₀_gt
    have hshrink := agmos_lemma_7_1_shrink hZin_posR hZout_posR hε_pos hε_le1 hze₀_pos hgt_div
    have htQ_cast : (tQ : ℝ) = (1 + (1 / (k : ℝ)) / 2) * edgeVec n z e₀ := by
      dsimp only [tQ]; rw [← hzi_eq_real]; push_cast; ring
    have hαExact_cast : (alphaExact : ℝ) =
        ((1 + (1 / (k : ℝ)) / 2) * edgeVec n z e₀) * (Zout : ℝ) /
          ((1 - (1 + (1 / (k : ℝ)) / 2) * edgeVec n z e₀) * (Zin : ℝ)) := by
      dsimp only [alphaExact]; push_cast; rw [htQ_cast]
    have hαExact_le : (alphaExact : ℝ) ≤ 1 - 1 / (4 * (k : ℝ)) := by
      rw [hαExact_cast]
      have h := hshrink.2
      have heq : 1 - 1 / (k : ℝ) / 4 = 1 - 1 / (4 * (k : ℝ)) := by ring
      linarith
    have hα_cast : (alpha : ℝ) = max (1 / 2 : ℝ) (alphaExact : ℝ) := by
      dsimp only [alpha]; push_cast; rfl
    have hα_ge_half : (1 / 2 : ℝ) ≤ (alpha : ℝ) := by rw [hα_cast]; exact le_max_left _ _
    have hα_ge_exact : (alphaExact : ℝ) ≤ (alpha : ℝ) := by rw [hα_cast]; exact le_max_right _ _
    have hα_le : (alpha : ℝ) ≤ 1 - 1 / (4 * (k : ℝ)) := by
      rw [hα_cast]
      refine max_le ?_ hαExact_le
      have hkR : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      have : 1 / (4 * (k : ℝ)) ≤ 1 / 4 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
      linarith
    -- Show `wi ≥ 2^(B - t) ≥ 2^(k + 4) ≥ 16 * k > 8 * k`.
    have hwi_ge_pow : 2 ^ (B - t) ≤ wi := (hbounds j₀ hj₀E).1
    have hwi_le_pow : wi ≤ 2 ^ B := (hbounds j₀ hj₀E).2
    have hBt_ge : k + 4 ≤ B - t := by
      dsimp only [B, agmosB]
      omega
    have hwi_ge_8k : 8 * k ≤ wi := by
      have h1 : 2 ^ (k + 4) ≤ 2 ^ (B - t) := Nat.pow_le_pow_right (by omega) hBt_ge
      have h2 : k < 2 ^ k := Nat.lt_two_pow_self
      have h3 : 2 ^ (k + 4) = 16 * 2 ^ k := by rw [pow_add]; ring
      omega
    have hwi_pos : 0 < wi := by omega
    have hwi_posR : (0 : ℝ) < (wi : ℝ) := by exact_mod_cast hwi_pos
    have hwi_ge_8kR : (8 * (k : ℝ)) ≤ (wi : ℝ) := by exact_mod_cast hwi_ge_8k
    -- Bound `wNewRaw`: `wi / 2 ≤ wNewRaw ≤ (1 - 1/(8k)) * wi < wi`, hence `wNew = wNewRaw`.
    have hαwi_nn : (0 : ℚ) ≤ alpha * (wi : ℚ) := by
      have h1 : (0 : ℚ) ≤ alpha := le_trans (by norm_num) (le_max_left _ _)
      exact mul_nonneg h1 (Nat.cast_nonneg wi)
    obtain ⟨hceil_ge, hceil_lt⟩ := ratCeilNat_bounds hαwi_nn
    have hαwi_cast : ((alpha * (wi : ℚ) : ℚ) : ℝ) = (alpha : ℝ) * (wi : ℝ) := by push_cast; rfl
    rw [hαwi_cast] at hceil_ge hceil_lt
    have hwNewRaw_ge_half : (wi : ℝ) / 2 ≤ (wNewRaw : ℝ) := by nlinarith
    have hwNewRaw_le_shrink : (wNewRaw : ℝ) ≤ (1 - 1 / (8 * (k : ℝ))) * (wi : ℝ) := by
      have h1_le : (1 : ℝ) ≤ (1 / (8 * (k : ℝ))) * (wi : ℝ) := by
        rw [one_div_mul_eq_div, one_le_div (by positivity)]
        exact hwi_ge_8kR
      have h2 : (alpha : ℝ) * (wi : ℝ) ≤ (1 - 1 / (4 * (k : ℝ))) * (wi : ℝ) :=
        mul_le_mul_of_nonneg_right hα_le hwi_posR.le
      have h3 : (1 - 1 / (4 * (k : ℝ))) * (wi : ℝ) + (1 / (8 * (k : ℝ))) * (wi : ℝ) =
          (1 - 1 / (8 * (k : ℝ))) * (wi : ℝ) := by ring
      linarith
    have hwNewRaw_lt_wi : wNewRaw < wi := by
      have hltR : (wNewRaw : ℝ) < (wi : ℝ) := by
        have : (0 : ℝ) < (1 / (8 * (k : ℝ))) * (wi : ℝ) := by positivity
        linarith
      exact_mod_cast hltR
    have hwNewRaw_ge_pow : 2 ^ (B - (t + 1)) ≤ wNewRaw := by
      have hpow_eq : (2 : ℝ) ^ (B - t) = 2 * (2 : ℝ) ^ (B - (t + 1)) := by
        have hsub : B - t = (B - (t + 1)) + 1 := by omega
        rw [hsub, pow_succ]; ring
      have hwi_geR : (2 : ℝ) ^ (B - t) ≤ (wi : ℝ) := by exact_mod_cast hwi_ge_pow
      have hgeR : (2 : ℝ) ^ (B - (t + 1)) ≤ (wNewRaw : ℝ) := by linarith
      exact_mod_cast hgeR
    have hwNewRaw_ge1 : 1 ≤ wNewRaw :=
      (Nat.one_le_pow _ 2 (by omega)).trans hwNewRaw_ge_pow
    have hwNew_eq : wNew = wNewRaw := by
      dsimp only [wNew]
      rw [Nat.max_eq_right hwNewRaw_ge1, Nat.min_eq_right hwNewRaw_lt_wi.le]
    -- Show `natEdgeVec n (listSet ws i wNew) = Function.update w e₀ (α' * w e₀)` with `α' = wNew / wi`.
    set ws' := listSet ws i wNew
    set w' := natEdgeVec n ws'
    set α' : ℝ := (wNew : ℝ) / (wi : ℝ)
    have hα'_pos : 0 < α' := by
      have : (0 : ℝ) < (wNew : ℝ) := by rw [hwNew_eq]; exact_mod_cast (show 0 < wNewRaw by omega)
      positivity
    have hα'_le1 : α' ≤ 1 := by
      dsimp only [α']
      rw [div_le_one hwi_posR, hwNew_eq]
      exact_mod_cast hwNewRaw_lt_wi.le
    have hα'_ge_exact : (alphaExact : ℝ) ≤ α' := by
      dsimp only [α']
      rw [le_div_iff₀ hwi_posR, hwNew_eq]
      exact le_trans (mul_le_mul_of_nonneg_right hα_ge_exact hwi_posR.le) hceil_ge
    have hw'_eq : w' = Function.update w e₀ (α' * w e₀) := by
      have h1 := natEdgeVec_listSet hlen j₀ wNew
      have hwe₀ : w e₀ = (wi : ℝ) := natEdgeVec_edgeOfIdx n ws j₀
      have hmul : α' * w e₀ = (wNew : ℝ) := by
        rw [hwe₀]; dsimp only [α']; exact div_mul_cancel₀ _ hwi_posR.ne'
      rw [hmul]
      exact h1
    -- Verify all 5 parts of `AGMOSInv n k z (t + 1) ws'`.
    change AGMOSInv n k z (t + 1) ws'
    refine ⟨by simp only [ws', listSet_length, hlen], ?_, ?_, ?_, Or.inr ?_⟩
    · intro j hjnot
      dsimp only [ws']
      rw [listSet_getD ws i wNew j.val (by omega)]
      have hj_ne : j.val ≠ i := fun h => hjnot (by
        have heq : j = j₀ := Fin.ext h
        rwa [heq])
      simp only [hj_ne, ↓reduceIte]
      exact hzero_idx j hjnot
    · intro j hjE
      dsimp only [ws']
      rw [listSet_getD ws i wNew j.val (by omega)]
      by_cases hji : j.val = i
      · simp only [hji, ↓reduceIte, hwNew_eq]
        exact ⟨hwNewRaw_ge_pow, hwNewRaw_lt_wi.le.trans hwi_le_pow⟩
      · simp only [hji, ↓reduceIte]
        exact ⟨(Nat.pow_le_pow_right (by omega) (by omega)).trans (hbounds j hjE).1,
          (hbounds j hjE).2⟩
    · intro e he hlt
      change (1 + 1 / (2 * (k : ℝ))) * edgeVec n z e ≤ marginal (lambdaUniform E w') e
      change w' e < (2 : ℝ) ^ B at hlt
      by_cases hee₀ : e = e₀
      · subst hee₀
        rw [hw'_eq, (agmos_lemma_7_1_self E w e₀ α').2]
        rw [← hZin_eq, ← hZout_eq]
        have ht_pos : 0 < (1 + (1 / (k : ℝ)) / 2) * edgeVec n z e₀ := by positivity
        have hres := agmos_lemma_7_1_target (α := α') hZin_posR hZout_posR ht_pos hshrink.1
          (by rw [← hαExact_cast]; exact hα'_ge_exact)
        have heq : (1 + 1 / (2 * (k : ℝ))) * edgeVec n z e₀ =
            (1 + (1 / (k : ℝ)) / 2) * edgeVec n z e₀ := by ring
        linarith
      · -- For `e ≠ e₀`, `w' e = w e < 2^B`, and Lemma 7.1(1) gives `marginal w' e ≥ marginal w e`.
        have hwe_eq : w' e = w e := by rw [hw'_eq, Function.update_of_ne hee₀]
        rw [hwe_eq] at hlt
        have hprev := hmarg_inv e he hlt
        have hmono := agmos_lemma_7_1_other hE_noloop hne hw_pos hee₀ hα'_pos hα'_le1
        rw [hw'_eq]
        exact hprev.trans hmono
    · -- Update `cnt` at `j₀` by `+ 1`.
      refine ⟨Function.update cnt j₀ (cnt j₀ + 1), ?_, ?_, ?_⟩
      · have hsum_upd : ∑ j, Function.update cnt j₀ (cnt j₀ + 1) j = (∑ j, cnt j) + 1 := by
          rw [sum_update_of_mem (mem_univ j₀), sdiff_singleton_eq_erase]
          have hsplit := add_sum_erase univ cnt (mem_univ j₀)
          omega
        omega
      · intro j hjnot
        have hj_ne : j ≠ j₀ := fun h => hjnot (h ▸ hj₀E)
        rw [Function.update_of_ne hj_ne]
        exact hcnt_zero j hjnot
      · intro j hjE
        dsimp only [ws']
        rw [listSet_getD ws i wNew j.val (by omega)]
        by_cases hji : j = j₀
        · subst hji
          have hj₀_val : j₀.val = i := rfl
          simp only [hj₀_val, ↓reduceIte, Function.update_self, hwNew_eq, pow_succ]
          have hprev := hcnt_bound j₀ hjE
          have h18_nn : (0 : ℝ) ≤ 1 - 1 / (8 * (k : ℝ)) := by
            have hkR : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
            have : 1 / (8 * (k : ℝ)) ≤ 1 / 8 := by
              rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
            linarith
          change (wNewRaw : ℝ) ≤ (2 : ℝ) ^ B * ((1 - 1 / (8 * (k : ℝ))) ^ cnt j₀ * (1 - 1 / (8 * (k : ℝ))))
          calc (wNewRaw : ℝ) ≤ (1 - 1 / (8 * (k : ℝ))) * (wi : ℝ) := hwNewRaw_le_shrink
            _ ≤ (1 - 1 / (8 * (k : ℝ))) *
                ((2 : ℝ) ^ B * (1 - 1 / (8 * (k : ℝ))) ^ cnt j₀) :=
                mul_le_mul_of_nonneg_left hprev h18_nn
            _ = (2 : ℝ) ^ B * ((1 - 1 / (8 * (k : ℝ))) ^ cnt j₀ * (1 - 1 / (8 * (k : ℝ)))) := by
                ring
        · have hval_ne : j.val ≠ i := fun h => hji (Fin.ext h)
          simp only [hval_ne, ↓reduceIte, Function.update_of_ne hji]
          exact hcnt_bound j hjE

/-- **Correctness of `agmosSolve`** (`[AGMOS10, Theorem 5.2]` and Section 7):
for every `n`, `z : List ℚ`, and `k ≥ 1`, if `edgeVec n z` lies in the spanning tree polytope
of `E = posSupportEdges (edgeVec n z)`, then `lam := edgeVec n (agmosSolve n z k)` is positive on
`E`, zero outside `E`, and satisfies `P_{μ_λ}[e ∈ T] ≤ (1 + 1 / k) z_e` for every `e ∈ E`. -/
theorem agmosSolve_spec (n : ℕ) (z : List ℚ) (k : ℕ) (hk : 1 ≤ k)
    (hpoly : InSpanningTreePolytope (posSupportEdges (edgeVec n z)) (edgeVec n z)) :
    let E := posSupportEdges (edgeVec n z)
    let lam := edgeVec n (agmosSolve n z k)
    (∀ e ∈ E, 0 < lam e) ∧
    (∀ e ∉ E, lam e = 0) ∧
    (∀ e ∈ E, marginal (lambdaUniform E lam) e ≤ (1 + 1 / (k : ℝ)) * edgeVec n z e) := by
  classical
  intro E lam
  by_cases hn1 : n ≤ 1
  · -- Handle `n = 0` (vacuous) and `n = 1` (`E = ∅`).
    have hE_empty : E = ∅ := by
      ext e
      simp only [E, mem_posSupportEdges, notMem_empty, iff_false, not_and]
      intro hnd
      exfalso
      induction e using Sym2.ind with
      | _ u v =>
        rw [Sym2.mk_isDiag_iff] at hnd
        exact hnd (Fin.ext (by omega))
    have hlam_zero : ∀ e, lam e = 0 := by
      intro e
      have hsolve : agmosSolve n z k = [] := by simp [agmosSolve, hn1]
      dsimp only [lam]; rw [hsolve]
      induction e using Sym2.ind with
      | _ u v => simp [edgeVec_mk, edgeEntry]
    refine ⟨fun e he => by simp [hE_empty] at he, fun e _ => hlam_zero e,
      fun e he => by simp [hE_empty] at he⟩
  · have hn2 : 2 ≤ n := by omega
    have hk0 : k ≠ 0 := by omega
    set zs := zEntries n z
    set τ := agmosTau n k zs
    set B := agmosB n k zs
    set wsFinal := (agmosStep n k zs)^[τ] (agmosInit n k zs)
    have hsolve : agmosSolve n z k = wsFinal.map (Nat.cast : ℕ → ℚ) := by
      unfold agmosSolve
      have hcond : ¬ (n ≤ 1 ∨ k = 0) := by omega
      simp only [hcond, ↓reduceIte]
      rfl
    have hlam_eq : lam = natEdgeVec n wsFinal := by
      dsimp only [lam, natEdgeVec]; rw [hsolve]
    -- Run the loop invariant for `t = 0, …, τ`.
    have hinv_all : ∀ t ≤ τ, AGMOSInv n k z t ((agmosStep n k zs)^[t] (agmosInit n k zs)) := by
      intro t ht
      induction t with
      | zero => exact agmosInv_zero
      | succ t ih =>
        rw [Function.iterate_succ_apply']
        exact agmosInv_step hn2 hk hpoly (by change t < τ; omega) (ih (by omega))
    rcases hinv_all τ le_rfl with ⟨hlen, hzero_idx, hbounds, hmarg_inv, hterm_or_cnt⟩
    have hE_sub : E ⊆ completeEdges (Fin n) := posSupportEdges_subset_completeEdges _
    have hE_noloop : ∀ e ∈ E, ¬ e.IsDiag := fun e he => mem_completeEdges.mp (hE_sub he)
    have hpos : ∀ e ∈ E, 0 < lam e := by
      intro e he
      rw [hlam_eq]
      obtain ⟨j, rfl⟩ := exists_edgeOfIdx_eq (hE_sub he)
      rw [natEdgeVec_edgeOfIdx]
      have h1 : 1 ≤ wsFinal.getD j.val 0 :=
        (Nat.one_le_pow _ 2 (by omega)).trans (hbounds j he).1
      exact_mod_cast (show 0 < wsFinal.getD j.val 0 by omega)
    have hzero : ∀ e ∉ E, lam e = 0 := by
      intro e he
      rw [hlam_eq]
      by_cases hc : e ∈ completeEdges (Fin n)
      · obtain ⟨j, rfl⟩ := exists_edgeOfIdx_eq hc
        rw [natEdgeVec_edgeOfIdx, hzero_idx j he, Nat.cast_zero]
      · have hdiag : e.IsDiag := Classical.not_not.mp (mt mem_completeEdges.mpr hc)
        exact edgeVec_of_isDiag _ _ hdiag
    refine ⟨hpos, hzero, ?_⟩
    rcases hterm_or_cnt with hall | ⟨cnt, hcnt_sum, hcnt_zero, hcnt_bound⟩
    · rwa [hlam_eq]
    · -- Contradiction via pigeonhole, Bernoulli shrink, and `agmos_lemma_7_3_gap_contradiction`!
      exfalso
      set M := agmosM n
      set D := agmosD n k zs
      have hM_pos : 1 ≤ M := by
        dsimp only [M, agmosM]
        rw [length_edgePairs]
        have : 2 ≤ n * (n - 1) := by
          have h1 : 1 ≤ n - 1 := by omega
          exact le_trans (by omega) (Nat.mul_le_mul hn2 h1)
        omega
      -- Pigeonhole: some `jStar` has `cnt jStar ≥ 8 * k * (M * D + 1)`.
      have hex_j : ∃ jStar : Fin (edgePairs n).length, 8 * k * (M * D + 1) ≤ cnt jStar := by
        by_contra hall
        push Not at hall
        have hsum_lt : ∑ j : Fin (edgePairs n).length, cnt j <
            ∑ _j : Fin (edgePairs n).length, (8 * k * (M * D + 1)) := by
          have hne_fin : (univ : Finset (Fin (edgePairs n).length)).Nonempty :=
            ⟨⟨0, by dsimp only [M, agmosM] at hM_pos; omega⟩, mem_univ _⟩
          exact sum_lt_sum_of_nonempty hne_fin fun j _ => hall j
        simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at hsum_lt
        have hτ_eq : τ = M * (8 * k * (M * D + 1)) := by dsimp only [τ, agmosTau, M, D]; ring
        change ∑ j, cnt j < M * (8 * k * (M * D + 1)) at hsum_lt
        omega
      obtain ⟨jStar, hjStar_cnt⟩ := hex_j
      have hjStar_pos : 0 < cnt jStar := by
        have : 0 < 8 * k * (M * D + 1) := Nat.mul_pos (by omega) (Nat.succ_pos _)
        omega
      have hjStarE : edgeOfIdx n jStar ∈ E := by
        by_contra hnot
        have := hcnt_zero jStar hnot
        omega
      -- Bernoulli shrink bound on `natEdgeVec n wsFinal (edgeOfIdx n jStar)`.
      have h18_nn : (0 : ℝ) ≤ 1 - 1 / (8 * (k : ℝ)) := by
        have hkR : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
        have : 1 / (8 * (k : ℝ)) ≤ 1 / 8 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
        linarith
      have h18_le1 : 1 - 1 / (8 * (k : ℝ)) ≤ 1 := by
        have : (0 : ℝ) < 1 / (8 * (k : ℝ)) := by positivity
        linarith
      have hdrop_pow : (1 - 1 / (8 * (k : ℝ))) ^ cnt jStar ≤ (1 / 2 : ℝ) ^ (M * D + 1) := by
        calc (1 - 1 / (8 * (k : ℝ))) ^ cnt jStar
            ≤ (1 - 1 / (8 * (k : ℝ))) ^ (8 * k * (M * D + 1)) :=
              pow_le_pow_of_le_one h18_nn h18_le1 hjStar_cnt
          _ = ((1 - 1 / (8 * (k : ℝ))) ^ (8 * k)) ^ (M * D + 1) := pow_mul _ _ _
          _ ≤ (1 / 2 : ℝ) ^ (M * D + 1) :=
              pow_le_pow_left₀ (pow_nonneg h18_nn _) (bernoulli_shrink hk) _
      have hE_le_M : E.card ≤ M := by
        dsimp only [M, agmosM]
        have h1 : E.card ≤ (completeEdges (Fin n)).card := card_le_card hE_sub
        have h2 : (completeEdges (Fin n)).card = (edgePairs n).length := by
          rw [← Fintype.card_fin (edgePairs n).length]
          symm
          refine Finset.card_bij (fun (j : Fin (edgePairs n).length) _ => edgeOfIdx n j)
            (fun j _ => edgeOfIdx_mem_completeEdges n j)
            (fun j₁ _ j₂ _ h => edgeOfIdx_injective n h)
            (fun e he => by obtain ⟨j, rfl⟩ := exists_edgeOfIdx_eq he; exact ⟨j, mem_univ j, rfl⟩)
        omega
      have hdrop_eStar : natEdgeVec n wsFinal (edgeOfIdx n jStar) <
          (2 : ℝ) ^ B / ((2 : ℝ) ^ D) ^ E.card := by
        rw [natEdgeVec_edgeOfIdx]
        have h1 := (hcnt_bound jStar hjStarE).trans
          (mul_le_mul_of_nonneg_left hdrop_pow (by positivity))
        have h2 : (2 : ℝ) ^ B * (1 / 2 : ℝ) ^ (M * D + 1) < (2 : ℝ) ^ B / ((2 : ℝ) ^ D) ^ E.card := by
          rw [one_div, inv_pow, ← div_eq_mul_inv, ← pow_mul]
          refine div_lt_div_of_pos_left (by positivity) (by positivity) ?_
          have hexp : D * E.card < M * D + 1 := by
            have : D * E.card ≤ D * M := Nat.mul_le_mul_left D hE_le_M
            have : D * M = M * D := Nat.mul_comm D M
            omega
          exact pow_lt_pow_right₀ (by norm_num : (1 : ℝ) < 2) hexp
        exact lt_of_le_of_lt h1 h2
      -- Apply `agmos_lemma_7_3_gap_contradiction`.
      have hR1 : (1 : ℝ) < (2 : ℝ) ^ D := by
        have hD1 : 1 ≤ D := by dsimp only [D, agmosD]; omega
        calc (1 : ℝ) < 2 := by norm_num
          _ = (2 : ℝ) ^ 1 := by norm_num
          _ ≤ (2 : ℝ) ^ D := pow_le_pow_right₀ (by norm_num) hD1
      have hRgap : (2 : ℝ) ^ E.card / (2 : ℝ) ^ D <
          (1 / (k : ℝ) / 2) * ((1 : ℝ) / (2 : ℝ) ^ agmosBz zs) := by
        have hk_lt_pow : (2 : ℝ) * (k : ℝ) < (2 : ℝ) ^ (k + 2) := by
          have hk_lt : k < 2 ^ k := Nat.lt_two_pow_self
          have h1 : 2 * k < 2 ^ (k + 2) := by
            have : 2 ^ (k + 2) = 4 * 2 ^ k := by rw [pow_add]; ring
            omega
          exact_mod_cast h1
        have h2E_le : (2 : ℝ) ^ E.card ≤ (2 : ℝ) ^ M :=
          pow_le_pow_right₀ (by norm_num) hE_le_M
        have hD_split : (2 : ℝ) ^ D = (2 : ℝ) ^ M * (2 : ℝ) ^ agmosBz zs * (2 : ℝ) ^ (k + 2) := by
          dsimp only [D, agmosD, M]
          rw [← pow_add, ← pow_add, Nat.add_assoc]
        rw [hD_split]
        have h1 : (2 : ℝ) ^ E.card / ((2 : ℝ) ^ M * (2 : ℝ) ^ agmosBz zs * (2 : ℝ) ^ (k + 2)) ≤
            1 / ((2 : ℝ) ^ agmosBz zs * (2 : ℝ) ^ (k + 2)) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith [show (0 : ℝ) < (2 : ℝ) ^ agmosBz zs * (2 : ℝ) ^ (k + 2) by positivity]
        have h2 : 1 / ((2 : ℝ) ^ agmosBz zs * (2 : ℝ) ^ (k + 2)) <
            (1 / (k : ℝ) / 2) * ((1 : ℝ) / (2 : ℝ) ^ agmosBz zs) := by
          have heq : (1 / (k : ℝ) / 2) * ((1 : ℝ) / (2 : ℝ) ^ agmosBz zs) =
              1 / ((2 : ℝ) ^ agmosBz zs * (2 * (k : ℝ))) := by
            field_simp [show (k : ℝ) ≠ 0 by positivity, show (2 : ℝ) ^ agmosBz zs ≠ 0 by positivity]
          rw [heq]
          refine one_div_lt_one_div_of_lt (by positivity) ?_
          exact mul_lt_mul_of_pos_left hk_lt_pow (by positivity)
        exact lt_of_le_of_lt h1 h2
      have hw_le_W0 : ∀ e ∈ E, natEdgeVec n wsFinal e ≤ (2 : ℝ) ^ B := by
        intro e he
        obtain ⟨j, rfl⟩ := exists_edgeOfIdx_eq (hE_sub he)
        rw [natEdgeVec_edgeOfIdx]
        exact_mod_cast (hbounds j he).2
      have hzmin_le : ∀ e ∈ E, (1 : ℝ) / (2 : ℝ) ^ agmosBz zs ≤ edgeVec n z e := by
        intro e he
        obtain ⟨j, rfl⟩ := exists_edgeOfIdx_eq (hE_sub he)
        exact (inv_two_pow_agmosBz_lt (mem_posSupportEdges.mp he).2).le
      have hmarg_inv' : ∀ e ∈ E, natEdgeVec n wsFinal e < (2 : ℝ) ^ B →
          (1 + (1 / (k : ℝ)) / 2) * edgeVec n z e ≤ marginal (lambdaUniform E (natEdgeVec n wsFinal)) e := by
        intro e he hlt
        have h := hmarg_inv e he hlt
        have heq : (1 + (1 / (k : ℝ)) / 2) * edgeVec n z e =
            (1 + 1 / (2 * (k : ℝ))) * edgeVec n z e := by ring
        linarith
      exact agmos_lemma_7_3_gap_contradiction
        (by simpa using hn2) hE_noloop hpoly hzmin_le (by positivity : (0 : ℝ) < 1 / (k : ℝ))
        (by positivity) hR1 hRgap
        (fun e he => hlam_eq ▸ hpos e he) hw_le_W0 hmarg_inv'
        ⟨edgeOfIdx n jStar, hjStarE, hdrop_eStar⟩

end MetricTSP
