module

public import MetricTSP.Algorithm.Edges
public import MetricTSP.Algorithm.HeldKarpLP
public import MetricTSP.Algorithm.Matching
public import MetricTSP.Tour.SplitTour
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# List-level helpers and parameter choices for Algorithm 1

This file defines the list-level data transformations and parameter choices used to assemble
Algorithm 1 as a single function `List ℕ × List Bool → List ℕ`, and proves their mathematical
correctness:

* `algK`, `algT`, `algQ`: the random-bit exponent `k = 7`, per-edge bit precision
  `t(n) = 2 * n + 200`, and inverse accuracy `Q(n) = 10 ^ 36 * n`, together with the arithmetic
  bounds ensuring `m * t(n) ≤ n ^ k` and total-variation / marginal errors within the budget of
  `expected_tour_cost_le_final` for all `n ≥ 3`.
* `splitVecList`: list form of `splitVec` in layout `edgePairs (n + 1)` (`edgeVec_splitVecList`).
* `splitInstanceList`: list form of `splitDist` in `instanceList` layout
  (`splitInstanceList_instanceList`).
* `hasUndirectedEdge`, `canonEdges`, `degreeInPairs`, `oddVerticesList`: deduplicated canonical
  edge list (`u < v < n`) and odd-degree vertex list of a list of vertex pairs, matching
  `matchingEdges` and `oddVertices` (`canonEdges_valid`, `matchingEdges_canonEdges`,
  `oddVerticesList_spec`).
* Small-instance tour optimality (`tourCost_range_eq_optCost_of_lt_three`): for `n < 3` and
  symmetric `c`, `List.range n` is an optimal tour.
-/

@[expose] public section

namespace MetricTSP

open Finset

/-! ## Parameter choices for Algorithm 1 -/

/-- Random-bit exponent `k = 7`: on an `n`-city instance, the algorithm reads `n ^ 7` random bits. -/
def algK : ℕ := 7

/-- Per-edge sampling precision `t(n) = 2 * n + 200` for the sequential spanning-tree sampler. -/
def algT (n : ℕ) : ℕ := 2 * n + 200

/-- Inverse accuracy `Q(n) = 10 ^ 36 * n` passed to `computeLambda`. -/
def algQ (n : ℕ) : ℕ := 10 ^ 36 * n

theorem length_edgePairs_succ_le_sq (n : ℕ) :
    (edgePairs (n + 1)).length ≤ n * n := by
  rw [length_edgePairs]
  have h : (n + 1) * n ≤ 2 * (n * n) := by
    cases n with
    | zero => simp
    | succ m =>
      have : m + 2 ≤ 2 * (m + 1) := by omega
      calc (m + 1 + 1) * (m + 1) ≤ (2 * (m + 1)) * (m + 1) := Nat.mul_le_mul_right _ this
        _ = 2 * ((m + 1) * (m + 1)) := by ring
  exact Nat.div_le_of_le_mul h

/-- For `n ≥ 3`, `n ^ algK` provides at least `m * algT n` random bits, where
`m = (edgePairs (n + 1)).length`. -/
theorem edgePairs_mul_algT_le_pow_algK {n : ℕ} (hn : 3 ≤ n) :
    (edgePairs (n + 1)).length * algT n ≤ n ^ algK := by
  have hm : (edgePairs (n + 1)).length ≤ n * n := length_edgePairs_succ_le_sq n
  have ht : algT n ≤ 69 * n := by
    unfold algT
    omega
  have hpow4 : 69 ≤ n ^ 4 := by
    have h3 : (3 : ℕ) ^ 4 ≤ n ^ 4 := Nat.pow_le_pow_left hn 4
    have h81 : 69 ≤ 3 ^ 4 := by decide
    exact h81.trans h3
  calc (edgePairs (n + 1)).length * algT n
      ≤ (n * n) * (69 * n) := Nat.mul_le_mul hm ht
    _ = 69 * n ^ 3 := by ring
    _ ≤ n ^ 4 * n ^ 3 := Nat.mul_le_mul_right (n ^ 3) hpow4
    _ = n ^ algK := by unfold algK; ring

private theorem cube_le_four_pow (n : ℕ) : n ^ 3 ≤ 4 ^ n := by
  induction n with
  | zero => decide
  | succ k ih =>
    by_cases hk : k < 2
    · interval_cases k <;> decide
    · have hk2 : 2 ≤ k := by omega
      have hsq : 3 * k ^ 2 + 3 * k + 1 ≤ 3 * k ^ 3 := by
        have h1 : 3 * k + 1 ≤ 3 * k ^ 2 := by nlinarith
        have h2 : 6 * k ^ 2 ≤ 3 * k ^ 3 := by nlinarith
        omega
      calc (k + 1) ^ 3 = k ^ 3 + (3 * k ^ 2 + 3 * k + 1) := by ring
        _ ≤ k ^ 3 + 3 * k ^ 3 := by omega
        _ = 4 * k ^ 3 := by ring
        _ ≤ 4 * 4 ^ k := Nat.mul_le_mul_left 4 ih
        _ = 4 ^ (k + 1) := by ring

/-- Exact exponential bound `2 * m * n * 10 ^ 37 ≤ 2 ^ (algT n)` for all `n : ℕ`, where
`m = (edgePairs (n + 1)).length`. -/
theorem two_mul_edgePairs_mul_n_mul_le_two_pow_algT (n : ℕ) :
    2 * ((edgePairs (n + 1)).length : ℝ) * (n : ℝ) * (10 : ℝ) ^ 37 ≤ (2 : ℝ) ^ algT n := by
  have hm : ((edgePairs (n + 1)).length : ℝ) ≤ (n : ℝ) ^ 2 := by
    have := length_edgePairs_succ_le_sq n
    have h' : ((edgePairs (n + 1)).length : ℝ) ≤ ((n * n : ℕ) : ℝ) := by exact_mod_cast this
    simpa [sq] using h'
  have hcube : (n : ℝ) ^ 3 ≤ (4 : ℝ) ^ n := by
    have := cube_le_four_pow n
    exact_mod_cast this
  have hconst : (2 : ℝ) * (10 : ℝ) ^ 37 ≤ (2 : ℝ) ^ 200 := by norm_num
  have hpow : (2 : ℝ) ^ algT n = (4 : ℝ) ^ n * (2 : ℝ) ^ 200 := by
    unfold algT
    rw [pow_add, pow_mul]
    norm_num
  rw [hpow]
  have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have h1 : 2 * ((edgePairs (n + 1)).length : ℝ) * (n : ℝ) * (10 : ℝ) ^ 37 ≤
      (n : ℝ) ^ 3 * (2 * (10 : ℝ) ^ 37) := by
    have hmul := mul_le_mul_of_nonneg_right hm (by positivity : (0 : ℝ) ≤ 2 * (n : ℝ) * (10 : ℝ) ^ 37)
    linarith
  exact h1.trans (mul_le_mul hcube hconst (by positivity) (by positivity))

/-- Sampling error bound: for `n ≥ 3`, `2 * m / 2 ^ (algT n) ≤ 1 / (n * 10 ^ 37)`. -/
theorem sampler_tv_le_inv {n : ℕ} (hn : 3 ≤ n) :
    2 * ((edgePairs (n + 1)).length : ℝ) / (2 : ℝ) ^ algT n ≤ 1 / ((n : ℝ) * (10 : ℝ) ^ 37) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ algT n := by positivity
  rw [div_le_div_iff₀ hpow_pos (by positivity)]
  have h := two_mul_edgePairs_mul_n_mul_le_two_pow_algT n
  linarith

/-- Total-variation budget for `expected_tour_cost_le_final`: for `n ≥ 3`,
`1 / algQ n + 2 * m / 2 ^ (algT n) ≤ 1 / 10 ^ 36`. -/
theorem alg_tv_budget_le {n : ℕ} (hn : 3 ≤ n) :
    1 / (algQ n : ℝ) + 2 * ((edgePairs (n + 1)).length : ℝ) / (2 : ℝ) ^ algT n ≤
      1 / (10 : ℝ) ^ 36 := by
  have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have h1 : 1 / (algQ n : ℝ) ≤ 1 / (3 * (10 : ℝ) ^ 36) := by
    unfold algQ
    push_cast
    exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
  have h2 : 2 * ((edgePairs (n + 1)).length : ℝ) / (2 : ℝ) ^ algT n ≤
      1 / (3 * (10 : ℝ) ^ 37) := by
    refine (sampler_tv_le_inv hn).trans ?_
    exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
  linarith

/-- Tree-cost error budget for `expected_tour_cost_le_final`: for `n ≥ 3`,
`1 / (2 * algQ n) + (n / 2) * (2 * m / 2 ^ (algT n)) ≤ 5 / 10 ^ 37`. -/
theorem alg_delta_budget_le {n : ℕ} (hn : 3 ≤ n) :
    1 / (2 * (algQ n : ℝ)) +
        ((n : ℝ) / 2) * (2 * ((edgePairs (n + 1)).length : ℝ) / (2 : ℝ) ^ algT n) ≤
      5 / (10 : ℝ) ^ 37 := by
  have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have h1 : 1 / (2 * (algQ n : ℝ)) ≤ 1 / (6 * (10 : ℝ) ^ 36) := by
    unfold algQ
    push_cast
    exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
  have h2 : ((n : ℝ) / 2) * (2 * ((edgePairs (n + 1)).length : ℝ) / (2 : ℝ) ^ algT n) ≤
      1 / (2 * (10 : ℝ) ^ 37) := by
    have hs := sampler_tv_le_inv hn
    have hmul := mul_le_mul_of_nonneg_left hs (by positivity : (0 : ℝ) ≤ (n : ℝ) / 2)
    have hsimp : ((n : ℝ) / 2) * (1 / ((n : ℝ) * (10 : ℝ) ^ 37)) = 1 / (2 * (10 : ℝ) ^ 37) := by
      field_simp [hn_pos.ne']
    linarith
  linarith

/-! ## Split vector as a list (`splitVecList`) -/

/-- List form of `splitVec` in layout `edgePairs (n + 1)`:
`e₀ = (0, n)` gets `1`, edges `(0, v)` (`0 < v < n`) get `x_{(0, v)} / 2`, edges `(u, n)`
(`0 < u < n`) get `x_{(0, u)} / 2`, and edges `(u, v)` (`0 < u < v < n`) get `x_{(u, v)}`. -/
def splitVecList (n : ℕ) (x : List ℚ) : List ℚ :=
  (edgePairs (n + 1)).map fun p =>
    if p.1 == 0 && p.2 == n then (1 : ℚ)
    else if p.1 == 0 then x.getD (edgePos n 0 p.2) 0 / 2
    else if p.2 == n then x.getD (edgePos n 0 p.1) 0 / 2
    else x.getD (edgePos n p.1 p.2) 0

theorem length_splitVecList (n : ℕ) (x : List ℚ) :
    (splitVecList n x).length = (edgePairs (n + 1)).length := by
  simp [splitVecList]

/-- Reading `splitVecList n x` via `edgeVec (n + 1)` gives `splitVec hn (edgeVec n x)`. -/
theorem edgeVec_splitVecList {n : ℕ} (hn : 0 < n) (x : List ℚ) :
    edgeVec (n + 1) (splitVecList n x) = splitVec hn (edgeVec n x) := by
  funext e
  induction e using Sym2.ind with
  | _ u v =>
    by_cases huv : u = v
    · subst huv
      rw [edgeVec_of_isDiag _ _ (Sym2.mk_isDiag_iff.mpr rfl),
        splitVec_of_isDiag hn _ (Sym2.mk_isDiag_iff.mpr rfl)]
    · rw [splitVecList, edgeVec_map (n + 1) _ huv]
      set a := min u.val v.val
      set b := max u.val v.val
      have hab : a < b := by
        have hne : u.val ≠ v.val := Fin.val_ne_of_ne huv
        omega
      have hbn : b < n + 1 := by
        have hu := u.isLt; have hv := v.isLt; omega
      have hcase : (a = 0 ∧ b = n) ∨ (a = 0 ∧ b < n) ∨ (0 < a ∧ b = n) ∨ (0 < a ∧ b < n) := by
        omega
      rcases hcase with ⟨ha0, hbn'⟩ | ⟨ha0, hbn'⟩ | ⟨ha0, hbn'⟩ | ⟨ha0, hbn'⟩
      · -- `s(u, v) = splitEdge n`
        have hs : s(u, v) = splitEdge n := by
          rw [splitEdge, splitU0, splitV0, Sym2.eq_iff]
          rcases lt_or_gt_of_ne (Fin.val_ne_of_ne huv) with h | h
          · left
            have hau : a = u.val := min_eq_left h.le
            have hbv : b = v.val := max_eq_right h.le
            exact ⟨Fin.ext (by dsimp; omega), Fin.ext (by simp [Fin.val_last]; omega)⟩
          · right
            have hbu : b = u.val := max_eq_left h.le
            have hav : a = v.val := min_eq_right h.le
            exact ⟨Fin.ext (by simp [Fin.val_last]; omega), Fin.ext (by dsimp; omega)⟩
        rw [hs, splitVec_splitEdge]
        simp [ha0, hbn']
      · -- `a = 0`, `0 < b < n`: edge `s(u₀, b.castSucc)`
        have hb0 : (⟨b, hbn'⟩ : Fin n) ≠ ⟨0, hn⟩ := by
          intro h; have := congrArg Fin.val h; dsimp at this; omega
        have hs : s(u, v) = s(splitU0 n, (⟨b, hbn'⟩ : Fin n).castSucc) := by
          rw [splitU0, Sym2.eq_iff]
          rcases lt_or_gt_of_ne (Fin.val_ne_of_ne huv) with h | h
          · left
            have hau : a = u.val := min_eq_left h.le
            have hbv : b = v.val := max_eq_right h.le
            exact ⟨Fin.ext (by dsimp; omega), Fin.ext (by simp; omega)⟩
          · right
            have hbu : b = u.val := max_eq_left h.le
            have hav : a = v.val := min_eq_right h.le
            exact ⟨Fin.ext (by simp; omega), Fin.ext (by dsimp; omega)⟩
        rw [hs, splitVec_u0_castSucc hn _ hb0, edgeVec_mk]
        dsimp only
        rw [edgeEntry_of_lt n x (by omega), idxOf_edgePairs (by omega) hbn']
        have hne : b ≠ n := by omega
        simp [ha0, hne]
      · -- `0 < a < n`, `b = n`: edge `s(v₀, a.castSucc)`
        have han : a < n := by omega
        have ha_ne0 : (⟨a, han⟩ : Fin n) ≠ ⟨0, hn⟩ := by
          intro h; have := congrArg Fin.val h; dsimp at this; omega
        have hs : s(u, v) = s(splitV0 n, (⟨a, han⟩ : Fin n).castSucc) := by
          rw [splitV0, Sym2.eq_iff]
          rcases lt_or_gt_of_ne (Fin.val_ne_of_ne huv) with h | h
          · right
            have hau : a = u.val := min_eq_left h.le
            have hbv : b = v.val := max_eq_right h.le
            exact ⟨Fin.ext (by simp; omega), Fin.ext (by simp [Fin.val_last]; omega)⟩
          · left
            have hbu : b = u.val := max_eq_left h.le
            have hav : a = v.val := min_eq_right h.le
            exact ⟨Fin.ext (by simp [Fin.val_last]; omega), Fin.ext (by simp; omega)⟩
        rw [hs, splitVec_v0_castSucc hn _ ha_ne0, edgeVec_mk]
        dsimp only
        rw [edgeEntry_of_lt n x ha0, idxOf_edgePairs ha0 han]
        have ha_ne0_nat : a ≠ 0 := by omega
        simp [ha_ne0_nat, hbn']
      · -- `0 < a < b < n`: edge `s(a.castSucc, b.castSucc)`
        have han : a < n := by omega
        have ha_ne0 : (⟨a, han⟩ : Fin n) ≠ ⟨0, hn⟩ := by
          intro h; have := congrArg Fin.val h; dsimp at this; omega
        have hb_ne0 : (⟨b, hbn'⟩ : Fin n) ≠ ⟨0, hn⟩ := by
          intro h; have := congrArg Fin.val h; dsimp at this; omega
        have hs : s(u, v) = s((⟨a, han⟩ : Fin n).castSucc, (⟨b, hbn'⟩ : Fin n).castSucc) := by
          rw [Sym2.eq_iff]
          rcases lt_or_gt_of_ne (Fin.val_ne_of_ne huv) with h | h
          · left
            have hau : a = u.val := min_eq_left h.le
            have hbv : b = v.val := max_eq_right h.le
            exact ⟨Fin.ext (by simp; omega), Fin.ext (by simp; omega)⟩
          · right
            have hbu : b = u.val := max_eq_left h.le
            have hav : a = v.val := min_eq_right h.le
            exact ⟨Fin.ext (by simp; omega), Fin.ext (by simp; omega)⟩
        have hab_fin : (⟨a, han⟩ : Fin n) ≠ ⟨b, hbn'⟩ := by
          intro h; have := congrArg Fin.val h; dsimp at this; omega
        rw [hs, splitVec_castSucc_castSucc hn _ hab_fin ha_ne0 hb_ne0, edgeVec_mk]
        dsimp only
        rw [edgeEntry_of_lt n x hab, idxOf_edgePairs hab hbn']
        have ha_ne0_nat : a ≠ 0 := by omega
        have hb_nen : b ≠ n := by omega
        simp [ha_ne0_nat, hb_nen]

/-! ## Split instance as a list (`splitInstanceList`) -/

/-- List form of `splitDist` in `instanceList` layout: given an instance list `inst` on
`n = hkNumCities inst` cities, returns the `(n + 1)`-city instance list obtained by splitting city
`0` into `u₀ = 0` and `v₀ = n`. -/
def splitInstanceList (inst : List ℕ) : List ℕ :=
  let n := hkNumCities inst
  (n + 1) :: (List.range (n + 1)).flatMap fun u =>
    (List.range (n + 1)).map fun v =>
      let pu := if u < n then u else 0
      let pv := if v < n then v else 0
      if pu == pv then 0 else inst.getD (1 + pu * n + pv) 0

private theorem range_eq_map_val_finRange (n : ℕ) :
    List.range n = (List.finRange n).map Fin.val := by
  apply List.ext_getElem <;> simp

/-- On `instanceList c` (`0 < n`), `splitInstanceList` equals `instanceList (splitDist hn c)`. -/
theorem splitInstanceList_instanceList {n : ℕ} (hn : 0 < n) (c : Fin n → Fin n → ℕ) :
    splitInstanceList (instanceList c) = instanceList (splitDist hn c) := by
  unfold splitInstanceList
  dsimp only
  rw [hkNumCities_instanceList]
  conv_rhs => unfold instanceList
  congr 1
  rw [range_eq_map_val_finRange (n + 1), List.flatMap_map]
  refine List.flatMap_congr fun u _ => ?_
  rw [List.map_map]
  refine List.map_congr_left fun v _ => ?_
  dsimp only [Function.comp_apply]
  have hpu : (if u.val < n then u.val else 0) = (splitProj hn u).val := by
    unfold splitProj
    split_ifs <;> rfl
  have hpv : (if v.val < n then v.val else 0) = (splitProj hn v).val := by
    unfold splitProj
    split_ifs <;> rfl
  rw [hpu, hpv]
  unfold splitDist
  by_cases hp : splitProj hn u = splitProj hn v
  · simp [hp]
  · have hval : (splitProj hn u).val ≠ (splitProj hn v).val := Fin.val_ne_of_ne hp
    simp only [hp, ↓reduceIte, beq_iff_eq, hval]
    exact getD_instanceList c (splitProj hn u) (splitProj hn v)

/-! ## Canonical edge lists and odd-degree vertices -/

/-- Whether the undirected edge `{u, v}` occurs (in either orientation) in `edges`. -/
def hasUndirectedEdge (edges : List (ℕ × ℕ)) (u v : ℕ) : Bool :=
  edges.any fun q => (q.1 == u && q.2 == v) || (q.1 == v && q.2 == u)

/-- Deduplicated canonical list of edges from `edges` on `{0, …, n - 1}`: keeps every pair
`(u, v) ∈ edgePairs n` (`u < v < n`) that appears in `edges` in either orientation. -/
def canonEdges (n : ℕ) (edges : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  (edgePairs n).filter fun p => hasUndirectedEdge edges p.1 p.2

/-- Degree of vertex `v` in the simple undirected graph on `{0, …, n - 1}` given by `edges`
(ignoring loops, duplicates, and out-of-range endpoints). -/
def degreeInPairs (n : ℕ) (edges : List (ℕ × ℕ)) (v : ℕ) : ℕ :=
  ((List.range n).filter fun w => decide (w ≠ v) && hasUndirectedEdge edges v w).length

/-- The sorted, duplicate-free list of odd-degree vertices of `edges` in `{0, …, n - 1}`. -/
def oddVerticesList (n : ℕ) (edges : List (ℕ × ℕ)) : List ℕ :=
  (List.range n).filter fun v => decide (degreeInPairs n edges v % 2 = 1)

theorem hasUndirectedEdge_iff_mem_matchingEdges {n : ℕ} (edges : List (ℕ × ℕ)) (u v : Fin n) :
    hasUndirectedEdge edges u.val v.val = true ↔ s(u, v) ∈ matchingEdges n edges := by
  unfold hasUndirectedEdge matchingEdges
  simp only [List.any_eq_true, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, List.mem_toFinset,
    List.mem_filterMap]
  constructor
  · rintro ⟨q, hq, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · refine ⟨q, hq, ?_⟩
      have hlt : q.1 < n ∧ q.2 < n := ⟨h1 ▸ u.isLt, h2 ▸ v.isLt⟩
      simp only [hlt, and_self, ↓reduceDIte, Option.some.injEq]
      exact congrArg₂ Sym2.mk (Fin.ext h1) (Fin.ext h2)
    · refine ⟨q, hq, ?_⟩
      have hlt : q.1 < n ∧ q.2 < n := ⟨h1 ▸ v.isLt, h2 ▸ u.isLt⟩
      simp only [hlt, and_self, ↓reduceDIte, Option.some.injEq]
      rw [Sym2.eq_swap]
      exact congrArg₂ Sym2.mk (Fin.ext h2) (Fin.ext h1)
  · rintro ⟨q, hq, hopt⟩
    split_ifs at hopt with hlt
    simp only [Option.some.injEq, Sym2.eq_iff, Fin.ext_iff] at hopt
    exact ⟨q, hq, hopt⟩

/-- Every pair in `canonEdges n edges` satisfies `u < v < n` (in particular, valid endpoints and no
loops). -/
theorem canonEdges_mem_bounds {n : ℕ} (edges : List (ℕ × ℕ)) {p : ℕ × ℕ}
    (hp : p ∈ canonEdges n edges) :
    p.1 < p.2 ∧ p.2 < n :=
  mem_edgePairs_prod.mp (List.mem_of_mem_filter hp)

/-- The filtered `Sym2 (Fin n)` list of `canonEdges n edges` has no duplicates. -/
theorem canonEdges_sym2_nodup (n : ℕ) (edges : List (ℕ × ℕ)) :
    ((canonEdges n edges).filterMap fun p =>
      if h : p.1 < n ∧ p.2 < n then
        some (s(⟨p.1, h.1⟩, ⟨p.2, h.2⟩) : Sym2 (Fin n))
      else none).Nodup := by
  have hnd : (canonEdges n edges).Nodup := (nodup_edgePairs n).filter _
  rw [List.nodup_iff_injective_getElem]
  set L := (canonEdges n edges).filterMap fun p =>
    if h : p.1 < n ∧ p.2 < n then
      some (s(⟨p.1, h.1⟩, ⟨p.2, h.2⟩) : Sym2 (Fin n))
    else none
  have hL_eq : L = (canonEdges n edges).pmap
      (fun p (hp : p.1 < p.2 ∧ p.2 < n) => (s(⟨p.1, by omega⟩, ⟨p.2, hp.2⟩) : Sym2 (Fin n)))
      (fun p hp => canonEdges_mem_bounds edges hp) := by
    have hgen : ∀ (l : List (ℕ × ℕ)) (hl : ∀ p ∈ l, p.1 < p.2 ∧ p.2 < n),
        (l.filterMap fun p =>
          if h : p.1 < n ∧ p.2 < n then
            some (s(⟨p.1, h.1⟩, ⟨p.2, h.2⟩) : Sym2 (Fin n))
          else none) =
        l.pmap (fun p (hp : p.1 < p.2 ∧ p.2 < n) =>
          (s(⟨p.1, by omega⟩, ⟨p.2, hp.2⟩) : Sym2 (Fin n))) hl := by
      intro l
      induction l with
      | nil => intro _; rfl
      | cons p ps ih =>
        intro hl
        have hp := hl p (List.mem_cons_self ..)
        have hlt : p.1 < n ∧ p.2 < n := ⟨by omega, hp.2⟩
        simp only [List.filterMap_cons, hlt, and_self, ↓reduceDIte, List.pmap]
        congr 1
        exact ih fun q hq => hl q (List.mem_cons_of_mem _ hq)
    exact hgen (canonEdges n edges) (fun p hp => canonEdges_mem_bounds edges hp)
  have hpmap_nd : ((canonEdges n edges).pmap
      (fun p (hp : p.1 < p.2 ∧ p.2 < n) => (s(⟨p.1, by omega⟩, ⟨p.2, hp.2⟩) : Sym2 (Fin n)))
      (fun p hp => canonEdges_mem_bounds edges hp)).Nodup := by
    refine hnd.pmap ?_
    intro p₁ hp₁ p₂ hp₂ heq
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Prod.ext (congrArg Fin.val h1) (congrArg Fin.val h2)
    · have ha := congrArg Fin.val h1
      have hb := congrArg Fin.val h2
      dsimp at ha hb
      omega
  rw [← hL_eq] at hpmap_nd
  exact List.nodup_iff_injective_getElem.mp hpmap_nd

/-- For any loopless edge set `matchingEdges n edges ⊆ completeEdges (Fin n)`,
`canonEdges n edges` represents the exact same edge set. -/
theorem matchingEdges_canonEdges {n : ℕ} {edges : List (ℕ × ℕ)}
    (hsub : matchingEdges n edges ⊆ completeEdges (Fin n)) :
    matchingEdges n (canonEdges n edges) = matchingEdges n edges := by
  ext e
  induction e using Sym2.ind with
  | _ u v =>
    rw [← hasUndirectedEdge_iff_mem_matchingEdges, ← hasUndirectedEdge_iff_mem_matchingEdges]
    constructor
    · intro h
      unfold hasUndirectedEdge canonEdges at h
      simp only [List.any_eq_true, List.mem_filter, Bool.or_eq_true, Bool.and_eq_true,
        beq_iff_eq] at h
      rcases h with ⟨q, ⟨_, hq⟩, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
      · rw [← h1, ← h2]; exact hq
      · rw [h1, h2] at hq
        rw [hasUndirectedEdge_iff_mem_matchingEdges, Sym2.eq_swap,
          ← hasUndirectedEdge_iff_mem_matchingEdges] at hq
        exact hq
    · intro h
      have hmem : s(u, v) ∈ completeEdges (Fin n) :=
        hsub ((hasUndirectedEdge_iff_mem_matchingEdges edges u v).mp h)
      have huv : u.val ≠ v.val :=
        Fin.val_ne_of_ne (Sym2.mk_isDiag_iff.not.mp (mem_completeEdges.mp hmem))
      unfold hasUndirectedEdge canonEdges
      simp only [List.any_eq_true, List.mem_filter, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]
      rcases lt_or_gt_of_ne huv with hlt | hlt
      · exact ⟨(u.val, v.val), ⟨mem_edgePairs.mpr ⟨hlt, v.isLt⟩, h⟩, Or.inl ⟨rfl, rfl⟩⟩
      · refine ⟨(v.val, u.val), ⟨mem_edgePairs.mpr ⟨hlt, u.isLt⟩, ?_⟩, Or.inr ⟨rfl, rfl⟩⟩
        rw [hasUndirectedEdge_iff_mem_matchingEdges, Sym2.eq_swap,
          ← hasUndirectedEdge_iff_mem_matchingEdges]
        exact h

/-- When `matchingEdges n edges` has no loops, `degreeInPairs n edges v.val` equals
`degreeIn (matchingEdges n edges) v`. -/
theorem degreeInPairs_eq_degreeIn {n : ℕ} {edges : List (ℕ × ℕ)}
    (hsub : matchingEdges n edges ⊆ completeEdges (Fin n)) (v : Fin n) :
    degreeInPairs n edges v.val = degreeIn (matchingEdges n edges) v := by
  set T := matchingEdges n edges
  unfold degreeInPairs
  rw [range_eq_map_val_finRange n, List.filter_map, List.length_map]
  set fw : List (Fin n) := (List.finRange n).filter
    (fun w : Fin n => decide (w.val ≠ v.val) && hasUndirectedEdge edges v.val w.val)
  have hfw_nd : fw.Nodup := (List.nodup_finRange n).filter _
  change fw.length = degreeIn T v
  rw [← List.toFinset_card_of_nodup hfw_nd]
  unfold degreeIn
  refine Finset.card_bij (fun w _ => s(v, w)) ?_ ?_ ?_
  · intro w hw
    simp only [fw, List.mem_toFinset, List.mem_filter, List.mem_finRange, true_and,
      Bool.and_eq_true, decide_eq_true_eq] at hw
    exact mem_filter.mpr ⟨(hasUndirectedEdge_iff_mem_matchingEdges edges v w).mp hw.2,
      Sym2.mem_mk_left v w⟩
  · intro w₁ _ w₂ _ h
    rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨h1, h2⟩
    · exact h2
    · exact h2.trans h1
  · intro e he
    rcases mem_filter.mp he with ⟨heT, hve⟩
    have hnd : ¬ e.IsDiag := mem_completeEdges.mp (hsub heT)
    induction e using Sym2.ind with
    | _ a b =>
      have hab : a ≠ b := Sym2.mk_isDiag_iff.not.mp hnd
      rcases Sym2.mem_iff.mp hve with rfl | rfl
      · refine ⟨b, ?_, rfl⟩
        simp only [fw, List.mem_toFinset, List.mem_filter, List.mem_finRange, true_and,
          Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨Fin.val_ne_of_ne hab.symm, (hasUndirectedEdge_iff_mem_matchingEdges edges v b).mpr heT⟩
      · refine ⟨a, ?_, Sym2.eq_swap⟩
        simp only [fw, List.mem_toFinset, List.mem_filter, List.mem_finRange, true_and,
          Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨Fin.val_ne_of_ne hab,
          (hasUndirectedEdge_iff_mem_matchingEdges edges v a).mpr (by rwa [Sym2.eq_swap])⟩

/-- Specification of `oddVerticesList`: when `matchingEdges n edges ⊆ completeEdges (Fin n)`,
`oddVerticesList n edges` is the `Fin.val`-image of a duplicate-free list `l : List (Fin n)` whose
`toFinset` is `oddVertices (matchingEdges n edges)`. -/
theorem oddVerticesList_spec {n : ℕ} {edges : List (ℕ × ℕ)}
    (hsub : matchingEdges n edges ⊆ completeEdges (Fin n)) :
    ∃ l : List (Fin n), l.Nodup ∧ l.toFinset = oddVertices (matchingEdges n edges) ∧
      l.map Fin.val = oddVerticesList n edges := by
  let l : List (Fin n) :=
    (List.finRange n).filter fun v => decide (degreeInPairs n edges v.val % 2 = 1)
  refine ⟨l, (List.nodup_finRange n).filter _, ?_, ?_⟩
  · ext v
    simp only [l, oddVertices, List.mem_toFinset, List.mem_filter, List.mem_finRange, true_and,
      decide_eq_true_eq, mem_filter, mem_univ]
    rw [degreeInPairs_eq_degreeIn hsub v, Nat.odd_iff]
  · unfold oddVerticesList
    rw [range_eq_map_val_finRange n, List.filter_map]
    rfl

/-! ## Small instances (`n < 3`) -/

/-- For `n < 3` and symmetric `c`, every tour of `Fin n` has the same cost as `List.range n`, so
`tourCost c (List.range n) = optCost c`. -/
theorem tourCost_range_eq_optCost_of_lt_three {n : ℕ} (hn : n < 3) {c : Fin n → Fin n → ℕ}
    (hsym : ∀ u v, c u v = c v u) :
    tourCost c (List.range n) = optCost c := by
  obtain ⟨t, ht, hopt⟩ := exists_optimal_tour c
  rw [← hopt]
  interval_cases n
  · -- `n = 0`
    have ht0 : t = [] := List.perm_nil.mp ht
    rw [ht0]; rfl
  · -- `n = 1`
    have ht1 : t = [0] := List.perm_singleton.mp ht
    rw [ht1]; rfl
  · -- `n = 2`
    have hlen : t.length = 2 := by simpa using ht.length_eq
    rcases t with _ | ⟨a, _ | ⟨b, _ | ⟨_, _⟩⟩⟩ <;> simp at hlen
    have hmem0 : 0 ∈ [a, b] := ht.mem_iff.mpr (by decide)
    have hmem1 : 1 ∈ [a, b] := ht.mem_iff.mpr (by decide)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem0 hmem1
    have hab : (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) := by omega
    rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · have h01 : dist c 0 1 = dist c 1 0 := by
        simp [dist, hsym]
      change dist c 0 1 + dist c 1 0 + 0 = dist c 1 0 + dist c 0 1 + 0
      omega

end MetricTSP
