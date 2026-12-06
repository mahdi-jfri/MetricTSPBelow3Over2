module

public import MetricTSP.Algorithm.Edges
public import MetricTSP.Cited.MaxEntropyAlgorithm
public import MetricTSP.Basic.SpanningTrees
public import CslibFrontier.Computability.Complexity.Problems.Graph.WeightedSpanningTrees
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.IntBinary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair

import MetricTSP.Algorithm.LambdaStep
import MetricTSP.Algorithm.AGMOSForest
import MetricTSP.Prelim.Polyhedral
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Bridge between `WeightedGraph.weightedSpanningTreeCount` and `MetricTSP.treeWeight`

Connects cslib-frontier's polynomial-time weighted Matrix–Tree function
`Cslib.Complexity.WeightedGraph.weightedSpanningTreeCount` to `MetricTSP`'s `spanningTrees`,
`treeWeight`, and `marginal` for integer weight lists `ws : List ℕ` in the layout `edgePairs n`:

* `natEdgeVec n ws`: reads `ws : List ℕ` as a real edge vector via `edgeVec n (ws.map Nat.cast)`.
* `listSet ws i v`: replaces entry `i` of `ws` by `v` (via `zipIdx.map`), with length preservation,
  entry lookup (`listSet_getD`), update identity (`natEdgeVec_listSet`), and non-increasing binary
  encoding length when `v ≤ ws.getD i 0` (`length_encList_listSet_le`).
* `wgOfWeights n ws`: builds the `Cslib.Complexity.WeightedGraph` on `List.range n` with positive
  integer weights from `ws`, proved `ComputableInPolyTime` (`computableInPolyTime_wgOfWeights`,
  `computableInPolyTime_treeCount`).
* `wgOfWeights_spanningTreeCount_eq`: for any `E ⊆ completeEdges (Fin n)` containing the positive
  support of `natEdgeVec n ws`,
  `((wgOfWeights n ws).weightedSpanningTreeCount : ℝ) = ∑ T ∈ spanningTrees E, treeWeight (natEdgeVec n ws) T`.
* `wgOfWeights_delete_eq`: deleting index `j` (`listSet ws j.val 0`) computes the weighted sum over
  spanning trees not containing `edgeOfIdx n j`.
-/

@[expose] public section

namespace MetricTSP

open Finset Turing.MultiTapeTM Cslib.Complexity

/-! ### Integer edge vectors and `listSet` -/

/-- Read a list of natural-number weights in layout `edgePairs n` as a real edge vector. -/
noncomputable def natEdgeVec (n : ℕ) (ws : List ℕ) : Sym2 (Fin n) → ℝ :=
  edgeVec n (ws.map (Nat.cast : ℕ → ℚ))

/-- Replace entry `i` of `ws : List ℕ` by `v` (leaving `ws` unchanged if `i ≥ ws.length`). -/
def listSet (ws : List ℕ) (i v : ℕ) : List ℕ :=
  ws.zipIdx.map fun p => if p.2 = i then v else p.1

@[simp]
theorem listSet_length (ws : List ℕ) (i v : ℕ) : (listSet ws i v).length = ws.length := by
  simp [listSet]

theorem listSet_getD (ws : List ℕ) (i v j : ℕ) (hj : j < ws.length) :
    (listSet ws i v).getD j 0 = if j = i then v else ws.getD j 0 := by
  have hj' : j < (listSet ws i v).length := by simp [hj]
  rw [List.getD_eq_getElem _ _ hj', List.getD_eq_getElem _ _ hj]
  simp [listSet]

theorem natEdgeVec_nonneg (n : ℕ) (ws : List ℕ) (e : Sym2 (Fin n)) :
    0 ≤ natEdgeVec n ws e := by
  unfold natEdgeVec
  exact edgeVec_nonneg (by intro q hq; rcases List.mem_map.mp hq with ⟨w, _, rfl⟩; exact Nat.cast_nonneg w) e

theorem natEdgeVec_edgeOfIdx (n : ℕ) (ws : List ℕ) (j : Fin (edgePairs n).length) :
    natEdgeVec n ws (edgeOfIdx n j) = ((ws.getD j.val 0 : ℕ) : ℝ) := by
  unfold natEdgeVec
  rw [edgeVec_edgeOfIdx]
  by_cases hj : j.val < ws.length
  · have hj' : j.val < (ws.map (Nat.cast : ℕ → ℚ)).length := by simpa using hj
    rw [List.getD_eq_getElem _ _ hj', List.getD_eq_getElem _ _ hj, List.getElem_map]
    simp
  · have hj' : ¬ j.val < (ws.map (Nat.cast : ℕ → ℚ)).length := by simpa using hj
    rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hj'),
      List.getD_eq_default _ _ (Nat.le_of_not_lt hj)]
    simp

theorem natEdgeVec_listSet {n : ℕ} {ws : List ℕ} (hlen : ws.length = (edgePairs n).length)
    (j : Fin (edgePairs n).length) (v : ℕ) :
    natEdgeVec n (listSet ws j.val v) = Function.update (natEdgeVec n ws) (edgeOfIdx n j) (v : ℝ) := by
  funext e
  by_cases he : e ∈ completeEdges (Fin n)
  · obtain ⟨i, rfl⟩ := exists_edgeOfIdx_eq he
    rw [natEdgeVec_edgeOfIdx, listSet_getD ws j.val v i.val (by omega)]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte, Function.update_self]
    · have hval : i.val ≠ j.val := fun h => hij (Fin.ext h)
      have hedge_ne : edgeOfIdx n i ≠ edgeOfIdx n j := fun h => hij (edgeOfIdx_injective n h)
      simp only [hval, ↓reduceIte, Function.update_of_ne hedge_ne, natEdgeVec_edgeOfIdx]
  · have hdiag : e.IsDiag := by
      rw [mem_completeEdges] at he
      exact Classical.not_not.mp he
    have hne : e ≠ edgeOfIdx n j := fun h => he (h ▸ edgeOfIdx_mem_completeEdges n j)
    rw [Function.update_of_ne hne]
    simp only [natEdgeVec, edgeVec_of_isDiag _ _ hdiag]

/-- Replacing an entry of `ws : List ℕ` by a smaller-or-equal value does not increase the
binary encoding length `encList encNat`. -/
theorem length_encList_listSet_le (ws : List ℕ) (i v : ℕ) (hv : v ≤ ws.getD i 0) :
    (encList encNat (listSet ws i v)).length ≤ (encList encNat ws).length := by
  have hlen_flat : ∀ l : List ℕ,
      (encList encNat l).length = (l.map fun a => (frame (encNat a)).length).sum := by
    intro l
    induction l with
    | nil => simp
    | cons a l ih => simp [encList_cons, ih]
  rw [hlen_flat, hlen_flat]
  have haux : ∀ (l : List ℕ) (s : ℕ),
      (∀ (k : ℕ) (hk : k < l.length), s + k = i → v ≤ l[k]'hk) →
      ((l.zipIdx s).map (fun p => (frame (encNat (if p.2 = i then v else p.1))).length)).sum ≤
        (l.map fun a => (frame (encNat a)).length).sum := by
    intro l
    induction l with
    | nil => intros; simp
    | cons a l ih =>
      intro s hbound
      simp only [List.zipIdx_cons, List.map_cons, List.sum_cons]
      have htail : ((l.zipIdx (s + 1)).map
          (fun p => (frame (encNat (if p.2 = i then v else p.1))).length)).sum ≤
          (l.map fun a => (frame (encNat a)).length).sum :=
        ih (s + 1) fun k hk hki => by
          have := hbound (k + 1) (by simp; omega) (by omega)
          simpa using this
      have hhead : (frame (encNat (if s = i then v else a))).length ≤ (frame (encNat a)).length := by
        split_ifs with hsi
        · have hv_le : v ≤ a := by
            have := hbound 0 (by simp) (by omega)
            simpa using this
          rw [length_frame, length_frame, encNat_apply, encNat_apply]
          have h1 := Nat.size_eq_bits_len v
          have h2 := Nat.size_eq_bits_len a
          have := Nat.size_le_size hv_le
          omega
        · exact le_rfl
      omega
  have hmap : ((listSet ws i v).map fun a => (frame (encNat a)).length) =
      (ws.zipIdx 0).map fun p => (frame (encNat (if p.2 = i then v else p.1))).length := by
    simp [listSet, List.map_map, Function.comp_def]
  rw [hmap]
  exact haux ws 0 fun k hk hki => by
    have hk' : k = i := by omega
    subst hk'
    rwa [List.getD_eq_getElem _ _ hk] at hv

/-! ### Building `WeightedGraph` from integer weights -/

/-- The `Cslib.Complexity.WeightedGraph` on vertices `0, …, n - 1` with positive integer weights
given by `ws : List ℕ` in layout `edgePairs n`. -/
def wgOfWeights (n : ℕ) (ws : List ℕ) : Cslib.Complexity.WeightedGraph where
  vertices := List.range n
  edges := (((edgePairs n).zip ws).filter fun p => decide (0 < p.2)).map
    fun p => ⟨p.1.1, p.1.2, (p.2 : ℤ)⟩

private lemma nodup_filter_eq_singleton {α : Type*} [DecidableEq α] {l : List α} {a : α}
    (hnd : l.Nodup) (hm : a ∈ l) :
    l.filter (fun x => decide (x = a)) = [a] := by
  induction l with
  | nil => simp at hm
  | cons b l ih =>
    rw [List.nodup_cons] at hnd
    simp only [List.filter_cons]
    by_cases hba : b = a
    · subst hba
      simp only [decide_true, ↓reduceIte, List.cons.injEq, true_and]
      rw [List.filter_eq_nil_iff]
      intro x hx hdec
      exact hnd.1 ((of_decide_eq_true hdec) ▸ hx)
    · simp only [decide_eq_false hba, Bool.false_eq_true, ↓reduceIte]
      have hm' : a ∈ l := (List.mem_cons.mp hm).resolve_left (Ne.symm hba)
      exact ih hnd.2 hm'

lemma wgOfWeights_pairWeight {n : ℕ} {ws : List ℕ} (hlen : ws.length = (edgePairs n).length)
    (u v : Fin n) :
    ((wgOfWeights n ws).pairWeight u.val v.val : ℝ) = natEdgeVec n ws s(u, v) := by
  unfold Cslib.Complexity.WeightedGraph.pairWeight wgOfWeights
  by_cases huv : u.val = v.val
  · have heq : u = v := Fin.ext huv
    subst heq
    simp [natEdgeVec, edgeEntry]
  · simp only [huv, ↓reduceIte]
    have hmem : (min u.val v.val, max u.val v.val) ∈ edgePairs n :=
      mem_edgePairs.mpr ⟨by omega, by omega⟩
    set idx := (edgePairs n).idxOf (min u.val v.val, max u.val v.val)
    have hidx_lt : idx < (edgePairs n).length := List.idxOf_lt_length_of_mem hmem
    have hidx_get : (edgePairs n)[idx]'hidx_lt = (min u.val v.val, max u.val v.val) :=
      List.getElem_idxOf hidx_lt
    -- Show the filtered edge list has at most one element (the pair `(min u v, max u v)` at `idx` if `ws[idx] > 0`).
    have hzip_len : ((edgePairs n).zip ws).length = (edgePairs n).length := by
      simp [hlen]
    have hnodup_zip : ((edgePairs n).zip ws).Nodup := by
      have h1 : (((edgePairs n).zip ws).map Prod.fst) = edgePairs n := by
        rw [List.map_fst_zip (by omega)]
      have hnd := nodup_edgePairs n
      rw [← h1] at hnd
      exact List.Nodup.of_map Prod.fst hnd
    have hmatch_iff : ∀ p ∈ (edgePairs n).zip ws,
        ((p.1.1 = u.val ∧ p.1.2 = v.val) ∨ (p.1.1 = v.val ∧ p.1.2 = u.val)) ↔
          p = ((min u.val v.val, max u.val v.val), ws[idx]'(by omega)) := by
      intro p hp
      have hp1 : p.1 ∈ edgePairs n := (List.of_mem_zip hp).1
      have hlt : p.1.1 < p.1.2 := (mem_edgePairs.mp hp1).1
      constructor
      · intro h
        have hp1_eq : p.1 = (min u.val v.val, max u.val v.val) := by
          rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · ext <;> omega
          · ext <;> omega
        -- Since `p ∈ zip` and `p.1 = (edgePairs n)[idx]`, uniqueness of `p.1` fixes `p.2 = ws[idx]`.
        obtain ⟨k, hk, hget⟩ := List.getElem_of_mem hp
        have hk1 : k < (edgePairs n).length := by omega
        have hk2 : k < ws.length := by omega
        have hget1 : (edgePairs n)[k]'hk1 = p.1 := by
          have := congrArg Prod.fst hget
          simpa [List.getElem_zip] using this
        have hget2 : ws[k]'hk2 = p.2 := by
          have := congrArg Prod.snd hget
          simpa [List.getElem_zip] using this
        have hk_eq : k = idx := by
          have := (List.nodup_iff_injective_getElem.mp (nodup_edgePairs n))
            (a₁ := ⟨k, hk1⟩) (a₂ := ⟨idx, hidx_lt⟩) (hget1.trans (hp1_eq.trans hidx_get.symm))
          exact congrArg Fin.val this
        subst hk_eq
        exact Prod.ext hp1_eq hget2.symm
      · intro hp_eq
        rw [hp_eq]
        by_cases hlt' : u.val < v.val
        · left; simp [min_eq_left hlt'.le, max_eq_right hlt'.le]
        · right; simp [min_eq_right (le_of_not_gt hlt'), max_eq_left (le_of_not_gt hlt')]
    -- Evaluate the sum of matching weights.
    set w0 := ws[idx]'(by omega)
    have hmem_zip : ((min u.val v.val, max u.val v.val), w0) ∈ (edgePairs n).zip ws := by
      have : ((edgePairs n).zip ws)[idx]'(by omega) = ((min u.val v.val, max u.val v.val), w0) := by
        simp [List.getElem_zip, hidx_get, w0]
      rw [← this]
      exact List.getElem_mem (by omega)
    have hsum_eq :
        (((((edgePairs n).zip ws).filter fun p => decide (0 < p.2)).map
            fun p => ({ u := p.1.1, v := p.1.2, weight := (p.2 : ℤ) } : WeightedEdge)).filter
          (fun e => decide ((e.u = u.val ∧ e.v = v.val) ∨ (e.u = v.val ∧ e.v = u.val))) |>.map
          WeightedEdge.weight).sum = (w0 : ℤ) := by
      rw [List.filter_map, List.map_map, List.filter_filter]
      simp only [Function.comp_def]
      have hpred : ∀ p ∈ (edgePairs n).zip ws,
          (decide ((p.1.1 = u.val ∧ p.1.2 = v.val) ∨ (p.1.1 = v.val ∧ p.1.2 = u.val)) &&
            decide (0 < p.2)) =
          (decide (p = ((min u.val v.val, max u.val v.val), w0)) && decide (0 < p.2)) := by
        intro p hp
        congr 1
        exact decide_eq_decide.mpr (hmatch_iff p hp)
      rw [List.filter_congr hpred]
      by_cases hw0 : 0 < w0
      · have hfilt : ((edgePairs n).zip ws).filter
            (fun p => decide (p = ((min u.val v.val, max u.val v.val), w0)) && decide (0 < p.2)) =
            [((min u.val v.val, max u.val v.val), w0)] := by
          have h1 : ∀ p ∈ (edgePairs n).zip ws,
              (decide (p = ((min u.val v.val, max u.val v.val), w0)) && decide (0 < p.2)) =
              decide (p = ((min u.val v.val, max u.val v.val), w0)) := by
            intro p _
            by_cases hpe : p = ((min u.val v.val, max u.val v.val), w0)
            · subst hpe; simp [hw0]
            · simp [hpe]
          rw [List.filter_congr h1]
          exact nodup_filter_eq_singleton hnodup_zip hmem_zip
        rw [hfilt]; simp
      · have hw0_zero : w0 = 0 := by omega
        have hfilt : ((edgePairs n).zip ws).filter
            (fun p => decide (p = ((min u.val v.val, max u.val v.val), w0)) && decide (0 < p.2)) = [] := by
          rw [List.filter_eq_nil_iff]
          intro p _ h
          simp only [Bool.and_eq_true, decide_eq_true_eq] at h
          rw [h.1, hw0_zero] at h
          omega
        rw [hfilt, hw0_zero]; simp
    rw [hsum_eq]
    have hnat : natEdgeVec n ws s(u, v) = (w0 : ℝ) := by
      unfold natEdgeVec
      rw [edgeVec_mk]
      unfold edgeEntry
      simp only [huv, ↓reduceIte]
      have hlt_map : idx < (ws.map (Nat.cast : ℕ → ℚ)).length := by
        rw [List.length_map]; omega
      rw [List.getD_eq_getElem _ _ hlt_map, List.getElem_map]
      simp [w0]
    rw [hnat]
    norm_cast

/-- **Matrix–Tree bridge**: for any `ws : List ℕ` of length `(edgePairs n).length` and any loopless
`E ⊆ completeEdges (Fin n)` such that `natEdgeVec n ws` vanishes outside `E`,
`((wgOfWeights n ws).weightedSpanningTreeCount : ℝ) = ∑ T ∈ spanningTrees E, treeWeight (natEdgeVec n ws) T`. -/
theorem wgOfWeights_spanningTreeCount_eq {n : ℕ} {ws : List ℕ}
    (hlen : ws.length = (edgePairs n).length) {E : Finset (Sym2 (Fin n))}
    (hE : E ⊆ completeEdges (Fin n)) (hzero : ∀ e ∉ E, natEdgeVec n ws e = 0) :
    ((wgOfWeights n ws).weightedSpanningTreeCount : ℝ) =
      ∑ T ∈ spanningTrees E, treeWeight (natEdgeVec n ws) T := by
  classical
  set WG := wgOfWeights n ws
  set Epos := posSupportEdges (natEdgeVec n ws)
  -- Step 1: Show `∑ T ∈ spanningTrees E, treeWeight = ∑ T ∈ spanningTrees Epos, treeWeight`.
  have hEpos_sub : Epos ⊆ E := by
    intro e he
    by_contra hnot
    have h0 := hzero e hnot
    have hpos := (mem_posSupportEdges.mp he).2
    linarith
  have hsum_E_eq_Epos :
      ∑ T ∈ spanningTrees E, treeWeight (natEdgeVec n ws) T =
      ∑ T ∈ spanningTrees Epos, treeWeight (natEdgeVec n ws) T := by
    symm
    refine sum_subset ?_ fun T hT hnot => ?_
    · intro T hT
      have hTtree : IsSpanningTree Epos T :=
        (by simpa [spanningTrees] using hT : T ⊆ Epos ∧ IsSpanningTree Epos T).2
      simp only [spanningTrees, mem_filter, mem_powerset]
      exact ⟨hTtree.1.trans hEpos_sub, hTtree.1.trans hEpos_sub, hTtree.2⟩
    · have hTtree : IsSpanningTree E T :=
        (by simpa [spanningTrees] using hT : T ⊆ E ∧ IsSpanningTree E T).2
      have hnot_sub : ¬ T ⊆ Epos := fun hsub =>
        hnot (by simp only [spanningTrees, mem_filter, mem_powerset]; exact ⟨hsub, hsub, hTtree.2⟩)
      rw [Finset.not_subset] at hnot_sub
      obtain ⟨e, heT, henot⟩ := hnot_sub
      have hnd : ¬ e.IsDiag := mem_completeEdges.mp (hE (hTtree.1 heT))
      have hw0 : natEdgeVec n ws e = 0 := by
        have hle : natEdgeVec n ws e ≤ 0 := by
          by_contra hpos
          push Not at hpos
          exact henot (mem_posSupportEdges.mpr ⟨hnd, hpos⟩)
        exact le_antisymm hle (natEdgeVec_nonneg n ws e)
      exact prod_eq_zero heT hw0
  rw [hsum_E_eq_Epos]
  -- Step 2: Rewrite `WG.weightedSpanningTreeCount` via `weightedSpanningTreeCount_eq_finsum`.
  rw [WeightedGraph.weightedSpanningTreeCount_eq_finsum]
  -- Equivalence `{v // v ∈ WG.vertices} ≃ Fin n`.
  let eV : {v // v ∈ WG.vertices} ≃ Fin n :=
    { toFun := fun x => ⟨x.1, List.mem_range.mp x.2⟩
      invFun := fun i => ⟨i.1, List.mem_range.mpr i.2⟩
      left_inv := fun _ => Subtype.ext rfl
      right_inv := fun _ => Fin.ext rfl }
  -- Characterize adjacency of `WG.toGraph.induced` via `Epos`.
  have hadj_iff : ∀ u v : {v // v ∈ WG.vertices},
      WG.toGraph.induced.Adj u v ↔ (graphOf Epos).Adj (eV u) (eV v) := by
    intro u v
    rw [graphOf_adj_iff]
    constructor
    · intro hadj
      have huv_ne : eV u ≠ eV v := fun h => hadj.ne (eV.injective h)
      have hne_val : u.1 ≠ v.1 := fun h => huv_ne (Fin.ext h)
      -- `WG.toGraph.induced.Adj u v` implies `(u.1, v.1)` or `(v.1, u.1)` is in `WG.toGraph.edges`,
      -- hence `0 < ws[idx]`, hence `0 < natEdgeVec n ws s(eV u, eV v)`.
      have hadj' : WG.toGraph.toSimpleGraph.Adj u.1 v.1 := hadj
      rw [Cslib.Complexity.Graph.toSimpleGraph_adj] at hadj'
      have hmem_e : (u.1, v.1) ∈ WG.toGraph.edges ∨ (v.1, u.1) ∈ WG.toGraph.edges := hadj'.2
      have hpos_wt : 0 < natEdgeVec n ws s(eV u, eV v) := by
        rw [← wgOfWeights_pairWeight hlen (eV u) (eV v)]
        have hpos_int : (0 : ℤ) < WG.pairWeight u.1 v.1 := by
          -- Every edge in `WG.edges` has strictly positive weight, and at least one matches `(u.1, v.1)`.
          unfold WeightedGraph.pairWeight
          simp only [hne_val, ↓reduceIte]
          have hmem_ed : ∃ e ∈ WG.edges, (e.u = u.1 ∧ e.v = v.1) ∨ (e.u = v.1 ∧ e.v = u.1) := by
            rcases hmem_e with h | h <;>
            · rcases List.mem_map.mp h with ⟨e, he, hp⟩
              refine ⟨e, he, ?_⟩
              have h1 := congrArg Prod.fst hp
              have h2 := congrArg Prod.snd hp
              tauto
          obtain ⟨e₀, he₀_mem, he₀_match⟩ := hmem_ed
          have hpos_all : ∀ e ∈ WG.edges, (0 : ℤ) < e.weight := by
            intro e he
            simp only [WG, wgOfWeights, List.mem_map, List.mem_filter, decide_eq_true_eq] at he
            rcases he with ⟨p, ⟨_, hp⟩, rfl⟩
            dsimp only
            exact_mod_cast hp
          have hfilt_mem : e₀ ∈ WG.edges.filter fun e =>
              decide ((e.u = u.1 ∧ e.v = v.1) ∨ (e.u = v.1 ∧ e.v = u.1)) :=
            List.mem_filter.mpr ⟨he₀_mem, decide_eq_true he₀_match⟩
          have hsum_pos : ∀ (l : List WeightedEdge), (∀ e ∈ l, (0 : ℤ) < e.weight) →
              e₀ ∈ l → (0 : ℤ) < (l.map WeightedEdge.weight).sum := by
            intro l hl hm
            induction l with
            | nil => simp at hm
            | cons a l ih =>
              simp only [List.map_cons, List.sum_cons]
              have ha : 0 < a.weight := hl a (List.mem_cons_self ..)
              have htail_nn : 0 ≤ (l.map WeightedEdge.weight).sum :=
                List.sum_nonneg fun x hx => by
                  rcases List.mem_map.mp hx with ⟨e, he, rfl⟩
                  exact (hl e (List.mem_cons_of_mem _ he)).le
              linarith
          exact hsum_pos _ (fun e he => hpos_all e (List.mem_of_mem_filter he)) hfilt_mem
        exact_mod_cast hpos_int
      exact ⟨mem_posSupportEdges.mpr ⟨by simp [Sym2.mk_isDiag_iff, huv_ne], hpos_wt⟩, huv_ne⟩
    · rintro ⟨hmem, huv_ne⟩
      have hpos_wt : 0 < natEdgeVec n ws s(eV u, eV v) := (mem_posSupportEdges.mp hmem).2
      rw [← wgOfWeights_pairWeight hlen (eV u) (eV v)] at hpos_wt
      have hpw_ne : WG.pairWeight u.1 v.1 ≠ 0 := by
        intro h0
        change (0 : ℝ) < (WG.pairWeight u.1 v.1 : ℝ) at hpos_wt
        rw [h0] at hpos_wt
        norm_num at hpos_wt
      have hne_val : u.1 ≠ v.1 := fun h => huv_ne (Fin.ext h)
      change WG.toGraph.toSimpleGraph.Adj u.1 v.1
      rw [Cslib.Complexity.Graph.toSimpleGraph_adj]
      refine ⟨hne_val, ?_⟩
      -- Since `WG.pairWeight u.1 v.1 ≠ 0`, the filtered list is nonempty, giving an edge in `WG.toGraph.edges`.
      unfold WeightedGraph.pairWeight at hpw_ne
      simp only [hne_val, ↓reduceIte] at hpw_ne
      have hne_nil : (WG.edges.filter fun e =>
          decide ((e.u = u.1 ∧ e.v = v.1) ∨ (e.u = v.1 ∧ e.v = u.1))) ≠ [] := by
        intro hnil; rw [hnil] at hpw_ne; exact hpw_ne rfl
      obtain ⟨e₀, he₀⟩ := List.exists_mem_of_ne_nil _ hne_nil
      rcases List.mem_filter.mp he₀ with ⟨he₀_mem, he₀_dec⟩
      rcases of_decide_eq_true he₀_dec with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · left; exact List.mem_map.mpr ⟨e₀, he₀_mem, Prod.ext h1 h2⟩
      · right; exact List.mem_map.mpr ⟨e₀, he₀_mem, Prod.ext h1 h2⟩
  -- Step 3: Reindex the `finsum` over `SimpleGraph {v // v ∈ WG.vertices}` to `spanningTrees Epos`.
  let φ : SimpleGraph {v // v ∈ WG.vertices} → Finset (Sym2 (Fin n)) :=
    fun T => (T.map eV.toEmbedding).edgeFinset
  have hfinsum_eq :
      (∑ᶠ (T : SimpleGraph {v // v ∈ WG.vertices}) (_ : T ≤ WG.toGraph.induced ∧ T.IsTree),
        ∏ᶠ e ∈ T.edgeSet, WG.symWeight (e.map Subtype.val)) =
      ∑ T ∈ (univ : Finset (SimpleGraph {v // v ∈ WG.vertices})).filter
          (fun T => T ≤ WG.toGraph.induced ∧ T.IsTree),
        ∏ e ∈ T.edgeFinset, WG.symWeight (e.map Subtype.val) := by
    rw [finsum_eq_sum_of_fintype, sum_filter]
    refine sum_congr rfl fun T _ => ?_
    by_cases hcond : T ≤ WG.toGraph.induced ∧ T.IsTree
    · simp only [hcond, and_self, ↓reduceIte, finsum_true]
      rw [← SimpleGraph.coe_edgeFinset, finprod_mem_coe_finset]
    · simp only [hcond, ↓reduceIte, finsum_false]
  rw [hfinsum_eq, Int.cast_sum]
  refine Finset.sum_bij (fun T _ => φ T) ?_ ?_ ?_ ?_
  · intro T hT
    rcases (mem_filter.mp hT).2 with ⟨hle, htree⟩
    have hiso : T ≃g T.map eV.toEmbedding := SimpleGraph.Iso.map eV T
    have htree' : (T.map eV.toEmbedding).IsTree := hiso.isTree_iff.mp htree
    have hsub : φ T ⊆ Epos := by
      intro e he
      rw [SimpleGraph.mem_edgeFinset] at he
      induction e using Sym2.ind with
      | _ a b =>
        have hadj : (T.map eV.toEmbedding).Adj a b := he
        rcases hadj with ⟨_, u, v, huv, rfl, rfl⟩
        exact (graphOf_adj_iff.mp ((hadj_iff u v).mp (hle huv))).1
    have hfrom : SimpleGraph.fromEdgeSet ((φ T : Finset (Sym2 (Fin n))) : Set (Sym2 (Fin n))) =
        T.map eV.toEmbedding := by
      rw [SimpleGraph.coe_edgeFinset, SimpleGraph.fromEdgeSet_edgeSet]
    simp only [spanningTrees, mem_filter, mem_powerset]
    exact ⟨hsub, hsub, by rwa [hfrom]⟩
  · intro T₁ _ T₂ _ heq
    have hedge : (T₁.map eV.toEmbedding).edgeSet = (T₂.map eV.toEmbedding).edgeSet := by
      rw [← SimpleGraph.coe_edgeFinset, ← SimpleGraph.coe_edgeFinset]
      exact congrArg (fun s : Finset (Sym2 (Fin n)) => (s : Set (Sym2 (Fin n)))) heq
    have hmap_eq : T₁.map eV.toEmbedding = T₂.map eV.toEmbedding :=
      SimpleGraph.edgeSet_injective hedge
    ext u v
    have hiff : (T₁.map eV.toEmbedding).Adj (eV u) (eV v) ↔
        (T₂.map eV.toEmbedding).Adj (eV u) (eV v) := by rw [hmap_eq]
    have h1 := (SimpleGraph.Iso.map eV T₁).map_rel_iff (a := u) (b := v)
    have h2 := (SimpleGraph.Iso.map eV T₂).map_rel_iff (a := u) (b := v)
    exact h1.symm.trans (hiff.trans h2)
  · intro S hS
    have hStree : IsSpanningTree Epos S :=
      (by simpa [spanningTrees] using hS : S ⊆ Epos ∧ IsSpanningTree Epos S).2
    let T : SimpleGraph {v // v ∈ WG.vertices} := (graphOf S).comap eV.toEmbedding
    have hiso : T ≃g graphOf S :=
      { toEquiv := eV
        map_rel_iff' := Iff.rfl }
    have hmapT : T.map eV.toEmbedding = graphOf S := by
      ext a b
      simp only [T, Equiv.coe_toEmbedding]
      constructor
      · rintro ⟨_, u, v, huv, rfl, rfl⟩; exact huv
      · intro hab; exact ⟨hab.ne, eV.symm a, eV.symm b, by simpa using hab, eV.apply_symm_apply a, eV.apply_symm_apply b⟩
    have hTle : T ≤ WG.toGraph.induced := fun u v huv =>
      (hadj_iff u v).mpr (graphOf_mono hStree.1 huv)
    have hTtree : T.IsTree := hiso.isTree_iff.mpr hStree.2
    refine ⟨T, mem_filter.mpr ⟨mem_univ _, hTle, hTtree⟩, ?_⟩
    show (T.map eV.toEmbedding).edgeFinset = S
    ext e
    rw [SimpleGraph.mem_edgeFinset, hmapT, ← SimpleGraph.mem_edgeFinset,
      graphOf_edgeFinset fun e he => (mem_posSupportEdges.mp (hStree.1 he)).1]
  · intro T _
    rw [Int.cast_prod]
    unfold treeWeight
    refine Finset.prod_bij (fun e _ => e.map eV) ?_ ?_ ?_ ?_
    · intro e he
      rw [SimpleGraph.mem_edgeFinset] at he ⊢
      induction e using Sym2.ind with
      | _ u v =>
        exact ⟨eV.injective.ne he.ne, u, v, he, rfl, rfl⟩
    · intro e₁ _ e₂ _ h
      exact Sym2.map.injective eV.injective h
    · intro e he
      rw [SimpleGraph.mem_edgeFinset] at he
      induction e using Sym2.ind with
      | _ a b =>
        rcases he with ⟨_, u, v, huv, rfl, rfl⟩
        exact ⟨s(u, v), SimpleGraph.mem_edgeFinset.mpr huv, rfl⟩
    · intro e _
      induction e using Sym2.ind with
      | _ u v =>
        change (WG.symWeight s(u.1, v.1) : ℝ) = natEdgeVec n ws s(eV u, eV v)
        rw [WeightedGraph.symWeight_mk]
        exact wgOfWeights_pairWeight hlen (eV u) (eV v)

/-- Deleting edge `j` from `ws` computes the weighted spanning-tree sum over trees not containing
`edgeOfIdx n j`. -/
theorem wgOfWeights_delete_eq {n : ℕ} {ws : List ℕ}
    (hlen : ws.length = (edgePairs n).length) {E : Finset (Sym2 (Fin n))}
    (hE : E ⊆ completeEdges (Fin n)) (hzero : ∀ e ∉ E, natEdgeVec n ws e = 0)
    (j : Fin (edgePairs n).length) :
    ((wgOfWeights n (listSet ws j.val 0)).weightedSpanningTreeCount : ℝ) =
      ∑ T ∈ spanningTrees E, if edgeOfIdx n j ∉ T then treeWeight (natEdgeVec n ws) T else 0 := by
  have hlen' : (listSet ws j.val 0).length = (edgePairs n).length := by simp [hlen]
  have hzero' : ∀ e ∉ E, natEdgeVec n (listSet ws j.val 0) e = 0 := by
    intro e he
    rw [natEdgeVec_listSet hlen j 0]
    by_cases hje : e = edgeOfIdx n j
    · subst hje; simp
    · rw [Function.update_of_ne hje]; exact hzero e he
  rw [wgOfWeights_spanningTreeCount_eq hlen' hE hzero', natEdgeVec_listSet hlen j 0]
  refine sum_congr rfl fun T _ => ?_
  by_cases hj : edgeOfIdx n j ∈ T
  · simp only [hj, not_true_eq_false, ↓reduceIte]
    exact prod_eq_zero hj (by simp)
  · simp only [hj, not_false_eq_true, ↓reduceIte]
    exact prod_congr rfl fun a ha => Function.update_of_ne (fun h : a = edgeOfIdx n j => hj (h ▸ ha)) _ _

/-! ### Polynomial-time computability -/

theorem computableInPolyTime_listSet :
    ComputableInPolyTime (fun p : (List ℕ × ℕ) × ℕ => listSet p.1.1 p.1.2 p.2)
      (encPair (encPair (encList encNat) encUnary) encUnary) (encList encNat) := by
  unfold listSet
  have hzip : ComputableInPolyTime (fun p : (List ℕ × ℕ) × ℕ => p.1.1.zipIdx)
      (encPair (encPair (encList encNat) encUnary) encUnary)
      (encList (encPair encNat encUnary)) :=
    (ComputableInPolyTime.zipIdx encNat).comp'
      ((ComputableInPolyTime.fst (encList encNat) encUnary).comp'
        (ComputableInPolyTime.fst _ _))
  refine ComputableInPolyTime.mapWithInput hzip ?_
  have hcond : ComputableInPolyTime
      (fun x : ((List ℕ × ℕ) × ℕ) × (ℕ × ℕ) => decide (x.2.2 = x.1.1.2))
      (encPair (encPair (encPair (encList encNat) encUnary) encUnary) (encPair encNat encUnary))
      encBool := by
    have hl : ComputableInPolyTime (fun x : ((List ℕ × ℕ) × ℕ) × (ℕ × ℕ) => x.2.2)
        (encPair (encPair (encPair (encList encNat) encUnary) encUnary) (encPair encNat encUnary))
        encUnary :=
      (ComputableInPolyTime.snd encNat encUnary).comp' (ComputableInPolyTime.snd _ _)
    have hr : ComputableInPolyTime (fun x : ((List ℕ × ℕ) × ℕ) × (ℕ × ℕ) => x.1.1.2)
        (encPair (encPair (encPair (encList encNat) encUnary) encUnary) (encPair encNat encUnary))
        encUnary :=
      (ComputableInPolyTime.snd (encList encNat) encUnary).comp'
        ((ComputableInPolyTime.fst (encPair (encList encNat) encUnary) encUnary).comp'
          (ComputableInPolyTime.fst _ _))
    exact (ComputableInPolyTime.beq hl hr).of_enc_eq fun x =>
      congrArg encBool (by by_cases h : x.2.2 = x.1.1.2 <;> simp [h])
  have hyes : ComputableInPolyTime (fun x : ((List ℕ × ℕ) × ℕ) × (ℕ × ℕ) => x.1.2)
      (encPair (encPair (encPair (encList encNat) encUnary) encUnary) (encPair encNat encUnary))
      encNat :=
    ComputableInPolyTime.unary_to_binary.comp'
      ((ComputableInPolyTime.snd (encPair (encList encNat) encUnary) encUnary).comp'
        (ComputableInPolyTime.fst _ _))
  have hno : ComputableInPolyTime (fun x : ((List ℕ × ℕ) × ℕ) × (ℕ × ℕ) => x.2.1)
      (encPair (encPair (encPair (encList encNat) encUnary) encUnary) (encPair encNat encUnary))
      encNat :=
    (ComputableInPolyTime.fst encNat encUnary).comp' (ComputableInPolyTime.snd _ _)
  exact ComputableInPolyTime.ite_decide hcond hyes hno

theorem computableInPolyTime_listSet_bin :
    ComputableInPolyTime (fun p : (List ℕ × ℕ) × ℕ => listSet p.1.1 p.1.2 p.2)
      (encPair (encPair (encList encNat) encUnary) encNat) (encList encNat) := by
  unfold listSet
  have hzip : ComputableInPolyTime (fun p : (List ℕ × ℕ) × ℕ => p.1.1.zipIdx)
      (encPair (encPair (encList encNat) encUnary) encNat)
      (encList (encPair encNat encUnary)) :=
    (ComputableInPolyTime.zipIdx encNat).comp'
      ((ComputableInPolyTime.fst (encList encNat) encUnary).comp'
        (ComputableInPolyTime.fst _ _))
  refine ComputableInPolyTime.mapWithInput hzip ?_
  have hcond : ComputableInPolyTime
      (fun x : ((List ℕ × ℕ) × ℕ) × (ℕ × ℕ) => decide (x.2.2 = x.1.1.2))
      (encPair (encPair (encPair (encList encNat) encUnary) encNat) (encPair encNat encUnary))
      encBool := by
    have hl : ComputableInPolyTime (fun x : ((List ℕ × ℕ) × ℕ) × (ℕ × ℕ) => x.2.2)
        (encPair (encPair (encPair (encList encNat) encUnary) encNat) (encPair encNat encUnary))
        encUnary :=
      (ComputableInPolyTime.snd encNat encUnary).comp' (ComputableInPolyTime.snd _ _)
    have hr : ComputableInPolyTime (fun x : ((List ℕ × ℕ) × ℕ) × (ℕ × ℕ) => x.1.1.2)
        (encPair (encPair (encPair (encList encNat) encUnary) encNat) (encPair encNat encUnary))
        encUnary :=
      (ComputableInPolyTime.snd (encList encNat) encUnary).comp'
        ((ComputableInPolyTime.fst (encPair (encList encNat) encUnary) encNat).comp'
          (ComputableInPolyTime.fst _ _))
    exact (ComputableInPolyTime.beq hl hr).of_enc_eq fun x =>
      congrArg encBool (by by_cases h : x.2.2 = x.1.1.2 <;> simp [h])
  have hyes : ComputableInPolyTime (fun x : ((List ℕ × ℕ) × ℕ) × (ℕ × ℕ) => x.1.2)
      (encPair (encPair (encPair (encList encNat) encUnary) encNat) (encPair encNat encUnary))
      encNat :=
    (ComputableInPolyTime.snd (encPair (encList encNat) encUnary) encNat).comp'
      (ComputableInPolyTime.fst _ _)
  have hno : ComputableInPolyTime (fun x : ((List ℕ × ℕ) × ℕ) × (ℕ × ℕ) => x.2.1)
      (encPair (encPair (encPair (encList encNat) encUnary) encNat) (encPair encNat encUnary))
      encNat :=
    (ComputableInPolyTime.fst encNat encUnary).comp' (ComputableInPolyTime.snd _ _)
  exact ComputableInPolyTime.ite_decide hcond hyes hno

theorem computableInPolyTime_wgOfWeights :
    ComputableInPolyTime (fun p : ℕ × List ℕ => wgOfWeights p.1 p.2)
      (encPair encUnary (encList encNat)) encWeightedGraph := by
  have hverts : ComputableInPolyTime (fun p : ℕ × List ℕ => List.range p.1)
      (encPair encUnary (encList encNat)) (encList encNat) :=
    (ComputableInPolyTime.map ComputableInPolyTime.unary_to_binary).comp'
      (ComputableInPolyTime.range.comp' (ComputableInPolyTime.fst encUnary (encList encNat)))
      |>.of_enc_eq fun p => by simp
  have hpairs : ComputableInPolyTime (fun p : ℕ × List ℕ => edgePairs p.1)
      (encPair encUnary (encList encNat)) (encList (encPair encUnary encUnary)) :=
    computableInPolyTime_edgePairs.comp' (ComputableInPolyTime.fst encUnary (encList encNat))
  have hzip : ComputableInPolyTime (fun p : ℕ × List ℕ => (edgePairs p.1).zip p.2)
      (encPair encUnary (encList encNat)) (encList (encPair (encPair encUnary encUnary) encNat)) :=
    (ComputableInPolyTime.zip (encPair encUnary encUnary) encNat).comp'
      (hpairs.prod (ComputableInPolyTime.snd encUnary (encList encNat)))
  have hfilt : ComputableInPolyTime
      (fun p : ℕ × List ℕ => ((edgePairs p.1).zip p.2).filter fun q => decide (0 < q.2))
      (encPair encUnary (encList encNat)) (encList (encPair (encPair encUnary encUnary) encNat)) := by
    have hpos : ComputableInPolyTime (fun q : (ℕ × ℕ) × ℕ => decide (0 < q.2))
        (encPair (encPair encUnary encUnary) encNat) encBool := by
      have hz := ComputableInPolyTime.const (encIn := encPair (encPair encUnary encUnary) encNat)
        (encOut := encNat) (0 : ℕ)
      exact ComputableInPolyTime.binary_lt' hz (ComputableInPolyTime.snd _ _)
    exact (ComputableInPolyTime.filter hpos).comp' hzip
  have hedges : ComputableInPolyTime
      (fun p : ℕ × List ℕ =>
        (((edgePairs p.1).zip p.2).filter fun q => decide (0 < q.2)).map
          fun q => ({ u := q.1.1, v := q.1.2, weight := (q.2 : ℤ) } : WeightedEdge))
      (encPair encUnary (encList encNat)) (encList encWeightedEdge) := by
    have hmk : ComputableInPolyTime
        (fun q : (ℕ × ℕ) × ℕ => ({ u := q.1.1, v := q.1.2, weight := (q.2 : ℤ) } : WeightedEdge))
        (encPair (encPair encUnary encUnary) encNat) encWeightedEdge := by
      have hu : ComputableInPolyTime (fun q : (ℕ × ℕ) × ℕ => q.1.1)
          (encPair (encPair encUnary encUnary) encNat) encNat :=
        ComputableInPolyTime.unary_to_binary.comp'
          ((ComputableInPolyTime.fst encUnary encUnary).comp' (ComputableInPolyTime.fst _ _))
      have hv : ComputableInPolyTime (fun q : (ℕ × ℕ) × ℕ => q.1.2)
          (encPair (encPair encUnary encUnary) encNat) encNat :=
        ComputableInPolyTime.unary_to_binary.comp'
          ((ComputableInPolyTime.snd encUnary encUnary).comp' (ComputableInPolyTime.fst _ _))
      have hw : ComputableInPolyTime (fun q : (ℕ × ℕ) × ℕ => (q.2 : ℤ))
          (encPair (encPair encUnary encUnary) encNat) encIntBin :=
        ComputableInPolyTime.intBin_natCast.comp' (ComputableInPolyTime.snd _ _)
      fun_prop
    exact (ComputableInPolyTime.map hmk).comp' hfilt
  unfold wgOfWeights
  fun_prop

/-- Evaluating `(wgOfWeights n ws).weightedSpanningTreeCount` is computable in polynomial time. -/
theorem computableInPolyTime_treeCount :
    ComputableInPolyTime
      (fun p : ℕ × List ℕ => (wgOfWeights p.1 p.2).weightedSpanningTreeCount)
      (encPair encUnary (encList encNat)) encIntBin :=
  WeightedGraph.computableInPolyTime_weightedSpanningTreeCount.comp'
    computableInPolyTime_wgOfWeights

end MetricTSP
