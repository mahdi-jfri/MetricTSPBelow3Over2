module

public import MetricTSP.Algorithm.Sample
public import MetricTSP.Basic.SpanningTrees
import MetricTSP.Algorithm.SampleContract
import MetricTSP.Algorithm.SamplePartition

/-!
# Correctness of sequential spanning-tree sampling

This file proves that every deterministic run of `MetricTSP.sampleTree n t w r` produces a valid
spanning tree of `E` whenever `E ⊆ completeEdges (Fin n)` is connected (has at least one spanning
tree) and `edgeVec n w` is positive on `E` and zero on `completeEdges (Fin n) \ E`.

## Main results

* `MetricTSP.sampleTree_pairs_lt`: every output pair `(u, v) ∈ sampleTree n t w r` satisfies
  `u < v ∧ v < n`.
* `MetricTSP.sampleTree_isSpanningTree`: for `E ⊆ completeEdges (Fin n)` with a spanning tree and
  `edgeVec n w` positive on `E` and zero on `completeEdges (Fin n) \ E`, every random bit string
  `r` yields `IsSpanningTree E (treeEdges n (sampleTree n t w r))`.
-/

namespace MetricTSP

open Finset

/-! ### Output pairs satisfy `u < v < n` -/

private lemma foldl_sampleStep_chosen_sub {n t twoPowT : ℕ} {L : List (ℕ × ℕ)} {st : SampleState}
    (hL : ∀ p ∈ L, p.1 < p.2 ∧ p.2 < n)
    (hch : ∀ p ∈ st.chosen, p.1 < p.2 ∧ p.2 < n) :
    ∀ p ∈ (L.foldl (sampleStep t twoPowT) st).chosen, p.1 < p.2 ∧ p.2 < n := by
  induction L generalizing st with
  | nil => exact hch
  | cons orig rest ih =>
    simp only [List.foldl_cons]
    refine ih (fun q hq => hL q (List.mem_cons_of_mem _ hq)) ?_
    cases hrem : st.remEdges with
    | nil => simpa [sampleStep, hrem] using hch
    | cons e es =>
      simp only [sampleStep, hrem]
      split_ifs
      · intro p hp
        rcases List.mem_cons.mp hp with rfl | hp'
        · exact hL p List.mem_cons_self
        · exact hch p hp'
      · exact hch

public section

/-- Every pair `(u, v)` returned by `sampleTree n t w r` satisfies `u < v ∧ v < n`. -/
theorem sampleTree_pairs_lt (n t : ℕ) (w : List ℚ) (r : List Bool)
    {u v : ℕ} (h : (u, v) ∈ sampleTree n t w r) : u < v ∧ v < n := by
  unfold sampleTree at h
  rw [List.mem_reverse] at h
  exact foldl_sampleStep_chosen_sub (fun p hp => mem_edgePairs_iff.mp hp) (by simp) (u, v) h

end

/-! ### Sign properties of `clearedWeightFn` -/

private lemma clearedWeightFn_pos_of_pos {n : ℕ} {w : List ℚ} {e : Sym2 (Fin n)}
    (hpos : 0 < edgeVec n w e) : 0 < clearedWeightFn n w e := by
  have hD : (0 : ℝ) < (commonDenom (padWeights (edgePairs n).length w) : ℝ) :=
    Nat.cast_pos.mpr (commonDenom_pos _)
  have hmul : (0 : ℝ) < (clearedWeightFn n w e : ℝ) := by
    rw [clearedWeightFn_cast_real]
    exact mul_pos hD hpos
  exact Int.cast_pos.mp hmul

private lemma clearedWeightFn_eq_zero_of_zero {n : ℕ} {w : List ℚ} {e : Sym2 (Fin n)}
    (hzero : edgeVec n w e = 0) : clearedWeightFn n w e = 0 := by
  have hmul : (clearedWeightFn n w e : ℝ) = 0 := by
    rw [clearedWeightFn_cast_real, hzero, mul_zero]
  exact Int.cast_eq_zero.mp hmul

private lemma clearedWeightFn_nonneg_of_support {n : ℕ} {E : Finset (Sym2 (Fin n))} {w : List ℚ}
    (hpos : ∀ e ∈ E, 0 < edgeVec n w e)
    (hzero : ∀ e ∈ completeEdges (Fin n), e ∉ E → edgeVec n w e = 0)
    {e : Sym2 (Fin n)} (he : e ∈ completeEdges (Fin n)) :
    0 ≤ clearedWeightFn n w e := by
  by_cases hE : e ∈ E
  · exact (clearedWeightFn_pos_of_pos (hpos e hE)).le
  · rw [clearedWeightFn_eq_zero_of_zero (hzero e he hE)]

private lemma partition_nonneg {n : ℕ} {W : Sym2 (Fin n) → ℤ}
    (hW : ∀ e ∈ completeEdges (Fin n), 0 ≤ W e)
    {A : Finset (Sym2 (Fin n))} {verts : List ℕ} {rep : Fin n → ℕ}
    (hrep : IsForestRep n A verts rep)
    {L : List (ℕ × ℕ)} (hL_lt : ∀ p ∈ L, p.1 < n ∧ p.2 < n ∧ p.1 ≠ p.2)
    (hL_nodup : (pairEdgeList n L).Nodup)
    (hL_disj : Disjoint A (treeEdges n L)) :
    0 ≤ (Cslib.Complexity.WeightedGraph.mk verts (mappedEdges n rep W L)).weightedSpanningTreeCount := by
  classical
  rw [forest_contraction_partition W hrep hL_lt hL_nodup hL_disj]
  refine Finset.sum_nonneg fun F hF => Finset.prod_nonneg fun e he => hW e ?_
  have hst : IsSpanningTree (completeEdges (Fin n)) (A ∪ F) := (Finset.mem_filter.mp hF).2
  exact hst.1 (Finset.mem_union_right A he)

/-! ### Stepwise invariant for `sampleTree_isSpanningTree` -/

private lemma foldl_sampleStep_isSpanningTree {n t : ℕ} {E : Finset (Sym2 (Fin n))} {w : List ℚ}
    (hpos : ∀ e ∈ E, 0 < edgeVec n w e)
    (hzero : ∀ e ∈ completeEdges (Fin n), e ∉ E → edgeVec n w e = 0)
    {L : List (ℕ × ℕ)} {A : Finset (Sym2 (Fin n))} {rep : Fin n → ℕ} {st : SampleState}
    (hrep : IsForestRep n A st.verts rep)
    (hrem : st.remEdges = mappedEdges n rep (clearedWeightFn n w) L)
    (hch : treeEdges n st.chosen = A)
    (hAE : A ⊆ E)
    (hL_lt : ∀ p ∈ L, p.1 < n ∧ p.2 < n ∧ p.1 ≠ p.2)
    (hL_nodup : (pairEdgeList n L).Nodup)
    (hL_disj : Disjoint A (treeEdges n L))
    (hZpos : 0 < (Cslib.Complexity.WeightedGraph.mk st.verts st.remEdges).weightedSpanningTreeCount) :
    IsSpanningTree E (treeEdges n (L.foldl (sampleStep t (2 ^ t)) st).chosen) := by
  let W := clearedWeightFn n w
  have hW_nonneg : ∀ e ∈ completeEdges (Fin n), 0 ≤ W e :=
    fun e he => clearedWeightFn_nonneg_of_support hpos hzero he
  induction L generalizing A rep st with
  | nil =>
    simp only [List.foldl_nil, hch]
    rw [hrem, forest_contraction_partition W hrep hL_lt hL_nodup hL_disj] at hZpos
    simp only [treeEdges_nil, Finset.powerset_empty, Finset.sum_filter, Finset.sum_singleton,
      Finset.union_empty, Finset.prod_empty] at hZpos
    have hst : IsSpanningTree (completeEdges (Fin n)) A := by
      by_contra hnst
      simp [hnst] at hZpos
    exact ⟨hAE, hst.2⟩
  | cons p rest ih =>
    rcases p with ⟨u, v⟩
    rcases hL_lt (u, v) List.mem_cons_self with ⟨hu, hv, huv⟩
    let uF : Fin n := ⟨u, hu⟩
    let vF : Fin n := ⟨v, hv⟩
    have huvF : uF ≠ vF := fun h => huv (congrArg Fin.val h)
    have he_comp : s(uF, vF) ∈ completeEdges (Fin n) := by simp [completeEdges, huvF]
    have hrest_lt : ∀ q ∈ rest, q.1 < n ∧ q.2 < n ∧ q.1 ≠ q.2 :=
      fun q hq => hL_lt q (List.mem_cons_of_mem _ hq)
    have hpe : pairEdgeList n ((u, v) :: rest) = s(uF, vF) :: pairEdgeList n rest := by
      simp [pairEdgeList, hu, hv, uF, vF]
    rw [hpe, List.nodup_cons] at hL_nodup
    rcases hL_nodup with ⟨hnot_rest, hrest_nodup⟩
    have hnot_treeRest : s(uF, vF) ∉ treeEdges n rest := by
      rwa [treeEdges_eq_toFinset_pairEdgeList, List.mem_toFinset]
    have htree_cons : treeEdges n ((u, v) :: rest) = insert s(uF, vF) (treeEdges n rest) :=
      treeEdges_cons_of_lt hu hv rest
    have hrest_disj : Disjoint A (treeEdges n rest) := by
      rw [htree_cons] at hL_disj
      exact Disjoint.mono_right (Finset.subset_insert _ _) hL_disj
    have hmap_cons : mappedEdges n rep W ((u, v) :: rest) =
        ⟨rep uF, rep vF, W s(uF, vF)⟩ :: mappedEdges n rep W rest := by
      simp [mappedEdges, hu, hv, uF, vF]
    have hrem' : st.remEdges = ⟨rep uF, rep vF, W s(uF, vF)⟩ :: mappedEdges n rep W rest :=
      hrem.trans hmap_cons
    simp only [List.foldl_cons, sampleStep, hrem']
    let G : Cslib.Complexity.WeightedGraph :=
      ⟨st.verts, ⟨rep uF, rep vF, W s(uF, vF)⟩ :: mappedEdges n rep W rest⟩
    let G' : Cslib.Complexity.WeightedGraph := ⟨st.verts, mappedEdges n rep W rest⟩
    let Z : ℤ := G.weightedSpanningTreeCount
    let Z' : ℤ := G'.weightedSpanningTreeCount
    let b : ℕ := Cslib.BitString.binaryValue (st.remBits.take t)
    have hZ_gt : 0 < Z := by simpa [G, Z, hrem'] using hZpos
    have hb_lt : b < 2 ^ t :=
      lt_of_lt_of_le (Cslib.BitString.binaryValue_lt_two_pow _)
        (Nat.pow_le_pow_right (by omega) (List.length_take_le t st.remBits))
    have h2t_pos : (0 : ℤ) < ((2 ^ t : ℕ) : ℤ) := by positivity
    by_cases hcond : (decide (rep uF ≠ rep vF) &&
        decide ((b : ℤ) * Z < ((2 ^ t : ℕ) : ℤ) * (Z - Z'))) = true
    · have hcond' := hcond
      dsimp only [G, G', Z, Z', b] at hcond'
      simp only [hcond', ↓reduceIte]
      rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hcond
      rcases hcond with ⟨hne, hlt⟩
      have hdiff_pos : 0 < Z - Z' := by
        have hbZ : 0 ≤ (b : ℤ) * Z := mul_nonneg (Int.natCast_nonneg b) hZ_gt.le
        have hprod_pos : 0 < ((2 ^ t : ℕ) : ℤ) * (Z - Z') := lt_of_le_of_lt hbZ hlt
        exact (pos_iff_pos_of_mul_pos hprod_pos).mp h2t_pos
      have hcd := weightedSpanningTreeCount_cons_contract_delete st.verts
        (hrep.2.2.2.2.1 uF) (hrep.2.2.2.2.1 vF) hne (W s(uF, vF)) (mappedEdges n rep W rest)
      have hrep' := isForestRep_insert hrep hne
      have hce := contractEdges_mappedEdges (u' := rep uF) (v' := rep vF) rep W
        (fun q hq => ⟨(hrest_lt q hq).1, (hrest_lt q hq).2.1⟩)
      have hdisj' : Disjoint (insert s(uF, vF) A) (treeEdges n rest) :=
        Finset.disjoint_insert_left.mpr ⟨hnot_treeRest, hrest_disj⟩
      let Zcon : ℤ := (Cslib.Complexity.WeightedGraph.mk (contractVerts (rep vF) st.verts)
        (contractEdges (rep uF) (rep vF) (mappedEdges n rep W rest))).weightedSpanningTreeCount
      have hZcon_nonneg : 0 ≤ Zcon := by
        dsimp only [Zcon]
        rw [hce]
        exact partition_nonneg hW_nonneg hrep' hrest_lt hrest_nodup hdisj'
      have hmul_eq : Z - Z' = W s(uF, vF) * Zcon := by
        change G.weightedSpanningTreeCount - G'.weightedSpanningTreeCount = W s(uF, vF) * Zcon
        linarith
      have hmul_pos : 0 < W s(uF, vF) * Zcon := hmul_eq ▸ hdiff_pos
      have hWe_pos : 0 < W s(uF, vF) := by
        have hWe_nn : 0 ≤ W s(uF, vF) := hW_nonneg _ he_comp
        rcases eq_or_lt_of_le hWe_nn with h0 | hpos'
        · rw [← h0, zero_mul] at hmul_pos; exact absurd hmul_pos (lt_irrefl 0)
        · exact hpos'
      have hZcon_pos : 0 < Zcon := (pos_iff_pos_of_mul_pos hmul_pos).mp hWe_pos
      have he_mem_E : s(uF, vF) ∈ E := by
        by_contra hnotE
        have h0 : W s(uF, vF) = 0 := clearedWeightFn_eq_zero_of_zero (hzero _ he_comp hnotE)
        omega
      refine ih hrep' hce ?_ (Finset.insert_subset he_mem_E hAE) hrest_lt hrest_nodup hdisj' hZcon_pos
      rw [treeEdges_cons_of_lt hu hv, hch]
    · have hcond' := hcond
      dsimp only [G, G', Z, Z', b] at hcond'
      simp only [hcond', Bool.false_eq_true, ↓reduceIte]
      have hZ'_pos : 0 < Z' := by
        by_cases hne : rep uF ≠ rep vF
        · have hnotlt : ¬ ((b : ℤ) * Z < ((2 ^ t : ℕ) : ℤ) * (Z - Z')) := by
            intro hlt
            exact hcond (by simp only [hne, hlt, ne_eq, not_false_eq_true, decide_true, Bool.and_self])
          have hle : ((2 ^ t : ℕ) : ℤ) * (Z - Z') ≤ (b : ℤ) * Z := not_lt.mp hnotlt
          have hlt2 : (b : ℤ) * Z < ((2 ^ t : ℕ) : ℤ) * Z :=
            mul_lt_mul_of_pos_right (Int.ofNat_lt.mpr hb_lt) hZ_gt
          have hlt3 : ((2 ^ t : ℕ) : ℤ) * (Z - Z') < ((2 ^ t : ℕ) : ℤ) * Z :=
            lt_of_le_of_lt hle hlt2
          have hlt4 : Z - Z' < Z := lt_of_mul_lt_mul_left hlt3 h2t_pos.le
          omega
        · push Not at hne
          have hloop := weightedSpanningTreeCount_cons_loop st.verts
            ⟨rep uF, rep vF, W s(uF, vF)⟩ (mappedEdges n rep W rest) hne
          change G.weightedSpanningTreeCount = G'.weightedSpanningTreeCount at hloop
          omega
      exact ih hrep rfl hch hAE hrest_lt hrest_nodup hrest_disj hZ'_pos

/-! ### Main spanning-tree correctness theorem -/

public section

/-- **Every run of `sampleTree` produces a spanning tree.**
For `E ⊆ completeEdges (Fin n)` containing at least one spanning tree and weights `w` with
`edgeVec n w e > 0` for `e ∈ E` and `edgeVec n w e = 0` for `e ∈ completeEdges (Fin n) \ E`,
every bit string `r` gives `IsSpanningTree E (treeEdges n (sampleTree n t w r))`. -/
theorem sampleTree_isSpanningTree {n t : ℕ} {E : Finset (Sym2 (Fin n))} {w : List ℚ}
    (hE : E ⊆ completeEdges (Fin n))
    (hpos : ∀ e ∈ E, 0 < edgeVec n w e)
    (hzero : ∀ e ∈ completeEdges (Fin n), e ∉ E → edgeVec n w e = 0)
    (hconn : ∃ T, IsSpanningTree E T)
    (r : List Bool) :
    IsSpanningTree E (treeEdges n (sampleTree n t w r)) := by
  classical
  unfold sampleTree
  rw [treeEdges_reverse]
  have hL_lt : ∀ p ∈ edgePairs n, p.1 < n ∧ p.2 < n ∧ p.1 ≠ p.2 := fun p hp => by
    rcases mem_edgePairs_iff.mp hp with ⟨h1, h2⟩
    exact ⟨lt_trans h1 h2, h2, Nat.ne_of_lt h1⟩
  have hrep0 := isForestRep_empty n
  have hrem0 := initWeightedEdges_eq_mappedEdges n w
  have hW_nonneg : ∀ e ∈ completeEdges (Fin n), 0 ≤ clearedWeightFn n w e :=
    fun e he => clearedWeightFn_nonneg_of_support hpos hzero he
  have hZ0_pos : 0 < (Cslib.Complexity.WeightedGraph.mk (List.range n)
      (initWeightedEdges n w)).weightedSpanningTreeCount := by
    rw [hrem0, forest_contraction_partition (clearedWeightFn n w) hrep0 hL_lt
      (pairEdgeList_edgePairs_nodup n) (Finset.disjoint_empty_left _)]
    obtain ⟨T, hTE, hTtree⟩ := hconn
    have hT_mem : T ∈ (treeEdges n (edgePairs n)).powerset.filter
        (fun F => IsSpanningTree (completeEdges (Fin n)) (∅ ∪ F)) := by
      simp only [Finset.mem_filter, Finset.mem_powerset, Finset.empty_union, treeEdges_edgePairs]
      exact ⟨hTE.trans hE, hTE.trans hE, hTtree⟩
    have hT_pos : 0 < ∏ e ∈ T, clearedWeightFn n w e :=
      Finset.prod_pos fun e he => clearedWeightFn_pos_of_pos (hpos e (hTE he))
    have hnonneg : ∀ F ∈ (treeEdges n (edgePairs n)).powerset.filter
        (fun F => IsSpanningTree (completeEdges (Fin n)) (∅ ∪ F)),
        0 ≤ ∏ e ∈ F, clearedWeightFn n w e := fun F hF => by
      refine Finset.prod_nonneg fun e he => hW_nonneg e ?_
      have hst := (Finset.mem_filter.mp hF).2
      exact hst.1 (by simpa using he)
    exact lt_of_lt_of_le hT_pos (Finset.single_le_sum hnonneg hT_mem)
  exact foldl_sampleStep_isSpanningTree hpos hzero hrep0 hrem0 (treeEdges_nil n)
    (Finset.empty_subset E) hL_lt (pairEdgeList_edgePairs_nodup n)
    (Finset.disjoint_empty_left _) hZ0_pos

end

end MetricTSP
