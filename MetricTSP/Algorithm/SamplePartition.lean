module

public import MetricTSP.Algorithm.Sample
public import MetricTSP.Basic.SpanningTrees
import MetricTSP.Algorithm.SampleContract
import Mathlib.Combinatorics.SimpleGraph.Finite

/-!
# Forest-contraction partition function for sequential spanning-tree sampling

This file connects the contracted `WeightedGraph` maintained by `MetricTSP.sampleTree` to
weighted sums of spanning trees of the complete graph on `Fin n`.

## Main definitions

* `MetricTSP.IsForestRep`: `(verts, rep)` represents the connected components of a forest
  `A ⊆ completeEdges (Fin n)`.
* `MetricTSP.mappedEdges`: map a list of original pairs `(u, v)` to `WeightedEdge`s under `rep`
  and integer edge weights `W`.
* `MetricTSP.clearedWeightFn`: the cleared-denominator integer weight function on `Sym2 (Fin n)`
  corresponding to `clearWeights n w`.

## Main results

* `MetricTSP.forest_contraction_partition`: for a forest `A` represented by `(verts, rep)` and
  remaining distinct edges `L` disjoint from `A`,
  `(⟨verts, mappedEdges n rep W L⟩).weightedSpanningTreeCount` equals the sum over all `F ⊆ L`
  such that `A ∪ F` is a spanning tree of `∏ e ∈ F, W e`.
* `MetricTSP.initWeightedEdges_eq_mappedEdges`: the initial edge list of `sampleTree` is
  `mappedEdges n Fin.val (clearedWeightFn n w) (edgePairs n)`.
* `MetricTSP.clearedWeightFn_cast_real`: `(clearedWeightFn n w e : ℝ) = D * edgeVec n w e`.
-/

namespace MetricTSP

open Finset

/-! ### Forest component representatives -/

@[expose] public section

/-- `(verts, rep)` represents the connected components of a forest `A ⊆ completeEdges (Fin n)`. -/
def IsForestRep (n : ℕ) (A : Finset (Sym2 (Fin n))) (verts : List ℕ) (rep : Fin n → ℕ) : Prop :=
  A ⊆ completeEdges (Fin n) ∧
  (SimpleGraph.fromEdgeSet (A : Set (Sym2 (Fin n)))).IsAcyclic ∧
  verts.Nodup ∧
  (∀ x ∈ verts, x < n) ∧
  (∀ x : Fin n, rep x ∈ verts) ∧
  (∀ (v : ℕ) (hv : v < n), v ∈ verts → rep ⟨v, hv⟩ = v) ∧
  (∀ x y : Fin n, rep x = rep y ↔
    (SimpleGraph.fromEdgeSet (A : Set (Sym2 (Fin n)))).Reachable x y)

/-- Map a list of original vertex pairs `(u, v)` to `WeightedEdge`s using component representatives
`rep` and integer weight function `W`. -/
def mappedEdges (n : ℕ) (rep : Fin n → ℕ) (W : Sym2 (Fin n) → ℤ)
    (L : List (ℕ × ℕ)) : List Cslib.Complexity.WeightedEdge :=
  L.map fun p =>
    if h : p.1 < n ∧ p.2 < n then
      ⟨rep ⟨p.1, h.1⟩, rep ⟨p.2, h.2⟩, W s(⟨p.1, h.1⟩, ⟨p.2, h.2⟩)⟩
    else ⟨0, 0, 0⟩

/-- Cleared-denominator integer edge weights on `Sym2 (Fin n)` matching `clearWeights n w`. -/
def clearedWeightFn (n : ℕ) (w : List ℚ) : Sym2 (Fin n) → ℤ :=
  let ws := padWeights (edgePairs n).length w
  let D := commonDenom ws
  Sym2.lift ⟨fun u v =>
    let q := edgeEntry n w u.1 v.1
    q.num * ((D / q.den : ℕ) : ℤ), fun u v => by simp [edgeEntry_comm]⟩

/-- Filter a list of pairs `(u, v)` to their valid `Sym2 (Fin n)` edges. -/
def pairEdgeList (n : ℕ) (L : List (ℕ × ℕ)) : List (Sym2 (Fin n)) :=
  L.filterMap fun p =>
    if h : p.1 < n ∧ p.2 < n then some s(⟨p.1, h.1⟩, ⟨p.2, h.2⟩) else none

end

/-! ### Basic lemmas on `treeEdges`, `pairEdgeList`, and `mappedEdges` -/

public section

lemma treeEdges_eq_toFinset_pairEdgeList (n : ℕ) (L : List (ℕ × ℕ)) :
    treeEdges n L = (pairEdgeList n L).toFinset := rfl

lemma treeEdges_nil (n : ℕ) : treeEdges n [] = ∅ := rfl

lemma treeEdges_cons_of_lt {n u v : ℕ} (hu : u < n) (hv : v < n) (L : List (ℕ × ℕ)) :
    treeEdges n ((u, v) :: L) = insert s(⟨u, hu⟩, ⟨v, hv⟩) (treeEdges n L) := by
  simp [treeEdges, hu, hv]

lemma treeEdges_reverse (n : ℕ) (L : List (ℕ × ℕ)) :
    treeEdges n L.reverse = treeEdges n L := by
  ext e
  simp only [treeEdges, List.mem_toFinset, List.mem_filterMap, List.mem_reverse]

lemma contractEdges_mappedEdges {n u' v' : ℕ} (rep : Fin n → ℕ) (W : Sym2 (Fin n) → ℤ)
    {L : List (ℕ × ℕ)} (hL : ∀ p ∈ L, p.1 < n ∧ p.2 < n) :
    contractEdges u' v' (mappedEdges n rep W L) =
      mappedEdges n (fun x => if rep x = v' then u' else rep x) W L := by
  induction L with
  | nil => rfl
  | cons p rest ih =>
    rcases hL p List.mem_cons_self with ⟨h1, h2⟩
    simp only [mappedEdges, contractEdges, List.map_cons, h1, h2, and_self, ↓reduceDIte]
    congr 1
    exact ih fun q hq => hL q (List.mem_cons_of_mem _ hq)

/-! ### Properties of `IsForestRep` -/

lemma isForestRep_empty (n : ℕ) : IsForestRep n ∅ (List.range n) Fin.val := by
  refine ⟨Finset.empty_subset _, ?_, List.nodup_range, fun x hx => List.mem_range.mp hx,
    fun x => List.mem_range.mpr x.isLt, fun _ _ _ => rfl, fun x y => ?_⟩
  · have hbot : SimpleGraph.fromEdgeSet ((∅ : Finset (Sym2 (Fin n))) : Set (Sym2 (Fin n))) = ⊥ := by
      ext a b; simp
    rw [hbot]
    intro v c hc
    cases c with
    | nil => exact hc.ne_nil rfl
    | cons hadj _ => exact False.elim hadj
  · have hbot : SimpleGraph.fromEdgeSet ((∅ : Finset (Sym2 (Fin n))) : Set (Sym2 (Fin n))) = ⊥ := by
      ext a b; simp
    rw [hbot]
    constructor
    · intro h; rw [Fin.ext h]
    · intro ⟨p⟩
      cases p with
      | nil => rfl
      | cons hadj _ => exact False.elim hadj

private lemma fromEdgeSet_insert_deleteEdges {n : ℕ} {A : Finset (Sym2 (Fin n))}
    {u v : Fin n} (hnot : s(u, v) ∉ A) :
    (SimpleGraph.fromEdgeSet ((insert s(u, v) A : Finset (Sym2 (Fin n))) : Set (Sym2 (Fin n)))).deleteEdges
      {s(u, v)} = SimpleGraph.fromEdgeSet (A : Set (Sym2 (Fin n))) := by
  ext a b
  simp only [SimpleGraph.deleteEdges_adj, SimpleGraph.fromEdgeSet_adj, Finset.coe_insert,
    Set.mem_insert_iff, Set.mem_singleton_iff, Finset.mem_coe]
  constructor
  · rintro ⟨⟨hmem, hne⟩, hne_e⟩
    rcases hmem with h | h
    · exact False.elim (hne_e h)
    · exact ⟨h, hne⟩
  · rintro ⟨hmem, hne⟩
    refine ⟨⟨Or.inr hmem, hne⟩, fun heq => hnot (heq ▸ hmem)⟩

private lemma fromEdgeSet_insert_reachable {n : ℕ} {A : Finset (Sym2 (Fin n))}
    {u v : Fin n} (huv : u ≠ v) (x y : Fin n) :
    let G := SimpleGraph.fromEdgeSet (A : Set (Sym2 (Fin n)))
    let G' := SimpleGraph.fromEdgeSet ((insert s(u, v) A : Finset (Sym2 (Fin n))) : Set (Sym2 (Fin n)))
    G'.Reachable x y ↔
      G.Reachable x y ∨ (G.Reachable x u ∧ G.Reachable v y) ∨ (G.Reachable x v ∧ G.Reachable u y) := by
  intro G G'
  have hle : G ≤ G' := SimpleGraph.fromEdgeSet_mono (by simp)
  have hadj_uv : G'.Adj u v := by
    rw [SimpleGraph.fromEdgeSet_adj]
    exact ⟨by simp, huv⟩
  constructor
  · rintro ⟨p⟩
    induction p with
    | nil => exact Or.inl (SimpleGraph.Reachable.refl _)
    | @cons a b c hab _ ih =>
      have hab' : G.Adj a b ∨ s(a, b) = s(u, v) := by
        rw [SimpleGraph.fromEdgeSet_adj] at hab
        rcases hab with ⟨hmem, hne⟩
        simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hmem
        rcases hmem with h | h
        · exact Or.inr h
        · exact Or.inl (by rw [SimpleGraph.fromEdgeSet_adj]; exact ⟨h, hne⟩)
      rcases hab' with hG | heq
      · have hr : G.Reachable a b := hG.reachable
        rcases ih with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl (hr.trans h)
        · exact Or.inr (Or.inl ⟨hr.trans h1, h2⟩)
        · exact Or.inr (Or.inr ⟨hr.trans h1, h2⟩)
      · rw [Sym2.eq_iff] at heq
        rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rcases ih with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Or.inr (Or.inl ⟨SimpleGraph.Reachable.refl _, h⟩)
          · exact Or.inr (Or.inl ⟨SimpleGraph.Reachable.refl _, h2⟩)
          · exact Or.inl h2
        · rcases ih with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Or.inr (Or.inr ⟨SimpleGraph.Reachable.refl _, h⟩)
          · exact Or.inl h2
          · exact Or.inr (Or.inr ⟨SimpleGraph.Reachable.refl _, h2⟩)
  · rintro (h | ⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact h.mono hle
    · exact (h1.mono hle).trans ((hadj_uv.reachable).trans (h2.mono hle))
    · exact (h1.mono hle).trans (((G'.adj_symm hadj_uv).reachable).trans (h2.mono hle))

lemma isForestRep_insert {n : ℕ} {A : Finset (Sym2 (Fin n))} {verts : List ℕ} {rep : Fin n → ℕ}
    (hrep : IsForestRep n A verts rep) {u v : Fin n} (hne : rep u ≠ rep v) :
    IsForestRep n (insert s(u, v) A) (contractVerts (rep v) verts)
      (fun x => if rep x = rep v then rep u else rep x) := by
  rcases hrep with ⟨hAsub, hAacyc, hnd, hlt, hmem, hfix, hreach⟩
  have huv : u ≠ v := fun h => hne (by rw [h])
  have hnot_reach : ¬ (SimpleGraph.fromEdgeSet (A : Set (Sym2 (Fin n)))).Reachable u v :=
    fun h => hne ((hreach u v).mpr h)
  have hnot_mem : s(u, v) ∉ A := by
    intro h
    apply hnot_reach
    exact SimpleGraph.Adj.reachable (by rw [SimpleGraph.fromEdgeSet_adj]; exact ⟨h, huv⟩)
  let G := SimpleGraph.fromEdgeSet (A : Set (Sym2 (Fin n)))
  let G' := SimpleGraph.fromEdgeSet ((insert s(u, v) A : Finset (Sym2 (Fin n))) : Set (Sym2 (Fin n)))
  have hdel : G'.deleteEdges {s(u, v)} = G := fromEdgeSet_insert_deleteEdges hnot_mem
  have hadj_G' : G'.Adj u v := by
    rw [SimpleGraph.fromEdgeSet_adj]
    exact ⟨by simp, huv⟩
  have hbridge : G'.IsBridge s(u, v) := by
    rw [SimpleGraph.isBridge_iff, hdel]
    exact hnot_reach
  refine ⟨?_, ?_, hnd.filter _, ?_, ?_, ?_, ?_⟩
  · intro e he
    rcases Finset.mem_insert.mp he with rfl | heA
    · simp [completeEdges, huv]
    · exact hAsub heA
  · intro w c hc
    have hnot_e : s(u, v) ∉ c.edges :=
      (SimpleGraph.isBridge_iff_forall_cycle_notMem hadj_G').mp hbridge c hc
    have hc_sub : ∀ e ∈ c.edges, e ∈ G.edgeSet := by
      intro e he
      have he' : e ∈ G'.edgeSet := c.edges_subset_edgeSet he
      have hne_e : e ≠ s(u, v) := fun h => hnot_e (h ▸ he)
      rw [← hdel, SimpleGraph.edgeSet_deleteEdges]
      exact ⟨he', by simpa using hne_e⟩
    let cG : G.Walk w w := c.transfer G fun e he => hc_sub e he
    have hcG : cG.IsCycle := hc.transfer _
    exact hAacyc cG hcG
  · intro x hx
    exact hlt x (List.mem_of_mem_filter hx)
  · intro x
    simp only [contractVerts, List.mem_filter, decide_eq_true_eq]
    split_ifs with hx
    · exact ⟨hmem u, hne⟩
    · exact ⟨hmem x, hx⟩
  · intro w hw hmemw
    simp only [contractVerts, List.mem_filter, decide_eq_true_eq] at hmemw
    dsimp only
    rw [hfix w hw hmemw.1, ite_eq_right_iff.mpr fun h => False.elim (hmemw.2 h)]
  · intro x y
    change (if rep x = rep v then rep u else rep x) = (if rep y = rep v then rep u else rep y) ↔
      G'.Reachable x y
    have hfr := fromEdgeSet_insert_reachable (A := A) huv x y
    dsimp only at hfr
    rw [hfr]
    rw [← hreach x y, ← hreach x u, ← hreach v y, ← hreach x v, ← hreach u y]
    by_cases hx : rep x = rep v <;> by_cases hy : rep y = rep v <;>
      simp [hx, hy, hne, hne.symm] <;> grind

lemma isSpanningTree_iff_card_verts_eq_one {n : ℕ} {A : Finset (Sym2 (Fin n))} {verts : List ℕ}
    {rep : Fin n → ℕ} [Fintype {x // x ∈ verts}] (hrep : IsForestRep n A verts rep) :
    IsSpanningTree (completeEdges (Fin n)) A ↔ Fintype.card {x // x ∈ verts} = 1 := by
  rcases hrep with ⟨hAsub, hAacyc, _, hlt, hmem, hfix, hreach⟩
  constructor
  · intro ⟨_, htree⟩
    obtain ⟨x₀⟩ := htree.connected.nonempty
    rw [Fintype.card_eq_one_iff]
    refine ⟨⟨rep x₀, hmem x₀⟩, fun ⟨w, hw⟩ => Subtype.ext ?_⟩
    have hwlt : w < n := hlt w hw
    have hr : rep ⟨w, hwlt⟩ = rep x₀ := (hreach ⟨w, hwlt⟩ x₀).mpr (htree.connected.preconnected _ _)
    rw [hfix w hwlt hw] at hr
    exact hr
  · intro hcard
    obtain ⟨⟨v₀, hv₀⟩, huniq⟩ := Fintype.card_eq_one_iff.mp hcard
    have hlt0 : v₀ < n := hlt v₀ hv₀
    refine ⟨hAsub, ⟨{ preconnected := fun x y => ?_, nonempty := ⟨⟨v₀, hlt0⟩⟩ }, hAacyc⟩⟩
    rw [← hreach x y]
    have hx : (⟨rep x, hmem x⟩ : {v // v ∈ verts}) = ⟨v₀, hv₀⟩ := huniq _
    have hy : (⟨rep y, hmem y⟩ : {v // v ∈ verts}) = ⟨v₀, hv₀⟩ := huniq _
    exact (congrArg Subtype.val hx).trans (congrArg Subtype.val hy).symm

lemma not_isSpanningTree_of_same_rep {n : ℕ} {A F : Finset (Sym2 (Fin n))} {verts : List ℕ}
    {rep : Fin n → ℕ} (hrep : IsForestRep n A verts rep) {u v : Fin n} (huv : u ≠ v)
    (hsame : rep u = rep v) (hnotA : s(u, v) ∉ A) (hmemF : s(u, v) ∈ F) :
    ¬ IsSpanningTree (completeEdges (Fin n)) (A ∪ F) := by
  intro ⟨_, htree⟩
  have hreachA : (SimpleGraph.fromEdgeSet (A : Set (Sym2 (Fin n)))).Reachable u v :=
    (hrep.2.2.2.2.2.2 u v).mp hsame
  obtain ⟨p, hp⟩ := hreachA.exists_isPath
  let G := SimpleGraph.fromEdgeSet (A : Set (Sym2 (Fin n)))
  let G' := SimpleGraph.fromEdgeSet ((A ∪ F : Finset (Sym2 (Fin n))) : Set (Sym2 (Fin n)))
  have hle : G ≤ G' := SimpleGraph.fromEdgeSet_mono (by simp)
  let p' : G'.Walk u v := p.mapLe hle
  have hp' : p'.IsPath := hp.mapLe hle
  have hadj_uv : G'.Adj u v := by
    rw [SimpleGraph.fromEdgeSet_adj]
    exact ⟨by simp [hmemF], huv⟩
  let q : G'.Walk u v := SimpleGraph.Walk.cons hadj_uv .nil
  have hq : q.IsPath := SimpleGraph.Walk.IsPath.cons SimpleGraph.Walk.IsPath.nil (by simp [huv])
  obtain ⟨_, _, huniq⟩ := htree.existsUnique_path u v
  have heq : p' = q := (huniq p' hp').trans (huniq q hq).symm
  have hmem_e : s(u, v) ∈ p'.edges := by rw [heq]; simp [q]
  have hmem_p : s(u, v) ∈ p.edges := by simpa [p'] using hmem_e
  have hmem_G : s(u, v) ∈ G.edgeSet := p.edges_subset_edgeSet hmem_p
  have hadj_G : G.Adj u v := hmem_G
  rw [SimpleGraph.fromEdgeSet_adj] at hadj_G
  exact hnotA hadj_G.1

/-! ### Forest-contraction partition function theorem -/

open Classical in
/-- **Forest-contraction partition function theorem.**
For a forest `A` represented by `(verts, rep)` and a list `L` of distinct non-loop edges disjoint
from `A`, the weighted spanning tree count of `⟨verts, mappedEdges n rep W L⟩` equals the sum over
subsets `F ⊆ treeEdges n L` making `A ∪ F` a spanning tree of `∏ e ∈ F, W e`. -/
theorem forest_contraction_partition {n : ℕ} (W : Sym2 (Fin n) → ℤ)
    {A : Finset (Sym2 (Fin n))} {verts : List ℕ} {rep : Fin n → ℕ}
    (hrep : IsForestRep n A verts rep)
    {L : List (ℕ × ℕ)} (hL_lt : ∀ p ∈ L, p.1 < n ∧ p.2 < n ∧ p.1 ≠ p.2)
    (hL_nodup : (pairEdgeList n L).Nodup)
    (hL_disj : Disjoint A (treeEdges n L)) :
    (Cslib.Complexity.WeightedGraph.mk verts (mappedEdges n rep W L)).weightedSpanningTreeCount =
      ∑ F ∈ (treeEdges n L).powerset.filter
          (fun F => IsSpanningTree (completeEdges (Fin n)) (A ∪ F)),
        ∏ e ∈ F, W e := by
  induction L generalizing A verts rep with
  | nil =>
    have : Fintype {x // x ∈ verts} :=
      Fintype.ofEquiv {x // x ∈ verts.toFinset} (Equiv.subtypeEquivRight fun _ => List.mem_toFinset)
    simp only [mappedEdges, List.map_nil, treeEdges_nil, Finset.powerset_empty]
    rw [weightedSpanningTreeCount_nil_edges verts]
    rw [Finset.sum_filter, Finset.sum_singleton, Finset.union_empty, Finset.prod_empty]
    by_cases hcard : Fintype.card {x // x ∈ verts} = 1
    · have hst : IsSpanningTree (completeEdges (Fin n)) A :=
        (isSpanningTree_iff_card_verts_eq_one hrep).mpr hcard
      simp [hcard, hst]
    · have hnst : ¬ IsSpanningTree (completeEdges (Fin n)) A := by
        rwa [isSpanningTree_iff_card_verts_eq_one hrep]
      simp [hcard, hnst]
  | cons p rest ih =>
    rcases p with ⟨u, v⟩
    rcases hL_lt (u, v) List.mem_cons_self with ⟨hu, hv, huv⟩
    let uF : Fin n := ⟨u, hu⟩
    let vF : Fin n := ⟨v, hv⟩
    have huvF : uF ≠ vF := fun h => huv (congrArg Fin.val h)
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
    have hnotA : s(uF, vF) ∉ A := by
      intro hA
      exact Finset.disjoint_left.mp hL_disj hA (by rw [htree_cons]; exact Finset.mem_insert_self _ _)
    have hrest_disj : Disjoint A (treeEdges n rest) := by
      rw [htree_cons] at hL_disj
      exact Disjoint.mono_right (Finset.subset_insert _ _) hL_disj
    have hmap_cons : mappedEdges n rep W ((u, v) :: rest) =
        ⟨rep uF, rep vF, W s(uF, vF)⟩ :: mappedEdges n rep W rest := by
      simp [mappedEdges, hu, hv, uF, vF]
    rw [hmap_cons]
    by_cases hsame : rep uF = rep vF
    · rw [weightedSpanningTreeCount_cons_loop verts _ _ hsame]
      rw [ih hrep hrest_lt hrest_nodup hrest_disj, htree_cons]
      refine Finset.sum_congr (Finset.ext fun F => ?_) (fun _ _ => rfl)
      simp only [Finset.mem_filter, Finset.mem_powerset]
      constructor
      · rintro ⟨hsub, hst⟩
        exact ⟨hsub.trans (Finset.subset_insert _ _), hst⟩
      · rintro ⟨hsub, hst⟩
        have hnotF : s(uF, vF) ∉ F := fun hmemF =>
          not_isSpanningTree_of_same_rep hrep huvF hsame hnotA hmemF hst
        refine ⟨fun e he => ?_, hst⟩
        rcases Finset.mem_insert.mp (hsub he) with rfl | hmem
        · exact False.elim (hnotF he)
        · exact hmem
    · rw [weightedSpanningTreeCount_cons_contract_delete verts (hrep.2.2.2.2.1 uF)
        (hrep.2.2.2.2.1 vF) hsame]
      rw [contractEdges_mappedEdges rep W (fun q hq => ⟨(hrest_lt q hq).1, (hrest_lt q hq).2.1⟩)]
      have hrep' := isForestRep_insert hrep hsame
      have hdisj' : Disjoint (insert s(uF, vF) A) (treeEdges n rest) :=
        Finset.disjoint_insert_left.mpr ⟨hnot_treeRest, hrest_disj⟩
      rw [ih hrep hrest_lt hrest_nodup hrest_disj, ih hrep' hrest_lt hrest_nodup hdisj', htree_cons]
      -- Split `{F ⊆ insert e rest | IsSpanningTree (A ∪ F)}` into `e ∉ F` and `e ∈ F`.
      have hdisj_img : Disjoint (treeEdges n rest).powerset
          ((treeEdges n rest).powerset.image (insert s(uF, vF))) := by
        refine Finset.disjoint_left.mpr fun S hS1 hS2 => ?_
        rcases Finset.mem_image.mp hS2 with ⟨T, _, rfl⟩
        exact hnot_treeRest (Finset.mem_powerset.mp hS1 (Finset.mem_insert_self _ _))
      rw [Finset.powerset_insert, Finset.filter_union,
        Finset.sum_union (Finset.disjoint_filter_filter hdisj_img)]
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun F _ => insert s(uF, vF) F) ?_ ?_ ?_ ?_
      · intro F hF
        simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_powerset] at hF ⊢
        refine ⟨⟨F, hF.1, rfl⟩, ?_⟩
        simpa only [Finset.union_insert, Finset.insert_union] using hF.2
      · intro F₁ hF₁ F₂ hF₂ heq
        simp only [Finset.mem_filter, Finset.mem_powerset] at hF₁ hF₂
        have h1 : s(uF, vF) ∉ F₁ := fun h => hnot_treeRest (hF₁.1 h)
        have h2 : s(uF, vF) ∉ F₂ := fun h => hnot_treeRest (hF₂.1 h)
        have := congrArg (fun S => S.erase s(uF, vF)) heq
        simpa [Finset.erase_insert h1, Finset.erase_insert h2] using this
      · intro G hG
        simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_powerset] at hG
        rcases hG with ⟨⟨F, hFsub, rfl⟩, hst⟩
        refine ⟨F, ?_, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_powerset]
        refine ⟨hFsub, ?_⟩
        simpa only [Finset.insert_union, Finset.union_insert] using hst
      · intro F hF
        simp only [Finset.mem_filter, Finset.mem_powerset] at hF
        have hnotF : s(uF, vF) ∉ F := fun h => hnot_treeRest (hF.1 h)
        rw [Finset.prod_insert hnotF]

/-! ### Properties of `edgePairs`, `clearWeights`, and `clearedWeightFn` -/

lemma mem_edgePairs_iff {n u v : ℕ} : (u, v) ∈ edgePairs n ↔ u < v ∧ v < n := by
  simp only [edgePairs, List.mem_flatMap, List.mem_range, List.mem_map, List.mem_filter,
    decide_eq_true_eq, Prod.mk.injEq]
  constructor
  · rintro ⟨a, ha, b, ⟨hb, hab⟩, rfl, rfl⟩
    exact ⟨hab, hb⟩
  · rintro ⟨huv, hvn⟩
    exact ⟨u, lt_trans huv hvn, v, ⟨hvn, huv⟩, rfl, rfl⟩

lemma edgePairs_nodup (n : ℕ) : (edgePairs n).Nodup := by
  unfold edgePairs
  refine List.nodup_flatMap.mpr ⟨fun u _ => ?_, ?_⟩
  · exact ((List.nodup_range.filter _).map fun a b h => (Prod.mk.inj h).2)
  · exact List.nodup_range.imp fun {u₁ u₂} hne p h1 h2 => by
      simp only [List.mem_map] at h1 h2
      rcases h1 with ⟨_, _, rfl⟩
      rcases h2 with ⟨_, _, h⟩
      exact hne (Prod.mk.inj h).1.symm

lemma pairEdgeList_edgePairs_nodup (n : ℕ) : (pairEdgeList n (edgePairs n)).Nodup := by
  have hsub : ∀ p ∈ edgePairs n, p.1 < n ∧ p.2 < n := fun p hp => by
    rcases mem_edgePairs_iff.mp hp with ⟨h1, h2⟩
    exact ⟨lt_trans h1 h2, h2⟩
  have hnodup := edgePairs_nodup n
  generalize hL : edgePairs n = L at hsub hnodup ⊢
  have hlt : ∀ p ∈ L, p.1 < p.2 := fun p hp => (mem_edgePairs_iff.mp (hL ▸ hp)).1
  clear hL
  induction L with
  | nil => simp [pairEdgeList]
  | cons p rest ih =>
    rcases p with ⟨u, v⟩
    rcases hsub (u, v) List.mem_cons_self with ⟨hu, hv⟩
    have huv : u < v := hlt (u, v) List.mem_cons_self
    rw [List.nodup_cons] at hnodup
    simp only [pairEdgeList, List.filterMap_cons, hu, hv, and_self, ↓reduceDIte, List.nodup_cons]
    refine ⟨?_, ih (fun q hq => hsub q (List.mem_cons_of_mem _ hq)) hnodup.2
      (fun q hq => hlt q (List.mem_cons_of_mem _ hq))⟩
    intro hmem
    simp only [List.mem_filterMap] at hmem
    rcases hmem with ⟨⟨a, b⟩, hab_mem, hsome⟩
    rcases hsub (a, b) (List.mem_cons_of_mem _ hab_mem) with ⟨ha, hb⟩
    have hab : a < b := hlt (a, b) (List.mem_cons_of_mem _ hab_mem)
    simp only [ha, hb, and_self, ↓reduceDIte, Option.some.injEq, Sym2.eq_iff, Fin.mk.injEq] at hsome
    rcases hsome with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hnodup.1 hab_mem
    · omega

lemma treeEdges_edgePairs (n : ℕ) : treeEdges n (edgePairs n) = completeEdges (Fin n) := by
  ext e
  induction e using Sym2.ind with
  | _ u v =>
    simp only [treeEdges, completeEdges, List.mem_toFinset, List.mem_filterMap, Finset.mem_filter,
      Finset.mem_univ, true_and, Sym2.mk_isDiag_iff]
    constructor
    · rintro ⟨⟨a, b⟩, hmem, hsome⟩
      rcases mem_edgePairs_iff.mp hmem with ⟨hab, hbn⟩
      have han : a < n := lt_trans hab hbn
      simp only [han, hbn, and_self, ↓reduceDIte, Option.some.injEq, Sym2.eq_iff, Fin.ext_iff] at hsome
      rcases hsome with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · intro h; have := congrArg Fin.val h; omega
      · intro h; have := congrArg Fin.val h; omega
    · intro hne
      by_cases hlt : u.1 < v.1
      · refine ⟨(u.1, v.1), mem_edgePairs_iff.mpr ⟨hlt, v.isLt⟩, ?_⟩
        simp [u.isLt, v.isLt]
      · have hgt : v.1 < u.1 := Nat.lt_of_le_of_ne (Nat.le_of_not_lt hlt)
          (fun h => hne (Fin.ext h.symm))
        refine ⟨(v.1, u.1), mem_edgePairs_iff.mpr ⟨hgt, u.isLt⟩, ?_⟩
        simp [u.isLt, v.isLt, Sym2.eq_swap]

lemma length_padWeights (m : ℕ) (w : List ℚ) : (padWeights m w).length = m := by
  simp only [padWeights, List.length_append, List.length_take, List.length_replicate]
  omega

lemma getElem_padWeights {m : ℕ} (w : List ℚ) {i : ℕ} (hi : i < m) :
    (padWeights m w)[i]'(by rw [length_padWeights]; exact hi) = w.getD i 0 := by
  have h1 : (padWeights m w)[i]? = some (w.getD i 0) := by
    unfold padWeights
    by_cases hlt : i < w.length
    · have htl : i < (w.take m).length := by simp only [List.length_take]; omega
      rw [List.getElem?_append_left htl, List.getElem?_take_of_lt hi,
        List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
      rfl
    · have htl : (w.take m).length ≤ i := by simp only [List.length_take]; omega
      rw [List.getElem?_append_right htl, List.getElem?_replicate,
        List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
      simp only [List.length_take, Option.getD_none]
      rw [ite_eq_left_iff.mpr fun h => False.elim (by omega)]
  exact Option.some.inj (by rw [← List.getElem?_eq_getElem, h1])

lemma commonDenom_pos (ws : List ℚ) : 0 < commonDenom ws := by
  unfold commonDenom
  induction ws with
  | nil => simp
  | cons q rest ih =>
    simp only [List.map_cons, List.prod_cons]
    exact Nat.mul_pos q.den_pos ih

lemma den_dvd_commonDenom {ws : List ℚ} {q : ℚ} (hq : q ∈ ws) : q.den ∣ commonDenom ws := by
  unfold commonDenom
  exact List.dvd_prod (List.mem_map.mpr ⟨q, hq, rfl⟩)

lemma edgeEntry_eq_getD_of_mem_edgePairs {n : ℕ} (w : List ℚ) {i : ℕ}
    (hi : i < (edgePairs n).length) :
    edgeEntry n w (edgePairs n)[i].1 (edgePairs n)[i].2 = w.getD i 0 := by
  have hmem : (edgePairs n)[i] ∈ edgePairs n := List.getElem_mem hi
  rcases mem_edgePairs_iff.mp hmem with ⟨hlt, _⟩
  have hne : (edgePairs n)[i].1 ≠ (edgePairs n)[i].2 := Nat.ne_of_lt hlt
  have hmin : min (edgePairs n)[i].1 (edgePairs n)[i].2 = (edgePairs n)[i].1 := Nat.min_eq_left hlt.le
  have hmax : max (edgePairs n)[i].1 (edgePairs n)[i].2 = (edgePairs n)[i].2 := Nat.max_eq_right hlt.le
  simp only [edgeEntry, hne, ↓reduceIte, hmin, hmax, Prod.mk.eta]
  rw [List.Nodup.idxOf_getElem (edgePairs_nodup n) i hi]

lemma initWeightedEdges_eq_mappedEdges (n : ℕ) (w : List ℚ) :
    initWeightedEdges n w = mappedEdges n Fin.val (clearedWeightFn n w) (edgePairs n) := by
  have hlen_c : (clearWeights n w).length = (edgePairs n).length := by
    simp [clearWeights, length_padWeights]
  refine List.ext_getElem ?_ fun i hi1 hi2 => ?_
  · simp [initWeightedEdges, mappedEdges, hlen_c]
  · have hi : i < (edgePairs n).length := by simpa [mappedEdges] using hi2
    have hmem : (edgePairs n)[i] ∈ edgePairs n := List.getElem_mem hi
    rcases mem_edgePairs_iff.mp hmem with ⟨hlt, hvn⟩
    have hun : (edgePairs n)[i].1 < n := lt_trans hlt hvn
    simp only [initWeightedEdges, mappedEdges, List.getElem_map, List.getElem_zip]
    rw [dite_eq_left_of_eq_true (eq_true ⟨hun, hvn⟩)]
    simp only [clearedWeightFn, Sym2.lift_mk, clearWeights, List.getElem_map]
    rw [getElem_padWeights w hi, edgeEntry_eq_getD_of_mem_edgePairs w hi]

lemma clearedWeightFn_cast_real (n : ℕ) (w : List ℚ) (e : Sym2 (Fin n)) :
    (clearedWeightFn n w e : ℝ) =
      (commonDenom (padWeights (edgePairs n).length w) : ℝ) * edgeVec n w e := by
  induction e using Sym2.ind with
  | _ u v =>
    simp only [clearedWeightFn, Sym2.lift_mk, edgeVec_mk]
    let ws := padWeights (edgePairs n).length w
    let D := commonDenom ws
    let q := edgeEntry n w u.1 v.1
    change ((q.num * ((D / q.den : ℕ) : ℤ) : ℤ) : ℝ) = (D : ℝ) * (q : ℝ)
    by_cases huv : u.1 = v.1
    · have hq0 : q = 0 := by simp [q, edgeEntry, huv]
      simp [hq0]
    · have hmem_pair : (min u.1 v.1, max u.1 v.1) ∈ edgePairs n := by
        rw [mem_edgePairs_iff]
        exact ⟨lt_of_le_of_ne (min_le_max) (by
          rcases lt_or_gt_of_ne huv with h | h
          · simp [min_eq_left h.le, max_eq_right h.le, huv]
          · simp [min_eq_right h.le, max_eq_left h.le, Ne.symm huv]),
          max_lt u.isLt v.isLt⟩
      have hidx_lt : (edgePairs n).idxOf (min u.1 v.1, max u.1 v.1) < (edgePairs n).length :=
        List.idxOf_lt_length_iff.mpr hmem_pair
      have hq_mem : q ∈ ws := by
        have hget := getElem_padWeights w hidx_lt
        have hq_eq : q = w.getD ((edgePairs n).idxOf (min u.1 v.1, max u.1 v.1)) 0 := by
          simp [q, edgeEntry, huv]
        rw [hq_eq, ← hget]
        exact List.getElem_mem _
      have hdvd : q.den ∣ D := den_dvd_commonDenom hq_mem
      have hden_ne : (q.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
      have hdiv : ((D / q.den : ℕ) : ℝ) = (D : ℝ) / (q.den : ℝ) := by
        rw [Nat.cast_div hdvd hden_ne]
      rw [Int.cast_mul, Int.cast_natCast, hdiv, Rat.cast_def]
      ring

lemma prod_clearedWeightFn_of_isSpanningTree {n : ℕ} (w : List ℚ) {T : Finset (Sym2 (Fin n))}
    (hT : IsSpanningTree (completeEdges (Fin n)) T) :
    ((∏ e ∈ T, clearedWeightFn n w e : ℤ) : ℝ) =
      (commonDenom (padWeights (edgePairs n).length w) : ℝ) ^ (n - 1) *
        treeWeight (edgeVec n w) T := by
  have hcard : T.card = n - 1 := by
    have htree := hT.2
    have hc := htree.card_edgeFinset
    have hne : Nonempty (Fin n) := htree.connected.nonempty
    have hpos : 0 < n := Fintype.card_pos_iff.mpr hne |> fun h => by simpa using h
    have hedge : (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin n)))).edgeFinset = T := by
      ext e
      simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.edgeSet_fromEdgeSet, Set.mem_sdiff,
        Finset.mem_coe]
      constructor
      · exact fun h => h.1
      · intro he
        have hnd : ¬ e.IsDiag := (Finset.mem_filter.mp (hT.1 he)).2
        exact ⟨he, hnd⟩
    rw [hedge, Fintype.card_fin] at hc
    omega
  push_cast
  simp_rw [clearedWeightFn_cast_real n w]
  rw [Finset.prod_mul_distrib, Finset.prod_const, hcard]
  rfl

end

end MetricTSP
