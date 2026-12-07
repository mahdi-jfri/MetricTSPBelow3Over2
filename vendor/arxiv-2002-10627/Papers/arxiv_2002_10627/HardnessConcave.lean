module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Kempe, Sixie Yu, Yevgeniy
   Vorobeychik, "Inducing Equilibria in Networked Public Goods Games through Network Structure
   Modification", arXiv:2002.10627, https://arxiv.org/abs/2002.10627. Original paper copyright
   (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Problems.IndependentSet
public import CslibFrontier.Computability.Complexity.Reduction
public import Papers.arxiv_2002_10627.NP

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith

/-!
# Section 3 NP-Hardness: Shared Helpers and Concave Functions

Provides shared graph-matrix builders and cost-restriction lemmas, and proves the Section 3
NP-hardness and NP-completeness results for concave externalities:

* `NDDS(concave, ≥ r)` (even on fixed graphs `γ = ∞`, §2.1 & §3),
* Theorem 3.1 (`thm:concave-supset-hardness`): `NDDS(concave, ⊇ S)` (even on fixed graphs `γ = ∞`),
* Table 1 corollaries for `NDDS(sigmoid, ≥ r)`, `NDDS(sigmoid, ⊇ S)`, `NDDS(general, ≥ r)`,
  and `NDDS(general, ⊇ S)`.
-/

public section

namespace Papers.arxiv_2002_10627

open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

/-! ### Shared matrix builders and cost-restriction lemmas -/

/-- Build the `n × n` adjacency matrix of `G.induced` indexed by `G.distinctVertices`. -/
def graphAdjMatrix (G : Graph) : List (List Bool) :=
  let vs := G.distinctVertices
  vs.map fun u ↦ vs.map fun v ↦ G.adjBool u v

/-- Length of `graphAdjMatrix G` equals `G.distinctVertices.length`. -/
theorem graphAdjMatrix_length (G : Graph) :
    (graphAdjMatrix G).length = G.distinctVertices.length := by
  simp [graphAdjMatrix]

/-- Entry lookup in `graphAdjMatrix G`. -/
theorem graphAdjMatrix_getD (G : Graph) {i j : ℕ}
    (hi : i < G.distinctVertices.length) (hj : j < G.distinctVertices.length) :
    ((graphAdjMatrix G).getD i []).getD j false =
      G.adjBool (G.distinctVertices.getD i 0) (G.distinctVertices.getD j 0) := by
  unfold graphAdjMatrix
  rw [list_getD_map _ _ _ hi, list_getD_map _ _ _ hj,
    List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hj]

/-- Adjacency in `adjTableGraph (graphAdjMatrix G)` matches `G.induced` via `G.vertexEquiv`. -/
theorem adjTableGraph_graphAdjMatrix_iff (G : Graph)
    (i j : Fin (graphAdjMatrix G).length) :
    (adjTableGraph (graphAdjMatrix G)).Adj i j ↔
      G.induced.Adj (G.vertexEquiv (i.cast (graphAdjMatrix_length G)))
        (G.vertexEquiv (j.cast (graphAdjMatrix_length G))) := by
  have hi : i.1 < G.distinctVertices.length := (graphAdjMatrix_length G) ▸ i.2
  have hj : j.1 < G.distinctVertices.length := (graphAdjMatrix_length G) ▸ j.2
  rw [adjTableGraph_adj_iff, graphAdjMatrix_getD G hi hj, graphAdjMatrix_getD G hj hi,
    Graph.induced_adj, Graph.adjBool_eq_true_iff, Graph.adjBool_eq_true_iff,
    Graph.vertexEquiv_apply, Graph.vertexEquiv_apply]
  simp only [Fin.val_cast]
  constructor
  · rintro ⟨_, h | h⟩
    · exact h
    · exact h.symm
  · intro h
    refine ⟨fun hij ↦ ?_, Or.inl h⟩
    have hEq : (G.distinctVertices.getD i.1 0) = (G.distinctVertices.getD j.1 0) := by rw [hij]
    exact h.ne hEq

/-- `graphAdjMatrix` is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_graphAdjMatrix :
    ComputableInPolyTime graphAdjMatrix encGraph (encList (encList encBool)) := by
  unfold graphAdjMatrix
  apply mapWithInput Graph.computableInPolyTime_distinctVertices
  apply mapWithInput (Graph.computableInPolyTime_distinctVertices.comp (fst _ _))
  exact Graph.computableInPolyTime_adjBool_comp
    ((fst _ _).comp (fst _ _)) ((snd _ _).comp (fst _ _)) (snd _ _)

/-- `n × n` matrix of `none` (all edge modifications forbidden, `γ_e = ∞`). -/
def allNoneCost (n : ℕ) : List (List (Option ℕ)) :=
  List.replicate n (List.replicate n none)

/-- `allNoneCost` is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_allNoneCost :
    ComputableInPolyTime allNoneCost encUnary (encList (encList (encOption encNat))) := by
  unfold allNoneCost
  have hrow : ComputableInPolyTime (fun n : ℕ ↦ List.replicate n (none : Option ℕ))
      encUnary (encList (encOption encNat)) :=
    replicate (id' (encIn := encUnary)) (const (none : Option ℕ))
  exact replicate (id' (encIn := encUnary)) hrow

/-- `allNoneCost` yields `none` on every pair. -/
theorem costTableGet_allNoneCost (n u v : ℕ) :
    costTableGet (allNoneCost n) u v = none := by
  have haux : ∀ a b : ℕ, ((allNoneCost n).getD a []).getD b none = none := by
    intro a b
    unfold allNoneCost
    by_cases ha : a < n
    · rw [list_getD_replicate _ _ _ ha]
      by_cases hb : b < n
      · exact list_getD_replicate _ _ _ hb
      · rw [List.getD_eq_default _ _ (by simp; omega)]
    · rw [List.getD_eq_default (List.replicate n (List.replicate n none)) [] (by simp; omega)]
      rfl
  by_cases huv : u ≤ v
  · rw [costTableGet_of_le _ huv]; exact haux u v
  · rw [costTableGet_of_gt _ (by omega)]; exact haux v u

/-- Free-removal-only cost matrix from an adjacency table (`some 0` for edges, `none` for
non-edges). -/
def freeRemovalCost (adj : List (List Bool)) : List (List (Option ℕ)) :=
  (List.range adj.length).map fun u ↦
    (List.range adj.length).map fun v ↦
      if adjTableBool adj u v then some 0 else none

/-- Entry lookup in `freeRemovalCost`. -/
theorem costTableGet_freeRemovalCost (adj : List (List Bool)) {u v : ℕ}
    (hu : u < adj.length) (hv : v < adj.length) :
    costTableGet (freeRemovalCost adj) u v =
      if adjTableBool adj u v then some 0 else none := by
  by_cases huv : u ≤ v
  · rw [costTableGet_of_le _ huv, freeRemovalCost, list_getD_range_map _ _ _ hu,
      list_getD_range_map _ _ _ hv]
  · rw [costTableGet_of_gt _ (by omega), freeRemovalCost, list_getD_range_map _ _ _ hv,
      list_getD_range_map _ _ _ hu, adjTableBool_symm]

/-- `freeRemovalCost` is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_freeRemovalCost :
    ComputableInPolyTime freeRemovalCost (encList (encList encBool))
      (encList (encList (encOption encNat))) := by
  unfold freeRemovalCost
  apply mapWithInput (by fun_prop)
  apply mapWithInput (by fun_prop)
  exact ComputableInPolyTime.ite computableInPolyTime_adjTableBool (const (some 0)) (const none)

/-- Unit-addition, free-removal cost matrix from an adjacency table (`some 0` for existing edges,
`some 1` for non-edges). -/
def unitAddFreeRemoveCost (adj : List (List Bool)) : List (List (Option ℕ)) :=
  (List.range adj.length).map fun u ↦
    (List.range adj.length).map fun v ↦
      if adjTableBool adj u v then some 0 else some 1

/-- Entry lookup in `unitAddFreeRemoveCost`. -/
theorem costTableGet_unitAddFreeRemoveCost (adj : List (List Bool)) {u v : ℕ}
    (hu : u < adj.length) (hv : v < adj.length) :
    costTableGet (unitAddFreeRemoveCost adj) u v =
      if adjTableBool adj u v then some 0 else some 1 := by
  by_cases huv : u ≤ v
  · rw [costTableGet_of_le _ huv, unitAddFreeRemoveCost, list_getD_range_map _ _ _ hu,
      list_getD_range_map _ _ _ hv]
  · rw [costTableGet_of_gt _ (by omega), unitAddFreeRemoveCost, list_getD_range_map _ _ _ hv,
      list_getD_range_map _ _ _ hu, adjTableBool_symm]

/-- `unitAddFreeRemoveCost` is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_unitAddFreeRemoveCost :
    ComputableInPolyTime unitAddFreeRemoveCost (encList (encList encBool))
      (encList (encList (encOption encNat))) := by
  unfold unitAddFreeRemoveCost
  apply mapWithInput (by fun_prop)
  apply mapWithInput (by fun_prop)
  exact ComputableInPolyTime.ite computableInPolyTime_adjTableBool
    (const (some 0)) (const (some 1))

/-- Under `x.IsFixedGraph`, any finite-cost graph modification leaves `x.initGraph` unchanged. -/
theorem eq_initGraph_of_isFixedGraph {x : NDDSBase} (hfix : x.IsFixedGraph)
    {G : SimpleGraph (Fin x.numPlayers)}
    (hcost : modCost x.initGraph G x.edgeCost ≤ (x.budget : ENNReal)) :
    G = x.initGraph := by
  classical
  ext u v
  by_contra hne
  have huv : u ≠ v := by intro heq; subst heq; exact hne (by simp)
  have hmem : s(u, v) ∈ symmDiff x.initGraph.edgeFinset G.edgeFinset := by
    rw [Finset.mem_symmDiff]
    simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
    tauto
  have htop : x.edgeCost s(u, v) = ⊤ := by
    rw [NDDSBase.edgeCost_mk, (NDDSBase.isFixedGraph_iff x).mp hfix u v huv, optCostToENNReal_none]
  have hle : x.edgeCost s(u, v) ≤ modCost x.initGraph G x.edgeCost := by
    rw [modCost_eq_sum_symmDiff]
    exact Finset.single_le_sum (f := x.edgeCost) (fun _ _ ↦ bot_le) hmem
  have : (⊤ : ENNReal) ≤ (x.budget : ENNReal) := htop ▸ hle.trans hcost
  exact ENNReal.natCast_ne_top x.budget (top_le_iff.mp this)

/-- Under `x.IsFreeRemovalOnly`, zero modification cost characterizes subgraphs
`G ≤ x.initGraph`. -/
theorem modCost_le_zero_of_isFreeRemovalOnly_iff {x : NDDSBase} (hfr : x.IsFreeRemovalOnly)
    (G : SimpleGraph (Fin x.numPlayers)) :
    modCost x.initGraph G x.edgeCost ≤ (0 : ENNReal) ↔ G ≤ x.initGraph := by
  classical
  rw [modCost_eq_sum_symmDiff]
  constructor
  · intro hle u v huv
    by_contra hnot
    have hmem : s(u, v) ∈ symmDiff x.initGraph.edgeFinset G.edgeFinset := by
      rw [Finset.mem_symmDiff]
      simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
      exact Or.inr ⟨huv, hnot⟩
    have hopt := (NDDSBase.isFreeRemovalOnly_iff x).mp hfr u v huv.ne
    simp only [hnot, ↓reduceIte] at hopt
    have htop : x.edgeCost s(u, v) = ⊤ := by
      rw [NDDSBase.edgeCost_mk, hopt, optCostToENNReal_none]
    have h1 : (⊤ : ENNReal) ≤ 0 :=
      htop ▸ (Finset.single_le_sum (f := x.edgeCost) (fun _ _ ↦ bot_le) hmem).trans hle
    exact (by simp : ¬((⊤ : ENNReal) ≤ 0)) h1
  · intro hsub
    refine le_of_eq (Finset.sum_eq_zero fun e he ↦ ?_)
    induction e using Sym2.ind with
    | _ u v =>
      rw [Finset.mem_symmDiff] at he
      simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he
      have hadj : x.initGraph.Adj u v := by
        rcases he with ⟨h1, _⟩ | ⟨h1, h2⟩
        · exact h1
        · exact (h2 (hsub h1)).elim
      have hopt := (NDDSBase.isFreeRemovalOnly_iff x).mp hfr u v hadj.ne
      simp only [hadj, ↓reduceIte] at hopt
      rw [NDDSBase.edgeCost_mk, hopt, optCostToENNReal_some, Nat.cast_zero]

/-- Under `x.IsUnitAddFreeRemove`, `modCost` equals the number of added edges
`|E(G) \ E(G')|`. -/
theorem modCost_of_isUnitAddFreeRemove {x : NDDSBase} (hu : x.IsUnitAddFreeRemove)
    (G : SimpleGraph (Fin x.numPlayers)) [DecidableRel G.Adj] :
    modCost x.initGraph G x.edgeCost =
      ((G.edgeFinset \ x.initGraph.edgeFinset).card : ENNReal) := by
  classical
  rw [modCost_eq_sum_symmDiff]
  have hpart : symmDiff x.initGraph.edgeFinset G.edgeFinset =
      (x.initGraph.edgeFinset \ G.edgeFinset) ∪ (G.edgeFinset \ x.initGraph.edgeFinset) := rfl
  rw [hpart, Finset.sum_union disjoint_sdiff_sdiff]
  have hdel : ∑ e ∈ x.initGraph.edgeFinset \ G.edgeFinset, x.edgeCost e = 0 := by
    refine Finset.sum_eq_zero fun e he ↦ ?_
    induction e using Sym2.ind with
    | _ u v =>
      simp only [Finset.mem_sdiff, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he
      have hopt := (NDDSBase.isUnitAddFreeRemove_iff x).mp hu u v he.1.ne
      simp only [he.1, ↓reduceIte] at hopt
      rw [NDDSBase.edgeCost_mk, hopt, optCostToENNReal_some, Nat.cast_zero]
  have hadd : ∑ e ∈ G.edgeFinset \ x.initGraph.edgeFinset, x.edgeCost e =
      ((G.edgeFinset \ x.initGraph.edgeFinset).card : ENNReal) := by
    have h1 : ∀ e ∈ G.edgeFinset \ x.initGraph.edgeFinset, x.edgeCost e = 1 := by
      intro e he
      induction e using Sym2.ind with
      | _ u v =>
        simp only [Finset.mem_sdiff, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he
        have hopt := (NDDSBase.isUnitAddFreeRemove_iff x).mp hu u v he.1.ne
        simp only [he.2, ↓reduceIte] at hopt
        rw [NDDSBase.edgeCost_mk, hopt, optCostToENNReal_some, Nat.cast_one]
    rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [hdel, zero_add, hadd]

/-- Every independent set in a finite graph extends to a maximal independent set. -/
theorem exists_maximal_indep_superset {V : Type*} [Finite V]
    (G : SimpleGraph V) (T₀ : Finset V) (hT₀ : G.IsIndepSet (T₀ : Set V)) :
    ∃ T : Finset V, T₀ ⊆ T ∧ G.IsIndepSet (T : Set V) ∧
      ∀ v ∉ T, ∃ u ∈ T, G.Adj v u := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  have haux : ∀ k : ℕ, ∀ T₀ : Finset V, Fintype.card V - T₀.card ≤ k →
      G.IsIndepSet (T₀ : Set V) →
      ∃ T : Finset V, T₀ ⊆ T ∧ G.IsIndepSet (T : Set V) ∧ ∀ v ∉ T, ∃ u ∈ T, G.Adj v u := by
    intro k
    induction k with
    | zero =>
      intro T₀ hk hI
      refine ⟨T₀, Finset.Subset.refl _, hI, fun v hv ↦ ?_⟩
      have hcard : T₀.card < Fintype.card V := by
        have hss : T₀ ⊂ Finset.univ := Finset.ssubset_univ_iff.mpr fun h ↦
          hv (by rw [h]; exact Finset.mem_univ v)
        simpa using Finset.card_lt_card hss
      omega
    | succ k ih =>
      intro T₀ hk hI
      by_cases hmax : ∀ v ∉ T₀, ∃ u ∈ T₀, G.Adj v u
      · exact ⟨T₀, Finset.Subset.refl _, hI, hmax⟩
      · push Not at hmax
        obtain ⟨v, hv, hno⟩ := hmax
        have hI' : G.IsIndepSet ((insert v T₀ : Finset V) : Set V) := by
          intro a ha b hb hab
          simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at ha hb
          rcases ha with rfl | ha <;> rcases hb with rfl | hb
          · exact (hab rfl).elim
          · exact hno b hb
          · exact fun hadj ↦ hno a ha hadj.symm
          · exact hI ha hb hab
        have hcard : (insert v T₀).card = T₀.card + 1 := Finset.card_insert_of_notMem hv
        obtain ⟨T, hsub, hIT, hmaxT⟩ := ih (insert v T₀) (by omega) hI'
        exact ⟨T, (Finset.subset_insert v T₀).trans hsub, hIT, hmaxT⟩
  exact haux (Fintype.card V - T₀.card) T₀ le_rfl hT₀

/-- Transfer `IsNIndepSet` between isomorphic graphs on `Fin n` and `{v // v ∈ G.vertices}`. -/
private theorem indepSet_iff_finGraph (x : IndependentSetInstance) :
    x ∈ IndependentSet ↔
      ∃ T : Finset (Fin (graphAdjMatrix x.graph).length),
        (adjTableGraph (graphAdjMatrix x.graph)).IsNIndepSet x.m T := by
  let e : Fin (graphAdjMatrix x.graph).length ≃ {v // v ∈ x.graph.vertices} :=
    (finCongr (graphAdjMatrix_length x.graph)).trans x.graph.vertexEquiv
  have he_adj : ∀ u v, (adjTableGraph (graphAdjMatrix x.graph)).Adj u v ↔
      x.graph.induced.Adj (e u) (e v) := fun u v ↦ adjTableGraph_graphAdjMatrix_iff x.graph u v
  constructor
  · rintro ⟨S, hS⟩
    refine ⟨S.map e.symm.toEmbedding, ?_, ?_⟩
    · intro a ha b hb hab
      rw [Finset.coe_map, Set.mem_image] at ha hb
      obtain ⟨a', ha', rfl⟩ := ha
      obtain ⟨b', hb', rfl⟩ := hb
      simp only [Equiv.coe_toEmbedding] at hab ⊢
      rw [he_adj, e.apply_symm_apply, e.apply_symm_apply]
      exact hS.1 ha' hb' (fun h ↦ hab (congrArg e.symm h))
    · rw [Finset.card_map, hS.2]
  · rintro ⟨T, hT⟩
    refine ⟨T.map e.toEmbedding, ?_, ?_⟩
    · intro a ha b hb hab
      rw [Finset.coe_map, Set.mem_image] at ha hb
      obtain ⟨a', ha', rfl⟩ := ha
      obtain ⟨b', hb', rfl⟩ := hb
      simp only [Equiv.coe_toEmbedding] at hab ⊢
      rw [← he_adj]
      exact hT.1 ha' hb' (fun h ↦ hab (congrArg e h))
    · rw [Finset.card_map, hT.2]

/-! ### Section 2.1 & Section 3: `NDDS(concave, ≥ r)` is NP-complete even with all `γ = ∞` -/

/-- Degree mask `{0}` of length `n` (concave best response: invest iff 0 neighbors invest). -/
def zeroOnlyMask (n : ℕ) : List Bool :=
  (List.range n).map fun d ↦ decide (d = 0)

/-- `zeroOnlyMask` is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_zeroOnlyMask :
    ComputableInPolyTime zeroOnlyMask encUnary (encList encBool) := by
  unfold zeroOnlyMask
  fun_prop

/-- Reduction from `IndependentSet` to `NDDS(concave, ≥ r)` on fixed graphs (`γ = ∞`). -/
def indepToConcaveAtLeast (x : IndependentSetInstance) : NDDSCardInstance :=
  let adj := graphAdjMatrix x.graph
  let n := adj.length
  ⟨⟨adj, allNoneCost n, List.replicate n (zeroOnlyMask n), 0⟩, x.m⟩

/-- `indepToConcaveAtLeast` is polynomial-time. -/
theorem computableInPolyTime_indepToConcaveAtLeast :
    ComputableInPolyTime indepToConcaveAtLeast encIndependentSetInstance encNDDSCardInstance := by
  unfold indepToConcaveAtLeast
  have hAdj : ComputableInPolyTime (fun x : IndependentSetInstance ↦ graphAdjMatrix x.graph)
      encIndependentSetInstance (encList (encList encBool)) := by fun_prop
  have hLen : ComputableInPolyTime
      (fun x : IndependentSetInstance ↦ (graphAdjMatrix x.graph).length)
      encIndependentSetInstance encUnary := (length_list (encList encBool)).comp hAdj
  have hCost : ComputableInPolyTime
      (fun x : IndependentSetInstance ↦ allNoneCost (graphAdjMatrix x.graph).length)
      encIndependentSetInstance (encList (encList (encOption encNat))) :=
    computableInPolyTime_allNoneCost.comp hLen
  have hMask : ComputableInPolyTime
      (fun x : IndependentSetInstance ↦ zeroOnlyMask (graphAdjMatrix x.graph).length)
      encIndependentSetInstance (encList encBool) :=
    computableInPolyTime_zeroOnlyMask.comp hLen
  have hDeg : ComputableInPolyTime
      (fun x : IndependentSetInstance ↦
        List.replicate (graphAdjMatrix x.graph).length
          (zeroOnlyMask (graphAdjMatrix x.graph).length))
      encIndependentSetInstance (encList (encList encBool)) :=
    replicate hLen hMask
  exact computableInPolyTime_nddsCard_mk
    (computableInPolyTime_nddsBase_mk hAdj hCost hDeg (const 0)) (by fun_prop)

private theorem indepToConcaveAtLeast_degSet (x : IndependentSetInstance)
    (i : Fin (indepToConcaveAtLeast x).base.numPlayers) :
    (indepToConcaveAtLeast x).base.degSet i = {0} := by
  ext d
  rw [NDDSBase.mem_degSet_iff, Finset.mem_singleton]
  have hi : i.1 < (graphAdjMatrix x.graph).length := i.2
  simp only [indepToConcaveAtLeast, NDDSBase.numPlayers_eq]
  rw [list_getD_replicate _ _ _ hi]
  constructor
  · rintro ⟨hd, hm⟩
    rw [zeroOnlyMask, list_getD_range_map _ _ _ hd] at hm
    exact of_decide_eq_true hm
  · rintro rfl
    refine ⟨Nat.pos_of_ne_zero (by omega), ?_⟩
    rw [zeroOnlyMask, list_getD_range_map _ _ _ (Nat.pos_of_ne_zero (by omega))]
    simp

private theorem indepToConcaveAtLeast_isConcave_and_fixed (x : IndependentSetInstance) :
    (indepToConcaveAtLeast x).base.IsConcave ∧ (indepToConcaveAtLeast x).base.IsFixedGraph := by
  refine ⟨?_, ?_⟩
  · rw [NDDSBase.isConcave_iff]
    intro i
    rw [indepToConcaveAtLeast_degSet x i, isDownwardClosed_iff]
    refine ⟨fun z hz ↦ ?_, fun a b hab hb ↦ ?_⟩
    · rw [Finset.mem_singleton] at hz; subst hz; exact Nat.pos_of_ne_zero (by have := i.2; omega)
    · rw [Finset.mem_singleton] at hb ⊢; omega
  · rw [NDDSBase.isFixedGraph_iff]
    intro u v _; rw [NDDSBase.edgeCostOpt_eq]; exact costTableGet_allNoneCost _ u.1 v.1

/-- Correctness of `indepToConcaveAtLeast` for `NDDS(concave, ≥ r)` on fixed graphs. -/
theorem indepToConcaveAtLeast_mem_iff (x : IndependentSetInstance) :
    x ∈ IndependentSet ↔ indepToConcaveAtLeast x ∈ NDDSConcaveAtLeastFixedGraph := by
  obtain ⟨hconc, hfix⟩ := indepToConcaveAtLeast_isConcave_and_fixed x
  rw [mem_NDDSConcaveAtLeastFixedGraph_iff, indepSet_iff_finGraph]
  simp only [hconc, hfix, true_and, NDDSBase.hasSolution_iff, hasNDDSDesign_iff,
    mem_psneAtLeast_iff]
  constructor
  · rintro ⟨T₀, hT₀⟩
    obtain ⟨T, hsub, hIT, hmax⟩ :=
      exists_maximal_indep_superset (adjTableGraph (graphAdjMatrix x.graph)) T₀ hT₀.1
    let T' : Finset (Fin (indepToConcaveAtLeast x).base.numPlayers) := T
    refine ⟨(indepToConcaveAtLeast x).base.initGraph,
      by simp [modCost_eq_sum_symmDiff], T', ?_, ?_⟩
    · have hle : T₀.card ≤ T.card := Finset.card_le_card hsub
      have hcard0 := hT₀.2
      change x.m ≤ T.card
      omega
    · refine (isDegreeSetEquilibrium_congr
        (inst₁ := instDecidableRelAdjTableGraph _) (inst₂ := Classical.decRel _) rfl _ _).mp ?_
      rw [isDegreeSetEquilibrium_iff]
      constructor
      · intro i hi
        rw [indepToConcaveAtLeast_degSet x i, Finset.mem_singleton,
          investingNeighbors_eq_card_filter, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro j hj hadj
        exact hIT hi hj hadj.ne hadj
      · intro i hi
        rw [indepToConcaveAtLeast_degSet x i, Finset.mem_singleton,
          investingNeighbors_eq_card_filter]
        obtain ⟨u, hu, hadj⟩ := hmax i hi
        have hpos : 0 < (T'.filter ((indepToConcaveAtLeast x).base.initGraph.Adj i)).card :=
          Finset.card_pos.mpr ⟨u, Finset.mem_filter.mpr ⟨hu, hadj⟩⟩
        exact Nat.ne_of_gt hpos
  · rintro ⟨G, hcost, I, hcard, heq⟩
    have hG : G = (indepToConcaveAtLeast x).base.initGraph :=
      eq_initGraph_of_isFixedGraph hfix hcost
    subst hG
    replace heq := (isDegreeSetEquilibrium_congr
      (inst₁ := Classical.decRel _) (inst₂ := instDecidableRelAdjTableGraph _) rfl _ _).mp heq
    rw [isDegreeSetEquilibrium_iff] at heq
    let I' : Finset (Fin (graphAdjMatrix x.graph).length) := I
    have hInd : (adjTableGraph (graphAdjMatrix x.graph)).IsIndepSet (I' : Set _) := by
      intro u hu v hv _ hadj
      let u' : Fin (indepToConcaveAtLeast x).base.numPlayers := u
      let v' : Fin (indepToConcaveAtLeast x).base.numPlayers := v
      have h0 := heq.1 u' hu
      rw [indepToConcaveAtLeast_degSet x u', Finset.mem_singleton,
        investingNeighbors_eq_card_filter, Finset.card_eq_zero, Finset.filter_eq_empty_iff] at h0
      exact h0 hv hadj
    obtain ⟨T, hTI, hTcard⟩ := Finset.exists_subset_card_eq (s := I') hcard
    exact ⟨T, fun a ha b hb hab ↦ hInd (hTI ha) (hTI hb) hab, hTcard⟩

/-- `IndependentSet` reduces in polynomial time to `NDDS(concave, ≥ r)` on fixed graphs. -/
theorem polyTimeReducible_IndependentSet_NDDSConcaveAtLeastFixedGraph :
    PolyTimeReducible encIndependentSetInstance encNDDSCardInstance
      IndependentSet NDDSConcaveAtLeastFixedGraph :=
  ⟨indepToConcaveAtLeast, computableInPolyTime_indepToConcaveAtLeast,
    indepToConcaveAtLeast_mem_iff⟩

/-- `NDDS(concave, ≥ r)` on fixed graphs (`γ = ∞`) is `NP`-hard (§2.1 & §3). -/
theorem nddsConcaveAtLeastFixedGraph_npHard :
    NPHard encNDDSCardInstance NDDSConcaveAtLeastFixedGraph :=
  IndependentSet_npHard.trans polyTimeReducible_IndependentSet_NDDSConcaveAtLeastFixedGraph

/-- `NDDS(concave, ≥ r)` on fixed graphs (`γ = ∞`) is `NP`-complete. -/
theorem nddsConcaveAtLeastFixedGraph_npComplete :
    NPComplete encNDDSCardInstance NDDSConcaveAtLeastFixedGraph :=
  ⟨nddsConcaveAtLeastFixedGraph_mem_NP, nddsConcaveAtLeastFixedGraph_npHard⟩

/-- `NDDS(concave, ≥ r)` is `NP`-hard (§3, Table 1). -/
theorem nddsConcaveAtLeast_npHard :
    NPHard encNDDSCardInstance NDDSConcaveAtLeast :=
  IndependentSet_npHard.trans
    ⟨indepToConcaveAtLeast, computableInPolyTime_indepToConcaveAtLeast, fun x ↦ by
      rw [indepToConcaveAtLeast_mem_iff x, mem_NDDSConcaveAtLeastFixedGraph_iff,
        mem_NDDSConcaveAtLeast_iff]
      obtain ⟨_, hfix⟩ := indepToConcaveAtLeast_isConcave_and_fixed x
      simp [hfix]⟩

/-- `NDDS(concave, ≥ r)` is `NP`-complete (§3, Table 1). -/
theorem nddsConcaveAtLeast_npComplete :
    NPComplete encNDDSCardInstance NDDSConcaveAtLeast :=
  ⟨nddsConcaveAtLeast_mem_NP, nddsConcaveAtLeast_npHard⟩

/-- `NDDS(sigmoid, ≥ r)` is `NP`-hard (Table 1). -/
theorem nddsSigmoidAtLeast_npHard :
    NPHard encNDDSCardInstance NDDSSigmoidAtLeast :=
  IndependentSet_npHard.trans
    ⟨indepToConcaveAtLeast, computableInPolyTime_indepToConcaveAtLeast, fun x ↦ by
      rw [indepToConcaveAtLeast_mem_iff x, mem_NDDSConcaveAtLeastFixedGraph_iff,
        mem_NDDSSigmoidAtLeast_iff]
      obtain ⟨hconc, hfix⟩ := indepToConcaveAtLeast_isConcave_and_fixed x
      exact ⟨fun ⟨_, _, hs⟩ ↦ ⟨hconc.isSigmoid, hs⟩, fun ⟨_, hs⟩ ↦ ⟨hconc, hfix, hs⟩⟩⟩

/-- `NDDS(sigmoid, ≥ r)` is `NP`-complete (Table 1). -/
theorem nddsSigmoidAtLeast_npComplete :
    NPComplete encNDDSCardInstance NDDSSigmoidAtLeast :=
  ⟨nddsSigmoidAtLeast_mem_NP, nddsSigmoidAtLeast_npHard⟩

/-- `NDDS(general, ≥ r)` is `NP`-hard (Table 1). -/
theorem nddsGeneralAtLeast_npHard :
    NPHard encNDDSCardInstance NDDSGeneralAtLeast :=
  IndependentSet_npHard.trans
    ⟨indepToConcaveAtLeast, computableInPolyTime_indepToConcaveAtLeast, fun x ↦ by
      rw [indepToConcaveAtLeast_mem_iff x, mem_NDDSConcaveAtLeastFixedGraph_iff,
        mem_NDDSGeneralAtLeast_iff]
      obtain ⟨hconc, hfix⟩ := indepToConcaveAtLeast_isConcave_and_fixed x
      exact ⟨fun ⟨_, _, hs⟩ ↦ hs, fun hs ↦ ⟨hconc, hfix, hs⟩⟩⟩

/-- `NDDS(general, ≥ r)` is `NP`-complete (Table 1). -/
theorem nddsGeneralAtLeast_npComplete :
    NPComplete encNDDSCardInstance NDDSGeneralAtLeast :=
  ⟨nddsGeneralAtLeast_mem_NP, nddsGeneralAtLeast_npHard⟩

/-! ### Theorem 3.1 (`thm:concave-supset-hardness`): `NDDS(concave, ⊇ S)` -/

/-- Theorem 3.1 reduction from `IndependentSet` to `NDDS(concave, ⊇ S)` on fixed graphs:
add two nodes `u` (index `n`) and `û` (index `n + 1`), connect `u` to `V_H ∪ {û}`, set
`D_v = {0}` for `v ∈ V_H ∪ {û}`, `D_u = {0, …, k}`, `S = {û}`, and all `γ = ∞`. -/
def indepToConcaveSuperset (x : IndependentSetInstance) : NDDSSubsetInstance :=
  let hAdj := graphAdjMatrix x.graph
  let n := hAdj.length
  let N := n + 2
  let adj := (List.range N).map fun i ↦ (List.range N).map fun j ↦
    if i < n && j < n then adjTableBool hAdj i j
    else (decide (i = n) && decide (j ≠ n)) || (decide (j = n) && decide (i ≠ n))
  let degSets := (List.range N).map fun i ↦
    if i = n then (List.range N).map fun d ↦ decide (d ≤ x.m)
    else zeroOnlyMask N
  let target := (List.range N).map fun i ↦ decide (i = n + 1)
  ⟨⟨adj, allNoneCost N, degSets, 0⟩, target⟩

/-- `indepToConcaveSuperset` is polynomial-time. -/
theorem computableInPolyTime_indepToConcaveSuperset :
    ComputableInPolyTime indepToConcaveSuperset
      encIndependentSetInstance encNDDSSubsetInstance := by
  unfold indepToConcaveSuperset
  have hHAdj : ComputableInPolyTime (fun x : IndependentSetInstance ↦ graphAdjMatrix x.graph)
      encIndependentSetInstance (encList (encList encBool)) := by fun_prop
  have hn : ComputableInPolyTime
      (fun x : IndependentSetInstance ↦ (graphAdjMatrix x.graph).length)
      encIndependentSetInstance encUnary := (length_list (encList encBool)).comp hHAdj
  have hN : ComputableInPolyTime
      (fun x : IndependentSetInstance ↦ (graphAdjMatrix x.graph).length + 2)
      encIndependentSetInstance encUnary := unary_add.comp (hn.prod (const 2))
  have hAdj : ComputableInPolyTime
      (fun x : IndependentSetInstance ↦
        (List.range ((graphAdjMatrix x.graph).length + 2)).map fun i ↦
          (List.range ((graphAdjMatrix x.graph).length + 2)).map fun j ↦
            if i < (graphAdjMatrix x.graph).length && j < (graphAdjMatrix x.graph).length then
              adjTableBool (graphAdjMatrix x.graph) i j
            else (decide (i = (graphAdjMatrix x.graph).length) &&
                    decide (j ≠ (graphAdjMatrix x.graph).length)) ||
                 (decide (j = (graphAdjMatrix x.graph).length) &&
                    decide (i ≠ (graphAdjMatrix x.graph).length)))
      encIndependentSetInstance (encList (encList encBool)) := by
    apply mapWithInput (range.comp hN)
    apply mapWithInput (range.comp (hN.comp (fst _ _)))
    have hnR : ComputableInPolyTime
        (fun r : (IndependentSetInstance × ℕ) × ℕ ↦ (graphAdjMatrix r.1.1.graph).length)
        (encPair (encPair encIndependentSetInstance encUnary) encUnary) encUnary :=
      hn.comp ((fst _ _).comp (fst _ _))
    have hiR : ComputableInPolyTime (fun r : (IndependentSetInstance × ℕ) × ℕ ↦ r.1.2)
        (encPair (encPair encIndependentSetInstance encUnary) encUnary) encUnary :=
      (snd _ _).comp (fst _ _)
    have hjR : ComputableInPolyTime (fun r : (IndependentSetInstance × ℕ) × ℕ ↦ r.2)
        (encPair (encPair encIndependentSetInstance encUnary) encUnary) encUnary :=
      snd _ _
    have hcond : ComputableInPolyTime
        (fun r : (IndependentSetInstance × ℕ) × ℕ ↦
          decide (r.1.2 < (graphAdjMatrix r.1.1.graph).length) &&
            decide (r.2 < (graphAdjMatrix r.1.1.graph).length))
        (encPair (encPair encIndependentSetInstance encUnary) encUnary) encBool :=
      bool_and.comp ((unary_lt.comp (hiR.prod hnR)).prod (unary_lt.comp (hjR.prod hnR)))
    have hthen : ComputableInPolyTime
        (fun r : (IndependentSetInstance × ℕ) × ℕ ↦
          adjTableBool (graphAdjMatrix r.1.1.graph) r.1.2 r.2)
        (encPair (encPair encIndependentSetInstance encUnary) encUnary) encBool :=
      computableInPolyTime_adjTableBool.comp
        (((hHAdj.comp ((fst _ _).comp (fst _ _))).prod hiR).prod hjR)
    have helse : ComputableInPolyTime
        (fun r : (IndependentSetInstance × ℕ) × ℕ ↦
          (decide (r.1.2 = (graphAdjMatrix r.1.1.graph).length) &&
            decide (r.2 ≠ (graphAdjMatrix r.1.1.graph).length)) ||
          (decide (r.2 = (graphAdjMatrix r.1.1.graph).length) &&
            decide (r.1.2 ≠ (graphAdjMatrix r.1.1.graph).length)))
        (encPair (encPair encIndependentSetInstance encUnary) encUnary) encBool :=
      bool_or.comp
        ((bool_and.comp ((hiR.decide_eq' hnR).prod (bool_not.comp (hjR.decide_eq' hnR)))).prod
          (bool_and.comp ((hjR.decide_eq' hnR).prod (bool_not.comp (hiR.decide_eq' hnR)))))
    simpa only [Bool.and_eq_true, decide_eq_true_eq] using
      ComputableInPolyTime.ite hcond hthen helse
  have hCost : ComputableInPolyTime
      (fun x : IndependentSetInstance ↦ allNoneCost ((graphAdjMatrix x.graph).length + 2))
      encIndependentSetInstance (encList (encList (encOption encNat))) :=
    computableInPolyTime_allNoneCost.comp hN
  have hDeg : ComputableInPolyTime
      (fun x : IndependentSetInstance ↦
        (List.range ((graphAdjMatrix x.graph).length + 2)).map fun i ↦
          if i = (graphAdjMatrix x.graph).length then
            (List.range ((graphAdjMatrix x.graph).length + 2)).map fun d ↦ decide (d ≤ x.m)
          else zeroOnlyMask ((graphAdjMatrix x.graph).length + 2))
      encIndependentSetInstance (encList (encList encBool)) := by
    apply mapWithInput (range.comp hN)
    have hcond : ComputableInPolyTime
        (fun q : IndependentSetInstance × ℕ ↦
          decide (q.2 = (graphAdjMatrix q.1.graph).length))
        (encPair encIndependentSetInstance encUnary) encBool :=
      (snd _ _).decide_eq' (hn.comp (fst _ _))
    have hthen : ComputableInPolyTime
        (fun q : IndependentSetInstance × ℕ ↦
          (List.range ((graphAdjMatrix q.1.graph).length + 2)).map fun d ↦ decide (d ≤ q.1.m))
        (encPair encIndependentSetInstance encUnary) (encList encBool) := by
      apply mapWithInput (range.comp (hN.comp (fst _ _)))
      have hmR : ComputableInPolyTime
          (fun r : (IndependentSetInstance × ℕ) × ℕ ↦ r.1.1.m)
          (encPair (encPair encIndependentSetInstance encUnary) encUnary) encNat := by fun_prop
      exact binary_le.comp ((unary_to_binary.comp (snd _ _)).prod hmR)
    have helse : ComputableInPolyTime
        (fun q : IndependentSetInstance × ℕ ↦
          zeroOnlyMask ((graphAdjMatrix q.1.graph).length + 2))
        (encPair encIndependentSetInstance encUnary) (encList encBool) :=
      computableInPolyTime_zeroOnlyMask.comp (hN.comp (fst _ _))
    simpa only [decide_eq_true_eq] using ComputableInPolyTime.ite hcond hthen helse
  have hTgt : ComputableInPolyTime
      (fun x : IndependentSetInstance ↦
        (List.range ((graphAdjMatrix x.graph).length + 2)).map fun i ↦
          decide (i = (graphAdjMatrix x.graph).length + 1))
      encIndependentSetInstance (encList encBool) := by
    apply mapWithInput (range.comp hN)
    exact (snd _ _).decide_eq' (unary_add.comp ((hn.comp (fst _ _)).prod (const 1)))
  exact computableInPolyTime_nddsSubset_mk
    (computableInPolyTime_nddsBase_mk hAdj hCost hDeg (const 0)) hTgt

private theorem indepToConcaveSuperset_isConcave_and_fixed (x : IndependentSetInstance) :
    (indepToConcaveSuperset x).base.IsConcave ∧ (indepToConcaveSuperset x).base.IsFixedGraph := by
  let hAdj := graphAdjMatrix x.graph
  let n := hAdj.length
  have hyN : (indepToConcaveSuperset x).base.numPlayers = n + 2 := by
    simp [indepToConcaveSuperset, NDDSBase.numPlayers_eq, hAdj, n]
  refine ⟨?_, ?_⟩
  · rw [NDDSBase.isConcave_iff]
    intro i
    rw [isDownwardClosed_iff]
    refine ⟨fun z hz ↦ (NDDSBase.mem_degSet_iff _ _ _).mp hz |>.1, fun a b hab hb ↦ ?_⟩
    rw [NDDSBase.mem_degSet_iff] at hb ⊢
    have hilt : i.1 < n + 2 := hyN ▸ i.2
    have hblt : b < n + 2 := hyN ▸ hb.1
    refine ⟨hab.trans_lt hb.1, ?_⟩
    have hm := hb.2
    simp only [indepToConcaveSuperset] at hm ⊢
    rw [list_getD_range_map _ _ _ hilt] at hm ⊢
    by_cases hin : i.1 = n
    · simp only [hin, n, hAdj, ↓reduceIte] at hm ⊢
      rw [list_getD_range_map _ _ _ hblt] at hm
      rw [list_getD_range_map _ _ _ (hab.trans_lt hblt)]
      simp [le_trans hab (of_decide_eq_true hm)]
    · have hin' : i.1 ≠ (graphAdjMatrix x.graph).length := hin
      simp only [hin', ↓reduceIte] at hm ⊢
      rw [zeroOnlyMask, list_getD_range_map _ _ _ hblt] at hm
      have hb0 : b = 0 := of_decide_eq_true hm
      have ha0 : a = 0 := by omega
      subst ha0
      rw [zeroOnlyMask, list_getD_range_map _ _ _ (by omega)]
      simp
  · rw [NDDSBase.isFixedGraph_iff]
    intro u v _; rw [NDDSBase.edgeCostOpt_eq]; exact costTableGet_allNoneCost _ u.1 v.1

/-- Exact correctness of the Theorem 3.1 reduction for `NDDS(concave, ⊇ S)` on fixed graphs. -/
theorem indepToConcaveSuperset_mem_iff (x : IndependentSetInstance) :
    x ∈ IndependentSet ↔ indepToConcaveSuperset x ∈ NDDSConcaveSupersetFixedGraph := by
  let hAdj := graphAdjMatrix x.graph
  let n := hAdj.length
  let y := indepToConcaveSuperset x
  have hyN : y.base.numPlayers = n + 2 := by
    simp [y, indepToConcaveSuperset, NDDSBase.numPlayers_eq, hAdj, n]
  let uV : Fin y.base.numPlayers := ⟨n, by omega⟩
  let uHat : Fin y.base.numPlayers := ⟨n + 1, by omega⟩
  have huV_ne : uV ≠ uHat := fun h ↦ by have := congrArg Fin.val h; dsimp [uV, uHat] at this; omega
  have hadj_entry : ∀ a b : Fin y.base.numPlayers,
      (y.base.adj.getD a.1 []).getD b.1 false =
        (if a.1 < n && b.1 < n then adjTableBool hAdj a.1 b.1
          else (decide (a.1 = n) && decide (b.1 ≠ n)) ||
            (decide (b.1 = n) && decide (a.1 ≠ n))) := by
    intro a b
    have ha : a.1 < n + 2 := hyN ▸ a.2
    have hb : b.1 < n + 2 := hyN ▸ b.2
    simp only [y, indepToConcaveSuperset]
    rw [list_getD_range_map _ _ _ ha, list_getD_range_map _ _ _ hb]
  have hadj_symm : ∀ a b : Fin y.base.numPlayers,
      (y.base.adj.getD a.1 []).getD b.1 false = (y.base.adj.getD b.1 []).getD a.1 false := by
    intro a b
    rw [hadj_entry a b, hadj_entry b a]
    by_cases h1 : a.1 < n ∧ b.1 < n
    · simp only [h1.1, h1.2, decide_true, Bool.and_self, ↓reduceIte]
      exact (adjTableBool_symm hAdj a.1 b.1).symm
    · have h2 : ¬(b.1 < n ∧ a.1 < n) := fun h ↦ h1 ⟨h.2, h.1⟩
      simp only [Bool.and_eq_true, decide_eq_true_eq, h1, h2, ↓reduceIte, Bool.or_comm]
  have hadj_iff : ∀ a b : Fin y.base.numPlayers,
      y.base.initGraph.Adj a b ↔
        (∃ (ha : a.1 < n) (hb : b.1 < n), (adjTableGraph hAdj).Adj ⟨a.1, ha⟩ ⟨b.1, hb⟩) ∨
        (a = uV ∧ b ≠ uV) ∨ (b = uV ∧ a ≠ uV) := by
    intro a b
    rw [adjTableGraph_adj_iff, ← hadj_symm a b, or_self, hadj_entry a b]
    by_cases hlt : a.1 < n ∧ b.1 < n
    · have hneU1 : a ≠ uV := fun h ↦ by have := congrArg Fin.val h; dsimp [uV] at this; omega
      have hneU2 : b ≠ uV := fun h ↦ by have := congrArg Fin.val h; dsimp [uV] at this; omega
      simp only [hlt.1, hlt.2, decide_true, Bool.and_self, ↓reduceIte, hneU1, hneU2, false_and,
        or_false]
      rw [adjTableBool_eq_true_iff hAdj ⟨a.1, hlt.1⟩ ⟨b.1, hlt.2⟩]
      exact ⟨fun ⟨_, h⟩ ↦ ⟨trivial, trivial, h⟩,
        fun ⟨_, _, h⟩ ↦ ⟨fun heq ↦ h.ne (Fin.ext (congrArg (Fin.val (n := y.base.numPlayers)) heq)),
          h⟩⟩
    · simp only [Bool.and_eq_true, decide_eq_true_eq, hlt, ↓reduceIte, Bool.or_eq_true]
      constructor
      · rintro ⟨_, ⟨han, hbn⟩ | ⟨hbn, han⟩⟩
        · exact Or.inr (Or.inl ⟨Fin.ext han, fun h ↦ hbn (congrArg Fin.val h)⟩)
        · exact Or.inr (Or.inr ⟨Fin.ext hbn, fun h ↦ han (congrArg Fin.val h)⟩)
      · rintro (⟨ha, hb, _⟩ | ⟨rfl, hbn⟩ | ⟨rfl, han⟩)
        · exact (hlt ⟨ha, hb⟩).elim
        · exact ⟨hbn.symm, Or.inl ⟨rfl, fun h ↦ hbn (Fin.ext h)⟩⟩
        · exact ⟨han, Or.inr ⟨rfl, fun h ↦ han (Fin.ext h)⟩⟩
  have hdeg_uV : ∀ d : ℕ, d ∈ y.base.degSet uV ↔ d < n + 2 ∧ d ≤ x.m := by
    intro d
    rw [NDDSBase.mem_degSet_iff]
    have hlt_iff : d < y.base.numPlayers ↔ d < n + 2 := by rw [hyN]
    rw [hlt_iff]
    have huVval : (uV : ℕ) = n := rfl
    rw [huVval]
    simp only [y, indepToConcaveSuperset]
    rw [list_getD_range_map _ _ _ (by omega : n < n + 2)]
    simp only [n, hAdj, ↓reduceIte]
    constructor
    · rintro ⟨hd, hm⟩
      rw [list_getD_range_map _ _ _ hd] at hm
      exact ⟨hd, of_decide_eq_true hm⟩
    · rintro ⟨hd, hle⟩
      refine ⟨hd, ?_⟩
      rw [list_getD_range_map _ _ _ hd]; simp [hle]
  have hdeg_other : ∀ i : Fin y.base.numPlayers, i ≠ uV → y.base.degSet i = {0} := by
    intro i hi
    ext d
    rw [NDDSBase.mem_degSet_iff, Finset.mem_singleton]
    have hlt_iff : d < y.base.numPlayers ↔ d < n + 2 := by rw [hyN]
    rw [hlt_iff]
    have hne : i.1 ≠ n := fun h ↦ hi (Fin.ext h)
    have hilt : i.1 < n + 2 := hyN ▸ i.2
    simp only [y, indepToConcaveSuperset]
    rw [list_getD_range_map _ _ _ hilt]
    have hne' : i.1 ≠ (graphAdjMatrix x.graph).length := hne
    simp only [hne', ↓reduceIte]
    constructor
    · rintro ⟨hd, hm⟩
      rw [zeroOnlyMask, list_getD_range_map _ _ _ hd] at hm
      exact of_decide_eq_true hm
    · rintro rfl
      refine ⟨by omega, ?_⟩
      rw [zeroOnlyMask, list_getD_range_map _ _ _ (by omega)]; simp
  have htarget : (indepToConcaveSuperset x).targetSet = {uHat} := by
    ext i
    rw [NDDSSubsetInstance.mem_targetSet_iff, Finset.mem_singleton]
    have hilt : i.1 < n + 2 := hyN ▸ i.2
    simp only [indepToConcaveSuperset]
    rw [list_getD_range_map _ _ _ hilt, decide_eq_true_eq]
    exact ⟨fun h ↦ Fin.ext h, fun h ↦ congrArg Fin.val h⟩
  obtain ⟨hconc, hfix⟩ := indepToConcaveSuperset_isConcave_and_fixed x
  rw [mem_NDDSConcaveSupersetFixedGraph_iff, indepSet_iff_finGraph]
  simp only [hconc, hfix, true_and, NDDSBase.hasSolution_iff, hasNDDSDesign_iff,
    mem_psneSuperset_iff, htarget, Finset.singleton_subset_iff]
  let emb : Fin n ↪ Fin y.base.numPlayers :=
    ⟨fun i ↦ ⟨i.1, by omega⟩, fun a b h ↦ Fin.ext (by simpa using congrArg Fin.val h)⟩
  have hemb_val : ∀ a : Fin n, (emb a).1 = a.1 := fun _ ↦ rfl
  have hemb_ne_uV : ∀ a : Fin n, emb a ≠ uV := fun a h ↦ by
    have h1 := congrArg Fin.val h; rw [hemb_val] at h1; dsimp [uV] at h1; exact Nat.ne_of_lt a.2 h1
  have hemb_ne_uHat : ∀ a : Fin n, emb a ≠ uHat := fun a h ↦ by
    have h1 := congrArg Fin.val h; rw [hemb_val] at h1; dsimp [uHat] at h1; omega
  constructor
  · rintro ⟨T₀, hT₀⟩
    obtain ⟨T, hsub, hIT, hmax⟩ := exists_maximal_indep_superset (adjTableGraph hAdj) T₀ hT₀.1
    let I : Finset (Fin y.base.numPlayers) := insert uHat (T.map emb)
    refine ⟨y.base.initGraph, by dsimp only [y]; simp [modCost_eq_sum_symmDiff], I,
      Finset.mem_insert_self _ _, ?_⟩
    refine (isDegreeSetEquilibrium_congr
      (inst₁ := instDecidableRelAdjTableGraph _) (inst₂ := Classical.decRel _) rfl _ _).mp ?_
    rw [isDegreeSetEquilibrium_iff]
    constructor
    · intro v hv
      have hv_ne : v ≠ uV := by
        simp only [I, Finset.mem_insert, Finset.mem_map] at hv
        rcases hv with rfl | ⟨w, _, rfl⟩
        · exact huV_ne.symm
        · exact hemb_ne_uV w
      rw [hdeg_other v hv_ne, Finset.mem_singleton, investingNeighbors_eq_card_filter,
        Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro w hwI hadj
      rw [hadj_iff] at hadj
      have hw_ne : w ≠ uV := by
        simp only [I, Finset.mem_insert, Finset.mem_map] at hwI
        rcases hwI with rfl | ⟨z, _, rfl⟩
        · exact huV_ne.symm
        · exact hemb_ne_uV z
      rcases hadj with ⟨hvlt, hwlt, hadjH⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
      · simp only [I, Finset.mem_insert, Finset.mem_map] at hv hwI
        have hvT : (⟨v.1, hvlt⟩ : Fin n) ∈ T := by
          rcases hv with rfl | ⟨a, ha, hae⟩
          · dsimp [uHat] at hvlt; omega
          · have h1 : a = ⟨v.1, hvlt⟩ := Fin.ext (by rw [← hemb_val a, hae])
            rwa [← h1]
        have hwT : (⟨w.1, hwlt⟩ : Fin n) ∈ T := by
          rcases hwI with rfl | ⟨b, hb, hbe⟩
          · dsimp [uHat] at hwlt; omega
          · have h1 : b = ⟨w.1, hwlt⟩ := Fin.ext (by rw [← hemb_val b, hbe])
            rwa [← h1]
        exact hIT hvT hwT hadjH.ne hadjH
      · exact hv_ne rfl
      · exact hw_ne rfl
    · intro v hv
      by_cases hvu : v = uV
      · subst hvu
        rw [hdeg_uV, investingNeighbors_eq_card_filter]
        intro ⟨_, hle⟩
        have hfilt : I.filter (y.base.initGraph.Adj uV) = I := by
          ext j
          simp only [Finset.mem_filter, and_iff_left_iff_imp]
          intro hj
          rw [hadj_iff]
          right; left
          refine ⟨rfl, ?_⟩
          simp only [I, Finset.mem_insert, Finset.mem_map] at hj
          rcases hj with rfl | ⟨a, _, rfl⟩
          · exact huV_ne.symm
          · exact hemb_ne_uV a
        have hnotmem : uHat ∉ T.map emb := by
          simp only [Finset.mem_map]
          rintro ⟨a, _, ha⟩
          exact hemb_ne_uHat a ha
        have hIcard : I.card = T.card + 1 := by
          rw [Finset.card_insert_of_notMem hnotmem, Finset.card_map]
        have hTcard : x.m ≤ T.card := hT₀.2 ▸ Finset.card_le_card hsub
        dsimp only [NDDSBase.initGraph_eq] at hfilt
        rw [hfilt, hIcard] at hle
        omega
      · rw [hdeg_other v hvu, Finset.mem_singleton, investingNeighbors_eq_card_filter]
        have hvlt : v.1 < n := by
          have hv1 : v.1 < n + 2 := hyN ▸ v.2
          have hv2 : v.1 ≠ n := fun h ↦ hvu (Fin.ext h)
          have hv3 : v.1 ≠ n + 1 := fun h ↦ hv (by
            have : v = uHat := Fin.ext h
            rw [this]; exact Finset.mem_insert_self _ _)
          omega
        have hvnotT : (⟨v.1, hvlt⟩ : Fin n) ∉ T := fun hmem ↦
          hv (Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨⟨v.1, hvlt⟩, hmem, Fin.ext rfl⟩))
        obtain ⟨w, hwT, hadjH⟩ := hmax ⟨v.1, hvlt⟩ hvnotT
        have hpos : 0 < (I.filter ((adjTableGraph y.base.adj).Adj v)).card := by
          refine Finset.card_pos.mpr ⟨emb w, Finset.mem_filter.mpr
            ⟨Finset.mem_insert_of_mem (Finset.mem_map_of_mem emb hwT), ?_⟩⟩
          rw [hadj_iff]
          exact Or.inl ⟨hvlt, w.2, hadjH⟩
        omega
  · rintro ⟨G, hcost, I, huHatI, heq⟩
    have hG : G = y.base.initGraph := eq_initGraph_of_isFixedGraph hfix hcost
    subst hG
    replace heq := (isDegreeSetEquilibrium_congr
      (inst₁ := Classical.decRel _) (inst₂ := instDecidableRelAdjTableGraph _) rfl _ _).mp heq
    rw [isDegreeSetEquilibrium_iff] at heq
    have huVnotI : uV ∉ I := by
      intro huVI
      have h0 := heq.1 uHat huHatI
      rw [hdeg_other uHat huV_ne.symm, Finset.mem_singleton, investingNeighbors_eq_card_filter,
        Finset.card_eq_zero, Finset.filter_eq_empty_iff] at h0
      exact h0 huVI ((hadj_iff uHat uV).mpr (Or.inr (Or.inr ⟨rfl, huV_ne.symm⟩)))
    have huVdeg : x.m + 1 ≤ (I.filter ((adjTableGraph y.base.adj).Adj uV)).card := by
      have hnd := heq.2 uV huVnotI
      rw [hdeg_uV, investingNeighbors_eq_card_filter] at hnd
      have hlt : (I.filter ((adjTableGraph y.base.adj).Adj uV)).card < n + 2 := by
        have hsub : I.filter ((adjTableGraph y.base.adj).Adj uV) ⊆ Finset.univ.erase uV :=
          fun j hj ↦ Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hj).2.ne.symm, Finset.mem_univ j⟩
        have hle := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem (Finset.mem_univ uV), Finset.card_univ,
          Fintype.card_fin] at hle
        omega
      by_contra hle
      exact hnd ⟨hlt, by omega⟩
    let T : Finset (Fin n) := Finset.univ.filter fun i ↦ emb i ∈ I
    have hcardT : x.m ≤ T.card := by
      have hfilt : I.filter ((adjTableGraph y.base.adj).Adj uV) = I := by
        ext j
        simp only [Finset.mem_filter, and_iff_left_iff_imp]
        intro hj
        rw [hadj_iff]
        exact Or.inr (Or.inl ⟨rfl, fun h ↦ huVnotI (h ▸ hj)⟩)
      have hIeq : I = insert uHat (T.map emb) := by
        ext j
        simp only [Finset.mem_insert, Finset.mem_map, T, Finset.mem_filter, Finset.mem_univ,
          true_and]
        constructor
        · intro hj
          by_cases hju : j = uHat
          · exact Or.inl hju
          · right
            have hjlt : j.1 < n := by
              have h1 : j.1 < n + 2 := hyN ▸ j.2
              have h2 : j.1 ≠ n := fun h ↦ huVnotI (by convert hj; exact Fin.ext h.symm)
              have h3 : j.1 ≠ n + 1 := fun h ↦ hju (Fin.ext h)
              omega
            exact ⟨⟨j.1, hjlt⟩, by convert hj, Fin.ext rfl⟩
        · rintro (rfl | ⟨a, ha, rfl⟩)
          · exact huHatI
          · exact ha
      have hnotmem : uHat ∉ T.map emb := by
        simp only [Finset.mem_map]
        rintro ⟨a, _, ha⟩
        exact hemb_ne_uHat a ha
      rw [hfilt, hIeq, Finset.card_insert_of_notMem hnotmem, Finset.card_map] at huVdeg
      omega
    have hInd : (adjTableGraph hAdj).IsIndepSet (T : Set _) := by
      intro a ha b hb _ hadjH
      have haI : emb a ∈ I := (Finset.mem_filter.mp ha).2
      have hbI : emb b ∈ I := (Finset.mem_filter.mp hb).2
      have h0 := heq.1 (emb a) haI
      rw [hdeg_other (emb a) (hemb_ne_uV a), Finset.mem_singleton,
        investingNeighbors_eq_card_filter, Finset.card_eq_zero, Finset.filter_eq_empty_iff] at h0
      exact h0 hbI ((hadj_iff (emb a) (emb b)).mpr (Or.inl ⟨a.2, b.2, hadjH⟩))
    obtain ⟨T', hT'sub, hT'card⟩ := Finset.exists_subset_card_eq hcardT
    exact ⟨T', fun a ha b hb hab ↦ hInd (hT'sub ha) (hT'sub hb) hab, hT'card⟩

/-- Theorem 3.1 (`thm:concave-supset-hardness`): `NDDS(concave, ⊇ S)` on fixed graphs (`γ = ∞`)
is `NP`-hard. -/
theorem nddsConcaveSupersetFixedGraph_npHard :
    NPHard encNDDSSubsetInstance NDDSConcaveSupersetFixedGraph :=
  IndependentSet_npHard.trans
    ⟨indepToConcaveSuperset, computableInPolyTime_indepToConcaveSuperset,
      indepToConcaveSuperset_mem_iff⟩

/-- `NDDS(concave, ⊇ S)` on fixed graphs (`γ = ∞`) is `NP`-complete. -/
theorem nddsConcaveSupersetFixedGraph_npComplete :
    NPComplete encNDDSSubsetInstance NDDSConcaveSupersetFixedGraph :=
  ⟨nddsConcaveSupersetFixedGraph_mem_NP, nddsConcaveSupersetFixedGraph_npHard⟩

/-- Theorem 3.1 (`thm:concave-supset-hardness`): `NDDS(concave, ⊇ S)` is `NP`-hard. -/
theorem nddsConcaveSuperset_npHard :
    NPHard encNDDSSubsetInstance NDDSConcaveSuperset :=
  IndependentSet_npHard.trans
    ⟨indepToConcaveSuperset, computableInPolyTime_indepToConcaveSuperset, fun x ↦ by
      rw [indepToConcaveSuperset_mem_iff x, mem_NDDSConcaveSupersetFixedGraph_iff,
        mem_NDDSConcaveSuperset_iff]
      obtain ⟨_, hfix⟩ := indepToConcaveSuperset_isConcave_and_fixed x
      simp [hfix]⟩

/-- Theorem 3.1 (`thm:concave-supset-hardness`): `NDDS(concave, ⊇ S)` is `NP`-complete. -/
theorem nddsConcaveSuperset_npComplete :
    NPComplete encNDDSSubsetInstance NDDSConcaveSuperset :=
  ⟨nddsConcaveSuperset_mem_NP, nddsConcaveSuperset_npHard⟩

/-- `NDDS(sigmoid, ⊇ S)` is `NP`-hard (Table 1). -/
theorem nddsSigmoidSuperset_npHard :
    NPHard encNDDSSubsetInstance NDDSSigmoidSuperset :=
  IndependentSet_npHard.trans
    ⟨indepToConcaveSuperset, computableInPolyTime_indepToConcaveSuperset, fun x ↦ by
      rw [indepToConcaveSuperset_mem_iff x, mem_NDDSConcaveSupersetFixedGraph_iff,
        mem_NDDSSigmoidSuperset_iff]
      obtain ⟨hconc, hfix⟩ := indepToConcaveSuperset_isConcave_and_fixed x
      exact ⟨fun ⟨_, _, hs⟩ ↦ ⟨hconc.isSigmoid, hs⟩, fun ⟨_, hs⟩ ↦ ⟨hconc, hfix, hs⟩⟩⟩

/-- `NDDS(sigmoid, ⊇ S)` is `NP`-complete (Table 1). -/
theorem nddsSigmoidSuperset_npComplete :
    NPComplete encNDDSSubsetInstance NDDSSigmoidSuperset :=
  ⟨nddsSigmoidSuperset_mem_NP, nddsSigmoidSuperset_npHard⟩

/-- `NDDS(general, ⊇ S)` is `NP`-hard (Table 1). -/
theorem nddsGeneralSuperset_npHard :
    NPHard encNDDSSubsetInstance NDDSGeneralSuperset :=
  IndependentSet_npHard.trans
    ⟨indepToConcaveSuperset, computableInPolyTime_indepToConcaveSuperset, fun x ↦ by
      rw [indepToConcaveSuperset_mem_iff x, mem_NDDSConcaveSupersetFixedGraph_iff,
        mem_NDDSGeneralSuperset_iff]
      obtain ⟨hconc, hfix⟩ := indepToConcaveSuperset_isConcave_and_fixed x
      exact ⟨fun ⟨_, _, hs⟩ ↦ hs, fun hs ↦ ⟨hconc, hfix, hs⟩⟩⟩

/-- `NDDS(general, ⊇ S)` is `NP`-complete (Table 1). -/
theorem nddsGeneralSuperset_npComplete :
    NPComplete encNDDSSubsetInstance NDDSGeneralSuperset :=
  ⟨nddsGeneralSuperset_mem_NP, nddsGeneralSuperset_npHard⟩

end Papers.arxiv_2002_10627
