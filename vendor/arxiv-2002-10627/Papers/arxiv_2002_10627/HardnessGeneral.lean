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

public import CslibFrontier.Computability.Complexity.Problems.VertexCover
public import CslibFrontier.Computability.Complexity.Reduction
public import Papers.arxiv_2002_10627.HardnessConcave

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith

/-!
# Section 3 NP-Hardness: General Functions (Theorems 3.2 & 3.3)

Proves Theorems 3.2 (`thm:general-hardness-cornuejols`) and 3.3 (`th:general-g-hardness`) of
`arXiv:2002.10627` unconditionally under standard Lean axioms via the paper's self-contained
Appendix reduction from `VertexCover`, plus the Table 1 corollary for `NDDS(general, =S)`.
-/

public section

namespace Papers.arxiv_2002_10627

open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

/-- List all unordered edges `(a, b)` (`a < b < n`) of `adjTableGraph adj`. -/
def undirectedEdgePairs (adj : List (List Bool)) : List (ℕ × ℕ) :=
  (List.range adj.length).flatMap fun a ↦
    ((List.range adj.length).filter fun b ↦ decide (a < b) && adjTableBool adj a b).map
      fun b ↦ (a, b)

/-- `undirectedEdgePairs` is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_undirectedEdgePairs :
    ComputableInPolyTime undirectedEdgePairs (encList (encList encBool))
      (encList (encPair encUnary encUnary)) := by
  unfold undirectedEdgePairs
  apply flatMapWithInput (by fun_prop)
  apply mapWithInput
  · apply filterWithInput (by fun_prop)
    exact bool_and.comp ((by fun_prop : ComputableInPolyTime
      (fun r : (List (List Bool) × ℕ) × ℕ ↦ decide (r.1.2 < r.2)) _ encBool).prod
      computableInPolyTime_adjTableBool)
  · fun_prop

private theorem mem_undirectedEdgePairs_iff (adj : List (List Bool)) (a b : ℕ) :
    (a, b) ∈ undirectedEdgePairs adj ↔
      a < adj.length ∧ b < adj.length ∧ a < b ∧ adjTableBool adj a b = true := by
  simp only [undirectedEdgePairs, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range,
    Bool.and_eq_true, decide_eq_true_eq, Prod.mk.injEq]
  constructor
  · rintro ⟨u, hu, v, ⟨hv, hlt, hadj⟩, rfl, rfl⟩
    exact ⟨hu, hv, hlt, hadj⟩
  · rintro ⟨hu, hv, hlt, hadj⟩
    exact ⟨a, hu, b, ⟨hv, hlt, hadj⟩, rfl, rfl⟩

private theorem nodup_undirectedEdgePairs (adj : List (List Bool)) :
    (undirectedEdgePairs adj).Nodup := by
  unfold undirectedEdgePairs
  refine List.nodup_flatMap.mpr ⟨fun u _ ↦ ?_, ?_⟩
  · exact (List.nodup_range.filter _).map fun a b h ↦ (Prod.mk.inj h).2
  · refine List.nodup_range.imp_of_mem fun {u v} _ _ huv p hp1 hp2 ↦ ?_
    simp only [List.mem_map] at hp1 hp2
    obtain ⟨_, _, rfl⟩ := hp1
    obtain ⟨_, _, h2⟩ := hp2
    exact huv (Prod.mk.inj h2).1.symm

/-- Adjacency entry for the Appendix vertex-cover gadget graph. -/
private def vcEdgeEntry (n m : ℕ) (edges : List (ℕ × ℕ)) (i j : ℕ) : Bool :=
  if i < n then
    if j = n + m then true
    else if n ≤ j && j < n + m then
      let e := edges.getD (j - n) (0, 0)
      decide (i = e.1) || decide (i = e.2)
    else false
  else if j < n then
    if i = n + m then true
    else if n ≤ i && i < n + m then
      let e := edges.getD (i - n) (0, 0)
      decide (j = e.1) || decide (j = e.2)
    else false
  else false

/-- Adjacency matrix of the Appendix vertex-cover gadget graph for `hAdj`. -/
private def vcGadgetAdj (hAdj : List (List Bool)) : List (List Bool) :=
  let n := hAdj.length
  let edges := undirectedEdgePairs hAdj
  let m := edges.length
  let N := n + m + 1
  (List.range N).map fun i ↦ (List.range N).map fun j ↦ vcEdgeEntry n m edges i j

/-- Degree-set table of the Appendix vertex-cover gadget graph for `(hAdj, k)`. -/
private def vcGadgetDeg (hAdj : List (List Bool)) (k : ℕ) : List (List Bool) :=
  let n := hAdj.length
  let edges := undirectedEdgePairs hAdj
  let m := edges.length
  let N := n + m + 1
  (List.range N).map fun i ↦
    if i < n then
      let degH := (List.range n).countP fun j ↦ adjTableBool hAdj i j
      (List.range N).map fun d ↦ decide (d = 0) || decide (d = degH + 1)
    else if i < n + m then
      (List.range N).map fun d ↦ decide (d = 1) || decide (d = 2)
    else
      (List.range N).map fun d ↦ decide (d ≤ k)

/-- Appendix reduction from `VertexCover` to `GeneralFactorLang` (proving Theorems 3.2 and 3.3
unconditionally under standard Lean axioms). -/
def vcToGeneralFactor (x : VertexCoverInstance) : GeneralFactorInstance :=
  let hAdj := graphAdjMatrix x.graph
  if decide (x.k ≤ hAdj.length) then
    ⟨vcGadgetAdj hAdj, vcGadgetDeg hAdj x.k⟩
  else
    ⟨[[false]], [[false]]⟩

private theorem computableInPolyTime_vcEdgeEntry :
    ComputableInPolyTime
      (fun r : (((ℕ × ℕ) × List (ℕ × ℕ)) × ℕ) × ℕ ↦
        vcEdgeEntry r.1.1.1.1 r.1.1.1.2 r.1.1.2 r.1.2 r.2)
      (encPair (encPair (encPair (encPair encUnary encUnary)
        (encList (encPair encUnary encUnary))) encUnary) encUnary) encBool := by
  unfold vcEdgeEntry
  have hhalf : ∀ (fA fB : ((((ℕ × ℕ) × List (ℕ × ℕ)) × ℕ) × ℕ) → ℕ),
      ComputableInPolyTime fA
        (encPair (encPair (encPair (encPair encUnary encUnary)
          (encList (encPair encUnary encUnary))) encUnary) encUnary) encUnary →
      ComputableInPolyTime fB
        (encPair (encPair (encPair (encPair encUnary encUnary)
          (encList (encPair encUnary encUnary))) encUnary) encUnary) encUnary →
      ComputableInPolyTime
        (fun r : (((ℕ × ℕ) × List (ℕ × ℕ)) × ℕ) × ℕ ↦
          if fB r = r.1.1.1.1 + r.1.1.1.2 then true
          else if r.1.1.1.1 ≤ fB r && fB r < r.1.1.1.1 + r.1.1.1.2 then
            let e := r.1.1.2.getD (fB r - r.1.1.1.1) (0, 0)
            decide (fA r = e.1) || decide (fA r = e.2)
          else false)
        (encPair (encPair (encPair (encPair encUnary encUnary)
          (encList (encPair encUnary encUnary))) encUnary) encUnary) encBool := by
    intro fA fB hfA hfB
    have hnR : ComputableInPolyTime
        (fun r : (((ℕ × ℕ) × List (ℕ × ℕ)) × ℕ) × ℕ ↦ r.1.1.1.1)
        (encPair (encPair (encPair (encPair encUnary encUnary)
          (encList (encPair encUnary encUnary))) encUnary) encUnary) encUnary := by fun_prop
    have hsumR : ComputableInPolyTime
        (fun r : (((ℕ × ℕ) × List (ℕ × ℕ)) × ℕ) × ℕ ↦ r.1.1.1.1 + r.1.1.1.2)
        (encPair (encPair (encPair (encPair encUnary encUnary)
          (encList (encPair encUnary encUnary))) encUnary) encUnary) encUnary := by fun_prop
    have hget : ComputableInPolyTime
        (fun r : (((ℕ × ℕ) × List (ℕ × ℕ)) × ℕ) × ℕ ↦
          r.1.1.2.getD (fB r - r.1.1.1.1) (0, 0))
        (encPair (encPair (encPair (encPair encUnary encUnary)
          (encList (encPair encUnary encUnary))) encUnary) encUnary) (encPair encUnary encUnary) :=
      listGetDWithInput (by fun_prop) (unary_sub.comp (hfB.prod hnR)) (0, 0)
    have hmatch : ComputableInPolyTime
        (fun r : (((ℕ × ℕ) × List (ℕ × ℕ)) × ℕ) × ℕ ↦
          decide (fA r = (r.1.1.2.getD (fB r - r.1.1.1.1) (0, 0)).1) ||
            decide (fA r = (r.1.1.2.getD (fB r - r.1.1.1.1) (0, 0)).2))
        (encPair (encPair (encPair (encPair encUnary encUnary)
          (encList (encPair encUnary encUnary))) encUnary) encUnary) encBool :=
      bool_or.comp ((hfA.decide_eq' hget.fst').prod (hfA.decide_eq' hget.snd'))
    have hrange : ComputableInPolyTime
        (fun r : (((ℕ × ℕ) × List (ℕ × ℕ)) × ℕ) × ℕ ↦
          decide (r.1.1.1.1 ≤ fB r) && decide (fB r < r.1.1.1.1 + r.1.1.1.2))
        (encPair (encPair (encPair (encPair encUnary encUnary)
          (encList (encPair encUnary encUnary))) encUnary) encUnary) encBool :=
      bool_and.comp
        ((unary_le.comp (hnR.prod hfB)).prod (unary_lt.comp (hfB.prod hsumR)))
    have inner := ComputableInPolyTime.ite hrange hmatch (const false)
    have htop : ComputableInPolyTime
        (fun r : (((ℕ × ℕ) × List (ℕ × ℕ)) × ℕ) × ℕ ↦ decide (fB r = r.1.1.1.1 + r.1.1.1.2))
        (encPair (encPair (encPair (encPair encUnary encUnary)
          (encList (encPair encUnary encUnary))) encUnary) encUnary) encBool :=
      hfB.decide_eq' hsumR
    simpa only [decide_eq_true_eq, Bool.and_eq_true] using
      ComputableInPolyTime.ite htop (const true) inner
  have h1 := hhalf (fun r ↦ r.1.2) (fun r ↦ r.2) (by fun_prop) (by fun_prop)
  have h2 := hhalf (fun r ↦ r.2) (fun r ↦ r.1.2) (by fun_prop) (by fun_prop)
  have hc1 : ComputableInPolyTime
      (fun r : (((ℕ × ℕ) × List (ℕ × ℕ)) × ℕ) × ℕ ↦ decide (r.1.2 < r.1.1.1.1))
      (encPair (encPair (encPair (encPair encUnary encUnary)
        (encList (encPair encUnary encUnary))) encUnary) encUnary) encBool := by fun_prop
  have hc2 : ComputableInPolyTime
      (fun r : (((ℕ × ℕ) × List (ℕ × ℕ)) × ℕ) × ℕ ↦ decide (r.2 < r.1.1.1.1))
      (encPair (encPair (encPair (encPair encUnary encUnary)
        (encList (encPair encUnary encUnary))) encUnary) encUnary) encBool := by fun_prop
  simpa only [decide_eq_true_eq] using
    ComputableInPolyTime.ite hc1 h1 (ComputableInPolyTime.ite hc2 h2 (const false))

/-- `vcToGeneralFactor` is polynomial-time. -/
theorem computableInPolyTime_vcToGeneralFactor :
    ComputableInPolyTime vcToGeneralFactor encVertexCoverInstance encGeneralFactorInstance := by
  unfold vcToGeneralFactor vcGadgetAdj vcGadgetDeg
  have hHAdj : ComputableInPolyTime (fun x : VertexCoverInstance ↦ graphAdjMatrix x.graph)
      encVertexCoverInstance (encList (encList encBool)) := by fun_prop
  have hn : ComputableInPolyTime (fun x : VertexCoverInstance ↦ (graphAdjMatrix x.graph).length)
      encVertexCoverInstance encUnary := (length_list (encList encBool)).comp hHAdj
  have hE : ComputableInPolyTime
      (fun x : VertexCoverInstance ↦ undirectedEdgePairs (graphAdjMatrix x.graph))
      encVertexCoverInstance (encList (encPair encUnary encUnary)) :=
    computableInPolyTime_undirectedEdgePairs.comp hHAdj
  have hm : ComputableInPolyTime
      (fun x : VertexCoverInstance ↦ (undirectedEdgePairs (graphAdjMatrix x.graph)).length)
      encVertexCoverInstance encUnary :=
    (length_list (encPair encUnary encUnary)).comp hE
  have hN : ComputableInPolyTime
      (fun x : VertexCoverInstance ↦
        (graphAdjMatrix x.graph).length + (undirectedEdgePairs (graphAdjMatrix x.graph)).length + 1)
      encVertexCoverInstance encUnary :=
    unary_add.comp ((unary_add.comp (hn.prod hm)).prod (const 1))
  have hk : ComputableInPolyTime (fun x : VertexCoverInstance ↦ x.k)
      encVertexCoverInstance encNat := by fun_prop
  have hCond : ComputableInPolyTime
      (fun x : VertexCoverInstance ↦ decide (x.k ≤ (graphAdjMatrix x.graph).length))
      encVertexCoverInstance encBool :=
    binary_le.comp (hk.prod (unary_to_binary.comp hn))
  have hAdj : ComputableInPolyTime
      (fun x : VertexCoverInstance ↦
        (List.range ((graphAdjMatrix x.graph).length +
          (undirectedEdgePairs (graphAdjMatrix x.graph)).length + 1)).map fun i ↦
          (List.range ((graphAdjMatrix x.graph).length +
            (undirectedEdgePairs (graphAdjMatrix x.graph)).length + 1)).map fun j ↦
            vcEdgeEntry (graphAdjMatrix x.graph).length
              (undirectedEdgePairs (graphAdjMatrix x.graph)).length
              (undirectedEdgePairs (graphAdjMatrix x.graph)) i j)
      encVertexCoverInstance (encList (encList encBool)) := by
    apply mapWithInput (range.comp hN)
    apply mapWithInput (range.comp (hN.comp (fst _ _)))
    have harg : ComputableInPolyTime
        (fun r : (VertexCoverInstance × ℕ) × ℕ ↦
          (((((graphAdjMatrix r.1.1.graph).length,
            (undirectedEdgePairs (graphAdjMatrix r.1.1.graph)).length),
            undirectedEdgePairs (graphAdjMatrix r.1.1.graph)), r.1.2), r.2))
        (encPair (encPair encVertexCoverInstance encUnary) encUnary)
        (encPair (encPair (encPair (encPair encUnary encUnary)
          (encList (encPair encUnary encUnary))) encUnary) encUnary) :=
      ((((hn.comp ((fst _ _).comp (fst _ _))).prod
          (hm.comp ((fst _ _).comp (fst _ _)))).prod
        (hE.comp ((fst _ _).comp (fst _ _)))).prod
        ((snd _ _).comp (fst _ _))).prod (snd _ _)
    exact computableInPolyTime_vcEdgeEntry.comp harg
  have hDeg : ComputableInPolyTime
      (fun x : VertexCoverInstance ↦
        (List.range ((graphAdjMatrix x.graph).length +
          (undirectedEdgePairs (graphAdjMatrix x.graph)).length + 1)).map fun i ↦
          if i < (graphAdjMatrix x.graph).length then
            let degH := (List.range (graphAdjMatrix x.graph).length).countP fun j ↦
              adjTableBool (graphAdjMatrix x.graph) i j
            (List.range ((graphAdjMatrix x.graph).length +
              (undirectedEdgePairs (graphAdjMatrix x.graph)).length + 1)).map fun d ↦
              decide (d = 0) || decide (d = degH + 1)
          else if i < (graphAdjMatrix x.graph).length +
              (undirectedEdgePairs (graphAdjMatrix x.graph)).length then
            (List.range ((graphAdjMatrix x.graph).length +
              (undirectedEdgePairs (graphAdjMatrix x.graph)).length + 1)).map fun d ↦
              decide (d = 1) || decide (d = 2)
          else
            (List.range ((graphAdjMatrix x.graph).length +
              (undirectedEdgePairs (graphAdjMatrix x.graph)).length + 1)).map fun d ↦
              decide (d ≤ x.k))
      encVertexCoverInstance (encList (encList encBool)) := by
    apply mapWithInput (range.comp hN)
    have hdegH : ComputableInPolyTime
        (fun q : VertexCoverInstance × ℕ ↦
          (List.range (graphAdjMatrix q.1.graph).length).countP fun j ↦
            adjTableBool (graphAdjMatrix q.1.graph) q.2 j)
        (encPair encVertexCoverInstance encUnary) encUnary := by
      apply countPWithInput (range.comp (hn.comp (fst _ _)))
      exact computableInPolyTime_adjTableBool.comp
        (((hHAdj.comp ((fst _ _).comp (fst _ _))).prod ((snd _ _).comp (fst _ _))).prod (snd _ _))
    have hb1 : ComputableInPolyTime
        (fun q : VertexCoverInstance × ℕ ↦
          (List.range ((graphAdjMatrix q.1.graph).length +
            (undirectedEdgePairs (graphAdjMatrix q.1.graph)).length + 1)).map fun d ↦
            decide (d = 0) ||
              decide (d = ((List.range (graphAdjMatrix q.1.graph).length).countP fun j ↦
                adjTableBool (graphAdjMatrix q.1.graph) q.2 j) + 1))
        (encPair encVertexCoverInstance encUnary) (encList encBool) := by
      apply mapWithInput (range.comp (hN.comp (fst _ _)))
      exact bool_or.comp
        (((snd _ _).decide_eq' (const 0)).prod
          ((snd _ _).decide_eq' (unary_add.comp ((hdegH.comp (fst _ _)).prod (const 1)))))
    have hb2 : ComputableInPolyTime
        (fun q : VertexCoverInstance × ℕ ↦
          (List.range ((graphAdjMatrix q.1.graph).length +
            (undirectedEdgePairs (graphAdjMatrix q.1.graph)).length + 1)).map fun d ↦
            decide (d = 1) || decide (d = 2))
        (encPair encVertexCoverInstance encUnary) (encList encBool) := by
      apply mapWithInput (range.comp (hN.comp (fst _ _)))
      exact bool_or.comp (((snd _ _).decide_eq' (const 1)).prod ((snd _ _).decide_eq' (const 2)))
    have hb3 : ComputableInPolyTime
        (fun q : VertexCoverInstance × ℕ ↦
          (List.range ((graphAdjMatrix q.1.graph).length +
            (undirectedEdgePairs (graphAdjMatrix q.1.graph)).length + 1)).map fun d ↦
            decide (d ≤ q.1.k))
        (encPair encVertexCoverInstance encUnary) (encList encBool) := by
      apply mapWithInput (range.comp (hN.comp (fst _ _)))
      have hkR : ComputableInPolyTime
          (fun r : (VertexCoverInstance × ℕ) × ℕ ↦ r.1.1.k)
          (encPair (encPair encVertexCoverInstance encUnary) encUnary) encNat := by fun_prop
      exact binary_le.comp ((unary_to_binary.comp (snd _ _)).prod hkR)
    have hc1 : ComputableInPolyTime
        (fun q : VertexCoverInstance × ℕ ↦ decide (q.2 < (graphAdjMatrix q.1.graph).length))
        (encPair encVertexCoverInstance encUnary) encBool :=
      unary_lt.comp ((snd _ _).prod (hn.comp (fst _ _)))
    have hc2 : ComputableInPolyTime
        (fun q : VertexCoverInstance × ℕ ↦
          decide (q.2 < (graphAdjMatrix q.1.graph).length +
            (undirectedEdgePairs (graphAdjMatrix q.1.graph)).length))
        (encPair encVertexCoverInstance encUnary) encBool :=
      unary_lt.comp ((snd _ _).prod (unary_add.comp ((hn.comp (fst _ _)).prod (hm.comp (fst _ _)))))
    simpa only [decide_eq_true_eq] using
      ComputableInPolyTime.ite hc1 hb1 (ComputableInPolyTime.ite hc2 hb2 hb3)
  have hMain := computableInPolyTime_generalFactor_mk hAdj hDeg
  exact ComputableInPolyTime.ite hCond hMain
    (const (⟨[[false]], [[false]]⟩ : GeneralFactorInstance))

private theorem vertexCover_iff_finGraph (x : VertexCoverInstance) :
    x ∈ VertexCover ↔
      x.k ≤ (graphAdjMatrix x.graph).length ∧
      ∃ S : Finset (Fin (graphAdjMatrix x.graph).length),
        (∀ u v, (adjTableGraph (graphAdjMatrix x.graph)).Adj u v → u ∈ S ∨ v ∈ S) ∧
        S.card ≤ x.k := by
  have hlen : x.graph.vertices.toFinset.card = (graphAdjMatrix x.graph).length := by
    rw [graphAdjMatrix_length, Graph.length_distinctVertices]
  rw [mem_VertexCover_iff_exists_card_le, hlen]
  refine and_congr_right fun _ ↦ ?_
  let e : Fin (graphAdjMatrix x.graph).length ≃ {v // v ∈ x.graph.vertices} :=
    (finCongr (graphAdjMatrix_length x.graph)).trans x.graph.vertexEquiv
  have he_adj : ∀ u v, (adjTableGraph (graphAdjMatrix x.graph)).Adj u v ↔
      x.graph.induced.Adj (e u) (e v) := fun u v ↦ adjTableGraph_graphAdjMatrix_iff x.graph u v
  constructor
  · rintro ⟨S, hSV, hcov, hcard⟩
    let S' : Finset (Fin (graphAdjMatrix x.graph).length) :=
      Finset.univ.filter fun i ↦ (e i : ℕ) ∈ S
    refine ⟨S', fun u v huv ↦ ?_, ?_⟩
    · have huv' := (he_adj u v).mp huv
      rcases hcov (e u).1 (e u).2 (e v).1 (e v).2 huv' with hu | hv
      · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩)
      · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩)
    · have hle : S'.card ≤ S.card := by
        refine Finset.card_le_card_of_injOn (fun i ↦ (e i : ℕ))
          (fun i hi ↦ (Finset.mem_filter.mp hi).2)
          (fun a _ b _ hab ↦ e.injective (Subtype.ext hab))
      exact hle.trans hcard
  · rintro ⟨S', hcov, hcard⟩
    refine ⟨S'.image (fun i ↦ (e i : ℕ)), ?_, ?_, (Finset.card_image_le).trans hcard⟩
    · intro v hv
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv
      exact (e i).2
    · intro u hu v hv huv
      let u' := e.symm ⟨u, hu⟩
      let v' := e.symm ⟨v, hv⟩
      have huv' : (adjTableGraph (graphAdjMatrix x.graph)).Adj u' v' := by
        rw [he_adj, Graph.induced_adj, e.apply_symm_apply, e.apply_symm_apply]
        exact huv
      rcases hcov u' v' huv' with hu' | hv'
      · left; exact Finset.mem_image.mpr ⟨u', hu', by simp [u']⟩
      · right; exact Finset.mem_image.mpr ⟨v', hv', by simp [v']⟩

/-- Exact correctness of `vcToGeneralFactor` (Appendix proof of Theorems 3.2 and 3.3). -/
theorem vcToGeneralFactor_mem_iff (x : VertexCoverInstance) :
    x ∈ VertexCover ↔ vcToGeneralFactor x ∈ GeneralFactorLang := by
  rw [vertexCover_iff_finGraph]
  let hAdj := graphAdjMatrix x.graph
  let n := hAdj.length
  by_cases hkn : x.k ≤ n
  · let edges := undirectedEdgePairs hAdj
    let m := edges.length
    let N := n + m + 1
    have hvc : vcToGeneralFactor x = ⟨vcGadgetAdj hAdj, vcGadgetDeg hAdj x.k⟩ := by
      unfold vcToGeneralFactor
      have hkn' : x.k ≤ (graphAdjMatrix x.graph).length := hkn
      simp only [hkn', decide_true, ↓reduceIte, hAdj]
    rw [hvc, mem_GeneralFactorLang_iff]
    have hkn' : x.k ≤ (graphAdjMatrix x.graph).length := hkn
    simp only [hkn', true_and]
    change (∃ S : Finset (Fin n),
        (∀ u v, (adjTableGraph hAdj).Adj u v → u ∈ S ∨ v ∈ S) ∧ S.card ≤ x.k) ↔
      ∃ H : SimpleGraph (Fin (vcGadgetAdj hAdj).length), H ≤ adjTableGraph (vcGadgetAdj hAdj) ∧
        let _ : DecidableRel H.Adj := Classical.decRel H.Adj
        ∀ i : Fin (vcGadgetAdj hAdj).length,
          H.degree i ∈ (Finset.range (vcGadgetAdj hAdj).length).filter
            fun d ↦ ((vcGadgetDeg hAdj x.k).getD i.1 []).getD d false = true
    have hgLen : (vcGadgetAdj hAdj).length = N := by simp [vcGadgetAdj, N, m, edges, n]
    have hvcSymm : ∀ a b, vcEdgeEntry n m edges a b = vcEdgeEntry n m edges b a := by
      intro a b
      unfold vcEdgeEntry
      by_cases ha : a < n <;> by_cases hb : b < n
      · have h1 : ¬(b = n + m) := by omega
        have h2 : ¬(a = n + m) := by omega
        have h3 : ¬(n ≤ b) := by omega
        have h4 : ¬(n ≤ a) := by omega
        simp [ha, hb, h1, h2, h3, h4]
      · simp [ha, hb]
      · simp [ha, hb]
      · simp [ha, hb]
    have hadjG_iff : ∀ a b : Fin (vcGadgetAdj hAdj).length,
        (adjTableGraph (vcGadgetAdj hAdj)).Adj a b ↔ vcEdgeEntry n m edges a.1 b.1 = true := by
      intro a b
      have ha : a.1 < N := hgLen ▸ a.2
      have hb : b.1 < N := hgLen ▸ b.2
      have hget : ((vcGadgetAdj hAdj).getD a.1 []).getD b.1 false =
          vcEdgeEntry n m edges a.1 b.1 := by
        unfold vcGadgetAdj
        rw [list_getD_range_map _ _ _ ha, list_getD_range_map _ _ _ hb]
      have hget' : ((vcGadgetAdj hAdj).getD b.1 []).getD a.1 false =
          vcEdgeEntry n m edges a.1 b.1 := by
        unfold vcGadgetAdj
        rw [list_getD_range_map _ _ _ hb, list_getD_range_map _ _ _ ha, hvcSymm]
      rw [adjTableGraph_adj_iff, hget, hget', or_self]
      refine ⟨fun h ↦ h.2, fun h ↦ ⟨fun heq ↦ ?_, h⟩⟩
      subst heq
      unfold vcEdgeEntry at h
      split_ifs at h <;> simp_all
      omega
    have hdegH_eq : ∀ v : Fin n,
        ((List.range n).countP fun j ↦ adjTableBool hAdj v.1 j) =
          (edges.countP fun e ↦ decide (v.1 = e.1) || decide (v.1 = e.2)) := by
      intro v
      rw [List.countP_eq_length_filter, List.countP_eq_length_filter]
      have h1 : ((List.range n).filter fun j ↦ adjTableBool hAdj v.1 j).length =
          ((Finset.range n).filter fun j ↦ adjTableBool hAdj v.1 j = true).card := by
        rw [← List.toFinset_card_of_nodup (List.nodup_range.filter _)]
        congr 1; ext j; simp [List.mem_toFinset]
      have h2 : (edges.filter fun e ↦ decide (v.1 = e.1) || decide (v.1 = e.2)).length =
          (edges.toFinset.filter fun e ↦ v.1 = e.1 ∨ v.1 = e.2).card := by
        rw [← List.toFinset_card_of_nodup ((nodup_undirectedEdgePairs hAdj).filter _)]
        congr 1; ext e; simp [List.mem_toFinset, Bool.or_eq_true, edges]
      rw [h1, h2]
      refine Finset.card_bij
        (fun j _ ↦ if v.1 < j then (v.1, j) else (j, v.1))
        (fun j hj ↦ ?_) (fun a ha b hb hab ↦ ?_) (fun e he ↦ ?_)
      · simp only [Finset.mem_filter, Finset.mem_range, List.mem_toFinset] at hj ⊢
        obtain ⟨hjlt, hadj⟩ := hj
        have hne : v.1 ≠ j := adjTableBool_ne_of_eq_true hadj
        by_cases hvj : v.1 < j
        · simp only [hvj, ↓reduceIte]
          exact ⟨(mem_undirectedEdgePairs_iff hAdj v.1 j).mpr ⟨v.2, hjlt, hvj, hadj⟩,
            Or.inl trivial⟩
        · have hjv : j < v.1 := by omega
          simp only [hvj, ↓reduceIte]
          have hsym : adjTableBool hAdj j v.1 = true := (adjTableBool_symm hAdj v.1 j).trans hadj
          exact ⟨(mem_undirectedEdgePairs_iff hAdj j v.1).mpr ⟨hjlt, v.2, hjv, hsym⟩,
            Or.inr trivial⟩
      · simp only [Finset.mem_filter, Finset.mem_range] at ha hb
        by_cases h1' : v.1 < a <;> by_cases h2' : v.1 < b
        · simp only [h1', h2', ↓reduceIte, Prod.mk.injEq] at hab; exact hab.2
        · simp only [h1', h2', ↓reduceIte, Prod.mk.injEq] at hab; omega
        · simp only [h1', h2', ↓reduceIte, Prod.mk.injEq] at hab; omega
        · simp only [h1', h2', ↓reduceIte, Prod.mk.injEq] at hab; exact hab.1
      · simp only [Finset.mem_filter, List.mem_toFinset] at he
        rcases e with ⟨e1, e2⟩
        obtain ⟨hemem, hv1 | hv2⟩ := he
        · dsimp only at hv1
          obtain ⟨ha, hb, hlt, hadj⟩ := (mem_undirectedEdgePairs_iff hAdj e1 e2).mp hemem
          rw [← hv1] at hlt hadj
          refine ⟨e2, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hb, hadj⟩, ?_⟩
          simp [hlt, hv1.symm]
        · dsimp only at hv2
          obtain ⟨ha, hb, hlt, hadj⟩ := (mem_undirectedEdgePairs_iff hAdj e1 e2).mp hemem
          have hsym : adjTableBool hAdj e2 e1 = true :=
            (adjTableBool_symm hAdj e1 e2).trans hadj
          rw [← hv2] at hlt hsym
          refine ⟨e1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ha, hsym⟩, ?_⟩
          simp [not_lt.mpr hlt.le, hv2.symm]
    have hdeg_v_G : ∀ v : Fin n,
        let vf : Fin (vcGadgetAdj hAdj).length := ⟨v.1, by omega⟩
        @SimpleGraph.degree _ (adjTableGraph (vcGadgetAdj hAdj)) vf _ =
          ((List.range n).countP fun j ↦ adjTableBool hAdj v.1 j) + 1 := by
      intro v
      dsimp only
      classical
      rw [hdegH_eq v, SimpleGraph.degree, SimpleGraph.neighborFinset, List.countP_eq_length_filter]
      let vf : Fin (vcGadgetAdj hAdj).length := ⟨v.1, by omega⟩
      let w : Fin (vcGadgetAdj hAdj).length := ⟨n + m, by omega⟩
      have hnb : (adjTableGraph (vcGadgetAdj hAdj)).neighborSet vf =
          ({w} : Set (Fin (vcGadgetAdj hAdj).length)) ∪
            {j : Fin (vcGadgetAdj hAdj).length | n ≤ j.1 ∧ j.1 < n + m ∧
              let e := edges.getD (j.1 - n) (0, 0)
              v.1 = e.1 ∨ v.1 = e.2} := by
        ext j
        simp only [SimpleGraph.mem_neighborSet, hadjG_iff, Set.mem_union, Set.mem_singleton_iff,
          Set.mem_ofPred_eq]
        unfold vcEdgeEntry
        simp only [vf, v.2, ↓reduceIte]
        by_cases hjw : j.1 = n + m
        · simp only [hjw, ↓reduceIte, true_iff]
          exact Or.inl (Fin.ext hjw)
        · simp only [hjw, ↓reduceIte]
          by_cases hjr : n ≤ j.1 ∧ j.1 < n + m
          · have hcond : (decide (n ≤ j.1) && decide (j.1 < n + m)) = true := by
              simp [hjr.1, hjr.2]
            simp only [hcond, ↓reduceIte, Bool.or_eq_true, decide_eq_true_eq]
            exact ⟨fun h ↦ Or.inr ⟨hjr.1, hjr.2, h⟩, fun h ↦ by
              rcases h with rfl | ⟨_, _, h⟩
              · exact (hjw rfl).elim
              · exact h⟩
          · have hcond : (decide (n ≤ j.1) && decide (j.1 < n + m)) = false := by
              by_cases h1 : n ≤ j.1 <;> by_cases h2 : j.1 < n + m <;> simp_all
            simp only [hcond, Bool.false_eq_true, ↓reduceIte, false_iff, not_or]
            exact ⟨fun h ↦ hjw (congrArg Fin.val h), fun ⟨h1, h2, _⟩ ↦ hjr ⟨h1, h2⟩⟩
      have hcard_eq : ((adjTableGraph (vcGadgetAdj hAdj)).neighborSet vf).toFinset.card =
          (Finset.univ.filter fun j : Fin (vcGadgetAdj hAdj).length ↦
            n ≤ j.1 ∧ j.1 < n + m ∧
              (v.1 = (edges.getD (j.1 - n) (0, 0)).1 ∨
                v.1 = (edges.getD (j.1 - n) (0, 0)).2)).card + 1 := by
        have hset : ((adjTableGraph (vcGadgetAdj hAdj)).neighborSet vf).toFinset =
            insert w (Finset.univ.filter fun j : Fin (vcGadgetAdj hAdj).length ↦
              n ≤ j.1 ∧ j.1 < n + m ∧
                (v.1 = (edges.getD (j.1 - n) (0, 0)).1 ∨
                  v.1 = (edges.getD (j.1 - n) (0, 0)).2)) := by
          ext j
          rw [Set.mem_toFinset, hnb, Set.mem_union, Set.mem_singleton_iff, Set.mem_ofPred_eq,
            Finset.mem_insert, Finset.mem_filter]
          simp
        rw [hset, Finset.card_insert_of_notMem (by simp [w])]
      have hcard_edges :
          (Finset.univ.filter fun j : Fin (vcGadgetAdj hAdj).length ↦
            n ≤ j.1 ∧ j.1 < n + m ∧
              (v.1 = (edges.getD (j.1 - n) (0, 0)).1 ∨
                v.1 = (edges.getD (j.1 - n) (0, 0)).2)).card =
          (edges.filter fun e ↦ decide (v.1 = e.1) || decide (v.1 = e.2)).length := by
        have hidx : (edges.filter fun e ↦ decide (v.1 = e.1) || decide (v.1 = e.2)).length =
            ((Finset.range m).filter fun t ↦
              v.1 = (edges.getD t (0, 0)).1 ∨ v.1 = (edges.getD t (0, 0)).2).card := by
          rw [← List.toFinset_card_of_nodup ((nodup_undirectedEdgePairs hAdj).filter _)]
          refine Finset.card_bij (fun e _ ↦ edges.idxOf e) ?_ ?_ ?_
          · intro e he
            simp only [List.mem_toFinset, List.mem_filter, Bool.or_eq_true, decide_eq_true_eq] at he
            have hlt : edges.idxOf e < m := List.idxOf_lt_length_iff.mpr he.1
            refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, ?_⟩
            rw [List.getD_eq_getElem _ _ hlt, List.getElem_idxOf]
            exact he.2
          · intro a ha b hb hab
            simp only [List.mem_toFinset, List.mem_filter] at ha hb
            have ha' := List.idxOf_lt_length_iff.mpr ha.1
            have hb' := List.idxOf_lt_length_iff.mpr hb.1
            have := congrArg (fun k ↦ edges.getD k (0, 0)) hab
            rw [List.getD_eq_getElem _ _ ha', List.getElem_idxOf,
              List.getD_eq_getElem _ _ hb', List.getElem_idxOf] at this
            exact this
          · intro t ht
            simp only [Finset.mem_filter, Finset.mem_range] at ht
            refine ⟨edges[t]'ht.1, ?_, ?_⟩
            · simp only [List.mem_toFinset, List.mem_filter, Bool.or_eq_true, decide_eq_true_eq]
              refine ⟨List.getElem_mem ht.1, ?_⟩
              rw [List.getD_eq_getElem _ _ ht.1] at ht
              exact ht.2
            · exact (nodup_undirectedEdgePairs hAdj).idxOf_getElem t ht.1
        rw [hidx]
        refine Finset.card_bij (fun j _ ↦ j.1 - n)
          (fun j hj ↦ by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range] at hj ⊢
            exact ⟨by omega, hj.2.2⟩)
          (fun a ha b hb hab ↦ by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
            exact Fin.ext (by omega))
          (fun t ht ↦ by
            simp only [Finset.mem_filter, Finset.mem_range] at ht
            refine ⟨⟨n + t, hgLen ▸ by omega⟩, ?_, by dsimp; omega⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Nat.add_sub_cancel_left]
            exact ⟨by omega, by omega, ht.2⟩)
      rw [hcard_eq, hcard_edges]
    have hvcDeg_lt_n : ∀ i d, i < n → d < N →
        (((vcGadgetDeg hAdj x.k).getD i []).getD d false = true ↔
          d = 0 ∨ d = ((List.range n).countP fun j ↦ adjTableBool hAdj i j) + 1) := by
      intro i d hi hd
      unfold vcGadgetDeg
      rw [list_getD_range_map _ _ _ (show i < hAdj.length + (undirectedEdgePairs hAdj).length + 1
        from show i < N by omega)]
      have hi' : i < hAdj.length := hi
      simp only [hi', ↓reduceIte]
      rw [list_getD_range_map _ _ _ hd, Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq]
    have hvcDeg_edge : ∀ i d, ¬(i < n) → i < n + m → d < N →
        (((vcGadgetDeg hAdj x.k).getD i []).getD d false = true ↔ d = 1 ∨ d = 2) := by
      intro i d hi1 hi2 hd
      unfold vcGadgetDeg
      rw [list_getD_range_map _ _ _ (show i < hAdj.length + (undirectedEdgePairs hAdj).length + 1
        from show i < N by omega)]
      have hi1' : ¬(i < hAdj.length) := hi1
      have hi2' : i < hAdj.length + (undirectedEdgePairs hAdj).length := hi2
      simp only [hi1', hi2', ↓reduceIte]
      rw [list_getD_range_map _ _ _ hd, Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq]
    have hvcDeg_w : ∀ d, d < N →
        (((vcGadgetDeg hAdj x.k).getD (n + m) []).getD d false = true ↔ d ≤ x.k) := by
      intro d hd
      unfold vcGadgetDeg
      rw [list_getD_range_map _ _ _
        (show n + m < hAdj.length + (undirectedEdgePairs hAdj).length + 1
          from show n + m < N by omega)]
      have h1 : ¬(n + m < hAdj.length) := by dsimp [n, m, edges]; omega
      have h2 : ¬(n + m < hAdj.length + (undirectedEdgePairs hAdj).length) := by
        dsimp [n, m, edges]; omega
      simp only [h1, h2, ↓reduceIte]
      rw [list_getD_range_map _ _ _ hd, decide_eq_true_eq]
    constructor
    · rintro ⟨S, hcov, hScard⟩
      let H : SimpleGraph (Fin (vcGadgetAdj hAdj).length) :=
        { Adj := fun a b ↦ (adjTableGraph (vcGadgetAdj hAdj)).Adj a b ∧
            (∃ u : Fin n, u ∈ S ∧ (a.1 = u.1 ∨ b.1 = u.1))
          symm := ⟨fun a b ⟨hadj, u, hu, hor⟩ ↦ ⟨hadj.symm, u, hu, hor.symm⟩⟩
          loopless := ⟨fun a ⟨hadj, _⟩ ↦ hadj.ne rfl⟩ }
      refine ⟨H, fun {a b} hab ↦ hab.1, fun i ↦ ?_⟩
      rw [Finset.mem_filter, Finset.mem_range]
      refine ⟨by
        convert (SimpleGraph.degree_lt_card_verts (G := H) i).trans_eq (Fintype.card_fin _), ?_⟩
      classical
      suffices hgoal : ((vcGadgetDeg hAdj x.k).getD i.1 []).getD (H.degree i) false = true by
        convert hgoal
      have hdeg_ltN : H.degree i < N :=
        hgLen ▸ (by simpa using SimpleGraph.degree_lt_card_verts (G := H) i)
      by_cases hi1 : i.1 < n
      · rw [hvcDeg_lt_n i.1 (H.degree i) hi1 hdeg_ltN]
        by_cases hiS : (⟨i.1, hi1⟩ : Fin n) ∈ S
        · right
          have heqNb : H.neighborFinset i =
              (adjTableGraph (vcGadgetAdj hAdj)).neighborFinset i := by
            ext j
            simp only [SimpleGraph.mem_neighborFinset, H, and_iff_left_iff_imp]
            intro _; exact ⟨⟨i.1, hi1⟩, hiS, Or.inl rfl⟩
          rw [SimpleGraph.degree, heqNb]
          exact hdeg_v_G ⟨i.1, hi1⟩
        · left
          rw [SimpleGraph.degree, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
          intro j hj
          rw [SimpleGraph.mem_neighborFinset] at hj
          obtain ⟨hadj, u, hu, hiu | hju⟩ := hj
          · have : (⟨i.1, hi1⟩ : Fin n) = u := Fin.ext hiu
            exact hiS (this ▸ hu)
          · rw [hadjG_iff] at hadj
            unfold vcEdgeEntry at hadj
            have h1 : ¬(j.1 = n + m) := by omega
            have h2 : ¬(n ≤ j.1) := by omega
            simp [hi1, h1, h2] at hadj
      · by_cases hi2 : i.1 < n + m
        · rw [hvcDeg_edge i.1 (H.degree i) hi1 hi2 hdeg_ltN]
          let e := edges.getD (i.1 - n) (0, 0)
          have ht : i.1 - n < m := by omega
          have hemem : e ∈ edges := by
            simp only [e]; rw [List.getD_eq_getElem _ _ ht]; exact List.getElem_mem ht
          obtain ⟨ha, hb, _, hadje⟩ := (mem_undirectedEdgePairs_iff hAdj e.1 e.2).mp hemem
          have hadjH : (adjTableGraph hAdj).Adj ⟨e.1, ha⟩ ⟨e.2, hb⟩ :=
            (adjTableBool_eq_true_iff hAdj ⟨e.1, ha⟩ ⟨e.2, hb⟩).mp hadje
          have hsub : H.neighborFinset i ⊆ {⟨e.1, by omega⟩, ⟨e.2, by omega⟩} := by
            intro j hj
            rw [SimpleGraph.mem_neighborFinset] at hj
            have hadj := (hadjG_iff i j).mp hj.1
            unfold vcEdgeEntry at hadj
            have hge : n ≤ i.1 := by omega
            have hne : i.1 ≠ n + m := by omega
            simp only [hi1, ↓reduceIte] at hadj
            by_cases hjlt : j.1 < n
            · simp only [hjlt, hne, hge, hi2, decide_true, Bool.and_self, ↓reduceIte,
                Bool.or_eq_true, decide_eq_true_eq] at hadj
              simp only [Finset.mem_insert, Finset.mem_singleton]
              rcases hadj with h1 | h2
              · exact Or.inl (Fin.ext h1)
              · exact Or.inr (Fin.ext h2)
            · simp [hjlt] at hadj
          have hle2 : H.degree i ≤ 2 := (Finset.card_le_card hsub).trans Finset.card_le_two
          have hge1 : 1 ≤ H.degree i := by
            rcases hcov ⟨e.1, ha⟩ ⟨e.2, hb⟩ hadjH with h1 | h2
            · refine Finset.card_pos.mpr ⟨⟨e.1, by omega⟩, ?_⟩
              rw [SimpleGraph.mem_neighborFinset]
              refine ⟨(hadjG_iff i ⟨e.1, by omega⟩).mpr ?_, ⟨e.1, ha⟩, h1, Or.inr rfl⟩
              unfold vcEdgeEntry
              have hge : n ≤ i.1 := by omega
              have hne : i.1 ≠ n + m := by omega
              simp only [hi1, ↓reduceIte, show e.1 < n from ha, hne, hge, hi2, decide_true,
                Bool.and_self, e, Bool.true_or]
            · refine Finset.card_pos.mpr ⟨⟨e.2, by omega⟩, ?_⟩
              rw [SimpleGraph.mem_neighborFinset]
              refine ⟨(hadjG_iff i ⟨e.2, by omega⟩).mpr ?_, ⟨e.2, hb⟩, h2, Or.inr rfl⟩
              unfold vcEdgeEntry
              have hge : n ≤ i.1 := by omega
              have hne : i.1 ≠ n + m := by omega
              simp only [hi1, ↓reduceIte, show e.2 < n from hb, hne, hge, hi2, decide_true,
                Bool.and_self, e, Bool.or_true]
          omega
        · have hiw : i.1 = n + m := by omega
          rw [hiw, hvcDeg_w (H.degree i) hdeg_ltN]
          have hcardW : H.degree i ≤ S.card := by
            by_cases hn0 : n = 0
            · have hdeg0 : H.degree i = 0 := by
                rw [SimpleGraph.degree, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
                intro j hj
                rw [SimpleGraph.mem_neighborFinset] at hj
                obtain ⟨_, u, _, _⟩ := hj
                have := u.2; omega
              omega
            · rw [SimpleGraph.degree]
              refine Finset.card_le_card_of_injOn
                (fun j ↦ if hj : j.1 < n then ⟨j.1, hj⟩ else ⟨0, by omega⟩)
                (fun j hj ↦ ?_) (fun a ha b hb hab ↦ ?_)
              · rw [Finset.mem_coe, SimpleGraph.mem_neighborFinset] at hj
                obtain ⟨_, u, hu, h1 | h2⟩ := hj
                · omega
                · have hjlt : j.1 < n := by omega
                  simp only [hjlt, ↓reduceDIte]
                  have : (⟨j.1, hjlt⟩ : Fin n) = u := Fin.ext h2
                  exact this ▸ hu
              · rw [Finset.mem_coe, SimpleGraph.mem_neighborFinset] at ha hb
                obtain ⟨_, _, _, h1 | h2⟩ := ha
                · omega
                · obtain ⟨_, _, _, h3 | h4⟩ := hb
                  · omega
                  · have ha' : a.1 < n := by omega
                    have hb' : b.1 < n := by omega
                    simp only [ha', hb', ↓reduceDIte] at hab
                    exact Fin.ext (by simpa using congrArg Fin.val hab)
          exact hcardW.trans hScard
    · rintro ⟨H, hle, hdeg⟩
      classical
      let w : Fin (vcGadgetAdj hAdj).length := ⟨n + m, hgLen ▸ by omega⟩
      let S : Finset (Fin n) := Finset.univ.filter fun u ↦ H.Adj w ⟨u.1, hgLen ▸ by omega⟩
      refine ⟨S, fun u v huv ↦ ?_, ?_⟩
      · have huv_ne : u ≠ v := huv.ne
        have hpair : ∃ t < m, (edges.getD t (0, 0) = (u.1, v.1) ∨
            edges.getD t (0, 0) = (v.1, u.1)) := by
          rcases lt_or_gt_of_ne (fun h ↦ huv_ne (Fin.ext h)) with hlt | hgt
          · have hmem : (u.1, v.1) ∈ edges := (mem_undirectedEdgePairs_iff hAdj u.1 v.1).mpr
              ⟨u.2, v.2, hlt, (adjTableBool_eq_true_iff hAdj u v).mpr huv⟩
            refine ⟨edges.idxOf (u.1, v.1), List.idxOf_lt_length_iff.mpr hmem, Or.inl ?_⟩
            rw [List.getD_eq_getElem _ _ (List.idxOf_lt_length_iff.mpr hmem), List.getElem_idxOf]
          · have hmem : (v.1, u.1) ∈ edges := (mem_undirectedEdgePairs_iff hAdj v.1 u.1).mpr
              ⟨v.2, u.2, hgt, (adjTableBool_eq_true_iff hAdj v u).mpr huv.symm⟩
            refine ⟨edges.idxOf (v.1, u.1), List.idxOf_lt_length_iff.mpr hmem, Or.inr ?_⟩
            rw [List.getD_eq_getElem _ _ (List.idxOf_lt_length_iff.mpr hmem), List.getElem_idxOf]
        obtain ⟨t, ht, het⟩ := hpair
        let ue : Fin (vcGadgetAdj hAdj).length := ⟨n + t, hgLen ▸ by omega⟩
        have hdue := hdeg ue
        rw [Finset.mem_filter, Finset.mem_range] at hdue
        have hue_lt : H.degree ue < N := hgLen ▸ hdue.1
        have hm := (hvcDeg_edge (n + t) (H.degree ue) (by omega) (by omega) hue_lt).mp hdue.2
        have hpos : 0 < H.degree ue := by omega
        obtain ⟨z, hz⟩ := Finset.card_pos.mp hpos
        rw [SimpleGraph.mem_neighborFinset] at hz
        have hzG := (hadjG_iff ue z).mp (hle hz)
        unfold vcEdgeEntry at hzG
        simp only [ue, show ¬(n + t < n) by omega, ↓reduceIte] at hzG
        have hzlt : z.1 < n := by
          by_contra h; simp [h] at hzG
        simp only [hzlt, show ¬(n + t = n + m) by omega, show n ≤ n + t by omega,
          show n + t < n + m by omega, decide_true, Bool.and_self, ↓reduceIte,
          Nat.add_sub_cancel_left, Bool.or_eq_true, decide_eq_true_eq] at hzG
        have hz_in_S : (⟨z.1, hzlt⟩ : Fin n) ∈ S := by
          by_contra hnot
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hnot
          have hdz := hdeg z
          rw [Finset.mem_filter, Finset.mem_range] at hdz
          have hz_ltN : H.degree z < N := hgLen ▸ hdz.1
          have hzm := (hvcDeg_lt_n z.1 (H.degree z) hzlt hz_ltN).mp hdz.2
          have hzpos : 0 < H.degree z :=
            Finset.card_pos.mpr ⟨ue, (SimpleGraph.mem_neighborFinset H z ue).mpr hz.symm⟩
          have hzlt_G : H.degree z < (adjTableGraph (vcGadgetAdj hAdj)).degree z := by
            refine Finset.card_lt_card ⟨fun a ha ↦ ?_, fun hsub ↦ ?_⟩
            · rw [SimpleGraph.mem_neighborFinset] at ha ⊢; exact hle ha
            · have hw_in : w ∈ (adjTableGraph (vcGadgetAdj hAdj)).neighborFinset z := by
                rw [SimpleGraph.mem_neighborFinset, hadjG_iff]
                unfold vcEdgeEntry; simp [hzlt, w]
              have hw_H := (SimpleGraph.mem_neighborFinset H z w).mp (hsub hw_in)
              exact hnot hw_H.symm
          have hdegzG : (adjTableGraph (vcGadgetAdj hAdj)).degree z =
              ((List.range n).countP fun j ↦ adjTableBool hAdj z.1 j) + 1 := by
            have := hdeg_v_G ⟨z.1, hzlt⟩
            simpa using this
          omega
        rcases het with het | het <;> rw [het] at hzG <;> rcases hzG with hz1 | hz2
        · left; dsimp only at hz1
          exact (show (⟨z.1, hzlt⟩ : Fin n) = u from Fin.ext hz1) ▸ hz_in_S
        · right; dsimp only at hz2
          exact (show (⟨z.1, hzlt⟩ : Fin n) = v from Fin.ext hz2) ▸ hz_in_S
        · right; dsimp only at hz1
          exact (show (⟨z.1, hzlt⟩ : Fin n) = v from Fin.ext hz1) ▸ hz_in_S
        · left; dsimp only at hz2
          exact (show (⟨z.1, hzlt⟩ : Fin n) = u from Fin.ext hz2) ▸ hz_in_S
      · have hdw := hdeg w
        rw [Finset.mem_filter, Finset.mem_range] at hdw
        have hw_ltN : H.degree w < N := hgLen ▸ hdw.1
        have hwm := (hvcDeg_w (H.degree w) hw_ltN).mp hdw.2
        have hSle : S.card ≤ H.degree w := by
          rw [SimpleGraph.degree]
          refine Finset.card_le_card_of_injOn
            (fun u : Fin n ↦ (⟨u.1, hgLen ▸ by omega⟩ : Fin (vcGadgetAdj hAdj).length))
            (fun u hu ↦ by
              rw [Finset.mem_coe, SimpleGraph.mem_neighborFinset]
              exact (Finset.mem_filter.mp hu).2)
            (fun a _ b _ hab ↦ Fin.ext (by simpa using congrArg Fin.val hab))
        exact hSle.trans hwm
  · have hvc : vcToGeneralFactor x = ⟨[[false]], [[false]]⟩ := by
      unfold vcToGeneralFactor
      have hkn' : ¬ x.k ≤ (graphAdjMatrix x.graph).length := hkn
      simp [hkn']
    rw [hvc, mem_GeneralFactorLang_iff]
    have hkn' : ¬ x.k ≤ (graphAdjMatrix x.graph).length := hkn
    simp only [hkn', false_and, false_iff]
    rintro ⟨H, _, hdeg⟩
    have h0 := hdeg ⟨0, by simp⟩
    simp at h0

/-- Theorem 3.2 (`thm:general-hardness-cornuejols`): `GeneralFactor` is `NP`-hard. -/
theorem generalFactor_npHard : NPHard encGeneralFactorInstance GeneralFactorLang :=
  VertexCover_npHard.trans
    ⟨vcToGeneralFactor, computableInPolyTime_vcToGeneralFactor, vcToGeneralFactor_mem_iff⟩

/-- Theorem 3.2 (`thm:general-hardness-cornuejols`): `GeneralFactor` is `NP`-complete. -/
theorem generalFactor_npComplete : NPComplete encGeneralFactorInstance GeneralFactorLang :=
  ⟨generalFactor_mem_NP, generalFactor_npHard⟩

/-- Reduction from `GeneralFactor` to `NDDS(general, all)` with free removals and forbidden
additions (Section 3, line 681). -/
def generalFactorToNDDSAll (x : GeneralFactorInstance) : NDDSBase :=
  ⟨x.adj, freeRemovalCost x.adj, x.degSets, 0⟩

/-- `generalFactorToNDDSAll` is polynomial-time. -/
theorem computableInPolyTime_generalFactorToNDDSAll :
    ComputableInPolyTime generalFactorToNDDSAll encGeneralFactorInstance encNDDSBase :=
  computableInPolyTime_nddsBase_mk computableInPolyTime_generalFactor_adj
    (computableInPolyTime_freeRemovalCost.comp computableInPolyTime_generalFactor_adj)
    computableInPolyTime_generalFactor_degSets (const 0)

private theorem generalFactorToNDDSAll_isFreeRemovalOnly (x : GeneralFactorInstance) :
    (generalFactorToNDDSAll x).IsFreeRemovalOnly := by
  rw [NDDSBase.isFreeRemovalOnly_iff]
  intro u v _
  rw [NDDSBase.edgeCostOpt_eq]
  simp only [generalFactorToNDDSAll]
  rw [costTableGet_freeRemovalCost x.adj u.2 v.2]
  by_cases hadj : (adjTableGraph x.adj).Adj u v
  · have hb : adjTableBool x.adj u.1 v.1 = true := (adjTableBool_eq_true_iff x.adj u v).mpr hadj
    simp [hadj, hb]
  · have hbf : adjTableBool x.adj u.1 v.1 = false := by
      cases hv : adjTableBool x.adj u.1 v.1
      · rfl
      · exact (hadj ((adjTableBool_eq_true_iff x.adj u v).mp hv)).elim
    simp [hadj, hbf]

/-- Correctness of `generalFactorToNDDSAll` (Section 3, line 681). -/
theorem generalFactorToNDDSAll_mem_iff (x : GeneralFactorInstance) :
    x ∈ GeneralFactorLang ↔ generalFactorToNDDSAll x ∈ NDDSGeneralAllFreeRemovalOnly := by
  have hfr := generalFactorToNDDSAll_isFreeRemovalOnly x
  rw [mem_GeneralFactorLang_iff, mem_NDDSGeneralAllFreeRemovalOnly_iff]
  simp only [hfr, true_and, NDDSBase.hasSolution_iff, hasNDDSDesign_psneAll_iff]
  constructor
  · rintro ⟨H, hle, hdeg⟩
    refine ⟨H, ?_, fun i ↦ ?_⟩
    · have h0 := (modCost_le_zero_of_isFreeRemovalOnly_iff hfr H).mpr hle
      simpa [generalFactorToNDDSAll] using h0
    · have hi := hdeg i
      rw [NDDSBase.mem_degSet_iff]
      rw [Finset.mem_filter, Finset.mem_range] at hi
      exact hi
  · rintro ⟨H, hcost, hdeg⟩
    have hcost0 : modCost (generalFactorToNDDSAll x).initGraph H
        (generalFactorToNDDSAll x).edgeCost ≤ (0 : ENNReal) := by
      simpa [generalFactorToNDDSAll] using hcost
    refine ⟨H, (modCost_le_zero_of_isFreeRemovalOnly_iff hfr H).mp hcost0, fun i ↦ ?_⟩
    let i' : Fin (generalFactorToNDDSAll x).numPlayers := i
    have hi := (NDDSBase.mem_degSet_iff (generalFactorToNDDSAll x) i' _).mp (hdeg i')
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi.1, hi.2⟩

/-- Theorem 3.3 (`th:general-g-hardness`): `NDDS(general, all)` is `NP`-hard even when edge
removals have cost `0` and edge additions are forbidden (`∞`). -/
theorem nddsGeneralAllFreeRemovalOnly_npHard :
    NPHard encNDDSBase NDDSGeneralAllFreeRemovalOnly :=
  generalFactor_npHard.trans
    ⟨generalFactorToNDDSAll, computableInPolyTime_generalFactorToNDDSAll,
      generalFactorToNDDSAll_mem_iff⟩

/-- Theorem 3.3 (`th:general-g-hardness`): `NDDS(general, all)` with free removals only is
`NP`-complete. -/
theorem nddsGeneralAllFreeRemovalOnly_npComplete :
    NPComplete encNDDSBase NDDSGeneralAllFreeRemovalOnly :=
  ⟨nddsGeneralAllFreeRemovalOnly_mem_NP, nddsGeneralAllFreeRemovalOnly_npHard⟩

/-- Theorem 3.3 (`th:general-g-hardness`): `NDDS(general, all)` is `NP`-hard. -/
theorem nddsGeneralAll_npHard : NPHard encNDDSBase NDDSGeneralAll :=
  generalFactor_npHard.trans
    ⟨generalFactorToNDDSAll, computableInPolyTime_generalFactorToNDDSAll, fun x ↦ by
      rw [generalFactorToNDDSAll_mem_iff x, mem_NDDSGeneralAllFreeRemovalOnly_iff,
        mem_NDDSGeneralAll_iff]
      simp [generalFactorToNDDSAll_isFreeRemovalOnly x]⟩

/-- Theorem 3.3 (`th:general-g-hardness`): `NDDS(general, all)` is `NP`-complete. -/
theorem nddsGeneralAll_npComplete : NPComplete encNDDSBase NDDSGeneralAll :=
  ⟨nddsGeneralAll_mem_NP, nddsGeneralAll_npHard⟩

/-- `NDDS(general, =S)` is `NP`-hard (Section 3, line 672: special case `S = V` of
`NDDS(general, all)`). -/
theorem nddsGeneralExact_npHard : NPHard encNDDSSubsetInstance NDDSGeneralExact :=
  nddsGeneralAll_npHard.trans
    ⟨fun x ↦ ⟨x, List.replicate x.numPlayers true⟩,
      computableInPolyTime_nddsSubset_mk (id' (encIn := encNDDSBase))
        (replicate ((length_list (encList encBool)).comp computableInPolyTime_nddsBase_adj)
          (const true)),
      fun x ↦ by
        rw [mem_NDDSGeneralAll_iff, mem_NDDSGeneralExact_iff]
        have hS : (NDDSSubsetInstance.mk x (List.replicate x.numPlayers true)).targetSet =
            Finset.univ := by
          ext i
          rw [NDDSSubsetInstance.mem_targetSet_iff, list_getD_replicate _ _ _ i.2]
          simp
        have hpsne : psneExact (Finset.univ : Finset (Fin x.numPlayers)) = psneAll := by
          ext I; simp [mem_psneExact_iff, mem_psneAll_iff]
        rw [hS, hpsne]⟩

/-- `NDDS(general, =S)` is `NP`-complete (Table 1). -/
theorem nddsGeneralExact_npComplete : NPComplete encNDDSSubsetInstance NDDSGeneralExact :=
  ⟨nddsGeneralExact_mem_NP, nddsGeneralExact_npHard⟩

end Papers.arxiv_2002_10627
