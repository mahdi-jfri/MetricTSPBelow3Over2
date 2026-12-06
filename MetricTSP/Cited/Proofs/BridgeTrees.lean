module

public import MetricTSP.Basic.SpanningTrees
public import MetricTSP.Basic.Polytopes
public import TSPGap.TreePolytope

import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Finite

/-!
# Bridge between `MetricTSP` and `TSPGap` spanning trees and polytopes

Transports spanning trees and spanning-tree polytope membership along any vertex bijection
`e : V ≃ Fin n`, connecting `MetricTSP.IsSpanningTree`, `MetricTSP.InSpanningTreePolytope` to
`TSPGap.IsSpanningTree`, `TSPGap.InTreePolytope`.
-/

@[expose] public section

namespace MetricTSP

open Finset

/-- Bijection on `Sym2` induced by a vertex bijection `e : V ≃ W`. -/
def sym2Equiv {V W : Type*} (e : V ≃ W) : Sym2 V ≃ Sym2 W where
  toFun := Sym2.map e
  invFun := Sym2.map e.symm
  left_inv a := by
    induction a using Sym2.ind with
    | _ u v => simp
  right_inv a := by
    induction a using Sym2.ind with
    | _ u v => simp

@[simp] theorem sym2Equiv_mk {V W : Type*} (e : V ≃ W) (u v : V) :
    sym2Equiv e s(u, v) = s(e u, e v) := rfl

@[simp] theorem sym2Equiv_symm_mk {V W : Type*} (e : V ≃ W) (u v : W) :
    (sym2Equiv e).symm s(u, v) = s(e.symm u, e.symm v) := rfl

theorem sym2Equiv_isDiag_iff {V W : Type*} (e : V ≃ W) (a : Sym2 V) :
    (sym2Equiv e a).IsDiag ↔ a.IsDiag := by
  induction a using Sym2.ind with
  | _ u v => simp [Sym2.mk_isDiag_iff]

theorem sym2Equiv_symm_isDiag_iff {V W : Type*} (e : V ≃ W) (a : Sym2 W) :
    ((sym2Equiv e).symm a).IsDiag ↔ a.IsDiag := by
  induction a using Sym2.ind with
  | _ u v => simp [Sym2.mk_isDiag_iff]

/-- Bijection on edge subsets induced by a vertex bijection `e : V ≃ W`. -/
def edgeSetEquiv {V W : Type*} (e : V ≃ W) : Finset (Sym2 V) ≃ Finset (Sym2 W) where
  toFun T := T.map (sym2Equiv e).toEmbedding
  invFun T := T.map (sym2Equiv e).symm.toEmbedding
  left_inv T := by
    ext a
    simp only [mem_map, Equiv.coe_toEmbedding]
    constructor
    · rintro ⟨b, ⟨c, hc, rfl⟩, hbc⟩
      have : c = a := by simpa using hbc
      exact this ▸ hc
    · intro ha
      exact ⟨sym2Equiv e a, ⟨a, ha, rfl⟩, by simp⟩
  right_inv T := by
    ext a
    simp only [mem_map, Equiv.coe_toEmbedding]
    constructor
    · rintro ⟨b, ⟨c, hc, rfl⟩, hbc⟩
      have : c = a := by simpa using hbc
      exact this ▸ hc
    · intro ha
      exact ⟨(sym2Equiv e).symm a, ⟨a, ha, rfl⟩, by simp⟩

@[simp] theorem card_edgeSetEquiv {V W : Type*} (e : V ≃ W) (T : Finset (Sym2 V)) :
    (edgeSetEquiv e T).card = T.card := by
  simp [edgeSetEquiv]

@[simp] theorem mem_edgeSetEquiv {V W : Type*} (e : V ≃ W) {T : Finset (Sym2 V)} {a : Sym2 W} :
    a ∈ edgeSetEquiv e T ↔ (sym2Equiv e).symm a ∈ T := by
  simp only [edgeSetEquiv, Equiv.coe_fn_mk, mem_map, Equiv.coe_toEmbedding]
  constructor
  · rintro ⟨b, hb, rfl⟩
    simpa using hb
  · intro h
    exact ⟨(sym2Equiv e).symm a, h, by simp⟩

/-- Graph isomorphism between `fromEdgeSet T` and `fromEdgeSet (edgeSetEquiv e T)`. -/
def fromEdgeSetIso {V W : Type*} (e : V ≃ W) (T : Finset (Sym2 V)) :
    SimpleGraph.fromEdgeSet (T : Set (Sym2 V)) ≃g
      SimpleGraph.fromEdgeSet ((edgeSetEquiv e T : Finset (Sym2 W)) : Set (Sym2 W)) where
  toEquiv := e
  map_rel_iff' := by
    intro u v
    simp only [SimpleGraph.fromEdgeSet_adj, Finset.mem_coe, mem_edgeSetEquiv, sym2Equiv_symm_mk,
      Equiv.symm_apply_apply, ne_eq, EmbeddingLike.apply_eq_iff_eq]

/-- Bridge between `MetricTSP.IsSpanningTree (completeEdges V)` and `TSPGap.IsSpanningTree n`
along a vertex bijection `e : V ≃ Fin n`. -/
theorem isSpanningTree_complete_iff_tspGap {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ}
    (e : V ≃ Fin n) (T : Finset (Sym2 V)) :
    IsSpanningTree (completeEdges V) T ↔ TSPGap.IsSpanningTree n (edgeSetEquiv e T) := by
  classical
  have hcardV : Fintype.card V = n := by rw [Fintype.card_congr e, Fintype.card_fin]
  have hsub_iff : T ⊆ completeEdges V ↔ ∀ a ∈ edgeSetEquiv e T, ¬ a.IsDiag := by
    constructor
    · intro hT a ha
      have ha' := hT (mem_edgeSetEquiv e |>.mp ha)
      rw [completeEdges, mem_filter] at ha'
      exact mt (sym2Equiv_symm_isDiag_iff e a).mpr ha'.2
    · intro hT a ha
      rw [completeEdges, mem_filter]
      refine ⟨mem_univ a, ?_⟩
      have ha' : sym2Equiv e a ∈ edgeSetEquiv e T := by
        rw [mem_edgeSetEquiv]; simpa using ha
      exact mt (sym2Equiv_isDiag_iff e a).mpr (hT _ ha')
  have hconn_iff : (SimpleGraph.fromEdgeSet (T : Set (Sym2 V))).Connected ↔
      (SimpleGraph.fromEdgeSet ((edgeSetEquiv e T : Finset (Sym2 (Fin n))) : Set (Sym2 (Fin n)))).Connected :=
    (fromEdgeSetIso e T).connected_iff
  constructor
  · rintro ⟨hTsub, htree⟩
    have hnoDiag_T : ∀ a ∈ T, ¬ a.IsDiag := fun a ha => (mem_filter.mp (hTsub ha)).2
    have hedge : (SimpleGraph.fromEdgeSet (T : Set (Sym2 V))).edgeFinset = T := by
      ext a
      simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.edgeSet_fromEdgeSet, Set.mem_sdiff,
        mem_coe, Sym2.diagSet, Set.mem_ofPred_eq]
      exact ⟨fun h => h.1, fun h => ⟨h, hnoDiag_T a h⟩⟩
    have hcard := htree.card_edgeFinset
    rw [hedge, hcardV] at hcard
    have hpos : 0 < n := by
      rw [← hcardV]
      exact Fintype.card_pos_iff.mpr htree.1.nonempty
    refine ⟨hsub_iff.mp hTsub, ?_, hconn_iff.mp htree.1⟩
    rw [card_edgeSetEquiv]
    omega
  · rintro ⟨hnoDiag', hcard', hconn'⟩
    have hTsub : T ⊆ completeEdges V := hsub_iff.mpr hnoDiag'
    have hnoDiag_T : ∀ a ∈ T, ¬ a.IsDiag := fun a ha => (mem_filter.mp (hTsub ha)).2
    have hconn : (SimpleGraph.fromEdgeSet (T : Set (Sym2 V))).Connected := hconn_iff.mpr hconn'
    have hpos : 0 < n := by
      rw [← hcardV]
      exact Fintype.card_pos_iff.mpr hconn.nonempty
    have hedge : (SimpleGraph.fromEdgeSet (T : Set (Sym2 V))).edgeFinset = T := by
      ext a
      simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.edgeSet_fromEdgeSet, Set.mem_sdiff,
        mem_coe, Sym2.diagSet, Set.mem_ofPred_eq]
      exact ⟨fun h => h.1, fun h => ⟨h, hnoDiag_T a h⟩⟩
    refine ⟨hTsub, (SimpleGraph.isTree_iff_connected_and_card).mpr ⟨hconn, ?_⟩⟩
    rw [Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card, hedge, Nat.card_eq_fintype_card,
      hcardV]
    rw [card_edgeSetEquiv] at hcard'
    omega

/-- Extending `x` by `0` outside `E` and transporting along `e : V ≃ Fin n` preserves membership
in the spanning-tree polytope. -/
theorem inTreePolytope_of_inSpanningTreePolytope {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ}
    (e : V ≃ Fin n) {E : Finset (Sym2 V)} {x : Sym2 V → ℝ}
    (hE : ∀ a ∈ E, ¬ a.IsDiag) (hx : InSpanningTreePolytope E x) :
    TSPGap.InTreePolytope n
      (fun a => if (sym2Equiv e).symm a ∈ E then x ((sym2Equiv e).symm a) else 0) := by
  classical
  have hcardV : Fintype.card V = n := by rw [Fintype.card_congr e, Fintype.card_fin]
  let y : Sym2 (Fin n) → ℝ :=
    fun a => if (sym2Equiv e).symm a ∈ E then x ((sym2Equiv e).symm a) else 0
  refine ⟨?_, ?_, ?_⟩
  · intro a _
    split_ifs with h
    · exact hx.2.2 _ h
    · exact le_rfl
  · have hbij : ∑ a ∈ TSPGap.edgeFinset n, y a = ∑ a ∈ E, x a := by
      rw [← sum_filter_add_sum_filter_not (TSPGap.edgeFinset n)
        (fun a => (sym2Equiv e).symm a ∈ E)]
      have hzero : ∑ a ∈ (TSPGap.edgeFinset n).filter (fun a => (sym2Equiv e).symm a ∉ E), y a = 0 :=
        sum_eq_zero fun a ha => by simp [y, (mem_filter.mp ha).2]
      rw [hzero, add_zero]
      symm
      refine sum_bij (fun a _ => sym2Equiv e a) ?_ ?_ ?_ ?_
      · intro a ha
        refine mem_filter.mpr ⟨?_, by simpa using ha⟩
        rw [TSPGap.edgeFinset, mem_filter]
        exact ⟨mem_univ _, mt (sym2Equiv_isDiag_iff e a).mp (hE a ha)⟩
      · intro a₁ _ a₂ _ h; exact (sym2Equiv e).injective h
      · intro a ha
        refine ⟨(sym2Equiv e).symm a, (mem_filter.mp ha).2, by simp⟩
      · intro a ha
        simp [y, ha]
    rw [hbij, hx.1, hcardV]
  · intro S hS
    let S' : Finset V := S.map e.symm.toEmbedding
    have hS'_ne : S'.Nonempty := hS.map
    have hS'_card : S'.card = S.card := by simp [S']
    have hbij : ∑ a ∈ TSPGap.insideEdges S, y a = ∑ a ∈ edgesIn E S', x a := by
      rw [← sum_filter_add_sum_filter_not (TSPGap.insideEdges S)
        (fun a => (sym2Equiv e).symm a ∈ E)]
      have hzero : ∑ a ∈ (TSPGap.insideEdges S).filter (fun a => (sym2Equiv e).symm a ∉ E),
          y a = 0 :=
        sum_eq_zero fun a ha => by simp [y, (mem_filter.mp ha).2]
      rw [hzero, add_zero]
      symm
      refine sum_bij (fun a _ => sym2Equiv e a) ?_ ?_ ?_ ?_
      · intro a ha
        induction a using Sym2.ind with
        | _ u v =>
          rw [mem_edgesIn] at ha
          refine mem_filter.mpr ⟨?_, by simpa using ha.1⟩
          rw [TSPGap.mem_insideEdges]
          refine ⟨mt (sym2Equiv_isDiag_iff e s(u, v)).mp (hE _ ha.1), ?_⟩
          intro w hw
          simp only [sym2Equiv_mk, Sym2.mem_iff] at hw
          rcases hw with rfl | rfl
          · obtain ⟨u', hu', hu''⟩ := mem_map.mp ha.2.1
            have : e u = u' := by
              simp only [Equiv.coe_toEmbedding] at hu''
              rw [← hu'', Equiv.apply_symm_apply]
            exact this ▸ hu'
          · obtain ⟨v', hv', hv''⟩ := mem_map.mp ha.2.2
            have : e v = v' := by
              simp only [Equiv.coe_toEmbedding] at hv''
              rw [← hv'', Equiv.apply_symm_apply]
            exact this ▸ hv'
      · intro a₁ _ a₂ _ h; exact (sym2Equiv e).injective h
      · intro a ha
        induction a using Sym2.ind with
        | _ u v =>
          obtain ⟨hins, hmemE⟩ := mem_filter.mp ha
          rw [TSPGap.mem_insideEdges] at hins
          refine ⟨(sym2Equiv e).symm s(u, v), ?_, by simp⟩
          simp only [sym2Equiv_symm_mk] at hmemE ⊢
          rw [mem_edgesIn]
          refine ⟨hmemE, ?_, ?_⟩
          · exact mem_map.mpr ⟨u, hins.2 u (by simp), rfl⟩
          · exact mem_map.mpr ⟨v, hins.2 v (by simp), rfl⟩
      · intro a ha
        have haE : a ∈ E := (mem_filter.mp ha).1
        simp [y, haE]
    rw [hbij, ← hS'_card]
    exact hx.2.1 S' hS'_ne

end MetricTSP
