module

public import MetricTSP.Algorithm.Sample
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
import MetricTSP.Algorithm.SampleTreeBij
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Powerset

/-!
# Contraction-deletion identity for `WeightedGraph.weightedSpanningTreeCount`

This file proves the deletion-contraction identity for cslib-frontier's
`Cslib.Complexity.WeightedGraph.weightedSpanningTreeCount`:

* `MetricTSP.weightedSpanningTreeCount_eq_sum_trees`: rewrite `weightedSpanningTreeCount` as a
  `Finset.sum` over all `SimpleGraph` trees on `{v // v ∈ WG.vertices}` (dropping the
  `T ≤ WG.toGraph.induced` side condition because non-edges have weight `0`).
* `MetricTSP.weightedSpanningTreeCount_nil_edges`: an edgeless graph has count `1` when its
  vertex set has cardinality `1`, and `0` otherwise.
* `MetricTSP.weightedSpanningTreeCount_cons_loop`: prepending a self-loop does not change
  `weightedSpanningTreeCount`.
* `MetricTSP.weightedSpanningTreeCount_cons_contract_delete`: for an edge `e = ⟨u, v, wt⟩` with
  distinct `u, v ∈ verts`,
  `Z(⟨verts, e :: rest⟩) = Z(⟨verts, rest⟩) + wt * Z(⟨contractVerts v verts, contractEdges u v rest⟩)`.
-/

namespace MetricTSP

open Finset TreeBij

@[instance_reducible]
private def fintypeMemList (l : List ℕ) : Fintype {v // v ∈ l} :=
  Fintype.ofEquiv {v // v ∈ l.toFinset} (Equiv.subtypeEquivRight fun _ => List.mem_toFinset)

private lemma symWeight_map_mk (WG : Cslib.Complexity.WeightedGraph) {α : Type*}
    (f : α → ℕ) (a b : α) :
    WG.symWeight (Sym2.map f s(a, b)) = WG.pairWeight (f a) (f b) := by
  change WG.symWeight s(f a, f b) = WG.pairWeight (f a) (f b)
  exact WG.symWeight_mk (f a) (f b)

/-! ### Rewriting `weightedSpanningTreeCount` as a finite sum over trees -/

private lemma pairWeight_eq_zero_of_not_adj {WG : Cslib.Complexity.WeightedGraph}
    {u v : {x // x ∈ WG.vertices}} (hnadj : ¬ WG.toGraph.induced.Adj u v) :
    WG.pairWeight u.1 v.1 = 0 := by
  by_cases huv : u.1 = v.1
  · simp [Cslib.Complexity.WeightedGraph.pairWeight, huv]
  · simp only [Cslib.Complexity.WeightedGraph.pairWeight, huv, ↓reduceIte]
    have hnot : (u.1, v.1) ∉ WG.toGraph.edges ∧ (v.1, u.1) ∉ WG.toGraph.edges := by
      have : ¬ WG.toGraph.toSimpleGraph.Adj u.1 v.1 := hnadj
      rw [Cslib.Complexity.Graph.toSimpleGraph_adj] at this
      tauto
    rw [List.filter_eq_nil_iff.2 fun e he hdec => by
      rcases of_decide_eq_true hdec with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact hnot.1 (List.mem_map.2 ⟨e, he, Prod.ext h1 h2⟩)
      · exact hnot.2 (List.mem_map.2 ⟨e, he, Prod.ext h1 h2⟩)]
    simp

private lemma prod_symWeight_eq_zero_of_not_le {WG : Cslib.Complexity.WeightedGraph}
    {T : SimpleGraph {x // x ∈ WG.vertices}} [Fintype T.edgeSet]
    (hnot : ¬ T ≤ WG.toGraph.induced) :
    ∏ e ∈ T.edgeFinset, WG.symWeight (e.map Subtype.val) = 0 := by
  have hex : ∃ u v, T.Adj u v ∧ ¬ WG.toGraph.induced.Adj u v := by
    by_contra h
    push Not at h
    exact hnot fun u v huv => h u v huv
  rcases hex with ⟨u, v, huv, hnadj⟩
  refine Finset.prod_eq_zero (i := s(u, v)) ?_ ?_
  · exact SimpleGraph.mem_edgeFinset.mpr huv
  · rw [symWeight_map_mk]
    exact pairWeight_eq_zero_of_not_adj hnadj

public section

/-- `WG.weightedSpanningTreeCount` equals the sum over all spanning trees `T` on
`{v // v ∈ WG.vertices}` of the product of their edge weights `WG.symWeight`. -/
theorem weightedSpanningTreeCount_eq_sum_trees (WG : Cslib.Complexity.WeightedGraph)
    [Fintype {v // v ∈ WG.vertices}] :
    WG.weightedSpanningTreeCount =
      ∑ T ∈ @Finset.filter (SimpleGraph {v // v ∈ WG.vertices}) (fun T => T.IsTree)
          (Classical.decPred _) (@Finset.univ _ (by classical infer_instance)),
        ∏ e ∈ @SimpleGraph.edgeFinset _ T (by classical infer_instance),
          WG.symWeight (e.map Subtype.val) := by
  classical
  rw [WG.weightedSpanningTreeCount_eq_finsum]
  let f : SimpleGraph {v // v ∈ WG.vertices} → ℤ :=
    fun T => ∏ e ∈ T.edgeFinset, WG.symWeight (e.map Subtype.val)
  have hprod : ∀ T : SimpleGraph {v // v ∈ WG.vertices},
      (∏ᶠ e ∈ T.edgeSet, WG.symWeight (e.map Subtype.val)) = f T := by
    intro T
    rw [← SimpleGraph.coe_edgeFinset T, finprod_mem_coe_finset]
  have h1 : (∑ᶠ (T : SimpleGraph {v // v ∈ WG.vertices})
      (_ : T ≤ WG.toGraph.induced ∧ T.IsTree),
      ∏ᶠ e ∈ T.edgeSet, WG.symWeight (e.map Subtype.val)) =
      ∑ T ∈ Finset.univ.filter (fun T : SimpleGraph {v // v ∈ WG.vertices} =>
        T ≤ WG.toGraph.induced ∧ T.IsTree), f T := by
    rw [finsum_eq_sum_of_support_subset _ (s := Finset.univ) (by simp)]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun T _ => ?_
    by_cases h : T ≤ WG.toGraph.induced ∧ T.IsTree
    · simp only [h, and_self, ↓reduceIte, finsum_true, hprod]
    · simp only [h, ↓reduceIte]
      have : IsEmpty (T ≤ WG.toGraph.induced ∧ T.IsTree) := ⟨h⟩
      exact finsum_of_isEmpty _
  rw [h1]
  refine Finset.sum_subset (fun T hT => ?_) (fun T hT hnot => ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hT ⊢
    exact hT.2
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hT hnot
    have hnotle : ¬ T ≤ WG.toGraph.induced := fun hle => hnot ⟨hle, hT⟩
    exact prod_symWeight_eq_zero_of_not_le hnotle

/-- An edgeless `WeightedGraph` has spanning tree count `1` if its vertex type has cardinality `1`,
and `0` otherwise. -/
theorem weightedSpanningTreeCount_nil_edges (verts : List ℕ)
    [Fintype {v // v ∈ verts}] :
    ({ vertices := verts, edges := [] } : Cslib.Complexity.WeightedGraph).weightedSpanningTreeCount =
      if Fintype.card {v // v ∈ verts} = 1 then 1 else 0 := by
  classical
  rw [weightedSpanningTreeCount_eq_sum_trees]
  by_cases hcard : Fintype.card {v // v ∈ verts} = 1
  · simp only [hcard, ↓reduceIte]
    have : Unique {v // v ∈ verts} :=
      (Fintype.card_eq_one_iff_nonempty_unique.mp hcard).some
    have huniv : Finset.univ.filter (fun T : SimpleGraph {v // v ∈ verts} => T.IsTree) = {⊥} := by
      ext T
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro _
        ext u v
        simp [Subsingleton.elim u v]
      · rintro rfl
        exact SimpleGraph.IsTree.of_subsingleton
    rw [huniv, Finset.sum_singleton]
    refine Finset.prod_eq_one fun e he => ?_
    have : e ∈ (⊥ : SimpleGraph {v // v ∈ verts}).edgeSet := by
      simpa only [SimpleGraph.mem_edgeFinset] using he
    simp at this
  · simp only [hcard, ↓reduceIte]
    refine Finset.sum_eq_zero fun T hT => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hT
    have hne : Nonempty {v // v ∈ verts} := hT.connected.nonempty
    have hpos : 0 < Fintype.card {v // v ∈ verts} := Fintype.card_pos
    have hcardT : T.edgeFinset.card + 1 = Fintype.card {v // v ∈ verts} := hT.card_edgeFinset
    have hedge_pos : 0 < T.edgeFinset.card := by omega
    obtain ⟨e, he⟩ := Finset.card_pos.mp hedge_pos
    refine Finset.prod_eq_zero he ?_
    induction e using Sym2.ind with
    | _ a b =>
      rw [symWeight_map_mk]
      simp [Cslib.Complexity.WeightedGraph.pairWeight]

/-- Prepending a self-loop does not change `weightedSpanningTreeCount`. -/
theorem weightedSpanningTreeCount_cons_loop (verts : List ℕ)
    (e : Cslib.Complexity.WeightedEdge) (rest : List Cslib.Complexity.WeightedEdge)
    (hloop : e.u = e.v) :
    ({ vertices := verts, edges := e :: rest } :
        Cslib.Complexity.WeightedGraph).weightedSpanningTreeCount =
      ({ vertices := verts, edges := rest } :
        Cslib.Complexity.WeightedGraph).weightedSpanningTreeCount := by
  classical
  have : Fintype {v // v ∈ verts} := fintypeMemList verts
  rw [weightedSpanningTreeCount_eq_sum_trees, weightedSpanningTreeCount_eq_sum_trees]
  refine Finset.sum_congr rfl fun T _ => Finset.prod_congr rfl fun f _ => ?_
  induction f using Sym2.ind with
  | _ a b =>
    rw [symWeight_map_mk, symWeight_map_mk]
    by_cases hab : a.1 = b.1
    · simp [Cslib.Complexity.WeightedGraph.pairWeight, hab]
    · simp only [Cslib.Complexity.WeightedGraph.pairWeight, hab, ↓reduceIte, List.filter_cons]
      have hfalse : decide ((e.u = a.1 ∧ e.v = b.1) ∨ (e.u = b.1 ∧ e.v = a.1)) = false := by
        simp only [decide_eq_false_iff_not, not_or, not_and]
        exact ⟨fun h1 h2 => hab (h1.symm.trans (hloop.trans h2)),
          fun h1 h2 => hab (h2.symm.trans (hloop.symm.trans h1))⟩
      simp [hfalse]

end

/-! ### Pair-weight identities under deletion and contraction -/

private lemma pairWeight_cons (verts : List ℕ) (e : Cslib.Complexity.WeightedEdge)
    (rest : List Cslib.Complexity.WeightedEdge) {a b : ℕ} (hab : a ≠ b) :
    ({ vertices := verts, edges := e :: rest } : Cslib.Complexity.WeightedGraph).pairWeight a b =
      ({ vertices := verts, edges := rest } : Cslib.Complexity.WeightedGraph).pairWeight a b +
        if (e.u = a ∧ e.v = b) ∨ (e.u = b ∧ e.v = a) then e.weight else 0 := by
  simp only [Cslib.Complexity.WeightedGraph.pairWeight, hab, ↓reduceIte, List.filter_cons]
  by_cases h : (e.u = a ∧ e.v = b) ∨ (e.u = b ∧ e.v = a)
  · simp [h, add_comm]
  · simp [h]

private lemma edgeContrib_contract {u v a b : ℕ} (huv : u ≠ v) (hav : a ≠ v) (hbv : b ≠ v)
    (hab : a ≠ b) (f : Cslib.Complexity.WeightedEdge) :
    (if ((if f.u = v then u else f.u) = a ∧ (if f.v = v then u else f.v) = b) ∨
        ((if f.u = v then u else f.u) = b ∧ (if f.v = v then u else f.v) = a)
      then f.weight else 0) =
    if a = u then
      (if (f.u = u ∧ f.v = b) ∨ (f.u = b ∧ f.v = u) then f.weight else 0) +
      (if (f.u = v ∧ f.v = b) ∨ (f.u = b ∧ f.v = v) then f.weight else 0)
    else if b = u then
      (if (f.u = a ∧ f.v = u) ∨ (f.u = u ∧ f.v = a) then f.weight else 0) +
      (if (f.u = a ∧ f.v = v) ∨ (f.u = v ∧ f.v = a) then f.weight else 0)
    else
      if (f.u = a ∧ f.v = b) ∨ (f.u = b ∧ f.v = a) then f.weight else 0 := by
  by_cases hfu : f.u = v <;> by_cases hfv : f.v = v <;>
    by_cases hau : a = u <;> by_cases hbu : b = u <;>
    by_cases hfua : f.u = a <;> by_cases hfub : f.u = b <;>
    by_cases hfva : f.v = a <;> by_cases hfvb : f.v = b <;>
    simp_all <;> omega

private lemma pairWeight_contractEdges (verts : List ℕ) {u v : ℕ} (huv : u ≠ v)
    (rest : List Cslib.Complexity.WeightedEdge) {a b : ℕ}
    (hav : a ≠ v) (hbv : b ≠ v) (hab : a ≠ b) :
    ({ vertices := contractVerts v verts, edges := contractEdges u v rest } :
        Cslib.Complexity.WeightedGraph).pairWeight a b =
      if a = u then
        ({ vertices := verts, edges := rest } : Cslib.Complexity.WeightedGraph).pairWeight u b +
          ({ vertices := verts, edges := rest } : Cslib.Complexity.WeightedGraph).pairWeight v b
      else if b = u then
        ({ vertices := verts, edges := rest } : Cslib.Complexity.WeightedGraph).pairWeight a u +
          ({ vertices := verts, edges := rest } : Cslib.Complexity.WeightedGraph).pairWeight a v
      else
        ({ vertices := verts, edges := rest } : Cslib.Complexity.WeightedGraph).pairWeight a b := by
  induction rest with
  | nil =>
    simp [contractEdges, Cslib.Complexity.WeightedGraph.pairWeight]
  | cons f rest ih =>
    simp only [contractEdges, List.map_cons]
    rw [pairWeight_cons _ _ _ hab]
    change ({ vertices := contractVerts v verts, edges := contractEdges u v rest } :
        Cslib.Complexity.WeightedGraph).pairWeight a b + _ = _
    rw [ih, edgeContrib_contract huv hav hbv hab f]
    by_cases hau : a = u
    · subst hau
      simp only [↓reduceIte]
      rw [pairWeight_cons _ f rest hab, pairWeight_cons _ f rest (Ne.symm hbv)]
      ring
    · by_cases hbu : b = u
      · subst hbu
        simp only [hau, ↓reduceIte]
        rw [pairWeight_cons _ f rest hab, pairWeight_cons _ f rest hav]
        ring
      · simp only [hau, hbu, ↓reduceIte]
        rw [pairWeight_cons _ f rest hab]

/-! ### Factored steps of the contraction-deletion identity -/

private lemma prod_liftGraph_erase (verts : List ℕ) [Fintype {x // x ∈ verts}] {u v : ℕ}
    (hu : u ∈ verts) (hv : v ∈ verts) (huv : u ≠ v)
    (rest : List Cslib.Complexity.WeightedEdge)
    (T' : SimpleGraph (Vc (⟨v, hv⟩ : {x // x ∈ verts})))
    {S : Finset (Vc (⟨v, hv⟩ : {x // x ∈ verts}))}
    (hS : S ⊆ @SimpleGraph.neighborFinset _ T' ⟨⟨u, hu⟩, fun h => huv (congrArg Subtype.val h)⟩
      (by classical infer_instance)) :
    let u' : {x // x ∈ verts} := ⟨u, hu⟩
    let v' : {x // x ∈ verts} := ⟨v, hv⟩
    let huv' : u' ≠ v' := fun h => huv (congrArg Subtype.val h)
    let Gdel : Cslib.Complexity.WeightedGraph := ⟨verts, rest⟩
    ∏ f ∈ (@SimpleGraph.edgeFinset _ (liftGraph huv' T' S) (by classical infer_instance)).erase
        s(u', v'), Gdel.symWeight (f.map Subtype.val) =
      (∏ f ∈ (@SimpleGraph.edgeFinset _ T' (by classical infer_instance)).filter
          (⟨u', huv'⟩ ∉ ·), Gdel.symWeight ((f.map Subtype.val).map Subtype.val)) *
        (∏ b ∈ S, Gdel.pairWeight v b.1.1) *
        (∏ b ∈ (@SimpleGraph.neighborFinset _ T' ⟨u', huv'⟩ (by classical infer_instance)) \ S,
          Gdel.pairWeight u b.1.1) := by
  classical
  intro u' v' huv' Gdel
  let u'' : Vc v' := ⟨u', huv'⟩
  have hbij : ∏ f ∈ (liftGraph huv' T' S).edgeFinset.erase s(u', v'),
      Gdel.symWeight (f.map Subtype.val) =
      ∏ e ∈ T'.edgeFinset, Gdel.symWeight ((liftEdge huv' S e).map Subtype.val) :=
    (Finset.prod_bij (fun e _ => liftEdge huv' S e)
      (fun _ he => liftEdge_mem_erase huv' he)
      (fun e₁ _ e₂ _ heq => by rw [← projV_liftEdge huv' S e₁, ← projV_liftEdge huv' S e₂, heq])
      (fun _ hf => by
        obtain ⟨e, he, h⟩ := exists_liftEdge_eq huv' hf
        exact ⟨e, he, h⟩)
      (fun _ _ => rfl)).symm
  rw [hbij, ← Finset.prod_filter_mul_prod_filter_not T'.edgeFinset (u'' ∉ ·)]
  have h1 : ∏ e ∈ T'.edgeFinset.filter (u'' ∉ ·),
        Gdel.symWeight ((liftEdge huv' S e).map Subtype.val) =
      ∏ e ∈ T'.edgeFinset.filter (u'' ∉ ·),
        Gdel.symWeight ((e.map Subtype.val).map Subtype.val) := by
    refine Finset.prod_congr rfl fun e he => ?_
    have hnot : u'' ∉ e := (Finset.mem_filter.mp he).2
    induction e using Sym2.ind with
    | _ a b =>
      have ha : a ≠ u'' := fun h => hnot (h ▸ Sym2.mem_mk_left a b)
      have hb : b ≠ u'' := fun h => hnot (h ▸ Sym2.mem_mk_right a b)
      simp [liftEdge, ha, hb, u'']
  have h2 : ∏ e ∈ T'.edgeFinset.filter (fun e => ¬ u'' ∉ e),
        Gdel.symWeight ((liftEdge huv' S e).map Subtype.val) =
      (∏ b ∈ S, Gdel.pairWeight v b.1.1) *
        (∏ b ∈ T'.neighborFinset u'' \ S, Gdel.pairWeight u b.1.1) := by
    have hbij_nb : ∏ e ∈ T'.edgeFinset.filter (fun e => ¬ u'' ∉ e),
          Gdel.symWeight ((liftEdge huv' S e).map Subtype.val) =
        ∏ b ∈ T'.neighborFinset u'',
          if b ∈ S then Gdel.pairWeight v b.1.1 else Gdel.pairWeight u b.1.1 := by
      refine (Finset.prod_bij (fun b _ => s(u'', b)) ?_ ?_ ?_ ?_).symm
      · intro b hb
        rw [Finset.mem_filter, SimpleGraph.mem_edgeFinset]
        exact ⟨(T'.mem_neighborFinset u'' b).mp hb, by simp⟩
      · intro b₁ _ b₂ _ heq
        rw [Sym2.eq_iff] at heq
        rcases heq with ⟨_, h⟩ | ⟨h1, h2⟩
        · exact h
        · exact h2.trans h1
      · intro e he
        rw [Finset.mem_filter, not_not, SimpleGraph.mem_edgeFinset] at he
        induction e using Sym2.ind with
        | _ a b =>
          have hab : T'.Adj a b := he.1
          rcases Sym2.mem_iff.mp he.2 with rfl | rfl
          · exact ⟨b, (T'.mem_neighborFinset u'' b).mpr hab, rfl⟩
          · exact ⟨a, (T'.mem_neighborFinset u'' a).mpr (T'.adj_symm hab), Sym2.eq_swap⟩
      · intro b hb
        have hne : b ≠ u'' := (T'.ne_of_adj ((T'.mem_neighborFinset u'' b).mp hb)).symm
        simp only [liftEdge, Sym2.lift_mk, u'', true_and, hne, false_and, ↓reduceIte]
        split_ifs <;> rw [symWeight_map_mk]
    rw [hbij_nb, ← Finset.prod_filter_mul_prod_filter_not (T'.neighborFinset u'') (· ∈ S)]
    congr 1
    · have hfilt : (T'.neighborFinset u'').filter (· ∈ S) = S := by
        ext b; simp only [Finset.mem_filter, and_iff_right_iff_imp]; exact fun h => hS h
      rw [hfilt]
      refine Finset.prod_congr rfl fun b hb => by simp [hb]
    · have hfilt : (T'.neighborFinset u'').filter (· ∉ S) = T'.neighborFinset u'' \ S := by
        ext b; simp
      rw [hfilt]
      refine Finset.prod_congr rfl fun b hb => by
        have hnot : b ∉ S := (Finset.mem_sdiff.mp hb).2
        simp [hnot]
  rw [h1, h2, mul_assoc]

open Classical in
private lemma sum_trees_cons_split (verts : List ℕ) [Fintype {x // x ∈ verts}]
    {u v : ℕ} (hu : u ∈ verts) (hv : v ∈ verts) (huv : u ≠ v)
    (wt : ℤ) (rest : List Cslib.Complexity.WeightedEdge) :
    let u' : {x // x ∈ verts} := ⟨u, hu⟩
    let v' : {x // x ∈ verts} := ⟨v, hv⟩
    let G : Cslib.Complexity.WeightedGraph := ⟨verts, ⟨u, v, wt⟩ :: rest⟩
    let Gdel : Cslib.Complexity.WeightedGraph := ⟨verts, rest⟩
    G.weightedSpanningTreeCount = Gdel.weightedSpanningTreeCount +
      wt * ∑ T ∈ (Finset.univ : Finset (SimpleGraph {x // x ∈ verts})).filter
          (fun T => T.IsTree ∧ s(u', v') ∈ T.edgeFinset),
        ∏ f ∈ T.edgeFinset.erase s(u', v'), Gdel.symWeight (f.map Subtype.val) := by
  intro u' v' G Gdel
  rw [weightedSpanningTreeCount_eq_sum_trees G, weightedSpanningTreeCount_eq_sum_trees Gdel]
  have hsplit : ∀ T : SimpleGraph {x // x ∈ verts},
      ∏ f ∈ T.edgeFinset, G.symWeight (f.map Subtype.val) =
        (∏ f ∈ T.edgeFinset, Gdel.symWeight (f.map Subtype.val)) +
          if s(u', v') ∈ T.edgeFinset then
            wt * ∏ f ∈ T.edgeFinset.erase s(u', v'), Gdel.symWeight (f.map Subtype.val)
          else 0 := by
    intro T
    have hother : ∀ f ∈ T.edgeFinset, f ≠ s(u', v') →
        G.symWeight (f.map Subtype.val) = Gdel.symWeight (f.map Subtype.val) := by
      intro f hf hne
      induction f using Sym2.ind with
      | _ a b =>
        have hadj : T.Adj a b := SimpleGraph.mem_edgeFinset.mp hf
        have hab : a.1 ≠ b.1 := fun h => T.ne_of_adj hadj (Subtype.ext h)
        rw [symWeight_map_mk, symWeight_map_mk, pairWeight_cons verts ⟨u, v, wt⟩ rest hab]
        have hnot : ¬ ((u = a.1 ∧ v = b.1) ∨ (u = b.1 ∧ v = a.1)) := by
          rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
          · exact hne (by
              have : a = u' := Subtype.ext h1.symm
              have : b = v' := Subtype.ext h2.symm
              subst_vars; rfl)
          · exact hne (by
              have : a = v' := Subtype.ext h2.symm
              have : b = u' := Subtype.ext h1.symm
              subst_vars; exact Sym2.eq_swap)
        simp [hnot, Gdel]
    by_cases hmem : s(u', v') ∈ T.edgeFinset
    · simp only [hmem, ↓reduceIte]
      rw [← Finset.mul_prod_erase T.edgeFinset _ hmem, ← Finset.mul_prod_erase T.edgeFinset _ hmem]
      have hprod_eq : ∏ f ∈ T.edgeFinset.erase s(u', v'), G.symWeight (f.map Subtype.val) =
          ∏ f ∈ T.edgeFinset.erase s(u', v'), Gdel.symWeight (f.map Subtype.val) :=
        Finset.prod_congr rfl fun f hf =>
          hother f (Finset.mem_of_mem_erase hf) (Finset.ne_of_mem_erase hf)
      rw [hprod_eq]
      have huv_wt : G.symWeight (s(u', v').map Subtype.val) =
          Gdel.symWeight (s(u', v').map Subtype.val) + wt := by
        rw [symWeight_map_mk, symWeight_map_mk]
        dsimp only [u', v']
        rw [pairWeight_cons verts ⟨u, v, wt⟩ rest huv]
        simp [Gdel]
      rw [huv_wt, add_mul]
    · simp only [hmem, ↓reduceIte, add_zero]
      exact Finset.prod_congr rfl fun f hf => hother f hf (fun h => hmem (h ▸ hf))
  rw [Finset.sum_congr rfl fun T _ => hsplit T, Finset.sum_add_distrib]
  congr 1
  rw [← Finset.sum_filter, Finset.filter_filter, ← Finset.mul_sum]

private def contractVertsEquiv (verts : List ℕ) {v : ℕ} (hv : v ∈ verts) :
    {x // x ∈ contractVerts v verts} ≃ Vc (⟨v, hv⟩ : {x // x ∈ verts}) where
  toFun x :=
    ⟨⟨x.1, List.mem_of_mem_filter x.2⟩, fun h => by
      have := of_decide_eq_true (List.mem_filter.mp x.2).2
      exact this (congrArg Subtype.val h)⟩
  invFun x :=
    ⟨x.1.1, List.mem_filter.mpr ⟨x.1.2, decide_eq_true (fun h => x.2 (Subtype.ext h))⟩⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext (Subtype.ext rfl)

open Classical in
private lemma sum_trees_contract_equiv (verts : List ℕ) [Fintype {x // x ∈ verts}]
    {u v : ℕ} (hv : v ∈ verts) (rest : List Cslib.Complexity.WeightedEdge) :
    let v' : {x // x ∈ verts} := ⟨v, hv⟩
    let Gcon : Cslib.Complexity.WeightedGraph := ⟨contractVerts v verts, contractEdges u v rest⟩
    Gcon.weightedSpanningTreeCount =
      ∑ T' ∈ (Finset.univ : Finset (SimpleGraph (Vc v'))).filter (fun T' => T'.IsTree),
        ∏ f ∈ T'.edgeFinset, Gcon.symWeight ((f.map Subtype.val).map Subtype.val) := by
  intro v' Gcon
  have : Fintype {x // x ∈ contractVerts v verts} := fintypeMemList (contractVerts v verts)
  let eV := contractVertsEquiv verts hv
  have hmap_adj : ∀ (T : SimpleGraph {x // x ∈ contractVerts v verts}) (a b),
      (T.map eV.toEmbedding).Adj (eV a) (eV b) ↔ T.Adj a b := fun T a b => by
    constructor
    · rintro ⟨_, a', b', hadj, ha, hb⟩
      have ha' : a' = a := eV.injective ha
      have hb' : b' = b := eV.injective hb
      exact ha' ▸ hb' ▸ hadj
    · intro hab
      exact ⟨fun h => T.ne_of_adj hab (eV.injective h), a, b, hab, rfl, rfl⟩
  rw [weightedSpanningTreeCount_eq_sum_trees Gcon]
  refine Finset.sum_bij (fun T _ => T.map eV.toEmbedding) ?_ ?_ ?_ ?_
  · intro T hT
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hT ⊢
    exact (SimpleGraph.Iso.map eV T).isTree_iff.mp hT
  · intro T₁ _ T₂ _ heq
    ext a b
    rw [← hmap_adj T₁ a b, ← hmap_adj T₂ a b, heq]
  · intro T' hT'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hT'
    refine ⟨T'.map eV.symm.toEmbedding, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact (SimpleGraph.Iso.map eV.symm T').isTree_iff.mp hT'
    · ext a b
      rw [← eV.apply_symm_apply a, ← eV.apply_symm_apply b, hmap_adj]
      constructor
      · rintro ⟨_, a', b', hadj, ha, hb⟩
        have ha' : a' = a := eV.symm.injective ha
        have hb' : b' = b := eV.symm.injective hb
        exact ha' ▸ hb' ▸ hadj
      · intro hab
        exact ⟨fun h => T'.ne_of_adj hab (eV.symm.injective h), a, b, hab, rfl, rfl⟩
  · intro T _
    have hprod_bij : ∀ (f : Sym2 {x // x ∈ contractVerts v verts}),
        f ∈ T.edgeFinset → f.map eV ∈ (T.map eV.toEmbedding).edgeFinset := by
      intro f
      induction f using Sym2.ind with
      | _ a b =>
        intro hf
        have hab : T.Adj a b := SimpleGraph.mem_edgeFinset.mp hf
        rw [SimpleGraph.mem_edgeFinset]
        exact (hmap_adj T a b).mpr hab
    have hprod_surj : ∀ (f : Sym2 (Vc v')),
        f ∈ (T.map eV.toEmbedding).edgeFinset →
        ∃ g ∈ T.edgeFinset, g.map eV = f := by
      intro f
      induction f using Sym2.ind with
      | _ a b =>
        intro hf
        have hab : (T.map eV.toEmbedding).Adj a b := SimpleGraph.mem_edgeFinset.mp hf
        have hab' : T.Adj (eV.symm a) (eV.symm b) := by
          rw [← hmap_adj, eV.apply_symm_apply, eV.apply_symm_apply]
          exact hab
        refine ⟨s(eV.symm a, eV.symm b), SimpleGraph.mem_edgeFinset.mpr hab', ?_⟩
        change s(eV (eV.symm a), eV (eV.symm b)) = s(a, b)
        simp
    have hset : @SimpleGraph.edgeFinset (Vc v') (T.map eV.toEmbedding)
          (@SimpleGraph.fintypeEdgeSet (Vc v') (T.map eV.toEmbedding) Sym2.instFintype
            (fun a b => Classical.propDecidable _)) =
        (T.map eV.toEmbedding).edgeFinset := by
      ext e
      simp only [SimpleGraph.mem_edgeFinset]
      exact Iff.rfl
    rw [hset]
    refine Finset.prod_bij (fun f _ => f.map eV) hprod_bij
      (fun f₁ _ f₂ _ heq => Sym2.map.injective eV.injective heq)
      (fun f hf => by obtain ⟨g, hg, h⟩ := hprod_surj f hf; exact ⟨g, hg, h⟩) ?_
    intro f _
    induction f using Sym2.ind with
    | _ a b => rfl

open Classical in
private lemma expand_contract_prod (verts : List ℕ) [Fintype {x // x ∈ verts}]
    {u v : ℕ} (hu : u ∈ verts) (hv : v ∈ verts) (huv : u ≠ v)
    (rest : List Cslib.Complexity.WeightedEdge)
    (T' : SimpleGraph (Vc (⟨v, hv⟩ : {x // x ∈ verts}))) :
    let u' : {x // x ∈ verts} := ⟨u, hu⟩
    let v' : {x // x ∈ verts} := ⟨v, hv⟩
    let huv' : u' ≠ v' := fun h => huv (congrArg Subtype.val h)
    let Gdel : Cslib.Complexity.WeightedGraph := ⟨verts, rest⟩
    let Gcon : Cslib.Complexity.WeightedGraph := ⟨contractVerts v verts, contractEdges u v rest⟩
    ∏ f ∈ T'.edgeFinset, Gcon.symWeight ((f.map Subtype.val).map Subtype.val) =
      ∑ S ∈ (T'.neighborFinset ⟨u', huv'⟩).powerset,
        ∏ f ∈ (liftGraph huv' T' S).edgeFinset.erase s(u', v'),
          Gdel.symWeight (f.map Subtype.val) := by
  intro u' v' huv' Gdel Gcon
  let u'' : Vc v' := ⟨u', huv'⟩
  rw [← Finset.prod_filter_mul_prod_filter_not T'.edgeFinset (u'' ∉ ·)]
  have hout : ∏ f ∈ T'.edgeFinset.filter (u'' ∉ ·),
        Gcon.symWeight ((f.map Subtype.val).map Subtype.val) =
      ∏ f ∈ T'.edgeFinset.filter (u'' ∉ ·),
        Gdel.symWeight ((f.map Subtype.val).map Subtype.val) := by
    refine Finset.prod_congr rfl fun f hf => ?_
    rcases Finset.mem_filter.mp hf with ⟨hfE, hnot⟩
    induction f using Sym2.ind with
    | _ a b =>
      have hadj : T'.Adj a b := SimpleGraph.mem_edgeFinset.mp hfE
      have ha : a.1.1 ≠ u := fun h => hnot (by
        have : a = u'' := Subtype.ext (Subtype.ext h)
        rw [this]; exact Sym2.mem_mk_left _ _)
      have hb : b.1.1 ≠ u := fun h => hnot (by
        have : b = u'' := Subtype.ext (Subtype.ext h)
        rw [this]; exact Sym2.mem_mk_right _ _)
      have hav : a.1.1 ≠ v := fun h => a.2 (Subtype.ext h)
      have hbv : b.1.1 ≠ v := fun h => b.2 (Subtype.ext h)
      have hab : a.1.1 ≠ b.1.1 := fun h => T'.ne_of_adj hadj (Subtype.ext (Subtype.ext h))
      change Gcon.symWeight s(a.1.1, b.1.1) = Gdel.symWeight s(a.1.1, b.1.1)
      rw [Gcon.symWeight_mk, Gdel.symWeight_mk, pairWeight_contractEdges verts huv rest hav hbv hab]
      simp [ha, hb, Gdel]
  have hin : ∏ f ∈ T'.edgeFinset.filter (fun f => ¬ u'' ∉ f),
        Gcon.symWeight ((f.map Subtype.val).map Subtype.val) =
      ∏ b ∈ T'.neighborFinset u'', (Gdel.pairWeight v b.1.1 + Gdel.pairWeight u b.1.1) := by
    refine (Finset.prod_bij (fun b _ => s(u'', b)) ?_ ?_ ?_ ?_).symm
    · intro b hb
      rw [Finset.mem_filter, SimpleGraph.mem_edgeFinset]
      exact ⟨(T'.mem_neighborFinset u'' b).mp hb, by simp⟩
    · intro b₁ _ b₂ _ heq
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨_, h⟩ | ⟨h1, h2⟩
      · exact h
      · exact h2.trans h1
    · intro f hf
      rw [Finset.mem_filter, not_not, SimpleGraph.mem_edgeFinset] at hf
      induction f using Sym2.ind with
      | _ a b =>
        have hab : T'.Adj a b := hf.1
        rcases Sym2.mem_iff.mp hf.2 with rfl | rfl
        · exact ⟨b, (T'.mem_neighborFinset u'' b).mpr hab, rfl⟩
        · exact ⟨a, (T'.mem_neighborFinset u'' a).mpr (T'.adj_symm hab), Sym2.eq_swap⟩
    · intro b hb
      have hbv : b.1.1 ≠ v := fun h => b.2 (Subtype.ext h)
      have hub : u ≠ b.1.1 := fun h =>
        T'.ne_of_adj ((T'.mem_neighborFinset u'' b).mp hb) (Subtype.ext (Subtype.ext h))
      symm
      change Gcon.symWeight s(u, b.1.1) = Gdel.pairWeight v b.1.1 + Gdel.pairWeight u b.1.1
      rw [Gcon.symWeight_mk, pairWeight_contractEdges verts huv rest huv hbv hub]
      simp only [Gdel, ↓reduceIte]
      exact add_comm _ _
  rw [hout, hin, Finset.prod_add, Finset.mul_sum]
  refine Finset.sum_congr rfl fun S hS => ?_
  have hS' : S ⊆ T'.neighborFinset u'' := Finset.mem_powerset.mp hS
  rw [prod_liftGraph_erase verts hu hv huv rest T' hS', mul_assoc]

open Classical in
private lemma weightedSpanningTreeCount_cons_contract_delete_aux (verts : List ℕ)
    [Fintype {x // x ∈ verts}] {u v : ℕ} (hu : u ∈ verts) (hv : v ∈ verts) (huv : u ≠ v)
    (wt : ℤ) (rest : List Cslib.Complexity.WeightedEdge) :
    ({ vertices := verts, edges := ⟨u, v, wt⟩ :: rest } :
        Cslib.Complexity.WeightedGraph).weightedSpanningTreeCount =
      ({ vertices := verts, edges := rest } :
          Cslib.Complexity.WeightedGraph).weightedSpanningTreeCount +
        wt * ({ vertices := contractVerts v verts, edges := contractEdges u v rest } :
          Cslib.Complexity.WeightedGraph).weightedSpanningTreeCount := by
  let u' : {x // x ∈ verts} := ⟨u, hu⟩
  let v' : {x // x ∈ verts} := ⟨v, hv⟩
  have huv' : u' ≠ v' := fun h => huv (congrArg Subtype.val h)
  let Gdel : Cslib.Complexity.WeightedGraph := ⟨verts, rest⟩
  rw [sum_trees_cons_split verts hu hv huv wt rest, sum_trees_contract_equiv verts hv rest]
  congr 2
  rw [Finset.sum_congr rfl fun T' _ => expand_contract_prod verts hu hv huv rest T']
  let u'' : Vc v' := ⟨u', huv'⟩
  let g : (Σ _ : SimpleGraph (Vc v'), Finset (Vc v')) → ℤ :=
    fun p => ∏ f ∈ (liftGraph huv' p.1 p.2).edgeFinset.erase s(u', v'),
      Gdel.symWeight (f.map Subtype.val)
  have hsig :
      ∑ T' ∈ Finset.univ.filter (fun T' : SimpleGraph (Vc v') => T'.IsTree),
        ∑ S ∈ (T'.neighborFinset u'').powerset, g ⟨T', S⟩ =
      ∑ p ∈ (Finset.univ.filter (fun T' : SimpleGraph (Vc v') => T'.IsTree)).sigma
          (fun T' => (T'.neighborFinset u'').powerset), g p :=
    (Finset.sum_sigma
      (Finset.univ.filter (fun T' : SimpleGraph (Vc v') => T'.IsTree))
      (fun T' => (T'.neighborFinset u'').powerset) g).symm
  rw [hsig]
  refine (Finset.sum_bij (fun p _ => liftGraph huv' p.1 p.2) ?_ ?_ ?_ (fun _ _ => rfl)).symm
  · intro p hp
    simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_powerset] at hp ⊢
    exact ⟨liftGraph_isTree huv' hp.1, SimpleGraph.mem_edgeFinset.mpr (liftGraph_adj_uv huv' _ _)⟩
  · intro p₁ hp₁ p₂ hp₂ heq
    simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_powerset] at hp₁ hp₂
    have h1 : p₁.1 = p₂.1 := by
      have := congrArg (contractGraph huv') heq
      rwa [contract_liftGraph huv', contract_liftGraph huv'] at this
    have h2 : p₁.2 = p₂.2 := by
      have := congrArg (fun T => vNeighbors huv' T) heq
      rwa [vNeighbors_liftGraph huv' hp₁.2, vNeighbors_liftGraph huv' hp₂.2] at this
    exact Sigma.ext h1 (by simp [h2])
  · intro T hT
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, SimpleGraph.mem_edgeFinset] at hT
    refine ⟨⟨contractGraph huv' T, vNeighbors huv' T⟩, ?_, ?_⟩
    · simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_powerset]
      exact ⟨contractGraph_isTree huv' hT.1 hT.2, vNeighbors_subset huv'⟩
    · exact lift_contractGraph huv' hT.1 hT.2

public section

/-- **Contraction-deletion identity for `WeightedGraph.weightedSpanningTreeCount`.**
For an edge `e = ⟨u, v, wt⟩` with distinct endpoints `u, v ∈ verts`, the weighted spanning tree
count of `⟨verts, e :: rest⟩` equals the count with `e` deleted plus `wt` times the count with `v`
contracted into `u`. -/
theorem weightedSpanningTreeCount_cons_contract_delete (verts : List ℕ)
    {u v : ℕ} (hu : u ∈ verts) (hv : v ∈ verts) (huv : u ≠ v)
    (wt : ℤ) (rest : List Cslib.Complexity.WeightedEdge) :
    ({ vertices := verts, edges := ⟨u, v, wt⟩ :: rest } :
        Cslib.Complexity.WeightedGraph).weightedSpanningTreeCount =
      ({ vertices := verts, edges := rest } :
          Cslib.Complexity.WeightedGraph).weightedSpanningTreeCount +
        wt * ({ vertices := contractVerts v verts, edges := contractEdges u v rest } :
          Cslib.Complexity.WeightedGraph).weightedSpanningTreeCount := by
  have : Fintype {x // x ∈ verts} := fintypeMemList verts
  exact weightedSpanningTreeCount_cons_contract_delete_aux verts hu hv huv wt rest

end

end MetricTSP
