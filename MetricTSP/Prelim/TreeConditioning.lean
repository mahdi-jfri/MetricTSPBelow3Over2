module

public import MetricTSP.Basic.Graph
public import MetricTSP.Basic.Measures
public import MetricTSP.Basic.SpanningTrees
public import MetricTSP.Cited.StronglyRayleigh
public import MetricTSP.Prelim.StronglyRayleigh

import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Set.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Tree conditioning and Fact 2.8 (`fact:treeIndep`)

This file defines the induced subgraph `G[S]` and the contracted graph `G/S` (representing
spanning trees of `G/S` as edge sets of `G`, so parallel edges created by contracting `S` remain
distinct elements of `E \ E(S)`), proves the spanning tree decomposition bijection
`isSpanningTree_and_isTreeOn_iff`, and proves **Fact 2.8** (`fact:treeIndep`,
`preliminaries.tex:242-257`) for `λ`-uniform spanning tree distributions:
`{μ_{λ(G)} | S is a tree} = μ_{λ(G[S])} × μ_{λ(G/S)}`.

The analogue for maximum entropy distributions (`fact_2_8_maxEntropy`) is proved in
`MetricTSP/Prelim/MaxEntropyTreeIndep.lean`.
-/

@[expose] public section

namespace MetricTSP

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ### Induced subgraph `G[S]` and contracted graph `G/S` -/

/-- The vertex set of the contracted graph `G/S`: vertices outside `S`, together with a single
contracted vertex `Sum.inr ()` representing `S`. -/
abbrev Contracted (V : Type*) [DecidableEq V] (S : Finset V) : Type _ :=
  {v : V // v ∉ S} ⊕ Unit

/-- The contraction map `V → Contracted V S` sending every vertex of `S` to `Sum.inr ()` and
every vertex `v ∉ S` to `Sum.inl ⟨v, hv⟩`. -/
def contractVertex (S : Finset V) (v : V) : Contracted V S :=
  if hv : v ∈ S then Sum.inr () else Sum.inl ⟨v, hv⟩

/-- `T₁` is a spanning tree of the induced subgraph `G[S]`: `T₁ ⊆ E(S)` and the induced graph of
`T₁` on `S` is a tree. -/
def IsSpanningTreeOn (E : Finset (Sym2 V)) (S : Finset V) (T₁ : Finset (Sym2 V)) : Prop :=
  T₁ ⊆ edgesIn E S ∧ ((SimpleGraph.fromEdgeSet (T₁ : Set (Sym2 V))).induce (S : Set V)).IsTree

/-- `T₂` is a spanning tree of the contracted multigraph `G/S`, represented as an edge set of `G`:
`T₂ ⊆ E \ E(S)`, no two edges of `T₂` become parallel after contracting `S`, and the image of `T₂`
under `contractVertex S` forms a spanning tree on `Contracted V S`. -/
def IsContractedSpanningTree (E : Finset (Sym2 V)) (S : Finset V) (T₂ : Finset (Sym2 V)) : Prop :=
  T₂ ⊆ E \ edgesIn E S ∧
  Set.InjOn (Sym2.map (contractVertex S)) (T₂ : Set (Sym2 V)) ∧
  (SimpleGraph.fromEdgeSet
    ((T₂.image (Sym2.map (contractVertex S))) : Set (Sym2 (Contracted V S)))).IsTree

open Classical in
/-- The spanning trees of `G[S]`. -/
noncomputable def spanningTreesOn (E : Finset (Sym2 V)) (S : Finset V) :
    Finset (Finset (Sym2 V)) :=
  (edgesIn E S).powerset.filter (IsSpanningTreeOn E S)

open Classical in
/-- The spanning trees of `G/S` (as subsets of `E \ E(S)`). -/
noncomputable def contractedSpanningTrees (E : Finset (Sym2 V)) (S : Finset V) :
    Finset (Finset (Sym2 V)) :=
  (E \ edgesIn E S).powerset.filter (IsContractedSpanningTree E S)

open Classical in
/-- The `λ`-uniform spanning tree distribution `μ_{λ(G[S])}` on `G[S]`. -/
noncomputable def lambdaUniformOn (E : Finset (Sym2 V)) (S : Finset V) (lam : Sym2 V → ℝ) :
    Finset (Sym2 V) → ℝ :=
  fun T₁ => if IsSpanningTreeOn E S T₁ then
    treeWeight lam T₁ / ∑ T' ∈ spanningTreesOn E S, treeWeight lam T' else 0

open Classical in
/-- The `λ`-uniform spanning tree distribution `μ_{λ(G/S)}` on `G/S`. -/
noncomputable def lambdaUniformContracted (E : Finset (Sym2 V)) (S : Finset V) (lam : Sym2 V → ℝ) :
    Finset (Sym2 V) → ℝ :=
  fun T₂ => if IsContractedSpanningTree E S T₂ then
    treeWeight lam T₂ / ∑ T' ∈ contractedSpanningTrees E S, treeWeight lam T' else 0

/-- A probability distribution supported on the spanning trees of `G[S]`. -/
def IsSpanningTreeOnDist (E : Finset (Sym2 V)) (S : Finset V) (ν₁ : Finset (Sym2 V) → ℝ) : Prop :=
  IsProbMeasure ν₁ ∧ ∀ T₁, ν₁ T₁ ≠ 0 → IsSpanningTreeOn E S T₁

/-- A probability distribution supported on the spanning trees of `G/S`. -/
def IsContractedSpanningTreeDist (E : Finset (Sym2 V)) (S : Finset V)
    (ν₂ : Finset (Sym2 V) → ℝ) : Prop :=
  IsProbMeasure ν₂ ∧ ∀ T₂, ν₂ T₂ ≠ 0 → IsContractedSpanningTree E S T₂

/-- `ν₁` maximizes entropy among spanning tree distributions of `G[S]` with marginals `x₁` on
`E(S)`. -/
def IsMaxEntropyDistOn (E : Finset (Sym2 V)) (S : Finset V) (x₁ : Sym2 V → ℝ)
    (ν₁ : Finset (Sym2 V) → ℝ) : Prop :=
  IsSpanningTreeOnDist E S ν₁ ∧ HasMarginals ν₁ (edgesIn E S) x₁ ∧
    ∀ μ₁, IsSpanningTreeOnDist E S μ₁ → HasMarginals μ₁ (edgesIn E S) x₁ →
      entropy μ₁ ≤ entropy ν₁

/-- `ν₂` maximizes entropy among spanning tree distributions of `G/S` with marginals `x₂` on
`E \ E(S)`. -/
def IsMaxEntropyDistContracted (E : Finset (Sym2 V)) (S : Finset V) (x₂ : Sym2 V → ℝ)
    (ν₂ : Finset (Sym2 V) → ℝ) : Prop :=
  IsContractedSpanningTreeDist E S ν₂ ∧ HasMarginals ν₂ (E \ edgesIn E S) x₂ ∧
    ∀ μ₂, IsContractedSpanningTreeDist E S μ₂ → HasMarginals μ₂ (E \ edgesIn E S) x₂ →
      entropy μ₂ ≤ entropy ν₂

/-! ### Spanning tree decomposition bijection -/

private theorem card_contracted (S : Finset V) :
    Fintype.card (Contracted V S) = Fintype.card V - S.card + 1 := by
  simp only [Contracted, Fintype.card_sum, Fintype.card_unit]
  congr 1
  have h1 : Fintype.card {v : V // v ∉ S} = Fintype.card V - Fintype.card {v : V // v ∈ S} := by
    have := Fintype.card_subtype_compl (fun v : V => v ∈ S)
    exact this
  rw [h1, Fintype.card_coe]

private theorem contractVertex_not_isDiag {W : Type*} [DecidableEq W]
    {E : Finset (Sym2 W)} {S : Finset W} {e : Sym2 W}
    (hE : ∀ e ∈ E, ¬ e.IsDiag) (he : e ∈ E \ edgesIn E S) :
    ¬ (Sym2.map (contractVertex S) e).IsDiag := by
  induction e using Sym2.ind with
  | _ u v =>
    rw [mem_sdiff, mem_edgesIn] at he
    have hne : u ≠ v := fun h => hE s(u, v) he.1 (by simp [h])
    change contractVertex S u ≠ contractVertex S v
    simp only [contractVertex]
    by_cases hu : u ∈ S <;> by_cases hv : v ∈ S
    · exact absurd ⟨he.1, hu, hv⟩ he.2
    · simp [hu, hv]
    · simp [hu, hv]
    · simp only [hu, hv, ↓reduceDIte, ne_eq, Sum.inl.injEq, Subtype.mk.injEq]
      exact hne

omit [Fintype V] in
private theorem induced_edgeFinset_card {E : Finset (Sym2 V)} {S : Finset V} {T₁ : Finset (Sym2 V)}
    (hE : ∀ e ∈ E, ¬ e.IsDiag) (hT₁sub : T₁ ⊆ edgesIn E S) :
    ((SimpleGraph.fromEdgeSet (T₁ : Set (Sym2 V))).induce (S : Set V)).edgeFinset.card =
      T₁.card := by
  classical
  refine Finset.card_bij (fun e _ => Sym2.map Subtype.val e) ?_ ?_ ?_
  · intro e he
    rw [SimpleGraph.mem_edgeFinset] at he
    induction e using Sym2.ind with
    | _ a b =>
      change s(a.1, b.1) ∈ T₁
      have hadj : (SimpleGraph.fromEdgeSet (T₁ : Set (Sym2 V))).Adj a.1 b.1 := he
      exact hadj.1
  · intro e₁ _ e₂ _ heq
    exact Sym2.map.injective Subtype.val_injective heq
  · intro e he
    induction e using Sym2.ind with
    | _ u v =>
      rcases mem_edgesIn.mp (hT₁sub he) with ⟨heE, hu, hv⟩
      refine ⟨s(⟨u, hu⟩, ⟨v, hv⟩), ?_, rfl⟩
      rw [SimpleGraph.mem_edgeFinset]
      exact ⟨he, fun h => hE s(u, v) heE (by dsimp at h; simp [h])⟩

omit [Fintype V] in
private theorem isSpanningTreeOn_card {E : Finset (Sym2 V)} {S : Finset V} {T₁ : Finset (Sym2 V)}
    (hE : ∀ e ∈ E, ¬ e.IsDiag) (hT₁ : IsSpanningTreeOn E S T₁) (hS : S.Nonempty) :
    T₁.card = S.card - 1 := by
  classical
  have hcard := induced_edgeFinset_card hE hT₁.1
  have htree := hT₁.2.card_edgeFinset
  rw [hcard] at htree
  have hScard : Fintype.card (S : Set V) = S.card := Fintype.card_coe S
  rw [hScard] at htree
  have hSpos : 1 ≤ S.card := card_pos.mpr hS
  omega

private theorem isContractedSpanningTree_card {E : Finset (Sym2 V)} {S : Finset V} {T₂ : Finset (Sym2 V)}
    (hE : ∀ e ∈ E, ¬ e.IsDiag) (hT₂ : IsContractedSpanningTree E S T₂) :
    T₂.card = Fintype.card V - S.card := by
  classical
  let q := contractVertex S
  have hedge :
      (SimpleGraph.fromEdgeSet ((T₂.image (Sym2.map q)) : Set (Sym2 (Contracted V S)))).edgeFinset =
        T₂.image (Sym2.map q) := by
    ext e
    simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.edgeSet_fromEdgeSet, Set.mem_sdiff,
      mem_coe, Sym2.diagSet, Set.mem_ofPred_eq]
    constructor
    · exact fun h => h.1
    · intro he
      refine ⟨he, ?_⟩
      rcases mem_image.mp he with ⟨e₀, he₀, rfl⟩
      exact contractVertex_not_isDiag hE (hT₂.1 he₀)
  have htree := hT₂.2.2.card_edgeFinset
  rw [hedge, card_image_of_injOn hT₂.2.1, card_contracted S] at htree
  omega

private theorem isSpanningTree_and_isTreeOn_mp {E : Finset (Sym2 V)} {S : Finset V}
    {T₁ T₂ : Finset (Sym2 V)}
    (hE : ∀ e ∈ E, ¬ e.IsDiag) (hS : S.Nonempty)
    (hT₁sub : T₁ ⊆ edgesIn E S) (hT₂sub : T₂ ⊆ E \ edgesIn E S)
    (hT : IsSpanningTree E (T₁ ∪ T₂)) (hTreeS : IsTreeOn E S (T₁ ∪ T₂)) :
    IsSpanningTreeOn E S T₁ ∧ IsContractedSpanningTree E S T₂ := by
  classical
  have hdisj : Disjoint T₁ T₂ := disjoint_sdiff.mono hT₁sub hT₂sub
  have hinter : edgesIn E S ∩ (T₁ ∪ T₂) = T₁ := by
    rw [inter_union_distrib_left, inter_eq_right.mpr hT₁sub,
      disjoint_iff_inter_eq_empty.mp (disjoint_sdiff.mono_right hT₂sub), union_empty]
  have hT₁_card : T₁.card = S.card - 1 := by
    simpa [IsTreeOn, hinter] using hTreeS
  have hSpos : 1 ≤ S.card := card_pos.mpr hS
  have hS_le : S.card ≤ Fintype.card V := card_le_univ S
  let G := SimpleGraph.fromEdgeSet (((T₁ ∪ T₂ : Finset (Sym2 V)) : Set (Sym2 V)))
  let H₁ := (SimpleGraph.fromEdgeSet (T₁ : Set (Sym2 V))).induce (S : Set V)
  let emb : H₁ →g G := ⟨Subtype.val, fun h => ⟨mem_union.mpr (Or.inl h.1), h.2⟩⟩
  have hH₁_acyc : H₁.IsAcyclic := fun _ c hc =>
    hT.2.isAcyclic (c.map emb) (hc.map (f := emb) Subtype.val_injective)
  have hH₁_tree : H₁.IsTree := by
    rw [SimpleGraph.isTree_iff_isAcyclic_and_ncard_edgeSet_add_one_eq_card]
    refine ⟨hH₁_acyc, ?_⟩
    rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset,
      induced_edgeFinset_card hE hT₁sub, hT₁_card, Nat.card_eq_fintype_card]
    have hScard : Fintype.card (S : Set V) = S.card := Fintype.card_coe S
    rw [hScard]
    omega
  have hST₁ : IsSpanningTreeOn E S T₁ := ⟨hT₁sub, hH₁_tree⟩
  -- Prove `Set.InjOn (Sym2.map q) T₂`.
  let q := contractVertex S
  have htwo_paths : ∀ (s₁ s₂ v : V), s₁ ∈ S → s₂ ∈ S → v ∉ S → s₁ ≠ s₂ →
      s(s₁, v) ∈ T₂ → s(s₂, v) ∈ T₂ → False := by
    intro s₁ s₂ v hs₁ hs₂ hv hsne h1 h2
    obtain ⟨p₁, hp₁⟩ := hH₁_tree.1.exists_isPath ⟨s₁, hs₁⟩ ⟨s₂, hs₂⟩
    let w₁ : G.Walk s₁ s₂ := p₁.map emb
    have hw₁_path : w₁.IsPath := hp₁.map Subtype.val_injective
    have hv_not_w₁ : v ∉ w₁.support := by
      intro hmem
      rw [SimpleGraph.Walk.support_map, List.mem_map] at hmem
      rcases hmem with ⟨x, _, rfl⟩
      exact hv x.2
    have hadj1 : G.Adj s₁ v := ⟨mem_union.mpr (Or.inr h1), fun h => hv (h ▸ hs₁)⟩
    have hadj2 : G.Adj v s₂ :=
      ⟨mem_union.mpr (Or.inr (by rw [Sym2.eq_swap]; exact h2)), fun h => hv (h ▸ hs₂)⟩
    let w₂ : G.Walk s₁ s₂ := SimpleGraph.Walk.cons hadj1 (SimpleGraph.Walk.cons hadj2 .nil)
    have hw₂_path : w₂.IsPath := by
      rw [SimpleGraph.Walk.isPath_def]
      simp only [w₂, SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
        List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        List.nodup_nil, and_true]
      exact ⟨⟨fun h => hv (h ▸ hs₁), hsne⟩, fun h => hv (h ▸ hs₂), not_false⟩
    have hw_eq : w₁ = w₂ :=
      ((SimpleGraph.isTree_iff_existsUnique_path.mp hT.2).2 s₁ s₂).unique hw₁_path hw₂_path
    have hv_in_w₂ : v ∈ w₂.support := by simp [w₂]
    rw [← hw_eq] at hv_in_w₂
    exact hv_not_w₁ hv_in_w₂
  have hq_eq : ∀ u v : V, q u = q v → (u ∈ S ∧ v ∈ S) ∨ (u ∉ S ∧ v ∉ S ∧ u = v) := by
    intro u v h
    simp only [q, contractVertex] at h
    by_cases hu : u ∈ S <;> by_cases hv : v ∈ S
    · exact Or.inl ⟨hu, hv⟩
    · simp [hu, hv] at h
    · simp [hu, hv] at h
    · simp only [hu, hv, ↓reduceDIte, Sum.inl.injEq, Subtype.mk.injEq] at h
      exact Or.inr ⟨hu, hv, h⟩
  have hinj : Set.InjOn (Sym2.map q) (T₂ : Set (Sym2 V)) := by
    intro e₁ he₁ e₂ he₂ heq
    by_contra hne
    have he₁' : e₁ ∈ T₂ := he₁
    have he₂' : e₂ ∈ T₂ := he₂
    induction e₁ using Sym2.ind with
    | _ a b =>
      induction e₂ using Sym2.ind with
      | _ c d =>
        have hE1 : s(a, b) ∈ E \ edgesIn E S := hT₂sub he₁'
        change s(q a, q b) = s(q c, q d) at heq
        rw [Sym2.eq_iff] at heq
        rcases heq with ⟨hac, hbd⟩ | ⟨had, hbc⟩
        · rcases hq_eq a c hac with ⟨ha, hc⟩ | ⟨_, _, rfl⟩
          · rcases hq_eq b d hbd with ⟨hb, _⟩ | ⟨hb, _, rfl⟩
            · exact (mem_sdiff.mp hE1).2 (mem_edgesIn.mpr ⟨(mem_sdiff.mp hE1).1, ha, hb⟩)
            · exact htwo_paths a c b ha hc hb (fun h => hne (by subst h; rfl)) he₁' he₂'
          · rcases hq_eq b d hbd with ⟨hb, hd⟩ | ⟨_, _, rfl⟩
            · exact htwo_paths b d a hb hd ‹a ∉ S› (fun h => hne (by subst h; rfl))
                (by rw [Sym2.eq_swap]; exact he₁') (by rw [Sym2.eq_swap]; exact he₂')
            · exact hne rfl
        · rcases hq_eq a d had with ⟨ha, hd⟩ | ⟨_, _, rfl⟩
          · rcases hq_eq b c hbc with ⟨hb, _⟩ | ⟨hb, _, rfl⟩
            · exact (mem_sdiff.mp hE1).2 (mem_edgesIn.mpr ⟨(mem_sdiff.mp hE1).1, ha, hb⟩)
            · exact htwo_paths a d b ha hd hb (fun h => hne (by subst h; rw [Sym2.eq_swap]))
                he₁' (by rw [Sym2.eq_swap]; exact he₂')
          · rcases hq_eq b c hbc with ⟨hb, hc⟩ | ⟨_, _, rfl⟩
            · exact htwo_paths b c a hb hc ‹a ∉ S› (fun h => hne (by subst h; rw [Sym2.eq_swap]))
                (by rw [Sym2.eq_swap]; exact he₁') he₂'
            · exact hne Sym2.eq_swap
  -- Prove `H₂` is a tree via `isTree_iff_connected_and_card`.
  let H₂ := SimpleGraph.fromEdgeSet ((T₂.image (Sym2.map q)) : Set (Sym2 (Contracted V S)))
  have hH₂_edge : H₂.edgeFinset = T₂.image (Sym2.map q) := by
    ext e
    simp only [H₂, SimpleGraph.mem_edgeFinset, SimpleGraph.edgeSet_fromEdgeSet, Set.mem_sdiff,
      mem_coe, Sym2.diagSet, Set.mem_ofPred_eq]
    constructor
    · exact fun h => h.1
    · intro he
      refine ⟨he, ?_⟩
      rcases mem_image.mp he with ⟨e₀, he₀, rfl⟩
      exact contractVertex_not_isDiag hE (hT₂sub he₀)
  have hH₂_conn : H₂.Connected := by
    refine { preconnected := ?_, nonempty := ⟨Sum.inr ()⟩ }
    have hreach_q : ∀ u v : V, H₂.Reachable (q u) (q v) := by
      intro u v
      obtain ⟨w⟩ := hT.2.1 u v
      induction w with
      | nil => exact SimpleGraph.Reachable.refl _
      | @cons a b c hadj w ih =>
        have hmem : s(a, b) ∈ T₁ ∪ T₂ := hadj.1
        rcases mem_union.mp hmem with h1 | h2
        · rcases mem_edgesIn.mp (hT₁sub h1) with ⟨_, ha, hb⟩
          have hqab : q a = q b := by simp [q, contractVertex, ha, hb]
          rwa [hqab]
        · have hne_q : q a ≠ q b := contractVertex_not_isDiag hE (hT₂sub h2)
          have hadj2 : H₂.Adj (q a) (q b) := ⟨mem_image.mpr ⟨s(a, b), h2, rfl⟩, hne_q⟩
          exact (SimpleGraph.Adj.reachable hadj2).trans ih
    intro x y
    have hsurj : ∀ z : Contracted V S, ∃ u : V, q u = z := by
      rintro (⟨u, hu⟩ | ⟨⟩)
      · exact ⟨u, by simp [q, contractVertex, hu]⟩
      · exact ⟨hS.choose, by simp [q, contractVertex, hS.choose_spec]⟩
    obtain ⟨u, rfl⟩ := hsurj x
    obtain ⟨v, rfl⟩ := hsurj y
    exact hreach_q u v
  have hH₂_tree : H₂.IsTree := by
    rw [SimpleGraph.isTree_iff_connected_and_card]
    refine ⟨hH₂_conn, ?_⟩
    rw [← SimpleGraph.coe_edgeFinset, Nat.card_coe_set_eq, Set.ncard_coe_finset, hH₂_edge,
      card_image_of_injOn hinj, Nat.card_eq_fintype_card, card_contracted S]
    have hT_card := isSpanningTree_card hE hT
    rw [card_union_of_disjoint hdisj, hT₁_card] at hT_card
    omega
  exact ⟨hST₁, hT₂sub, hinj, hH₂_tree⟩

private theorem isSpanningTree_and_isTreeOn_mpr {E : Finset (Sym2 V)} {S : Finset V}
    {T₁ T₂ : Finset (Sym2 V)}
    (hE : ∀ e ∈ E, ¬ e.IsDiag) (hS : S.Nonempty)
    (hST₁ : IsSpanningTreeOn E S T₁) (hST₂ : IsContractedSpanningTree E S T₂) :
    IsSpanningTree E (T₁ ∪ T₂) ∧ IsTreeOn E S (T₁ ∪ T₂) := by
  classical
  have hdisj : Disjoint T₁ T₂ := disjoint_sdiff.mono hST₁.1 hST₂.1
  have hinter : edgesIn E S ∩ (T₁ ∪ T₂) = T₁ := by
    rw [inter_union_distrib_left, inter_eq_right.mpr hST₁.1,
      disjoint_iff_inter_eq_empty.mp (disjoint_sdiff.mono_right hST₂.1), union_empty]
  have hTsub : T₁ ∪ T₂ ⊆ E :=
    union_subset (hST₁.1.trans (edgesIn_subset E S)) (hST₂.1.trans sdiff_subset)
  have hT₁_card := isSpanningTreeOn_card hE hST₁ hS
  have hT₂_card := isContractedSpanningTree_card hE hST₂
  have hSpos : 1 ≤ S.card := card_pos.mpr hS
  have hS_le : S.card ≤ Fintype.card V := card_le_univ S
  have hTreeS : IsTreeOn E S (T₁ ∪ T₂) := by
    simp [IsTreeOn, hinter, hT₁_card]
  let q := contractVertex S
  let G := SimpleGraph.fromEdgeSet (((T₁ ∪ T₂ : Finset (Sym2 V)) : Set (Sym2 V)))
  let H₁ := (SimpleGraph.fromEdgeSet (T₁ : Set (Sym2 V))).induce (S : Set V)
  let H₂ := SimpleGraph.fromEdgeSet ((T₂.image (Sym2.map q)) : Set (Sym2 (Contracted V S)))
  let emb : H₁ →g G := ⟨Subtype.val, fun h => ⟨mem_union.mpr (Or.inl h.1), h.2⟩⟩
  have hG_edge : G.edgeFinset = T₁ ∪ T₂ := by
    ext e
    simp only [G, SimpleGraph.mem_edgeFinset, SimpleGraph.edgeSet_fromEdgeSet, Set.mem_sdiff,
      mem_coe, Sym2.diagSet, Set.mem_ofPred_eq]
    exact ⟨fun h => h.1, fun h => ⟨h, hE e (hTsub h)⟩⟩
  have hsame_q : ∀ u v : V, q u = q v → G.Reachable u v := by
    intro u v hq
    simp only [q, contractVertex] at hq
    by_cases hu : u ∈ S <;> by_cases hv : v ∈ S
    · obtain ⟨w⟩ := hST₁.2.1 ⟨u, hu⟩ ⟨v, hv⟩
      exact ⟨w.map emb⟩
    · simp [hu, hv] at hq
    · simp [hu, hv] at hq
    · simp only [hu, hv, ↓reduceDIte, Sum.inl.injEq, Subtype.mk.injEq] at hq
      subst hq
      exact SimpleGraph.Reachable.refl _
  have hlift : ∀ {x y : Contracted V S}, H₂.Walk x y →
      ∀ u v : V, q u = x → q v = y → G.Reachable u v := by
    intro x y w
    induction w with
    | nil =>
      intro u v hu hv
      exact hsame_q u v (hu.trans hv.symm)
    | @cons x₁ x₂ x₃ hadj w ih =>
      intro u v hu hv
      have hmem : s(x₁, x₂) ∈ T₂.image (Sym2.map q) := hadj.1
      rcases mem_image.mp hmem with ⟨e, heT₂, heq⟩
      induction e using Sym2.ind with
      | _ a b =>
        have hab : a ≠ b := fun h => hE s(a, b) (mem_sdiff.mp (hST₂.1 heT₂)).1 (by simp [h])
        change s(q a, q b) = s(x₁, x₂) at heq
        rw [Sym2.eq_iff] at heq
        rcases heq with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · have h1 : G.Reachable u a := hsame_q u a (hu.trans ha.symm)
          have h2 : G.Adj a b := ⟨mem_union.mpr (Or.inr heT₂), hab⟩
          have h3 : G.Reachable b v := ih b v hb hv
          exact h1.trans ((SimpleGraph.Adj.reachable h2).trans h3)
        · have h1 : G.Reachable u b := hsame_q u b (hu.trans hb.symm)
          have h2 : G.Adj b a := ⟨mem_union.mpr (Or.inr (by rw [Sym2.eq_swap]; exact heT₂)), hab.symm⟩
          have h3 : G.Reachable a v := ih a v ha hv
          exact h1.trans ((SimpleGraph.Adj.reachable h2).trans h3)
  have hG_conn : G.Connected := by
    refine { preconnected := fun u v => ?_, nonempty := ⟨hS.choose⟩ }
    obtain ⟨w⟩ := hST₂.2.2.1 (q u) (q v)
    exact hlift w u v rfl rfl
  have hG_tree : G.IsTree := by
    rw [SimpleGraph.isTree_iff_connected_and_card]
    refine ⟨hG_conn, ?_⟩
    rw [← SimpleGraph.coe_edgeFinset, Nat.card_coe_set_eq, Set.ncard_coe_finset, hG_edge,
      card_union_of_disjoint hdisj, hT₁_card, hT₂_card, Nat.card_eq_fintype_card]
    omega
  exact ⟨⟨hTsub, hG_tree⟩, hTreeS⟩

/-- Fundamental bijection for Fact 2.8: in a loopless graph `(V, E)` and nonempty `S ⊆ V`, a pair
`T₁ ⊆ E(S)` and `T₂ ⊆ E \ E(S)` has `T₁ ∪ T₂` a spanning tree of `G` making `S` a tree if and only
if `T₁` is a spanning tree of `G[S]` and `T₂` is a spanning tree of `G/S`. -/
theorem isSpanningTree_and_isTreeOn_iff {E : Finset (Sym2 V)} {S : Finset V}
    {T₁ T₂ : Finset (Sym2 V)}
    (hE : ∀ e ∈ E, ¬ e.IsDiag) (hS : S.Nonempty)
    (hT₁sub : T₁ ⊆ edgesIn E S) (hT₂sub : T₂ ⊆ E \ edgesIn E S) :
    (IsSpanningTree E (T₁ ∪ T₂) ∧ IsTreeOn E S (T₁ ∪ T₂)) ↔
      (IsSpanningTreeOn E S T₁ ∧ IsContractedSpanningTree E S T₂) :=
  ⟨fun ⟨h1, h2⟩ => isSpanningTree_and_isTreeOn_mp hE hS hT₁sub hT₂sub h1 h2,
   fun ⟨h1, h2⟩ => isSpanningTree_and_isTreeOn_mpr hE hS h1 h2⟩

/-! ### Fact 2.8 (`fact:treeIndep`) for `λ`-uniform distributions -/

/-- **Fact 2.8** (`fact:treeIndep`, `preliminaries.tex:242-257`):
For a loopless graph `G = (V, E)`, nonnegative edge weights `λ : E → ℝ≥0`, and nonempty `S ⊆ V`
with `P_{μ_λ}[S is a tree] > 0`,
`{μ_{λ(G)} | S is a tree} = μ_{λ(G[S])} × μ_{λ(G/S)}`. -/
theorem fact_2_8 {E : Finset (Sym2 V)} {S : Finset V} {lam : Sym2 V → ℝ}
    (hE : ∀ e ∈ E, ¬ e.IsDiag) (hS : S.Nonempty)
    (hlam : ∀ e ∈ E, 0 ≤ lam e)
    (hZpos : 0 < ∑ T' ∈ spanningTrees E, treeWeight lam T')
    (hTreePos : 0 < prob (lambdaUniform E lam) (IsTreeOn E S)) :
    cond (lambdaUniform E lam) (IsTreeOn E S) =
      product (lambdaUniformOn E S lam) (lambdaUniformContracted E S lam)
        (edgesIn E S) (E \ edgesIn E S) := by
  classical
  let E₁ := edgesIn E S
  let E₂ := E \ edgesIn E S
  have hdisjE : Disjoint E₁ E₂ := disjoint_sdiff
  have hunionE : E₁ ∪ E₂ = E := union_sdiff_of_subset (edgesIn_subset E S)
  let Z := ∑ T' ∈ spanningTrees E, treeWeight lam T'
  let Z₁ := ∑ T₁ ∈ spanningTreesOn E S, treeWeight lam T₁
  let Z₂ := ∑ T₂ ∈ contractedSpanningTrees E S, treeWeight lam T₂
  have hprod_sum :
      (∑ T ∈ (spanningTrees E).filter (IsTreeOn E S), treeWeight lam T) = Z₁ * Z₂ := by
    simp only [Z₁, Z₂, sum_mul_sum, ← sum_product']
    refine sum_bij (fun T _ => (T ∩ E₁, T ∩ E₂)) ?_ ?_ ?_ ?_
    · intro T hT
      rcases mem_filter.mp hT with ⟨hTsp, hTon⟩
      have hTtree : IsSpanningTree E T := (mem_filter.mp hTsp).2
      have hTsplit : T = (T ∩ E₁) ∪ (T ∩ E₂) := by
        rw [← inter_union_distrib_left, hunionE, inter_eq_left.mpr hTtree.1]
      rw [hTsplit] at hTtree hTon
      obtain ⟨h1, h2⟩ := (isSpanningTree_and_isTreeOn_iff hE hS
        inter_subset_right inter_subset_right).mp ⟨hTtree, hTon⟩
      exact mem_product.mpr
        ⟨mem_filter.mpr ⟨mem_powerset.mpr h1.1, h1⟩, mem_filter.mpr ⟨mem_powerset.mpr h2.1, h2⟩⟩
    · intro T hT T' hT' heq
      rw [Prod.mk.injEq] at heq
      have h1 : T ⊆ E := (mem_filter.mp (mem_filter.mp hT).1).2.1
      have h2 : T' ⊆ E := (mem_filter.mp (mem_filter.mp hT').1).2.1
      have hs1 : T = (T ∩ E₁) ∪ (T ∩ E₂) := by
        rw [← inter_union_distrib_left, hunionE, inter_eq_left.mpr h1]
      have hs2 : T' = (T' ∩ E₁) ∪ (T' ∩ E₂) := by
        rw [← inter_union_distrib_left, hunionE, inter_eq_left.mpr h2]
      rw [hs1, hs2, heq.1, heq.2]
    · intro p hp
      rcases mem_product.mp hp with ⟨hp1, hp2⟩
      have h1 : IsSpanningTreeOn E S p.1 := (mem_filter.mp hp1).2
      have h2 : IsContractedSpanningTree E S p.2 := (mem_filter.mp hp2).2
      obtain ⟨hT, hTon⟩ := (isSpanningTree_and_isTreeOn_iff hE hS h1.1 h2.1).mpr ⟨h1, h2⟩
      refine ⟨p.1 ∪ p.2, mem_filter.mpr ⟨mem_filter.mpr ⟨mem_powerset.mpr hT.1, hT⟩, hTon⟩, ?_⟩
      rw [Prod.mk.injEq]
      constructor
      · rw [union_inter_distrib_right, inter_eq_left.mpr h1.1,
          disjoint_iff_inter_eq_empty.mp (hdisjE.symm.mono_left h2.1), union_empty]
      · rw [union_inter_distrib_right, inter_eq_left.mpr h2.1,
          disjoint_iff_inter_eq_empty.mp (hdisjE.mono_left h1.1), empty_union]
    · intro T hT
      have h1 : T ⊆ E := (mem_filter.mp (mem_filter.mp hT).1).2.1
      have hs : T = (T ∩ E₁) ∪ (T ∩ E₂) := by
        rw [← inter_union_distrib_left, hunionE, inter_eq_left.mpr h1]
      have hdisjT : Disjoint (T ∩ E₁) (T ∩ E₂) :=
        hdisjE.mono inter_subset_right inter_subset_right
      dsimp only
      simp only [treeWeight]
      conv_lhs => rw [hs]
      exact prod_union hdisjT
  have hprob_eq : prob (lambdaUniform E lam) (IsTreeOn E S) = Z₁ * Z₂ / Z := by
    rw [← hprod_sum]
    have hfilt : univ.filter (fun T => IsTreeOn E S T ∧ IsSpanningTree E T) =
        (spanningTrees E).filter (IsTreeOn E S) := by
      ext T
      simp only [mem_filter, mem_univ, true_and, spanningTrees, mem_powerset]
      exact ⟨fun ⟨h1, h2⟩ => ⟨⟨h2.1, h2⟩, h1⟩, fun ⟨⟨_, h2⟩, h1⟩ => ⟨h1, h2⟩⟩
    rw [← hfilt, sum_filter, sum_div]
    simp only [prob, lambdaUniform]
    refine sum_congr rfl fun T _ => ?_
    by_cases h1 : IsTreeOn E S T <;> by_cases h2 : IsSpanningTree E T <;> simp [h1, h2, Z]
  have hZ12_pos : 0 < Z₁ * Z₂ := by
    rw [hprob_eq] at hTreePos
    exact (div_pos_iff_of_pos_right hZpos).mp hTreePos
  have hZ1_nn : 0 ≤ Z₁ := sum_nonneg fun T₁ hT₁ =>
    prod_nonneg fun e he => hlam e (edgesIn_subset E S ((mem_filter.mp hT₁).2.1 he))
  have hZ2_nn : 0 ≤ Z₂ := sum_nonneg fun T₂ hT₂ =>
    prod_nonneg fun e he => hlam e (sdiff_subset ((mem_filter.mp hT₂).2.1 he))
  have hZ1_pos : 0 < Z₁ := by nlinarith
  have hZ2_pos : 0 < Z₂ := by nlinarith
  ext T
  change cond (lambdaUniform E lam) (IsTreeOn E S) T =
    product (lambdaUniformOn E S lam) (lambdaUniformContracted E S lam) E₁ E₂ T
  simp only [cond, lambdaUniform, product, lambdaUniformOn, lambdaUniformContracted, hunionE]
  by_cases hsub : T ⊆ E
  · have hs : T = (T ∩ E₁) ∪ (T ∩ E₂) := by
      rw [← inter_union_distrib_left, hunionE, inter_eq_left.mpr hsub]
    have hdisjT : Disjoint (T ∩ E₁) (T ∩ E₂) :=
      hdisjE.mono inter_subset_right inter_subset_right
    have hiff : (IsSpanningTree E T ∧ IsTreeOn E S T) ↔
        (IsSpanningTreeOn E S (T ∩ E₁) ∧ IsContractedSpanningTree E S (T ∩ E₂)) := by
      conv_lhs => rw [hs]
      exact isSpanningTree_and_isTreeOn_iff hE hS inter_subset_right inter_subset_right
    by_cases h1 : IsTreeOn E S T ∧ IsSpanningTree E T
    · have h2 := hiff.mp ⟨h1.2, h1.1⟩
      simp only [h1.1, h1.2, hsub, h2.1, h2.2, ↓reduceIte]
      have hwt : treeWeight lam T = treeWeight lam (T ∩ E₁) * treeWeight lam (T ∩ E₂) := by
        simp only [treeWeight]
        conv_lhs => rw [hs]
        exact prod_union hdisjT
      rw [hprob_eq, hwt]
      change (treeWeight lam (T ∩ E₁) * treeWeight lam (T ∩ E₂) / Z) / (Z₁ * Z₂ / Z) =
        treeWeight lam (T ∩ E₁) / Z₁ * (treeWeight lam (T ∩ E₂) / Z₂)
      field_simp [hZpos.ne', hZ1_pos.ne', hZ2_pos.ne']
      rw [mul_div_cancel_right₀ _ hZpos.ne']
    · have h2 : ¬ (IsSpanningTreeOn E S (T ∩ E₁) ∧ IsContractedSpanningTree E S (T ∩ E₂)) :=
        fun h => h1 ⟨(hiff.mpr h).2, (hiff.mpr h).1⟩
      by_cases hTon : IsTreeOn E S T
      · have hnotT : ¬ IsSpanningTree E T := fun h => h1 ⟨hTon, h⟩
        simp only [hTon, hnotT, hsub, ↓reduceIte, zero_div]
        by_cases h1' : IsSpanningTreeOn E S (T ∩ E₁)
        · have h2' : ¬ IsContractedSpanningTree E S (T ∩ E₂) := fun h => h2 ⟨h1', h⟩
          simp [h1', h2']
        · simp [h1']
      · simp only [hTon, hsub, ↓reduceIte]
        by_cases h1' : IsSpanningTreeOn E S (T ∩ E₁)
        · have h2' : ¬ IsContractedSpanningTree E S (T ∩ E₂) := fun h => h2 ⟨h1', h⟩
          simp [h1', h2']
        · simp [h1']
  · have hnotT : ¬ IsSpanningTree E T := fun h => hsub h.1
    by_cases hTon : IsTreeOn E S T <;> simp [hsub, hTon, hnotT]

end MetricTSP
