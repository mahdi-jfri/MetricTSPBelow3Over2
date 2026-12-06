module

public import MetricTSP.Basic.SpanningTrees

import MetricTSP.Cited.StronglyRayleigh
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Tactic.NormNum

/-!
# Greedy simultaneous maximizer for spanning trees

Proves `exists_simultaneous_max_spanningTree`: for any loopless graph `(V, E)` with at least one
spanning tree and any ordering `L` of `E`, there exists a spanning tree `T* ∈ spanningTrees E`
that simultaneously maximizes `|T ∩ (L.take j).toFinset|` over all `T ∈ spanningTrees E` and all
prefix lengths `j`.

The proof establishes the forest component-count identity `c(F) + |F| = |V|`, derives forest
augmentation (`forest_exists_edge_not_reachable`), verifies fundamental-cycle edge exchange
(`isSpanningTree_exchange`), and shows that any spanning tree maximizing the exponentially
weighted sum `∑_{L[i] ∈ T} 2^{|E| - 1 - i}` simultaneously maximizes every prefix intersection.
-/

@[expose] public section

namespace MetricTSP

open Finset

/-! ### Forest component count and tree exchange -/

private theorem fromEdgeSet_le_of_subset {V : Type*} {F₁ F₂ : Finset (Sym2 V)} (h : F₁ ⊆ F₂) :
    SimpleGraph.fromEdgeSet (F₁ : Set (Sym2 V)) ≤ SimpleGraph.fromEdgeSet (F₂ : Set (Sym2 V)) :=
  fun _ _ huv => ⟨h huv.1, huv.2⟩

private theorem isAcyclic_of_subset {V : Type*} {F T : Finset (Sym2 V)} (hsub : F ⊆ T)
    (hT : (SimpleGraph.fromEdgeSet (T : Set (Sym2 V))).IsAcyclic) :
    (SimpleGraph.fromEdgeSet (F : Set (Sym2 V))).IsAcyclic := by
  intro v c hc
  exact hT (c.map (SimpleGraph.Hom.ofLE (fromEdgeSet_le_of_subset hsub)))
    (hc.map Function.injective_id)

private theorem not_reachable_of_isAcyclic_insert {V : Type*} [DecidableEq V]
    {F : Finset (Sym2 V)} {u v : V} (huv : u ≠ v) (hnot : s(u, v) ∉ F)
    (hacyc : (SimpleGraph.fromEdgeSet ((insert s(u, v) F : Finset (Sym2 V)) : Set (Sym2 V))).IsAcyclic) :
    ¬ (SimpleGraph.fromEdgeSet (F : Set (Sym2 V))).Reachable u v := by
  intro hreach
  obtain ⟨p, hp⟩ := hreach.exists_isPath
  let G := SimpleGraph.fromEdgeSet (F : Set (Sym2 V))
  let G' := SimpleGraph.fromEdgeSet ((insert s(u, v) F : Finset (Sym2 V)) : Set (Sym2 V))
  let hle : G ≤ G' := fromEdgeSet_le_of_subset (subset_insert _ _)
  let p' : G'.Walk u v := p.map (SimpleGraph.Hom.ofLE hle)
  have hp' : p'.IsPath := by
    rw [SimpleGraph.Walk.isPath_def]
    simpa [p'] using hp.support_nodup
  have hnot_mem : s(v, u) ∉ p'.edges := by
    intro hmem
    have hmem_p : s(v, u) ∈ p.edges := by
      simpa [p', SimpleGraph.Walk.edges_map] using hmem
    have hmem_G : s(v, u) ∈ G.edgeSet := SimpleGraph.Walk.edges_subset_edgeSet p hmem_p
    have hmem_F : s(v, u) ∈ F := by
      rw [SimpleGraph.edgeSet_fromEdgeSet] at hmem_G
      exact hmem_G.1
    rw [Sym2.eq_swap] at hmem_F
    exact hnot hmem_F
  have hadj : G'.Adj v u := ⟨by rw [Sym2.eq_swap]; exact mem_insert_self _ _, huv.symm⟩
  have hcyc : (SimpleGraph.Walk.cons hadj p').IsCycle :=
    { edges_nodup := List.nodup_cons.mpr ⟨hnot_mem, hp'.isTrail.edges_nodup⟩
      ne_nil := by simp
      support_nodup := by simpa using hp'.support_nodup }
  exact hacyc _ hcyc

private theorem reachable_insert_iff {V : Type*} [DecidableEq V]
    {F : Finset (Sym2 V)} {u v : V} (huv : u ≠ v) (x y : V) :
    let G := SimpleGraph.fromEdgeSet (F : Set (Sym2 V))
    let G' := SimpleGraph.fromEdgeSet ((insert s(u, v) F : Finset (Sym2 V)) : Set (Sym2 V))
    G'.Reachable x y ↔
      G.Reachable x y ∨
        (G.Reachable x u ∧ G.Reachable v y) ∨
        (G.Reachable x v ∧ G.Reachable u y) := by
  intro G G'
  have hle : G ≤ G' := fromEdgeSet_le_of_subset (subset_insert _ _)
  have hlift : ∀ {a b : V}, G.Reachable a b → G'.Reachable a b := fun h => h.mono hle
  have huv' : G'.Adj u v := ⟨mem_insert_self _ _, huv⟩
  constructor
  · rintro ⟨w⟩
    induction w with
    | nil => exact Or.inl .rfl
    | @cons a b c hadj w ih =>
      have hab : s(a, b) ∈ insert s(u, v) F := hadj.1
      rw [mem_insert] at hab
      rcases hab with heq | hF
      · rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rcases ih with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Or.inr (Or.inl ⟨.rfl, h⟩)
          · exact Or.inr (Or.inl ⟨.rfl, h2⟩)
          · exact Or.inl h2
        · rcases ih with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Or.inr (Or.inr ⟨.rfl, h⟩)
          · exact Or.inl h2
          · exact Or.inr (Or.inr ⟨.rfl, h2⟩)
      · have hadjG : G.Reachable a b := SimpleGraph.Adj.reachable (G := G) ⟨hF, hadj.2⟩
        rcases ih with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl (hadjG.trans h)
        · exact Or.inr (Or.inl ⟨hadjG.trans h1, h2⟩)
        · exact Or.inr (Or.inr ⟨hadjG.trans h1, h2⟩)
  · rintro (h | ⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact hlift h
    · exact (hlift h1).trans (huv'.reachable.trans (hlift h2))
    · exact (hlift h1).trans (huv'.symm.reachable.trans (hlift h2))

private theorem card_connectedComponent_insert {V : Type*} [Fintype V] [DecidableEq V]
    {F : Finset (Sym2 V)} {u v : V} (huv : u ≠ v)
    (hnr : ¬ (SimpleGraph.fromEdgeSet (F : Set (Sym2 V))).Reachable u v) :
    Nat.card (SimpleGraph.fromEdgeSet ((insert s(u, v) F : Finset (Sym2 V)) : Set (Sym2 V))).ConnectedComponent + 1 =
      Nat.card (SimpleGraph.fromEdgeSet (F : Set (Sym2 V))).ConnectedComponent := by
  classical
  let G := SimpleGraph.fromEdgeSet (F : Set (Sym2 V))
  let G' := SimpleGraph.fromEdgeSet ((insert s(u, v) F : Finset (Sym2 V)) : Set (Sym2 V))
  let _ : Fintype G.ConnectedComponent := Fintype.ofSurjective G.connectedComponentMk fun c => c.exists_rep
  let _ : Fintype G'.ConnectedComponent := Fintype.ofSurjective G'.connectedComponentMk fun c => c.exists_rep
  change Nat.card G'.ConnectedComponent + 1 = Nat.card G.ConnectedComponent
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  have hle : G ≤ G' := fromEdgeSet_le_of_subset (subset_insert _ _)
  let φ : {c : G.ConnectedComponent // c ≠ G.connectedComponentMk v} → G'.ConnectedComponent :=
    fun c => c.1.map (SimpleGraph.Hom.ofLE hle)
  have hbij : Function.Bijective φ := by
    constructor
    · rintro ⟨c₁, hc₁⟩ ⟨c₂, hc₂⟩ heq
      obtain ⟨x, rfl⟩ := c₁.exists_rep
      obtain ⟨y, rfl⟩ := c₂.exists_rep
      have hreach' : G'.Reachable x y := SimpleGraph.ConnectedComponent.exact heq
      rcases (reachable_insert_iff huv x y).mp hreach' with hxy | ⟨_, hvy⟩ | ⟨hxv, _⟩
      · exact Subtype.ext (SimpleGraph.ConnectedComponent.sound hxy)
      · exact absurd (SimpleGraph.ConnectedComponent.sound hvy.symm) hc₂
      · exact absurd (SimpleGraph.ConnectedComponent.sound hxv) hc₁
    · intro c'
      obtain ⟨x, rfl⟩ := c'.exists_rep
      by_cases hxv : G.connectedComponentMk x = G.connectedComponentMk v
      · have hne : G.connectedComponentMk u ≠ G.connectedComponentMk v := fun h =>
          hnr (SimpleGraph.ConnectedComponent.exact h)
        refine ⟨⟨G.connectedComponentMk u, hne⟩, ?_⟩
        have hrxv : G.Reachable x v := SimpleGraph.ConnectedComponent.exact hxv
        have huv' : G'.Reachable u v := SimpleGraph.Adj.reachable (G := G') ⟨mem_insert_self _ _, huv⟩
        exact SimpleGraph.ConnectedComponent.sound (huv'.trans (hrxv.symm.mono hle))
      · exact ⟨⟨G.connectedComponentMk x, hxv⟩, rfl⟩
  have hcard_eq : Fintype.card {c : G.ConnectedComponent // ¬ c = G.connectedComponentMk v} =
      Fintype.card G'.ConnectedComponent := Fintype.card_of_bijective hbij
  have hcard_sub := Fintype.card_subtype_compl (fun c : G.ConnectedComponent => c = G.connectedComponentMk v)
  have hcard_one : Fintype.card {c : G.ConnectedComponent // c = G.connectedComponentMk v} = 1 :=
    Fintype.card_unique
  have hpos : 0 < Fintype.card G.ConnectedComponent :=
    Fintype.card_pos_iff.mpr ⟨G.connectedComponentMk v⟩
  omega

private theorem card_connectedComponent_add_card_eq {V : Type*} [Fintype V] [DecidableEq V]
    (F : Finset (Sym2 V)) (hF : ∀ e ∈ F, ¬ e.IsDiag)
    (hacyc : (SimpleGraph.fromEdgeSet (F : Set (Sym2 V))).IsAcyclic) :
    Nat.card (SimpleGraph.fromEdgeSet (F : Set (Sym2 V))).ConnectedComponent + F.card =
      Fintype.card V := by
  classical
  induction F using Finset.induction_on with
  | empty =>
    let G := SimpleGraph.fromEdgeSet ((∅ : Finset (Sym2 V)) : Set (Sym2 V))
    let _ : Fintype G.ConnectedComponent := Fintype.ofSurjective G.connectedComponentMk fun c => c.exists_rep
    change Nat.card G.ConnectedComponent + (∅ : Finset (Sym2 V)).card = Fintype.card V
    rw [Nat.card_eq_fintype_card]
    have hbij : Function.Bijective G.connectedComponentMk := by
      refine ⟨fun u v h => ?_, fun c => c.exists_rep⟩
      have hr : G.Reachable u v := SimpleGraph.ConnectedComponent.exact h
      rcases hr with ⟨w⟩
      cases w with
      | nil => rfl
      | cons hadj _ => exact absurd hadj.1 (by simp)
    rw [Fintype.card_of_bijective hbij, card_empty, add_zero]
  | @insert e F hnot ih =>
    induction e using Sym2.ind with
    | _ u v =>
      have huv : u ≠ v := Sym2.mk_isDiag_iff.not.mp (hF s(u, v) (mem_insert_self _ _))
      have hF' : ∀ a ∈ F, ¬ a.IsDiag := fun a ha => hF a (mem_insert_of_mem ha)
      have hacycF : (SimpleGraph.fromEdgeSet (F : Set (Sym2 V))).IsAcyclic :=
        isAcyclic_of_subset (subset_insert _ _) hacyc
      have hnr : ¬ (SimpleGraph.fromEdgeSet (F : Set (Sym2 V))).Reachable u v :=
        not_reachable_of_isAcyclic_insert huv hnot hacyc
      have hstep := card_connectedComponent_insert huv hnr
      have hih := ih hF' hacycF
      rw [card_insert_of_notMem hnot]
      omega

private theorem forest_exists_edge_not_reachable {V : Type*} [Fintype V] [DecidableEq V]
    {F₁ F₂ : Finset (Sym2 V)}
    (hF₁ : ∀ e ∈ F₁, ¬ e.IsDiag) (hF₂ : ∀ e ∈ F₂, ¬ e.IsDiag)
    (ha₁ : (SimpleGraph.fromEdgeSet (F₁ : Set (Sym2 V))).IsAcyclic)
    (ha₂ : (SimpleGraph.fromEdgeSet (F₂ : Set (Sym2 V))).IsAcyclic)
    (hlt : F₁.card < F₂.card) :
    ∃ u v : V, s(u, v) ∈ F₂ ∧ u ≠ v ∧
      ¬ (SimpleGraph.fromEdgeSet (F₁ : Set (Sym2 V))).Reachable u v := by
  classical
  let G₁ := SimpleGraph.fromEdgeSet (F₁ : Set (Sym2 V))
  let G₂ := SimpleGraph.fromEdgeSet (F₂ : Set (Sym2 V))
  let _ : Fintype G₁.ConnectedComponent := Fintype.ofSurjective G₁.connectedComponentMk fun c => c.exists_rep
  let _ : Fintype G₂.ConnectedComponent := Fintype.ofSurjective G₂.connectedComponentMk fun c => c.exists_rep
  by_contra h
  push Not at h
  have hreach_imp : ∀ x y : V, G₂.Reachable x y → G₁.Reachable x y := by
    intro x y ⟨w⟩
    induction w with
    | nil => exact .rfl
    | @cons a b c hadj _ ih =>
      exact (h a b hadj.1 hadj.2).trans ih
  let ψ : G₂.ConnectedComponent → G₁.ConnectedComponent :=
    Quot.lift G₁.connectedComponentMk fun a b hr =>
      SimpleGraph.ConnectedComponent.sound (hreach_imp a b hr)
  have hsurj : Function.Surjective ψ := fun c => by
    obtain ⟨x, rfl⟩ := c.exists_rep
    exact ⟨G₂.connectedComponentMk x, rfl⟩
  have hle : Fintype.card G₁.ConnectedComponent ≤ Fintype.card G₂.ConnectedComponent :=
    Fintype.card_le_of_surjective ψ hsurj
  have hc₁ : Fintype.card G₁.ConnectedComponent + F₁.card = Fintype.card V := by
    simpa [G₁, Nat.card_eq_fintype_card] using card_connectedComponent_add_card_eq F₁ hF₁ ha₁
  have hc₂ : Fintype.card G₂.ConnectedComponent + F₂.card = Fintype.card V := by
    simpa [G₂, Nat.card_eq_fintype_card] using card_connectedComponent_add_card_eq F₂ hF₂ ha₂
  omega

private theorem walk_lift_erase {V : Type*} [DecidableEq V]
    {T : Finset (Sym2 V)} {f : Sym2 V} {x y : V}
    (w : (SimpleGraph.fromEdgeSet (T : Set (Sym2 V))).Walk x y) (hf : f ∉ w.edges) :
    (SimpleGraph.fromEdgeSet ((T.erase f : Finset (Sym2 V)) : Set (Sym2 V))).Reachable x y := by
  induction w with
  | nil => exact .rfl
  | @cons a b c hadj w ih =>
    simp only [SimpleGraph.Walk.edges_cons, List.mem_cons, not_or] at hf
    have hmem : s(a, b) ∈ T.erase f := mem_erase.mpr ⟨Ne.symm hf.1, hadj.1⟩
    have hadj' : (SimpleGraph.fromEdgeSet ((T.erase f : Finset (Sym2 V)) : Set (Sym2 V))).Adj a b :=
      ⟨hmem, hadj.2⟩
    exact hadj'.reachable.trans (ih hf.2)

private theorem walk_split_at_edge {V : Type*} [DecidableEq V]
    {T : Finset (Sym2 V)} {f : Sym2 V} {x y : V}
    (w : (SimpleGraph.fromEdgeSet (T : Set (Sym2 V))).Walk x y)
    (hnd : w.edges.Nodup) (hf : f ∈ w.edges) :
    ∃ a b : V, f = s(a, b) ∧
      (SimpleGraph.fromEdgeSet ((T.erase f : Finset (Sym2 V)) : Set (Sym2 V))).Reachable x a ∧
      (SimpleGraph.fromEdgeSet ((T.erase f : Finset (Sym2 V)) : Set (Sym2 V))).Reachable b y := by
  induction w with
  | nil => simp at hf
  | @cons u z y hadj w ih =>
    simp only [SimpleGraph.Walk.edges_cons, List.nodup_cons, List.mem_cons] at hnd hf
    rcases hf with rfl | hf'
    · exact ⟨u, z, rfl, .rfl, walk_lift_erase w hnd.1⟩
    · have hne : s(u, z) ≠ f := fun heq => hnd.1 (heq ▸ hf')
      obtain ⟨a, b, rfl, hza, hby⟩ := ih hnd.2 hf'
      have hadj' : (SimpleGraph.fromEdgeSet ((T.erase s(a, b) : Finset (Sym2 V)) : Set (Sym2 V))).Adj u z :=
        ⟨mem_erase.mpr ⟨hne, hadj.1⟩, hadj.2⟩
      exact ⟨a, b, rfl, hadj'.reachable.trans hza, hby⟩

private theorem isSpanningTree_exchange {V : Type*} [Fintype V] [DecidableEq V]
    {E T : Finset (Sym2 V)} {u v : V} {f : Sym2 V}
    (hE : ∀ e' ∈ E, ¬ e'.IsDiag)
    (hT : IsSpanningTree E T)
    (heE : s(u, v) ∈ E) (he_not : s(u, v) ∉ T)
    (p : (SimpleGraph.fromEdgeSet (T : Set (Sym2 V))).Walk u v)
    (hp : p.edges.Nodup) (hf : f ∈ p.edges) :
    IsSpanningTree E (insert s(u, v) (T.erase f)) := by
  have hfT : f ∈ T := by
    have hmem := SimpleGraph.Walk.edges_subset_edgeSet p hf
    rw [SimpleGraph.edgeSet_fromEdgeSet] at hmem
    exact hmem.1
  let T' := insert s(u, v) (T.erase f)
  have hT'_sub : T' ⊆ E := by
    intro a ha
    rw [mem_insert] at ha
    rcases ha with rfl | ha'
    · exact heE
    · exact hT.1 (mem_of_mem_erase ha')
  have huv : u ≠ v := Sym2.mk_isDiag_iff.not.mp (hE s(u, v) heE)
  obtain ⟨a, b, rfl, hua, hbv⟩ := walk_split_at_edge p hp hf
  let G := SimpleGraph.fromEdgeSet (T : Set (Sym2 V))
  let G_er := SimpleGraph.fromEdgeSet ((T.erase s(a, b) : Finset (Sym2 V)) : Set (Sym2 V))
  let G' := SimpleGraph.fromEdgeSet (T' : Set (Sym2 V))
  have hle_er : G_er ≤ G' := fromEdgeSet_le_of_subset (subset_insert _ _)
  have hab' : G'.Reachable a b := by
    have hau : G'.Reachable a u := hua.symm.mono hle_er
    have huv' : G'.Reachable u v := SimpleGraph.Adj.reachable (G := G') ⟨mem_insert_self _ _, huv⟩
    have hvb : G'.Reachable v b := hbv.symm.mono hle_er
    exact hau.trans (huv'.trans hvb)
  have hreach_G' : ∀ x y : V, G.Reachable x y → G'.Reachable x y := by
    intro x y ⟨w⟩
    induction w with
    | nil => exact .rfl
    | @cons x₁ x₂ x₃ hadj _ ih =>
      by_cases hEq : s(x₁, x₂) = s(a, b)
      · rcases Sym2.eq_iff.mp hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hab'.trans ih
        · exact hab'.symm.trans ih
      · have hadj' : G'.Adj x₁ x₂ :=
          ⟨mem_insert_of_mem (mem_erase.mpr ⟨hEq, hadj.1⟩), hadj.2⟩
        exact hadj'.reachable.trans ih
  have hconn' : G'.Connected :=
    { preconnected := fun x y => hreach_G' x y (hT.2.1.preconnected x y)
      nonempty := hT.2.1.nonempty }
  have hcard_T : T.card = Fintype.card V - 1 := isSpanningTree_card hE hT
  have hcard_T' : T'.card = Fintype.card V - 1 := by
    have he_not_er : s(u, v) ∉ T.erase s(a, b) := fun h => he_not (mem_of_mem_erase h)
    rw [card_insert_of_notMem he_not_er, card_erase_of_mem hfT]
    have hpos : 1 ≤ T.card := card_pos.mpr ⟨s(a, b), hfT⟩
    omega
  have hedge' : G'.edgeFinset = T' := by
    ext e'
    simp only [G', SimpleGraph.mem_edgeFinset, SimpleGraph.edgeSet_fromEdgeSet, Set.mem_sdiff,
      mem_coe, Sym2.diagSet, Set.mem_ofPred_eq]
    exact ⟨fun h => h.1, fun h => ⟨h, hE e' (hT'_sub h)⟩⟩
  refine ⟨hT'_sub, SimpleGraph.isTree_iff_connected_and_card.mpr ⟨hconn', ?_⟩⟩
  rw [Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card, hedge', Nat.card_eq_fintype_card]
  have hVpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr hT.2.1.nonempty
  omega

/-! ### Greedy simultaneous maximizer -/

/-- For any loopless graph `(V, E)` with at least one spanning tree and any ordering `L` of `E`,
there exists a spanning tree `T* ∈ spanningTrees E` that simultaneously maximizes
`|(T ∩ prefix_j)|` over all spanning trees `T` and all prefixes `prefix_j = (L.take j).toFinset`. -/
theorem exists_simultaneous_max_spanningTree {V : Type*} [Fintype V] [DecidableEq V]
    {E : Finset (Sym2 V)} (hE : ∀ e ∈ E, ¬ e.IsDiag) (hΩ : (spanningTrees E).Nonempty)
    (L : List (Sym2 V)) (hL_nd : L.Nodup) (hL_mem : ∀ e, e ∈ L ↔ e ∈ E) :
    ∃ T_star ∈ spanningTrees E, ∀ (j : ℕ) (T : Finset (Sym2 V)), T ∈ spanningTrees E →
      (T ∩ (L.take j).toFinset).card ≤ (T_star ∩ (L.take j).toFinset).card := by
  classical
  let wt : Finset (Sym2 V) → ℕ :=
    fun T => ∑ i : Fin L.length, if L[i] ∈ T then 2 ^ (L.length - 1 - i.1) else 0
  obtain ⟨T_star, hT_star, hmax⟩ := exists_max_image (spanningTrees E) wt hΩ
  refine ⟨T_star, hT_star, fun j T hT => ?_⟩
  by_contra hlt
  push Not at hlt
  let P := (L.take j).toFinset
  let F₁ := T_star ∩ P
  let F₂ := T ∩ P
  have hT_star_tree : IsSpanningTree E T_star := (mem_filter.mp hT_star).2
  have hT_tree : IsSpanningTree E T := (mem_filter.mp hT).2
  have hF₁_nd : ∀ e ∈ F₁, ¬ e.IsDiag := fun e he => hE e (hT_star_tree.1 (mem_inter.mp he).1)
  have hF₂_nd : ∀ e ∈ F₂, ¬ e.IsDiag := fun e he => hE e (hT_tree.1 (mem_inter.mp he).1)
  have ha₁ : (SimpleGraph.fromEdgeSet (F₁ : Set (Sym2 V))).IsAcyclic :=
    isAcyclic_of_subset inter_subset_left hT_star_tree.2.2
  have ha₂ : (SimpleGraph.fromEdgeSet (F₂ : Set (Sym2 V))).IsAcyclic :=
    isAcyclic_of_subset inter_subset_left hT_tree.2.2
  obtain ⟨u, v, heF₂, huv, hnr⟩ := forest_exists_edge_not_reachable hF₁_nd hF₂_nd ha₁ ha₂ hlt
  have heT : s(u, v) ∈ T := (mem_inter.mp heF₂).1
  have heP : s(u, v) ∈ P := (mem_inter.mp heF₂).2
  have heE : s(u, v) ∈ E := hT_tree.1 heT
  have he_not_Tstar : s(u, v) ∉ T_star := by
    intro hmem
    have hF₁_mem : s(u, v) ∈ F₁ := mem_inter.mpr ⟨hmem, heP⟩
    have hadj : (SimpleGraph.fromEdgeSet (F₁ : Set (Sym2 V))).Adj u v := ⟨hF₁_mem, huv⟩
    exact hnr hadj.reachable
  obtain ⟨p, hp⟩ := hT_star_tree.2.1.exists_isPath u v
  have hex_f : ∃ f ∈ p.edges, f ∉ F₁ := by
    by_contra hall
    push Not at hall
    have hlift : ∀ {a b : V} (w : (SimpleGraph.fromEdgeSet (T_star : Set (Sym2 V))).Walk a b),
        (∀ f ∈ w.edges, f ∈ F₁) → (SimpleGraph.fromEdgeSet (F₁ : Set (Sym2 V))).Reachable a b := by
      intro a b w hw
      induction w with
      | nil => exact .rfl
      | @cons x y z hadj w ih =>
        have h1 : s(x, y) ∈ F₁ := hw s(x, y) (by simp)
        have h2 : ∀ f ∈ w.edges, f ∈ F₁ := fun f hf => hw f (by simp [hf])
        have hadj' : (SimpleGraph.fromEdgeSet (F₁ : Set (Sym2 V))).Adj x y := ⟨h1, hadj.2⟩
        exact hadj'.reachable.trans (ih h2)
    exact hnr (hlift p hall)
  obtain ⟨f, hf_edges, hf_not_F₁⟩ := hex_f
  have hf_Tstar : f ∈ T_star := by
    have hmem := SimpleGraph.Walk.edges_subset_edgeSet p hf_edges
    rw [SimpleGraph.edgeSet_fromEdgeSet] at hmem
    exact hmem.1
  have hf_not_P : f ∉ P := fun hmem => hf_not_F₁ (mem_inter.mpr ⟨hf_Tstar, hmem⟩)
  let T' := insert s(u, v) (T_star.erase f)
  have hT'_tree : IsSpanningTree E T' :=
    isSpanningTree_exchange hE hT_star_tree heE he_not_Tstar p hp.isTrail.edges_nodup hf_edges
  have hT'_mem : T' ∈ spanningTrees E := mem_filter.mpr ⟨mem_powerset.mpr hT'_tree.1, hT'_tree⟩
  -- Find the indices of `s(u, v)` and `f` in `L`.
  obtain ⟨i_e, hi_e⟩ := List.mem_iff_get.mp ((hL_mem s(u, v)).mpr heE)
  obtain ⟨i_f, hi_f⟩ := List.mem_iff_get.mp ((hL_mem f).mpr (hT_star_tree.1 hf_Tstar))
  have hi_e_lt : i_e.1 < j := by
    have htake : s(u, v) ∈ L.take j := List.mem_toFinset.mp heP
    obtain ⟨k, hk⟩ := List.mem_iff_get.mp htake
    have hk_lt : k.1 < j := lt_of_lt_of_le k.2 (List.length_take_le j L)
    have hk_lt_L : k.1 < L.length := lt_of_lt_of_le k.2 (List.length_take_le' _ _)
    have hget : L[k.1]'hk_lt_L = L[i_e.1] := by
      have h1 : (L.take j).get k = L[k.1]'hk_lt_L := List.getElem_take
      rw [← h1, hk, ← hi_e]; rfl
    have heq : k.1 = i_e.1 := (List.Nodup.getElem_inj_iff hL_nd).mp hget
    omega
  have hi_f_ge : j ≤ i_f.1 := by
    by_contra hlt_f
    push Not at hlt_f
    apply hf_not_P
    rw [List.mem_toFinset]
    have hlt_take : i_f.1 < (L.take j).length := by
      rw [List.length_take]
      exact lt_min hlt_f i_f.2
    have hmem_take : (L.take j)[i_f.1]'hlt_take ∈ L.take j := List.getElem_mem hlt_take
    rw [List.getElem_take] at hmem_take
    have : L[i_f.1] = f := hi_f
    rwa [this] at hmem_take
  have hi_lt : i_e.1 < i_f.1 := lt_of_lt_of_le hi_e_lt hi_f_ge
  have hi_ne : i_e ≠ i_f := fun h => by subst h; exact lt_irrefl _ hi_lt
  -- Compare `wt T'` and `wt T_star`.
  have hwt_eq : wt T' + 2 ^ (L.length - 1 - i_f.1) = wt T_star + 2 ^ (L.length - 1 - i_e.1) := by
    have hterm : ∀ i : Fin L.length,
        (if L[i] ∈ T' then 2 ^ (L.length - 1 - i.1) else 0) +
          (if i = i_f then 2 ^ (L.length - 1 - i.1) else 0) =
        (if L[i] ∈ T_star then 2 ^ (L.length - 1 - i.1) else 0) +
          (if i = i_e then 2 ^ (L.length - 1 - i.1) else 0) := by
      intro i
      by_cases h1 : i = i_e
      · subst h1
        have hLi : L[i.1] = s(u, v) := hi_e
        have hmem' : L[i.1] ∈ T' := by rw [hLi]; exact mem_insert_self _ _
        have hnot' : L[i.1] ∉ T_star := by rw [hLi]; exact he_not_Tstar
        simp [hmem', hnot', hi_ne]
      · by_cases h2 : i = i_f
        · subst h2
          have hLi : L[i.1] = f := hi_f
          have hne_ef : f ≠ s(u, v) := fun heq => he_not_Tstar (heq ▸ hf_Tstar)
          have hnot' : L[i.1] ∉ T' := by
            rw [hLi]
            simp [T', hne_ef]
          have hmem' : L[i.1] ∈ T_star := by rw [hLi]; exact hf_Tstar
          simp [hnot', hmem', Ne.symm hi_ne]
        · have hne_e : L[i.1] ≠ s(u, v) := by
            intro heq
            have : L[i.1] = L[i_e.1] := heq.trans hi_e.symm
            exact h1 (Fin.ext ((List.Nodup.getElem_inj_iff hL_nd).mp this))
          have hne_f : L[i.1] ≠ f := by
            intro heq
            have : L[i.1] = L[i_f.1] := heq.trans hi_f.symm
            exact h2 (Fin.ext ((List.Nodup.getElem_inj_iff hL_nd).mp this))
          have hiff : L[i.1] ∈ T' ↔ L[i.1] ∈ T_star := by
            simp [T', hne_e, hne_f]
          simp [h1, h2, hiff]
    have hsum := sum_congr rfl fun i (_ : i ∈ univ) => hterm i
    simp only [sum_add_distrib, sum_ite_eq', mem_univ, ↓reduceIte] at hsum
    exact hsum
  have hpow_lt : 2 ^ (L.length - 1 - i_f.1) < 2 ^ (L.length - 1 - i_e.1) :=
    Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hle_max := hmax T' hT'_mem
  omega

end MetricTSP
