module

public import MetricTSP.Basic.Polytopes
public import MetricTSP.Basic.SpanningTrees

import MetricTSP.Prelim.Polyhedral
import MetricTSP.Cited.StronglyRayleigh
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Spanning forests, contraction factorization, and exchange (`[AGMOS10, Lemma 7.2]`)

This file proves the graph-theoretic core of `[AGMOS10, Section 7]` (Lemma 7.2, p. 17) without
requiring an external matroid or multigraph library:

* `forest_card_add_components`: for any loopless acyclic edge set `F` on a finite vertex set `V`,
  `|F| + #comp(F) = |V|`.
* `exists_maxForest`: every loopless edge set `Q` contains an acyclic subset `F₀ ⊆ Q` with the
  same connected components as `Q` (hence `|F₀| = |V| - #comp(Q)`).
* `sum_le_rank_of_inSpanningTreePolytope`: for `z` in `InSpanningTreePolytope E z` and `Q ⊆ E`,
  `z(Q) ≤ |V| - #comp(Q)`.
* `agmos_lemma_7_2_card_le`: for any spanning tree `T ∈ spanningTrees E`, `|T ∩ Q| ≤ r` where
  `r = |V| - #comp(Q)`.
* `agmos_lemma_7_2_factor`: the maximal-intersection trees `T_= = {T ∈ spanningTrees E | |T ∩ Q| = r}`
  biject with `maxForests Q × quotTrees E Q` via `(F, H) ↦ F ∪ H`, every `H ∈ quotTrees E Q` has
  `|H| = |V| - 1 - r`, and `treeWeight w (F ∪ H) = treeWeight w F * treeWeight w H`.
* `agmos_lemma_7_2_exchange`: for any `T ∈ spanningTrees E` with `|T ∩ Q| < r`, there exist
  `f ∈ Q \ T` and `e ∈ T \ Q` such that `insert f (T.erase e) ∈ spanningTrees E`.
-/

@[expose] public section

namespace MetricTSP

open Finset

/-- The simple graph on `V` formed by a finite edge set `F : Finset (Sym2 V)`. -/
def graphOf {V : Type*} (F : Finset (Sym2 V)) : SimpleGraph V :=
  SimpleGraph.fromEdgeSet (F : Set (Sym2 V))

lemma graphOf_adj_iff {V : Type*} {F : Finset (Sym2 V)} {u v : V} :
    (graphOf F).Adj u v ↔ s(u, v) ∈ F ∧ u ≠ v := by
  simp [graphOf, SimpleGraph.fromEdgeSet_adj]

lemma graphOf_mono {V : Type*} {F₁ F₂ : Finset (Sym2 V)} (h : F₁ ⊆ F₂) :
    graphOf F₁ ≤ graphOf F₂ :=
  SimpleGraph.fromEdgeSet_mono (Finset.coe_subset.mpr h)

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [DecidableEq V] in
open Classical in
lemma graphOf_edgeFinset {F : Finset (Sym2 V)} (hF : ∀ e ∈ F, ¬ e.IsDiag) :
    (graphOf F).edgeFinset = F := by
  rw [Finset.ext_iff]
  intro e
  rw [SimpleGraph.mem_edgeFinset, graphOf, SimpleGraph.edgeSet_fromEdgeSet, Set.mem_sdiff,
    mem_coe, Sym2.diagSet, Set.mem_ofPred_eq]
  exact ⟨fun h => h.1, fun h => ⟨h, hF e h⟩⟩

open Classical in
/-- Number of connected components of `graphOf F`. -/
noncomputable def numComponents (F : Finset (Sym2 V)) : ℕ :=
  letI : Fintype (graphOf F).ConnectedComponent :=
    Fintype.ofSurjective (graphOf F).connectedComponentMk fun c => c.exists_rep
  Fintype.card (graphOf F).ConnectedComponent

omit [DecidableEq V] in
lemma numComponents_eq_natCard (F : Finset (Sym2 V)) :
    numComponents F = Nat.card (graphOf F).ConnectedComponent := by
  classical
  unfold numComponents
  let _ : Fintype (graphOf F).ConnectedComponent :=
    Fintype.ofSurjective (graphOf F).connectedComponentMk fun c => c.exists_rep
  exact (Nat.card_eq_fintype_card).symm

omit [DecidableEq V] in
/-- Number of components of `graphOf ∅` is `|V|`. -/
lemma numComponents_empty : numComponents (∅ : Finset (Sym2 V)) = Fintype.card V := by
  classical
  rw [numComponents_eq_natCard, ← Nat.card_eq_fintype_card]
  have hbij : Function.Bijective (graphOf (∅ : Finset (Sym2 V))).connectedComponentMk := by
    refine ⟨?_, fun c => c.exists_rep⟩
    intro u v h
    have hreach : (graphOf (∅ : Finset (Sym2 V))).Reachable u v :=
      SimpleGraph.ConnectedComponent.exact h
    obtain ⟨w⟩ := hreach
    cases w with
    | nil => rfl
    | cons hadj _ =>
      exfalso
      exact (graphOf_adj_iff.mp hadj).1 |> notMem_empty _
  exact (Nat.card_congr (Equiv.ofBijective _ hbij)).symm

omit [DecidableEq V] in
/-- If `graphOf F₁ ≤ graphOf F₂`, then `numComponents F₂ ≤ numComponents F₁`, with equality iff
their reachability relations coincide. -/
lemma numComponents_le_of_le {F₁ F₂ : Finset (Sym2 V)} (h : F₁ ⊆ F₂) :
    numComponents F₂ ≤ numComponents F₁ := by
  classical
  rw [numComponents_eq_natCard, numComponents_eq_natCard]
  let _ : Fintype (graphOf F₁).ConnectedComponent :=
    Fintype.ofSurjective (graphOf F₁).connectedComponentMk fun c => c.exists_rep
  let _ : Fintype (graphOf F₂).ConnectedComponent :=
    Fintype.ofSurjective (graphOf F₂).connectedComponentMk fun c => c.exists_rep
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  have hsurj : Function.Surjective (SimpleGraph.ConnectedComponent.map (SimpleGraph.Hom.ofLE (graphOf_mono h))) := by
    intro c
    obtain ⟨v, rfl⟩ := c.exists_rep
    exact ⟨(graphOf F₁).connectedComponentMk v, rfl⟩
  exact Fintype.card_le_of_surjective _ hsurj

omit [DecidableEq V] in
lemma reachable_iff_of_numComponents_eq {F₁ F₂ : Finset (Sym2 V)} (h : F₁ ⊆ F₂)
    (heq : numComponents F₁ = numComponents F₂) (u v : V) :
    (graphOf F₁).Reachable u v ↔ (graphOf F₂).Reachable u v := by
  classical
  let _ : Fintype (graphOf F₁).ConnectedComponent :=
    Fintype.ofSurjective (graphOf F₁).connectedComponentMk fun c => c.exists_rep
  let _ : Fintype (graphOf F₂).ConnectedComponent :=
    Fintype.ofSurjective (graphOf F₂).connectedComponentMk fun c => c.exists_rep
  let φ := SimpleGraph.ConnectedComponent.map (SimpleGraph.Hom.ofLE (graphOf_mono h))
  have hsurj : Function.Surjective φ := fun c => by
    obtain ⟨v, rfl⟩ := c.exists_rep
    exact ⟨(graphOf F₁).connectedComponentMk v, rfl⟩
  have hcard : Fintype.card (graphOf F₁).ConnectedComponent =
      Fintype.card (graphOf F₂).ConnectedComponent := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
      ← numComponents_eq_natCard, ← numComponents_eq_natCard]
    exact heq
  have hinj : Function.Injective φ :=
    (Fintype.bijective_iff_surjective_and_card φ).mpr ⟨hsurj, hcard⟩ |>.1
  constructor
  · exact SimpleGraph.Reachable.mono (graphOf_mono h)
  · intro hr
    have hmk : φ ((graphOf F₁).connectedComponentMk u) = φ ((graphOf F₁).connectedComponentMk v) :=
      SimpleGraph.ConnectedComponent.sound hr
    exact SimpleGraph.ConnectedComponent.exact (hinj hmk)

omit [Fintype V] in
/-- Adding an edge `s(u, v)` between two vertices in different components of `graphOf F` reduces
`numComponents` by `1` and preserves acyclicity. -/
private lemma reachable_insert_iff {F : Finset (Sym2 V)} {u v a b : V} (huv : u ≠ v) :
    (graphOf (insert s(u, v) F)).Reachable a b ↔
      (graphOf F).Reachable a b ∨
      ((graphOf F).Reachable a u ∧ (graphOf F).Reachable v b) ∨
      ((graphOf F).Reachable a v ∧ (graphOf F).Reachable u b) := by
  constructor
  · rintro ⟨w⟩
    induction w with
    | nil => left; exact SimpleGraph.Reachable.refl _
    | @cons x y z hxy _ ih =>
      rcases graphOf_adj_iff.mp hxy with ⟨hmem, hne⟩
      rcases mem_insert.mp hmem with heq | hF
      · rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rcases ih with h1 | ⟨_, h2⟩ | ⟨_, h2⟩
          · right; left; exact ⟨SimpleGraph.Reachable.refl _, h1⟩
          · right; left; exact ⟨SimpleGraph.Reachable.refl _, h2⟩
          · left; exact h2
        · rcases ih with h1 | ⟨_, h2⟩ | ⟨_, h2⟩
          · right; right; exact ⟨SimpleGraph.Reachable.refl _, h1⟩
          · left; exact h2
          · right; right; exact ⟨SimpleGraph.Reachable.refl _, h2⟩
      · have hadj : (graphOf F).Adj x y := graphOf_adj_iff.mpr ⟨hF, hne⟩
        rcases ih with h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · left; exact hadj.reachable.trans h1
        · right; left; exact ⟨hadj.reachable.trans h1, h2⟩
        · right; right; exact ⟨hadj.reachable.trans h1, h2⟩
  · have hmono : graphOf F ≤ graphOf (insert s(u, v) F) := graphOf_mono (subset_insert _ _)
    have hadj_uv : (graphOf (insert s(u, v) F)).Adj u v :=
      graphOf_adj_iff.mpr ⟨mem_insert_self _ _, huv⟩
    rintro (h | ⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact h.mono hmono
    · exact ((h1.mono hmono).trans hadj_uv.reachable).trans (h2.mono hmono)
    · exact ((h1.mono hmono).trans hadj_uv.symm.reachable).trans (h2.mono hmono)

private lemma numComponents_insert_of_not_reachable {F : Finset (Sym2 V)} {u v : V}
    (huv : u ≠ v) (hnr : ¬ (graphOf F).Reachable u v) :
    numComponents (insert s(u, v) F) + 1 = numComponents F := by
  classical
  let _ : Fintype (graphOf F).ConnectedComponent :=
    Fintype.ofSurjective (graphOf F).connectedComponentMk fun c => c.exists_rep
  let _ : Fintype (graphOf (insert s(u, v) F)).ConnectedComponent :=
    Fintype.ofSurjective (graphOf (insert s(u, v) F)).connectedComponentMk fun c => c.exists_rep
  rw [numComponents_eq_natCard, numComponents_eq_natCard,
    Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  let cu := (graphOf F).connectedComponentMk u
  let cv := (graphOf F).connectedComponentMk v
  have hcne : cu ≠ cv := fun h => hnr (SimpleGraph.ConnectedComponent.exact h)
  let φ : (graphOf F).ConnectedComponent → (graphOf (insert s(u, v) F)).ConnectedComponent :=
    SimpleGraph.ConnectedComponent.map (SimpleGraph.Hom.ofLE (graphOf_mono (subset_insert _ _)))
  -- Restrict `φ` to `{c | c ≠ cv}`; it is a bijection onto components of `insert s(u, v) F`.
  let S : Finset (graphOf F).ConnectedComponent := univ.erase cv
  have hS_card : S.card + 1 = Fintype.card (graphOf F).ConnectedComponent := by
    rw [card_erase_of_mem (mem_univ cv), card_univ]
    have : 0 < Fintype.card (graphOf F).ConnectedComponent := Fintype.card_pos_iff.mpr ⟨cv⟩
    omega
  rw [← hS_card]
  congr 1
  symm
  refine Finset.card_bij (fun c _ => φ c) (fun _ _ => mem_univ _) ?_ ?_
  · intro c₁ hc₁ c₂ hc₂ hφ
    obtain ⟨a, rfl⟩ := c₁.exists_rep
    obtain ⟨b, rfl⟩ := c₂.exists_rep
    have hreach := (reachable_insert_iff huv).mp (SimpleGraph.ConnectedComponent.exact hφ)
    have ha_ne_v : ¬ (graphOf F).Reachable a v := fun h =>
      (ne_of_mem_erase hc₁) (SimpleGraph.ConnectedComponent.sound h)
    have hb_ne_v : ¬ (graphOf F).Reachable b v := fun h =>
      (ne_of_mem_erase hc₂) (SimpleGraph.ConnectedComponent.sound h)
    rcases hreach with hab | ⟨_, hvb⟩ | ⟨hav, _⟩
    · exact SimpleGraph.ConnectedComponent.sound hab
    · exact absurd hvb.symm hb_ne_v
    · exact absurd hav ha_ne_v
  · intro d _
    obtain ⟨x, rfl⟩ := d.exists_rep
    by_cases hxv : (graphOf F).connectedComponentMk x = cv
    · refine ⟨cu, mem_erase.mpr ⟨hcne, mem_univ _⟩, ?_⟩
      apply SimpleGraph.ConnectedComponent.sound
      have hxrv : (graphOf F).Reachable x v := SimpleGraph.ConnectedComponent.exact hxv
      exact (reachable_insert_iff huv).mpr (Or.inr (Or.inl ⟨SimpleGraph.Reachable.refl _, hxrv.symm⟩))
    · exact ⟨(graphOf F).connectedComponentMk x, mem_erase.mpr ⟨hxv, mem_univ _⟩, rfl⟩

omit [Fintype V] in
/-- Removing an edge `e = s(u, v)` from an acyclic graph disconnects `u` and `v`. -/
private lemma not_reachable_erase_of_isAcyclic {F : Finset (Sym2 V)}
    (hacyc : (graphOf F).IsAcyclic) {u v : V} (he : s(u, v) ∈ F) (huv : u ≠ v) :
    ¬ (graphOf (F.erase s(u, v))).Reachable u v := by
  rintro ⟨w⟩
  let p := w.toPath
  have hmono : graphOf (F.erase s(u, v)) ≤ graphOf F := graphOf_mono (erase_subset _ _)
  let p' : (graphOf F).Walk u v := p.1.map (SimpleGraph.Hom.ofLE hmono)
  have hp'_path : p'.IsPath := p.2.map Function.injective_id
  have hadj_vu : (graphOf F).Adj v u := graphOf_adj_iff.mpr ⟨by rwa [Sym2.eq_swap], huv.symm⟩
  have hnot_mem : s(v, u) ∉ p'.edges := by
    intro hmem
    have hmem_p : s(v, u) ∈ p.1.edges := by
      simpa [p', SimpleGraph.Walk.edges_map] using hmem
    have hadj_erase : (graphOf (F.erase s(u, v))).Adj v u := p.1.adj_of_mem_edges hmem_p
    have hmem_erase : s(v, u) ∈ F.erase s(u, v) := (graphOf_adj_iff.mp hadj_erase).1
    rw [Sym2.eq_swap] at hmem_erase
    exact (mem_erase.mp hmem_erase).1 rfl
  have hcyc : (SimpleGraph.Walk.cons hadj_vu p').IsCycle :=
    (SimpleGraph.Walk.cons_isCycle_iff p' hadj_vu).mpr ⟨hp'_path, hnot_mem⟩
  exact hacyc _ hcyc

omit [Fintype V] [DecidableEq V] in
/-- Splitting a trail (edge-duplicate-free walk) at a dart `d` yields prefix and suffix walks
avoiding `d.edge`. -/
private lemma split_walk_at_dart {G : SimpleGraph V} {a b : V} (w : G.Walk a b)
    (hnodup : w.edges.Nodup) {d : G.Dart} (hd : d ∈ w.darts) :
    ∃ (p : G.Walk a d.fst) (q : G.Walk d.snd b), d.edge ∉ p.edges ∧ d.edge ∉ q.edges := by
  induction w with
  | nil => simp at hd
  | @cons x y z hxy rest ih =>
    simp only [SimpleGraph.Walk.edges_cons, List.nodup_cons] at hnodup
    simp only [SimpleGraph.Walk.darts_cons, List.mem_cons] at hd
    rcases hd with rfl | hrest
    · exact ⟨.nil, rest, by simp, hnodup.1⟩
    · obtain ⟨p, q, hp, hq⟩ := ih hnodup.2 hrest
      have hne : s(x, y) ≠ d.edge := fun h => by
        apply hnodup.1
        rw [h, SimpleGraph.Walk.edges, List.mem_map]
        exact ⟨d, hrest, rfl⟩
      exact ⟨.cons hxy p, q, by simp [Ne.symm hne, hp], hq⟩

omit [Fintype V] in
/-- Adding an edge `s(u, v)` between disconnected vertices of an acyclic graph preserves acyclicity. -/
private lemma isAcyclic_insert_of_not_reachable {F : Finset (Sym2 V)}
    (hacyc : (graphOf F).IsAcyclic) {u v : V}
    (hnr : ¬ (graphOf F).Reachable u v) :
    (graphOf (insert s(u, v) F)).IsAcyclic := by
  intro x c hc
  by_cases hmem : s(u, v) ∈ c.edges
  · have hmem_dart : ∃ d ∈ c.darts, d.edge = s(u, v) := by
      rw [SimpleGraph.Walk.edges, List.mem_map] at hmem
      exact hmem
    obtain ⟨d, hd_mem, hd_edge⟩ := hmem_dart
    obtain ⟨p, q, hp, hq⟩ := split_walk_at_dart c hc.edges_nodup hd_mem
    have hw : s(u, v) ∉ (q.append p).edges := by
      rw [hd_edge] at hp hq
      rw [SimpleGraph.Walk.edges_append, List.mem_append, not_or]
      exact ⟨hq, hp⟩
    have hreach_F : ∀ {a b : V} (r : (graphOf (insert s(u, v) F)).Walk a b),
        s(u, v) ∉ r.edges → (graphOf F).Reachable a b := by
      intro a b r hr
      induction r with
      | nil => exact SimpleGraph.Reachable.refl _
      | @cons a₁ b₁ c₁ hadj rest ih =>
        simp only [SimpleGraph.Walk.edges_cons, List.mem_cons, not_or] at hr
        rcases graphOf_adj_iff.mp hadj with ⟨hmem', hne'⟩
        have hF' : s(a₁, b₁) ∈ F := by
          rcases mem_insert.mp hmem' with heq | hF'
          · exact absurd heq.symm hr.1
          · exact hF'
        exact (graphOf_adj_iff.mpr ⟨hF', hne'⟩).reachable.trans (ih hr.2)
    have hr := hreach_F (q.append p) hw
    rcases Sym2.eq_iff.mp hd_edge with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2] at hr; exact hnr hr.symm
    · rw [h1, h2] at hr; exact hnr hr
  · -- `s(u, v) ∉ c.edges`, so `c` is already a cycle in `graphOf F`.
    have hlift : ∀ {a b : V} (p : (graphOf (insert s(u, v) F)).Walk a b),
        s(u, v) ∉ p.edges →
        ∃ q : (graphOf F).Walk a b, q.map (SimpleGraph.Hom.ofLE (graphOf_mono (subset_insert _ _))) = p := by
      intro a b p hp
      induction p with
      | nil => exact ⟨.nil, rfl⟩
      | @cons a₁ b₁ c₁ hadj rest ih =>
        simp only [SimpleGraph.Walk.edges_cons, List.mem_cons, not_or] at hp
        rcases graphOf_adj_iff.mp hadj with ⟨hmem', hne'⟩
        have hF' : s(a₁, b₁) ∈ F := by
          rcases mem_insert.mp hmem' with heq | hF'
          · exact absurd heq.symm hp.1
          · exact hF'
        obtain ⟨q, hq⟩ := ih hp.2
        exact ⟨.cons (graphOf_adj_iff.mpr ⟨hF', hne'⟩) q, by simp [hq]⟩
    obtain ⟨q, hq⟩ := hlift c hmem
    have hq_cyc : q.IsCycle := by
      rw [← hq] at hc
      exact SimpleGraph.Walk.IsCycle.of_map hc
    exact hacyc q hq_cyc

/-- **Forest Euler formula**: for any loopless acyclic edge set `F`,
`|F| + numComponents F = |V|`. -/
theorem forest_card_add_components {F : Finset (Sym2 V)}
    (hF : ∀ e ∈ F, ¬ e.IsDiag) (hacyc : (graphOf F).IsAcyclic) :
    F.card + numComponents F = Fintype.card V := by
  induction F using Finset.induction_on with
  | empty =>
    simp [numComponents_empty]
  | @insert e F' he ih =>
    have hF' : ∀ f ∈ F', ¬ f.IsDiag := fun f hf => hF f (mem_insert_of_mem hf)
    have hacyc' : (graphOf F').IsAcyclic :=
      SimpleGraph.IsAcyclic.anti (graphOf_mono (subset_insert _ _)) hacyc
    have hih := ih hF' hacyc'
    induction e using Sym2.ind with
    | _ u v =>
      have huv : u ≠ v := Sym2.mk_isDiag_iff.not.mp (hF s(u, v) (mem_insert_self _ _))
      have hnr : ¬ (graphOf F').Reachable u v := by
        have h := not_reachable_erase_of_isAcyclic hacyc (mem_insert_self _ _) huv
        rwa [erase_insert he] at h
      have hnc := numComponents_insert_of_not_reachable huv hnr
      rw [card_insert_of_notMem he]
      omega

/-- Every loopless edge set `Q` contains a spanning forest `F₀ ⊆ Q` (acyclic with the same
connected components as `Q`, hence `F₀.card + numComponents Q = Fintype.card V`). -/
theorem exists_maxForest {Q : Finset (Sym2 V)} (hQ : ∀ e ∈ Q, ¬ e.IsDiag) :
    ∃ F₀ ⊆ Q, (graphOf F₀).IsAcyclic ∧
      F₀.card + numComponents Q = Fintype.card V ∧
      ∀ u v : V, (graphOf F₀).Reachable u v ↔ (graphOf Q).Reachable u v := by
  classical
  let acycs := Q.powerset.filter fun F => (graphOf F).IsAcyclic
  have hne : acycs.Nonempty := by
    refine ⟨∅, mem_filter.mpr ⟨mem_powerset.mpr (empty_subset Q), ?_⟩⟩
    intro x c hc
    cases c with
    | nil => exact hc.ne_nil rfl
    | cons hadj _ => exact absurd (graphOf_adj_iff.mp hadj).1 (notMem_empty _)
  obtain ⟨F₀, hF₀_mem, hF₀_max⟩ := exists_max_image acycs Finset.card hne
  rcases mem_filter.mp hF₀_mem with ⟨hF₀_pow, hF₀_acyc⟩
  have hF₀_sub : F₀ ⊆ Q := mem_powerset.mp hF₀_pow
  have hreach_eq : ∀ u v : V, (graphOf F₀).Reachable u v ↔ (graphOf Q).Reachable u v := by
    intro u v
    constructor
    · exact SimpleGraph.Reachable.mono (graphOf_mono hF₀_sub)
    · rintro ⟨w⟩
      induction w with
      | nil => exact SimpleGraph.Reachable.refl _
      | @cons a b c hab _ ih =>
        rcases graphOf_adj_iff.mp hab with ⟨heQ, hne_ab⟩
        have hr_ab : (graphOf F₀).Reachable a b := by
          by_contra hnr
          have hnot_mem : s(a, b) ∉ F₀ := fun hm =>
            hnr (graphOf_adj_iff.mpr ⟨hm, hne_ab⟩).reachable
          have hacyc_ins := isAcyclic_insert_of_not_reachable hF₀_acyc hnr
          have hmem_ins : insert s(a, b) F₀ ∈ acycs :=
            mem_filter.mpr ⟨mem_powerset.mpr (insert_subset heQ hF₀_sub), hacyc_ins⟩
          have hle := hF₀_max (insert s(a, b) F₀) hmem_ins
          rw [card_insert_of_notMem hnot_mem] at hle
          omega
        exact hr_ab.trans ih
  have hnc_eq : numComponents F₀ = numComponents Q := by
    rw [numComponents_eq_natCard, numComponents_eq_natCard]
    let _ : Fintype (graphOf F₀).ConnectedComponent :=
      Fintype.ofSurjective (graphOf F₀).connectedComponentMk fun c => c.exists_rep
    let _ : Fintype (graphOf Q).ConnectedComponent :=
      Fintype.ofSurjective (graphOf Q).connectedComponentMk fun c => c.exists_rep
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    let φ := SimpleGraph.ConnectedComponent.map (SimpleGraph.Hom.ofLE (graphOf_mono hF₀_sub))
    have hbij : Function.Bijective φ := by
      refine ⟨?_, fun c => by obtain ⟨v, rfl⟩ := c.exists_rep; exact ⟨(graphOf F₀).connectedComponentMk v, rfl⟩⟩
      intro c₁ c₂ heq
      obtain ⟨u, rfl⟩ := c₁.exists_rep
      obtain ⟨v, rfl⟩ := c₂.exists_rep
      exact SimpleGraph.ConnectedComponent.sound ((hreach_eq u v).mpr (SimpleGraph.ConnectedComponent.exact heq))
    exact Fintype.card_of_bijective hbij
  have heuler := forest_card_add_components (fun e he => hQ e (hF₀_sub he)) hF₀_acyc
  exact ⟨F₀, hF₀_sub, hF₀_acyc, by omega, hreach_eq⟩

/-- **Rank bound from spanning tree polytope** (`[AGMOS10, Lemma 7.3]`): if `z` lies in
`InSpanningTreePolytope E z` and `Q ⊆ E`, then `∑ e ∈ Q, z e ≤ |V| - numComponents Q`. -/
theorem sum_le_rank_of_inSpanningTreePolytope {E Q : Finset (Sym2 V)} {z : Sym2 V → ℝ}
    (hE : ∀ e ∈ E, ¬ e.IsDiag) (hQE : Q ⊆ E) (hpoly : InSpanningTreePolytope E z) :
    ∑ e ∈ Q, z e ≤ (Fintype.card V : ℝ) - (numComponents Q : ℝ) := by
  classical
  let _ : Fintype (graphOf Q).ConnectedComponent :=
    Fintype.ofSurjective (graphOf Q).connectedComponentMk fun c => c.exists_rep
  let compVerts (c : (graphOf Q).ConnectedComponent) : Finset V :=
    univ.filter fun v => (graphOf Q).connectedComponentMk v = c
  have hne : ∀ c, (compVerts c).Nonempty := fun c => by
    obtain ⟨v, rfl⟩ := c.exists_rep
    exact ⟨v, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩
  have hsum_card : ∑ c : (graphOf Q).ConnectedComponent, (compVerts c).card = Fintype.card V := by
    have := Finset.card_eq_sum_card_fiberwise (f := (graphOf Q).connectedComponentMk)
      (s := (univ : Finset V)) (t := (univ : Finset (graphOf Q).ConnectedComponent))
      (fun _ _ => mem_univ _)
    simpa [compVerts] using this.symm
  have hQ_sub : Q ⊆ univ.biUnion (fun c => edgesIn E (compVerts c)) := by
    intro e he
    induction e using Sym2.ind with
    | _ a b =>
      have hne_ab : a ≠ b := Sym2.mk_isDiag_iff.not.mp (hE s(a, b) (hQE he))
      have hadj : (graphOf Q).Adj a b := graphOf_adj_iff.mpr ⟨he, hne_ab⟩
      refine mem_biUnion.mpr ⟨(graphOf Q).connectedComponentMk a, mem_univ _, ?_⟩
      rw [mem_edgesIn]
      refine ⟨hQE he, mem_filter.mpr ⟨mem_univ _, rfl⟩,
        mem_filter.mpr ⟨mem_univ _, (SimpleGraph.ConnectedComponent.sound hadj.reachable).symm⟩⟩
  have hdisj : Set.PairwiseDisjoint (Set.univ : Set (graphOf Q).ConnectedComponent)
      (fun c => edgesIn E (compVerts c)) := by
    intro c₁ _ c₂ _ hne_c
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro e h1 h2
    induction e using Sym2.ind with
    | _ a b =>
      have ha1 : (graphOf Q).connectedComponentMk a = c₁ := (mem_filter.mp (mem_edgesIn.mp h1).2.1).2
      have ha2 : (graphOf Q).connectedComponentMk a = c₂ := (mem_filter.mp (mem_edgesIn.mp h2).2.1).2
      exact hne_c (ha1.symm.trans ha2)
  have hnc : numComponents Q = Fintype.card (graphOf Q).ConnectedComponent := by
    rw [numComponents_eq_natCard, Nat.card_eq_fintype_card]
  calc ∑ e ∈ Q, z e
      ≤ ∑ e ∈ univ.biUnion (fun c => edgesIn E (compVerts c)), z e :=
        sum_le_sum_of_subset_of_nonneg hQ_sub fun e he _ => by
          rcases mem_biUnion.mp he with ⟨c, _, hc⟩
          exact hpoly.2.2 e (edgesIn_subset E _ hc)
    _ = ∑ c : (graphOf Q).ConnectedComponent, ∑ e ∈ edgesIn E (compVerts c), z e :=
        sum_biUnion fun c₁ _ c₂ _ hne_c => hdisj (Set.mem_univ _) (Set.mem_univ _) hne_c
    _ ≤ ∑ c : (graphOf Q).ConnectedComponent, ((compVerts c).card - 1 : ℝ) :=
        sum_le_sum fun c _ => hpoly.2.1 (compVerts c) (hne c)
    _ = (Fintype.card V : ℝ) - (numComponents Q : ℝ) := by
        rw [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, mul_one, hnc]
        have hcast : ∑ c : (graphOf Q).ConnectedComponent, ((compVerts c).card : ℝ) =
            (Fintype.card V : ℝ) := by exact_mod_cast hsum_card
        linarith

/-! ### Lemma 7.2: maximal forests, contraction factorization, and exchange -/

/-- The rank `r(Q) = |V| - numComponents Q` of an edge subset `Q`. -/
noncomputable def forestRank (Q : Finset (Sym2 V)) : ℕ :=
  Fintype.card V - numComponents Q

open Classical in
/-- Maximum spanning forests of `(V, Q)`: acyclic subsets of `Q` of cardinality `forestRank Q`. -/
noncomputable def maxForests (Q : Finset (Sym2 V)) : Finset (Finset (Sym2 V)) :=
  Q.powerset.filter fun F => F.card = forestRank Q ∧ (graphOf F).IsAcyclic

open Classical in
/-- Edge sets `H ⊆ E \ Q` that form a spanning tree of `G / Q`, i.e., `F ∪ H` is a spanning tree
of `(V, E)` for some (equivalently every) `F ∈ maxForests Q`. -/
noncomputable def quotTrees (E Q : Finset (Sym2 V)) : Finset (Finset (Sym2 V)) :=
  (E \ Q).powerset.filter fun H => ∃ F ∈ maxForests Q, IsSpanningTree E (F ∪ H)

open Classical in
/-- Spanning trees of `(V, E)` attaining the maximum intersection size `forestRank Q` with `Q`. -/
noncomputable def treesEq (E Q : Finset (Sym2 V)) : Finset (Finset (Sym2 V)) :=
  (spanningTrees E).filter fun T => (T ∩ Q).card = forestRank Q

open Classical in
/-- Spanning trees of `(V, E)` with strictly smaller intersection with `Q`. -/
noncomputable def treesLt (E Q : Finset (Sym2 V)) : Finset (Finset (Sym2 V)) :=
  (spanningTrees E).filter fun T => (T ∩ Q).card < forestRank Q

/-- **Lemma 7.2(1)**: Every spanning tree `T ∈ spanningTrees E` satisfies
`|T ∩ Q| ≤ forestRank Q`. -/
theorem agmos_lemma_7_2_card_le {E Q T : Finset (Sym2 V)}
    (hE : ∀ e ∈ E, ¬ e.IsDiag) (hT : IsSpanningTree E T) :
    (T ∩ Q).card ≤ forestRank Q := by
  have hTQ_noloop : ∀ e ∈ T ∩ Q, ¬ e.IsDiag := fun e he => hE e (hT.1 (mem_inter.mp he).1)
  have hTQ_acyc : (graphOf (T ∩ Q)).IsAcyclic :=
    SimpleGraph.IsAcyclic.anti (graphOf_mono inter_subset_left) hT.2.isAcyclic
  have heuler := forest_card_add_components hTQ_noloop hTQ_acyc
  have hnc := numComponents_le_of_le (inter_subset_right : T ∩ Q ⊆ Q)
  unfold forestRank
  omega

/-- Every `F ∈ maxForests Q` has the exact same reachability relation as `graphOf Q`. -/
lemma reachable_of_mem_maxForests {Q F : Finset (Sym2 V)}
    (hQ : ∀ e ∈ Q, ¬ e.IsDiag) (hF : F ∈ maxForests Q) (u v : V) :
    (graphOf F).Reachable u v ↔ (graphOf Q).Reachable u v := by
  classical
  have hmem := mem_filter.mp hF
  have hFQ : F ⊆ Q := mem_powerset.mp hmem.1
  have hcard : F.card = forestRank Q := hmem.2.1
  have hacyc : (graphOf F).IsAcyclic := hmem.2.2
  have heuler := forest_card_add_components (fun e he => hQ e (hFQ he)) hacyc
  have hnc_le : numComponents Q ≤ Fintype.card V := by
    obtain ⟨F₀, _, _, hF₀, _⟩ := exists_maxForest hQ
    omega
  have hnc_eq : numComponents F = numComponents Q := by
    unfold forestRank at hcard
    omega
  exact reachable_iff_of_numComponents_eq hFQ hnc_eq u v

/-- Connectedness of `graphOf (F ∪ H)` depends on `F ∈ maxForests Q` only through `Q`. -/
private lemma connected_union_iff_of_maxForests {Q F₁ F₂ H : Finset (Sym2 V)}
    (hQ : ∀ e ∈ Q, ¬ e.IsDiag) (hF₁ : F₁ ∈ maxForests Q) (hF₂ : F₂ ∈ maxForests Q) :
    (graphOf (F₁ ∪ H)).Connected ↔ (graphOf (F₂ ∪ H)).Connected := by
  have hstep : ∀ (A B : Finset (Sym2 V)),
      (∀ u v, (graphOf A).Reachable u v → (graphOf B).Reachable u v) →
      (graphOf (A ∪ H)).Connected → (graphOf (B ∪ H)).Connected := by
    intro A B hAB hconn
    refine { preconnected := fun u v => ?_, nonempty := hconn.nonempty }
    obtain ⟨w⟩ := hconn u v
    induction w with
    | nil => exact SimpleGraph.Reachable.refl _
    | @cons x y z hxy _ ih =>
      rcases graphOf_adj_iff.mp hxy with ⟨hmem, hne⟩
      rcases mem_union.mp hmem with hA | hH
      · have hrB := hAB x y (graphOf_adj_iff.mpr ⟨hA, hne⟩).reachable
        exact (hrB.mono (graphOf_mono subset_union_left)).trans ih
      · exact (graphOf_adj_iff.mpr ⟨mem_union_right B hH, hne⟩).reachable.trans ih
  exact ⟨hstep F₁ F₂ fun u v h => (reachable_of_mem_maxForests hQ hF₂ u v).mpr
      ((reachable_of_mem_maxForests hQ hF₁ u v).mp h),
    hstep F₂ F₁ fun u v h => (reachable_of_mem_maxForests hQ hF₁ u v).mpr
      ((reachable_of_mem_maxForests hQ hF₂ u v).mp h)⟩

/-- For any `F ∈ maxForests Q` and `H ⊆ E \ Q`, `F ∪ H` is a spanning tree iff `H ∈ quotTrees E Q`. -/
lemma isSpanningTree_union_iff_mem_quotTrees {E Q F H : Finset (Sym2 V)}
    (hE : ∀ e ∈ E, ¬ e.IsDiag) (hQE : Q ⊆ E) (hF : F ∈ maxForests Q) (hH : H ⊆ E \ Q) :
    IsSpanningTree E (F ∪ H) ↔ H ∈ quotTrees E Q := by
  classical
  have hQ : ∀ e ∈ Q, ¬ e.IsDiag := fun e he => hE e (hQE he)
  constructor
  · intro hT
    exact mem_filter.mpr ⟨mem_powerset.mpr hH, F, hF, hT⟩
  · intro hmem
    rcases (mem_filter.mp hmem).2 with ⟨F₀, hF₀, hT₀⟩
    have hFQ : F ⊆ Q := mem_powerset.mp (mem_filter.mp hF).1
    have hF₀Q : F₀ ⊆ Q := mem_powerset.mp (mem_filter.mp hF₀).1
    have hFH_sub : F ∪ H ⊆ E := union_subset (hFQ.trans hQE) (hH.trans sdiff_subset)
    have hdisj : Disjoint F H := disjoint_sdiff_self_right.mono hFQ hH
    have hdisj₀ : Disjoint F₀ H := disjoint_sdiff_self_right.mono hF₀Q hH
    have hcard_eq : (F ∪ H).card = (F₀ ∪ H).card := by
      rw [card_union_of_disjoint hdisj, card_union_of_disjoint hdisj₀,
        (mem_filter.mp hF).2.1, (mem_filter.mp hF₀).2.1]
    refine ⟨hFH_sub, ?_⟩
    change (graphOf (F ∪ H)).IsTree
    rw [SimpleGraph.isTree_iff_connected_and_card]
    have hconn : (graphOf (F ∪ H)).Connected :=
      (connected_union_iff_of_maxForests hQ hF₀ hF).mp hT₀.2.connected
    refine ⟨hconn, ?_⟩
    have hcardT₀ := isSpanningTree_card hE hT₀
    have hedge : (graphOf (F ∪ H)).edgeFinset = F ∪ H :=
      graphOf_edgeFinset fun e he => hE e (hFH_sub he)
    rw [← SimpleGraph.coe_edgeFinset, hedge, Nat.card_coe_set_eq, Set.ncard_coe_finset,
      Nat.card_eq_fintype_card, hcard_eq, hcardT₀]
    have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr hconn.nonempty
    omega

/-- Every `H ∈ quotTrees E Q` has cardinality `|V| - 1 - forestRank Q`. -/
lemma card_of_mem_quotTrees {E Q H : Finset (Sym2 V)}
    (hE : ∀ e ∈ E, ¬ e.IsDiag) (hH : H ∈ quotTrees E Q) :
    H.card = Fintype.card V - 1 - forestRank Q := by
  classical
  have hmem := mem_filter.mp hH
  have hHsub : H ⊆ E \ Q := mem_powerset.mp hmem.1
  rcases hmem.2 with ⟨F, hF, hT⟩
  have hFQ : F ⊆ Q := mem_powerset.mp (mem_filter.mp hF).1
  have hdisj : Disjoint F H := disjoint_sdiff_self_right.mono hFQ hHsub
  have hcardT := isSpanningTree_card hE hT
  have hFcard : F.card = forestRank Q := (mem_filter.mp hF).2.1
  have hUcard : (F ∪ H).card = F.card + H.card := card_union_of_disjoint hdisj
  have hEq : forestRank Q + H.card = Fintype.card V - 1 := by
    calc forestRank Q + H.card = F.card + H.card := by rw [hFcard]
      _ = (F ∪ H).card := hUcard.symm
      _ = Fintype.card V - 1 := hcardT
  omega

/-- **Lemma 7.2(2) — Product factorization of `treesEq E Q`**:
for any predicate `P : Finset (Sym2 V) → Prop` depending only on `T \ Q` (such as `True` or
`e ∈ T` for `e ∈ E \ Q`),
`∑ T ∈ treesEq E Q, (if P (T \ Q) then treeWeight w T else 0) =
  (∑ F ∈ maxForests Q, treeWeight w F) * (∑ H ∈ quotTrees E Q, if P H then treeWeight w H else 0)`. -/
theorem agmos_lemma_7_2_factor {E Q : Finset (Sym2 V)} {w : Sym2 V → ℝ}
    (hE : ∀ e ∈ E, ¬ e.IsDiag) (hQE : Q ⊆ E) (P : Finset (Sym2 V) → Prop) [DecidablePred P] :
    (∑ T ∈ treesEq E Q, if P (T \ Q) then treeWeight w T else 0) =
      (∑ F ∈ maxForests Q, treeWeight w F) *
        (∑ H ∈ quotTrees E Q, if P H then treeWeight w H else 0) := by
  classical
  rw [sum_mul_sum, ← sum_product']
  refine Finset.sum_bij (fun T _ => (T ∩ Q, T \ Q)) ?_ ?_ ?_ ?_
  · intro T hT
    have hmem := mem_filter.mp hT
    have hTtree : IsSpanningTree E T := (by simpa [spanningTrees] using hmem.1 : T ⊆ E ∧ IsSpanningTree E T).2
    have hcard : (T ∩ Q).card = forestRank Q := hmem.2
    have hF : T ∩ Q ∈ maxForests Q := by
      refine mem_filter.mpr ⟨mem_powerset.mpr inter_subset_right, hcard, ?_⟩
      exact SimpleGraph.IsAcyclic.anti (graphOf_mono inter_subset_left) hTtree.2.isAcyclic
    have hH : T \ Q ∈ quotTrees E Q := by
      refine mem_filter.mpr ⟨mem_powerset.mpr (sdiff_subset_sdiff hTtree.1 Subset.rfl), T ∩ Q, hF, ?_⟩
      rwa [union_comm, sdiff_union_inter]
    exact mem_product.mpr ⟨hF, hH⟩
  · intro T₁ _ T₂ _ heq
    have h1 : T₁ ∩ Q = T₂ ∩ Q := congrArg Prod.fst heq
    have h2 : T₁ \ Q = T₂ \ Q := congrArg Prod.snd heq
    rw [← sdiff_union_inter T₁ Q, ← sdiff_union_inter T₂ Q, h1, h2]
  · intro p hp
    rcases mem_product.mp hp with ⟨hF, hH⟩
    have hFQ : p.1 ⊆ Q := mem_powerset.mp (mem_filter.mp hF).1
    have hHsub : p.2 ⊆ E \ Q := mem_powerset.mp (mem_filter.mp hH).1
    have hT : IsSpanningTree E (p.1 ∪ p.2) :=
      (isSpanningTree_union_iff_mem_quotTrees hE hQE hF hHsub).mpr hH
    have hinter : (p.1 ∪ p.2) ∩ Q = p.1 := by
      ext e
      simp only [mem_inter, mem_union]
      constructor
      · rintro ⟨h1 | h2, hQ⟩
        · exact h1
        · exact absurd hQ (mem_sdiff.mp (hHsub h2)).2
      · intro h1; exact ⟨Or.inl h1, hFQ h1⟩
    have hsdiff : (p.1 ∪ p.2) \ Q = p.2 := by
      ext e
      simp only [mem_sdiff, mem_union]
      constructor
      · rintro ⟨h1 | h2, hnotQ⟩
        · exact absurd (hFQ h1) hnotQ
        · exact h2
      · intro h2; exact ⟨Or.inr h2, (mem_sdiff.mp (hHsub h2)).2⟩
    refine ⟨p.1 ∪ p.2, ?_, Prod.ext hinter hsdiff⟩
    refine mem_filter.mpr ⟨?_, ?_⟩
    · simp only [spanningTrees, mem_filter, mem_powerset]; exact ⟨hT.1, hT⟩
    · rw [hinter]; exact (mem_filter.mp hF).2.1
  · intro T _
    dsimp only
    split_ifs
    · unfold treeWeight
      conv_lhs => rw [← sdiff_union_inter T Q, union_comm]
      exact prod_union (Finset.disjoint_left.mpr fun e h1 h2 => (mem_sdiff.mp h2).2 (mem_inter.mp h1).2)
    · ring

/-- **Lemma 7.2(3) — Spanning tree exchange**: for any `T ∈ treesLt E Q` (`|T ∩ Q| < forestRank Q`),
there exist `f ∈ Q \ T` and `e ∈ T \ Q` such that `insert f (T.erase e) ∈ spanningTrees E`. -/
theorem agmos_lemma_7_2_exchange {E Q T : Finset (Sym2 V)}
    (hE : ∀ e ∈ E, ¬ e.IsDiag) (hQE : Q ⊆ E) (hT : T ∈ treesLt E Q) :
    ∃ f ∈ Q \ T, ∃ e ∈ T \ Q, insert f (T.erase e) ∈ spanningTrees E := by
  classical
  have hQ : ∀ e ∈ Q, ¬ e.IsDiag := fun e he => hE e (hQE he)
  have hmem := mem_filter.mp hT
  have hTtree : IsSpanningTree E T :=
    (by simpa [spanningTrees] using hmem.1 : T ⊆ E ∧ IsSpanningTree E T).2
  have hlt : (T ∩ Q).card < forestRank Q := hmem.2
  obtain ⟨F₀, hF₀Q, hF₀_acyc, hF₀_card, _⟩ := exists_maxForest hQ
  have hTQ_noloop : ∀ e ∈ T ∩ Q, ¬ e.IsDiag := fun e he => hE e (hTtree.1 (mem_inter.mp he).1)
  have hTQ_acyc : (graphOf (T ∩ Q)).IsAcyclic :=
    SimpleGraph.IsAcyclic.anti (graphOf_mono inter_subset_left) hTtree.2.isAcyclic
  have heuler_TQ := forest_card_add_components hTQ_noloop hTQ_acyc
  -- `numComponents (T ∩ Q) > numComponents Q`, so some edge of `F₀` connects distinct `T ∩ Q`-components.
  have hex_edge : ∃ f ∈ F₀, ∃ u v : V, f = s(u, v) ∧ u ≠ v ∧ ¬ (graphOf (T ∩ Q)).Reachable u v := by
    by_contra hall
    push Not at hall
    have hreach_le : ∀ a b : V, (graphOf F₀).Reachable a b → (graphOf (T ∩ Q)).Reachable a b := by
      rintro a b ⟨w⟩
      induction w with
      | nil => exact SimpleGraph.Reachable.refl _
      | @cons x y z hxy _ ih =>
        rcases graphOf_adj_iff.mp hxy with ⟨hmemF, hne⟩
        have hr_xy : (graphOf (T ∩ Q)).Reachable x y := hall s(x, y) hmemF x y rfl hne
        exact hr_xy.trans ih
    -- Hence `numComponents (T ∩ Q) ≤ numComponents F₀`.
    have hnc_le : numComponents (T ∩ Q) ≤ numComponents F₀ := by
      rw [numComponents_eq_natCard, numComponents_eq_natCard]
      let _ : Fintype (graphOf (T ∩ Q)).ConnectedComponent :=
        Fintype.ofSurjective (graphOf (T ∩ Q)).connectedComponentMk fun c => c.exists_rep
      let _ : Fintype (graphOf F₀).ConnectedComponent :=
        Fintype.ofSurjective (graphOf F₀).connectedComponentMk fun c => c.exists_rep
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
      let ψ : (graphOf F₀).ConnectedComponent → (graphOf (T ∩ Q)).ConnectedComponent :=
        Quot.lift (graphOf (T ∩ Q)).connectedComponentMk fun a b h =>
          SimpleGraph.ConnectedComponent.sound (hreach_le a b h)
      have hsurj : Function.Surjective ψ := fun c => by
        obtain ⟨v, rfl⟩ := c.exists_rep
        exact ⟨(graphOf F₀).connectedComponentMk v, rfl⟩
      exact Fintype.card_le_of_surjective ψ hsurj
    have heuler_F₀ := forest_card_add_components (fun e he => hQ e (hF₀Q he)) hF₀_acyc
    unfold forestRank at hlt
    omega
  obtain ⟨f, hfF₀, u, v, rfl, huv, hnr⟩ := hex_edge
  have hfQ : s(u, v) ∈ Q := hF₀Q hfF₀
  have hf_notT : s(u, v) ∉ T := fun hfT =>
    hnr (graphOf_adj_iff.mpr ⟨mem_inter.mpr ⟨hfT, hfQ⟩, huv⟩).reachable
  -- Take a walk from `u` to `v` in `graphOf T`; it must contain an edge `e ∈ T \ Q`.
  obtain ⟨w⟩ := hTtree.2.connected u v
  have hex_e : ∃ e ∈ w.edges, e ∉ Q := by
    by_contra hall
    push Not at hall
    have hreach_TQ : ∀ {a b : V} (p : (graphOf T).Walk a b),
        (∀ e ∈ p.edges, e ∈ Q) → (graphOf (T ∩ Q)).Reachable a b := by
      intro a b p hp
      induction p with
      | nil => exact SimpleGraph.Reachable.refl _
      | @cons x y z hxy rest ih =>
        rcases graphOf_adj_iff.mp hxy with ⟨hmemT, hne⟩
        have hmemQ : s(x, y) ∈ Q := hp s(x, y) (by simp)
        exact (graphOf_adj_iff.mpr ⟨mem_inter.mpr ⟨hmemT, hmemQ⟩, hne⟩).reachable.trans
          (ih fun e he => hp e (by simp [he]))
    exact hnr (hreach_TQ w hall)
  -- Take a simple path `p` from `u` to `v` in `graphOf T`; it also contains an edge `e ∈ T \ Q`.
  let p := w.toPath
  have hex_pe : ∃ d ∈ p.1.darts, d.edge ∉ Q := by
    by_contra hall
    push Not at hall
    have hreach_TQ : ∀ {a b : V} (q : (graphOf T).Walk a b),
        (∀ d ∈ q.darts, d.edge ∈ Q) → (graphOf (T ∩ Q)).Reachable a b := by
      intro a b q hq
      induction q with
      | nil => exact SimpleGraph.Reachable.refl _
      | @cons x y z hxy rest ih =>
        rcases graphOf_adj_iff.mp hxy with ⟨hmemT, hne⟩
        have hmemQ : s(x, y) ∈ Q := hq ⟨(x, y), hxy⟩ (by simp)
        exact (graphOf_adj_iff.mpr ⟨mem_inter.mpr ⟨hmemT, hmemQ⟩, hne⟩).reachable.trans
          (ih fun d hd => hq d (by simp [hd]))
    exact hnr (hreach_TQ p.1 hall)
  obtain ⟨d, hd_mem, hd_notQ⟩ := hex_pe
  have heT : d.edge ∈ T := (graphOf_adj_iff.mp d.adj).1
  have he_ne_f : d.edge ≠ s(u, v) := fun h => hd_notQ (h ▸ hfQ)
  -- Show `T' = insert s(u, v) (T.erase d.edge)` is a spanning tree of `E`.
  let T' := insert s(u, v) (T.erase d.edge)
  have hT'_sub : T' ⊆ E := insert_subset (hQE hfQ) ((erase_subset _ _).trans hTtree.1)
  have hT'_card : T'.card = Fintype.card V - 1 := by
    have hnot_mem : s(u, v) ∉ T.erase d.edge := fun h => hf_notT (mem_of_mem_erase h)
    rw [card_insert_of_notMem hnot_mem, card_erase_of_mem heT]
    have hc := isSpanningTree_card hE hTtree
    have hpos : 0 < T.card := card_pos.mpr ⟨d.edge, heT⟩
    omega
  -- Show `graphOf T'` is connected: it suffices to show `d.fst` and `d.snd` are reachable in `graphOf T'`.
  have hreach_d : (graphOf T').Reachable d.fst d.snd := by
    have hlift : ∀ {a₁ b₁ : V} (r : (graphOf T).Walk a₁ b₁),
        d.edge ∉ r.edges → (graphOf (T.erase d.edge)).Reachable a₁ b₁ := by
      intro a₁ b₁ r hr
      induction r with
      | nil => exact SimpleGraph.Reachable.refl _
      | @cons x₁ y₁ z₁ hxy₁ r₁ ihr =>
        simp only [SimpleGraph.Walk.edges_cons, List.mem_cons, not_or] at hr
        rcases graphOf_adj_iff.mp hxy₁ with ⟨hmT, hne⟩
        have hmE : s(x₁, y₁) ∈ T.erase d.edge := mem_erase.mpr ⟨Ne.symm hr.1, hmT⟩
        exact (graphOf_adj_iff.mpr ⟨hmE, hne⟩).reachable.trans (ihr hr.2)
    obtain ⟨pre, suf, hpre, hsuf⟩ := split_walk_at_dart p.1 p.2.edges_nodup hd_mem
    have hu_fst : (graphOf (T.erase d.edge)).Reachable u d.fst := hlift pre hpre
    have hsnd_v : (graphOf (T.erase d.edge)).Reachable d.snd v := hlift suf hsuf
    have hmono : graphOf (T.erase d.edge) ≤ graphOf T' := graphOf_mono (subset_insert _ _)
    have hadj_uv : (graphOf T').Adj u v := graphOf_adj_iff.mpr ⟨mem_insert_self _ _, huv⟩
    exact ((hu_fst.symm.mono hmono).trans hadj_uv.reachable).trans (hsnd_v.symm.mono hmono)
  have hT'_conn : (graphOf T').Connected := by
    refine { preconnected := fun a b => ?_, nonempty := hTtree.2.connected.nonempty }
    obtain ⟨q⟩ := hTtree.2.connected a b
    induction q with
    | nil => exact SimpleGraph.Reachable.refl _
    | @cons x y z hxy _ ih =>
      rcases graphOf_adj_iff.mp hxy with ⟨hmT, hne⟩
      have hr_xy : (graphOf T').Reachable x y := by
        by_cases hde : s(x, y) = d.edge
        · rcases Sym2.eq_iff.mp hde with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rw [h1, h2]; exact hreach_d
          · rw [h1, h2]; exact hreach_d.symm
        · exact (graphOf_adj_iff.mpr ⟨mem_insert_of_mem (mem_erase.mpr ⟨hde, hmT⟩), hne⟩).reachable
      exact hr_xy.trans ih
  have hT'_tree : IsSpanningTree E T' := by
    refine ⟨hT'_sub, ?_⟩
    change (graphOf T').IsTree
    rw [SimpleGraph.isTree_iff_connected_and_card]
    refine ⟨hT'_conn, ?_⟩
    have hedge : (graphOf T').edgeFinset = T' :=
      graphOf_edgeFinset fun e he => hE e (hT'_sub he)
    rw [← SimpleGraph.coe_edgeFinset, hedge, Nat.card_coe_set_eq, Set.ncard_coe_finset,
      Nat.card_eq_fintype_card, hT'_card]
    have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr hT'_conn.nonempty
    omega
  refine ⟨s(u, v), mem_sdiff.mpr ⟨hfQ, hf_notT⟩, d.edge, mem_sdiff.mpr ⟨heT, hd_notQ⟩, ?_⟩
  simp only [spanningTrees, mem_filter, mem_powerset]
  exact ⟨hT'_sub, hT'_tree⟩

end MetricTSP
