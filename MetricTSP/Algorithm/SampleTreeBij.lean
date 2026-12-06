module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Finite

/-!
# Contraction-lifting bijection for spanning trees of a simple graph

Given a finite vertex type `V` and two distinct vertices `u ≠ v`, this file constructs the
bijection between:

* spanning trees `T : SimpleGraph V` containing the edge `s(u, v)`, and
* pairs `(T', S)` where `T' : SimpleGraph {x : V // x ≠ v}` is a spanning tree on `V \ {v}` and
  `S ⊆ T'.neighborFinset ⟨u, huv⟩` is the subset of neighbors of `u` in `T'` reattached to `v`.

## Main definitions and results

* `MetricTSP.TreeBij.Vc`, `projV`: the contracted vertex type `{x : V // x ≠ v}` and projection.
* `MetricTSP.TreeBij.contractGraph`, `vNeighbors`: contract `s(u, v)` in `T` and record the
  neighbors of `v` (other than `u`).
* `MetricTSP.TreeBij.liftGraph`, `liftEdge`: expand `T'` at `u` by reattaching `S` to `v` and
  inserting the edge `s(u, v)`.
* `MetricTSP.TreeBij.contractGraph_isTree`, `liftGraph_isTree`: preservation of `SimpleGraph.IsTree`.
* `MetricTSP.TreeBij.contract_liftGraph`, `vNeighbors_liftGraph`, `lift_contractGraph`: the two
  constructions are mutual inverses.
-/

namespace MetricTSP.TreeBij

open Finset

variable {V : Type*}

@[expose] public section

/-- The vertex set `V \ {v}` obtained by contracting `v` into `u`. -/
abbrev Vc (v : V) := {x : V // x ≠ v}

/-- Project `V` onto `V \ {v}` by sending `v` to `u`. -/
def projV [DecidableEq V] {u v : V} (huv : u ≠ v) (x : V) : Vc v :=
  if h : x = v then ⟨u, huv⟩ else ⟨x, h⟩

lemma projV_u [DecidableEq V] {u v : V} (huv : u ≠ v) : projV huv u = ⟨u, huv⟩ := by
  simp [projV, huv]

lemma projV_v [DecidableEq V] {u v : V} (huv : u ≠ v) : projV huv v = ⟨u, huv⟩ := by
  simp [projV]

lemma projV_coe [DecidableEq V] {u v : V} (huv : u ≠ v) (x : Vc v) : projV huv x.1 = x := by
  simp [projV, x.2]

lemma card_Vc [Fintype V] [DecidableEq V] (v : V) : Fintype.card (Vc v) + 1 = Fintype.card V := by
  have h1 : Fintype.card {x : V // ¬ x = v} = Fintype.card V - Fintype.card {x : V // x = v} :=
    Fintype.card_subtype_compl (p := fun x : V => x = v)
  simp only [Fintype.card_unique] at h1
  have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨v⟩
  change Fintype.card {x : V // ¬ x = v} + 1 = Fintype.card V
  omega

/-- Contract edge `s(u, v)` in a graph `T` on `V` to obtain a graph on `V \ {v}`. -/
def contractGraph [DecidableEq V] {u v : V} (huv : u ≠ v) (T : SimpleGraph V) :
    SimpleGraph (Vc v) where
  Adj a b := a ≠ b ∧
    if a = ⟨u, huv⟩ then (T.Adj u b.1 ∨ T.Adj v b.1)
    else if b = ⟨u, huv⟩ then (T.Adj a.1 u ∨ T.Adj a.1 v)
    else T.Adj a.1 b.1
  symm := ⟨fun a b ⟨hne, h⟩ => by
    refine ⟨hne.symm, ?_⟩
    by_cases ha : a = ⟨u, huv⟩
    · subst ha
      have hb : b ≠ ⟨u, huv⟩ := hne.symm
      simp only [↓reduceIte] at h
      simp only [hb, ↓reduceIte]
      exact h.imp T.adj_symm T.adj_symm
    · by_cases hb : b = ⟨u, huv⟩
      · subst hb
        simp only [ha, ↓reduceIte] at h
        simp only [↓reduceIte]
        exact h.imp T.adj_symm T.adj_symm
      · simp only [ha, hb, ↓reduceIte] at h ⊢
        exact T.adj_symm h⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- The neighbors of `v` (other than `u`) in `T`, viewed as vertices of `V \ {v}`. -/
def vNeighbors [Fintype V] [DecidableEq V] {u v : V} (huv : u ≠ v) (T : SimpleGraph V)
    [DecidableRel T.Adj] : Finset (Vc v) :=
  Finset.univ.filter fun b : Vc v => b ≠ ⟨u, huv⟩ ∧ T.Adj v b.1

/-- Lift a graph `T'` on `V \ {v}` and a subset `S` of neighbors of `u` back to a graph on `V`
containing the edge `s(u, v)`. -/
def liftGraph [DecidableEq V] {u v : V} (huv : u ≠ v) (T' : SimpleGraph (Vc v))
    (S : Finset (Vc v)) : SimpleGraph V where
  Adj x y :=
    (x = u ∧ y = v) ∨ (x = v ∧ y = u) ∨
    (∃ hx : x ≠ v, ∃ hy : y ≠ v,
      T'.Adj ⟨x, hx⟩ ⟨y, hy⟩ ∧
        ((⟨x, hx⟩ : Vc v) = ⟨u, huv⟩ → (⟨y, hy⟩ : Vc v) ∉ S) ∧
        ((⟨y, hy⟩ : Vc v) = ⟨u, huv⟩ → (⟨x, hx⟩ : Vc v) ∉ S)) ∨
    (x = v ∧ ∃ hy : y ≠ v, T'.Adj ⟨u, huv⟩ ⟨y, hy⟩ ∧ (⟨y, hy⟩ : Vc v) ∈ S) ∨
    (y = v ∧ ∃ hx : x ≠ v, T'.Adj ⟨u, huv⟩ ⟨x, hx⟩ ∧ (⟨x, hx⟩ : Vc v) ∈ S)
  symm := ⟨fun x y h => by
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨hx, hy, hadj, h1, h2⟩ | ⟨rfl, hy, hadj, hmem⟩ |
        ⟨rfl, hx, hadj, hmem⟩
    · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr (Or.inr (Or.inl ⟨hy, hx, T'.adj_symm hadj, h2, h1⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, hy, hadj, hmem⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hx, hadj, hmem⟩)))⟩
  loopless := ⟨fun x h => by
    rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨hx, _, hadj, _, _⟩ | ⟨rfl, hy, _, _⟩ | ⟨rfl, hx, _, _⟩
    · exact huv h
    · exact huv h.symm
    · exact T'.loopless.irrefl _ hadj
    · exact hy rfl
    · exact hx rfl⟩

/-- Lift an edge of `T'` on `V \ {v}` to the corresponding edge of `liftGraph huv T' S`. -/
def liftEdge [DecidableEq V] {u v : V} (huv : u ≠ v) (S : Finset (Vc v)) :
    Sym2 (Vc v) → Sym2 V :=
  Sym2.lift ⟨fun a b =>
    if a = ⟨u, huv⟩ ∧ b ∈ S then s(v, b.1)
    else if b = ⟨u, huv⟩ ∧ a ∈ S then s(a.1, v)
    else s(a.1, b.1), fun a b => by
      by_cases ha : a = ⟨u, huv⟩ <;> by_cases hb : b = ⟨u, huv⟩
      · rw [ha, hb]
      · simp [ha, hb, Sym2.eq_swap]
      · simp [ha, hb, Sym2.eq_swap]
      · simp [ha, hb, Sym2.eq_swap]⟩

end

/-! ### Tree preservation and inverse identities -/

private lemma no_common_neighbor_of_isTree {u v : V} (huv : u ≠ v) {T : SimpleGraph V}
    (hT : T.IsTree) (hadj : T.Adj u v) {b : V} (hbu : T.Adj u b) (hbv : T.Adj v b) : False := by
  have hne_ub : u ≠ b := T.ne_of_adj hbu
  have hne_vb : v ≠ b := T.ne_of_adj hbv
  let c : T.Walk u u :=
    SimpleGraph.Walk.cons hadj
      (SimpleGraph.Walk.cons hbv (SimpleGraph.Walk.cons (T.adj_symm hbu) .nil))
  have hc : c.IsCycle := by
    rw [SimpleGraph.Walk.isCycle_def]
    refine ⟨⟨?_⟩, by simp [c], ?_⟩
    · simp [c, SimpleGraph.Walk.edges_cons, huv, huv.symm, hne_ub, hne_ub.symm, hne_vb]
    · simp [c, hne_vb, hne_ub.symm, huv.symm]
  exact hT.isAcyclic c hc

private lemma contractGraph_adj_proj [DecidableEq V] {u v : V} (huv : u ≠ v) {T : SimpleGraph V}
    {x y : V} (hxy : T.Adj x y) (hproj : projV huv x ≠ projV huv y) :
    (contractGraph huv T).Adj (projV huv x) (projV huv y) := by
  refine ⟨hproj, ?_⟩
  by_cases hx : x = v
  · rw [hx] at hxy hproj ⊢
    have hy : y ≠ v := (T.ne_of_adj hxy).symm
    simp only [projV, ↓reduceDIte, hy, ↓reduceIte]
    exact Or.inr hxy
  · by_cases hy : y = v
    · rw [hy] at hxy hproj ⊢
      have hxu : (⟨x, hx⟩ : Vc v) ≠ ⟨u, huv⟩ := by
        intro h; apply hproj; simp [projV, hx, h]
      simp only [projV, hx, ↓reduceDIte, hxu, ↓reduceIte]
      exact Or.inr hxy
    · by_cases hxu : x = u
      · rw [hxu] at hxy ⊢
        simp only [projV, huv, hy, ↓reduceDIte, ↓reduceIte]
        exact Or.inl hxy
      · by_cases hyu : y = u
        · rw [hyu] at hxy ⊢
          have hxne : (⟨x, hx⟩ : Vc v) ≠ ⟨u, huv⟩ := fun h => hxu (congrArg Subtype.val h)
          simp only [projV, hx, huv, ↓reduceDIte, hxne, ↓reduceIte]
          exact Or.inl hxy
        · have hxne : (⟨x, hx⟩ : Vc v) ≠ ⟨u, huv⟩ := fun h => hxu (congrArg Subtype.val h)
          have hyne : (⟨y, hy⟩ : Vc v) ≠ ⟨u, huv⟩ := fun h => hyu (congrArg Subtype.val h)
          simp only [projV, hx, hy, ↓reduceDIte, hxne, hyne, ↓reduceIte]
          exact hxy

private lemma contractGraph_connected [DecidableEq V] {u v : V} (huv : u ≠ v) {T : SimpleGraph V}
    (hconn : T.Connected) : (contractGraph huv T).Connected := by
  refine { preconnected := fun a b => ?_, nonempty := ⟨⟨u, huv⟩⟩ }
  obtain ⟨w⟩ := hconn.preconnected a.1 b.1
  have hreach : ∀ {x y : V}, T.Walk x y →
      (contractGraph huv T).Reachable (projV huv x) (projV huv y) := by
    intro x y p
    induction p with
    | nil => exact SimpleGraph.Reachable.refl _
    | @cons x y z hxy _ ih =>
      refine SimpleGraph.Reachable.trans ?_ ih
      by_cases hproj : projV huv x = projV huv y
      · rw [hproj]
      · exact SimpleGraph.Adj.reachable (contractGraph_adj_proj huv hxy hproj)
  simpa [projV_coe] using hreach w

private lemma contractGraph_card_edgeFinset [Fintype V] [DecidableEq V] {u v : V} (huv : u ≠ v)
    {T : SimpleGraph V} (hT : T.IsTree) (hadj : T.Adj u v) :
    (@SimpleGraph.edgeFinset _ (contractGraph huv T) (by classical infer_instance)).card + 1 =
      (@SimpleGraph.edgeFinset _ T (by classical infer_instance)).card := by
  classical
  have hmem_uv : s(u, v) ∈ T.edgeFinset := SimpleGraph.mem_edgeFinset.mpr hadj
  have herase : (T.edgeFinset.erase s(u, v)).card + 1 = T.edgeFinset.card :=
    Finset.card_erase_add_one hmem_uv
  rw [← herase]
  congr 1
  refine (Finset.card_bij (fun e _ => e.map (projV huv)) ?_ ?_ ?_).symm
  · intro e he
    rw [Finset.mem_erase, SimpleGraph.mem_edgeFinset] at he
    rcases he with ⟨hne_uv, hTe⟩
    induction e using Sym2.ind with
    | _ x y =>
      rw [SimpleGraph.mem_edgeFinset]
      change (contractGraph huv T).Adj (projV huv x) (projV huv y)
      have hxy : T.Adj x y := hTe
      have hne_proj : projV huv x ≠ projV huv y := by
        intro heq
        by_cases hx : x = v <;> by_cases hy : y = v
        · rw [hx, hy] at hxy; exact T.loopless.irrefl v hxy
        · simp only [projV, hx, hy, ↓reduceDIte, Subtype.mk.injEq] at heq
          exact hne_uv (by rw [hx, ← heq, Sym2.eq_swap])
        · simp only [projV, hx, hy, ↓reduceDIte, Subtype.mk.injEq] at heq
          exact hne_uv (by rw [hy, heq])
        · simp only [projV, hx, hy, ↓reduceDIte, Subtype.mk.injEq] at heq
          rw [heq] at hxy; exact T.loopless.irrefl y hxy
      exact contractGraph_adj_proj huv hxy hne_proj
  · intro e₁ he₁ e₂ he₂ heq
    rw [Finset.mem_erase, SimpleGraph.mem_edgeFinset] at he₁ he₂
    induction e₁ using Sym2.ind with
    | _ x₁ y₁ =>
    induction e₂ using Sym2.ind with
    | _ x₂ y₂ =>
      change s(projV huv x₁, projV huv y₁) = s(projV huv x₂, projV huv y₂) at heq
      rw [Sym2.eq_iff] at heq
      have hproj_eq : ∀ {a b c d : V}, T.Adj a b → T.Adj c d →
          s(a, b) ≠ s(u, v) → s(c, d) ≠ s(u, v) →
          projV huv a = projV huv c → projV huv b = projV huv d →
          a = c ∧ b = d := by
        intro a b c d hab hcd hne1 hne2 hac hbd
        have hstep : ∀ {p q r : V}, T.Adj p r → T.Adj q r →
            projV huv p = projV huv q → p = q := by
          intro p q r hpr hqr hpq
          by_cases hp : p = v <;> by_cases hq : q = v
          · exact hp.trans hq.symm
          · simp only [projV, hp, hq, ↓reduceDIte, Subtype.mk.injEq] at hpq
            rw [hp] at hpr; rw [← hpq] at hqr
            exact False.elim (no_common_neighbor_of_isTree huv hT hadj hqr hpr)
          · simp only [projV, hp, hq, ↓reduceDIte, Subtype.mk.injEq] at hpq
            rw [hq] at hqr; rw [hpq] at hpr
            exact False.elim (no_common_neighbor_of_isTree huv hT hadj hpr hqr)
          · simp only [projV, hp, hq, ↓reduceDIte, Subtype.mk.injEq] at hpq
            exact hpq
        have hb_eq : b = d := by
          by_cases hb : b = v <;> by_cases hd : d = v
          · exact hb.trans hd.symm
          · simp only [projV, hb, hd, ↓reduceDIte, Subtype.mk.injEq] at hbd
            have ha_ne_v : a ≠ v := by rw [← hb]; exact T.ne_of_adj hab
            have ha_ne_u : a ≠ u := fun h => hne1 (by rw [h, hb])
            have hc_eq_a : c = a := by
              by_cases hc : c = v
              · simp only [projV, ha_ne_v, hc, ↓reduceDIte, Subtype.mk.injEq] at hac
                exact False.elim (ha_ne_u hac)
              · simp only [projV, ha_ne_v, hc, ↓reduceDIte, Subtype.mk.injEq] at hac
                exact hac.symm
            rw [hb] at hab; rw [← hbd, hc_eq_a] at hcd
            exact False.elim (no_common_neighbor_of_isTree huv hT hadj
              (T.adj_symm hcd) (T.adj_symm hab))
          · simp only [projV, hb, hd, ↓reduceDIte, Subtype.mk.injEq] at hbd
            have hc_ne_v : c ≠ v := by rw [← hd]; exact T.ne_of_adj hcd
            have hc_ne_u : c ≠ u := fun h => hne2 (by rw [h, hd])
            have ha_eq_c : a = c := by
              by_cases ha : a = v
              · simp only [projV, ha, hc_ne_v, ↓reduceDIte, Subtype.mk.injEq] at hac
                exact False.elim (hc_ne_u hac.symm)
              · simp only [projV, ha, hc_ne_v, ↓reduceDIte, Subtype.mk.injEq] at hac
                exact hac
            rw [hd] at hcd; rw [hbd, ha_eq_c] at hab
            exact False.elim (no_common_neighbor_of_isTree huv hT hadj
              (T.adj_symm hab) (T.adj_symm hcd))
          · simp only [projV, hb, hd, ↓reduceDIte, Subtype.mk.injEq] at hbd
            exact hbd
        rw [hb_eq] at hab
        exact ⟨hstep hab hcd hac, hb_eq⟩
      have h1 : T.Adj x₁ y₁ := he₁.2
      have h2 : T.Adj x₂ y₂ := he₂.2
      rcases heq with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · rcases hproj_eq h1 h2 he₁.1 he₂.1 ha hb with ⟨rfl, rfl⟩
        rfl
      · have hne2' : s(y₂, x₂) ≠ s(u, v) := by rw [Sym2.eq_swap]; exact he₂.1
        rcases hproj_eq h1 (T.adj_symm h2) he₁.1 hne2' ha hb with ⟨rfl, rfl⟩
        exact Sym2.eq_swap
  · intro f hf
    rw [SimpleGraph.mem_edgeFinset] at hf
    induction f using Sym2.ind with
    | _ a b =>
      have hab' : (contractGraph huv T).Adj a b := hf
      rcases hab' with ⟨hne, hadj'⟩
      by_cases ha : a = ⟨u, huv⟩
      · rw [ha] at hne hadj' ⊢
        simp only [↓reduceIte] at hadj'
        rcases hadj' with h1 | h1
        · refine ⟨s(u, b.1), ?_, by
            change s(projV huv u, projV huv b.1) = _
            rw [projV_u, projV_coe]⟩
          rw [Finset.mem_erase, SimpleGraph.mem_edgeFinset]
          refine ⟨fun h => ?_, h1⟩
          rw [Sym2.eq_iff] at h
          rcases h with ⟨_, hb⟩ | ⟨huv', _⟩
          · exact b.2 hb
          · exact huv huv'
        · refine ⟨s(v, b.1), ?_, by
            change s(projV huv v, projV huv b.1) = _
            rw [projV_v, projV_coe]⟩
          rw [Finset.mem_erase, SimpleGraph.mem_edgeFinset]
          refine ⟨fun h => ?_, h1⟩
          rw [Sym2.eq_iff] at h
          rcases h with ⟨hvu, _⟩ | ⟨_, hbu⟩
          · exact huv hvu.symm
          · exact hne (Subtype.ext hbu.symm)
      · by_cases hb : b = ⟨u, huv⟩
        · rw [hb] at hadj' ⊢
          simp only [ha, ↓reduceIte] at hadj'
          rcases hadj' with h1 | h1
          · refine ⟨s(a.1, u), ?_, by
              change s(projV huv a.1, projV huv u) = _
              rw [projV_u, projV_coe]⟩
            rw [Finset.mem_erase, SimpleGraph.mem_edgeFinset]
            refine ⟨fun h => ?_, h1⟩
            rw [Sym2.eq_iff] at h
            rcases h with ⟨_, huv'⟩ | ⟨ha', _⟩
            · exact huv huv'
            · exact a.2 ha'
          · refine ⟨s(a.1, v), ?_, by
              change s(projV huv a.1, projV huv v) = _
              rw [projV_v, projV_coe]⟩
            rw [Finset.mem_erase, SimpleGraph.mem_edgeFinset]
            refine ⟨fun h => ?_, h1⟩
            rw [Sym2.eq_iff] at h
            rcases h with ⟨hau, _⟩ | ⟨_, huv'⟩
            · exact ha (Subtype.ext hau)
            · exact huv huv'.symm
        · simp only [ha, hb, ↓reduceIte] at hadj'
          refine ⟨s(a.1, b.1), ?_, by
            change s(projV huv a.1, projV huv b.1) = _
            rw [projV_coe, projV_coe]⟩
          rw [Finset.mem_erase, SimpleGraph.mem_edgeFinset]
          refine ⟨fun h => ?_, hadj'⟩
          rw [Sym2.eq_iff] at h
          rcases h with ⟨_, hbv⟩ | ⟨hav, _⟩
          · exact b.2 hbv
          · exact a.2 hav

public section

lemma contractGraph_isTree [Fintype V] [DecidableEq V] {u v : V} (huv : u ≠ v)
    {T : SimpleGraph V} (hT : T.IsTree) (hadj : T.Adj u v) : (contractGraph huv T).IsTree := by
  classical
  rw [SimpleGraph.isTree_iff_connected_and_card]
  refine ⟨contractGraph_connected huv hT.connected, ?_⟩
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card]
  have h1 := contractGraph_card_edgeFinset huv hT hadj
  have h2 := hT.card_edgeFinset
  have h3 := card_Vc v
  omega

lemma vNeighbors_subset [Fintype V] [DecidableEq V] {u v : V} (huv : u ≠ v) {T : SimpleGraph V}
    [DecidableRel T.Adj] [DecidableRel (contractGraph huv T).Adj] :
    vNeighbors huv T ⊆ (contractGraph huv T).neighborFinset ⟨u, huv⟩ := by
  intro b hb
  simp only [vNeighbors, Finset.mem_filter, Finset.mem_univ, true_and] at hb
  rw [SimpleGraph.mem_neighborFinset]
  exact ⟨hb.1.symm, by simp [hb.2]⟩

lemma liftGraph_adj_uv [DecidableEq V] {u v : V} (huv : u ≠ v) (T' : SimpleGraph (Vc v))
    (S : Finset (Vc v)) : (liftGraph huv T' S).Adj u v :=
  Or.inl ⟨rfl, rfl⟩

lemma contract_liftGraph [DecidableEq V] {u v : V} (huv : u ≠ v) {T' : SimpleGraph (Vc v)}
    {S : Finset (Vc v)} : contractGraph huv (liftGraph huv T' S) = T' := by
  ext a b
  dsimp only [contractGraph, liftGraph]
  constructor
  · rintro ⟨hne, h⟩
    by_cases ha : a = ⟨u, huv⟩
    · rw [ha] at hne h ⊢
      simp only [↓reduceIte] at h
      rcases h with (⟨_, hbv⟩ | ⟨huv', _⟩ | ⟨_, _, hadj, _, _⟩ | ⟨huv', _⟩ | ⟨hbv, _⟩) |
          (⟨huv', _⟩ | ⟨_, hbu⟩ | ⟨hvv, _⟩ | ⟨_, _, hadj, _⟩ | ⟨hbv, _⟩)
      · exact False.elim (b.2 hbv)
      · exact False.elim (huv huv')
      · exact hadj
      · exact False.elim (huv huv')
      · exact False.elim (b.2 hbv)
      · exact False.elim (huv huv'.symm)
      · exact False.elim (hne (Subtype.ext hbu.symm))
      · exact False.elim (hvv rfl)
      · exact hadj
      · exact False.elim (b.2 hbv)
    · by_cases hb : b = ⟨u, huv⟩
      · rw [hb] at h ⊢
        simp only [ha, ↓reduceIte] at h
        rcases h with (⟨hau, huv'⟩ | ⟨hav, _⟩ | ⟨_, _, hadj, _, _⟩ | ⟨hav, _⟩ | ⟨huv', _⟩) |
            (⟨hau, _⟩ | ⟨hav, _⟩ | ⟨_, hvv, _⟩ | ⟨hav, _⟩ | ⟨_, _, hadj, _⟩)
        · exact False.elim (huv huv')
        · exact False.elim (a.2 hav)
        · exact hadj
        · exact False.elim (a.2 hav)
        · exact False.elim (huv huv')
        · exact False.elim (ha (Subtype.ext hau))
        · exact False.elim (a.2 hav)
        · exact False.elim (hvv rfl)
        · exact False.elim (a.2 hav)
        · exact T'.adj_symm hadj
      · simp only [ha, hb, ↓reduceIte] at h
        rcases h with ⟨_, hbv⟩ | ⟨hav, _⟩ | ⟨_, _, hadj, _, _⟩ | ⟨hav, _⟩ | ⟨hbv, _⟩
        · exact False.elim (b.2 hbv)
        · exact False.elim (a.2 hav)
        · exact hadj
        · exact False.elim (a.2 hav)
        · exact False.elim (b.2 hbv)
  · intro hab
    refine ⟨T'.ne_of_adj hab, ?_⟩
    by_cases ha : a = ⟨u, huv⟩
    · rw [ha] at hab ⊢
      simp only [↓reduceIte]
      by_cases hbS : b ∈ S
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨trivial, b.2, hab, hbS⟩))))
      · exact Or.inl (Or.inr (Or.inr (Or.inl ⟨huv, b.2, hab, fun _ => hbS,
          fun hb => (T'.ne_of_adj hab hb.symm).elim⟩)))
    · by_cases hb : b = ⟨u, huv⟩
      · rw [hb] at hab ⊢
        simp only [ha, ↓reduceIte]
        by_cases haS : a ∈ S
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨trivial, a.2, T'.adj_symm hab, haS⟩))))
        · exact Or.inl (Or.inr (Or.inr (Or.inl ⟨a.2, huv, hab, fun h => False.elim h,
            fun _ => haS⟩)))
      · simp only [ha, hb, ↓reduceIte]
        exact Or.inr (Or.inr (Or.inl ⟨a.2, b.2, hab, fun h => False.elim h, fun h => False.elim h⟩))

lemma vNeighbors_liftGraph [Fintype V] [DecidableEq V] {u v : V} (huv : u ≠ v)
    {T' : SimpleGraph (Vc v)} {S : Finset (Vc v)}
    (hS : S ⊆ @SimpleGraph.neighborFinset _ T' ⟨u, huv⟩ (by classical infer_instance)) :
    @vNeighbors _ _ _ _ _ huv (liftGraph huv T' S) (by classical infer_instance) = S := by
  classical
  ext b
  simp only [vNeighbors, Finset.mem_filter, Finset.mem_univ, true_and]
  dsimp only [liftGraph]
  constructor
  · rintro ⟨hne, ⟨hvu, _⟩ | ⟨_, hbu⟩ | ⟨hvv, _⟩ | ⟨_, _, _, hbS⟩ | ⟨hbv, _⟩⟩
    · exact False.elim (huv hvu.symm)
    · exact False.elim (hne (Subtype.ext hbu))
    · exact False.elim (hvv rfl)
    · exact hbS
    · exact False.elim (b.2 hbv)
  · intro hbS
    have hadj : T'.Adj ⟨u, huv⟩ b := by simpa [SimpleGraph.mem_neighborFinset] using hS hbS
    exact ⟨(T'.ne_of_adj hadj).symm, Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, b.2, hadj, hbS⟩)))⟩

lemma lift_contractGraph [Fintype V] [DecidableEq V] {u v : V} (huv : u ≠ v)
    {T : SimpleGraph V} (hT : T.IsTree) (hadj : T.Adj u v) :
    liftGraph huv (contractGraph huv T)
      (@vNeighbors _ _ _ _ _ huv T (by classical infer_instance)) = T := by
  classical
  ext x y
  simp only [liftGraph, contractGraph, vNeighbors, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨hx, hy, ⟨hne, h⟩, h1, h2⟩ |
      ⟨rfl, hy, ⟨hne, h⟩, hne', hvy⟩ | ⟨rfl, hx, ⟨hne, h⟩, hne', hvx⟩)
    · exact hadj
    · exact T.adj_symm hadj
    · by_cases hxu : (⟨x, hx⟩ : Vc v) = ⟨u, huv⟩
      · have hxu' : x = u := congrArg Subtype.val hxu
        rw [hxu] at h
        simp only [↓reduceIte] at h
        rcases h with h' | h'
        · exact hxu'.symm ▸ h'
        · exact False.elim (h1 hxu ⟨(hxu ▸ hne).symm, h'⟩)
      · by_cases hyu : (⟨y, hy⟩ : Vc v) = ⟨u, huv⟩
        · have hyu' : y = u := congrArg Subtype.val hyu
          rw [hyu] at h
          simp only [hxu, ↓reduceIte] at h
          rcases h with h' | h'
          · exact hyu'.symm ▸ h'
          · exact False.elim (h2 hyu ⟨hyu ▸ hne, T.adj_symm h'⟩)
        · simp only [hxu, hyu, ↓reduceIte] at h
          exact h
    · exact hvy
    · exact T.adj_symm hvx
  · intro hxy
    by_cases hx : x = v
    · rw [hx] at hxy ⊢
      by_cases hy : y = u
      · rw [hy]; exact Or.inr (Or.inl ⟨rfl, rfl⟩)
      · have hyv : y ≠ v := (T.ne_of_adj hxy).symm
        have hyu : (⟨y, hyv⟩ : Vc v) ≠ ⟨u, huv⟩ := fun h => hy (congrArg Subtype.val h)
        exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hyv, ⟨hyu.symm, by simp [hxy]⟩, hyu, hxy⟩)))
    · by_cases hy : y = v
      · rw [hy] at hxy ⊢
        by_cases hxu : x = u
        · rw [hxu]; exact Or.inl ⟨rfl, rfl⟩
        · have hxu' : (⟨x, hx⟩ : Vc v) ≠ ⟨u, huv⟩ := fun h => hxu (congrArg Subtype.val h)
          exact Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, hx,
            ⟨hxu'.symm, by simp [T.adj_symm hxy]⟩, hxu', T.adj_symm hxy⟩)))
      · refine Or.inr (Or.inr (Or.inl ⟨hx, hy,
            ⟨fun h => T.ne_of_adj hxy (congrArg Subtype.val h), ?_⟩, ?_, ?_⟩))
        · by_cases hxu : (⟨x, hx⟩ : Vc v) = ⟨u, huv⟩
          · have hxu' : x = u := congrArg Subtype.val hxu
            simp only [hxu, ↓reduceIte]
            exact Or.inl (hxu' ▸ hxy)
          · by_cases hyu : (⟨y, hy⟩ : Vc v) = ⟨u, huv⟩
            · have hyu' : y = u := congrArg Subtype.val hyu
              simp only [hxu, hyu, ↓reduceIte]
              exact Or.inl (hyu' ▸ hxy)
            · simp only [hxu, hyu, ↓reduceIte]
              exact hxy
        · intro hxu ⟨_, hvy⟩
          have hxu' : x = u := congrArg Subtype.val hxu
          exact no_common_neighbor_of_isTree huv hT hadj (hxu' ▸ hxy) hvy
        · intro hyu ⟨_, hvx⟩
          have hyu' : y = u := congrArg Subtype.val hyu
          exact no_common_neighbor_of_isTree huv hT hadj (hyu' ▸ T.adj_symm hxy) hvx

lemma projV_liftEdge [DecidableEq V] {u v : V} (huv : u ≠ v) (S : Finset (Vc v))
    (e : Sym2 (Vc v)) : (liftEdge huv S e).map (projV huv) = e := by
  induction e using Sym2.ind with
  | _ a b =>
    simp only [liftEdge, Sym2.lift_mk]
    split_ifs with h1 h2
    · rw [h1.1]; change s(projV huv v, projV huv b.1) = _; simp [projV_v, projV_coe]
    · rw [h2.1]; change s(projV huv a.1, projV huv v) = _; simp [projV_v, projV_coe]
    · change s(projV huv a.1, projV huv b.1) = _; simp [projV_coe]

lemma liftEdge_mem_erase [Fintype V] [DecidableEq V] {u v : V} (huv : u ≠ v)
    {T' : SimpleGraph (Vc v)} {S : Finset (Vc v)} {e : Sym2 (Vc v)}
    (he : e ∈ @SimpleGraph.edgeFinset _ T' (by classical infer_instance)) :
    liftEdge huv S e ∈
      (@SimpleGraph.edgeFinset _ (liftGraph huv T' S)
        (by classical infer_instance)).erase s(u, v) := by
  classical
  rw [SimpleGraph.mem_edgeFinset] at he
  induction e using Sym2.ind with
  | _ a b =>
    have hab : T'.Adj a b := he
    have hne : a ≠ b := T'.ne_of_adj hab
    simp only [liftEdge, Sym2.lift_mk]
    split_ifs with h1 h2
    · rw [Finset.mem_erase, SimpleGraph.mem_edgeFinset]
      refine ⟨fun heq => ?_, ?_⟩
      · rw [Sym2.eq_iff] at heq
        rcases heq with ⟨hvu, _⟩ | ⟨_, hbu⟩
        · exact huv hvu.symm
        · exact hne (h1.1.trans (Subtype.ext hbu).symm)
      · change (liftGraph huv T' S).Adj v b.1
        exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, b.2, h1.1 ▸ hab, h1.2⟩)))
    · rw [Finset.mem_erase, SimpleGraph.mem_edgeFinset]
      refine ⟨fun heq => ?_, ?_⟩
      · rw [Sym2.eq_iff] at heq
        rcases heq with ⟨hau, _⟩ | ⟨_, huv'⟩
        · exact hne ((Subtype.ext hau).trans h2.1.symm)
        · exact huv huv'.symm
      · change (liftGraph huv T' S).Adj a.1 v
        exact Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, a.2, T'.adj_symm (h2.1 ▸ hab), h2.2⟩)))
    · rw [Finset.mem_erase, SimpleGraph.mem_edgeFinset]
      refine ⟨fun heq => ?_, ?_⟩
      · rw [Sym2.eq_iff] at heq
        rcases heq with ⟨_, hbv⟩ | ⟨hav, _⟩
        · exact b.2 hbv
        · exact a.2 hav
      · change (liftGraph huv T' S).Adj a.1 b.1
        exact Or.inr (Or.inr (Or.inl ⟨a.2, b.2, hab, fun ha hbS => h1 ⟨ha, hbS⟩,
          fun hb haS => h2 ⟨hb, haS⟩⟩))

lemma exists_liftEdge_eq [Fintype V] [DecidableEq V] {u v : V} (huv : u ≠ v)
    {T' : SimpleGraph (Vc v)} {S : Finset (Vc v)} {f : Sym2 V}
    (hf : f ∈ (@SimpleGraph.edgeFinset _ (liftGraph huv T' S)
      (by classical infer_instance)).erase s(u, v)) :
    ∃ e ∈ @SimpleGraph.edgeFinset _ T' (by classical infer_instance), liftEdge huv S e = f := by
  classical
  rw [Finset.mem_erase, SimpleGraph.mem_edgeFinset] at hf
  rcases hf with ⟨hne_uv, hTf⟩
  induction f using Sym2.ind with
  | _ x y =>
    have hxy : (liftGraph huv T' S).Adj x y := hTf
    dsimp only [liftGraph] at hxy
    rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨hx, hy, hadj, h1, h2⟩ |
        ⟨rfl, hy, hadj, hyS⟩ | ⟨rfl, hx, hadj, hxS⟩
    · exact False.elim (hne_uv rfl)
    · exact False.elim (hne_uv Sym2.eq_swap)
    · refine ⟨s(⟨x, hx⟩, ⟨y, hy⟩), SimpleGraph.mem_edgeFinset.mpr hadj, ?_⟩
      dsimp only [liftEdge]
      rw [Sym2.lift_mk]
      have hc1 : ¬ ((⟨x, hx⟩ : Vc v) = ⟨u, huv⟩ ∧ (⟨y, hy⟩ : Vc v) ∈ S) := fun h => h1 h.1 h.2
      have hc2 : ¬ ((⟨y, hy⟩ : Vc v) = ⟨u, huv⟩ ∧ (⟨x, hx⟩ : Vc v) ∈ S) := fun h => h2 h.1 h.2
      simp only [hc1, hc2, ↓reduceIte]
    · refine ⟨s(⟨u, huv⟩, ⟨y, hy⟩), SimpleGraph.mem_edgeFinset.mpr hadj, ?_⟩
      simp [liftEdge, hyS]
    · refine ⟨s(⟨x, hx⟩, ⟨u, huv⟩), SimpleGraph.mem_edgeFinset.mpr (T'.adj_symm hadj), ?_⟩
      have hne : (⟨x, hx⟩ : Vc y) ≠ ⟨u, huv⟩ := (T'.ne_of_adj hadj).symm
      dsimp only [liftEdge]
      rw [Sym2.lift_mk]
      have hc1 : ¬ ((⟨x, hx⟩ : Vc y) = ⟨u, huv⟩ ∧ (⟨u, huv⟩ : Vc y) ∈ S) := fun h => hne h.1
      have hc2 : (⟨u, huv⟩ : Vc y) = ⟨u, huv⟩ ∧ (⟨x, hx⟩ : Vc y) ∈ S := ⟨rfl, hxS⟩
      simp only [hc1, hc2, and_self, ↓reduceIte]

lemma liftGraph_isTree [Fintype V] [DecidableEq V] {u v : V} (huv : u ≠ v)
    {T' : SimpleGraph (Vc v)} (hT' : T'.IsTree) {S : Finset (Vc v)} :
    (liftGraph huv T' S).IsTree := by
  classical
  have hconn : (liftGraph huv T' S).Connected := by
    refine { preconnected := fun x y => ?_, nonempty := ⟨u⟩ }
    have hstep : ∀ a b : Vc v, T'.Adj a b → (liftGraph huv T' S).Reachable a.1 b.1 := by
      intro a b hab
      by_cases ha : a = ⟨u, huv⟩
      · rw [ha] at hab ⊢
        by_cases hbS : b ∈ S
        · refine SimpleGraph.Reachable.trans (SimpleGraph.Adj.reachable (Or.inl ⟨rfl, rfl⟩))
            (SimpleGraph.Adj.reachable (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, b.2, hab, hbS⟩)))))
        · exact SimpleGraph.Adj.reachable
            (Or.inr (Or.inr (Or.inl ⟨huv, b.2, hab, fun _ => hbS,
              fun hb => (T'.ne_of_adj hab hb.symm).elim⟩)))
      · by_cases hb : b = ⟨u, huv⟩
        · rw [hb] at hab ⊢
          by_cases haS : a ∈ S
          · refine SimpleGraph.Reachable.trans
              (SimpleGraph.Adj.reachable
                (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, a.2, T'.adj_symm hab, haS⟩)))))
              (SimpleGraph.Adj.reachable (Or.inr (Or.inl ⟨rfl, rfl⟩)))
          · exact SimpleGraph.Adj.reachable
              (Or.inr (Or.inr (Or.inl ⟨a.2, huv, hab, fun h => (ha h).elim, fun _ => haS⟩)))
        · exact SimpleGraph.Adj.reachable
            (Or.inr (Or.inr (Or.inl ⟨a.2, b.2, hab, fun h => (ha h).elim, fun h => (hb h).elim⟩)))
    have hwalk : ∀ a b : Vc v, T'.Walk a b → (liftGraph huv T' S).Reachable a.1 b.1 := by
      intro a b p
      induction p with
      | nil => exact SimpleGraph.Reachable.refl _
      | cons h _ ih => exact SimpleGraph.Reachable.trans (hstep _ _ h) ih
    have hreach_u : ∀ z : V, (liftGraph huv T' S).Reachable u z := by
      intro z
      by_cases hz : z = v
      · rw [hz]; exact SimpleGraph.Adj.reachable (Or.inl ⟨rfl, rfl⟩)
      · obtain ⟨p⟩ := hT'.connected.preconnected ⟨u, huv⟩ ⟨z, hz⟩
        exact hwalk ⟨u, huv⟩ ⟨z, hz⟩ p
    exact (hreach_u x).symm.trans (hreach_u y)
  have hcard : (liftGraph huv T' S).edgeFinset.card = T'.edgeFinset.card + 1 := by
    have hmem_uv : s(u, v) ∈ (liftGraph huv T' S).edgeFinset :=
      SimpleGraph.mem_edgeFinset.mpr (liftGraph_adj_uv huv T' S)
    rw [← Finset.card_erase_add_one hmem_uv]
    congr 1
    refine (Finset.card_bij (fun e _ => liftEdge huv S e)
      (fun _ he => liftEdge_mem_erase huv he)
      (fun e₁ _ e₂ _ heq => by rw [← projV_liftEdge huv S e₁, ← projV_liftEdge huv S e₂, heq])
      (fun _ hf => by
        obtain ⟨e, he, h⟩ := exists_liftEdge_eq huv hf
        exact ⟨e, he, h⟩)).symm
  rw [SimpleGraph.isTree_iff_connected_and_card]
  refine ⟨hconn, ?_⟩
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card]
  have h2 := hT'.card_edgeFinset
  have h3 := card_Vc v
  omega

end

end MetricTSP.TreeBij
