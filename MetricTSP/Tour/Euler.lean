module

public import MetricTSP.Basic.SpanningTrees
public import MetricTSP.Basic.Tours
import TSPGap.Euler
import Mathlib.Data.Fintype.Card

/-!
# Euler tours of `T ∪ M` (Section 1, first footnote)

For a spanning tree `T` of a loopless graph `E` on a finite vertex type `V` and a perfect matching
`M` on `oddVertices T`, this file proves (see `README.md`, "Readings of the paper"):

* `even_mdeg_tree_add_matching`: every vertex has even degree in the edge multiset `T.val + M.val`.
* `connected_tree_union_matching`: the graph `(V, T ∪ M)` is connected.
* `walkEdges`, `walkCost`, `IsEulerWalk`: list-based representation of walks and closed Eulerian
  walks whose multiset of consecutive unordered pairs equals a given edge multiset.
* `walkCost_of_isEulerWalk`: any Euler walk of `T.val + M.val` has cost
  `(∑ e ∈ T, c e) + ∑ e ∈ M, c e`.
* `mem_of_isEulerWalk_tree`: any Euler walk of `T.val + M.val` (for a spanning tree `T`) visits
  every vertex of `V`.
* `exists_eulerWalk`: Euler's theorem for `T.val + M.val`, obtained by transporting
  `TSPGap.exists_eulerian_closed_walk` along `Fintype.equivFin V`.
-/

@[expose] public section

namespace MetricTSP

open Finset

/-! ## Multiset degree and parity of `T + M` -/

section MultisetDegree

variable {V : Type*} [DecidableEq V]

/-- The degree of vertex `v` in an edge multiset `M : Multiset (Sym2 V)`. -/
def mdeg (M : Multiset (Sym2 V)) (v : V) : ℕ :=
  Multiset.card (M.filter fun e => v ∈ e)

theorem mdeg_add (M N : Multiset (Sym2 V)) (v : V) :
    mdeg (M + N) v = mdeg M v + mdeg N v := by
  unfold mdeg
  rw [Multiset.filter_add, Multiset.card_add]

theorem mdeg_finset_val (F : Finset (Sym2 V)) (v : V) :
    mdeg F.val v = degreeIn F v := rfl

/-- For any edge set `T` and perfect matching `M` on `oddVertices T`, every vertex has even degree
in the edge multiset `T.val + M.val`. -/
theorem even_mdeg_tree_add_matching [Fintype V] {T M : Finset (Sym2 V)}
    (hM : IsPerfectMatchingOn (oddVertices T) M) (v : V) :
    Even (mdeg (T.val + M.val) v) := by
  rw [mdeg_add, mdeg_finset_val, mdeg_finset_val]
  by_cases hv : v ∈ oddVertices T
  · have hT_odd : Odd (degreeIn T v) := (mem_filter.mp hv).2
    have hM_one : degreeIn M v = 1 := hM.2 v hv
    rw [hM_one]
    rcases hT_odd with ⟨k, hk⟩
    exact ⟨k + 1, by omega⟩
  · have hT_even : Even (degreeIn T v) := by
      have : ¬ Odd (degreeIn T v) := fun h => hv (mem_filter.mpr ⟨mem_univ v, h⟩)
      exact Nat.not_odd_iff_even.mp this
    have hM_zero : degreeIn M v = 0 := by
      unfold degreeIn
      rw [card_eq_zero, filter_eq_empty_iff]
      intro e he hve
      exact hv ((hM.1 e he).2 v hve)
    rw [hM_zero, add_zero]
    exact hT_even

/-- If `T` is a spanning tree of `E`, then `T ∪ M` is connected (for any `M`). -/
theorem connected_tree_union_matching [Fintype V] {E T M : Finset (Sym2 V)}
    (hT : IsSpanningTree E T) :
    (SimpleGraph.fromEdgeSet (((T ∪ M : Finset (Sym2 V)) : Set (Sym2 V)))).Connected := by
  have hsub : SimpleGraph.fromEdgeSet (T : Set (Sym2 V)) ≤
      SimpleGraph.fromEdgeSet (((T ∪ M : Finset (Sym2 V)) : Set (Sym2 V))) := by
    intro u v huv
    rw [SimpleGraph.fromEdgeSet_adj] at huv ⊢
    exact ⟨Finset.mem_coe.mpr (mem_union_left M (Finset.mem_coe.mp huv.1)), huv.2⟩
  exact hT.2.connected.mono hsub

end MultisetDegree

/-! ## Walks as lists of vertices and Euler's theorem -/

section EulerWalk

variable {V : Type*}

/-- The consecutive unordered edges `s(u, v)` traversed by a list of vertices. -/
def walkEdges : List V → List (Sym2 V)
  | [] => []
  | [_] => []
  | u :: v :: rest => s(u, v) :: walkEdges (v :: rest)

@[simp]
theorem walkEdges_nil : walkEdges ([] : List V) = [] := rfl

@[simp]
theorem walkEdges_singleton (u : V) : walkEdges [u] = [] := rfl

@[simp]
theorem walkEdges_cons_cons (u v : V) (rest : List V) :
    walkEdges (u :: v :: rest) = s(u, v) :: walkEdges (v :: rest) := rfl

theorem walkEdges_map {W : Type*} (f : V → W) :
    ∀ l : List V, walkEdges (l.map f) = (walkEdges l).map (Sym2.map f)
  | [] => rfl
  | [_] => rfl
  | u :: v :: rest => by
    rw [List.map_cons, List.map_cons, walkEdges_cons_cons, walkEdges_cons_cons, List.map_cons]
    congr 1
    exact walkEdges_map f (v :: rest)

theorem mem_of_mem_walkEdges :
    ∀ {l : List V} {e : Sym2 V} {v : V}, e ∈ walkEdges l → v ∈ e → v ∈ l
  | [], _, _, h, _ => absurd h (by simp)
  | [_], _, _, h, _ => absurd h (by simp)
  | a :: b :: rest, e, v, he, hve => by
    rcases List.mem_cons.mp he with rfl | he'
    · rcases Sym2.mem_iff.mp hve with rfl | rfl
      · exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem a (List.mem_cons_self ..)
    · exact List.mem_cons_of_mem a (mem_of_mem_walkEdges he' hve)

/-- The cost of a walk given as a list of vertices: the sum of the edge costs of its consecutive
pairs. -/
def walkCost (c : Sym2 V → ℝ) (w : List V) : ℝ :=
  ((walkEdges w).map c).sum

@[simp]
theorem walkCost_nil (c : Sym2 V → ℝ) : walkCost c [] = 0 := rfl

@[simp]
theorem walkCost_singleton (c : Sym2 V → ℝ) (u : V) : walkCost c [u] = 0 := rfl

@[simp]
theorem walkCost_cons_cons (c : Sym2 V → ℝ) (u v : V) (rest : List V) :
    walkCost c (u :: v :: rest) = c s(u, v) + walkCost c (v :: rest) := rfl

/-- A list of vertices `w` is a closed Euler walk for an edge multiset `M` if it is nonempty,
starts and ends at the same vertex, and the multiset of its consecutive unordered pairs equals `M`. -/
def IsEulerWalk (M : Multiset (Sym2 V)) (w : List V) : Prop :=
  w ≠ [] ∧ w.head? = w.getLast? ∧ (walkEdges w : Multiset (Sym2 V)) = M

/-- Any Euler walk of `T.val + M.val` has cost `(∑ e ∈ T, c e) + ∑ e ∈ M, c e`. -/
theorem walkCost_of_isEulerWalk (c : Sym2 V → ℝ) {T M : Finset (Sym2 V)} {w : List V}
    (hw : IsEulerWalk (T.val + M.val) w) :
    walkCost c w = (∑ e ∈ T, c e) + ∑ e ∈ M, c e := by
  unfold walkCost
  have h1 : ((walkEdges w).map c).sum = ((walkEdges w : Multiset (Sym2 V)).map c).sum := rfl
  rw [h1, hw.2.2, Multiset.map_add, Multiset.sum_add, Finset.sum_eq_multiset_sum,
    Finset.sum_eq_multiset_sum]

/-- Any Euler walk of `T.val + M.val`, where `T` is a spanning tree of a loopless graph `E`,
visits every vertex of `V`. -/
theorem mem_of_isEulerWalk_tree [Fintype V] [DecidableEq V] {E T M : Finset (Sym2 V)}
    (hT : IsSpanningTree E T) {w : List V} (hw : IsEulerWalk (T.val + M.val) w) (v : V) :
    v ∈ w := by
  obtain ⟨u, rest, rfl⟩ : ∃ u rest, w = u :: rest := List.exists_cons_of_ne_nil hw.1
  by_cases huv : v = u
  · subst huv; exact List.mem_cons_self ..
  · obtain ⟨q⟩ := hT.2.connected.preconnected v u
    cases q with
    | nil => exact absurd rfl huv
    | @cons _ z _ hadj _ =>
      have hTz : s(v, z) ∈ T :=
        Finset.mem_coe.mp ((SimpleGraph.fromEdgeSet_adj (s := (T : Set (Sym2 V)))).mp hadj).1
      have hmem : s(v, z) ∈ walkEdges (u :: rest) := by
        rw [← Multiset.mem_coe, hw.2.2, Multiset.mem_add]
        exact Or.inl (Finset.mem_val.mpr hTz)
      exact mem_of_mem_walkEdges hmem (Sym2.mem_mk_left v z)

/-- Helper: `walkEdges W.support = W.edges` for any `SimpleGraph.Walk`. -/
private theorem walkEdges_support {G : SimpleGraph V} {u v : V} (W : G.Walk u v) :
    walkEdges W.support = W.edges := by
  induction W with
  | nil => rfl
  | @cons a b c h p ih =>
    rw [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.edges_cons]
    have hsup : p.support = b :: p.support.tail := (SimpleGraph.Walk.cons_tail_support p).symm
    conv_lhs => rw [hsup, walkEdges_cons_cons, ← hsup]
    rw [ih]

/-- **Euler's theorem for `T + M`** (Section 1, first footnote):
for a spanning tree `T` of a loopless graph `E` on `V` and a perfect matching `M` on
`oddVertices T`, there is a closed walk `w : List V` using each edge of `T.val + M.val`
exactly once (`IsEulerWalk (T.val + M.val) w`). -/
theorem exists_eulerWalk [Fintype V] [DecidableEq V] {E T M : Finset (Sym2 V)}
    (hE : ∀ e ∈ E, ¬ e.IsDiag) (hT : IsSpanningTree E T)
    (hM : IsPerfectMatchingOn (oddVertices T) M) :
    ∃ w : List V, IsEulerWalk (T.val + M.val) w := by
  classical
  set n := Fintype.card V
  set φ : V ≃ Fin n := Fintype.equivFin V
  have hTdiag : ∀ e ∈ T, ¬ e.IsDiag := fun e he => hE e (hT.1 he)
  -- Transport `T` and `M` along `φ` to `Fin n`.
  set T' : Finset (Sym2 (Fin n)) := T.image (Sym2.map φ)
  set M' : Finset (Sym2 (Fin n)) := M.image (Sym2.map φ)
  have hmap_inj : Function.Injective (Sym2.map φ) := Sym2.map.injective φ.injective
  have hT'_diag : ∀ e ∈ T', ¬ e.IsDiag := by
    intro e he
    rcases mem_image.mp he with ⟨e₀, he₀, rfl⟩
    induction e₀ using Sym2.ind with
    | _ a b =>
      have hab : a ≠ b := Sym2.mk_isDiag_iff.not.mp (hTdiag _ he₀)
      change ¬ s(φ a, φ b).IsDiag
      rw [Sym2.mk_isDiag_iff]
      exact fun h => hab (φ.injective h)
  have hM'_diag : ∀ e ∈ M', ¬ e.IsDiag := by
    intro e he
    rcases mem_image.mp he with ⟨e₀, he₀, rfl⟩
    induction e₀ using Sym2.ind with
    | _ a b =>
      have hab : a ≠ b := Sym2.mk_isDiag_iff.not.mp (hM.1 _ he₀).1
      change ¬ s(φ a, φ b).IsDiag
      rw [Sym2.mk_isDiag_iff]
      exact fun h => hab (φ.injective h)
  -- `T'` is a `TSPGap.IsSpanningTree n T'`.
  have hT'_card : T'.card = n - 1 := by
    rw [card_image_of_injective T hmap_inj]
    set GT := SimpleGraph.fromEdgeSet (T : Set (Sym2 V))
    have hedge : GT.edgeFinset = T := by
      ext e
      simp only [GT, SimpleGraph.mem_edgeFinset, SimpleGraph.edgeSet_fromEdgeSet, Set.mem_sdiff,
        Finset.mem_coe]
      exact ⟨And.left, fun he => ⟨he, hTdiag e he⟩⟩
    have hcard := hT.2.card_edgeFinset
    rw [hedge] at hcard
    omega
  have hT'_conn : (SimpleGraph.fromEdgeSet (T' : Set (Sym2 (Fin n)))).Connected := by
    have hiso : SimpleGraph.fromEdgeSet (T : Set (Sym2 V)) ≃g
        SimpleGraph.fromEdgeSet (T' : Set (Sym2 (Fin n))) :=
      { toEquiv := φ
        map_rel_iff' := by
          intro a b
          simp only [SimpleGraph.fromEdgeSet_adj, Finset.mem_coe, T', mem_image]
          constructor
          · rintro ⟨⟨e₀, he₀, heq⟩, hab⟩
            have hne : a ≠ b := fun h => hab (by rw [h])
            have he₀' : e₀ = s(a, b) := by
              apply hmap_inj
              exact heq
            rw [← he₀']
            exact ⟨he₀, hne⟩
          · rintro ⟨habT, hne⟩
            exact ⟨⟨s(a, b), habT, rfl⟩, fun h => hne (φ.injective h)⟩ }
    exact hiso.connected_iff.mp hT.2.connected
  have hT'_span : TSPGap.IsSpanningTree n T' := ⟨hT'_diag, hT'_card, hT'_conn⟩
  -- Every vertex has even `TSPGap.mdeg` in `T'.val + M'.val`.
  have hTM'_diag : ∀ e ∈ (T'.val + M'.val : Multiset (Sym2 (Fin n))), ¬ e.IsDiag := by
    intro e he
    rcases Multiset.mem_add.mp he with h | h
    · exact hT'_diag e (Finset.mem_val.mp h)
    · exact hM'_diag e (Finset.mem_val.mp h)
  have hmdeg_eq : ∀ z : Fin n,
      TSPGap.mdeg (T'.val + M'.val) z = mdeg (T.val + M.val) (φ.symm z) := by
    intro z
    rw [TSPGap.mdeg_add, mdeg_add]
    have hdeg_img : ∀ F : Finset (Sym2 V),
        TSPGap.mdeg (F.image (Sym2.map φ)).val z = mdeg F.val (φ.symm z) := by
      intro F
      change ((F.image (Sym2.map φ)).filter fun e => z ∈ e).card =
        (F.filter fun e => φ.symm z ∈ e).card
      refine Finset.card_bij (fun e _ => Sym2.map φ.symm e) ?_ ?_ ?_
      · intro e he
        rcases mem_filter.mp he with ⟨heImg, hze⟩
        rcases mem_image.mp heImg with ⟨e₀, he₀, rfl⟩
        have hcomp : Sym2.map φ.symm (Sym2.map φ e₀) = e₀ := by
          rw [Sym2.map_map]; simp
        rw [hcomp]
        refine mem_filter.mpr ⟨he₀, ?_⟩
        induction e₀ using Sym2.ind with
        | _ a b =>
          rcases Sym2.mem_iff.mp hze with h1 | h2
          · rw [h1, Equiv.symm_apply_apply]; exact Sym2.mem_mk_left _ _
          · rw [h2, Equiv.symm_apply_apply]; exact Sym2.mem_mk_right _ _
      · intro e₁ _ e₂ _ h
        exact Sym2.map.injective φ.symm.injective h
      · intro e₀ he₀
        rcases mem_filter.mp he₀ with ⟨he₀F, hze₀⟩
        refine ⟨Sym2.map φ e₀, ?_, by rw [Sym2.map_map]; simp⟩
        refine mem_filter.mpr ⟨mem_image.mpr ⟨e₀, he₀F, rfl⟩, ?_⟩
        induction e₀ using Sym2.ind with
        | _ a b =>
          rcases Sym2.mem_iff.mp hze₀ with h1 | h2
          · have : z = φ a := by rw [← Equiv.apply_symm_apply φ z, h1]
            rw [this]; exact Sym2.mem_mk_left _ _
          · have : z = φ b := by rw [← Equiv.apply_symm_apply φ z, h2]
            rw [this]; exact Sym2.mem_mk_right _ _
    rw [hdeg_img T, hdeg_img M]
  have hev' : ∀ z : Fin n, Even (TSPGap.mdeg (T'.val + M'.val) z) := by
    intro z
    rw [hmdeg_eq z]
    exact even_mdeg_tree_add_matching hM (φ.symm z)
  obtain ⟨v', W', hW'⟩ :=
    TSPGap.exists_eulerian_closed_walk (T'.val + M'.val) hTM'_diag hev' hT'_span
      (Multiset.le_add_right _ _)
  -- Transport `W'.support` back to `V` via `φ.symm`.
  refine ⟨W'.support.map φ.symm, ?_, ?_, ?_⟩
  · simp
  · have hhead : W'.support.head? = some v' := by
      rw [← SimpleGraph.Walk.cons_tail_support W']; rfl
    have hlast : W'.support.getLast? = some v' := by
      rw [List.getLast?_eq_some_getLast (by simp), SimpleGraph.Walk.getLast_support]
    rw [List.head?_map, List.getLast?_map, hhead, hlast]
  · rw [walkEdges_map, walkEdges_support]
    have hcoe : ((W'.edges.map (Sym2.map φ.symm) : List (Sym2 V)) : Multiset (Sym2 V)) =
        (W'.edges : Multiset (Sym2 (Fin n))).map (Sym2.map φ.symm) := rfl
    rw [hcoe, hW', Multiset.map_add]
    have hmap_back : ∀ F : Finset (Sym2 V),
        (F.image (Sym2.map φ)).val.map (Sym2.map φ.symm) = F.val := by
      intro F
      rw [Finset.image_val_of_injOn (fun _ _ _ _ h => hmap_inj h), Multiset.map_map]
      have hid : Sym2.map φ.symm ∘ Sym2.map φ = id := by
        funext e; simp [Function.comp, Sym2.map_map]
      rw [hid, Multiset.map_id]
    rw [hmap_back T, hmap_back M]

end EulerWalk

end MetricTSP
