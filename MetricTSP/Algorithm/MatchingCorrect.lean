module

public import MetricTSP.Algorithm.Matching
public import MetricTSP.Tour.Instance
import MetricTSP.Tour.Matching
import Papers.arxiv_2002_10627.Blossom.Correctness
import Mathlib.Data.List.GetD

/-!
# Correctness of `minMatching`

This file proves `MetricTSP.minMatching_spec`: for any cost matrix `c : Fin n → Fin n → ℕ`, any
even-sized vertex set `O : Finset (Fin n)`, and any duplicate-free list `l` enumerating `O`,
the edge set `M := matchingEdges n (minMatching (instanceList c) (l.map Fin.val))` is a perfect
matching on `O` of cost `minMatchingCost (symCost c) O`.

No metric or symmetry assumption on `c` is needed because `c` takes values in `ℕ` (nonnegative)
and `minMatchingInst` symmetrizes off-diagonal entries as `min (c u v) (c v u)`, matching
`symCost c`.

## Proof outline

1. Relate `instanceList c` indexing and sum to `c u v` and `∑ u, ∑ v, c u v`.
2. Show that `pmInst := minMatchingInst (instanceList c) (l.map Fin.val)` encodes the complete
   graph on `Fin pmInst.cost.length` with edge weights matching `symCost c` along the bijection
   `i ↦ l[i]`.
3. Bridge `IsPerfectMatchingOn O` with `(pmGraph pmInst).Subgraph.IsPerfectMatching` and
   `pmSubgraphCost`, and show every perfect matching on `O` has cost at most `pmInst.budget`,
   giving `HasPerfectMatchingOfCostLe pmInst`.
4. Invoke `edmondsFinalState_spec`, `optimal_of_complementary_slackness`,
   `two_mul_pmSubgraphCost_subgraphOfMate`, and `weak_duality` from `arxiv-2002-10627` to conclude
   that `edmondsFinalState pmInst` terminates with `done = some true` and produces an optimal
   perfect matching on `O`.
-/

namespace MetricTSP

open Finset Papers.arxiv_2002_10627

/-! ## Indexing and sum of `instanceList` -/

private lemma length_flatMap_const {α β : Type*} (l : List α) (f : α → List β) (m : ℕ)
    (hlen : ∀ a ∈ l, (f a).length = m) :
    (l.flatMap f).length = l.length * m := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.flatMap_cons, List.length_append, hlen a (List.mem_cons_self ..),
      ih (fun b hb => hlen b (List.mem_cons_of_mem _ hb)), List.length_cons]
    ring

private lemma getElem_flatMap_const {α β : Type*} (l : List α) (f : α → List β) (m : ℕ)
    (hlen : ∀ a ∈ l, (f a).length = m) {i j : ℕ} (hi : i < l.length) (hj : j < m) :
    (l.flatMap f)[i * m + j]'(by
      rw [length_flatMap_const l f m hlen]
      have h1 : (i + 1) * m ≤ l.length * m := Nat.mul_le_mul_right m hi
      rw [Nat.add_mul, Nat.one_mul] at h1
      omega) =
      (f (l[i]'hi))[j]'(by rw [hlen _ (List.getElem_mem hi)]; exact hj) := by
  induction l generalizing i with
  | nil => simp at hi
  | cons a t ih =>
    have ha : (f a).length = m := hlen a (List.mem_cons_self ..)
    have ht : ∀ b ∈ t, (f b).length = m := fun b hb => hlen b (List.mem_cons_of_mem _ hb)
    cases i with
    | zero =>
      simp only [Nat.zero_mul, Nat.zero_add, List.flatMap_cons, List.getElem_cons_zero]
      rw [List.getElem_append_left (by omega)]
    | succ k =>
      have hk : k < t.length := by simpa using hi
      simp only [List.flatMap_cons, List.getElem_cons_succ]
      rw [List.getElem_append_right (by rw [ha, Nat.add_mul, Nat.one_mul]; omega)]
      have hidx : (k + 1) * m + j - (f a).length = k * m + j := by
        rw [ha, Nat.add_mul, Nat.one_mul]; omega
      simp only [hidx]
      exact ih ht hk

private lemma instanceList_length {n : ℕ} (c : Fin n → Fin n → ℕ) :
    (instanceList c).length = n * n + 1 := by
  unfold instanceList
  rw [List.length_cons, length_flatMap_const _ _ n (fun u _ => by simp), List.length_finRange]

private lemma instanceList_getD_zero {n : ℕ} (c : Fin n → Fin n → ℕ) :
    (instanceList c).getD 0 0 = n := by
  simp [instanceList]

private lemma instanceList_getD_entry {n : ℕ} (c : Fin n → Fin n → ℕ) (u v : Fin n) :
    (instanceList c).getD (1 + u.val * n + v.val) 0 = c u v := by
  have hlen : (instanceList c).length = n * n + 1 := instanceList_length c
  have hlt : 1 + u.val * n + v.val < (instanceList c).length := by
    rw [hlen]
    have h1 : (u.val + 1) * n ≤ n * n := Nat.mul_le_mul_right n u.isLt
    rw [Nat.add_mul, Nat.one_mul] at h1
    omega
  rw [List.getD_eq_getElem _ _ hlt]
  have hidx : 1 + u.val * n + v.val = (u.val * n + v.val) + 1 := by omega
  simp only [hidx, instanceList, List.getElem_cons_succ]
  have hget := getElem_flatMap_const (List.finRange n)
    (fun a => (List.finRange n).map fun b => c a b) n (fun _ _ => by simp)
    (i := u.val) (j := v.val) (by rw [List.length_finRange]; exact u.isLt) v.isLt
  simpa only [List.getElem_finRange, List.getElem_map, Fin.cast_mk, Fin.eta] using hget

private lemma list_sum_flatMap {α : Type*} (l : List α) (f : α → List ℕ) :
    (l.flatMap f).sum = (l.map fun a => (f a).sum).sum := by
  induction l with
  | nil => simp
  | cons a t ih => simp [List.flatMap_cons, List.sum_append, ih]

private lemma list_sum_map_finRange {n : ℕ} (g : Fin n → ℕ) :
    ((List.finRange n).map g).sum = ∑ x : Fin n, g x := by
  rw [Fin.sum_univ_def]

private lemma sum_le_instanceList_sum {n : ℕ} (c : Fin n → Fin n → ℕ) :
    (∑ u : Fin n, ∑ v : Fin n, c u v) ≤ (instanceList c).sum := by
  unfold instanceList
  rw [List.sum_cons, list_sum_flatMap]
  have hinner : ((List.finRange n).map fun u => ((List.finRange n).map fun v => c u v).sum).sum =
      ∑ u : Fin n, ∑ v : Fin n, c u v := by
    rw [list_sum_map_finRange]
    exact Finset.sum_congr rfl fun u _ => list_sum_map_finRange (c u)
  rw [hinner]
  omega

private lemma filter_map_val_eq {n : ℕ} (l : List (Fin n)) :
    (l.map Fin.val).filter (fun v => decide (v < n)) = l.map Fin.val := by
  rw [List.filter_eq_self]
  intro v hv
  rcases List.mem_map.mp hv with ⟨x, _, rfl⟩
  exact decide_eq_true x.isLt

/-! ## Bridging `minMatchingInst` with `symCost` and `pmGraph` -/

section Bridge

variable {n : ℕ} (c : Fin n → Fin n → ℕ) {l : List (Fin n)}

private abbrev mkInst (c : Fin n → Fin n → ℕ) (l : List (Fin n)) : MinWeightPMInst :=
  minMatchingInst (instanceList c) (l.map Fin.val)

private lemma mkInst_cost_length (c : Fin n → Fin n → ℕ) (l : List (Fin n)) :
    (mkInst c l).cost.length = l.length := by
  simp [mkInst, minMatchingInst]

private lemma mkInst_budget (c : Fin n → Fin n → ℕ) (l : List (Fin n)) :
    (mkInst c l).budget = (instanceList c).sum := rfl

/-- The city in `Fin n` corresponding to index `i` of `mkInst c l`. -/
private def vertAt (c : Fin n → Fin n → ℕ) (l : List (Fin n))
    (i : Fin (mkInst c l).cost.length) : Fin n :=
  l[i.1]'(by rw [← mkInst_cost_length c l]; exact i.2)

private lemma vertAt_injective (hnd : l.Nodup) : Function.Injective (vertAt c l) := by
  intro i j hij
  unfold vertAt at hij
  exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp hij)

private lemma vertAt_mem (i : Fin (mkInst c l).cost.length) : vertAt c l i ∈ l :=
  List.getElem_mem _

private lemma exists_vertAt_of_mem {v : Fin n} (hv : v ∈ l) :
    ∃ i : Fin (mkInst c l).cost.length, vertAt c l i = v := by
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hv
  exact ⟨⟨k, by rw [mkInst_cost_length]; exact hk⟩, rfl⟩

private lemma getD_map_val_eq (i : Fin (mkInst c l).cost.length) :
    (l.map Fin.val).getD i.1 0 = (vertAt c l i).val := by
  have hi : i.1 < l.length := by rw [← mkInst_cost_length c l]; exact i.2
  rw [List.getD_eq_getElem _ _ (by simp [hi]), List.getElem_map]
  rfl

private lemma mkInst_cost_getD (i j : Fin (mkInst c l).cost.length) :
    ((mkInst c l).cost.getD i.1 []).getD j.1 none =
      if i = j then none
      else some (min (c (vertAt c l i) (vertAt c l j)) (c (vertAt c l j) (vertAt c l i))) := by
  have hi : i.1 < l.length := by rw [← mkInst_cost_length c l]; exact i.2
  have hj : j.1 < l.length := by rw [← mkInst_cost_length c l]; exact j.2
  have hrow : ((mkInst c l).cost.getD i.1 []).getD j.1 none =
      if i.1 = j.1 then none
      else some (min
        ((instanceList c).getD (1 + (l[i.1]'hi).val * (instanceList c).getD 0 0 + (l[j.1]'hj).val) 0)
        ((instanceList c).getD (1 + (l[j.1]'hj).val * (instanceList c).getD 0 0 + (l[i.1]'hi).val) 0)) := by
    change (((l.map Fin.val).zipIdx.map fun p =>
      (l.map Fin.val).zipIdx.map fun q =>
        if p.2 = q.2 then none
        else some (min
          ((instanceList c).getD (1 + p.1 * (instanceList c).getD 0 0 + q.1) 0)
          ((instanceList c).getD (1 + q.1 * (instanceList c).getD 0 0 + p.1) 0))).getD i.1 []).getD j.1 none = _
    rw [List.getD_eq_getElem _ [] (by simp [hi]), List.getElem_map, List.getElem_zipIdx]
    rw [List.getD_eq_getElem _ none (by simp [hj]), List.getElem_map, List.getElem_zipIdx]
    simp only [List.getElem_map, zero_add]
  rw [hrow, instanceList_getD_zero]
  by_cases hij : i = j
  · subst hij; simp
  · have hne : i.1 ≠ j.1 := fun h => hij (Fin.ext h)
    simp only [hij, hne, ↓reduceIte]
    rw [instanceList_getD_entry, instanceList_getD_entry]
    rfl

private lemma mkInst_costTableGet (i j : Fin (mkInst c l).cost.length) :
    costTableGet (mkInst c l).cost i.1 j.1 =
      if i = j then none
      else some (min (c (vertAt c l i) (vertAt c l j)) (c (vertAt c l j) (vertAt c l i))) := by
  by_cases hle : i.1 ≤ j.1
  · rw [costTableGet_of_le _ hle, mkInst_cost_getD]
  · rw [costTableGet_of_gt _ (by omega), mkInst_cost_getD]
    by_cases hij : i = j
    · subst hij; simp
    · have hji : j ≠ i := Ne.symm hij
      simp only [hij, hji, ↓reduceIte, min_comm]

private lemma mkInst_adj_iff (i j : Fin (mkInst c l).cost.length) :
    (pmGraph (mkInst c l)).Adj i j ↔ i ≠ j := by
  rw [pmGraph_adj_iff, mkInst_costTableGet]
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij]

private lemma mkInst_edgeWeight_cast (hnd : l.Nodup) (i j : Fin (mkInst c l).cost.length) :
    (pmEdgeWeight (mkInst c l) s(i, j) : ℝ) = symCost c s(vertAt c l i, vertAt c l j) := by
  rw [pmEdgeWeight_mk, mkInst_costTableGet]
  by_cases hij : i = j
  · subst hij; simp [symCost]
  · have hne : vertAt c l i ≠ vertAt c l j := fun h => hij (vertAt_injective c hnd h)
    simp [hij, hne, symCost]

private lemma mkInst_edgeWeight_le (i j : Fin (mkInst c l).cost.length) :
    pmEdgeWeight (mkInst c l) s(i, j) ≤ c (vertAt c l i) (vertAt c l j) := by
  rw [pmEdgeWeight_mk, mkInst_costTableGet]
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij]

/-! ## Bridging `IsPerfectMatchingOn` and `pmGraph` subgraphs -/

/-- Convert a perfect matching `M` on `O` to a perfect matching subgraph of `pmGraph (mkInst c l)`. -/
private def subgraphOfPM (l : List (Fin n)) {O : Finset (Fin n)} {M : Finset (Sym2 (Fin n))}
    (hM : IsPerfectMatchingOn O M) :
    (pmGraph (mkInst c l)).Subgraph where
  verts := Set.univ
  Adj i j := s(vertAt c l i, vertAt c l j) ∈ M
  adj_sub {i j} hij := by
    rw [mkInst_adj_iff]
    intro heq
    subst heq
    exact (hM.1 _ hij).1 (Sym2.mk_isDiag_iff.mpr rfl)
  edge_vert _ := Set.mem_univ _
  symm := ⟨fun {i j} hij => by rwa [Sym2.eq_swap]⟩

private lemma subgraphOfPM_isPerfectMatching {O : Finset (Fin n)} (hnd : l.Nodup)
    (hlO : l.toFinset = O) {M : Finset (Sym2 (Fin n))} (hM : IsPerfectMatchingOn O M) :
    (subgraphOfPM c l hM).IsPerfectMatching := by
  rw [SimpleGraph.Subgraph.isPerfectMatching_iff]
  intro i
  have hiO : vertAt c l i ∈ O := hlO ▸ List.mem_toFinset.mpr (vertAt_mem c i)
  have hdeg : (M.filter fun e => vertAt c l i ∈ e).card = 1 := hM.2 (vertAt c l i) hiO
  obtain ⟨e, he_eq⟩ := Finset.card_eq_one.mp hdeg
  have he_mem : e ∈ M.filter (fun e => vertAt c l i ∈ e) := by rw [he_eq]; exact mem_singleton_self e
  rcases mem_filter.mp he_mem with ⟨heM, hvi⟩
  obtain ⟨w, hw⟩ := Sym2.mem_iff_exists.mp hvi
  have hwO : w ∈ O := (hM.1 e heM).2 w (hw ▸ Sym2.mem_mk_right _ _)
  obtain ⟨j, hj⟩ := exists_vertAt_of_mem c (List.mem_toFinset.mp (hlO.symm ▸ hwO))
  refine ⟨j, ?_, fun k hk => ?_⟩
  · change s(vertAt c l i, vertAt c l j) ∈ M
    rwa [hj, ← hw]
  · change s(vertAt c l i, vertAt c l k) ∈ M at hk
    have hk_filt : s(vertAt c l i, vertAt c l k) ∈ M.filter (fun e => vertAt c l i ∈ e) :=
      mem_filter.mpr ⟨hk, Sym2.mem_mk_left _ _⟩
    rw [he_eq, mem_singleton] at hk_filt
    have hpair : s(vertAt c l i, vertAt c l k) = s(vertAt c l i, vertAt c l j) := by
      rw [hk_filt, hw, hj]
    rcases Sym2.eq_iff.mp hpair with ⟨_, hkj⟩ | ⟨_, hki⟩
    · exact vertAt_injective c hnd hkj
    · exfalso
      have hdiag : s(vertAt c l i, vertAt c l k).IsDiag := Sym2.mk_isDiag_iff.mpr hki.symm
      exact (hM.1 _ hk).1 hdiag

private lemma subgraphOfPM_cost_cast {O : Finset (Fin n)} (hnd : l.Nodup)
    (hlO : l.toFinset = O) {M : Finset (Sym2 (Fin n))} (hM : IsPerfectMatchingOn O M) :
    (pmSubgraphCost (mkInst c l) (subgraphOfPM c l hM) : ℝ) = ∑ e ∈ M, symCost c e := by
  classical
  set S := subgraphOfPM c l hM
  rw [pmSubgraphCost_eq, Nat.cast_sum]
  refine Finset.sum_bij (fun e _ => e.map (vertAt c l)) ?_ ?_ ?_ ?_
  · intro e he
    induction e using Sym2.ind with
    | _ i j =>
      have hadj : S.Adj i j := SimpleGraph.Subgraph.mem_edgeSet.mp (Set.mem_toFinset.mp he)
      exact hadj
  · intro e₁ _ e₂ _ heq
    exact Sym2.map.injective (vertAt_injective c hnd) heq
  · intro e heM
    induction e using Sym2.ind with
    | _ u v =>
      have huO : u ∈ O := (hM.1 _ heM).2 u (Sym2.mem_mk_left _ _)
      have hvO : v ∈ O := (hM.1 _ heM).2 v (Sym2.mem_mk_right _ _)
      obtain ⟨i, hi⟩ := exists_vertAt_of_mem c (List.mem_toFinset.mp (hlO.symm ▸ huO))
      obtain ⟨j, hj⟩ := exists_vertAt_of_mem c (List.mem_toFinset.mp (hlO.symm ▸ hvO))
      refine ⟨s(i, j), Set.mem_toFinset.mpr ?_, by simp [hi, hj]⟩
      rw [SimpleGraph.Subgraph.mem_edgeSet]
      change s(vertAt c l i, vertAt c l j) ∈ M
      rwa [hi, hj]
  · intro e _
    induction e using Sym2.ind with
    | _ i j =>
      exact mkInst_edgeWeight_cast c hnd i j

private lemma pmSubgraphCost_le_budget (hnd : l.Nodup)
    {S : (pmGraph (mkInst c l)).Subgraph} (hS : S.IsPerfectMatching) :
    pmSubgraphCost (mkInst c l) S ≤ (mkInst c l).budget := by
  obtain ⟨f, _, _, _, h2⟩ := exists_involution_of_isPerfectMatching (mkInst c l) hS
  have hsum1 : ∑ i : Fin (mkInst c l).cost.length, pmEdgeWeight (mkInst c l) s(i, f i) ≤
      ∑ i : Fin (mkInst c l).cost.length, ∑ v : Fin n, c (vertAt c l i) v := by
    refine Finset.sum_le_sum fun i _ => ?_
    exact (mkInst_edgeWeight_le c i (f i)).trans
      (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ (vertAt c l (f i))))
  have hsum2 : (∑ i : Fin (mkInst c l).cost.length, ∑ v : Fin n, c (vertAt c l i) v) ≤
      ∑ u : Fin n, ∑ v : Fin n, c u v := by
    rw [← Finset.sum_image (f := fun u : Fin n => ∑ v : Fin n, c u v)
      (g := vertAt c l) (fun i _ j _ hij => vertAt_injective c hnd hij)]
    exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  have hsum3 := sum_le_instanceList_sum c
  rw [mkInst_budget]
  omega

/-- Membership in `matchingEdges n (extractMatchedPairs (l.map Fin.val) mate)` for a valid
perfect matching vector `mate`. -/
private lemma mem_matchingEdges_extractMatchedPairs (mate : List (Option ℕ))
    (hpm : IsPerfectMatchingVec (mkInst c l) mate) (e : Sym2 (Fin n)) :
    e ∈ matchingEdges n (extractMatchedPairs (l.map Fin.val) mate) ↔
      ∃ i j : Fin (mkInst c l).cost.length,
        mate.getD i.1 none = some j.1 ∧ s(vertAt c l i, vertAt c l j) = e := by
  simp only [matchingEdges, List.mem_toFinset, List.mem_filterMap]
  constructor
  · rintro ⟨p, hp, hres⟩
    simp only [extractMatchedPairs, List.mem_flatMap] at hp
    rcases hp with ⟨⟨opt, i⟩, hzi, hmem⟩
    have hi_len : i < mate.length := by
      have hget := List.mem_zipIdx_iff_getElem?.mp hzi
      by_contra hge
      rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hget
      cases hget
    have hmate_i : mate.getD i none = opt := by
      have hget := List.mem_zipIdx_iff_getElem?.mp hzi
      rw [List.getD_eq_getElem _ _ hi_len]
      rw [List.getElem?_eq_getElem hi_len] at hget
      exact Option.some.inj hget
    cases opt with
    | none => simp at hmem
    | some j =>
      dsimp only at hmem
      split_ifs at hmem with hij
      · simp only [List.mem_singleton] at hmem
        subst hmem
        have hi_cost : i < (mkInst c l).cost.length := hpm.1.1 ▸ hi_len
        let ui : Fin (mkInst c l).cost.length := ⟨i, hi_cost⟩
        obtain ⟨hj_cost, _, _⟩ := hpm.1.2 ui j hmate_i
        let vj : Fin (mkInst c l).cost.length := ⟨j, hj_cost⟩
        have hu_val : (l.map Fin.val).getD i 0 = (vertAt c l ui).val := getD_map_val_eq c ui
        have hv_val : (l.map Fin.val).getD j 0 = (vertAt c l vj).val := getD_map_val_eq c vj
        rw [hu_val, hv_val] at hres
        have hlt : (vertAt c l ui).val < n ∧ (vertAt c l vj).val < n :=
          ⟨(vertAt c l ui).isLt, (vertAt c l vj).isLt⟩
        rw [dite_eq_left_of_eq_true (eq_true hlt)] at hres
        have heq : s(vertAt c l ui, vertAt c l vj) = e := by
          simpa only [Option.some.injEq, Fin.eta] using hres
        exact ⟨ui, vj, hmate_i, heq⟩
      · simp at hmem
  · rintro ⟨i, j, hmate_ij, rfl⟩
    obtain ⟨_, hgraph_ij, hmate_ji⟩ := hpm.1.2 i j.1 hmate_ij
    have hne : i.1 ≠ j.1 := fun h => hgraph_ij.ne (Fin.ext h)
    rcases Nat.lt_or_gt_of_ne hne with hij | hji
    · refine ⟨((vertAt c l i).val, (vertAt c l j).val), ?_, ?_⟩
      · simp only [extractMatchedPairs, List.mem_flatMap]
        refine ⟨(some j.1, i.1), ?_, ?_⟩
        · rw [List.mem_zipIdx_iff_getElem?]
          have hi_m : i.1 < mate.length := hpm.1.1.symm ▸ i.2
          simp only [List.getElem?_eq_getElem hi_m, Option.some.injEq]
          rwa [List.getD_eq_getElem _ _ hi_m] at hmate_ij
        · simp only [hij, ↓reduceIte, List.mem_singleton, getD_map_val_eq]
      · have hlt : (vertAt c l i).val < n ∧ (vertAt c l j).val < n :=
          ⟨(vertAt c l i).isLt, (vertAt c l j).isLt⟩
        rw [dite_eq_left_of_eq_true (eq_true hlt)]
    · refine ⟨((vertAt c l j).val, (vertAt c l i).val), ?_, ?_⟩
      · simp only [extractMatchedPairs, List.mem_flatMap]
        refine ⟨(some i.1, j.1), ?_, ?_⟩
        · rw [List.mem_zipIdx_iff_getElem?]
          have hj_m : j.1 < mate.length := hpm.1.1.symm ▸ j.2
          simp only [List.getElem?_eq_getElem hj_m, Option.some.injEq]
          rwa [List.getD_eq_getElem _ _ hj_m] at hmate_ji
        · simp only [hji, ↓reduceIte, List.mem_singleton, getD_map_val_eq]
      · have hlt : (vertAt c l j).val < n ∧ (vertAt c l i).val < n :=
          ⟨(vertAt c l j).isLt, (vertAt c l i).isLt⟩
        rw [dite_eq_left_of_eq_true (eq_true hlt)]
        simp [Sym2.eq_swap]

private lemma isPerfectMatchingOn_of_mate {O : Finset (Fin n)} (hnd : l.Nodup)
    (hlO : l.toFinset = O) {mate : List (Option ℕ)}
    (hpm : IsPerfectMatchingVec (mkInst c l) mate) :
    let M := matchingEdges n (extractMatchedPairs (l.map Fin.val) mate)
    IsPerfectMatchingOn O M ∧
      2 * (∑ e ∈ M, symCost c e) = (matchingDoubleCost (mkInst c l).cost mate : ℝ) := by
  set M := matchingEdges n (extractMatchedPairs (l.map Fin.val) mate)
  have hmem := mem_matchingEdges_extractMatchedPairs c mate hpm
  have hM_pm : IsPerfectMatchingOn O M := by
    refine ⟨?_, ?_⟩
    · intro e he
      obtain ⟨i, j, hmate_ij, rfl⟩ := (hmem e).mp he
      obtain ⟨_, hgraph_ij, _⟩ := hpm.1.2 i j.1 hmate_ij
      refine ⟨?_, fun v hv => ?_⟩
      · rw [Sym2.mk_isDiag_iff]
        intro heq
        exact hgraph_ij.ne (vertAt_injective c hnd heq)
      · rcases Sym2.mem_iff.mp hv with rfl | rfl
        · exact hlO ▸ List.mem_toFinset.mpr (vertAt_mem c i)
        · exact hlO ▸ List.mem_toFinset.mpr (vertAt_mem c j)
    · intro v hvO
      obtain ⟨i, rfl⟩ := exists_vertAt_of_mem c (List.mem_toFinset.mp (hlO.symm ▸ hvO))
      obtain ⟨jVal, hjVal⟩ := Option.isSome_iff_exists.mp (hpm.2 i)
      obtain ⟨hj_lt, _, _⟩ := hpm.1.2 i jVal hjVal
      let j : Fin (mkInst c l).cost.length := ⟨jVal, hj_lt⟩
      have hfilt : M.filter (fun e => vertAt c l i ∈ e) = {s(vertAt c l i, vertAt c l j)} := by
        ext e
        simp only [Finset.mem_filter, Finset.mem_singleton]
        constructor
        · rintro ⟨heM, hvi⟩
          obtain ⟨a, b, hab, rfl⟩ := (hmem e).mp heM
          rcases Sym2.mem_iff.mp hvi with ha | hb
          · have hia : i = a := vertAt_injective c hnd ha
            subst hia
            rw [hjVal] at hab
            have hbj : b = j := Fin.ext (Option.some.inj hab).symm
            subst hbj
            rfl
          · have hib : i = b := vertAt_injective c hnd hb
            subst hib
            obtain ⟨_, _, hba⟩ := hpm.1.2 a i.1 hab
            rw [hjVal] at hba
            have haj : a = j := Fin.ext (Option.some.inj hba).symm
            subst haj
            exact Sym2.eq_swap
        · rintro rfl
          exact ⟨(hmem _).mpr ⟨i, j, hjVal, rfl⟩, Sym2.mem_mk_left _ _⟩
      rw [degreeIn, hfilt, Finset.card_singleton]
  refine ⟨hM_pm, ?_⟩
  let S := subgraphOfPM c l hM_pm
  have hS_pm : S.IsPerfectMatching := subgraphOfPM_isPerfectMatching c hnd hlO hM_pm
  have hS_cost : (pmSubgraphCost (mkInst c l) S : ℝ) = ∑ e ∈ M, symCost c e :=
    subgraphOfPM_cost_cast c hnd hlO hM_pm
  obtain ⟨f, _, hfS, _, h2S⟩ := exists_involution_of_isPerfectMatching (mkInst c l) hS_pm
  have h2eq : 2 * pmSubgraphCost (mkInst c l) S = matchingDoubleCost (mkInst c l).cost mate := by
    rw [h2S, matchingDoubleCost_eq, list_sum_map_range_eq_fin_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hadj : s(vertAt c l i, vertAt c l (f i)) ∈ M := hfS i
    obtain ⟨a, b, hab, hpair⟩ := (hmem _).mp hadj
    have hmate_fi : mate.getD i.1 none = some (f i).1 := by
      rcases Sym2.eq_iff.mp hpair with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · have hia : a = i := vertAt_injective c hnd ha
        have hjb : b = f i := vertAt_injective c hnd hb
        subst hia; subst hjb; exact hab
      · have hba := (hpm.1.2 a b.1 hab).2.2
        have hib : b = i := vertAt_injective c hnd hb
        have hja : a = f i := vertAt_injective c hnd ha
        subst hib; subst hja
        exact hba
    rw [hmate_fi, pmEdgeWeight_mk]
  rw [← hS_cost]
  exact_mod_cast h2eq

private lemma extractMatchedPairs_pairs_valid (hnd : l.Nodup) {mate : List (Option ℕ)}
    (hpm : IsPerfectMatchingVec (mkInst c l) mate) :
    let pairs := extractMatchedPairs (l.map Fin.val) mate
    (∀ p ∈ pairs, p.1 < n ∧ p.2 < n ∧ p.1 ≠ p.2) ∧
    (pairs.filterMap fun p =>
      if h : p.1 < n ∧ p.2 < n then
        some (s(⟨p.1, h.1⟩, ⟨p.2, h.2⟩) : Sym2 (Fin n))
      else none).Nodup := by
  set pairs := extractMatchedPairs (l.map Fin.val) mate
  let toEdge : ℕ × ℕ → Option (Sym2 (Fin n)) := fun p =>
    if h : p.1 < n ∧ p.2 < n then some (s(⟨p.1, h.1⟩, ⟨p.2, h.2⟩) : Sym2 (Fin n)) else none
  constructor
  · intro p hp
    simp only [pairs, extractMatchedPairs, List.mem_flatMap] at hp
    rcases hp with ⟨⟨opt, i⟩, hzi, hmem⟩
    have hi_len : i < mate.length := by
      have hget := List.mem_zipIdx_iff_getElem?.mp hzi
      by_contra hge
      rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hget
      cases hget
    have hmate_i : mate.getD i none = opt := by
      have hget := List.mem_zipIdx_iff_getElem?.mp hzi
      rw [List.getD_eq_getElem _ _ hi_len]
      rw [List.getElem?_eq_getElem hi_len] at hget
      exact Option.some.inj hget
    cases opt with
    | none => simp at hmem
    | some j =>
      dsimp only at hmem
      split_ifs at hmem with hij
      · simp only [List.mem_singleton] at hmem
        subst hmem
        let ui : Fin (mkInst c l).cost.length := ⟨i, hpm.1.1 ▸ hi_len⟩
        obtain ⟨hj_cost, hgraph_ij, _⟩ := hpm.1.2 ui j hmate_i
        let vj : Fin (mkInst c l).cost.length := ⟨j, hj_cost⟩
        rw [getD_map_val_eq c ui, getD_map_val_eq c vj]
        refine ⟨(vertAt c l ui).isLt, (vertAt c l vj).isLt, fun heq => ?_⟩
        exact hgraph_ij.ne (vertAt_injective c hnd (Fin.ext heq))
      · simp at hmem
  · -- Rewrite `pairs.filterMap toEdge` as `mate.zipIdx.filterMap g`.
    let g : Option ℕ × ℕ → Option (Sym2 (Fin n)) := fun q =>
      match q.1 with
      | none => none
      | some j =>
        if q.2 < j then toEdge ((l.map Fin.val).getD q.2 0, (l.map Fin.val).getD j 0) else none
    have hfm_eq : pairs.filterMap toEdge = mate.zipIdx.filterMap g := by
      change (mate.zipIdx.flatMap _).filterMap toEdge = _
      have hstep : ∀ xs : List (Option ℕ × ℕ),
          (xs.flatMap fun p => match p.1 with
            | none => []
            | some j =>
              if p.2 < j then [((l.map Fin.val).getD p.2 0, (l.map Fin.val).getD j 0)] else []).filterMap toEdge =
            xs.filterMap g := by
        intro xs
        induction xs with
        | nil => rfl
        | cons a t ih =>
          rw [List.flatMap_cons, List.filterMap_append, ih, List.filterMap_cons]
          cases ha : a.1 with
          | none => simp [g, ha]
          | some j =>
            simp only [g, ha]
            split_ifs
            · cases hte : toEdge ((l.map Fin.val).getD a.2 0, (l.map Fin.val).getD j 0) with
              | none => simp only [List.filterMap_cons, List.filterMap_nil, List.nil_append, hte]
              | some v => simp only [List.filterMap_cons, List.filterMap_nil, List.cons_append,
                  List.nil_append, hte]
            · simp only [List.filterMap_nil, List.nil_append]
      exact hstep mate.zipIdx
    change (pairs.filterMap toEdge).Nodup
    rw [hfm_eq]
    have hpw_mem : mate.zipIdx.Pairwise (fun a b => a ∈ mate.zipIdx ∧ b ∈ mate.zipIdx ∧ a.2 < b.2) := by
      rw [List.pairwise_iff_getElem]
      intro a b ha hb hab
      exact ⟨List.getElem_mem ha, List.getElem_mem hb, by simp [hab]⟩
    have hno_eq : ∀ a b, (a ∈ mate.zipIdx ∧ b ∈ mate.zipIdx ∧ a.2 < b.2) →
        ∀ x y, g a = some x → g b = some y → x ≠ y := by
      rintro ⟨opt₁, i₁⟩ ⟨opt₂, i₂⟩ ⟨hzi₁, hzi₂, hlt_i⟩ x y hx hy heq
      subst heq
      have decode : ∀ {opt i e}, (opt, i) ∈ mate.zipIdx → g (opt, i) = some e →
          ∃ (ui vj : Fin (mkInst c l).cost.length),
            ui.1 = i ∧ ui.1 < vj.1 ∧ s(vertAt c l ui, vertAt c l vj) = e := by
        intro opt i e hzi hge
        have hi_len : i < mate.length := by
          have hget := List.mem_zipIdx_iff_getElem?.mp hzi
          by_contra hnot
          rw [List.getElem?_eq_none (Nat.le_of_not_lt hnot)] at hget
          cases hget
        have hmate_i : mate.getD i none = opt := by
          have hget := List.mem_zipIdx_iff_getElem?.mp hzi
          rw [List.getD_eq_getElem _ _ hi_len]
          rw [List.getElem?_eq_getElem hi_len] at hget
          exact Option.some.inj hget
        cases opt with
        | none => simp [g] at hge
        | some j =>
          simp only [g] at hge
          split_ifs at hge with hij
          let ui : Fin (mkInst c l).cost.length := ⟨i, hpm.1.1 ▸ hi_len⟩
          obtain ⟨hj_cost, _, _⟩ := hpm.1.2 ui j hmate_i
          let vj : Fin (mkInst c l).cost.length := ⟨j, hj_cost⟩
          have hu_val : (l.map Fin.val).getD i 0 = (vertAt c l ui).val := getD_map_val_eq c ui
          have hv_val : (l.map Fin.val).getD j 0 = (vertAt c l vj).val := getD_map_val_eq c vj
          dsimp only [toEdge] at hge
          rw [hu_val, hv_val] at hge
          have hlt : (vertAt c l ui).val < n ∧ (vertAt c l vj).val < n :=
            ⟨(vertAt c l ui).isLt, (vertAt c l vj).isLt⟩
          rw [dite_eq_left_of_eq_true (eq_true hlt)] at hge
          exact ⟨ui, vj, rfl, hij, by simpa only [Option.some.injEq, Fin.eta] using hge⟩
      obtain ⟨u₁, v₁, hu₁, hlt₁, he₁⟩ := decode hzi₁ hx
      obtain ⟨u₂, v₂, hu₂, hlt₂, he₂⟩ := decode hzi₂ hy
      have hpair : s(vertAt c l u₁, vertAt c l v₁) = s(vertAt c l u₂, vertAt c l v₂) :=
        he₁.trans he₂.symm
      rcases Sym2.eq_iff.mp hpair with ⟨h1, _⟩ | ⟨h1, h2⟩
      · have := congrArg Fin.val (vertAt_injective c hnd h1)
        omega
      · have e1 := congrArg Fin.val (vertAt_injective c hnd h1)
        have e2 := congrArg Fin.val (vertAt_injective c hnd h2)
        omega
    -- Deduce `Nodup` from `hpw_mem` and `hno_eq` by induction on any list.
    have hnodup_fm : ∀ (xs : List (Option ℕ × ℕ)),
        xs.Pairwise (fun a b => a ∈ mate.zipIdx ∧ b ∈ mate.zipIdx ∧ a.2 < b.2) →
        (xs.filterMap g).Nodup := by
      intro xs hxs
      induction xs with
      | nil => simp
      | cons a t ih =>
        rw [List.pairwise_cons] at hxs
        rw [List.filterMap_cons]
        cases hga : g a with
        | none => exact ih hxs.2
        | some x =>
          rw [List.nodup_cons]
          refine ⟨fun hx => ?_, ih hxs.2⟩
          obtain ⟨b, hbt, hgb⟩ := List.mem_filterMap.mp hx
          exact hno_eq a b (hxs.1 b hbt) x x hga hgb rfl
    exact hnodup_fm mate.zipIdx hpw_mem

end Bridge

/-! ## Main correctness theorem -/

public section

/-- **Correctness of `minMatching`** (Algorithm 1, matching step): for any natural-number cost
matrix `c : Fin n → Fin n → ℕ`, any even-sized vertex set `O : Finset (Fin n)`, and any
duplicate-free list `l` enumerating `O`, the edge set
`M := matchingEdges n (minMatching (instanceList c) (l.map Fin.val))` is a perfect matching on `O`
whose cost `∑ e ∈ M, symCost c e` equals `minMatchingCost (symCost c) O`. -/
theorem minMatching_spec {n : ℕ} (c : Fin n → Fin n → ℕ) {O : Finset (Fin n)}
    (heven : Even O.card) {l : List (Fin n)} (hnd : l.Nodup) (hlO : l.toFinset = O) :
    let M := matchingEdges n (minMatching (instanceList c) (l.map Fin.val))
    IsPerfectMatchingOn O M ∧ ∑ e ∈ M, symCost c e = minMatchingCost (symCost c) O := by
  let pmInst := mkInst c l
  -- Obtain a reference minimum-cost perfect matching on `O` and lift it to `pmGraph pmInst`.
  obtain ⟨Mopt, hMopt_pm, hMopt_cost⟩ := exists_minMatching (symCost c) heven
  let Sopt := subgraphOfPM c l hMopt_pm
  have hSopt_pm : Sopt.IsPerfectMatching := subgraphOfPM_isPerfectMatching c hnd hlO hMopt_pm
  have hSopt_cost : (pmSubgraphCost pmInst Sopt : ℝ) = ∑ e ∈ Mopt, symCost c e :=
    subgraphOfPM_cost_cast c hnd hlO hMopt_pm
  have hSopt_budget : pmSubgraphCost pmInst Sopt ≤ pmInst.budget :=
    pmSubgraphCost_le_budget c hnd hSopt_pm
  have hfeas : HasPerfectMatchingOfCostLe pmInst :=
    (hasPerfectMatchingOfCostLe_iff pmInst).mpr ⟨Sopt, hSopt_pm, hSopt_budget⟩
  -- Run `edmondsFinalState` and deduce `done = some true` from feasibility.
  obtain ⟨hinv, hdoneSome⟩ := edmondsFinalState_spec pmInst
  set st := edmondsFinalState pmInst
  have hdoneTrue : st.done = some true := by
    cases hd : st.done with
    | none => rw [hd] at hdoneSome; cases hdoneSome
    | some b =>
      cases b with
      | false =>
        simp only [blossomInv_iff, hd] at hinv
        exact absurd hfeas hinv
      | true => rfl
  simp only [blossomInv_iff, hdoneTrue] at hinv
  obtain ⟨hpm, hdual, htight, hfull⟩ := hinv
  -- Simplify `minMatching (instanceList c) (l.map Fin.val)` to `extractMatchedPairs _ st.mate`.
  have hmin_eq : minMatching (instanceList c) (l.map Fin.val) =
      extractMatchedPairs (l.map Fin.val) st.mate := by
    unfold minMatching
    simp only [instanceList_getD_zero, instanceList_length, ne_eq, not_true_eq_false, ↓reduceIte,
      filter_map_val_eq]
    rfl
  dsimp only
  rw [hmin_eq]
  -- Transfer `IsPerfectMatchingOn` and doubled-cost identity from `st.mate`.
  obtain ⟨hM_pm, h2M_cost⟩ := isPerfectMatchingOn_of_mate c hnd hlO hpm
  refine ⟨hM_pm, le_antisymm ?_ (minMatchingCost_le (symCost c) hM_pm)⟩
  -- Optimality via complementary slackness and weak duality.
  have hcs := (optimal_of_complementary_slackness pmInst st.mate st.y st.blossoms
    hpm hdual htight hfull).1
  have hwd := weak_duality pmInst st.y st.blossoms hdual hSopt_pm
  have h2_le_nat : matchingDoubleCost pmInst.cost st.mate ≤ 2 * pmSubgraphCost pmInst Sopt := by
    have hZ : (matchingDoubleCost pmInst.cost st.mate : ℤ) ≤ (2 * pmSubgraphCost pmInst Sopt : ℤ) :=
      hcs.symm ▸ hwd
    exact_mod_cast hZ
  have h2_le_real : (matchingDoubleCost pmInst.cost st.mate : ℝ) ≤
      2 * (pmSubgraphCost pmInst Sopt : ℝ) := by
    exact_mod_cast h2_le_nat
  linarith

/-- List-level validity of `minMatching`: every returned pair `(u, v)` consists of distinct valid
cities `< n`, and no undirected edge is emitted more than once. -/
theorem minMatching_pairs_valid {n : ℕ} (c : Fin n → Fin n → ℕ) {O : Finset (Fin n)}
    (heven : Even O.card) {l : List (Fin n)} (hnd : l.Nodup) (hlO : l.toFinset = O) :
    let pairs := minMatching (instanceList c) (l.map Fin.val)
    (∀ p ∈ pairs, p.1 < n ∧ p.2 < n ∧ p.1 ≠ p.2) ∧
    (pairs.filterMap fun p =>
      if h : p.1 < n ∧ p.2 < n then
        some (s(⟨p.1, h.1⟩, ⟨p.2, h.2⟩) : Sym2 (Fin n))
      else none).Nodup := by
  let pmInst := mkInst c l
  obtain ⟨Mopt, hMopt_pm, _⟩ := exists_minMatching (symCost c) heven
  let Sopt := subgraphOfPM c l hMopt_pm
  have hSopt_pm : Sopt.IsPerfectMatching := subgraphOfPM_isPerfectMatching c hnd hlO hMopt_pm
  have hfeas : HasPerfectMatchingOfCostLe pmInst :=
    (hasPerfectMatchingOfCostLe_iff pmInst).mpr
      ⟨Sopt, hSopt_pm, pmSubgraphCost_le_budget c hnd hSopt_pm⟩
  obtain ⟨hinv, hdoneSome⟩ := edmondsFinalState_spec pmInst
  set st := edmondsFinalState pmInst
  have hdoneTrue : st.done = some true := by
    cases hd : st.done with
    | none => rw [hd] at hdoneSome; cases hdoneSome
    | some b =>
      cases b with
      | false =>
        simp only [blossomInv_iff, hd] at hinv
        exact absurd hfeas hinv
      | true => rfl
  simp only [blossomInv_iff, hdoneTrue] at hinv
  have hmin_eq : minMatching (instanceList c) (l.map Fin.val) =
      extractMatchedPairs (l.map Fin.val) st.mate := by
    unfold minMatching
    simp only [instanceList_getD_zero, instanceList_length, ne_eq, not_true_eq_false, ↓reduceIte,
      filter_map_val_eq]
    rfl
  dsimp only
  rw [hmin_eq]
  exact extractMatchedPairs_pairs_valid c hnd hinv.1

end

end MetricTSP
