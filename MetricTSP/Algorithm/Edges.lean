module

public import MetricTSP.Basic.Polytopes
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Ring

/-!
# Vectors on edges as lists

The steps of Algorithm 1 run on Turing machines, which read and write lists. A vector on the edges
of the complete graph on the cities `0, …, n - 1` (an LP solution `x`, the weights `λ`) is written
as the list of its entries, one for each pair `(u, v)` with `u < v < n`, in the lexicographic order
of the pairs (`edgePairs n`). `edgeVec n xs` reads such a list back as a function on the edges
`Sym2 (Fin n)`, the form in which the paper's statements use the vector. Every step of the
algorithm that passes a vector on edges to the next uses this layout.

Main results:
* `mem_edgePairs`, `nodup_edgePairs`, `length_edgePairs`, `length_edgePairs_choose`: membership,
  uniqueness, and length `n * (n - 1) / 2 = n.choose 2` of `edgePairs n`.
* `edgePos`, `idxOf_edgePairs`: closed form `u * (2 * n - u - 1) / 2 + (v - u - 1)` for the index
  of `(u, v)` (`u < v < n`) in `edgePairs n`.
* `edgeEntry_map`, `edgeVec_map`, `edgeEntry_nonneg`, `edgeVec_nonneg`, `edgeVec_take`: reading
  entries from lists built by `(edgePairs n).map f` or prefixed by `List.take`, and nonnegativity.
* `edgeOfIdx`, `sum_completeEdges_eq_sum_fin_edgePairs`: bijection between `Fin (edgePairs n).length`
  and `completeEdges (Fin n)`.
-/

@[expose] public section

namespace MetricTSP

/-- The pairs `(u, v)` with `u < v < n`, in lexicographic order: the edges of the complete graph
on the cities `0, …, n - 1`, each written once. -/
def edgePairs (n : ℕ) : List (ℕ × ℕ) :=
  (List.range n).flatMap fun u => ((List.range n).filter (u < ·)).map fun v => (u, v)

/-- The entry of the list `xs` for the pair of cities `{u, v}`: the entry at the position of
`(min u v, max u v)` in `edgePairs n`, and `0` when `u = v` or when `xs` is too short. -/
def edgeEntry (n : ℕ) (xs : List ℚ) (u v : ℕ) : ℚ :=
  if u = v then 0 else xs.getD ((edgePairs n).idxOf (min u v, max u v)) 0

theorem edgeEntry_comm (n : ℕ) (xs : List ℚ) (u v : ℕ) :
    edgeEntry n xs u v = edgeEntry n xs v u := by
  unfold edgeEntry
  by_cases h : u = v
  · subst h; rfl
  · simp only [h, Ne.symm h, ite_false, min_comm, max_comm]

/-- The vector on the edges of the complete graph on `Fin n` written by the list `xs`
(layout `edgePairs n`): the edge `s(u, v)` gets `edgeEntry n xs u v`, and a loop gets `0`. -/
noncomputable def edgeVec (n : ℕ) (xs : List ℚ) : Sym2 (Fin n) → ℝ :=
  Sym2.lift ⟨fun u v => (edgeEntry n xs u.val v.val : ℝ), fun u v => by
    simp only [edgeEntry_comm n xs u.val v.val]⟩

@[simp]
theorem edgeVec_mk (n : ℕ) (xs : List ℚ) (u v : Fin n) :
    edgeVec n xs s(u, v) = (edgeEntry n xs u.val v.val : ℝ) :=
  rfl

theorem edgeVec_of_isDiag (n : ℕ) (xs : List ℚ) {e : Sym2 (Fin n)} (he : e.IsDiag) :
    edgeVec n xs e = 0 := by
  induction e using Sym2.ind with
  | _ u v =>
    rw [Sym2.mk_isDiag_iff] at he
    subst he
    simp [edgeEntry]

/-! ## Membership, uniqueness, length and positions of `edgePairs` -/

private theorem filter_range_gt (n u : ℕ) :
    (List.range n).filter (fun v => decide (u < v)) = List.range' (u + 1) (n - 1 - u) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.filter_append, ih, List.filter_cons, List.filter_nil]
    by_cases h : u < n
    · have hsub : n + 1 - 1 - u = (n - 1 - u) + 1 := by omega
      have hadd : u + 1 + 1 * (n - 1 - u) = n := by omega
      rw [hsub, ← List.range'_append, hadd]
      simp [h]
    · have hsub1 : n - 1 - u = 0 := by omega
      have hsub2 : n + 1 - 1 - u = 0 := by omega
      rw [hsub1, hsub2]
      simp [h]

theorem mem_edgePairs_prod {n : ℕ} {p : ℕ × ℕ} :
    p ∈ edgePairs n ↔ p.1 < p.2 ∧ p.2 < n := by
  simp only [edgePairs, List.mem_flatMap, List.mem_range, List.mem_map, List.mem_filter,
    decide_eq_true_eq]
  constructor
  · rintro ⟨u, hu, v, ⟨hv, huv⟩, rfl⟩
    exact ⟨huv, hv⟩
  · rintro ⟨h1, h2⟩
    exact ⟨p.1, by omega, p.2, ⟨h2, h1⟩, rfl⟩

theorem mem_edgePairs {n u v : ℕ} :
    (u, v) ∈ edgePairs n ↔ u < v ∧ v < n :=
  mem_edgePairs_prod

theorem nodup_edgePairs (n : ℕ) : (edgePairs n).Nodup := by
  unfold edgePairs
  rw [List.nodup_flatMap]
  refine ⟨fun u _ => ?_, ?_⟩
  · exact ((List.nodup_range.filter _).map fun _ _ h => (Prod.mk.inj h).2)
  · exact List.nodup_range.imp fun {u u'} hne p hp1 hp2 => by
      simp only [List.mem_map] at hp1 hp2
      rcases hp1 with ⟨v1, _, rfl⟩
      rcases hp2 with ⟨v2, _, heq⟩
      exact hne (Prod.mk.inj heq).1.symm

/-- Closed-form offset of the block starting at `u` in `edgePairs n`: `u * (2 * n - u - 1) / 2`. -/
def edgeBlockOffset (n u : ℕ) : ℕ :=
  u * (2 * n - u - 1) / 2

/-- Closed-form position of `(u, v)` (`u < v < n`) in `edgePairs n`. -/
def edgePos (n u v : ℕ) : ℕ :=
  edgeBlockOffset n u + (v - u - 1)

private theorem edgeBlockOffset_succ {n u : ℕ} (hu : u < n) :
    edgeBlockOffset n (u + 1) = edgeBlockOffset n u + (n - 1 - u) := by
  unfold edgeBlockOffset
  have hmul : (u + 1) * (2 * n - (u + 1) - 1) = u * (2 * n - u - 1) + 2 * (n - 1 - u) := by
    have h1 : 2 * n - u - 1 = (2 * n - (u + 1) - 1) + 1 := by omega
    have h2 : 2 * n - (u + 1) - 1 = 2 * (n - 1 - u) + u := by omega
    rw [h1, Nat.mul_add, Nat.mul_one, Nat.add_mul, Nat.one_mul, h2]
    ring
  rw [hmul, Nat.add_mul_div_left _ _ (by decide)]

private theorem edgeBlockOffset_self (n : ℕ) :
    edgeBlockOffset n n = n * (n - 1) / 2 := by
  unfold edgeBlockOffset
  congr 1
  cases n with
  | zero => simp
  | succ m =>
    have : 2 * (m + 1) - (m + 1) - 1 = m := by omega
    rw [this]; simp

private theorem length_flatMap_range_block (n k : ℕ) (hk : k ≤ n) :
    ((List.range k).flatMap fun u => ((List.range n).filter (u < ·)).map fun v => (u, v)).length =
      edgeBlockOffset n k := by
  induction k with
  | zero => simp [edgeBlockOffset]
  | succ k ih =>
    rw [List.range_succ, List.flatMap_append, List.length_append, ih (by omega),
      List.flatMap_singleton, List.length_map, filter_range_gt, List.length_range',
      edgeBlockOffset_succ (by omega)]

theorem length_edgePairs (n : ℕ) : (edgePairs n).length = n * (n - 1) / 2 := by
  rw [edgePairs, length_flatMap_range_block n n le_rfl, edgeBlockOffset_self]

theorem length_edgePairs_choose (n : ℕ) : (edgePairs n).length = n.choose 2 := by
  rw [length_edgePairs, Nat.choose_two_right]

theorem edgePos_lt {n u v : ℕ} (huv : u < v) (hvn : v < n) :
    edgePos n u v < (edgePairs n).length := by
  rw [length_edgePairs, ← edgeBlockOffset_self]
  unfold edgePos
  have h1 : edgeBlockOffset n (u + 1) ≤ edgeBlockOffset n n := by
    have hmono : ∀ a b, a ≤ b → b ≤ n → edgeBlockOffset n a ≤ edgeBlockOffset n b := by
      intro a b hab hbn
      induction b with
      | zero =>
        have : a = 0 := by omega
        subst this; exact le_rfl
      | succ b ih =>
        by_cases h : a = b + 1
        · subst h; exact le_rfl
        · exact (ih (by omega) (by omega)).trans
            (by rw [edgeBlockOffset_succ (by omega)]; omega)
    exact hmono (u + 1) n (by omega) le_rfl
  rw [edgeBlockOffset_succ (by omega)] at h1
  omega

theorem getElem_edgePairs_edgePos {n u v : ℕ} (huv : u < v) (hvn : v < n) :
    (edgePairs n)[edgePos n u v]'(edgePos_lt huv hvn) = (u, v) := by
  have hsplit : List.range n = List.range u ++ u :: List.range' (u + 1) (n - 1 - u) := by
    have h1 : List.range n = List.range u ++ List.range' u (n - u) := by
      rw [List.range_eq_range', List.range_eq_range']
      have := (List.range'_append (s := 0) (m := u) (n := n - u) (step := 1)).symm
      simpa [show u + (n - u) = n by omega] using this
    rw [h1]
    have h2 : n - u = (n - 1 - u) + 1 := by omega
    rw [h2, List.range'_succ]
  let block : ℕ → List (ℕ × ℕ) := fun a => ((List.range n).filter (a < ·)).map fun b => (a, b)
  have hedge : edgePairs n =
      (List.range u).flatMap block ++ block u ++ (List.range' (u + 1) (n - 1 - u)).flatMap block := by
    change (List.range n).flatMap block = _
    rw [hsplit, List.flatMap_append, List.flatMap_cons, List.append_assoc]
  have hpref : ((List.range u).flatMap block).length = edgeBlockOffset n u :=
    length_flatMap_range_block n u (by omega)
  have hblen : (block u).length = n - 1 - u := by
    simp [block, filter_range_gt]
  have hidx_lt : edgePos n u v < ((List.range u).flatMap block ++ block u).length := by
    rw [List.length_append, hpref, hblen, edgePos]
    omega
  have hget : (edgePairs n)[edgePos n u v]'(edgePos_lt huv hvn) =
      ((List.range u).flatMap block ++ block u ++
        (List.range' (u + 1) (n - 1 - u)).flatMap block)[edgePos n u v]'(by rw [← hedge]; exact edgePos_lt huv hvn) := by
    congr 1
  rw [hget, List.getElem_append_left hidx_lt,
    List.getElem_append_right (by rw [hpref, edgePos]; omega)]
  have hsub : edgePos n u v - ((List.range u).flatMap block).length = v - u - 1 := by
    rw [hpref, edgePos]; omega
  simp_rw [hsub]
  simp only [block, filter_range_gt, List.getElem_map, List.getElem_range']
  exact Prod.ext rfl (by omega)

theorem idxOf_edgePairs {n u v : ℕ} (huv : u < v) (hvn : v < n) :
    (edgePairs n).idxOf (u, v) = edgePos n u v := by
  have h := (nodup_edgePairs n).idxOf_getElem (edgePos n u v) (edgePos_lt huv hvn)
  rwa [getElem_edgePairs_edgePos huv hvn] at h

theorem idxOf_edgePairs_lt {n u v : ℕ} (huv : u < v) (hvn : v < n) :
    (edgePairs n).idxOf (u, v) < (edgePairs n).length :=
  List.idxOf_lt_length_of_mem (mem_edgePairs.mpr ⟨huv, hvn⟩)

/-! ## Basic properties of `edgeEntry` and `edgeVec` -/

@[simp]
theorem edgeEntry_self (n : ℕ) (xs : List ℚ) (u : ℕ) :
    edgeEntry n xs u u = 0 := by
  simp [edgeEntry]

theorem edgeEntry_of_lt (n : ℕ) (xs : List ℚ) {u v : ℕ} (huv : u < v) :
    edgeEntry n xs u v = xs.getD ((edgePairs n).idxOf (u, v)) 0 := by
  unfold edgeEntry
  have hne : u ≠ v := Nat.ne_of_lt huv
  rw [ite_eq_right_iff.mpr fun h => absurd h hne, min_eq_left huv.le, max_eq_right huv.le]

theorem edgeEntry_map (n : ℕ) (f : ℕ × ℕ → ℚ) {u v : ℕ} (hu : u < n) (hv : v < n) (hne : u ≠ v) :
    edgeEntry n ((edgePairs n).map f) u v = f (min u v, max u v) := by
  unfold edgeEntry
  rw [ite_eq_right_iff.mpr fun h => absurd h hne]
  have hlt : min u v < max u v := by omega
  have hmax : max u v < n := by omega
  have hidx := idxOf_edgePairs_lt hlt hmax
  rw [List.getD_eq_getElem _ _ (by simp [hidx]), List.getElem_map,
    List.getElem_idxOf (by exact hidx)]

theorem edgeEntry_map_of_lt (n : ℕ) (f : ℕ × ℕ → ℚ) {u v : ℕ} (huv : u < v) (hvn : v < n) :
    edgeEntry n ((edgePairs n).map f) u v = f (u, v) := by
  rw [edgeEntry_map n f (by omega) hvn (Nat.ne_of_lt huv), min_eq_left huv.le, max_eq_right huv.le]

theorem edgeVec_map (n : ℕ) (f : ℕ × ℕ → ℚ) {u v : Fin n} (hne : u ≠ v) :
    edgeVec n ((edgePairs n).map f) s(u, v) = (f (min u.val v.val, max u.val v.val) : ℝ) := by
  rw [edgeVec_mk, edgeEntry_map n f u.isLt v.isLt (Fin.val_ne_of_ne hne)]

theorem edgeVec_map_of_lt (n : ℕ) (f : ℕ × ℕ → ℚ) {u v : Fin n} (huv : u.val < v.val) :
    edgeVec n ((edgePairs n).map f) s(u, v) = (f (u.val, v.val) : ℝ) := by
  rw [edgeVec_mk, edgeEntry_map_of_lt n f huv v.isLt]

theorem edgeEntry_nonneg {n : ℕ} {xs : List ℚ} (hxs : ∀ q ∈ xs, 0 ≤ q) (u v : ℕ) :
    0 ≤ edgeEntry n xs u v := by
  unfold edgeEntry
  split_ifs
  · exact le_rfl
  · by_cases hlt : (edgePairs n).idxOf (min u v, max u v) < xs.length
    · rw [List.getD_eq_getElem _ _ hlt]
      exact hxs _ (List.getElem_mem hlt)
    · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hlt)]

theorem edgeVec_nonneg {n : ℕ} {xs : List ℚ} (hxs : ∀ q ∈ xs, 0 ≤ q) (e : Sym2 (Fin n)) :
    0 ≤ edgeVec n xs e := by
  induction e using Sym2.ind with
  | _ u v =>
    rw [edgeVec_mk]
    exact_mod_cast edgeEntry_nonneg hxs u.val v.val

theorem edgeEntry_take {n : ℕ} {xs : List ℚ} {k : ℕ} (hk : (edgePairs n).length ≤ k)
    {u v : ℕ} (hu : u < n) (hv : v < n) :
    edgeEntry n (xs.take k) u v = edgeEntry n xs u v := by
  unfold edgeEntry
  split_ifs with h
  · rfl
  · have hlt : min u v < max u v := by omega
    have hmax : max u v < n := by omega
    have hidx : (edgePairs n).idxOf (min u v, max u v) < k :=
      (idxOf_edgePairs_lt hlt hmax).trans_le hk
    by_cases hlen : (edgePairs n).idxOf (min u v, max u v) < xs.length
    · rw [List.getD_eq_getElem _ _ (by simp [hidx, hlen]), List.getElem_take,
        List.getD_eq_getElem _ _ hlen]
    · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by omega)]

theorem edgeVec_take {n : ℕ} {xs : List ℚ} {k : ℕ} (hk : (edgePairs n).length ≤ k) :
    edgeVec n (xs.take k) = edgeVec n xs := by
  funext e
  induction e using Sym2.ind with
  | _ u v =>
    rw [edgeVec_mk, edgeVec_mk, edgeEntry_take hk u.isLt v.isLt]

/-! ## Bijection between `Fin (edgePairs n).length` and `completeEdges (Fin n)` -/

/-- The undirected edge of `completeEdges (Fin n)` at index `j` of `edgePairs n`. -/
def edgeOfIdx (n : ℕ) (j : Fin (edgePairs n).length) : Sym2 (Fin n) :=
  let p := (edgePairs n)[j.val]'j.isLt
  have hp : p.1 < p.2 ∧ p.2 < n := mem_edgePairs_prod.mp (List.getElem_mem j.isLt)
  s(⟨p.1, by omega⟩, ⟨p.2, hp.2⟩)

theorem edgeOfIdx_mem_completeEdges (n : ℕ) (j : Fin (edgePairs n).length) :
    edgeOfIdx n j ∈ completeEdges (Fin n) := by
  unfold edgeOfIdx
  have hp := mem_edgePairs_prod.mp (List.getElem_mem j.isLt)
  simp only [completeEdges, Finset.mem_filter, Finset.mem_univ, true_and, Sym2.mk_isDiag_iff]
  intro h
  have := congrArg Fin.val h
  dsimp at this
  omega

theorem edgeOfIdx_injective (n : ℕ) : Function.Injective (edgeOfIdx n) := by
  intro j₁ j₂ h
  unfold edgeOfIdx at h
  have hp₁ := mem_edgePairs_prod.mp (List.getElem_mem j₁.isLt)
  have hp₂ := mem_edgePairs_prod.mp (List.getElem_mem j₂.isLt)
  have heq : (edgePairs n)[j₁.val]'j₁.isLt = (edgePairs n)[j₂.val]'j₂.isLt := by
    rw [Sym2.eq_iff] at h
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Prod.ext (congrArg Fin.val h1) (congrArg Fin.val h2)
    · have ha := congrArg Fin.val h1
      have hb := congrArg Fin.val h2
      dsimp at ha hb
      omega
  exact (List.nodup_iff_injective_getElem.mp (nodup_edgePairs n)) heq

theorem exists_edgeOfIdx_eq {n : ℕ} {e : Sym2 (Fin n)} (he : e ∈ completeEdges (Fin n)) :
    ∃ j : Fin (edgePairs n).length, edgeOfIdx n j = e := by
  induction e using Sym2.ind with
  | _ u v =>
    simp only [completeEdges, Finset.mem_filter, Finset.mem_univ, true_and, Sym2.mk_isDiag_iff] at he
    have hne : u.val ≠ v.val := Fin.val_ne_of_ne he
    have hlt : min u.val v.val < max u.val v.val := by omega
    have hmax : max u.val v.val < n := by omega
    refine ⟨⟨(edgePairs n).idxOf (min u.val v.val, max u.val v.val),
      idxOf_edgePairs_lt hlt hmax⟩, ?_⟩
    unfold edgeOfIdx
    have hget : (edgePairs n)[(edgePairs n).idxOf (min u.val v.val, max u.val v.val)]'(idxOf_edgePairs_lt hlt hmax) =
        (min u.val v.val, max u.val v.val) :=
      List.getElem_idxOf (idxOf_edgePairs_lt hlt hmax)
    simp only [hget]
    rcases lt_or_gt_of_ne hne with h | h
    · simp [min_eq_left h.le, max_eq_right h.le]
    · rw [Sym2.eq_swap]
      simp [min_eq_right h.le, max_eq_left h.le]

theorem edgeVec_edgeOfIdx (n : ℕ) (xs : List ℚ) (j : Fin (edgePairs n).length) :
    edgeVec n xs (edgeOfIdx n j) = (xs.getD j.val 0 : ℝ) := by
  unfold edgeOfIdx
  rw [edgeVec_mk]
  have hp := mem_edgePairs_prod.mp (List.getElem_mem j.isLt)
  rw [edgeEntry_of_lt n xs hp.1]
  have hidx : (edgePairs n).idxOf ((edgePairs n)[j.val]'j.isLt) = j.val :=
    (nodup_edgePairs n).idxOf_getElem j.val j.isLt
  rw [hidx]

/-- Summing a function over `completeEdges (Fin n)` is the same as summing over
`Fin (edgePairs n).length` via `edgeOfIdx`. -/
theorem sum_completeEdges_eq_sum_fin_edgePairs {M : Type*} [AddCommMonoid M] (n : ℕ)
    (g : Sym2 (Fin n) → M) :
    ∑ e ∈ completeEdges (Fin n), g e =
      ∑ j : Fin (edgePairs n).length, g (edgeOfIdx n j) := by
  symm
  refine Finset.sum_nbij (fun j => edgeOfIdx n j) ?_ ?_ ?_ ?_
  · intro j _
    exact edgeOfIdx_mem_completeEdges n j
  · intro j₁ _ j₂ _ h
    exact edgeOfIdx_injective n h
  · intro e he
    obtain ⟨j, rfl⟩ := exists_edgeOfIdx_eq he
    exact ⟨j, Finset.mem_univ j, rfl⟩
  · intro j _
    rfl

end MetricTSP
