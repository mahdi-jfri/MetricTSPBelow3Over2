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

public import Papers.arxiv_2002_10627.Blossom.Duality

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Nodup
import Mathlib.Tactic.Linarith

/-!
# Primal-Dual Invariants for Edmonds' Weighted Blossom Algorithm

This module defines the structural, laminar, dual-feasibility, parity, and Hungarian alternating
forest invariants (`BlossomRunningInv` and `BlossomInv`) for Edmonds' weighted blossom algorithm,
and proves:

* Combinatorial helper lemmas for `listSet`, `findIdxDefault`, `commonPrefixLen`, `rotateList`,
  and `applyMatchPairs`.
* Consequences of laminarity: zero `blossomInternalSum` across distinct surface blossoms, free
  slot existence for `allocBlossomSlot`, and exact characterization of `pathFromRoot`.
* Establishment of `BlossomInv` on `initState` and `resetForest`.
-/

public section

namespace Papers.arxiv_2002_10627

/-! ### Helper Lemmas for Flat-Array Combinators -/

/-- `listSet` indexing for `List.getD` when the default is the index itself (`i < l.length`). -/
theorem listSet_getD_self (l : List ℕ) (idx i val : ℕ) (hi : i < l.length) :
    (listSet l idx val).getD i i = if i = idx then val else l.getD i i :=
  listSet_getD l idx i val i hi

/-- `findIdxDefault` specification when some element of `l` satisfies `p`. -/
theorem findIdxDefault_spec {α : Type*} (l : List α) (p : α → Bool)
    (hex : ∃ a ∈ l, p a = true) :
    let j := findIdxDefault l p
    j < l.length ∧
      (∀ (hj : j < l.length), p (l[j]'hj) = true) ∧
      ∀ k, k < j → ∀ (hkl : k < l.length), p (l[k]'hkl) = false := by
  classical
  have hexZ : ∃ q ∈ l.zipIdx, p q.1 = true := by
    obtain ⟨a, ha, hpa⟩ := hex
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem ha
    refine ⟨(l[k], k), ?_, hpa⟩
    rw [List.mem_zipIdx_iff_getElem?]
    simp [hk]
  cases hf : l.zipIdx.find? (fun q ↦ p q.1) with
  | none =>
    obtain ⟨q, hq, hpq⟩ := hexZ
    have hfalse := List.find?_eq_none.mp hf q hq
    simp [hpq] at hfalse
  | some q =>
    have hmem := List.mem_of_find?_eq_some hf
    have hpred : p q.1 = true := List.find?_some (p := fun q : α × ℕ ↦ p q.1) hf
    have hget' : l[q.2]? = some q.1 := by simpa using List.mem_zipIdx_iff_getElem?.mp hmem
    have hqlt : q.2 < l.length := by
      by_contra hge
      rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hget'
      cases hget'
    rw [List.getElem?_eq_getElem hqlt] at hget'
    have hq1 : l[q.2]'hqlt = q.1 := Option.some.inj hget'
    have hjEq : findIdxDefault l p = q.2 := by simp [findIdxDefault_eq, hf]
    refine ⟨hjEq ▸ hqlt, fun hj ↦ ?_, fun k hk hkl ↦ ?_⟩
    · simp only [hjEq]; simpa [hq1] using hpred
    · have hklt : k < q.2 := hjEq ▸ hk
      obtain ⟨_, i, hi, hiq, hprev⟩ := List.find?_eq_some_iff_getElem.mp hf
      have hilen : i < l.length := by simpa using hi
      have hzi : l.zipIdx[i]'hi = (l[i]'hilen, i) := by simp
      rw [hzi] at hiq
      have hiq2 : i = q.2 := by cases hiq; rfl
      have hfk := hprev k (hiq2.symm ▸ hklt)
      have hzk : l.zipIdx[k]'((hiq2.symm ▸ hklt).trans hi) = (l[k]'hkl, k) := by simp
      rw [hzk] at hfk
      simpa using hfk

/-- Unique index matched by `findIdxDefault`. -/
theorem findIdxDefault_eq_of_unique {α : Type*} (l : List α) (p : α → Bool) {j : ℕ}
    (hj : j < l.length) (hpj : p (l[j]'hj) = true)
    (huniq : ∀ k (hk : k < l.length), p (l[k]'hk) = true → k = j) :
    findIdxDefault l p = j := by
  have ⟨hlt, hp, _⟩ := findIdxDefault_spec l p ⟨l[j]'hj, List.getElem_mem hj, hpj⟩
  exact huniq _ hlt (hp hlt)

/-- `commonPrefixLen` specification on two `List ℕ` lists. -/
theorem commonPrefixLen_spec (a b : List ℕ) :
    let l := commonPrefixLen a b
    l ≤ min a.length b.length ∧
      (∀ i < l, a.getD i 0 = b.getD i 0) ∧
      (l < min a.length b.length → a.getD l 0 ≠ b.getD l 0) := by
  simp only [commonPrefixLen_eq]
  set m := min a.length b.length
  cases hf : (List.range m).find? (fun i ↦ decide (a.getD i 0 ≠ b.getD i 0)) with
  | none =>
    refine ⟨le_rfl, fun i hi ↦ ?_, fun h ↦ (Nat.lt_irrefl m h).elim⟩
    have hnone := List.find?_eq_none.mp hf i (List.mem_range.mpr hi)
    simpa using hnone
  | some k =>
    obtain ⟨hpred, idx, hidx, hval, hprev⟩ := List.find?_eq_some_iff_getElem.mp hf
    have hmlt : idx < m := by simpa using hidx
    have hkEq : idx = k := by simpa using hval
    subst hkEq
    refine ⟨Nat.le_of_lt hmlt, fun i hi ↦ ?_, fun _ ↦ by simpa using hpred⟩
    have hfi := hprev i hi
    simpa [List.getElem_range] using hfi

/-- Length of `rotateList l k`. -/
theorem rotateList_length {α : Type*} (l : List α) (k : ℕ) :
    (rotateList l k).length = l.length := by
  simp only [rotateList_eq]; simp; omega

/-- Indexing into `rotateList l k` for `k < l.length` and `i < l.length`. -/
theorem rotateList_getElem {α : Type*} (l : List α) {k i : ℕ}
    (hk : k < l.length) (hi : i < l.length) :
    (rotateList l k)[i]'(by rw [rotateList_length]; exact hi) =
      l[(i + k) % l.length]'(Nat.mod_lt _ (by omega)) := by
  change (l.drop k ++ l.take k)[i]'(by simp; omega) = _
  by_cases h : i < l.length - k
  · rw [List.getElem_append_left (by simp; omega), List.getElem_drop]
    have hmod : (i + k) % l.length = k + i := by
      rw [Nat.mod_eq_of_lt (by omega)]; omega
    simp [hmod]
  · rw [List.getElem_append_right (by simp; omega), List.getElem_take]
    have hmod : (i + k) % l.length = i - (l.length - k) := by
      have h1 : i + k = l.length + (i + k - l.length) := by omega
      rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      omega
    simp [hmod]

/-- `rotateList` preserves `Nodup`. -/
theorem rotateList_nodup {α : Type*} {l : List α} (hnd : l.Nodup) (k : ℕ) :
    (rotateList l k).Nodup := by
  simp only [rotateList_eq]
  have hperm : List.Perm (l.drop k ++ l.take k) l :=
    List.perm_append_comm.trans (by rw [List.take_append_drop])
  exact hperm.nodup_iff.mpr hnd

/-- Membership in `rotateList l k` is equivalent to membership in `l`. -/
theorem mem_rotateList {α : Type*} {l : List α} {k : ℕ} {a : α} :
    a ∈ rotateList l k ↔ a ∈ l := by
  simp only [rotateList_eq]
  have hperm : List.Perm (l.drop k ++ l.take k) l :=
    List.perm_append_comm.trans (by rw [List.take_append_drop])
  exact hperm.mem_iff

/-- Length of `applyMatchPairs`. -/
theorem applyMatchPairs_length (mate : List (Option ℕ)) (pairs : List (ℕ × ℕ)) :
    (applyMatchPairs mate pairs).length = mate.length := by
  simp [applyMatchPairs_eq]

/-- Indexing into `applyMatchPairs` when `pairs` are pairwise vertex-disjoint with `e.1 ≠ e.2`. -/
theorem applyMatchPairs_getD_of_mem {mate : List (Option ℕ)} {pairs : List (ℕ × ℕ)}
    (hdisj : ∀ i (hi : i < pairs.length) j (hj : j < pairs.length), i ≠ j →
      (pairs[i]'hi).1 ≠ (pairs[j]'hj).1 ∧ (pairs[i]'hi).1 ≠ (pairs[j]'hj).2 ∧
      (pairs[i]'hi).2 ≠ (pairs[j]'hj).1 ∧ (pairs[i]'hi).2 ≠ (pairs[j]'hj).2)
    (hne : ∀ e ∈ pairs, e.1 ≠ e.2)
    {a b : ℕ} (hab : (a, b) ∈ pairs) (ha : a < mate.length) (hb : b < mate.length) :
    (applyMatchPairs mate pairs).getD a none = some b ∧
      (applyMatchPairs mate pairs).getD b none = some a := by
  obtain ⟨idx, hidx, hval⟩ := List.getElem_of_mem hab
  have hfind_a : pairs.find? (fun e ↦ decide (e.1 = a) || decide (e.2 = a)) = some (a, b) := by
    rw [List.find?_eq_some_iff_getElem]
    refine ⟨by simp, idx, hidx, hval, fun j hj ↦ ?_⟩
    have hd := hdisj j (hj.trans hidx) idx hidx (Nat.ne_of_lt hj)
    rw [hval] at hd
    simp [hd.1, hd.2.2.1]
  have hfind_b : pairs.find? (fun e ↦ decide (e.1 = b) || decide (e.2 = b)) = some (a, b) := by
    rw [List.find?_eq_some_iff_getElem]
    refine ⟨by simp, idx, hidx, hval, fun j hj ↦ ?_⟩
    have hd := hdisj j (hj.trans hidx) idx hidx (Nat.ne_of_lt hj)
    rw [hval] at hd
    simp [hd.2.1, hd.2.2.2]
  have hab_ne : a ≠ b := hne (a, b) hab
  constructor
  · simp only [applyMatchPairs_eq]
    rw [list_getD_range_map _ _ _ ha, hfind_a]
    simp
  · simp only [applyMatchPairs_eq]
    rw [list_getD_range_map _ _ _ hb, hfind_b]
    simp [hab_ne]

/-- Indexing into `applyMatchPairs` for a vertex `x` not appearing in `pairs`. -/
theorem applyMatchPairs_getD_of_not_mem {mate : List (Option ℕ)} {pairs : List (ℕ × ℕ)}
    {x : ℕ} (hx : x < mate.length) (hnot : ∀ e ∈ pairs, e.1 ≠ x ∧ e.2 ≠ x) :
    (applyMatchPairs mate pairs).getD x none = mate.getD x none := by
  have hfind : pairs.find? (fun e ↦ decide (e.1 = x) || decide (e.2 = x)) = none := by
    rw [List.find?_eq_none]
    intro e he
    have ⟨h1, h2⟩ := hnot e he
    simp [h1, h2]
  simp only [applyMatchPairs_eq]
  rw [list_getD_range_map _ _ _ hx, hfind]

/-! ### Primal-Dual Invariant Definitions -/

/-- The `Finset` of original vertices belonging to blossom ID `b` (singleton `{b}` if `b < n`,
or `blossomVertFinset n r` if `b = n + k` with `bl[k] = some r`). -/
@[expose] def blossomVertSet (n : ℕ) (bl : List (Option BlossomRec)) (b : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun v ↦ blossomVerts n bl b v.1 = true

/-- Characterization of `blossomVertSet`. -/
theorem blossomVertSet_eq (n : ℕ) (bl : List (Option BlossomRec)) (b : ℕ) :
    blossomVertSet n bl b = Finset.univ.filter fun v ↦ blossomVerts n bl b v.1 = true :=
  rfl

/-- Membership in `blossomVertSet` for a singleton ID `b < n`. -/
theorem mem_blossomVertSet_of_lt {n : ℕ} {bl : List (Option BlossomRec)} {b : ℕ} (hb : b < n)
    (v : Fin n) : v ∈ blossomVertSet n bl b ↔ v.1 = b := by
  simp [blossomVertSet, blossomVerts_eq, hb]

/-- `blossomVertSet` for a singleton `b < n` is `{⟨b, hb⟩}`. -/
theorem blossomVertSet_singleton {n : ℕ} {bl : List (Option BlossomRec)} {b : ℕ} (hb : b < n) :
    blossomVertSet n bl b = {⟨b, hb⟩} := by
  ext v; simp [mem_blossomVertSet_of_lt hb, Fin.ext_iff]

/-- `blossomVertSet` for a non-trivial blossom `b = n + k` with `bl.getD k none = some r`. -/
theorem blossomVertSet_of_some {n : ℕ} {bl : List (Option BlossomRec)} {b : ℕ} {r : BlossomRec}
    (hb : n ≤ b) (hget : bl.getD (b - n) none = some r) :
    blossomVertSet n bl b = blossomVertFinset n r := by
  ext v
  unfold blossomVertSet; simp only [blossomVertFinset_eq, blossomVerts_eq]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Nat.not_lt.mpr hb, ↓reduceIte]
  rw [hget]

/-- A blossom ID `b < 2 * n` is active in `bl` if it is a singleton (`b < n`) or occupies an
allocated slot `b - n < n` in `bl`. -/
@[expose] def IsActiveBlossom (n : ℕ) (bl : List (Option BlossomRec)) (b : ℕ) : Prop :=
  b < n ∨ (n ≤ b ∧ b < 2 * n ∧ (bl.getD (b - n) none).isSome)

/-- Characterization of `IsActiveBlossom`. -/
theorem isActiveBlossom_iff (n : ℕ) (bl : List (Option BlossomRec)) (b : ℕ) :
    IsActiveBlossom n bl b ↔ b < n ∨ (n ≤ b ∧ b < 2 * n ∧ (bl.getD (b - n) none).isSome) :=
  Iff.rfl

/-- A blossom ID `b` is a surface blossom of state `s` if some vertex `v : Fin n` maps to `b`. -/
@[expose] def IsSurfaceBlossom (n : ℕ) (s : BlossomState) (b : ℕ) : Prop :=
  ∃ v : Fin n, s.surface.getD v.1 v.1 = b

/-- Exact list-length invariants for `BlossomState`. -/
@[expose] def BlossomLengths (n : ℕ) (s : BlossomState) : Prop :=
  s.mate.length = n ∧
  s.y.length = n ∧
  s.blossoms.length = n ∧
  s.surface.length = n ∧
  s.label.length = 2 * n ∧
  s.parentEdge.length = 2 * n ∧
  s.root.length = 2 * n

/-- Validity of an active non-trivial blossom record `r` at ID `b` (`n ≤ b < 2 * n`):
odd vertex set partitioned by its maximal odd cycle of active sub-blossoms, tight cycle bridges
with odd indices matched between sub-blossom bases, and fullness (every vertex except `r.base`
matched inside `r`, and `r.base` not matched inside `r`). -/
@[expose] def BlossomRecValid (inst : MinWeightPMInst) (mate : List (Option ℕ)) (y : List ℤ)
    (bl : List (Option BlossomRec)) (b : ℕ) (r : BlossomRec) : Prop :=
  let n := inst.cost.length
  let V := blossomVertFinset n r
  0 ≤ r.z ∧ 2 ∣ r.z ∧ r.verts.length = n ∧ Odd V.card ∧ 3 ≤ V.card ∧
  3 ≤ r.sub.length ∧ Odd r.sub.length ∧ r.sub.Nodup ∧ r.bridge.length = r.sub.length ∧
  (∀ c ∈ r.sub, IsActiveBlossom n bl c ∧ blossomVertSet n bl c ⊂ V) ∧
  (∀ i (hi : i < r.sub.length) j (hj : j < r.sub.length), i ≠ j →
    Disjoint (blossomVertSet n bl (r.sub[i]'hi)) (blossomVertSet n bl (r.sub[j]'hj))) ∧
  (∀ v : Fin n, v ∈ V ↔ ∃ c ∈ r.sub, v ∈ blossomVertSet n bl c) ∧
  (∀ d, IsActiveBlossom n bl d → blossomVertSet n bl d ⊂ V →
    ∃ c ∈ r.sub, blossomVertSet n bl d ⊆ blossomVertSet n bl c) ∧
  (∀ t, t < r.sub.length →
    let e := r.bridge.getD t (0, 0)
    let c1 := r.sub.getD t 0
    let c2 := r.sub.getD ((t + 1) % r.sub.length) 0
    ∃ (hu : e.1 < n) (hv : e.2 < n),
      (⟨e.1, hu⟩ : Fin n) ∈ blossomVertSet n bl c1 ∧
      (⟨e.2, hv⟩ : Fin n) ∈ blossomVertSet n bl c2 ∧
      (pmGraph inst).Adj ⟨e.1, hu⟩ ⟨e.2, hv⟩ ∧
      y.getD e.1 0 + y.getD e.2 0 -
        blossomInternalSum n bl ⟨e.1, hu⟩ ⟨e.2, hv⟩ =
        (2 * pmEdgeWeight inst s(⟨e.1, hu⟩, ⟨e.2, hv⟩) : ℤ) ∧
      (t % 2 = 1 →
        e.1 = blossomBase n bl c1 ∧ e.2 = blossomBase n bl c2 ∧
        mate.getD e.1 none = some e.2)) ∧
  r.base = blossomBase n bl (r.sub.getD 0 0) ∧
  (∃ hb : r.base < n, (⟨r.base, hb⟩ : Fin n) ∈ V ∧
    ∀ w : Fin n, w ∈ V → mate.getD r.base none ≠ some w.1) ∧
  (∀ v : Fin n, v ∈ V → v.1 ≠ r.base →
    ∃ w : Fin n, w ∈ V ∧ mate.getD v.1 none = some w.1) ∧
  b ∉ r.sub

/-- Laminar hierarchy and surface-blossom partition invariant. -/
@[expose] def LaminarSurface (n : ℕ) (s : BlossomState) : Prop :=
  (∀ b1 b2, IsActiveBlossom n s.blossoms b1 → IsActiveBlossom n s.blossoms b2 →
    Disjoint (blossomVertSet n s.blossoms b1) (blossomVertSet n s.blossoms b2) ∨
    blossomVertSet n s.blossoms b1 ⊆ blossomVertSet n s.blossoms b2 ∨
    blossomVertSet n s.blossoms b2 ⊆ blossomVertSet n s.blossoms b1) ∧
  (∀ b1 b2, IsActiveBlossom n s.blossoms b1 → IsActiveBlossom n s.blossoms b2 →
    blossomVertSet n s.blossoms b1 = blossomVertSet n s.blossoms b2 → b1 = b2) ∧
  (∀ v : Fin n,
    let sv := s.surface.getD v.1 v.1
    IsActiveBlossom n s.blossoms sv ∧ v ∈ blossomVertSet n s.blossoms sv ∧
    (∀ b, IsActiveBlossom n s.blossoms b → v ∈ blossomVertSet n s.blossoms b →
      blossomVertSet n s.blossoms b ⊆ blossomVertSet n s.blossoms sv) ∧
    (∀ w : Fin n, w ∈ blossomVertSet n s.blossoms sv → s.surface.getD w.1 w.1 = sv))

/-- Dual feasibility, matched-edge tightness, and vertex-dual parity invariant. -/
@[expose] def DualParityInv (inst : MinWeightPMInst) (s : BlossomState) : Prop :=
  let n := inst.cost.length
  DualFeasible inst s.y s.blossoms ∧
  (∀ u v : Fin n, s.mate.getD u.1 none = some v.1 →
    s.y.getD u.1 0 + s.y.getD v.1 0 - blossomInternalSum n s.blossoms u v =
      (2 * pmEdgeWeight inst s(u, v) : ℤ)) ∧
  (∀ u v : Fin n, s.surface.getD u.1 u.1 = s.surface.getD v.1 v.1 →
    2 ∣ (s.y.getD u.1 0 - s.y.getD v.1 0)) ∧
  ∃ p : ℤ, ∀ v : Fin n,
    (s.label.getD (s.surface.getD v.1 v.1) 0 = 1 ∨
      s.label.getD (s.surface.getD v.1 v.1) 0 = 2) →
    2 ∣ (s.y.getD v.1 0 - p)

/-- Hungarian alternating forest invariant (with explicit tree-depth witness `depth` certifying
acyclicity, parity alternation, and exact `pathFromRoot` behavior). -/
@[expose] def ForestInv (inst : MinWeightPMInst) (s : BlossomState) : Prop :=
  let n := inst.cost.length
  (∀ b < 2 * n, s.label.getD b 0 ≤ 2 ∧ (¬ IsSurfaceBlossom n s b → s.label.getD b 0 = 0)) ∧
  ∃ depth : ℕ → ℕ,
    ∀ b, IsSurfaceBlossom n s b →
      let baseB := blossomBase n s.blossoms b
      (∃ hb : baseB < n, (⟨baseB, hb⟩ : Fin n) ∈ blossomVertSet n s.blossoms b ∧
        ∀ w : Fin n, w ∈ blossomVertSet n s.blossoms b → s.mate.getD baseB none ≠ some w.1) ∧
      (s.mate.getD baseB none = none →
        s.label.getD b 0 = 1 ∧ s.parentEdge.getD b none = none ∧
        s.root.getD b b = b ∧ depth b = 0) ∧
      (s.label.getD b 0 = 0 →
        s.parentEdge.getD b none = none ∧ s.root.getD b b = b ∧
        ∃ m : Fin n, s.mate.getD baseB none = some m.1 ∧
          let bm := s.surface.getD m.1 m.1
          bm ≠ b ∧ s.label.getD bm 0 = 0 ∧ m.1 = blossomBase n s.blossoms bm) ∧
      (s.label.getD b 0 = 1 → (s.mate.getD baseB none).isSome →
        ∃ m : Fin n, s.mate.getD baseB none = some m.1 ∧
          let bm := s.surface.getD m.1 m.1
          bm ≠ b ∧ s.label.getD bm 0 = 2 ∧ s.parentEdge.getD b none = some (m.1, baseB) ∧
          s.root.getD b b = s.root.getD bm bm ∧ depth b = depth bm + 1 ∧ Even (depth b)) ∧
      (s.label.getD b 0 = 2 →
        (∃ p q : Fin n, s.parentEdge.getD b none = some (p.1, q.1) ∧
          let bp := s.surface.getD p.1 p.1
          bp ≠ b ∧ q ∈ blossomVertSet n s.blossoms b ∧ s.label.getD bp 0 = 1 ∧
          (pmGraph inst).Adj p q ∧ isTightEdge inst.cost s.y p.1 q.1 = true ∧
          s.root.getD b b = s.root.getD bp bp ∧ depth b = depth bp + 1 ∧ Odd (depth b)) ∧
        (∃ m : Fin n, s.mate.getD baseB none = some m.1 ∧
          let bm := s.surface.getD m.1 m.1
          bm ≠ b ∧ s.label.getD bm 0 = 1 ∧ m.1 = blossomBase n s.blossoms bm ∧
          s.parentEdge.getD bm none = some (baseB, m.1)))

/-- Full invariant while the algorithm is running (`s.done = none`). -/
@[expose] def BlossomRunningInv (inst : MinWeightPMInst) (s : BlossomState) : Prop :=
  let n := inst.cost.length
  Even n ∧
  BlossomLengths n s ∧
  IsValidMatchingVec inst s.mate ∧
  (∃ v : Fin n, s.mate.getD v.1 none = none) ∧
  (∀ k : Fin n, ∀ r : BlossomRec, s.blossoms.getD k.1 none = some r →
    BlossomRecValid inst s.mate s.y s.blossoms (n + k.1) r) ∧
  LaminarSurface n s ∧
  DualParityInv inst s ∧
  ForestInv inst s

/-- Global algorithm invariant across running and terminated states. -/
@[expose] def BlossomInv (inst : MinWeightPMInst) (s : BlossomState) : Prop :=
  match s.done with
  | some true =>
    IsPerfectMatchingVec inst s.mate ∧
    DualFeasible inst s.y s.blossoms ∧
    (∀ u v : Fin inst.cost.length, s.mate.getD u.1 none = some v.1 →
      s.y.getD u.1 0 + s.y.getD v.1 0 -
        blossomInternalSum inst.cost.length s.blossoms u v =
        (2 * pmEdgeWeight inst s(u, v) : ℤ)) ∧
    (∀ k : Fin inst.cost.length, ∀ r : BlossomRec,
      s.blossoms.getD k.1 none = some r →
        ((blossomVertFinset inst.cost.length r).filter fun u ↦
          ∃ v : Fin inst.cost.length,
            s.mate.getD u.1 none = some v.1 ∧ v ∈ blossomVertFinset inst.cost.length r).card =
          (blossomVertFinset inst.cost.length r).card - 1)
  | some false => ¬ HasPerfectMatchingOfCostLe inst
  | none => BlossomRunningInv inst s

/-- Characterization of `BlossomInv`. -/
theorem blossomInv_iff (inst : MinWeightPMInst) (s : BlossomState) :
    BlossomInv inst s ↔
      match s.done with
      | some true =>
        IsPerfectMatchingVec inst s.mate ∧
        DualFeasible inst s.y s.blossoms ∧
        (∀ u v : Fin inst.cost.length, s.mate.getD u.1 none = some v.1 →
          s.y.getD u.1 0 + s.y.getD v.1 0 -
            blossomInternalSum inst.cost.length s.blossoms u v =
            (2 * pmEdgeWeight inst s(u, v) : ℤ)) ∧
        (∀ k : Fin inst.cost.length, ∀ r : BlossomRec,
          s.blossoms.getD k.1 none = some r →
            ((blossomVertFinset inst.cost.length r).filter fun u ↦
              ∃ v : Fin inst.cost.length,
                s.mate.getD u.1 none = some v.1 ∧
                  v ∈ blossomVertFinset inst.cost.length r).card =
              (blossomVertFinset inst.cost.length r).card - 1)
      | some false => ¬ HasPerfectMatchingOfCostLe inst
      | none => BlossomRunningInv inst s :=
  Iff.rfl

/-! ### Consequences of Laminarity, Fullness, and Forest Structure -/

/-- Every valid blossom record satisfies the fullness cardinality equation required by
complementary slackness (`optimal_of_complementary_slackness`). -/
theorem blossomRecValid_full_card {inst : MinWeightPMInst} {mate : List (Option ℕ)} {y : List ℤ}
    {bl : List (Option BlossomRec)} {b : ℕ} {r : BlossomRec}
    (hr : BlossomRecValid inst mate y bl b r) :
    ((blossomVertFinset inst.cost.length r).filter fun u ↦
      ∃ v : Fin inst.cost.length,
        mate.getD u.1 none = some v.1 ∧ v ∈ blossomVertFinset inst.cost.length r).card =
      (blossomVertFinset inst.cost.length r).card - 1 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, ⟨hb, hbaseV, hbaseOut⟩, hinner, _⟩ := hr
  set V := blossomVertFinset inst.cost.length r
  have hfilt : (V.filter fun u ↦
      ∃ v : Fin inst.cost.length, mate.getD u.1 none = some v.1 ∧ v ∈ V) =
      V.erase ⟨r.base, hb⟩ := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_erase]
    constructor
    · rintro ⟨huV, v, hv, hvV⟩
      refine ⟨?_, huV⟩
      intro heq
      rw [heq] at hv
      exact hbaseOut v hvV hv
    · rintro ⟨hne, huV⟩
      obtain ⟨v, hvV, hmv⟩ := hinner u huV (fun h ↦ hne (Fin.ext h))
      exact ⟨huV, v, hmv, hvV⟩
  rw [hfilt, Finset.card_erase_of_mem hbaseV]

/-- If `u` and `v` lie in distinct surface blossoms, no active blossom contains both, so
`blossomInternalSum` vanishes. -/
theorem blossomInternalSum_eq_zero_of_surface_ne {n : ℕ} {s : BlossomState}
    (hlam : LaminarSurface n s) {u v : Fin n}
    (hne : s.surface.getD u.1 u.1 ≠ s.surface.getD v.1 v.1) :
    blossomInternalSum n s.blossoms u v = 0 := by
  simp only [blossomInternalSum_eq]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  cases hk : s.blossoms.getD k.1 none with
  | none => rfl
  | some r =>
    dsimp only
    split_ifs with hboth
    · exfalso
      obtain ⟨huR, hvR⟩ := hboth
      have hkSub : n + k.1 - n = k.1 := by omega
      have hact : IsActiveBlossom n s.blossoms (n + k.1) :=
        Or.inr ⟨Nat.le_add_right n k.1, by omega, by rw [hkSub, hk]; rfl⟩
      have hVeq : blossomVertSet n s.blossoms (n + k.1) = blossomVertFinset n r :=
        blossomVertSet_of_some (Nat.le_add_right n k.1) (by rw [hkSub]; exact hk)
      have huB : u ∈ blossomVertSet n s.blossoms (n + k.1) := hVeq.symm ▸ huR
      have hvB : v ∈ blossomVertSet n s.blossoms (n + k.1) := hVeq.symm ▸ hvR
      have hsub := (hlam.2.2 u).2.2.1 (n + k.1) hact huB
      have hvSu : v ∈ blossomVertSet n s.blossoms (s.surface.getD u.1 u.1) := hsub hvB
      exact hne ((hlam.2.2 u).2.2.2 v hvSu).symm
    · rfl

/-- Characterization of `edgeSlack cost y u v = some sl` for `u, v : Fin n`. -/
theorem edgeSlack_eq_some_iff (inst : MinWeightPMInst) (y : List ℤ)
    (u v : Fin inst.cost.length) (sl : ℤ) :
    edgeSlack inst.cost y u.1 v.1 = some sl ↔
      (pmGraph inst).Adj u v ∧
        sl = (2 * pmEdgeWeight inst s(u, v) : ℤ) - y.getD u.1 0 - y.getD v.1 0 := by
  simp only [edgeSlack_eq]
  constructor
  · intro h
    cases hc : pmCost2 inst.cost u.1 v.1 with
    | none => rw [hc] at h; cases h
    | some c =>
      rw [hc] at h; simp only [Option.map_some, Option.some.injEq] at h
      obtain ⟨hne, w, hw, rfl⟩ := (pmCost2_eq_some_iff inst.cost u.1 v.1 c).mp hc
      have hadj : (pmGraph inst).Adj u v := by
        rw [pmGraph_adj_iff]
        exact ⟨fun heq ↦ hne (congrArg Fin.val heq), by simp [hw]⟩
      refine ⟨hadj, ?_⟩
      rw [← h, pmEdgeWeight_mk, hw]; rfl
  · rintro ⟨hadj, rfl⟩
    rw [pmGraph_adj_iff] at hadj
    obtain ⟨hne, hisSome⟩ := hadj
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp hisSome
    have hc : pmCost2 inst.cost u.1 v.1 = some (2 * (w : ℤ)) :=
      (pmCost2_eq_some_iff inst.cost u.1 v.1 _).mpr
        ⟨fun h ↦ hne (Fin.ext h), w, hw, rfl⟩
    rw [hc, Option.map_some, pmEdgeWeight_mk, hw]; rfl

/-- Characterization of `isTightEdge inst.cost y u.1 v.1 = true`. -/
theorem isTightEdge_eq_true_iff (inst : MinWeightPMInst) (y : List ℤ)
    (u v : Fin inst.cost.length) :
    isTightEdge inst.cost y u.1 v.1 = true ↔
      (pmGraph inst).Adj u v ∧
        y.getD u.1 0 + y.getD v.1 0 = (2 * pmEdgeWeight inst s(u, v) : ℤ) := by
  simp only [isTightEdge_eq]
  cases hsl : edgeSlack inst.cost y u.1 v.1 with
  | none =>
    simp only [Bool.false_eq_true, false_iff, not_and]
    intro hadj
    exfalso
    have hsome := (edgeSlack_eq_some_iff inst y u v
      ((2 * pmEdgeWeight inst s(u, v) : ℤ) - y.getD u.1 0 - y.getD v.1 0)).mpr ⟨hadj, rfl⟩
    rw [hsl] at hsome; cases hsome
  | some sl =>
    obtain ⟨hadj, hslEq⟩ := (edgeSlack_eq_some_iff inst y u v sl).mp hsl
    simp only [decide_eq_true_eq]
    constructor
    · intro h0; exact ⟨hadj, by omega⟩
    · intro ⟨_, heq⟩; omega

/-- Every laminar family of distinct odd sets of cardinality `≥ 3` inside a nonempty finite set
`S` satisfies `2 * |F| + 1 ≤ |S|`. -/
theorem card_laminar_odd_ge_three {α : Type*} (S : Finset α)
    (hSne : S.Nonempty) (F : Finset (Finset α))
    (hsub : ∀ A ∈ F, A ⊆ S)
    (hodd : ∀ A ∈ F, Odd A.card)
    (hge : ∀ A ∈ F, 3 ≤ A.card)
    (hlam : ∀ A ∈ F, ∀ B ∈ F, Disjoint A B ∨ A ⊆ B ∨ B ⊆ A) :
    2 * F.card + 1 ≤ S.card := by
  classical
  induction hcard : S.card using Nat.strong_induction_on generalizing S F with
  | _ m ih =>
    by_cases hF : F = ∅
    · subst hF; rw [Finset.card_empty]; have := Finset.card_pos.mpr hSne; omega
    · have hFne : F.Nonempty := Finset.nonempty_iff_ne_empty.mpr hF
      obtain ⟨M, hMF, hMmax⟩ := F.exists_max_image Finset.card hFne
      let F_in := (F.erase M).filter fun A ↦ A ⊆ M
      let F_out := (F.erase M).filter fun A ↦ Disjoint A M
      have hsplit : F.erase M = F_in ∪ F_out := by
        ext A
        simp only [F_in, F_out, Finset.mem_union, Finset.mem_filter, Finset.mem_erase]
        constructor
        · rintro ⟨hne, hAF⟩
          rcases hlam A hAF M hMF with hdisj | hsubM | hMsub
          · exact Or.inr ⟨⟨hne, hAF⟩, hdisj⟩
          · exact Or.inl ⟨⟨hne, hAF⟩, hsubM⟩
          · exfalso
            exact hne (Finset.eq_of_subset_of_card_le hMsub (hMmax A hAF)).symm
        · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      have hdisjF : Disjoint F_in F_out := by
        rw [Finset.disjoint_left]
        intro A h1 h2
        have hAge : 3 ≤ A.card := hge A (Finset.mem_erase.mp (Finset.mem_filter.mp h1).1).2
        obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < A.card)
        exact Finset.disjoint_left.mp (Finset.mem_filter.mp h2).2 hx
          ((Finset.mem_filter.mp h1).2 hx)
      have hFcard : F.card = 1 + F_in.card + F_out.card := by
        have h1 : (F.erase M).card + 1 = F.card := Finset.card_erase_add_one hMF
        rw [hsplit, Finset.card_union_of_disjoint hdisjF] at h1
        omega
      have hSM_card : (S \ M).card = S.card - M.card :=
        Finset.card_sdiff_of_subset (hsub M hMF)
      have hMge : 3 ≤ M.card := hge M hMF
      have hMle : M.card ≤ S.card := Finset.card_le_card (hsub M hMF)
      have hOut : 2 * F_out.card ≤ S.card - M.card := by
        by_cases hSM : (S \ M).Nonempty
        · have h1 := ih (S \ M).card (by omega) (S \ M) hSM F_out
            (fun A hA ↦ Finset.subset_sdiff.mpr
              ⟨hsub A (Finset.mem_erase.mp (Finset.mem_filter.mp hA).1).2,
                (Finset.mem_filter.mp hA).2⟩)
            (fun A hA ↦ hodd A (Finset.mem_erase.mp (Finset.mem_filter.mp hA).1).2)
            (fun A hA ↦ hge A (Finset.mem_erase.mp (Finset.mem_filter.mp hA).1).2)
            (fun A hA B hB ↦ hlam A (Finset.mem_erase.mp (Finset.mem_filter.mp hA).1).2
              B (Finset.mem_erase.mp (Finset.mem_filter.mp hB).1).2) rfl
          omega
        · have hEmpty : F_out = ∅ := by
            by_contra hne
            obtain ⟨A, hA⟩ := Finset.nonempty_iff_ne_empty.mpr hne
            have hAge := hge A (Finset.mem_erase.mp (Finset.mem_filter.mp hA).1).2
            obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < A.card)
            exact hSM ⟨x, Finset.mem_sdiff.mpr
              ⟨hsub A (Finset.mem_erase.mp (Finset.mem_filter.mp hA).1).2 hx,
                Finset.disjoint_left.mp (Finset.mem_filter.mp hA).2 hx⟩⟩
          rw [hEmpty]; simp
      have hIn : 2 * F_in.card + 3 ≤ M.card := by
        by_cases hFin : F_in = ∅
        · rw [hFin]; simp; omega
        · have hFinNe : F_in.Nonempty := Finset.nonempty_iff_ne_empty.mpr hFin
          obtain ⟨N, hNF_in, hNmax⟩ := F_in.exists_max_image Finset.card hFinNe
          have hNF : N ∈ F := (Finset.mem_erase.mp (Finset.mem_filter.mp hNF_in).1).2
          have hNneM : N ≠ M := (Finset.mem_erase.mp (Finset.mem_filter.mp hNF_in).1).1
          have hNsubM : N ⊆ M := (Finset.mem_filter.mp hNF_in).2
          have hNltM : N.card < M.card :=
            Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hNsubM, hNneM⟩)
          have hNodd := hodd N hNF
          have hModd := hodd M hMF
          have hNge : 3 ≤ N.card := hge N hNF
          have hMN_card : (M \ N).card = M.card - N.card :=
            Finset.card_sdiff_of_subset hNsubM
          have hMN_ne : (M \ N).Nonempty := Finset.card_pos.mp (by omega)
          let G_in := F_in.filter fun A ↦ A ⊆ N
          let G_out := F_in.filter fun A ↦ Disjoint A N
          have hGsplit : F_in = G_in ∪ G_out := by
            ext A
            simp only [G_in, G_out, Finset.mem_union, Finset.mem_filter]
            constructor
            · intro hA
              have hAF := (Finset.mem_erase.mp (Finset.mem_filter.mp hA).1).2
              rcases hlam A hAF N hNF with hd | hs1 | hs2
              · exact Or.inr ⟨hA, hd⟩
              · exact Or.inl ⟨hA, hs1⟩
              · exact Or.inl ⟨hA, (Finset.eq_of_subset_of_card_le hs2 (hNmax A hA)).symm.subset⟩
            · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
          have hGdisj : Disjoint G_in G_out := by
            rw [Finset.disjoint_left]
            intro A h1 h2
            have hAge := hge A
              (Finset.mem_erase.mp (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).1).2
            obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < A.card)
            exact Finset.disjoint_left.mp (Finset.mem_filter.mp h2).2 hx
              ((Finset.mem_filter.mp h1).2 hx)
          have hGcard : F_in.card = G_in.card + G_out.card := by
            rw [hGsplit, Finset.card_union_of_disjoint hGdisj]
          have hGin : 2 * G_in.card + 1 ≤ N.card :=
            ih N.card (by omega) N (Finset.card_pos.mp (by omega)) G_in
              (fun A hA ↦ (Finset.mem_filter.mp hA).2)
              (fun A hA ↦ hodd A
                (Finset.mem_erase.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hA).1).1).2)
              (fun A hA ↦ hge A
                (Finset.mem_erase.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hA).1).1).2)
              (fun A hA B hB ↦ hlam A
                (Finset.mem_erase.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hA).1).1).2
                B (Finset.mem_erase.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hB).1).1).2) rfl
          have hGout : 2 * G_out.card + 1 ≤ (M \ N).card :=
            ih (M \ N).card (by omega) (M \ N) hMN_ne G_out
              (fun A hA ↦ Finset.subset_sdiff.mpr
                ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hA).1).2,
                  (Finset.mem_filter.mp hA).2⟩)
              (fun A hA ↦ hodd A
                (Finset.mem_erase.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hA).1).1).2)
              (fun A hA ↦ hge A
                (Finset.mem_erase.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hA).1).1).2)
              (fun A hA B hB ↦ hlam A
                (Finset.mem_erase.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hA).1).1).2
                B (Finset.mem_erase.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hB).1).1).2) rfl
          obtain ⟨k, hk⟩ := hModd
          omega
      omega

/-- In any running state with `n ≥ 1`, there are strictly fewer than `n` active non-trivial
blossoms, so `allocBlossomSlot` always returns a free slot `k < n` with `blossoms[k] = none`. -/
theorem allocBlossomSlot_spec {inst : MinWeightPMInst} {s : BlossomState}
    (hrun : BlossomRunningInv inst s) :
    let n := inst.cost.length
    let k := allocBlossomSlot n s.blossoms
    k < n ∧ s.blossoms.getD k none = none := by
  classical
  set n := inst.cost.length
  obtain ⟨_, hlen, _, ⟨v0, _⟩, hrec, hlam, _, _⟩ := hrun
  let activeK : Finset (Fin n) := Finset.univ.filter fun k ↦ (s.blossoms.getD k.1 none).isSome
  let F : Finset (Finset (Fin n)) := activeK.image fun k ↦ blossomVertSet n s.blossoms (n + k.1)
  have hactOfK : ∀ k ∈ activeK, IsActiveBlossom n s.blossoms (n + k.1) := fun k hk ↦ by
    have hkSub : n + k.1 - n = k.1 := by omega
    exact Or.inr ⟨Nat.le_add_right _ _, by omega, by rw [hkSub]; exact (Finset.mem_filter.mp hk).2⟩
  have hinj : Set.InjOn (fun k : Fin n ↦ blossomVertSet n s.blossoms (n + k.1)) activeK := by
    intro k1 hk1 k2 hk2 heq
    have h := hlam.2.1 _ _ (hactOfK k1 hk1) (hactOfK k2 hk2) heq
    exact Fin.ext (by omega)
  have hFcard : F.card = activeK.card := Finset.card_image_of_injOn hinj
  have hbound : 2 * F.card + 1 ≤ (Finset.univ : Finset (Fin n)).card := by
    refine card_laminar_odd_ge_three Finset.univ ⟨v0, Finset.mem_univ v0⟩ F
      (fun _ _ ↦ Finset.subset_univ _) ?_ ?_ ?_
    · intro A hA
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hA
      obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp (Finset.mem_filter.mp hk).2
      have hkSub : n + k.1 - n = k.1 := by omega
      rw [blossomVertSet_of_some (Nat.le_add_right n k.1) (by rw [hkSub]; exact hr)]
      exact (hrec k r hr).2.2.2.1
    · intro A hA
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hA
      obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp (Finset.mem_filter.mp hk).2
      have hkSub : n + k.1 - n = k.1 := by omega
      rw [blossomVertSet_of_some (Nat.le_add_right n k.1) (by rw [hkSub]; exact hr)]
      exact (hrec k r hr).2.2.2.2.1
    · intro A hA B hB
      obtain ⟨k1, hk1, rfl⟩ := Finset.mem_image.mp hA
      obtain ⟨k2, hk2, rfl⟩ := Finset.mem_image.mp hB
      exact hlam.1 _ _ (hactOfK k1 hk1) (hactOfK k2 hk2)
  have hlt : activeK.card < n := by
    rw [Finset.card_univ, Fintype.card_fin] at hbound; omega
  have hex : ∃ k ∈ List.range n, (s.blossoms.getD k none).isNone = true := by
    have hne : activeK ≠ Finset.univ := fun heq ↦ by
      rw [heq, Finset.card_univ, Fintype.card_fin] at hlt; exact Nat.lt_irrefl _ hlt
    have hss : activeK ⊂ Finset.univ := Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, hne⟩
    obtain ⟨k, _, hkNot⟩ := Finset.exists_of_ssubset hss
    refine ⟨k.1, List.mem_range.mpr k.isLt, ?_⟩
    have hnotSome : (s.blossoms.getD k.1 none).isSome = false := by
      cases hs : (s.blossoms.getD k.1 none).isSome
      · rfl
      · exfalso; exact hkNot (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hs⟩)
    cases hget : s.blossoms.getD k.1 none <;> simp_all
  dsimp only
  simp only [allocBlossomSlot_eq]
  cases hf : (List.range n).find? (fun k ↦ (s.blossoms.getD k none).isNone) with
  | none =>
    obtain ⟨k, hk, hkn⟩ := hex
    have hcontr := List.find?_eq_none.mp hf k hk
    rw [hkn] at hcontr; exact absurd rfl hcontr
  | some k =>
    have hklt : k < n := List.mem_range.mp (List.mem_of_find?_eq_some hf)
    have hkn : (s.blossoms.getD k none).isNone = true :=
      List.find?_some (p := fun k ↦ (s.blossoms.getD k none).isNone) hf
    simp only [Option.getD_some]
    exact ⟨hklt, by cases hget : s.blossoms.getD k none <;> simp_all⟩

/-- Every surface blossom `b` in a running state is active and `< 2 * n`. -/
theorem isActiveBlossom_of_surface {n : ℕ} {s : BlossomState} (hlam : LaminarSurface n s)
    {b : ℕ} (hb : IsSurfaceBlossom n s b) : IsActiveBlossom n s.blossoms b := by
  obtain ⟨v, rfl⟩ := hb; exact (hlam.2.2 v).1

/-- Every active blossom has ID `< 2 * n`. -/
theorem lt_two_mul_of_isActiveBlossom {n : ℕ} {bl : List (Option BlossomRec)} {b : ℕ}
    (h : IsActiveBlossom n bl b) : b < 2 * n := by
  rcases h with h1 | ⟨_, h2, _⟩ <;> omega

/-- Surface blossoms have pairwise disjoint vertex sets, and at most `n` surface blossoms exist. -/
theorem card_surface_blossoms_le {n : ℕ} {s : BlossomState}
    (T : Finset ℕ) (hT : ∀ b ∈ T, IsSurfaceBlossom n s b) : T.card ≤ n := by
  classical
  have hex : ∀ b ∈ T, ∃ v : Fin n, s.surface.getD v.1 v.1 = b := fun b hb ↦ hT b hb
  by_cases hT0 : T = ∅
  · subst hT0; simp
  · have hpos : 0 < T.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hT0)
    have hle : T.card ≤ (Finset.univ : Finset (Fin n)).card :=
      Finset.card_le_card_of_injOn
        (fun b ↦ if hb : b ∈ T then (hex b hb).choose else ⟨0, by
          obtain ⟨b0, hb0⟩ := Finset.card_pos.mp hpos
          exact Nat.zero_lt_of_lt (hex b0 hb0).choose.isLt⟩)
        (fun _ _ ↦ Finset.mem_univ _)
        (fun b1 hb1 b2 hb2 heq ↦ by
          simp only [Finset.mem_coe] at hb1 hb2
          simp only [hb1, hb2, ↓reduceDIte] at heq
          rw [← (hex b1 hb1).choose_spec, ← (hex b2 hb2).choose_spec, heq])
    simpa using hle

/-- Exact structural characterization of `pathFromRoot` for any tree surface blossom `b`
(`label[b] ∈ {1, 2}`). -/
theorem pathFromRoot_spec {inst : MinWeightPMInst} {s : BlossomState}
    {depth : ℕ → ℕ}
    (hdepth : ∀ b, IsSurfaceBlossom inst.cost.length s b →
      let baseB := blossomBase inst.cost.length s.blossoms b
      (∃ hb : baseB < inst.cost.length,
        (⟨baseB, hb⟩ : Fin inst.cost.length) ∈ blossomVertSet inst.cost.length s.blossoms b ∧
        ∀ w : Fin inst.cost.length, w ∈ blossomVertSet inst.cost.length s.blossoms b →
          s.mate.getD baseB none ≠ some w.1) ∧
      (s.mate.getD baseB none = none →
        s.label.getD b 0 = 1 ∧ s.parentEdge.getD b none = none ∧
        s.root.getD b b = b ∧ depth b = 0) ∧
      (s.label.getD b 0 = 0 →
        s.parentEdge.getD b none = none ∧ s.root.getD b b = b ∧
        ∃ m : Fin inst.cost.length, s.mate.getD baseB none = some m.1 ∧
          let bm := s.surface.getD m.1 m.1
          bm ≠ b ∧ s.label.getD bm 0 = 0 ∧
          m.1 = blossomBase inst.cost.length s.blossoms bm) ∧
      (s.label.getD b 0 = 1 → (s.mate.getD baseB none).isSome →
        ∃ m : Fin inst.cost.length, s.mate.getD baseB none = some m.1 ∧
          let bm := s.surface.getD m.1 m.1
          bm ≠ b ∧ s.label.getD bm 0 = 2 ∧ s.parentEdge.getD b none = some (m.1, baseB) ∧
          s.root.getD b b = s.root.getD bm bm ∧ depth b = depth bm + 1 ∧ Even (depth b)) ∧
      (s.label.getD b 0 = 2 →
        (∃ p q : Fin inst.cost.length, s.parentEdge.getD b none = some (p.1, q.1) ∧
          let bp := s.surface.getD p.1 p.1
          bp ≠ b ∧ q ∈ blossomVertSet inst.cost.length s.blossoms b ∧ s.label.getD bp 0 = 1 ∧
          (pmGraph inst).Adj p q ∧ isTightEdge inst.cost s.y p.1 q.1 = true ∧
          s.root.getD b b = s.root.getD bp bp ∧ depth b = depth bp + 1 ∧ Odd (depth b)) ∧
        (∃ m : Fin inst.cost.length, s.mate.getD baseB none = some m.1 ∧
          let bm := s.surface.getD m.1 m.1
          bm ≠ b ∧ s.label.getD bm 0 = 1 ∧
          m.1 = blossomBase inst.cost.length s.blossoms bm ∧
          s.parentEdge.getD bm none = some (baseB, m.1))))
    {b : ℕ} (hb : IsSurfaceBlossom inst.cost.length s b)
    (hlb : s.label.getD b 0 = 1 ∨ s.label.getD b 0 = 2) :
    let P := pathFromRoot inst.cost.length s b
    depth b < inst.cost.length ∧
    P.length = depth b + 1 ∧
    P.getD 0 0 = s.root.getD b b ∧
    P.getD (depth b) 0 = b ∧
    P.Nodup ∧
    (∀ i (hi : i < P.length),
      IsSurfaceBlossom inst.cost.length s (P[i]'hi) ∧
      depth (P[i]'hi) = i ∧
      s.root.getD (P[i]'hi) (P[i]'hi) = s.root.getD b b ∧
      s.label.getD (P[i]'hi) 0 = (if i % 2 = 0 then 1 else 2)) ∧
    (∀ i (hi : i + 1 < P.length),
      parentBlossom s (P[i + 1]'hi) = some (P[i]'(Nat.lt_of_succ_lt hi))) := by
  classical
  set n := inst.cost.length
  -- Helper: climbing one step from any tree surface blossom `c` with `depth c > 0`
  have hstep : ∀ c, IsSurfaceBlossom n s c → (s.label.getD c 0 = 1 ∨ s.label.getD c 0 = 2) →
      (depth c = 0 → parentBlossom s c = none ∧ s.root.getD c c = c ∧ s.label.getD c 0 = 1) ∧
      (0 < depth c → ∃ p, parentBlossom s c = some p ∧ IsSurfaceBlossom n s p ∧
        (s.label.getD p 0 = 1 ∨ s.label.getD p 0 = 2) ∧
        s.root.getD c c = s.root.getD p p ∧ depth c = depth p + 1 ∧
        (s.label.getD c 0 = 1 → s.label.getD p 0 = 2) ∧
        (s.label.getD c 0 = 2 → s.label.getD p 0 = 1)) := by
    intro c hc hlc
    obtain ⟨_, hexp, _, houter, hinner⟩ := hdepth c hc
    constructor
    · intro hd0
      rcases hlc with hl1 | hl2
      · cases hm : s.mate.getD (blossomBase n s.blossoms c) none with
        | none =>
          obtain ⟨_, hpe, hrt, _⟩ := hexp hm
          exact ⟨by simp only [parentBlossom_eq]; rw [hpe], hrt, hl1⟩
        | some m =>
          obtain ⟨_, _, _, _, _, _, hdeq, _⟩ := houter hl1 (by rw [hm]; rfl)
          omega
      · obtain ⟨⟨_, _, _, _, _, _, _, _, _, hdeq, _⟩, _⟩ := hinner hl2
        omega
    · intro hdpos
      rcases hlc with hl1 | hl2
      · cases hm : s.mate.getD (blossomBase n s.blossoms c) none with
        | none =>
          obtain ⟨_, _, _, hd0⟩ := hexp hm; omega
        | some m =>
          obtain ⟨m', hm', _, hlbm, hpe, hrt, hdeq, _⟩ := houter hl1 (by rw [hm]; rfl)
          refine ⟨s.surface.getD m'.1 m'.1, ?_, ⟨m', rfl⟩, Or.inr hlbm, hrt, hdeq,
            fun _ ↦ hlbm, fun h ↦ by omega⟩
          simp only [parentBlossom_eq]; rw [hpe]
      · obtain ⟨⟨p, q, hpe, _, _, hlbp, _, _, hrt, hdeq, _⟩, _⟩ := hinner hl2
        refine ⟨s.surface.getD p.1 p.1, ?_, ⟨p, rfl⟩, Or.inl hlbp, hrt, hdeq,
          fun h ↦ by omega, fun _ ↦ hlbp⟩
        simp only [parentBlossom_eq]; rw [hpe]
  -- Prove by induction on `d = depth c` that `(pathStep s)^[d] (c, [c])` produces the exact path:
  have hmain : ∀ d c, IsSurfaceBlossom n s c → (s.label.getD c 0 = 1 ∨ s.label.getD c 0 = 2) →
      depth c = d →
      ∃ P : List ℕ,
        (pathStep s)^[d] (c, [c]) = (s.root.getD c c, P) ∧
        parentBlossom s (s.root.getD c c) = none ∧
        P.length = d + 1 ∧
        P.getD 0 0 = s.root.getD c c ∧
        P.getD d 0 = c ∧
        (∀ i (hi : i < P.length),
          IsSurfaceBlossom n s (P[i]'hi) ∧ depth (P[i]'hi) = i ∧
          s.root.getD (P[i]'hi) (P[i]'hi) = s.root.getD c c ∧
          s.label.getD (P[i]'hi) 0 = (if i % 2 = 0 then 1 else 2)) ∧
        (∀ i (hi : i + 1 < P.length),
          parentBlossom s (P[i + 1]'hi) = some (P[i]'(Nat.lt_of_succ_lt hi))) := by
    intro d
    induction d with
    | zero =>
      intro c hc hlc hd0
      obtain ⟨hpb, hrt, hl1⟩ := (hstep c hc hlc).1 hd0
      refine ⟨[c], by simp only [Function.iterate_zero, id_eq]; rw [hrt],
        by rw [hrt]; exact hpb, rfl,
        by rw [List.getD_eq_getElem _ _ (by simp), hrt]; rfl,
        by rw [List.getD_eq_getElem _ _ (by simp)]; rfl, ?_,
        fun i hi ↦ by simp at hi⟩
      intro i hi
      have hi0 : i = 0 := by simp at hi; omega
      subst hi0
      simp only [List.getElem_cons_zero, Nat.zero_mod, ↓reduceIte]
      exact ⟨hc, hd0, trivial, hl1⟩
    | succ k ih =>
      intro c hc hlc hdk
      obtain ⟨p, hpb, hpSurf, hlp, hrt, hdeq, h12, h21⟩ := (hstep c hc hlc).2 (by omega)
      have hdp : depth p = k := by omega
      obtain ⟨P0, hiter0, hpbRt, hlen0, h0, hlast0, hall0, hcon0⟩ := ih p hpSurf hlp hdp
      have hshift : ∀ t (a : ℕ) (xs ys : List ℕ),
          (pathStep s)^[t] (a, xs ++ ys) =
            (((pathStep s)^[t] (a, xs)).1, ((pathStep s)^[t] (a, xs)).2 ++ ys) := by
        intro t
        induction t with
        | zero => intro a xs ys; rfl
        | succ m ihm =>
          intro a xs ys
          rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ihm]
          set st := (pathStep s)^[m] (a, xs)
          dsimp only [pathStep_eq]
          cases parentBlossom s st.1 <;> simp
      have hiter : (pathStep s)^[k + 1] (c, [c]) = (s.root.getD c c, P0 ++ [c]) := by
        rw [Function.iterate_succ_apply]
        have h1 : pathStep s (c, [c]) = (p, [p] ++ [c]) := by simp [pathStep_eq, hpb]
        rw [h1, hshift, hiter0, hrt]
      have hlcEq : s.label.getD c 0 = (if (k + 1) % 2 = 0 then 1 else 2) := by
        have hlpEq := (hall0 k (by omega)).2.2.2
        have hPk : P0[k]'(by omega) = p := by
          rw [← List.getD_eq_getElem _ 0 (by omega)]; exact hlast0
        rw [hPk] at hlpEq
        by_cases hke : k % 2 = 0
        · have hk1 : (k + 1) % 2 ≠ 0 := by omega
          simp only [hke, ↓reduceIte] at hlpEq
          simp only [hk1, ↓reduceIte]
          rcases hlc with h1 | h2
          · exfalso; have := h12 h1; omega
          · exact h2
        · have hk1 : (k + 1) % 2 = 0 := by omega
          simp only [hke, ↓reduceIte] at hlpEq
          simp only [hk1, ↓reduceIte]
          rcases hlc with h1 | h2
          · exact h1
          · exfalso; have := h21 h2; omega
      refine ⟨P0 ++ [c], hiter, hrt ▸ hpbRt, by simp [hlen0], ?_, ?_, ?_, ?_⟩
      · rw [List.getD_eq_getElem _ _ (by simp [hlen0]),
          List.getElem_append_left (by omega), ← List.getD_eq_getElem _ 0 (by omega), h0, hrt]
      · rw [List.getD_eq_getElem _ _ (by simp [hlen0]),
          List.getElem_append_right (by omega)]
        simp [hlen0]
      · intro i hi
        by_cases hilt : i < P0.length
        · rw [List.getElem_append_left hilt]
          have h := hall0 i hilt
          exact ⟨h.1, h.2.1, by rw [h.2.2.1, ← hrt], h.2.2.2⟩
        · have hieq : i = k + 1 := by simp [hlen0] at hi; omega
          subst i
          have hget : (P0 ++ [c])[k + 1]'hi = c := by
            rw [List.getElem_append_right (by omega)]; simp [hlen0]
          rw [hget]
          exact ⟨hc, hdk, rfl, hlcEq⟩
      · intro i hi
        by_cases hi1 : i + 1 < P0.length
        · rw [List.getElem_append_left hi1, List.getElem_append_left (Nat.lt_of_succ_lt hi1)]
          exact hcon0 i hi1
        · have hieq : i = k := by simp [hlen0] at hi; omega
          subst i
          have hget1 : (P0 ++ [c])[k + 1]'hi = c := by
            rw [List.getElem_append_right (by omega)]; simp [hlen0]
          have hget0 : (P0 ++ [c])[k]'(Nat.lt_of_succ_lt hi) = p := by
            rw [List.getElem_append_left (by omega), ← List.getD_eq_getElem _ 0 (by omega)]
            exact hlast0
          rw [hget1, hget0]; exact hpb
  obtain ⟨P, hiterD, hpbRt, hlenP, h0, hlast, hall, hcon⟩ := hmain (depth b) b hb hlb rfl
  have hnodup : P.Nodup := by
    rw [List.nodup_iff_injective_getElem]
    intro i j hij
    dsimp only at hij
    have h1 := (hall i.1 i.isLt).2.1
    have h2 := (hall j.1 j.isLt).2.1
    rw [hij] at h1
    exact Fin.ext (by omega)
  have hdlt : depth b < n := by
    have hcard : P.toFinset.card = P.length := List.toFinset_card_of_nodup hnodup
    have hle := card_surface_blossoms_le P.toFinset fun c hc ↦ by
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (List.mem_toFinset.mp hc)
      exact (hall i hi).1
    omega
  have hfix : ∀ t, (pathStep s)^[t] (s.root.getD b b, P) = (s.root.getD b b, P) := by
    intro t
    induction t with
    | zero => rfl
    | succ m ihm =>
      rw [Function.iterate_succ_apply', ihm]
      simp only [pathStep_eq]; rw [hpbRt]
  have hPeq : pathFromRoot n s b = P := by
    simp only [pathFromRoot_eq]
    have hsplit : n = (n - depth b) + depth b := by omega
    conv_lhs => rw [hsplit, Function.iterate_add_apply, hiterD, hfix]
  dsimp only
  rw [hPeq]
  exact ⟨hdlt, hlenP, h0, hlast, hnodup, hall, hcon⟩

/-! ### Establishment of `BlossomInv` on `initState` and `resetForest` -/

/-- No graph on an odd number of vertices has a perfect matching. -/
theorem not_hasPerfectMatching_of_odd {inst : MinWeightPMInst}
    (hodd : Odd inst.cost.length) : ¬ HasPerfectMatchingOfCostLe inst := by
  rw [hasPerfectMatchingOfCostLe_iff]
  rintro ⟨M, hM, _⟩
  obtain ⟨f, hinv, _, hfg, _⟩ := exists_involution_of_isPerfectMatching inst hM
  have hcard := card_filter_involution_le_of_odd (Finset.univ : Finset (Fin inst.cost.length))
    (by simpa using hodd) hinv (fun u ↦ (hfg u).ne.symm)
  simp only [Finset.mem_univ, Finset.filter_true, Finset.card_univ, Fintype.card_fin] at hcard
  obtain ⟨m, hm⟩ := hodd
  omega

/-- `initState inst` satisfies `BlossomInv inst`. -/
theorem blossomInv_initState (inst : MinWeightPMInst) : BlossomInv inst (initState inst) := by
  unfold BlossomInv
  dsimp only [initState_eq]
  set n := inst.cost.length
  by_cases hn0 : n = 0
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hn0)]; dsimp only
    refine ⟨⟨⟨by simp, fun u ↦ Fin.elim0 (hn0 ▸ u)⟩, fun u ↦ Fin.elim0 (hn0 ▸ u)⟩,
      ⟨fun k ↦ Fin.elim0 (hn0 ▸ k), fun u ↦ Fin.elim0 (hn0 ▸ u)⟩,
      fun u ↦ Fin.elim0 (hn0 ▸ u), fun k ↦ Fin.elim0 (hn0 ▸ k)⟩
  · by_cases hodd : n % 2 = 1
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hn0),
        ite_eq_left_of_eq_true _ _ (eq_true hodd)]; dsimp only
      exact not_hasPerfectMatching_of_odd ⟨n / 2, by omega⟩
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hn0),
        ite_eq_right_of_eq_false _ _ (eq_false hodd)]; dsimp only
      have hnEven : Even n := ⟨n / 2, by omega⟩
      have hnPos : 0 < n := by omega
      have hblNone : ∀ k, (List.replicate n (none : Option BlossomRec)).getD k none = none := by
        intro k
        by_cases h : k < n
        · rw [list_getD_replicate _ _ _ h]
        · rw [List.getD_eq_default _ _ (by simp; omega)]
      have hactIff : ∀ b, IsActiveBlossom n (List.replicate n none) b ↔ b < n := by
        intro b; unfold IsActiveBlossom; simp only [hblNone, Option.isSome_none, Bool.false_eq_true,
          and_false, or_false]
      refine ⟨hnEven, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · exact ⟨by simp, by simp, by simp, by simp, by simp, by simp, by simp⟩
      · refine ⟨by simp, fun u v h ↦ ?_⟩
        rw [list_getD_replicate _ _ _ u.isLt] at h; cases h
      · exact ⟨⟨0, hnPos⟩, list_getD_replicate _ _ _ hnPos⟩
      · intro k r hr; rw [hblNone] at hr; cases hr
      · refine ⟨?_, ?_, ?_⟩
        · intro b1 b2 h1 h2
          rw [hactIff] at h1 h2
          by_cases heq : b1 = b2
          · subst heq; exact Or.inr (Or.inl Finset.Subset.rfl)
          · left
            rw [blossomVertSet_singleton h1, blossomVertSet_singleton h2]
            simp [Fin.ext_iff, heq]
        · intro b1 b2 h1 h2 heq
          rw [hactIff] at h1 h2
          rw [blossomVertSet_singleton h1, blossomVertSet_singleton h2] at heq
          have hmem : (⟨b1, h1⟩ : Fin n) ∈ ({⟨b2, h2⟩} : Finset (Fin n)) :=
            heq ▸ Finset.mem_singleton_self _
          simpa [Fin.ext_iff] using hmem
        · intro v
          have hsv : (List.range n).getD v.1 v.1 = v.1 := by
            rw [List.getD_eq_getElem _ _ (by rw [List.length_range]; exact v.isLt),
              List.getElem_range]
          rw [hsv]
          refine ⟨(hactIff _).mpr v.isLt, (mem_blossomVertSet_of_lt v.isLt v).mpr rfl, ?_, ?_⟩
          · intro b hb hvB
            rw [hactIff] at hb
            have hveq : v.1 = b := (mem_blossomVertSet_of_lt hb v).mp hvB
            subst hveq; exact Finset.Subset.rfl
          · intro w hw
            have hweq : w.1 = v.1 := (mem_blossomVertSet_of_lt v.isLt w).mp hw
            rw [List.getD_eq_getElem _ _ (by rw [List.length_range]; exact w.isLt),
              List.getElem_range, hweq]
      · refine ⟨⟨(fun k r hr ↦ by rw [hblNone] at hr; cases hr), fun u v _ ↦ ?_⟩, ?_, ?_, ⟨0, ?_⟩⟩
        · have hbi : blossomInternalSum n (List.replicate n none) u v = 0 := by
            simp only [blossomInternalSum_eq]
            exact Finset.sum_eq_zero fun k _ ↦ by simp only [hblNone]
          rw [list_getD_replicate _ _ _ u.isLt, list_getD_replicate _ _ _ v.isLt, hbi]
          omega
        · intro u v h; rw [list_getD_replicate _ _ _ u.isLt] at h; cases h
        · intro u v _
          rw [list_getD_replicate _ _ _ u.isLt, list_getD_replicate _ _ _ v.isLt]; simp
        · intro v _
          rw [list_getD_replicate _ _ _ v.isLt]; simp
      · refine ⟨?_, ⟨fun _ ↦ 0, ?_⟩⟩
        · intro b hb
          rw [list_getD_range_map _ _ _ hb]
          refine ⟨by split_ifs <;> omega, fun hnot ↦ ?_⟩
          split_ifs with hlt
          · exfalso
            refine hnot ⟨⟨b, hlt⟩, ?_⟩
            rw [List.getD_eq_getElem _ _ (by rw [List.length_range]; exact hlt), List.getElem_range]
          · rfl
        · intro b hb
          obtain ⟨v, hv⟩ := hb
          have hbv : b = v.1 := by
            rw [List.getD_eq_getElem _ _ (by rw [List.length_range]; exact v.isLt),
              List.getElem_range] at hv
            exact hv.symm
          subst hbv
          have hbase : blossomBase n (List.replicate n none) v.1 = v.1 := by
            simp only [blossomBase_eq]; rw [ite_eq_left_of_eq_true _ _ (eq_true v.isLt)]
          have hlbl :
              ((List.range (2 * n)).map fun b ↦ if b < n then 1 else 0).getD v.1 0 = 1 := by
            rw [list_getD_range_map _ _ _ (by omega)]
            rw [ite_eq_left_of_eq_true _ _ (eq_true v.isLt)]
          have hpe : (List.replicate (2 * n) (none : Option (ℕ × ℕ))).getD v.1 none = none :=
            list_getD_replicate _ _ _ (by omega)
          have hrt : (List.range (2 * n)).getD v.1 v.1 = v.1 := by
            rw [List.getD_eq_getElem _ _ (by rw [List.length_range]; omega), List.getElem_range]
          have hmt : (List.replicate n (none : Option ℕ)).getD v.1 none = none :=
            list_getD_replicate _ _ _ v.isLt
          rw [hbase]
          refine ⟨⟨v.isLt, (mem_blossomVertSet_of_lt v.isLt v).mpr rfl,
              fun _ _ h ↦ by rw [hmt] at h; cases h⟩,
            fun _ ↦ ⟨hlbl, hpe, hrt, rfl⟩,
            fun h0 ↦ (by rw [hlbl] at h0; omega),
            fun _ hs ↦ (by rw [hmt] at hs; cases hs),
            fun h2 ↦ (by rw [hlbl] at h2; omega)⟩

/-- `resetForest` establishes `BlossomInv` whenever the matching, duals, laminar blossoms,
surface partition, and exposed-vertex parity are valid. -/
theorem blossomInv_resetForest {inst : MinWeightPMInst}
    {mate : List (Option ℕ)} {y : List ℤ}
    {bl : List (Option BlossomRec)} {surface : List ℕ}
    (hnEven : Even inst.cost.length)
    (hmLen : mate.length = inst.cost.length)
    (hyLen : y.length = inst.cost.length)
    (hblLen : bl.length = inst.cost.length)
    (hsfLen : surface.length = inst.cost.length)
    (hmValid : IsValidMatchingVec inst mate)
    (hrec : ∀ k : Fin inst.cost.length, ∀ r : BlossomRec, bl.getD k.1 none = some r →
      BlossomRecValid inst mate y bl (inst.cost.length + k.1) r)
    (hlam : LaminarSurface inst.cost.length
      ⟨mate, y, bl, surface, List.replicate (2 * inst.cost.length) 0,
        List.replicate (2 * inst.cost.length) none, List.range (2 * inst.cost.length), none⟩)
    (hdual : DualFeasible inst y bl)
    (htight : ∀ u v : Fin inst.cost.length, mate.getD u.1 none = some v.1 →
      y.getD u.1 0 + y.getD v.1 0 - blossomInternalSum inst.cost.length bl u v =
        (2 * pmEdgeWeight inst s(u, v) : ℤ))
    (hsamePar : ∀ u v : Fin inst.cost.length, surface.getD u.1 u.1 = surface.getD v.1 v.1 →
      2 ∣ (y.getD u.1 0 - y.getD v.1 0))
    (hexpPar : ∃ p : ℤ, ∀ v : Fin inst.cost.length,
      mate.getD (blossomBase inst.cost.length bl (surface.getD v.1 v.1)) none = none →
      2 ∣ (y.getD v.1 0 - p)) :
    BlossomInv inst (resetForest inst.cost.length mate y bl surface) := by
  unfold BlossomInv
  dsimp only [resetForest_eq]
  set n := inst.cost.length
  by_cases hexp : ((List.range n).any fun v ↦ (mate.getD v none).isNone) = true
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hexp)]; dsimp only
    have hexV : ∃ v : Fin n, mate.getD v.1 none = none := by
      rw [List.any_eq_true] at hexp
      obtain ⟨v, hv, hnone⟩ := hexp
      refine ⟨⟨v, List.mem_range.mp hv⟩, ?_⟩
      cases hm : mate.getD v none <;> simp_all
    have hsurfMem : ∀ b, natMem surface b = true ↔
        IsSurfaceBlossom n (resetForest n mate y bl surface) b := by
      intro b
      rw [natMem_eq_true_iff]
      constructor
      · intro hmem
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hmem
        have hilt : i < n := hsfLen ▸ hi
        exact ⟨⟨i, hilt⟩, by
          simp only [resetForest_eq]
          exact List.getD_eq_getElem _ _ hi⟩
      · rintro ⟨v, hv⟩
        simp only [resetForest_eq] at hv
        rw [List.getD_eq_getElem _ _ (hsfLen.symm ▸ v.isLt)] at hv
        exact hv ▸ List.getElem_mem (hsfLen.symm ▸ v.isLt)
    have hbaseProps : ∀ b, IsSurfaceBlossom n (resetForest n mate y bl surface) b →
        let baseB := blossomBase n bl b
        (∃ hb : baseB < n, (⟨baseB, hb⟩ : Fin n) ∈ blossomVertSet n bl b ∧
          ∀ w : Fin n, w ∈ blossomVertSet n bl b → mate.getD baseB none ≠ some w.1) ∧
        (∀ v : Fin n, v ∈ blossomVertSet n bl b → v.1 ≠ baseB →
          ∃ w : Fin n, w ∈ blossomVertSet n bl b ∧ mate.getD v.1 none = some w.1) := by
      intro b hb
      have hact := isActiveBlossom_of_surface hlam hb
      rcases hact with hlt | ⟨hge, hlt2, hsome⟩
      · have hbaseEq : blossomBase n bl b = b := by
          simp only [blossomBase_eq]; rw [ite_eq_left_of_eq_true _ _ (eq_true hlt)]
        rw [hbaseEq]
        refine ⟨⟨hlt, (mem_blossomVertSet_of_lt hlt ⟨b, hlt⟩).mpr rfl, fun w hw hm ↦ ?_⟩,
          fun v hv hne ↦ absurd ((mem_blossomVertSet_of_lt hlt v).mp hv) hne⟩
        have hwb : w.1 = b := (mem_blossomVertSet_of_lt hlt w).mp hw
        obtain ⟨_, hadj, _⟩ := hmValid.2 ⟨b, hlt⟩ w.1 hm
        exact hadj.ne (Fin.ext hwb.symm)
      · obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp hsome
        have hklt : b - n < n := by omega
        obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hbaseP, hinnerP, _⟩ :=
          hrec ⟨b - n, hklt⟩ r hr
        have hVeq : blossomVertSet n bl b = blossomVertFinset n r :=
          blossomVertSet_of_some hge hr
        have hbaseEq : blossomBase n bl b = r.base := by
          simp only [blossomBase_eq]; rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega)), hr]
        rw [hbaseEq, hVeq]
        exact ⟨hbaseP, hinnerP⟩
    refine ⟨hnEven, ⟨hmLen, hyLen, hblLen, hsfLen, by simp, by simp, by simp⟩,
      hmValid, hexV, hrec, hlam, ?_, ?_⟩
    · refine ⟨hdual, htight, hsamePar, ?_⟩
      obtain ⟨p, hp⟩ := hexpPar
      refine ⟨p, fun v hlb ↦ ?_⟩
      have hsvLt : surface.getD v.1 v.1 < 2 * n :=
        lt_two_mul_of_isActiveBlossom (hlam.2.2 v).1
      rw [list_getD_range_map _ _ _ hsvLt] at hlb
      by_cases hcond : (natMem surface (surface.getD v.1 v.1) &&
          (mate.getD (blossomBase n bl (surface.getD v.1 v.1)) none).isNone) = true
      · simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at hcond
        exact hp v hcond.2
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hcond)] at hlb
        rcases hlb with h | h <;> omega
    · refine ⟨?_, ⟨fun _ ↦ 0, ?_⟩⟩
      · intro b hb
        rw [list_getD_range_map _ _ _ hb]
        refine ⟨by split_ifs <;> omega, fun hnot ↦ ?_⟩
        have hnm : natMem surface b = false := by
          cases hn : natMem surface b
          · rfl
          · exact absurd ((hsurfMem b).mp hn) hnot
        simp [hnm]
      · intro b hb
        have hbLt : b < 2 * n := lt_two_mul_of_isActiveBlossom (isActiveBlossom_of_surface hlam hb)
        have hnm : natMem surface b = true := (hsurfMem b).mpr hb
        have hlblEq : ((List.range (2 * n)).map fun c ↦
            if (natMem surface c && (mate.getD (blossomBase n bl c) none).isNone) = true
            then 1 else 0).getD b 0 =
            if (mate.getD (blossomBase n bl b) none).isNone then 1 else 0 := by
          rw [list_getD_range_map _ _ _ hbLt]; simp [hnm]
        have hpeEq : (List.replicate (2 * n) (none : Option (ℕ × ℕ))).getD b none = none :=
          list_getD_replicate _ _ _ hbLt
        have hrtEq : (List.range (2 * n)).getD b b = b := by
          rw [List.getD_eq_getElem _ _ (by simp [hbLt]), List.getElem_range]
        obtain ⟨⟨hbaseLt, hbaseV, hbaseOut⟩, hinner⟩ := hbaseProps b hb
        refine ⟨⟨hbaseLt, hbaseV, hbaseOut⟩, ?_, ?_, ?_, ?_⟩
        · intro hmNone
          rw [hlblEq, hmNone]; exact ⟨rfl, hpeEq, hrtEq, rfl⟩
        · intro hl0
          rw [hlblEq] at hl0
          have hmSome : (mate.getD (blossomBase n bl b) none).isSome := by
            cases hm : mate.getD (blossomBase n bl b) none
            · rw [hm] at hl0; cases hl0
            · rfl
          obtain ⟨m, hm⟩ := Option.isSome_iff_exists.mp hmSome
          obtain ⟨hmlt, _, hmsym⟩ := hmValid.2 ⟨blossomBase n bl b, hbaseLt⟩ m hm
          set bm := surface.getD m m
          have hbmSurf : IsSurfaceBlossom n (resetForest n mate y bl surface) bm :=
            ⟨⟨m, hmlt⟩, rfl⟩
          have hbmNe : bm ≠ b := by
            intro heq
            have hmV : (⟨m, hmlt⟩ : Fin n) ∈ blossomVertSet n bl b :=
              heq ▸ (hlam.2.2 ⟨m, hmlt⟩).2.1
            exact hbaseOut ⟨m, hmlt⟩ hmV hm
          obtain ⟨⟨_, _, _⟩, hbmInner⟩ := hbaseProps bm hbmSurf
          have hmBase : m = blossomBase n bl bm := by
            by_contra hne
            obtain ⟨w, hwV, hmw⟩ := hbmInner ⟨m, hmlt⟩ (hlam.2.2 ⟨m, hmlt⟩).2.1 hne
            rw [hmsym] at hmw
            have hbaseEq : blossomBase n bl b = w.1 := Option.some.inj hmw
            have hfin : (⟨blossomBase n bl b, hbaseLt⟩ : Fin n) = w := Fin.ext hbaseEq
            have hbaseInBm : (⟨blossomBase n bl b, hbaseLt⟩ : Fin n) ∈ blossomVertSet n bl bm :=
              hfin ▸ hwV
            have hsEq := (hlam.2.2 ⟨m, hmlt⟩).2.2.2 ⟨blossomBase n bl b, hbaseLt⟩ hbaseInBm
            obtain ⟨v0, hv0⟩ := hb
            have hsBase := (hlam.2.2 v0).2.2.2 ⟨blossomBase n bl b, hbaseLt⟩ (hv0.symm ▸ hbaseV)
            dsimp only at hsEq hsBase hv0
            exact hbmNe (hsEq.symm.trans (hsBase.trans hv0))
          have hbmLt : bm < 2 * n := lt_two_mul_of_isActiveBlossom (hlam.2.2 ⟨m, hmlt⟩).1
          have hbmLbl : ((List.range (2 * n)).map fun c ↦
              if (natMem surface c && (mate.getD (blossomBase n bl c) none).isNone) = true
              then 1 else 0).getD bm 0 = 0 := by
            rw [list_getD_range_map _ _ _ hbmLt, ← hmBase, hmsym]; simp
          exact ⟨hpeEq, hrtEq, ⟨m, hmlt⟩, hm, hbmNe, hbmLbl, hmBase⟩
        · intro hl1 hmSome
          rw [hlblEq] at hl1
          cases hm : mate.getD (blossomBase n bl b) none with
          | none => rw [hm] at hmSome; cases hmSome
          | some _ => rw [hm] at hl1; cases hl1
        · intro hl2
          rw [hlblEq] at hl2
          split_ifs at hl2
          omega
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hexp)]; dsimp only
    have hallSome : ∀ u : Fin n, (mate.getD u.1 none).isSome := by
      intro u
      have hfalse : ((List.range n).any fun v ↦ (mate.getD v none).isNone) = false :=
        Bool.eq_false_iff.mpr hexp
      have hu := List.any_eq_false.mp hfalse u.1 (List.mem_range.mpr u.isLt)
      cases hm : mate.getD u.1 none
      · simp_all
      · simp_all
    exact ⟨⟨hmValid, hallSome⟩, hdual, htight,
      fun k r hr ↦ blossomRecValid_full_card (hrec k r hr)⟩

end Papers.arxiv_2002_10627
