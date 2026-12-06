module

public import MetricTSP.Tour.Split
import Mathlib.Data.List.Perm.Basic

/-!
# The vertex split on tours and Hamiltonian cycles (Section 1.1)

Relates tours of `Fin n` and tours / Hamiltonian cycles of `Fin (n + 1)` under the vertex split
of `MetricTSP/Tour/Split.lean`:

* `tourCost_rotate`: cyclic rotation of a list does not change `tourCost`.
* `insertV0`, `isTour_insertV0`, `tourCost_insertV0`, `exists_split_hamiltonianCycle`: inserting
  `v₀ = n` immediately after `0` turns any tour of `Fin n` (`2 ≤ n`) into a tour and Hamiltonian
  cycle of `Fin (n + 1)` containing `splitEdge n` with the same cost.
* `removeV0`, `isTour_removeV0`, `tourCost_removeV0_le`: deleting `v₀ = n` turns any tour of
  `Fin (n + 1)` into a tour of `Fin n` of no greater cost.
* `optCost_splitDist`: for `2 ≤ n` and metric `c`, `optCost (splitDist hn c) = optCost c`.
-/

@[expose] public section

namespace MetricTSP

open Finset

/-! ## Rotation invariance of `tourCost` -/

/-- Rotating a list by `1` does not change `tourCost`. -/
theorem tourCost_rotate_one {n : ℕ} (c : Fin n → Fin n → ℕ) (l : List ℕ) :
    tourCost c (l.rotate 1) = tourCost c l := by
  cases l with
  | nil => rfl
  | cons a xs =>
    cases xs with
    | nil => simp [tourCost]
    | cons b ys =>
      unfold tourCost
      have h1 : (a :: b :: ys).rotate 1 = b :: (ys ++ [a]) := by
        simp [List.rotate_cons_succ]
      have h2 : (b :: (ys ++ [a])).rotate 1 = ys ++ [a, b] := by
        simp [List.rotate_cons_succ]
      rw [h1, h2]
      have hzip_l : (a :: b :: ys).zip (b :: (ys ++ [a])) =
          (a, b) :: (b :: ys).zip (ys ++ [a]) := rfl
      have hzip_r : (b :: (ys ++ [a])).zip (ys ++ [a, b]) =
          (b :: ys).zip (ys ++ [a]) ++ [(a, b)] := by
        have hlen : (b :: ys).length = (ys ++ [a]).length := by simp
        have hsplit1 : b :: (ys ++ [a]) = (b :: ys) ++ [a] := rfl
        have hsplit2 : ys ++ [a, b] = (ys ++ [a]) ++ [b] := by simp
        rw [hsplit1, hsplit2, List.zip_append hlen]
        rfl
      rw [hzip_l, hzip_r, List.map_cons, List.sum_cons, List.map_append, List.sum_append,
        List.map_singleton, List.sum_singleton, add_comm]

/-- Rotating a list by any `k` does not change `tourCost`. -/
theorem tourCost_rotate {n : ℕ} (c : Fin n → Fin n → ℕ) (l : List ℕ) (k : ℕ) :
    tourCost c (l.rotate k) = tourCost c l := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← List.rotate_rotate, tourCost_rotate_one, ih]

/-! ## Inserting `v₀ = n` right after `0` -/

/-- Insert the new city `n` (`v₀`) immediately after city `0` (`u₀`). -/
def insertV0 (n : ℕ) : List ℕ → List ℕ
  | [] => []
  | x :: xs => if x = 0 then 0 :: n :: xs else x :: insertV0 n xs

private theorem insertV0_append_zero (n : ℕ) (l₁ l₂ : List ℕ) (h0 : 0 ∉ l₁) :
    insertV0 n (l₁ ++ 0 :: l₂) = l₁ ++ 0 :: n :: l₂ := by
  induction l₁ with
  | nil => simp [insertV0]
  | cons a xs ih =>
    have ha0 : a ≠ 0 := fun h => h0 (by simp [h])
    have hxs0 : 0 ∉ xs := fun h => h0 (List.mem_cons_of_mem _ h)
    simp [insertV0, ha0, ih hxs0]

/-- `insertV0 n t` is a tour of `Fin (n + 1)` whenever `t` is a tour of `Fin n` (`1 ≤ n`). -/
theorem isTour_insertV0 {n : ℕ} (hn : 0 < n) {t : List ℕ} (ht : IsTour n t) :
    IsTour (n + 1) (insertV0 n t) := by
  have h0mem : 0 ∈ t := ht.mem_iff.mpr (List.mem_range.mpr hn)
  obtain ⟨l₁, l₂, hsplit, h0l₁⟩ : ∃ l₁ l₂, t = l₁ ++ 0 :: l₂ ∧ 0 ∉ l₁ := by
    obtain ⟨l₁, l₂, ht_eq⟩ := List.append_of_mem h0mem
    have hnd := ht.nodup
    rw [ht_eq, List.nodup_append] at hnd
    exact ⟨l₁, l₂, ht_eq, fun h => hnd.2.2 0 h 0 (List.mem_cons_self ..) rfl⟩
  rw [hsplit, insertV0_append_zero n l₁ l₂ h0l₁]
  have hp1 : (l₁ ++ 0 :: n :: l₂).Perm (n :: (l₁ ++ 0 :: l₂)) := by
    have h1 : (l₁ ++ 0 :: n :: l₂).Perm ((l₁ ++ [0]) ++ n :: l₂) := by simp
    have h2 : ((l₁ ++ [0]) ++ n :: l₂).Perm (n :: ((l₁ ++ [0]) ++ l₂)) := List.perm_middle
    have h3 : (n :: ((l₁ ++ [0]) ++ l₂)).Perm (n :: (l₁ ++ 0 :: l₂)) := by simp
    exact h1.trans (h2.trans h3)
  have hp2 : (n :: t).Perm (List.range (n + 1)) := by
    rw [List.range_succ]
    exact (ht.cons n).trans (List.perm_append_singleton n (List.range n)).symm
  exact hp1.trans (hsplit ▸ hp2)

private theorem tourCost_append_two_eq_of_zero_last {n : ℕ} (hn : 2 ≤ n)
    (c : Fin n → Fin n → ℕ) (r : List ℕ) (hr : r ≠ [])
    (hr_lt : ∀ x ∈ r, x < n) (hr_nd : (r ++ [0]).Nodup) :
    tourCost (splitDist (by omega) c) (r ++ [0, n]) = tourCost c (r ++ [0]) := by
  have hn0 : 0 < n := by omega
  cases r with
  | nil => exact absurd rfl hr
  | cons a xs =>
    unfold tourCost
    have ha_lt : a < n := hr_lt a (List.mem_cons_self ..)
    have ha_ne0 : a ≠ 0 := by
      have hnd := hr_nd
      rw [List.cons_append, List.nodup_cons] at hnd
      intro h; subst h; exact hnd.1 (by simp)
    have hrot1 : ((a :: xs) ++ [0, n]).rotate 1 = xs ++ [0, n, a] := by
      simp [List.rotate_cons_succ]
    have hrot2 : ((a :: xs) ++ [0]).rotate 1 = xs ++ [0, a] := by
      simp [List.rotate_cons_succ]
    rw [hrot1, hrot2]
    have hlen : (a :: xs).length = (xs ++ [0]).length := by simp
    have hzip1 : ((a :: xs) ++ [0, n]).zip (xs ++ [0, n, a]) =
        (a :: xs).zip (xs ++ [0]) ++ [(0, n), (n, a)] := by
      have h1 : xs ++ [0, n, a] = (xs ++ [0]) ++ [n, a] := by simp
      rw [h1, List.zip_append hlen]; rfl
    have hzip2 : ((a :: xs) ++ [0]).zip (xs ++ [0, a]) =
        (a :: xs).zip (xs ++ [0]) ++ [(0, a)] := by
      have h2 : xs ++ [0, a] = (xs ++ [0]) ++ [a] := by simp
      rw [h2, List.zip_append hlen]; rfl
    rw [hzip1, hzip2, List.map_append, List.sum_append, List.map_append, List.sum_append]
    have hprefix : (((a :: xs).zip (xs ++ [0])).map fun p => dist (splitDist hn0 c) p.1 p.2) =
        (((a :: xs).zip (xs ++ [0])).map fun p => dist c p.1 p.2) := by
      refine List.map_congr_left fun p hp => ?_
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
      have hi1 : i < (a :: xs).length := by simp only [List.length_zip, List.length_cons, List.length_append] at hi ⊢; omega
      have hi2 : i < (xs ++ [0]).length := by simp only [List.length_zip, List.length_cons, List.length_append] at hi ⊢; omega
      simp only [List.getElem_zip]
      set u := (a :: xs)[i]'hi1
      set v := (xs ++ [0])[i]'hi2
      have hu_lt : u < n := hr_lt u (List.getElem_mem hi1)
      have hv_lt : v < n := by
        have hv_mem : v ∈ xs ++ [0] := List.getElem_mem hi2
        rcases List.mem_append.mp hv_mem with hv1 | hv2
        · exact hr_lt v (List.mem_cons_of_mem a hv1)
        · simp at hv2; omega
      have huv : u ≠ v := by
        have h1 : u = ((a :: xs) ++ [0])[i]'(by simp at hi1 ⊢; omega) := by
          rw [List.getElem_append_left hi1]
        have h2 : v = ((a :: xs) ++ [0])[i + 1]'(by simp at hi1 ⊢; omega) := by
          simp only [List.cons_append, List.getElem_cons_succ]; rfl
        rw [h1, h2]
        intro heq
        have := (List.Nodup.getElem_inj_iff hr_nd).mp heq
        omega
      simp only [dist, hu_lt, hv_lt, show u < n + 1 by omega, show v < n + 1 by omega, and_self,
        ↓reduceDIte]
      exact splitDist_castSucc hn0 c (a := ⟨u, hu_lt⟩) (b := ⟨v, hv_lt⟩)
        (fun h => huv (congrArg Fin.val h))
    rw [hprefix]
    have htail : dist (splitDist hn0 c) 0 n + dist (splitDist hn0 c) n a = dist c 0 a := by
      simp only [dist, hn0, ha_lt, show 0 < n + 1 by omega, show n < n + 1 by omega,
        show a < n + 1 by omega, and_self, ↓reduceDIte]
      have h1 : splitDist hn0 c ⟨0, by omega⟩ ⟨n, by omega⟩ = 0 := splitDist_u0_v0 hn0 c
      have h2 : splitDist hn0 c ⟨n, by omega⟩ ⟨a, by omega⟩ = c ⟨0, hn0⟩ ⟨a, ha_lt⟩ :=
        splitDist_v0_castSucc hn0 c (w := ⟨a, ha_lt⟩) (fun h => ha_ne0 (congrArg Fin.val h))
      rw [h1, h2, zero_add]
    simp [htail]

/-- Inserting `v₀ = n` right after `0` preserves the cost of any tour of `Fin n` (`2 ≤ n`). -/
theorem tourCost_insertV0 {n : ℕ} (hn : 2 ≤ n) (c : Fin n → Fin n → ℕ)
    {t : List ℕ} (ht : IsTour n t) :
    tourCost (splitDist (by omega) c) (insertV0 n t) = tourCost c t := by
  have hn0 : 0 < n := by omega
  have h0mem : 0 ∈ t := ht.mem_iff.mpr (List.mem_range.mpr hn0)
  obtain ⟨l₁, l₂, hsplit, h0l₁⟩ : ∃ l₁ l₂, t = l₁ ++ 0 :: l₂ ∧ 0 ∉ l₁ := by
    obtain ⟨l₁, l₂, ht_eq⟩ := List.append_of_mem h0mem
    have hnd := ht.nodup
    rw [ht_eq, List.nodup_append] at hnd
    exact ⟨l₁, l₂, ht_eq, fun h => hnd.2.2 0 h 0 (List.mem_cons_self ..) rfl⟩
  rw [hsplit, insertV0_append_zero n l₁ l₂ h0l₁]
  have hrot_t : (l₁ ++ 0 :: l₂).rotate (l₁.length + 1) = (l₂ ++ l₁) ++ [0] := by
    have h1 : l₁ ++ 0 :: l₂ = (l₁ ++ [0]) ++ l₂ := by simp
    rw [h1]
    have hlen : (l₁ ++ [0]).length = l₁.length + 1 := by simp
    rw [← hlen, List.rotate_append_length_eq]; simp
  have hrot_t' : (l₁ ++ 0 :: n :: l₂).rotate (l₁.length + 2) = (l₂ ++ l₁) ++ [0, n] := by
    have h1 : l₁ ++ 0 :: n :: l₂ = (l₁ ++ [0, n]) ++ l₂ := by simp
    rw [h1]
    have hlen : (l₁ ++ [0, n]).length = l₁.length + 2 := by simp
    rw [← hlen, List.rotate_append_length_eq]; simp
  rw [← tourCost_rotate (splitDist hn0 c) (l₁ ++ 0 :: n :: l₂) (l₁.length + 2), hrot_t',
    ← tourCost_rotate c (l₁ ++ 0 :: l₂) (l₁.length + 1), hrot_t]
  have hlen_r : (l₂ ++ l₁).length = n - 1 := by
    have hlen_t := ht.length_eq
    rw [hsplit] at hlen_t
    simp at hlen_t ⊢; omega
  have hr_ne : l₂ ++ l₁ ≠ [] := by
    intro h; rw [h] at hlen_r; simp at hlen_r; omega
  have hr_lt : ∀ x ∈ l₂ ++ l₁, x < n := by
    intro x hx
    apply ht.mem_lt
    rw [hsplit]
    rcases List.mem_append.mp hx with h | h <;> simp [h]
  have hr_nd : ((l₂ ++ l₁) ++ [0]).Nodup := by
    rw [← hrot_t, List.nodup_rotate, ← hsplit]
    exact ht.nodup
  exact tourCost_append_two_eq_of_zero_last hn c (l₂ ++ l₁) hr_ne hr_lt hr_nd

/-- For `2 ≤ n` and symmetric `c`, every tour `t` of `Fin n` gives a Hamiltonian cycle `E*'` of
`Fin (n + 1)` containing `splitEdge n` whose cost under `splitDist` equals `tourCost c t`. -/
theorem exists_split_hamiltonianCycle {n : ℕ} (hn : 2 ≤ n) {c : Fin n → Fin n → ℕ}
    (hsym : ∀ u v, c u v = c v u) {t : List ℕ} (ht : IsTour n t) :
    ∃ Estar : Finset (Sym2 (Fin (n + 1))),
      IsHamiltonianCycle Estar ∧
      splitEdge n ∈ Estar ∧
      ∑ e ∈ Estar, symCost (splitDist (by omega) c) e = (tourCost c t : ℝ) := by
  have hn0 : 0 < n := by omega
  have ht' : IsTour (n + 1) (insertV0 n t) := isTour_insertV0 hn0 ht
  refine ⟨cycleEdges (tourEquiv ht'), isHamiltonianCycle_tourEquiv (by omega) ht', ?_, ?_⟩
  · have h0mem : 0 ∈ t := ht.mem_iff.mpr (List.mem_range.mpr hn0)
    obtain ⟨l₁, l₂, hsplit, h0l₁⟩ : ∃ l₁ l₂, t = l₁ ++ 0 :: l₂ ∧ 0 ∉ l₁ := by
      obtain ⟨l₁, l₂, ht_eq⟩ := List.append_of_mem h0mem
      have hnd := ht.nodup
      rw [ht_eq, List.nodup_append] at hnd
      exact ⟨l₁, l₂, ht_eq, fun h => hnd.2.2 0 h 0 (List.mem_cons_self ..) rfl⟩
    have hins : insertV0 n t = l₁ ++ 0 :: n :: l₂ := by
      rw [hsplit, insertV0_append_zero n l₁ l₂ h0l₁]
    have hlt1 : l₁.length < n + 1 := by
      have hlen := ht'.length_eq
      rw [hins] at hlen; simp at hlen; omega
    have hlt2 : l₁.length + 1 < n + 1 := by
      have hlen := ht'.length_eq
      rw [hins] at hlen; simp at hlen; omega
    set i : Fin (n + 1) := ⟨l₁.length, hlt1⟩
    rw [cycleEdges]
    refine mem_image.mpr ⟨i, mem_univ i, ?_⟩
    have h1 : tourEquiv ht' i = splitU0 n := by
      apply Fin.ext
      rw [tourEquiv_apply_val]
      simp [splitU0, i, hins]
    have h2 : tourEquiv ht' (finRotate (n + 1) i) = splitV0 n := by
      apply Fin.ext
      rw [tourEquiv_apply_val]
      have hrot : (finRotate (n + 1) i).val = l₁.length + 1 := by
        rw [coe_finRotate]
        have hne : i ≠ Fin.last n := by
          intro h; have := congrArg Fin.val h; simp [i] at this; omega
        simp [hne, i]
      have hidx : (insertV0 n t)[(finRotate (n + 1) i).val]'(by rw [ht'.length_eq]; exact (finRotate (n + 1) i).isLt) =
          (l₁ ++ 0 :: n :: l₂)[l₁.length + 1]'(by simp) := by
        congr 1
      rw [hidx]
      simp [splitV0]
    rw [h1, h2]; rfl
  · have hsym' : ∀ u v, splitDist hn0 c u v = splitDist hn0 c v u := by
      intro u v
      unfold splitDist
      by_cases h : splitProj hn0 u = splitProj hn0 v
      · simp [h]
      · have h' : splitProj hn0 v ≠ splitProj hn0 u := Ne.symm h
        simp [h, h', hsym]
    rw [sum_symCost_cycleEdges_tourEquiv (by omega) hsym' ht', tourCost_insertV0 hn c ht]

/-! ## Removing `v₀ = n` from a tour of `Fin (n + 1)` -/

/-- Remove the new city `v₀ = n` from a tour of `Fin (n + 1)`. -/
def removeV0 (n : ℕ) (t' : List ℕ) : List ℕ :=
  t'.erase n

/-- Removing `v₀ = n` from a tour of `Fin (n + 1)` yields a tour of `Fin n`. -/
theorem isTour_removeV0 {n : ℕ} {t' : List ℕ} (ht' : IsTour (n + 1) t') :
    IsTour n (removeV0 n t') := by
  unfold IsTour removeV0
  have hrange : (List.range (n + 1)).erase n = List.range n := by
    rw [List.range_succ, List.erase_append_right [n] (by simp)]
    simp
  rw [← hrange]
  exact ht'.erase n

private theorem tourCost_le_append_v0 {n : ℕ} (hn : 2 ≤ n) {c : Fin n → Fin n → ℕ}
    (hc : IsMetric c) {r : List ℕ} (hr_tour : IsTour n r) :
    tourCost c r ≤ tourCost (splitDist (by omega) c) (r ++ [n]) := by
  have hn0 : 0 < n := by omega
  have hr_len : r.length = n := hr_tour.length_eq
  obtain ⟨a, xs, rfl⟩ : ∃ a xs, r = a :: xs := by
    cases r with
    | nil => simp at hr_len; omega
    | cons a xs => exact ⟨a, xs, rfl⟩
  obtain ⟨mid, b, rfl⟩ : ∃ mid b, xs = mid ++ [b] := by
    have hne : xs ≠ [] := by
      intro h; subst h; simp at hr_len; omega
    exact ⟨xs.dropLast, xs.getLast hne, (List.dropLast_append_getLast hne).symm⟩
  have ha_lt : a < n := hr_tour.mem_lt (by simp)
  have hb_lt : b < n := hr_tour.mem_lt (by simp)
  have hab : a ≠ b := by
    have hnd := hr_tour.nodup
    rw [List.nodup_cons] at hnd
    intro h; subst h; exact hnd.1 (by simp)
  unfold tourCost
  have hrot1 : (a :: (mid ++ [b])).rotate 1 = (mid ++ [b]) ++ [a] := by
    simp [List.rotate_cons_succ]
  have hrot2 : ((a :: (mid ++ [b])) ++ [n]).rotate 1 = (mid ++ [b]) ++ [n, a] := by
    simp [List.rotate_cons_succ]
  rw [hrot1, hrot2]
  have hlen_m : (a :: mid).length = (mid ++ [b]).length := by simp
  have hzip1 : (a :: (mid ++ [b])).zip ((mid ++ [b]) ++ [a]) =
      (a :: mid).zip (mid ++ [b]) ++ [(b, a)] := by
    have h1 : a :: (mid ++ [b]) = (a :: mid) ++ [b] := rfl
    rw [h1, List.zip_append hlen_m]; rfl
  have hzip2 : ((a :: (mid ++ [b])) ++ [n]).zip ((mid ++ [b]) ++ [n, a]) =
      (a :: mid).zip (mid ++ [b]) ++ [(b, n), (n, a)] := by
    have h1 : (a :: (mid ++ [b])) ++ [n] = (a :: mid) ++ [b, n] := by simp
    rw [h1, List.zip_append hlen_m]; rfl
  rw [hzip1, hzip2, List.map_append, List.sum_append, List.map_append, List.sum_append]
  have hprefix : (((a :: mid).zip (mid ++ [b])).map fun p => dist c p.1 p.2) =
      (((a :: mid).zip (mid ++ [b])).map fun p => dist (splitDist hn0 c) p.1 p.2) := by
    refine List.map_congr_left fun p hp => ?_
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
    have hi1 : i < (a :: mid).length := by simp only [List.length_zip, List.length_cons, List.length_append] at hi ⊢; omega
    have hi2 : i < (mid ++ [b]).length := by simp only [List.length_zip, List.length_cons, List.length_append] at hi ⊢; omega
    simp only [List.getElem_zip]
    set u := (a :: mid)[i]'hi1
    set v := (mid ++ [b])[i]'hi2
    have hu_lt : u < n := hr_tour.mem_lt (by
      have hmem : u ∈ a :: mid := List.getElem_mem hi1
      rcases List.mem_cons.mp hmem with h' | h'
      · rw [h']; exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem a (List.mem_append_left [b] h'))
    have hv_lt : v < n := hr_tour.mem_lt (List.mem_cons_of_mem a (List.getElem_mem hi2))
    have huv : u ≠ v := by
      have h1 : u = (a :: (mid ++ [b]))[i]'(by simp at hi1 ⊢; omega) := by
        cases i with
        | zero => rfl
        | succ j =>
          simp only [u, List.getElem_cons_succ]
          exact (List.getElem_append_left (by simp at hi1; omega)).symm
      have h2 : v = (a :: (mid ++ [b]))[i + 1]'(by simp at hi1 ⊢; omega) := by
        simp only [v, List.getElem_cons_succ]
      rw [h1, h2]
      intro heq
      have := (List.Nodup.getElem_inj_iff hr_tour.nodup).mp heq
      omega
    simp only [dist, hu_lt, hv_lt, show u < n + 1 by omega, show v < n + 1 by omega, and_self,
      ↓reduceDIte]
    exact (splitDist_castSucc hn0 c (a := ⟨u, hu_lt⟩) (b := ⟨v, hv_lt⟩)
      (fun h => huv (congrArg Fin.val h))).symm
  rw [hprefix]
  have htail : dist c b a ≤ dist (splitDist hn0 c) b n + dist (splitDist hn0 c) n a := by
    simp only [dist, hb_lt, ha_lt, show b < n + 1 by omega, show n < n + 1 by omega,
      show a < n + 1 by omega, and_self, ↓reduceDIte]
    have htri := (isMetric_splitDist hn0 hc).2 ⟨b, by omega⟩ ⟨n, by omega⟩ ⟨a, by omega⟩
    have hba : splitDist hn0 c ⟨b, by omega⟩ ⟨a, by omega⟩ = c ⟨b, hb_lt⟩ ⟨a, ha_lt⟩ :=
      splitDist_castSucc hn0 c (a := ⟨b, hb_lt⟩) (b := ⟨a, ha_lt⟩)
        (fun h => hab (congrArg Fin.val h).symm)
    rw [← hba]
    exact htri
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  omega

/-- Removing `v₀ = n` from any tour `t'` of `Fin (n + 1)` gives a tour of `Fin n` whose cost is
at most the cost of `t'` under `splitDist` (`2 ≤ n`, `IsMetric c`). -/
theorem tourCost_removeV0_le {n : ℕ} (hn : 2 ≤ n) {c : Fin n → Fin n → ℕ} (hc : IsMetric c)
    {t' : List ℕ} (ht' : IsTour (n + 1) t') :
    tourCost c (removeV0 n t') ≤ tourCost (splitDist (by omega) c) t' := by
  have hn0 : 0 < n := by omega
  have hn_mem : n ∈ t' := ht'.mem_iff.mpr (List.mem_range.mpr (Nat.lt_succ_self n))
  obtain ⟨l₁, l₂, hsplit, hnl₁⟩ : ∃ l₁ l₂, t' = l₁ ++ n :: l₂ ∧ n ∉ l₁ := by
    obtain ⟨l₁, l₂, ht_eq⟩ := List.append_of_mem hn_mem
    have hnd := ht'.nodup
    rw [ht_eq, List.nodup_append] at hnd
    exact ⟨l₁, l₂, ht_eq, fun h => hnd.2.2 n h n (List.mem_cons_self ..) rfl⟩
  have herase : removeV0 n t' = l₁ ++ l₂ := by
    rw [removeV0, hsplit, List.erase_append_right (n :: l₂) hnl₁]
    simp
  have hrot_t' : t'.rotate (l₁.length + 1) = (l₂ ++ l₁) ++ [n] := by
    rw [hsplit]
    have h1 : l₁ ++ n :: l₂ = (l₁ ++ [n]) ++ l₂ := by simp
    rw [h1]
    have hlen : (l₁ ++ [n]).length = l₁.length + 1 := by simp
    rw [← hlen, List.rotate_append_length_eq]; simp
  have hrot_rem : (removeV0 n t').rotate l₁.length = l₂ ++ l₁ := by
    rw [herase, List.rotate_append_length_eq]
  rw [← tourCost_rotate c (removeV0 n t') l₁.length, hrot_rem,
    ← tourCost_rotate (splitDist hn0 c) t' (l₁.length + 1), hrot_t']
  have hr_tour : IsTour n (l₂ ++ l₁) := by
    rw [← hrot_rem]
    exact (List.rotate_perm _ _).trans (isTour_removeV0 ht')
  exact tourCost_le_append_v0 hn hc hr_tour

/-- For `2 ≤ n` and metric `c`, the split instance has the same optimal tour cost as `c`. -/
theorem optCost_splitDist {n : ℕ} (hn : 2 ≤ n) {c : Fin n → Fin n → ℕ} (hc : IsMetric c) :
    optCost (splitDist (by omega) c) = optCost c := by
  have hn0 : 0 < n := by omega
  apply le_antisymm
  · obtain ⟨t, ht, hopt⟩ := exists_optimal_tour c
    rw [← hopt, ← tourCost_insertV0 hn c ht]
    exact optCost_le_tourCost _ (isTour_insertV0 hn0 ht)
  · obtain ⟨t', ht', hopt'⟩ := exists_optimal_tour (splitDist hn0 c)
    rw [← hopt']
    exact (optCost_le_tourCost c (isTour_removeV0 ht')).trans (tourCost_removeV0_le hn hc ht')

end MetricTSP
