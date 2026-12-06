module

public import MetricTSP.Tour.Euler
public import MetricTSP.Tour.Cycle
import Mathlib.Tactic.Linarith

/-!
# Shortcutting closed walks to TSP tours (Section 1, first footnote)

Formalizes shortcutting a closed walk by keeping only the first visit of each vertex (`shortcut`),
and combines it with `MetricTSP/Tour/Euler.lean` to show that any spanning tree `T` together with
a perfect matching `M` on `oddVertices T` yields a tour of cost at most `c(T) + c(M)`
(see `README.md`, "Readings of the paper"):

* `shortcut w`: keeps only the first occurrence of each element in `w`, preserving order.
* `walkCost_le_of_sublist`: deleting vertices from a walk never increases its cost under metric
  costs (`IsMetricCost c`).
* `walkCost_shortcut_le`: for a closed walk `w` of length `≥ 2` starting and ending at `v`,
  `walkCost c (shortcut w ++ [v]) ≤ walkCost c w`.
* `isTour_shortcut`, `tourCost_shortcut_le_walkCost`: on `Fin n` (`2 ≤ n`, `IsMetric c`),
  shortcutting any closed walk visiting every vertex produces a valid tour `IsTour n` of cost at
  most the walk cost.
* `tourCost_shortcut_of_isEulerWalk`: program-facing form — any closed Euler walk `w` of
  `T.val + M.val` shortcuts to a tour `shortcut (w.map Fin.val)` with
  `IsTour n` and `(tourCost c (shortcut (w.map Fin.val)) : ℝ) ≤ (∑ e ∈ T, symCost c e) + ∑ e ∈ M, symCost c e`.
* `exists_tour_le`: existence form — for `2 ≤ n`, metric `c`, loopless `E`, spanning tree `T` of
  `E`, and perfect matching `M` on `oddVertices T`, there is a tour `t` with `IsTour n t` and
  `(tourCost c t : ℝ) ≤ (∑ e ∈ T, symCost c e) + ∑ e ∈ M, symCost c e`.
-/

@[expose] public section

namespace MetricTSP

open Finset

/-! ## Keeping only the first visit of each vertex -/

section FirstVisits

variable {α : Type*} [DecidableEq α]

/-- Helper for `shortcut`: keep each element of `l` that is not already in `seen`, adding it to
`seen` when kept. -/
def firstVisitsAux : List α → List α → List α
  | _, [] => []
  | seen, x :: xs =>
    if x ∈ seen then firstVisitsAux seen xs
    else x :: firstVisitsAux (x :: seen) xs

/-- Shortcut a list of vertices by keeping only the first visit of each vertex in order. -/
def shortcut (w : List α) : List α :=
  firstVisitsAux [] w

theorem firstVisitsAux_sublist : ∀ (seen l : List α), (firstVisitsAux seen l).Sublist l
  | _, [] => .slnil
  | seen, x :: xs => by
    unfold firstVisitsAux
    split_ifs
    · exact (firstVisitsAux_sublist seen xs).cons x
    · exact (firstVisitsAux_sublist (x :: seen) xs).cons_cons x

theorem shortcut_sublist (w : List α) : (shortcut w).Sublist w :=
  firstVisitsAux_sublist [] w

theorem mem_firstVisitsAux :
    ∀ (seen l : List α) (y : α), y ∈ firstVisitsAux seen l ↔ y ∈ l ∧ y ∉ seen
  | _, [], _ => by simp [firstVisitsAux]
  | seen, x :: xs, y => by
    unfold firstVisitsAux
    split_ifs with hx
    · rw [mem_firstVisitsAux seen xs y]
      constructor
      · rintro ⟨hy, hns⟩; exact ⟨List.mem_cons_of_mem x hy, hns⟩
      · rintro ⟨hy, hns⟩
        rcases List.mem_cons.mp hy with rfl | hy'
        · exact absurd hx hns
        · exact ⟨hy', hns⟩
    · rw [List.mem_cons, mem_firstVisitsAux (x :: seen) xs y, List.mem_cons]
      simp only [List.mem_cons, not_or]
      constructor
      · rintro (rfl | ⟨hy, _, hns⟩)
        · exact ⟨Or.inl rfl, hx⟩
        · exact ⟨Or.inr hy, hns⟩
      · rintro ⟨rfl | hy, hns⟩
        · exact Or.inl rfl
        · by_cases hyx : y = x
          · exact Or.inl hyx
          · exact Or.inr ⟨hy, hyx, hns⟩

@[simp]
theorem mem_shortcut (w : List α) (y : α) : y ∈ shortcut w ↔ y ∈ w := by
  simp [shortcut, mem_firstVisitsAux]

theorem firstVisitsAux_nodup : ∀ (seen l : List α), (firstVisitsAux seen l).Nodup
  | _, [] => List.nodup_nil
  | seen, x :: xs => by
    unfold firstVisitsAux
    split_ifs with hx
    · exact firstVisitsAux_nodup seen xs
    · rw [List.nodup_cons]
      refine ⟨?_, firstVisitsAux_nodup (x :: seen) xs⟩
      rw [mem_firstVisitsAux]
      simp

theorem shortcut_nodup (w : List α) : (shortcut w).Nodup :=
  firstVisitsAux_nodup [] w

theorem firstVisitsAux_append_of_mem :
    ∀ (seen mid : List α) {v : α}, v ∈ seen →
      firstVisitsAux seen (mid ++ [v]) = firstVisitsAux seen mid
  | seen, [], v, hv => by simp [firstVisitsAux, hv]
  | seen, x :: xs, v, hv => by
    simp only [List.cons_append, firstVisitsAux]
    split_ifs with hx
    · exact firstVisitsAux_append_of_mem seen xs hv
    · congr 1
      exact firstVisitsAux_append_of_mem (x :: seen) xs (List.mem_cons_of_mem x hv)

theorem shortcut_closed_append_sublist {v : α} (mid : List α) :
    (shortcut (v :: (mid ++ [v])) ++ [v]).Sublist (v :: (mid ++ [v])) := by
  have h1 : shortcut (v :: (mid ++ [v])) = v :: firstVisitsAux [v] mid := by
    simp only [shortcut, firstVisitsAux, List.not_mem_nil, ↓reduceIte]
    rw [firstVisitsAux_append_of_mem [v] mid (List.mem_cons_self ..)]
  rw [h1, List.cons_append]
  exact ((firstVisitsAux_sublist [v] mid).append_right [v]).cons_cons v

theorem firstVisitsAux_map_of_injective {β : Type*} [DecidableEq β] {f : α → β}
    (hf : Function.Injective f) :
    ∀ (seen l : List α),
      firstVisitsAux (seen.map f) (l.map f) = (firstVisitsAux seen l).map f
  | _, [] => rfl
  | seen, x :: xs => by
    simp only [List.map_cons, firstVisitsAux]
    have hiff : f x ∈ seen.map f ↔ x ∈ seen := by
      simp [hf.eq_iff]
    by_cases hx : x ∈ seen
    · have hfx : f x ∈ seen.map f := hiff.mpr hx
      simp only [hx, hfx, ↓reduceIte]
      exact firstVisitsAux_map_of_injective hf seen xs
    · have hfx : f x ∉ seen.map f := fun h => hx (hiff.mp h)
      simp only [hx, hfx, ↓reduceIte, List.map_cons]
      congr 1
      exact firstVisitsAux_map_of_injective hf (x :: seen) xs

theorem shortcut_map_of_injective {β : Type*} [DecidableEq β] {f : α → β}
    (hf : Function.Injective f) (w : List α) :
    shortcut (w.map f) = (shortcut w).map f :=
  firstVisitsAux_map_of_injective hf [] w

end FirstVisits

/-! ## Shortcutting under metric costs -/

section MetricShortcutting

variable {V : Type*}

/-- Going through an intermediate vertex `a` cannot be cheaper than going directly under metric
costs `IsMetricCost c`. -/
theorem walkCost_cons_le {c : Sym2 V → ℝ} (hc : IsMetricCost c) (v a : V) (l : List V) :
    walkCost c (v :: l) ≤ c s(v, a) + walkCost c (a :: l) := by
  cases l with
  | nil => simpa using hc.1 s(v, a)
  | cons b rest =>
    rw [walkCost_cons_cons, walkCost_cons_cons]
    linarith [hc.2 v a b]

/-- **Shortcutting**: deleting vertices after the starting vertex of a walk never increases its
cost under metric costs. -/
theorem walkCost_le_of_sublist {c : Sym2 V → ℝ} (hc : IsMetricCost c) {m l : List V}
    (h : m.Sublist l) : ∀ v : V, walkCost c (v :: m) ≤ walkCost c (v :: l) := by
  induction h with
  | slnil => intro _; exact le_rfl
  | cons a _ ih =>
    intro v
    calc walkCost c (v :: _) ≤ walkCost c (v :: _) := ih v
      _ ≤ c s(v, a) + walkCost c (a :: _) := walkCost_cons_le hc v a _
      _ = walkCost c (v :: a :: _) := rfl
  | cons_cons a _ ih =>
    intro v
    rw [walkCost_cons_cons, walkCost_cons_cons]
    linarith [ih a]

/-- For a closed walk `v :: (mid ++ [v])` and metric costs `c`, keeping only the first visit of
each vertex and closing the cycle back to `v` costs at most `walkCost c (v :: (mid ++ [v]))`. -/
theorem walkCost_shortcut_closed_le [DecidableEq V] {c : Sym2 V → ℝ} (hc : IsMetricCost c)
    (v : V) (mid : List V) :
    walkCost c (shortcut (v :: (mid ++ [v])) ++ [v]) ≤ walkCost c (v :: (mid ++ [v])) := by
  have h1 : shortcut (v :: (mid ++ [v])) = v :: firstVisitsAux [v] mid := by
    simp only [shortcut, firstVisitsAux, List.not_mem_nil, ↓reduceIte]
    rw [firstVisitsAux_append_of_mem [v] mid (List.mem_cons_self ..)]
  rw [h1, List.cons_append]
  exact walkCost_le_of_sublist hc ((firstVisitsAux_sublist [v] mid).append_right [v]) v

end MetricShortcutting

/-! ## Shortcutting closed walks on `Fin n` to `IsTour` -/

section FinTours

/-- Relate `walkEdges (t ++ [v])` for `t = v :: xs` to `(t.zip (t.rotate 1))`. -/
private theorem walkEdges_append_head {V : Type*} (v : V) (xs : List V) :
    walkEdges ((v :: xs) ++ [v]) = ((v :: xs).zip ((v :: xs).rotate 1)).map fun p => s(p.1, p.2) := by
  have hrot : (v :: xs).rotate 1 = xs ++ [v] := by simp [List.rotate_cons_succ]
  rw [hrot]
  have aux : ∀ (a : V) (ys : List V),
      walkEdges (a :: (ys ++ [v])) = ((a :: ys).zip (ys ++ [v])).map fun p => s(p.1, p.2) := by
    intro a ys
    induction ys generalizing a with
    | nil => simp [walkEdges]
    | cons b zs ih =>
      simp only [List.cons_append, walkEdges_cons_cons, List.zip_cons_cons, List.map_cons]
      rw [ih b]
  exact aux v xs

/-- If `w : List (Fin n)` visits every city in `Fin n`, then `shortcut (w.map Fin.val)` is a valid
tour `IsTour n`. -/
theorem isTour_shortcut {n : ℕ} {w : List (Fin n)} (hall : ∀ u : Fin n, u ∈ w) :
    IsTour n (shortcut (w.map Fin.val)) := by
  refine (List.perm_ext_iff_of_nodup (shortcut_nodup _) List.nodup_range).mpr fun x => ?_
  rw [mem_shortcut, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨u, -, rfl⟩; exact u.isLt
  · intro hx; exact ⟨⟨x, hx⟩, hall ⟨x, hx⟩, rfl⟩

/-- For `2 ≤ n` and metric `c`, if `w : List (Fin n)` is a closed walk (`w ≠ []`,
`w.head? = w.getLast?`) that visits every city of `Fin n`, then `shortcut (w.map Fin.val)` is a
tour with cost at most `walkCost (symCost c) w`. -/
theorem tourCost_shortcut_le_walkCost {n : ℕ} (hn : 2 ≤ n) {c : Fin n → Fin n → ℕ}
    (hc : IsMetric c) {w : List (Fin n)} (hne : w ≠ []) (hclosed : w.head? = w.getLast?)
    (hall : ∀ u : Fin n, u ∈ w) :
    (tourCost c (shortcut (w.map Fin.val)) : ℝ) ≤ walkCost (symCost c) w := by
  obtain ⟨v, rest, rfl⟩ := List.exists_cons_of_ne_nil hne
  -- Since `2 ≤ n` and `w` visits every city, `rest ≠ []`.
  have hrest_ne : rest ≠ [] := by
    intro h
    subst h
    have h0 := hall ⟨0, by omega⟩
    have h1 := hall ⟨1, by omega⟩
    simp only [List.mem_singleton] at h0 h1
    have := congrArg Fin.val (h0.trans h1.symm)
    dsimp at this
    omega
  -- Write `rest = mid ++ [v]` using `hclosed`.
  have hlast : rest.getLast hrest_ne = v := by
    have h1 : (v :: rest).head? = some v := rfl
    have h2 : (v :: rest).getLast? = some (rest.getLast hrest_ne) := by
      rw [List.getLast?_cons_of_ne_nil hrest_ne, List.getLast?_eq_some_getLast hrest_ne]
    rw [h1, h2] at hclosed
    exact (Option.some.inj hclosed).symm
  obtain ⟨mid, hrest_eq⟩ : ∃ mid, rest = mid ++ [v] :=
    ⟨rest.dropLast, by rw [← hlast]; exact (List.dropLast_append_getLast hrest_ne).symm⟩
  subst hrest_eq
  -- Express `shortcut (v :: (mid ++ [v]))` as `v :: xs`.
  set t := shortcut (v :: (mid ++ [v]))
  have ht_eq : t = v :: firstVisitsAux [v] mid := by
    simp only [t, shortcut, firstVisitsAux, List.not_mem_nil, ↓reduceIte]
    rw [firstVisitsAux_append_of_mem [v] mid (List.mem_cons_self ..)]
  have hmap_short : shortcut ((v :: (mid ++ [v])).map Fin.val) = t.map Fin.val :=
    shortcut_map_of_injective Fin.val_injective _
  rw [hmap_short]
  -- Show `(tourCost c (t.map Fin.val) : ℝ) = walkCost (symCost c) (t ++ [v])`.
  have hcost_eq : (tourCost c (t.map Fin.val) : ℝ) = walkCost (symCost c) (t ++ [v]) := by
    have ht_nd : t.Nodup := shortcut_nodup _
    have ht_tour : IsTour n (t.map Fin.val) := by
      rw [← hmap_short]; exact isTour_shortcut hall
    have ht_len : t.length = n := by
      have := ht_tour.length_eq
      rwa [List.length_map] at this
    set xs := firstVisitsAux [v] mid
    have hxs_ne : xs ≠ [] := by
      intro h
      rw [ht_eq, h] at ht_len
      simp at ht_len; omega
    rw [ht_eq, walkCost, walkEdges_append_head, List.map_map]
    unfold tourCost
    have hrot_map : ((v :: xs).map Fin.val).rotate 1 = ((v :: xs).rotate 1).map Fin.val :=
      (List.map_rotate Fin.val (v :: xs) 1).symm
    rw [hrot_map, List.zip_map, List.map_map, Nat.cast_list_sum, List.map_map]
    congr 1
    refine List.map_congr_left fun p hp => ?_
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
    have hlen_l : (v :: xs).length = n := by rw [← ht_eq]; exact ht_len
    have hi1 : i < (v :: xs).length := by
      simp only [List.length_zip, List.length_rotate, min_self] at hi
      exact hi
    have hi2 : i < ((v :: xs).rotate 1).length := by
      rw [List.length_rotate]; exact hi1
    simp only [Function.comp_apply, List.getElem_zip, Prod.map_apply, List.getElem_rotate]
    set a := (v :: xs)[i]'hi1
    set b := (v :: xs)[(i + 1) % (v :: xs).length]'(Nat.mod_lt _ (by omega))
    have hab : a ≠ b := by
      intro heq
      have hidx := (List.Nodup.getElem_inj_iff (ht_eq ▸ ht_nd)).mp heq
      have hlen_ge : 2 ≤ (v :: xs).length := by omega
      by_cases hlt : i + 1 < (v :: xs).length
      · rw [Nat.mod_eq_of_lt hlt] at hidx; omega
      · have heq' : i + 1 = (v :: xs).length := by omega
        rw [heq', Nat.mod_self] at hidx; omega
    exact (symCost_mk_eq_dist hc.1 hab).symm
  rw [hcost_eq]
  exact walkCost_shortcut_closed_le (isMetricCost_symCost hc) v mid

/-- **Program-facing shortcutting theorem** (Section 1, first footnote): for `2 ≤ n`, metric `c`, loopless `E`,
spanning tree `T` of `E`, and perfect matching `M` on `oddVertices T`, any closed Euler walk
`w : List (Fin n)` of `T.val + M.val` shortcuts via `shortcut (w.map Fin.val)` to a valid tour of
cost at most `c(T) + c(M)`. -/
theorem tourCost_shortcut_of_isEulerWalk {n : ℕ} (hn : 2 ≤ n) {c : Fin n → Fin n → ℕ}
    (hc : IsMetric c) {E T M : Finset (Sym2 (Fin n))}
    (hT : IsSpanningTree E T) {w : List (Fin n)} (hw : IsEulerWalk (T.val + M.val) w) :
    IsTour n (shortcut (w.map Fin.val)) ∧
      (tourCost c (shortcut (w.map Fin.val)) : ℝ) ≤
        (∑ e ∈ T, symCost c e) + ∑ e ∈ M, symCost c e := by
  have hall : ∀ u : Fin n, u ∈ w := mem_of_isEulerWalk_tree hT hw
  refine ⟨isTour_shortcut hall, ?_⟩
  rw [← walkCost_of_isEulerWalk (symCost c) hw]
  exact tourCost_shortcut_le_walkCost hn hc hw.1 hw.2.1 hall

/-- **Existence of a tour of cost at most `c(T) + c(M)`** (Section 1, first footnote):
for `2 ≤ n`, metric `c`, loopless `E`, spanning tree `T` of `E`, and perfect matching `M` on
`oddVertices T`, there is a tour `t` with `IsTour n t` and
`(tourCost c t : ℝ) ≤ (∑ e ∈ T, symCost c e) + ∑ e ∈ M, symCost c e`. -/
theorem exists_tour_le {n : ℕ} (hn : 2 ≤ n) {c : Fin n → Fin n → ℕ} (hc : IsMetric c)
    {E T M : Finset (Sym2 (Fin n))} (hE : ∀ e ∈ E, ¬ e.IsDiag)
    (hT : IsSpanningTree E T) (hM : IsPerfectMatchingOn (oddVertices T) M) :
    ∃ t : List ℕ, IsTour n t ∧
      (tourCost c t : ℝ) ≤ (∑ e ∈ T, symCost c e) + ∑ e ∈ M, symCost c e := by
  obtain ⟨w, hw⟩ := exists_eulerWalk hE hT hM
  exact ⟨shortcut (w.map Fin.val), tourCost_shortcut_of_isEulerWalk hn hc hT hw⟩

/-- On any finite vertex type `V` with `3 ≤ Fintype.card V` and metric costs `c`, shortcutting a
closed Euler walk of `T.val + M.val` produces a Hamiltonian cycle `E*` of cost at most
`(∑ e ∈ T, c e) + ∑ e ∈ M, c e`. -/
theorem exists_hamiltonianCycle_le_of_tree_add_matching {V : Type*} [Fintype V] [DecidableEq V]
    (hcard : 3 ≤ Fintype.card V) {c : Sym2 V → ℝ} (hc : IsMetricCost c)
    {E T M : Finset (Sym2 V)} (hE : ∀ e ∈ E, ¬ e.IsDiag)
    (hT : IsSpanningTree E T) (hM : IsPerfectMatchingOn (oddVertices T) M) :
    ∃ Estar : Finset (Sym2 V), IsHamiltonianCycle Estar ∧
      ∑ e ∈ Estar, c e ≤ (∑ e ∈ T, c e) + ∑ e ∈ M, c e := by
  obtain ⟨w, hw⟩ := exists_eulerWalk hE hT hM
  have hall : ∀ u : V, u ∈ w := mem_of_isEulerWalk_tree hT hw
  obtain ⟨v, rest, rfl⟩ := List.exists_cons_of_ne_nil hw.1
  have hrest_ne : rest ≠ [] := by
    intro h
    subst h
    have hcard_le : Fintype.card V ≤ 1 := by
      have : (univ : Finset V) ⊆ {v} := fun u _ => by
        have := hall u; simp at this ⊢; exact this
      exact (card_le_card this).trans (by simp)
    omega
  have hlast : rest.getLast hrest_ne = v := by
    have hclosed := hw.2.1
    have h1 : (v :: rest).head? = some v := rfl
    have h2 : (v :: rest).getLast? = some (rest.getLast hrest_ne) := by
      rw [List.getLast?_cons_of_ne_nil hrest_ne, List.getLast?_eq_some_getLast hrest_ne]
    rw [h1, h2] at hclosed
    exact (Option.some.inj hclosed).symm
  obtain ⟨mid, rfl⟩ : ∃ mid, rest = mid ++ [v] :=
    ⟨rest.dropLast, by rw [← hlast]; exact (List.dropLast_append_getLast hrest_ne).symm⟩
  set t := shortcut (v :: (mid ++ [v]))
  have ht_nd : t.Nodup := shortcut_nodup _
  have ht_all : ∀ u : V, u ∈ t := fun u => (mem_shortcut _ u).mpr (hall u)
  have ht_len : t.length = Fintype.card V := by
    have huniv : t.toFinset = univ := eq_univ_iff_forall.mpr fun u => List.mem_toFinset.mpr (ht_all u)
    have h := List.toFinset_card_of_nodup ht_nd
    rw [huniv, card_univ] at h
    exact h.symm
  set n := Fintype.card V
  have ht_eq : t = v :: firstVisitsAux [v] mid := by
    simp only [t, shortcut, firstVisitsAux, List.not_mem_nil, ↓reduceIte]
    rw [firstVisitsAux_append_of_mem [v] mid (List.mem_cons_self ..)]
  -- Build the bijection `σ : Fin n ≃ V` from `t`.
  set σ : Fin n ≃ V :=
    Equiv.ofBijective (fun i : Fin n => t[i.val]'(by rw [ht_len]; exact i.isLt))
      ⟨fun i j hij => Fin.ext ((List.Nodup.getElem_inj_iff ht_nd).mp hij),
       fun u => by
         obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (ht_all u)
         exact ⟨⟨i, by omega⟩, rfl⟩⟩
  refine ⟨cycleEdges σ, ⟨hcard, σ, rfl⟩, ?_⟩
  -- Relate `∑ e ∈ cycleEdges σ, c e` to `walkCost c (t ++ [v])`.
  have hsum_eq : ∑ e ∈ cycleEdges σ, c e = walkCost c (t ++ [v]) := by
    rw [cycleEdges, sum_image (fun _ _ _ _ h => cycleEdge_injective hcard σ h)]
    set xs := firstVisitsAux [v] mid
    rw [ht_eq, walkCost, walkEdges_append_head, List.map_map]
    have hlen_l : (v :: xs).length = n := by rw [← ht_eq]; exact ht_len
    have hmap : (((v :: xs).zip ((v :: xs).rotate 1)).map (c ∘ fun p => s(p.1, p.2))) =
        List.ofFn (fun i : Fin n => c s(σ i, σ (finRotate n i))) := by
      apply List.ext_getElem
      · simp [hlen_l]
        simp [List.length_cons] at hlen_l; omega
      · intro i hi1 hi2
        have hi : i < n := by simpa using hi2
        have hi_l : i < (v :: xs).length := by omega
        simp only [List.getElem_map, Function.comp_apply, List.getElem_zip, List.getElem_rotate,
          List.getElem_ofFn]
        have hrot : (i + 1) % (v :: xs).length = (finRotate n ⟨i, hi⟩).val := by
          rw [hlen_l]
          have hfinRot : ∀ (k : ℕ) (hk : 0 < k) (j : Fin k), (finRotate k j).val = (j.val + 1) % k := by
            intro k hk j
            cases k with
            | zero => omega
            | succ m =>
              rw [coe_finRotate]
              by_cases hlast' : j = Fin.last m
              · subst hlast'; simp
              · have hj_lt : j.val < m := Fin.val_lt_last hlast'
                simp [hlast', Nat.mod_eq_of_lt (show j.val + 1 < m + 1 by omega)]
          exact (hfinRot n (by omega) ⟨i, hi⟩).symm
        have h1 : (v :: xs)[i]'hi_l = σ ⟨i, hi⟩ := by
          simp [σ, ht_eq]
        have h2 : (v :: xs)[(i + 1) % (v :: xs).length]'(Nat.mod_lt _ (by omega)) =
            σ (finRotate n ⟨i, hi⟩) := by
          simp only [σ, ht_eq]
          congr 1
        rw [h1, h2]
    rw [hmap, List.sum_ofFn]
  rw [hsum_eq, ← walkCost_of_isEulerWalk c hw]
  exact walkCost_shortcut_closed_le hc v mid

end FinTours

end MetricTSP
