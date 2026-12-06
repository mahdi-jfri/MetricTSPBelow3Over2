module

public import MetricTSP.Tour.Shortcut

/-!
# Algorithmic Euler walk and shortcut (Section 1, first footnote)

This file defines the deterministic, iterative Hierholzer algorithm `eulerWalk` and its shortcutted
tour `eulerShortcut` on an undirected multigraph given by a vertex count `n` and a list of pairs
`edges : List (ℕ × ℕ)`. See `README.md`, "Readings of the paper".

## Definitions

* `validEdges n edges`: checks `0 < n`, `n ≤ edges.length + 1`, and that every endpoint is `< n`.
  The guard `n ≤ edges.length + 1` ensures that malformed inputs with huge `n` and few edges are
  rejected immediately, while every connected graph on `n` vertices has at least `n - 1` edges.
* `findUnusedEdge edges used v`: returns `some (i, u)` for the smallest index `i` with
  `used[i] = false` and `edges[i]` incident to `v` (with other endpoint `u`), or `none`.
* `hierholzerLoop edges fuel used stack revCircuit`: iterative Hierholzer loop maintaining the
  unused-edge mask `used`, the DFS vertex stack `stack` (top at the head), and the reversed output
  walk `revCircuit` (most recently popped vertex at the head). When `stack` empties, it returns
  `revCircuit.reverse`.
* `eulerWalk n edges`: runs `hierholzerLoop` from city `0` with `fuel = 2 * edges.length + 1` when
  `validEdges n edges`, and returns `[]` otherwise.
* `eulerShortcut n edges`: `shortcut (eulerWalk n edges)`.
* `eulerWalkFin n edges`: `eulerWalk n edges` lifted to `List (Fin n)` via `eulerWalk_lt`.
-/

@[expose] public section

namespace MetricTSP

/-! ## Finding an unused incident edge -/

/-- Scan `edges` and `used` in parallel from index `i` for the first unused edge incident to `v`,
returning `some (idx, otherEndpoint)`. -/
def findUnusedEdgeAux (v : ℕ) : ℕ → List (ℕ × ℕ) → List Bool → Option (ℕ × ℕ)
  | _, [], _ => none
  | _, _, [] => none
  | i, (a, b) :: es, u :: us =>
    if !u && a == v then some (i, b)
    else if !u && b == v then some (i, a)
    else findUnusedEdgeAux v (i + 1) es us

/-- Find the smallest index `i` of an unused edge in `edges` (according to `used`) incident to `v`,
returning `some (i, otherEndpoint)` or `none`. -/
def findUnusedEdge (edges : List (ℕ × ℕ)) (used : List Bool) (v : ℕ) : Option (ℕ × ℕ) :=
  findUnusedEdgeAux v 0 edges used

/-! ## Iterative Hierholzer loop -/

/-- Iterative Hierholzer loop.
- `edges`: input list of undirected edges.
- `fuel`: iteration budget (chosen as `2 * edges.length + 1`, which never runs out before `stack`
  empties because `2 * used.count false + stack.length` drops by `1` at every step).
- `used`: Boolean mask of length `edges.length` marking used edges.
- `stack`: vertex stack with the current top at the head.
- `revCircuit`: popped vertices with the most recently popped vertex at the head; on termination
  `revCircuit.reverse` is returned (matching append-order storage in memory). -/
def hierholzerLoop (edges : List (ℕ × ℕ)) :
    ℕ → List Bool → List ℕ → List ℕ → List ℕ
  | 0, _, _, revCircuit => revCircuit.reverse
  | _ + 1, _, [], revCircuit => revCircuit.reverse
  | fuel + 1, used, v :: stack, revCircuit =>
    match findUnusedEdge edges used v with
    | some (i, u) =>
      hierholzerLoop edges fuel (used.set i true) (u :: v :: stack) revCircuit
    | none =>
      hierholzerLoop edges fuel used stack (v :: revCircuit)

/-! ## Input validation, Euler walk, and shortcut -/

/-- Basic input guard: `0 < n`, `n ≤ edges.length + 1`, and every endpoint in `edges` is `< n`. -/
def validEdges (n : ℕ) (edges : List (ℕ × ℕ)) : Bool :=
  decide (0 < n) && decide (n ≤ edges.length + 1) &&
    edges.all fun e => decide (e.1 < n) && decide (e.2 < n)

/-- Euler walk of the undirected multigraph `(n, edges)` starting from city `0`, computed by
iterative Hierholzer's algorithm; returns `[]` if `validEdges n edges` is `false`. -/
def eulerWalk (n : ℕ) (edges : List (ℕ × ℕ)) : List ℕ :=
  if validEdges n edges then
    hierholzerLoop edges (2 * edges.length + 1) (List.replicate edges.length false) [0] []
  else
    []

/-- Euler walk of `(n, edges)` from city `0` followed by `shortcut`. -/
def eulerShortcut (n : ℕ) (edges : List (ℕ × ℕ)) : List ℕ :=
  shortcut (eulerWalk n edges)

/-! ## Basic structural lemmas -/

theorem validEdges_iff (n : ℕ) (edges : List (ℕ × ℕ)) :
    validEdges n edges = true ↔
      0 < n ∧ n ≤ edges.length + 1 ∧ ∀ e ∈ edges, e.1 < n ∧ e.2 < n := by
  simp [validEdges, Bool.and_eq_true, List.all_eq_true, and_assoc]

theorem findUnusedEdgeAux_spec (v : ℕ) :
    ∀ (k : ℕ) (es : List (ℕ × ℕ)) (us : List Bool) (i u : ℕ),
      findUnusedEdgeAux v k es us = some (i, u) →
        k ≤ i ∧ ∃ (he : i - k < es.length) (hu : i - k < us.length),
          us[i - k]'hu = false ∧
          ((es[i - k]'he).1 = v ∧ (es[i - k]'he).2 = u ∨
            (es[i - k]'he).1 ≠ v ∧ (es[i - k]'he).2 = v ∧ (es[i - k]'he).1 = u)
  | _, [], _, _, _, h => by simp [findUnusedEdgeAux] at h
  | _, _ :: _, [], _, _, h => by simp [findUnusedEdgeAux] at h
  | k, (a, b) :: es, flag :: us, i, u, h => by
    unfold findUnusedEdgeAux at h
    by_cases h1 : (!flag && a == v) = true
    · simp only [h1, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at h1
      refine ⟨le_rfl, by simp, by simp, ?_, Or.inl ⟨?_, ?_⟩⟩ <;> simp [h1.1, h1.2]
    · have h1f : (!flag && a == v) = false := Bool.eq_false_iff.mpr h1
      simp only [h1f, Bool.false_eq_true, ↓reduceIte] at h
      by_cases h2 : (!flag && b == v) = true
      · simp only [h2, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at h1 h2
        have hne : a ≠ v := fun hav => h1 ⟨h2.1, hav⟩
        refine ⟨le_rfl, by simp, by simp, ?_, Or.inr ⟨?_, ?_, ?_⟩⟩ <;> simp [h2.1, h2.2, hne]
      · have h2f : (!flag && b == v) = false := Bool.eq_false_iff.mpr h2
        simp only [h2f, Bool.false_eq_true, ↓reduceIte] at h
        obtain ⟨hk, hes, hus, hfl, hdir⟩ := findUnusedEdgeAux_spec v (k + 1) es us i u h
        have hsub : i - k = (i - (k + 1)) + 1 := by omega
        refine ⟨by omega, by simp; omega, by simp; omega, ?_, ?_⟩
        · simp only [hsub, List.getElem_cons_succ]; exact hfl
        · simp only [hsub, List.getElem_cons_succ]; exact hdir

theorem findUnusedEdge_some {edges : List (ℕ × ℕ)} {used : List Bool} {v i u : ℕ}
    (h : findUnusedEdge edges used v = some (i, u)) :
    ∃ (he : i < edges.length) (hu : i < used.length),
      used[i]'hu = false ∧
      ((edges[i]'he).1 = v ∧ (edges[i]'he).2 = u ∨
        (edges[i]'he).1 ≠ v ∧ (edges[i]'he).2 = v ∧ (edges[i]'he).1 = u) := by
  obtain ⟨_, he, hu, hfl, hdir⟩ := findUnusedEdgeAux_spec v 0 edges used i u h
  exact ⟨by simpa using he, by simpa using hu, by simpa using hfl, by simpa using hdir⟩

theorem findUnusedEdge_mem {edges : List (ℕ × ℕ)} {used : List Bool} {v i u : ℕ}
    (h : findUnusedEdge edges used v = some (i, u)) :
    (v, u) ∈ edges ∨ (u, v) ∈ edges := by
  obtain ⟨hi, _, _, hdir⟩ := findUnusedEdge_some h
  have hmem : edges[i]'hi ∈ edges := List.getElem_mem hi
  rcases hdir with ⟨h1, h2⟩ | ⟨_, h2, h1⟩
  · left; rwa [← Prod.eta edges[i], h1, h2] at hmem
  · right; rwa [← Prod.eta edges[i], h1, h2] at hmem

theorem hierholzerLoop_lt {n : ℕ} {edges : List (ℕ × ℕ)}
    (hedges : ∀ e ∈ edges, e.1 < n ∧ e.2 < n) :
    ∀ (fuel : ℕ) (used : List Bool) (stack revCircuit : List ℕ),
      (∀ x ∈ stack, x < n) → (∀ x ∈ revCircuit, x < n) →
        ∀ x ∈ hierholzerLoop edges fuel used stack revCircuit, x < n
  | 0, _, _, revCircuit, _, hrc, x, hx => by
    simp only [hierholzerLoop, List.mem_reverse] at hx
    exact hrc x hx
  | _ + 1, _, [], revCircuit, _, hrc, x, hx => by
    simp only [hierholzerLoop, List.mem_reverse] at hx
    exact hrc x hx
  | fuel + 1, used, v :: stack, revCircuit, hst, hrc, x, hx => by
    unfold hierholzerLoop at hx
    cases hfind : findUnusedEdge edges used v with
    | none =>
      rw [hfind] at hx
      exact hierholzerLoop_lt hedges fuel used stack (v :: revCircuit)
        (fun y hy => hst y (List.mem_cons_of_mem v hy))
        (fun y hy => by
          rcases List.mem_cons.mp hy with rfl | hy'
          · exact hst y (List.mem_cons_self ..)
          · exact hrc y hy')
        x hx
    | some p =>
      rcases p with ⟨i, u⟩
      rw [hfind] at hx
      have hu : u < n := by
        rcases findUnusedEdge_mem hfind with hmem | hmem
        · exact (hedges _ hmem).2
        · exact (hedges _ hmem).1
      exact hierholzerLoop_lt hedges fuel (used.set i true) (u :: v :: stack) revCircuit
        (fun y hy => by
          rcases List.mem_cons.mp hy with rfl | hy'
          · exact hu
          · exact hst y hy')
        hrc x hx

/-- Every vertex emitted by `eulerWalk n edges` is strictly less than `n`. -/
theorem eulerWalk_lt (n : ℕ) (edges : List (ℕ × ℕ)) {v : ℕ}
    (hv : v ∈ eulerWalk n edges) : v < n := by
  unfold eulerWalk at hv
  split_ifs at hv with hvalid
  · obtain ⟨hn0, _, hedges⟩ := (validEdges_iff n edges).mp hvalid
    exact hierholzerLoop_lt hedges _ _ [0] []
      (fun x hx => by simp at hx; omega) (fun _ h => by simp at h) v hv
  · simp at hv

/-- `eulerWalk n edges` lifted to `List (Fin n)`. -/
def eulerWalkFin (n : ℕ) (edges : List (ℕ × ℕ)) : List (Fin n) :=
  (eulerWalk n edges).attach.map fun ⟨v, hv⟩ => ⟨v, eulerWalk_lt n edges hv⟩

@[simp]
theorem eulerWalkFin_map_val (n : ℕ) (edges : List (ℕ × ℕ)) :
    (eulerWalkFin n edges).map Fin.val = eulerWalk n edges := by
  simp [eulerWalkFin]

/-- The number of `false` entries in `used` drops by `1` when setting a `false` entry to `true`. -/
theorem count_false_set_true {used : List Bool} {i : ℕ} (hi : i < used.length)
    (hfalse : used[i]'hi = false) :
    (used.set i true).count false + 1 = used.count false := by
  induction used generalizing i with
  | nil => simp at hi
  | cons b us ih =>
    cases i with
    | zero =>
      simp only [List.getElem_cons_zero] at hfalse
      subst hfalse
      simp [List.set]
    | succ i =>
      simp only [List.getElem_cons_succ] at hfalse
      have hi' : i < us.length := by simpa using hi
      have hrec := ih hi' hfalse
      simp only [List.set_cons_succ, List.count_cons]
      omega

theorem hierholzerLoop_length_le (edges : List (ℕ × ℕ)) :
    ∀ (fuel : ℕ) (used : List Bool) (stack revCircuit : List ℕ),
      (hierholzerLoop edges fuel used stack revCircuit).length ≤
        used.count false + stack.length + revCircuit.length
  | 0, _, _, revCircuit => by simp [hierholzerLoop]
  | _ + 1, _, [], revCircuit => by simp [hierholzerLoop]
  | fuel + 1, used, v :: stack, revCircuit => by
    unfold hierholzerLoop
    cases hfind : findUnusedEdge edges used v with
    | none =>
      have hrec := hierholzerLoop_length_le edges fuel used stack (v :: revCircuit)
      simp only [List.length_cons] at hrec ⊢
      omega
    | some p =>
      rcases p with ⟨i, u⟩
      obtain ⟨_, hi, hfl, _⟩ := findUnusedEdge_some hfind
      have hc := count_false_set_true hi hfl
      have hrec := hierholzerLoop_length_le edges fuel (used.set i true) (u :: v :: stack) revCircuit
      simp only [List.length_cons] at hrec ⊢
      omega

/-- The length of `eulerWalk n edges` is at most `edges.length + 1`. -/
theorem eulerWalk_length_le (n : ℕ) (edges : List (ℕ × ℕ)) :
    (eulerWalk n edges).length ≤ edges.length + 1 := by
  unfold eulerWalk
  split_ifs
  · have h := hierholzerLoop_length_le edges (2 * edges.length + 1)
      (List.replicate edges.length false) [0] []
    simpa [List.count_replicate] using h
  · simp

/-- The length of `eulerShortcut n edges` is at most `edges.length + 1`. -/
theorem eulerShortcut_length_le (n : ℕ) (edges : List (ℕ × ℕ)) :
    (eulerShortcut n edges).length ≤ edges.length + 1 :=
  (shortcut_sublist (eulerWalk n edges)).length_le.trans (eulerWalk_length_le n edges)

end MetricTSP
