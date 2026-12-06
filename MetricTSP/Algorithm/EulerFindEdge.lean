module

public import MetricTSP.Algorithm.Euler
public import WordRAM.Sep.Tactic
public import WordRAM.Syntax
public import WordRAM.Std.Adjacency

/-!
# Word-RAM unused incident edge search for Hierholzer's algorithm

This file defines the word-RAM procedure `eulerFindEdge (e, m, ub, v)` that scans `i = 0, …, m - 1`
for the first unused edge (`mem[ub + i] = 0`) incident to `v`, marks it used (`mem[ub + i] := 1`),
and returns `otherEndpoint + 1` (or `0` if none exists). It proves that `eulerFindEdge` meets
`eulerFindEdgeSpec` in `60 * edges.length + 40` steps.
-/

@[expose] public section

namespace MetricTSP

open WordRAM WordRAM.Sep WordRAM.Std

/-- Encoded return value of `eulerFindEdge`: `u + 1` on `some (_, u)`, `0` on `none`. -/
def findEdgeRes (edges : List (ℕ × ℕ)) (used : List Bool) (v : ℕ) : ℕ :=
  match findUnusedEdge edges used v with
  | some (_, u) => u + 1
  | none => 0

/-- Updated `used` mask after `eulerFindEdge`: sets `used[i] = true` on `some (i, _)`. -/
def findEdgeUsed (edges : List (ℕ × ℕ)) (used : List Bool) (v : ℕ) : List Bool :=
  match findUnusedEdge edges used v with
  | some (i, _) => used.set i true
  | none => used

/-- Scan `m` undirected edges at `e` with usage flags at `ub` for the first unused edge incident to
`v`; if found, mark it used and return `otherEndpoint + 1`, else return `0`. -/
wram_def eulerFindEdge (e, m, ub, v) {
  for i in 0 .. m {
    if mem[ub + i] == 0 {
      a := mem[e + i + i]
      b := mem[e + i + i + 1]
      if a == v {
        mem[ub + i] := 1
        return b + 1
      } else {
        if b == v {
          mem[ub + i] := 1
          return a + 1
        } else {
          skip
        }
      }
    } else {
      skip
    }
  }
  return 0
}

/-- Specification of `eulerFindEdge`. -/
def eulerFindEdgeSpec (w : ℕ) : Spec (List (ℕ × ℕ) × List Bool × ℕ) where
  pre := fun (edges, used, v) args => ⨆ (e : ℕ) (ub : ℕ),
    ⌜args = [e, edges.length, ub, v] ∧ used.length = edges.length ∧
      (∀ x ∈ edges, x.1 + 1 < 2 ^ w ∧ x.2 + 1 < 2 ^ w) ∧ 1 < 2 ^ w⌝ *
      Assn.list e (edgeCells edges) *
      Assn.list ub (used.map Bool.toNat) *
      $ (60 * edges.length + 40)
  post := fun (edges, used, v) args r => ⨆ (e : ℕ) (ub : ℕ),
    ⌜args = [e, edges.length, ub, v] ∧ r = findEdgeRes edges used v⌝ *
      Assn.list e (edgeCells edges) *
      Assn.list ub ((findEdgeUsed edges used v).map Bool.toNat)

private lemma drop_step_findUnusedEdgeAux {edges : List (ℕ × ℕ)} {used : List Bool} {v i : ℕ}
    (he : i < edges.length) (hu : i < used.length) :
    findUnusedEdgeAux v i (edges.drop i) (used.drop i) =
      if !(used[i]'hu) && (edges[i]'he).1 == v then some (i, (edges[i]'he).2)
      else if !(used[i]'hu) && (edges[i]'he).2 == v then some (i, (edges[i]'he).1)
      else findUnusedEdgeAux v (i + 1) (edges.drop (i + 1)) (used.drop (i + 1)) := by
  rw [List.drop_eq_getElem_cons he, List.drop_eq_getElem_cons hu]
  rfl

theorem eulerFindEdge_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some eulerFindEdge) :
    Meets w p f (eulerFindEdgeSpec w) := by
  sep_enter ⟨edges, used, v⟩
  have hlen_ec : (edgeCells edges).length = edges.length + edges.length := length_edgeCells edges
  have hlen_um : (used.map Bool.toNat).length = edges.length := by simp [h]
  sep_for (fun i (ab : ℕ × ℕ) =>
    ⟨[e, edges.length, ub, v, i, ab.1, ab.2],
      i ≤ edges.length ∧
        findUnusedEdge edges used v = findUnusedEdgeAux v i (edges.drop i) (used.drop i),
      50 * (edges.length - i) + 15,
      [Assn.list e (edgeCells edges), Assn.list ub (used.map Bool.toNat)]⟩) with ⟨a0, b0⟩
  · have hi_u : i < used.length := by omega
    have hu_eq : (edgeCells edges)[i + i]'(by omega) = (edges[i]'hhi).1 := by
      rw [edgeCells_getElem_fst hhi (by omega), List.getD_eq_getElem _ _ hhi]
    have hv_eq : (edgeCells edges)[i + i + 1]'(by omega) = (edges[i]'hhi).2 := by
      rw [edgeCells_getElem_snd hhi (by omega), List.getD_eq_getElem _ _ hhi]
    have hstep := drop_step_findUnusedEdgeAux (v := v) hhi hi_u
    have hbd := h_1 (edges[i]'hhi) (List.getElem_mem hhi)
    have ha_bd : (edgeCells edges)[i + i]'(by omega) + 1 < 2 ^ w := by rw [hu_eq]; exact hbd.1
    have hb_bd : (edgeCells edges)[i + i + 1]'(by omega) + 1 < 2 ^ w := by rw [hv_eq]; exact hbd.2
    sep_run
    · -- `used[i] = false`, `a = v` (list equality)
      have hfl : used[i]'hi_u = false := by
        cases hf : used[i]'hi_u <;> simp_all
      have hav : (edges[i]'hhi).1 = v := by rw [← hu_eq, ← ha]; exact hcond_1
      have hfind : findUnusedEdge edges used v = some (i, (edges[i]'hhi).2) := by
        rw [hinv_1, hstep, hfl, hav]; simp
      simp [findEdgeUsed, hfind]
    · -- `used[i] = false`, `a = v` (return value)
      have hfl : used[i]'hi_u = false := by
        cases hf : used[i]'hi_u <;> simp_all
      have hav : (edges[i]'hhi).1 = v := by rw [← hu_eq, ← ha]; exact hcond_1
      have hfind : findUnusedEdge edges used v = some (i, (edges[i]'hhi).2) := by
        rw [hinv_1, hstep, hfl, hav]; simp
      simp [findEdgeRes, hfind, hb, hv_eq]
    · -- `used[i] = false`, `a ≠ v`, `b = v` (list equality)
      have hfl : used[i]'hi_u = false := by
        cases hf : used[i]'hi_u <;> simp_all
      have hav : (edges[i]'hhi).1 ≠ v := by rw [← hu_eq, ← ha]; exact hcond_1
      have hbv : (edges[i]'hhi).2 = v := by rw [← hv_eq, ← hb]; exact hcond_2
      have hfind : findUnusedEdge edges used v = some (i, (edges[i]'hhi).1) := by
        rw [hinv_1, hstep, hfl, hbv]
        simp [hav]
      simp [findEdgeUsed, hfind]
    · -- `used[i] = false`, `a ≠ v`, `b = v` (return value)
      have hfl : used[i]'hi_u = false := by
        cases hf : used[i]'hi_u <;> simp_all
      have hav : (edges[i]'hhi).1 ≠ v := by rw [← hu_eq, ← ha]; exact hcond_1
      have hbv : (edges[i]'hhi).2 = v := by rw [← hv_eq, ← hb]; exact hcond_2
      have hfind : findUnusedEdge edges used v = some (i, (edges[i]'hhi).1) := by
        rw [hinv_1, hstep, hfl, hbv]
        simp [hav]
      simp [findEdgeRes, hfind, ha, hu_eq]
    · -- `used[i] = false`, `a ≠ v`, `b ≠ v`
      have hfl : used[i]'hi_u = false := by
        cases hf : used[i]'hi_u <;> simp_all
      have hav : (edges[i]'hhi).1 ≠ v := by rw [← hu_eq, ← ha]; exact hcond_1
      have hbv : (edges[i]'hhi).2 ≠ v := by rw [← hv_eq, ← hb]; exact hcond_2
      rw [hinv_1, hstep, hfl]
      simp [hav, hbv]
    · -- `used[i] = true`
      have htr : used[i]'hi_u = true := by
        cases hf : used[i]'hi_u <;> simp_all
      rw [hinv_1, hstep, htr]
      simp
  · sep_run
    · have hnone : findUnusedEdge edges used v = none := by
        rw [hinv_1, List.drop_of_length_le le_rfl]
        rfl
      simp [findEdgeUsed, hnone]
    · have hnone : findUnusedEdge edges used v = none := by
        rw [hinv_1, List.drop_of_length_le le_rfl]
        rfl
      simp [findEdgeRes, hnone]

end MetricTSP
