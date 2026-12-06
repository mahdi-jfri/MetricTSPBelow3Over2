module

public import MetricTSP.Algorithm.Euler
public import WordRAM.Sep.Tactic
public import WordRAM.Syntax
public import WordRAM.Std.Adjacency

/-!
# Word-RAM input validation for the Euler walk

This file defines the word-RAM procedure `eulerValidate (e, n, m)` that checks `validEdges n edges`
on the flat edge array `WordRAM.Std.edgeCells edges` stored at address `e`, and proves that it meets
`eulerValidateSpec` in `50 * edges.length + 40` steps.
-/

@[expose] public section

namespace MetricTSP

open WordRAM WordRAM.Sep WordRAM.Std

/-- Check `0 < n`, `n ≤ m + 1`, and that all `m` edge pairs at `e` have both endpoints `< n`.
Returns `1` if valid and `0` otherwise. -/
wram_def eulerValidate (e, n, m) {
  if n == 0 {
    return 0
  } else {
    if m + 1 < n {
      return 0
    } else {
      for i in 0 .. m {
        u := mem[e + i + i]
        v := mem[e + i + i + 1]
        if u < n {
          if v < n {
            skip
          } else {
            return 0
          }
        } else {
          return 0
        }
      }
      return 1
    }
  }
}

/-- Specification of `eulerValidate`: reads `edgeCells edges` at `e` without modifying memory and
returns `(validEdges n edges).toNat`. -/
def eulerValidateSpec (w : ℕ) : Spec (ℕ × List (ℕ × ℕ)) where
  pre := fun (n, edges) args => ⨆ e : ℕ,
    ⌜args = [e, n, edges.length] ∧ edges.length + 1 < 2 ^ w ∧ 1 < 2 ^ w⌝ *
      Assn.list e (edgeCells edges) * $ (50 * edges.length + 40)
  post := fun (n, edges) args r => ⨆ e : ℕ,
    ⌜args = [e, n, edges.length] ∧ r = (validEdges n edges).toNat⌝ *
      Assn.list e (edgeCells edges)

private lemma validEdges_false_of_bad_edge {n : ℕ} {edges : List (ℕ × ℕ)} {i : ℕ}
    (hi : i < edges.length) (hbad : ¬ ((edges[i]'hi).1 < n ∧ (edges[i]'hi).2 < n)) :
    validEdges n edges = false := by
  rw [Bool.eq_false_iff, ne_eq, validEdges_iff]
  rintro ⟨_, _, hall⟩
  exact hbad (hall _ (List.getElem_mem hi))

theorem eulerValidate_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some eulerValidate) :
    Meets w p f (eulerValidateSpec w) := by
  sep_enter ⟨n, edges⟩
  sep_step
  · -- `n = 0`
    sep_run
    have hvf : validEdges n edges = false := by
      rw [Bool.eq_false_iff, ne_eq, validEdges_iff]; omega
    simp [hvf]
  · -- `n ≠ 0`
    sep_step
    · -- `m + 1 < n`
      sep_run
      have hvf : validEdges n edges = false := by
        rw [Bool.eq_false_iff, ne_eq, validEdges_iff]; omega
      simp [hvf]
    · -- `0 < n` and `n ≤ m + 1`
      have hlen_ec : (edgeCells edges).length = edges.length + edges.length := length_edgeCells edges
      sep_for (fun i (uv : ℕ × ℕ) =>
        ⟨[e, n, edges.length, i, uv.1, uv.2],
          i ≤ edges.length ∧
            ∀ j (hj : j < edges.length), j < i → (edges[j]'hj).1 < n ∧ (edges[j]'hj).2 < n,
          40 * (edges.length - i) + 10,
          [Assn.list e (edgeCells edges)]⟩) with ⟨u0, v0⟩
      · have hu_eq : (edgeCells edges)[i + i]'(by omega) = (edges[i]'hhi).1 := by
          rw [edgeCells_getElem_fst hhi (by omega), List.getD_eq_getElem _ _ hhi]
        have hv_eq : (edgeCells edges)[i + i + 1]'(by omega) = (edges[i]'hhi).2 := by
          rw [edgeCells_getElem_snd hhi (by omega), List.getD_eq_getElem _ _ hhi]
        sep_run
        · -- `u < n` and `v < n`
          intro j hj hji1
          by_cases hji : j < i
          · exact hinv_1 j hj hji
          · have hj_eq : j = i := by omega
            subst hj_eq
            rw [← hu_eq, ← hv_eq]
            exact ⟨by wr_omega, by wr_omega⟩
        · -- `u < n` and `¬ (v < n)`
          have hvf : validEdges n edges = false :=
            validEdges_false_of_bad_edge hhi (by rw [← hv_eq]; wr_omega)
          simp [hvf]
        · -- `¬ (u < n)`
          have hvf : validEdges n edges = false :=
            validEdges_false_of_bad_edge hhi (by rw [← hu_eq]; wr_omega)
          simp [hvf]
      · sep_run
        have hvt : validEdges n edges = true := by
          rw [validEdges_iff]
          refine ⟨by omega, by omega, fun x hx => ?_⟩
          obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
          exact hinv_1 j hj hj
        simp [hvt]

end MetricTSP
