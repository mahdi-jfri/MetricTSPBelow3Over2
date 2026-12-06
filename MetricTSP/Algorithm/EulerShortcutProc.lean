module

public import MetricTSP.Algorithm.Euler
public import WordRAM.Sep.Tactic
public import WordRAM.Syntax

/-!
# Word-RAM shortcutting procedure

This file defines the word-RAM procedure `eulerShortcutProc (cb, clen, seenBase, dst)` that reads
a walk `w` of length `clen` at `cb` (with all vertices `< n`), uses a zeroed array `seen` of length
`n` at `seenBase` to keep only the first occurrence of each vertex, writes `shortcut w` into `dst`,
and returns `(shortcut w).length`. It proves `eulerShortcutProc_meets` in `60 * w.length + 40`
steps.
-/

@[expose] public section

namespace MetricTSP

open WordRAM WordRAM.Sep

/-- Shortcut the walk of length `clen` at `cb` into `dst`, using a zeroed `seen` array at
`seenBase`, and return the shortcutted length. -/
wram_def eulerShortcutProc (cb, clen, seenBase, dst) {
  outLen := 0
  v := 0
  for j in 0 .. clen {
    v := mem[cb + j]
    if mem[seenBase + v] == 0 {
      mem[seenBase + v] := 1
      mem[dst + outLen] := v
      outLen := outLen + 1
    } else {
      skip
    }
  }
  return outLen
}

/-- Specification of `eulerShortcutProc`: writes `shortcut w` into `dst` and returns
`(shortcut w).length`. -/
def eulerShortcutProcSpec (w : ℕ) : Spec (ℕ × List ℕ × List ℕ) where
  pre := fun (n, walk, dstInit) args => ⨆ (cb : ℕ) (sb : ℕ) (dst : ℕ),
    ⌜args = [cb, walk.length, sb, dst] ∧
      walk.length ≤ dstInit.length ∧
      (∀ x ∈ walk, x < n) ∧
      1 < 2 ^ w⌝ *
      Assn.list cb walk *
      Assn.list sb (List.replicate n 0) *
      Assn.list dst dstInit *
      $ (60 * walk.length + 40)
  post := fun (_, walk, _) args r => ⨆ (cb : ℕ) (sb : ℕ) (dst : ℕ),
    ⌜args = [cb, walk.length, sb, dst] ∧ r = (shortcut walk).length⌝ *
      Assn.list dst (shortcut walk)

private lemma firstVisitsAux_append_singleton {α : Type*} [DecidableEq α] :
    ∀ (seen xs : List α) (v : α),
      firstVisitsAux seen (xs ++ [v]) =
        if v ∈ seen ∨ v ∈ xs then firstVisitsAux seen xs else firstVisitsAux seen xs ++ [v]
  | seen, [], v => by
    simp only [List.nil_append, List.not_mem_nil, or_false, firstVisitsAux]
  | seen, x :: xs, v => by
    simp only [List.cons_append, firstVisitsAux]
    by_cases hx : x ∈ seen
    · simp only [hx, ↓reduceIte]
      rw [firstVisitsAux_append_singleton seen xs v]
      have hiff : (v ∈ seen ∨ v ∈ xs) ↔ (v ∈ seen ∨ v ∈ x :: xs) := by
        simp only [List.mem_cons]
        constructor
        · rintro (h | h)
          · exact Or.inl h
          · exact Or.inr (Or.inr h)
        · rintro (h | rfl | h)
          · exact Or.inl h
          · exact Or.inl hx
          · exact Or.inr h
      by_cases hv : v ∈ seen ∨ v ∈ xs
      · simp only [hv, hiff.mp hv, ↓reduceIte]
      · simp only [hv, mt hiff.mpr hv, ↓reduceIte]
    · simp only [hx, ↓reduceIte]
      rw [firstVisitsAux_append_singleton (x :: seen) xs v]
      have hiff : (v ∈ x :: seen ∨ v ∈ xs) ↔ (v ∈ seen ∨ v ∈ x :: xs) := by
        simp only [List.mem_cons]
        tauto
      by_cases hv : v ∈ x :: seen ∨ v ∈ xs
      · simp only [hv, hiff.mp hv, ↓reduceIte]
      · simp only [hv, mt hiff.mpr hv, ↓reduceIte, List.cons_append]

private lemma shortcut_append_singleton {α : Type*} [DecidableEq α] (xs : List α) (v : α) :
    shortcut (xs ++ [v]) = if v ∈ xs then shortcut xs else shortcut xs ++ [v] := by
  simpa [shortcut] using firstVisitsAux_append_singleton [] xs v

private lemma take_set_append' {xs l : List ℕ} {k x : ℕ} (hk : k < xs.length)
    (htake : xs.take k = l) :
    (xs.set k x).take (k + 1) = l ++ [x] := by
  subst htake
  have hl : (xs.take k).length = k := by simp; omega
  refine List.ext_getElem (by simp; omega) fun j hj _ => ?_
  simp only [List.length_take, List.length_set] at hj
  rw [List.getElem_take]
  by_cases hjk : j < k
  · rw [List.getElem_set_ne (by omega), List.getElem_append_left (by omega), List.getElem_take]
  · have hjeq : j = k := by omega
    subst hjeq
    rw [List.getElem_set_self, List.getElem_append_right (by omega)]
    simp [hl]

theorem eulerShortcutProc_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some eulerShortcutProc) :
    Meets w p f (eulerShortcutProcSpec w) := by
  sep_enter ⟨n, walk, dstInit⟩
  sep_run
  sep_for (fun j (st : List ℕ × List ℕ × ℕ) =>
    ⟨[cb, walk.length, sb, dst, (shortcut (walk.take j)).length, st.2.2, j],
      j ≤ walk.length ∧
        st.1.length = n ∧
        st.2.1.length = dstInit.length ∧
        (∀ x (hx : x < st.1.length), st.1[x]'hx = 0 ↔ x ∉ walk.take j) ∧
        st.2.1.take (shortcut (walk.take j)).length = shortcut (walk.take j),
      45 * (walk.length - j) + 10,
      [Assn.list cb walk, Assn.list sb st.1, Assn.list dst st.2.1]⟩)
    with ⟨seen, dstBuf, vTmp⟩
  · -- Loop body: `j < walk.length`.
    sep_words
    have hv_lt : walk[j]'hhi < seen.length := by
      rw [hinv_1]; exact h_1 _ (List.getElem_mem hhi)
    have htake_succ : walk.take (j + 1) = walk.take j ++ [walk[j]'hhi] := by
      rw [List.take_add_one, List.getElem?_eq_getElem hhi]; rfl
    have hshort_le : (shortcut (walk.take j)).length ≤ j :=
      ((shortcut_sublist (walk.take j)).length_le).trans (List.length_take_le j walk)
    have hout_lt_dst : (shortcut (walk.take j)).length < dstBuf.length := by omega
    have hout_w : (shortcut (walk.take j)).length + 1 < 2 ^ w := by omega
    sep_step
    sep_step
    · -- `seen[v] = 0`: first visit of `v = walk[j]`
      have hnotmem : walk[j]'hhi ∉ walk.take j :=
        (hinv_3 (walk[j]'hhi) hv_lt).mp hcond
      have hshort_succ : shortcut (walk.take (j + 1)) = shortcut (walk.take j) ++ [walk[j]'hhi] := by
        rw [htake_succ, shortcut_append_singleton, ite_eq_right_iff.mpr (fun hm => absurd hm hnotmem)]
      sep_run
      · simp [hshort_succ]
      · intro x hx
        have hx' : x < seen.length := by simpa using hx
        rw [htake_succ, List.mem_append, List.mem_singleton, not_or]
        by_cases hxv : x = walk[j]'hhi
        · subst hxv
          simp [List.getElem_set_self]
        · rw [List.getElem_set_ne (Ne.symm hxv), hinv_3 x hx']
          simp [hxv]
      · rw [hshort_succ, List.length_append, List.length_singleton]
        exact take_set_append' hout_lt_dst hinv_4
    · -- `seen[v] ≠ 0`: already visited `v = walk[j]`
      have hmem : walk[j]'hhi ∈ walk.take j := by
        by_contra hnm
        exact hcond ((hinv_3 (walk[j]'hhi) hv_lt).mpr hnm)
      have hshort_succ : shortcut (walk.take (j + 1)) = shortcut (walk.take j) := by
        rw [htake_succ, shortcut_append_singleton, ite_eq_left_iff.mpr (fun hnm => absurd hmem hnm)]
      sep_run
      · simp [hshort_succ]
      · intro x hx
        rw [htake_succ, List.mem_append, List.mem_singleton, not_or, hinv_3 x hx]
        constructor
        · intro hnm
          exact ⟨hnm, fun hxv => hnm (hxv ▸ hmem)⟩
        · exact And.left
      · rw [hshort_succ]; exact hinv_4
  · -- Loop exit: `j = walk.length`
    have htake_all : walk.take walk.length = walk := List.take_of_length_le le_rfl
    rw [htake_all] at hinv_4
    have hsplit : Assn.list dst dstBuf =
        Assn.list dst (shortcut walk) *
          Assn.list (dst + (shortcut walk).length) (dstBuf.drop (shortcut walk).length) := by
      have hcat : dstBuf = shortcut walk ++ dstBuf.drop (shortcut walk).length := by
        conv_lhs => rw [← List.take_append_drop (shortcut walk).length dstBuf]
        rw [hinv_4]
      conv_lhs => rw [hcat, Assn.list_append]
    sep_apply hsplit
    sep_run

end MetricTSP
