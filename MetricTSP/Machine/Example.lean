module

public import MetricTSP.Machine.WordRAMToTM
import WordRAM.Sep.Tactic
import WordRAM.Sep.Entry
import WordRAM.Syntax

/-!
# Worked example: from a Word-RAM program to a Mathlib TM2 machine

This file shows that all hypotheses of `MetricTSP.tm2ComputableInPolyTime_of_runsTo` can hold at
once, by applying it to a small deterministic, non-recursive word-RAM program `copyFirstProg` that
reads `inputWords (l, r) = l.length :: (l ++ r.map Bool.toNat)` from memory, shifts `l` down to
cells `0, …, l.length - 1`, and returns `l.length`, thereby computing `Prod.fst`.

## Main result

* `MetricTSP.copyFirst_tm2ComputableInPolyTime`: `Prod.fst : List ℕ × List Bool → List ℕ` is
  computable in polynomial time by a Mathlib TM2 machine under `inputEncoding` and `natsEncoding`,
  obtained via `tm2ComputableInPolyTime_of_runsTo`.
-/

namespace MetricTSP

open WordRAM WordRAM.Sep Computability Turing

section Program

/-- If `n > 0`, read `m = mem[0]`; if `m < n`, shift `mem[1 .. m]` down to `mem[0 .. m - 1]` and
return `m`. In all other cases return `0`. -/
wram_def copyFirstBody (n) {
  if n {
    m := mem[0]
    if m < n {
      for i in 0 .. m {
        mem[i] := mem[i + 1]
      }
      return m
    } else {
      return 0
    }
  } else {
    return 0
  }
}

/-- The single-procedure word-RAM program whose entry point is `copyFirstBody`. -/
private def copyFirstProg : Program := ⟨[copyFirstBody]⟩

private lemma copyFirstProg_isDeterministic : copyFirstProg.IsDeterministic := by
  intro s hs
  simp only [copyFirstProg, List.mem_singleton] at hs
  subst hs
  simp [copyFirstBody, forRange, forUp, Stmt.NoRand]

private lemma copyFirstProg_isNonRecursive : copyFirstProg.IsNonRecursive := by
  intro i s hs j hcall
  simp only [copyFirstProg] at hs
  cases i with
  | zero =>
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hs
    subst hs
    simp [copyFirstBody, forRange, forUp, Stmt.Calls] at hcall
  | succ i => simp at hs

private lemma shift_getElem (l : List ℕ) (m : ℕ) {i : ℕ} (hi : i < l.length) :
    (l.take i ++ (m :: l).drop i)[i + 1]'(by simp; omega) = l[i] := by
  have h1 : (l.take i).length = i := by simp; omega
  rw [List.getElem_append_right (by omega)]
  simp only [h1, Nat.add_sub_cancel_left, List.getElem_drop, List.getElem_cons_succ]

private lemma shift_set (l : List ℕ) (m : ℕ) {i : ℕ} (hi : i < l.length) :
    (l.take i ++ (m :: l).drop i).set i l[i] =
      l.take (i + 1) ++ (m :: l).drop (i + 1) := by
  refine List.ext_getElem (by simp; omega) fun j hj _ => ?_
  have h1 : (l.take i).length = i := by simp; omega
  have h2 : (l.take (i + 1)).length = i + 1 := by simp; omega
  by_cases hji : j = i
  · subst hji
    rw [List.getElem_set_self, List.getElem_append_left (by omega)]
    simp [List.getElem_take]
  · rw [List.getElem_set_ne (Ne.symm hji)]
    by_cases hlt : j < i
    · rw [List.getElem_append_left (by omega), List.getElem_append_left (by omega)]
      simp [List.getElem_take]
    · have hgt : i + 1 ≤ j := by omega
      rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
      simp only [h1, h2, List.getElem_drop]
      congr 1
      omega

private def copyFirstSpecOut (input : List ℕ) : List ℕ :=
  if input.headD 0 < input.length then input.tail.take (input.headD 0) else []

private lemma copyFirstSpecOut_inputWords (a : List ℕ × List Bool) :
    copyFirstSpecOut (inputWords a) = a.1 := by
  rcases a with ⟨l, r⟩
  simp [copyFirstSpecOut, inputWords]

private lemma copyFirst_meets {w : ℕ} (hw : 2 < 2 ^ w) :
    Meets w copyFirstProg 0
      (entrySpec w (fun input => 25 * input.length + 30) (fun input out =>
        out = copyFirstSpecOut input)) := by
  have hp : copyFirstProg.procs[0]? = some copyFirstBody := rfl
  sep_enter input
  cases input with
  | nil =>
    sep_step
    · simp at hcond
    · sep_step
  | cons hd rest =>
    sep_step
    · sep_step
      sep_step
      · simp only [List.getElem_cons_zero] at hm
        have hhd : hd ≤ rest.length := by
          simp only [hm] at hcond_1
          omega
        set pref := rest.take hd with hpref_def
        have hpref_len : pref.length = hd := by simp [hpref_def, hhd]
        have hsplit : Assn.list 0 (hd :: rest) =
            Assn.list 0 (hd :: pref) * Assn.list (hd + 1) (rest.drop hd) := by
          have hEq : hd :: rest = (hd :: pref) ++ rest.drop hd := by
            simp [hpref_def]
          rw [hEq, Assn.list_append]
          simp [hpref_len]
        sep_apply hsplit
        sep_for fun i => ⟨[rest.length + 1, hd, i], i ≤ hd,
          15 * (hd - i) + 4, [Assn.list 0 (pref.take i ++ (hd :: pref).drop i)]⟩
        · have hlen_arr : (pref.take i ++ (hd :: pref).drop i).length = hd + 1 := by
            simp [hpref_len]; omega
          sep_run
          rw [shift_getElem pref hd (by omega)]
          exact shift_set pref hd (by omega)
        · have hdone : pref.take hd ++ (hd :: pref).drop hd = pref ++ (hd :: pref).drop hd := by
            simp [hpref_len]
          have hlist : Assn.list 0 (pref.take hd ++ (hd :: pref).drop hd) =
              Assn.list 0 pref * Assn.list hd ((hd :: pref).drop hd) := by
            rw [hdone, Assn.list_append, Nat.zero_add, hpref_len]
          sep_apply hlist
          sep_step
          simp [copyFirstSpecOut, hpref_def, hhd]
      · simp only [List.getElem_cons_zero] at hm
        have hnot : ¬ (hd < rest.length + 1) := by omega
        have hdrop : Assn.list 0 (hd :: rest) ≤ Assn.list 0 [] * Assn.gc := by
          simpa [Assn.list_nil] using (Assn.noDebt_list 0 (hd :: rest)).le_gc
        sep_apply hdrop
        sep_step
        simp [copyFirstSpecOut, hnot]
    · simp at hcond

private lemma length_le_encodeNats (l : List ℕ) : l.length ≤ (encodeNats l).length := by
  induction l with
  | nil => simp [encodeNats]
  | cons x l ih =>
    simp only [encodeNats, List.flatMap_cons, List.length_append, List.length_map,
      List.length_cons] at ih ⊢
    omega

private lemma length_fst_le_inputEncoding (a : List ℕ × List Bool) :
    a.1.length ≤ (inputEncoding.encode a).length := by
  rcases a with ⟨l, r⟩
  have h := length_le_encodeNats l
  simp only [inputEncoding, encodingProd, natsEncoding, encodingList, List.length_append,
    List.length_map, id_eq]
  omega

private lemma length_inputWords_le_inputEncoding (a : List ℕ × List Bool) :
    (inputWords a).length ≤ (inputEncoding.encode a).length + 1 := by
  rcases a with ⟨l, r⟩
  have h := length_le_encodeNats l
  simp only [inputWords, inputEncoding, encodingProd, natsEncoding, encodingList, List.length_cons,
    List.length_append, List.length_map, id_eq]
  omega

end Program

public section

/-- **Worked example for `tm2ComputableInPolyTime_of_runsTo`.**
Running `copyFirstProg` on `inputWords a` outputs `a.1` in linear time and linear output length,
yielding a Mathlib polynomial-time TM2 machine computing `Prod.fst` under `inputEncoding` and
`natsEncoding`. -/
theorem copyFirst_tm2ComputableInPolyTime :
    Nonempty (TM2ComputableInPolyTime inputEncoding.encode natsEncoding.encode
      (Prod.fst : List ℕ × List Bool → List ℕ)) := by
  let timePoly : Polynomial ℕ := Polynomial.C 25 * Polynomial.X + Polynomial.C 60
  let outLenPoly : Polynomial ℕ := Polynomial.X
  refine tm2ComputableInPolyTime_of_runsTo copyFirstProg copyFirstProg_isDeterministic
    copyFirstProg_isNonRecursive (c := 1) le_rfl Prod.fst timePoly outLenPoly ?_ ?_
  · intro a
    simpa [outLenPoly] using length_fst_le_inputEncoding a
  · intro a
    have h2 : 2 < 2 ^ WordRAM.wordSize 1 (inputWords a) := by
      have hpow := WordRAM.pow_lt_two_pow_wordSize (c := 1) le_rfl (inputWords a)
      simp only [pow_one] at hpow
      omega
    obtain ⟨out, cost, hrun, hgood, hcost⟩ :=
      runsTo_of_meets_entry (copyFirst_meets h2)
        (WordRAM.length_lt_two_pow_wordSize le_rfl (inputWords a))
        (fun _ hx => WordRAM.lt_two_pow_wordSize_of_mem le_rfl hx) (fun _ => false)
    rw [hgood, copyFirstSpecOut_inputWords] at hrun
    refine ⟨cost, hrun, ?_⟩
    have hlen := length_inputWords_le_inputEncoding a
    simp only [timePoly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X]
    omega

end

end MetricTSP
