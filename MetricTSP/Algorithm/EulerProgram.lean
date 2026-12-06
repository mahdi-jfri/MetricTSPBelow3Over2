module

public import MetricTSP.Algorithm.EulerValidate
public import MetricTSP.Algorithm.EulerHierholzer
public import MetricTSP.Algorithm.EulerShortcutProc
public import WordRAM.Space
import WordRAM.Sep.Entry

/-!
# Word-RAM program for the Euler walk and shortcut

This file assembles the five verified procedures (`eulerMain`, `eulerValidate`, `eulerHierholzer`,
`eulerFindEdge`, `eulerShortcutProc`) into a deterministic, non-recursive `WordRAM.Program`
`eulerProg` that computes `eulerShortcut n edges` from the input layout
`eulerInputWords (n, edges) = [n, edges.length, u₁, v₁, …]`, and proves `eulerProg_runsTo` at word
size `WordRAM.wordSize 3 (eulerInputWords p)` with a quadratic time bound on every input (including
malformed inputs).
-/

namespace MetricTSP

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

/-- Word-RAM input layout `g (n, edges) = [n, edges.length, u₁, v₁, …]`. -/
def eulerInputWords (p : ℕ × List (ℕ × ℕ)) : List ℕ :=
  p.1 :: p.2.length :: edgeCells p.2

theorem length_eulerInputWords (p : ℕ × List (ℕ × ℕ)) :
    (eulerInputWords p).length = 2 + p.2.length + p.2.length := by
  simp [eulerInputWords, length_edgeCells]
  omega

/-- Entry procedure `0` of `eulerProg`. Reads `n = mem[0]` and `m = mem[1]`, validates the input,
runs iterative Hierholzer from city `0`, shortcuts the walk directly into `mem[0 .. outLen - 1]`,
and returns `outLen`. -/
wram_def eulerMain (valIdx hierIdx shortIdx : ℕ) (len) {
  n := mem[0]
  m := mem[1]
  ok := valIdx(2, n, m)
  if ok {
    usedBase := len
    stackBase := usedBase + m
    circBase := stackBase + m + 1
    seenBase := circBase + m + 1
    clen := hierIdx(2, m, usedBase, stackBase, circBase)
    outLen := shortIdx(circBase, clen, seenBase, 0)
    return outLen
  } else {
    return 0
  }
}

/-- The complete deterministic, non-recursive word-RAM program for `eulerShortcut`.
Procedure indices: `0 = eulerMain`, `1 = eulerValidate`, `2 = eulerHierholzer`,
`3 = eulerFindEdge`, `4 = eulerShortcutProc`. -/
def eulerProg : Program :=
  ⟨[eulerMain 1 2 4, eulerValidate, eulerHierholzer 3, eulerFindEdge, eulerShortcutProc]⟩

/-- Entry specification of `eulerProg` on `eulerInputWords (n, edges)`. -/
def eulerEntrySpec (w : ℕ) : Spec (ℕ × List (ℕ × ℕ)) where
  pre := fun (n, edges) args =>
    let input := eulerInputWords (n, edges)
    ⌜args = [input.length] ∧ 3 * input.length + 4 < 2 ^ w⌝ *
      $ (200 * input.length * input.length + 500 * input.length + 600 : ℤ) *
      (Assn.list 0 input * Assn.free input.length (2 ^ w - input.length))
  post := fun (n, edges) _ v =>
    ⌜v = (eulerShortcut n edges).length⌝ * Assn.list 0 (eulerShortcut n edges)

end

open WordRAM WordRAM.Sep WordRAM.Std

public theorem eulerProg_isDeterministic : eulerProg.IsDeterministic := by
  intro s hs
  simp only [eulerProg, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl <;>
    simp [eulerMain, eulerValidate, eulerHierholzer, eulerFindEdge, eulerShortcutProc,
      forRange, forUp, Stmt.NoRand]

public theorem eulerProg_isNonRecursive : eulerProg.IsNonRecursive := by
  intro i s hs j hcall
  match i with
  | 0 =>
    simp only [eulerProg, List.getElem?_cons_zero, Option.some.injEq] at hs
    subst hs
    simp [eulerMain, Stmt.Calls] at hcall
    omega
  | 1 =>
    simp only [eulerProg, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hs
    subst hs
    simp [eulerValidate, forRange, forUp, Stmt.Calls] at hcall
  | 2 =>
    simp only [eulerProg, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hs
    subst hs
    simp [eulerHierholzer, Stmt.Calls] at hcall
    omega
  | 3 =>
    simp only [eulerProg, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hs
    subst hs
    simp [eulerFindEdge, forRange, forUp, Stmt.Calls] at hcall
  | 4 =>
    simp only [eulerProg, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hs
    subst hs
    simp [eulerShortcutProc, forRange, forUp, Stmt.Calls] at hcall
  | i + 5 =>
    simp [eulerProg] at hs

private lemma free_split4 {a n1 n2 n3 n4 tot : ℕ} (h : n1 + n2 + n3 + n4 ≤ tot) :
    Assn.free a tot =
      Assn.list a (List.replicate n1 0) *
      Assn.list (a + n1) (List.replicate n2 0) *
      Assn.list (a + n1 + n2) (List.replicate n3 0) *
      Assn.list (a + n1 + n2 + n3) (List.replicate n4 0) *
      Assn.free (a + n1 + n2 + n3 + n4) (tot - (n1 + n2 + n3 + n4)) := by
  have h1 : tot = n1 + (n2 + (n3 + (n4 + (tot - (n1 + n2 + n3 + n4))))) := by omega
  conv_lhs => rw [h1]
  rw [Assn.free_add, Assn.free_add, Assn.free_add, Assn.free_add]
  simp only [Nat.add_assoc, mul_assoc]

private lemma eulerMain_meets {w : ℕ} :
    Meets w eulerProg 0 (eulerEntrySpec w) := by
  have hp : eulerProg.procs[0]? = some (eulerMain 1 2 4) := rfl
  have hval : Meets w eulerProg 1 (eulerValidateSpec w) := eulerValidate_meets rfl
  have hfe : Meets w eulerProg 3 (eulerFindEdgeSpec w) := eulerFindEdge_meets rfl
  have hhier : Meets w eulerProg 2 (eulerHierholzerSpec w) := eulerHierholzer_meets rfl hfe
  have hshort : Meets w eulerProg 4 (eulerShortcutProcSpec w) := eulerShortcutProc_meets rfl
  sep_enter ⟨n, edges⟩
  set input := eulerInputWords (n, edges) with hinput_def
  have hlen_in : input.length = 2 + edges.length + edges.length := length_eulerInputWords (n, edges)
  have hsplit_in : Assn.list 0 input =
      Assn.list 0 [n, edges.length] * Assn.list 2 (edgeCells edges) := by
    have hcat : input = [n, edges.length] ++ edgeCells edges := rfl
    conv_lhs => rw [hcat, Assn.list_append]
    rfl
  sep_apply hsplit_in
  sep_step -- n := mem[0]
  have hn_eq : n_1 = n := by simpa using hn_1
  subst n_1
  sep_step -- m := mem[1]
  have hm_eq : m = edges.length := by simpa using hm
  subst m
  have hm_w : edges.length + 1 < 2 ^ w := by omega
  have h1_w : 1 < 2 ^ w := by omega
  sep_step -- ok := valIdx(2, n, m)
  sep_step -- if ok
  · -- Valid input: `validEdges n edges = true`.
    have hvt : validEdges n edges = true := by
      cases hv : validEdges n edges
      · rw [hok, hv] at hcond; simp at hcond
      · rfl
    obtain ⟨hn_pos, hn_le, hedges_lt⟩ := (validEdges_iff n edges).mp hvt
    have hedges_w : ∀ x ∈ edges, x.1 + 1 < 2 ^ w ∧ x.2 + 1 < 2 ^ w := by
      intro x hx
      have := hedges_lt x hx
      omega
    have hfree_le : edges.length + (edges.length + 1) + (edges.length + 1) + n ≤
        2 ^ w - input.length := by omega
    have hfs := free_split4 (a := input.length) hfree_le
    sep_apply hfs
    sep_step -- usedBase := len
    sep_step -- stackBase := usedBase + m
    sep_step -- circBase := stackBase + m + 1
    sep_step -- seenBase := circBase + m + 1
    sep_step -- clen := hierIdx(...)
    set walk := hierholzerLoop edges (2 * edges.length + 1)
      (List.replicate edges.length false) [0] [] with hwalk_def
    have hwalk_eq : walk = eulerWalk n edges := by
      unfold eulerWalk; simp [hvt, hwalk_def]
    have hwalk_len : walk.length ≤ input.length := by
      rw [hwalk_eq]
      exact (eulerWalk_length_le n edges).trans (by omega)
    have hwalk_lt : ∀ x ∈ walk, x < n := by
      intro x hx
      rw [hwalk_eq] at hx
      exact eulerWalk_lt n edges hx
    have hrecomb : Assn.list 0 [n, edges.length] * Assn.list 2 (edgeCells edges) =
        Assn.list 0 input := hsplit_in.symm
    sep_apply hrecomb
    sep_step from (n, walk, input) -- outLen := shortIdx(...)
    sep_run
    · simp [eulerShortcut, hwalk_eq]
    · -- Credit inequality: quadratic in `input.length = 2 + 2 * m`.
      have hwalk_le : ((eulerWalk n edges).length : ℤ) ≤ (input.length : ℤ) := by
        rw [← hwalk_eq]; exact_mod_cast hwalk_len
      have hedg_le : (edges.length : ℤ) ≤ (input.length : ℤ) := by omega
      have hsq : (60 * (edges.length : ℤ) + 100) * (2 * (edges.length : ℤ) + 1) ≤
          200 * (input.length : ℤ) * (input.length : ℤ) + 300 * (input.length : ℤ) + 100 := by
        have : (2 * edges.length : ℤ) ≤ (input.length : ℤ) := by omega
        nlinarith
      linarith
    · simp [houtLen, eulerShortcut, hwalk_eq]
  · -- Invalid input: `validEdges n edges = false`, output is `[]`.
    have hvf : validEdges n edges = false := by
      cases hv : validEdges n edges
      · rfl
      · rw [hok, hv] at hcond; simp at hcond
    have hsc_nil : eulerShortcut n edges = [] := by
      simp [eulerShortcut, eulerWalk, hvf, shortcut, firstVisitsAux]
    have hdrop : Assn.list 0 [n, edges.length] ≤ Assn.list 0 [] * Assn.gc := by
      simpa [Assn.list_nil] using (Assn.noDebt_list 0 [n, edges.length]).le_gc
    sep_apply hdrop
    sep_run

private theorem runsTo_of_meets_eulerEntry {w : ℕ} {p : ℕ × List (ℕ × ℕ)}
    (hp : Meets w eulerProg 0 (eulerEntrySpec w))
    (hfit : 3 * (eulerInputWords p).length + 4 < 2 ^ w)
    (hwords : ∀ x ∈ eulerInputWords p, x < 2 ^ w) (ω : ℕ → Bool) :
    ∃ cost, RunsTo w eulerProg (eulerInputWords p) ω (eulerShortcut p.1 p.2) cost ∧
      cost ≤ 200 * (eulerInputWords p).length * (eulerInputWords p).length +
        500 * (eulerInputWords p).length + 602 := by
  obtain ⟨body, hproc, ht⟩ := hp
  set input := eulerInputWords p
  have hlen : input.length < 2 ^ w := by omega
  have hlist : ListAt (initMem input) 0 (input ++ List.replicate (2 ^ w - input.length) 0) :=
    listAt_append.mpr ⟨listAt_initMem input,
      (zeroFrom_initMem input).listAt_replicate (by omega)⟩
  obtain ⟨h, hl, hin, hok⟩ := Assn.exists_list_of_listAt (w := w) hlist (by simp; omega)
  rw [Assn.list_append, zero_add] at hl
  have hmem : ∀ a, initMem input a < 2 ^ w := by
    intro a
    simp only [initMem]
    rcases Nat.lt_or_ge a input.length with ha | ha
    · rw [List.getD_eq_getElem _ _ ha]; exact hwords _ (List.getElem_mem ha)
    · rw [List.getD_eq_default _ _ ha]; exact Nat.two_pow_pos w
  set T : ℕ := 200 * input.length * input.length + 500 * input.length + 600
  have hpre : (⌜argRegs [input.length] = argRegs [input.length]⌝ *
      (eulerEntrySpec w).pre p [input.length]) h (T : ℤ) :=
    Assn.pure_mul_apply.mpr ⟨rfl,
      Assn.pure_credits_apply.mpr ⟨⟨rfl, hfit⟩, by
        have hsub : (T : ℤ) - (200 * (input.length : ℤ) * (input.length : ℤ) +
            500 * (input.length : ℤ) + 600) = 0 := by simp [T]
        simpa [hsub, Assn.free, input] using hl⟩⟩
  obtain ⟨o, st', k, h', hrun, ⟨c', hq⟩, hin', -, -, -, hk⟩ :=
    (ht p [input.length]).runs
      (fun _ _ => (Assn.noDebt_pure _).mul (Assn.noDebt_list _ _))
      (st := startState [input.length] (initMem input) 0) hpre hin hok
      (wordsOk_startState (by simpa using hlen) hmem) ω
  obtain ⟨h₁, h₂, c₁, c₂, hd, rfl, -, hpost, -⟩ := hq
  obtain ⟨hv, hlo⟩ := Assn.pure_mul_apply.mp hpost
  have hat : ListAt st'.mem 0 (eulerShortcut p.1 p.2) :=
    Assn.listAt_of_list hlo ((Heap.in_union hd).mp hin').1
  refine ⟨argsSize [.const input.length] + k + 1, ?_, ?_⟩
  · refine runsTo_iff_exists_runs.mpr ⟨.normal,
      { st' with regs := Function.update (fun _ => 0) 0 o.value },
      runs_call_iff.mpr ⟨[input.length], body, o, st', k, by simp [evalArgs, Expr.eval, hlen],
        hproc, hrun, rfl, rfl, rfl⟩, ?_⟩
    simp only [Function.update_self]
    refine List.ext_getElem (by simp [hv]) fun i hi _ => ?_
    simp only [List.getElem_map, List.getElem_range]
    simpa using hat i (by simp at hi; omega)
  · simp only [argsSize, Expr.size, T] at hk ⊢
    omega

/-- **Word-RAM run theorem for `eulerProg`.**
On every input `p = (n, edges)` (including malformed graphs), `eulerProg` runs at word size
`WordRAM.wordSize 3 (eulerInputWords p)` from `eulerInputWords p` to `eulerShortcut p.1 p.2`
within `200 * len² + 500 * len + 602` steps, where `len = (eulerInputWords p).length = 2 + 2 * edges.length`. -/
public theorem eulerProg_runsTo (p : ℕ × List (ℕ × ℕ)) (ω : ℕ → Bool) :
    ∃ cost, RunsTo (wordSize 3 (eulerInputWords p)) eulerProg (eulerInputWords p) ω
      (eulerShortcut p.1 p.2) cost ∧
      cost ≤ 200 * (eulerInputWords p).length * (eulerInputWords p).length +
        500 * (eulerInputWords p).length + 602 := by
  have hpow := pow_lt_two_pow_wordSize (c := 3) (by omega) (eulerInputWords p)
  have hfit : 3 * (eulerInputWords p).length + 4 < 2 ^ wordSize 3 (eulerInputWords p) := by
    have hle : (eulerInputWords p).length + 2 ≤
        (eulerInputWords p).length + (eulerInputWords p).foldr max 0 + 2 := by omega
    have hcube : ((eulerInputWords p).length + 2) ^ 3 ≤
        ((eulerInputWords p).length + (eulerInputWords p).foldr max 0 + 2) ^ 3 :=
      Nat.pow_le_pow_left hle 3
    have hlin : 3 * (eulerInputWords p).length + 4 ≤ ((eulerInputWords p).length + 2) ^ 3 := by
      have : ((eulerInputWords p).length + 2) ^ 3 =
          (eulerInputWords p).length ^ 3 + 6 * (eulerInputWords p).length ^ 2 +
            12 * (eulerInputWords p).length + 8 := by ring
      omega
    omega
  exact runsTo_of_meets_eulerEntry eulerMain_meets hfit
    (fun _ hx => lt_two_pow_wordSize_of_mem (by omega) hx) ω

end MetricTSP
