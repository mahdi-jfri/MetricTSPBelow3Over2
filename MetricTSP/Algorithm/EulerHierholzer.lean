module

public import MetricTSP.Algorithm.EulerFindEdge

/-!
# Word-RAM iterative Hierholzer loop

This file defines the word-RAM procedure `eulerHierholzer (findIdx) (e, m, ub, sb, cb)` that runs
iterative Hierholzer's algorithm from city `0` using `eulerFindEdge` at procedure index `findIdx`,
writing the resulting Euler walk into memory at `cb` and returning its length. It proves
`eulerHierholzer_meets` with time bound `(60 * m + 100) * (2 * m + 1) + 60`.
-/

@[expose] public section

namespace MetricTSP

open WordRAM WordRAM.Sep WordRAM.Std

/-- Run iterative Hierholzer's algorithm from city `0` using `findIdx` (`eulerFindEdge`).
Writes the output walk into `cb[0 .. clen - 1]` and returns `clen`. -/
wram_def eulerHierholzer (findIdx : ℕ) (e, m, ub, sb, cb) {
  mem[sb] := 0
  sp := 1
  clen := 0
  v := 0
  res := 0
  while sp {
    v := mem[sb + (sp - 1)]
    res := findIdx(e, m, ub, v)
    if res {
      mem[sb + sp] := res - 1
      sp := sp + 1
    } else {
      sp := sp - 1
      mem[cb + clen] := v
      clen := clen + 1
    }
  }
  return clen
}

/-- Specification of `eulerHierholzer`: given `edgeCells edges` at `e` and zeroed work buffers
`ub` (length `m`), `sb` (length `m + 1`), and `cb` (length `m + 1`), writes
`hierholzerLoop edges (2 * m + 1) (List.replicate m false) [0] []` at `cb` and returns its
length. -/
def eulerHierholzerSpec (w : ℕ) : Spec (List (ℕ × ℕ)) where
  pre edges args := ⨆ (e : ℕ) (ub : ℕ) (sb : ℕ) (cb : ℕ),
    ⌜args = [e, edges.length, ub, sb, cb] ∧
      (∀ x ∈ edges, x.1 + 1 < 2 ^ w ∧ x.2 + 1 < 2 ^ w) ∧
      edges.length + 1 < 2 ^ w ∧ 1 < 2 ^ w⌝ *
      Assn.list e (edgeCells edges) *
      Assn.list ub (List.replicate edges.length 0) *
      Assn.list sb (List.replicate (edges.length + 1) 0) *
      Assn.list cb (List.replicate (edges.length + 1) 0) *
      $ ((60 * edges.length + 100) * (2 * edges.length + 1) + 60)
  post edges args r := ⨆ (e : ℕ) (ub : ℕ) (sb : ℕ) (cb : ℕ),
    ⌜args = [e, edges.length, ub, sb, cb] ∧
      r = (hierholzerLoop edges (2 * edges.length + 1)
        (List.replicate edges.length false) [0] []).length⌝ *
      Assn.list e (edgeCells edges) *
      Assn.list cb (hierholzerLoop edges (2 * edges.length + 1)
        (List.replicate edges.length false) [0] [])

private lemma take_set_append {xs l : List ℕ} {k x : ℕ} (hk : k < xs.length)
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

private lemma getElem_of_take_eq_reverse_cons {xs s : List ℕ} {v : ℕ}
    (hlen : s.length < xs.length)
    (htake : xs.take (s.length + 1) = (v :: s).reverse) :
    xs[s.length]'hlen = v := by
  have hq := congrArg (fun l : List ℕ => l[s.length]?) htake
  rw [List.getElem?_take_of_lt (by omega), List.getElem?_eq_getElem hlen,
    List.reverse_cons, List.getElem?_append_right (by simp)] at hq
  simp only [List.length_reverse, Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at hq
  exact hq

private lemma take_of_take_eq_reverse_cons {xs s : List ℕ} {v : ℕ}
    (htake : xs.take (s.length + 1) = (v :: s).reverse) :
    xs.take s.length = s.reverse := by
  have h := congrArg (List.take s.length) htake
  rw [List.take_take, Nat.min_eq_left (Nat.le_succ _), List.reverse_cons,
    List.take_append_of_le_length (by rw [List.length_reverse])] at h
  have hrev : s.reverse.take s.length = s.reverse :=
    List.take_of_length_le (by rw [List.length_reverse])
  rw [hrev] at h
  exact h

private lemma hierholzerLoop_succ_cons (edges : List (ℕ × ℕ)) (k : ℕ) (used : List Bool)
    (v : ℕ) (s revCircuit : List ℕ) :
    hierholzerLoop edges (k + 1) used (v :: s) revCircuit =
      match findUnusedEdge edges used v with
      | some (i, u) => hierholzerLoop edges k (used.set i true) (u :: v :: s) revCircuit
      | none => hierholzerLoop edges k used s (v :: revCircuit) := rfl

theorem eulerHierholzer_meets {w : ℕ} {p : Program} {f findIdx : ℕ}
    (hp : p.procs[f]? = some (eulerHierholzer findIdx))
    (hfind : Meets w p findIdx (eulerFindEdgeSpec w)) :
    Meets w p f (eulerHierholzerSpec w) := by
  sep_enter edges
  set target := hierholzerLoop edges (2 * edges.length + 1)
    (List.replicate edges.length false) [0] [] with htarget_def
  have hrep_bool : List.replicate edges.length 0 =
      (List.replicate edges.length false).map Bool.toNat := by
    simp
  have hrep_rw : Assn.list ub (List.replicate edges.length 0) =
      Assn.list ub ((List.replicate edges.length false).map Bool.toNat) := by
    rw [hrep_bool]
  sep_apply hrep_rw
  sep_run
  -- Enter the `while sp` loop with flat tuple state.
  sep_while
    (fun (st : List Bool × List ℕ × List ℕ × List ℕ × List ℕ × ℕ × ℕ) =>
      let ⟨used, stack, revCircuit, stackBuf, circBuf, vTmp, resTmp⟩ := st
      (⟨[e, edges.length, ub, sb, cb, stack.length, revCircuit.length, vTmp, resTmp],
        used.length = edges.length ∧
          stackBuf.length = edges.length + 1 ∧
          circBuf.length = edges.length + 1 ∧
          used.count false + stack.length + revCircuit.length = edges.length + 1 ∧
          stackBuf.take stack.length = stack.reverse ∧
          circBuf.take revCircuit.length = revCircuit.reverse ∧
          hierholzerLoop edges (2 * used.count false + stack.length) used stack revCircuit = target,
        (60 * edges.length + 100) * (2 * used.count false + stack.length) + 20,
        [Assn.list e (edgeCells edges),
         Assn.list ub (used.map Bool.toNat),
         Assn.list sb stackBuf,
         Assn.list cb circBuf]⟩ : SInv))
    (fun st => 2 * st.1.count false + st.2.1.length)
    from (List.replicate edges.length false, [0], [],
      (List.replicate (edges.length + 1) 0).set 0 0,
      List.replicate (edges.length + 1) 0, 0, 0)
    with ⟨used, stack, revCircuit, stackBuf, circBuf, vTmp, resTmp⟩
  · -- Loop body: `stack.length ≠ 0`, so `stack = v_cur :: s`.
    cases stack with
    | nil => simp at hcond
    | cons vCur s =>
      have hlen_s : s.length < stackBuf.length := by
        simp only [List.length_cons] at hinv_3; omega
      have hv_eq : stackBuf[s.length]'hlen_s = vCur :=
        getElem_of_take_eq_reverse_cons hlen_s (by simpa using hinv_4)
      have hsp_sub : (vCur :: s).length - 1 = s.length := by simp
      sep_step
      sep_step
      sep_step
      · -- `res ≠ 0`: found unused edge `(i, u)`
        cases hfe : findUnusedEdge edges used v with
        | none =>
          simp [findEdgeRes, hfe] at hcond_1
        | some iu =>
          rcases iu with ⟨i, u⟩
          have hv_cur : v = vCur := by
            rw [hv]
            convert hv_eq using 1
          subst hv_cur
          obtain ⟨hi_e, hi_u, hfl, hdir⟩ := findUnusedEdge_some hfe
          have hcnt := count_false_set_true hi_u hfl
          have hres_eq : findEdgeRes edges used v = u + 1 := by simp [findEdgeRes, hfe]
          have hused_eq : findEdgeUsed edges used v = used.set i true := by
            simp [findEdgeUsed, hfe]
          have hsp_lt : (v :: s).length < stackBuf.length := by
            have : 1 ≤ used.count false := by omega
            simp only [List.length_cons] at hinv_3 ⊢
            omega
          have hu_bd : u < 2 ^ w := by
            have hmem := h (edges[i]'hi_e) (List.getElem_mem hi_e)
            rcases hdir with ⟨_, h2⟩ | ⟨_, _, h1⟩
            · rw [← h2]; omega
            · rw [← h1]; omega
          have hsp_w : (v :: s).length + 1 < 2 ^ w := by omega
          sep_run
          sep_exists (used.set i true, u :: v :: s, revCircuit,
            stackBuf.set (v :: s).length u, circBuf, v, u + 1)
          · simp [hused_eq]
          · have hμ : (2 * ((used.set i true).count false : ℤ) + ((s.length : ℤ) + 1 + 1)) + 1 =
                2 * (used.count false : ℤ) + ((s.length : ℤ) + 1) := by
              omega
            have hmul : (60 * (edges.length : ℤ) + 100) *
                  (2 * (used.count false : ℤ) + ((s.length : ℤ) + 1)) =
                (60 * (edges.length : ℤ) + 100) *
                  (2 * ((used.set i true).count false : ℤ) + ((s.length : ℤ) + 1 + 1)) +
                (60 * (edges.length : ℤ) + 100) := by
              rw [← hμ]; ring
            push_cast
            rw [hmul]
            omega
          · have htk := take_set_append hsp_lt (x := u) hinv_4
            simpa [List.reverse_cons] using htk
          · rw [← hinv_6]
            have hfuel_eq : 2 * used.count false + (v :: s).length =
                (2 * (used.set i true).count false + (u :: v :: s).length) + 1 := by
              simp only [List.length_cons]; omega
            rw [hfuel_eq, hierholzerLoop_succ_cons, hfe]; rfl
      · -- `res = 0`: no unused edge incident to `v`, pop `v` and append to `circBuf`
        cases hfe : findUnusedEdge edges used v with
        | some iu =>
          rcases iu with ⟨i, u⟩
          simp [findEdgeRes, hfe] at hcond_1
        | none =>
          have hv_cur : v = vCur := by
            rw [hv]
            convert hv_eq using 1
          subst hv_cur
          have hused_eq : findEdgeUsed edges used v = used := by simp [findEdgeUsed, hfe]
          have hclen_lt : revCircuit.length < circBuf.length := by
            simp only [List.length_cons] at hinv_3
            omega
          have hclen_w : revCircuit.length + 1 < 2 ^ w := by omega
          sep_run
          sep_exists (used, s, v :: revCircuit, stackBuf,
            circBuf.set revCircuit.length v, v, 0)
          · simp [hused_eq]
          · exact take_of_take_eq_reverse_cons (by simpa using hinv_4)
          · have htk := take_set_append hclen_lt (x := v) hinv_5
            simpa [List.reverse_cons] using htk
          · rw [← hinv_6]
            have hfuel_eq : 2 * used.count false + (v :: s).length =
                (2 * used.count false + s.length) + 1 := by
              simp only [List.length_cons]; omega
            rw [hfuel_eq, hierholzerLoop_succ_cons, hfe]
  · -- Loop exit: `stack.length = 0`, so `stack = []`.
    have hst_nil : stack = [] := List.eq_nil_of_length_eq_zero hcond
    subst hst_nil
    have hrc_eq : revCircuit.reverse = target := by
      rw [← hinv_6]
      cases h : 2 * used.count false + ([] : List ℕ).length <;> rfl
    have htake_eq : circBuf.take revCircuit.length = target := by
      rw [hinv_5, hrc_eq]
    have hclen_eq : revCircuit.length = target.length := by
      rw [← hrc_eq, List.length_reverse]
    have hsplit : Assn.list cb circBuf =
        Assn.list cb target * Assn.list (cb + target.length) (circBuf.drop target.length) := by
      have hcat : circBuf = target ++ circBuf.drop target.length := by
        rw [← hclen_eq, ← htake_eq, List.take_append_drop]
      conv_lhs => rw [hcat, Assn.list_append]
    sep_apply hsplit
    sep_run
  · -- Entry credit inequality
    simp; wr_omega

end MetricTSP
