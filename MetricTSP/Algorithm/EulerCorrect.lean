module

public import MetricTSP.Algorithm.Euler
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Tactic.Linarith

/-!
# Correctness of `eulerWalk` and `eulerShortcut` (Section 1, first footnote)

This file proves the mathematical correctness of the iterative Hierholzer algorithm `eulerWalk`
and its shortcutted tour `eulerShortcut` defined in `MetricTSP/Algorithm/Euler.lean`
(see `README.md`, "Readings of the paper"):

* `eulerWalk_spec`: for `2 ≤ n` and a list `edges` representing an undirected loopless multiset
  `M : Multiset (Sym2 (Fin n))` in which every vertex has even degree and whose underlying graph is
  connected on all `n` cities, `eulerWalkFin n edges` is a closed Euler walk of `M`
  (`IsEulerWalk M (eulerWalkFin n edges)`).
* `eulerWalkFin_head?`: under the same hypotheses, `eulerWalkFin n edges` starts at city `0`.
* `eulerShortcut_tourCost_le`: the program-facing form for Algorithm 1 — for `2 ≤ n`, metric
  costs `c`, a spanning tree `T` of a loopless graph `E`, a perfect matching `M` on
  `oddVertices T`, and any list `edges` whose edge multiset equals `T.val + M.val`,
  `eulerShortcut n edges` is a valid tour (`IsTour n`) of cost at most
  `(∑ e ∈ T, symCost c e) + ∑ e ∈ M, symCost c e`.
-/

namespace MetricTSP

open Finset

/-! ## Walk-edge reversal and degree parity -/

section WalkHelpers

variable {V : Type*}

private lemma walkEdges_append_pair :
    ∀ (l : List V) (b a : V), walkEdges (l ++ [b, a]) = walkEdges (l ++ [b]) ++ [s(b, a)]
  | [], _, _ => rfl
  | [_], _, _ => rfl
  | x :: y :: rest, b, a => by
    simp only [List.cons_append, walkEdges_cons_cons]
    have h := walkEdges_append_pair (y :: rest) b a
    simpa [List.cons_append] using h

private lemma walkEdges_reverse : ∀ l : List V, walkEdges l.reverse = (walkEdges l).reverse
  | [] => rfl
  | [_] => rfl
  | a :: b :: rest => by
    have h1 : (a :: b :: rest).reverse = rest.reverse ++ [b, a] := by simp [List.append_assoc]
    have h2 : (b :: rest).reverse = rest.reverse ++ [b] := by simp
    rw [h1, walkEdges_append_pair, ← h2, walkEdges_reverse (b :: rest), walkEdges_cons_cons,
      List.reverse_cons, Sym2.eq_swap]

private lemma mdeg_cons [DecidableEq V] (e : Sym2 V) (M : Multiset (Sym2 V)) (z : V) :
    mdeg (e ::ₘ M) z = (if z ∈ e then 1 else 0) + mdeg M z := by
  unfold mdeg
  rw [Multiset.filter_cons]
  split_ifs <;> simp [Nat.add_comm]

private lemma mdeg_walkEdges_mod_two [DecidableEq V] :
    ∀ (l : List V) {x y : V}, l.head? = some x → l.getLast? = some y →
      (∀ e ∈ walkEdges l, ¬ e.IsDiag) →
      ∀ z : V, mdeg (walkEdges l : Multiset (Sym2 V)) z % 2 =
        ((if z = x then 1 else 0) + (if z = y then 1 else 0)) % 2
  | [], _, _, hhead, _, _, _ => by simp at hhead
  | [a], x, y, hhead, hlast, _, z => by
    simp only [List.head?_cons, Option.some.injEq, List.getLast?_singleton] at hhead hlast
    subst hhead; subst hlast
    simp only [walkEdges_singleton, Multiset.coe_nil, mdeg, Multiset.filter_zero,
      Multiset.card_zero, Nat.zero_mod]
    split_ifs <;> omega
  | a :: b :: rest, x, y, hhead, hlast, hdiag, z => by
    simp only [List.head?_cons, Option.some.injEq] at hhead
    subst hhead
    have hlast' : (b :: rest).getLast? = some y := by
      simpa [List.getLast?_cons_cons] using hlast
    have hne : a ≠ b := by
      have h := hdiag s(a, b) (by simp)
      exact Sym2.mk_isDiag_iff.not.mp h
    have ih := mdeg_walkEdges_mod_two (b :: rest) rfl hlast'
      (fun e he => hdiag e (List.mem_cons_of_mem _ he)) z
    rw [walkEdges_cons_cons, ← Multiset.cons_coe, mdeg_cons]
    have hmem : (if z ∈ s(a, b) then 1 else 0) =
        (if z = a then 1 else 0) + (if z = b then 1 else 0) := by
      simp only [Sym2.mem_iff]
      by_cases hza : z = a <;> by_cases hzb : z = b
      · exfalso; exact hne (hza.symm.trans hzb)
      · simp [hza, hne]
      · simp [hzb, hne.symm]
      · simp [hza, hzb]
    rw [hmem]
    omega

private lemma mdeg_eq_zero_iff [DecidableEq V] (M : Multiset (Sym2 V)) (v : V) :
    mdeg M v = 0 ↔ ∀ e ∈ M, v ∉ e := by
  unfold mdeg
  rw [Multiset.card_eq_zero, Multiset.filter_eq_nil]

private lemma mdeg_le_of_le [DecidableEq V] {M N : Multiset (Sym2 V)} (h : M ≤ N) (v : V) :
    mdeg M v ≤ mdeg N v :=
  Multiset.card_le_card (Multiset.filter_le_filter _ h)

end WalkHelpers

/-! ## Splitting `edges` into used and remaining multisets -/

section EdgeSplit

private def usedEdges {n : ℕ} (edgesFin : List (Fin n × Fin n)) (used : List Bool) :
    Multiset (Sym2 (Fin n)) :=
  ((edgesFin.zip used).filterMap fun p => if p.2 then some s(p.1.1, p.1.2) else none :
    List (Sym2 (Fin n)))

private def remEdges {n : ℕ} (edgesFin : List (Fin n × Fin n)) (used : List Bool) :
    Multiset (Sym2 (Fin n)) :=
  ((edgesFin.zip used).filterMap fun p => if p.2 then none else some s(p.1.1, p.1.2) :
    List (Sym2 (Fin n)))

private lemma usedEdges_add_remEdges {n : ℕ} :
    ∀ (es : List (Fin n × Fin n)) (us : List Bool), us.length = es.length →
      usedEdges es us + remEdges es us = (es.map fun e => s(e.1, e.2) : Multiset (Sym2 (Fin n)))
  | [], [], _ => rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | (a, b) :: es, flag :: us, h => by
    have hlen : us.length = es.length := by simpa using h
    have ih := usedEdges_add_remEdges es us hlen
    unfold usedEdges remEdges at ih ⊢
    cases flag with
    | false =>
      simp only [List.zip_cons_cons, List.filterMap_cons, Bool.false_eq_true, ↓reduceIte,
        List.map_cons]
      rw [← Multiset.cons_coe, Multiset.add_cons, ih, ← Multiset.cons_coe]
    | true =>
      simp only [List.zip_cons_cons, List.filterMap_cons, ↓reduceIte, List.map_cons]
      rw [← Multiset.cons_coe, Multiset.cons_add, ih, ← Multiset.cons_coe]

private lemma usedEdges_replicate_false {n : ℕ} :
    ∀ (es : List (Fin n × Fin n)), usedEdges es (List.replicate es.length false) = 0
  | [] => rfl
  | _ :: es => by
    simp only [usedEdges, List.length_cons, List.replicate_succ, List.zip_cons_cons,
      List.filterMap_cons, Bool.false_eq_true, ↓reduceIte]
    exact usedEdges_replicate_false es

private lemma usedEdges_set_true {n : ℕ} :
    ∀ (es : List (Fin n × Fin n)) (us : List Bool) (i : ℕ) (he : i < es.length)
      (hu : i < us.length), us[i]'hu = false →
      usedEdges es (us.set i true) = s((es[i]'he).1, (es[i]'he).2) ::ₘ usedEdges es us ∧
      remEdges es us = s((es[i]'he).1, (es[i]'he).2) ::ₘ remEdges es (us.set i true)
  | [], _, _, he, _, _ => by simp at he
  | _, [], _, _, hu, _ => by simp at hu
  | (a, b) :: es, flag :: us, 0, _, _, hfl => by
    simp only [List.getElem_cons_zero] at hfl
    subst hfl
    simp only [usedEdges, remEdges, List.set_cons_zero, List.zip_cons_cons, List.filterMap_cons,
      Bool.false_eq_true, ↓reduceIte, List.getElem_cons_zero]
    exact ⟨rfl, rfl⟩
  | (a, b) :: es, flag :: us, i + 1, he, hu, hfl => by
    have he' : i < es.length := by simpa using he
    have hu' : i < us.length := by simpa using hu
    have hfl' : us[i]'hu' = false := by simpa using hfl
    obtain ⟨h1, h2⟩ := usedEdges_set_true es us i he' hu' hfl'
    unfold usedEdges at h1 ⊢
    unfold remEdges at h2 ⊢
    cases flag with
    | false =>
      simp only [List.set_cons_succ, List.zip_cons_cons, List.filterMap_cons, Bool.false_eq_true,
        ↓reduceIte, List.getElem_cons_succ]
      refine ⟨h1, ?_⟩
      rw [← Multiset.cons_coe, ← Multiset.cons_coe, h2, Multiset.cons_swap]
    | true =>
      simp only [List.set_cons_succ, List.zip_cons_cons, List.filterMap_cons, ↓reduceIte,
        List.getElem_cons_succ]
      refine ⟨?_, h2⟩
      rw [← Multiset.cons_coe, ← Multiset.cons_coe, h1, Multiset.cons_swap]

private lemma findUnusedEdgeAux_none_forall (v : ℕ) :
    ∀ (k : ℕ) (es : List (ℕ × ℕ)) (us : List Bool),
      findUnusedEdgeAux v k es us = none →
      ∀ (i : ℕ) (he : i < es.length) (hu : i < us.length),
        us[i]'hu = true ∨ ((es[i]'he).1 ≠ v ∧ (es[i]'he).2 ≠ v)
  | _, [], _, _, _, he, _ => by simp at he
  | _, _, [], _, _, _, hu => by simp at hu
  | k, (a, b) :: es, flag :: us, h, 0, _, _ => by
    unfold findUnusedEdgeAux at h
    by_cases h1 : (!flag && a == v) = true
    · simp only [h1, ↓reduceIte] at h; cases h
    · have h1f : (!flag && a == v) = false := Bool.eq_false_iff.mpr h1
      simp only [h1f, Bool.false_eq_true, ↓reduceIte] at h
      by_cases h2 : (!flag && b == v) = true
      · simp only [h2, ↓reduceIte] at h; cases h
      · simp only [List.getElem_cons_zero]
        cases flag with
        | true => exact Or.inl rfl
        | false =>
          simp only [Bool.not_false, Bool.true_and, beq_iff_eq] at h1 h2
          exact Or.inr ⟨h1, h2⟩
  | k, (a, b) :: es, flag :: us, h, i + 1, he, hu => by
    unfold findUnusedEdgeAux at h
    by_cases h1 : (!flag && a == v) = true
    · simp only [h1, ↓reduceIte] at h; cases h
    · have h1f : (!flag && a == v) = false := Bool.eq_false_iff.mpr h1
      simp only [h1f, Bool.false_eq_true, ↓reduceIte] at h
      by_cases h2 : (!flag && b == v) = true
      · simp only [h2, ↓reduceIte] at h; cases h
      · have h2f : (!flag && b == v) = false := Bool.eq_false_iff.mpr h2
        simp only [h2f, Bool.false_eq_true, ↓reduceIte] at h
        exact findUnusedEdgeAux_none_forall v (k + 1) es us h i (by simpa using he) (by simpa using hu)

private lemma mdeg_remEdges_eq_zero_of_findUnusedEdge_none {n : ℕ}
    {edges : List (ℕ × ℕ)} {edgesFin : List (Fin n × Fin n)}
    (hlen : edgesFin.length = edges.length)
    (hval : ∀ (i : ℕ) (hi : i < edges.length),
      (edgesFin[i]'(by omega)).1.val = (edges[i]'hi).1 ∧
      (edgesFin[i]'(by omega)).2.val = (edges[i]'hi).2)
    {used : List Bool} (hulen : used.length = edges.length) {v : Fin n}
    (hnone : findUnusedEdge edges used v.val = none) :
    mdeg (remEdges edgesFin used) v = 0 := by
  rw [mdeg_eq_zero_iff]
  intro e he hve
  unfold remEdges at he
  rw [Multiset.mem_coe, List.mem_filterMap] at he
  obtain ⟨⟨⟨a, b⟩, flag⟩, hmem_zip, hsome⟩ := he
  cases flag with
  | true => simp at hsome
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hsome
    subst hsome
    obtain ⟨i, hi, hget⟩ := List.getElem_of_mem hmem_zip
    have hi_e : i < edges.length := by simp at hi; omega
    have hi_u : i < used.length := by omega
    simp only [List.getElem_zip, Prod.mk.injEq] at hget
    obtain ⟨hpair, hflag⟩ := hget
    have hall := findUnusedEdgeAux_none_forall v.val 0 edges used hnone i hi_e hi_u
    rcases hall with htrue | ⟨hne1, hne2⟩
    · rw [hflag] at htrue; cases htrue
    · obtain ⟨h1, h2⟩ := hval i hi_e
      rw [hpair] at h1 h2
      rcases Sym2.mem_iff.mp hve with rfl | rfl
      · exact hne1 h1.symm
      · exact hne2 h2.symm

end EdgeSplit

/-! ## Hierholzer loop invariant and termination -/

section HierholzerProof

variable {n : ℕ}

/-- The loop invariant for iterative Hierholzer's algorithm starting at `v0`. -/
private def HierInv (edgesFin : List (Fin n × Fin n)) (v0 : Fin n)
    (used : List Bool) (stack revCircuit : List (Fin n)) : Prop :=
  used.length = edgesFin.length ∧
  ((stack = [] ∧ revCircuit ≠ [] ∧ revCircuit.head? = some v0 ∧ revCircuit.getLast? = some v0 ∧
      (walkEdges revCircuit : Multiset (Sym2 (Fin n))) = usedEdges edgesFin used ∧
      ∀ x ∈ revCircuit, mdeg (remEdges edgesFin used) x = 0) ∨
   (stack ≠ [] ∧ stack.getLast? = some v0 ∧
      ((revCircuit = [] ∧ (walkEdges stack : Multiset (Sym2 (Fin n))) = usedEdges edgesFin used) ∨
       (revCircuit ≠ [] ∧ revCircuit.getLast? = some v0 ∧
         (∃ a : Fin n,
           (walkEdges stack : Multiset (Sym2 (Fin n))) +
             (walkEdges (a :: revCircuit) : Multiset (Sym2 (Fin n))) = usedEdges edgesFin used) ∧
         ∀ x ∈ revCircuit, mdeg (remEdges edgesFin used) x = 0))))

/-- Connectivity forces every edge of `M` to be used once `stack = []`. -/
private lemma remEdges_eq_zero_of_terminated {edgesFin : List (Fin n × Fin n)} {v0 : Fin n}
    {M : Multiset (Sym2 (Fin n))}
    (hM : (edgesFin.map fun e => s(e.1, e.2) : Multiset (Sym2 (Fin n))) = M)
    (hconn : (SimpleGraph.fromEdgeSet {e : Sym2 (Fin n) | e ∈ M}).Connected)
    {used : List Bool} {revCircuit : List (Fin n)}
    (hulen : used.length = edgesFin.length)
    (hhead : revCircuit.head? = some v0)
    (hwalk : (walkEdges revCircuit : Multiset (Sym2 (Fin n))) = usedEdges edgesFin used)
    (hzero : ∀ x ∈ revCircuit, mdeg (remEdges edgesFin used) x = 0) :
    remEdges edgesFin used = 0 := by
  have hsum : usedEdges edgesFin used + remEdges edgesFin used = M := by
    rw [usedEdges_add_remEdges edgesFin used hulen, hM]
  have hv0_mem : v0 ∈ revCircuit := by
    cases revCircuit with
    | nil => simp at hhead
    | cons h t => simp at hhead; subst hhead; exact List.mem_cons_self ..
  have hstep : ∀ {a b : Fin n},
      (SimpleGraph.fromEdgeSet {e : Sym2 (Fin n) | e ∈ M}).Adj a b →
        a ∈ revCircuit → b ∈ revCircuit := by
    intro a b hadj ha
    have hab_M : s(a, b) ∈ M :=
      ((SimpleGraph.fromEdgeSet_adj (s := {e : Sym2 (Fin n) | e ∈ M})).mp hadj).1
    rw [← hsum, Multiset.mem_add] at hab_M
    rcases hab_M with hused | hrem
    · rw [← hwalk, Multiset.mem_coe] at hused
      exact mem_of_mem_walkEdges hused (Sym2.mem_mk_right a b)
    · exfalso
      exact (mdeg_eq_zero_iff _ _).mp (hzero a ha) s(a, b) hrem (Sym2.mem_mk_left a b)
  have hwalk_mem : ∀ {a z : Fin n},
      (SimpleGraph.fromEdgeSet {e : Sym2 (Fin n) | e ∈ M}).Walk a z →
        a ∈ revCircuit → z ∈ revCircuit := by
    intro a z p ha
    induction p with
    | nil => exact ha
    | @cons u w t hadj _ ih => exact ih (hstep hadj ha)
  by_contra hne
  obtain ⟨e, he⟩ := Multiset.exists_mem_of_ne_zero hne
  induction e using Sym2.ind with
  | _ x y =>
    obtain ⟨p⟩ := hconn.preconnected v0 x
    have hx_mem : x ∈ revCircuit := hwalk_mem p hv0_mem
    exact (mdeg_eq_zero_iff _ _).mp (hzero x hx_mem) s(x, y) he (Sym2.mem_mk_left x y)

private lemma hierInv_nil_finish {edgesFin : List (Fin n × Fin n)} {v0 : Fin n}
    {M : Multiset (Sym2 (Fin n))}
    (hM : (edgesFin.map fun e => s(e.1, e.2) : Multiset (Sym2 (Fin n))) = M)
    (hconn : (SimpleGraph.fromEdgeSet {e : Sym2 (Fin n) | e ∈ M}).Connected)
    {used : List Bool} {revCircuit : List (Fin n)}
    (hinv : HierInv edgesFin v0 used [] revCircuit) :
    revCircuit.reverse ≠ [] ∧
      revCircuit.reverse.head? = some v0 ∧
      revCircuit.reverse.getLast? = some v0 ∧
      (walkEdges revCircuit.reverse : Multiset (Sym2 (Fin n))) = M := by
  rcases hinv with ⟨hulen, ⟨_, hne, hhead, hlast, hwalk, hzero⟩ | ⟨habs, _⟩⟩
  · have hrem0 := remEdges_eq_zero_of_terminated hM hconn hulen hhead hwalk hzero
    have husedM : usedEdges edgesFin used = M := by
      have := usedEdges_add_remEdges edgesFin used hulen
      rw [hrem0, add_zero, hM] at this
      exact this
    refine ⟨by simpa using hne, ?_, ?_, ?_⟩
    · rw [List.head?_reverse, hlast]
    · rw [List.getLast?_reverse, hhead]
    · rw [walkEdges_reverse, Multiset.coe_reverse, hwalk, husedM]
  · exact absurd rfl habs

private lemma hierInv_push {edgesFin : List (Fin n × Fin n)} {v0 : Fin n}
    {used : List Bool} {v : Fin n} {s revCircuit : List (Fin n)}
    (hinv : HierInv edgesFin v0 used (v :: s) revCircuit)
    {i : ℕ} (he : i < edgesFin.length) (hu : i < used.length) (hfl : used[i]'hu = false)
    {u : Fin n} (hpair : s((edgesFin[i]'he).1, (edgesFin[i]'he).2) = s(v, u)) :
    HierInv edgesFin v0 (used.set i true) (u :: v :: s) revCircuit := by
  rcases hinv with ⟨hulen, ⟨habs, _⟩ | ⟨_, hst_last, hcases⟩⟩
  · cases habs
  · obtain ⟨hused_set, hrem_set⟩ := usedEdges_set_true edgesFin used i he hu hfl
    rw [hpair] at hused_set hrem_set
    have hrem_le : remEdges edgesFin (used.set i true) ≤ remEdges edgesFin used := by
      rw [hrem_set]; exact Multiset.le_cons_self _ _
    refine ⟨by simp [hulen], Or.inr ⟨List.cons_ne_nil _ _, ?_, ?_⟩⟩
    · simpa [List.getLast?_cons_cons] using hst_last
    · rcases hcases with ⟨rfl, hwalk⟩ | ⟨hrc_ne, hrc_last, ⟨a, hwalk⟩, hzero⟩
      · left
        refine ⟨rfl, ?_⟩
        rw [walkEdges_cons_cons, ← Multiset.cons_coe, hwalk, hused_set, Sym2.eq_swap]
      · right
        refine ⟨hrc_ne, hrc_last, ⟨a, ?_⟩, ?_⟩
        · rw [walkEdges_cons_cons, ← Multiset.cons_coe, Multiset.cons_add, hwalk, hused_set,
            Sym2.eq_swap]
        · intro x hx
          exact Nat.eq_zero_of_le_zero ((mdeg_le_of_le hrem_le x).trans_eq (hzero x hx))

private lemma hierInv_pop {edgesFin : List (Fin n × Fin n)} {v0 : Fin n}
    {M : Multiset (Sym2 (Fin n))}
    (hM : (edgesFin.map fun e => s(e.1, e.2) : Multiset (Sym2 (Fin n))) = M)
    (hloopless : ∀ e ∈ M, ¬ e.IsDiag)
    (heven : ∀ x : Fin n, Even (mdeg M x))
    {used : List Bool} {v : Fin n} {s revCircuit : List (Fin n)}
    (hinv : HierInv edgesFin v0 used (v :: s) revCircuit)
    (hdeg0 : mdeg (remEdges edgesFin used) v = 0) :
    HierInv edgesFin v0 used s (v :: revCircuit) := by
  rcases hinv with ⟨hulen, ⟨habs, _⟩ | ⟨_, hst_last, hcases⟩⟩
  · cases habs
  · have hsum : usedEdges edgesFin used + remEdges edgesFin used = M := by
      rw [usedEdges_add_remEdges edgesFin used hulen, hM]
    have hused_even : mdeg (usedEdges edgesFin used) v % 2 = 0 := by
      have hm := mdeg_add (usedEdges edgesFin used) (remEdges edgesFin used) v
      rw [hsum, hdeg0, add_zero] at hm
      rcases heven v with ⟨k, hk⟩
      omega
    have hused_loopless : ∀ e ∈ usedEdges edgesFin used, ¬ e.IsDiag := by
      intro e he
      exact hloopless e (by rw [← hsum]; exact Multiset.mem_add.mpr (Or.inl he))
    rcases hcases with ⟨rfl, hwalk⟩ | ⟨hrc_ne, hrc_last, ⟨a, hwalk⟩, hzero⟩
    · -- `revCircuit = []`: parity forces `v = v0`.
      have hmod := mdeg_walkEdges_mod_two (v :: s) rfl hst_last
        (fun e he => hused_loopless e (by rw [← hwalk]; exact Multiset.mem_coe.mpr he)) v
      rw [hwalk, hused_even] at hmod
      have hv_eq : v = v0 := by
        by_contra hne
        simp only [↓reduceIte, hne] at hmod
        omega
      cases s with
      | nil =>
        refine ⟨hulen, Or.inl ⟨rfl, List.cons_ne_nil _ _, ?_, ?_, ?_, ?_⟩⟩
        · simp [hv_eq]
        · simp [hv_eq]
        · exact hwalk
        · intro x hx
          simp only [List.mem_singleton] at hx
          subst hx; exact hdeg0
      | cons w s' =>
        have hw_last : (w :: s').getLast? = some v0 := by
          simpa [List.getLast?_cons_cons] using hst_last
        refine ⟨hulen, Or.inr ⟨List.cons_ne_nil _ _, hw_last, Or.inr
          ⟨List.cons_ne_nil _ _, by simp [hv_eq], ⟨w, ?_⟩, ?_⟩⟩⟩
        · rw [walkEdges_cons_cons, walkEdges_singleton, Multiset.coe_singleton,
            ← hwalk, walkEdges_cons_cons, ← Multiset.cons_coe, Sym2.eq_swap, add_comm,
            Multiset.singleton_add]
        · intro x hx
          simp only [List.mem_singleton] at hx
          subst hx; exact hdeg0
    · -- `revCircuit ≠ []` with anchor `a`: parity forces `v = a`.
      have hmod_st := mdeg_walkEdges_mod_two (v :: s) rfl hst_last
        (fun e he => hused_loopless e (by
          rw [← hwalk]; exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_coe.mpr he)))) v
      have ha_last : (a :: revCircuit).getLast? = some v0 := by
        rw [List.getLast?_cons_of_ne_nil hrc_ne, hrc_last]
      have hmod_rc := mdeg_walkEdges_mod_two (a :: revCircuit) rfl ha_last
        (fun e he => hused_loopless e (by
          rw [← hwalk]; exact Multiset.mem_add.mpr (Or.inr (Multiset.mem_coe.mpr he)))) v
      have hdeg_add : mdeg (usedEdges edgesFin used) v =
          mdeg (walkEdges (v :: s) : Multiset (Sym2 (Fin n))) v +
          mdeg (walkEdges (a :: revCircuit) : Multiset (Sym2 (Fin n))) v := by
        rw [← hwalk, mdeg_add]
      have hv_eq : v = a := by
        by_contra hne
        simp only [↓reduceIte, hne] at hmod_st hmod_rc
        omega
      subst hv_eq
      have hzero' : ∀ x ∈ v :: revCircuit, mdeg (remEdges edgesFin used) x = 0 := by
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact hdeg0
        · exact hzero x hx'
      have hrc_last' : (v :: revCircuit).getLast? = some v0 := by
        rw [List.getLast?_cons_of_ne_nil hrc_ne, hrc_last]
      cases s with
      | nil =>
        have hv0 : v = v0 := by
          simp only [List.getLast?_singleton, Option.some.injEq] at hst_last
          exact hst_last
        refine ⟨hulen, Or.inl ⟨rfl, List.cons_ne_nil _ _, by simp [hv0], hrc_last', ?_, hzero'⟩⟩
        simpa [walkEdges_singleton] using hwalk
      | cons w s' =>
        have hw_last : (w :: s').getLast? = some v0 := by
          simpa [List.getLast?_cons_cons] using hst_last
        refine ⟨hulen, Or.inr ⟨List.cons_ne_nil _ _, hw_last, Or.inr
          ⟨List.cons_ne_nil _ _, hrc_last', ⟨w, ?_⟩, hzero'⟩⟩⟩
        rw [walkEdges_cons_cons, ← Multiset.cons_coe, Multiset.add_cons, Sym2.eq_swap,
          ← Multiset.cons_add, Multiset.cons_coe, ← walkEdges_cons_cons]
        exact hwalk

private theorem hierholzerLoop_inv {edges : List (ℕ × ℕ)} {edgesFin : List (Fin n × Fin n)}
    (hlen : edgesFin.length = edges.length)
    (hval : ∀ (i : ℕ) (hi : i < edges.length),
      (edgesFin[i]'(by omega)).1.val = (edges[i]'hi).1 ∧
      (edgesFin[i]'(by omega)).2.val = (edges[i]'hi).2)
    {M : Multiset (Sym2 (Fin n))}
    (hM : (edgesFin.map fun e => s(e.1, e.2) : Multiset (Sym2 (Fin n))) = M)
    (hloopless : ∀ e ∈ M, ¬ e.IsDiag)
    (heven : ∀ x : Fin n, Even (mdeg M x))
    (hconn : (SimpleGraph.fromEdgeSet {e : Sym2 (Fin n) | e ∈ M}).Connected)
    (v0 : Fin n) :
    ∀ (fuel : ℕ) (used : List Bool) (stack revCircuit : List (Fin n)),
      2 * used.count false + stack.length ≤ fuel →
      HierInv edgesFin v0 used stack revCircuit →
      ∃ res : List (Fin n),
        res.map Fin.val =
          hierholzerLoop edges fuel used (stack.map Fin.val) (revCircuit.map Fin.val) ∧
        res ≠ [] ∧ res.head? = some v0 ∧ res.getLast? = some v0 ∧
        (walkEdges res : Multiset (Sym2 (Fin n))) = M
  | 0, used, stack, revCircuit, hfuel, hinv => by
    have hst_nil : stack = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hst_nil
    obtain ⟨hne, hhead, hlast, hwalk⟩ := hierInv_nil_finish hM hconn hinv
    exact ⟨revCircuit.reverse, by simp [hierholzerLoop], hne, hhead, hlast, hwalk⟩
  | fuel + 1, used, [], revCircuit, _, hinv => by
    obtain ⟨hne, hhead, hlast, hwalk⟩ := hierInv_nil_finish hM hconn hinv
    exact ⟨revCircuit.reverse, by simp [hierholzerLoop], hne, hhead, hlast, hwalk⟩
  | fuel + 1, used, v :: s, revCircuit, hfuel, hinv => by
    have hulen_e : used.length = edges.length := by rw [hinv.1, hlen]
    simp only [List.map_cons, hierholzerLoop]
    cases hfind : findUnusedEdge edges used v.val with
    | none =>
      have hdeg0 := mdeg_remEdges_eq_zero_of_findUnusedEdge_none hlen hval hulen_e hfind
      have hinv' := hierInv_pop hM hloopless heven hinv hdeg0
      have hfuel' : 2 * used.count false + s.length ≤ fuel := by
        simp only [List.length_cons] at hfuel; omega
      exact hierholzerLoop_inv hlen hval hM hloopless heven hconn v0 fuel used s
        (v :: revCircuit) hfuel' hinv'
    | some p =>
      rcases p with ⟨i, u⟩
      obtain ⟨hi_e, hi_u, hfl, hdir⟩ := findUnusedEdge_some hfind
      have hi_f : i < edgesFin.length := by omega
      obtain ⟨hv1, hv2⟩ := hval i hi_e
      have hu_lt : u < n := by
        rcases hdir with ⟨_, h2⟩ | ⟨_, _, h1⟩
        · rw [← h2, ← hv2]; exact (edgesFin[i]'hi_f).2.isLt
        · rw [← h1, ← hv1]; exact (edgesFin[i]'hi_f).1.isLt
      let uFin : Fin n := ⟨u, hu_lt⟩
      have hpair : s((edgesFin[i]'hi_f).1, (edgesFin[i]'hi_f).2) = s(v, uFin) := by
        rcases hdir with ⟨h1, h2⟩ | ⟨_, h2, h1⟩
        · have heq1 : (edgesFin[i]'hi_f).1 = v := Fin.ext (hv1.trans h1)
          have heq2 : (edgesFin[i]'hi_f).2 = uFin := Fin.ext (hv2.trans h2)
          rw [heq1, heq2]
        · have heq1 : (edgesFin[i]'hi_f).1 = uFin := Fin.ext (hv1.trans h1)
          have heq2 : (edgesFin[i]'hi_f).2 = v := Fin.ext (hv2.trans h2)
          rw [heq1, heq2, Sym2.eq_swap]
      have hinv' := hierInv_push hinv hi_f hi_u hfl hpair
      have hcnt := count_false_set_true hi_u hfl
      have hfuel' : 2 * (used.set i true).count false + (uFin :: v :: s).length ≤ fuel := by
        simp only [List.length_cons] at hfuel ⊢; omega
      exact hierholzerLoop_inv hlen hval hM hloopless heven hconn v0 fuel
        (used.set i true) (uFin :: v :: s) revCircuit hfuel' hinv'

end HierholzerProof

/-! ## Connecting `edges` to `M` and main theorems -/

private lemma card_le_of_connected {n : ℕ} {M : Multiset (Sym2 (Fin n))}
    (hconn : (SimpleGraph.fromEdgeSet {e : Sym2 (Fin n) | e ∈ M}).Connected) :
    n ≤ Multiset.card M + 1 := by
  classical
  obtain ⟨T, hle, hT⟩ := hconn.exists_isTree_le
  have htree := hT.card_edgeFinset
  rw [Fintype.card_fin] at htree
  have hsub : T.edgeFinset ⊆ M.toFinset := by
    intro e he
    have heG : e ∈ (SimpleGraph.fromEdgeSet {e : Sym2 (Fin n) | e ∈ M}).edgeSet :=
      SimpleGraph.edgeSet_mono hle (SimpleGraph.mem_edgeFinset.mp he)
    rw [SimpleGraph.edgeSet_fromEdgeSet] at heG
    exact Multiset.mem_toFinset.mpr heG.1
  have h1 : T.edgeFinset.card ≤ M.toFinset.card := Finset.card_le_card hsub
  have h2 : M.toFinset.card ≤ Multiset.card M := Multiset.toFinset_card_le M
  omega

private lemma eulerWalkFin_core {n : ℕ} (hn : 2 ≤ n) {edges : List (ℕ × ℕ)}
    {M : Multiset (Sym2 (Fin n))}
    (hM : (edges.map fun e => s(e.1, e.2) : Multiset (Sym2 ℕ)) = M.map (Sym2.map Fin.val))
    (hloopless : ∀ e ∈ M, ¬ e.IsDiag)
    (heven : ∀ v : Fin n, Even (mdeg M v))
    (hconn : (SimpleGraph.fromEdgeSet {e : Sym2 (Fin n) | e ∈ M}).Connected) :
    IsEulerWalk M (eulerWalkFin n edges) ∧
      (eulerWalkFin n edges).head? = some ⟨0, by omega⟩ := by
  have hedges_lt : ∀ e ∈ edges, e.1 < n ∧ e.2 < n := by
    intro e he
    have hmem : s(e.1, e.2) ∈ M.map (Sym2.map Fin.val) := by
      rw [← hM, Multiset.mem_coe]
      exact List.mem_map_of_mem he
    rcases Multiset.mem_map.mp hmem with ⟨e', _, he'⟩
    induction e' using Sym2.ind with
    | _ a b =>
      change s(a.val, b.val) = s(e.1, e.2) at he'
      rcases Sym2.eq_iff.mp he' with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨h1 ▸ a.isLt, h2 ▸ b.isLt⟩
      · exact ⟨h2 ▸ b.isLt, h1 ▸ a.isLt⟩
  have hcard : edges.length = Multiset.card M := by
    have := congrArg Multiset.card hM
    simpa using this
  have hn_le : n ≤ edges.length + 1 := by
    rw [hcard]; exact card_le_of_connected hconn
  have hvalid : validEdges n edges = true :=
    (validEdges_iff n edges).mpr ⟨by omega, hn_le, hedges_lt⟩
  let edgesFin : List (Fin n × Fin n) :=
    edges.attach.map fun ⟨e, he⟩ => (⟨e.1, (hedges_lt e he).1⟩, ⟨e.2, (hedges_lt e he).2⟩)
  have hlen : edgesFin.length = edges.length := by simp [edgesFin]
  have hval : ∀ (i : ℕ) (hi : i < edges.length),
      (edgesFin[i]'(by omega)).1.val = (edges[i]'hi).1 ∧
      (edgesFin[i]'(by omega)).2.val = (edges[i]'hi).2 := by
    intro i hi
    simp [edgesFin]
  have hM_fin : (edgesFin.map fun e => s(e.1, e.2) : Multiset (Sym2 (Fin n))) = M := by
    apply Multiset.map_injective (Sym2.map.injective Fin.val_injective)
    rw [← hM, Multiset.map_coe, List.map_map]
    congr 1
    refine List.ext_getElem (by simp [edgesFin]) fun i hi _ => ?_
    simp [edgesFin]
  let v0 : Fin n := ⟨0, by omega⟩
  have hinit : HierInv edgesFin v0 (List.replicate edges.length false) [v0] [] := by
    refine ⟨by simp [hlen], Or.inr ⟨List.cons_ne_nil _ _, rfl, Or.inl ⟨rfl, ?_⟩⟩⟩
    rw [← hlen, usedEdges_replicate_false, walkEdges_singleton, Multiset.coe_nil]
  have hfuel : 2 * (List.replicate edges.length false).count false + ([v0] : List (Fin n)).length ≤
      2 * edges.length + 1 := by
    simp
  obtain ⟨res, hres_map, hne, hhead, hlast, hwalk⟩ :=
    hierholzerLoop_inv hlen hval hM_fin hloopless heven hconn v0
      (2 * edges.length + 1) (List.replicate edges.length false) [v0] [] hfuel hinit
  have heq_walk : res.map Fin.val = eulerWalk n edges := by
    unfold eulerWalk
    simp only [hvalid, ↓reduceIte]
    simpa [v0] using hres_map
  have hfin_eq : eulerWalkFin n edges = res :=
    List.map_injective_iff.mpr Fin.val_injective (by rw [eulerWalkFin_map_val, heq_walk])
  rw [hfin_eq]
  exact ⟨⟨hne, by rw [hhead, hlast], hwalk⟩, hhead⟩

public section

/-- **Correctness of `eulerWalk`** (Section 1, first footnote):
for `2 ≤ n` and a list `edges` of pairs of cities `< n` without loops whose multiset `M` of
edges in `Sym2 (Fin n)` has every degree even and is connected on all `n` cities,
`eulerWalkFin n edges` is a closed Euler walk of `M`. -/
theorem eulerWalk_spec {n : ℕ} (hn : 2 ≤ n) {edges : List (ℕ × ℕ)}
    {M : Multiset (Sym2 (Fin n))}
    (hM : (edges.map fun e => s(e.1, e.2) : Multiset (Sym2 ℕ)) = M.map (Sym2.map Fin.val))
    (hloopless : ∀ e ∈ M, ¬ e.IsDiag)
    (heven : ∀ v : Fin n, Even (mdeg M v))
    (hconn : (SimpleGraph.fromEdgeSet {e : Sym2 (Fin n) | e ∈ M}).Connected) :
    IsEulerWalk M (eulerWalkFin n edges) :=
  (eulerWalkFin_core hn hM hloopless heven hconn).1

/-- Under the hypotheses of `eulerWalk_spec`, `eulerWalkFin n edges` starts at city `0`. -/
theorem eulerWalkFin_head? {n : ℕ} (hn : 2 ≤ n) {edges : List (ℕ × ℕ)}
    {M : Multiset (Sym2 (Fin n))}
    (hM : (edges.map fun e => s(e.1, e.2) : Multiset (Sym2 ℕ)) = M.map (Sym2.map Fin.val))
    (hloopless : ∀ e ∈ M, ¬ e.IsDiag)
    (heven : ∀ v : Fin n, Even (mdeg M v))
    (hconn : (SimpleGraph.fromEdgeSet {e : Sym2 (Fin n) | e ∈ M}).Connected) :
    (eulerWalkFin n edges).head? = some ⟨0, by omega⟩ :=
  (eulerWalkFin_core hn hM hloopless heven hconn).2

/-- **Program-facing correctness for Algorithm 1** (Section 1, first footnote):
for `2 ≤ n`, metric costs `c`, a spanning tree `T` of a loopless graph `E`, a perfect matching `M`
on `oddVertices T`, and any list `edges` representing the multiset `T.val + M.val`,
`eulerShortcut n edges` is a valid tour (`IsTour n`) of cost at most
`(∑ e ∈ T, symCost c e) + ∑ e ∈ M, symCost c e`. -/
theorem eulerShortcut_tourCost_le {n : ℕ} (hn : 2 ≤ n) {c : Fin n → Fin n → ℕ}
    (hc : IsMetric c) {E T M : Finset (Sym2 (Fin n))}
    (hE : ∀ e ∈ E, ¬ e.IsDiag)
    (hT : IsSpanningTree E T) (hM : IsPerfectMatchingOn (oddVertices T) M)
    {edges : List (ℕ × ℕ)}
    (hedges : (edges.map fun e => s(e.1, e.2) : Multiset (Sym2 ℕ)) =
      (T.val + M.val).map (Sym2.map Fin.val)) :
    IsTour n (eulerShortcut n edges) ∧
      (tourCost c (eulerShortcut n edges) : ℝ) ≤
        (∑ e ∈ T, symCost c e) + ∑ e ∈ M, symCost c e := by
  have hloopless : ∀ e ∈ (T.val + M.val : Multiset (Sym2 (Fin n))), ¬ e.IsDiag := by
    intro e he
    rcases Multiset.mem_add.mp he with heT | heM
    · exact hE e (hT.1 (Finset.mem_val.mp heT))
    · exact (hM.1 e (Finset.mem_val.mp heM)).1
  have heven : ∀ v : Fin n, Even (mdeg (T.val + M.val) v) :=
    even_mdeg_tree_add_matching hM
  have hset : {e : Sym2 (Fin n) | e ∈ (T.val + M.val : Multiset (Sym2 (Fin n)))} =
      ((T ∪ M : Finset (Sym2 (Fin n))) : Set (Sym2 (Fin n))) := by
    ext e
    simp [Multiset.mem_add]
  have hconn : (SimpleGraph.fromEdgeSet
      {e : Sym2 (Fin n) | e ∈ (T.val + M.val : Multiset (Sym2 (Fin n)))}).Connected := by
    rw [hset]
    exact connected_tree_union_matching hT
  have hw := eulerWalk_spec hn hedges hloopless heven hconn
  have htour := tourCost_shortcut_of_isEulerWalk hn hc hT hw
  rw [eulerWalkFin_map_val] at htour
  exact htour

end

end MetricTSP
