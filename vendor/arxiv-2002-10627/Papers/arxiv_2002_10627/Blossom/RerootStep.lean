module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Kempe, Sixie Yu, Yevgeniy
   Vorobeychik, "Inducing Equilibria in Networked Public Goods Games through Network Structure
   Modification", arXiv:2002.10627, https://arxiv.org/abs/2002.10627. Original paper copyright
   (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2002_10627.Blossom.Invariant

import Mathlib.Data.Finset.Card
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Nodup
import Mathlib.Tactic.Linarith

/-!
# Worklist Invariant and Base Case for Nested Blossom Rerooting (`rerootStep`)

This helper module defines `effBase`, `RerootDoneRec`, and `RerootWorkInv`, proves shared
preservation lemmas for untouched sub-blossoms and previously-processed blossoms, and proves
preservation of `RerootWorkInv` for the `j = 0` branch of `rerootStep`.
-/

public section

namespace Papers.arxiv_2002_10627

/-- Effective base of blossom `c` while `tasks` are still pending: `q.2` if `(c, q.2)` is queued
in `tasks`, otherwise `blossomBase n bl c`. -/
@[expose] def effBase (n : ℕ) (tasks : List (ℕ × ℕ)) (bl : List (Option BlossomRec))
    (c : ℕ) : ℕ :=
  match tasks.find? fun q ↦ decide (q.1 = c) with
  | some q => q.2
  | none => blossomBase n bl c

/-- Helper: active non-trivial blossom count satisfies `2 * |activeK| + 1 ≤ n`. -/
theorem card_active_blossoms_lt {inst : MinWeightPMInst} {s : BlossomState}
    (hrun : BlossomRunningInv inst s) :
    let n := inst.cost.length
    2 * (Finset.univ.filter fun k : Fin n ↦ (s.blossoms.getD k.1 none).isSome = true).card + 1 ≤
      n := by
  classical
  let n := inst.cost.length
  obtain ⟨_, _, _, ⟨v0, _⟩, hrec, hlam, _, _⟩ := hrun
  let activeK : Finset (Fin n) :=
    Finset.univ.filter fun k ↦ (s.blossoms.getD k.1 none).isSome = true
  let F : Finset (Finset (Fin n)) := activeK.image fun k ↦ blossomVertSet n s.blossoms (n + k.1)
  have hactOfK : ∀ k ∈ activeK, IsActiveBlossom n s.blossoms (n + k.1) := fun k hk ↦ by
    have hkSub : n + k.1 - n = k.1 := by omega
    exact Or.inr ⟨Nat.le_add_right _ _, by omega, by rw [hkSub]; exact (Finset.mem_filter.mp hk).2⟩
  have hinj : Set.InjOn (fun k : Fin n ↦ blossomVertSet n s.blossoms (n + k.1)) activeK := by
    intro k1 hk1 k2 hk2 heq
    have h := hlam.2.1 _ _ (hactOfK k1 hk1) (hactOfK k2 hk2) heq
    exact Fin.ext (by omega)
  have hFcard : F.card = activeK.card := Finset.card_image_of_injOn hinj
  have hbound : 2 * F.card + 1 ≤ (Finset.univ : Finset (Fin n)).card := by
    refine card_laminar_odd_ge_three Finset.univ ⟨v0, Finset.mem_univ v0⟩ F
      (fun _ _ ↦ Finset.subset_univ _) ?_ ?_ ?_
    · intro A hA
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hA
      obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp (Finset.mem_filter.mp hk).2
      have hkSub : n + k.1 - n = k.1 := by omega
      rw [blossomVertSet_of_some (Nat.le_add_right n k.1) (by rw [hkSub]; exact hr)]
      exact (hrec k r hr).2.2.2.1
    · intro A hA
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hA
      obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp (Finset.mem_filter.mp hk).2
      have hkSub : n + k.1 - n = k.1 := by omega
      rw [blossomVertSet_of_some (Nat.le_add_right n k.1) (by rw [hkSub]; exact hr)]
      exact (hrec k r hr).2.2.2.2.1
    · intro A hA B hB
      obtain ⟨k1, hk1, rfl⟩ := Finset.mem_image.mp hA
      obtain ⟨k2, hk2, rfl⟩ := Finset.mem_image.mp hB
      exact hlam.1 _ _ (hactOfK k1 hk1) (hactOfK k2 hk2)
  rw [Finset.card_univ, Fintype.card_fin] at hbound
  dsimp only [F, activeK, n] at hFcard hbound ⊢
  omega

/-- Per-blossom validity predicate for already-processed (`k ∉ PendingK`) blossoms during
`runReroot`. -/
@[expose] def RerootDoneRec (inst : MinWeightPMInst) (s : BlossomState)
    (topTasks : List (ℕ × ℕ)) (mate : List (Option ℕ))
    (bl : List (Option BlossomRec)) (tasks : List (ℕ × ℕ))
    (k : Fin inst.cost.length) (r : BlossomRec) : Prop :=
  let n := inst.cost.length
  let TopTargets : Finset (Fin n) :=
    Finset.univ.filter fun x ↦ ∃ q ∈ topTasks, x.1 = q.2
  let PendingInner : Finset (Fin n) :=
    Finset.univ.filter fun x ↦
      ∃ q ∈ tasks, x ∈ blossomVertSet n s.blossoms q.1 ∧ x.1 ≠ q.2
  let V := blossomVertFinset n r
  0 ≤ r.z ∧ 2 ∣ r.z ∧ r.verts.length = n ∧ Odd V.card ∧ 3 ≤ V.card ∧
  3 ≤ r.sub.length ∧ Odd r.sub.length ∧ r.sub.Nodup ∧ r.bridge.length = r.sub.length ∧
  (∀ c ∈ r.sub, IsActiveBlossom n s.blossoms c ∧ blossomVertSet n s.blossoms c ⊂ V) ∧
  (∀ i (hi : i < r.sub.length) j (hj : j < r.sub.length), i ≠ j →
    Disjoint (blossomVertSet n s.blossoms (r.sub[i]'hi))
      (blossomVertSet n s.blossoms (r.sub[j]'hj))) ∧
  (∀ v : Fin n, v ∈ V ↔ ∃ c ∈ r.sub, v ∈ blossomVertSet n s.blossoms c) ∧
  (∀ d, IsActiveBlossom n s.blossoms d → blossomVertSet n s.blossoms d ⊂ V →
    ∃ c ∈ r.sub, blossomVertSet n s.blossoms d ⊆ blossomVertSet n s.blossoms c) ∧
  (∀ t, t < r.sub.length →
    let e := r.bridge.getD t (0, 0)
    let c1 := r.sub.getD t 0
    let c2 := r.sub.getD ((t + 1) % r.sub.length) 0
    ∃ (hu : e.1 < n) (hv : e.2 < n),
      (⟨e.1, hu⟩ : Fin n) ∈ blossomVertSet n s.blossoms c1 ∧
      (⟨e.2, hv⟩ : Fin n) ∈ blossomVertSet n s.blossoms c2 ∧
      (pmGraph inst).Adj ⟨e.1, hu⟩ ⟨e.2, hv⟩ ∧
      s.y.getD e.1 0 + s.y.getD e.2 0 -
        blossomInternalSum n s.blossoms ⟨e.1, hu⟩ ⟨e.2, hv⟩ =
        (2 * pmEdgeWeight inst s(⟨e.1, hu⟩, ⟨e.2, hv⟩) : ℤ) ∧
      (t % 2 = 1 →
        e.1 = effBase n tasks bl c1 ∧ e.2 = effBase n tasks bl c2 ∧
        (⟨e.1, hu⟩ : Fin n) ∉ TopTargets ∧ (⟨e.2, hv⟩ : Fin n) ∉ TopTargets ∧
        mate.getD e.1 none = some e.2 ∧ mate.getD e.2 none = some e.1)) ∧
  r.base = effBase n tasks bl (r.sub.getD 0 0) ∧
  (∃ hb : r.base < n, (⟨r.base, hb⟩ : Fin n) ∈ V ∧
    ((⟨r.base, hb⟩ : Fin n) ∉ TopTargets →
      ∀ w : Fin n, w ∈ V → mate.getD r.base none ≠ some w.1)) ∧
  (∀ v : Fin n, v ∈ V → v.1 ≠ r.base → v ∉ PendingInner →
    v ∉ TopTargets ∧
    ∃ w : Fin n, w ∈ V ∧ w.1 ≠ r.base ∧ w ∉ PendingInner ∧ w ∉ TopTargets ∧
      mate.getD v.1 none = some w.1 ∧ mate.getD w.1 none = some v.1 ∧
      (pmGraph inst).Adj v w ∧
      s.y.getD v.1 0 + s.y.getD w.1 0 - blossomInternalSum n s.blossoms v w =
        (2 * pmEdgeWeight inst s(v, w) : ℤ)) ∧
  (n + k.1) ∉ r.sub

/-- Worklist invariant for `rerootStep` starting from pairwise-disjoint active non-trivial
surface blossom tasks `topTasks`. -/
@[expose] def RerootWorkInv (inst : MinWeightPMInst) (s : BlossomState)
    (topTasks : List (ℕ × ℕ)) (mate : List (Option ℕ))
    (bl : List (Option BlossomRec)) (tasks : List (ℕ × ℕ)) : Prop :=
  let n := inst.cost.length
  let TopVerts : Finset (Fin n) :=
    Finset.univ.filter fun x ↦ ∃ q ∈ topTasks, x ∈ blossomVertSet n s.blossoms q.1
  let TopTargets : Finset (Fin n) :=
    Finset.univ.filter fun x ↦ ∃ q ∈ topTasks, x.1 = q.2
  let PendingK : Finset (Fin n) :=
    Finset.univ.filter fun k ↦
      (s.blossoms.getD k.1 none).isSome = true ∧
      ∃ q ∈ tasks, blossomVertSet n s.blossoms (n + k.1) ⊆ blossomVertSet n s.blossoms q.1
  let PendingInner : Finset (Fin n) :=
    Finset.univ.filter fun x ↦
      ∃ q ∈ tasks, x ∈ blossomVertSet n s.blossoms q.1 ∧ x.1 ≠ q.2
  mate.length = n ∧ bl.length = n ∧
  (∀ k : Fin n,
    (bl.getD k.1 none).isSome = (s.blossoms.getD k.1 none).isSome ∧
    ∀ r r0, bl.getD k.1 none = some r → s.blossoms.getD k.1 none = some r0 →
      r.z = r0.z ∧ r.verts = r0.verts) ∧
  (∀ q ∈ tasks,
    n ≤ q.1 ∧ q.1 < 2 * n ∧ (s.blossoms.getD (q.1 - n) none).isSome = true ∧
    (∃ hw : q.2 < n, (⟨q.2, hw⟩ : Fin n) ∈ blossomVertSet n s.blossoms q.1) ∧
    (∃ q0 ∈ topTasks, blossomVertSet n s.blossoms q.1 ⊆ blossomVertSet n s.blossoms q0.1)) ∧
  (∀ i (hi : i < tasks.length) j (hj : j < tasks.length), i ≠ j →
    Disjoint (blossomVertSet n s.blossoms (tasks[i]'hi).1)
      (blossomVertSet n s.blossoms (tasks[j]'hj).1)) ∧
  (∀ k : Fin n, k ∈ PendingK → bl.getD k.1 none = s.blossoms.getD k.1 none) ∧
  (∀ x : Fin n, x ∈ PendingInner → mate.getD x.1 none = s.mate.getD x.1 none) ∧
  (∀ x : Fin n, x ∉ TopVerts → mate.getD x.1 none = s.mate.getD x.1 none) ∧
  (∀ k : Fin n,
    (∀ q0 ∈ topTasks, ¬ blossomVertSet n s.blossoms (n + k.1) ⊆ blossomVertSet n s.blossoms q0.1) →
    bl.getD k.1 none = s.blossoms.getD k.1 none) ∧
  (∀ q0 ∈ topTasks, effBase n tasks bl q0.1 = q0.2) ∧
  (∀ q ∈ tasks, ∀ qt ∈ topTasks, ∀ (hw : qt.2 < n),
    (⟨qt.2, hw⟩ : Fin n) ∈ blossomVertSet n s.blossoms q.1 → q.2 = qt.2) ∧
  (∀ q ∈ tasks, ∀ k : Fin n, ∀ r : BlossomRec, bl.getD k.1 none = some r → k ∉ PendingK →
    ∀ (hb : r.base < n),
      (⟨r.base, hb⟩ : Fin n) ∈ blossomVertSet n s.blossoms q.1 → q.2 = r.base) ∧
  (∀ q ∈ tasks, ∀ (hw : q.2 < n), (⟨q.2, hw⟩ : Fin n) ∉ TopTargets →
    ∃ z : Fin n, z ∉ blossomVertSet n s.blossoms q.1 ∧ mate.getD q.2 none = some z.1) ∧
  (∀ k : Fin n, ∀ r : BlossomRec, bl.getD k.1 none = some r → k ∉ PendingK →
    RerootDoneRec inst s topTasks mate bl tasks k r)

/-- Helper: `blossomVertSet` is unchanged whenever `bl` preserves `.isSome` and `.verts`. -/
theorem blossomVertSet_eq_of_same_verts {n : ℕ} {bl bl0 : List (Option BlossomRec)}
    (hlen : bl.length = n) (hlen0 : bl0.length = n)
    (hsame : ∀ k : Fin n,
      (bl.getD k.1 none).isSome = (bl0.getD k.1 none).isSome ∧
      ∀ r r0, bl.getD k.1 none = some r → bl0.getD k.1 none = some r0 →
        r.z = r0.z ∧ r.verts = r0.verts) :
    (∀ b v, blossomVerts n bl b v = blossomVerts n bl0 b v) ∧
    (∀ b, blossomVertSet n bl b = blossomVertSet n bl0 b) ∧
    (∀ b, IsActiveBlossom n bl b ↔ IsActiveBlossom n bl0 b) ∧
    (∀ u v : Fin n, blossomInternalSum n bl u v = blossomInternalSum n bl0 u v) := by
  have hverts : ∀ b v, blossomVerts n bl b v = blossomVerts n bl0 b v := by
    intro b v
    simp only [blossomVerts_eq]
    split_ifs with hlt
    · rfl
    · by_cases hbn : b - n < n
      · have hs := hsame ⟨b - n, hbn⟩
        cases h1 : bl.getD (b - n) none <;> cases h2 : bl0.getD (b - n) none
        · rfl
        · rw [h1, h2] at hs; cases hs.1
        · rw [h1, h2] at hs; cases hs.1
        · dsimp only; rw [(hs.2 _ _ h1 h2).2]
      · rw [List.getD_eq_default _ _ (by omega), List.getD_eq_default _ _ (by omega)]
  refine ⟨hverts, fun b ↦ by ext v; simp [blossomVertSet_eq, hverts], ?_, ?_⟩
  · intro b
    simp only [isActiveBlossom_iff]
    refine or_congr_right (and_congr_right fun hge ↦ and_congr_right fun hlt2 ↦ ?_)
    rw [(hsame ⟨b - n, by omega⟩).1]
  · intro u v
    simp only [blossomInternalSum_eq]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hs := hsame k
    match h1 : bl.getD k.1 none, h2 : bl0.getD k.1 none with
    | none, none => rfl
    | none, some _ => rw [h1, h2] at hs; cases hs.1
    | some _, none => rw [h1, h2] at hs; cases hs.1
    | some r1, some r2 =>
      obtain ⟨hz, hv⟩ := hs.2 r1 r2 h1 h2
      have hfin : blossomVertFinset n r1 = blossomVertFinset n r2 := by
        ext x; simp [blossomVertFinset_eq, hv]
      dsimp only
      rw [hfin, hz]

/-- Helper: `effBase` when `(c, w)` appears uniquely in a pairwise-disjoint task list. -/
theorem effBase_eq_of_mem {n : ℕ} {bl0 bl : List (Option BlossomRec)}
    {tasks : List (ℕ × ℕ)}
    (hnonempty : ∀ q ∈ tasks, (blossomVertSet n bl0 q.1).Nonempty)
    (hdisj : ∀ i (hi : i < tasks.length) j (hj : j < tasks.length), i ≠ j →
      Disjoint (blossomVertSet n bl0 (tasks[i]'hi).1) (blossomVertSet n bl0 (tasks[j]'hj).1))
    {b w : ℕ} (hmem : (b, w) ∈ tasks) :
    effBase n tasks bl b = w := by
  obtain ⟨idx, hidx, hval⟩ := List.getElem_of_mem hmem
  have hfind : tasks.find? (fun q ↦ decide (q.1 = b)) = some (b, w) := by
    rw [List.find?_eq_some_iff_getElem]
    refine ⟨by simp, idx, hidx, hval, fun j hj ↦ ?_⟩
    simp only [Bool.not_eq_true', decide_eq_false_iff_not]
    intro heq
    have hd := hdisj j (hj.trans hidx) idx hidx (Nat.ne_of_lt hj)
    rw [heq, hval] at hd
    obtain ⟨x, hx⟩ := hnonempty (b, w) hmem
    exact Finset.disjoint_left.mp hd hx hx
  unfold effBase; rw [hfind]

/-- Helper: `effBase` when no task in `tasks` has first component `c`. -/
theorem effBase_eq_of_not_mem {n : ℕ} {bl : List (Option BlossomRec)}
    {tasks : List (ℕ × ℕ)} {c : ℕ} (hnot : ∀ q ∈ tasks, q.1 ≠ c) :
    effBase n tasks bl c = blossomBase n bl c := by
  have hfind : tasks.find? (fun q ↦ decide (q.1 = c)) = none := by
    rw [List.find?_eq_none]
    intro q hq; simp [hnot q hq]
  unfold effBase; rw [hfind]

/-- Helper: for any pairwise-disjoint list of active non-trivial blossoms, its length is `< n`. -/
theorem length_disj_tasks_lt {inst : MinWeightPMInst} {s : BlossomState}
    (hrun : BlossomRunningInv inst s) {tasks : List (ℕ × ℕ)}
    (htValid : ∀ q ∈ tasks, inst.cost.length ≤ q.1 ∧ q.1 < 2 * inst.cost.length ∧
      (s.blossoms.getD (q.1 - inst.cost.length) none).isSome = true)
    (htDisj : ∀ i (hi : i < tasks.length) j (hj : j < tasks.length), i ≠ j →
      Disjoint (blossomVertSet inst.cost.length s.blossoms (tasks[i]'hi).1)
        (blossomVertSet inst.cost.length s.blossoms (tasks[j]'hj).1)) :
    tasks.length < inst.cost.length := by
  classical
  let n := inst.cost.length
  have hrunOrig : BlossomRunningInv inst s := hrun
  obtain ⟨_, _, _, _, hrec, _, _, _⟩ := hrun
  have hbound := card_active_blossoms_lt hrunOrig
  let activeK : Finset (Fin n) :=
    Finset.univ.filter fun k ↦ (s.blossoms.getD k.1 none).isSome = true
  have hcardLe : tasks.length ≤ activeK.card := by
    have hinj : Function.Injective fun i : Fin tasks.length ↦
        (⟨(tasks[i.1]'i.isLt).1 - n, by
          have := (htValid _ (List.getElem_mem i.isLt)).2.1; omega⟩ : Fin n) := by
      intro i j heq
      by_contra hne
      have h1 := htValid _ (List.getElem_mem i.isLt)
      have h2 := htValid _ (List.getElem_mem j.isLt)
      have hEqB : (tasks[i.1]'i.isLt).1 = (tasks[j.1]'j.isLt).1 := by
        have := congrArg Fin.val heq; dsimp only at this; omega
      have hd := htDisj i.1 i.isLt j.1 j.isLt (fun h ↦ hne (Fin.ext h))
      rw [hEqB] at hd
      obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp h2.2.2
      have hV := blossomVertSet_of_some h2.1 hr
      have hge := (hrec ⟨(tasks[j.1]'j.isLt).1 - n, by omega⟩ r hr).2.2.2.2.1
      obtain ⟨x, hx⟩ := Finset.card_pos.mp
        (by dsimp only [n]; omega : 0 < (blossomVertFinset n r).card)
      exact Finset.disjoint_left.mp hd (hV.symm ▸ hx) (hV.symm ▸ hx)
    have hmap : ∀ i : Fin tasks.length,
        (⟨(tasks[i.1]'i.isLt).1 - n, by
          have := (htValid _ (List.getElem_mem i.isLt)).2.1; omega⟩ : Fin n) ∈ activeK := by
      intro i
      simp only [activeK, Finset.mem_filter, Finset.mem_univ, true_and]
      exact (htValid _ (List.getElem_mem i.isLt)).2.2
    have hle := Finset.card_le_card_of_injOn (s := (Finset.univ : Finset (Fin tasks.length)))
      (fun i : Fin tasks.length ↦
        (⟨(tasks[i.1]'i.isLt).1 - n, by
          have := (htValid _ (List.getElem_mem i.isLt)).2.1; omega⟩ : Fin n))
      (fun i _ ↦ hmap i) (fun i _ j _ h ↦ hinj h)
    simpa using hle
  dsimp only [activeK, n] at hcardLe hbound
  omega

/-- Helper: every active blossom has nonempty vertex set. -/
theorem activeBlossom_nonempty {inst : MinWeightPMInst} {s : BlossomState}
    (hrun : BlossomRunningInv inst s) {c : ℕ}
    (hc : IsActiveBlossom inst.cost.length s.blossoms c) :
    (blossomVertSet inst.cost.length s.blossoms c).Nonempty := by
  let n := inst.cost.length
  obtain ⟨_, _, _, _, hrec, _, _, _⟩ := hrun
  rcases hc with hlt | ⟨hge, hlt2, hsome⟩
  · exact ⟨⟨c, hlt⟩, (mem_blossomVertSet_of_lt hlt ⟨c, hlt⟩).mpr rfl⟩
  · obtain ⟨rc, hrc⟩ := Option.isSome_iff_exists.mp hsome
    rw [blossomVertSet_of_some hge hrc]
    exact Finset.card_pos.mp (by have := (hrec ⟨c - n, by omega⟩ rc hrc).2.2.2.2.1; omega)

/-- Shared helper: establish `RerootDoneRec` for an untouched blossom `k0` strictly inside `b`
whose vertex set is disjoint from all `tasks'` and `TopTargets`, with `mate'` agreeing with
`s.mate` and `bl'` agreeing with `s.blossoms` on its sub-blossoms. -/
theorem reroot_doneRec_of_untouched_sub {inst : MinWeightPMInst} {s : BlossomState}
    (hrun : BlossomRunningInv inst s)
    {topTasks : List (ℕ × ℕ)} {mate' : List (Option ℕ)}
    {bl' : List (Option BlossomRec)} {tasks' : List (ℕ × ℕ)}
    {k0 : Fin inst.cost.length} {r0 : BlossomRec}
    (hbl0S : s.blossoms.getD k0.1 none = some r0)
    (hdisjT : ∀ q' ∈ tasks',
      Disjoint (blossomVertSet inst.cost.length s.blossoms (inst.cost.length + k0.1))
        (blossomVertSet inst.cost.length s.blossoms q'.1))
    (hnoTop : ∀ x : Fin inst.cost.length, x ∈ blossomVertFinset inst.cost.length r0 →
      ∀ qt ∈ topTasks, x.1 ≠ qt.2)
    (hblSub : ∀ c ∈ r0.sub, blossomBase inst.cost.length bl' c =
      blossomBase inst.cost.length s.blossoms c)
    (hmateEq : ∀ x : Fin inst.cost.length, x ∈ blossomVertFinset inst.cost.length r0 →
      mate'.getD x.1 none = s.mate.getD x.1 none) :
    RerootDoneRec inst s topTasks mate' bl' tasks' k0 r0 := by
  let n := inst.cost.length
  have hrunOrig : BlossomRunningInv inst s := hrun
  obtain ⟨_, _, hmValid, _, hrec, _, ⟨_, htightM, _, _⟩, _⟩ := hrun
  obtain ⟨hz0, hzeven, hvlen, hoddV, hgeV, hgeS, hoddS, hndS, hbrLen, hsubAct, hsubDisj,
    hpart, hmaxSub, hbridges, hbase0, ⟨hbaseLt, hbaseIn, hbaseOut⟩, hinnerP, hnotSelf⟩ :=
    hrec k0 r0 hbl0S
  have hVk0 : blossomVertSet n s.blossoms (n + k0.1) = blossomVertFinset n r0 :=
    blossomVertSet_of_some (Nat.le_add_right n k0.1) (by rw [Nat.add_sub_cancel_left]; exact hbl0S)
  have heffSub : ∀ c ∈ r0.sub, effBase n tasks' bl' c = blossomBase n s.blossoms c := by
    intro c hc
    rw [effBase_eq_of_not_mem, hblSub c hc]
    intro q' hq' heq
    obtain ⟨x, hx⟩ := activeBlossom_nonempty hrunOrig (hsubAct c hc).1
    have hxK0 : x ∈ blossomVertSet n s.blossoms (n + k0.1) :=
      hVk0.symm ▸ (hsubAct c hc).2.1 hx
    exact Finset.disjoint_left.mp (hdisjT q' hq') hxK0 (heq ▸ hx)
  refine ⟨hz0, hzeven, hvlen, hoddV, hgeV, hgeS, hoddS, hndS, hbrLen, hsubAct, hsubDisj,
    hpart, hmaxSub, ?_, ?_, ?_, ?_, hnotSelf⟩
  · intro t ht
    obtain ⟨hu, hv, h1, h2, hadj, htigh, hoddT⟩ := hbridges t ht
    have hc1Mem : r0.sub.getD t 0 ∈ r0.sub := by
      rw [List.getD_eq_getElem _ _ ht]; exact List.getElem_mem ht
    have hmod := Nat.mod_lt (t + 1) (by omega : 0 < r0.sub.length)
    have hc2Mem : r0.sub.getD ((t + 1) % r0.sub.length) 0 ∈ r0.sub := by
      rw [List.getD_eq_getElem _ _ hmod]; exact List.getElem_mem hmod
    have huIn : (⟨(r0.bridge.getD t (0, 0)).1, hu⟩ : Fin n) ∈ blossomVertFinset n r0 :=
      (hpart _).mpr ⟨_, hc1Mem, h1⟩
    have hvIn : (⟨(r0.bridge.getD t (0, 0)).2, hv⟩ : Fin n) ∈ blossomVertFinset n r0 :=
      (hpart _).mpr ⟨_, hc2Mem, h2⟩
    refine ⟨hu, hv, h1, h2, hadj, htigh, fun hodd ↦ ?_⟩
    obtain ⟨he1, he2, hm1⟩ := hoddT hodd
    obtain ⟨_, _, hsym⟩ := hmValid.2 ⟨_, hu⟩ _ hm1
    refine ⟨he1.trans (heffSub _ hc1Mem).symm, he2.trans (heffSub _ hc2Mem).symm,
      fun htop ↦ ?_, fun htop ↦ ?_,
      (hmateEq _ huIn).trans hm1, (hmateEq _ hvIn).trans hsym⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at htop
      obtain ⟨qt, hqt, heq⟩ := htop; exact hnoTop _ huIn qt hqt heq
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at htop
      obtain ⟨qt, hqt, heq⟩ := htop; exact hnoTop _ hvIn qt hqt heq
  · have h0Mem : r0.sub.getD 0 0 ∈ r0.sub := by
      rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem (by omega)
    exact hbase0.trans (heffSub _ h0Mem).symm
  · refine ⟨hbaseLt, hbaseIn, fun _ w hw ↦ ?_⟩
    rw [hmateEq ⟨r0.base, hbaseLt⟩ hbaseIn]
    exact hbaseOut w hw
  · intro x hxV hxNe _
    refine ⟨fun htop ↦ ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at htop
      obtain ⟨qt, hqt, heq⟩ := htop; exact hnoTop x hxV qt hqt heq
    · obtain ⟨w, hwV, hmxw⟩ := hinnerP x hxV hxNe
      obtain ⟨_, hadj, hsym⟩ := hmValid.2 x w.1 hmxw
      have hwNeBase : w.1 ≠ r0.base := fun hEq ↦
        hbaseOut x hxV (by rw [← hEq]; exact hsym)
      refine ⟨w, hwV, hwNeBase, fun hpi ↦ ?_, fun htop ↦ ?_,
        (hmateEq x hxV).trans hmxw, (hmateEq w hwV).trans hsym, hadj, htightM x w hmxw⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hpi
        obtain ⟨q', hq', hwQ, _⟩ := hpi
        exact Finset.disjoint_left.mp (hdisjT q' hq') (hVk0.symm ▸ hwV) hwQ
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at htop
        obtain ⟨qt, hqt, heq⟩ := htop; exact hnoTop w hwV qt hqt heq

/-- Shared helper: preserve `RerootDoneRec` for a previously-done blossom `k0 ∉ PendingK` across
one `rerootStep` popping `(b, w)`. -/
theorem reroot_doneRec_of_prev_done {inst : MinWeightPMInst} {s : BlossomState}
    (hrun : BlossomRunningInv inst s)
    {topTasks : List (ℕ × ℕ)} {mate mate' : List (Option ℕ)}
    {bl bl' : List (Option BlossomRec)} {b w : ℕ} {rest tasks' : List (ℕ × ℕ)}
    {rb' : BlossomRec}
    (hinv : RerootWorkInv inst s topTasks mate bl ((b, w) :: rest))
    (hbnLt : b - inst.cost.length < inst.cost.length)
    (hdoneB : RerootDoneRec inst s topTasks mate' bl' tasks' ⟨b - inst.cost.length, hbnLt⟩ rb')
    (hrbBase : rb'.base = w)
    (hVbEq' : blossomVertSet inst.cost.length s.blossoms b =
      blossomVertFinset inst.cost.length rb')
    (heffEq : ∀ c, ¬ blossomVertSet inst.cost.length s.blossoms c ⊂
      blossomVertSet inst.cost.length s.blossoms b →
      effBase inst.cost.length tasks' bl' c = effBase inst.cost.length ((b, w) :: rest) bl c)
    (hmateAgree : ∀ x : Fin inst.cost.length,
      x ∉ blossomVertSet inst.cost.length s.blossoms b ∨ x.1 = w →
      mate'.getD x.1 none = mate.getD x.1 none)
    (hpiSub : ∀ x : Fin inst.cost.length,
      (∃ q' ∈ tasks', x ∈ blossomVertSet inst.cost.length s.blossoms q'.1 ∧ x.1 ≠ q'.2) →
      (∃ q ∈ ((b, w) :: rest), x ∈ blossomVertSet inst.cost.length s.blossoms q.1 ∧ x.1 ≠ q.2))
    (hpiDiff : ∀ x : Fin inst.cost.length,
      (∃ q ∈ ((b, w) :: rest), x ∈ blossomVertSet inst.cost.length s.blossoms q.1 ∧ x.1 ≠ q.2) →
      ¬ (∃ q' ∈ tasks', x ∈ blossomVertSet inst.cost.length s.blossoms q'.1 ∧ x.1 ≠ q'.2) →
      x ∈ blossomVertSet inst.cost.length s.blossoms b ∧ x.1 ≠ w)
    {k0 : Fin inst.cost.length} {r0 : BlossomRec}
    (hk0Bl : bl.getD k0.1 none = some r0)
    (hk0NotPend : k0 ∉ Finset.univ.filter fun k : Fin inst.cost.length ↦
      (s.blossoms.getD k.1 none).isSome = true ∧
      ∃ q ∈ ((b, w) :: rest),
        blossomVertSet inst.cost.length s.blossoms (inst.cost.length + k.1) ⊆
          blossomVertSet inst.cost.length s.blossoms q.1) :
    RerootDoneRec inst s topTasks mate' bl' tasks' k0 r0 := by
  let n := inst.cost.length
  have hrunOrig : BlossomRunningInv inst s := hrun
  obtain ⟨_, hlen, _, _, _, hlam, _, _⟩ := hrun
  obtain ⟨_, hblLen, hsame, htValid, htDisj, _, _, _, _, _, _, hBaseCompat, _, hdoneRec⟩ := hinv
  obtain ⟨hbGe, hbLt2, hbSomeS, _, _⟩ := htValid (b, w) List.mem_cons_self
  have hbAct : IsActiveBlossom n s.blossoms b := Or.inr ⟨hbGe, hbLt2, hbSomeS⟩
  have hk0SomeS : (s.blossoms.getD k0.1 none).isSome = true := by
    rw [← (hsame k0).1, hk0Bl]; rfl
  have hk0Act : IsActiveBlossom n s.blossoms (n + k0.1) :=
    Or.inr ⟨Nat.le_add_right n k0.1, by omega, by rw [Nat.add_sub_cancel_left]; exact hk0SomeS⟩
  have hVk0 : blossomVertSet n s.blossoms (n + k0.1) = blossomVertFinset n r0 := by
    obtain ⟨rs, hrs⟩ := Option.isSome_iff_exists.mp hk0SomeS
    have hv := ((hsame k0).2 r0 rs hk0Bl hrs).2
    rw [blossomVertSet_of_some (Nat.le_add_right n k0.1)
      (by rw [Nat.add_sub_cancel_left]; exact hrs)]
    ext x; simp [blossomVertFinset_eq, hv]
  have hk0NotSubB : ¬ blossomVertSet n s.blossoms (n + k0.1) ⊆ blossomVertSet n s.blossoms b := by
    intro hsub
    apply hk0NotPend
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨hk0SomeS, (b, w), List.mem_cons_self, hsub⟩
  obtain ⟨hz0, hzeven, hvlen, hoddV, hgeV, hgeS, hoddS, hndS, hbrLen, hsubAct, hsubDisj,
    hpart, hmaxSub, hbridges, hbase0, ⟨hbaseLt, hbaseIn, hbaseOut⟩, hinnerP, hnotSelf⟩ :=
    hdoneRec k0 r0 hk0Bl hk0NotPend
  have hsubNotSSubB : ∀ c ∈ r0.sub, ¬ blossomVertSet n s.blossoms c ⊂
      blossomVertSet n s.blossoms b := by
    intro c hc hss
    obtain ⟨x, hxC⟩ := activeBlossom_nonempty hrunOrig (hsubAct c hc).1
    have hxB : x ∈ blossomVertSet n s.blossoms b := hss.1 hxC
    have hxK0 : x ∈ blossomVertSet n s.blossoms (n + k0.1) := hVk0.symm ▸ (hsubAct c hc).2.1 hxC
    rcases hlam.1 (n + k0.1) b hk0Act hbAct with hd | hsub1 | hsub2
    · exact Finset.disjoint_left.mp hd hxK0 hxB
    · exact hk0NotSubB hsub1
    · have hbSS : blossomVertSet n s.blossoms b ⊂ blossomVertFinset n r0 := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨hVk0 ▸ hsub2, fun heq ↦ hk0NotSubB (hVk0.symm ▸ heq.symm.subset)⟩
      obtain ⟨c', hc', hbSubC'⟩ := hmaxSub b hbAct hbSS
      have hxC' : x ∈ blossomVertSet n s.blossoms c' := hbSubC' hxB
      have hcEqC' : c = c' := by
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hc'
        by_contra hne
        exact Finset.disjoint_left.mp (hsubDisj i hi j hj (fun h ↦ hne (by subst h; rfl))) hxC hxC'
      subst hcEqC'
      exact hss.2 hbSubC'
  have heffInB_eq_w : ∀ c ∈ r0.sub, ∀ x : Fin n, x ∈ blossomVertSet n s.blossoms c →
      x.1 = effBase n ((b, w) :: rest) bl c → x ∈ blossomVertSet n s.blossoms b → x.1 = w := by
    intro c hc x hxC hxEff hxB
    rcases hlam.1 c b (hsubAct c hc).1 hbAct with hd | hsub1 | hsub2
    · exact (Finset.disjoint_left.mp hd hxC hxB).elim
    · have hcEqB : c = b := by
        by_contra hne
        exact hsubNotSSubB c hc (Finset.ssubset_iff_subset_ne.mpr
          ⟨hsub1, fun heq ↦ hne (hlam.2.1 c b (hsubAct c hc).1 hbAct heq)⟩)
      rw [hcEqB] at hxEff
      have hneT : ∀ q ∈ ((b, w) :: rest), (blossomVertSet n s.blossoms q.1).Nonempty := by
        intro q hq
        obtain ⟨hqGe, hqLt2, hqSome, _, _⟩ := htValid q hq
        exact activeBlossom_nonempty hrunOrig (Or.inr ⟨hqGe, hqLt2, hqSome⟩)
      rw [effBase_eq_of_mem hneT htDisj List.mem_cons_self] at hxEff
      exact hxEff
    · by_cases hcb : c = b
      · rw [hcb] at hxEff
        have hneT : ∀ q ∈ ((b, w) :: rest), (blossomVertSet n s.blossoms q.1).Nonempty := by
          intro q hq
          obtain ⟨hqGe, hqLt2, hqSome, _, _⟩ := htValid q hq
          exact activeBlossom_nonempty hrunOrig (Or.inr ⟨hqGe, hqLt2, hqSome⟩)
        rw [effBase_eq_of_mem hneT htDisj List.mem_cons_self] at hxEff
        exact hxEff
      · have hssB : blossomVertSet n s.blossoms b ⊂ blossomVertSet n s.blossoms c :=
          Finset.ssubset_iff_subset_ne.mpr
            ⟨hsub2, fun heq ↦ hcb (hlam.2.1 b c hbAct (hsubAct c hc).1 heq).symm⟩
        have hcGe : n ≤ c := by
          by_contra hlt; push Not at hlt
          have hcard : (blossomVertSet n s.blossoms c).card = 1 := by
            rw [blossomVertSet_singleton hlt]; simp
          have hcardB : 3 ≤ (blossomVertSet n s.blossoms b).card := by
            rw [hVbEq']; exact hdoneB.2.2.2.2.1
          have := Finset.card_le_card hsub2; dsimp only [n] at hcard hcardB this; omega
        have hcLt2 : c < 2 * n := lt_two_mul_of_isActiveBlossom (hsubAct c hc).1
        have hcSomeS : (s.blossoms.getD (c - n) none).isSome = true := by
          rcases (hsubAct c hc).1 with hlt | ⟨_, _, hs⟩
          · omega
          · exact hs
        have hcSomeBl : (bl.getD (c - n) none).isSome = true := by
          rw [(hsame ⟨c - n, by omega⟩).1]; exact hcSomeS
        obtain ⟨rc, hrc⟩ := Option.isSome_iff_exists.mp hcSomeBl
        have hcNotPend : (⟨c - n, by omega⟩ : Fin n) ∉
            Finset.univ.filter fun k : Fin n ↦
              (s.blossoms.getD k.1 none).isSome = true ∧
              ∃ q ∈ ((b, w) :: rest),
                blossomVertSet n s.blossoms (n + k.1) ⊆ blossomVertSet n s.blossoms q.1 := by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and, not_exists]
          intro _ q hq hsubQ
          have hcAdd : n + (c - n) = c := by omega
          rw [hcAdd] at hsubQ
          rcases List.mem_cons.mp hq with rfl | hqRest
          · exact hssB.2 hsubQ
          · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hqRest
            have hd := htDisj 0 (by simp) (i + 1) (by simp; omega) (by omega)
            exact Finset.disjoint_left.mp (by simpa only [List.getElem_cons_zero,
              List.getElem_cons_succ] using hd) hxB (hsubQ (hsub2 hxB))
        have hcNotInTasks : ∀ q ∈ ((b, w) :: rest), q.1 ≠ c := by
          intro q hq heq
          apply hcNotPend
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨hcSomeS, q, hq, by
            have hcAdd : n + (c - n) = c := by omega
            rw [hcAdd, heq]⟩
        rw [effBase_eq_of_not_mem hcNotInTasks] at hxEff
        have hbaseC : blossomBase n bl c = rc.base := by
          simp only [blossomBase_eq]; rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega)), hrc]
        rw [hbaseC] at hxEff
        have hwEq := hBaseCompat (b, w) List.mem_cons_self ⟨c - n, by omega⟩ rc hrc hcNotPend
          (hxEff ▸ x.isLt) (by convert hxB using 1; exact Fin.ext hxEff.symm)
        exact hxEff.trans hwEq.symm
  refine ⟨hz0, hzeven, hvlen, hoddV, hgeV, hgeS, hoddS, hndS, hbrLen, hsubAct, hsubDisj,
    hpart, hmaxSub, ?_, ?_, ?_, ?_, hnotSelf⟩
  · intro t ht
    obtain ⟨hu, hv, h1, h2, hadj, htigh, hoddT⟩ := hbridges t ht
    have hc1Mem : r0.sub.getD t 0 ∈ r0.sub := by
      rw [List.getD_eq_getElem _ _ ht]; exact List.getElem_mem ht
    have hmod := Nat.mod_lt (t + 1) (by omega : 0 < r0.sub.length)
    have hc2Mem : r0.sub.getD ((t + 1) % r0.sub.length) 0 ∈ r0.sub := by
      rw [List.getD_eq_getElem _ _ hmod]; exact List.getElem_mem hmod
    refine ⟨hu, hv, h1, h2, hadj, htigh, fun hodd ↦ ?_⟩
    obtain ⟨he1, he2, hnt1, hnt2, hm1, hm2⟩ := hoddT hodd
    have hm1' : mate'.getD (r0.bridge.getD t (0, 0)).1 none = some (r0.bridge.getD t (0, 0)).2 := by
      rw [hmateAgree ⟨_, hu⟩, hm1]
      by_cases hIn : (⟨(r0.bridge.getD t (0, 0)).1, hu⟩ : Fin n) ∈ blossomVertSet n s.blossoms b
      · exact Or.inr (heffInB_eq_w _ hc1Mem _ h1 he1 hIn)
      · exact Or.inl hIn
    have hm2' : mate'.getD (r0.bridge.getD t (0, 0)).2 none = some (r0.bridge.getD t (0, 0)).1 := by
      rw [hmateAgree ⟨_, hv⟩, hm2]
      by_cases hIn : (⟨(r0.bridge.getD t (0, 0)).2, hv⟩ : Fin n) ∈ blossomVertSet n s.blossoms b
      · exact Or.inr (heffInB_eq_w _ hc2Mem _ h2 he2 hIn)
      · exact Or.inl hIn
    exact ⟨he1.trans (heffEq _ (hsubNotSSubB _ hc1Mem)).symm,
      he2.trans (heffEq _ (hsubNotSSubB _ hc2Mem)).symm, hnt1, hnt2, hm1', hm2'⟩
  · have h0Mem : r0.sub.getD 0 0 ∈ r0.sub := by
      rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem (by omega)
    exact hbase0.trans (heffEq _ (hsubNotSSubB _ h0Mem)).symm
  · refine ⟨hbaseLt, hbaseIn, fun hnt w0 hw0 ↦ ?_⟩
    rw [hmateAgree ⟨r0.base, hbaseLt⟩]
    · exact hbaseOut hnt w0 hw0
    · by_cases hIn : (⟨r0.base, hbaseLt⟩ : Fin n) ∈ blossomVertSet n s.blossoms b
      · exact Or.inr (hBaseCompat (b, w) List.mem_cons_self k0 r0 hk0Bl hk0NotPend hbaseLt hIn).symm
      · exact Or.inl hIn
  · intro x hxV hxNe hxNotPi'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hxNotPi'
    by_cases hxPi : ∃ q ∈ ((b, w) :: rest), x ∈ blossomVertSet n s.blossoms q.1 ∧ x.1 ≠ q.2
    · obtain ⟨hxB, hxNeW⟩ := hpiDiff x hxPi hxNotPi'
      have hbSubK0 : blossomVertSet n s.blossoms b ⊆ blossomVertFinset n r0 := by
        rcases hlam.1 (n + k0.1) b hk0Act hbAct with hd | hsub1 | hsub2
        · exact (Finset.disjoint_left.mp hd (hVk0.symm ▸ hxV) hxB).elim
        · exact (hk0NotSubB hsub1).elim
        · exact hVk0 ▸ hsub2
      obtain ⟨hxNotTop, w0, hw0B, hw0NeW, hw0NotPi', hw0NotTop, hm1, hm2, hadj, htigh⟩ :=
        hdoneB.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 x (hVbEq' ▸ hxB) (hrbBase.symm ▸ hxNeW) (by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hxNotPi')
      have hw0NeBase : w0.1 ≠ r0.base := fun hEq ↦ by
        have hwInB : (⟨r0.base, hbaseLt⟩ : Fin n) ∈ blossomVertSet n s.blossoms b := by
          convert hVbEq'.symm ▸ hw0B using 1; exact Fin.ext hEq.symm
        have hwEq := hBaseCompat (b, w) List.mem_cons_self k0 r0 hk0Bl hk0NotPend hbaseLt hwInB
        exact hw0NeW (hrbBase.symm ▸ (hEq.trans hwEq.symm))
      exact ⟨hxNotTop, w0, hbSubK0 (hVbEq'.symm ▸ hw0B), hw0NeBase, hw0NotPi', hw0NotTop,
        hm1, hm2, hadj, htigh⟩
    · obtain ⟨hxNotTop, w0, hw0V, hw0NeBase, hw0NotPi, hw0NotTop, hm1, hm2, hadj, htigh⟩ :=
        hinnerP x hxV hxNe (by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hxPi)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw0NotPi
      have hxAg : x ∉ blossomVertSet n s.blossoms b ∨ x.1 = w := by
        by_cases hIn : x ∈ blossomVertSet n s.blossoms b
        · right; by_contra hne; exact hxPi ⟨(b, w), List.mem_cons_self, hIn, hne⟩
        · exact Or.inl hIn
      have hwAg : w0 ∉ blossomVertSet n s.blossoms b ∨ w0.1 = w := by
        by_cases hIn : w0 ∈ blossomVertSet n s.blossoms b
        · right; by_contra hne; exact hw0NotPi ⟨(b, w), List.mem_cons_self, hIn, hne⟩
        · exact Or.inl hIn
      exact ⟨hxNotTop, w0, hw0V, hw0NeBase,
        fun h ↦ hw0NotPi (hpiSub w0 (Finset.mem_filter.mp h).2), hw0NotTop,
        (hmateAgree x hxAg).trans hm1, (hmateAgree w0 hwAg).trans hm2, hadj, htigh⟩

/-- Case `j = 0` of `rerootStep`: `w` is already inside `r.sub[0]`, so only `r.base` and
`(childJ, w)` (if `childJ ≥ n`) are updated, with zero matching changes. -/
theorem rerootStep_preserves_zero {inst : MinWeightPMInst} {s : BlossomState}
    (hrun : BlossomRunningInv inst s)
    {topTasks : List (ℕ × ℕ)}
    (htopNonempty : ∀ q ∈ topTasks, (blossomVertSet inst.cost.length s.blossoms q.1).Nonempty)
    (htopDisj : ∀ i (hi : i < topTasks.length) j (hj : j < topTasks.length), i ≠ j →
      Disjoint (blossomVertSet inst.cost.length s.blossoms (topTasks[i]'hi).1)
        (blossomVertSet inst.cost.length s.blossoms (topTasks[j]'hj).1))
    {mate : List (Option ℕ)} {bl : List (Option BlossomRec)}
    {b w : ℕ} {rest : List (ℕ × ℕ)} {r : BlossomRec}
    (hinv : RerootWorkInv inst s topTasks mate bl ((b, w) :: rest))
    (hrS : s.blossoms.getD (b - inst.cost.length) none = some r)
    (hj0 : findIdxDefault r.sub (fun c ↦ blossomVerts inst.cost.length bl c w) = 0) :
    let n := inst.cost.length
    let childJ := r.sub.getD 0 0
    let bl' := listSet bl (b - n) (some { r with base := w })
    let tasks' := (if childJ < n then rest else (childJ, w) :: rest).take (2 * n)
    RerootWorkInv inst s topTasks mate bl' tasks' := by
  classical
  let n := inst.cost.length
  have hrunOrig : BlossomRunningInv inst s := hrun
  have hinvOrig : RerootWorkInv inst s topTasks mate bl ((b, w) :: rest) := hinv
  obtain ⟨_, hlen, hmValid, _, hrec, hlam, ⟨_, htightM, _, _⟩, _⟩ := hrun
  obtain ⟨hmLen, hblLen, hsame, htValid, htDisj, hpendBl, hpendMate, houtMate, houtBl,
    htopBase, hTopCompat, hBaseCompat, hTaskBaseOut, hdoneRec⟩ := hinv
  obtain ⟨hvertsEq, _, _, _⟩ := blossomVertSet_eq_of_same_verts hblLen hlen.2.2.1 hsame
  obtain ⟨hbGe, hbLt2, hbSomeS, ⟨hwLt, hwInB⟩, ⟨q0, hq0Top, hbSubQ0⟩⟩ :=
    htValid (b, w) List.mem_cons_self
  have hbnLt : b - n < n := by omega
  have hbEqAdd : n + (b - n) = b := by omega
  have hVbEq : blossomVertSet n s.blossoms b = blossomVertFinset n r :=
    blossomVertSet_of_some hbGe hrS
  have hwInR : (⟨w, hwLt⟩ : Fin n) ∈ blossomVertFinset n r := hVbEq ▸ hwInB
  obtain ⟨hz0, hzeven, hvlen, hoddV, hgeV, hgeS, hoddS, hndS, hbrLen, hsubAct,
    hsubDisj, hpart, hmaxSub, hbridges, hbase0, ⟨hbaseLt, hbaseIn, hbaseOut⟩,
    hinnerP, hnotSelf⟩ := hrec ⟨b - n, hbnLt⟩ r hrS
  let childJ := r.sub.getD 0 0
  let r' : BlossomRec := { r with base := w }
  let bl' := listSet bl (b - n) (some r')
  let rawTasks := if childJ < n then rest else (childJ, w) :: rest
  have hc0Mem : childJ ∈ r.sub := by
    dsimp only [childJ]; rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem (by omega)
  have hwInChildJ : (⟨w, hwLt⟩ : Fin n) ∈ blossomVertSet n s.blossoms childJ := by
    obtain ⟨c0, hc0, hwC0⟩ := (hpart ⟨w, hwLt⟩).mp hwInR
    have hexW : ∃ c ∈ r.sub, blossomVerts n bl c w = true :=
      ⟨c0, hc0, by rw [hvertsEq]; exact (Finset.mem_filter.mp hwC0).2⟩
    obtain ⟨hjLt, hjp, _⟩ := findIdxDefault_spec r.sub (fun c ↦ blossomVerts n bl c w) hexW
    have hp := hjp hjLt
    rw [hvertsEq] at hp
    have hcEq : r.sub[findIdxDefault r.sub fun c ↦ blossomVerts n bl c w]'hjLt = childJ := by
      dsimp only [childJ]; rw [List.getD_eq_getElem _ _ (by omega)]; congr 1
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcEq ▸ hp⟩
  have hbDisjRest : ∀ q ∈ rest,
      Disjoint (blossomVertSet n s.blossoms b) (blossomVertSet n s.blossoms q.1) := by
    intro q hq
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hq
    have hd := htDisj 0 (by simp) (i + 1) (by simp; omega) (by omega)
    simpa only [List.getElem_cons_zero, List.getElem_cons_succ] using hd
  have hrawValid : ∀ q ∈ rawTasks,
      n ≤ q.1 ∧ q.1 < 2 * n ∧ (s.blossoms.getD (q.1 - n) none).isSome = true ∧
      (∃ hw : q.2 < n, (⟨q.2, hw⟩ : Fin n) ∈ blossomVertSet n s.blossoms q.1) ∧
      (∃ q0 ∈ topTasks, blossomVertSet n s.blossoms q.1 ⊆ blossomVertSet n s.blossoms q0.1) := by
    intro q hq
    by_cases hcLt : childJ < n
    · rw [show rawTasks = rest by simp [rawTasks, hcLt]] at hq
      exact htValid q (List.mem_cons_of_mem _ hq)
    · rw [show rawTasks = (childJ, w) :: rest by simp [rawTasks, hcLt]] at hq
      rcases List.mem_cons.mp hq with rfl | hqR
      · rcases (hsubAct childJ hc0Mem).1 with hlt | ⟨hge, hlt2, hsome⟩
        · exact absurd hlt hcLt
        · exact ⟨hge, hlt2, hsome, ⟨hwLt, hwInChildJ⟩,
            ⟨q0, hq0Top, (hVbEq.symm ▸ (hsubAct childJ hc0Mem).2.1).trans hbSubQ0⟩⟩
      · exact htValid q (List.mem_cons_of_mem _ hqR)
  have hrawDisj : ∀ i (hi : i < rawTasks.length) j (hj : j < rawTasks.length), i ≠ j →
      Disjoint (blossomVertSet n s.blossoms (rawTasks[i]'hi).1)
        (blossomVertSet n s.blossoms (rawTasks[j]'hj).1) := by
    by_cases hcLt : childJ < n
    · simp only [rawTasks, hcLt, ↓reduceIte]
      intro i hi j hj hij
      have hd := htDisj (i + 1) (by simp; omega) (j + 1) (by simp; omega) (by omega)
      simpa only [List.getElem_cons_succ] using hd
    · simp only [rawTasks, hcLt, ↓reduceIte]
      intro i hi j hj hij
      cases i with
      | zero =>
        cases j with
        | zero => exact absurd rfl hij
        | succ j' =>
          have hmem : rest[j']'(by simp at hj; omega) ∈ rest := List.getElem_mem _
          exact Disjoint.mono_left (hVbEq.symm ▸ (hsubAct childJ hc0Mem).2.1) (hbDisjRest _ hmem)
      | succ i' =>
        cases j with
        | zero =>
          have hmem : rest[i']'(by simp at hi; omega) ∈ rest := List.getElem_mem _
          exact (Disjoint.mono_left (hVbEq.symm ▸ (hsubAct childJ hc0Mem).2.1)
            (hbDisjRest _ hmem)).symm
        | succ j' =>
          have hd := htDisj (i' + 1) (by simp at hi ⊢; omega) (j' + 1) (by simp at hj ⊢; omega)
            (by omega)
          simpa only [List.getElem_cons_succ] using hd
  have hrawLen : rawTasks.length < n :=
    length_disj_tasks_lt hrunOrig (fun q hq ↦ ⟨(hrawValid q hq).1, (hrawValid q hq).2.1,
      (hrawValid q hq).2.2.1⟩) hrawDisj
  have htasksEq : rawTasks.take (2 * n) = rawTasks := List.take_of_length_le (by omega)
  have hbl'Get : ∀ k : Fin n, bl'.getD k.1 none =
      if k.1 = b - n then some r' else bl.getD k.1 none := fun k ↦
    listSet_getD _ _ _ _ _ (hblLen.symm ▸ k.isLt)
  have hbl'Len : bl'.length = n := by dsimp only [bl']; rw [listSet_length, hblLen]
  have hsame' : ∀ k : Fin n,
      (bl'.getD k.1 none).isSome = (s.blossoms.getD k.1 none).isSome ∧
      ∀ r1 r0, bl'.getD k.1 none = some r1 → s.blossoms.getD k.1 none = some r0 →
        r1.z = r0.z ∧ r1.verts = r0.verts := by
    intro k
    rw [hbl'Get k]
    by_cases hk : k.1 = b - n
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hk), hk, hrS]
      refine ⟨rfl, fun r1 r0 h1 h0 ↦ ?_⟩
      injection h1 with h1'; injection h0 with h0'; subst h1' h0'; exact ⟨rfl, rfl⟩
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hk)]
      exact hsame k
  have hneRaw : ∀ q ∈ rawTasks, (blossomVertSet n s.blossoms q.1).Nonempty := fun q hq ↦
    activeBlossom_nonempty hrunOrig (Or.inr ⟨(hrawValid q hq).1, (hrawValid q hq).2.1,
      (hrawValid q hq).2.2.1⟩)
  have hneOld : ∀ q ∈ ((b, w) :: rest), (blossomVertSet n s.blossoms q.1).Nonempty := fun q hq ↦
    activeBlossom_nonempty hrunOrig (Or.inr ⟨(htValid q hq).1, (htValid q hq).2.1,
      (htValid q hq).2.2.1⟩)
  have hpendKSub : ∀ k : Fin n,
      ((s.blossoms.getD k.1 none).isSome = true ∧
        ∃ q ∈ rawTasks, blossomVertSet n s.blossoms (n + k.1) ⊆ blossomVertSet n s.blossoms q.1) →
      (k.1 ≠ b - n ∧
        (s.blossoms.getD k.1 none).isSome = true ∧
        ∃ q ∈ ((b, w) :: rest),
          blossomVertSet n s.blossoms (n + k.1) ⊆ blossomVertSet n s.blossoms q.1) := by
    rintro k ⟨hsome, q, hq, hsub⟩
    by_cases hqR : q ∈ rest
    · refine ⟨fun hEq ↦ ?_, hsome, q, List.mem_cons_of_mem _ hqR, hsub⟩
      obtain ⟨x, hx⟩ := activeBlossom_nonempty hrunOrig (Or.inr ⟨hbGe, hbLt2, hbSomeS⟩)
      have hEq' : n + k.1 = b := by omega
      exact Finset.disjoint_left.mp (hbDisjRest q hqR) hx (hsub (hEq'.symm ▸ hx))
    · have hcGe : ¬ childJ < n := by
        intro hcLt; rw [show rawTasks = rest by simp [rawTasks, hcLt]] at hq; exact hqR hq
      rw [show rawTasks = (childJ, w) :: rest by simp [rawTasks, hcGe]] at hq
      have hqEq : q = (childJ, w) := (List.mem_cons.mp hq).resolve_right hqR
      subst hqEq
      have hsubB : blossomVertSet n s.blossoms (n + k.1) ⊆ blossomVertSet n s.blossoms b :=
        hsub.trans (hVbEq.symm ▸ (hsubAct childJ hc0Mem).2.1)
      refine ⟨fun hEq ↦ ?_, hsome, (b, w), List.mem_cons_self, hsubB⟩
      have hEq' : n + k.1 = b := by omega
      rw [hEq', hVbEq] at hsub
      exact (hsubAct childJ hc0Mem).2.2 hsub
  have hpiSub : ∀ x : Fin n,
      (∃ q ∈ rawTasks, x ∈ blossomVertSet n s.blossoms q.1 ∧ x.1 ≠ q.2) →
      (∃ q ∈ ((b, w) :: rest), x ∈ blossomVertSet n s.blossoms q.1 ∧ x.1 ≠ q.2) := by
    rintro x ⟨q, hq, hxQ, hxNe⟩
    by_cases hqR : q ∈ rest
    · exact ⟨q, List.mem_cons_of_mem _ hqR, hxQ, hxNe⟩
    · have hcGe : ¬ childJ < n := by
        intro hcLt; rw [show rawTasks = rest by simp [rawTasks, hcLt]] at hq; exact hqR hq
      rw [show rawTasks = (childJ, w) :: rest by simp [rawTasks, hcGe]] at hq
      have hqEq : q = (childJ, w) := (List.mem_cons.mp hq).resolve_right hqR
      subst hqEq
      exact ⟨(b, w), List.mem_cons_self, hVbEq.symm ▸ (hsubAct childJ hc0Mem).2.1 hxQ, hxNe⟩
  have hpiDiff : ∀ x : Fin n,
      (∃ q ∈ ((b, w) :: rest), x ∈ blossomVertSet n s.blossoms q.1 ∧ x.1 ≠ q.2) →
      ¬ (∃ q ∈ rawTasks, x ∈ blossomVertSet n s.blossoms q.1 ∧ x.1 ≠ q.2) →
      x ∈ blossomVertSet n s.blossoms b ∧ x.1 ≠ w := by
    rintro x ⟨q, hq, hxQ, hxNe⟩ hnot
    rcases List.mem_cons.mp hq with rfl | hqR
    · exact ⟨hxQ, hxNe⟩
    · exfalso
      have hqIn : q ∈ rawTasks := by
        dsimp only [rawTasks]; split_ifs
        · exact hqR
        · exact List.mem_cons_of_mem _ hqR
      exact hnot ⟨q, hqIn, hxQ, hxNe⟩
  have heffEq : ∀ c, ¬ blossomVertSet n s.blossoms c ⊂ blossomVertSet n s.blossoms b →
      effBase n rawTasks bl' c = effBase n ((b, w) :: rest) bl c := by
    intro c hcNotSS
    by_cases hcb : c = b
    · rw [hcb, effBase_eq_of_mem hneOld htDisj List.mem_cons_self, effBase_eq_of_not_mem]
      · simp only [blossomBase_eq]
        rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega)), hbl'Get ⟨b - n, hbnLt⟩,
          ite_eq_left_of_eq_true _ _ (eq_true rfl)]
      · intro q hq heq
        by_cases hqR : q ∈ rest
        · obtain ⟨x, hx⟩ := activeBlossom_nonempty hrunOrig (Or.inr ⟨hbGe, hbLt2, hbSomeS⟩)
          exact Finset.disjoint_left.mp (hbDisjRest q hqR) hx (heq ▸ hx)
        · have hcGe : ¬ childJ < n := by
            intro hcLt; rw [show rawTasks = rest by simp [rawTasks, hcLt]] at hq; exact hqR hq
          rw [show rawTasks = (childJ, w) :: rest by simp [rawTasks, hcGe]] at hq
          have hqEq : q = (childJ, w) := (List.mem_cons.mp hq).resolve_right hqR
          subst hqEq; exact hnotSelf (by
            dsimp only at heq; rw [← hbEqAdd] at heq; exact heq ▸ hc0Mem)
    · by_cases hcRest : ∃ q ∈ rest, q.1 = c
      · obtain ⟨q, hqR, rfl⟩ := hcRest
        have hqIn : q ∈ rawTasks := by
          dsimp only [rawTasks]; split_ifs
          · exact hqR
          · exact List.mem_cons_of_mem _ hqR
        rw [effBase_eq_of_mem hneRaw hrawDisj hqIn,
          effBase_eq_of_mem hneOld htDisj (List.mem_cons_of_mem _ hqR)]
      · push Not at hcRest
        have hcNotRaw : ∀ q ∈ rawTasks, q.1 ≠ c := by
          intro q hq heq
          by_cases hqR : q ∈ rest
          · exact hcRest q hqR heq
          · have hcGe : ¬ childJ < n := by
              intro hcLt; rw [show rawTasks = rest by simp [rawTasks, hcLt]] at hq; exact hqR hq
            rw [show rawTasks = (childJ, w) :: rest by simp [rawTasks, hcGe]] at hq
            have hqEq : q = (childJ, w) := (List.mem_cons.mp hq).resolve_right hqR
            subst hqEq; dsimp only at heq; subst heq
            exact hcNotSS (hVbEq.symm ▸ (hsubAct childJ hc0Mem).2)
        have hcNotOld : ∀ q ∈ ((b, w) :: rest), q.1 ≠ c := by
          intro q hq
          rcases List.mem_cons.mp hq with rfl | hqR
          · exact Ne.symm hcb
          · exact hcRest q hqR
        rw [effBase_eq_of_not_mem hcNotRaw, effBase_eq_of_not_mem hcNotOld]
        simp only [blossomBase_eq]
        split_ifs with hlt
        · rfl
        · by_cases hcn : c - n < n
          · rw [hbl'Get ⟨c - n, hcn⟩, ite_eq_right_of_eq_false _ _ (eq_false (by
              dsimp only [n] at *; omega))]
          · rw [List.getD_eq_default _ _ (by rw [hbl'Len]; omega),
              List.getD_eq_default _ _ (by rw [hblLen]; omega)]
  have heffChildJ : effBase n rawTasks bl' childJ = w := by
    by_cases hcLt : childJ < n
    · rw [effBase_eq_of_not_mem]
      · simp only [blossomBase_eq]; rw [ite_eq_left_of_eq_true _ _ (eq_true hcLt)]
        exact ((mem_blossomVertSet_of_lt hcLt ⟨w, hwLt⟩).mp hwInChildJ).symm
      · intro q hq heq
        have := (hrawValid q hq).1; omega
    · exact effBase_eq_of_mem hneRaw hrawDisj (by simp [rawTasks, hcLt])
  have heffOtherSub : ∀ i (hi : i < r.sub.length), 0 < i →
      effBase n rawTasks bl' (r.sub[i]'hi) = blossomBase n s.blossoms (r.sub[i]'hi) := by
    intro i hi hiPos
    have hdisjJ : Disjoint (blossomVertSet n s.blossoms (r.sub[i]'hi))
        (blossomVertSet n s.blossoms childJ) := by
      have hc0Eq : r.sub[0]'(by omega) = childJ := by
        dsimp only [childJ]; rw [List.getD_eq_getElem _ _ (by omega)]
      rw [← hc0Eq]; exact hsubDisj i hi 0 (by omega) (by omega)
    rw [effBase_eq_of_not_mem]
    · simp only [blossomBase_eq]
      split_ifs with hlt
      · rfl
      · have hact := (hsubAct _ (List.getElem_mem hi)).1
        have hlt2 : r.sub[i]'hi < 2 * n := lt_two_mul_of_isActiveBlossom hact
        have hneB : r.sub[i]'hi ≠ b := fun hEq ↦
          hnotSelf (hbEqAdd.symm ▸ (hEq ▸ List.getElem_mem hi))
        have hgetEq : bl'.getD (r.sub[i]'hi - n) none =
            s.blossoms.getD (r.sub[i]'hi - n) none := by
          rw [hbl'Get ⟨r.sub[i]'hi - n, by omega⟩,
            ite_eq_right_of_eq_false _ _ (eq_false (by dsimp only [n] at *; omega))]
          exact hpendBl ⟨r.sub[i]'hi - n, by omega⟩ (by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            rcases hact with h1 | ⟨_, _, hsome⟩
            · omega
            · refine ⟨hsome, (b, w), List.mem_cons_self, ?_⟩
              have hadd : n + (r.sub[i]'hi - n) = r.sub[i]'hi := by omega
              rw [hadd]; exact hVbEq.symm ▸ (hsubAct _ (List.getElem_mem hi)).2.1)
        rw [hgetEq]
    · intro q hq heq
      by_cases hqR : q ∈ rest
      · obtain ⟨x, hx⟩ := activeBlossom_nonempty hrunOrig (hsubAct _ (List.getElem_mem hi)).1
        exact Finset.disjoint_left.mp (hbDisjRest q hqR)
          (hVbEq.symm ▸ (hsubAct _ (List.getElem_mem hi)).2.1 hx) (heq ▸ hx)
      · have hcGe : ¬ childJ < n := by
          intro hcLt; rw [show rawTasks = rest by simp [rawTasks, hcLt]] at hq; exact hqR hq
        rw [show rawTasks = (childJ, w) :: rest by simp [rawTasks, hcGe]] at hq
        have hqEq : q = (childJ, w) := (List.mem_cons.mp hq).resolve_right hqR
        subst hqEq; dsimp only at heq
        obtain ⟨x, hx⟩ := activeBlossom_nonempty hrunOrig (hsubAct _ (List.getElem_mem hi)).1
        exact Finset.disjoint_left.mp hdisjJ hx (heq ▸ hx)
  have hnoTopInnerB : ∀ x : Fin n, x ∈ blossomVertSet n s.blossoms b → x.1 ≠ w →
      ∀ qt ∈ topTasks, x.1 ≠ qt.2 := by
    intro x hxB hxNe qt hqt heq
    have hwEq := hTopCompat (b, w) List.mem_cons_self qt hqt (heq ▸ x.isLt)
      (by convert hxB using 1; exact Fin.ext heq.symm)
    exact hxNe (heq.trans hwEq.symm)
  have hdoneB : RerootDoneRec inst s topTasks mate bl' rawTasks ⟨b - n, hbnLt⟩ r' := by
    refine ⟨hz0, hzeven, hvlen, hoddV, hgeV, hgeS, hoddS, hndS, hbrLen, hsubAct, hsubDisj,
      hpart, hmaxSub, ?_, ?_, ?_, ?_, hnotSelf⟩
    · intro t ht
      have htR : t < r.sub.length := ht
      obtain ⟨hu, hv, h1, h2, hadj, htigh, hoddT⟩ := hbridges t htR
      refine ⟨hu, hv, h1, h2, hadj, htigh, fun hodd ↦ ?_⟩
      obtain ⟨he1, he2, hm1⟩ := hoddT hodd
      have htPos : 0 < t := by omega
      have ht1Lt : t + 1 < r.sub.length := by obtain ⟨m, hm⟩ := hoddS; omega
      have hmod : (t + 1) % r.sub.length = t + 1 := Nat.mod_eq_of_lt ht1Lt
      have hdisj1 : Disjoint (blossomVertSet n s.blossoms (r.sub[t]'ht))
          (blossomVertSet n s.blossoms childJ) := by
        have hc0Eq : r.sub[0]'(by omega) = childJ := by
          dsimp only [childJ]; rw [List.getD_eq_getElem _ _ (by omega)]
        rw [← hc0Eq]; exact hsubDisj t ht 0 (by omega) (by omega)
      have hdisj2 : Disjoint (blossomVertSet n s.blossoms (r.sub[t + 1]'ht1Lt))
          (blossomVertSet n s.blossoms childJ) := by
        have hc0Eq : r.sub[0]'(by omega) = childJ := by
          dsimp only [childJ]; rw [List.getD_eq_getElem _ _ (by omega)]
        rw [← hc0Eq]; exact hsubDisj (t + 1) ht1Lt 0 (by omega) (by omega)
      have huNeW : (r.bridge.getD t (0, 0)).1 ≠ w := fun hEq ↦
        Finset.disjoint_left.mp hdisj1 (by rw [← List.getD_eq_getElem _ 0 ht]; exact h1)
          (by convert hwInChildJ using 1; exact Fin.ext hEq)
      have hvNeW : (r.bridge.getD t (0, 0)).2 ≠ w := fun hEq ↦
        Finset.disjoint_left.mp hdisj2
          (by rw [← List.getD_eq_getElem _ 0 ht1Lt, ← hmod]; exact h2)
          (by convert hwInChildJ using 1; exact Fin.ext hEq)
      have huInB : (⟨(r.bridge.getD t (0, 0)).1, hu⟩ : Fin n) ∈ blossomVertSet n s.blossoms b :=
        hVbEq.symm ▸ (hpart _).mpr ⟨_, by
          rw [List.getD_eq_getElem _ _ ht]; exact List.getElem_mem ht, h1⟩
      have hvInB : (⟨(r.bridge.getD t (0, 0)).2, hv⟩ : Fin n) ∈ blossomVertSet n s.blossoms b :=
        hVbEq.symm ▸ (hpart _).mpr ⟨_, by
          rw [hmod, List.getD_eq_getElem _ _ ht1Lt]; exact List.getElem_mem ht1Lt, h2⟩
      have hm1' : mate.getD (r.bridge.getD t (0, 0)).1 none = some (r.bridge.getD t (0, 0)).2 := by
        rw [hpendMate ⟨_, hu⟩ (by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨(b, w), List.mem_cons_self, huInB, huNeW⟩)]
        exact hm1
      obtain ⟨_, _, hsym⟩ := hmValid.2 ⟨_, hu⟩ _ hm1
      have hm2' : mate.getD (r.bridge.getD t (0, 0)).2 none = some (r.bridge.getD t (0, 0)).1 := by
        rw [hpendMate ⟨_, hv⟩ (by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨(b, w), List.mem_cons_self, hvInB, hvNeW⟩)]
        exact hsym
      refine ⟨by rw [List.getD_eq_getElem _ _ ht, heffOtherSub t ht htPos,
            ← List.getD_eq_getElem _ 0 ht]; exact he1,
        by rw [hmod, List.getD_eq_getElem _ _ ht1Lt, heffOtherSub (t + 1) ht1Lt (by omega),
            ← List.getD_eq_getElem _ 0 ht1Lt, ← hmod]; exact he2,
        fun htop ↦ ?_, fun htop ↦ ?_, hm1', hm2'⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at htop
        obtain ⟨qt, hqt, heq⟩ := htop; exact hnoTopInnerB _ huInB huNeW qt hqt heq
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at htop
        obtain ⟨qt, hqt, heq⟩ := htop; exact hnoTopInnerB _ hvInB hvNeW qt hqt heq
    · exact heffChildJ.symm
    · refine ⟨hwLt, hwInR, fun hnt x hxR hmwx ↦ ?_⟩
      obtain ⟨z, hzOut, hmz⟩ := hTaskBaseOut (b, w) List.mem_cons_self hwLt hnt
      rw [hmz] at hmwx
      exact hzOut (Fin.ext (Option.some.inj hmwx) ▸ (hVbEq.symm ▸ hxR))
    · intro x hxR hxNeW hxNotPi'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hxNotPi'
      have hxNotChildJ : x ∉ blossomVertSet n s.blossoms childJ := by
        intro hxJ
        by_cases hcLt : childJ < n
        · exact hxNeW (((mem_blossomVertSet_of_lt hcLt x).mp hxJ).trans
            ((mem_blossomVertSet_of_lt hcLt ⟨w, hwLt⟩).mp hwInChildJ).symm)
        · exact hxNotPi' ⟨(childJ, w), by simp [rawTasks, hcLt], hxJ, hxNeW⟩
      have hxNeBase : x.1 ≠ r.base := by
        intro hEq
        have hc0In : (⟨r.base, hbaseLt⟩ : Fin n) ∈ blossomVertSet n s.blossoms childJ := by
          rcases (hsubAct childJ hc0Mem).1 with hlt | ⟨hge, _, hsome⟩
          · rw [mem_blossomVertSet_of_lt hlt]
            have hb0 : blossomBase n s.blossoms childJ = childJ := by
              simp only [blossomBase_eq]; rw [ite_eq_left_of_eq_true _ _ (eq_true hlt)]
            exact hbase0.trans hb0
          · obtain ⟨rc0, hrc0⟩ := Option.isSome_iff_exists.mp hsome
            have hb0 : blossomBase n s.blossoms childJ = rc0.base := by
              simp only [blossomBase_eq]
              rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega)), hrc0]
            have hbaseR0 := (hrec ⟨childJ - n, by
              have := lt_two_mul_of_isActiveBlossom (hsubAct childJ hc0Mem).1; omega⟩
              rc0 hrc0).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
            obtain ⟨_, hIn0, _⟩ := hbaseR0
            rw [blossomVertSet_of_some hge hrc0]
            convert hIn0 using 1; exact Fin.ext (hbase0.trans hb0)
        exact hxNotChildJ (by convert hc0In using 1; exact Fin.ext hEq)
      obtain ⟨w0, hw0R, hmxw⟩ := hinnerP x hxR hxNeBase
      obtain ⟨_, hadj, hsym⟩ := hmValid.2 x w0.1 hmxw
      have hw0NotChildJ : w0 ∉ blossomVertSet n s.blossoms childJ := by
        intro hw0J
        have hw0Base : w0.1 = r.base := by
          rcases (hsubAct childJ hc0Mem).1 with hlt | ⟨hge, _, hsome⟩
          · have hb0 : blossomBase n s.blossoms childJ = childJ := by
              simp only [blossomBase_eq]; rw [ite_eq_left_of_eq_true _ _ (eq_true hlt)]
            exact ((mem_blossomVertSet_of_lt hlt w0).mp hw0J).trans (hb0.symm.trans hbase0.symm)
          · obtain ⟨rc0, hrc0⟩ := Option.isSome_iff_exists.mp hsome
            have hb0 : blossomBase n s.blossoms childJ = rc0.base := by
              simp only [blossomBase_eq]
              rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega)), hrc0]
            rw [hbase0, hb0]
            by_contra hne
            have hinner0 := (hrec ⟨childJ - n, by
              have := lt_two_mul_of_isActiveBlossom (hsubAct childJ hc0Mem).1; omega⟩
              rc0 hrc0).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
            obtain ⟨z, hz0', hmwz⟩ := hinner0 w0 ((blossomVertSet_of_some hge hrc0) ▸ hw0J) hne
            rw [hsym] at hmwz
            have hxz : x = z := Fin.ext (Option.some.inj hmwz)
            exact hxNotChildJ ((blossomVertSet_of_some hge hrc0).symm ▸ (hxz ▸ hz0'))
        exact hbaseOut x hxR (hw0Base ▸ hsym)
      have hw0NeW : w0.1 ≠ w := fun hEq ↦
        hw0NotChildJ (by convert hwInChildJ using 1; exact Fin.ext hEq)
      have hw0NotPi' : w0 ∉ Finset.univ.filter fun y : Fin n ↦
          ∃ q ∈ rawTasks, y ∈ blossomVertSet n s.blossoms q.1 ∧ y.1 ≠ q.2 := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_exists, not_and]
        intro q hq hw0Q _
        by_cases hqR : q ∈ rest
        · exact Finset.disjoint_left.mp (hbDisjRest q hqR) (hVbEq.symm ▸ hw0R) hw0Q
        · have hcGe : ¬ childJ < n := by
            intro hcLt; rw [show rawTasks = rest by simp [rawTasks, hcLt]] at hq; exact hqR hq
          rw [show rawTasks = (childJ, w) :: rest by simp [rawTasks, hcGe]] at hq
          have hqEq : q = (childJ, w) := (List.mem_cons.mp hq).resolve_right hqR
          subst hqEq; exact hw0NotChildJ hw0Q
      have hxMate := hpendMate x (by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨(b, w), List.mem_cons_self, hVbEq.symm ▸ hxR, hxNeW⟩)
      have hw0Mate := hpendMate w0 (by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨(b, w), List.mem_cons_self, hVbEq.symm ▸ hw0R, hw0NeW⟩)
      refine ⟨fun htop ↦ ?_, w0, hw0R, hw0NeW, hw0NotPi', fun htop ↦ ?_,
        hxMate.trans hmxw, hw0Mate.trans hsym, hadj, htightM x w0 hmxw⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at htop
        obtain ⟨qt, hqt, heq⟩ := htop; exact hnoTopInnerB x (hVbEq.symm ▸ hxR) hxNeW qt hqt heq
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at htop
        obtain ⟨qt, hqt, heq⟩ := htop; exact hnoTopInnerB w0 (hVbEq.symm ▸ hw0R) hw0NeW qt hqt heq
  dsimp only
  rw [show ((if childJ < n then rest else (childJ, w) :: rest).take (2 * n)) = rawTasks from
    htasksEq]
  refine ⟨hmLen, hbl'Len, hsame', hrawValid, hrawDisj, ?_, ?_, houtMate, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
    obtain ⟨hkNe, hkOld⟩ := hpendKSub k hk
    rw [hbl'Get k, ite_eq_right_of_eq_false _ _ (eq_false hkNe)]
    exact hpendBl k (by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hkOld)
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    exact hpendMate x (by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hpiSub x hx)
  · intro k hkOut
    have hkNe : k.1 ≠ b - n := fun hEq ↦ by
      have hEq' : n + k.1 = b := by omega
      exact hkOut q0 hq0Top (hEq'.symm ▸ hbSubQ0)
    rw [hbl'Get k, ite_eq_right_of_eq_false _ _ (eq_false hkNe)]
    exact houtBl k hkOut
  · intro qt hqt
    have hnotSS : ¬ blossomVertSet n s.blossoms qt.1 ⊂ blossomVertSet n s.blossoms b := by
      intro hss
      obtain ⟨x, hxQt⟩ := htopNonempty qt hqt
      have hxQ0 : x ∈ blossomVertSet n s.blossoms q0.1 := hbSubQ0 (hss.1 hxQt)
      obtain ⟨i1, hi1, h1⟩ := List.getElem_of_mem hqt
      obtain ⟨i2, hi2, h2⟩ := List.getElem_of_mem hq0Top
      have hiEq : i1 = i2 := by
        by_contra hne
        exact Finset.disjoint_left.mp (htopDisj i1 hi1 i2 hi2 hne) (h1.symm ▸ hxQt) (h2.symm ▸ hxQ0)
      have hqtEq : qt = q0 := by subst hiEq; exact h1.symm.trans h2
      subst hqtEq; exact hss.2 hbSubQ0
    exact (heffEq qt.1 hnotSS).trans (htopBase qt hqt)
  · intro q hq qt hqt hwt hmem
    by_cases hqR : q ∈ rest
    · exact hTopCompat q (List.mem_cons_of_mem _ hqR) qt hqt hwt hmem
    · have hcGe : ¬ childJ < n := by
        intro hcLt; rw [show rawTasks = rest by simp [rawTasks, hcLt]] at hq; exact hqR hq
      rw [show rawTasks = (childJ, w) :: rest by simp [rawTasks, hcGe]] at hq
      have hqEq : q = (childJ, w) := (List.mem_cons.mp hq).resolve_right hqR
      subst hqEq
      exact hTopCompat (b, w) List.mem_cons_self qt hqt hwt
        (hVbEq.symm ▸ (hsubAct childJ hc0Mem).2.1 hmem)
  · intro q hq k0 r0 hk0Bl' hk0NotPend' hb0Lt hb0InQ
    by_cases hk0B : k0.1 = b - n
    · rw [hbl'Get k0, ite_eq_left_of_eq_true _ _ (eq_true hk0B)] at hk0Bl'
      injection hk0Bl' with hr0Eq; subst hr0Eq
      by_cases hqR : q ∈ rest
      · exact (Finset.disjoint_left.mp (hbDisjRest q hqR)
          (by convert hwInB using 1) hb0InQ).elim
      · have hcGe : ¬ childJ < n := by
          intro hcLt; rw [show rawTasks = rest by simp [rawTasks, hcLt]] at hq; exact hqR hq
        rw [show rawTasks = (childJ, w) :: rest by simp [rawTasks, hcGe]] at hq
        have hqEq : q = (childJ, w) := (List.mem_cons.mp hq).resolve_right hqR
        subst hqEq; rfl
    · rw [hbl'Get k0, ite_eq_right_of_eq_false _ _ (eq_false hk0B)] at hk0Bl'
      by_cases hk0PendOld : k0 ∈ Finset.univ.filter fun k : Fin n ↦
          (s.blossoms.getD k.1 none).isSome = true ∧
          ∃ q ∈ ((b, w) :: rest),
            blossomVertSet n s.blossoms (n + k.1) ⊆ blossomVertSet n s.blossoms q.1
      · exfalso
        have hk0S : s.blossoms.getD k0.1 none = some r0 := (hpendBl k0 hk0PendOld).symm.trans hk0Bl'
        obtain ⟨_, q1, hq1, hk0SubQ1⟩ := (Finset.mem_filter.mp hk0PendOld).2
        rcases List.mem_cons.mp hq1 with rfl | hq1R
        · have hactK0 : IsActiveBlossom n s.blossoms (n + k0.1) :=
            Or.inr ⟨Nat.le_add_right n k0.1, by omega, by rw [Nat.add_sub_cancel_left, hk0S]; rfl⟩
          have hk0SS : blossomVertSet n s.blossoms (n + k0.1) ⊂ blossomVertFinset n r := by
            rw [Finset.ssubset_iff_subset_ne]
            refine ⟨hVbEq ▸ hk0SubQ1, fun heq ↦ hk0B ?_⟩
            have := hlam.2.1 (n + k0.1) b hactK0 (Or.inr ⟨hbGe, hbLt2, hbSomeS⟩)
              (heq.trans hVbEq.symm)
            omega
          obtain ⟨c, hcSub, hk0SubC⟩ := hmaxSub (n + k0.1) hactK0 hk0SS
          have hcNeJ : c ≠ childJ := by
            intro heq; subst heq
            have hcGe : ¬ childJ < n := by
              intro hlt
              have hcard := Finset.card_le_card hk0SubC
              rw [blossomVertSet_singleton hlt] at hcard
              have hVk0 := blossomVertSet_of_some (Nat.le_add_right n k0.1)
                (by rw [Nat.add_sub_cancel_left]; exact hk0S)
              have hge3 := (hrec k0 r0 hk0S).2.2.2.2.1
              rw [hVk0] at hcard; simp at hcard; dsimp only [n] at hcard; omega
            apply hk0NotPend'
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨by rw [hk0S]; rfl, (childJ, w), by simp [rawTasks, hcGe], hk0SubC⟩
          have hVk0 := blossomVertSet_of_some (Nat.le_add_right n k0.1)
            (by rw [Nat.add_sub_cancel_left]; exact hk0S)
          obtain ⟨_, hb0InR0, _⟩ := (hrec k0 r0 hk0S).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
          have hb0InC : (⟨r0.base, hb0Lt⟩ : Fin n) ∈ blossomVertSet n s.blossoms c :=
            hk0SubC (hVk0.symm ▸ hb0InR0)
          by_cases hqR : q ∈ rest
          · exact Finset.disjoint_left.mp (hbDisjRest q hqR)
              (hVbEq.symm ▸ (hsubAct c hcSub).2.1 hb0InC) hb0InQ
          · have hcGe : ¬ childJ < n := by
              intro hcLt; rw [show rawTasks = rest by simp [rawTasks, hcLt]] at hq; exact hqR hq
            rw [show rawTasks = (childJ, w) :: rest by simp [rawTasks, hcGe]] at hq
            have hqEq : q = (childJ, w) := (List.mem_cons.mp hq).resolve_right hqR
            subst hqEq
            obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hcSub
            have hiPos : 0 < i := by
              by_contra h0
              have hi0 : i = 0 := by omega
              subst hi0
              exact hcNeJ (by dsimp only [childJ]; exact (List.getD_eq_getElem _ _ hi).symm)
            have hc0Eq : r.sub[0]'(by omega) = childJ := by
              dsimp only [childJ]; rw [List.getD_eq_getElem _ _ (by omega)]
            exact Finset.disjoint_left.mp (hsubDisj i hi 0 (by omega) (by omega))
              hb0InC (hc0Eq.symm ▸ hb0InQ)
        · apply hk0NotPend'
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨by rw [hk0S]; rfl, q1, by dsimp only [rawTasks]; split_ifs <;>
            [exact hq1R; exact List.mem_cons_of_mem _ hq1R], hk0SubQ1⟩
      · by_cases hqR : q ∈ rest
        · exact hBaseCompat q (List.mem_cons_of_mem _ hqR) k0 r0 hk0Bl' hk0PendOld hb0Lt hb0InQ
        · have hcGe : ¬ childJ < n := by
            intro hcLt; rw [show rawTasks = rest by simp [rawTasks, hcLt]] at hq; exact hqR hq
          rw [show rawTasks = (childJ, w) :: rest by simp [rawTasks, hcGe]] at hq
          have hqEq : q = (childJ, w) := (List.mem_cons.mp hq).resolve_right hqR
          subst hqEq
          exact hBaseCompat (b, w) List.mem_cons_self k0 r0 hk0Bl' hk0PendOld hb0Lt
            (hVbEq.symm ▸ (hsubAct childJ hc0Mem).2.1 hb0InQ)
  · intro q hq hqw hnt
    by_cases hqR : q ∈ rest
    · exact hTaskBaseOut q (List.mem_cons_of_mem _ hqR) hqw hnt
    · have hcGe : ¬ childJ < n := by
        intro hcLt; rw [show rawTasks = rest by simp [rawTasks, hcLt]] at hq; exact hqR hq
      rw [show rawTasks = (childJ, w) :: rest by simp [rawTasks, hcGe]] at hq
      have hqEq : q = (childJ, w) := (List.mem_cons.mp hq).resolve_right hqR
      subst hqEq
      obtain ⟨z, hzOut, hmz⟩ := hTaskBaseOut (b, w) List.mem_cons_self hqw hnt
      exact ⟨z, fun hzC ↦ hzOut (hVbEq.symm ▸ (hsubAct childJ hc0Mem).2.1 hzC), hmz⟩
  · intro k0 r0 hk0Bl' hk0NotPend'
    by_cases hk0B : k0.1 = b - n
    · rw [hbl'Get k0, ite_eq_left_of_eq_true _ _ (eq_true hk0B)] at hk0Bl'
      injection hk0Bl' with hr0Eq; subst hr0Eq
      have hkEq : k0 = ⟨b - n, hbnLt⟩ := Fin.ext hk0B
      subst hkEq; exact hdoneB
    · rw [hbl'Get k0, ite_eq_right_of_eq_false _ _ (eq_false hk0B)] at hk0Bl'
      by_cases hk0PendOld : k0 ∈ Finset.univ.filter fun k : Fin n ↦
          (s.blossoms.getD k.1 none).isSome = true ∧
          ∃ q ∈ ((b, w) :: rest),
            blossomVertSet n s.blossoms (n + k.1) ⊆ blossomVertSet n s.blossoms q.1
      · have hk0S : s.blossoms.getD k0.1 none = some r0 := (hpendBl k0 hk0PendOld).symm.trans hk0Bl'
        obtain ⟨_, q1, hq1, hk0SubQ1⟩ := (Finset.mem_filter.mp hk0PendOld).2
        have hk0SubB : blossomVertSet n s.blossoms (n + k0.1) ⊆ blossomVertSet n s.blossoms b := by
          rcases List.mem_cons.mp hq1 with rfl | hq1R
          · exact hk0SubQ1
          · exfalso; apply hk0NotPend'
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨by rw [hk0S]; rfl, q1, by dsimp only [rawTasks]; split_ifs <;>
              [exact hq1R; exact List.mem_cons_of_mem _ hq1R], hk0SubQ1⟩
        have hactK0 : IsActiveBlossom n s.blossoms (n + k0.1) :=
          Or.inr ⟨Nat.le_add_right n k0.1, by omega, by rw [Nat.add_sub_cancel_left, hk0S]; rfl⟩
        have hk0SS : blossomVertSet n s.blossoms (n + k0.1) ⊂ blossomVertFinset n r := by
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨hVbEq ▸ hk0SubB, fun heq ↦ hk0B ?_⟩
          have := hlam.2.1 (n + k0.1) b hactK0 (Or.inr ⟨hbGe, hbLt2, hbSomeS⟩)
            (heq.trans hVbEq.symm)
          omega
        obtain ⟨c, hcSub, hk0SubC⟩ := hmaxSub (n + k0.1) hactK0 hk0SS
        have hcNeJ : c ≠ childJ := by
          intro heq; subst heq
          have hcGe : ¬ childJ < n := by
            intro hlt
            have hcard := Finset.card_le_card hk0SubC
            rw [blossomVertSet_singleton hlt] at hcard
            have hVk0 := blossomVertSet_of_some (Nat.le_add_right n k0.1)
              (by rw [Nat.add_sub_cancel_left]; exact hk0S)
            have hge3 := (hrec k0 r0 hk0S).2.2.2.2.1
            rw [hVk0] at hcard; simp at hcard; dsimp only [n] at hcard; omega
          apply hk0NotPend'
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨by rw [hk0S]; rfl, (childJ, w), by simp [rawTasks, hcGe], hk0SubC⟩
        have hdisjJ : Disjoint (blossomVertSet n s.blossoms c)
            (blossomVertSet n s.blossoms childJ) := by
          obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hcSub
          have hiPos : 0 < i := by
            by_contra h0
            have hi0 : i = 0 := by omega
            subst hi0
            exact hcNeJ (by dsimp only [childJ]; exact (List.getD_eq_getElem _ _ hi).symm)
          have hc0Eq : r.sub[0]'(by omega) = childJ := by
            dsimp only [childJ]; rw [List.getD_eq_getElem _ _ (by omega)]
          rw [← hc0Eq]; exact hsubDisj i hi 0 (by omega) (by omega)
        have hVk0 := blossomVertSet_of_some (Nat.le_add_right n k0.1)
          (by rw [Nat.add_sub_cancel_left]; exact hk0S)
        refine reroot_doneRec_of_untouched_sub hrunOrig hk0S ?_ ?_ ?_ ?_
        · intro q' hq'
          by_cases hqR : q' ∈ rest
          · exact Disjoint.mono_left hk0SubB (hbDisjRest q' hqR)
          · have hcGe : ¬ childJ < n := by
              intro hcLt; rw [show rawTasks = rest by simp [rawTasks, hcLt]] at hq'; exact hqR hq'
            rw [show rawTasks = (childJ, w) :: rest by simp [rawTasks, hcGe]] at hq'
            have hqEq : q' = (childJ, w) := (List.mem_cons.mp hq').resolve_right hqR
            subst hqEq; exact Disjoint.mono_left hk0SubC hdisjJ
        · intro x hxR0 qt hqt
          have hxB : x ∈ blossomVertSet n s.blossoms b := hk0SubB (hVk0.symm ▸ hxR0)
          have hxNeW : x.1 ≠ w := fun hEq ↦
            Finset.disjoint_left.mp hdisjJ (hk0SubC (hVk0.symm ▸ hxR0))
              (by convert hwInChildJ using 1; exact Fin.ext hEq)
          exact hnoTopInnerB x hxB hxNeW qt hqt
        · intro c0 hc0
          have hc0Act := ((hrec k0 r0 hk0S).2.2.2.2.2.2.2.2.2.1 c0 hc0).1
          have hc0SubB : blossomVertSet n s.blossoms c0 ⊆ blossomVertSet n s.blossoms b :=
            ((hVk0.symm ▸ ((hrec k0 r0 hk0S).2.2.2.2.2.2.2.2.2.1 c0 hc0).2.1)).trans hk0SubB
          have hc0NeB : c0 ≠ b := fun heq ↦ by
            have hss := ((hrec k0 r0 hk0S).2.2.2.2.2.2.2.2.2.1 c0 hc0).2
            rw [heq] at hss
            exact hss.2 (hVk0 ▸ hk0SubB)
          simp only [blossomBase_eq]
          split_ifs with hlt
          · rfl
          · have hlt2 := lt_two_mul_of_isActiveBlossom hc0Act
            have hgetEq : bl'.getD (c0 - n) none = s.blossoms.getD (c0 - n) none := by
              rw [hbl'Get ⟨c0 - n, by omega⟩,
                ite_eq_right_of_eq_false _ _ (eq_false (by dsimp only [n] at *; omega))]
              rcases hc0Act with h1 | ⟨_, _, hsome⟩
              · omega
              · exact hpendBl ⟨c0 - n, by omega⟩ (by
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                  refine ⟨hsome, (b, w), List.mem_cons_self, ?_⟩
                  have hadd : n + (c0 - n) = c0 := by omega
                  rw [hadd]; exact hc0SubB)
            rw [hgetEq]
        · intro x hxR0
          have hxB : x ∈ blossomVertSet n s.blossoms b := hk0SubB (hVk0.symm ▸ hxR0)
          have hxNeW : x.1 ≠ w := fun hEq ↦
            Finset.disjoint_left.mp hdisjJ (hk0SubC (hVk0.symm ▸ hxR0))
              (by convert hwInChildJ using 1; exact Fin.ext hEq)
          exact hpendMate x (by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨(b, w), List.mem_cons_self, hxB, hxNeW⟩)
      · exact reroot_doneRec_of_prev_done hrunOrig hinvOrig hbnLt hdoneB rfl hVbEq heffEq
          (fun _ _ ↦ rfl) hpiSub hpiDiff hk0Bl' hk0PendOld

/-- The even-bridge index list used by `rerootStep` when `0 < j < L`. -/
@[expose] def rerootIdxs (L j : ℕ) : List ℕ :=
  if j % 2 = 0 then
    (List.range j).filter fun t ↦ decide (t % 2 = 0)
  else
    (List.range L).filter fun t ↦ decide (j < t ∧ t % 2 = 0)

/-- Pure index-arithmetic specification of `rerootIdxs L j` on an odd cycle of length `L ≥ 3`. -/
theorem rerootIdxs_spec {L j : ℕ} (hge : 3 ≤ L) (hodd : Odd L) (hjPos : 0 < j)
    (hjLt : j < L) :
    let idxs := rerootIdxs L j
    (∀ t, t ∈ idxs ↔ t < L ∧ t % 2 = 0 ∧ (if j % 2 = 0 then t < j else j < t)) ∧
    idxs.Nodup ∧
    (∀ t ∈ idxs, t ≠ j ∧ (t + 1) % L ≠ j ∧ t ≠ (t + 1) % L) ∧
    (∀ t1 ∈ idxs, ∀ t2 ∈ idxs, t1 ≠ t2 →
      t1 ≠ (t2 + 1) % L ∧ (t1 + 1) % L ≠ t2 ∧ (t1 + 1) % L ≠ (t2 + 1) % L) ∧
    (∀ t' < L, t' % 2 = 1 →
      let t := (t' + j) % L
      t ∈ idxs ∨
      (t % 2 = 1 ∧ t ≠ j ∧ (t + 1) % L ≠ j ∧
        ∀ t0 ∈ idxs, t ≠ t0 ∧ t ≠ (t0 + 1) % L ∧
          (t + 1) % L ≠ t0 ∧ (t + 1) % L ≠ (t0 + 1) % L)) ∧
    (∀ i < L, i = j ∨ (∃ t ∈ idxs, i = t ∨ i = (t + 1) % L) ∨
      (i ≠ 0 ∧ i ≠ j ∧ (∀ t ∈ idxs, i ≠ t ∧ i ≠ (t + 1) % L) ∧
        ∃ t < L, t % 2 = 1 ∧ (i = t ∨ i = t + 1) ∧ t ≠ j ∧ t + 1 ≠ j ∧
          ∀ t0 ∈ idxs, t ≠ t0 ∧ t ≠ (t0 + 1) % L ∧
            t + 1 ≠ t0 ∧ t + 1 ≠ (t0 + 1) % L)) := by
  obtain ⟨mL, hmL⟩ := hodd
  have hmem : ∀ t, t ∈ rerootIdxs L j ↔
      t < L ∧ t % 2 = 0 ∧ (if j % 2 = 0 then t < j else j < t) := by
    intro t; unfold rerootIdxs
    split_ifs with hjE
    · simp only [List.mem_filter, List.mem_range, decide_eq_true_eq]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨by omega, h2, h1⟩
      · rintro ⟨_, h2, h3⟩; exact ⟨h3, h2⟩
    · simp only [List.mem_filter, List.mem_range, decide_eq_true_eq]
      constructor
      · rintro ⟨h1, h2, h3⟩; exact ⟨h1, h3, h2⟩
      · rintro ⟨h1, h2, h3⟩; exact ⟨h1, h3, h2⟩
  have hnd : (rerootIdxs L j).Nodup := by
    unfold rerootIdxs; split_ifs <;> exact (List.nodup_range).filter _
  have hmodSucc : ∀ t < L, (t + 1) % L = if t + 1 = L then 0 else t + 1 := by
    intro t ht
    split_ifs with h
    · rw [h, Nat.mod_self]
    · exact Nat.mod_eq_of_lt (by omega)
  have hnotJ : ∀ t ∈ rerootIdxs L j, t ≠ j ∧ (t + 1) % L ≠ j ∧ t ≠ (t + 1) % L := by
    intro t ht
    obtain ⟨htLt, htE, hcond⟩ := (hmem t).mp ht
    rw [hmodSucc t htLt]
    split_ifs at hcond ⊢ <;> omega
  have hpairDisj : ∀ t1 ∈ rerootIdxs L j, ∀ t2 ∈ rerootIdxs L j, t1 ≠ t2 →
      t1 ≠ (t2 + 1) % L ∧ (t1 + 1) % L ≠ t2 ∧ (t1 + 1) % L ≠ (t2 + 1) % L := by
    intro t1 ht1 t2 ht2 hne
    obtain ⟨h1Lt, h1E, h1c⟩ := (hmem t1).mp ht1
    obtain ⟨h2Lt, h2E, h2c⟩ := (hmem t2).mp ht2
    rw [hmodSucc t1 h1Lt, hmodSucc t2 h2Lt]
    split_ifs at h1c h2c ⊢ <;> omega
  have hrotOdd : ∀ t' < L, t' % 2 = 1 →
      let t := (t' + j) % L
      t ∈ rerootIdxs L j ∨
      (t % 2 = 1 ∧ t ≠ j ∧ (t + 1) % L ≠ j ∧
        ∀ t0 ∈ rerootIdxs L j, t ≠ t0 ∧ t ≠ (t0 + 1) % L ∧
          (t + 1) % L ≠ t0 ∧ (t + 1) % L ≠ (t0 + 1) % L) := by
    intro t' ht' ht'Odd
    have htVal : (t' + j) % L = if t' + j < L then t' + j else t' + j - L := by
      split_ifs with h
      · exact Nat.mod_eq_of_lt h
      · have h1 : t' + j = L + (t' + j - L) := by omega
        conv_lhs => rw [h1]
        rw [Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    dsimp only; rw [htVal]
    by_cases hjE : j % 2 = 0
    · split_ifs with hlt
      · right
        have htLt : t' + j < L := hlt
        have htOdd : (t' + j) % 2 = 1 := by omega
        have ht1Lt : t' + j + 1 < L := by omega
        rw [Nat.mod_eq_of_lt ht1Lt]
        refine ⟨htOdd, by omega, by omega, fun t0 ht0 ↦ ?_⟩
        obtain ⟨h0Lt, h0E, h0c⟩ := (hmem t0).mp ht0
        simp only [hjE, ↓reduceIte] at h0c
        rw [hmodSucc t0 h0Lt]; split_ifs <;> omega
      · left
        rw [hmem]; simp only [hjE, ↓reduceIte]; omega
    · split_ifs with hlt
      · left
        rw [hmem]; simp only [hjE, ↓reduceIte]; omega
      · right
        have htLt : t' + j - L < L := by omega
        have htOdd : (t' + j - L) % 2 = 1 := by omega
        have ht1Lt : t' + j - L + 1 < L := by omega
        rw [Nat.mod_eq_of_lt ht1Lt]
        refine ⟨htOdd, by omega, by omega, fun t0 ht0 ↦ ?_⟩
        obtain ⟨h0Lt, h0E, h0c⟩ := (hmem t0).mp ht0
        simp only [hjE, ↓reduceIte] at h0c
        rw [hmodSucc t0 h0Lt]; split_ifs <;> omega
  have hpart : ∀ i < L, i = j ∨ (∃ t ∈ rerootIdxs L j, i = t ∨ i = (t + 1) % L) ∨
      (i ≠ 0 ∧ i ≠ j ∧ (∀ t ∈ rerootIdxs L j, i ≠ t ∧ i ≠ (t + 1) % L) ∧
        ∃ t < L, t % 2 = 1 ∧ (i = t ∨ i = t + 1) ∧ t ≠ j ∧ t + 1 ≠ j ∧
          ∀ t0 ∈ rerootIdxs L j, t ≠ t0 ∧ t ≠ (t0 + 1) % L ∧
            t + 1 ≠ t0 ∧ t + 1 ≠ (t0 + 1) % L) := by
    intro i hi
    by_cases hij : i = j
    · exact Or.inl hij
    · by_cases hjE : j % 2 = 0
      · by_cases hiLtJ : i < j
        · right; left
          by_cases hiE : i % 2 = 0
          · exact ⟨i, (hmem i).mpr ⟨hi, hiE, by simp [hjE, hiLtJ]⟩, Or.inl rfl⟩
          · refine ⟨i - 1, (hmem (i - 1)).mpr ⟨by omega, by omega, by simp [hjE]; omega⟩, Or.inr ?_⟩
            rw [hmodSucc (i - 1) (by omega)]; split_ifs <;> omega
        · right; right
          have hnotIn : ∀ t ∈ rerootIdxs L j, i ≠ t ∧ i ≠ (t + 1) % L := by
            intro t ht
            obtain ⟨htLt, htE, htc⟩ := (hmem t).mp ht
            simp only [hjE, ↓reduceIte] at htc
            rw [hmodSucc t htLt]; split_ifs <;> omega
          refine ⟨by omega, hij, hnotIn, ?_⟩
          let t := if i % 2 = 1 then i else i - 1
          refine ⟨t, by dsimp only [t]; split_ifs <;> omega, by dsimp only [t]; split_ifs <;> omega,
            by dsimp only [t]; split_ifs <;> omega, by dsimp only [t]; split_ifs <;> omega,
            by dsimp only [t]; split_ifs <;> omega, fun t0 ht0 ↦ ?_⟩
          obtain ⟨h0Lt, h0E, h0c⟩ := (hmem t0).mp ht0
          simp only [hjE, ↓reduceIte] at h0c
          rw [hmodSucc t0 h0Lt]; dsimp only [t]; split_ifs <;> omega
      · by_cases hiGtJ : j < i
        · right; left
          by_cases hiE : i % 2 = 0
          · exact ⟨i, (hmem i).mpr ⟨hi, hiE, by simp [hjE, hiGtJ]⟩, Or.inl rfl⟩
          · refine ⟨i - 1, (hmem (i - 1)).mpr ⟨by omega, by omega, by simp [hjE]; omega⟩, Or.inr ?_⟩
            rw [hmodSucc (i - 1) (by omega)]; split_ifs <;> omega
        · by_cases hi0 : i = 0
          · right; left
            refine ⟨L - 1, (hmem (L - 1)).mpr ⟨by omega, by omega, by simp [hjE]; omega⟩, Or.inr ?_⟩
            rw [hmodSucc (L - 1) (by omega)]; split_ifs <;> omega
          · right; right
            have hnotIn : ∀ t ∈ rerootIdxs L j, i ≠ t ∧ i ≠ (t + 1) % L := by
              intro t ht
              obtain ⟨htLt, htE, htc⟩ := (hmem t).mp ht
              simp only [hjE, ↓reduceIte] at htc
              rw [hmodSucc t htLt]; split_ifs <;> omega
            refine ⟨hi0, hij, hnotIn, ?_⟩
            let t := if i % 2 = 1 then i else i - 1
            refine ⟨t, by dsimp only [t]; split_ifs <;> omega,
              by dsimp only [t]; split_ifs <;> omega,
              by dsimp only [t]; split_ifs <;> omega,
              by dsimp only [t]; split_ifs <;> omega,
              by dsimp only [t]; split_ifs <;> omega, fun t0 ht0 ↦ ?_⟩
            obtain ⟨h0Lt, h0E, h0c⟩ := (hmem t0).mp ht0
            simp only [hjE, ↓reduceIte] at h0c
            rw [hmodSucc t0 h0Lt]; dsimp only [t]; split_ifs <;> omega
  exact ⟨hmem, hnd, hnotJ, hpairDisj, hrotOdd, hpart⟩

/-- Helper: convert `List.Pairwise` for a symmetric relation into indexed distinctness. -/
theorem pairwise_to_indexed {α : Type*} {R : α → α → Prop}
    (hsym : ∀ a b, R a b → R b a) {l : List α} (hp : l.Pairwise R) :
    ∀ i (hi : i < l.length) j (hj : j < l.length), i ≠ j → R (l[i]'hi) (l[j]'hj) := by
  rw [List.pairwise_iff_getElem] at hp
  intro i hi j hj hij
  rcases Nat.lt_or_gt_of_ne hij with hlt | hgt
  · exact hp i j hi hj hlt
  · exact hsym _ _ (hp j i hj hi hgt)

end Papers.arxiv_2002_10627
