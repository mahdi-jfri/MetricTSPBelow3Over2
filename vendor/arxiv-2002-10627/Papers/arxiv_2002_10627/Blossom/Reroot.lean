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

public import Papers.arxiv_2002_10627.Blossom.RerootPos

import Mathlib.Data.Finset.Card
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Nodup
import Mathlib.Tactic.Linarith

/-!
# Correctness of Bounded-Worklist Nested Blossom Rerooting (`runReroot`)

This module completes the proof of `rerootStep_preserves` (the `j ≠ 0` rotation/rematching
branch), proves termination within `n` iterations, and establishes `runReroot_spec` for
pairwise-disjoint non-trivial surface blossom rerooting tasks.
-/

public section

namespace Papers.arxiv_2002_10627

/-- One step of `rerootStep n` on a nonempty task list preserves `RerootWorkInv` and strictly
decreases the pending blossom count `PendingK.card`. -/
private theorem rerootStep_preserves {inst : MinWeightPMInst} {s : BlossomState}
    (hrun : BlossomRunningInv inst s)
    {topTasks : List (ℕ × ℕ)}
    (htopNonempty : ∀ q ∈ topTasks, (blossomVertSet inst.cost.length s.blossoms q.1).Nonempty)
    (htopDisj : ∀ i (hi : i < topTasks.length) j (hj : j < topTasks.length), i ≠ j →
      Disjoint (blossomVertSet inst.cost.length s.blossoms (topTasks[i]'hi).1)
        (blossomVertSet inst.cost.length s.blossoms (topTasks[j]'hj).1))
    {mate : List (Option ℕ)} {bl : List (Option BlossomRec)}
    {b w : ℕ} {rest : List (ℕ × ℕ)}
    (hinv : RerootWorkInv inst s topTasks mate bl ((b, w) :: rest)) :
    let st' := rerootStep inst.cost.length ((mate, bl), (b, w) :: rest)
    RerootWorkInv inst s topTasks st'.1.1 st'.1.2 st'.2 ∧
    (Finset.univ.filter fun k : Fin inst.cost.length ↦
      (s.blossoms.getD k.1 none).isSome = true ∧
      ∃ q ∈ st'.2,
        blossomVertSet inst.cost.length s.blossoms (inst.cost.length + k.1) ⊆
          blossomVertSet inst.cost.length s.blossoms q.1).card + 1 ≤
    (Finset.univ.filter fun k : Fin inst.cost.length ↦
      (s.blossoms.getD k.1 none).isSome = true ∧
      ∃ q ∈ ((b, w) :: rest),
        blossomVertSet inst.cost.length s.blossoms (inst.cost.length + k.1) ⊆
          blossomVertSet inst.cost.length s.blossoms q.1).card := by
  classical
  let n := inst.cost.length
  have hrunOrig : BlossomRunningInv inst s := hrun
  have hinvOrig : RerootWorkInv inst s topTasks mate bl ((b, w) :: rest) := hinv
  obtain ⟨_, _, _, _, hrec, hlam, _, _⟩ := hrun
  obtain ⟨_, _, _, htValid, htDisj, hpendBl, _, _, _, _, _, _, _, _⟩ := hinv
  obtain ⟨hbGe, hbLt2, hbSomeS, _, _⟩ := htValid (b, w) List.mem_cons_self
  have hbnLt : b - n < n := by omega
  have hbEqAdd : n + (b - n) = b := by omega
  obtain ⟨r, hrS⟩ := Option.isSome_iff_exists.mp hbSomeS
  have hbPendK : (⟨b - n, hbnLt⟩ : Fin n) ∈
      Finset.univ.filter (fun k : Fin n ↦
        (s.blossoms.getD k.1 none).isSome = true ∧
        ∃ q ∈ ((b, w) :: rest),
          blossomVertSet n s.blossoms (n + k.1) ⊆ blossomVertSet n s.blossoms q.1) := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨hbSomeS, (b, w), List.mem_cons_self, by rw [hbEqAdd]⟩
  have hrBl : bl.getD (b - n) none = some r := (hpendBl ⟨b - n, hbnLt⟩ hbPendK).trans hrS
  have hVbEq : blossomVertSet n s.blossoms b = blossomVertFinset n r :=
    blossomVertSet_of_some hbGe hrS
  have hsubAct := (hrec ⟨b - n, hbnLt⟩ r hrS).2.2.2.2.2.2.2.2.2.1
  have hstepInv : RerootWorkInv inst s topTasks
      (rerootStep n ((mate, bl), (b, w) :: rest)).1.1
      (rerootStep n ((mate, bl), (b, w) :: rest)).1.2
      (rerootStep n ((mate, bl), (b, w) :: rest)).2 := by
    simp only [rerootStep_eq]
    rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega)), hrBl]
    dsimp only
    by_cases hj0 : findIdxDefault r.sub (fun c ↦ blossomVerts n bl c w) = 0
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hj0)]
      simpa only [hj0] using
        rerootStep_preserves_zero hrunOrig htopNonempty htopDisj hinvOrig hrS hj0
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hj0)]
      exact rerootStep_preserves_pos hrunOrig htopNonempty htopDisj hinvOrig hrS
        (by dsimp only [n] at hj0; omega)
  -- Every new task in `st'.2` is either in `rest` or is a strict sub-blossom of `b`!
  have hqNew : ∀ q ∈ (rerootStep n ((mate, bl), (b, w) :: rest)).2,
      q ∈ rest ∨ blossomVertSet n s.blossoms q.1 ⊂ blossomVertSet n s.blossoms b := by
    intro q hq
    simp only [rerootStep_eq] at hq
    rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega)), hrBl] at hq
    dsimp only at hq
    by_cases hj0 : findIdxDefault r.sub (fun c ↦ blossomVerts n bl c w) = 0
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hj0)] at hq
      have hmem := List.mem_of_mem_take hq
      split_ifs at hmem with hcLt
      · exact Or.inl hmem
      · rcases List.mem_cons.mp hmem with rfl | hqR
        · right
          have hgeS := (hrec ⟨b - n, hbnLt⟩ r hrS).2.2.2.2.2.1
          have hcMem : r.sub.getD 0 0 ∈ r.sub := by
            rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem (by omega)
          exact hVbEq.symm ▸ (hsubAct _ (by simpa only [hj0] using hcMem)).2
        · exact Or.inl hqR
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hj0)] at hq
      have hmem := List.mem_of_mem_take hq
      rcases List.mem_append.mp hmem with h1 | hqR
      · right
        rcases List.mem_append.mp h1 with hJ | hct
        · split_ifs at hJ with hcLt
          · cases hJ
          · have hqEq := List.mem_singleton.mp hJ; subst hqEq
            have hgeS := (hrec ⟨b - n, hbnLt⟩ r hrS).2.2.2.2.2.1
            have hvertsEq := (blossomVertSet_eq_of_same_verts hinvOrig.2.1 hrunOrig.2.1.2.2.1
              hinvOrig.2.2.1).1
            obtain ⟨hwLt, hwInB⟩ := (htValid (b, w) List.mem_cons_self).2.2.2.1
            obtain ⟨c0, hc0, hwC0⟩ :=
              ((hrec ⟨b - n, hbnLt⟩ r hrS).2.2.2.2.2.2.2.2.2.2.2.1 ⟨w, hwLt⟩).mp (hVbEq ▸ hwInB)
            have hjLt := (findIdxDefault_spec r.sub (fun c ↦ blossomVerts n bl c w)
              ⟨c0, hc0, by rw [hvertsEq]; exact (Finset.mem_filter.mp hwC0).2⟩).1
            have hcMem :
                r.sub.getD (findIdxDefault r.sub fun c ↦ blossomVerts n bl c w) 0 ∈ r.sub := by
              rw [List.getD_eq_getElem _ _ hjLt]; exact List.getElem_mem hjLt
            exact hVbEq.symm ▸ (hsubAct _ hcMem).2
        · obtain ⟨t, ht, hqT⟩ := List.mem_flatMap.mp hct
          have htLt : t < r.sub.length := by
            split_ifs at ht with hjE
            · have h1' := List.mem_range.mp (List.mem_filter.mp ht).1
              have hvertsEq := (blossomVertSet_eq_of_same_verts hinvOrig.2.1 hrunOrig.2.1.2.2.1
                hinvOrig.2.2.1).1
              obtain ⟨hwLt, hwInB⟩ := (htValid (b, w) List.mem_cons_self).2.2.2.1
              obtain ⟨c0, hc0, hwC0⟩ :=
                ((hrec ⟨b - n, hbnLt⟩ r hrS).2.2.2.2.2.2.2.2.2.2.2.1 ⟨w, hwLt⟩).mp (hVbEq ▸ hwInB)
              have hjLt := (findIdxDefault_spec r.sub (fun c ↦ blossomVerts n bl c w)
                ⟨c0, hc0, by rw [hvertsEq]; exact (Finset.mem_filter.mp hwC0).2⟩).1
              omega
            · exact List.mem_range.mp (List.mem_filter.mp ht).1
          rcases List.mem_append.mp hqT with h1' | h2'
          · split_ifs at h1'
            · cases h1'
            · rw [List.mem_singleton.mp h1']
              have hcMem : r.sub.getD t 0 ∈ r.sub := by
                rw [List.getD_eq_getElem _ _ htLt]; exact List.getElem_mem htLt
              exact hVbEq.symm ▸ (hsubAct _ hcMem).2
          · split_ifs at h2'
            · cases h2'
            · rw [List.mem_singleton.mp h2']
              have hgeS := (hrec ⟨b - n, hbnLt⟩ r hrS).2.2.2.2.2.1
              have hmod := Nat.mod_lt (t + 1) (by omega : 0 < r.sub.length)
              have hcMem : r.sub.getD ((t + 1) % r.sub.length) 0 ∈ r.sub := by
                rw [List.getD_eq_getElem _ _ hmod]; exact List.getElem_mem hmod
              exact hVbEq.symm ▸ (hsubAct _ hcMem).2
      · exact Or.inl hqR
  refine ⟨hstepInv, Finset.card_lt_card ?_⟩
  rw [Finset.ssubset_iff_of_subset]
  · refine ⟨⟨b - n, hbnLt⟩, hbPendK, ?_⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and, not_exists]
    intro _ q hq hsub
    rw [hbEqAdd] at hsub
    rcases hqNew q hq with hqR | hss
    · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hqR
      have hd : Disjoint (blossomVertSet n s.blossoms b)
          (blossomVertSet n s.blossoms (rest[i]'hi).1) :=
        htDisj 0 (by simp) (i + 1) (by simp; omega) (by omega)
      obtain ⟨x, hx⟩ := activeBlossom_nonempty hrunOrig (Or.inr ⟨hbGe, hbLt2, hbSomeS⟩)
      exact Finset.disjoint_left.mp hd hx (hsub hx)
    · exact hss.2 hsub
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
    obtain ⟨hsome, q, hq, hsub⟩ := hk
    rcases hqNew q hq with hqR | hss
    · exact ⟨hsome, q, List.mem_cons_of_mem _ hqR, hsub⟩
    · exact ⟨hsome, (b, w), List.mem_cons_self, hsub.trans hss.1⟩

/-- Full specification of `runReroot` on a pairwise-disjoint list of active non-trivial surface
blossom tasks `topTasks`. -/
theorem runReroot_spec {inst : MinWeightPMInst} {s : BlossomState}
    (hrun : BlossomRunningInv inst s) {topTasks : List (ℕ × ℕ)}
    (htopSurf : ∀ q ∈ topTasks,
      inst.cost.length ≤ q.1 ∧ q.1 < 2 * inst.cost.length ∧
      IsSurfaceBlossom inst.cost.length s q.1 ∧
      (∃ hw : q.2 < inst.cost.length,
        (⟨q.2, hw⟩ : Fin inst.cost.length) ∈ blossomVertSet inst.cost.length s.blossoms q.1))
    (htopDisj : ∀ i (hi : i < topTasks.length) j (hj : j < topTasks.length), i ≠ j →
      Disjoint (blossomVertSet inst.cost.length s.blossoms (topTasks[i]'hi).1)
        (blossomVertSet inst.cost.length s.blossoms (topTasks[j]'hj).1)) :
    let n := inst.cost.length
    let res := runReroot n s.mate s.blossoms topTasks
    let mate1 := res.1
    let bl1 := res.2
    let TopVerts : Finset (Fin n) :=
      Finset.univ.filter fun x ↦ ∃ q ∈ topTasks, x ∈ blossomVertSet n s.blossoms q.1
    mate1.length = n ∧ bl1.length = n ∧
    (∀ b, blossomVertSet n bl1 b = blossomVertSet n s.blossoms b) ∧
    (∀ b, IsActiveBlossom n bl1 b ↔ IsActiveBlossom n s.blossoms b) ∧
    (∀ u v : Fin n, blossomInternalSum n bl1 u v = blossomInternalSum n s.blossoms u v) ∧
    (∀ k : Fin n, (bl1.getD k.1 none).isSome = (s.blossoms.getD k.1 none).isSome ∧
      ∀ r r0, bl1.getD k.1 none = some r → s.blossoms.getD k.1 none = some r0 →
        r.z = r0.z ∧ r.verts = r0.verts) ∧
    (∀ x : Fin n, x ∉ TopVerts → mate1.getD x.1 none = s.mate.getD x.1 none) ∧
    (∀ k : Fin n,
      (∀ q0 ∈ topTasks,
        ¬ blossomVertSet n s.blossoms (n + k.1) ⊆ blossomVertSet n s.blossoms q0.1) →
      bl1.getD k.1 none = s.blossoms.getD k.1 none) ∧
    (∀ q0 ∈ topTasks, blossomBase n bl1 q0.1 = q0.2) ∧
    (∀ k : Fin n, ∀ r : BlossomRec, bl1.getD k.1 none = some r →
      RerootDoneRec inst s topTasks mate1 bl1 [] k r) := by
  classical
  let n := inst.cost.length
  have hrunOrig : BlossomRunningInv inst s := hrun
  obtain ⟨_, hlen, hmValid, _, hrec, hlam, ⟨_, htightM, _, _⟩, _⟩ := hrun
  have htopSome : ∀ q ∈ topTasks, (s.blossoms.getD (q.1 - n) none).isSome = true := by
    intro q hq
    obtain ⟨hge, _, hsurf, _⟩ := htopSurf q hq
    rcases isActiveBlossom_of_surface hlam hsurf with hlt | ⟨_, _, hsome⟩
    · omega
    · exact hsome
  have htopNonempty : ∀ q ∈ topTasks, (blossomVertSet n s.blossoms q.1).Nonempty := fun q hq ↦
    activeBlossom_nonempty hrunOrig
      (Or.inr ⟨(htopSurf q hq).1, (htopSurf q hq).2.1, htopSome q hq⟩)
  -- Initial invariant at `m = 0`:
  have hinit : RerootWorkInv inst s topTasks s.mate s.blossoms topTasks := by
    refine ⟨hlen.1, hlen.2.2.1, fun k ↦ ⟨rfl, fun r1 r0 h1 h0 ↦ by
        rw [h1] at h0; injection h0 with h; subst h; exact ⟨rfl, rfl⟩⟩,
      fun q hq ↦ ⟨(htopSurf q hq).1, (htopSurf q hq).2.1, htopSome q hq,
        (htopSurf q hq).2.2.2, ⟨q, hq, Finset.Subset.rfl⟩⟩,
      htopDisj, fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl,
      fun q0 hq0 ↦ effBase_eq_of_mem htopNonempty htopDisj hq0, ?_, ?_, ?_, ?_⟩
    · intro q hq qt hqt hwt hmem
      obtain ⟨_, _, _, ⟨_, hwtIn⟩⟩ := htopSurf qt hqt
      obtain ⟨i1, hi1, h1⟩ := List.getElem_of_mem hq
      obtain ⟨i2, hi2, h2⟩ := List.getElem_of_mem hqt
      have hiEq : i1 = i2 := by
        by_contra hne
        have h1' : (topTasks[i1]'hi1).1 = q.1 := congrArg Prod.fst h1
        have h2' : (topTasks[i2]'hi2).1 = qt.1 := congrArg Prod.fst h2
        rw [← h1'] at hmem; rw [← h2'] at hwtIn
        exact Finset.disjoint_left.mp (htopDisj i1 hi1 i2 hi2 hne) hmem
          (by convert hwtIn using 1)
      have hqtEq : q = qt := by subst hiEq; exact h1.symm.trans h2
      rw [hqtEq]
    · intro q hq k0 r0 hk0S hk0NotPend hb0Lt hb0InQ
      exfalso
      obtain ⟨_, hb0InR0, _⟩ := (hrec k0 r0 hk0S).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      have hVk0 := blossomVertSet_of_some (Nat.le_add_right n k0.1)
        (by rw [Nat.add_sub_cancel_left]; exact hk0S)
      obtain ⟨x0, hx0⟩ := (htopSurf q hq).2.2.1
      have hactK0 : IsActiveBlossom n s.blossoms (n + k0.1) :=
        Or.inr ⟨Nat.le_add_right n k0.1, by omega, by rw [Nat.add_sub_cancel_left, hk0S]; rfl⟩
      have hsq := (hlam.2.2 x0).2.2.2 ⟨r0.base, hb0Lt⟩ (hx0.symm ▸ hb0InQ)
      have hsubQ : blossomVertSet n s.blossoms (n + k0.1) ⊆ blossomVertSet n s.blossoms q.1 := by
        have := (hlam.2.2 ⟨r0.base, hb0Lt⟩).2.2.1 (n + k0.1) hactK0 (hVk0.symm ▸ hb0InR0)
        rw [hsq, hx0] at this; exact this
      apply hk0NotPend
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨by rw [hk0S]; rfl, q, hq, hsubQ⟩
    · intro q hq hqw hnt
      exfalso; apply hnt
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨q, hq, rfl⟩
    · intro k0 r0 hk0S hk0NotPend
      -- `k0` is not inside any `q ∈ topTasks`, so `verts(n + k0)` is disjoint from all `topTasks`:
      have hVk0 := blossomVertSet_of_some (Nat.le_add_right n k0.1)
        (by rw [Nat.add_sub_cancel_left]; exact hk0S)
      have hactK0 : IsActiveBlossom n s.blossoms (n + k0.1) :=
        Or.inr ⟨Nat.le_add_right n k0.1, by omega, by rw [Nat.add_sub_cancel_left, hk0S]; rfl⟩
      have hdisjTop : ∀ q ∈ topTasks,
          Disjoint (blossomVertSet n s.blossoms (n + k0.1)) (blossomVertSet n s.blossoms q.1) := by
        intro q hq
        rw [Finset.disjoint_left]
        intro x hxK0 hxQ
        obtain ⟨x0, hx0⟩ := (htopSurf q hq).2.2.1
        have hsq := (hlam.2.2 x0).2.2.2 x (hx0.symm ▸ hxQ)
        have hsubQ := (hlam.2.2 x).2.2.1 (n + k0.1) hactK0 hxK0
        rw [hsq, hx0] at hsubQ
        apply hk0NotPend
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨by rw [hk0S]; rfl, q, hq, hsubQ⟩
      refine reroot_doneRec_of_untouched_sub hrunOrig hk0S hdisjTop ?_
        (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
      intro x hxR0 qt hqt heq
      obtain ⟨_, _, _, ⟨hwt, hwtIn⟩⟩ := htopSurf qt hqt
      exact Finset.disjoint_left.mp (hdisjTop qt hqt) (hVk0.symm ▸ hxR0)
        (by convert hwtIn using 1; exact Fin.ext heq)
  -- Induction on `m : ℕ` for `(rerootStep n)^[m]`:
  have hiter : ∀ m : ℕ,
      let st := (rerootStep n)^[m] ((s.mate, s.blossoms), topTasks)
      RerootWorkInv inst s topTasks st.1.1 st.1.2 st.2 ∧
      (st.2 = [] ∨
        (Finset.univ.filter fun k : Fin n ↦
          (s.blossoms.getD k.1 none).isSome = true ∧
          ∃ q ∈ st.2,
            blossomVertSet n s.blossoms (n + k.1) ⊆ blossomVertSet n s.blossoms q.1).card + m ≤
        (Finset.univ.filter fun k : Fin n ↦
          (s.blossoms.getD k.1 none).isSome = true ∧
          ∃ q ∈ topTasks,
            blossomVertSet n s.blossoms (n + k.1) ⊆ blossomVertSet n s.blossoms q.1).card) := by
    intro m
    induction m with
    | zero => exact ⟨hinit, Or.inr (by simp)⟩
    | succ m ih =>
      obtain ⟨hinvM, hcardM⟩ := ih
      rw [Function.iterate_succ_apply']
      cases ht : ((rerootStep n)^[m] ((s.mate, s.blossoms), topTasks)).2 with
      | nil =>
        have hstEq : rerootStep n ((rerootStep n)^[m] ((s.mate, s.blossoms), topTasks)) =
            ((rerootStep n)^[m] ((s.mate, s.blossoms), topTasks)) := by
          generalize (rerootStep n)^[m] ((s.mate, s.blossoms), topTasks) = st at ht ⊢
          simp only [rerootStep_eq]; rw [ht]
        rw [hstEq]; exact ⟨hinvM, Or.inl ht⟩
      | cons hd tl =>
        rcases hd with ⟨b, w⟩
        have hinvM' : RerootWorkInv inst s topTasks
            ((rerootStep n)^[m] ((s.mate, s.blossoms), topTasks)).1.1
            ((rerootStep n)^[m] ((s.mate, s.blossoms), topTasks)).1.2 ((b, w) :: tl) := by
          rw [← ht]; exact hinvM
        obtain ⟨hinvNext, hdrop⟩ :=
          rerootStep_preserves hrunOrig htopNonempty htopDisj hinvM'
        have hpairEq : (((rerootStep n)^[m] ((s.mate, s.blossoms), topTasks)).1,
            (b, w) :: tl) = ((rerootStep n)^[m] ((s.mate, s.blossoms), topTasks)) := by
          rw [← ht]
        rw [hpairEq] at hinvNext hdrop
        refine ⟨hinvNext, Or.inr ?_⟩
        rcases hcardM with hnil | hle
        · rw [ht] at hnil; cases hnil
        · rw [ht] at hle; dsimp only [n] at hdrop hle ⊢; omega
  obtain ⟨hinvN, hcardN⟩ := hiter n
  have hnilN : ((rerootStep n)^[n] ((s.mate, s.blossoms), topTasks)).2 = [] := by
    rcases hcardN with hnil | hle
    · exact hnil
    · exfalso
      have hcardSub : (Finset.univ.filter fun k : Fin n ↦
          (s.blossoms.getD k.1 none).isSome = true ∧
          ∃ q ∈ topTasks,
            blossomVertSet n s.blossoms (n + k.1) ⊆ blossomVertSet n s.blossoms q.1).card ≤
          (Finset.univ.filter fun k : Fin n ↦ (s.blossoms.getD k.1 none).isSome = true).card :=
        Finset.card_le_card fun k hk ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢; exact hk.1
      have hbound := card_active_blossoms_lt hrunOrig
      dsimp only [n] at hbound hcardSub hle
      omega
  rw [hnilN] at hinvN
  obtain ⟨hm1Len, hbl1Len, hsame1, _, _, _, _, houtMate1, houtBl1, htopBase1, _, _, _, hdone1⟩ :=
    hinvN
  obtain ⟨_, hvertSetEq1, hactEq1, hbiEq1⟩ :=
    blossomVertSet_eq_of_same_verts hbl1Len hlen.2.2.1 hsame1
  refine ⟨hm1Len, hbl1Len, hvertSetEq1, hactEq1, hbiEq1, hsame1, houtMate1, houtBl1, ?_, ?_⟩
  · intro q0 hq0
    have h := htopBase1 q0 hq0
    rw [effBase_eq_of_not_mem (fun q hq ↦ by cases hq)] at h
    exact h
  · intro k r hr
    exact hdone1 k r hr (by simp)

end Papers.arxiv_2002_10627
