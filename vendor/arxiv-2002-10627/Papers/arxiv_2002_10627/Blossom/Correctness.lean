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

public import CslibFrontier.Computability.Complexity.Classes.P
public import Papers.arxiv_2002_10627.Blossom.Augment
public import Papers.arxiv_2002_10627.Blossom.DualStep
public import Papers.arxiv_2002_10627.Blossom.Expand
public import Papers.arxiv_2002_10627.Blossom.PolyTime
public import Papers.arxiv_2002_10627.Blossom.Shrink

import Mathlib.Data.Finset.Card
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith

/-!
# Full Correctness and Polynomial-Time Membership of Edmonds' Blossom Algorithm

Combines the six primal-dual step invariants (`initState`, `doExpand`, `doAugment`, `doShrink`,
`doGrow`, `computeDelta = none`, and `doDualUpdate`) via the global lexicographic potential
`globalPotential`, proving termination within `edmondsSteps n = 2n² + 6n + 2` iterations, exact
decidability (`decideMinWeightPM_eq_true_iff`), and `MinWeightPerfectMatching ∈ P`
under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2002_10627

open Cslib.Complexity

/-! ### Helper Lemmas for `findPair` and Global Potential -/

/-- If `findPair n p = some (u, v)`, then `u < n`, `v < n`, and `p u v = true`. -/
private theorem findPair_eq_some {n : ℕ} {p : ℕ → ℕ → Bool} {u v : ℕ}
    (h : findPair n p = some (u, v)) : u < n ∧ v < n ∧ p u v = true := by
  simp only [findPair_eq] at h
  have hmem := List.mem_of_find?_eq_some h
  have hpred : p u v = true := List.find?_some (p := fun q : ℕ × ℕ ↦ p q.1 q.2) h
  obtain ⟨u', hu', hv'⟩ := List.mem_flatMap.mp hmem
  obtain ⟨v', hvR, hpair⟩ := List.mem_map.mp hv'
  injection hpair with h1 h2
  subst h1; subst h2
  exact ⟨List.mem_range.mp hu', List.mem_range.mp hvR, hpred⟩

/-- If `findPair n p = none`, then `p u v = false` for all `u < n`, `v < n`. -/
private theorem findPair_eq_none {n : ℕ} {p : ℕ → ℕ → Bool}
    (h : findPair n p = none) {u v : ℕ} (hu : u < n) (hv : v < n) : p u v = false := by
  simp only [findPair_eq] at h
  have hmem : (u, v) ∈ (List.range n).flatMap fun a ↦ (List.range n).map fun b ↦ (a, b) := by
    rw [List.mem_flatMap]
    exact ⟨u, List.mem_range.mpr hu, List.mem_map.mpr ⟨v, List.mem_range.mpr hv, rfl⟩⟩
  exact Bool.eq_false_iff.mpr (List.find?_eq_none.mp h (u, v) hmem)

/-- Global lexicographic termination potential for `blossomStep`. -/
@[expose] noncomputable def globalPotential (inst : MinWeightPMInst) (s : BlossomState) : ℕ := by
  classical
  let n := inst.cost.length
  exact if s.done.isSome then 0
    else 1 + (exposedCard n s.mate / 2) * (4 * n + 2) + 2 * phasePhi n s +
      (if HasStructuralMove inst s then 0 else 1)

/-- `globalPotential` is zero iff `s.done.isSome = true`. -/
theorem globalPotential_eq_zero_iff (inst : MinWeightPMInst) (s : BlossomState) :
    globalPotential inst s = 0 ↔ s.done.isSome = true := by
  classical
  unfold globalPotential
  dsimp only
  by_cases h : s.done.isSome = true
  · simp [h]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false h)]
    exact ⟨fun h0 ↦ by omega, fun ht ↦ absurd ht h⟩

/-- `doDualUpdate` preserves `phasePhi`. -/
private theorem phasePhi_doDualUpdate {inst : MinWeightPMInst} {s : BlossomState} {d : ℤ} :
    phasePhi inst.cost.length (doDualUpdate inst.cost.length s d) =
      phasePhi inst.cost.length s := by
  let n := inst.cost.length
  have houter : outerVertsCard n (doDualUpdate n s d) = outerVertsCard n s := rfl
  have hnonOuter : nonOuterBlossomsCard n (doDualUpdate n s d) = nonOuterBlossomsCard n s := by
    simp only [nonOuterBlossomsCard_eq]
    congr 1
    refine Finset.filter_congr fun k _ ↦ ?_
    have hget : (doDualUpdate n s d).blossoms.getD k.1 none =
        match s.blossoms.getD k.1 none with
        | none => none
        | some r =>
          let lb := s.label.getD (n + k.1) 0
          if lb = 1 then some { r with z := r.z + 2 * d }
          else if lb = 2 then some { r with z := r.z - 2 * d }
          else some r := by
      simp only [doDualUpdate_eq]
      exact list_getD_range_map _ _ _ k.isLt
    have hlbl : (doDualUpdate n s d).label = s.label := rfl
    have hsf : (doDualUpdate n s d).surface = s.surface := rfl
    rw [hget, hlbl, hsf]
    cases hk : s.blossoms.getD k.1 none with
    | none => rfl
    | some r =>
      dsimp only
      split_ifs <;> rfl
  simp only [phasePhi_eq]
  rw [houter, hnonOuter]

/-- Case decomposition of `blossomStep inst.cost s` when `s.done = none`. -/
private theorem blossomStep_cases (inst : MinWeightPMInst) (s : BlossomState)
    (hdone : s.done = none) :
    let n := inst.cost.length
    (∃ k < n, s.label.getD (n + k) 0 = 2 ∧
        ∃ r, s.blossoms.getD k none = some r ∧ r.z = 0 ∧
          blossomStep inst.cost s = doExpand n s (n + k)) ∨
    (∃ u < n, ∃ v < n, s.label.getD (s.surface.getD u u) 0 = 1 ∧
        s.label.getD (s.surface.getD v v) 0 = 1 ∧
        s.root.getD (s.surface.getD u u) (s.surface.getD u u) ≠
          s.root.getD (s.surface.getD v v) (s.surface.getD v v) ∧
        isTightEdge inst.cost s.y u v = true ∧
        blossomStep inst.cost s = doAugment n s u v) ∨
    (∃ u < n, ∃ v < n, s.label.getD (s.surface.getD u u) 0 = 1 ∧
        s.label.getD (s.surface.getD v v) 0 = 1 ∧
        s.surface.getD u u ≠ s.surface.getD v v ∧
        s.root.getD (s.surface.getD u u) (s.surface.getD u u) =
          s.root.getD (s.surface.getD v v) (s.surface.getD v v) ∧
        isTightEdge inst.cost s.y u v = true ∧
        blossomStep inst.cost s = doShrink n s u v) ∨
    (∃ u < n, ∃ v < n, s.label.getD (s.surface.getD u u) 0 = 1 ∧
        s.label.getD (s.surface.getD v v) 0 = 0 ∧
        isTightEdge inst.cost s.y u v = true ∧
        blossomStep inst.cost s = doGrow n s u v) ∨
    (¬ HasStructuralMove inst s ∧
        ((computeDelta inst.cost s = none ∧
            blossomStep inst.cost s = { s with done := some false }) ∨
          (∃ d, computeDelta inst.cost s = some d ∧
            blossomStep inst.cost s = doDualUpdate n s d))) := by
  dsimp only
  simp only [blossomStep_eq]
  rw [hdone]; simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
  split
  · next k h1 =>
    left
    have hkLt : k < inst.cost.length := List.mem_range.mp (List.mem_of_find?_eq_some h1)
    have hpred := List.find?_some h1
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hpred
    obtain ⟨hlbk, hmatch⟩ := hpred
    cases hr : s.blossoms.getD k none with
    | none => rw [hr] at hmatch; cases hmatch
    | some r =>
      rw [hr, decide_eq_true_eq] at hmatch
      exact ⟨k, hkLt, hlbk, r, hr, hmatch, rfl⟩
  · next h1 =>
    split
    · next u v h2 =>
      right; left
      obtain ⟨huLt, hvLt, hpred⟩ := findPair_eq_some h2
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hpred
      obtain ⟨⟨⟨hlu, hlv⟩, hdiffRt⟩, htight⟩ := hpred
      exact ⟨u, huLt, v, hvLt, hlu, hlv, hdiffRt, htight, rfl⟩
    · next h2 =>
      split
      · next u v h3 =>
        right; right; left
        obtain ⟨huLt, hvLt, hpred⟩ := findPair_eq_some h3
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hpred
        obtain ⟨⟨⟨⟨hlu, hlv⟩, hneSurf⟩, hsameRt⟩, htight⟩ := hpred
        exact ⟨u, huLt, v, hvLt, hlu, hlv, hneSurf, hsameRt, htight, rfl⟩
      · next h3 =>
        split
        · next u v h4 =>
          right; right; right; left
          obtain ⟨huLt, hvLt, hpred⟩ := findPair_eq_some h4
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hpred
          obtain ⟨⟨hlu, hlv⟩, htight⟩ := hpred
          exact ⟨u, huLt, v, hvLt, hlu, hlv, htight, rfl⟩
        · next h4 =>
          right; right; right; right
          have hnoMove : ¬ HasStructuralMove inst s := by
            rintro (⟨k, hlbk, r, hr, hz0⟩ | ⟨u, v, hlu, hlv, hneSurf, htight⟩)
            · have hf := List.find?_eq_none.mp h1 k.1 (List.mem_range.mpr k.isLt)
              rw [hlbk, hr] at hf; dsimp only at hf; rw [hz0] at hf
              exact hf rfl
            · rcases hlv with hlv1 | hlv0
              · by_cases hrt : s.root.getD (s.surface.getD u.1 u.1) (s.surface.getD u.1 u.1) =
                    s.root.getD (s.surface.getD v.1 v.1) (s.surface.getD v.1 v.1)
                · have hf := findPair_eq_none h3 u.isLt v.isLt
                  rw [hlu, hlv1, htight] at hf
                  simp only [decide_true, decide_eq_true hneSurf, decide_eq_true hrt,
                    Bool.and_self] at hf
                  cases hf
                · have hf := findPair_eq_none h2 u.isLt v.isLt
                  rw [hlu, hlv1, htight] at hf
                  simp only [decide_true, decide_eq_true hrt, Bool.and_self] at hf
                  cases hf
              · have hf := findPair_eq_none h4 u.isLt v.isLt
                rw [hlu, hlv0, htight] at hf
                simp only [decide_true, Bool.and_self] at hf
                cases hf
          refine ⟨hnoMove, ?_⟩
          split
          · next hdel => exact Or.inl ⟨hdel, rfl⟩
          · next d hdel => exact Or.inr ⟨d, hdel, rfl⟩

/-- One step of `blossomStep` preserves `BlossomInv` and strictly decreases `globalPotential`
whenever the state has not yet terminated. -/
theorem blossomStep_preserves_and_decreases {inst : MinWeightPMInst} {s : BlossomState}
    (hinv : BlossomInv inst s) :
    BlossomInv inst (blossomStep inst.cost s) ∧
    (s.done = none →
      globalPotential inst (blossomStep inst.cost s) + 1 ≤ globalPotential inst s) := by
  classical
  let n := inst.cost.length
  cases hdone : s.done with
  | some b =>
    have hstep : blossomStep inst.cost s = s := by
      simp only [blossomStep_eq]; rw [hdone]; simp
    rw [hstep]
    exact ⟨hinv, fun h ↦ by cases h⟩
  | none =>
    have hrun : BlossomRunningInv inst s := by
      simp only [blossomInv_iff] at hinv; rw [hdone] at hinv; exact hinv
    have hpotS : globalPotential inst s =
        1 + (exposedCard n s.mate / 2) * (4 * n + 2) + 2 * phasePhi n s +
          (if HasStructuralMove inst s then 0 else 1) := by
      unfold globalPotential; simp [hdone, n]
    rcases blossomStep_cases inst s hdone with
      ⟨k, hkLt, hlbk, r, hr, hz0, hstep⟩ |
      ⟨u, huLt, v, hvLt, hlu, hlv, hdiffRt, htight, hstep⟩ |
      ⟨u, huLt, v, hvLt, hlu, hlv, hneSurf, hsameRt, htight, hstep⟩ |
      ⟨u, huLt, v, hvLt, hlu, hlv, htight, hstep⟩ |
      ⟨hnoMove, ⟨hdel, hstep⟩ | ⟨d, hdel, hstep⟩⟩
    · rw [hstep]
      obtain ⟨hrun', hexp', hphi'⟩ :=
        blossomInv_doExpand (k := ⟨k, hkLt⟩) hrun hlbk hr hz0
      have hdone' : (doExpand n s (n + k)).done = none := by
        simp only [doExpand_eq]; split <;> exact hdone
      refine ⟨by simp only [blossomInv_iff]; rw [hdone']; exact hrun', fun _ ↦ ?_⟩
      have hpot' : globalPotential inst (doExpand n s (n + k)) =
          1 + (exposedCard n (doExpand n s (n + k)).mate / 2) * (4 * n + 2) +
            2 * phasePhi n (doExpand n s (n + k)) +
            (if HasStructuralMove inst (doExpand n s (n + k)) then 0 else 1) := by
        unfold globalPotential; simp [hdone', n]
      rw [hpot', hpotS, hexp']
      dsimp only [n] at hphi' ⊢
      split_ifs <;> omega
    · rw [hstep]
      obtain ⟨hinv', hexpDrop⟩ :=
        blossomInv_doAugment (u := ⟨u, huLt⟩) (v := ⟨v, hvLt⟩) hrun hlu hlv hdiffRt htight
      refine ⟨hinv', fun _ ↦ ?_⟩
      rw [hpotS]
      unfold globalPotential
      dsimp only [n] at hexpDrop ⊢
      have hphiBound := phasePhi_le inst.cost.length (doAugment inst.cost.length s u v)
      have hdiv : exposedCard inst.cost.length (doAugment inst.cost.length s u v).mate / 2 + 1 =
          exposedCard inst.cost.length s.mate / 2 := by omega
      have hmul : (exposedCard inst.cost.length s.mate / 2) * (4 * inst.cost.length + 2) =
          (exposedCard inst.cost.length (doAugment inst.cost.length s u v).mate / 2) *
            (4 * inst.cost.length + 2) + (4 * inst.cost.length + 2) := by
        rw [← hdiv]; ring
      split_ifs <;> omega
    · rw [hstep]
      obtain ⟨hrun', hexp', hphi'⟩ :=
        blossomInv_doShrink (u := ⟨u, huLt⟩) (v := ⟨v, hvLt⟩)
          hrun hlu hlv hneSurf hsameRt htight
      have hdone' : (doShrink n s u v).done = none := by
        simp only [doShrink_eq]; exact hdone
      refine ⟨by simp only [blossomInv_iff]; rw [hdone']; exact hrun', fun _ ↦ ?_⟩
      have hpot' : globalPotential inst (doShrink n s u v) =
          1 + (exposedCard n (doShrink n s u v).mate / 2) * (4 * n + 2) +
            2 * phasePhi n (doShrink n s u v) +
            (if HasStructuralMove inst (doShrink n s u v) then 0 else 1) := by
        unfold globalPotential; simp [hdone', n]
      rw [hpot', hpotS, hexp']
      dsimp only [n] at hphi' ⊢
      split_ifs <;> omega
    · rw [hstep]
      obtain ⟨hrun', hexp', hphi'⟩ :=
        blossomInv_doGrow (u := ⟨u, huLt⟩) (v := ⟨v, hvLt⟩) hrun hlu hlv htight
      have hdone' : (doGrow n s u v).done = none := by
        simp only [doGrow_eq]; exact hdone
      refine ⟨by simp only [blossomInv_iff]; rw [hdone']; exact hrun', fun _ ↦ ?_⟩
      have hpot' : globalPotential inst (doGrow n s u v) =
          1 + (exposedCard n (doGrow n s u v).mate / 2) * (4 * n + 2) +
            2 * phasePhi n (doGrow n s u v) +
            (if HasStructuralMove inst (doGrow n s u v) then 0 else 1) := by
        unfold globalPotential; simp [hdone', n]
      rw [hpot', hpotS, hexp']
      dsimp only [n] at hphi' ⊢
      split_ifs <;> omega
    · rw [hstep]
      refine ⟨?_, fun _ ↦ ?_⟩
      · simp only [blossomInv_iff]
        exact infeasible_of_computeDelta_none hrun hdel
      · have hpot0 : globalPotential inst { s with done := some false } = 0 := by
          unfold globalPotential; simp
        rw [hpot0, hpotS]; omega
    · rw [hstep]
      obtain ⟨_, hrun', hmove'⟩ := blossomInv_doDualUpdate hrun hnoMove hdel
      have hdone' : (doDualUpdate n s d).done = none := by
        simp only [doDualUpdate_eq]; exact hdone
      have hphi' : phasePhi n (doDualUpdate n s d) = phasePhi n s :=
        phasePhi_doDualUpdate
      have hexp' : exposedCard n (doDualUpdate n s d).mate = exposedCard n s.mate := rfl
      refine ⟨by simp only [blossomInv_iff]; rw [hdone']; exact hrun', fun _ ↦ ?_⟩
      have hpot' : globalPotential inst (doDualUpdate n s d) =
          1 + (exposedCard n (doDualUpdate n s d).mate / 2) * (4 * n + 2) +
            2 * phasePhi n (doDualUpdate n s d) +
            (if HasStructuralMove inst (doDualUpdate n s d) then 0 else 1) := by
        unfold globalPotential; simp [hdone', n]
      rw [hpot', hpotS, hexp', hphi',
        ite_eq_left_of_eq_true _ _ (eq_true hmove'),
        ite_eq_right_of_eq_false _ _ (eq_false hnoMove)]

/-- Initial potential upper bound `globalPotential inst (initState inst) ≤ edmondsSteps n`. -/
theorem globalPotential_initState_le (inst : MinWeightPMInst) :
    globalPotential inst (initState inst) ≤ edmondsSteps inst.cost.length := by
  classical
  let n := inst.cost.length
  unfold globalPotential; simp only [edmondsSteps_eq]
  have hexpLe : exposedCard n (initState inst).mate ≤ n := by
    simp only [exposedCard_eq]
    simpa [Fintype.card_fin] using Finset.card_filter_le (Finset.univ : Finset (Fin n)) _
  have hphiLe : phasePhi n (initState inst) ≤ 2 * n := phasePhi_le n _
  have hdivLe : (exposedCard n (initState inst).mate / 2) * (4 * n + 2) ≤ 2 * n * n + n := by
    have h1 : exposedCard n (initState inst).mate / 2 ≤ n / 2 := Nat.div_le_div_right hexpLe
    calc (exposedCard n (initState inst).mate / 2) * (4 * n + 2)
        ≤ (n / 2) * (4 * n + 2) := Nat.mul_le_mul_right _ h1
      _ = (2 * (n / 2)) * (2 * n + 1) := by ring
      _ ≤ n * (2 * n + 1) := Nat.mul_le_mul_right _ (Nat.mul_div_le n 2)
      _ = 2 * n * n + n := by ring
  dsimp only [n] at hphiLe hdivLe ⊢
  split_ifs <;> omega

/-- After `edmondsSteps n` iterations, `edmondsFinalState inst` satisfies `BlossomInv` and has
terminated (`done.isSome = true`). -/
theorem edmondsFinalState_spec (inst : MinWeightPMInst) :
    BlossomInv inst (edmondsFinalState inst) ∧ (edmondsFinalState inst).done.isSome = true := by
  have hiter : ∀ m : ℕ,
      let st := (blossomStep inst.cost)^[m] (initState inst)
      BlossomInv inst st ∧
      globalPotential inst st ≤ globalPotential inst (initState inst) - m := by
    intro m
    induction m with
    | zero => exact ⟨blossomInv_initState inst, by simp⟩
    | succ m ih =>
      obtain ⟨hinvM, hpotM⟩ := ih
      rw [Function.iterate_succ_apply']
      obtain ⟨hinvNext, hdrop⟩ := blossomStep_preserves_and_decreases hinvM
      refine ⟨hinvNext, ?_⟩
      cases hd : ((blossomStep inst.cost)^[m] (initState inst)).done with
      | none =>
        have := hdrop hd
        omega
      | some b =>
        have hstep : ∀ st : BlossomState, st.done = some b → blossomStep inst.cost st = st := by
          intro st hst; simp only [blossomStep_eq]; simp [hst]
        rw [hstep _ hd]
        have h0 : globalPotential inst ((blossomStep inst.cost)^[m] (initState inst)) = 0 :=
          (globalPotential_eq_zero_iff inst _).mpr (by rw [hd]; rfl)
        rw [h0]; exact Nat.zero_le _
  obtain ⟨hinvF, hpotF⟩ := hiter (edmondsSteps inst.cost.length)
  have hbound := globalPotential_initState_le inst
  have hpot0 : globalPotential inst (edmondsFinalState inst) = 0 := by
    simp only [edmondsFinalState_eq]; omega
  exact ⟨hinvF, (globalPotential_eq_zero_iff inst _).mp hpot0⟩

/-- Exact correctness of Edmonds' polynomial-time decider `decideMinWeightPM`. -/
theorem decideMinWeightPM_eq_true_iff (inst : MinWeightPMInst) :
    inst ∈ MinWeightPerfectMatching ↔ decideMinWeightPM inst = true := by
  obtain ⟨hinv, hdoneSome⟩ := edmondsFinalState_spec inst
  rw [mem_MinWeightPerfectMatching_iff, decideMinWeightPM_eq]
  cases hdone : (edmondsFinalState inst).done with
  | none => rw [hdone] at hdoneSome; cases hdoneSome
  | some b =>
    cases b with
    | false =>
      simp only [blossomInv_iff] at hinv; rw [hdone] at hinv
      simp [hinv]
    | true =>
      simp only [blossomInv_iff] at hinv; rw [hdone] at hinv
      obtain ⟨hpm, hdual, htight, hfull⟩ := hinv
      have hopt := (optimal_of_complementary_slackness inst _ _ _ hpm hdual htight hfull).2
      simpa using hopt

/-- Minimum-weight perfect matching in arbitrary finite graphs with binary edge weights belongs to
the complexity class `P` (Edmonds 1965), verified unconditionally under standard Lean axioms. -/
theorem minWeightPerfectMatching_mem_P :
    MinWeightPerfectMatching ∈ P encMinWeightPMInst :=
  mem_P.mpr ⟨decideMinWeightPM, computableInPolyTime_decideMinWeightPM,
    fun inst ↦ decideMinWeightPM_eq_true_iff inst⟩

end Papers.arxiv_2002_10627
