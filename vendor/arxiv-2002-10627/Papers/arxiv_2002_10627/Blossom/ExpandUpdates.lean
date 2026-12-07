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

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card

import Mathlib.Data.List.GetD
import Mathlib.Data.List.Nodup
import Mathlib.Tactic.Linarith

/-!
# Alternating-Path Indexing Lemmas for Blossom Expansion (`doExpand`)

This module encapsulates the pure list and modular-arithmetic properties of the alternating
re-labeling schedule built inside `doExpand` when expanding an odd-length blossom cycle `r.sub`
starting at entry child index `j`.
-/

public section

namespace Papers.arxiv_2002_10627

/-- Even shift length of the alternating path from child `j` to base child `0` in an odd cycle
of length `L`. -/
@[expose] def expandShift (L j : ℕ) : ℕ :=
  if j = 0 then 0 else if j % 2 = 1 then L - j else j

/-- Characterization of `expandShift`. -/
theorem expandShift_eq (L j : ℕ) :
    expandShift L j = if j = 0 then 0 else if j % 2 = 1 then L - j else j :=
  rfl

/-- Index in `r.sub` visited at step `idx ≤ expandShift L j` of `doExpand`. -/
@[expose] def expandUpdIdx (L j idx : ℕ) : ℕ :=
  if j = 0 then 0 else if j % 2 = 1 then (j + idx) % L else j - idx

/-- Characterization of `expandUpdIdx`. -/
theorem expandUpdIdx_eq (L j idx : ℕ) :
    expandUpdIdx L j idx =
      if j = 0 then 0 else if j % 2 = 1 then (j + idx) % L else j - idx :=
  rfl

/-- The update schedule list computed inside `doExpand`. -/
@[expose] def expandUpdatesList (r : BlossomRec) (j : ℕ) (entry : ℕ × ℕ) (rt : ℕ) :
    List (ℕ × ℕ × Option (ℕ × ℕ) × ℕ) :=
  let L := r.sub.length
  let first := [(r.sub.getD j 0, 2, some entry, rt)]
  if j = 0 then first
  else if j % 2 = 1 then
    first ++ ((List.range (L - j)).map fun step ↦
      let t := j + step
      let cNext := r.sub.getD ((t + 1) % L) 0
      let e := r.bridge.getD t (0, 0)
      let lbl := if step % 2 = 0 then 1 else 2
      (cNext, lbl, some e, rt))
  else
    first ++ ((List.range j).map fun step ↦
      let t := j - 1 - step
      let cNext := r.sub.getD t 0
      let e := r.bridge.getD t (0, 0)
      let lbl := if step % 2 = 0 then 1 else 2
      (cNext, lbl, some (e.2, e.1), rt))

/-- Length of `expandUpdatesList`. -/
theorem expandUpdatesList_length (r : BlossomRec) (j : ℕ) (entry : ℕ × ℕ) (rt : ℕ) :
    (expandUpdatesList r j entry rt).length = expandShift r.sub.length j + 1 := by
  dsimp only [expandUpdatesList, expandShift]
  split_ifs <;> simp

/-- Complete indexing, injectivity, lookup, and unmatched-pair specification for
`expandUpdatesList`. -/
theorem expand_updates_spec (r : BlossomRec) (j : ℕ) (entry : ℕ × ℕ) (rt : ℕ)
    (hgeS : 3 ≤ r.sub.length) (hoddS : Odd r.sub.length) (hndS : r.sub.Nodup)
    (hjLt : j < r.sub.length) :
    let L := r.sub.length
    let shift := expandShift L j
    let updIdx := expandUpdIdx L j
    let updates := expandUpdatesList r j entry rt
    Even shift ∧
    updates.length = shift + 1 ∧
    (∀ idx ≤ shift, updIdx idx < L) ∧
    (∀ i1 ≤ shift, ∀ i2 ≤ shift, updIdx i1 = updIdx i2 → i1 = i2) ∧
    updIdx shift = 0 ∧
    (∀ idx (hidx : idx ≤ shift),
      let u := updates[idx]'(by rw [expandUpdatesList_length]; exact Nat.lt_succ_of_le hidx)
      u.1 = r.sub.getD (updIdx idx) 0 ∧
      u.2.1 = (if idx % 2 = 0 then 2 else 1) ∧
      u.2.2.2 = rt ∧
      (idx = 0 → u.2.2.1 = some entry) ∧
      (0 < idx →
        if j % 2 = 1 then u.2.2.1 = some (r.bridge.getD (j + idx - 1) (0, 0))
        else let e := r.bridge.getD (j - idx) (0, 0); u.2.2.1 = some (e.2, e.1))) ∧
    (∀ u ∈ updates, u.1 ∈ r.sub) ∧
    (∀ i1 (h1 : i1 < updates.length) i2 (h2 : i2 < updates.length),
      (updates[i1]'h1).1 = (updates[i2]'h2).1 → i1 = i2) ∧
    (∀ idx (hidx : idx ≤ shift),
      updates.find? (fun u ↦ decide (u.1 = r.sub.getD (updIdx idx) 0)) =
        some (updates[idx]'(by rw [expandUpdatesList_length]; exact Nat.lt_succ_of_le hidx))) ∧
    (∀ c, (∀ idx ≤ shift, c ≠ r.sub.getD (updIdx idx) 0) →
      updates.find? (fun u ↦ decide (u.1 = c)) = none) ∧
    (∀ i, i < L →
      (∀ idx ≤ shift, r.sub.getD i 0 ≠ r.sub.getD (updIdx idx) 0) →
      ∃ t, t < L ∧ t % 2 = 1 ∧ (i = t ∨ i = t + 1) ∧
        (∀ idx ≤ shift, r.sub.getD t 0 ≠ r.sub.getD (updIdx idx) 0) ∧
        (∀ idx ≤ shift, r.sub.getD ((t + 1) % L) 0 ≠ r.sub.getD (updIdx idx) 0)) := by
  let L := r.sub.length
  let shift := expandShift L j
  let updIdx := expandUpdIdx L j
  let updates := expandUpdatesList r j entry rt
  have hshiftEven : Even shift := by
    obtain ⟨m, hm⟩ := hoddS
    dsimp only [shift, expandShift]
    split_ifs with h0 h1
    · exact ⟨0, rfl⟩
    · exact ⟨(L - j) / 2, by omega⟩
    · exact ⟨j / 2, by omega⟩
  have hupdLen : updates.length = shift + 1 := expandUpdatesList_length r j entry rt
  have hupdIdxLt : ∀ idx ≤ shift, updIdx idx < L := by
    intro idx hidx
    dsimp only [updIdx, expandUpdIdx, shift, expandShift] at hidx ⊢
    split_ifs at hidx ⊢ with h0 h1
    · omega
    · exact Nat.mod_lt _ (by omega)
    · omega
  have hupdIdxInj : ∀ i1 ≤ shift, ∀ i2 ≤ shift, updIdx i1 = updIdx i2 → i1 = i2 := by
    intro i1 h1 i2 h2 heq
    dsimp only [updIdx, expandUpdIdx, shift, expandShift] at h1 h2 heq
    split_ifs at h1 h2 heq with h0 h1'
    · omega
    · by_cases hi1 : i1 = L - j <;> by_cases hi2 : i2 = L - j
      · omega
      · have h1m : (j + i1) % L = 0 := by rw [hi1, Nat.add_sub_cancel' (by omega), Nat.mod_self]
        have h2m : (j + i2) % L = j + i2 := Nat.mod_eq_of_lt (by omega)
        omega
      · have h1m : (j + i1) % L = j + i1 := Nat.mod_eq_of_lt (by omega)
        have h2m : (j + i2) % L = 0 := by rw [hi2, Nat.add_sub_cancel' (by omega), Nat.mod_self]
        omega
      · have h1m : (j + i1) % L = j + i1 := Nat.mod_eq_of_lt (by omega)
        have h2m : (j + i2) % L = j + i2 := Nat.mod_eq_of_lt (by omega)
        omega
    · omega
  have hupdIdxLast : updIdx shift = 0 := by
    dsimp only [updIdx, expandUpdIdx, shift, expandShift]
    split_ifs with h0 h1
    · rfl
    · rw [Nat.add_sub_cancel' (by omega), Nat.mod_self]
    · omega
  have hupdGet : ∀ idx (hidx : idx ≤ shift),
      let u := updates[idx]'(by omega)
      u.1 = r.sub.getD (updIdx idx) 0 ∧
      u.2.1 = (if idx % 2 = 0 then 2 else 1) ∧
      u.2.2.2 = rt ∧
      (idx = 0 → u.2.2.1 = some entry) ∧
      (0 < idx →
        if j % 2 = 1 then u.2.2.1 = some (r.bridge.getD (j + idx - 1) (0, 0))
        else let e := r.bridge.getD (j - idx) (0, 0); u.2.2.1 = some (e.2, e.1)) := by
    intro idx hidx
    dsimp only [updates, expandUpdatesList, updIdx, expandUpdIdx, shift, expandShift] at hidx ⊢
    split_ifs at hidx ⊢ with h0 h1
    · have hi0 : idx = 0 := by omega
      subst hi0
      refine ⟨by simp [h0], rfl, rfl, fun _ ↦ rfl, fun h ↦ by omega⟩
    · by_cases hi0 : idx = 0
      · subst hi0
        have hmod : (j + 0) % L = j := Nat.mod_eq_of_lt (by omega)
        rw [hmod]
        refine ⟨by simp, by simp, by simp, fun _ ↦ by simp, fun h ↦ by omega⟩
      · have hstepLt : idx - 1 < L - j := by omega
        have hgetU : ([(r.sub.getD j 0, 2, some entry, rt)] ++
            (List.range (L - j)).map fun step ↦
              (r.sub.getD ((j + step + 1) % L) 0, if step % 2 = 0 then 1 else 2,
                some (r.bridge.getD (j + step) (0, 0)), rt))[idx]'(by simp; omega) =
            (r.sub.getD ((j + (idx - 1) + 1) % L) 0, if (idx - 1) % 2 = 0 then 1 else 2,
              some (r.bridge.getD (j + (idx - 1)) (0, 0)), rt) := by
          rw [List.getElem_append_right (by simp; omega)]
          simp [List.getElem_map, List.getElem_range]
        have heq1 : j + (idx - 1) + 1 = j + idx := by omega
        have heq2 : j + (idx - 1) = j + idx - 1 := by omega
        have hparEq : (if (idx - 1) % 2 = 0 then (1 : ℕ) else 2) =
            (if idx % 2 = 0 then 2 else 1) := by
          by_cases he : idx % 2 = 0
          · have : (idx - 1) % 2 ≠ 0 := by omega
            simp [he, this]
          · have : (idx - 1) % 2 = 0 := by omega
            simp [he, this]
        refine ⟨by rw [hgetU, heq1], by rw [hgetU]; exact hparEq, by rw [hgetU],
          fun h ↦ absurd h hi0, fun _ ↦ by rw [hgetU, heq2]⟩
    · by_cases hi0 : idx = 0
      · subst hi0
        refine ⟨by simp, by simp, by simp, fun _ ↦ by simp, fun h ↦ by omega⟩
      · have hstepLt : idx - 1 < j := by omega
        have hgetU : ([(r.sub.getD j 0, 2, some entry, rt)] ++
            (List.range j).map fun step ↦
              let t := j - 1 - step
              let e := r.bridge.getD t (0, 0)
              (r.sub.getD t 0, if step % 2 = 0 then 1 else 2,
                some (e.2, e.1), rt))[idx]'(by simp; omega) =
            let t := j - 1 - (idx - 1)
            let e := r.bridge.getD t (0, 0)
            (r.sub.getD t 0, if (idx - 1) % 2 = 0 then 1 else 2, some (e.2, e.1), rt) := by
          rw [List.getElem_append_right (by simp; omega)]
          simp [List.getElem_map, List.getElem_range]
        have heq1 : j - 1 - (idx - 1) = j - idx := by omega
        have hparEq : (if (idx - 1) % 2 = 0 then (1 : ℕ) else 2) =
            (if idx % 2 = 0 then 2 else 1) := by
          by_cases he : idx % 2 = 0
          · have : (idx - 1) % 2 ≠ 0 := by omega
            simp [he, this]
          · have : (idx - 1) % 2 = 0 := by omega
            simp [he, this]
        refine ⟨by rw [hgetU, heq1], by rw [hgetU]; exact hparEq, by rw [hgetU],
          fun h ↦ absurd h hi0, fun _ ↦ by rw [hgetU, heq1]⟩
  have hupdMemSub : ∀ u ∈ updates, u.1 ∈ r.sub := by
    intro u hu
    obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hu
    have hle : idx ≤ shift := by omega
    rw [(hupdGet idx hle).1, List.getD_eq_getElem _ _ (hupdIdxLt idx hle)]
    exact List.getElem_mem _
  have hupdFstInj : ∀ i1 (h1 : i1 < updates.length) i2 (h2 : i2 < updates.length),
      (updates[i1]'h1).1 = (updates[i2]'h2).1 → i1 = i2 := by
    intro i1 h1 i2 h2 heq
    have hle1 : i1 ≤ shift := by omega
    have hle2 : i2 ≤ shift := by omega
    rw [(hupdGet i1 hle1).1, (hupdGet i2 hle2).1,
      List.getD_eq_getElem _ _ (hupdIdxLt i1 hle1),
      List.getD_eq_getElem _ _ (hupdIdxLt i2 hle2)] at heq
    have hidxEq : updIdx i1 = updIdx i2 :=
      congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hndS)
        (a₁ := ⟨updIdx i1, hupdIdxLt i1 hle1⟩) (a₂ := ⟨updIdx i2, hupdIdxLt i2 hle2⟩) heq)
    exact hupdIdxInj i1 hle1 i2 hle2 hidxEq
  have hupdFind : ∀ idx (hidx : idx ≤ shift),
      updates.find? (fun u ↦ decide (u.1 = r.sub.getD (updIdx idx) 0)) =
        some (updates[idx]'(by omega)) := by
    intro idx hidx
    rw [List.find?_eq_some_iff_getElem]
    refine ⟨by simp [(hupdGet idx hidx).1], idx, by omega, rfl, fun i hi ↦ ?_⟩
    simp only [Bool.not_eq_true', decide_eq_false_iff_not]
    intro heq
    have heq' : (updates[i]'(by omega)).1 = (updates[idx]'(by omega)).1 :=
      heq.trans (hupdGet idx hidx).1.symm
    have := hupdFstInj i (by omega) idx (by omega) heq'
    omega
  have hupdFindNone : ∀ c, (∀ idx ≤ shift, c ≠ r.sub.getD (updIdx idx) 0) →
      updates.find? (fun u ↦ decide (u.1 = c)) = none := by
    intro c hne
    rw [List.find?_eq_none]
    intro u hu
    obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hu
    have hle : idx ≤ shift := by omega
    simp only [decide_eq_true_eq]
    intro heq
    exact hne idx hle (heq.symm.trans (hupdGet idx hle).1)
  have hnonUpdPair : ∀ i (hi : i < L),
      (∀ idx ≤ shift, r.sub.getD i 0 ≠ r.sub.getD (updIdx idx) 0) →
      ∃ t, t < L ∧ t % 2 = 1 ∧ (i = t ∨ i = t + 1) ∧
        (∀ idx ≤ shift, r.sub.getD t 0 ≠ r.sub.getD (updIdx idx) 0) ∧
        (∀ idx ≤ shift, r.sub.getD ((t + 1) % L) 0 ≠ r.sub.getD (updIdx idx) 0) := by
    intro i hi hnotU
    have hiNe0 : i ≠ 0 := by
      intro h0
      exact hnotU shift le_rfl (by rw [h0, hupdIdxLast])
    have hiNeUpd : ∀ idx ≤ shift, i ≠ updIdx idx := fun idx hidx heq ↦
      hnotU idx hidx (by rw [heq])
    dsimp only [updIdx, expandUpdIdx, shift, expandShift] at hiNeUpd
    split_ifs at hiNeUpd with hj0 hj1
    · by_cases hiOdd : i % 2 = 1
      · refine ⟨i, hi, hiOdd, Or.inl rfl, fun idx hidx ↦ ?_, fun idx hidx ↦ ?_⟩
        · exact hnotU idx hidx
        · have hi1Lt : i + 1 < L := by obtain ⟨m, hm⟩ := hoddS; omega
          have hmod : (i + 1) % L = i + 1 := Nat.mod_eq_of_lt hi1Lt
          rw [hmod]
          intro heq
          have hEq' : r.sub[i + 1]'hi1Lt = r.sub[updIdx idx]'(hupdIdxLt idx hidx) := by
            rw [← List.getD_eq_getElem _ 0, ← List.getD_eq_getElem _ 0]; exact heq
          have hidxEq := congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hndS)
            (a₁ := ⟨i + 1, hi1Lt⟩) (a₂ := ⟨updIdx idx, hupdIdxLt idx hidx⟩) hEq')
          have h0' : updIdx idx = 0 := by simp only [updIdx, expandUpdIdx, hj0, ↓reduceIte]
          dsimp only at hidxEq; omega
      · refine ⟨i - 1, by omega, by omega, Or.inr (by omega), fun idx hidx ↦ ?_, fun idx hidx ↦ ?_⟩
        · intro heq
          have h0' : updIdx idx = 0 := by simp only [updIdx, expandUpdIdx, hj0, ↓reduceIte]
          rw [h0'] at heq
          have hEq' : r.sub[i - 1]'(by omega) = r.sub[0]'(by omega) := by
            rw [← List.getD_eq_getElem _ 0, ← List.getD_eq_getElem _ 0]; exact heq
          have hidxEq := congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hndS)
            (a₁ := ⟨i - 1, by omega⟩) (a₂ := ⟨0, by omega⟩) hEq')
          dsimp only at hidxEq; omega
        · have hmod : (i - 1 + 1) % L = i := by
            rw [Nat.sub_add_cancel (by omega), Nat.mod_eq_of_lt hi]
          rw [hmod]; exact hnotU idx hidx
    · have hiLtJ : i < j := by
        by_contra hge
        have hidx : i - j ≤ L - j := by omega
        have heq := hiNeUpd (i - j) hidx
        have hmod : (j + (i - j)) % L = i := by
          rw [Nat.add_sub_cancel' (by omega), Nat.mod_eq_of_lt hi]
        exact heq hmod.symm
      have hnotRange : ∀ m, 1 ≤ m → m < j → ∀ idx ≤ shift,
          r.sub.getD m 0 ≠ r.sub.getD (updIdx idx) 0 := fun m hm1 hmj idx hidx heq ↦ by
        have hEqIdx : m = updIdx idx := by
          have hEq' : r.sub[m]'(by omega) = r.sub[updIdx idx]'(hupdIdxLt idx hidx) := by
            rw [← List.getD_eq_getElem _ 0, ← List.getD_eq_getElem _ 0]; exact heq
          exact congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hndS)
            (a₁ := ⟨m, by omega⟩) (a₂ := ⟨updIdx idx, hupdIdxLt idx hidx⟩) hEq')
        dsimp only [updIdx, expandUpdIdx, shift, expandShift] at hEqIdx hidx
        rw [ite_eq_right_of_eq_false _ _ (eq_false hj0),
          ite_eq_left_of_eq_true _ _ (eq_true hj1)] at hEqIdx hidx
        by_cases hlast : idx = L - j
        · rw [hlast, Nat.add_sub_cancel' (by omega), Nat.mod_self] at hEqIdx; omega
        · rw [Nat.mod_eq_of_lt (by omega)] at hEqIdx; omega
      by_cases hiOdd : i % 2 = 1
      · refine ⟨i, hi, hiOdd, Or.inl rfl, hnotRange i (by omega) hiLtJ, ?_⟩
        have hmod : (i + 1) % L = i + 1 := Nat.mod_eq_of_lt (by omega)
        rw [hmod]; exact hnotRange (i + 1) (by omega) (by omega)
      · refine ⟨i - 1, by omega, by omega, Or.inr (by omega),
          hnotRange (i - 1) (by omega) (by omega), ?_⟩
        have hmod : (i - 1 + 1) % L = i := by
          rw [Nat.sub_add_cancel (by omega), Nat.mod_eq_of_lt hi]
        rw [hmod]; exact hnotRange i (by omega) hiLtJ
    · have hiGtJ : j < i := by
        by_contra hle
        have heq := hiNeUpd (j - i) (by omega)
        exact heq (by omega)
      have hnotRange : ∀ m, j < m → m < L → ∀ idx ≤ shift,
          r.sub.getD m 0 ≠ r.sub.getD (updIdx idx) 0 := fun m hjm hmL idx hidx heq ↦ by
        have hEqIdx : m = updIdx idx := by
          have hEq' : r.sub[m]'hmL = r.sub[updIdx idx]'(hupdIdxLt idx hidx) := by
            rw [← List.getD_eq_getElem _ 0, ← List.getD_eq_getElem _ 0]; exact heq
          exact congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hndS)
            (a₁ := ⟨m, hmL⟩) (a₂ := ⟨updIdx idx, hupdIdxLt idx hidx⟩) hEq')
        dsimp only [updIdx, expandUpdIdx, shift, expandShift] at hEqIdx hidx
        rw [ite_eq_right_of_eq_false _ _ (eq_false hj0),
          ite_eq_right_of_eq_false _ _ (eq_false hj1)] at hEqIdx hidx
        omega
      by_cases hiOdd : i % 2 = 1
      · refine ⟨i, hi, hiOdd, Or.inl rfl, hnotRange i hiGtJ hi, ?_⟩
        obtain ⟨m, hm⟩ := hoddS
        have hmod : (i + 1) % L = i + 1 := Nat.mod_eq_of_lt (by omega)
        rw [hmod]; exact hnotRange (i + 1) (by omega) (by omega)
      · refine ⟨i - 1, by omega, by omega, Or.inr (by omega),
          hnotRange (i - 1) (by omega) (by omega), ?_⟩
        have hmod : (i - 1 + 1) % L = i := by
          rw [Nat.sub_add_cancel (by omega), Nat.mod_eq_of_lt hi]
        rw [hmod]; exact hnotRange i hiGtJ hi
  exact ⟨hshiftEven, hupdLen, hupdIdxLt, hupdIdxInj, hupdIdxLast,
    hupdGet, hupdMemSub, hupdFstInj, hupdFind, hupdFindNone, hnonUpdPair⟩


/-! ### Preservation and Strict Potential Decrease for `doExpand` -/

/-- First half of `blossomInv_doExpand`: proves `BlossomRecValid`, `LaminarSurface`,
`DualParityInv`, and all surface/label/parent/root accessor lemmas for `doExpand`. -/
theorem expand_rec_laminar_dual {inst : MinWeightPMInst} {s : BlossomState}
    {k : Fin inst.cost.length} {r : BlossomRec}
    (hrun : BlossomRunningInv inst s)
    (hlb : s.label.getD (inst.cost.length + k.1) 0 = 2)
    (hget : s.blossoms.getD k.1 none = some r)
    (hz0 : r.z = 0) :
    let n := inst.cost.length
    let b := n + k.1
    let s' := doExpand n s b
    let L := r.sub.length
    let entry := (s.parentEdge.getD b none).getD (0, 0)
    let rt := s.root.getD b b
    let j := findIdxDefault r.sub fun c ↦ blossomVerts n s.blossoms c entry.2
    let shift := expandShift L j
    let updIdx := expandUpdIdx L j
    let updates := expandUpdatesList r j entry rt
    BlossomLengths n s' ∧
    s'.mate = s.mate ∧ s'.y = s.y ∧
    (∀ k' < n, s'.blossoms.getD k' none = if k' = k.1 then none else s.blossoms.getD k' none) ∧
    (∀ c, c ≠ b → blossomVertSet n s'.blossoms c = blossomVertSet n s.blossoms c) ∧
    (∀ c, c ≠ b → blossomBase n s'.blossoms c = blossomBase n s.blossoms c) ∧
    (∀ x : Fin n,
      (s.surface.getD x.1 x.1 ≠ b → s'.surface.getD x.1 x.1 = s.surface.getD x.1 x.1) ∧
      (s.surface.getD x.1 x.1 = b →
        ∃ c ∈ r.sub, s'.surface.getD x.1 x.1 = c ∧ x ∈ blossomVertSet n s.blossoms c)) ∧
    (∀ {c1 c2}, c1 ∈ r.sub → c2 ∈ r.sub →
      ∀ x : Fin n, x ∈ blossomVertSet n s.blossoms c1 → x ∈ blossomVertSet n s.blossoms c2 →
      c1 = c2) ∧
    (∀ {c}, c ∈ r.sub → ∀ x : Fin n, x ∈ blossomVertSet n s.blossoms c →
      s'.surface.getD x.1 x.1 = c) ∧
    (∀ c ∈ r.sub, ¬ IsSurfaceBlossom n s c) ∧
    (∀ c, IsSurfaceBlossom n s' c ↔ c ∈ r.sub ∨ (c ≠ b ∧ IsSurfaceBlossom n s c)) ∧
    (∀ k' : Fin n, ∀ r' : BlossomRec, s'.blossoms.getD k'.1 none = some r' →
      BlossomRecValid inst s'.mate s'.y s'.blossoms (n + k'.1) r') ∧
    LaminarSurface n s' ∧
    DualParityInv inst s' ∧
    j < L ∧
    (∀ c ∈ r.sub,
      let baseC := blossomBase n s.blossoms c
      (∃ hb : baseC < n, (⟨baseC, hb⟩ : Fin n) ∈ blossomVertSet n s.blossoms c ∧
        ∀ w : Fin n, w ∈ blossomVertSet n s.blossoms c → s.mate.getD baseC none ≠ some w.1) ∧
      (∀ v : Fin n, v ∈ blossomVertSet n s.blossoms c → v.1 ≠ baseC →
        ∃ w : Fin n, w ∈ blossomVertSet n s.blossoms c ∧ s.mate.getD v.1 none = some w.1)) ∧
    (∀ t, t < L →
      let e := r.bridge.getD t (0, 0)
      let c1 := r.sub.getD t 0
      let c2 := r.sub.getD ((t + 1) % L) 0
      ∃ (hu : e.1 < n) (hv : e.2 < n),
        (⟨e.1, hu⟩ : Fin n) ∈ blossomVertSet n s.blossoms c1 ∧
        (⟨e.2, hv⟩ : Fin n) ∈ blossomVertSet n s.blossoms c2 ∧
        c1 ≠ c2 ∧ (pmGraph inst).Adj ⟨e.1, hu⟩ ⟨e.2, hv⟩ ∧
        isTightEdge inst.cost s.y e.1 e.2 = true ∧
        (t % 2 = 1 →
          e.1 = blossomBase n s.blossoms c1 ∧ e.2 = blossomBase n s.blossoms c2 ∧
          s.mate.getD e.1 none = some e.2)) ∧
    (∀ idx ≤ shift,
      s'.label.getD (r.sub.getD (updIdx idx) 0) 0 = if idx % 2 = 0 then 2 else 1) ∧
    (∀ idx (hidx : idx ≤ shift),
      s'.parentEdge.getD (r.sub.getD (updIdx idx) 0) none =
        (updates[idx]'(by rw [expandUpdatesList_length]; exact Nat.lt_succ_of_le hidx)).2.2.1) ∧
    (∀ idx ≤ shift,
      s'.root.getD (r.sub.getD (updIdx idx) 0) (r.sub.getD (updIdx idx) 0) = rt) ∧
    (∀ c < 2 * n, (∀ idx ≤ shift, c ≠ r.sub.getD (updIdx idx) 0) →
      s'.label.getD c 0 = (if c = b || natMem r.sub c then 0 else s.label.getD c 0) ∧
      s'.parentEdge.getD c none =
        (if c = b || natMem r.sub c then none else s.parentEdge.getD c none) ∧
      s'.root.getD c c = (if c = b || natMem r.sub c then c else s.root.getD c c)) ∧
    (∀ c < 2 * n, c ≠ b → c ∉ r.sub →
      s'.label.getD c 0 = s.label.getD c 0 ∧
      s'.parentEdge.getD c none = s.parentEdge.getD c none ∧
      s'.root.getD c c = s.root.getD c c) := by
  classical
  let n := inst.cost.length
  set b := n + k.1
  obtain ⟨hnEven, hlen, hmValid, hexV, hrec, hlam,
    ⟨hdual, htightM, hsamePar, ⟨pPar, hpar⟩⟩, ⟨hlabB, ⟨depth, hdepth⟩⟩⟩ := hrun
  have hbSurf : IsSurfaceBlossom n s b := by
    by_contra hnot
    have := (hlabB b (by omega)).2 hnot
    omega
  have hvr := hrec k r hget
  obtain ⟨_, _, hvlen, hoddV, hgeV, hgeS, hoddS, hndS, hbrLen, hsubAct,
    hsubDisj, hpart, hmaxSub, hbridges, hbase0, hbaseP, hinnerP, hnotSelf⟩ := hvr
  have hnotSelfB : b ∉ r.sub := hnotSelf
  obtain ⟨hbaseLt, hbaseInR, hbaseOutR⟩ := hbaseP
  have hbn : b - n = k.1 := by omega
  let s' := doExpand n s b
  let L := r.sub.length
  let entry := (s.parentEdge.getD b none).getD (0, 0)
  let rt := s.root.getD b b
  let j := findIdxDefault r.sub fun c ↦ blossomVerts n s.blossoms c entry.2
  let updates : List (ℕ × ℕ × Option (ℕ × ℕ) × ℕ) := expandUpdatesList r j entry rt
  have hget' : s.blossoms.getD (b - n) none = some r := by rw [hbn]; exact hget
  have hs'Def : s' =
      let bl' := listSet s.blossoms (b - n) none
      let surface' := (List.range n).map fun x ↦
        if s.surface.getD x x = b then (r.sub.find? fun c ↦ blossomVerts n bl' c x).getD x
        else s.surface.getD x x
      let label' := (List.range (2 * n)).map fun c ↦
        match updates.find? fun u ↦ decide (u.1 = c) with
        | some u => u.2.1
        | none => if c = b || natMem r.sub c then 0 else s.label.getD c 0
      let parent' := (List.range (2 * n)).map fun c ↦
        match updates.find? fun u ↦ decide (u.1 = c) with
        | some u => u.2.2.1
        | none => if c = b || natMem r.sub c then none else s.parentEdge.getD c none
      let root' := (List.range (2 * n)).map fun c ↦
        match updates.find? fun u ↦ decide (u.1 = c) with
        | some u => u.2.2.2
        | none => if c = b || natMem r.sub c then c else s.root.getD c c
      { s with
          blossoms := bl'
          surface := surface'
          label := label'
          parentEdge := parent'
          root := root' } := by
    unfold s'; simp only [doExpand_eq]
    rw [hget']
    rfl
  have hs'Mate : s'.mate = s.mate := by rw [hs'Def]
  have hs'Y : s'.y = s.y := by rw [hs'Def]
  obtain ⟨⟨pIn, qIn, hpeB, hbpNeB, hqInB, hlbpIn, hadjIn, htightIn, hrtB, hdepB, hoddDepB⟩,
    ⟨mOut, hmOut, hbmNeB, hlbmOut, hmOutBase, hpeOut⟩⟩ := (hdepth b hbSurf).2.2.2.2 hlb
  have hbaseBEq : blossomBase n s.blossoms b = r.base := by
    simp only [blossomBase_eq]; rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega)), hbn, hget]
  have hVbEq : blossomVertSet n s.blossoms b = blossomVertFinset n r :=
    blossomVertSet_of_some (by omega) (by rw [hbn]; exact hget)
  have hentryEq : entry = (pIn.1, qIn.1) := by unfold entry; rw [hpeB]; rfl
  have hbl'Get : ∀ k' < n, s'.blossoms.getD k' none =
      if k' = k.1 then none else s.blossoms.getD k' none := by
    intro k' hk'
    rw [hs'Def]; dsimp only
    rw [listSet_getD _ _ _ _ _ (hlen.2.2.1.symm ▸ hk'), hbn]
  have hbl'Verts : ∀ c v, c ≠ b →
    blossomVerts n s'.blossoms c v = blossomVerts n s.blossoms c v := by
    intro c v hne
    simp only [blossomVerts_eq]
    split_ifs with hlt
    · rfl
    · by_cases hcn : c - n < n
      · rw [hbl'Get (c - n) hcn, ite_eq_right_of_eq_false _ _ (eq_false (by omega))]
      · have h1 : s'.blossoms.getD (c - n) none = none := by
          apply List.getD_eq_default
          rw [hs'Def]; dsimp only; rw [listSet_length, hlen.2.2.1]; omega
        have h2 : s.blossoms.getD (c - n) none = none :=
          List.getD_eq_default _ _ (by rw [hlen.2.2.1]; omega)
        rw [h1, h2]
  have hbl'VertSet : ∀ c, c ≠ b → blossomVertSet n s'.blossoms c = blossomVertSet n s.blossoms c :=
    fun c hne ↦ by ext v; simp [blossomVertSet_eq, hbl'Verts c v.1 hne]
  have hbl'Base : ∀ c, c ≠ b → blossomBase n s'.blossoms c = blossomBase n s.blossoms c := by
    intro c hne
    simp only [blossomBase_eq]
    split_ifs with hlt
    · rfl
    · by_cases hcn : c - n < n
      · rw [hbl'Get (c - n) hcn, ite_eq_right_of_eq_false _ _ (eq_false (by omega))]
      · have h1 : s'.blossoms.getD (c - n) none = none := by
          apply List.getD_eq_default
          rw [hs'Def]; dsimp only; rw [listSet_length, hlen.2.2.1]; omega
        have h2 : s.blossoms.getD (c - n) none = none :=
          List.getD_eq_default _ _ (by rw [hlen.2.2.1]; omega)
        rw [h1, h2]
  have hact'Iff : ∀ c, IsActiveBlossom n s'.blossoms c ↔
    c ≠ b ∧ IsActiveBlossom n s.blossoms c := by
    intro c
    simp only [isActiveBlossom_iff]
    by_cases hcb : c = b
    · subst hcb
      simp only [ne_eq, not_true_eq_false, false_and, iff_false, not_or, not_and]
      refine ⟨by omega, fun _ _ ↦ ?_⟩
      rw [hbn, hbl'Get k.1 k.isLt]
      simp only [↓reduceIte, Option.isSome_none, Bool.false_eq_true, not_false_eq_true]
    · simp only [hcb, ne_eq, not_false_eq_true, true_and]
      refine or_congr_right (and_congr_right fun hge ↦ and_congr_right fun hlt2 ↦ ?_)
      rw [hbl'Get (c - n) (by omega), ite_eq_right_of_eq_false _ _ (eq_false (by omega))]
  have hbiEq : ∀ u v : Fin n,
      blossomInternalSum n s'.blossoms u v = blossomInternalSum n s.blossoms u v := by
    intro u v
    simp only [blossomInternalSum_eq]
    refine Finset.sum_congr rfl fun k' _ ↦ ?_
    rw [hbl'Get k'.1 k'.isLt]
    by_cases hk' : k'.1 = k.1
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hk'), hk', hget]; dsimp only; rw [hz0]
      split_ifs <;> rfl
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hk')]
  have hsurf'Char : ∀ x : Fin n,
      (s.surface.getD x.1 x.1 ≠ b → s'.surface.getD x.1 x.1 = s.surface.getD x.1 x.1) ∧
      (s.surface.getD x.1 x.1 = b →
        ∃ c ∈ r.sub, s'.surface.getD x.1 x.1 = c ∧ x ∈ blossomVertSet n s.blossoms c) := by
    intro x
    have hgetS : s'.surface.getD x.1 x.1 =
        if s.surface.getD x.1 x.1 = b then
          (r.sub.find? fun c ↦ blossomVerts n s'.blossoms c x.1).getD x.1
        else s.surface.getD x.1 x.1 := by
      rw [hs'Def]; dsimp only
      rw [list_getD_range_map _ _ _ x.isLt]
    constructor
    · intro hne; rw [hgetS, ite_eq_right_of_eq_false _ _ (eq_false hne)]
    · intro heq
      rw [hgetS, ite_eq_left_of_eq_true _ _ (eq_true heq)]
      have hxR : x ∈ blossomVertFinset n r := hVbEq ▸ (heq ▸ (hlam.2.2 x).2.1)
      obtain ⟨c0, hc0Mem, hxC0⟩ := (hpart x).mp hxR
      have hc0NeB : c0 ≠ b := fun h ↦ hnotSelfB (h ▸ hc0Mem)
      have hpred0 : blossomVerts n s'.blossoms c0 x.1 = true := by
        rw [hbl'Verts c0 x.1 hc0NeB]
        exact (Finset.mem_filter.mp hxC0).2
      cases hf : r.sub.find? (fun c ↦ blossomVerts n s'.blossoms c x.1) with
      | none =>
        have hcontr := List.find?_eq_none.mp hf c0 hc0Mem
        rw [hpred0] at hcontr; exact absurd rfl hcontr
      | some c =>
        have hcMem := List.mem_of_find?_eq_some hf
        have hcPred : blossomVerts n s'.blossoms c x.1 = true :=
          List.find?_some (p := fun c ↦ blossomVerts n s'.blossoms c x.1) hf
        have hcNeB : c ≠ b := fun h ↦ hnotSelfB (h ▸ hcMem)
        rw [hbl'Verts c x.1 hcNeB] at hcPred
        exact ⟨c, hcMem, rfl, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hcPred⟩⟩
  have hsubUniq : ∀ {c1 c2}, c1 ∈ r.sub → c2 ∈ r.sub →
      ∀ x : Fin n, x ∈ blossomVertSet n s.blossoms c1 → x ∈ blossomVertSet n s.blossoms c2 →
      c1 = c2 := by
    intro c1 c2 h1 h2 x hx1 hx2
    obtain ⟨i1, hi1, rfl⟩ := List.getElem_of_mem h1
    obtain ⟨i2, hi2, rfl⟩ := List.getElem_of_mem h2
    by_contra hne
    have hiNe : i1 ≠ i2 := fun h ↦ hne (by subst h; rfl)
    exact Finset.disjoint_left.mp (hsubDisj i1 hi1 i2 hi2 hiNe) hx1 hx2
  have hsurf'OfChild : ∀ {c}, c ∈ r.sub → ∀ x : Fin n, x ∈ blossomVertSet n s.blossoms c →
      s'.surface.getD x.1 x.1 = c := by
    intro c hc x hxC
    have hxB : x ∈ blossomVertSet n s.blossoms b := hVbEq.symm ▸ ((hpart x).mpr ⟨c, hc, hxC⟩)
    obtain ⟨v0, hv0⟩ := hbSurf
    have hsxB : s.surface.getD x.1 x.1 = b := by
      have := (hlam.2.2 v0).2.2.2 x (hv0.symm ▸ hxB); rw [this, hv0]
    obtain ⟨c', hc'Mem, hsx', hxC'⟩ := (hsurf'Char x).2 hsxB
    rw [hsx', hsubUniq hc'Mem hc x hxC' hxC]
  have hchildNotSurfS : ∀ c ∈ r.sub, ¬ IsSurfaceBlossom n s c := by
    intro c hc ⟨x, hx⟩
    have hcAct := (hsubAct c hc).1
    have hxC : x ∈ blossomVertSet n s.blossoms c := hx ▸ (hlam.2.2 x).2.1
    have hxB : x ∈ blossomVertSet n s.blossoms b := hVbEq.symm ▸ ((hpart x).mpr ⟨c, hc, hxC⟩)
    obtain ⟨v0, hv0⟩ := hbSurf
    have hsxB : s.surface.getD x.1 x.1 = b := by
      have := (hlam.2.2 v0).2.2.2 x (hv0.symm ▸ hxB); rw [this, hv0]
    exact hnotSelfB ((hx.symm.trans hsxB) ▸ hc)
  have hchildNonempty : ∀ c ∈ r.sub, (blossomVertSet n s.blossoms c).Nonempty := by
    intro c hc
    rcases (hsubAct c hc).1 with hlt | ⟨hge, hlt2, hsome⟩
    · exact ⟨⟨c, hlt⟩, (mem_blossomVertSet_of_lt hlt ⟨c, hlt⟩).mpr rfl⟩
    · obtain ⟨rc, hrc⟩ := Option.isSome_iff_exists.mp hsome
      have hV := blossomVertSet_of_some hge hrc
      obtain ⟨_, _, _, _, hgeC, _⟩ := hrec ⟨c - n, by omega⟩ rc hrc
      rw [hV]; exact Finset.card_pos.mp (by omega)
  have hsurf'Iff : ∀ c, IsSurfaceBlossom n s' c ↔
      c ∈ r.sub ∨ (c ≠ b ∧ IsSurfaceBlossom n s c) := by
    intro c
    constructor
    · rintro ⟨x, hx⟩
      by_cases hsx : s.surface.getD x.1 x.1 = b
      · obtain ⟨c', hc'Mem, hsx', _⟩ := (hsurf'Char x).2 hsx
        exact Or.inl ((hsx'.symm.trans hx) ▸ hc'Mem)
      · have hsx' := (hsurf'Char x).1 hsx
        exact Or.inr ⟨(hsx'.symm.trans hx) ▸ hsx, ⟨x, hsx'.symm.trans hx⟩⟩
    · rintro (hc | ⟨hne, ⟨x, hx⟩⟩)
      · obtain ⟨x, hxC⟩ := hchildNonempty c hc
        exact ⟨x, hsurf'OfChild hc x hxC⟩
      · exact ⟨x, ((hsurf'Char x).1 (hx.symm ▸ hne)).trans hx⟩
  -- 1. Laminarity of `s'`:
  have hlam' : LaminarSurface n s' := by
    refine ⟨?_, ?_, ?_⟩
    · intro b1 b2 h1 h2
      rw [hact'Iff] at h1 h2
      rw [hbl'VertSet b1 h1.1, hbl'VertSet b2 h2.1]
      exact hlam.1 b1 b2 h1.2 h2.2
    · intro b1 b2 h1 h2 heq
      rw [hact'Iff] at h1 h2
      rw [hbl'VertSet b1 h1.1, hbl'VertSet b2 h2.1] at heq
      exact hlam.2.1 b1 b2 h1.2 h2.2 heq
    · intro x
      by_cases hsxB : s.surface.getD x.1 x.1 = b
      · obtain ⟨c, hcMem, hsx', hxC⟩ := (hsurf'Char x).2 hsxB
        have hcNeB : c ≠ b := fun h ↦ hnotSelfB (h ▸ hcMem)
        have hcAct : IsActiveBlossom n s.blossoms c := (hsubAct c hcMem).1
        rw [hsx']
        refine ⟨(hact'Iff c).mpr ⟨hcNeB, hcAct⟩, (hbl'VertSet c hcNeB).symm ▸ hxC, ?_, ?_⟩
        · intro d hd hxD
          rw [hact'Iff] at hd
          rw [hbl'VertSet d hd.1] at hxD ⊢
          rw [hbl'VertSet c hcNeB]
          have hdSubB : blossomVertSet n s.blossoms d ⊆ blossomVertSet n s.blossoms b :=
            hsxB ▸ (hlam.2.2 x).2.2.1 d hd.2 hxD
          have hdNeB : blossomVertSet n s.blossoms d ≠ blossomVertSet n s.blossoms b := fun heq ↦
            hd.1 (hlam.2.1 d b hd.2 (isActiveBlossom_of_surface hlam hbSurf) heq)
          have hdSS : blossomVertSet n s.blossoms d ⊂ blossomVertFinset n r :=
            hVbEq ▸ Finset.ssubset_iff_subset_ne.mpr ⟨hdSubB, hdNeB⟩
          obtain ⟨c2, hc2Mem, hdSubC2⟩ := hmaxSub d hd.2 hdSS
          have hcEq : c = c2 := hsubUniq hcMem hc2Mem x hxC (hdSubC2 hxD)
          exact hcEq ▸ hdSubC2
        · intro w hw
          rw [hbl'VertSet c hcNeB] at hw
          exact hsurf'OfChild hcMem w hw
      · have hsx' := (hsurf'Char x).1 hsxB
        rw [hsx']
        have hxLam := hlam.2.2 x
        refine ⟨(hact'Iff _).mpr ⟨hsxB, hxLam.1⟩, (hbl'VertSet _ hsxB).symm ▸ hxLam.2.1, ?_, ?_⟩
        · intro d hd hxD
          rw [hact'Iff] at hd
          rw [hbl'VertSet d hd.1] at hxD ⊢
          rw [hbl'VertSet _ hsxB]
          exact hxLam.2.2.1 d hd.2 hxD
        · intro w hw
          rw [hbl'VertSet _ hsxB] at hw
          have hsw := hxLam.2.2.2 w hw
          exact ((hsurf'Char w).1 (hsw.symm ▸ hsxB)).trans hsw
  -- 2. `BlossomRecValid` preserved for all remaining `k' ≠ k`:
  have hrec' : ∀ k' : Fin n, ∀ r' : BlossomRec, s'.blossoms.getD k'.1 none = some r' →
      BlossomRecValid inst s'.mate s'.y s'.blossoms (n + k'.1) r' := by
    intro k' r' hr'
    rw [hbl'Get k'.1 k'.isLt] at hr'
    by_cases hk' : k'.1 = k.1
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hk')] at hr'; cases hr'
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hk')] at hr'
      obtain ⟨hz0', hzeven', hvlen', hoddV', hgeV', hgeS', hoddS', hndS', hbrLen', hsubAct',
        hsubDisj', hpart', hmaxSub', hbridges', hbase0', hbaseP', hinnerP', hnotSelf'⟩ :=
        hrec k' r' hr'
      have hbNotIn : b ∉ r'.sub := by
        intro hbMem
        have hss := (hsubAct' b hbMem).2
        obtain ⟨v0, hv0⟩ := hbSurf
        have hv0B : v0 ∈ blossomVertSet n s.blossoms b := hv0 ▸ (hlam.2.2 v0).2.1
        have hk'Sub : n + k'.1 - n = k'.1 := by omega
        have hactK' : IsActiveBlossom n s.blossoms (n + k'.1) :=
          Or.inr ⟨Nat.le_add_right n k'.1, by omega, by rw [hk'Sub, hr']; rfl⟩
        have hVeq' : blossomVertSet n s.blossoms (n + k'.1) = blossomVertFinset n r' :=
          blossomVertSet_of_some (Nat.le_add_right n k'.1) (by rw [hk'Sub]; exact hr')
        have hv0K' : v0 ∈ blossomVertSet n s.blossoms (n + k'.1) := hVeq'.symm ▸ hss.1 hv0B
        have hsubBack := (hlam.2.2 v0).2.2.1 (n + k'.1) hactK' hv0K'
        rw [hv0, hVeq'] at hsubBack
        exact hss.2 hsubBack
      have hsubNeB : ∀ c ∈ r'.sub, c ≠ b := fun c hc h ↦ hbNotIn (h ▸ hc)
      rw [hs'Mate, hs'Y]
      refine ⟨hz0', hzeven', hvlen', hoddV', hgeV', hgeS', hoddS', hndS', hbrLen', ?_, ?_, ?_, ?_,
        ?_, ?_, hbaseP', hinnerP', hnotSelf'⟩
      · intro c hc
        have hcNe := hsubNeB c hc
        have ⟨h1, h2⟩ := hsubAct' c hc
        exact ⟨(hact'Iff c).mpr ⟨hcNe, h1⟩, by rw [hbl'VertSet c hcNe]; exact h2⟩
      · intro i hi j' hj' hij
        rw [hbl'VertSet _ (hsubNeB _ (List.getElem_mem hi)),
          hbl'VertSet _ (hsubNeB _ (List.getElem_mem hj'))]
        exact hsubDisj' i hi j' hj' hij
      · intro v
        rw [hpart' v]
        exact exists_congr fun c ↦ and_congr_right fun hc ↦ by rw [hbl'VertSet c (hsubNeB c hc)]
      · intro d hd hss
        rw [hact'Iff] at hd
        rw [hbl'VertSet d hd.1] at hss
        obtain ⟨c, hc, hsub⟩ := hmaxSub' d hd.2 hss
        exact ⟨c, hc, by rw [hbl'VertSet d hd.1, hbl'VertSet c (hsubNeB c hc)]; exact hsub⟩
      · intro t ht
        obtain ⟨hu, hv, h1, h2, hadj, htigh, hoddT⟩ := hbridges' t ht
        have hc1Mem : r'.sub.getD t 0 ∈ r'.sub := by
          rw [List.getD_eq_getElem _ _ ht]; exact List.getElem_mem ht
        have hmod := Nat.mod_lt (t + 1) (by omega : 0 < r'.sub.length)
        have hc2Mem : r'.sub.getD ((t + 1) % r'.sub.length) 0 ∈ r'.sub := by
          rw [List.getD_eq_getElem _ _ hmod]; exact List.getElem_mem hmod
        refine ⟨hu, hv, by rw [hbl'VertSet _ (hsubNeB _ hc1Mem)]; exact h1,
          by rw [hbl'VertSet _ (hsubNeB _ hc2Mem)]; exact h2, hadj,
          by rw [hbiEq]; exact htigh, fun ho ↦ ?_⟩
        rw [hbl'Base _ (hsubNeB _ hc1Mem), hbl'Base _ (hsubNeB _ hc2Mem)]
        exact hoddT ho
      · have h0Mem : r'.sub.getD 0 0 ∈ r'.sub := by
          rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem (by omega)
        rw [hbl'Base _ (hsubNeB _ h0Mem)]; exact hbase0'
  -- 3. Detailed characterization of `j` and `updates`:
  have hjSpec : j < L ∧ qIn ∈ blossomVertSet n s.blossoms (r.sub.getD j 0) := by
    have hqR : qIn ∈ blossomVertFinset n r := hVbEq ▸ hqInB
    obtain ⟨c0, hc0Mem, hqC0⟩ := (hpart qIn).mp hqR
    have hexQ : ∃ c ∈ r.sub, blossomVerts n s.blossoms c entry.2 = true :=
      ⟨c0, hc0Mem, by rw [hentryEq]; exact (Finset.mem_filter.mp hqC0).2⟩
    have ⟨hjlt, hjp, _⟩ := findIdxDefault_spec r.sub
      (fun c ↦ blossomVerts n s.blossoms c entry.2) hexQ
    refine ⟨hjlt, ?_⟩
    rw [List.getD_eq_getElem _ _ hjlt]
    have h2 : entry.2 = qIn.1 := congrArg Prod.snd hentryEq
    have hp : blossomVerts n s.blossoms (r.sub[j]'hjlt) qIn.1 = true := h2 ▸ hjp hjlt
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ qIn, hp⟩
  obtain ⟨hjLt, hqInJ⟩ := hjSpec
  -- Every child base is valid inside its child vertex set:
  have hchildBase : ∀ c ∈ r.sub,
      let baseC := blossomBase n s.blossoms c
      (∃ hb : baseC < n, (⟨baseC, hb⟩ : Fin n) ∈ blossomVertSet n s.blossoms c ∧
        ∀ w : Fin n, w ∈ blossomVertSet n s.blossoms c → s.mate.getD baseC none ≠ some w.1) ∧
      (∀ v : Fin n, v ∈ blossomVertSet n s.blossoms c → v.1 ≠ baseC →
        ∃ w : Fin n, w ∈ blossomVertSet n s.blossoms c ∧ s.mate.getD v.1 none = some w.1) := by
    intro c hc
    rcases (hsubAct c hc).1 with hlt | ⟨hge, hlt2, hsome⟩
    · have hbEq : blossomBase n s.blossoms c = c := by
        simp only [blossomBase_eq]; rw [ite_eq_left_of_eq_true _ _ (eq_true hlt)]
      rw [hbEq]
      refine ⟨⟨hlt, (mem_blossomVertSet_of_lt hlt ⟨c, hlt⟩).mpr rfl, fun w hw hm ↦ ?_⟩,
        fun v hv hne ↦ absurd ((mem_blossomVertSet_of_lt hlt v).mp hv) hne⟩
      have hwc : w.1 = c := (mem_blossomVertSet_of_lt hlt w).mp hw
      obtain ⟨_, hadj, _⟩ := hmValid.2 ⟨c, hlt⟩ w.1 hm
      exact hadj.ne (Fin.ext hwc.symm)
    · obtain ⟨rc, hrc⟩ := Option.isSome_iff_exists.mp hsome
      have hbEq : blossomBase n s.blossoms c = rc.base := by
        simp only [blossomBase_eq]; rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega)), hrc]
      have hVc : blossomVertSet n s.blossoms c = blossomVertFinset n rc :=
        blossomVertSet_of_some hge hrc
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hbp, hin, _⟩ :=
        hrec ⟨c - n, by omega⟩ rc hrc
      rw [hbEq, hVc]; exact ⟨hbp, hin⟩
  -- Every bridge `r.bridge[t]` is tight (`isTightEdge = true`) in `s`!
  have hbridgeTight : ∀ t (ht : t < L),
      let e := r.bridge.getD t (0, 0)
      let c1 := r.sub.getD t 0
      let c2 := r.sub.getD ((t + 1) % L) 0
      ∃ (hu : e.1 < n) (hv : e.2 < n),
        (⟨e.1, hu⟩ : Fin n) ∈ blossomVertSet n s.blossoms c1 ∧
        (⟨e.2, hv⟩ : Fin n) ∈ blossomVertSet n s.blossoms c2 ∧
        c1 ≠ c2 ∧ (pmGraph inst).Adj ⟨e.1, hu⟩ ⟨e.2, hv⟩ ∧
        isTightEdge inst.cost s.y e.1 e.2 = true ∧
        (t % 2 = 1 → e.1 = blossomBase n s.blossoms c1 ∧ e.2 = blossomBase n s.blossoms c2 ∧
          s.mate.getD e.1 none = some e.2) := by
    intro t ht
    obtain ⟨hu, hv, h1, h2, hadj, htigh, hoddT⟩ := hbridges t ht
    have hmod := Nat.mod_lt (t + 1) (by omega : 0 < L)
    have hc1Mem : r.sub.getD t 0 ∈ r.sub := by
      rw [List.getD_eq_getElem _ _ ht]; exact List.getElem_mem ht
    have hc2Mem : r.sub.getD ((t + 1) % L) 0 ∈ r.sub := by
      rw [List.getD_eq_getElem _ _ hmod]; exact List.getElem_mem hmod
    have hneIdx : t ≠ (t + 1) % L := by
      by_cases hlast : t + 1 < L
      · rw [Nat.mod_eq_of_lt hlast]; omega
      · have : t + 1 = L := by omega
        rw [this, Nat.mod_self]; omega
    have hcNe : r.sub.getD t 0 ≠ r.sub.getD ((t + 1) % L) 0 := by
      rw [List.getD_eq_getElem _ _ ht, List.getD_eq_getElem _ _ hmod]
      intro heq
      exact hneIdx ((List.nodup_iff_injective_getElem.mp hndS) (a₁ := ⟨t, ht⟩)
        (a₂ := ⟨(t + 1) % L, hmod⟩) heq |> congrArg Fin.val)
    have hs1 := hsurf'OfChild hc1Mem ⟨_, hu⟩ h1
    have hs2 := hsurf'OfChild hc2Mem ⟨_, hv⟩ h2
    have hbi0' := blossomInternalSum_eq_zero_of_surface_ne hlam'
      (u := ⟨_, hu⟩) (v := ⟨_, hv⟩) (by dsimp only; rw [hs1, hs2]; exact hcNe)
    rw [← hbiEq ⟨_, hu⟩ ⟨_, hv⟩, hbi0', sub_zero] at htigh
    exact ⟨hu, hv, h1, h2, hcNe, hadj,
      (isTightEdge_eq_true_iff inst s.y ⟨_, hu⟩ ⟨_, hv⟩).mpr ⟨hadj, htigh⟩, hoddT⟩
  -- Explicit `shift` (always even!) and exact indexing of `updates`:
  let shift : ℕ := expandShift L j
  let updIdx : ℕ → ℕ := expandUpdIdx L j
  obtain ⟨hshiftEven, hupdLen, hupdIdxLt, hupdIdxInj, hupdIdxLast, hupdGet, hupdMemSub,
    hupdFstInj, hupdFind, hupdFindNone, hnonUpdPair⟩ :=
    expand_updates_spec r j entry rt hgeS hoddS hndS hjLt
  -- Accessor lemmas for `s'.label`, `s'.parentEdge`, `s'.root`:
  have hlbl'OfUpd : ∀ idx ≤ shift,
      s'.label.getD (r.sub.getD (updIdx idx) 0) 0 = if idx % 2 = 0 then 2 else 1 := by
    intro idx hidx
    have hcMem : r.sub.getD (updIdx idx) 0 ∈ r.sub := by
      rw [List.getD_eq_getElem _ _ (hupdIdxLt idx hidx)]; exact List.getElem_mem _
    have hcLt : r.sub.getD (updIdx idx) 0 < 2 * n :=
      lt_two_mul_of_isActiveBlossom (hsubAct _ hcMem).1
    rw [hs'Def]; dsimp only
    rw [list_getD_range_map _ _ _ hcLt, hupdFind idx hidx]
    exact (hupdGet idx hidx).2.1
  have hpe'OfUpd : ∀ idx (hidx : idx ≤ shift),
      s'.parentEdge.getD (r.sub.getD (updIdx idx) 0) none =
        (updates[idx]'(by rw [expandUpdatesList_length]; exact Nat.lt_succ_of_le hidx)).2.2.1 := by
    intro idx hidx
    have hcMem : r.sub.getD (updIdx idx) 0 ∈ r.sub := by
      rw [List.getD_eq_getElem _ _ (hupdIdxLt idx hidx)]; exact List.getElem_mem _
    have hcLt : r.sub.getD (updIdx idx) 0 < 2 * n :=
      lt_two_mul_of_isActiveBlossom (hsubAct _ hcMem).1
    rw [hs'Def]; dsimp only
    rw [list_getD_range_map _ _ _ hcLt, hupdFind idx hidx]
  have hrt'OfUpd : ∀ idx ≤ shift,
      s'.root.getD (r.sub.getD (updIdx idx) 0) (r.sub.getD (updIdx idx) 0) = rt := by
    intro idx hidx
    have hcMem : r.sub.getD (updIdx idx) 0 ∈ r.sub := by
      rw [List.getD_eq_getElem _ _ (hupdIdxLt idx hidx)]; exact List.getElem_mem _
    have hcLt : r.sub.getD (updIdx idx) 0 < 2 * n :=
      lt_two_mul_of_isActiveBlossom (hsubAct _ hcMem).1
    rw [hs'Def]; dsimp only
    rw [list_getD_range_map _ _ _ hcLt, hupdFind idx hidx]
    exact (hupdGet idx hidx).2.2.1
  have hnotUpdGet : ∀ c < 2 * n, (∀ idx ≤ shift, c ≠ r.sub.getD (updIdx idx) 0) →
      s'.label.getD c 0 = (if c = b || natMem r.sub c then 0 else s.label.getD c 0) ∧
      s'.parentEdge.getD c none =
        (if c = b || natMem r.sub c then none else s.parentEdge.getD c none) ∧
      s'.root.getD c c = (if c = b || natMem r.sub c then c else s.root.getD c c) := by
    intro c hc hne
    rw [hs'Def]; dsimp only
    rw [list_getD_range_map _ _ _ hc, list_getD_range_map _ _ _ hc, list_getD_range_map _ _ _ hc,
      hupdFindNone c hne]
    exact ⟨rfl, rfl, rfl⟩
  have houtsideGet : ∀ c < 2 * n, c ≠ b → c ∉ r.sub →
      s'.label.getD c 0 = s.label.getD c 0 ∧
      s'.parentEdge.getD c none = s.parentEdge.getD c none ∧
      s'.root.getD c c = s.root.getD c c := by
    intro c hc hneB hnotSub
    have hnotUpd : ∀ idx ≤ shift, c ≠ r.sub.getD (updIdx idx) 0 := fun idx hidx heq ↦ by
      have hcMem : r.sub.getD (updIdx idx) 0 ∈ r.sub := by
        rw [List.getD_eq_getElem _ _ (hupdIdxLt idx hidx)]; exact List.getElem_mem _
      exact hnotSub (heq ▸ hcMem)
    have hnm : natMem r.sub c = false := by
      cases h : natMem r.sub c
      · rfl
      · exact absurd ((natMem_eq_true_iff r.sub c).mp h) hnotSub
    have hcond : (decide (c = b) || natMem r.sub c) = false := by simp [hneB, hnm]
    obtain ⟨h1, h2, h3⟩ := hnotUpdGet c hc hnotUpd
    simp only [hcond, Bool.false_eq_true, ↓reduceIte] at h1 h2 h3
    exact ⟨h1, h2, h3⟩
  -- 4. `DualParityInv inst s'`:
  have hdualInv' : DualParityInv inst s' := by
    refine ⟨⟨?_, ?_⟩, ?_, ?_, ⟨pPar, ?_⟩⟩
    · intro k' r' hr'
      have hvr' := hrec' k' r' hr'
      exact ⟨hvr'.1, hvr'.2.2.2.1⟩
    · intro u v hadj
      rw [hs'Y, hbiEq]; exact hdual.2 u v hadj
    · intro u v hmuv
      rw [hs'Mate] at hmuv
      rw [hs'Y, hbiEq]; exact htightM u v hmuv
    · intro u v hsame'
      rw [hs'Y]
      by_cases huB : s.surface.getD u.1 u.1 = b
      · obtain ⟨c, hcMem, hsu', _⟩ := (hsurf'Char u).2 huB
        have hvB : s.surface.getD v.1 v.1 = b := by
          by_contra hvNe
          have hsv' := (hsurf'Char v).1 hvNe
          exact hchildNotSurfS c hcMem ⟨v, (hsv'.symm.trans (hsame'.symm.trans hsu'))⟩
        exact hsamePar u v (huB.trans hvB.symm)
      · have hsu' := (hsurf'Char u).1 huB
        have hvNe : s.surface.getD v.1 v.1 ≠ b := by
          intro hvB
          obtain ⟨c, hcMem, hsv', _⟩ := (hsurf'Char v).2 hvB
          exact hchildNotSurfS c hcMem ⟨u, (hsu'.symm.trans (hsame'.trans hsv'))⟩
        have hsv' := (hsurf'Char v).1 hvNe
        exact hsamePar u v (hsu'.symm.trans (hsame'.trans hsv'))
    · intro x hlbx
      rw [hs'Y]
      by_cases hxB : s.surface.getD x.1 x.1 = b
      · exact hpar x (Or.inr (hxB.symm ▸ hlb))
      · have hsx' := (hsurf'Char x).1 hxB
        have hnotSub : s.surface.getD x.1 x.1 ∉ r.sub := fun hc ↦
          hchildNotSurfS _ hc ⟨x, rfl⟩
        have hsxLt : s.surface.getD x.1 x.1 < 2 * n :=
          lt_two_mul_of_isActiveBlossom (hlam.2.2 x).1
        rw [hsx', (houtsideGet _ hsxLt hxB hnotSub).1] at hlbx
        exact hpar x hlbx
  have hlen' : BlossomLengths n s' :=
    ⟨by rw [hs'Def]; exact hlen.1, by rw [hs'Def]; exact hlen.2.1,
      by rw [hs'Def]; dsimp only; rw [listSet_length]; exact hlen.2.2.1,
      by rw [hs'Def]; simp, by rw [hs'Def]; simp,
      by rw [hs'Def]; simp, by rw [hs'Def]; simp⟩
  exact ⟨hlen',
    hs'Mate, hs'Y, hbl'Get, hbl'VertSet, hbl'Base, hsurf'Char, @hsubUniq, @hsurf'OfChild,
    hchildNotSurfS, hsurf'Iff, hrec', hlam', hdualInv', hjLt, hchildBase, hbridgeTight,
    hlbl'OfUpd, hpe'OfUpd, hrt'OfUpd, hnotUpdGet, houtsideGet⟩


end Papers.arxiv_2002_10627
