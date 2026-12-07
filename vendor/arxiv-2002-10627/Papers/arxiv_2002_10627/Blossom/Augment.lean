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

public import Papers.arxiv_2002_10627.Blossom.Reroot
public import Papers.arxiv_2002_10627.Blossom.ShrinkCycle

import Mathlib.Data.Finset.Card
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.Perm.Basic
import Mathlib.Tactic.Linarith

/-!
# Augmentation Preservation and Exposed-Vertex Decrease for `doAugment`

This module proves `blossomInv_doAugment`: augmenting along a tight Outer–Outer edge `(u, v)`
between two distinct alternating trees preserves `BlossomInv` (via `runReroot_spec`,
`applyMatchPairs`, and `blossomInv_resetForest`) and strictly reduces `exposedCard` by `2`.
-/

public section

namespace Papers.arxiv_2002_10627

/-- Local congruence helper for `List.getElem`. -/
private theorem aug_getElem_congr {α : Type*} (l : List α) {i j : ℕ}
    (hi : i < l.length) (hj : j < l.length) (h : i = j) : l[i]'hi = l[j]'hj := by
  subst h; rfl

/-- Helper: flattening the endpoint-surface pairs along `edgesOf p` reproduces `p.take (2 * m)`
when `p.length = 2 * m + 1`. -/
private theorem flatMap_odd_indices_eq_take {p : List ℕ} {m : ℕ} (hlen : p.length = 2 * m + 1) :
    (((List.range p.length).filter fun idx ↦ decide (idx % 2 = 1)).flatMap fun idx ↦
      [p.getD (idx - 1) 0, p.getD idx 0]) = p.take (2 * m) := by
  induction m generalizing p with
  | zero =>
    simp only [Nat.mul_zero, Nat.zero_add] at hlen ⊢
    rw [hlen]
    simp
  | succ m ih =>
    have hge2 : 2 ≤ p.length := by omega
    have hsplit : p.length = (2 * m + 1) + 2 := by omega
    have hfilt : ((List.range ((2 * m + 1) + 2)).filter fun idx ↦ decide (idx % 2 = 1)) =
        ((List.range (2 * m + 1)).filter fun idx ↦ decide (idx % 2 = 1)) ++ [2 * m + 1] := by
      rw [show (2 * m + 1) + 2 = ((2 * m + 1) + 1) + 1 by omega,
        List.range_succ, List.range_succ, List.filter_append, List.filter_append]
      have h1 : ([2 * m + 1].filter fun idx ↦ decide (idx % 2 = 1)) = [2 * m + 1] := by
        simp [show (2 * m + 1) % 2 = 1 by omega]
      have h2 : ([2 * m + 1 + 1].filter fun idx ↦ decide (idx % 2 = 1)) = [] := by
        simp [show (2 * m + 1 + 1) % 2 ≠ 1 by omega]
      rw [h1, h2, List.append_nil]
    have htakeInit : (p.take (2 * m + 1)).length = 2 * m + 1 := by
      rw [List.length_take]; omega
    have hih := ih htakeInit
    have htakeTake : (p.take (2 * m + 1)).take (2 * m) = p.take (2 * m) := by
      rw [List.take_take, Nat.min_eq_left (by omega)]
    rw [htakeTake] at hih
    have hcongr : (((List.range (2 * m + 1)).filter fun idx ↦ decide (idx % 2 = 1)).flatMap
        fun idx ↦ [p.getD (idx - 1) 0, p.getD idx 0]) =
      (((List.range (p.take (2 * m + 1)).length).filter fun idx ↦ decide (idx % 2 = 1)).flatMap
        fun idx ↦ [(p.take (2 * m + 1)).getD (idx - 1) 0, (p.take (2 * m + 1)).getD idx 0]) := by
      rw [htakeInit]
      refine List.flatMap_congr fun idx hidx ↦ ?_
      have hlt : idx < 2 * m + 1 := List.mem_range.mp (List.mem_filter.mp hidx).1
      rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega),
        List.getD_eq_getElem _ _ (by rw [htakeInit]; omega),
        List.getD_eq_getElem _ _ (by rw [htakeInit]; omega),
        List.getElem_take, List.getElem_take]
    have htakeStep : p.take (2 * (m + 1)) =
        p.take (2 * m) ++ [p.getD (2 * m) 0, p.getD (2 * m + 1) 0] := by
      have h1 : p.take (2 * m + 1) = p.take (2 * m) ++ [p[2 * m]'(by omega)] := by
        rw [List.take_add_one, List.getElem?_eq_getElem (by omega : 2 * m < p.length)]; simp
      have h2 : p.take (2 * m + 2) = p.take (2 * m + 1) ++ [p[2 * m + 1]'(by omega)] := by
        rw [List.take_add_one, List.getElem?_eq_getElem (by omega : 2 * m + 1 < p.length)]; simp
      rw [show 2 * (m + 1) = 2 * m + 2 by omega, h2, h1, List.append_assoc,
        List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)]
      rfl
    rw [hsplit, hfilt, List.flatMap_append, hcongr, hih, htakeStep]
    simp

/-- Helper: every odd-index parent edge on an alternating root-to-Outer path is tight and joins
`p[idx - 1]` to `p[idx]`. -/
private theorem aug_edgesOf_spec {inst : MinWeightPMInst} {s : BlossomState}
    (hrun : BlossomRunningInv inst s) {depth : ℕ → ℕ} (hdepth : ForestDepthSpec inst s depth)
    {b : ℕ} (hbSurf : IsSurfaceBlossom inst.cost.length s b) (hlb : s.label.getD b 0 = 1) :
    let n := inst.cost.length
    let p := pathFromRoot n s b
    let edges := ((List.range p.length).filter fun idx ↦ decide (idx % 2 = 1)).map fun idx ↦
      (s.parentEdge.getD (p.getD idx 0) none).getD (0, 0)
    Even (depth b) ∧
    p.length = depth b + 1 ∧
    p.Nodup ∧
    p.getD 0 0 = s.root.getD b b ∧
    p.getD (depth b) 0 = b ∧
    s.mate.getD (blossomBase n s.blossoms (s.root.getD b b)) none = none ∧
    (∀ c ∈ p, IsSurfaceBlossom n s c ∧ s.root.getD c c = s.root.getD b b ∧
      (s.label.getD c 0 = 1 ∨ s.label.getD c 0 = 2) ∧
      (s.mate.getD (blossomBase n s.blossoms c) none = none → c = s.root.getD b b)) ∧
    (∀ c ∈ p, ∀ x : Fin n, s.surface.getD x.1 x.1 = c →
      ∀ y : Fin n, s.mate.getD x.1 none = some y.1 → s.surface.getD y.1 y.1 ∈ p) ∧
    (∀ e ∈ edges,
      ∃ (hu : e.1 < n) (hv : e.2 < n),
        (pmGraph inst).Adj ⟨e.1, hu⟩ ⟨e.2, hv⟩ ∧
        s.y.getD e.1 0 + s.y.getD e.2 0 -
          blossomInternalSum n s.blossoms ⟨e.1, hu⟩ ⟨e.2, hv⟩ =
          (2 * pmEdgeWeight inst s(⟨e.1, hu⟩, ⟨e.2, hv⟩) : ℤ)) ∧
    (edges.flatMap fun e ↦ [s.surface.getD e.1 e.1, s.surface.getD e.2 e.2]) =
      p.take (depth b) := by
  let n := inst.cost.length
  have hrunOrig : BlossomRunningInv inst s := hrun
  obtain ⟨_, _, hmValid, _, hrec, hlam, _, _⟩ := hrun
  obtain ⟨_, hlenP, h0P, hlastP, hndP, hallP, hconP⟩ := pathFromRoot_spec hdepth hbSurf (Or.inl hlb)
  dsimp only
  generalize pathFromRoot inst.cost.length s b = p at *
  have hdepEven : depth b % 2 = 0 := by
    have h := (hallP (depth b) (by omega)).2.2.2
    have hget : p[depth b]'(by omega) = b := by
      rw [← List.getD_eq_getElem p 0 (by omega)]; exact hlastP
    rw [hget, hlb] at h; split_ifs at h <;> omega
  have hEven : Even (depth b) := ⟨depth b / 2, by omega⟩
  have hrtEq : p[0]'(by omega) = s.root.getD b b := by
    rw [← List.getD_eq_getElem p 0 (by omega)]; exact h0P
  have hrtSurf : IsSurfaceBlossom n s (s.root.getD b b) := hrtEq ▸ (hallP 0 (by omega)).1
  have hrtDep : depth (s.root.getD b b) = 0 := hrtEq ▸ (hallP 0 (by omega)).2.1
  have hrtLbl : s.label.getD (s.root.getD b b) 0 = 1 := by
    have h := (hallP 0 (by omega)).2.2.2; rw [hrtEq] at h; exact h
  have hrtExp : s.mate.getD (blossomBase n s.blossoms (s.root.getD b b)) none = none := by
    cases hm : s.mate.getD (blossomBase n s.blossoms (s.root.getD b b)) none with
    | none => rfl
    | some _ =>
      exfalso
      obtain ⟨_, _, _, _, _, _, hdep, _⟩ :=
        (hdepth _ hrtSurf).2.2.2.1 hrtLbl (by rw [hm]; rfl)
      omega
  have hnodeProps : ∀ c ∈ p, IsSurfaceBlossom n s c ∧ s.root.getD c c = s.root.getD b b ∧
      (s.label.getD c 0 = 1 ∨ s.label.getD c 0 = 2) ∧
      (s.mate.getD (blossomBase n s.blossoms c) none = none → c = s.root.getD b b) := by
    intro c hc
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc
    obtain ⟨hsurfI, hdepI, hrtI, hlblI⟩ := hallP i hi
    refine ⟨hsurfI, hrtI, by split_ifs at hlblI <;> [exact Or.inl hlblI; exact Or.inr hlblI],
      fun hexp ↦ ?_⟩
    have hd0 := ((hdepth _ hsurfI).2.1 hexp).2.2.2
    have hi0 : i = 0 := by omega
    subst hi0; exact hrtEq
  have hmateClosed : ∀ c ∈ p, ∀ x : Fin n, s.surface.getD x.1 x.1 = c →
      ∀ y : Fin n, s.mate.getD x.1 none = some y.1 → s.surface.getD y.1 y.1 ∈ p := by
    intro c hc x hsx y hxy
    by_cases hsame : s.surface.getD y.1 y.1 = c
    · rw [hsame]; exact hc
    · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc
      obtain ⟨hsurfI, hdepI, _, hlblI⟩ := hallP i hi
      have hxBase : x.1 = blossomBase n s.blossoms (p[i]'hi) := by
        rcases isActiveBlossom_of_surface hlam hsurfI with hlt | ⟨hge, _, hsome⟩
        · have h1 := (mem_blossomVertSet_of_lt hlt x).mp (hsx ▸ (hlam.2.2 x).2.1)
          simp only [blossomBase_eq]; rw [ite_eq_left_of_eq_true _ _ (eq_true hlt)]; exact h1
        · obtain ⟨rc, hrc⟩ := Option.isSome_iff_exists.mp hsome
          have hbaseEq : blossomBase n s.blossoms (p[i]'hi) = rc.base := by
            simp only [blossomBase_eq]; rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega)), hrc]
          rw [hbaseEq]
          by_contra hneB
          obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hinnerC, _⟩ :=
            hrec ⟨p[i]'hi - n, by omega⟩ rc hrc
          have hxR : x ∈ blossomVertFinset n rc :=
            (blossomVertSet_of_some hge hrc) ▸ (hsx ▸ (hlam.2.2 x).2.1)
          obtain ⟨w, hwR, hxw⟩ := hinnerC x hxR hneB
          rw [hxy] at hxw
          have hyEq : y = w := Fin.ext (Option.some.inj hxw)
          have hyIn : y ∈ blossomVertSet n s.blossoms (p[i]'hi) :=
            (blossomVertSet_of_some hge hrc).symm ▸ (hyEq ▸ hwR)
          have hsy := (hlam.2.2 x).2.2.2 y (hsx.symm ▸ hyIn)
          exact hsame (hsy.trans hsx)
      by_cases hiE : i % 2 = 0
      · simp only [hiE, ↓reduceIte] at hlblI
        obtain ⟨m, hm, _, _, hpeI, _, _, _⟩ :=
          (hdepth _ hsurfI).2.2.2.1 hlblI (by rw [← hxBase, hxy]; rfl)
        rw [← hxBase, hxy] at hm
        have hym : y = m := Fin.ext (Option.some.inj hm)
        have hiPos : 0 < i := by
          by_contra h0
          have hi0 : i = 0 := by omega
          subst hi0; rw [hrtEq] at hxBase
          rw [← hxBase, hxy] at hrtExp; cases hrtExp
        have hpar := hconP (i - 1) (by omega)
        have hpar' : parentBlossom s (p[i]'hi) = some (p[i - 1]'(by omega)) := by
          simpa only [show i - 1 + 1 = i by omega] using hpar
        simp only [parentBlossom_eq] at hpar'; rw [hpeI] at hpar'
        rw [hym, Option.some.inj hpar']
        exact List.getElem_mem (by omega)
      · simp only [hiE, ↓reduceIte] at hlblI
        obtain ⟨_, ⟨m, hm, _, _, _, hpeM⟩⟩ := (hdepth _ hsurfI).2.2.2.2 hlblI
        have hmOrig := hm
        rw [← hxBase, hxy] at hm
        have hym : y = m := Fin.ext (Option.some.inj hm)
        have hiNext : i + 1 < p.length := by omega
        have hparNext := hconP i hiNext
        have hnextSurf := (hallP (i + 1) hiNext).1
        have hnextLbl : s.label.getD (p[i + 1]'hiNext) 0 = 1 := by
          have h := (hallP (i + 1) hiNext).2.2.2
          simp only [show (i + 1) % 2 = 0 by omega, ↓reduceIte] at h; exact h
        have hnextSome :
            (s.mate.getD (blossomBase n s.blossoms (p[i + 1]'hiNext)) none).isSome := by
          cases hm2 : s.mate.getD (blossomBase n s.blossoms (p[i + 1]'hiNext)) none with
          | none =>
            have hd0 := ((hdepth _ hnextSurf).2.1 hm2).2.2.2
            have hdI1 := (hallP (i + 1) hiNext).2.1; omega
          | some _ => rfl
        obtain ⟨m', hm', hne', _, hpeNext, _, _, _⟩ :=
          (hdepth _ hnextSurf).2.2.2.1 hnextLbl hnextSome
        simp only [parentBlossom_eq] at hparNext; rw [hpeNext] at hparNext
        have hsm' : s.surface.getD m'.1 m'.1 = p[i]'hi := Option.some.inj hparNext
        obtain ⟨hbNextLt, hbNextIn, _⟩ := (hdepth _ hnextSurf).1
        obtain ⟨_, _, hsym'⟩ := hmValid.2 ⟨_, hbNextLt⟩ m'.1 hm'
        have hm'Base : m'.1 = blossomBase n s.blossoms (p[i]'hi) := by
          rcases isActiveBlossom_of_surface hlam hsurfI with hlt | ⟨hge, _, hsome⟩
          · have h1 := (mem_blossomVertSet_of_lt hlt m').mp (hsm' ▸ (hlam.2.2 m').2.1)
            simp only [blossomBase_eq]; rw [ite_eq_left_of_eq_true _ _ (eq_true hlt)]; exact h1
          · obtain ⟨rc, hrc⟩ := Option.isSome_iff_exists.mp hsome
            have hbaseEq : blossomBase n s.blossoms (p[i]'hi) = rc.base := by
              simp only [blossomBase_eq]
              rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega)), hrc]
            rw [hbaseEq]
            by_contra hneB
            obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hinnerC, _⟩ :=
              hrec ⟨p[i]'hi - n, by omega⟩ rc hrc
            have hm'R : m' ∈ blossomVertFinset n rc :=
              (blossomVertSet_of_some hge hrc) ▸ (hsm' ▸ (hlam.2.2 m').2.1)
            obtain ⟨w, hwR, hmw⟩ := hinnerC m' hm'R hneB
            rw [hsym'] at hmw
            have hfin : (⟨blossomBase n s.blossoms (p[i + 1]'hiNext), hbNextLt⟩ : Fin n) = w :=
              Fin.ext (Option.some.inj hmw)
            have hbaseInC : (⟨blossomBase n s.blossoms (p[i + 1]'hiNext), hbNextLt⟩ : Fin n) ∈
                blossomVertSet n s.blossoms (p[i]'hi) :=
              (blossomVertSet_of_some hge hrc).symm ▸ (hfin ▸ hwR)
            obtain ⟨vn, hvn⟩ := hnextSurf
            have hs1 := (hlam.2.2 vn).2.2.2 ⟨_, hbNextLt⟩ (hvn.symm ▸ hbNextIn)
            have hs2 := (hlam.2.2 m').2.2.2 ⟨_, hbNextLt⟩ (hsm'.symm ▸ hbaseInC)
            exact hne' (by rw [← hs2, hs1, hvn])
        rw [← hm'Base, hsym'] at hmOrig
        have hmEq : m.1 = blossomBase n s.blossoms (p[i + 1]'hiNext) :=
          (Option.some.inj hmOrig).symm
        obtain ⟨vn, hvn⟩ := hnextSurf
        have hsM : s.surface.getD m.1 m.1 = p[i + 1]'hiNext := by
          have := (hlam.2.2 vn).2.2.2 ⟨_, hbNextLt⟩ (hvn.symm ▸ hbNextIn)
          rw [hmEq, this, hvn]
        rw [hym, hsM]; exact List.getElem_mem hiNext
  have hidxEdge : ∀ idx, idx < p.length → idx % 2 = 1 →
      let e := (s.parentEdge.getD (p.getD idx 0) none).getD (0, 0)
      ∃ (hu : e.1 < n) (hv : e.2 < n),
        s.surface.getD e.1 e.1 = p.getD (idx - 1) 0 ∧
        s.surface.getD e.2 e.2 = p.getD idx 0 ∧
        (pmGraph inst).Adj ⟨e.1, hu⟩ ⟨e.2, hv⟩ ∧
        s.y.getD e.1 0 + s.y.getD e.2 0 -
          blossomInternalSum n s.blossoms ⟨e.1, hu⟩ ⟨e.2, hv⟩ =
          (2 * pmEdgeWeight inst s(⟨e.1, hu⟩, ⟨e.2, hv⟩) : ℤ) := by
    intro idx hidxLt hidxOdd
    have hpSurf := (hallP (idx - 1) (by omega)).1
    have hcSurf := (hallP idx hidxLt).1
    have hpNeC : p[idx - 1]'(by omega) ≠ p[idx]'hidxLt := by
      intro heq
      have := congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hndP)
        (a₁ := ⟨idx - 1, by omega⟩) (a₂ := ⟨idx, hidxLt⟩) heq)
      dsimp only at this; omega
    have hpar : parentBlossom s (p[idx]'hidxLt) = some (p[idx - 1]'(by omega)) := by
      simpa only [show idx - 1 + 1 = idx by omega] using hconP (idx - 1) (by omega)
    have hlc2 : s.label.getD (p[idx]'hidxLt) 0 = 2 := by
      have h := (hallP idx hidxLt).2.2.2
      simp only [show idx % 2 ≠ 0 by omega, ↓reduceIte] at h; exact h
    obtain ⟨hu, hv, h1, h2, hadj, htigh, _⟩ :=
      tree_parentEdge_spec hrunOrig hdepth hpSurf hcSurf hpNeC hpar
        (by rw [(hallP idx hidxLt).2.1]; omega) (Or.inr hlc2)
    have hgetIdx : p.getD idx 0 = p[idx]'hidxLt := List.getD_eq_getElem p 0 hidxLt
    have hgetPrev : p.getD (idx - 1) 0 = p[idx - 1]'(by omega) :=
      List.getD_eq_getElem p 0 (by omega)
    rw [hgetIdx, hgetPrev]
    refine ⟨hu, hv, ?_, ?_, hadj, htigh⟩
    · obtain ⟨vp, hvp⟩ := hpSurf
      have := (hlam.2.2 vp).2.2.2 ⟨_, hu⟩ (hvp.symm ▸ h1); rw [this, hvp]
    · obtain ⟨vc, hvc⟩ := hcSurf
      have := (hlam.2.2 vc).2.2.2 ⟨_, hv⟩ (hvc.symm ▸ h2); rw [this, hvc]
  refine ⟨hEven, hlenP, hndP, h0P, hlastP, hrtExp, hnodeProps, hmateClosed, ?_, ?_⟩
  · intro e he
    obtain ⟨idx, hidx, rfl⟩ := List.mem_map.mp he
    obtain ⟨hidxR, hidxO⟩ := List.mem_filter.mp hidx
    obtain ⟨hu, hv, _, _, hadj, htigh⟩ :=
      hidxEdge idx (List.mem_range.mp hidxR) (of_decide_eq_true hidxO)
    exact ⟨hu, hv, hadj, htigh⟩
  · rw [List.flatMap_map]
    have hcongr : (((List.range p.length).filter fun idx ↦ decide (idx % 2 = 1)).flatMap fun idx ↦
        let e := (s.parentEdge.getD (p.getD idx 0) none).getD (0, 0)
        [s.surface.getD e.1 e.1, s.surface.getD e.2 e.2]) =
      (((List.range p.length).filter fun idx ↦ decide (idx % 2 = 1)).flatMap fun idx ↦
        [p.getD (idx - 1) 0, p.getD idx 0]) := by
      refine List.flatMap_congr fun idx hidx ↦ ?_
      obtain ⟨hidxR, hidxO⟩ := List.mem_filter.mp hidx
      obtain ⟨_, _, hs1, hs2, _, _⟩ :=
        hidxEdge idx (List.mem_range.mp hidxR) (of_decide_eq_true hidxO)
      simp only [hs1, hs2]
    rw [hcongr]
    have hlen2 : p.length = 2 * (depth b / 2) + 1 := by omega
    rw [flatMap_odd_indices_eq_take hlen2, show 2 * (depth b / 2) = depth b by omega]

/-- Helper: surface-bijection, disjointness, and task properties for `doAugment`. -/
private theorem aug_newEdges_tasks_spec {inst : MinWeightPMInst} {s : BlossomState}
    {u v : Fin inst.cost.length} (hrun : BlossomRunningInv inst s) {depth : ℕ → ℕ}
    (hdepth : ForestDepthSpec inst s depth)
    (hlu : s.label.getD (s.surface.getD u.1 u.1) 0 = 1)
    (hlv : s.label.getD (s.surface.getD v.1 v.1) 0 = 1)
    (hdiffRoot : s.root.getD (s.surface.getD u.1 u.1) (s.surface.getD u.1 u.1) ≠
      s.root.getD (s.surface.getD v.1 v.1) (s.surface.getD v.1 v.1))
    (htight : isTightEdge inst.cost s.y u.1 v.1 = true) :
    let n := inst.cost.length
    let bu := s.surface.getD u.1 u.1
    let bv := s.surface.getD v.1 v.1
    let pathU := pathFromRoot n s bu
    let pathV := pathFromRoot n s bv
    let pathUV := pathU ++ pathV
    let edgesOf (p : List ℕ) : List (ℕ × ℕ) :=
      ((List.range p.length).filter fun idx ↦ decide (idx % 2 = 1)).map fun idx ↦
        (s.parentEdge.getD (p.getD idx 0) none).getD (0, 0)
    let newEdges := edgesOf pathU ++ [(u.1, v.1)] ++ edgesOf pathV
    let tasks := newEdges.flatMap fun e ↦
      let b1 := s.surface.getD e.1 e.1
      let b2 := s.surface.getD e.2 e.2
      (if b1 < n then [] else [(b1, e.1)]) ++ (if b2 < n then [] else [(b2, e.2)])
    s.mate.getD (blossomBase n s.blossoms (s.root.getD bu bu)) none = none ∧
    s.mate.getD (blossomBase n s.blossoms (s.root.getD bv bv)) none = none ∧
    (∀ c ∈ pathUV, IsSurfaceBlossom n s c ∧
      (s.label.getD c 0 = 1 ∨ s.label.getD c 0 = 2) ∧
      (s.mate.getD (blossomBase n s.blossoms c) none = none →
        c = s.root.getD bu bu ∨ c = s.root.getD bv bv)) ∧
    (s.root.getD bu bu ∈ pathUV ∧ s.root.getD bv bv ∈ pathUV) ∧
    (∀ x y : Fin n, s.surface.getD x.1 x.1 ∈ pathUV → s.mate.getD x.1 none = some y.1 →
      s.surface.getD y.1 y.1 ∈ pathUV) ∧
    (∀ e ∈ newEdges,
      ∃ (hu : e.1 < n) (hv : e.2 < n),
        s.surface.getD e.1 e.1 ∈ pathUV ∧ s.surface.getD e.2 e.2 ∈ pathUV ∧
        s.surface.getD e.1 e.1 ≠ s.surface.getD e.2 e.2 ∧
        (pmGraph inst).Adj ⟨e.1, hu⟩ ⟨e.2, hv⟩ ∧
        s.y.getD e.1 0 + s.y.getD e.2 0 -
          blossomInternalSum n s.blossoms ⟨e.1, hu⟩ ⟨e.2, hv⟩ =
          (2 * pmEdgeWeight inst s(⟨e.1, hu⟩, ⟨e.2, hv⟩) : ℤ)) ∧
    (∀ i (hi : i < newEdges.length) j (hj : j < newEdges.length), i ≠ j →
      s.surface.getD (newEdges[i]'hi).1 (newEdges[i]'hi).1 ≠
        s.surface.getD (newEdges[j]'hj).1 (newEdges[j]'hj).1 ∧
      s.surface.getD (newEdges[i]'hi).1 (newEdges[i]'hi).1 ≠
        s.surface.getD (newEdges[j]'hj).2 (newEdges[j]'hj).2 ∧
      s.surface.getD (newEdges[i]'hi).2 (newEdges[i]'hi).2 ≠
        s.surface.getD (newEdges[j]'hj).1 (newEdges[j]'hj).1 ∧
      s.surface.getD (newEdges[i]'hi).2 (newEdges[i]'hi).2 ≠
        s.surface.getD (newEdges[j]'hj).2 (newEdges[j]'hj).2) ∧
    (∀ c ∈ pathUV, ∃ e ∈ newEdges,
      s.surface.getD e.1 e.1 = c ∨ s.surface.getD e.2 e.2 = c) ∧
    (∀ q ∈ tasks,
      n ≤ q.1 ∧ q.1 < 2 * n ∧ IsSurfaceBlossom n s q.1 ∧
      (∃ hw : q.2 < n, (⟨q.2, hw⟩ : Fin n) ∈ blossomVertSet n s.blossoms q.1) ∧
      q.1 ∈ pathUV ∧ ∃ e ∈ newEdges, e.1 = q.2 ∨ e.2 = q.2) ∧
    (∀ i (hi : i < tasks.length) j (hj : j < tasks.length), i ≠ j →
      Disjoint (blossomVertSet n s.blossoms (tasks[i]'hi).1)
        (blossomVertSet n s.blossoms (tasks[j]'hj).1)) := by
  let n := inst.cost.length
  have hrunOrig : BlossomRunningInv inst s := hrun
  obtain ⟨_, _, _, _, _, hlam, _, _⟩ := hrun
  let bu := s.surface.getD u.1 u.1
  let bv := s.surface.getD v.1 v.1
  obtain ⟨_, hlenU, hndU, h0U, hlastU, hrtExpU, hpropsU, hclU, hedgesU, hflatU⟩ :=
    aug_edgesOf_spec hrunOrig hdepth ⟨u, rfl⟩ hlu
  obtain ⟨_, hlenV, hndV, h0V, hlastV, hrtExpV, hpropsV, hclV, hedgesV, hflatV⟩ :=
    aug_edgesOf_spec hrunOrig hdepth ⟨v, rfl⟩ hlv
  let pathU := pathFromRoot n s bu
  let pathV := pathFromRoot n s bv
  let pathUV := pathU ++ pathV
  let edgesOf (p : List ℕ) : List (ℕ × ℕ) :=
    ((List.range p.length).filter fun idx ↦ decide (idx % 2 = 1)).map fun idx ↦
      (s.parentEdge.getD (p.getD idx 0) none).getD (0, 0)
  let newEdges := edgesOf pathU ++ [(u.1, v.1)] ++ edgesOf pathV
  let tasks := newEdges.flatMap fun e ↦
    let b1 := s.surface.getD e.1 e.1
    let b2 := s.surface.getD e.2 e.2
    (if b1 < n then [] else [(b1, e.1)]) ++ (if b2 < n then [] else [(b2, e.2)])
  have hbuNeBv : bu ≠ bv := fun h ↦ by
    have : s.root.getD bu bu = s.root.getD bv bv := by rw [h]
    exact hdiffRoot this
  have hndUV : pathUV.Nodup := by
    rw [List.nodup_append]
    refine ⟨hndU, hndV, fun c hcU d hdV heq ↦ ?_⟩
    subst heq
    exact hdiffRoot ((hpropsU c hcU).2.1.symm.trans (hpropsV c hdV).2.1)
  have hbuDef : depth bu = depth (s.surface.getD u.1 u.1) := rfl
  have hbvDef : depth bv = depth (s.surface.getD v.1 v.1) := rfl
  have hpathULen : pathU.length = depth bu + 1 := hlenU
  have hpathVLen : pathV.length = depth bv + 1 := hlenV
  have hpathUEq : pathU = pathU.take (depth bu) ++ [bu] := by
    have h1 := List.take_add_one (l := pathU) (i := depth bu)
    rw [List.take_of_length_le (by omega : pathU.length ≤ depth bu + 1),
      List.getElem?_eq_getElem (by omega : depth bu < pathU.length)] at h1
    have hlast : pathU[depth bu]'(by omega) = bu := by
      rw [← List.getD_eq_getElem pathU 0 (by omega)]; exact hlastU
    simpa [hlast] using h1
  have hpathVEq : pathV = pathV.take (depth bv) ++ [bv] := by
    have h1 := List.take_add_one (l := pathV) (i := depth bv)
    rw [List.take_of_length_le (by omega : pathV.length ≤ depth bv + 1),
      List.getElem?_eq_getElem (by omega : depth bv < pathV.length)] at h1
    have hlast : pathV[depth bv]'(by omega) = bv := by
      rw [← List.getD_eq_getElem pathV 0 (by omega)]; exact hlastV
    simpa [hlast] using h1
  have hflatEq : (newEdges.flatMap fun e ↦ [s.surface.getD e.1 e.1, s.surface.getD e.2 e.2]) =
      pathU.take (depth bu) ++ [bu, bv] ++ pathV.take (depth bv) := by
    dsimp only [newEdges, edgesOf, pathU, pathV, bu, bv, n]
    rw [List.flatMap_append, List.flatMap_append, hflatU, hflatV]
    simp
  have hflatPerm :
      List.Perm (newEdges.flatMap fun e ↦ [s.surface.getD e.1 e.1, s.surface.getD e.2 e.2])
        pathUV := by
    rw [hflatEq]
    have hp1 : List.Perm (pathU.take (depth bu) ++ [bu, bv] ++ pathV.take (depth bv))
        ((pathU.take (depth bu) ++ [bu]) ++ ([bv] ++ pathV.take (depth bv))) := by
      have : pathU.take (depth bu) ++ [bu, bv] ++ pathV.take (depth bv) =
          (pathU.take (depth bu) ++ [bu]) ++ ([bv] ++ pathV.take (depth bv)) := by simp
      rw [this]
    have hp2 : List.Perm ([bv] ++ pathV.take (depth bv)) (pathV.take (depth bv) ++ [bv]) :=
      List.perm_append_comm
    exact hp1.trans ((List.Perm.refl _).append hp2 |>.trans (by rw [← hpathUEq, ← hpathVEq]))
  have hflatNd :
      (newEdges.flatMap fun e ↦ [s.surface.getD e.1 e.1, s.surface.getD e.2 e.2]).Nodup :=
    hflatPerm.nodup_iff.mpr hndUV
  have hflatLen :
      (newEdges.flatMap fun e ↦ [s.surface.getD e.1 e.1, s.surface.getD e.2 e.2]).length =
      2 * newEdges.length := by
    induction newEdges with
    | nil => simp
    | cons hd tl ih => simp; omega
  have hflatGet : ∀ (l : List (ℕ × ℕ)) (i : ℕ) (hi : i < l.length),
      (l.flatMap fun e ↦ [s.surface.getD e.1 e.1, s.surface.getD e.2 e.2])[2 * i]'(by
          have hl : (l.flatMap fun e ↦
              [s.surface.getD e.1 e.1, s.surface.getD e.2 e.2]).length = 2 * l.length := by
            clear hi; induction l with
            | nil => simp
            | cons _ _ ih => simp; omega
          omega) = s.surface.getD (l[i]'hi).1 (l[i]'hi).1 ∧
      (l.flatMap fun e ↦ [s.surface.getD e.1 e.1, s.surface.getD e.2 e.2])[2 * i + 1]'(by
          have hl : (l.flatMap fun e ↦
              [s.surface.getD e.1 e.1, s.surface.getD e.2 e.2]).length = 2 * l.length := by
            clear hi; induction l with
            | nil => simp
            | cons _ _ ih => simp; omega
          omega) = s.surface.getD (l[i]'hi).2 (l[i]'hi).2 := by
    intro l
    induction l with
    | nil => intro i hi; cases hi
    | cons hd tl ih =>
      intro i hi
      cases i with
      | zero => simp
      | succ i =>
        have hi' : i < tl.length := by simp at hi; omega
        have hrec := ih i hi'
        constructor
        · change ([s.surface.getD hd.1 hd.1, s.surface.getD hd.2 hd.2] ++
              tl.flatMap fun e ↦ [s.surface.getD e.1 e.1, s.surface.getD e.2 e.2])[2 * i + 2]'_ = _
          rw [List.getElem_append_right (by simp)]
          simpa using hrec.1
        · change ([s.surface.getD hd.1 hd.1, s.surface.getD hd.2 hd.2] ++
              tl.flatMap fun e ↦ [s.surface.getD e.1 e.1, s.surface.getD e.2 e.2])[2 * i + 3]'_ = _
          rw [List.getElem_append_right (by simp)]
          simpa using hrec.2
  have hsurfInj : ∀ (a b : ℕ) (ha : a < 2 * newEdges.length) (hb : b < 2 * newEdges.length),
      (newEdges.flatMap fun e ↦ [s.surface.getD e.1 e.1, s.surface.getD e.2 e.2])[a]'(by omega) =
      (newEdges.flatMap fun e ↦ [s.surface.getD e.1 e.1, s.surface.getD e.2 e.2])[b]'(by omega) →
      a = b := by
    intro a b ha hb heq
    exact congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hflatNd)
      (a₁ := ⟨a, by omega⟩) (a₂ := ⟨b, by omega⟩) heq)
  have hnewEdgeProps : ∀ e ∈ newEdges,
      ∃ (hu : e.1 < n) (hv : e.2 < n),
        s.surface.getD e.1 e.1 ∈ pathUV ∧ s.surface.getD e.2 e.2 ∈ pathUV ∧
        s.surface.getD e.1 e.1 ≠ s.surface.getD e.2 e.2 ∧
        (pmGraph inst).Adj ⟨e.1, hu⟩ ⟨e.2, hv⟩ ∧
        s.y.getD e.1 0 + s.y.getD e.2 0 -
          blossomInternalSum n s.blossoms ⟨e.1, hu⟩ ⟨e.2, hv⟩ =
          (2 * pmEdgeWeight inst s(⟨e.1, hu⟩, ⟨e.2, hv⟩) : ℤ) := by
    intro e he
    obtain ⟨idx, hidx, hval⟩ := List.getElem_of_mem he
    have hmem1 : s.surface.getD e.1 e.1 ∈ pathUV := hflatPerm.subset (by
      rw [List.mem_flatMap]; exact ⟨e, he, by simp⟩)
    have hmem2 : s.surface.getD e.2 e.2 ∈ pathUV := hflatPerm.subset (by
      rw [List.mem_flatMap]; exact ⟨e, he, by simp⟩)
    have hneS : s.surface.getD e.1 e.1 ≠ s.surface.getD e.2 e.2 := by
      intro heq
      obtain ⟨hg1, hg2⟩ := hflatGet newEdges idx hidx
      rw [hval] at hg1 hg2
      have h := hsurfInj (2 * idx) (2 * idx + 1) (by omega) (by omega)
        (hg1.trans (heq.trans hg2.symm))
      omega
    have hadjT : ∃ (hu : e.1 < n) (hv : e.2 < n),
        (pmGraph inst).Adj ⟨e.1, hu⟩ ⟨e.2, hv⟩ ∧
        s.y.getD e.1 0 + s.y.getD e.2 0 -
          blossomInternalSum n s.blossoms ⟨e.1, hu⟩ ⟨e.2, hv⟩ =
          (2 * pmEdgeWeight inst s(⟨e.1, hu⟩, ⟨e.2, hv⟩) : ℤ) := by
      rcases List.mem_append.mp he with h1 | h3
      · rcases List.mem_append.mp h1 with h1u | h2m
        · exact hedgesU e h1u
        · rw [List.mem_singleton.mp h2m]
          obtain ⟨hadjUV, htightUV⟩ := (isTightEdge_eq_true_iff inst s.y u v).mp htight
          have hbi0 := blossomInternalSum_eq_zero_of_surface_ne hlam hbuNeBv
          exact ⟨u.isLt, v.isLt, hadjUV, by rw [hbi0, sub_zero]; exact htightUV⟩
      · exact hedgesV e h3
    obtain ⟨hu, hv, hadj, htigh⟩ := hadjT
    exact ⟨hu, hv, hmem1, hmem2, hneS, hadj, htigh⟩
  have hnewDisj : ∀ i (hi : i < newEdges.length) j (hj : j < newEdges.length), i ≠ j →
      s.surface.getD (newEdges[i]'hi).1 (newEdges[i]'hi).1 ≠
        s.surface.getD (newEdges[j]'hj).1 (newEdges[j]'hj).1 ∧
      s.surface.getD (newEdges[i]'hi).1 (newEdges[i]'hi).1 ≠
        s.surface.getD (newEdges[j]'hj).2 (newEdges[j]'hj).2 ∧
      s.surface.getD (newEdges[i]'hi).2 (newEdges[i]'hi).2 ≠
        s.surface.getD (newEdges[j]'hj).1 (newEdges[j]'hj).1 ∧
      s.surface.getD (newEdges[i]'hi).2 (newEdges[i]'hi).2 ≠
        s.surface.getD (newEdges[j]'hj).2 (newEdges[j]'hj).2 := by
    intro i hi j hj hij
    obtain ⟨hi1, hi2⟩ := hflatGet newEdges i hi
    obtain ⟨hj1, hj2⟩ := hflatGet newEdges j hj
    refine ⟨fun h ↦ hij (by
        have := hsurfInj (2 * i) (2 * j) (by omega) (by omega) (hi1.trans (h.trans hj1.symm))
        omega),
      fun h ↦ hij (by
        have := hsurfInj (2 * i) (2 * j + 1) (by omega) (by omega) (hi1.trans (h.trans hj2.symm))
        omega),
      fun h ↦ hij (by
        have := hsurfInj (2 * i + 1) (2 * j) (by omega) (by omega) (hi2.trans (h.trans hj1.symm))
        omega),
      fun h ↦ hij (by
        have := hsurfInj (2 * i + 1) (2 * j + 1) (by omega) (by omega)
          (hi2.trans (h.trans hj2.symm))
        omega)⟩
  have htaskSub : List.Sublist (tasks.map Prod.fst)
      (newEdges.flatMap fun e ↦ [s.surface.getD e.1 e.1, s.surface.getD e.2 e.2]) := by
    have haux : ∀ l : List (ℕ × ℕ),
        List.Sublist ((l.flatMap fun e ↦
          (if s.surface.getD e.1 e.1 < n then [] else [(s.surface.getD e.1 e.1, e.1)]) ++
          (if s.surface.getD e.2 e.2 < n then [] else [(s.surface.getD e.2 e.2, e.2)])).map
            Prod.fst)
        (l.flatMap fun e ↦ [s.surface.getD e.1 e.1, s.surface.getD e.2 e.2]) := by
      intro l
      induction l with
      | nil => simp
      | cons e tl ih =>
        simp only [List.flatMap_cons, List.map_append]
        have h1 : List.Sublist
            ((if s.surface.getD e.1 e.1 < n then [] else [(s.surface.getD e.1 e.1, e.1)]).map
              Prod.fst) [s.surface.getD e.1 e.1] := by
          split_ifs <;> simp
        have h2 : List.Sublist
            ((if s.surface.getD e.2 e.2 < n then [] else [(s.surface.getD e.2 e.2, e.2)]).map
              Prod.fst) [s.surface.getD e.2 e.2] := by
          split_ifs <;> simp
        have h12 : List.Sublist
            (((if s.surface.getD e.1 e.1 < n then [] else [(s.surface.getD e.1 e.1, e.1)]).map
              Prod.fst) ++
             ((if s.surface.getD e.2 e.2 < n then [] else [(s.surface.getD e.2 e.2, e.2)]).map
              Prod.fst))
            [s.surface.getD e.1 e.1, s.surface.getD e.2 e.2] := by
          simpa using h1.append h2
        exact h12.append ih
    exact haux newEdges
  have htaskFstNd : (tasks.map Prod.fst).Nodup := hflatNd.sublist htaskSub
  have htaskProps : ∀ q ∈ tasks,
      n ≤ q.1 ∧ q.1 < 2 * n ∧ IsSurfaceBlossom n s q.1 ∧
      (∃ hw : q.2 < n, (⟨q.2, hw⟩ : Fin n) ∈ blossomVertSet n s.blossoms q.1) ∧
      q.1 ∈ pathUV ∧ ∃ e ∈ newEdges, e.1 = q.2 ∨ e.2 = q.2 := by
    intro q hq
    obtain ⟨e, he, hqe⟩ := List.mem_flatMap.mp hq
    obtain ⟨hu, hv, hs1, hs2, _, _, _⟩ := hnewEdgeProps e he
    rcases List.mem_append.mp hqe with h1 | h2
    · split_ifs at h1 with hlt
      · cases h1
      · rw [List.mem_singleton.mp h1]
        exact ⟨by omega, lt_two_mul_of_isActiveBlossom (hlam.2.2 ⟨_, hu⟩).1,
          ⟨⟨_, hu⟩, rfl⟩, ⟨hu, (hlam.2.2 ⟨_, hu⟩).2.1⟩, hs1, e, he, Or.inl rfl⟩
    · split_ifs at h2 with hlt
      · cases h2
      · rw [List.mem_singleton.mp h2]
        exact ⟨by omega, lt_two_mul_of_isActiveBlossom (hlam.2.2 ⟨_, hv⟩).1,
          ⟨⟨_, hv⟩, rfl⟩, ⟨hv, (hlam.2.2 ⟨_, hv⟩).2.1⟩, hs2, e, he, Or.inr rfl⟩
  refine ⟨hrtExpU, hrtExpV, ?_, ?_, ?_, hnewEdgeProps, hnewDisj, ?_, htaskProps, ?_⟩
  · intro c hc
    rcases List.mem_append.mp hc with h1 | h2
    · obtain ⟨hs, _, hl, hex⟩ := hpropsU c h1
      exact ⟨hs, hl, fun h ↦ Or.inl (hex h)⟩
    · obtain ⟨hs, _, hl, hex⟩ := hpropsV c h2
      exact ⟨hs, hl, fun h ↦ Or.inr (hex h)⟩
  · exact ⟨List.mem_append_left _ (by
        have h0 : pathU.getD 0 0 = s.root.getD bu bu := h0U
        rw [← h0, List.getD_eq_getElem pathU 0 (by omega)]; exact List.getElem_mem (by omega)),
      List.mem_append_right _ (by
        have h0 : pathV.getD 0 0 = s.root.getD bv bv := h0V
        rw [← h0, List.getD_eq_getElem pathV 0 (by omega)]; exact List.getElem_mem (by omega))⟩
  · intro x y hx hxy
    rcases List.mem_append.mp hx with h1 | h2
    · exact List.mem_append_left _ (hclU _ h1 x rfl y hxy)
    · exact List.mem_append_right _ (hclV _ h2 x rfl y hxy)
  · intro c hc
    have hmemFlat : c ∈ newEdges.flatMap fun e ↦
        [s.surface.getD e.1 e.1, s.surface.getD e.2 e.2] := hflatPerm.symm.subset hc
    obtain ⟨e, he, hce⟩ := List.mem_flatMap.mp hmemFlat
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hce
    exact ⟨e, he, hce.imp Eq.symm Eq.symm⟩
  · intro i hi j hj hij
    have hne : (tasks[i]'hi).1 ≠ (tasks[j]'hj).1 := by
      intro heq
      have hiM : i < (tasks.map Prod.fst).length := by rw [List.length_map]; exact hi
      have hjM : j < (tasks.map Prod.fst).length := by rw [List.length_map]; exact hj
      have h1 : (tasks.map Prod.fst)[i]'hiM = (tasks.map Prod.fst)[j]'hjM := by
        simp [heq]
      exact hij (congrArg Fin.val ((List.nodup_iff_injective_getElem.mp htaskFstNd)
        (a₁ := ⟨i, hiM⟩) (a₂ := ⟨j, hjM⟩) h1))
    obtain ⟨_, _, ⟨vi, hvi⟩, _, _, _⟩ := htaskProps _ (List.getElem_mem hi)
    obtain ⟨_, _, ⟨vj, hvj⟩, _, _, _⟩ := htaskProps _ (List.getElem_mem hj)
    rw [Finset.disjoint_left]
    intro x hxi hxj
    have h1 := (hlam.2.2 vi).2.2.2 x (hvi.symm ▸ hxi)
    have h2 := (hlam.2.2 vj).2.2.2 x (hvj.symm ▸ hxj)
    exact hne (by rw [← hvi, ← h1, h2, hvj])

/-- `doAugment` along a tight Outer–Outer edge `(u, v)` between distinct trees preserves
`BlossomInv` and strictly decreases `exposedCard` by `2`. -/
theorem blossomInv_doAugment {inst : MinWeightPMInst} {s : BlossomState}
    {u v : Fin inst.cost.length} (hrun : BlossomRunningInv inst s)
    (hlu : s.label.getD (s.surface.getD u.1 u.1) 0 = 1)
    (hlv : s.label.getD (s.surface.getD v.1 v.1) 0 = 1)
    (hdiffRoot : s.root.getD (s.surface.getD u.1 u.1) (s.surface.getD u.1 u.1) ≠
      s.root.getD (s.surface.getD v.1 v.1) (s.surface.getD v.1 v.1))
    (htight : isTightEdge inst.cost s.y u.1 v.1 = true) :
    BlossomInv inst (doAugment inst.cost.length s u.1 v.1) ∧
    exposedCard inst.cost.length (doAugment inst.cost.length s u.1 v.1).mate + 2 =
      exposedCard inst.cost.length s.mate := by
  classical
  let n := inst.cost.length
  have hrunOrig : BlossomRunningInv inst s := hrun
  obtain ⟨hnEven, hlen, hmValid, _, hrec, hlam,
    ⟨hdual, htightM, hsamePar, ⟨pPar, hpar⟩⟩, ⟨_, ⟨depth, hdepth⟩⟩⟩ := hrun
  let bu := s.surface.getD u.1 u.1
  let bv := s.surface.getD v.1 v.1
  let pathU := pathFromRoot n s bu
  let pathV := pathFromRoot n s bv
  let pathUV := pathU ++ pathV
  let edgesOf (p : List ℕ) : List (ℕ × ℕ) :=
    ((List.range p.length).filter fun idx ↦ decide (idx % 2 = 1)).map fun idx ↦
      (s.parentEdge.getD (p.getD idx 0) none).getD (0, 0)
  let newEdges := edgesOf pathU ++ [(u.1, v.1)] ++ edgesOf pathV
  let tasks := newEdges.flatMap fun e ↦
    let b1 := s.surface.getD e.1 e.1
    let b2 := s.surface.getD e.2 e.2
    (if b1 < n then [] else [(b1, e.1)]) ++ (if b2 < n then [] else [(b2, e.2)])
  obtain ⟨hrtExpU, hrtExpV, hpathProps, ⟨hrtUMem, hrtVMem⟩, hmateClosedUV,
    hnewProps, hnewSurfDisj, hpathSurj, htaskProps, htaskDisj⟩ :=
    aug_newEdges_tasks_spec hrunOrig hdepth hlu hlv hdiffRoot htight
  obtain ⟨hm1Len, hbl1Len, hvertEq1, hactEq1, hbiEq1, hsame1, houtMate1, houtBl1,
    htopBase1, hdone1⟩ := runReroot_spec hrunOrig
      (fun q hq ↦ let h := htaskProps q hq; ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩) htaskDisj
  let res := runReroot n s.mate s.blossoms tasks
  let mate1 := res.1
  let bl1 := res.2
  let mate2 := applyMatchPairs mate1 newEdges
  have haugEq : doAugment n s u.1 v.1 = resetForest n mate2 s.y bl1 s.surface := rfl
  have hm2Len : mate2.length = n := by rw [applyMatchPairs_length]; exact hm1Len
  have hnewVertDisj : ∀ i (hi : i < newEdges.length) j (hj : j < newEdges.length), i ≠ j →
      (newEdges[i]'hi).1 ≠ (newEdges[j]'hj).1 ∧ (newEdges[i]'hi).1 ≠ (newEdges[j]'hj).2 ∧
      (newEdges[i]'hi).2 ≠ (newEdges[j]'hj).1 ∧ (newEdges[i]'hi).2 ≠ (newEdges[j]'hj).2 := by
    intro i hi j hj hij
    obtain ⟨h1, h2, h3, h4⟩ := hnewSurfDisj i hi j hj hij
    exact ⟨fun h ↦ h1 (by rw [h]), fun h ↦ h2 (by rw [h]),
      fun h ↦ h3 (by rw [h]), fun h ↦ h4 (by rw [h])⟩
  have hnewNe : ∀ e ∈ newEdges, e.1 ≠ e.2 := fun e he h ↦
    (hnewProps e he).2.2.2.2.1 (by rw [h])
  have hmemMate2 : ∀ e ∈ newEdges,
      mate2.getD e.1 none = some e.2 ∧ mate2.getD e.2 none = some e.1 := fun e he ↦ by
    obtain ⟨hu, hv, _⟩ := hnewProps e he
    exact applyMatchPairs_getD_of_mem hnewVertDisj hnewNe (a := e.1) (b := e.2) he
      (hm1Len.symm ▸ hu) (hm1Len.symm ▸ hv)
  -- Every vertex `x` inside a non-trivial blossom (`V.card ≥ 3`) is an endpoint of `newEdges`
  -- iff `x ∈ TopTargets`:
  have hnotEndOfNotTop : ∀ x : Fin n, n ≤ s.surface.getD x.1 x.1 →
      (∀ q ∈ tasks, x.1 ≠ q.2) → ∀ e ∈ newEdges, e.1 ≠ x.1 ∧ e.2 ≠ x.1 := by
    intro x hge hnotT e he
    constructor
    · intro h1
      have hq : (s.surface.getD e.1 e.1, e.1) ∈ tasks := by
        rw [List.mem_flatMap]
        refine ⟨e, he, List.mem_append_left _ ?_⟩
        rw [h1, ite_eq_right_of_eq_false _ _ (eq_false (by omega))]
        exact List.mem_singleton_self _
      exact hnotT _ hq h1.symm
    · intro h2
      have hq : (s.surface.getD e.2 e.2, e.2) ∈ tasks := by
        rw [List.mem_flatMap]
        refine ⟨e, he, List.mem_append_right _ ?_⟩
        rw [h2, ite_eq_right_of_eq_false _ _ (eq_false (by omega))]
        exact List.mem_singleton_self _
      exact hnotT _ hq h2.symm
  -- Helper: if `x` is in an active non-trivial blossom `n + k.1`, then `n ≤ s.surface[x]`:
  have hsurfGeOfRec : ∀ (k : Fin n) (r : BlossomRec), bl1.getD k.1 none = some r →
      ∀ x : Fin n, x ∈ blossomVertFinset n r → n ≤ s.surface.getD x.1 x.1 := by
    intro k r hr x hxR
    have hVcard : 3 ≤ (blossomVertFinset n r).card := (hdone1 k r hr).2.2.2.2.1
    have hactK : IsActiveBlossom n s.blossoms (n + k.1) := (hactEq1 (n + k.1)).mp
      (Or.inr ⟨Nat.le_add_right n k.1, by omega, by rw [Nat.add_sub_cancel_left, hr]; rfl⟩)
    have hVkEq : blossomVertSet n s.blossoms (n + k.1) = blossomVertFinset n r := by
      rw [← hvertEq1 (n + k.1), blossomVertSet_of_some (Nat.le_add_right n k.1)
        (by rw [Nat.add_sub_cancel_left]; exact hr)]
    have hsub := (hlam.2.2 x).2.2.1 (n + k.1) hactK (hVkEq.symm ▸ hxR)
    by_contra hlt
    have hcardLe : (blossomVertFinset n r).card ≤ 1 := by
      rw [← hVkEq]
      calc (blossomVertSet n s.blossoms (n + k.1)).card
          ≤ (blossomVertSet n s.blossoms (s.surface.getD x.1 x.1)).card := Finset.card_le_card hsub
        _ = 1 := by rw [blossomVertSet_singleton (by omega)]; simp
    omega
  -- Helper: if `x` is NOT in `pathUV`, then `mate2[x] = s.mate[x]`, and its mate (if any) is
  -- also NOT in `pathUV`:
  have houtUVMate2 : ∀ x : Fin n, s.surface.getD x.1 x.1 ∉ pathUV →
      mate2.getD x.1 none = s.mate.getD x.1 none := by
    intro x hxNot
    have hnotEnd : ∀ e ∈ newEdges, e.1 ≠ x.1 ∧ e.2 ≠ x.1 := fun e he ↦ by
      obtain ⟨_, _, hs1, hs2, _⟩ := hnewProps e he
      exact ⟨fun h ↦ hxNot (h ▸ hs1), fun h ↦ hxNot (h ▸ hs2)⟩
    rw [applyMatchPairs_getD_of_not_mem (hm1Len.symm ▸ x.isLt) hnotEnd]
    refine houtMate1 x ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_exists, not_and]
    intro q hq hxQ
    obtain ⟨_, _, ⟨vq, hvq⟩, _, hqUV, _⟩ := htaskProps q hq
    have hsx := (hlam.2.2 vq).2.2.2 x (hvq.symm ▸ hxQ)
    exact hxNot (by rw [hsx, hvq]; exact hqUV)
  -- Helper: every `x` with `s.surface[x] ∈ pathUV` is matched in `mate2` to a valid, tight
  -- partner `y` also having `s.surface[y] ∈ pathUV` and `mate2[y] = some x.1`:
  have hinUVMate2 : ∀ x : Fin n, s.surface.getD x.1 x.1 ∈ pathUV →
      ∃ y : Fin n, s.surface.getD y.1 y.1 ∈ pathUV ∧
        mate2.getD x.1 none = some y.1 ∧ mate2.getD y.1 none = some x.1 ∧
        (pmGraph inst).Adj x y ∧
        s.y.getD x.1 0 + s.y.getD y.1 0 - blossomInternalSum n bl1 x y =
          (2 * pmEdgeWeight inst s(x, y) : ℤ) := by
    intro x hxUV
    set c := s.surface.getD x.1 x.1
    obtain ⟨e, he, hce⟩ := hpathSurj c hxUV
    obtain ⟨hu, hv, hs1, hs2, hneS, hadj, htigh⟩ := hnewProps e he
    obtain ⟨hmE1, hmE2⟩ := hmemMate2 e he
    -- Define the unique endpoint `wC` of `e` inside `c`, and its partner `wO`:
    by_cases hxE1 : x.1 = e.1
    · have hfin : x = ⟨e.1, hu⟩ := Fin.ext hxE1
      refine ⟨⟨e.2, hv⟩, hs2, by rw [hxE1]; exact hmE1, by rw [hxE1]; exact hmE2,
        by rw [hfin]; exact hadj, ?_⟩
      rw [hbiEq1, hfin]; exact htigh
    · by_cases hxE2 : x.1 = e.2
      · have hfin : x = ⟨e.2, hv⟩ := Fin.ext hxE2
        refine ⟨⟨e.1, hu⟩, hs1, by rw [hxE2]; exact hmE2, by rw [hxE2]; exact hmE1,
          by rw [hfin]; exact hadj.symm, ?_⟩
        rw [hbiEq1]
        have hbiSym : blossomInternalSum n s.blossoms x ⟨e.1, hu⟩ =
            blossomInternalSum n s.blossoms ⟨e.1, hu⟩ x := by
          simp only [blossomInternalSum_eq]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          cases s.blossoms.getD j.1 none <;> simp [and_comm]
        rw [hbiSym, Sym2.eq_swap, hfin]; linarith [htigh]
      · -- `x` is neither `e.1` nor `e.2`; hence `c` is non-trivial (`n ≤ c`), `(c, wC) ∈ tasks`,
        -- and `x ≠ bl1.base(c)`, so `RerootDoneRec` matches `x` tightly inside `c`!
        have hcGe : n ≤ c := by
          by_contra hlt
          have hxc : x.1 = c := (mem_blossomVertSet_of_lt (by omega) x).mp (hlam.2.2 x).2.1
          rcases hce with h1 | h2
          · have he1c : e.1 = c :=
              (mem_blossomVertSet_of_lt (by omega) ⟨e.1, hu⟩).mp (h1 ▸ (hlam.2.2 ⟨e.1, hu⟩).2.1)
            exact hxE1 (hxc.trans he1c.symm)
          · have he2c : e.2 = c :=
              (mem_blossomVertSet_of_lt (by omega) ⟨e.2, hv⟩).mp (h2 ▸ (hlam.2.2 ⟨e.2, hv⟩).2.1)
            exact hxE2 (hxc.trans he2c.symm)
        have hcLt2 : c < 2 * n := lt_two_mul_of_isActiveBlossom (hlam.2.2 x).1
        have hcsome : (bl1.getD (c - n) none).isSome = true := by
          rw [(hsame1 ⟨c - n, by omega⟩).1]
          rcases (hlam.2.2 x).1 with hlt | ⟨_, _, hsome⟩
          · omega
          · exact hsome
        obtain ⟨rc, hrc⟩ := Option.isSome_iff_exists.mp hcsome
        have hVcEq : blossomVertFinset n rc = blossomVertSet n s.blossoms c := by
          rw [← hvertEq1 c, blossomVertSet_of_some hcGe hrc]
        have hxInRc : x ∈ blossomVertFinset n rc := hVcEq.symm ▸ (hlam.2.2 x).2.1
        have hqMem : ∃ wC, (c, wC) ∈ tasks ∧ x.1 ≠ wC := by
          rcases hce with h1 | h2
          · refine ⟨e.1, ?_, hxE1⟩
            rw [List.mem_flatMap]; refine ⟨e, he, List.mem_append_left _ ?_⟩
            rw [h1, ite_eq_right_of_eq_false _ _ (eq_false (by omega))]
            exact List.mem_singleton_self _
          · refine ⟨e.2, ?_, hxE2⟩
            rw [List.mem_flatMap]; refine ⟨e, he, List.mem_append_right _ ?_⟩
            rw [h2, ite_eq_right_of_eq_false _ _ (eq_false (by omega))]
            exact List.mem_singleton_self _
        obtain ⟨wC, hqC, hxNeWC⟩ := hqMem
        have hbaseC : rc.base = wC := by
          have hb := htopBase1 (c, wC) hqC
          simp only [blossomBase_eq] at hb
          rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega)), hrc] at hb
          exact hb
        have hdoneRc := hdone1 ⟨c - n, by omega⟩ rc hrc
        obtain ⟨hxNotTop, w, hwRc, _, _, hwNotTop, hm1xw, hm1wx, hadjXW, htighXW⟩ :=
          hdoneRc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 x hxInRc (hbaseC.symm ▸ hxNeWC) (by simp)
        have hxNotEnd := hnotEndOfNotTop x hcGe (by
          intro q hq hEq; apply hxNotTop
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨q, hq, hEq⟩)
        have hsw : s.surface.getD w.1 w.1 = c :=
          (hlam.2.2 x).2.2.2 w (hVcEq ▸ hwRc)
        have hwNotEnd := hnotEndOfNotTop w (hsw.symm ▸ hcGe) (by
          intro q hq hEq; apply hwNotTop
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨q, hq, hEq⟩)
        refine ⟨w, hsw.symm ▸ hxUV,
          (applyMatchPairs_getD_of_not_mem (hm1Len.symm ▸ x.isLt) hxNotEnd).trans hm1xw,
          (applyMatchPairs_getD_of_not_mem (hm1Len.symm ▸ w.isLt) hwNotEnd).trans hm1wx,
          hadjXW, by rw [hbiEq1]; exact htighXW⟩
  -- 1. `IsValidMatchingVec inst mate2` and matched-edge tightness:
  have hm2Valid : IsValidMatchingVec inst mate2 := by
    refine ⟨hm2Len, fun x y hxy ↦ ?_⟩
    by_cases hxUV : s.surface.getD x.1 x.1 ∈ pathUV
    · obtain ⟨w, _, hmxw, hmwx, hadj, _⟩ := hinUVMate2 x hxUV
      rw [hmxw] at hxy
      have hwy : w.1 = y := Option.some.inj hxy
      subst hwy; exact ⟨w.isLt, hadj, hmwx⟩
    · rw [houtUVMate2 x hxUV] at hxy
      obtain ⟨hylt, hadj, hsym⟩ := hmValid.2 x y hxy
      have hyNotUV : s.surface.getD y y ∉ pathUV := fun hyUV ↦
        hxUV (hmateClosedUV ⟨y, hylt⟩ x hyUV hsym)
      exact ⟨hylt, hadj, (houtUVMate2 ⟨y, hylt⟩ hyNotUV).trans hsym⟩
  have htight2 : ∀ x y : Fin n, mate2.getD x.1 none = some y.1 →
      s.y.getD x.1 0 + s.y.getD y.1 0 - blossomInternalSum n bl1 x y =
        (2 * pmEdgeWeight inst s(x, y) : ℤ) := by
    intro x y hxy
    by_cases hxUV : s.surface.getD x.1 x.1 ∈ pathUV
    · obtain ⟨w, _, hmxw, _, _, htigh⟩ := hinUVMate2 x hxUV
      rw [hmxw] at hxy
      have hwy : w = y := Fin.ext (Option.some.inj hxy)
      exact hwy ▸ htigh
    · rw [houtUVMate2 x hxUV] at hxy
      rw [hbiEq1]; exact htightM x y hxy
  -- 2. `BlossomRecValid inst mate2 s.y bl1 (n + k.1) r` for every active `(k, r)` in `bl1`:
  have hrec2 : ∀ k : Fin n, ∀ r : BlossomRec, bl1.getD k.1 none = some r →
      BlossomRecValid inst mate2 s.y bl1 (n + k.1) r := by
    intro k r hr
    obtain ⟨hz0, hz2, hvLen, hoddV, hcardV, hsubGe, hsubOdd, hsubNd, hbrLen,
      hsubAct, hsubDisj, hVpart, hmaxSub, hbridge, hbaseSub, ⟨hbLt, hbIn, hbOut⟩,
      hinner, hnotSub⟩ := hdone1 k r hr
    refine ⟨hz0, hz2, hvLen, hoddV, hcardV, hsubGe, hsubOdd, hsubNd, hbrLen,
      fun c hc ↦ ⟨(hactEq1 c).mpr (hsubAct c hc).1, by rw [hvertEq1 c]; exact (hsubAct c hc).2⟩,
      fun i hi j hj hij ↦ by rw [hvertEq1, hvertEq1]; exact hsubDisj i hi j hj hij,
      fun x ↦ (hVpart x).trans (exists_congr fun c ↦ and_congr_right fun _ ↦ by rw [hvertEq1 c]),
      fun d hd hss ↦ by
        rw [hvertEq1 d] at hss
        obtain ⟨c, hc, hsub⟩ := hmaxSub d ((hactEq1 d).mp hd) hss
        exact ⟨c, hc, by rw [hvertEq1 d, hvertEq1 c]; exact hsub⟩,
      fun t ht ↦ ?_,
      hbaseSub.trans (effBase_eq_of_not_mem fun _ h ↦ by cases h),
      ⟨hbLt, hbIn, ?_⟩,
      fun x hxV hxNe ↦ ?_, hnotSub⟩
    · obtain ⟨hu, hv, h1, h2, hadj, htigh, hodd⟩ := hbridge t ht
      refine ⟨hu, hv, by rw [hvertEq1]; exact h1, by rw [hvertEq1]; exact h2, hadj,
        by rw [hbiEq1]; exact htigh, fun htOdd ↦ ?_⟩
      obtain ⟨he1, he2, h1NotTop, h2NotTop, hm1E1, _⟩ := hodd htOdd
      rw [effBase_eq_of_not_mem (fun _ h ↦ by cases h)] at he1 he2
      have hc1Mem : r.sub.getD t 0 ∈ r.sub := by
        rw [List.getD_eq_getElem _ _ ht]; exact List.getElem_mem ht
      have he1InR : (⟨(r.bridge.getD t (0, 0)).1, hu⟩ : Fin n) ∈ blossomVertFinset n r :=
        (hsubAct _ hc1Mem).2.1 h1
      have he1NotEnd := hnotEndOfNotTop ⟨_, hu⟩ (hsurfGeOfRec k r hr ⟨_, hu⟩ he1InR) (by
        intro q hq hEq; apply h1NotTop
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨q, hq, hEq⟩)
      exact ⟨he1, he2, (applyMatchPairs_getD_of_not_mem (hm1Len.symm ▸ hu) he1NotEnd).trans hm1E1⟩
    · intro w hwV hmw
      by_cases hbTop : ∃ q ∈ tasks, r.base = q.2
      · obtain ⟨q, hq, hqEq⟩ := hbTop
        obtain ⟨_, _, _, _, _, e, he, hqe⟩ := htaskProps q hq
        obtain ⟨hu, hv, _, _, hneS, _, _⟩ := hnewProps e he
        obtain ⟨hmE1, hmE2⟩ := hmemMate2 e he
        have hVkEq : blossomVertSet n s.blossoms (n + k.1) = blossomVertFinset n r := by
          rw [← hvertEq1 (n + k.1), blossomVertSet_of_some (Nat.le_add_right n k.1)
            (by rw [Nat.add_sub_cancel_left]; exact hr)]
        have hactK : IsActiveBlossom n s.blossoms (n + k.1) := (hactEq1 (n + k.1)).mp
          (Or.inr ⟨Nat.le_add_right n k.1, by omega, by rw [Nat.add_sub_cancel_left, hr]; rfl⟩)
        have hsubSurf := (hlam.2.2 ⟨r.base, hbLt⟩).2.2.1 (n + k.1) hactK (hVkEq.symm ▸ hbIn)
        have hsw : s.surface.getD w.1 w.1 = s.surface.getD r.base r.base :=
          (hlam.2.2 ⟨r.base, hbLt⟩).2.2.2 w (hsubSurf (hVkEq.symm ▸ hwV))
        rcases hqe with h1 | h2
        · have hmB : mate2.getD r.base none = some e.2 := by rw [hqEq, ← h1]; exact hmE1
          rw [hmB] at hmw
          have hwEq : e.2 = w.1 := Option.some.inj hmw
          exact hneS (by rw [h1, ← hqEq, ← hsw, ← hwEq])
        · have hmB : mate2.getD r.base none = some e.1 := by rw [hqEq, ← h2]; exact hmE2
          rw [hmB] at hmw
          have hwEq : e.1 = w.1 := Option.some.inj hmw
          exact hneS (by rw [h2, ← hqEq, ← hsw, ← hwEq])
      · push Not at hbTop
        have hbNotEnd := hnotEndOfNotTop ⟨r.base, hbLt⟩ (hsurfGeOfRec k r hr ⟨r.base, hbLt⟩ hbIn)
          hbTop
        rw [applyMatchPairs_getD_of_not_mem (hm1Len.symm ▸ hbLt) hbNotEnd] at hmw
        exact hbOut (by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_exists, not_and]
          exact hbTop) w hwV hmw
    · obtain ⟨hxNotTop, w, hwV, _, _, _, hm1xw, _, _, _⟩ := hinner x hxV hxNe (by simp)
      have hxNotEnd := hnotEndOfNotTop x (hsurfGeOfRec k r hr x hxV) (by
        intro q hq hEq; apply hxNotTop
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨q, hq, hEq⟩)
      exact ⟨w, hwV, (applyMatchPairs_getD_of_not_mem (hm1Len.symm ▸ x.isLt) hxNotEnd).trans hm1xw⟩
  -- 3. `LaminarSurface`, `DualFeasible`, and `hexpPar` for `blossomInv_resetForest`:
  have hlam2 : LaminarSurface n
      ⟨mate2, s.y, bl1, s.surface, List.replicate (2 * n) 0,
        List.replicate (2 * n) none, List.range (2 * n), none⟩ := by
    refine ⟨fun b1 b2 h1 h2 ↦ by
        rw [hvertEq1 b1, hvertEq1 b2]
        exact hlam.1 b1 b2 ((hactEq1 b1).mp h1) ((hactEq1 b2).mp h2),
      fun b1 b2 h1 h2 heq ↦ by
        rw [hvertEq1 b1, hvertEq1 b2] at heq
        exact hlam.2.1 b1 b2 ((hactEq1 b1).mp h1) ((hactEq1 b2).mp h2) heq,
      fun x ↦ ⟨(hactEq1 _).mpr (hlam.2.2 x).1, by rw [hvertEq1]; exact (hlam.2.2 x).2.1,
        fun b hb hxb ↦ by
          rw [hvertEq1 b] at hxb ⊢
          rw [hvertEq1]
          exact (hlam.2.2 x).2.2.1 b ((hactEq1 b).mp hb) hxb,
        fun w hw ↦ (hlam.2.2 x).2.2.2 w (by rw [← hvertEq1]; exact hw)⟩⟩
  have hdual2 : DualFeasible inst s.y bl1 :=
    ⟨fun k r hr ↦ ⟨(hrec2 k r hr).1, (hrec2 k r hr).2.2.2.1⟩,
      fun x y hadj ↦ by rw [hbiEq1]; exact hdual.2 x y hadj⟩
  have hexpPar2 : ∃ p : ℤ, ∀ x : Fin n,
      mate2.getD (blossomBase n bl1 (s.surface.getD x.1 x.1)) none = none →
      2 ∣ (s.y.getD x.1 0 - p) := by
    refine ⟨pPar, fun x hexpB ↦ ?_⟩
    set bx := s.surface.getD x.1 x.1
    have hbxNotUV : bx ∉ pathUV := by
      intro hbxUV
      have hbaseIn : ∃ hb : blossomBase n bl1 bx < n,
          (⟨blossomBase n bl1 bx, hb⟩ : Fin n) ∈ blossomVertSet n s.blossoms bx := by
        rcases (hlam.2.2 x).1 with hlt | ⟨hge, hlt2, hsome⟩
        · have hbb : blossomBase n bl1 bx = bx := by
            rw [blossomBase_eq, ite_eq_left_of_eq_true _ _ (eq_true hlt)]
          refine ⟨by rw [hbb]; exact hlt, ?_⟩
          convert (mem_blossomVertSet_of_lt hlt ⟨bx, hlt⟩).mpr rfl
        · have hsome1 : (bl1.getD (bx - n) none).isSome = true := by
            rw [(hsame1 ⟨bx - n, by omega⟩).1]; exact hsome
          obtain ⟨rx, hrx⟩ := Option.isSome_iff_exists.mp hsome1
          have hbb : blossomBase n bl1 bx = rx.base := by
            rw [blossomBase_eq, ite_eq_right_of_eq_false _ _ (eq_false (by omega)), hrx]
          obtain ⟨hbLt, hbIn, _⟩ :=
            (hrec2 ⟨bx - n, by omega⟩ rx hrx).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
          refine ⟨by rw [hbb]; exact hbLt, ?_⟩
          rw [← hvertEq1 bx, blossomVertSet_of_some hge hrx]
          convert hbIn
      obtain ⟨hbLt, hbIn⟩ := hbaseIn
      have hsBase : s.surface.getD (blossomBase n bl1 bx) (blossomBase n bl1 bx) = bx :=
        (hlam.2.2 x).2.2.2 ⟨_, hbLt⟩ hbIn
      obtain ⟨y, _, hmy, _⟩ := hinUVMate2 ⟨_, hbLt⟩ (hsBase.symm ▸ hbxUV)
      rw [hmy] at hexpB; cases hexpB
    have hbaseEq : blossomBase n bl1 bx = blossomBase n s.blossoms bx := by
      simp only [blossomBase_eq]
      split_ifs with hlt
      · rfl
      · have hlt2 := lt_two_mul_of_isActiveBlossom (hlam.2.2 x).1
        have hblEq : bl1.getD (bx - n) none = s.blossoms.getD (bx - n) none := by
          refine houtBl1 ⟨bx - n, by omega⟩ fun q hq hsub ↦ ?_
          have hadd : n + (bx - n) = bx := by omega
          rw [hadd] at hsub
          obtain ⟨_, _, ⟨vq, hvq⟩, _, hqUV, _⟩ := htaskProps q hq
          have hxQ : x ∈ blossomVertSet n s.blossoms q.1 := hsub (hlam.2.2 x).2.1
          have hsx := (hlam.2.2 vq).2.2.2 x (hvq.symm ▸ hxQ)
          exact hbxNotUV (by change s.surface.getD x.1 x.1 ∈ pathUV; rw [hsx, hvq]; exact hqUV)
        rw [hblEq]
    rw [hbaseEq] at hexpB
    obtain ⟨hbLt, hbIn, _⟩ := (hdepth bx ⟨x, rfl⟩).1
    have hsBase : s.surface.getD (blossomBase n s.blossoms bx) (blossomBase n s.blossoms bx) = bx :=
      (hlam.2.2 x).2.2.2 ⟨_, hbLt⟩ hbIn
    rw [houtUVMate2 ⟨_, hbLt⟩ (hsBase.symm ▸ hbxNotUV)] at hexpB
    exact hpar x (Or.inl ((hdepth bx ⟨x, rfl⟩).2.1 hexpB).1)
  -- 4. `exposedCard n mate2 + 2 = exposedCard n s.mate`:
  have hexpDrop : exposedCard n mate2 + 2 = exposedCard n s.mate := by
    let rU := s.root.getD bu bu
    let rV := s.root.getD bv bv
    have hrUSurf : IsSurfaceBlossom n s rU := (hpathProps rU hrtUMem).1
    have hrVSurf : IsSurfaceBlossom n s rV := (hpathProps rV hrtVMem).1
    obtain ⟨hu0Lt, hu0In, _⟩ := (hdepth rU hrUSurf).1
    obtain ⟨hv0Lt, hv0In, _⟩ := (hdepth rV hrVSurf).1
    let u0 : Fin n := ⟨blossomBase n s.blossoms rU, hu0Lt⟩
    let v0 : Fin n := ⟨blossomBase n s.blossoms rV, hv0Lt⟩
    have hsu0 : s.surface.getD u0.1 u0.1 = rU := by
      obtain ⟨w, hw⟩ := hrUSurf
      have := (hlam.2.2 w).2.2.2 u0 (hw.symm ▸ hu0In); rw [this, hw]
    have hsv0 : s.surface.getD v0.1 v0.1 = rV := by
      obtain ⟨w, hw⟩ := hrVSurf
      have := (hlam.2.2 w).2.2.2 v0 (hw.symm ▸ hv0In); rw [this, hw]
    have hu0NeV0 : u0 ≠ v0 := fun h ↦ hdiffRoot (by change rU = rV; rw [← hsu0, ← hsv0, h])
    have hu0NotM2 : u0 ∉ Finset.univ.filter (fun x : Fin n ↦ mate2.getD x.1 none = none) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      obtain ⟨y, _, hmy, _⟩ := hinUVMate2 u0 (hsu0.symm ▸ hrtUMem)
      rw [hmy]; simp
    have hv0NotM2 : v0 ∉ Finset.univ.filter (fun x : Fin n ↦ mate2.getD x.1 none = none) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      obtain ⟨y, _, hmy, _⟩ := hinUVMate2 v0 (hsv0.symm ▸ hrtVMem)
      rw [hmy]; simp
    have hsetEq : (Finset.univ.filter fun x : Fin n ↦ s.mate.getD x.1 none = none) =
        insert u0 (insert v0 (Finset.univ.filter fun x : Fin n ↦ mate2.getD x.1 none = none)) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      constructor
      · intro hxNone
        by_cases hxUV : s.surface.getD x.1 x.1 ∈ pathUV
        · have hxBase : x.1 = blossomBase n s.blossoms (s.surface.getD x.1 x.1) := by
            rcases (hlam.2.2 x).1 with hlt | ⟨hge, hlt2, hsome⟩
            · have h1 := (mem_blossomVertSet_of_lt hlt x).mp (hlam.2.2 x).2.1
              simp only [blossomBase_eq]; rw [ite_eq_left_of_eq_true _ _ (eq_true hlt)]; exact h1
            · obtain ⟨rx, hrx⟩ := Option.isSome_iff_exists.mp hsome
              simp only [blossomBase_eq]
              rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega)), hrx]
              by_contra hneB
              obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hinnerX, _⟩ :=
                hrec ⟨s.surface.getD x.1 x.1 - n, by omega⟩ rx hrx
              obtain ⟨w, _, hxw⟩ :=
                hinnerX x ((blossomVertSet_of_some hge hrx) ▸ (hlam.2.2 x).2.1) hneB
              rw [hxNone] at hxw; cases hxw
          rcases (hpathProps _ hxUV).2.2 (hxBase ▸ hxNone) with h1 | h2
          · left; exact Fin.ext (hxBase.trans (by rw [h1]))
          · right; left; exact Fin.ext (hxBase.trans (by rw [h2]))
        · right; right; rw [houtUVMate2 x hxUV]; exact hxNone
      · rintro (rfl | rfl | hm2)
        · exact hrtExpU
        · exact hrtExpV
        · by_cases hxUV : s.surface.getD x.1 x.1 ∈ pathUV
          · obtain ⟨y, _, hmy, _⟩ := hinUVMate2 x hxUV
            rw [hmy] at hm2; cases hm2
          · rw [← houtUVMate2 x hxUV]; exact hm2
    simp only [exposedCard_eq]
    rw [hsetEq, Finset.card_insert_of_notMem (by
        simp only [Finset.mem_insert, not_or]; exact ⟨hu0NeV0, hu0NotM2⟩),
      Finset.card_insert_of_notMem hv0NotM2]
  have hresetMate : (doAugment n s u.1 v.1).mate = mate2 := rfl
  refine ⟨?_, hresetMate ▸ hexpDrop⟩
  rw [haugEq]
  exact blossomInv_resetForest hnEven hm2Len hlen.2.1 hbl1Len hlen.2.2.2.1
    hm2Valid hrec2 hlam2 hdual2 htight2 hsamePar hexpPar2

end Papers.arxiv_2002_10627
