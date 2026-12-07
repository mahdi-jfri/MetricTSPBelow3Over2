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

public import Papers.arxiv_2002_10627.Blossom.Grow

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Nodup
import Mathlib.Tactic.Linarith

/-!
# Cycle, Blossom Record, Laminarity, and Dual Preservation for `doShrink`

This helper module establishes the odd-cycle, bridge-tightness, `BlossomRecValid`,
`LaminarSurface`, and `DualParityInv` properties of `doShrink` across a tight same-tree
Outer–Outer edge `(u, v)`.
-/

public section

namespace Papers.arxiv_2002_10627

/-- Fast congruence lemma for `List.getElem` avoiding `congr` `isDefEq` overhead. -/
private theorem list_getElem_congr {α : Type*} (l : List α) {i j : ℕ}
    (hi : i < l.length) (hj : j < l.length) (h : i = j) : l[i]'hi = l[j]'hj := by
  subst h; rfl

/-- The lowest common ancestor blossom `a` in `doShrink`. -/
@[expose] def shrinkLca (n : ℕ) (s : BlossomState) (u v : ℕ) : ℕ :=
  let bu := s.surface.getD u u
  let bv := s.surface.getD v v
  let pathU := pathFromRoot n s bu
  let pathV := pathFromRoot n s bv
  pathU.getD (commonPrefixLen pathU pathV - 1) bu

/-- The odd cycle of surface blossoms contracted by `doShrink`. -/
@[expose] def shrinkCycle (n : ℕ) (s : BlossomState) (u v : ℕ) : List ℕ :=
  let bu := s.surface.getD u u
  let bv := s.surface.getD v v
  let pathU := pathFromRoot n s bu
  let pathV := pathFromRoot n s bv
  let l := commonPrefixLen pathU pathV
  pathU.drop (l - 1) ++ (pathV.drop l).reverse

/-- The bridge list around the odd cycle contracted by `doShrink`. -/
@[expose] def shrinkBridges (n : ℕ) (s : BlossomState) (u v : ℕ) : List (ℕ × ℕ) :=
  let bu := s.surface.getD u u
  let bv := s.surface.getD v v
  let pathU := pathFromRoot n s bu
  let pathV := pathFromRoot n s bv
  let l := commonPrefixLen pathU pathV
  let downU := pathU.drop (l - 1)
  let downV := pathV.drop l
  let bridgesU := (downU.drop 1).map fun c ↦ (s.parentEdge.getD c none).getD (0, 0)
  let bridgesV := downV.reverse.map fun c ↦
    let e := (s.parentEdge.getD c none).getD (0, 0); (e.2, e.1)
  bridgesU ++ [(u, v)] ++ bridgesV

/-- The new `BlossomRec` allocated by `doShrink`. -/
@[expose] def shrinkRec (n : ℕ) (s : BlossomState) (u v : ℕ) : BlossomRec :=
  let cycle := shrinkCycle n s u v
  let a := shrinkLca n s u v
  let verts := (List.range n).map fun x ↦ natMem cycle (s.surface.getD x x)
  ⟨0, cycle, shrinkBridges n s u v, verts, blossomBase n s.blossoms a⟩

/-- Characterization of `shrinkRec`. -/
theorem shrinkRec_eq (n : ℕ) (s : BlossomState) (u v : ℕ) :
    shrinkRec n s u v =
      let cycle := shrinkCycle n s u v
      let a := shrinkLca n s u v
      let verts := (List.range n).map fun x ↦ natMem cycle (s.surface.getD x x)
      ⟨0, cycle, shrinkBridges n s u v, verts, blossomBase n s.blossoms a⟩ :=
  rfl

/-- Shorthand for the alternating-forest depth witness predicate in `ForestInv`. -/
abbrev ForestDepthSpec (inst : MinWeightPMInst) (s : BlossomState) (depth : ℕ → ℕ) : Prop :=
  ∀ b, IsSurfaceBlossom inst.cost.length s b →
    let baseB := blossomBase inst.cost.length s.blossoms b
    (∃ hb : baseB < inst.cost.length,
      (⟨baseB, hb⟩ : Fin inst.cost.length) ∈ blossomVertSet inst.cost.length s.blossoms b ∧
      ∀ w : Fin inst.cost.length, w ∈ blossomVertSet inst.cost.length s.blossoms b →
        s.mate.getD baseB none ≠ some w.1) ∧
    (s.mate.getD baseB none = none →
      s.label.getD b 0 = 1 ∧ s.parentEdge.getD b none = none ∧
      s.root.getD b b = b ∧ depth b = 0) ∧
    (s.label.getD b 0 = 0 →
      s.parentEdge.getD b none = none ∧ s.root.getD b b = b ∧
      ∃ m : Fin inst.cost.length, s.mate.getD baseB none = some m.1 ∧
        let bm := s.surface.getD m.1 m.1
        bm ≠ b ∧ s.label.getD bm 0 = 0 ∧
        m.1 = blossomBase inst.cost.length s.blossoms bm) ∧
    (s.label.getD b 0 = 1 → (s.mate.getD baseB none).isSome →
      ∃ m : Fin inst.cost.length, s.mate.getD baseB none = some m.1 ∧
        let bm := s.surface.getD m.1 m.1
        bm ≠ b ∧ s.label.getD bm 0 = 2 ∧ s.parentEdge.getD b none = some (m.1, baseB) ∧
        s.root.getD b b = s.root.getD bm bm ∧ depth b = depth bm + 1 ∧ Even (depth b)) ∧
    (s.label.getD b 0 = 2 →
      (∃ p q : Fin inst.cost.length, s.parentEdge.getD b none = some (p.1, q.1) ∧
        let bp := s.surface.getD p.1 p.1
        bp ≠ b ∧ q ∈ blossomVertSet inst.cost.length s.blossoms b ∧ s.label.getD bp 0 = 1 ∧
        (pmGraph inst).Adj p q ∧ isTightEdge inst.cost s.y p.1 q.1 = true ∧
        s.root.getD b b = s.root.getD bp bp ∧ depth b = depth bp + 1 ∧ Odd (depth b)) ∧
      (∃ m : Fin inst.cost.length, s.mate.getD baseB none = some m.1 ∧
        let bm := s.surface.getD m.1 m.1
        bm ≠ b ∧ s.label.getD bm 0 = 1 ∧
        m.1 = blossomBase inst.cost.length s.blossoms bm ∧
        s.parentEdge.getD bm none = some (baseB, m.1)))

/-- Helper: every Inner surface blossom has at most one tree child (its matched Outer partner). -/
private theorem inner_child_unique {inst : MinWeightPMInst} {s : BlossomState}
    (hrun : BlossomRunningInv inst s) {depth : ℕ → ℕ} (hdepth : ForestDepthSpec inst s depth)
    {c x : ℕ} (hc : IsSurfaceBlossom inst.cost.length s c) (hlc : s.label.getD c 0 = 2)
    (hx : IsSurfaceBlossom inst.cost.length s x)
    (hlx : s.label.getD x 0 = 1 ∨ s.label.getD x 0 = 2)
    (hpar : parentBlossom s x = some c) :
    ∃ m : Fin inst.cost.length,
      s.mate.getD (blossomBase inst.cost.length s.blossoms c) none = some m.1 ∧
      x = s.surface.getD m.1 m.1 := by
  let n := inst.cost.length
  obtain ⟨_, _, hmValid, _, hrec, hlam, _, _⟩ := hrun
  rcases hlx with hl1 | hl2
  · have hmSome : (s.mate.getD (blossomBase n s.blossoms x) none).isSome := by
      cases hm : s.mate.getD (blossomBase n s.blossoms x) none with
      | none =>
        have hpe := ((hdepth x hx).2.1 hm).2.1
        simp only [parentBlossom_eq] at hpar; rw [hpe] at hpar; cases hpar
      | some _ => rfl
    obtain ⟨m', hm', hne', _, hpe', _, _, _⟩ := (hdepth x hx).2.2.2.1 hl1 hmSome
    have hsm' : s.surface.getD m'.1 m'.1 = c := by
      simp only [parentBlossom_eq] at hpar; rw [hpe'] at hpar; exact Option.some.inj hpar
    obtain ⟨hxBaseLt, hxBaseIn, _⟩ := (hdepth x hx).1
    obtain ⟨_, _, hsym⟩ := hmValid.2 ⟨blossomBase n s.blossoms x, hxBaseLt⟩ m'.1 hm'
    have hm'Base : m'.1 = blossomBase n s.blossoms c := by
      rcases isActiveBlossom_of_surface hlam hc with hlt | ⟨hge, _, hsome⟩
      · have h1 := (mem_blossomVertSet_of_lt hlt m').mp (hsm' ▸ (hlam.2.2 m').2.1)
        simp only [blossomBase_eq]; rw [ite_eq_left_of_eq_true _ _ (eq_true hlt)]; exact h1
      · obtain ⟨rc, hrc⟩ := Option.isSome_iff_exists.mp hsome
        have hbaseEq : blossomBase n s.blossoms c = rc.base := by
          simp only [blossomBase_eq]; rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega)), hrc]
        rw [hbaseEq]
        by_contra hneB
        obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hinnerC, _⟩ :=
          hrec ⟨c - n, by omega⟩ rc hrc
        have hm'R : m' ∈ blossomVertFinset n rc :=
          (blossomVertSet_of_some hge hrc) ▸ (hsm' ▸ (hlam.2.2 m').2.1)
        obtain ⟨w, hwR, hmw⟩ := hinnerC m' hm'R hneB
        rw [hsym] at hmw
        have hbaseEqW : blossomBase n s.blossoms x = w.1 := Option.some.inj hmw
        have hfin : (⟨blossomBase n s.blossoms x, hxBaseLt⟩ : Fin n) = w := Fin.ext hbaseEqW
        have hbaseInC : (⟨blossomBase n s.blossoms x, hxBaseLt⟩ : Fin n) ∈
            blossomVertSet n s.blossoms c :=
          (blossomVertSet_of_some hge hrc).symm ▸ (hfin ▸ hwR)
        obtain ⟨vx, hvx⟩ := hx
        have hs1 := (hlam.2.2 vx).2.2.2 ⟨blossomBase n s.blossoms x, hxBaseLt⟩ (hvx.symm ▸ hxBaseIn)
        have hs2 := (hlam.2.2 m').2.2.2 ⟨blossomBase n s.blossoms x, hxBaseLt⟩
          (hsm'.symm ▸ hbaseInC)
        exact hne' (by rw [← hs2, hs1, hvx])
    refine ⟨⟨blossomBase n s.blossoms x, hxBaseLt⟩, hm'Base ▸ hsym, ?_⟩
    obtain ⟨vx, hvx⟩ := hx
    have hs1 := (hlam.2.2 vx).2.2.2 ⟨blossomBase n s.blossoms x, hxBaseLt⟩ (hvx.symm ▸ hxBaseIn)
    rw [hs1, hvx]
  · obtain ⟨⟨p, _, hpe, _, _, hlbp, _, _, _, _, _⟩, _⟩ := (hdepth x hx).2.2.2.2 hl2
    simp only [parentBlossom_eq] at hpar; rw [hpe] at hpar
    have hsp : s.surface.getD p.1 p.1 = c := Option.some.inj hpar
    rw [hsp] at hlbp; omega

/-- Helper: `sum` of odd positive integers over an odd-sized `Finset` of size `≥ 3` is odd and
`≥ 3`. -/
theorem sum_odd_ge_three {α : Type*} (S : Finset α) (f : α → ℕ)
    (hoddS : Odd S.card) (hgeS : 3 ≤ S.card)
    (hoddF : ∀ a ∈ S, Odd (f a)) (hposF : ∀ a ∈ S, 1 ≤ f a) :
    Odd (∑ a ∈ S, f a) ∧ 3 ≤ ∑ a ∈ S, f a := by
  have hge : 3 ≤ ∑ a ∈ S, f a := by
    calc 3 ≤ S.card := hgeS
      _ = ∑ _a ∈ S, 1 := by simp
      _ ≤ ∑ a ∈ S, f a := Finset.sum_le_sum hposF
  have hparity : ∀ T : Finset α, (∀ a ∈ T, Odd (f a)) → (∑ a ∈ T, f a) % 2 = T.card % 2 := by
    classical
    intro T
    induction T using Finset.induction_on with
    | empty => intro _; simp
    | insert a T ha ih =>
      intro hoddT
      rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
      have h1 := ih (fun x hx ↦ hoddT x (Finset.mem_insert_of_mem hx))
      obtain ⟨m, hm⟩ := hoddT a (Finset.mem_insert_self a T)
      omega
  have hp := hparity S hoddF
  obtain ⟨k, hk⟩ := hoddS
  exact ⟨⟨(∑ a ∈ S, f a) / 2, by omega⟩, hge⟩

private theorem shrink_drop_lengths {pathU pathV : List ℕ} {du dv l : ℕ}
    (hl : 1 ≤ l) (hlenU : pathU.length = du + 1) (hlenV : pathV.length = dv + 1) :
    (pathU.drop (l - 1)).length = du + 2 - l ∧ (pathV.drop l).length = dv + 1 - l :=
  ⟨by simp only [List.length_drop, hlenU]; omega, by simp only [List.length_drop, hlenV]⟩

/-- Stage 1a (core): LCA, length/parity, nodup, membership, and node properties of `shrinkCycle`. -/
private theorem doShrink_cycle_core {inst : MinWeightPMInst} {s : BlossomState}
    {u v : Fin inst.cost.length} (hrun : BlossomRunningInv inst s) {depth : ℕ → ℕ}
    (hdepth : ForestDepthSpec inst s depth)
    (hlu : s.label.getD (s.surface.getD u.1 u.1) 0 = 1)
    (hlv : s.label.getD (s.surface.getD v.1 v.1) 0 = 1)
    (hneSurf : s.surface.getD u.1 u.1 ≠ s.surface.getD v.1 v.1)
    (hsameRoot : s.root.getD (s.surface.getD u.1 u.1) (s.surface.getD u.1 u.1) =
      s.root.getD (s.surface.getD v.1 v.1) (s.surface.getD v.1 v.1)) :
    let n := inst.cost.length
    let bu := s.surface.getD u.1 u.1
    let bv := s.surface.getD v.1 v.1
    let pathU := pathFromRoot n s bu
    let pathV := pathFromRoot n s bv
    let l := commonPrefixLen pathU pathV
    let a := shrinkLca n s u.1 v.1
    let cycle := shrinkCycle n s u.1 v.1
    1 ≤ l ∧ l % 2 = 1 ∧ l ≤ min pathU.length pathV.length ∧
    IsSurfaceBlossom n s a ∧
    depth a = l - 1 ∧
    Even (depth a) ∧
    s.label.getD a 0 = 1 ∧
    s.root.getD a a = s.root.getD bu bu ∧
    (s.root.getD a a = a → depth a = 0) ∧
    Odd cycle.length ∧
    3 ≤ cycle.length ∧
    (shrinkBridges n s u.1 v.1).length = cycle.length ∧
    cycle.Nodup ∧
    cycle.getD 0 0 = a ∧
    a ∈ cycle ∧
    bu ∈ cycle ∧
    bv ∈ cycle ∧
    (∀ c ∈ cycle, IsSurfaceBlossom n s c ∧ depth a ≤ depth c ∧
      s.root.getD c c = s.root.getD bu bu ∧
      (s.label.getD c 0 = 1 ∨ s.label.getD c 0 = 2)) ∧
    (∃ c ∈ cycle, s.label.getD c 0 = 2) := by
  classical
  let n := inst.cost.length
  have hrunOrig : BlossomRunningInv inst s := hrun
  obtain ⟨_, _, _, _, _, hlam, _, _⟩ := hrun
  let bu := s.surface.getD u.1 u.1
  let bv := s.surface.getD v.1 v.1
  obtain ⟨hduLt0, hlenU0, h0U, hlastU, hndU, hallU0, hconU0⟩ :=
    pathFromRoot_spec hdepth ⟨u, rfl⟩ (Or.inl hlu)
  obtain ⟨hdvLt0, hlenV0, h0V, hlastV, hndV, hallV0, hconV0⟩ :=
    pathFromRoot_spec hdepth ⟨v, rfl⟩ (Or.inl hlv)
  dsimp only [shrinkLca, shrinkCycle, shrinkBridges]
  generalize pathFromRoot inst.cost.length s (s.surface.getD u.1 u.1) = pathU at *
  generalize pathFromRoot inst.cost.length s (s.surface.getD v.1 v.1) = pathV at *
  have hlenU : pathU.length = depth bu + 1 := hlenU0
  have hlenV : pathV.length = depth bv + 1 := hlenV0
  have hallU : ∀ i (hi : i < pathU.length),
      IsSurfaceBlossom n s (pathU[i]'hi) ∧ depth (pathU[i]'hi) = i ∧
      s.root.getD (pathU[i]'hi) (pathU[i]'hi) = s.root.getD bu bu ∧
      s.label.getD (pathU[i]'hi) 0 = if i % 2 = 0 then 1 else 2 := hallU0
  have hallV : ∀ i (hi : i < pathV.length),
      IsSurfaceBlossom n s (pathV[i]'hi) ∧ depth (pathV[i]'hi) = i ∧
      s.root.getD (pathV[i]'hi) (pathV[i]'hi) = s.root.getD bv bv ∧
      s.label.getD (pathV[i]'hi) 0 = if i % 2 = 0 then 1 else 2 := hallV0
  have hconU : ∀ i (hi : i + 1 < pathU.length),
      parentBlossom s (pathU[i + 1]'hi) = some (pathU[i]'(by omega)) := hconU0
  have hconV : ∀ i (hi : i + 1 < pathV.length),
      parentBlossom s (pathV[i + 1]'hi) = some (pathV[i]'(by omega)) := hconV0
  have hduEven : depth bu % 2 = 0 := by
    have h := (hallU (depth bu) (by omega)).2.2.2
    have hget : pathU[depth bu]'(by omega) = bu := by
      rw [← List.getD_eq_getElem _ 0 (by omega)]; exact hlastU
    rw [hget, hlu] at h; split_ifs at h with he <;> omega
  have hdvEven : depth bv % 2 = 0 := by
    have h := (hallV (depth bv) (by omega)).2.2.2
    have hget : pathV[depth bv]'(by omega) = bv := by
      rw [← List.getD_eq_getElem _ 0 (by omega)]; exact hlastV
    rw [hget, hlv] at h; split_ifs at h with he <;> omega
  obtain ⟨hlLe0, hlAgree, hlDiff⟩ := commonPrefixLen_spec pathU pathV
  generalize commonPrefixLen pathU pathV = l at *
  let a := pathU.getD (l - 1) bu
  let downU := pathU.drop (l - 1)
  let downV := pathV.drop l
  let cycle := downU ++ downV.reverse
  have hcycDef : cycle = downU ++ downV.reverse := rfl
  have hlLe : l ≤ min pathU.length pathV.length := hlLe0
  have hlPos : 1 ≤ l := by
    by_contra h0
    have hl0 : l = 0 := by omega
    have hdiff0 : pathU.getD l 0 ≠ pathV.getD l 0 := hlDiff (by omega)
    rw [hl0, h0U, h0V] at hdiff0
    exact hdiff0 hsameRoot
  have hlOdd : l % 2 = 1 := by
    by_contra hnotOdd
    have hlEven : l % 2 = 0 := by omega
    have hlLtMin : l < min pathU.length pathV.length := by omega
    have hneL : pathU.getD l 0 ≠ pathV.getD l 0 := hlDiff hlLtMin
    have hprevEq : pathU[l - 1]'(by omega) = pathV[l - 1]'(by omega) := by
      rw [← List.getD_eq_getElem _ 0 (by omega), ← List.getD_eq_getElem _ 0 (by omega)]
      exact hlAgree (l - 1) (by omega)
    have hcSurf := (hallU (l - 1) (by omega)).1
    have hlc : s.label.getD (pathU[l - 1]'(by omega)) 0 = 2 := by
      have h := (hallU (l - 1) (by omega)).2.2.2
      simp only [show (l - 1) % 2 ≠ 0 by omega, ↓reduceIte] at h; exact h
    have hparU : parentBlossom s (pathU[l]'(by omega)) = some (pathU[l - 1]'(by omega)) := by
      simpa only [show l - 1 + 1 = l by omega] using hconU (l - 1) (by omega)
    have hparV : parentBlossom s (pathV[l]'(by omega)) = some (pathU[l - 1]'(by omega)) := by
      rw [hprevEq]
      simpa only [show l - 1 + 1 = l by omega] using hconV (l - 1) (by omega)
    have hluL : s.label.getD (pathU[l]'(by omega)) 0 = 1 := by
      have h := (hallU l (by omega)).2.2.2; simp only [hlEven, ↓reduceIte] at h; exact h
    have hlvL : s.label.getD (pathV[l]'(by omega)) 0 = 1 := by
      have h := (hallV l (by omega)).2.2.2; simp only [hlEven, ↓reduceIte] at h; exact h
    obtain ⟨m1, hm1, hEq1⟩ := inner_child_unique hrunOrig hdepth hcSurf hlc
      (hallU l (by omega)).1 (Or.inl hluL) hparU
    obtain ⟨m2, hm2, hEq2⟩ := inner_child_unique hrunOrig hdepth hcSurf hlc
      (hallV l (by omega)).1 (Or.inl hlvL) hparV
    rw [hm1] at hm2
    have hmEq : m1 = m2 := Fin.ext (Option.some.inj hm2)
    have hEqL : pathU[l]'(by omega) = pathV[l]'(by omega) := hEq1.trans (hmEq ▸ hEq2.symm)
    rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)] at hneL
    exact hneL hEqL
  have haEqU : a = pathU[l - 1]'(by omega) := by
    change pathU.getD (l - 1) bu = pathU[l - 1]'(by omega)
    exact List.getD_eq_getElem pathU bu (by omega)
  have haEqV : a = pathV[l - 1]'(by omega) := by
    rw [haEqU, ← List.getD_eq_getElem pathU 0 (by omega), ← List.getD_eq_getElem pathV 0 (by omega)]
    exact hlAgree (l - 1) (by omega)
  have haSurf : IsSurfaceBlossom n s a := haEqU ▸ (hallU (l - 1) (by omega)).1
  have haDepth : depth a = l - 1 := haEqU ▸ (hallU (l - 1) (by omega)).2.1
  have haEven : Even (depth a) := ⟨(l - 1) / 2, by omega⟩
  have haLbl : s.label.getD a 0 = 1 := by
    rw [haEqU]; have h := (hallU (l - 1) (by omega)).2.2.2
    simp only [show (l - 1) % 2 = 0 by omega, ↓reduceIte] at h; exact h
  have haRt : s.root.getD a a = s.root.getD bu bu := haEqU ▸ (hallU (l - 1) (by omega)).2.2.1
  have hrtADep0 : s.root.getD a a = a → depth a = 0 := by
    intro hEq
    have h0A := (hallU 0 (by omega)).2.1
    have hget0 : pathU[0]'(by omega) = s.root.getD bu bu := by
      rw [← List.getD_eq_getElem pathU 0 (by omega)]; exact h0U
    rw [hget0, ← haRt, hEq] at h0A; exact h0A
  obtain ⟨(hdownULen : downU.length = depth bu + 2 - l),
    (hdownVLen : downV.length = depth bv + 1 - l)⟩ := shrink_drop_lengths hlPos hlenU hlenV
  have hdownUDef : (List.drop (l - 1) pathU).length = downU.length := rfl
  have hdownVDef : (List.drop l pathV).length = downV.length := rfl
  have hcycLen : cycle.length = downU.length + downV.length := by
    rw [hcycDef, List.length_append, List.length_reverse]
  have hcycOdd : Odd cycle.length := ⟨(downU.length + downV.length) / 2, by omega⟩
  have hcycGe3 : 3 ≤ cycle.length := by
    by_contra hlt
    have hU1 : downU.length = 1 := by omega
    have hV0 : downV.length = 0 := by omega
    have hduEq : depth bu = l - 1 := by omega
    have hdvEq : depth bv = l - 1 := by omega
    have hbuA : bu = a := by
      have h1 : pathU.getD (l - 1) 0 = bu := hduEq ▸ hlastU
      have h2 : pathU[l - 1]'(by omega) = bu := by
        rw [← List.getD_eq_getElem pathU 0 (by omega)]; exact h1
      exact h2.symm.trans haEqU.symm
    have hbvA : bv = a := by
      have h1 : pathV.getD (l - 1) 0 = bv := hdvEq ▸ hlastV
      have h2 : pathV[l - 1]'(by omega) = bv := by
        rw [← List.getD_eq_getElem pathV 0 (by omega)]; exact h1
      exact h2.symm.trans haEqV.symm
    exact hneSurf (hbuA.trans hbvA.symm)
  have hbrLen : (((downU.drop 1).map fun c ↦ (s.parentEdge.getD c none).getD (0, 0)) ++
      [(u.1, v.1)] ++
      (downV.reverse.map fun c ↦
        let e := (s.parentEdge.getD c none).getD (0, 0); (e.2, e.1))).length = cycle.length := by
    simp only [List.length_append, List.length_map, List.length_drop, List.length_singleton,
      List.length_reverse, hcycLen]
    omega
  have hdisjUV : ∀ c, c ∈ downU → c ∉ downV := by
    intro c hcU hcV
    obtain ⟨i, hi, hci⟩ := List.getElem_of_mem hcU
    obtain ⟨j, hj, hcj⟩ := List.getElem_of_mem hcV
    have hgetU : pathU[l - 1 + i]'(by omega) = c := by
      simpa only [downU, List.getElem_drop] using hci
    have hgetV : pathV[l + j]'(by omega) = c := by
      simpa only [downV, List.getElem_drop] using hcj
    have hdi := (hallU (l - 1 + i) (by omega)).2.1
    have hdj := (hallV (l + j) (by omega)).2.1
    rw [hgetU] at hdi; rw [hgetV] at hdj
    have hij : l - 1 + i = l + j := by omega
    have hgetU' : pathU[l + j]'(by omega) = c :=
      (list_getElem_congr pathU _ _ hij.symm).trans hgetU
    have hagreeDown : ∀ t ≤ j, pathU[l + j - t]'(by omega) = pathV[l + j - t]'(by omega) := by
      intro t
      induction t with
      | zero => intro _; simp only [Nat.sub_zero]; rw [hgetU', hgetV]
      | succ m ih =>
        intro hm
        have hprev := ih (by omega)
        have h1 := hconU (l + j - (m + 1)) (by omega)
        have h2 := hconV (l + j - (m + 1)) (by omega)
        have hidx : l + j - (m + 1) + 1 = l + j - m := by omega
        have h1' : parentBlossom s (pathU[l + j - m]'(by omega)) =
            some (pathU[l + j - (m + 1)]'(by omega)) := by simpa only [hidx] using h1
        have h2' : parentBlossom s (pathV[l + j - m]'(by omega)) =
            some (pathV[l + j - (m + 1)]'(by omega)) := by simpa only [hidx] using h2
        rw [hprev, h2'] at h1'
        exact Option.some.inj h1'.symm
    have hEqL : pathU[l]'(by omega) = pathV[l]'(by omega) := by
      simpa only [show l + j - j = l by omega] using hagreeDown j le_rfl
    have hdiff : pathU.getD l 0 ≠ pathV.getD l 0 := hlDiff (by omega)
    rw [List.getD_eq_getElem pathU _ (by omega), List.getD_eq_getElem pathV _ (by omega)] at hdiff
    exact hdiff hEqL
  have hcycNodup : cycle.Nodup := by
    rw [hcycDef, List.nodup_append]
    refine ⟨hndU.sublist (List.drop_sublist _ _),
      List.nodup_reverse.mpr (hndV.sublist (List.drop_sublist _ _)), fun c hcU d hdV heq ↦ ?_⟩
    subst heq
    exact hdisjUV c hcU (List.mem_reverse.mp hdV)
  have h0Eq : cycle.getD 0 0 = a := by
    rw [hcycDef, List.getD_eq_getElem _ _ (by rw [List.length_append, List.length_reverse]; omega),
      List.getElem_append_left (by omega)]
    simp only [downU, List.getElem_drop, Nat.add_zero]
    exact haEqU.symm
  have haMemCyc : a ∈ cycle := by
    rw [← h0Eq, List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem (by omega)
  have hbuMemCyc : bu ∈ cycle := by
    rw [hcycDef]; apply List.mem_append_left
    have h1 : downU[downU.length - 1]'(by omega) = bu := by
      simp only [downU, List.getElem_drop]
      have hidx : pathU[l - 1 + (downU.length - 1)]'(by omega) = pathU[depth bu]'(by omega) :=
        list_getElem_congr pathU _ _ (by omega)
      rw [hidx, ← List.getD_eq_getElem pathU 0 (by omega)]; exact hlastU
    rw [← h1]; exact List.getElem_mem (by omega)
  have hbvMemCyc : bv ∈ cycle := by
    by_cases hV0 : downV.length = 0
    · have hdvEq : depth bv = l - 1 := by omega
      have hbvA : bv = a := by
        have h1 : pathV.getD (l - 1) 0 = bv := hdvEq ▸ hlastV
        have h2 : pathV[l - 1]'(by omega) = bv := by
          rw [← List.getD_eq_getElem pathV 0 (by omega)]; exact h1
        exact h2.symm.trans haEqV.symm
      exact hbvA ▸ haMemCyc
    · rw [hcycDef]; apply List.mem_append_right; rw [List.mem_reverse]
      have h1 : downV[downV.length - 1]'(by omega) = bv := by
        simp only [downV, List.getElem_drop]
        have hidx : pathV[l + (downV.length - 1)]'(by omega) = pathV[depth bv]'(by omega) :=
          list_getElem_congr pathV _ _ (by omega)
        rw [hidx, ← List.getD_eq_getElem pathV 0 (by omega)]; exact hlastV
      rw [← h1]; exact List.getElem_mem (by omega)
  have hcycProps : ∀ c ∈ cycle, IsSurfaceBlossom n s c ∧ depth a ≤ depth c ∧
      s.root.getD c c = s.root.getD bu bu ∧ (s.label.getD c 0 = 1 ∨ s.label.getD c 0 = 2) := by
    intro c hc
    rw [hcycDef] at hc
    rcases List.mem_append.mp hc with h1 | h2
    · obtain ⟨i, hi, hci⟩ := List.getElem_of_mem h1
      have hget : pathU[l - 1 + i]'(by omega) = c := by
        simpa only [downU, List.getElem_drop] using hci
      have h := hallU (l - 1 + i) (by omega)
      rw [hget] at h
      exact ⟨h.1, by omega, h.2.2.1,
        by split_ifs at h <;> [exact Or.inl h.2.2.2; exact Or.inr h.2.2.2]⟩
    · obtain ⟨j, hj, hcj⟩ := List.getElem_of_mem (List.mem_reverse.mp h2)
      have hget : pathV[l + j]'(by omega) = c := by
        simpa only [downV, List.getElem_drop] using hcj
      have h := hallV (l + j) (by omega)
      rw [hget] at h
      exact ⟨h.1, by omega, h.2.2.1.trans hsameRoot.symm,
        by split_ifs at h <;> [exact Or.inl h.2.2.2; exact Or.inr h.2.2.2]⟩
  have hexInner : ∃ c ∈ cycle, s.label.getD c 0 = 2 := by
    by_cases hU3 : 3 ≤ downU.length
    · refine ⟨pathU[l]'(by omega), ?_, ?_⟩
      · rw [hcycDef]; apply List.mem_append_left
        have h1 : downU[1]'(by omega) = pathU[l]'(by omega) := by
          simp only [downU, List.getElem_drop]; exact list_getElem_congr pathU _ _ (by omega)
        rw [← h1]; exact List.getElem_mem (by omega)
      · have h := (hallU l (by omega)).2.2.2
        simp only [show l % 2 ≠ 0 by omega, ↓reduceIte] at h; exact h
    · have hV2 : 2 ≤ downV.length := by omega
      refine ⟨pathV[l]'(by omega), ?_, ?_⟩
      · rw [hcycDef]; apply List.mem_append_right; rw [List.mem_reverse]
        have h1 : downV[0]'(by omega) = pathV[l]'(by omega) := by
          simp only [downV, List.getElem_drop, Nat.add_zero]
        rw [← h1]; exact List.getElem_mem (by omega)
      · have h := (hallV l (by omega)).2.2.2
        simp only [show l % 2 ≠ 0 by omega, ↓reduceIte] at h; exact h
  exact ⟨hlPos, hlOdd, hlLe, haSurf, haDepth, haEven, haLbl, haRt, hrtADep0, hcycOdd, hcycGe3,
    hbrLen, hcycNodup, h0Eq, haMemCyc, hbuMemCyc, hbvMemCyc, hcycProps, hexInner⟩

/-- Stage 1a (tree closure & disjointness): Inner-child closure, unique cycle entry `a`, and
pairwise vertex-disjointness of `shrinkCycle`. -/
private theorem doShrink_cycle_tree_closure {inst : MinWeightPMInst} {s : BlossomState}
    {u v : Fin inst.cost.length} (hrun : BlossomRunningInv inst s) {depth : ℕ → ℕ}
    (hdepth : ForestDepthSpec inst s depth)
    (hlu : s.label.getD (s.surface.getD u.1 u.1) 0 = 1)
    (hlv : s.label.getD (s.surface.getD v.1 v.1) 0 = 1)
    (hneSurf : s.surface.getD u.1 u.1 ≠ s.surface.getD v.1 v.1)
    (hsameRoot : s.root.getD (s.surface.getD u.1 u.1) (s.surface.getD u.1 u.1) =
      s.root.getD (s.surface.getD v.1 v.1) (s.surface.getD v.1 v.1)) :
    let n := inst.cost.length
    let a := shrinkLca n s u.1 v.1
    let cycle := shrinkCycle n s u.1 v.1
    (∀ c ∈ cycle, s.label.getD c 0 = 2 →
      ∀ x, IsSurfaceBlossom n s x → (s.label.getD x 0 = 1 ∨ s.label.getD x 0 = 2) →
      parentBlossom s x = some c → x ∈ cycle) ∧
    (∀ c ∈ cycle, ∀ p, p ∉ cycle → parentBlossom s c = some p → c = a) ∧
    (∀ i (hi : i < cycle.length) j (hj : j < cycle.length), i ≠ j →
      Disjoint (blossomVertSet n s.blossoms (cycle[i]'hi))
        (blossomVertSet n s.blossoms (cycle[j]'hj))) := by
  classical
  let n := inst.cost.length
  have hrunOrig : BlossomRunningInv inst s := hrun
  obtain ⟨_, _, _, _, _, hlam, _, _⟩ := hrun
  let bu := s.surface.getD u.1 u.1
  let bv := s.surface.getD v.1 v.1
  obtain ⟨hlPos0, _, hlLe0, _, _, _, _, _, _, _, _, _, hcycNodup0, _, haMemCyc0,
    _, _, hcycProps0, _⟩ :=
    doShrink_cycle_core hrunOrig hdepth hlu hlv hneSurf hsameRoot
  obtain ⟨_, hlenU0, _, hlastU, _, hallU0, hconU0⟩ :=
    pathFromRoot_spec hdepth ⟨u, rfl⟩ (Or.inl hlu)
  obtain ⟨_, hlenV0, _, hlastV, _, hallV0, hconV0⟩ :=
    pathFromRoot_spec hdepth ⟨v, rfl⟩ (Or.inl hlv)
  dsimp only [shrinkLca, shrinkCycle] at hlPos0 hlLe0 hcycNodup0 haMemCyc0 hcycProps0 ⊢
  generalize pathFromRoot inst.cost.length s (s.surface.getD u.1 u.1) = pathU at *
  generalize pathFromRoot inst.cost.length s (s.surface.getD v.1 v.1) = pathV at *
  obtain ⟨_, hlAgree, _⟩ := commonPrefixLen_spec pathU pathV
  generalize commonPrefixLen pathU pathV = l at *
  let a := pathU.getD (l - 1) bu
  let downU := pathU.drop (l - 1)
  let downV := pathV.drop l
  let cycle := downU ++ downV.reverse
  have hcycDef : cycle = downU ++ downV.reverse := rfl
  have hlPos : 1 ≤ l := hlPos0
  have hlLe : l ≤ min pathU.length pathV.length := hlLe0
  have hlenU : pathU.length = depth bu + 1 := hlenU0
  have hlenV : pathV.length = depth bv + 1 := hlenV0
  obtain ⟨(hdownULen : downU.length = depth bu + 2 - l),
    (hdownVLen : downV.length = depth bv + 1 - l)⟩ := shrink_drop_lengths hlPos hlenU hlenV
  have hdownUDef : (List.drop (l - 1) pathU).length = downU.length := rfl
  have hdownVDef : (List.drop l pathV).length = downV.length := rfl
  have haEqU : a = pathU[l - 1]'(by omega) := by
    change pathU.getD (l - 1) bu = pathU[l - 1]'(by omega)
    exact List.getD_eq_getElem pathU bu (by omega)
  have haEqV : a = pathV[l - 1]'(by omega) := by
    rw [haEqU, ← List.getD_eq_getElem pathU 0 (by omega), ← List.getD_eq_getElem pathV 0 (by omega)]
    exact hlAgree (l - 1) (by omega)
  refine ⟨?_, ?_, ?_⟩
  · intro c hc hlc x hx hlx hparX
    obtain ⟨m1, hm1, hEq1⟩ :=
      inner_child_unique hrunOrig hdepth (hcycProps0 c hc).1 hlc hx hlx hparX
    rcases List.mem_append.mp hc with h1 | h2
    · obtain ⟨i, hi, hci⟩ := List.getElem_of_mem h1
      have hget : pathU[l - 1 + i]'(by omega) = c := by
        simpa only [downU, List.getElem_drop] using hci
      have hnotLast : l - 1 + i < depth bu := by
        by_contra hge
        have heq : l - 1 + i = depth bu := by omega
        have hcBu : c = bu := by
          have hidx : pathU[l - 1 + i]'(by omega) = pathU[depth bu]'(by omega) :=
            list_getElem_congr pathU _ _ heq
          rw [← hget, hidx, ← List.getD_eq_getElem pathU 0 (by omega)]; exact hlastU
        rw [hcBu] at hlc; dsimp only [bu] at hlc; omega
      have hparNext : parentBlossom s (pathU[l - 1 + i + 1]'(by omega)) = some c := by
        rw [← hget]; exact hconU0 (l - 1 + i) (by omega)
      have hnextSurf := (hallU0 (l - 1 + i + 1) (by omega)).1
      have hnextLbl : s.label.getD (pathU[l - 1 + i + 1]'(by omega)) 0 = 1 ∨
          s.label.getD (pathU[l - 1 + i + 1]'(by omega)) 0 = 2 := by
        have h := (hallU0 (l - 1 + i + 1) (by omega)).2.2.2
        split_ifs at h <;> [exact Or.inl h; exact Or.inr h]
      obtain ⟨m2, hm2, hEq2⟩ := inner_child_unique hrunOrig hdepth
        (hcycProps0 c (hcycDef.symm ▸ List.mem_append_left _ h1)).1 hlc hnextSurf hnextLbl hparNext
      rw [hm1] at hm2
      have hmEq : m1 = m2 := Fin.ext (Option.some.inj hm2)
      have hxEq : x = pathU[l - 1 + i + 1]'(by omega) := hEq1.trans (hmEq ▸ hEq2.symm)
      rw [hxEq]; apply List.mem_append_left
      have hnext : downU[i + 1]'(by omega) = pathU[l - 1 + i + 1]'(by omega) := by
        simp only [downU, List.getElem_drop, Nat.add_assoc]
      rw [← hnext]; exact List.getElem_mem (by omega)
    · obtain ⟨j, hj, hcj⟩ := List.getElem_of_mem (List.mem_reverse.mp h2)
      have hget : pathV[l + j]'(by omega) = c := by
        simpa only [downV, List.getElem_drop] using hcj
      have hnotLast : l + j < depth bv := by
        by_contra hge
        have heq : l + j = depth bv := by omega
        have hcBv : c = bv := by
          have hidx : pathV[l + j]'(by omega) = pathV[depth bv]'(by omega) :=
            list_getElem_congr pathV _ _ heq
          rw [← hget, hidx, ← List.getD_eq_getElem pathV 0 (by omega)]; exact hlastV
        rw [hcBv] at hlc; dsimp only [bv] at hlc; omega
      have hparNext : parentBlossom s (pathV[l + j + 1]'(by omega)) = some c := by
        rw [← hget]; exact hconV0 (l + j) (by omega)
      have hnextSurf := (hallV0 (l + j + 1) (by omega)).1
      have hnextLbl : s.label.getD (pathV[l + j + 1]'(by omega)) 0 = 1 ∨
          s.label.getD (pathV[l + j + 1]'(by omega)) 0 = 2 := by
        have h := (hallV0 (l + j + 1) (by omega)).2.2.2
        split_ifs at h <;> [exact Or.inl h; exact Or.inr h]
      obtain ⟨m2, hm2, hEq2⟩ := inner_child_unique hrunOrig hdepth
        (hcycProps0 c (hcycDef.symm ▸ List.mem_append_right _ h2)).1 hlc hnextSurf hnextLbl hparNext
      rw [hm1] at hm2
      have hmEq : m1 = m2 := Fin.ext (Option.some.inj hm2)
      have hxEq : x = pathV[l + j + 1]'(by omega) := hEq1.trans (hmEq ▸ hEq2.symm)
      rw [hxEq]; apply List.mem_append_right; rw [List.mem_reverse]
      have hnext : downV[j + 1]'(by omega) = pathV[l + j + 1]'(by omega) := by
        simp only [downV, List.getElem_drop, Nat.add_assoc]
      rw [← hnext]; exact List.getElem_mem (by omega)
  · intro c hc p hpNot hparC
    rcases List.mem_append.mp hc with h1u | h2v
    · obtain ⟨i, hi, hci⟩ := List.getElem_of_mem h1u
      have hget : pathU[l - 1 + i]'(by omega) = c := by
        simpa only [downU, List.getElem_drop] using hci
      by_cases hi0 : i = 0
      · subst hi0; rw [← hget]; change pathU[l - 1 + 0]'(by omega) = a
        rw [haEqU]; simp only [Nat.add_zero]
      · exfalso
        have hparU := hconU0 (l - 1 + i - 1) (by omega)
        have h1' : parentBlossom s c = some (pathU[l - 1 + i - 1]'(by omega)) := by
          rw [← hget]; simpa only [show l - 1 + i - 1 + 1 = l - 1 + i by omega] using hparU
        rw [hparC] at h1'
        have hpEq : p = pathU[l - 1 + i - 1]'(by omega) := Option.some.inj h1'
        have hmemP : p ∈ cycle := by
          rw [hpEq, hcycDef]; apply List.mem_append_left
          have hprev : downU[i - 1]'(by omega) = pathU[l - 1 + i - 1]'(by omega) := by
            simp only [downU, List.getElem_drop]; exact list_getElem_congr pathU _ _ (by omega)
          rw [← hprev]; exact List.getElem_mem (by omega)
        exact hpNot hmemP
    · exfalso
      obtain ⟨j, hj, hcj⟩ := List.getElem_of_mem (List.mem_reverse.mp h2v)
      have hget : pathV[l + j]'(by omega) = c := by
        simpa only [downV, List.getElem_drop] using hcj
      have hparV := hconV0 (l + j - 1) (by omega)
      have h1' : parentBlossom s c = some (pathV[l + j - 1]'(by omega)) := by
        rw [← hget]; simpa only [show l + j - 1 + 1 = l + j by omega] using hparV
      rw [hparC] at h1'
      have hpEq : p = pathV[l + j - 1]'(by omega) := Option.some.inj h1'
      have hmemP : p ∈ cycle := by
        rw [hpEq]
        by_cases hj0 : j = 0
        · subst hj0
          have : pathV[l + 0 - 1]'(by omega) = a := by simp only [Nat.add_zero]; exact haEqV.symm
          rw [this]; exact haMemCyc0
        · rw [hcycDef]; apply List.mem_append_right; rw [List.mem_reverse]
          have hprev : downV[j - 1]'(by omega) = pathV[l + j - 1]'(by omega) := by
            simp only [downV, List.getElem_drop]; exact list_getElem_congr pathV _ _ (by omega)
          rw [← hprev]; exact List.getElem_mem (by omega)
      exact hpNot hmemP
  · intro i hi j hj hij
    rw [Finset.disjoint_left]
    intro x hxi hxj
    obtain ⟨vi, hvi⟩ := (hcycProps0 _ (List.getElem_mem hi)).1
    obtain ⟨vj, hvj⟩ := (hcycProps0 _ (List.getElem_mem hj)).1
    have h1 := (hlam.2.2 vi).2.2.2 x (hvi.symm ▸ hxi)
    have h2 := (hlam.2.2 vj).2.2.2 x (hvj.symm ▸ hxj)
    have hEqC : cycle[i]'hi = cycle[j]'hj := by rw [← hvi, ← h1, h2, hvj]
    exact hij (congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hcycNodup0)
      (a₁ := ⟨i, hi⟩) (a₂ := ⟨j, hj⟩) hEqC))

/-- Stage 1a of `doShrink`: LCA and odd-cycle structural properties. -/
theorem doShrink_cycle_basic {inst : MinWeightPMInst} {s : BlossomState}
    {u v : Fin inst.cost.length} (hrun : BlossomRunningInv inst s) {depth : ℕ → ℕ}
    (hdepth : ForestDepthSpec inst s depth)
    (hlu : s.label.getD (s.surface.getD u.1 u.1) 0 = 1)
    (hlv : s.label.getD (s.surface.getD v.1 v.1) 0 = 1)
    (hneSurf : s.surface.getD u.1 u.1 ≠ s.surface.getD v.1 v.1)
    (hsameRoot : s.root.getD (s.surface.getD u.1 u.1) (s.surface.getD u.1 u.1) =
      s.root.getD (s.surface.getD v.1 v.1) (s.surface.getD v.1 v.1)) :
    let n := inst.cost.length
    let bu := s.surface.getD u.1 u.1
    let bv := s.surface.getD v.1 v.1
    let pathU := pathFromRoot n s bu
    let pathV := pathFromRoot n s bv
    let l := commonPrefixLen pathU pathV
    let a := shrinkLca n s u.1 v.1
    let cycle := shrinkCycle n s u.1 v.1
    1 ≤ l ∧ l % 2 = 1 ∧ l ≤ min pathU.length pathV.length ∧
    IsSurfaceBlossom n s a ∧
    depth a = l - 1 ∧
    Even (depth a) ∧
    s.label.getD a 0 = 1 ∧
    s.root.getD a a = s.root.getD bu bu ∧
    (s.root.getD a a = a → depth a = 0) ∧
    Odd cycle.length ∧
    3 ≤ cycle.length ∧
    (shrinkBridges n s u.1 v.1).length = cycle.length ∧
    cycle.Nodup ∧
    cycle.getD 0 0 = a ∧
    a ∈ cycle ∧
    bu ∈ cycle ∧
    bv ∈ cycle ∧
    (∀ c ∈ cycle, IsSurfaceBlossom n s c ∧ depth a ≤ depth c ∧
      s.root.getD c c = s.root.getD bu bu ∧
      (s.label.getD c 0 = 1 ∨ s.label.getD c 0 = 2)) ∧
    (∃ c ∈ cycle, s.label.getD c 0 = 2) ∧
    (∀ c ∈ cycle, s.label.getD c 0 = 2 →
      ∀ x, IsSurfaceBlossom n s x → (s.label.getD x 0 = 1 ∨ s.label.getD x 0 = 2) →
      parentBlossom s x = some c → x ∈ cycle) ∧
    (∀ c ∈ cycle, ∀ p, p ∉ cycle → parentBlossom s c = some p → c = a) ∧
    (∀ i (hi : i < cycle.length) j (hj : j < cycle.length), i ≠ j →
      Disjoint (blossomVertSet n s.blossoms (cycle[i]'hi))
        (blossomVertSet n s.blossoms (cycle[j]'hj))) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩ :=
    doShrink_cycle_core hrun hdepth hlu hlv hneSurf hsameRoot
  obtain ⟨h20, h21, h22⟩ :=
    doShrink_cycle_tree_closure hrun hdepth hlu hlv hneSurf hsameRoot
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19,
    h20, h21, h22⟩

/-- Specification of the parent edge `s.parentEdge[c]` between consecutive tree blossoms `p → c`. -/
theorem tree_parentEdge_spec {inst : MinWeightPMInst} {s : BlossomState}
    (hrun : BlossomRunningInv inst s) {depth : ℕ → ℕ}
    (hdepth : ForestDepthSpec inst s depth) {p c : ℕ}
    (hpSurf : IsSurfaceBlossom inst.cost.length s p)
    (hcSurf : IsSurfaceBlossom inst.cost.length s c)
    (hpNeC : p ≠ c) (hpar : parentBlossom s c = some p) (hcPos : 0 < depth c)
    (hlc : (s.label.getD c 0 = 1 ∧ s.label.getD p 0 = 2) ∨ s.label.getD c 0 = 2) :
    let n := inst.cost.length
    let e := (s.parentEdge.getD c none).getD (0, 0)
    ∃ (hu : e.1 < n) (hv : e.2 < n),
      (⟨e.1, hu⟩ : Fin n) ∈ blossomVertSet n s.blossoms p ∧
      (⟨e.2, hv⟩ : Fin n) ∈ blossomVertSet n s.blossoms c ∧
      (pmGraph inst).Adj ⟨e.1, hu⟩ ⟨e.2, hv⟩ ∧
      s.y.getD e.1 0 + s.y.getD e.2 0 -
        blossomInternalSum n s.blossoms ⟨e.1, hu⟩ ⟨e.2, hv⟩ =
        (2 * pmEdgeWeight inst s(⟨e.1, hu⟩, ⟨e.2, hv⟩) : ℤ) ∧
      (s.label.getD c 0 = 1 →
        e.1 = blossomBase n s.blossoms p ∧ e.2 = blossomBase n s.blossoms c ∧
        s.mate.getD e.1 none = some e.2 ∧ s.mate.getD e.2 none = some e.1) := by
  let n := inst.cost.length
  have hrunOrig : BlossomRunningInv inst s := hrun
  obtain ⟨_, _, hmValid, _, _, hlam, ⟨_, htightM, _, _⟩, _⟩ := hrun
  rcases hlc with ⟨hl1, hlp2⟩ | hl2
  · have hmSome : (s.mate.getD (blossomBase n s.blossoms c) none).isSome := by
      cases hm : s.mate.getD (blossomBase n s.blossoms c) none with
      | none => have := ((hdepth c hcSurf).2.1 hm).2.2.2; omega
      | some _ => rfl
    obtain ⟨m, hm, _, _, hpe, _, _, _⟩ := (hdepth c hcSurf).2.2.2.1 hl1 hmSome
    have hsm : s.surface.getD m.1 m.1 = p := by
      simp only [parentBlossom_eq] at hpar; rw [hpe] at hpar; exact Option.some.inj hpar
    obtain ⟨hbaseLt, hbaseIn, _⟩ := (hdepth c hcSurf).1
    obtain ⟨_, hadj, hsym⟩ := hmValid.2 ⟨_, hbaseLt⟩ m.1 hm
    have hmBase : m.1 = blossomBase n s.blossoms p := by
      obtain ⟨_, ⟨m2, hm2, _, _, _, hpe2⟩⟩ := (hdepth p hpSurf).2.2.2.2 hlp2
      obtain ⟨m', hm', hEq'⟩ :=
        inner_child_unique hrunOrig hdepth hpSurf hlp2 hcSurf (Or.inl hl1) hpar
      rw [hm'] at hm2
      have hEqM : m' = m2 := Fin.ext (Option.some.inj hm2)
      have hsurfEq : c = s.surface.getD m2.1 m2.1 := hEq'.trans (hEqM ▸ rfl)
      rw [hsurfEq] at hpe; rw [hpe2] at hpe
      exact (congrArg Prod.fst (Option.some.inj hpe)).symm
    dsimp only; rw [hpe]; dsimp only [Option.getD_some]
    refine ⟨m.isLt, hbaseLt, hsm ▸ (hlam.2.2 m).2.1, hbaseIn,
      hadj.symm, htightM m ⟨_, hbaseLt⟩ hsym, fun _ ↦ ⟨hmBase, rfl, hsym, hm⟩⟩
  · obtain ⟨⟨vp, vq, hpe, _, hqIn, _, hadj, htightPQ, _, _, _⟩, _⟩ := (hdepth c hcSurf).2.2.2.2 hl2
    have hsp : s.surface.getD vp.1 vp.1 = p := by
      simp only [parentBlossom_eq] at hpar; rw [hpe] at hpar; exact Option.some.inj hpar
    have hsq : s.surface.getD vq.1 vq.1 = c := by
      obtain ⟨vc, hvc⟩ := hcSurf
      have := (hlam.2.2 vc).2.2.2 vq (hvc.symm ▸ hqIn); rw [this, hvc]
    have hbi0 := blossomInternalSum_eq_zero_of_surface_ne hlam (u := vp) (v := vq)
      (by rw [hsp, hsq]; exact hpNeC)
    obtain ⟨_, htightEq⟩ := (isTightEdge_eq_true_iff inst s.y vp vq).mp htightPQ
    dsimp only; rw [hpe]; dsimp only [Option.getD_some]
    refine ⟨vp.isLt, vq.isLt, hsp ▸ (hlam.2.2 vp).2.1, hqIn, hadj,
      by rw [hbi0, sub_zero]; exact htightEq, fun h ↦ by omega⟩

/-- Symmetry of `blossomInternalSum` in its two vertex arguments. -/
private theorem blossomInternalSum_symm (n : ℕ) (bl : List (Option BlossomRec)) (u v : Fin n) :
    blossomInternalSum n bl u v = blossomInternalSum n bl v u := by
  simp only [blossomInternalSum_eq]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  cases bl.getD j.1 none with
  | none => rfl
  | some r => simp only [and_comm]

/-- Bridge tightness and odd-index matching property for step `t` of a shrink cycle. -/
abbrev ShrinkBridgeProp (inst : MinWeightPMInst) (s : BlossomState)
    (cycle : List ℕ) (bridges : List (ℕ × ℕ)) (t : ℕ) : Prop :=
  let n := inst.cost.length
  let e := bridges.getD t (0, 0)
  let c1 := cycle.getD t 0
  let c2 := cycle.getD ((t + 1) % cycle.length) 0
  ∃ (hu : e.1 < n) (hv : e.2 < n),
    (⟨e.1, hu⟩ : Fin n) ∈ blossomVertSet n s.blossoms c1 ∧
    (⟨e.2, hv⟩ : Fin n) ∈ blossomVertSet n s.blossoms c2 ∧
    (pmGraph inst).Adj ⟨e.1, hu⟩ ⟨e.2, hv⟩ ∧
    s.y.getD e.1 0 + s.y.getD e.2 0 -
      blossomInternalSum n s.blossoms ⟨e.1, hu⟩ ⟨e.2, hv⟩ =
      (2 * pmEdgeWeight inst s(⟨e.1, hu⟩, ⟨e.2, hv⟩) : ℤ) ∧
    (t % 2 = 1 → e.1 = blossomBase n s.blossoms c1 ∧ e.2 = blossomBase n s.blossoms c2 ∧
      s.mate.getD e.1 none = some e.2)

/-- Bridge tightness property specialized to the cycle and bridge lists built from `pathU`, `pathV`.
-/
abbrev ShrinkBridgePathsProp (inst : MinWeightPMInst) (s : BlossomState)
    (u v : Fin inst.cost.length) (pathU pathV : List ℕ) (l t : ℕ) : Prop :=
  let downU := pathU.drop (l - 1)
  let downV := pathV.drop l
  let cycle := downU ++ downV.reverse
  let bridgesU := (downU.drop 1).map fun c ↦ (s.parentEdge.getD c none).getD (0, 0)
  let bridgesV := downV.reverse.map fun c ↦
    let e := (s.parentEdge.getD c none).getD (0, 0); (e.2, e.1)
  ShrinkBridgeProp inst s cycle (bridgesU ++ [(u.1, v.1)] ++ bridgesV) t

private abbrev shrinkBridgesU (s : BlossomState) (downU : List ℕ) : List (ℕ × ℕ) :=
  (downU.drop 1).map fun c ↦ (s.parentEdge.getD c none).getD (0, 0)

private abbrev shrinkBridgesV (s : BlossomState) (downV : List ℕ) : List (ℕ × ℕ) :=
  downV.reverse.map fun c ↦ let e := (s.parentEdge.getD c none).getD (0, 0); (e.2, e.1)

private theorem shrink_cycle_bridge_lengths (s : BlossomState) (downU downV : List ℕ) :
    (downU ++ downV.reverse).length = downU.length + downV.length ∧
    (shrinkBridgesU s downU).length = downU.length - 1 ∧
    (shrinkBridgesV s downV).length = downV.length := by
  simp only [shrinkBridgesU, shrinkBridgesV, List.length_append, List.length_reverse,
    List.length_map, List.length_drop, and_self]

/-- Stage 1b (`bridgesU` branch): bridge tightness and odd-index matching on the `pathU` side. -/
private theorem doShrink_cycle_bridges_u {inst : MinWeightPMInst} {s : BlossomState}
    {u v : Fin inst.cost.length} (hrun : BlossomRunningInv inst s) {depth : ℕ → ℕ}
    (hdepth : ForestDepthSpec inst s depth) {pathU pathV : List ℕ} {l t : ℕ}
    (hlPos : 1 ≤ l) (hlOdd : l % 2 = 1) (_hlLe : l ≤ min pathU.length pathV.length)
    (hndU : pathU.Nodup)
    (hallU : ∀ i (hi : i < pathU.length),
      IsSurfaceBlossom inst.cost.length s (pathU[i]'hi) ∧ depth (pathU[i]'hi) = i ∧
      s.root.getD (pathU[i]'hi) (pathU[i]'hi) =
        s.root.getD (s.surface.getD u.1 u.1) (s.surface.getD u.1 u.1) ∧
      s.label.getD (pathU[i]'hi) 0 = if i % 2 = 0 then 1 else 2)
    (hconU : ∀ i (hi : i + 1 < pathU.length),
      parentBlossom s (pathU[i + 1]'hi) = some (pathU[i]'(by omega)))
    (ht1 : t < (pathU.drop (l - 1)).length - 1) :
    ShrinkBridgePathsProp inst s u v pathU pathV l t := by
  let n := inst.cost.length
  let downU := pathU.drop (l - 1)
  have hdownULen : downU.length = pathU.length - (l - 1) := List.length_drop
  have hdownUDef : (List.drop (l - 1) pathU).length = downU.length := rfl
  let downV := pathV.drop l
  let cycle := downU ++ downV.reverse
  let bridgesU := shrinkBridgesU s downU
  let bridgesV := shrinkBridgesV s downV
  obtain ⟨(hcycLen : cycle.length = downU.length + downV.length),
    (hbrULen : bridgesU.length = downU.length - 1),
    (hbrVLen : bridgesV.length = downV.length)⟩ := shrink_cycle_bridge_lengths s downU downV
  let cycleBridges := bridgesU ++ [(u.1, v.1)] ++ bridgesV
  have hc1Eq : cycle.getD t 0 = pathU[l - 1 + t]'(by omega) := by
    rw [show cycle = downU ++ downV.reverse from rfl,
      List.getD_eq_getElem _ _ (by rw [List.length_append, List.length_reverse]; omega),
      List.getElem_append_left (by omega)]
    simp only [downU, List.getElem_drop]
  have hc2Eq : cycle.getD ((t + 1) % cycle.length) 0 = pathU[l + t]'(by omega) := by
    rw [Nat.mod_eq_of_lt (by omega), show cycle = downU ++ downV.reverse from rfl,
      List.getD_eq_getElem _ _ (by rw [List.length_append, List.length_reverse]; omega),
      List.getElem_append_left (by omega)]
    simp only [downU, List.getElem_drop]; exact list_getElem_congr pathU _ _ (by omega)
  have heEq : cycleBridges.getD t (0, 0) =
      (s.parentEdge.getD (pathU[l + t]'(by omega)) none).getD (0, 0) := by
    rw [show cycleBridges = bridgesU ++ [(u.1, v.1)] ++ bridgesV from rfl,
      List.getD_eq_getElem _ _ (by
        simp only [List.length_append, List.length_singleton, hbrULen, hbrVLen]; omega),
      List.getElem_append_left (by
        simp only [List.length_append, List.length_singleton, hbrULen]; omega),
      List.getElem_append_left (by omega)]
    simp only [bridgesU, List.getElem_map, List.getElem_drop, downU]
    have hidx : l - 1 + (1 + t) = l + t := by omega
    simp only [hidx]
  have hparStep : parentBlossom s (pathU[l + t]'(by omega)) =
      some (pathU[l - 1 + t]'(by omega)) := by
    simpa only [show l - 1 + t + 1 = l + t by omega] using hconU (l - 1 + t) (by omega)
  have hc1NeC2 : pathU[l - 1 + t]'(by omega) ≠ pathU[l + t]'(by omega) := by
    intro heq
    have := congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hndU)
      (a₁ := ⟨l - 1 + t, by omega⟩) (a₂ := ⟨l + t, by omega⟩) heq)
    dsimp only at this; omega
  have hlc : (s.label.getD (pathU[l + t]'(by omega)) 0 = 1 ∧
      s.label.getD (pathU[l - 1 + t]'(by omega)) 0 = 2) ∨
      s.label.getD (pathU[l + t]'(by omega)) 0 = 2 := by
    have h2 := (hallU (l + t) (by omega)).2.2.2
    have h1 := (hallU (l - 1 + t) (by omega)).2.2.2
    by_cases htOdd : t % 2 = 1
    · left
      simp only [show (l + t) % 2 = 0 by omega, show (l - 1 + t) % 2 ≠ 0 by omega,
        ↓reduceIte] at h2 h1
      exact ⟨h2, h1⟩
    · right
      simp only [show (l + t) % 2 ≠ 0 by omega, ↓reduceIte] at h2; exact h2
  obtain ⟨hu, hv, h1, h2, hadj, htigh, hspec⟩ :=
    tree_parentEdge_spec hrun hdepth (hallU (l - 1 + t) (by omega)).1
      (hallU (l + t) (by omega)).1 hc1NeC2 hparStep
      (by rw [(hallU (l + t) (by omega)).2.1]; omega) hlc
  change ∃ (hu : (cycleBridges.getD t (0, 0)).1 < n) (hv : (cycleBridges.getD t (0, 0)).2 < n), _
  rw [hc1Eq, hc2Eq, heEq]
  refine ⟨hu, hv, h1, h2, hadj, htigh, fun htOdd ↦ ?_⟩
  have hl2 : s.label.getD (pathU[l + t]'(by omega)) 0 = 1 := by
    have h := (hallU (l + t) (by omega)).2.2.2
    simp only [show (l + t) % 2 = 0 by omega, ↓reduceIte] at h; exact h
  obtain ⟨hb1, hb2, hm1, _⟩ := hspec hl2
  exact ⟨hb1, hb2, hm1⟩

/-- Stage 1b (cross-edge `(u, v)` branch): bridge tightness at `t = downU.length - 1`. -/
private theorem doShrink_cycle_bridges_uv {inst : MinWeightPMInst} {s : BlossomState}
    {u v : Fin inst.cost.length} (hrun : BlossomRunningInv inst s) {depth : ℕ → ℕ}
    (hneSurf : s.surface.getD u.1 u.1 ≠ s.surface.getD v.1 v.1)
    (htight : isTightEdge inst.cost s.y u.1 v.1 = true)
    {pathU pathV : List ℕ} {l t : ℕ}
    (hlPos : 1 ≤ l) (hlOdd : l % 2 = 1) (_hlLe : l ≤ min pathU.length pathV.length)
    (hlenU : pathU.length = depth (s.surface.getD u.1 u.1) + 1)
    (hlenV : pathV.length = depth (s.surface.getD v.1 v.1) + 1)
    (hduEven : depth (s.surface.getD u.1 u.1) % 2 = 0)
    (hlastU : pathU.getD (depth (s.surface.getD u.1 u.1)) 0 = s.surface.getD u.1 u.1)
    (hlastV : pathV.getD (depth (s.surface.getD v.1 v.1)) 0 = s.surface.getD v.1 v.1)
    (h0Eq : (pathU.drop (l - 1) ++ (pathV.drop l).reverse).getD 0 0 =
      pathU.getD (l - 1) (s.surface.getD u.1 u.1))
    (haEqV : pathU.getD (l - 1) (s.surface.getD u.1 u.1) = pathV[l - 1]'(by omega))
    (ht2 : t = (pathU.drop (l - 1)).length - 1) :
    ShrinkBridgePathsProp inst s u v pathU pathV l t := by
  let n := inst.cost.length
  obtain ⟨_, _, _, _, _, hlam, _, _⟩ := hrun
  let bu := s.surface.getD u.1 u.1
  let bv := s.surface.getD v.1 v.1
  let downU := pathU.drop (l - 1)
  let downV := pathV.drop l
  let cycle := downU ++ downV.reverse
  let bridgesU := shrinkBridgesU s downU
  let bridgesV := shrinkBridgesV s downV
  let cycleBridges := bridgesU ++ [(u.1, v.1)] ++ bridgesV
  obtain ⟨(hdownULen : downU.length = depth (s.surface.getD u.1 u.1) + 2 - l),
    (hdownVLen : downV.length = depth (s.surface.getD v.1 v.1) + 1 - l)⟩ :=
    shrink_drop_lengths hlPos hlenU hlenV
  have hdownUDef : (List.drop (l - 1) pathU).length = downU.length := rfl
  have hdownVDef : (List.drop l pathV).length = downV.length := rfl
  obtain ⟨(hcycLen : cycle.length = downU.length + downV.length),
    (hbrULen : bridgesU.length = downU.length - 1),
    (hbrVLen : bridgesV.length = downV.length)⟩ := shrink_cycle_bridge_lengths s downU downV
  have hc1Eq : cycle.getD t 0 = bu := by
    rw [show cycle = downU ++ downV.reverse from rfl,
      List.getD_eq_getElem _ _ (by rw [List.length_append, List.length_reverse]; omega),
      List.getElem_append_left (by omega)]
    simp only [downU, List.getElem_drop]
    have hidx : pathU[l - 1 + t]'(by omega) = pathU[depth (s.surface.getD u.1 u.1)]'(by omega) :=
      list_getElem_congr pathU _ _ (by omega)
    rw [hidx, ← List.getD_eq_getElem pathU 0 (by omega)]; exact hlastU
  have hc2Eq : cycle.getD ((t + 1) % cycle.length) 0 = bv := by
    by_cases hV0 : downV.length = 0
    · have hmod : (t + 1) % cycle.length = 0 := by
        rw [show t + 1 = cycle.length by omega, Nat.mod_self]
      rw [hmod, h0Eq, haEqV]
      have hdvEq : depth (s.surface.getD v.1 v.1) = l - 1 := by omega
      have h1 : pathV.getD (l - 1) 0 = bv := hdvEq ▸ hlastV
      rw [← List.getD_eq_getElem pathV 0 (by omega)]; exact h1
    · have hmod : (t + 1) % cycle.length = downU.length := by
        rw [show t + 1 = downU.length by omega, Nat.mod_eq_of_lt (by omega)]
      rw [hmod, show cycle = downU ++ downV.reverse from rfl,
        List.getD_eq_getElem _ _ (by rw [List.length_append, List.length_reverse]; omega),
        List.getElem_append_right (le_refl _)]
      simp only [Nat.sub_self, Nat.sub_zero, List.getElem_reverse, downV, List.getElem_drop]
      have hidx : pathV[l + ((List.drop l pathV).length - 1)]'(by omega) =
          pathV[depth (s.surface.getD v.1 v.1)]'(by omega) :=
        list_getElem_congr pathV _ _ (by omega)
      rw [hidx, ← List.getD_eq_getElem pathV 0 (by omega)]; exact hlastV
  have heEq : cycleBridges.getD t (0, 0) = (u.1, v.1) := by
    rw [show cycleBridges = bridgesU ++ [(u.1, v.1)] ++ bridgesV from rfl,
      List.getD_eq_getElem _ _ (by
        simp only [List.length_append, List.length_singleton, hbrULen, hbrVLen]; omega),
      List.getElem_append_left (by
        simp only [List.length_append, List.length_singleton, hbrULen]; omega),
      List.getElem_append_right (by omega)]
    simp only [show t - bridgesU.length = 0 by omega, List.getElem_cons_zero]
  obtain ⟨hadjUV, htightUVeq⟩ := (isTightEdge_eq_true_iff inst s.y u v).mp htight
  have hbi0 := blossomInternalSum_eq_zero_of_surface_ne hlam hneSurf
  change ∃ (hu : (cycleBridges.getD t (0, 0)).1 < n) (hv : (cycleBridges.getD t (0, 0)).2 < n), _
  rw [hc1Eq, hc2Eq, heEq]
  refine ⟨u.isLt, v.isLt, (hlam.2.2 u).2.1, (hlam.2.2 v).2.1, hadjUV,
    by rw [hbi0, sub_zero]; exact htightUVeq, fun h ↦ by omega⟩

/-- Stage 1b (`bridgesV` branch): bridge tightness and odd-index matching on the `pathV` side. -/
private theorem doShrink_cycle_bridges_v {inst : MinWeightPMInst} {s : BlossomState}
    {u v : Fin inst.cost.length} (hrun : BlossomRunningInv inst s) {depth : ℕ → ℕ}
    (hdepth : ForestDepthSpec inst s depth) {pathU pathV : List ℕ} {l t : ℕ}
    (hlPos : 1 ≤ l) (hlOdd : l % 2 = 1) (_hlLe : l ≤ min pathU.length pathV.length)
    (hlenU : pathU.length = depth (s.surface.getD u.1 u.1) + 1)
    (hlenV : pathV.length = depth (s.surface.getD v.1 v.1) + 1)
    (hduEven : depth (s.surface.getD u.1 u.1) % 2 = 0)
    (hdvEven : depth (s.surface.getD v.1 v.1) % 2 = 0)
    (h0Eq : (pathU.drop (l - 1) ++ (pathV.drop l).reverse).getD 0 0 =
      pathU.getD (l - 1) (s.surface.getD u.1 u.1))
    (haEqV : pathU.getD (l - 1) (s.surface.getD u.1 u.1) = pathV[l - 1]'(by omega))
    (hndV : pathV.Nodup)
    (hallV : ∀ i (hi : i < pathV.length),
      IsSurfaceBlossom inst.cost.length s (pathV[i]'hi) ∧ depth (pathV[i]'hi) = i ∧
      s.root.getD (pathV[i]'hi) (pathV[i]'hi) =
        s.root.getD (s.surface.getD v.1 v.1) (s.surface.getD v.1 v.1) ∧
      s.label.getD (pathV[i]'hi) 0 = if i % 2 = 0 then 1 else 2)
    (hconV : ∀ i (hi : i + 1 < pathV.length),
      parentBlossom s (pathV[i + 1]'hi) = some (pathV[i]'(by omega)))
    (ht : t < (pathU.drop (l - 1) ++ (pathV.drop l).reverse).length)
    (htGe : (pathU.drop (l - 1)).length ≤ t) :
    ShrinkBridgePathsProp inst s u v pathU pathV l t := by
  let n := inst.cost.length
  let bu := s.surface.getD u.1 u.1
  let bv := s.surface.getD v.1 v.1
  let downU := pathU.drop (l - 1)
  let downV := pathV.drop l
  let cycle := downU ++ downV.reverse
  let bridgesU := shrinkBridgesU s downU
  let bridgesV := shrinkBridgesV s downV
  let cycleBridges := bridgesU ++ [(u.1, v.1)] ++ bridgesV
  obtain ⟨(hdownULen : downU.length = depth (s.surface.getD u.1 u.1) + 2 - l),
    (hdownVLen : downV.length = depth (s.surface.getD v.1 v.1) + 1 - l)⟩ :=
    shrink_drop_lengths hlPos hlenU hlenV
  have hdownUDef : (List.drop (l - 1) pathU).length = downU.length := rfl
  have hdownVDef : (List.drop l pathV).length = downV.length := rfl
  obtain ⟨(hcycLen : cycle.length = downU.length + downV.length),
    (hbrULen : bridgesU.length = downU.length - 1),
    (hbrVLen : bridgesV.length = downV.length)⟩ := shrink_cycle_bridge_lengths s downU downV
  have htC : t < cycle.length := ht
  have htGe' : downU.length ≤ t := htGe
  let idx := t - downU.length
  let k := downV.length - 1 - idx
  have hidxDef : idx = t - downU.length := rfl
  have hkDef : k = downV.length - 1 - idx := rfl
  have hkBound : l + k < pathV.length := by omega
  have hc1Eq : cycle.getD t 0 = pathV[l + k]'hkBound := by
    rw [show cycle = downU ++ downV.reverse from rfl,
      List.getD_eq_getElem _ _ (by rw [List.length_append, List.length_reverse]; omega),
      List.getElem_append_right (by omega)]
    simp only [List.getElem_reverse, downV, List.getElem_drop]
    exact list_getElem_congr pathV _ _ (by omega)
  have hc2Eq : cycle.getD ((t + 1) % cycle.length) 0 = pathV[l + k - 1]'(by omega) := by
    by_cases hk0 : k = 0
    · have hmod : (t + 1) % cycle.length = 0 := by
        rw [show t + 1 = cycle.length by omega, Nat.mod_self]
      rw [hmod, h0Eq, haEqV]
      exact list_getElem_congr pathV _ _ (by omega)
    · have hmod : (t + 1) % cycle.length = t + 1 := Nat.mod_eq_of_lt (by omega)
      rw [hmod, show cycle = downU ++ downV.reverse from rfl,
        List.getD_eq_getElem _ _ (by rw [List.length_append, List.length_reverse]; omega),
        List.getElem_append_right (by omega)]
      simp only [List.getElem_reverse, downV, List.getElem_drop]
      exact list_getElem_congr pathV _ _ (by omega)
  have heEq : cycleBridges.getD t (0, 0) =
      let e := (s.parentEdge.getD (pathV[l + k]'hkBound) none).getD (0, 0); (e.2, e.1) := by
    rw [show cycleBridges = bridgesU ++ [(u.1, v.1)] ++ bridgesV from rfl,
      List.getD_eq_getElem _ _ (by
        simp only [List.length_append, List.length_singleton, hbrULen, hbrVLen]; omega),
      List.getElem_append_right (by
        simp only [List.length_append, List.length_singleton, hbrULen]; omega)]
    simp only [bridgesV, List.getElem_map, List.getElem_reverse, downV, List.getElem_drop,
      List.length_append, List.length_singleton]
    have hpe : pathV[l + ((List.drop l pathV).length - 1 - (t - (bridgesU.length + 1)))]'(by
        omega) = pathV[l + k]'hkBound :=
      list_getElem_congr pathV _ _ (by omega)
    rw [hpe]
  have hparStep : parentBlossom s (pathV[l + k]'hkBound) =
      some (pathV[l + k - 1]'(by omega)) := by
    simpa only [show l + k - 1 + 1 = l + k by omega] using hconV (l + k - 1) (by omega)
  have hc2NeC1 : pathV[l + k - 1]'(by omega) ≠ pathV[l + k]'hkBound := by
    intro heq
    have := congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hndV)
      (a₁ := ⟨l + k - 1, by omega⟩) (a₂ := ⟨l + k, hkBound⟩) heq)
    dsimp only at this; omega
  have hlc : (s.label.getD (pathV[l + k]'hkBound) 0 = 1 ∧
      s.label.getD (pathV[l + k - 1]'(by omega)) 0 = 2) ∨
      s.label.getD (pathV[l + k]'hkBound) 0 = 2 := by
    have h1 := (hallV (l + k) hkBound).2.2.2
    have h2 := (hallV (l + k - 1) (by omega)).2.2.2
    by_cases htOdd : t % 2 = 1
    · left
      simp only [show (l + k) % 2 = 0 by omega, show (l + k - 1) % 2 ≠ 0 by omega,
        ↓reduceIte] at h1 h2
      exact ⟨h1, h2⟩
    · right
      simp only [show (l + k) % 2 ≠ 0 by omega, ↓reduceIte] at h1; exact h1
  obtain ⟨hu, hv, h1, h2, hadj, htigh, hspec⟩ :=
    tree_parentEdge_spec hrun hdepth (hallV (l + k - 1) (by omega)).1
      (hallV (l + k) hkBound).1 hc2NeC1 hparStep
      (by rw [(hallV (l + k) hkBound).2.1]; omega) hlc
  change ∃ (hu : (cycleBridges.getD t (0, 0)).1 < n) (hv : (cycleBridges.getD t (0, 0)).2 < n), _
  rw [hc1Eq, hc2Eq, heEq]
  refine ⟨hv, hu, h2, h1, hadj.symm, ?_, fun htOdd ↦ ?_⟩
  · dsimp only
    rw [blossomInternalSum_symm inst.cost.length s.blossoms ⟨_, hv⟩ ⟨_, hu⟩, Sym2.eq_swap]
    linarith [htigh]
  · have hl1 : s.label.getD (pathV[l + k]'hkBound) 0 = 1 := by
      have h := (hallV (l + k) hkBound).2.2.2
      simp only [show (l + k) % 2 = 0 by omega, ↓reduceIte] at h; exact h
    obtain ⟨hb1, hb2, _, hm2⟩ := hspec hl1
    exact ⟨hb2, hb1, hm2⟩

/-- Stage 1b of `doShrink`: bridge tightness and odd-index matching along `shrinkBridges`. -/
theorem doShrink_cycle_bridges {inst : MinWeightPMInst} {s : BlossomState}
    {u v : Fin inst.cost.length} (hrun : BlossomRunningInv inst s) {depth : ℕ → ℕ}
    (hdepth : ForestDepthSpec inst s depth)
    (hlu : s.label.getD (s.surface.getD u.1 u.1) 0 = 1)
    (hlv : s.label.getD (s.surface.getD v.1 v.1) 0 = 1)
    (hneSurf : s.surface.getD u.1 u.1 ≠ s.surface.getD v.1 v.1)
    (hsameRoot : s.root.getD (s.surface.getD u.1 u.1) (s.surface.getD u.1 u.1) =
      s.root.getD (s.surface.getD v.1 v.1) (s.surface.getD v.1 v.1))
    (htight : isTightEdge inst.cost s.y u.1 v.1 = true)
    (t : ℕ) (ht : t < (shrinkCycle inst.cost.length s u.1 v.1).length) :
    ShrinkBridgeProp inst s (shrinkCycle inst.cost.length s u.1 v.1)
      (shrinkBridges inst.cost.length s u.1 v.1) t := by
  have hrunOrig : BlossomRunningInv inst s := hrun
  obtain ⟨hlPos0, hlOdd0, hlLe0, _, _, _, _, _, _, _, _, _, _, h0Eq0, _, _, _, _, _⟩ :=
    doShrink_cycle_core hrunOrig hdepth hlu hlv hneSurf hsameRoot
  obtain ⟨_, hlenU0, _, hlastU, hndU, hallU0, hconU0⟩ :=
    pathFromRoot_spec hdepth ⟨u, rfl⟩ (Or.inl hlu)
  obtain ⟨_, hlenV0, _, hlastV, hndV, hallV0, hconV0⟩ :=
    pathFromRoot_spec hdepth ⟨v, rfl⟩ (Or.inl hlv)
  dsimp only [shrinkLca, shrinkCycle, shrinkBridges] at ht hlPos0 hlOdd0 hlLe0 h0Eq0 ⊢
  generalize pathFromRoot inst.cost.length s (s.surface.getD u.1 u.1) = pathU at *
  generalize pathFromRoot inst.cost.length s (s.surface.getD v.1 v.1) = pathV at *
  obtain ⟨_, hlAgree, _⟩ := commonPrefixLen_spec pathU pathV
  generalize commonPrefixLen pathU pathV = l at *
  have hduEven : depth (s.surface.getD u.1 u.1) % 2 = 0 := by
    have h := (hallU0 (depth (s.surface.getD u.1 u.1)) (by omega)).2.2.2
    have hget : pathU[depth (s.surface.getD u.1 u.1)]'(by omega) = s.surface.getD u.1 u.1 := by
      rw [← List.getD_eq_getElem pathU 0 (by omega)]; exact hlastU
    rw [hget, hlu] at h; split_ifs at h with he <;> omega
  have hdvEven : depth (s.surface.getD v.1 v.1) % 2 = 0 := by
    have h := (hallV0 (depth (s.surface.getD v.1 v.1)) (by omega)).2.2.2
    have hget : pathV[depth (s.surface.getD v.1 v.1)]'(by omega) = s.surface.getD v.1 v.1 := by
      rw [← List.getD_eq_getElem pathV 0 (by omega)]; exact hlastV
    rw [hget, hlv] at h; split_ifs at h with he <;> omega
  have haEqV : pathU.getD (l - 1) (s.surface.getD u.1 u.1) = pathV[l - 1]'(by omega) := by
    rw [List.getD_eq_getElem pathU _ (by omega), ← List.getD_eq_getElem pathU 0 (by omega),
      hlAgree (l - 1) (by omega), List.getD_eq_getElem pathV 0 (by omega)]
  by_cases htV : (pathU.drop (l - 1)).length ≤ t
  · exact doShrink_cycle_bridges_v hrunOrig hdepth hlPos0 hlOdd0 hlLe0 hlenU0 hlenV0
      hduEven hdvEven h0Eq0 haEqV hndV hallV0 hconV0 ht htV
  · by_cases ht1 : t < (pathU.drop (l - 1)).length - 1
    · exact doShrink_cycle_bridges_u hrunOrig hdepth hlPos0 hlOdd0 hlLe0 hndU hallU0 hconU0 ht1
    · exact doShrink_cycle_bridges_uv hrunOrig hneSurf htight hlPos0 hlOdd0 hlLe0 hlenU0 hlenV0
        hduEven hlastU hlastV h0Eq0 haEqV (by omega)

end Papers.arxiv_2002_10627
