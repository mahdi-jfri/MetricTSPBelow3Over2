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

public import Papers.arxiv_2002_10627.Blossom.ShrinkCycle

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Nodup
import Mathlib.Tactic.Linarith

/-!
# Preservation and Potential Decrease for `doShrink`

This module proves that `doShrink` on a tight inter-surface Outer–Outer edge `(u, v)` in the
same alternating tree preserves `BlossomRunningInv`, preserves `exposedCard`, and strictly
decreases `phasePhi`.
-/

public section

namespace Papers.arxiv_2002_10627

/-- Stage 2 of `doShrink`: `BlossomLengths`, `BlossomRecValid`, `LaminarSurface`, `DualParityInv`,
and accessor lemmas for the contracted state `doShrink n s u v`. -/
theorem doShrink_rec_laminar_dual {inst : MinWeightPMInst} {s : BlossomState}
    {u v : Fin inst.cost.length} (hrun : BlossomRunningInv inst s) {depth : ℕ → ℕ}
    (hdepth : ForestDepthSpec inst s depth)
    (hlu : s.label.getD (s.surface.getD u.1 u.1) 0 = 1)
    (hlv : s.label.getD (s.surface.getD v.1 v.1) 0 = 1)
    (hneSurf : s.surface.getD u.1 u.1 ≠ s.surface.getD v.1 v.1)
    (hsameRoot : s.root.getD (s.surface.getD u.1 u.1) (s.surface.getD u.1 u.1) =
      s.root.getD (s.surface.getD v.1 v.1) (s.surface.getD v.1 v.1))
    (htight : isTightEdge inst.cost s.y u.1 v.1 = true) :
    let n := inst.cost.length
    let a := shrinkLca n s u.1 v.1
    let cycle := shrinkCycle n s u.1 v.1
    let slot := allocBlossomSlot n s.blossoms
    let newId := n + slot
    let recB := shrinkRec n s u.1 v.1
    let s' := doShrink n s u.1 v.1
    BlossomLengths n s' ∧
    s'.mate = s.mate ∧
    s'.y = s.y ∧
    slot < n ∧
    ¬ IsActiveBlossom n s.blossoms newId ∧
    newId ∉ cycle ∧
    (∀ k < n, s'.blossoms.getD k none =
      if k = slot then some recB else s.blossoms.getD k none) ∧
    (∀ c, c ≠ newId → blossomVertSet n s'.blossoms c = blossomVertSet n s.blossoms c) ∧
    (∀ c, c ≠ newId → blossomBase n s'.blossoms c = blossomBase n s.blossoms c) ∧
    blossomVertSet n s'.blossoms newId = blossomVertFinset n recB ∧
    (∀ x : Fin n, x ∈ blossomVertFinset n recB ↔ s.surface.getD x.1 x.1 ∈ cycle) ∧
    (∀ x : Fin n, x ∈ blossomVertFinset n recB ↔
      ∃ c ∈ cycle, x ∈ blossomVertSet n s.blossoms c) ∧
    (∀ w : Fin n, w ∈ blossomVertFinset n recB →
      s.mate.getD (blossomBase n s.blossoms a) none ≠ some w.1) ∧
    (∀ x : Fin n, s'.surface.getD x.1 x.1 =
      if s.surface.getD x.1 x.1 ∈ cycle then newId else s.surface.getD x.1 x.1) ∧
    (∀ c, IsSurfaceBlossom n s' c ↔ c = newId ∨ (c ∉ cycle ∧ IsSurfaceBlossom n s c)) ∧
    (∀ c < 2 * n, s'.label.getD c 0 =
      if c = newId then 1 else if c ∈ cycle then 0 else s.label.getD c 0) ∧
    (∀ c < 2 * n, s'.parentEdge.getD c none =
      if c = newId then s.parentEdge.getD a none else s.parentEdge.getD c none) ∧
    (∀ c < 2 * n, s'.root.getD c c =
      if s.root.getD a a = a then
        if s.root.getD c c = a ∨ c = newId then newId else s.root.getD c c
      else if c = newId then s.root.getD a a else s.root.getD c c) ∧
    (∀ k : Fin n, ∀ r' : BlossomRec, s'.blossoms.getD k.1 none = some r' →
      BlossomRecValid inst s'.mate s'.y s'.blossoms (n + k.1) r') ∧
    LaminarSurface n s' ∧
    DualParityInv inst s' := by
  classical
  let n := inst.cost.length
  have hrunOrig : BlossomRunningInv inst s := hrun
  obtain ⟨_, hlen, hmValid, _, hrec, hlam,
    ⟨hdual, htightM, hsamePar, ⟨pPar, hpar⟩⟩, _⟩ := hrun
  let a := shrinkLca n s u.1 v.1
  let cycle := shrinkCycle n s u.1 v.1
  let slot := allocBlossomSlot n s.blossoms
  let newId := n + slot
  let base := blossomBase n s.blossoms a
  let recB := shrinkRec n s u.1 v.1
  let s' := doShrink n s u.1 v.1
  have hs'Def : s' =
      let verts := (List.range n).map fun x ↦ natMem cycle (s.surface.getD x x)
      let bl' := listSet s.blossoms slot (some recB)
      let surface' := (List.range n).map fun x ↦
        if verts.getD x false then newId else s.surface.getD x x
      let label' := (List.range (2 * n)).map fun b ↦
        if b = newId then 1 else if natMem cycle b then 0 else s.label.getD b 0
      let parentEdge' := listSet s.parentEdge newId (s.parentEdge.getD a none)
      let rootA := s.root.getD a a
      let root' :=
        if rootA = a then
          (List.range (2 * n)).map fun b ↦
            if s.root.getD b b = a || b = newId then newId else s.root.getD b b
        else listSet s.root newId rootA
      { s with
        blossoms := bl', surface := surface', label := label',
        parentEdge := parentEdge', root := root' } := rfl
  have hs'Mate : s'.mate = s.mate := rfl
  have hs'Y : s'.y = s.y := rfl
  obtain ⟨_, _, _, haSurf, _, _, haLbl, _, _, hcycOdd, hcycGe3, hbrLen, hcycNodup, h0Eq,
    haMemCyc, hbuMemCyc, hbvMemCyc, hcycProps, _, _, _, hcycDisj⟩ :=
    doShrink_cycle_basic hrunOrig hdepth hlu hlv hneSurf hsameRoot
  have hcycBridgesSpec :=
    doShrink_cycle_bridges hrunOrig hdepth hlu hlv hneSurf hsameRoot htight
  -- 1. Slot allocation, `bl'`, `verts`, `blossomInternalSum`, and `surface'` properties:
  obtain ⟨hslotLt0, hslotNone⟩ := allocBlossomSlot_spec hrunOrig
  have hslotLt : slot < n := hslotLt0
  have hnewIdGe : n ≤ newId := Nat.le_add_right n slot
  have hnewIdLt : newId < 2 * n := by omega
  have hnewIdNotActS : ¬ IsActiveBlossom n s.blossoms newId := by
    rintro (hlt | ⟨_, _, hsome⟩)
    · omega
    · have hsub : newId - n = slot := by omega
      rw [hsub, hslotNone] at hsome; cases hsome
  have hnewIdNotCyc : newId ∉ cycle := fun h ↦
    hnewIdNotActS (isActiveBlossom_of_surface hlam (hcycProps newId h).1)
  have hbl'Get : ∀ k < n, s'.blossoms.getD k none =
      if k = slot then some recB else s.blossoms.getD k none := fun k hk ↦ by
    rw [hs'Def]; dsimp only
    exact listSet_getD _ _ _ _ _ (hlen.2.2.1.symm ▸ hk)
  have hbl'Verts : ∀ c x, c ≠ newId →
      blossomVerts n s'.blossoms c x = blossomVerts n s.blossoms c x := by
    intro c x hne
    simp only [blossomVerts_eq]
    split_ifs with hlt
    · rfl
    · by_cases hcn : c - n < n
      · rw [hbl'Get (c - n) hcn, ite_eq_right_of_eq_false _ _ (eq_false (by omega))]
      · have h1 : s'.blossoms.getD (c - n) none = none :=
          List.getD_eq_default _ _ (by
            rw [hs'Def]; dsimp only; rw [listSet_length, hlen.2.2.1]; omega)
        have h2 : s.blossoms.getD (c - n) none = none :=
          List.getD_eq_default _ _ (by rw [hlen.2.2.1]; omega)
        rw [h1, h2]
  have hbl'VertSet : ∀ c, c ≠ newId →
      blossomVertSet n s'.blossoms c = blossomVertSet n s.blossoms c :=
    fun c hne ↦ by ext x; simp [blossomVertSet_eq, hbl'Verts c x.1 hne]
  have hbl'Base : ∀ c, c ≠ newId →
      blossomBase n s'.blossoms c = blossomBase n s.blossoms c := by
    intro c hne
    simp only [blossomBase_eq]
    split_ifs with hlt
    · rfl
    · by_cases hcn : c - n < n
      · rw [hbl'Get (c - n) hcn, ite_eq_right_of_eq_false _ _ (eq_false (by omega))]
      · have h1 : s'.blossoms.getD (c - n) none = none :=
          List.getD_eq_default _ _ (by
            rw [hs'Def]; dsimp only; rw [listSet_length, hlen.2.2.1]; omega)
        have h2 : s.blossoms.getD (c - n) none = none :=
          List.getD_eq_default _ _ (by rw [hlen.2.2.1]; omega)
        rw [h1, h2]
  have hact'Iff : ∀ c, IsActiveBlossom n s'.blossoms c ↔
      c = newId ∨ IsActiveBlossom n s.blossoms c := by
    intro c
    simp only [isActiveBlossom_iff]
    by_cases hcn : c = newId
    · subst hcn
      simp only [true_or, iff_true]
      exact Or.inr ⟨hnewIdGe, hnewIdLt, by
        have hsub : newId - n = slot := by omega
        rw [hsub, hbl'Get slot hslotLt, ite_eq_left_of_eq_true _ _ (eq_true rfl)]; rfl⟩
    · simp only [hcn, false_or]
      refine or_congr_right (and_congr_right fun hge ↦ and_congr_right fun hlt2 ↦ ?_)
      rw [hbl'Get (c - n) (by omega), ite_eq_right_of_eq_false _ _ (eq_false (by omega))]
  have hbiEq : ∀ x y : Fin n,
      blossomInternalSum n s'.blossoms x y = blossomInternalSum n s.blossoms x y := by
    intro x y
    simp only [blossomInternalSum_eq]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hbl'Get k.1 k.isLt]
    by_cases hk : k.1 = slot
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hk), hk, hslotNone]
      dsimp only [recB, shrinkRec_eq]; split_ifs <;> rfl
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hk)]
  have hVrecMem : ∀ x : Fin n, x ∈ blossomVertFinset n recB ↔ s.surface.getD x.1 x.1 ∈ cycle := by
    intro x
    simp only [blossomVertFinset_eq, Finset.mem_filter, Finset.mem_univ, true_and]
    simp only [recB, shrinkRec_eq]
    rw [list_getD_range_map _ _ _ x.isLt, natMem_eq_true_iff]
  have hVnewEq : blossomVertSet n s'.blossoms newId = blossomVertFinset n recB :=
    blossomVertSet_of_some hnewIdGe (by
      have hsub : newId - n = slot := by omega
      rw [hsub, hbl'Get slot hslotLt, ite_eq_left_of_eq_true _ _ (eq_true rfl)])
  have hVpart : ∀ x : Fin n, x ∈ blossomVertFinset n recB ↔
      ∃ c ∈ cycle, x ∈ blossomVertSet n s.blossoms c := by
    intro x
    rw [hVrecMem]
    constructor
    · intro hxC; exact ⟨s.surface.getD x.1 x.1, hxC, (hlam.2.2 x).2.1⟩
    · rintro ⟨c, hcC, hxC⟩
      obtain ⟨v0, hv0⟩ := (hcycProps c hcC).1
      have hsx := (hlam.2.2 v0).2.2.2 x (hv0.symm ▸ hxC)
      rw [hsx, hv0]; exact hcC
  have huV : u ∈ blossomVertFinset n recB := (hVrecMem u).mpr hbuMemCyc
  have hvV : v ∈ blossomVertFinset n recB := (hVrecMem v).mpr hbvMemCyc
  have hsurf'Get : ∀ x : Fin n, s'.surface.getD x.1 x.1 =
      if s.surface.getD x.1 x.1 ∈ cycle then newId else s.surface.getD x.1 x.1 := by
    intro x
    rw [hs'Def]; dsimp only
    rw [list_getD_range_map _ _ _ x.isLt, list_getD_range_map _ _ _ x.isLt]
    by_cases hm : s.surface.getD x.1 x.1 ∈ cycle
    · rw [ite_eq_left_of_eq_true _ _ (eq_true ((natMem_eq_true_iff _ _).mpr hm)),
        ite_eq_left_of_eq_true _ _ (eq_true hm)]
    · have hnm : natMem cycle (s.surface.getD x.1 x.1) = false := by
        cases h : natMem cycle (s.surface.getD x.1 x.1)
        · rfl
        · exact absurd ((natMem_eq_true_iff _ _).mp h) hm
      rw [ite_eq_right_of_eq_false _ _ (eq_false (by rw [hnm]; decide)),
        ite_eq_right_of_eq_false _ _ (eq_false hm)]
  have hsurf'Iff : ∀ c, IsSurfaceBlossom n s' c ↔
      c = newId ∨ (c ∉ cycle ∧ IsSurfaceBlossom n s c) := by
    intro c
    constructor
    · rintro ⟨x, hx⟩
      rw [hsurf'Get x] at hx
      by_cases hm : s.surface.getD x.1 x.1 ∈ cycle
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hm)] at hx
        exact Or.inl hx.symm
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hm)] at hx
        exact Or.inr ⟨hx ▸ hm, ⟨x, hx⟩⟩
    · rintro (rfl | ⟨hnotC, ⟨x, hx⟩⟩)
      · exact ⟨u, by rw [hsurf'Get u, ite_eq_left_of_eq_true _ _ (eq_true hbuMemCyc)]⟩
      · exact ⟨x, by
          rw [hsurf'Get x, ite_eq_right_of_eq_false _ _ (eq_false (hx.symm ▸ hnotC)), hx]⟩
  have hVcardEq : (blossomVertFinset n recB).card =
      ∑ c ∈ cycle.toFinset, (blossomVertSet n s.blossoms c).card := by
    have hbiU : blossomVertFinset n recB =
        cycle.toFinset.biUnion fun c ↦ blossomVertSet n s.blossoms c := by
      ext x; simp only [hVpart, Finset.mem_biUnion, List.mem_toFinset]
    rw [hbiU, Finset.card_biUnion]
    intro c1 hc1 c2 hc2 hne
    obtain ⟨i1, hi1, rfl⟩ := List.getElem_of_mem (List.mem_toFinset.mp hc1)
    obtain ⟨i2, hi2, rfl⟩ := List.getElem_of_mem (List.mem_toFinset.mp hc2)
    exact hcycDisj i1 hi1 i2 hi2 (fun h ↦ hne (by subst h; rfl))
  have hVoddGe : Odd (blossomVertFinset n recB).card ∧ 3 ≤ (blossomVertFinset n recB).card := by
    rw [hVcardEq]
    refine sum_odd_ge_three cycle.toFinset (fun c ↦ (blossomVertSet n s.blossoms c).card)
      (by rw [List.toFinset_card_of_nodup hcycNodup]; exact hcycOdd)
      (by rw [List.toFinset_card_of_nodup hcycNodup]; exact hcycGe3) ?_ ?_
    · intro c hc
      rcases isActiveBlossom_of_surface hlam (hcycProps c (List.mem_toFinset.mp hc)).1 with
        hlt | ⟨hge, _, hsome⟩
      · rw [blossomVertSet_singleton hlt]; exact ⟨0, by simp⟩
      · obtain ⟨rc, hrc⟩ := Option.isSome_iff_exists.mp hsome
        rw [blossomVertSet_of_some hge hrc]
        exact (hrec ⟨c - n, by omega⟩ rc hrc).2.2.2.1
    · intro c hc
      obtain ⟨x, hx⟩ := (hcycProps c (List.mem_toFinset.mp hc)).1
      exact Finset.card_pos.mpr ⟨x, hx ▸ (hlam.2.2 x).2.1⟩
  -- 2. `BlossomRecValid` for `recB` and all existing `k ≠ slot`:
  obtain ⟨haBaseLt, haBaseIn, haBaseOut⟩ := (hdepth a haSurf).1
  have hbaseAOutV : ∀ w : Fin n, w ∈ blossomVertFinset n recB →
      s.mate.getD base none ≠ some w.1 := by
    intro w hw hmw
    by_cases hwa : s.surface.getD w.1 w.1 = a
    · exact haBaseOut w (hwa ▸ (hlam.2.2 w).2.1) hmw
    · obtain ⟨m, hm, _, _, _, _, hdA, _⟩ :=
        (hdepth a haSurf).2.2.2.1 haLbl (by rw [hmw]; rfl)
      rw [hmw] at hm
      have hwm : w = m := Fin.ext (Option.some.inj hm)
      have hswCyc : s.surface.getD w.1 w.1 ∈ cycle := (hVrecMem w).mp hw
      have hdW := (hcycProps _ hswCyc).2.1
      rw [hwm] at hdW; dsimp only [a, n] at hdA hdW; omega
  have hrecSubEq : recB.sub = cycle := rfl
  have hrecBrEq : recB.bridge = shrinkBridges n s u.1 v.1 := rfl
  have hrecBValid : BlossomRecValid inst s'.mate s'.y s'.blossoms newId recB := by
    rw [hs'Mate, hs'Y]
    refine ⟨le_refl 0, ⟨0, rfl⟩, by simp [recB, shrinkRec_eq, n], hVoddGe.1, hVoddGe.2,
      hcycGe3, hcycOdd, hcycNodup, hbrLen, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hnewIdNotCyc⟩
    · intro c hc
      have hcNe : c ≠ newId := fun h ↦ hnewIdNotCyc (h ▸ hc)
      refine ⟨(hact'Iff c).mpr (Or.inr (isActiveBlossom_of_surface hlam (hcycProps c hc).1)), ?_⟩
      rw [hbl'VertSet c hcNe, Finset.ssubset_iff_subset_ne]
      refine ⟨fun x hx ↦ (hVpart x).mpr ⟨c, hc, hx⟩, fun heq ↦ ?_⟩
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc
      have hiC : i < cycle.length := hi
      let j := (i + 1) % cycle.length
      have hj : j < cycle.length := Nat.mod_lt _ (by omega)
      have hij : i ≠ j := by
        by_cases hl : i + 1 < cycle.length
        · have : j = i + 1 := Nat.mod_eq_of_lt hl; omega
        · have : j = 0 := by
            dsimp only [j]; rw [show i + 1 = cycle.length by omega, Nat.mod_self]
          have hgeC : 3 ≤ cycle.length := hcycGe3
          omega
      obtain ⟨y, hy⟩ := (hcycProps _ (List.getElem_mem hj)).1
      have hyJ : y ∈ blossomVertSet n s.blossoms (cycle[j]'hj) := hy ▸ (hlam.2.2 y).2.1
      have hyV : y ∈ blossomVertFinset n recB :=
        (hVpart y).mpr ⟨cycle[j]'hj, List.getElem_mem hj, hyJ⟩
      have hyI : y ∈ blossomVertSet n s.blossoms (cycle[i]'hiC) := heq ▸ hyV
      exact Finset.disjoint_left.mp (hcycDisj i hiC j hj hij) hyI hyJ
    · intro i hi j hj hij
      have hiC : i < cycle.length := hi
      have hjC : j < cycle.length := hj
      change Disjoint (blossomVertSet n s'.blossoms (cycle[i]'hiC))
        (blossomVertSet n s'.blossoms (cycle[j]'hjC))
      rw [hbl'VertSet _ (fun h ↦ hnewIdNotCyc (h ▸ List.getElem_mem hiC)),
        hbl'VertSet _ (fun h ↦ hnewIdNotCyc (h ▸ List.getElem_mem hjC))]
      exact hcycDisj i hiC j hjC hij
    · intro x
      rw [hVpart x]
      exact exists_congr fun c ↦ and_congr_right fun hc ↦
        by rw [hbl'VertSet c (fun h ↦ hnewIdNotCyc (h ▸ hc))]
    · intro d hd hss
      rw [hact'Iff] at hd
      have hdNe : d ≠ newId := by
        intro hEq; subst hEq; rw [hVnewEq] at hss; exact hss.2 Finset.Subset.rfl
      have hdActS : IsActiveBlossom n s.blossoms d := hd.resolve_left hdNe
      rw [hbl'VertSet d hdNe] at hss
      have hdNonempty : (blossomVertSet n s.blossoms d).Nonempty := by
        rcases hdActS with hlt | ⟨hge, hlt2, hsome⟩
        · exact ⟨⟨d, hlt⟩, (mem_blossomVertSet_of_lt hlt ⟨d, hlt⟩).mpr rfl⟩
        · obtain ⟨rd, hrd⟩ := Option.isSome_iff_exists.mp hsome
          rw [blossomVertSet_of_some hge hrd]
          exact Finset.card_pos.mp (by
            have := (hrec ⟨d - n, by dsimp only [n] at hge hlt2; omega⟩ rd hrd).2.2.2.2.1
            dsimp only [n]; omega)
      obtain ⟨x, hxD⟩ := hdNonempty
      have hxV : x ∈ blossomVertFinset n recB := hss.1 hxD
      have hsxCyc : s.surface.getD x.1 x.1 ∈ cycle := (hVrecMem x).mp hxV
      have hsxNe : s.surface.getD x.1 x.1 ≠ newId := fun h ↦ hnewIdNotCyc (h ▸ hsxCyc)
      refine ⟨s.surface.getD x.1 x.1, hsxCyc, ?_⟩
      rw [hbl'VertSet d hdNe, hbl'VertSet _ hsxNe]
      exact (hlam.2.2 x).2.2.1 d hdActS hxD
    · intro t ht
      have htC : t < cycle.length := ht
      dsimp only
      rw [hrecSubEq, hrecBrEq]
      obtain ⟨hu, hv, h1, h2, hadj, htigh, hoddT⟩ := hcycBridgesSpec t htC
      have hc1Mem : cycle.getD t 0 ∈ cycle := by
        rw [List.getD_eq_getElem _ _ htC]; exact List.getElem_mem htC
      have hmod := Nat.mod_lt (t + 1) (by omega : 0 < cycle.length)
      have hc2Mem : cycle.getD ((t + 1) % cycle.length) 0 ∈ cycle := by
        rw [List.getD_eq_getElem _ _ hmod]; exact List.getElem_mem hmod
      have hc1Ne : cycle.getD t 0 ≠ newId := fun h ↦ hnewIdNotCyc (h ▸ hc1Mem)
      have hc2Ne : cycle.getD ((t + 1) % cycle.length) 0 ≠ newId :=
        fun h ↦ hnewIdNotCyc (h ▸ hc2Mem)
      refine ⟨hu, hv, by rw [hbl'VertSet _ hc1Ne]; exact h1,
        by rw [hbl'VertSet _ hc2Ne]; exact h2, hadj, by rw [hbiEq]; exact htigh, fun ho ↦ ?_⟩
      rw [hbl'Base _ hc1Ne, hbl'Base _ hc2Ne]
      exact hoddT ho
    · have haNe : a ≠ newId := fun h ↦ hnewIdNotCyc (h ▸ haMemCyc)
      dsimp only [recB, shrinkRec_eq]; rw [h0Eq, hbl'Base a haNe]
    · exact ⟨haBaseLt, (hVpart _).mpr ⟨a, haMemCyc, haBaseIn⟩, hbaseAOutV⟩
    · intro x hxV hxNeBase
      obtain ⟨c, hcCyc, hxC⟩ := (hVpart x).mp hxV
      by_cases hxBaseC : x.1 = blossomBase n s.blossoms c
      · obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hcCyc
        have hidxPos : 0 < idx := by
          by_contra h0
          have hi0 : idx = 0 := by omega
          subst hi0
          have hc0 : cycle[0]'hidx = a := by
            rw [← List.getD_eq_getElem _ 0 hidx]; exact h0Eq
          rw [hc0] at hxBaseC; exact hxNeBase hxBaseC
        by_cases hidxOdd : idx % 2 = 1
        · obtain ⟨_, hv, _, h2, _, _, hoddB⟩ := hcycBridgesSpec idx hidx
          obtain ⟨he1, _, hmateE⟩ := hoddB hidxOdd
          rw [List.getD_eq_getElem _ _ hidx] at he1
          have hmod := Nat.mod_lt (idx + 1) (by omega : 0 < cycle.length)
          have hc2Mem : cycle.getD ((idx + 1) % cycle.length) 0 ∈ cycle := by
            rw [List.getD_eq_getElem _ _ hmod]; exact List.getElem_mem hmod
          exact ⟨⟨_, hv⟩, (hVpart _).mpr ⟨_, hc2Mem, h2⟩, by rw [hxBaseC, ← he1]; exact hmateE⟩
        · have hprevLt : idx - 1 < cycle.length := by omega
          have hprevOdd : (idx - 1) % 2 = 1 := by omega
          obtain ⟨hu, _, h1, _, _, _, hoddB⟩ := hcycBridgesSpec (idx - 1) hprevLt
          obtain ⟨_, he2, hmateE⟩ := hoddB hprevOdd
          have hmodEq : (idx - 1 + 1) % cycle.length = idx := by
            rw [Nat.sub_add_cancel (by omega), Nat.mod_eq_of_lt hidx]
          rw [hmodEq, List.getD_eq_getElem _ _ hidx] at he2
          obtain ⟨_, _, hsym⟩ := hmValid.2 ⟨_, hu⟩ _ hmateE
          have hc1Mem : cycle.getD (idx - 1) 0 ∈ cycle := by
            rw [List.getD_eq_getElem _ _ hprevLt]; exact List.getElem_mem hprevLt
          exact ⟨⟨_, hu⟩, (hVpart _).mpr ⟨_, hc1Mem, h1⟩, by rw [hxBaseC, ← he2]; exact hsym⟩
      · rcases isActiveBlossom_of_surface hlam (hcycProps c hcCyc).1 with hlt | ⟨hge, _, hsome⟩
        · have h1 := (mem_blossomVertSet_of_lt hlt x).mp hxC
          have h2 : blossomBase n s.blossoms c = c := by
            simp only [blossomBase_eq]; rw [ite_eq_left_of_eq_true _ _ (eq_true hlt)]
          omega
        · obtain ⟨rc, hrc⟩ := Option.isSome_iff_exists.mp hsome
          have hbaseEq : blossomBase n s.blossoms c = rc.base := by
            simp only [blossomBase_eq]; rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega)), hrc]
          have hVc := blossomVertSet_of_some hge hrc
          obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hinnerC, _⟩ :=
            hrec ⟨c - n, by omega⟩ rc hrc
          obtain ⟨w, hwC, hmw⟩ := hinnerC x (hVc ▸ hxC) (hbaseEq ▸ hxBaseC)
          exact ⟨w, (hVpart w).mpr ⟨c, hcCyc, hVc.symm ▸ hwC⟩, hmw⟩
  have hrec' : ∀ k : Fin n, ∀ r' : BlossomRec, s'.blossoms.getD k.1 none = some r' →
      BlossomRecValid inst s'.mate s'.y s'.blossoms (n + k.1) r' := by
    intro k r' hr'
    rw [hbl'Get k.1 k.isLt] at hr'
    by_cases hk : k.1 = slot
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hk)] at hr'
      injection hr' with hre; subst hre; rw [hk]; exact hrecBValid
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hk)] at hr'
      rw [hs'Mate, hs'Y]
      obtain ⟨hz0, hzeven, hvlen, hoddV, hgeV, hgeS, hoddS, hndS, hbrLen', hsubAct,
        hsubDisj, hpart', hmaxSub, hbridges', hbase0, hbaseP, hinnerP, hnotSelf⟩ := hrec k r' hr'
      have hsubNe : ∀ c ∈ r'.sub, c ≠ newId := fun c hc hEq ↦ hnewIdNotActS (hEq ▸ (hsubAct c hc).1)
      refine ⟨hz0, hzeven, hvlen, hoddV, hgeV, hgeS, hoddS, hndS, hbrLen', ?_, ?_, ?_, ?_,
        ?_, ?_, hbaseP, hinnerP, hnotSelf⟩
      · intro c hc
        have hcNe := hsubNe c hc
        obtain ⟨h1, h2⟩ := hsubAct c hc
        exact ⟨(hact'Iff c).mpr (Or.inr h1), by rw [hbl'VertSet c hcNe]; exact h2⟩
      · intro i hi j hj hij
        rw [hbl'VertSet _ (hsubNe _ (List.getElem_mem hi)),
          hbl'VertSet _ (hsubNe _ (List.getElem_mem hj))]
        exact hsubDisj i hi j hj hij
      · intro x
        rw [hpart' x]
        exact exists_congr fun c ↦ and_congr_right fun hc ↦ by rw [hbl'VertSet c (hsubNe c hc)]
      · intro d hd hss
        rw [hact'Iff] at hd
        have hdNe : d ≠ newId := by
          intro hEq; subst hEq
          rw [hVnewEq] at hss
          have hkSub : n + k.1 - n = k.1 := by omega
          have hactK : IsActiveBlossom n s.blossoms (n + k.1) :=
            Or.inr ⟨Nat.le_add_right n k.1, by omega, by rw [hkSub, hr']; rfl⟩
          have hVk := blossomVertSet_of_some (Nat.le_add_right n k.1) (by rw [hkSub]; exact hr')
          have hsubK := (hlam.2.2 u).2.2.1 (n + k.1) hactK (hVk.symm ▸ hss.1 huV)
          rw [hVk] at hsubK
          have hvBu : v ∈ blossomVertSet n s.blossoms (s.surface.getD u.1 u.1) := hsubK (hss.1 hvV)
          exact hneSurf ((hlam.2.2 u).2.2.2 v hvBu).symm
        have hdActS := hd.resolve_left hdNe
        rw [hbl'VertSet d hdNe] at hss
        obtain ⟨c, hc, hsub⟩ := hmaxSub d hdActS hss
        exact ⟨c, hc, by rw [hbl'VertSet d hdNe, hbl'VertSet c (hsubNe c hc)]; exact hsub⟩
      · intro t ht
        obtain ⟨hu, hv, h1, h2, hadj, htigh, hoddT⟩ := hbridges' t ht
        have hc1Mem : r'.sub.getD t 0 ∈ r'.sub := by
          rw [List.getD_eq_getElem _ _ ht]; exact List.getElem_mem ht
        have hmod := Nat.mod_lt (t + 1) (by omega : 0 < r'.sub.length)
        have hc2Mem : r'.sub.getD ((t + 1) % r'.sub.length) 0 ∈ r'.sub := by
          rw [List.getD_eq_getElem _ _ hmod]; exact List.getElem_mem hmod
        refine ⟨hu, hv, by rw [hbl'VertSet _ (hsubNe _ hc1Mem)]; exact h1,
          by rw [hbl'VertSet _ (hsubNe _ hc2Mem)]; exact h2, hadj,
          by rw [hbiEq]; exact htigh, fun ho ↦ ?_⟩
        rw [hbl'Base _ (hsubNe _ hc1Mem), hbl'Base _ (hsubNe _ hc2Mem)]
        exact hoddT ho
      · have h0Mem : r'.sub.getD 0 0 ∈ r'.sub := by
          rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem (by omega)
        rw [hbl'Base _ (hsubNe _ h0Mem)]; exact hbase0
  -- 3. Laminarity `LaminarSurface n s'`:
  have hlam' : LaminarSurface n s' := by
    have hdisjOrSubNew : ∀ b0, IsActiveBlossom n s.blossoms b0 →
        Disjoint (blossomVertSet n s.blossoms b0) (blossomVertFinset n recB) ∨
        blossomVertSet n s.blossoms b0 ⊆ blossomVertFinset n recB := by
      intro b0 hb0
      by_cases hmeet : ∃ x, x ∈ blossomVertSet n s.blossoms b0 ∧ x ∈ blossomVertFinset n recB
      · right
        obtain ⟨x, hx0, hxV⟩ := hmeet
        have hsxCyc := (hVrecMem x).mp hxV
        have hsubSx := (hlam.2.2 x).2.2.1 b0 hb0 hx0
        exact hsubSx.trans (fun y hy ↦ (hVpart y).mpr ⟨_, hsxCyc, hy⟩)
      · left; rw [Finset.disjoint_left]; intro x hx0 hxV; exact hmeet ⟨x, hx0, hxV⟩
    refine ⟨?_, ?_, ?_⟩
    · intro b1 b2 h1 h2
      rw [hact'Iff] at h1 h2
      by_cases hb1 : b1 = newId <;> by_cases hb2 : b2 = newId
      · subst hb1 hb2; exact Or.inr (Or.inl Finset.Subset.rfl)
      · subst hb1
        rw [hVnewEq, hbl'VertSet b2 hb2]
        rcases hdisjOrSubNew b2 (h2.resolve_left hb2) with hd | hs
        · exact Or.inl hd.symm
        · exact Or.inr (Or.inr hs)
      · subst hb2
        rw [hVnewEq, hbl'VertSet b1 hb1]
        rcases hdisjOrSubNew b1 (h1.resolve_left hb1) with hd | hs
        · exact Or.inl hd
        · exact Or.inr (Or.inl hs)
      · rw [hbl'VertSet b1 hb1, hbl'VertSet b2 hb2]
        exact hlam.1 b1 b2 (h1.resolve_left hb1) (h2.resolve_left hb2)
    · intro b1 b2 h1 h2 heq
      rw [hact'Iff] at h1 h2
      by_cases hb1 : b1 = newId <;> by_cases hb2 : b2 = newId
      · rw [hb1, hb2]
      · subst hb1; exfalso
        rw [hVnewEq, hbl'VertSet b2 hb2] at heq
        have hb2Act := h2.resolve_left hb2
        have hsubBu := (hlam.2.2 u).2.2.1 b2 hb2Act (heq ▸ huV)
        exact hneSurf ((hlam.2.2 u).2.2.2 v (hsubBu (heq ▸ hvV))).symm
      · subst hb2; exfalso
        rw [hVnewEq, hbl'VertSet b1 hb1] at heq
        have hb1Act := h1.resolve_left hb1
        have hsubBu := (hlam.2.2 u).2.2.1 b1 hb1Act (heq.symm ▸ huV)
        exact hneSurf ((hlam.2.2 u).2.2.2 v (hsubBu (heq.symm ▸ hvV))).symm
      · rw [hbl'VertSet b1 hb1, hbl'VertSet b2 hb2] at heq
        exact hlam.2.1 b1 b2 (h1.resolve_left hb1) (h2.resolve_left hb2) heq
    · intro x
      rw [hsurf'Get x]
      by_cases hxc : s.surface.getD x.1 x.1 ∈ cycle
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hxc)]
        refine ⟨(hact'Iff newId).mpr (Or.inl rfl), hVnewEq.symm ▸ (hVrecMem x).mpr hxc, ?_, ?_⟩
        · intro d hd hxD
          rw [hVnewEq]
          by_cases hdN : d = newId
          · subst hdN; rw [hVnewEq]
          · rw [hbl'VertSet d hdN] at hxD ⊢
            have hdAct := ((hact'Iff d).mp hd).resolve_left hdN
            exact ((hlam.2.2 x).2.2.1 d hdAct hxD).trans (fun y hy ↦ (hVpart y).mpr ⟨_, hxc, hy⟩)
        · intro w hw
          rw [hVnewEq, hVrecMem] at hw
          rw [hsurf'Get w, ite_eq_left_of_eq_true _ _ (eq_true hw)]
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hxc)]
        have hsxNe : s.surface.getD x.1 x.1 ≠ newId := fun h ↦
          hnewIdNotActS (h ▸ (hlam.2.2 x).1)
        refine ⟨(hact'Iff _).mpr (Or.inr (hlam.2.2 x).1),
          (hbl'VertSet _ hsxNe).symm ▸ (hlam.2.2 x).2.1, ?_, ?_⟩
        · intro d hd hxD
          by_cases hdN : d = newId
          · subst hdN; rw [hVnewEq, hVrecMem] at hxD; exact absurd hxD hxc
          · rw [hbl'VertSet d hdN] at hxD ⊢
            rw [hbl'VertSet _ hsxNe]
            exact (hlam.2.2 x).2.2.1 d (((hact'Iff d).mp hd).resolve_left hdN) hxD
        · intro w hw
          rw [hbl'VertSet _ hsxNe] at hw
          have hsw := (hlam.2.2 x).2.2.2 w hw
          rw [hsurf'Get w, ite_eq_right_of_eq_false _ _ (eq_false (hsw.symm ▸ hxc)), hsw]
  -- 4. Accessor lemmas for `s'.label`, `s'.parentEdge`, `s'.root`, `DualParityInv`, `hlen'`:
  have hlbl'Get : ∀ c < 2 * n, s'.label.getD c 0 =
      if c = newId then 1 else if c ∈ cycle then 0 else s.label.getD c 0 := by
    intro c hc
    rw [hs'Def]; dsimp only
    rw [list_getD_range_map _ _ _ hc]
    by_cases h1 : c = newId
    · rw [ite_eq_left_of_eq_true _ _ (eq_true h1), ite_eq_left_of_eq_true _ _ (eq_true h1)]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false h1), ite_eq_right_of_eq_false _ _ (eq_false h1)]
      by_cases h2 : c ∈ cycle
      · rw [ite_eq_left_of_eq_true _ _ (eq_true ((natMem_eq_true_iff _ _).mpr h2)),
          ite_eq_left_of_eq_true _ _ (eq_true h2)]
      · have hnm : natMem cycle c = false := by
          cases h : natMem cycle c
          · rfl
          · exact absurd ((natMem_eq_true_iff _ _).mp h) h2
        rw [ite_eq_right_of_eq_false _ _ (eq_false (by rw [hnm]; decide)),
          ite_eq_right_of_eq_false _ _ (eq_false h2)]
  have hpe'Get : ∀ c < 2 * n, s'.parentEdge.getD c none =
      if c = newId then s.parentEdge.getD a none else s.parentEdge.getD c none := fun c hc ↦ by
    rw [hs'Def]; dsimp only
    exact listSet_getD _ _ _ _ _ (hlen.2.2.2.2.2.1.symm ▸ hc)
  have hrt'Get : ∀ c < 2 * n, s'.root.getD c c =
      if s.root.getD a a = a then
        if s.root.getD c c = a ∨ c = newId then newId else s.root.getD c c
      else if c = newId then s.root.getD a a else s.root.getD c c := by
    intro c hc
    rw [hs'Def]; dsimp only
    by_cases hrtA : s.root.getD a a = a
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hrtA), ite_eq_left_of_eq_true _ _ (eq_true hrtA),
        list_getD_range_map _ _ _ hc]
      by_cases hcond : s.root.getD c c = a ∨ c = newId
      · rw [ite_eq_left_of_eq_true _ _ (eq_true (by
            simp only [Bool.or_eq_true, decide_eq_true_eq]; exact hcond)),
          ite_eq_left_of_eq_true _ _ (eq_true hcond)]
      · push Not at hcond
        rw [ite_eq_right_of_eq_false _ _ (eq_false (by
            simp only [Bool.or_eq_true, decide_eq_true_eq]; push Not; exact hcond)),
          ite_eq_right_of_eq_false _ _ (eq_false (by push Not; exact hcond))]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hrtA),
        ite_eq_right_of_eq_false _ _ (eq_false hrtA)]
      exact listSet_getD_self _ _ _ _ (hlen.2.2.2.2.2.2.symm ▸ hc)
  have hdualInv' : DualParityInv inst s' := by
    refine ⟨⟨fun k r' hr' ↦ ⟨(hrec' k r' hr').1, (hrec' k r' hr').2.2.2.1⟩,
      fun x y hadj ↦ by rw [hs'Y, hbiEq]; exact hdual.2 x y hadj⟩,
      fun x y hmuv ↦ by rw [hs'Y, hbiEq]; exact htightM x y (hs'Mate ▸ hmuv), ?_, ⟨pPar, ?_⟩⟩
    · intro x y hsame'
      rw [hs'Y]
      rw [hsurf'Get x, hsurf'Get y] at hsame'
      by_cases hx : s.surface.getD x.1 x.1 ∈ cycle <;>
        by_cases hy : s.surface.getD y.1 y.1 ∈ cycle
      · obtain ⟨a1, ha1⟩ := hpar x (hcycProps _ hx).2.2.2
        obtain ⟨a2, ha2⟩ := hpar y (hcycProps _ hy).2.2.2
        exact ⟨a1 - a2, by omega⟩
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hx),
          ite_eq_right_of_eq_false _ _ (eq_false hy)] at hsame'
        exact absurd (hsame' ▸ (hlam.2.2 y).1) hnewIdNotActS
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hx),
          ite_eq_left_of_eq_true _ _ (eq_true hy)] at hsame'
        exact absurd (hsame'.symm ▸ (hlam.2.2 x).1) hnewIdNotActS
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hx),
          ite_eq_right_of_eq_false _ _ (eq_false hy)] at hsame'
        exact hsamePar x y hsame'
    · intro x hlbx
      rw [hs'Y]
      rw [hsurf'Get x] at hlbx
      by_cases hx : s.surface.getD x.1 x.1 ∈ cycle
      · exact hpar x (hcycProps _ hx).2.2.2
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hx)] at hlbx
        have hsxLt : s.surface.getD x.1 x.1 < 2 * n :=
          lt_two_mul_of_isActiveBlossom (hlam.2.2 x).1
        have hsxNe : s.surface.getD x.1 x.1 ≠ newId := fun h ↦ hnewIdNotActS (h ▸ (hlam.2.2 x).1)
        rw [hlbl'Get _ hsxLt, ite_eq_right_of_eq_false _ _ (eq_false hsxNe),
          ite_eq_right_of_eq_false _ _ (eq_false hx)] at hlbx
        exact hpar x hlbx
  have hlen' : BlossomLengths n s' :=
    ⟨hlen.1, hlen.2.1,
      by rw [hs'Def]; dsimp only; rw [listSet_length]; exact hlen.2.2.1,
      by rw [hs'Def]; simp, by rw [hs'Def]; simp,
      by rw [hs'Def]; dsimp only; rw [listSet_length]; exact hlen.2.2.2.2.2.1,
      by rw [hs'Def]; dsimp only; split_ifs
         · simp
         · rw [listSet_length]; exact hlen.2.2.2.2.2.2⟩
  exact ⟨hlen', hs'Mate, hs'Y, hslotLt, hnewIdNotActS, hnewIdNotCyc, hbl'Get, hbl'VertSet,
    hbl'Base, hVnewEq, hVrecMem, hVpart, hbaseAOutV, hsurf'Get, hsurf'Iff, hlbl'Get, hpe'Get,
    hrt'Get, hrec', hlam', hdualInv'⟩

/-- Last index along `pathFromRoot n s c` that lies in `cycle`. -/
private def lastCycIdx (n : ℕ) (s : BlossomState) (cycle : List ℕ) (c : ℕ) : Option ℕ :=
  let P := pathFromRoot n s c
  (((List.range P.length).filter fun i ↦ natMem cycle (P.getD i 0)).reverse).head?

/-- Helper specification of `lastCycIdx` for tree blossoms outside `cycle`. -/
private theorem lastCycIdx_spec {inst : MinWeightPMInst} {s : BlossomState} {cycle : List ℕ}
    {a : ℕ} {depth : ℕ → ℕ}
    (hdepth : ∀ b, IsSurfaceBlossom inst.cost.length s b →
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
          s.parentEdge.getD bm none = some (baseB, m.1))))
    (hcycDepth : ∀ c ∈ cycle, depth a ≤ depth c)
    (hinnerChildInCyc : ∀ c ∈ cycle, s.label.getD c 0 = 2 →
      ∀ x, IsSurfaceBlossom inst.cost.length s x →
      (s.label.getD x 0 = 1 ∨ s.label.getD x 0 = 2) →
      parentBlossom s x = some c → x ∈ cycle) :
    let n := inst.cost.length
    (∀ c, IsSurfaceBlossom n s c → (s.label.getD c 0 = 1 ∨ s.label.getD c 0 = 2) → c ∉ cycle →
      (lastCycIdx n s cycle c = none → ∀ x ∈ pathFromRoot n s c, x ∉ cycle) ∧
      (∀ i, lastCycIdx n s cycle c = some i →
        i < depth c ∧ Even i ∧ depth a ≤ i ∧
        (pathFromRoot n s c).getD i 0 ∈ cycle ∧
        ∀ j, i < j → j ≤ depth c → (pathFromRoot n s c).getD j 0 ∉ cycle)) ∧
    (∀ c p, IsSurfaceBlossom n s c → (s.label.getD c 0 = 1 ∨ s.label.getD c 0 = 2) → c ∉ cycle →
      IsSurfaceBlossom n s p → (s.label.getD p 0 = 1 ∨ s.label.getD p 0 = 2) → p ∉ cycle →
      parentBlossom s c = some p → depth c = depth p + 1 →
      lastCycIdx n s cycle c = lastCycIdx n s cycle p) := by
  let n := inst.cost.length
  constructor
  · intro c hc hlc hcNotC
    obtain ⟨_, hlenP, _, hlastP, _, hallP, hconP⟩ := pathFromRoot_spec hdepth hc hlc
    let P := pathFromRoot n s c
    have hPLen : P.length = depth c + 1 := hlenP
    let Lfilt := (List.range P.length).filter fun i ↦ natMem cycle (P.getD i 0)
    have hmemL : ∀ i, i ∈ Lfilt ↔ i < P.length ∧ P.getD i 0 ∈ cycle := fun i ↦ by
      simp [Lfilt, List.mem_filter, List.mem_range, natMem_eq_true_iff]
    constructor
    · intro hnone x hxP
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hxP
      intro hxC
      have hiMem : i ∈ Lfilt :=
        (hmemL i).mpr ⟨hi, by rw [List.getD_eq_getElem _ _ hi]; exact hxC⟩
      have hneNil : Lfilt.reverse ≠ [] := by
        intro hemp
        have := List.mem_reverse.mpr hiMem
        rw [hemp] at this; cases this
      cases hr : Lfilt.reverse with
      | nil => exact hneNil hr
      | cons hd tl =>
        unfold lastCycIdx at hnone; dsimp only at hnone; rw [hr] at hnone; cases hnone
    · intro i hsome
      unfold lastCycIdx at hsome; dsimp only at hsome
      have hiMemRev : i ∈ Lfilt.reverse := List.mem_of_head? hsome
      have hiMem : i ∈ Lfilt := List.mem_reverse.mp hiMemRev
      obtain ⟨hiLt, hiCyc⟩ := (hmemL i).mp hiMem
      have hiNeLast : i ≠ depth c := by
        intro heq; subst heq; rw [hlastP] at hiCyc; exact hcNotC hiCyc
      have hiLtD : i < depth c := by omega
      have hmax : ∀ j ∈ Lfilt, j ≤ i := by
        intro j hj
        have hsorted : Lfilt.Pairwise (· < ·) := (List.pairwise_lt_range).filter _
        have hrevSorted : Lfilt.reverse.Pairwise (· > ·) := by
          simpa using List.pairwise_reverse.mpr hsorted
        cases hr : Lfilt.reverse with
        | nil => rw [hr] at hsome; cases hsome
        | cons hd tl =>
          rw [hr] at hsome; injection hsome with hhd; subst hhd
          rw [hr] at hrevSorted
          have hjRev : j ∈ hd :: tl := hr ▸ List.mem_reverse.mpr hj
          rcases List.mem_cons.mp hjRev with rfl | hjTl
          · exact le_rfl
          · exact Nat.le_of_lt ((List.pairwise_cons.mp hrevSorted).1 j hjTl)
      have hnotAfter : ∀ j, i < j → j ≤ depth c → P.getD j 0 ∉ cycle := by
        intro j hji hjle hjC
        have hjMem : j ∈ Lfilt := (hmemL j).mpr ⟨by omega, hjC⟩
        have := hmax j hjMem; omega
      have hiGet : P[i]'hiLt ∈ cycle := by rw [← List.getD_eq_getElem _ 0 hiLt]; exact hiCyc
      have hdepthI : depth (P[i]'hiLt) = i := (hallP i hiLt).2.1
      have hgeA : depth a ≤ i := by have := hcycDepth _ hiGet; omega
      have hiEven : Even i := by
        by_contra hnotEven
        have hiOdd : i % 2 = 1 := by rw [Nat.even_iff] at hnotEven; omega
        have hlI : s.label.getD (P[i]'hiLt) 0 = 2 := by
          have h := (hallP i hiLt).2.2.2
          simp only [show i % 2 ≠ 0 by omega, ↓reduceIte] at h; exact h
        have hnextLbl : s.label.getD (P[i + 1]'(by omega)) 0 = 1 ∨
            s.label.getD (P[i + 1]'(by omega)) 0 = 2 := by
          have h := (hallP (i + 1) (by omega)).2.2.2
          split_ifs at h <;> [exact Or.inl h; exact Or.inr h]
        have hnextIn := hinnerChildInCyc (P[i]'hiLt) hiGet hlI (P[i + 1]'(by omega))
          (hallP (i + 1) (by omega)).1 hnextLbl (hconP i (by omega))
        exact hnotAfter (i + 1) (by omega) (by omega)
          (by rw [List.getD_eq_getElem _ _ (by omega)]; exact hnextIn)
      exact ⟨hiLtD, hiEven, hgeA, hiCyc, hnotAfter⟩
  · intro c p hc hlc hcNot hp hlp hpNot hparC hdC
    obtain ⟨_, hlenC, _, hlastC, _, _, hconC⟩ := pathFromRoot_spec hdepth hc hlc
    obtain ⟨_, hlenP, _, hlastP, _, _, hconP⟩ := pathFromRoot_spec hdepth hp hlp
    let Pc := pathFromRoot n s c
    let Pp := pathFromRoot n s p
    have hPcLen : Pc.length = depth c + 1 := hlenC
    have hPpLen : Pp.length = depth p + 1 := hlenP
    have hPcParent : Pc[depth p]'(by omega) = p := by
      have h1 := hconC (depth p) (by omega)
      have hget : Pc[depth p + 1]'(by omega) = c := by
        simpa only [show depth p + 1 = depth c by omega] using
          (show Pc[depth c]'(by omega) = c by
            rw [← List.getD_eq_getElem _ 0 (by omega)]; exact hlastC)
      rw [hget, hparC] at h1; exact (Option.some.inj h1).symm
    have hPpLast : Pp[depth p]'(by omega) = p := by
      rw [← List.getD_eq_getElem _ 0 (by omega)]; exact hlastP
    have hagree : ∀ t ≤ depth p, Pc[depth p - t]'(by omega) = Pp[depth p - t]'(by omega) := by
      intro t; induction t with
      | zero => intro _; simp only [Nat.sub_zero]; rw [hPcParent, hPpLast]
      | succ m ih =>
        intro hm
        have hprev := ih (by omega)
        have h1 := hconC (depth p - (m + 1)) (by omega)
        have h2 := hconP (depth p - (m + 1)) (by omega)
        have hidx : depth p - (m + 1) + 1 = depth p - m := by omega
        have h1' : parentBlossom s (Pc[depth p - m]'(by omega)) =
            some (Pc[depth p - (m + 1)]'(by omega)) := by simpa only [hidx] using h1
        have h2' : parentBlossom s (Pp[depth p - m]'(by omega)) =
            some (Pp[depth p - (m + 1)]'(by omega)) := by simpa only [hidx] using h2
        rw [hprev, h2'] at h1'; exact (Option.some.inj h1').symm
    have hPcEq : Pc = Pp ++ [c] := by
      apply List.ext_getElem (by simp [hPcLen, hPpLen, hdC])
      intro i h1 h2
      by_cases hilt : i < Pp.length
      · rw [List.getElem_append_left hilt]
        have h := hagree (depth p - i) (by omega)
        simpa only [show depth p - (depth p - i) = i by omega] using h
      · have hiEq : i = depth c := by omega
        subst hiEq
        rw [List.getElem_append_right (by omega)]
        simp only [show depth c - Pp.length = 0 by omega, List.getElem_cons_zero]
        rw [← List.getD_eq_getElem _ 0 (by omega)]; exact hlastC
    unfold lastCycIdx; dsimp only
    change (((List.range Pc.length).filter fun i ↦ natMem cycle (Pc.getD i 0)).reverse).head? =
      (((List.range Pp.length).filter fun i ↦ natMem cycle (Pp.getD i 0)).reverse).head?
    have hfiltEq : ((List.range Pc.length).filter fun i ↦ natMem cycle (Pc.getD i 0)) =
        ((List.range Pp.length).filter fun i ↦ natMem cycle (Pp.getD i 0)) := by
      have hlen1 : Pc.length = Pp.length + 1 := by rw [hPcEq]; simp
      rw [hlen1, List.range_succ, List.filter_append]
      have hlastFalse : natMem cycle (Pc.getD Pp.length 0) = false := by
        have hget : Pc.getD Pp.length 0 = c := by
          rw [hPcEq, List.getD_eq_getElem _ _ (by simp)]; simp
        rw [hget]
        cases h : natMem cycle c
        · rfl
        · exact absurd ((natMem_eq_true_iff _ _).mp h) hcNot
      have hnil : ([Pp.length].filter fun i ↦ natMem cycle (Pc.getD i 0)) = [] := by
        simp only [List.filter_cons, hlastFalse, Bool.false_eq_true, ↓reduceIte, List.filter_nil]
      rw [hnil, List.append_nil]
      refine List.filter_congr fun i hi ↦ ?_
      have hilt : i < Pp.length := List.mem_range.mp hi
      rw [hPcEq, List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_left hilt,
        List.getD_eq_getElem _ _ hilt]
    rw [hfiltEq]

/-- `doShrink` across a tight same-tree Outer–Outer edge `(u, v)` (`surface[u] ≠ surface[v]`)
preserves `BlossomRunningInv`, preserves `exposedCard`, and strictly decreases `phasePhi`. -/
theorem blossomInv_doShrink {inst : MinWeightPMInst} {s : BlossomState} {u v : Fin inst.cost.length}
    (hrun : BlossomRunningInv inst s)
    (hlu : s.label.getD (s.surface.getD u.1 u.1) 0 = 1)
    (hlv : s.label.getD (s.surface.getD v.1 v.1) 0 = 1)
    (hneSurf : s.surface.getD u.1 u.1 ≠ s.surface.getD v.1 v.1)
    (hsameRoot : s.root.getD (s.surface.getD u.1 u.1) (s.surface.getD u.1 u.1) =
      s.root.getD (s.surface.getD v.1 v.1) (s.surface.getD v.1 v.1))
    (htight : isTightEdge inst.cost s.y u.1 v.1 = true) :
    BlossomRunningInv inst (doShrink inst.cost.length s u.1 v.1) ∧
    exposedCard inst.cost.length (doShrink inst.cost.length s u.1 v.1).mate =
      exposedCard inst.cost.length s.mate ∧
    phasePhi inst.cost.length (doShrink inst.cost.length s u.1 v.1) + 1 ≤
      phasePhi inst.cost.length s := by
  classical
  let n := inst.cost.length
  have hrunOrig : BlossomRunningInv inst s := hrun
  obtain ⟨hnEven, _, hmValid, hexV, hrec, hlam, _, ⟨hlabB, ⟨depth, hdepth⟩⟩⟩ := hrun
  let a := shrinkLca n s u.1 v.1
  let cycle := shrinkCycle n s u.1 v.1
  let slot := allocBlossomSlot n s.blossoms
  let newId := n + slot
  let base := blossomBase n s.blossoms a
  let recB := shrinkRec n s u.1 v.1
  let s' := doShrink n s u.1 v.1
  obtain ⟨_, _, _, haSurf, _, haEven, haLbl, haRt, hrtADep0, _, _, _, _, _, haMemCyc, _, _,
    hcycProps, hexInner, hinnerChildInCyc, hcycEntry, _⟩ :=
    doShrink_cycle_basic hrunOrig hdepth hlu hlv hneSurf hsameRoot
  obtain ⟨hlen', hs'Mate, hs'Y, hslotLt0, hnewIdNotActS, _, hbl'Get, hbl'VertSet, hbl'Base,
    hVnewEq, _, hVpart, hbaseAOutV, hsurf'Get, hsurf'Iff, hlbl'Get, hpe'Get, hrt'Get,
    hrec', hlam', hdualInv'⟩ :=
    doShrink_rec_laminar_dual hrunOrig hdepth hlu hlv hneSurf hsameRoot htight
  have hslotLt : slot < n := hslotLt0
  have hnewIdDef : newId = n + slot := rfl
  have hnewIdNotAct : ¬ IsActiveBlossom n s.blossoms newId := hnewIdNotActS
  have haLbl' : s.label.getD a 0 = 1 := haLbl
  have haEven' : Even (depth a) := haEven
  have hdaDef : depth a = depth (shrinkLca inst.cost.length s u.1 v.1) := rfl
  have hnewIdLt : newId < 2 * n := by omega
  obtain ⟨haBaseLt, haBaseIn, _⟩ := (hdepth a haSurf).1
  obtain ⟨hlastCycSpec, hlastCycParent⟩ :=
    lastCycIdx_spec hdepth (fun c hc ↦ (hcycProps c hc).2.1) hinnerChildInCyc
  let depth' (c : ℕ) : ℕ :=
    if c = newId then depth a
    else match lastCycIdx n s cycle c with
      | none => depth c
      | some i => depth a + (depth c - i)
  have hbaseNew : blossomBase n s'.blossoms newId = base := by
    simp only [blossomBase_eq]
    have hsub : newId - n = slot := by omega
    rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega)), hsub, hbl'Get slot hslotLt,
      ite_eq_left_of_eq_true _ _ (eq_true rfl)]
    rfl
  have hforest' : ForestInv inst s' := by
    refine ⟨?_, ⟨depth', ?_⟩⟩
    · intro c hc
      rw [hlbl'Get c hc]
      split_ifs with h1 h2
      · exact ⟨by omega, fun hnot ↦ absurd ((hsurf'Iff c).mpr (Or.inl h1)) hnot⟩
      · exact ⟨by omega, fun _ ↦ rfl⟩
      · refine ⟨(hlabB c hc).1, fun hnot ↦ (hlabB c hc).2 fun hsurf ↦ ?_⟩
        exact hnot ((hsurf'Iff c).mpr (Or.inr ⟨h2, hsurf⟩))
    · intro c hcSurf'
      rw [hs'Mate, hs'Y]
      rcases (hsurf'Iff c).mp hcSurf' with rfl | ⟨hcNotCyc, hcSurfS⟩
      · -- Case A: `c = newId`
        have hlblNew : s'.label.getD newId 0 = 1 := by
          rw [hlbl'Get newId hnewIdLt, ite_eq_left_of_eq_true _ _ (eq_true rfl)]
        have hpeNew : s'.parentEdge.getD newId none = s.parentEdge.getD a none := by
          rw [hpe'Get newId hnewIdLt, ite_eq_left_of_eq_true _ _ (eq_true rfl)]
        have hdepNew : depth' newId = depth a := by simp only [depth', ↓reduceIte]
        rw [hbaseNew, hVnewEq]
        refine ⟨⟨haBaseLt, (hVpart _).mpr ⟨a, haMemCyc, haBaseIn⟩, hbaseAOutV⟩,
          ?_, fun h0 ↦ by rw [hlblNew] at h0; omega, ?_, fun h2 ↦ by rw [hlblNew] at h2; omega⟩
        · intro hnone
          obtain ⟨_, hpeA, hrtA, hdA⟩ := (hdepth a haSurf).2.1 hnone
          have hrtNew : s'.root.getD newId newId = newId := by
            rw [hrt'Get newId hnewIdLt, ite_eq_left_of_eq_true _ _ (eq_true hrtA),
              ite_eq_left_of_eq_true _ _ (eq_true (Or.inr rfl))]
          exact ⟨hlblNew, hpeNew.trans hpeA, hrtNew, hdepNew.trans hdA⟩
        · intro _ hsome
          obtain ⟨m, hm, _, hlbm, hpeA, hrtA, hdA, hevenA⟩ :=
            (hdepth a haSurf).2.2.2.1 haLbl hsome
          have hbmNotCyc : s.surface.getD m.1 m.1 ∉ cycle := fun hc ↦ by
            have := (hcycProps _ hc).2.1; omega
          have hbmNeNew : s.surface.getD m.1 m.1 ≠ newId := fun h ↦
            hnewIdNotAct (h ▸ (hlam.2.2 m).1)
          have hbmLt : s.surface.getD m.1 m.1 < 2 * n :=
            lt_two_mul_of_isActiveBlossom (hlam.2.2 m).1
          have hrtANeA : s.root.getD a a ≠ a := fun hEq ↦ by have := hrtADep0 hEq; omega
          have hbmLastNone : lastCycIdx n s cycle (s.surface.getD m.1 m.1) = none := by
            cases hlbm' : lastCycIdx n s cycle (s.surface.getD m.1 m.1) with
            | none => rfl
            | some i =>
              exfalso
              obtain ⟨hiLt, _, hgeA, _, _⟩ :=
                (hlastCycSpec _ ⟨m, rfl⟩ (Or.inr hlbm) hbmNotCyc).2 i hlbm'
              omega
          refine ⟨m, hm, ?_⟩
          rw [hsurf'Get m, ite_eq_right_of_eq_false _ _ (eq_false hbmNotCyc)]
          refine ⟨hbmNeNew,
            by rw [hlbl'Get _ hbmLt, ite_eq_right_of_eq_false _ _ (eq_false hbmNeNew),
              ite_eq_right_of_eq_false _ _ (eq_false hbmNotCyc)]; exact hlbm,
            hpeNew.trans hpeA,
            by rw [hrt'Get newId hnewIdLt, ite_eq_right_of_eq_false _ _ (eq_false hrtANeA),
              ite_eq_left_of_eq_true _ _ (eq_true rfl),
              hrt'Get _ hbmLt, ite_eq_right_of_eq_false _ _ (eq_false hrtANeA),
              ite_eq_right_of_eq_false _ _ (eq_false hbmNeNew)]; exact hrtA,
            by rw [hdepNew]; simp only [depth', hbmNeNew, ↓reduceIte, hbmLastNone]; exact hdA,
            by rw [hdepNew]; exact hevenA⟩
      · -- Case B: `c ∉ cycle`, already a surface blossom of `s`
        have hcNeNew : c ≠ newId := fun h ↦
          hnewIdNotAct (h ▸ isActiveBlossom_of_surface hlam hcSurfS)
        have hcLt : c < 2 * n :=
          lt_two_mul_of_isActiveBlossom (isActiveBlossom_of_surface hlam hcSurfS)
        have hlblC : s'.label.getD c 0 = s.label.getD c 0 := by
          rw [hlbl'Get c hcLt, ite_eq_right_of_eq_false _ _ (eq_false hcNeNew),
            ite_eq_right_of_eq_false _ _ (eq_false hcNotCyc)]
        have hpeC : s'.parentEdge.getD c none = s.parentEdge.getD c none := by
          rw [hpe'Get c hcLt, ite_eq_right_of_eq_false _ _ (eq_false hcNeNew)]
        obtain ⟨h1, h2, h3, h4, h5⟩ := hdepth c hcSurfS
        rw [hbl'Base c hcNeNew, hbl'VertSet c hcNeNew]
        refine ⟨h1, ?_, ?_, ?_, ?_⟩
        · intro hnone
          obtain ⟨a1, a2, a3, a4⟩ := h2 hnone
          have hcNeA : c ≠ a := fun h ↦ hcNotCyc (h ▸ haMemCyc)
          have hrtC : s'.root.getD c c = c := by
            rw [hrt'Get c hcLt]
            by_cases hrtA : s.root.getD a a = a
            · rw [ite_eq_left_of_eq_true _ _ (eq_true hrtA),
                ite_eq_right_of_eq_false _ _ (eq_false (by
                  rintro (h | h)
                  · exact hcNeA (a3.symm.trans h)
                  · exact hcNeNew h))]
              exact a3
            · rw [ite_eq_right_of_eq_false _ _ (eq_false hrtA),
                ite_eq_right_of_eq_false _ _ (eq_false hcNeNew)]
              exact a3
          have hlastNone : lastCycIdx n s cycle c = none := by
            cases hlc : lastCycIdx n s cycle c with
            | none => rfl
            | some i =>
              exfalso
              have := (hlastCycSpec c hcSurfS (Or.inl a1) hcNotCyc).2 i hlc
              omega
          exact ⟨hlblC.trans a1, hpeC.trans a2, hrtC,
            by simp only [depth', hcNeNew, ↓reduceIte, hlastNone]; exact a4⟩
        · intro h0
          rw [hlblC] at h0
          obtain ⟨a1, a2, m0, hm0, hne0, hlbm0, hmBase0⟩ := h3 h0
          have hbmNotCyc : s.surface.getD m0.1 m0.1 ∉ cycle := fun hc ↦ by
            have := (hcycProps _ hc).2.2.2; omega
          have hbmNeNew : s.surface.getD m0.1 m0.1 ≠ newId := fun h ↦
            hnewIdNotAct (h ▸ (hlam.2.2 m0).1)
          have hbmLt : s.surface.getD m0.1 m0.1 < 2 * n :=
            lt_two_mul_of_isActiveBlossom (hlam.2.2 m0).1
          have hcNeA : c ≠ a := fun h ↦ by rw [h] at h0; omega
          have hrtC : s'.root.getD c c = c := by
            rw [hrt'Get c hcLt]
            by_cases hrtA : s.root.getD a a = a
            · rw [ite_eq_left_of_eq_true _ _ (eq_true hrtA),
                ite_eq_right_of_eq_false _ _ (eq_false (by
                  rintro (h | h)
                  · exact hcNeA (a2.symm.trans h)
                  · exact hcNeNew h))]
              exact a2
            · rw [ite_eq_right_of_eq_false _ _ (eq_false hrtA),
                ite_eq_right_of_eq_false _ _ (eq_false hcNeNew)]
              exact a2
          refine ⟨hpeC.trans a1, hrtC, m0, hm0, ?_⟩
          rw [hsurf'Get m0, ite_eq_right_of_eq_false _ _ (eq_false hbmNotCyc)]
          exact ⟨hne0,
            by rw [hlbl'Get _ hbmLt, ite_eq_right_of_eq_false _ _ (eq_false hbmNeNew),
              ite_eq_right_of_eq_false _ _ (eq_false hbmNotCyc)]; exact hlbm0,
            by rw [hbl'Base _ hbmNeNew]; exact hmBase0⟩
        · intro h1' hsome
          rw [hlblC] at h1'
          obtain ⟨m0, hm0, hne0, hlbm0, hpe0, hrt0, hd0, heven0⟩ := h4 h1' hsome
          have hparC : parentBlossom s c = some (s.surface.getD m0.1 m0.1) := by
            simp only [parentBlossom_eq]; rw [hpe0]
          have hbmNotCyc : s.surface.getD m0.1 m0.1 ∉ cycle := fun hmem ↦
            hcNotCyc (hinnerChildInCyc _ hmem hlbm0 c hcSurfS (Or.inl h1') hparC)
          have hbmNeNew : s.surface.getD m0.1 m0.1 ≠ newId := fun h ↦
            hnewIdNotAct (h ▸ (hlam.2.2 m0).1)
          have hbmLt : s.surface.getD m0.1 m0.1 < 2 * n :=
            lt_two_mul_of_isActiveBlossom (hlam.2.2 m0).1
          have hlastEq : lastCycIdx n s cycle c = lastCycIdx n s cycle (s.surface.getD m0.1 m0.1) :=
            hlastCycParent c _ hcSurfS (Or.inl h1') hcNotCyc ⟨m0, rfl⟩ (Or.inr hlbm0) hbmNotCyc
              hparC hd0
          refine ⟨m0, hm0, ?_⟩
          rw [hsurf'Get m0, ite_eq_right_of_eq_false _ _ (eq_false hbmNotCyc)]
          refine ⟨hne0,
            by rw [hlbl'Get _ hbmLt, ite_eq_right_of_eq_false _ _ (eq_false hbmNeNew),
              ite_eq_right_of_eq_false _ _ (eq_false hbmNotCyc)]; exact hlbm0,
            hpeC.trans hpe0,
            by rw [hrt'Get c hcLt, hrt'Get _ hbmLt, hrt0]
               by_cases hrtA : s.root.getD a a = a
               · rw [ite_eq_left_of_eq_true _ _ (eq_true hrtA),
                   ite_eq_left_of_eq_true _ _ (eq_true hrtA)]
                 by_cases hca : s.root.getD (s.surface.getD m0.1 m0.1)
                     (s.surface.getD m0.1 m0.1) = a
                 · rw [ite_eq_left_of_eq_true _ _ (eq_true (Or.inl hca)),
                     ite_eq_left_of_eq_true _ _ (eq_true (Or.inl hca))]
                 · rw [ite_eq_right_of_eq_false _ _ (eq_false (by
                       rintro (h | h)
                       · exact hca h
                       · exact hcNeNew h)),
                     ite_eq_right_of_eq_false _ _ (eq_false (by
                       rintro (h | h)
                       · exact hca h
                       · exact hbmNeNew h))]
               · rw [ite_eq_right_of_eq_false _ _ (eq_false hrtA),
                   ite_eq_right_of_eq_false _ _ (eq_false hrtA),
                   ite_eq_right_of_eq_false _ _ (eq_false hcNeNew),
                   ite_eq_right_of_eq_false _ _ (eq_false hbmNeNew)], ?_, ?_⟩
          · simp only [depth', hcNeNew, hbmNeNew, ↓reduceIte, hlastEq]
            cases hlm : lastCycIdx n s cycle (s.surface.getD m0.1 m0.1) with
            | none => exact hd0
            | some i =>
              dsimp only
              have hiLt := ((hlastCycSpec _ ⟨m0, rfl⟩ (Or.inr hlbm0) hbmNotCyc).2 i hlm).1
              omega
          · simp only [depth', hcNeNew, ↓reduceIte]
            cases hlc : lastCycIdx n s cycle c with
            | none => exact heven0
            | some i =>
              dsimp only
              obtain ⟨hiLt, hiEven, _, _, _⟩ :=
                (hlastCycSpec c hcSurfS (Or.inl h1') hcNotCyc).2 i hlc
              obtain ⟨ka, hka⟩ := haEven'
              obtain ⟨k1, hk1⟩ := heven0; obtain ⟨k2, hk2⟩ := hiEven
              exact ⟨(depth a + depth c - i) / 2, by omega⟩
        · intro h2'
          rw [hlblC] at h2'
          obtain ⟨⟨p0, q0, hpe0, hne0, hqB, hlbp0, hadj0, htight0, hrt0, hd0, hodd0⟩,
            ⟨m0, hm0, hneM, hlbm0, hmBase0, hpeM⟩⟩ := h5 h2'
          have hparC : parentBlossom s c = some (s.surface.getD p0.1 p0.1) := by
            simp only [parentBlossom_eq]; rw [hpe0]
          constructor
          · by_cases hbpCyc : s.surface.getD p0.1 p0.1 ∈ cycle
            · have hrtEqA : s.root.getD c c = s.root.getD a a := by
                rw [hrt0, (hcycProps _ hbpCyc).2.2.1, haRt]
              have hlastEqBp :
                  lastCycIdx n s cycle c = some (depth (s.surface.getD p0.1 p0.1)) := by
                obtain ⟨_, hlenC, _, hlastC, _, _, hconC⟩ :=
                  pathFromRoot_spec hdepth hcSurfS (Or.inr h2')
                let Pc := pathFromRoot n s c
                have hPcLen : Pc.length = depth c + 1 := hlenC
                have hPcLast : Pc[depth c]'(by omega) = c := by
                  rw [← List.getD_eq_getElem _ 0 (by omega)]; exact hlastC
                have hPcBp : Pc[depth (s.surface.getD p0.1 p0.1)]'(by omega) =
                    s.surface.getD p0.1 p0.1 := by
                  have h1' := hconC (depth (s.surface.getD p0.1 p0.1)) (by omega)
                  have hget' : Pc[depth (s.surface.getD p0.1 p0.1) + 1]'(by omega) = c := by
                    simpa only [show depth (s.surface.getD p0.1 p0.1) + 1 = depth c by omega] using
                      hPcLast
                  rw [hget', hparC] at h1'; exact (Option.some.inj h1').symm
                let Lfilt := (List.range Pc.length).filter fun i ↦ natMem cycle (Pc.getD i 0)
                have hmemBp : depth (s.surface.getD p0.1 p0.1) ∈ Lfilt := by
                  simp only [Lfilt, List.mem_filter, List.mem_range, natMem_eq_true_iff]
                  refine ⟨by omega, ?_⟩
                  rw [List.getD_eq_getElem _ _ (by omega), hPcBp]; exact hbpCyc
                have hnotLast : depth c ∉ Lfilt := by
                  simp only [Lfilt, List.mem_filter, List.mem_range, natMem_eq_true_iff, not_and]
                  intro _; rw [hlastC]; exact hcNotCyc
                have hmaxBp : ∀ j ∈ Lfilt, j ≤ depth (s.surface.getD p0.1 p0.1) := by
                  intro j hj
                  have hjLt : j < Pc.length := List.mem_range.mp (List.mem_filter.mp hj).1
                  have hjNe : j ≠ depth c := fun h ↦ hnotLast (h ▸ hj)
                  omega
                have hsorted : Lfilt.Pairwise (· < ·) := (List.pairwise_lt_range).filter _
                have hrevSorted : Lfilt.reverse.Pairwise (· > ·) := by
                  simpa using List.pairwise_reverse.mpr hsorted
                unfold lastCycIdx; dsimp only
                change Lfilt.reverse.head? = some (depth (s.surface.getD p0.1 p0.1))
                cases hr : Lfilt.reverse with
                | nil =>
                  have := List.mem_reverse.mpr hmemBp; rw [hr] at this; cases this
                | cons hd tl =>
                  rw [hr] at hrevSorted
                  have hhdMem : hd ∈ Lfilt := List.mem_reverse.mp (hr ▸ List.mem_cons_self)
                  have hle1 : hd ≤ depth (s.surface.getD p0.1 p0.1) := hmaxBp hd hhdMem
                  have hbpInRev : depth (s.surface.getD p0.1 p0.1) ∈ hd :: tl :=
                    hr ▸ List.mem_reverse.mpr hmemBp
                  rcases List.mem_cons.mp hbpInRev with rfl | hbpTl
                  · rfl
                  · have hgt := (List.pairwise_cons.mp hrevSorted).1 _ hbpTl; omega
              refine ⟨p0, q0, hpeC.trans hpe0, ?_⟩
              rw [hsurf'Get p0, ite_eq_left_of_eq_true _ _ (eq_true hbpCyc)]
              refine ⟨hcNeNew.symm, hqB,
                by rw [hlbl'Get newId hnewIdLt, ite_eq_left_of_eq_true _ _ (eq_true rfl)],
                hadj0, htight0, ?_, ?_, ?_⟩
              · rw [hrt'Get c hcLt, hrt'Get newId hnewIdLt]
                by_cases hrtA : s.root.getD a a = a
                · rw [ite_eq_left_of_eq_true _ _ (eq_true hrtA),
                    ite_eq_left_of_eq_true _ _ (eq_true hrtA),
                    ite_eq_left_of_eq_true _ _ (eq_true (Or.inl (hrtEqA.trans hrtA))),
                    ite_eq_left_of_eq_true _ _ (eq_true (Or.inr rfl))]
                · rw [ite_eq_right_of_eq_false _ _ (eq_false hrtA),
                    ite_eq_right_of_eq_false _ _ (eq_false hrtA),
                    ite_eq_right_of_eq_false _ _ (eq_false hcNeNew),
                    ite_eq_left_of_eq_true _ _ (eq_true rfl)]
                  exact hrtEqA
              · change depth' c = depth' newId + 1
                simp only [depth', hcNeNew, ↓reduceIte, hlastEqBp]; omega
              · simp only [depth', hcNeNew, ↓reduceIte, hlastEqBp]
                obtain ⟨ka, hka⟩ := haEven'
                exact ⟨ka, by omega⟩
            · have hbpNeNew : s.surface.getD p0.1 p0.1 ≠ newId := fun h ↦
                hnewIdNotAct (h ▸ (hlam.2.2 p0).1)
              have hbpLt : s.surface.getD p0.1 p0.1 < 2 * n :=
                lt_two_mul_of_isActiveBlossom (hlam.2.2 p0).1
              have hlastEq :
                  lastCycIdx n s cycle c = lastCycIdx n s cycle (s.surface.getD p0.1 p0.1) :=
                hlastCycParent c _ hcSurfS (Or.inr h2') hcNotCyc ⟨p0, rfl⟩ (Or.inl hlbp0) hbpCyc
                  hparC hd0
              refine ⟨p0, q0, hpeC.trans hpe0, ?_⟩
              rw [hsurf'Get p0, ite_eq_right_of_eq_false _ _ (eq_false hbpCyc)]
              refine ⟨hne0, hqB,
                by rw [hlbl'Get _ hbpLt, ite_eq_right_of_eq_false _ _ (eq_false hbpNeNew),
                  ite_eq_right_of_eq_false _ _ (eq_false hbpCyc)]; exact hlbp0,
                hadj0, htight0,
                by rw [hrt'Get c hcLt, hrt'Get _ hbpLt, hrt0]
                   by_cases hrtA : s.root.getD a a = a
                   · rw [ite_eq_left_of_eq_true _ _ (eq_true hrtA),
                       ite_eq_left_of_eq_true _ _ (eq_true hrtA)]
                     by_cases hca : s.root.getD (s.surface.getD p0.1 p0.1)
                         (s.surface.getD p0.1 p0.1) = a
                     · rw [ite_eq_left_of_eq_true _ _ (eq_true (Or.inl hca)),
                         ite_eq_left_of_eq_true _ _ (eq_true (Or.inl hca))]
                     · rw [ite_eq_right_of_eq_false _ _ (eq_false (by
                           rintro (h | h)
                           · exact hca h
                           · exact hcNeNew h)),
                         ite_eq_right_of_eq_false _ _ (eq_false (by
                           rintro (h | h)
                           · exact hca h
                           · exact hbpNeNew h))]
                   · rw [ite_eq_right_of_eq_false _ _ (eq_false hrtA),
                       ite_eq_right_of_eq_false _ _ (eq_false hrtA),
                       ite_eq_right_of_eq_false _ _ (eq_false hcNeNew),
                       ite_eq_right_of_eq_false _ _ (eq_false hbpNeNew)], ?_, ?_⟩
              · simp only [depth', hcNeNew, hbpNeNew, ↓reduceIte, hlastEq]
                cases hlp : lastCycIdx n s cycle (s.surface.getD p0.1 p0.1) with
                | none => exact hd0
                | some i =>
                  dsimp only
                  have hiLt := ((hlastCycSpec _ ⟨p0, rfl⟩ (Or.inl hlbp0) hbpCyc).2 i hlp).1
                  omega
              · simp only [depth', hcNeNew, ↓reduceIte]
                cases hlc : lastCycIdx n s cycle c with
                | none => exact hodd0
                | some i =>
                  dsimp only
                  obtain ⟨hiLt, hiEven, _, _, _⟩ :=
                    (hlastCycSpec c hcSurfS (Or.inr h2') hcNotCyc).2 i hlc
                  obtain ⟨ka, hka⟩ := haEven'
                  obtain ⟨k1, hk1⟩ := hodd0; obtain ⟨k2, hk2⟩ := hiEven
                  exact ⟨(depth a + depth c - i) / 2, by omega⟩
          · by_cases hbmCyc : s.surface.getD m0.1 m0.1 ∈ cycle
            · have hparM0 : parentBlossom s (s.surface.getD m0.1 m0.1) = some c := by
                simp only [parentBlossom_eq]; rw [hpeM]
                obtain ⟨vc, hvc⟩ := hcSurfS
                obtain ⟨hcBaseLt, hcBaseIn, _⟩ := h1
                have hbaseSurf := (hlam.2.2 vc).2.2.2 ⟨_, hcBaseLt⟩ (hvc.symm ▸ hcBaseIn)
                dsimp only at hbaseSurf ⊢
                rw [hbaseSurf, hvc]
              have hbmEqA : s.surface.getD m0.1 m0.1 = a :=
                hcycEntry _ hbmCyc c hcNotCyc hparM0
              refine ⟨m0, hm0, ?_⟩
              rw [hsurf'Get m0, ite_eq_left_of_eq_true _ _ (eq_true hbmCyc)]
              refine ⟨hcNeNew.symm,
                by rw [hlbl'Get newId hnewIdLt, ite_eq_left_of_eq_true _ _ (eq_true rfl)],
                by rw [hbaseNew]; dsimp only [base]; rw [← hbmEqA]; exact hmBase0,
                by rw [hpe'Get newId hnewIdLt, ite_eq_left_of_eq_true _ _ (eq_true rfl)]
                   change s.parentEdge.getD a none = _
                   rw [← hbmEqA]; exact hpeM⟩
            · have hbmNeNew : s.surface.getD m0.1 m0.1 ≠ newId := fun h ↦
                hnewIdNotAct (h ▸ (hlam.2.2 m0).1)
              have hbmLt : s.surface.getD m0.1 m0.1 < 2 * n :=
                lt_two_mul_of_isActiveBlossom (hlam.2.2 m0).1
              refine ⟨m0, hm0, ?_⟩
              rw [hsurf'Get m0, ite_eq_right_of_eq_false _ _ (eq_false hbmCyc)]
              refine ⟨hneM,
                by rw [hlbl'Get _ hbmLt, ite_eq_right_of_eq_false _ _ (eq_false hbmNeNew),
                  ite_eq_right_of_eq_false _ _ (eq_false hbmCyc)]; exact hlbm0,
                by rw [hbl'Base _ hbmNeNew]; exact hmBase0,
                by rw [hpe'Get _ hbmLt, ite_eq_right_of_eq_false _ _ (eq_false hbmNeNew)]
                   exact hpeM⟩
  have hrun' : BlossomRunningInv inst s' :=
    ⟨hnEven, hlen', hs'Mate.symm ▸ hmValid, hs'Mate.symm ▸ hexV,
      hrec', hlam', hdualInv', hforest'⟩
  have hOuterImp : ∀ x : Fin n, s.label.getD (s.surface.getD x.1 x.1) 0 = 1 →
      s'.label.getD (s'.surface.getD x.1 x.1) 0 = 1 := by
    intro x hx
    rw [hsurf'Get x]
    by_cases hxc : s.surface.getD x.1 x.1 ∈ cycle
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hxc), hlbl'Get newId hnewIdLt,
        ite_eq_left_of_eq_true _ _ (eq_true rfl)]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hxc)]
      have hsxLt : s.surface.getD x.1 x.1 < 2 * n := lt_two_mul_of_isActiveBlossom (hlam.2.2 x).1
      have hsxNe : s.surface.getD x.1 x.1 ≠ newId := fun h ↦ hnewIdNotAct (h ▸ (hlam.2.2 x).1)
      rw [hlbl'Get _ hsxLt, ite_eq_right_of_eq_false _ _ (eq_false hsxNe),
        ite_eq_right_of_eq_false _ _ (eq_false hxc)]
      exact hx
  have hOuterGt : outerVertsCard n s + 1 ≤ outerVertsCard n s' := by
    simp only [outerVertsCard_eq]
    refine Finset.card_lt_card ?_
    rw [Finset.ssubset_iff_of_subset]
    · obtain ⟨cIn, hcInCyc, hlcIn⟩ := hexInner
      obtain ⟨xIn, hxIn⟩ := (hcycProps cIn hcInCyc).1
      refine ⟨xIn, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [hsurf'Get xIn, ite_eq_left_of_eq_true _ _ (eq_true (hxIn.symm ▸ hcInCyc)),
          hlbl'Get newId hnewIdLt, ite_eq_left_of_eq_true _ _ (eq_true rfl)]
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, hxIn]; omega
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      exact hOuterImp x hx
  have hOuterLe : outerVertsCard n s' ≤ n := by
    simp only [outerVertsCard_eq]
    simpa [Fintype.card_fin] using Finset.card_filter_le (Finset.univ : Finset (Fin n)) _
  have hNonOuterLe : nonOuterBlossomsCard n s' ≤ nonOuterBlossomsCard n s := by
    simp only [nonOuterBlossomsCard_eq]
    refine Finset.card_le_card fun k' hk' ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk' ⊢
    rw [hbl'Get k'.1 k'.isLt] at hk'
    by_cases hkSlot : k'.1 = slot
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hkSlot)] at hk'
      simp only [decide_eq_true_eq] at hk'
      exfalso
      have hsBase : s.surface.getD base base = a := by
        obtain ⟨va, hva⟩ := haSurf
        have := (hlam.2.2 va).2.2.2 ⟨base, haBaseLt⟩ (hva.symm ▸ haBaseIn)
        rw [this, hva]
      have hsf'Base : s'.surface.getD base base = newId := by
        have := hsurf'Get ⟨base, haBaseLt⟩
        rw [hsBase, ite_eq_left_of_eq_true _ _ (eq_true haMemCyc)] at this; exact this
      dsimp only [recB, shrinkRec_eq] at hk'
      rw [hsf'Base, hlbl'Get newId hnewIdLt, ite_eq_left_of_eq_true _ _ (eq_true rfl)] at hk'
      exact hk' rfl
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hkSlot)] at hk'
      cases hget' : s.blossoms.getD k'.1 none with
      | none => rw [hget'] at hk'; cases hk'
      | some r0 =>
        rw [hget'] at hk'
        simp only [decide_eq_true_eq] at hk' ⊢
        obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, ⟨hr0Lt, _, _⟩, _, _⟩ :=
          hrec k' r0 hget'
        exact fun hl1 ↦ hk' (hOuterImp ⟨r0.base, hr0Lt⟩ hl1)
  exact ⟨hrun', hs'Mate ▸ rfl, by
    simp only [phasePhi_eq]
    dsimp only [n, s'] at hOuterGt hOuterLe hNonOuterLe
    omega⟩

end Papers.arxiv_2002_10627
