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

public import Papers.arxiv_2002_10627.Blossom.RerootStep

import Mathlib.Data.Finset.Card
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Nodup
import Mathlib.Tactic.Linarith

/-!
# Positive-Index Rotation Step for Nested Blossom Rerooting (`rerootStep`)

This helper module establishes `rerootStep_preserves_pos`, proving that the `j ≠ 0` rotation
and bridge-rematching branch of `rerootStep` preserves `RerootWorkInv`.
-/

public section

namespace Papers.arxiv_2002_10627

/-- Helper: `RerootDoneRec` for the rotated blossom `r'` in the `j ≠ 0` branch of `rerootStep`. -/
private theorem rerootStep_pos_doneB {inst : MinWeightPMInst} {s : BlossomState}
    (hrun : BlossomRunningInv inst s)
    {topTasks : List (ℕ × ℕ)} {mate : List (Option ℕ)} {bl : List (Option BlossomRec)}
    {b w : ℕ} {rest : List (ℕ × ℕ)} {r : BlossomRec}
    (hinv : RerootWorkInv inst s topTasks mate bl ((b, w) :: rest))
    (hrS : s.blossoms.getD (b - inst.cost.length) none = some r)
    (_hbGe : inst.cost.length ≤ b) (hbnLt : b - inst.cost.length < inst.cost.length)
    (hVbEq : blossomVertSet inst.cost.length s.blossoms b =
      blossomVertFinset inst.cost.length r)
    (hwLt : w < inst.cost.length) (hwInR : (⟨w, hwLt⟩ : Fin inst.cost.length) ∈
      blossomVertFinset inst.cost.length r)
    {j : ℕ} (hjPos : 0 < j) (hjLt : j < r.sub.length)
    (hwInChildJ : (⟨w, hwLt⟩ : Fin inst.cost.length) ∈
      blossomVertSet inst.cost.length s.blossoms (r.sub.getD j 0))
    {mate' : List (Option ℕ)} {bl' : List (Option BlossomRec)} {rawTasks : List (ℕ × ℕ)}
    (hbDisjRest : ∀ q ∈ rest,
      Disjoint (blossomVertSet inst.cost.length s.blossoms b)
        (blossomVertSet inst.cost.length s.blossoms q.1))
    (hmate'OfIdx : ∀ t ∈ rerootIdxs r.sub.length j,
      let e := r.bridge.getD t (0, 0)
      mate'.getD e.1 none = some e.2 ∧ mate'.getD e.2 none = some e.1)
    (hmate'AgreeOutsideIdx : ∀ x : Fin inst.cost.length,
      (∀ t ∈ rerootIdxs r.sub.length j,
        x ∉ blossomVertSet inst.cost.length s.blossoms (r.sub.getD t 0) ∧
        x ∉ blossomVertSet inst.cost.length s.blossoms
          (r.sub.getD ((t + 1) % r.sub.length) 0)) →
      mate'.getD x.1 none = mate.getD x.1 none)
    (hmate'AgreeOfOutOrW : ∀ x : Fin inst.cost.length,
      x ∉ blossomVertSet inst.cost.length s.blossoms b ∨ x.1 = w →
      mate'.getD x.1 none = mate.getD x.1 none)
    (hchildTaskMem : ∀ q, q ∈ ((rerootIdxs r.sub.length j).flatMap fun t ↦
        let e := r.bridge.getD t (0, 0)
        let c1 := r.sub.getD t 0
        let c2 := r.sub.getD ((t + 1) % r.sub.length) 0
        (if c1 < inst.cost.length then [] else [(c1, e.1)]) ++
          (if c2 < inst.cost.length then [] else [(c2, e.2)])) ↔
      ∃ t ∈ rerootIdxs r.sub.length j,
        let e := r.bridge.getD t (0, 0)
        (inst.cost.length ≤ r.sub.getD t 0 ∧ q = (r.sub.getD t 0, e.1)) ∨
        (inst.cost.length ≤ r.sub.getD ((t + 1) % r.sub.length) 0 ∧
          q = (r.sub.getD ((t + 1) % r.sub.length) 0, e.2)))
    (hrawTaskMem : ∀ q, q ∈ rawTasks ↔
      (inst.cost.length ≤ r.sub.getD j 0 ∧ q = (r.sub.getD j 0, w)) ∨
      q ∈ ((rerootIdxs r.sub.length j).flatMap fun t ↦
        let e := r.bridge.getD t (0, 0)
        let c1 := r.sub.getD t 0
        let c2 := r.sub.getD ((t + 1) % r.sub.length) 0
        (if c1 < inst.cost.length then [] else [(c1, e.1)]) ++
          (if c2 < inst.cost.length then [] else [(c2, e.2)])) ∨ q ∈ rest)
    (hnoTopInnerB : ∀ x : Fin inst.cost.length,
      x ∈ blossomVertSet inst.cost.length s.blossoms b → x.1 ≠ w →
      ∀ qt ∈ topTasks, x.1 ≠ qt.2)
    (heffChildJ : effBase inst.cost.length rawTasks bl' (r.sub.getD j 0) = w)
    (heffOfIdx : ∀ t ∈ rerootIdxs r.sub.length j,
      effBase inst.cost.length rawTasks bl' (r.sub.getD t 0) = (r.bridge.getD t (0, 0)).1 ∧
      effBase inst.cost.length rawTasks bl' (r.sub.getD ((t + 1) % r.sub.length) 0) =
        (r.bridge.getD t (0, 0)).2)
    (heffUntouched : ∀ i < r.sub.length, i ≠ j →
      (∀ t ∈ rerootIdxs r.sub.length j, i ≠ t ∧ i ≠ (t + 1) % r.sub.length) →
      effBase inst.cost.length rawTasks bl' (r.sub.getD i 0) =
        blossomBase inst.cost.length s.blossoms (r.sub.getD i 0)) :
    let r' : BlossomRec :=
      { r with sub := rotateList r.sub j, bridge := rotateList r.bridge j, base := w }
    RerootDoneRec inst s topTasks mate' bl' rawTasks ⟨b - inst.cost.length, hbnLt⟩ r' := by
  classical
  let n := inst.cost.length
  obtain ⟨_, _, hmValid, _, hrec, _, ⟨_, htightM, _, _⟩, _⟩ := hrun
  obtain ⟨_, _, _, _, _, _, hpendMate, _, _, _, _, _, hTaskBaseOut, _⟩ := hinv
  obtain ⟨hz0, hzeven, hvlen, hoddV, hgeV, hgeS, hoddS, hndS, hbrLen, hsubAct,
    hsubDisj, hpart, hmaxSub, hbridges, _, _, _, hnotSelf⟩ := hrec ⟨b - n, hbnLt⟩ r hrS
  let L := r.sub.length
  let childJ := r.sub.getD j 0
  let idxs := rerootIdxs L j
  let r' : BlossomRec :=
    { r with sub := rotateList r.sub j, bridge := rotateList r.bridge j, base := w }
  obtain ⟨hidxsMem, _, hidxsNotJ, hidxsPairDisj, hrotOdd, hpartIdx⟩ :=
    rerootIdxs_spec hgeS hoddS hjPos hjLt
  have hsubMem : ∀ i < L, r.sub.getD i 0 ∈ r.sub := fun i hi ↦ by
    rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi
  have hsubDisjD : ∀ i < L, ∀ k < L, i ≠ k →
      Disjoint (blossomVertSet n s.blossoms (r.sub.getD i 0))
        (blossomVertSet n s.blossoms (r.sub.getD k 0)) := fun i hi k hk hik ↦ by
    rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hk]
    exact hsubDisj i hi k hk hik
  have hVeq' : blossomVertFinset n r' = blossomVertFinset n r := rfl
  have hsubLen' : r'.sub.length = L := rotateList_length r.sub j
  refine ⟨hz0, hzeven, hvlen, hoddV, hgeV, by rw [hsubLen']; exact hgeS,
    by rw [hsubLen']; exact hoddS, rotateList_nodup hndS j,
    by dsimp only [r']; rw [rotateList_length, rotateList_length, hbrLen],
    fun c hc ↦ hsubAct c (mem_rotateList.mp hc), ?_,
    fun x ↦ (hpart x).trans (exists_congr fun c ↦ and_congr_left fun _ ↦ mem_rotateList.symm),
    fun d hd hss ↦ by
      obtain ⟨c, hc, hsub⟩ := hmaxSub d hd hss; exact ⟨c, mem_rotateList.mpr hc, hsub⟩,
    ?_, ?_, ?_, ?_, fun h ↦ hnotSelf (mem_rotateList.mp h)⟩
  · intro i1 hi1 i2 hi2 hne
    have hi1L : i1 < L := by rw [hsubLen'] at hi1; exact hi1
    have hi2L : i2 < L := by rw [hsubLen'] at hi2; exact hi2
    dsimp only [r']
    rw [rotateList_getElem r.sub hjLt hi1L, rotateList_getElem r.sub hjLt hi2L]
    have hmodNe : (i1 + j) % L ≠ (i2 + j) % L := by
      intro hEq
      have h1 : (i1 + j) % L = if i1 + j < L then i1 + j else i1 + j - L := by
        split_ifs with h
        · exact Nat.mod_eq_of_lt h
        · conv_lhs => rw [show i1 + j = L + (i1 + j - L) by omega]
          rw [Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      have h2 : (i2 + j) % L = if i2 + j < L then i2 + j else i2 + j - L := by
        split_ifs with h
        · exact Nat.mod_eq_of_lt h
        · conv_lhs => rw [show i2 + j = L + (i2 + j - L) by omega]
          rw [Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      rw [h1, h2] at hEq; split_ifs at hEq <;> omega
    exact hsubDisj _ (Nat.mod_lt _ (by omega)) _ (Nat.mod_lt _ (by omega)) hmodNe
  · intro t' ht'
    have ht'L : t' < L := by rw [hsubLen'] at ht'; exact ht'
    let t := (t' + j) % L
    have htLt : t < L := Nat.mod_lt _ (by omega)
    have hmodStep : ((t' + 1) % L + j) % L = (t + 1) % L := by
      dsimp only [t]
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      conv_rhs => rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      congr 1; omega
    have hbrEq : r'.bridge.getD t' (0, 0) = r.bridge.getD t (0, 0) := by
      dsimp only [r']
      rw [List.getD_eq_getElem _ _ (by rw [rotateList_length, hbrLen]; exact ht'L),
        rotateList_getElem r.bridge (by rw [hbrLen]; exact hjLt) (by rw [hbrLen]; exact ht'L),
        List.getD_eq_getElem _ _ (by rw [hbrLen]; exact htLt)]
      congr 1; simp only [t, L, hbrLen]
    have hc1Eq : r'.sub.getD t' 0 = r.sub.getD t 0 := by
      dsimp only [r']
      rw [List.getD_eq_getElem _ _ (by rw [rotateList_length]; exact ht'L),
        rotateList_getElem r.sub hjLt ht'L, List.getD_eq_getElem _ _ htLt]
    have hc2Eq : r'.sub.getD ((t' + 1) % r'.sub.length) 0 = r.sub.getD ((t + 1) % L) 0 := by
      have hmodL := Nat.mod_lt (t' + 1) (by omega : 0 < L)
      rw [hsubLen']; dsimp only [r']
      rw [List.getD_eq_getElem _ _ (by rw [rotateList_length]; exact hmodL),
        rotateList_getElem r.sub hjLt hmodL,
        List.getD_eq_getElem _ _ (Nat.mod_lt _ (by omega))]
      congr 1
    dsimp only; rw [hbrEq, hc1Eq, hc2Eq]
    obtain ⟨hu, hv, h1, h2, hadj, htigh, hoddT⟩ := hbridges t htLt
    refine ⟨hu, hv, h1, h2, hadj, htigh, fun ht'Odd ↦ ?_⟩
    have hmodLt := Nat.mod_lt (t + 1) (by omega : 0 < L)
    have huInB : (⟨(r.bridge.getD t (0, 0)).1, hu⟩ : Fin n) ∈ blossomVertSet n s.blossoms b :=
      hVbEq.symm ▸ (hpart _).mpr ⟨_, hsubMem t htLt, h1⟩
    have hvInB : (⟨(r.bridge.getD t (0, 0)).2, hv⟩ : Fin n) ∈ blossomVertSet n s.blossoms b :=
      hVbEq.symm ▸ (hpart _).mpr ⟨_, hsubMem _ hmodLt, h2⟩
    rcases hrotOdd t' ht'L ht'Odd with htIn | ⟨htOdd, htNeJ, ht1NeJ, hnotAll⟩
    · obtain ⟨heff1, heff2⟩ := heffOfIdx t htIn
      obtain ⟨hm1, hm2⟩ := hmate'OfIdx t htIn
      have huNeW : (r.bridge.getD t (0, 0)).1 ≠ w := fun hEq ↦
        Finset.disjoint_left.mp (hsubDisjD t htLt j hjLt (hidxsNotJ t htIn).1) h1
          (by convert hwInChildJ using 1; exact Fin.ext hEq)
      have hvNeW : (r.bridge.getD t (0, 0)).2 ≠ w := fun hEq ↦
        Finset.disjoint_left.mp (hsubDisjD _ hmodLt j hjLt (hidxsNotJ t htIn).2.1) h2
          (by convert hwInChildJ using 1; exact Fin.ext hEq)
      refine ⟨heff1.symm, heff2.symm, fun htop ↦ ?_, fun htop ↦ ?_, hm1, hm2⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at htop
        obtain ⟨qt, hqt, heq⟩ := htop; exact hnoTopInnerB _ huInB huNeW qt hqt heq
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at htop
        obtain ⟨qt, hqt, heq⟩ := htop; exact hnoTopInnerB _ hvInB hvNeW qt hqt heq
    · obtain ⟨he1, he2, hm1⟩ := hoddT htOdd
      obtain ⟨_, _, hsym⟩ := hmValid.2 ⟨_, hu⟩ _ hm1
      have huNeW : (r.bridge.getD t (0, 0)).1 ≠ w := fun hEq ↦
        Finset.disjoint_left.mp (hsubDisjD t htLt j hjLt htNeJ) h1
          (by convert hwInChildJ using 1; exact Fin.ext hEq)
      have hvNeW : (r.bridge.getD t (0, 0)).2 ≠ w := fun hEq ↦
        Finset.disjoint_left.mp (hsubDisjD _ hmodLt j hjLt ht1NeJ) h2
          (by convert hwInChildJ using 1; exact Fin.ext hEq)
      have hm1' : mate'.getD (r.bridge.getD t (0, 0)).1 none = some (r.bridge.getD t (0, 0)).2 := by
        rw [hmate'AgreeOutsideIdx ⟨_, hu⟩ fun t0 ht0 ↦
            ⟨fun h ↦ Finset.disjoint_left.mp
                (hsubDisjD t htLt t0 ((hidxsMem t0).mp ht0).1 (hnotAll t0 ht0).1) h1 h,
              fun h ↦ Finset.disjoint_left.mp
                (hsubDisjD t htLt _ (Nat.mod_lt _ (by omega)) (hnotAll t0 ht0).2.1) h1 h⟩,
          hpendMate ⟨_, hu⟩ (by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨(b, w), List.mem_cons_self, huInB, huNeW⟩)]
        exact hm1
      have hm2' : mate'.getD (r.bridge.getD t (0, 0)).2 none = some (r.bridge.getD t (0, 0)).1 := by
        rw [hmate'AgreeOutsideIdx ⟨_, hv⟩ fun t0 ht0 ↦
            ⟨fun h ↦ Finset.disjoint_left.mp
                (hsubDisjD _ hmodLt t0 ((hidxsMem t0).mp ht0).1 (hnotAll t0 ht0).2.2.1) h2 h,
              fun h ↦ Finset.disjoint_left.mp
                (hsubDisjD _ hmodLt _ (Nat.mod_lt _ (by omega)) (hnotAll t0 ht0).2.2.2) h2 h⟩,
          hpendMate ⟨_, hv⟩ (by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨(b, w), List.mem_cons_self, hvInB, hvNeW⟩)]
        exact hsym
      refine ⟨he1.trans (heffUntouched t htLt htNeJ
          (fun t0 ht0 ↦ ⟨(hnotAll t0 ht0).1, (hnotAll t0 ht0).2.1⟩)).symm,
        he2.trans (heffUntouched _ hmodLt ht1NeJ
          (fun t0 ht0 ↦ ⟨(hnotAll t0 ht0).2.2.1, (hnotAll t0 ht0).2.2.2⟩)).symm,
        fun htop ↦ ?_, fun htop ↦ ?_, hm1', hm2'⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at htop
        obtain ⟨qt, hqt, heq⟩ := htop; exact hnoTopInnerB _ huInB huNeW qt hqt heq
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at htop
        obtain ⟨qt, hqt, heq⟩ := htop; exact hnoTopInnerB _ hvInB hvNeW qt hqt heq
  · have hc0Eq : r'.sub.getD 0 0 = childJ := by
      dsimp only [r', childJ]
      have hjLt' : j < r.sub.length := hjLt
      rw [List.getD_eq_getElem _ _ (by rw [rotateList_length]; omega),
        rotateList_getElem r.sub hjLt' (by omega), List.getD_eq_getElem _ _ hjLt']
      simp only [Nat.zero_add, Nat.mod_eq_of_lt hjLt']
    rw [hc0Eq]; exact heffChildJ.symm
  · refine ⟨hwLt, hwInR, fun hnt x hxR hmwx ↦ ?_⟩
    obtain ⟨z, hzOut, hmz⟩ := hTaskBaseOut (b, w) List.mem_cons_self hwLt hnt
    rw [hmate'AgreeOfOutOrW ⟨w, hwLt⟩ (Or.inr rfl), hmz] at hmwx
    exact hzOut (Fin.ext (Option.some.inj hmwx) ▸ (hVbEq.symm ▸ hxR))
  · intro x hxR hxNeW hxNotPi'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hxNotPi'
    obtain ⟨c, hcMem, hxC⟩ := (hpart x).mp hxR
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hcMem
    have hxCi : x ∈ blossomVertSet n s.blossoms (r.sub.getD i 0) := by
      rw [List.getD_eq_getElem _ _ hi]; exact hxC
    rcases hpartIdx i hi with hij | ⟨t, ht, hit | hit⟩ | ⟨hiNe0, hiNeJ, hiNotI, t, htLt, htOdd,
        hit, htNeJ, ht1NeJ, htNotI⟩
    · -- `i = j` (`childJ`): impossible since `x ≠ w` and `x ∉ PendingInner'`!
      rw [hij] at hxCi
      exfalso
      by_cases hcLt : childJ < n
      · exact hxNeW (((mem_blossomVertSet_of_lt hcLt x).mp hxCi).trans
          ((mem_blossomVertSet_of_lt hcLt ⟨w, hwLt⟩).mp hwInChildJ).symm)
      · exact hxNotPi' ⟨(childJ, w), (hrawTaskMem _).mpr (Or.inl ⟨by omega, rfl⟩), hxCi, hxNeW⟩
    · -- `i = t` for `t ∈ idxs`: `x` MUST be `e.1`, matched to `e.2` via `newEdges`!
      rw [hit] at hxCi
      have htLt := ((hidxsMem t).mp ht).1
      have hmodLt := Nat.mod_lt (t + 1) (by omega : 0 < L)
      obtain ⟨hu, hv, h1, h2, hadj, htigh, _⟩ := hbridges t htLt
      have hxEqE1 : x.1 = (r.bridge.getD t (0, 0)).1 := by
        by_contra hne
        by_cases hcLt : r.sub.getD t 0 < n
        · exact hne (((mem_blossomVertSet_of_lt hcLt x).mp hxCi).trans
            ((mem_blossomVertSet_of_lt hcLt ⟨_, hu⟩).mp h1).symm)
        · exact hxNotPi' ⟨(r.sub.getD t 0, (r.bridge.getD t (0, 0)).1),
            (hrawTaskMem _).mpr (Or.inr (Or.inl ((hchildTaskMem _).mpr
              ⟨t, ht, Or.inl ⟨by omega, rfl⟩⟩))), hxCi, hne⟩
      have hxFin : x = ⟨(r.bridge.getD t (0, 0)).1, hu⟩ := Fin.ext hxEqE1
      obtain ⟨hm1, hm2⟩ := hmate'OfIdx t ht
      have hvInR : (⟨(r.bridge.getD t (0, 0)).2, hv⟩ : Fin n) ∈ blossomVertFinset n r :=
        (hpart _).mpr ⟨_, hsubMem _ hmodLt, h2⟩
      have hvNeW : (r.bridge.getD t (0, 0)).2 ≠ w := fun hEq ↦
        Finset.disjoint_left.mp (hsubDisjD _ hmodLt j hjLt (hidxsNotJ t ht).2.1) h2
          (by convert hwInChildJ using 1; exact Fin.ext hEq)
      have hvNotPi' : (⟨(r.bridge.getD t (0, 0)).2, hv⟩ : Fin n) ∉ Finset.univ.filter
          fun y : Fin n ↦ ∃ q ∈ rawTasks, y ∈ blossomVertSet n s.blossoms q.1 ∧ y.1 ≠ q.2 := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_exists, not_and]
        intro q hq hvQ hvNeQ
        rcases (hrawTaskMem q).mp hq with ⟨_, rfl⟩ | hct | hqR
        · exact Finset.disjoint_left.mp (hsubDisjD _ hmodLt j hjLt (hidxsNotJ t ht).2.1) h2 hvQ
        · obtain ⟨t0, ht0, hcase⟩ := (hchildTaskMem q).mp hct
          have ht0Lt := ((hidxsMem t0).mp ht0).1
          rcases hcase with ⟨_, rfl⟩ | ⟨_, rfl⟩
          · by_cases hEq : t = t0
            · rw [← hEq] at hvQ
              exact Finset.disjoint_left.mp (hsubDisjD t htLt _ hmodLt (hidxsNotJ t ht).2.2) hvQ h2
            · exact Finset.disjoint_left.mp
                (hsubDisjD _ hmodLt t0 ht0Lt (hidxsPairDisj t ht t0 ht0 hEq).2.1) h2 hvQ
          · by_cases hEq : t = t0
            · rw [← hEq] at hvNeQ; exact hvNeQ rfl
            · exact Finset.disjoint_left.mp
                (hsubDisjD _ hmodLt _ (Nat.mod_lt _ (by omega))
                  (hidxsPairDisj t ht t0 ht0 hEq).2.2) h2 hvQ
        · exact Finset.disjoint_left.mp (hbDisjRest q hqR) (hVbEq.symm ▸ hvInR) hvQ
      refine ⟨fun htop ↦ ?_, ⟨_, hv⟩, hvInR, hvNeW, hvNotPi', fun htop ↦ ?_,
        hxFin ▸ hm1, hxFin ▸ hm2, hxFin ▸ hadj, hxFin ▸ htigh⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at htop
        obtain ⟨qt, hqt, heq⟩ := htop; exact hnoTopInnerB x (hVbEq.symm ▸ hxR) hxNeW qt hqt heq
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at htop
        obtain ⟨qt, hqt, heq⟩ := htop; exact hnoTopInnerB _ (hVbEq.symm ▸ hvInR) hvNeW qt hqt heq
    · -- `i = (t + 1) % L` for `t ∈ idxs`: symmetric, `x = e.2`, matched to `e.1` via `newEdges`!
      rw [hit] at hxCi
      have htLt := ((hidxsMem t).mp ht).1
      have hmodLt := Nat.mod_lt (t + 1) (by omega : 0 < L)
      obtain ⟨hu, hv, h1, h2, hadj, htigh, _⟩ := hbridges t htLt
      have hxEqE2 : x.1 = (r.bridge.getD t (0, 0)).2 := by
        by_contra hne
        by_cases hcLt : r.sub.getD ((t + 1) % L) 0 < n
        · exact hne (((mem_blossomVertSet_of_lt hcLt x).mp hxCi).trans
            ((mem_blossomVertSet_of_lt hcLt ⟨_, hv⟩).mp h2).symm)
        · exact hxNotPi' ⟨(r.sub.getD ((t + 1) % L) 0, (r.bridge.getD t (0, 0)).2),
            (hrawTaskMem _).mpr (Or.inr (Or.inl ((hchildTaskMem _).mpr
              ⟨t, ht, Or.inr ⟨by dsimp only [n, L] at hcLt; omega, rfl⟩⟩))), hxCi, hne⟩
      have hxFin : x = ⟨(r.bridge.getD t (0, 0)).2, hv⟩ := Fin.ext hxEqE2
      obtain ⟨hm1, hm2⟩ := hmate'OfIdx t ht
      have huInR : (⟨(r.bridge.getD t (0, 0)).1, hu⟩ : Fin n) ∈ blossomVertFinset n r :=
        (hpart _).mpr ⟨_, hsubMem t htLt, h1⟩
      have huNeW : (r.bridge.getD t (0, 0)).1 ≠ w := fun hEq ↦
        Finset.disjoint_left.mp (hsubDisjD t htLt j hjLt (hidxsNotJ t ht).1) h1
          (by convert hwInChildJ using 1; exact Fin.ext hEq)
      have huNotPi' : (⟨(r.bridge.getD t (0, 0)).1, hu⟩ : Fin n) ∉ Finset.univ.filter
          fun y : Fin n ↦ ∃ q ∈ rawTasks, y ∈ blossomVertSet n s.blossoms q.1 ∧ y.1 ≠ q.2 := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_exists, not_and]
        intro q hq huQ huNeQ
        rcases (hrawTaskMem q).mp hq with ⟨_, rfl⟩ | hct | hqR
        · exact Finset.disjoint_left.mp (hsubDisjD t htLt j hjLt (hidxsNotJ t ht).1) h1 huQ
        · obtain ⟨t0, ht0, hcase⟩ := (hchildTaskMem q).mp hct
          have ht0Lt := ((hidxsMem t0).mp ht0).1
          rcases hcase with ⟨_, rfl⟩ | ⟨_, rfl⟩
          · by_cases hEq : t = t0
            · rw [← hEq] at huNeQ; exact huNeQ rfl
            · exact Finset.disjoint_left.mp (hsubDisjD t htLt t0 ht0Lt hEq) h1 huQ
          · by_cases hEq : t = t0
            · rw [← hEq] at huQ
              exact Finset.disjoint_left.mp (hsubDisjD t htLt _ hmodLt (hidxsNotJ t ht).2.2) h1 huQ
            · exact Finset.disjoint_left.mp
                (hsubDisjD t htLt _ (Nat.mod_lt _ (by omega))
                  (hidxsPairDisj t ht t0 ht0 hEq).1) h1 huQ
        · exact Finset.disjoint_left.mp (hbDisjRest q hqR) (hVbEq.symm ▸ huInR) huQ
      refine ⟨fun htop ↦ ?_, ⟨_, hu⟩, huInR, huNeW, huNotPi', fun htop ↦ ?_,
        hxFin ▸ hm2, hxFin ▸ hm1, hxFin ▸ hadj.symm, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at htop
        obtain ⟨qt, hqt, heq⟩ := htop; exact hnoTopInnerB x (hVbEq.symm ▸ hxR) hxNeW qt hqt heq
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at htop
        obtain ⟨qt, hqt, heq⟩ := htop; exact hnoTopInnerB _ (hVbEq.symm ▸ huInR) huNeW qt hqt heq
      · have hbiSym : blossomInternalSum n s.blossoms ⟨_, hv⟩ ⟨_, hu⟩ =
            blossomInternalSum n s.blossoms ⟨_, hu⟩ ⟨_, hv⟩ := by
          simp only [blossomInternalSum_eq]
          refine Finset.sum_congr rfl fun k' _ ↦ ?_
          cases s.blossoms.getD k'.1 none <;> simp [and_comm]
        rw [hxFin, hbiSym, Sym2.eq_swap]; dsimp only [n] at *; omega
    · -- Untouched index `i` paired with `t` and `t + 1` (untouched odd bridge):
      have ht1Lt : t + 1 < L := by obtain ⟨mL, hmL⟩ := hoddS; omega
      have hxMate : mate'.getD x.1 none = s.mate.getD x.1 none := by
        rw [hmate'AgreeOutsideIdx x fun t0 ht0 ↦
            ⟨fun h ↦ Finset.disjoint_left.mp
                (hsubDisjD i hi t0 ((hidxsMem t0).mp ht0).1 (hiNotI t0 ht0).1) hxCi h,
              fun h ↦ Finset.disjoint_left.mp
                (hsubDisjD i hi _ (Nat.mod_lt _ (by omega)) (hiNotI t0 ht0).2) hxCi h⟩,
          hpendMate x (by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨(b, w), List.mem_cons_self, hVbEq.symm ▸ hxR, hxNeW⟩)]
      -- Either `x` is matched inside `r.sub[i]` (if `x ≠ base(r.sub[i])`), or across bridge `t`!
      have hfindMate : ∃ w0 : Fin n,
          (w0 ∈ blossomVertSet n s.blossoms (r.sub.getD t 0) ∨
            w0 ∈ blossomVertSet n s.blossoms (r.sub.getD (t + 1) 0)) ∧
          s.mate.getD x.1 none = some w0.1 := by
        by_cases hxBase : x.1 = blossomBase n s.blossoms (r.sub.getD i 0)
        · obtain ⟨hu, hv, h1, h2, _, _, hoddB⟩ := hbridges t htLt
          obtain ⟨he1, he2, hmE⟩ := hoddB htOdd
          obtain ⟨_, _, hsym⟩ := hmValid.2 ⟨_, hu⟩ _ hmE
          have hmod : (t + 1) % L = t + 1 := Nat.mod_eq_of_lt ht1Lt
          rw [hmod] at h2 he2
          rcases hit with rfl | rfl
          · exact ⟨⟨_, hv⟩, Or.inr h2, by rw [hxBase, ← he1]; exact hmE⟩
          · exact ⟨⟨_, hu⟩, Or.inl h1, by rw [hxBase, ← he2]; exact hsym⟩
        · rcases (hsubAct _ (hsubMem i hi)).1 with hlt | ⟨hge, hlt2, hsome⟩
          · have h1 := (mem_blossomVertSet_of_lt hlt x).mp hxCi
            have h2 : blossomBase n s.blossoms (r.sub.getD i 0) = r.sub.getD i 0 := by
              simp only [blossomBase_eq]; rw [ite_eq_left_of_eq_true _ _ (eq_true hlt)]
            omega
          · obtain ⟨ri, hri⟩ := Option.isSome_iff_exists.mp hsome
            have hbaseEq : blossomBase n s.blossoms (r.sub.getD i 0) = ri.base := by
              simp only [blossomBase_eq]
              rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega)), hri]
            have hVi := blossomVertSet_of_some hge hri
            have hinnerI :=
              (hrec ⟨r.sub.getD i 0 - n, by omega⟩ ri hri).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
            obtain ⟨w0, hw0I, hmw0⟩ := hinnerI x (hVi ▸ hxCi) (hbaseEq ▸ hxBase)
            rcases hit with rfl | rfl
            · exact ⟨w0, Or.inl (hVi.symm ▸ hw0I), hmw0⟩
            · exact ⟨w0, Or.inr (hVi.symm ▸ hw0I), hmw0⟩
      obtain ⟨w0, hw0T, hmxw⟩ := hfindMate
      obtain ⟨_, hadj, hsym⟩ := hmValid.2 x w0.1 hmxw
      have hw0InR : w0 ∈ blossomVertFinset n r := by
        rcases hw0T with h | h
        · exact (hpart w0).mpr ⟨_, hsubMem t htLt, h⟩
        · exact (hpart w0).mpr ⟨_, hsubMem (t + 1) ht1Lt, h⟩
      have hw0DisjOf : ∀ k < L, k ≠ t → k ≠ t + 1 →
          w0 ∉ blossomVertSet n s.blossoms (r.sub.getD k 0) := by
        intro k hk hkt hkt1 hwK
        rcases hw0T with h | h
        · exact Finset.disjoint_left.mp (hsubDisjD t htLt k hk hkt.symm) h hwK
        · exact Finset.disjoint_left.mp (hsubDisjD (t + 1) ht1Lt k hk hkt1.symm) h hwK
      have hw0NeW : w0.1 ≠ w := fun hEq ↦
        hw0DisjOf j hjLt htNeJ.symm ht1NeJ.symm (by convert hwInChildJ using 1; exact Fin.ext hEq)
      have hw0Mate : mate'.getD w0.1 none = s.mate.getD w0.1 none := by
        rw [hmate'AgreeOutsideIdx w0 fun t0 ht0 ↦
            ⟨hw0DisjOf t0 ((hidxsMem t0).mp ht0).1 (htNotI t0 ht0).1.symm
                (htNotI t0 ht0).2.2.1.symm,
              hw0DisjOf _ (Nat.mod_lt _ (by omega)) (htNotI t0 ht0).2.1.symm
                (htNotI t0 ht0).2.2.2.symm⟩,
          hpendMate w0 (by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨(b, w), List.mem_cons_self, hVbEq.symm ▸ hw0InR, hw0NeW⟩)]
      have hw0NotPi' : w0 ∉ Finset.univ.filter fun y : Fin n ↦
          ∃ q ∈ rawTasks, y ∈ blossomVertSet n s.blossoms q.1 ∧ y.1 ≠ q.2 := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_exists, not_and]
        intro q hq hw0Q _
        rcases (hrawTaskMem q).mp hq with ⟨_, rfl⟩ | hct | hqR
        · exact hw0DisjOf j hjLt htNeJ.symm ht1NeJ.symm hw0Q
        · obtain ⟨t0, ht0, hcase⟩ := (hchildTaskMem q).mp hct
          have ht0Lt := ((hidxsMem t0).mp ht0).1
          rcases hcase with ⟨_, rfl⟩ | ⟨_, rfl⟩
          · exact hw0DisjOf t0 ht0Lt (htNotI t0 ht0).1.symm (htNotI t0 ht0).2.2.1.symm hw0Q
          · exact hw0DisjOf _ (Nat.mod_lt _ (by omega)) (htNotI t0 ht0).2.1.symm
              (htNotI t0 ht0).2.2.2.symm hw0Q
        · exact Finset.disjoint_left.mp (hbDisjRest q hqR) (hVbEq.symm ▸ hw0InR) hw0Q
      refine ⟨fun htop ↦ ?_, w0, hw0InR, hw0NeW, hw0NotPi', fun htop ↦ ?_,
        hxMate.trans hmxw, hw0Mate.trans hsym, hadj, htightM x w0 hmxw⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at htop
        obtain ⟨qt, hqt, heq⟩ := htop; exact hnoTopInnerB x (hVbEq.symm ▸ hxR) hxNeW qt hqt heq
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at htop
        obtain ⟨qt, hqt, heq⟩ := htop; exact hnoTopInnerB w0 (hVbEq.symm ▸ hw0InR) hw0NeW qt hqt heq

/-- Case `j ≠ 0` of `rerootStep`: rotates `r.sub`/`r.bridge` by `j`, updates `mate` along
`newEdges`, pushes `(childJ, w)` and `childTasks`, and preserves `RerootWorkInv`. -/
theorem rerootStep_preserves_pos {inst : MinWeightPMInst} {s : BlossomState}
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
    (hjPos : 0 < findIdxDefault r.sub (fun c ↦ blossomVerts inst.cost.length bl c w)) :
    let n := inst.cost.length
    let L := r.sub.length
    let j := findIdxDefault r.sub (fun c ↦ blossomVerts n bl c w)
    let childJ := r.sub.getD j 0
    let idxs := rerootIdxs L j
    let newEdges := idxs.map fun t ↦ r.bridge.getD t (0, 0)
    let mate' := applyMatchPairs mate newEdges
    let childTasks := idxs.flatMap fun t ↦
      let e := r.bridge.getD t (0, 0)
      let c1 := r.sub.getD t 0
      let c2 := r.sub.getD ((t + 1) % L) 0
      (if c1 < n then [] else [(c1, e.1)]) ++ (if c2 < n then [] else [(c2, e.2)])
    let r' : BlossomRec :=
      { r with sub := rotateList r.sub j, bridge := rotateList r.bridge j, base := w }
    let bl' := listSet bl (b - n) (some r')
    let tasks' := ((if childJ < n then [] else [(childJ, w)]) ++ childTasks ++ rest).take (2 * n)
    RerootWorkInv inst s topTasks mate' bl' tasks' := by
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
  let L := r.sub.length
  let j := findIdxDefault r.sub fun c ↦ blossomVerts n bl c w
  let childJ := r.sub.getD j 0
  let idxs := rerootIdxs L j
  let newEdges := idxs.map fun t ↦ r.bridge.getD t (0, 0)
  let mate' := applyMatchPairs mate newEdges
  let childTasks := idxs.flatMap fun t ↦
    let e := r.bridge.getD t (0, 0)
    let c1 := r.sub.getD t 0
    let c2 := r.sub.getD ((t + 1) % L) 0
    (if c1 < n then [] else [(c1, e.1)]) ++ (if c2 < n then [] else [(c2, e.2)])
  let r' : BlossomRec :=
    { r with sub := rotateList r.sub j, bridge := rotateList r.bridge j, base := w }
  let bl' := listSet bl (b - n) (some r')
  let rawTasks := (if childJ < n then [] else [(childJ, w)]) ++ childTasks ++ rest
  have hjSpec : j < L ∧ (⟨w, hwLt⟩ : Fin n) ∈ blossomVertSet n s.blossoms childJ := by
    obtain ⟨c0, hc0, hwC0⟩ := (hpart ⟨w, hwLt⟩).mp hwInR
    have hexW : ∃ c ∈ r.sub, blossomVerts n bl c w = true :=
      ⟨c0, hc0, by rw [hvertsEq]; exact (Finset.mem_filter.mp hwC0).2⟩
    obtain ⟨hjLt', hjp, _⟩ := findIdxDefault_spec r.sub (fun c ↦ blossomVerts n bl c w) hexW
    refine ⟨hjLt', ?_⟩
    dsimp only [childJ]; rw [List.getD_eq_getElem _ _ hjLt']
    have hp := hjp hjLt'; rw [hvertsEq] at hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩
  obtain ⟨hjLt, hwInChildJ⟩ := hjSpec
  obtain ⟨hidxsMem, hidxsNd, hidxsNotJ, hidxsPairDisj, hrotOdd, hpartIdx⟩ :=
    rerootIdxs_spec hgeS hoddS hjPos hjLt
  have hsubMem : ∀ i < L, r.sub.getD i 0 ∈ r.sub := fun i hi ↦ by
    rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi
  have hsubDisjD : ∀ i < L, ∀ k < L, i ≠ k →
      Disjoint (blossomVertSet n s.blossoms (r.sub.getD i 0))
        (blossomVertSet n s.blossoms (r.sub.getD k 0)) := fun i hi k hk hik ↦ by
    rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hk]
    exact hsubDisj i hi k hk hik
  have hchildJMem : childJ ∈ r.sub := hsubMem j hjLt
  have hbDisjRest : ∀ q ∈ rest,
      Disjoint (blossomVertSet n s.blossoms b) (blossomVertSet n s.blossoms q.1) := by
    intro q hq
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hq
    exact htDisj 0 (by simp) (i + 1) (by simp; omega) (by omega)
  -- Helper: bridge endpoint membership and disjointness for `newEdges`:
  have hnewEdgesVert : ∀ e ∈ newEdges, ∃ t ∈ idxs, e = r.bridge.getD t (0, 0) ∧
      ∃ (hu : e.1 < n) (hv : e.2 < n),
        (⟨e.1, hu⟩ : Fin n) ∈ blossomVertSet n s.blossoms (r.sub.getD t 0) ∧
        (⟨e.2, hv⟩ : Fin n) ∈ blossomVertSet n s.blossoms (r.sub.getD ((t + 1) % L) 0) ∧
        e.1 ≠ e.2 := by
    intro e he
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp he
    have htLt := ((hidxsMem t).mp ht).1
    obtain ⟨hu, hv, h1, h2, _, _, _⟩ := hbridges t htLt
    have hne : (r.bridge.getD t (0, 0)).1 ≠ (r.bridge.getD t (0, 0)).2 := fun hEq ↦
      Finset.disjoint_left.mp
        (hsubDisjD t htLt ((t + 1) % L) (Nat.mod_lt _ (by omega)) (hidxsNotJ t ht).2.2)
        h1 (by convert h2 using 1; exact Fin.ext hEq)
    exact ⟨t, ht, rfl, hu, hv, h1, h2, hne⟩
  have hnewEdgesDisj : ∀ i (hi : i < newEdges.length) k (hk : k < newEdges.length), i ≠ k →
      (newEdges[i]'hi).1 ≠ (newEdges[k]'hk).1 ∧ (newEdges[i]'hi).1 ≠ (newEdges[k]'hk).2 ∧
      (newEdges[i]'hi).2 ≠ (newEdges[k]'hk).1 ∧ (newEdges[i]'hi).2 ≠ (newEdges[k]'hk).2 := by
    intro i hi k hk hik
    have hi' : i < idxs.length := by simpa [newEdges] using hi
    have hk' : k < idxs.length := by simpa [newEdges] using hk
    have htNe : idxs[i]'hi' ≠ idxs[k]'hk' := fun heq ↦
      hik (congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hidxsNd)
        (a₁ := ⟨i, hi'⟩) (a₂ := ⟨k, hk'⟩) heq))
    have ht1Mem : idxs[i]'hi' ∈ idxs := List.getElem_mem hi'
    have ht2Mem : idxs[k]'hk' ∈ idxs := List.getElem_mem hk'
    have ht1Lt := ((hidxsMem _).mp ht1Mem).1
    have ht2Lt := ((hidxsMem _).mp ht2Mem).1
    obtain ⟨hu1, hv1, h11, h12, _, _, _⟩ := hbridges _ ht1Lt
    obtain ⟨hu2, hv2, h21, h22, _, _, _⟩ := hbridges _ ht2Lt
    obtain ⟨hd1, hd2, hd3⟩ := hidxsPairDisj _ ht1Mem _ ht2Mem htNe
    have hgetI : newEdges[i]'hi = r.bridge.getD (idxs[i]'hi') (0, 0) := by simp [newEdges]
    have hgetK : newEdges[k]'hk = r.bridge.getD (idxs[k]'hk') (0, 0) := by simp [newEdges]
    rw [hgetI, hgetK]
    refine ⟨fun hEq ↦ Finset.disjoint_left.mp (hsubDisjD _ ht1Lt _ ht2Lt htNe) h11
        (by convert h21 using 1; exact Fin.ext hEq),
      fun hEq ↦ Finset.disjoint_left.mp
        (hsubDisjD _ ht1Lt _ (Nat.mod_lt _ (by omega)) hd1) h11
        (by convert h22 using 1; exact Fin.ext hEq),
      fun hEq ↦ Finset.disjoint_left.mp
        (hsubDisjD _ (Nat.mod_lt _ (by omega)) _ ht2Lt hd2) h12
        (by convert h21 using 1; exact Fin.ext hEq),
      fun hEq ↦ Finset.disjoint_left.mp
        (hsubDisjD _ (Nat.mod_lt _ (by omega)) _ (Nat.mod_lt _ (by omega)) hd3) h12
        (by convert h22 using 1; exact Fin.ext hEq)⟩
  have hmate'OfIdx : ∀ t ∈ idxs,
      let e := r.bridge.getD t (0, 0)
      mate'.getD e.1 none = some e.2 ∧ mate'.getD e.2 none = some e.1 := by
    intro t ht
    have htLt := ((hidxsMem t).mp ht).1
    obtain ⟨hu, hv, _, _, _, _, _⟩ := hbridges t htLt
    exact applyMatchPairs_getD_of_mem hnewEdgesDisj
      (fun e he ↦ by obtain ⟨_, _, _, _, _, _, _, hne⟩ := hnewEdgesVert e he; exact hne)
      (List.mem_map.mpr ⟨t, ht, rfl⟩) (hmLen.symm ▸ hu) (hmLen.symm ▸ hv)
  have hmate'AgreeOutsideIdx : ∀ x : Fin n,
      (∀ t ∈ idxs, x ∉ blossomVertSet n s.blossoms (r.sub.getD t 0) ∧
        x ∉ blossomVertSet n s.blossoms (r.sub.getD ((t + 1) % L) 0)) →
      mate'.getD x.1 none = mate.getD x.1 none := by
    intro x hnot
    refine applyMatchPairs_getD_of_not_mem (hmLen.symm ▸ x.isLt) fun e he ↦ ?_
    obtain ⟨t, ht, rfl, hu, hv, h1, h2, _⟩ := hnewEdgesVert e he
    obtain ⟨hn1, hn2⟩ := hnot t ht
    exact ⟨fun hEq ↦ hn1 (by convert h1 using 1; exact Fin.ext hEq.symm),
      fun hEq ↦ hn2 (by convert h2 using 1; exact Fin.ext hEq.symm)⟩
  have hmate'AgreeOfOutOrW : ∀ x : Fin n,
      x ∉ blossomVertSet n s.blossoms b ∨ x.1 = w → mate'.getD x.1 none = mate.getD x.1 none := by
    intro x hcond
    refine hmate'AgreeOutsideIdx x fun t ht ↦ ?_
    have htLt := ((hidxsMem t).mp ht).1
    have hmod := Nat.mod_lt (t + 1) (by omega : 0 < L)
    rcases hcond with hxOut | rfl
    · exact ⟨fun h1 ↦ hxOut (hVbEq.symm ▸ (hsubAct _ (hsubMem t htLt)).2.1 h1),
        fun h2 ↦ hxOut (hVbEq.symm ▸ (hsubAct _ (hsubMem _ hmod)).2.1 h2)⟩
    · exact ⟨fun h1 ↦ Finset.disjoint_left.mp (hsubDisjD t htLt j hjLt (hidxsNotJ t ht).1) h1
          (by convert hwInChildJ using 1),
        fun h2 ↦ Finset.disjoint_left.mp (hsubDisjD _ hmod j hjLt (hidxsNotJ t ht).2.1) h2
          (by convert hwInChildJ using 1)⟩
  -- Characterize membership in `childTasks` and `rawTasks`:
  have hchildTaskMem : ∀ q, q ∈ childTasks ↔
      ∃ t ∈ idxs,
        let e := r.bridge.getD t (0, 0)
        (n ≤ r.sub.getD t 0 ∧ q = (r.sub.getD t 0, e.1)) ∨
        (n ≤ r.sub.getD ((t + 1) % L) 0 ∧ q = (r.sub.getD ((t + 1) % L) 0, e.2)) := by
    intro q
    simp only [childTasks, List.mem_flatMap, List.mem_append]
    refine exists_congr fun t ↦ and_congr_right fun _ ↦ ?_
    constructor
    · rintro (h1 | h2)
      · split_ifs at h1 with hc1
        · cases h1
        · exact Or.inl ⟨by omega, List.mem_singleton.mp h1⟩
      · split_ifs at h2 with hc2
        · cases h2
        · exact Or.inr ⟨by omega, List.mem_singleton.mp h2⟩
    · rintro (⟨hge, rfl⟩ | ⟨hge, rfl⟩)
      · left; rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega))]
        exact List.mem_singleton_self _
      · right; rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega))]
        exact List.mem_singleton_self _
  have hrawTaskMem : ∀ q, q ∈ rawTasks ↔
      (n ≤ childJ ∧ q = (childJ, w)) ∨ q ∈ childTasks ∨ q ∈ rest := by
    intro q
    simp only [rawTasks, List.mem_append]
    constructor
    · rintro ((h1 | h2) | h3)
      · split_ifs at h1 with hcJ
        · cases h1
        · exact Or.inl ⟨by omega, List.mem_singleton.mp h1⟩
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr h3)
    · rintro (⟨hge, rfl⟩ | h2 | h3)
      · left; left; rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega))]
        exact List.mem_singleton_self _
      · left; right; exact h2
      · right; exact h3
  have hrawValid : ∀ q ∈ rawTasks,
      n ≤ q.1 ∧ q.1 < 2 * n ∧ (s.blossoms.getD (q.1 - n) none).isSome = true ∧
      (∃ hw : q.2 < n, (⟨q.2, hw⟩ : Fin n) ∈ blossomVertSet n s.blossoms q.1) ∧
      (∃ q0 ∈ topTasks, blossomVertSet n s.blossoms q.1 ⊆ blossomVertSet n s.blossoms q0.1) := by
    intro q hq
    rcases (hrawTaskMem q).mp hq with ⟨hgeJ, rfl⟩ | hct | hqR
    · rcases (hsubAct childJ hchildJMem).1 with hlt | ⟨hge, hlt2, hsome⟩
      · omega
      · exact ⟨hge, hlt2, hsome, ⟨hwLt, hwInChildJ⟩,
          ⟨q0, hq0Top, (hVbEq.symm ▸ (hsubAct childJ hchildJMem).2.1).trans hbSubQ0⟩⟩
    · obtain ⟨t, ht, hcase⟩ := (hchildTaskMem q).mp hct
      have htLt := ((hidxsMem t).mp ht).1
      obtain ⟨hu, hv, h1, h2, _, _, _⟩ := hbridges t htLt
      rcases hcase with ⟨hge1, rfl⟩ | ⟨hge2, rfl⟩
      · rcases (hsubAct _ (hsubMem t htLt)).1 with hlt | ⟨hge, hlt2, hsome⟩
        · omega
        · exact ⟨hge, hlt2, hsome, ⟨hu, h1⟩,
            ⟨q0, hq0Top, (hVbEq.symm ▸ (hsubAct _ (hsubMem t htLt)).2.1).trans hbSubQ0⟩⟩
      · have hmod := Nat.mod_lt (t + 1) (by omega : 0 < L)
        rcases (hsubAct _ (hsubMem _ hmod)).1 with hlt | ⟨hge, hlt2, hsome⟩
        · omega
        · exact ⟨hge, hlt2, hsome, ⟨hv, h2⟩,
            ⟨q0, hq0Top, (hVbEq.symm ▸ (hsubAct _ (hsubMem _ hmod)).2.1).trans hbSubQ0⟩⟩
    · exact htValid q (List.mem_cons_of_mem _ hqR)
  have hrawDisj : ∀ i (hi : i < rawTasks.length) k (hk : k < rawTasks.length), i ≠ k →
      Disjoint (blossomVertSet n s.blossoms (rawTasks[i]'hi).1)
        (blossomVertSet n s.blossoms (rawTasks[k]'hk).1) := by
    let R : (ℕ × ℕ) → (ℕ × ℕ) → Prop := fun q1 q2 ↦
      Disjoint (blossomVertSet n s.blossoms q1.1) (blossomVertSet n s.blossoms q2.1)
    have hpwRest : rest.Pairwise R := by
      rw [List.pairwise_iff_getElem]
      intro i k hi hk hlt
      exact htDisj (i + 1) (by simp; omega) (k + 1) (by simp; omega) (by omega)
    have hpwChild : childTasks.Pairwise R := by
      dsimp only [childTasks]
      rw [List.pairwise_flatMap]
      refine ⟨fun t ht ↦ ?_, ?_⟩
      · have htLt := ((hidxsMem t).mp ht).1
        have hmod := Nat.mod_lt (t + 1) (by omega : 0 < L)
        rw [List.pairwise_append]
        refine ⟨by split_ifs <;> simp, by split_ifs <;> simp, fun q1 hq1 q2 hq2 ↦ ?_⟩
        split_ifs at hq1 hq2
        · cases hq1
        · cases hq1
        · cases hq2
        · rw [List.mem_singleton.mp hq1, List.mem_singleton.mp hq2]
          exact hsubDisjD t htLt _ hmod (hidxsNotJ t ht).2.2
      · rw [List.pairwise_iff_getElem]
        intro i1 i2 hi1 hi2 hlt q1 hq1 q2 hq2
        have htNe : idxs[i1]'hi1 ≠ idxs[i2]'hi2 := fun heq ↦
          (Nat.ne_of_lt hlt) (congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hidxsNd)
            (a₁ := ⟨i1, hi1⟩) (a₂ := ⟨i2, hi2⟩) heq))
        have ht1M := List.getElem_mem hi1
        have ht2M := List.getElem_mem hi2
        have ht1Lt := ((hidxsMem _).mp ht1M).1
        have ht2Lt := ((hidxsMem _).mp ht2M).1
        obtain ⟨hd1, hd2, hd3⟩ := hidxsPairDisj _ ht1M _ ht2M htNe
        have hq1E : q1.1 = r.sub.getD (idxs[i1]'hi1) 0 ∨
            q1.1 = r.sub.getD ((idxs[i1]'hi1 + 1) % L) 0 := by
          rcases List.mem_append.mp hq1 with h | h
          · split_ifs at h with hc
            · cases h
            · rw [List.mem_singleton.mp h]; exact Or.inl rfl
          · split_ifs at h with hc
            · cases h
            · rw [List.mem_singleton.mp h]; exact Or.inr rfl
        have hq2E : q2.1 = r.sub.getD (idxs[i2]'hi2) 0 ∨
            q2.1 = r.sub.getD ((idxs[i2]'hi2 + 1) % L) 0 := by
          rcases List.mem_append.mp hq2 with h | h
          · split_ifs at h with hc
            · cases h
            · rw [List.mem_singleton.mp h]; exact Or.inl rfl
          · split_ifs at h with hc
            · cases h
            · rw [List.mem_singleton.mp h]; exact Or.inr rfl
        dsimp only [R]
        rcases hq1E with h1 | h1 <;> rcases hq2E with h2 | h2 <;> rw [h1, h2]
        · exact hsubDisjD _ ht1Lt _ ht2Lt htNe
        · exact hsubDisjD _ ht1Lt _ (Nat.mod_lt _ (by omega)) hd1
        · exact hsubDisjD _ (Nat.mod_lt _ (by omega)) _ ht2Lt hd2
        · exact hsubDisjD _ (Nat.mod_lt _ (by omega)) _ (Nat.mod_lt _ (by omega)) hd3
    have hpwRaw : rawTasks.Pairwise R := by
      dsimp only [rawTasks]
      rw [List.pairwise_append, List.pairwise_append]
      refine ⟨⟨by split_ifs <;> simp, hpwChild, fun q1 hq1 q2 hq2 ↦ ?_⟩, hpwRest,
        fun q1 hq1 q2 hq2 ↦ ?_⟩
      · split_ifs at hq1
        · cases hq1
        · rw [List.mem_singleton.mp hq1]
          obtain ⟨t, ht, hcase⟩ := (hchildTaskMem q2).mp hq2
          have htLt := ((hidxsMem t).mp ht).1
          rcases hcase with ⟨_, rfl⟩ | ⟨_, rfl⟩
          · exact hsubDisjD j hjLt t htLt (hidxsNotJ t ht).1.symm
          · exact hsubDisjD j hjLt _ (Nat.mod_lt _ (by omega)) (hidxsNotJ t ht).2.1.symm
      · have hq1SubB : blossomVertSet n s.blossoms q1.1 ⊆ blossomVertSet n s.blossoms b := by
          rcases List.mem_append.mp hq1 with h1 | h2
          · split_ifs at h1
            · cases h1
            · rw [List.mem_singleton.mp h1]
              exact hVbEq.symm ▸ (hsubAct childJ hchildJMem).2.1
          · obtain ⟨t, ht, hcase⟩ := (hchildTaskMem q1).mp h2
            have htLt := ((hidxsMem t).mp ht).1
            rcases hcase with ⟨_, rfl⟩ | ⟨_, rfl⟩
            · exact hVbEq.symm ▸ (hsubAct _ (hsubMem t htLt)).2.1
            · exact hVbEq.symm ▸ (hsubAct _ (hsubMem _ (Nat.mod_lt _ (by omega)))).2.1
        exact Disjoint.mono_left hq1SubB (hbDisjRest q2 hq2)
    exact pairwise_to_indexed (fun _ _ h ↦ h.symm) hpwRaw
  have hrawLen : rawTasks.length < n :=
    length_disj_tasks_lt hrunOrig (fun q hq ↦ ⟨(hrawValid q hq).1, (hrawValid q hq).2.1,
      (hrawValid q hq).2.2.1⟩) hrawDisj
  have htasksEq : rawTasks.take (2 * n) = rawTasks := List.take_of_length_le (by omega)
  have hm'Len : mate'.length = n := by dsimp only [mate']; rw [applyMatchPairs_length, hmLen]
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
  have hsubOfRawNotRest : ∀ q ∈ rawTasks, q ∉ rest →
      blossomVertSet n s.blossoms q.1 ⊂ blossomVertSet n s.blossoms b := by
    intro q hq hqNotR
    rcases (hrawTaskMem q).mp hq with ⟨_, rfl⟩ | hct | hqR
    · exact hVbEq.symm ▸ (hsubAct childJ hchildJMem).2
    · obtain ⟨t, ht, hcase⟩ := (hchildTaskMem q).mp hct
      have htLt := ((hidxsMem t).mp ht).1
      rcases hcase with ⟨_, rfl⟩ | ⟨_, rfl⟩
      · exact hVbEq.symm ▸ (hsubAct _ (hsubMem t htLt)).2
      · exact hVbEq.symm ▸ (hsubAct _ (hsubMem _ (Nat.mod_lt _ (by omega)))).2
    · exact absurd hqR hqNotR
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
    · have hss := hsubOfRawNotRest q hq hqR
      refine ⟨fun hEq ↦ ?_, hsome, (b, w), List.mem_cons_self, hsub.trans hss.1⟩
      have hEq' : n + k.1 = b := by omega
      rw [hEq'] at hsub; exact hss.2 hsub
  have hpiSub : ∀ x : Fin n,
      (∃ q ∈ rawTasks, x ∈ blossomVertSet n s.blossoms q.1 ∧ x.1 ≠ q.2) →
      (∃ q ∈ ((b, w) :: rest), x ∈ blossomVertSet n s.blossoms q.1 ∧ x.1 ≠ q.2) := by
    rintro x ⟨q, hq, hxQ, hxNe⟩
    by_cases hqR : q ∈ rest
    · exact ⟨q, List.mem_cons_of_mem _ hqR, hxQ, hxNe⟩
    · have hxB : x ∈ blossomVertSet n s.blossoms b := (hsubOfRawNotRest q hq hqR).1 hxQ
      rcases (hrawTaskMem q).mp hq with ⟨_, rfl⟩ | hct | hqR'
      · exact ⟨(b, w), List.mem_cons_self, hxB, hxNe⟩
      · obtain ⟨t, ht, hcase⟩ := (hchildTaskMem q).mp hct
        have htLt := ((hidxsMem t).mp ht).1
        have hxNeW : x.1 ≠ w := by
          intro hEq
          rcases hcase with ⟨_, rfl⟩ | ⟨_, rfl⟩
          · exact Finset.disjoint_left.mp (hsubDisjD t htLt j hjLt (hidxsNotJ t ht).1) hxQ
              (by convert hwInChildJ using 1; exact Fin.ext hEq)
          · exact Finset.disjoint_left.mp
              (hsubDisjD _ (Nat.mod_lt _ (by omega)) j hjLt (hidxsNotJ t ht).2.1) hxQ
              (by convert hwInChildJ using 1; exact Fin.ext hEq)
        exact ⟨(b, w), List.mem_cons_self, hxB, hxNeW⟩
      · exact absurd hqR' hqR
  have hpiDiff : ∀ x : Fin n,
      (∃ q ∈ ((b, w) :: rest), x ∈ blossomVertSet n s.blossoms q.1 ∧ x.1 ≠ q.2) →
      ¬ (∃ q ∈ rawTasks, x ∈ blossomVertSet n s.blossoms q.1 ∧ x.1 ≠ q.2) →
      x ∈ blossomVertSet n s.blossoms b ∧ x.1 ≠ w := by
    rintro x ⟨q, hq, hxQ, hxNe⟩ hnot
    rcases List.mem_cons.mp hq with rfl | hqR
    · exact ⟨hxQ, hxNe⟩
    · exact (hnot ⟨q, (hrawTaskMem q).mpr (Or.inr (Or.inr hqR)), hxQ, hxNe⟩).elim
  have heffEq : ∀ c, ¬ blossomVertSet n s.blossoms c ⊂ blossomVertSet n s.blossoms b →
      effBase n rawTasks bl' c = effBase n ((b, w) :: rest) bl c := by
    intro c hcNotSS
    by_cases hcb : c = b
    · rw [hcb]
      rw [effBase_eq_of_mem hneOld htDisj List.mem_cons_self, effBase_eq_of_not_mem]
      · simp only [blossomBase_eq]
        rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega)), hbl'Get ⟨b - n, hbnLt⟩,
          ite_eq_left_of_eq_true _ _ (eq_true rfl)]
      · intro q hq heq
        by_cases hqR : q ∈ rest
        · obtain ⟨x, hx⟩ := activeBlossom_nonempty hrunOrig (Or.inr ⟨hbGe, hbLt2, hbSomeS⟩)
          exact Finset.disjoint_left.mp (hbDisjRest q hqR) hx (heq ▸ hx)
        · have hss := hsubOfRawNotRest q hq hqR
          rw [heq] at hss; exact hss.2 Finset.Subset.rfl
    · by_cases hcRest : ∃ q ∈ rest, q.1 = c
      · obtain ⟨q, hqR, rfl⟩ := hcRest
        rw [effBase_eq_of_mem hneRaw hrawDisj ((hrawTaskMem q).mpr (Or.inr (Or.inr hqR))),
          effBase_eq_of_mem hneOld htDisj (List.mem_cons_of_mem _ hqR)]
      · push Not at hcRest
        have hcNotRaw : ∀ q ∈ rawTasks, q.1 ≠ c := by
          intro q hq heq
          by_cases hqR : q ∈ rest
          · exact hcRest q hqR heq
          · exact hcNotSS (heq ▸ hsubOfRawNotRest q hq hqR)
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
  have hnoTopInnerB : ∀ x : Fin n, x ∈ blossomVertSet n s.blossoms b → x.1 ≠ w →
      ∀ qt ∈ topTasks, x.1 ≠ qt.2 := by
    intro x hxB hxNe qt hqt heq
    have hwEq := hTopCompat (b, w) List.mem_cons_self qt hqt (heq ▸ x.isLt)
      (by convert hxB using 1; exact Fin.ext heq.symm)
    exact hxNe (heq.trans hwEq.symm)
  -- `effBase` on `childJ`, on `t ∈ idxs` / `(t+1)%L`, and on untouched indices:
  have heffChildJ : effBase n rawTasks bl' childJ = w := by
    by_cases hcLt : childJ < n
    · rw [effBase_eq_of_not_mem]
      · simp only [blossomBase_eq]; rw [ite_eq_left_of_eq_true _ _ (eq_true hcLt)]
        exact ((mem_blossomVertSet_of_lt hcLt ⟨w, hwLt⟩).mp hwInChildJ).symm
      · intro q hq heq; have := (hrawValid q hq).1; omega
    · exact effBase_eq_of_mem hneRaw hrawDisj ((hrawTaskMem _).mpr (Or.inl ⟨by omega, rfl⟩))
  have heffOfIdx : ∀ t ∈ idxs,
      effBase n rawTasks bl' (r.sub.getD t 0) = (r.bridge.getD t (0, 0)).1 ∧
      effBase n rawTasks bl' (r.sub.getD ((t + 1) % L) 0) = (r.bridge.getD t (0, 0)).2 := by
    intro t ht
    have htLt := ((hidxsMem t).mp ht).1
    have hmod := Nat.mod_lt (t + 1) (by omega : 0 < L)
    obtain ⟨hu, hv, h1, h2, _, _, _⟩ := hbridges t htLt
    constructor
    · by_cases hcLt : r.sub.getD t 0 < n
      · rw [effBase_eq_of_not_mem]
        · simp only [blossomBase_eq]; rw [ite_eq_left_of_eq_true _ _ (eq_true hcLt)]
          exact ((mem_blossomVertSet_of_lt hcLt ⟨_, hu⟩).mp h1).symm
        · intro q hq heq; have := (hrawValid q hq).1; omega
      · exact effBase_eq_of_mem hneRaw hrawDisj
          ((hrawTaskMem _).mpr (Or.inr (Or.inl ((hchildTaskMem _).mpr
            ⟨t, ht, Or.inl ⟨by omega, rfl⟩⟩))))
    · by_cases hcLt : r.sub.getD ((t + 1) % L) 0 < n
      · rw [effBase_eq_of_not_mem]
        · simp only [blossomBase_eq]; rw [ite_eq_left_of_eq_true _ _ (eq_true hcLt)]
          exact ((mem_blossomVertSet_of_lt hcLt ⟨_, hv⟩).mp h2).symm
        · intro q hq heq; have := (hrawValid q hq).1; omega
      · exact effBase_eq_of_mem hneRaw hrawDisj
          ((hrawTaskMem _).mpr (Or.inr (Or.inl ((hchildTaskMem _).mpr
            ⟨t, ht, Or.inr ⟨by omega, rfl⟩⟩))))
  have heffUntouched : ∀ i < L, i ≠ j → (∀ t ∈ idxs, i ≠ t ∧ i ≠ (t + 1) % L) →
      effBase n rawTasks bl' (r.sub.getD i 0) = blossomBase n s.blossoms (r.sub.getD i 0) := by
    intro i hi hij hnotI
    rw [effBase_eq_of_not_mem]
    · simp only [blossomBase_eq]
      split_ifs with hlt
      · rfl
      · have hact := (hsubAct _ (hsubMem i hi)).1
        have hlt2 := lt_two_mul_of_isActiveBlossom hact
        have hneB : r.sub.getD i 0 ≠ b := fun hEq ↦
          hnotSelf (hbEqAdd.symm ▸ (hEq ▸ hsubMem i hi))
        have hgetEq : bl'.getD (r.sub.getD i 0 - n) none =
            s.blossoms.getD (r.sub.getD i 0 - n) none := by
          rw [hbl'Get ⟨r.sub.getD i 0 - n, by omega⟩,
            ite_eq_right_of_eq_false _ _ (eq_false (by dsimp only [n] at *; omega))]
          rcases hact with h1 | ⟨_, _, hsome⟩
          · omega
          · exact hpendBl ⟨r.sub.getD i 0 - n, by omega⟩ (by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              refine ⟨hsome, (b, w), List.mem_cons_self, ?_⟩
              have hadd : n + (r.sub.getD i 0 - n) = r.sub.getD i 0 := by omega
              rw [hadd]; exact hVbEq.symm ▸ (hsubAct _ (hsubMem i hi)).2.1)
        rw [hgetEq]
    · intro q hq heq
      obtain ⟨x, hx⟩ := activeBlossom_nonempty hrunOrig (hsubAct _ (hsubMem i hi)).1
      rcases (hrawTaskMem q).mp hq with ⟨_, rfl⟩ | hct | hqR
      · dsimp only [childJ] at heq
        exact Finset.disjoint_left.mp (hsubDisjD i hi j hjLt hij) hx (heq ▸ hx)
      · obtain ⟨t, ht, hcase⟩ := (hchildTaskMem q).mp hct
        have htLt := ((hidxsMem t).mp ht).1
        rcases hcase with ⟨_, rfl⟩ | ⟨_, rfl⟩
        · dsimp only at heq
          exact Finset.disjoint_left.mp (hsubDisjD i hi t htLt (hnotI t ht).1) hx (heq ▸ hx)
        · dsimp only at heq
          exact Finset.disjoint_left.mp
            (hsubDisjD i hi _ (Nat.mod_lt _ (by omega)) (hnotI t ht).2) hx (heq ▸ hx)
      · exact Finset.disjoint_left.mp (hbDisjRest q hqR)
          (hVbEq.symm ▸ (hsubAct _ (hsubMem i hi)).2.1 hx) (heq ▸ hx)
  have hdoneB : RerootDoneRec inst s topTasks mate' bl' rawTasks ⟨b - n, hbnLt⟩ r' :=
    rerootStep_pos_doneB hrunOrig hinvOrig hrS hbGe hbnLt hVbEq hwLt hwInR hjPos hjLt
      hwInChildJ hbDisjRest hmate'OfIdx hmate'AgreeOutsideIdx hmate'AgreeOfOutOrW
      hchildTaskMem hrawTaskMem hnoTopInnerB heffChildJ heffOfIdx heffUntouched
  -- Assemble `RerootWorkInv` on `rawTasks`:
  dsimp only
  rw [show ((if childJ < n then [] else [(childJ, w)]) ++ childTasks ++ rest).take (2 * n) =
    rawTasks from htasksEq]
  refine ⟨hm'Len, hbl'Len, hsame', hrawValid, hrawDisj, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
    obtain ⟨hkNe, hkOld⟩ := hpendKSub k hk
    rw [hbl'Get k, ite_eq_right_of_eq_false _ _ (eq_false hkNe)]
    exact hpendBl k (by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hkOld)
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    obtain ⟨q, hq, hxQ, hxNe⟩ := hx
    have hagree : mate'.getD x.1 none = mate.getD x.1 none := by
      refine applyMatchPairs_getD_of_not_mem (hmLen.symm ▸ x.isLt) fun e he ↦ ?_
      obtain ⟨t, ht, rfl, hu, hv, h1, h2, _⟩ := hnewEdgesVert e he
      have htLt := ((hidxsMem t).mp ht).1
      have hmodLt := Nat.mod_lt (t + 1) (by omega : 0 < L)
      rcases (hrawTaskMem q).mp hq with ⟨_, rfl⟩ | hct | hqR
      · exact ⟨fun hEq ↦ Finset.disjoint_left.mp (hsubDisjD j hjLt t htLt (hidxsNotJ t ht).1.symm)
            hxQ (by convert h1 using 1; exact Fin.ext hEq.symm),
          fun hEq ↦ Finset.disjoint_left.mp (hsubDisjD j hjLt _ hmodLt (hidxsNotJ t ht).2.1.symm)
            hxQ (by convert h2 using 1; exact Fin.ext hEq.symm)⟩
      · obtain ⟨t0, ht0, hcase⟩ := (hchildTaskMem q).mp hct
        have ht0Lt := ((hidxsMem t0).mp ht0).1
        have hmod0Lt := Nat.mod_lt (t0 + 1) (by omega : 0 < L)
        rcases hcase with ⟨_, rfl⟩ | ⟨_, rfl⟩
        · constructor
          · intro hEq
            by_cases hEqT : t0 = t
            · rw [hEqT] at hxNe; exact hxNe hEq.symm
            · exact Finset.disjoint_left.mp (hsubDisjD t0 ht0Lt t htLt hEqT) hxQ
                (by convert h1 using 1; exact Fin.ext hEq.symm)
          · intro hEq
            by_cases hEqT : t0 = t
            · rw [hEqT] at hxQ
              exact Finset.disjoint_left.mp (hsubDisjD t htLt _ hmodLt (hidxsNotJ t ht).2.2) hxQ
                (by convert h2 using 1; exact Fin.ext hEq.symm)
            · exact Finset.disjoint_left.mp
                (hsubDisjD t0 ht0Lt _ hmodLt (hidxsPairDisj t0 ht0 t ht hEqT).1) hxQ
                (by convert h2 using 1; exact Fin.ext hEq.symm)
        · constructor
          · intro hEq
            by_cases hEqT : t0 = t
            · rw [hEqT] at hxQ
              exact Finset.disjoint_left.mp (hsubDisjD t htLt _ hmodLt (hidxsNotJ t ht).2.2)
                (by convert h1 using 1; exact Fin.ext hEq.symm) hxQ
            · exact Finset.disjoint_left.mp
                (hsubDisjD _ hmod0Lt t htLt (hidxsPairDisj t0 ht0 t ht hEqT).2.1) hxQ
                (by convert h1 using 1; exact Fin.ext hEq.symm)
          · intro hEq
            by_cases hEqT : t0 = t
            · rw [hEqT] at hxNe; exact hxNe hEq.symm
            · exact Finset.disjoint_left.mp
                (hsubDisjD _ hmod0Lt _ hmodLt (hidxsPairDisj t0 ht0 t ht hEqT).2.2) hxQ
                (by convert h2 using 1; exact Fin.ext hEq.symm)
      · exact ⟨fun hEq ↦ Finset.disjoint_left.mp (hbDisjRest q hqR)
            (hVbEq.symm ▸ (hsubAct _ (hsubMem t htLt)).2.1 h1)
            (by convert hxQ using 1; exact Fin.ext hEq),
          fun hEq ↦ Finset.disjoint_left.mp (hbDisjRest q hqR)
            (hVbEq.symm ▸ (hsubAct _ (hsubMem _ hmodLt)).2.1 h2)
            (by convert hxQ using 1; exact Fin.ext hEq)⟩
    rw [hagree]
    exact hpendMate x (by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact hpiSub x ⟨q, hq, hxQ, hxNe⟩)
  · intro x hxOut
    have hxNotB : x ∉ blossomVertSet n s.blossoms b := fun hxB ↦
      hxOut (Finset.mem_filter.mpr ⟨Finset.mem_univ x, q0, hq0Top, hbSubQ0 hxB⟩)
    rw [hmate'AgreeOfOutOrW x (Or.inl hxNotB)]
    exact houtMate x hxOut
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
    rcases (hrawTaskMem q).mp hq with ⟨_, rfl⟩ | hct | hqR
    · exact hTopCompat (b, w) List.mem_cons_self qt hqt hwt
        (hVbEq.symm ▸ (hsubAct childJ hchildJMem).2.1 hmem)
    · exfalso
      obtain ⟨t, ht, hcase⟩ := (hchildTaskMem q).mp hct
      have htLt := ((hidxsMem t).mp ht).1
      have hqtInB : (⟨qt.2, hwt⟩ : Fin n) ∈ blossomVertSet n s.blossoms b := by
        rcases hcase with ⟨_, rfl⟩ | ⟨_, rfl⟩
        · exact hVbEq.symm ▸ (hsubAct _ (hsubMem t htLt)).2.1 hmem
        · exact hVbEq.symm ▸ (hsubAct _ (hsubMem _ (Nat.mod_lt _ (by omega)))).2.1 hmem
      have hwEq := hTopCompat (b, w) List.mem_cons_self qt hqt hwt hqtInB
      have hqtInJ : (⟨qt.2, hwt⟩ : Fin n) ∈ blossomVertSet n s.blossoms childJ := by
        convert hwInChildJ using 1; exact Fin.ext hwEq.symm
      rcases hcase with ⟨_, rfl⟩ | ⟨_, rfl⟩
      · exact Finset.disjoint_left.mp (hsubDisjD t htLt j hjLt (hidxsNotJ t ht).1) hmem hqtInJ
      · exact Finset.disjoint_left.mp
          (hsubDisjD _ (Nat.mod_lt _ (by omega)) j hjLt (hidxsNotJ t ht).2.1) hmem hqtInJ
    · exact hTopCompat q (List.mem_cons_of_mem _ hqR) qt hqt hwt hmem
  · intro q hq k0 r0 hk0Bl' hk0NotPend' hb0Lt hb0InQ
    by_cases hk0B : k0.1 = b - n
    · rw [hbl'Get k0, ite_eq_left_of_eq_true _ _ (eq_true hk0B)] at hk0Bl'
      injection hk0Bl' with hr0Eq; subst hr0Eq
      rcases (hrawTaskMem q).mp hq with ⟨_, rfl⟩ | hct | hqR
      · rfl
      · exfalso
        obtain ⟨t, ht, hcase⟩ := (hchildTaskMem q).mp hct
        have htLt := ((hidxsMem t).mp ht).1
        rcases hcase with ⟨_, rfl⟩ | ⟨_, rfl⟩
        · exact Finset.disjoint_left.mp (hsubDisjD t htLt j hjLt (hidxsNotJ t ht).1)
            hb0InQ (by convert hwInChildJ using 1)
        · exact Finset.disjoint_left.mp
            (hsubDisjD _ (Nat.mod_lt _ (by omega)) j hjLt (hidxsNotJ t ht).2.1)
            hb0InQ (by convert hwInChildJ using 1)
      · exact (Finset.disjoint_left.mp (hbDisjRest q hqR) (by convert hwInB using 1) hb0InQ).elim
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
            Or.inr ⟨Nat.le_add_right n k0.1, by omega, by
              rw [Nat.add_sub_cancel_left, hk0S]; rfl⟩
          have hk0SS : blossomVertSet n s.blossoms (n + k0.1) ⊂ blossomVertFinset n r := by
            rw [Finset.ssubset_iff_subset_ne]
            refine ⟨hVbEq ▸ hk0SubQ1, fun heq ↦ hk0B ?_⟩
            have := hlam.2.1 (n + k0.1) b hactK0 (Or.inr ⟨hbGe, hbLt2, hbSomeS⟩)
              (heq.trans hVbEq.symm)
            omega
          obtain ⟨c, hcSub, hk0SubC⟩ := hmaxSub (n + k0.1) hactK0 hk0SS
          have hVk0 := blossomVertSet_of_some (Nat.le_add_right n k0.1)
            (by rw [Nat.add_sub_cancel_left]; exact hk0S)
          obtain ⟨_, hb0InR0, _⟩ := (hrec k0 r0 hk0S).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
          have hb0InC : (⟨r0.base, hb0Lt⟩ : Fin n) ∈ blossomVertSet n s.blossoms c :=
            hk0SubC (hVk0.symm ▸ hb0InR0)
          have hgeC : n ≤ c := by
            by_contra hlt; push Not at hlt
            have hcard := Finset.card_le_card hk0SubC
            rw [blossomVertSet_singleton hlt, hVk0] at hcard
            have hge3 := (hrec k0 r0 hk0S).2.2.2.2.1
            simp at hcard; dsimp only [n] at hcard; omega
          have hnotInRawC : ∀ q' ∈ rawTasks, q'.1 ≠ c := by
            intro q' hq' heq
            apply hk0NotPend'
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨by rw [hk0S]; rfl, q', hq', heq.symm ▸ hk0SubC⟩
          obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hcSub
          rcases (hrawTaskMem q).mp hq with ⟨_, rfl⟩ | hct | hqR
          · have hij : i ≠ j := fun hEq ↦ hnotInRawC (childJ, w) hq (by
              dsimp only [childJ]; rw [List.getD_eq_getElem _ _ hjLt]; subst hEq; rfl)
            exact Finset.disjoint_left.mp (hsubDisjD i hi j hjLt hij)
              (by rw [List.getD_eq_getElem _ _ hi]; exact hb0InC) hb0InQ
          · obtain ⟨t, ht, hcase⟩ := (hchildTaskMem q).mp hct
            have htLt := ((hidxsMem t).mp ht).1
            rcases hcase with ⟨_, rfl⟩ | ⟨_, rfl⟩
            · have hit : i ≠ t := fun hEq ↦ hnotInRawC _ hq (by
                dsimp only; rw [List.getD_eq_getElem _ _ htLt]; subst hEq; rfl)
              exact Finset.disjoint_left.mp (hsubDisjD i hi t htLt hit)
                (by rw [List.getD_eq_getElem _ _ hi]; exact hb0InC) hb0InQ
            · have hmodLt := Nat.mod_lt (t + 1) (by omega : 0 < L)
              have hit : i ≠ (t + 1) % L := fun hEq ↦ hnotInRawC _ hq (by
                dsimp only; rw [List.getD_eq_getElem _ _ hmodLt]; subst hEq; rfl)
              exact Finset.disjoint_left.mp (hsubDisjD i hi _ hmodLt hit)
                (by rw [List.getD_eq_getElem _ _ hi]; exact hb0InC) hb0InQ
          · exact Finset.disjoint_left.mp (hbDisjRest q hqR)
              (hVbEq.symm ▸ (hsubAct _ (List.getElem_mem hi)).2.1 hb0InC) hb0InQ
        · apply hk0NotPend'
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨by rw [hk0S]; rfl, q1, (hrawTaskMem q1).mpr (Or.inr (Or.inr hq1R)), hk0SubQ1⟩
      · rcases (hrawTaskMem q).mp hq with ⟨_, rfl⟩ | hct | hqR
        · exact hBaseCompat (b, w) List.mem_cons_self k0 r0 hk0Bl' hk0PendOld hb0Lt
            (hVbEq.symm ▸ (hsubAct childJ hchildJMem).2.1 hb0InQ)
        · exfalso
          obtain ⟨t, ht, hcase⟩ := (hchildTaskMem q).mp hct
          have htLt := ((hidxsMem t).mp ht).1
          have hb0InB : (⟨r0.base, hb0Lt⟩ : Fin n) ∈ blossomVertSet n s.blossoms b := by
            rcases hcase with ⟨_, rfl⟩ | ⟨_, rfl⟩
            · exact hVbEq.symm ▸ (hsubAct _ (hsubMem t htLt)).2.1 hb0InQ
            · exact hVbEq.symm ▸ (hsubAct _ (hsubMem _ (Nat.mod_lt _ (by omega)))).2.1 hb0InQ
          have hwEq := hBaseCompat (b, w) List.mem_cons_self k0 r0 hk0Bl' hk0PendOld hb0Lt hb0InB
          have hb0InJ : (⟨r0.base, hb0Lt⟩ : Fin n) ∈ blossomVertSet n s.blossoms childJ := by
            convert hwInChildJ using 1; exact Fin.ext hwEq.symm
          rcases hcase with ⟨_, rfl⟩ | ⟨_, rfl⟩
          · exact Finset.disjoint_left.mp (hsubDisjD t htLt j hjLt (hidxsNotJ t ht).1) hb0InQ hb0InJ
          · exact Finset.disjoint_left.mp
              (hsubDisjD _ (Nat.mod_lt _ (by omega)) j hjLt (hidxsNotJ t ht).2.1) hb0InQ hb0InJ
        · exact hBaseCompat q (List.mem_cons_of_mem _ hqR) k0 r0 hk0Bl' hk0PendOld hb0Lt hb0InQ
  · intro q hq hqw hnt
    rcases (hrawTaskMem q).mp hq with ⟨_, rfl⟩ | hct | hqR
    · obtain ⟨z, hzOut, hmz⟩ := hTaskBaseOut (b, w) List.mem_cons_self hqw hnt
      rw [hmate'AgreeOfOutOrW ⟨w, hqw⟩ (Or.inr rfl)]
      exact ⟨z, fun hzC ↦ hzOut (hVbEq.symm ▸ (hsubAct childJ hchildJMem).2.1 hzC), hmz⟩
    · obtain ⟨t, ht, hcase⟩ := (hchildTaskMem q).mp hct
      have htLt := ((hidxsMem t).mp ht).1
      have hmodLt := Nat.mod_lt (t + 1) (by omega : 0 < L)
      obtain ⟨hu, hv, h1, h2, _, _, _⟩ := hbridges t htLt
      obtain ⟨hm1, hm2⟩ := hmate'OfIdx t ht
      rcases hcase with ⟨_, rfl⟩ | ⟨_, rfl⟩
      · exact ⟨⟨_, hv⟩, fun hIn ↦ Finset.disjoint_left.mp
            (hsubDisjD t htLt _ hmodLt (hidxsNotJ t ht).2.2) hIn h2, hm1⟩
      · exact ⟨⟨_, hu⟩, fun hIn ↦ Finset.disjoint_left.mp
            (hsubDisjD t htLt _ hmodLt (hidxsNotJ t ht).2.2) h1 hIn, hm2⟩
    · obtain ⟨z, hzOut, hmz⟩ := hTaskBaseOut q (List.mem_cons_of_mem _ hqR) hqw hnt
      have hqNotB : (⟨q.2, hqw⟩ : Fin n) ∉ blossomVertSet n s.blossoms b := fun hIn ↦
        Finset.disjoint_left.mp (hbDisjRest q hqR) hIn (by
          obtain ⟨_, _, _, ⟨hq2Lt, hq2In⟩, _⟩ := htValid q (List.mem_cons_of_mem _ hqR)
          convert hq2In using 1)
      rw [hmate'AgreeOfOutOrW ⟨q.2, hqw⟩ (Or.inl hqNotB)]
      exact ⟨z, hzOut, hmz⟩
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
            exact ⟨by rw [hk0S]; rfl, q1, (hrawTaskMem q1).mpr (Or.inr (Or.inr hq1R)), hk0SubQ1⟩
        have hactK0 : IsActiveBlossom n s.blossoms (n + k0.1) :=
          Or.inr ⟨Nat.le_add_right n k0.1, by omega, by
            rw [Nat.add_sub_cancel_left, hk0S]; rfl⟩
        have hk0SS : blossomVertSet n s.blossoms (n + k0.1) ⊂ blossomVertFinset n r := by
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨hVbEq ▸ hk0SubB, fun heq ↦ hk0B ?_⟩
          have := hlam.2.1 (n + k0.1) b hactK0 (Or.inr ⟨hbGe, hbLt2, hbSomeS⟩)
            (heq.trans hVbEq.symm)
          omega
        obtain ⟨c, hcSub, hk0SubC⟩ := hmaxSub (n + k0.1) hactK0 hk0SS
        have hVk0 := blossomVertSet_of_some (Nat.le_add_right n k0.1)
          (by rw [Nat.add_sub_cancel_left]; exact hk0S)
        have hgeC : n ≤ c := by
          by_contra hlt; push Not at hlt
          have hcard := Finset.card_le_card hk0SubC
          rw [blossomVertSet_singleton hlt, hVk0] at hcard
          have hge3 := (hrec k0 r0 hk0S).2.2.2.2.1
          simp at hcard; dsimp only [n] at hcard; omega
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hcSub
        have hnotInRawC : ∀ q' ∈ rawTasks, q'.1 ≠ r.sub[i]'hi := by
          intro q' hq' heq
          apply hk0NotPend'
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨by rw [hk0S]; rfl, q', hq', heq.symm ▸ hk0SubC⟩
        have hij : i ≠ j := fun hEq ↦ hnotInRawC (childJ, w)
          ((hrawTaskMem _).mpr (Or.inl ⟨by
            dsimp only [childJ]; rw [List.getD_eq_getElem _ _ hjLt]; subst hEq; exact hgeC, rfl⟩))
          (by dsimp only [childJ]; rw [List.getD_eq_getElem _ _ hjLt]; subst hEq; rfl)
        have hiNotI : ∀ t ∈ idxs, i ≠ t ∧ i ≠ (t + 1) % L := by
          intro t ht
          have htLt := ((hidxsMem t).mp ht).1
          have hmodLt := Nat.mod_lt (t + 1) (by omega : 0 < L)
          constructor
          · intro hEq; subst hEq
            exact hnotInRawC (r.sub.getD i 0, (r.bridge.getD i (0, 0)).1)
              ((hrawTaskMem _).mpr (Or.inr (Or.inl ((hchildTaskMem _).mpr
                ⟨i, ht, Or.inl ⟨by rw [List.getD_eq_getElem _ _ hi]; exact hgeC, rfl⟩⟩))))
              (List.getD_eq_getElem _ _ hi)
          · intro hEq
            exact hnotInRawC (r.sub.getD ((t + 1) % L) 0, (r.bridge.getD t (0, 0)).2)
              ((hrawTaskMem _).mpr (Or.inr (Or.inl ((hchildTaskMem _).mpr
                ⟨t, ht, Or.inr ⟨by
                  rw [List.getD_eq_getElem _ _ hmodLt]; subst hEq; exact hgeC, rfl⟩⟩))))
              (by rw [List.getD_eq_getElem _ _ hmodLt]; subst hEq; rfl)
        have hk0SubCi : blossomVertSet n s.blossoms (n + k0.1) ⊆
            blossomVertSet n s.blossoms (r.sub.getD i 0) := by
          rw [List.getD_eq_getElem _ _ hi]; exact hk0SubC
        refine reroot_doneRec_of_untouched_sub hrunOrig hk0S ?_ ?_ ?_ ?_
        · intro q' hq'
          rcases (hrawTaskMem q').mp hq' with ⟨_, rfl⟩ | hct | hqR
          · exact Disjoint.mono_left hk0SubCi (hsubDisjD i hi j hjLt hij)
          · obtain ⟨t, ht, hcase⟩ := (hchildTaskMem q').mp hct
            have htLt := ((hidxsMem t).mp ht).1
            rcases hcase with ⟨_, rfl⟩ | ⟨_, rfl⟩
            · exact Disjoint.mono_left hk0SubCi (hsubDisjD i hi t htLt (hiNotI t ht).1)
            · exact Disjoint.mono_left hk0SubCi
                (hsubDisjD i hi _ (Nat.mod_lt _ (by omega)) (hiNotI t ht).2)
          · exact Disjoint.mono_left hk0SubB (hbDisjRest q' hqR)
        · intro x hxR0 qt hqt
          have hxB : x ∈ blossomVertSet n s.blossoms b := hk0SubB (hVk0.symm ▸ hxR0)
          have hxNeW : x.1 ≠ w := fun hEq ↦
            Finset.disjoint_left.mp (hsubDisjD i hi j hjLt hij) (hk0SubCi (hVk0.symm ▸ hxR0))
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
          have hxCi : x ∈ blossomVertSet n s.blossoms (r.sub.getD i 0) :=
            hk0SubCi (hVk0.symm ▸ hxR0)
          have hxNeW : x.1 ≠ w := fun hEq ↦
            Finset.disjoint_left.mp (hsubDisjD i hi j hjLt hij) hxCi
              (by convert hwInChildJ using 1; exact Fin.ext hEq)
          rw [hmate'AgreeOutsideIdx x fun t ht ↦
              ⟨fun h ↦ Finset.disjoint_left.mp
                  (hsubDisjD i hi t ((hidxsMem t).mp ht).1 (hiNotI t ht).1) hxCi h,
                fun h ↦ Finset.disjoint_left.mp
                  (hsubDisjD i hi _ (Nat.mod_lt _ (by omega)) (hiNotI t ht).2) hxCi h⟩]
          exact hpendMate x (by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨(b, w), List.mem_cons_self, hk0SubB (hVk0.symm ▸ hxR0), hxNeW⟩)
      · exact reroot_doneRec_of_prev_done hrunOrig hinvOrig hbnLt hdoneB rfl hVbEq heffEq
          hmate'AgreeOfOutOrW hpiSub hpiDiff hk0Bl' hk0PendOld

end Papers.arxiv_2002_10627
