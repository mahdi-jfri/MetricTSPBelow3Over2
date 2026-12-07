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
public import CslibFrontier.Computability.Complexity.Problems.Clique
public import CslibFrontier.Computability.Complexity.Reduction
public import Papers.arxiv_2002_10627.HardnessConcave

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Iteration
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith

/-!
# Section 3 NP-Hardness and Fixed-Graph Tractability: Convex Functions

Proves the Section 3 complexity results for convex externalities (`arXiv:2002.10627`):

* Theorem 3.4 (`th:convex-supS-hardness`): `NDDS(convex, ⊇ S)` is NP-complete even with unit
  edge additions (`γ_e = 1`) and free edge removals (`γ_e = 0`), reducing from `Clique`.
* Section 3 / Table 1 (`NDDS(convex, ≥ r)`): `NDDS(convex, ≥ r)` is NP-complete even with unit
  edge additions and free edge removals, reducing from `Clique`.
* Formalization note (`nddsConvexAtLeastFixedGraph_mem_P`): when all edge costs are `∞`
  (`NDDSConvexAtLeastFixedGraph`), `NDDS(convex, ≥ r)` lies in `P` via monotone fixed-point
  iteration (contrasting with Section 3 line 639, where the `γ = ∞` hardness remark holds for
  concave externalities but not for convex externalities).
-/

public section

namespace Papers.arxiv_2002_10627

open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

/-! ### Shared clique-gadget construction for convex `⊇ S` and `≥ r` -/

/-- Build the `NDDSBase` gadget adding a disjoint clique `V'` of size `M` to `hAdj` (`n` nodes),
with `D_i = {M + k - 1, …, n + M - 1}`, unit additions, free removals, and budget `M * k`. -/
def cliqueConvexBase (hAdj : List (List Bool)) (k M : ℕ) : NDDSBase :=
  let n := hAdj.length
  let N := n + M
  let adj := (List.range N).map fun i ↦ (List.range N).map fun j ↦
    if i < n && j < n then adjTableBool hAdj i j
    else decide (n ≤ i) && decide (n ≤ j) && decide (i ≠ j)
  let mask := (List.range N).map fun d ↦ decide (M + k - 1 ≤ d)
  ⟨adj, unitAddFreeRemoveCost adj, List.replicate N mask, M * k⟩

private theorem computableInPolyTime_cliqueConvexBase :
    ComputableInPolyTime
      (fun p : (List (List Bool) × ℕ) × ℕ ↦ cliqueConvexBase p.1.1 p.1.2 p.2)
      (encPair (encPair (encList (encList encBool)) encUnary) encUnary) encNDDSBase := by
  unfold cliqueConvexBase
  have hn : ComputableInPolyTime
      (fun p : (List (List Bool) × ℕ) × ℕ ↦ p.1.1.length)
      (encPair (encPair (encList (encList encBool)) encUnary) encUnary) encUnary := by fun_prop
  have hM : ComputableInPolyTime (fun p : (List (List Bool) × ℕ) × ℕ ↦ p.2)
      (encPair (encPair (encList (encList encBool)) encUnary) encUnary) encUnary := snd _ _
  have hk : ComputableInPolyTime (fun p : (List (List Bool) × ℕ) × ℕ ↦ p.1.2)
      (encPair (encPair (encList (encList encBool)) encUnary) encUnary) encUnary :=
    (snd _ _).comp (fst _ _)
  have hN : ComputableInPolyTime (fun p : (List (List Bool) × ℕ) × ℕ ↦ p.1.1.length + p.2)
      (encPair (encPair (encList (encList encBool)) encUnary) encUnary) encUnary :=
    unary_add.comp (hn.prod hM)
  have hAdj : ComputableInPolyTime
      (fun p : (List (List Bool) × ℕ) × ℕ ↦
        (List.range (p.1.1.length + p.2)).map fun i ↦
          (List.range (p.1.1.length + p.2)).map fun j ↦
            if i < p.1.1.length && j < p.1.1.length then adjTableBool p.1.1 i j
            else decide (p.1.1.length ≤ i) && decide (p.1.1.length ≤ j) && decide (i ≠ j))
      (encPair (encPair (encList (encList encBool)) encUnary) encUnary)
      (encList (encList encBool)) := by
    apply mapWithInput (range.comp hN)
    apply mapWithInput (range.comp (hN.comp (fst _ _)))
    have hnR : ComputableInPolyTime
        (fun r : (((List (List Bool) × ℕ) × ℕ) × ℕ) × ℕ ↦ r.1.1.1.1.length)
        (encPair (encPair (encPair (encPair (encList (encList encBool)) encUnary) encUnary)
          encUnary) encUnary) encUnary := hn.comp ((fst _ _).comp (fst _ _))
    have hiR : ComputableInPolyTime
        (fun r : (((List (List Bool) × ℕ) × ℕ) × ℕ) × ℕ ↦ r.1.2)
        (encPair (encPair (encPair (encPair (encList (encList encBool)) encUnary) encUnary)
          encUnary) encUnary) encUnary := (snd _ _).comp (fst _ _)
    have hjR : ComputableInPolyTime
        (fun r : (((List (List Bool) × ℕ) × ℕ) × ℕ) × ℕ ↦ r.2)
        (encPair (encPair (encPair (encPair (encList (encList encBool)) encUnary) encUnary)
          encUnary) encUnary) encUnary := snd _ _
    have hcond : ComputableInPolyTime
        (fun r : (((List (List Bool) × ℕ) × ℕ) × ℕ) × ℕ ↦
          decide (r.1.2 < r.1.1.1.1.length) && decide (r.2 < r.1.1.1.1.length))
        (encPair (encPair (encPair (encPair (encList (encList encBool)) encUnary) encUnary)
          encUnary) encUnary) encBool :=
      bool_and.comp ((unary_lt.comp (hiR.prod hnR)).prod (unary_lt.comp (hjR.prod hnR)))
    have hthen : ComputableInPolyTime
        (fun r : (((List (List Bool) × ℕ) × ℕ) × ℕ) × ℕ ↦ adjTableBool r.1.1.1.1 r.1.2 r.2)
        (encPair (encPair (encPair (encPair (encList (encList encBool)) encUnary) encUnary)
          encUnary) encUnary) encBool :=
      computableInPolyTime_adjTableBool.comp
        ((((fst _ _).comp ((fst _ _).comp ((fst _ _).comp (fst _ _)))).prod hiR).prod hjR)
    have helse : ComputableInPolyTime
        (fun r : (((List (List Bool) × ℕ) × ℕ) × ℕ) × ℕ ↦
          decide (r.1.1.1.1.length ≤ r.1.2) && decide (r.1.1.1.1.length ≤ r.2) &&
            decide (r.1.2 ≠ r.2))
        (encPair (encPair (encPair (encPair (encList (encList encBool)) encUnary) encUnary)
          encUnary) encUnary) encBool :=
      bool_and.comp
        ((bool_and.comp ((unary_le.comp (hnR.prod hiR)).prod (unary_le.comp (hnR.prod hjR)))).prod
          (bool_not.comp (hiR.decide_eq' hjR)))
    simpa only [Bool.and_eq_true, decide_eq_true_eq] using
      ComputableInPolyTime.ite hcond hthen helse
  have hCost := computableInPolyTime_unitAddFreeRemoveCost.comp hAdj
  have hMask : ComputableInPolyTime
      (fun p : (List (List Bool) × ℕ) × ℕ ↦
        (List.range (p.1.1.length + p.2)).map fun d ↦ decide (p.2 + p.1.2 - 1 ≤ d))
      (encPair (encPair (encList (encList encBool)) encUnary) encUnary) (encList encBool) := by
    apply mapWithInput (range.comp hN)
    have hthr : ComputableInPolyTime
        (fun q : ((List (List Bool) × ℕ) × ℕ) × ℕ ↦ q.1.2 + q.1.1.2 - 1)
        (encPair (encPair (encPair (encList (encList encBool)) encUnary) encUnary) encUnary)
        encUnary :=
      unary_sub.comp ((unary_add.comp ((hM.comp (fst _ _)).prod (hk.comp (fst _ _)))).prod
        (const 1))
    exact unary_le.comp (hthr.prod (snd _ _))
  have hDeg : ComputableInPolyTime
      (fun p : (List (List Bool) × ℕ) × ℕ ↦
        List.replicate (p.1.1.length + p.2)
          ((List.range (p.1.1.length + p.2)).map fun d ↦ decide (p.2 + p.1.2 - 1 ≤ d)))
      (encPair (encPair (encList (encList encBool)) encUnary) encUnary)
      (encList (encList encBool)) :=
    replicate hN hMask
  have hBud : ComputableInPolyTime (fun p : (List (List Bool) × ℕ) × ℕ ↦ p.2 * p.1.2)
      (encPair (encPair (encList (encList encBool)) encUnary) encUnary) encNat :=
    unary_to_binary.comp (unary_mul.comp (hM.prod hk))
  exact computableInPolyTime_nddsBase_mk hAdj hCost hDeg hBud

private theorem cliqueConvexBase_numPlayers (hAdj : List (List Bool)) (k M : ℕ) :
    (cliqueConvexBase hAdj k M).numPlayers = hAdj.length + M := by
  simp [cliqueConvexBase, NDDSBase.numPlayers_eq]

private theorem cliqueConvexBase_isConvex (hAdj : List (List Bool)) (k M : ℕ) :
    (cliqueConvexBase hAdj k M).IsConvex := by
  rw [NDDSBase.isConvex_iff]
  intro i
  rw [isUpwardClosed_iff]
  refine ⟨fun z hz ↦ (NDDSBase.mem_degSet_iff _ _ _).mp hz |>.1, fun a b hab hblt ha ↦ ?_⟩
  rw [NDDSBase.mem_degSet_iff] at ha ⊢
  have hiN : i.1 < hAdj.length + M := cliqueConvexBase_numPlayers hAdj k M ▸ i.2
  have halt : a < hAdj.length + M := cliqueConvexBase_numPlayers hAdj k M ▸ ha.1
  have hblt' : b < hAdj.length + M := cliqueConvexBase_numPlayers hAdj k M ▸ hblt
  refine ⟨hblt, ?_⟩
  have hm := ha.2
  simp only [cliqueConvexBase] at hm ⊢
  rw [list_getD_replicate _ _ _ hiN, list_getD_range_map _ _ _ halt] at hm
  rw [list_getD_replicate _ _ _ hiN, list_getD_range_map _ _ _ hblt']
  simp [le_trans (of_decide_eq_true hm) hab]

private theorem cliqueConvexBase_isUnitAddFreeRemove (hAdj : List (List Bool)) (k M : ℕ) :
    (cliqueConvexBase hAdj k M).IsUnitAddFreeRemove := by
  rw [NDDSBase.isUnitAddFreeRemove_iff]
  intro u v _
  rw [NDDSBase.edgeCostOpt_eq]
  have hcost : (cliqueConvexBase hAdj k M).cost =
      unitAddFreeRemoveCost (cliqueConvexBase hAdj k M).adj := rfl
  rw [hcost, costTableGet_unitAddFreeRemoveCost _ u.2 v.2]
  by_cases hadj : (cliqueConvexBase hAdj k M).initGraph.Adj u v
  · have hb := (adjTableBool_eq_true_iff (cliqueConvexBase hAdj k M).adj u v).mpr hadj
    simp [hadj, hb]
  · have hbf : adjTableBool (cliqueConvexBase hAdj k M).adj u.1 v.1 = false := by
      cases hv : adjTableBool (cliqueConvexBase hAdj k M).adj u.1 v.1
      · rfl
      · exact (hadj ((adjTableBool_eq_true_iff _ u v).mp hv)).elim
    simp [hadj, hbf]

private theorem cliqueConvexBase_mem_degSet_iff (hAdj : List (List Bool)) (k M : ℕ)
    (i : Fin (cliqueConvexBase hAdj k M).numPlayers) (d : ℕ) :
    d ∈ (cliqueConvexBase hAdj k M).degSet i ↔ d < hAdj.length + M ∧ M + k - 1 ≤ d := by
  rw [NDDSBase.mem_degSet_iff]
  have hlt_iff : d < (cliqueConvexBase hAdj k M).numPlayers ↔ d < hAdj.length + M := by
    rw [cliqueConvexBase_numPlayers]
  rw [hlt_iff]
  have hiN : i.1 < hAdj.length + M := cliqueConvexBase_numPlayers hAdj k M ▸ i.2
  simp only [cliqueConvexBase]
  rw [list_getD_replicate _ _ _ hiN]
  constructor
  · rintro ⟨hd, hm⟩
    rw [list_getD_range_map _ _ _ hd] at hm
    exact ⟨hd, of_decide_eq_true hm⟩
  · rintro ⟨hd, hle⟩
    refine ⟨hd, ?_⟩
    rw [list_getD_range_map _ _ _ hd]; simp [hle]

private theorem cliqueConvexBase_adj_iff (hAdj : List (List Bool)) (k M : ℕ)
    (u v : Fin (cliqueConvexBase hAdj k M).numPlayers) :
    (cliqueConvexBase hAdj k M).initGraph.Adj u v ↔
      (∃ (hu : u.1 < hAdj.length) (hv : v.1 < hAdj.length),
        (adjTableGraph hAdj).Adj ⟨u.1, hu⟩ ⟨v.1, hv⟩) ∨
      (hAdj.length ≤ u.1 ∧ hAdj.length ≤ v.1 ∧ u ≠ v) := by
  have huN : u.1 < hAdj.length + M := cliqueConvexBase_numPlayers hAdj k M ▸ u.2
  have hvN : v.1 < hAdj.length + M := cliqueConvexBase_numPlayers hAdj k M ▸ v.2
  have hentry : ∀ a b : Fin (cliqueConvexBase hAdj k M).numPlayers,
      ((cliqueConvexBase hAdj k M).adj.getD a.1 []).getD b.1 false =
        if a.1 < hAdj.length && b.1 < hAdj.length then adjTableBool hAdj a.1 b.1
        else decide (hAdj.length ≤ a.1) && decide (hAdj.length ≤ b.1) && decide (a.1 ≠ b.1) := by
    intro a b
    have haN : a.1 < hAdj.length + M := cliqueConvexBase_numPlayers hAdj k M ▸ a.2
    have hbN : b.1 < hAdj.length + M := cliqueConvexBase_numPlayers hAdj k M ▸ b.2
    simp only [cliqueConvexBase]
    rw [list_getD_range_map _ _ _ haN, list_getD_range_map _ _ _ hbN]
  have hsymm : ((cliqueConvexBase hAdj k M).adj.getD v.1 []).getD u.1 false =
      ((cliqueConvexBase hAdj k M).adj.getD u.1 []).getD v.1 false := by
    rw [hentry v u, hentry u v]
    by_cases h1 : u.1 < hAdj.length ∧ v.1 < hAdj.length
    · simp only [h1.1, h1.2, decide_true, Bool.and_self, ↓reduceIte]
      exact adjTableBool_symm hAdj u.1 v.1
    · have h2 : ¬(v.1 < hAdj.length ∧ u.1 < hAdj.length) := fun h ↦ h1 ⟨h.2, h.1⟩
      simp only [Bool.and_eq_true, decide_eq_true_eq, h1, h2, ↓reduceIte]
      by_cases hne : u.1 = v.1
      · simp [hne]
      · have hne' : v.1 ≠ u.1 := Ne.symm hne
        simp [hne, hne', Bool.and_comm]
  rw [adjTableGraph_adj_iff, hsymm, or_self, hentry u v]
  by_cases hlt : u.1 < hAdj.length ∧ v.1 < hAdj.length
  · simp only [hlt.1, hlt.2, decide_true, Bool.and_self, ↓reduceIte,
      show ¬(hAdj.length ≤ u.1) by omega, false_and, or_false]
    rw [adjTableBool_eq_true_iff hAdj ⟨u.1, hlt.1⟩ ⟨v.1, hlt.2⟩]
    exact ⟨fun ⟨_, h⟩ ↦ ⟨trivial, trivial, h⟩,
      fun ⟨_, _, h⟩ ↦
        ⟨fun heq ↦ h.ne (Fin.ext (congrArg (Fin.val (n := (cliqueConvexBase hAdj k M).numPlayers))
          heq)), h⟩⟩
  · simp only [Bool.and_eq_true, decide_eq_true_eq, hlt, ↓reduceIte]
    constructor
    · rintro ⟨huv, ⟨h1, h2⟩, _⟩
      exact Or.inr ⟨h1, h2, huv⟩
    · rintro (⟨hu, hv, _⟩ | ⟨h1, h2, huv⟩)
      · exact (hlt ⟨hu, hv⟩).elim
      · exact ⟨huv, ⟨h1, h2⟩, fun h ↦ huv (Fin.ext h)⟩

private theorem card_tail_fin {n M N : ℕ} (hN : N = n + M) :
    (Finset.univ.filter fun u : Fin N ↦ n ≤ u.1).card = M := by
  rw [← Finset.card_range M]
  refine Finset.card_bij (fun u _ ↦ u.1 - n)
    (fun u hu ↦ Finset.mem_range.mpr (by have := u.2; have := (Finset.mem_filter.mp hu).2; omega))
    (fun a ha b hb hab ↦ Fin.ext (by
      have := (Finset.mem_filter.mp ha).2; have := (Finset.mem_filter.mp hb).2; omega))
    (fun t ht ↦ ⟨⟨n + t, by have := Finset.mem_range.mp ht; omega⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩, by dsimp only; omega⟩)

/-- Forward direction for `cliqueConvexBase`: a `k`-clique in `H` yields a graph `G` with
`modCost ≤ M * k` and a PSNE `I = V' ∪ S` of size `M + k` containing `V'`. -/
private theorem cliqueConvexBase_forward {hAdj : List (List Bool)} {k M : ℕ}
    (hk2 : 2 ≤ k) (hkn : k ≤ hAdj.length) (hM : hAdj.length * k ≤ M)
    {S : Finset (Fin hAdj.length)} (hS : (adjTableGraph hAdj).IsNClique k S) :
    let base := cliqueConvexBase hAdj k M
    ∃ G : SimpleGraph (Fin base.numPlayers),
      modCost base.initGraph G base.edgeCost ≤ (base.budget : ENNReal) ∧
      ∃ I : Finset (Fin base.numPlayers),
        (∀ i : Fin base.numPlayers, hAdj.length ≤ i.1 → i ∈ I) ∧
        I.card = M + k ∧
        let _ : DecidableRel G.Adj := Classical.decRel G.Adj
        IsDegreeSetEquilibrium G base.degSet I := by
  classical
  let base := cliqueConvexBase hAdj k M
  have hN : base.numPlayers = hAdj.length + M := cliqueConvexBase_numPlayers hAdj k M
  let isS (u : Fin base.numPlayers) : Prop := ∃ hu : u.1 < hAdj.length, (⟨u.1, hu⟩ : Fin _) ∈ S
  let G : SimpleGraph (Fin base.numPlayers) :=
    { Adj := fun u v ↦ base.initGraph.Adj u v ∨
        (hAdj.length ≤ u.1 ∧ isS v) ∨ (hAdj.length ≤ v.1 ∧ isS u)
      symm := ⟨fun u v h ↦ by
        rcases h with h | h | h
        · exact Or.inl h.symm
        · exact Or.inr (Or.inr h)
        · exact Or.inr (Or.inl h)⟩
      loopless := ⟨fun u h ↦ by
        rcases h with h | ⟨h1, hu, _⟩ | ⟨h1, hu, _⟩
        · exact h.ne rfl
        · omega
        · omega⟩ }
  let I : Finset (Fin base.numPlayers) :=
    Finset.univ.filter fun u ↦ hAdj.length ≤ u.1 ∨ isS u
  have hV' : ∀ u : Fin base.numPlayers, hAdj.length ≤ u.1 → u ∈ I :=
    fun u hu ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl hu⟩
  have hI_card : I.card = M + k := by
    let V' : Finset (Fin base.numPlayers) := Finset.univ.filter fun u ↦ hAdj.length ≤ u.1
    let embS : Fin hAdj.length ↪ Fin base.numPlayers :=
      ⟨fun u ↦ ⟨u.1, by omega⟩, fun a b h ↦ Fin.ext (by simpa using congrArg Fin.val h)⟩
    let S' : Finset (Fin base.numPlayers) := S.map embS
    have hIeq : I = V' ∪ S' := by
      ext u
      simp only [I, V', S', embS, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_map, isS]
      constructor
      · rintro (h | ⟨hu, hmem⟩)
        · exact Or.inl h
        · exact Or.inr ⟨⟨u.1, hu⟩, hmem, Fin.ext rfl⟩
      · rintro (h | ⟨a, ha, rfl⟩)
        · exact Or.inl h
        · exact Or.inr ⟨a.2, ha⟩
    have hdisj : Disjoint V' S' := by
      rw [Finset.disjoint_left]
      intro u huV huS
      simp only [V', S', embS, Finset.mem_filter, Finset.mem_map] at huV huS
      obtain ⟨a, _, rfl⟩ := huS
      have hge : hAdj.length ≤ a.1 := huV.2
      have := a.2; omega
    have hV'card : V'.card = M := card_tail_fin hN
    rw [hIeq, Finset.card_union_of_disjoint hdisj, hV'card, Finset.card_map, hS.2]
  have hcost : modCost base.initGraph G base.edgeCost ≤ (base.budget : ENNReal) := by
    rw [modCost_of_isUnitAddFreeRemove (cliqueConvexBase_isUnitAddFreeRemove hAdj k M) G]
    have hbud : base.budget = M * k := rfl
    rw [hbud]
    norm_cast
    let V' : Finset (Fin base.numPlayers) := Finset.univ.filter fun u ↦ hAdj.length ≤ u.1
    have hV'card : V'.card = M := card_tail_fin hN
    let embS : Fin hAdj.length → Fin base.numPlayers := fun u ↦ ⟨u.1, by omega⟩
    have hsub : G.edgeFinset \ base.initGraph.edgeFinset ⊆
        (V' ×ˢ S).image fun p ↦ s(p.1, embS p.2) := by
      intro e he
      induction e using Sym2.ind with
      | _ u v =>
        simp only [Finset.mem_sdiff, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he
        rcases he.1 with h0 | ⟨hu, hv, hvS⟩ | ⟨hv, hu, huS⟩
        · exact (he.2 h0).elim
        · exact Finset.mem_image.mpr ⟨(u, ⟨v.1, hv⟩),
            Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩, hvS⟩,
            by simp [embS]⟩
        · exact Finset.mem_image.mpr ⟨(v, ⟨u.1, hu⟩),
            Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩, huS⟩,
            by simp [embS, Sym2.eq_swap]⟩
    calc (G.edgeFinset \ base.initGraph.edgeFinset).card
        ≤ ((V' ×ˢ S).image fun p ↦ s(p.1, embS p.2)).card := Finset.card_le_card hsub
      _ ≤ (V' ×ˢ S).card := Finset.card_image_le
      _ = M * k := by rw [Finset.card_product, hV'card, hS.2]
  refine ⟨G, hcost, I, hV', hI_card, ?_⟩
  rw [isDegreeSetEquilibrium_iff]
  constructor
  · intro u hu
    rw [cliqueConvexBase_mem_degSet_iff]
    refine ⟨(@investingNeighbors_lt_card _ _ G (Classical.decRel _) I u).trans_eq
      (by rw [Fintype.card_fin, hN]), ?_⟩
    have hfilt : @Finset.filter _ (G.Adj u) (Classical.decRel G.Adj u) I = I.erase u := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_erase]
      constructor
      · rintro ⟨hjI, hadj⟩
        exact ⟨hadj.ne.symm, hjI⟩
      · rintro ⟨hju, hjI⟩
        refine ⟨hjI, ?_⟩
        simp only [I, Finset.mem_filter, Finset.mem_univ, true_and] at hu hjI
        rcases hu with huV' | huS <;> rcases hjI with hjV' | hjS
        · left; rw [cliqueConvexBase_adj_iff]; exact Or.inr ⟨huV', hjV', hju.symm⟩
        · right; left; exact ⟨huV', hjS⟩
        · right; right; exact ⟨hjV', huS⟩
        · left; rw [cliqueConvexBase_adj_iff]
          obtain ⟨hult, huS'⟩ := huS
          obtain ⟨hjlt, hjS'⟩ := hjS
          exact Or.inl ⟨hult, hjlt, hS.1 huS' hjS'
            (fun h ↦ hju (Fin.ext (congrArg Fin.val h).symm))⟩
    rw [investingNeighbors_eq_card_filter, hfilt, Finset.card_erase_of_mem hu, hI_card]
  · intro u hu
    rw [cliqueConvexBase_mem_degSet_iff]
    intro ⟨_, hge⟩
    have hu_not : ¬(hAdj.length ≤ u.1) ∧ ¬isS u := by
      simp only [I, Finset.mem_filter, Finset.mem_univ, true_and, not_or] at hu
      exact hu
    have hsub : @Finset.filter _ (G.Adj u) (Classical.decRel G.Adj u) I ⊆
        Finset.univ.filter fun j : Fin base.numPlayers ↦ j.1 < hAdj.length := by
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      rcases hj.2 with h0 | ⟨h1, _⟩ | ⟨_, h2⟩
      · rw [cliqueConvexBase_adj_iff] at h0
        rcases h0 with ⟨_, hjlt, _⟩ | ⟨h1, _, _⟩
        · exact hjlt
        · exact (hu_not.1 h1).elim
      · exact (hu_not.1 h1).elim
      · exact (hu_not.2 h2).elim
    have hcard_lt : (Finset.univ.filter fun j : Fin base.numPlayers ↦ j.1 < hAdj.length).card =
        hAdj.length := by
      conv_rhs => rw [← Finset.card_range hAdj.length]
      refine Finset.card_bij (fun j _ ↦ j.1)
        (fun j hj ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hj).2)
        (fun a _ b _ hab ↦ Fin.ext hab)
        (fun t ht ↦ ⟨⟨t, by have := Finset.mem_range.mp ht; omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp ht⟩, rfl⟩)
    rw [investingNeighbors_eq_card_filter] at hge
    have hle : (@Finset.filter _ (G.Adj u) (Classical.decRel G.Adj u) I).card ≤ hAdj.length :=
      (Finset.card_le_card hsub).trans hcard_lt.le
    have h2n : 2 * hAdj.length ≤ M := by nlinarith
    omega

/-- Helper: counting cross edges in `G` between two disjoint subsets gives a lower bound on
`|E(G) \ E(G')|` when `G'` has no edges between them. -/
private theorem card_cross_edges_le_added {n : ℕ} {G' G : SimpleGraph (Fin n)}
    [DecidableRel G'.Adj] [DecidableRel G.Adj]
    (A B : Finset (Fin n)) (hdisj : Disjoint A B)
    (hno : ∀ a ∈ A, ∀ b ∈ B, ¬ G'.Adj a b) :
    (∑ a ∈ A, (B.filter fun b ↦ G.Adj a b).card) ≤ (G.edgeFinset \ G'.edgeFinset).card := by
  classical
  let P : Finset (Fin n × Fin n) := (A ×ˢ B).filter fun p ↦ G.Adj p.1 p.2
  have hsum : (∑ a ∈ A, (B.filter fun b ↦ G.Adj a b).card) = P.card := by
    rw [Finset.card_eq_sum_ones, Finset.sum_filter]
    have h1 : ∀ a ∈ A, (B.filter fun b ↦ G.Adj a b).card =
        ∑ b ∈ B, if G.Adj a b then 1 else 0 := fun a _ ↦ by
      rw [Finset.card_filter]
    rw [Finset.sum_congr rfl h1, ← Finset.sum_product']
  rw [hsum]
  refine Finset.card_le_card_of_injOn (fun p : Fin n × Fin n ↦ s(p.1, p.2))
    (fun p hp ↦ ?_) (fun p hp q hq heq ↦ ?_)
  · simp only [Finset.mem_coe, P, Finset.mem_filter, Finset.mem_product] at hp
    simp only [Finset.mem_coe, Finset.mem_sdiff, SimpleGraph.mem_edgeFinset,
      SimpleGraph.mem_edgeSet]
    exact ⟨hp.2, hno p.1 hp.1.1 p.2 hp.1.2⟩
  · simp only [Finset.mem_coe, P, Finset.mem_filter, Finset.mem_product] at hp hq
    rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Prod.ext h1 h2
    · exfalso
      rw [h1] at hp
      exact Finset.disjoint_left.mp hdisj hp.1.1 hq.1.2

/-- Core converse lemma for `cliqueConvexBase`: any feasible `(G, I)` with `V' ⊆ I` yields a
`k`-clique in `H`. -/
private theorem cliqueConvexBase_converse_of_superset {hAdj : List (List Bool)} {k M : ℕ}
    (hk2 : 2 ≤ k) (hkn : k ≤ hAdj.length) (hM : hAdj.length * k ≤ M)
    {G : SimpleGraph (Fin (cliqueConvexBase hAdj k M).numPlayers)}
    (hcost : modCost (cliqueConvexBase hAdj k M).initGraph G
      (cliqueConvexBase hAdj k M).edgeCost ≤ ((cliqueConvexBase hAdj k M).budget : ENNReal))
    {I : Finset (Fin (cliqueConvexBase hAdj k M).numPlayers)}
    (hV' : ∀ i : Fin (cliqueConvexBase hAdj k M).numPlayers, hAdj.length ≤ i.1 → i ∈ I)
    (heq : let _ : DecidableRel G.Adj := Classical.decRel G.Adj
      IsDegreeSetEquilibrium G (cliqueConvexBase hAdj k M).degSet I) :
    ∃ S : Finset (Fin hAdj.length), (adjTableGraph hAdj).IsNClique k S := by
  classical
  let base := cliqueConvexBase hAdj k M
  have hN : base.numPlayers = hAdj.length + M := cliqueConvexBase_numPlayers hAdj k M
  have hadded_le : (G.edgeFinset \ base.initGraph.edgeFinset).card ≤ M * k := by
    rw [modCost_of_isUnitAddFreeRemove (cliqueConvexBase_isUnitAddFreeRemove hAdj k M) G] at hcost
    exact_mod_cast hcost
  let V' : Finset (Fin base.numPlayers) := Finset.univ.filter fun u ↦ hAdj.length ≤ u.1
  let S' : Finset (Fin base.numPlayers) := Finset.univ.filter fun u ↦ u ∈ I ∧ u.1 < hAdj.length
  have hdisj : Disjoint V' S' := by
    rw [Finset.disjoint_left]
    intro u hu1 hu2
    have h1 := (Finset.mem_filter.mp hu1).2
    have h2 := (Finset.mem_filter.mp hu2).2.2
    omega
  have hno_cross : ∀ a ∈ V', ∀ b ∈ S', ¬ base.initGraph.Adj a b := by
    intro a ha b hb hadj
    have h1 := (Finset.mem_filter.mp ha).2
    have h2 := (Finset.mem_filter.mp hb).2.2
    rw [cliqueConvexBase_adj_iff] at hadj
    rcases hadj with ⟨ha', _, _⟩ | ⟨_, hb', _⟩ <;> omega
  have hV'card : V'.card = M := card_tail_fin hN
  have hI_split : I = V' ∪ S' := by
    ext u
    simp only [V', S', Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro huI
      by_cases h : hAdj.length ≤ u.1
      · exact Or.inl h
      · exact Or.inr ⟨huI, by omega⟩
    · rintro (h | ⟨huI, _⟩)
      · exact hV' u h
      · exact huI
  have hdeg_split : ∀ u : Fin base.numPlayers,
      investingNeighbors G I u =
        (V'.filter fun v ↦ G.Adj u v).card + (S'.filter fun v ↦ G.Adj u v).card := by
    intro u
    rw [investingNeighbors_eq_card_filter, ← Finset.card_union_of_disjoint
      (Finset.disjoint_filter_filter hdisj)]
    congr 1; ext j
    simp only [Finset.mem_filter, Finset.mem_union, hI_split]
    tauto
  rw [isDegreeSetEquilibrium_iff] at heq
  have hV'_cross : ∀ v ∈ V', k ≤ (S'.filter fun u ↦ G.Adj v u).card := by
    intro v hv
    have hvI : v ∈ I := hV' v (Finset.mem_filter.mp hv).2
    have hdeg := ((cliqueConvexBase_mem_degSet_iff hAdj k M v _).mp (heq.1 v hvI)).2
    rw [hdeg_split v] at hdeg
    have hV'le : (V'.filter fun w ↦ G.Adj v w).card ≤ M - 1 := by
      have hsub : V'.filter (fun w ↦ G.Adj v w) ⊆ V'.erase v := fun w hw ↦
        Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hw).2.ne.symm, (Finset.mem_filter.mp hw).1⟩
      exact (Finset.card_le_card hsub).trans (by rw [Finset.card_erase_of_mem hv, hV'card])
    have hMpos : 1 ≤ M := by nlinarith
    omega
  have hsum_cross_ge : M * k ≤ ∑ v ∈ V', (S'.filter fun u ↦ G.Adj v u).card := by
    calc M * k = ∑ _ ∈ V', k := by rw [Finset.sum_const, hV'card, smul_eq_mul]
      _ ≤ ∑ v ∈ V', (S'.filter fun u ↦ G.Adj v u).card := Finset.sum_le_sum hV'_cross
  have hsum_cross_le : (∑ v ∈ V', (S'.filter fun u ↦ G.Adj v u).card) ≤
      (G.edgeFinset \ base.initGraph.edgeFinset).card :=
    card_cross_edges_le_added V' S' hdisj hno_cross
  have hcross_eq : (∑ v ∈ V', (S'.filter fun u ↦ G.Adj v u).card) = M * k := by omega
  have hadded_eq : (G.edgeFinset \ base.initGraph.edgeFinset).card = M * k := by omega
  have hS'_le_n : S'.card ≤ hAdj.length := by
    rw [← Finset.card_range hAdj.length]
    exact Finset.card_le_card_of_injOn (fun u ↦ u.1)
      (fun u hu ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hu).2.2)
      (fun a _ b _ hab ↦ Fin.ext hab)
  have hS'_ge_k : k ≤ S'.card := by
    have hMpos : 0 < M := by nlinarith
    have hv0 : (⟨hAdj.length, by omega⟩ : Fin base.numPlayers) ∈ V' :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩
    exact (hV'_cross _ hv0).trans (Finset.card_filter_le _ _)
  have hsum_S'_cross : (∑ u ∈ S', (V'.filter fun v ↦ G.Adj u v).card) =
      ∑ v ∈ V', (S'.filter fun u ↦ G.Adj v u).card := by
    simp only [Finset.card_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun u _ ↦ ?_
    simp [SimpleGraph.adj_comm]
  have hsum_S'_deg : S'.card * (M + k - 1) ≤
      (∑ u ∈ S', (V'.filter fun v ↦ G.Adj u v).card) +
      (∑ u ∈ S', (S'.filter fun v ↦ G.Adj u v).card) := by
    rw [← Finset.sum_add_distrib]
    calc S'.card * (M + k - 1) = ∑ _ ∈ S', (M + k - 1) := by
            rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ u ∈ S', ((V'.filter fun v ↦ G.Adj u v).card +
            (S'.filter fun v ↦ G.Adj u v).card) := by
          refine Finset.sum_le_sum fun u hu ↦ ?_
          rw [← hdeg_split u]
          exact ((cliqueConvexBase_mem_degSet_iff hAdj k M u _).mp
            (heq.1 u (Finset.mem_filter.mp hu).2.1)).2
  have hsum_S'_in : (∑ u ∈ S', (S'.filter fun v ↦ G.Adj u v).card) ≤ S'.card * (S'.card - 1) := by
    calc (∑ u ∈ S', (S'.filter fun v ↦ G.Adj u v).card)
        ≤ ∑ _ ∈ S', (S'.card - 1) := by
          refine Finset.sum_le_sum fun u hu ↦ ?_
          have hsub : S'.filter (fun v ↦ G.Adj u v) ⊆ S'.erase u := fun v hv ↦
            Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hv).2.ne.symm, (Finset.mem_filter.mp hv).1⟩
          exact (Finset.card_le_card hsub).trans (by rw [Finset.card_erase_of_mem hu])
      _ = S'.card * (S'.card - 1) := by rw [Finset.sum_const, smul_eq_mul]
  have hS'_card : S'.card = k := by
    rw [hsum_S'_cross, hcross_eq] at hsum_S'_deg
    have hineq : S'.card * (M + k - 1) ≤ M * k + S'.card * (S'.card - 1) :=
      hsum_S'_deg.trans (Nat.add_le_add_left hsum_S'_in _)
    have hMgt : hAdj.length < M := by nlinarith
    zify [show 1 ≤ M + k by omega, show 1 ≤ S'.card by omega] at hineq
    nlinarith
  have hno_added_in_S' : ∀ u ∈ S', ∀ v ∈ S', G.Adj u v → base.initGraph.Adj u v := by
    intro u hu v hv hadjG
    by_contra hnotG'
    let P : Finset (Sym2 (Fin base.numPlayers)) :=
      ((V' ×ˢ S').filter fun p ↦ G.Adj p.1 p.2).image fun p ↦ s(p.1, p.2)
    have hPsub : P ⊆ G.edgeFinset \ base.initGraph.edgeFinset := by
      intro e he
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp he
      simp only [Finset.mem_filter, Finset.mem_product] at hp
      simp only [Finset.mem_sdiff, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
      exact ⟨hp.2, hno_cross p.1 hp.1.1 p.2 hp.1.2⟩
    have hPcard : P.card = M * k := by
      have hinj : Set.InjOn (fun p : Fin base.numPlayers × Fin base.numPlayers ↦ s(p.1, p.2))
          (((V' ×ˢ S').filter fun p ↦ G.Adj p.1 p.2) : Set _) := by
        intro p hp q hq heq
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hp hq
        rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Prod.ext h1 h2
        · exfalso; rw [h1] at hp; exact Finset.disjoint_left.mp hdisj hp.1.1 hq.1.2
      rw [Finset.card_image_of_injOn hinj]
      have hcount : ((V' ×ˢ S').filter fun p ↦ G.Adj p.1 p.2).card =
          ∑ a ∈ V', (S'.filter fun b ↦ G.Adj a b).card := by
        rw [Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_product]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [Finset.card_filter]
      rw [hcount, hcross_eq]
    have hmem_new : s(u, v) ∈ G.edgeFinset \ base.initGraph.edgeFinset := by
      simp only [Finset.mem_sdiff, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
      exact ⟨hadjG, hnotG'⟩
    have hnotP : s(u, v) ∉ P := by
      intro hmem
      obtain ⟨p, hp, heq⟩ := Finset.mem_image.mp hmem
      simp only [Finset.mem_filter, Finset.mem_product] at hp
      rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Finset.disjoint_left.mp hdisj hp.1.1 hu
      · exact Finset.disjoint_left.mp hdisj hp.1.1 hv
    have hgt : M * k < (G.edgeFinset \ base.initGraph.edgeFinset).card := by
      have h1 : (insert s(u, v) P).card ≤ (G.edgeFinset \ base.initGraph.edgeFinset).card :=
        Finset.card_le_card (Finset.insert_subset_iff.mpr ⟨hmem_new, hPsub⟩)
      rw [Finset.card_insert_of_notMem hnotP, hPcard] at h1
      omega
    omega
  let S : Finset (Fin hAdj.length) :=
    Finset.univ.filter fun u ↦ (⟨u.1, by omega⟩ : Fin base.numPlayers) ∈ S'
  have hScard : S.card = k := by
    rw [← hS'_card]
    refine Finset.card_bij (fun u _ ↦ ⟨u.1, by omega⟩)
      (fun u hu ↦ (Finset.mem_filter.mp hu).2)
      (fun a _ b _ hab ↦ Fin.ext (by simpa using congrArg Fin.val hab))
      (fun u hu ↦ ⟨⟨u.1, (Finset.mem_filter.mp hu).2.2⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩, Fin.ext rfl⟩)
  refine ⟨S, fun a ha b hb hab ↦ ?_, hScard⟩
  let a' : Fin base.numPlayers := ⟨a.1, by omega⟩
  let b' : Fin base.numPlayers := ⟨b.1, by omega⟩
  have ha' : a' ∈ S' := (Finset.mem_filter.mp ha).2
  have hb' : b' ∈ S' := (Finset.mem_filter.mp hb).2
  have hdeg_a := ((cliqueConvexBase_mem_degSet_iff hAdj k M a' _).mp
    (heq.1 a' (Finset.mem_filter.mp ha').2.1)).2
  rw [hdeg_split a'] at hdeg_a
  have hV'le : (V'.filter fun v ↦ G.Adj a' v).card ≤ M :=
    (Finset.card_filter_le _ _).trans hV'card.le
  have hS'ge : k - 1 ≤ (S'.filter fun v ↦ G.Adj a' v).card := by omega
  have hsub : S'.filter (fun v ↦ G.Adj a' v) ⊆ S'.erase a' := fun v hv ↦
    Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hv).2.ne.symm, (Finset.mem_filter.mp hv).1⟩
  have heq_nb : S'.filter (fun v ↦ G.Adj a' v) = S'.erase a' :=
    Finset.eq_of_subset_of_card_le hsub
      (by rw [Finset.card_erase_of_mem ha', hS'_card]; exact hS'ge)
  have hb_in : b' ∈ S'.filter (fun v ↦ G.Adj a' v) := by
    rw [heq_nb, Finset.mem_erase]
    exact ⟨fun h ↦ hab (Fin.ext (congrArg Fin.val h).symm), hb'⟩
  have hadjG' := hno_added_in_S' a' ha' b' hb' (Finset.mem_filter.mp hb_in).2
  rw [cliqueConvexBase_adj_iff] at hadjG'
  rcases hadjG' with ⟨_, _, hH⟩ | ⟨h1, _, _⟩
  · exact hH
  · have h1' : hAdj.length ≤ a.1 := h1
    have := a.2; omega

/-- Transfer `Clique` membership to `Fin n` on `adjTableGraph (graphAdjMatrix G)`. -/
private theorem clique_iff_finGraph (x : CliqueInstance) :
    x ∈ Clique ↔
      ∃ S : Finset (Fin (graphAdjMatrix x.graph).length),
        (adjTableGraph (graphAdjMatrix x.graph)).IsNClique x.m S := by
  let e : Fin (graphAdjMatrix x.graph).length ≃ {v // v ∈ x.graph.vertices} :=
    (finCongr (graphAdjMatrix_length x.graph)).trans x.graph.vertexEquiv
  have he_adj : ∀ u v, (adjTableGraph (graphAdjMatrix x.graph)).Adj u v ↔
      x.graph.induced.Adj (e u) (e v) := fun u v ↦ adjTableGraph_graphAdjMatrix_iff x.graph u v
  constructor
  · rintro ⟨S, hS⟩
    refine ⟨S.map e.symm.toEmbedding, ?_, ?_⟩
    · intro a ha b hb hab
      rw [Finset.coe_map, Set.mem_image] at ha hb
      obtain ⟨a', ha', rfl⟩ := ha
      obtain ⟨b', hb', rfl⟩ := hb
      simp only [Equiv.coe_toEmbedding] at hab ⊢
      rw [he_adj, e.apply_symm_apply, e.apply_symm_apply]
      exact hS.1 ha' hb' (fun h ↦ hab (congrArg e.symm h))
    · rw [Finset.card_map, hS.2]
  · rintro ⟨T, hT⟩
    refine ⟨T.map e.toEmbedding, ?_, ?_⟩
    · intro a ha b hb hab
      rw [Finset.coe_map, Set.mem_image] at ha hb
      obtain ⟨a', ha', rfl⟩ := ha
      obtain ⟨b', hb', rfl⟩ := hb
      simp only [Equiv.coe_toEmbedding] at hab ⊢
      rw [← he_adj]
      exact hT.1 ha' hb' (fun h ↦ hab (congrArg e h))
    · rw [Finset.card_map, hT.2]

/-- Canonical 1-node YES instance of `NDDSBase` (convex, unit-add/free-remove, `D_0 = {0}`). -/
private def yesConvexBase : NDDSBase := ⟨[[false]], [[some 0]], [[true]], 0⟩

/-- Canonical 1-node NO instance of `NDDSBase` (convex, unit-add/free-remove, `D_0 = ∅`). -/
private def noConvexBase : NDDSBase := ⟨[[false]], [[some 0]], [[false]], 0⟩

private theorem yesConvexBase_props :
    yesConvexBase.IsConvex ∧ yesConvexBase.IsUnitAddFreeRemove ∧
      yesConvexBase.HasSolution (psneSuperset (Finset.univ)) ∧
      yesConvexBase.HasSolution (psneAtLeast 1) := by
  have h1 : yesConvexBase.numPlayers = 1 := rfl
  have heq0 : ∀ u : Fin yesConvexBase.numPlayers, u.1 = 0 := fun u ↦ by have := u.2; omega
  have hsub : ∀ u v : Fin yesConvexBase.numPlayers, u = v := fun u v ↦ Fin.ext (by
    rw [heq0 u, heq0 v])
  have heq_univ : let _ : DecidableRel yesConvexBase.initGraph.Adj := Classical.decRel _
      IsDegreeSetEquilibrium yesConvexBase.initGraph yesConvexBase.degSet Finset.univ := by
    classical
    rw [isDegreeSetEquilibrium_iff]
    refine ⟨fun i _ ↦ ?_, fun i hi ↦ (hi (Finset.mem_univ i)).elim⟩
    rw [NDDSBase.mem_degSet_iff]
    have h0 :
        @investingNeighbors _ yesConvexBase.initGraph (Classical.decRel _) Finset.univ i = 0 := by
      have hlt :=
        @investingNeighbors_lt_card _ _ yesConvexBase.initGraph (Classical.decRel _) Finset.univ i
      have hcard := (Fintype.card_fin yesConvexBase.numPlayers).trans h1
      omega
    rw [h0, heq0 i]; simp [yesConvexBase, NDDSBase.numPlayers_eq]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [NDDSBase.isConvex_iff]; intro i; rw [isUpwardClosed_iff]
    refine ⟨fun z hz ↦ (NDDSBase.mem_degSet_iff _ _ _).mp hz |>.1, fun a b hab hblt ha ↦ ?_⟩
    have : b = 0 := by omega
    subst this; have : a = 0 := by omega
    subst this; exact ha
  · rw [NDDSBase.isUnitAddFreeRemove_iff]; intro u v huv
    exact (huv (hsub u v)).elim
  · rw [NDDSBase.hasSolution_iff, hasNDDSDesign_iff]
    exact ⟨yesConvexBase.initGraph, by simp [modCost_eq_sum_symmDiff], Finset.univ,
      by simp [mem_psneSuperset_iff], heq_univ⟩
  · rw [NDDSBase.hasSolution_iff, hasNDDSDesign_iff]
    exact ⟨yesConvexBase.initGraph, by simp [modCost_eq_sum_symmDiff], Finset.univ,
      by rw [mem_psneAtLeast_iff, Finset.card_univ, Fintype.card_fin, h1], heq_univ⟩

private theorem noConvexBase_props :
    noConvexBase.IsConvex ∧ noConvexBase.IsUnitAddFreeRemove ∧
      ¬ noConvexBase.HasSolution (psneSuperset (Finset.univ)) ∧
      ¬ noConvexBase.HasSolution (psneAtLeast 1) := by
  have h1 : noConvexBase.numPlayers = 1 := rfl
  have heq0 : ∀ u : Fin noConvexBase.numPlayers, u.1 = 0 := fun u ↦ by have := u.2; omega
  have hsub : ∀ u v : Fin noConvexBase.numPlayers, u = v := fun u v ↦ Fin.ext (by
    rw [heq0 u, heq0 v])
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [NDDSBase.isConvex_iff]; intro i; rw [isUpwardClosed_iff]
    refine ⟨fun z hz ↦ (NDDSBase.mem_degSet_iff _ _ _).mp hz |>.1, fun a b _ _ ha ↦ ?_⟩
    rw [NDDSBase.mem_degSet_iff] at ha
    have : a = 0 := by omega
    subst this; rw [heq0 i] at ha; simp [noConvexBase] at ha
  · rw [NDDSBase.isUnitAddFreeRemove_iff]; intro u v huv
    exact (huv (hsub u v)).elim
  · rw [NDDSBase.hasSolution_iff, hasNDDSDesign_iff]
    rintro ⟨G, _, I, hI, heq⟩
    classical
    rw [mem_psneSuperset_iff] at hI
    rw [isDegreeSetEquilibrium_iff] at heq
    let z0 : Fin noConvexBase.numPlayers := ⟨0, by omega⟩
    have h0 := heq.1 z0 (hI (Finset.mem_univ _))
    rw [NDDSBase.mem_degSet_iff] at h0
    have hd : @investingNeighbors _ G (Classical.decRel _) I z0 = 0 := by
      have hlt := @investingNeighbors_lt_card _ _ G (Classical.decRel _) I z0
      have hcard := (Fintype.card_fin noConvexBase.numPlayers).trans h1
      omega
    rw [hd] at h0; simp [noConvexBase, z0] at h0
  · rw [NDDSBase.hasSolution_iff, hasNDDSDesign_iff]
    rintro ⟨G, _, I, hI, heq⟩
    classical
    rw [mem_psneAtLeast_iff] at hI
    obtain ⟨u, hu⟩ := Finset.card_pos.mp (by omega : 0 < I.card)
    rw [isDegreeSetEquilibrium_iff] at heq
    have h0 := heq.1 u hu
    rw [NDDSBase.mem_degSet_iff] at h0
    have hd : @investingNeighbors _ G (Classical.decRel _) I u = 0 := by
      have hlt := @investingNeighbors_lt_card _ _ G (Classical.decRel _) I u
      have hcard := (Fintype.card_fin noConvexBase.numPlayers).trans h1
      omega
    rw [hd, heq0 u] at h0; simp [noConvexBase] at h0

private theorem countP_range_lt_eq_min (m n : ℕ) :
    ((List.range n).countP fun j ↦ decide (j < m)) = min m n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.countP_append, ih, List.countP_cons, List.countP_nil]
    by_cases h : k < m <;> simp [h] <;> omega

private theorem computableInPolyTime_min_bin_unary {α : Type} {enc : α ↪ List Bool}
    {fBin fUn : α → ℕ} (hfBin : ComputableInPolyTime fBin enc encNat)
    (hfUn : ComputableInPolyTime fUn enc encUnary) :
    ComputableInPolyTime (fun x ↦ min (fBin x) (fUn x)) enc encUnary := by
  have hc : ComputableInPolyTime
      (fun x ↦ (List.range (fUn x)).countP fun j ↦ decide (j < fBin x)) enc encUnary := by
    apply countPWithInput (range.comp hfUn)
    exact binary_lt.comp ((unary_to_binary.comp (snd _ _)).prod (hfBin.comp (fst _ _)))
  have hfun : (fun x ↦ min (fBin x) (fUn x)) =
      (fun x ↦ (List.range (fUn x)).countP fun j ↦ decide (j < fBin x)) :=
    funext fun x ↦ (countP_range_lt_eq_min (fBin x) (fUn x)).symm
  rw [hfun]; exact hc

/-! ### Theorem 3.4 (`th:convex-supS-hardness`): `NDDS(convex, ⊇ S)` -/

/-- Theorem 3.4 reduction from `Clique` to `NDDS(convex, ⊇ S)` with unit additions and free
removals. -/
def cliqueToConvexSuperset (x : CliqueInstance) : NDDSSubsetInstance :=
  let hAdj := graphAdjMatrix x.graph
  let n := hAdj.length
  if decide (x.m = 0) then ⟨yesConvexBase, [true]⟩
  else if decide (x.m = 1) then
    if decide (1 ≤ n) then ⟨yesConvexBase, [true]⟩ else ⟨noConvexBase, [true]⟩
  else if decide (x.m ≤ n) then
    let M := n * x.m
    let base := cliqueConvexBase hAdj x.m M
    let target := (List.range (n + M)).map fun i ↦ decide (n ≤ i)
    ⟨base, target⟩
  else
    ⟨noConvexBase, [true]⟩

/-- `cliqueToConvexSuperset` is polynomial-time. -/
theorem computableInPolyTime_cliqueToConvexSuperset :
    ComputableInPolyTime cliqueToConvexSuperset encCliqueInstance encNDDSSubsetInstance := by
  have hHAdj : ComputableInPolyTime (fun x : CliqueInstance ↦ graphAdjMatrix x.graph)
      encCliqueInstance (encList (encList encBool)) := by fun_prop
  have hn : ComputableInPolyTime (fun x : CliqueInstance ↦ (graphAdjMatrix x.graph).length)
      encCliqueInstance encUnary := (length_list (encList encBool)).comp hHAdj
  have hmBin : ComputableInPolyTime (fun x : CliqueInstance ↦ x.m)
      encCliqueInstance encNat := by fun_prop
  have hCond0 : ComputableInPolyTime (fun x : CliqueInstance ↦ decide (x.m = 0))
      encCliqueInstance encBool := hmBin.decide_eq' (const 0)
  have hCond1 : ComputableInPolyTime (fun x : CliqueInstance ↦ decide (x.m = 1))
      encCliqueInstance encBool := hmBin.decide_eq' (const 1)
  have hCond1n : ComputableInPolyTime
      (fun x : CliqueInstance ↦ decide (1 ≤ (graphAdjMatrix x.graph).length))
      encCliqueInstance encBool := unary_le.comp ((const 1).prod hn)
  have hCondLe : ComputableInPolyTime
      (fun x : CliqueInstance ↦ decide (x.m ≤ (graphAdjMatrix x.graph).length))
      encCliqueInstance encBool :=
    binary_le.comp (hmBin.prod (unary_to_binary.comp hn))
  have hmCap : ComputableInPolyTime
      (fun x : CliqueInstance ↦ min x.m (graphAdjMatrix x.graph).length)
      encCliqueInstance encUnary :=
    computableInPolyTime_min_bin_unary hmBin hn
  have hM : ComputableInPolyTime
      (fun x : CliqueInstance ↦
        (graphAdjMatrix x.graph).length * min x.m (graphAdjMatrix x.graph).length)
      encCliqueInstance encUnary := unary_mul.comp (hn.prod hmCap)
  have hMainCap : ComputableInPolyTime
      (fun x : CliqueInstance ↦
        let n := (graphAdjMatrix x.graph).length
        let k := min x.m n
        let M := n * k
        NDDSSubsetInstance.mk (cliqueConvexBase (graphAdjMatrix x.graph) k M)
          ((List.range (n + M)).map fun i ↦ decide (n ≤ i)))
      encCliqueInstance encNDDSSubsetInstance := by
    have hBase := computableInPolyTime_cliqueConvexBase.comp ((hHAdj.prod hmCap).prod hM)
    have hTgt : ComputableInPolyTime
        (fun x : CliqueInstance ↦
          (List.range ((graphAdjMatrix x.graph).length +
            (graphAdjMatrix x.graph).length * min x.m (graphAdjMatrix x.graph).length)).map
            fun i ↦ decide ((graphAdjMatrix x.graph).length ≤ i))
        encCliqueInstance (encList encBool) := by
      apply mapWithInput (range.comp (unary_add.comp (hn.prod hM)))
      exact unary_le.comp ((hn.comp (fst _ _)).prod (snd _ _))
    exact computableInPolyTime_nddsSubset_mk hBase hTgt
  let yesSub : NDDSSubsetInstance := ⟨yesConvexBase, [true]⟩
  let noSub : NDDSSubsetInstance := ⟨noConvexBase, [true]⟩
  have h1 : ComputableInPolyTime
      (fun x : CliqueInstance ↦
        if decide (1 ≤ (graphAdjMatrix x.graph).length) = true then yesSub else noSub)
      encCliqueInstance encNDDSSubsetInstance :=
    ComputableInPolyTime.ite hCond1n (const yesSub) (const noSub)
  have h2 : ComputableInPolyTime
      (fun x : CliqueInstance ↦
        if decide (x.m ≤ (graphAdjMatrix x.graph).length) = true then
          let n := (graphAdjMatrix x.graph).length
          let k := min x.m n
          let M := n * k
          NDDSSubsetInstance.mk (cliqueConvexBase (graphAdjMatrix x.graph) k M)
            ((List.range (n + M)).map fun i ↦ decide (n ≤ i))
        else noSub)
      encCliqueInstance encNDDSSubsetInstance :=
    ComputableInPolyTime.ite hCondLe hMainCap (const noSub)
  have hAll := ComputableInPolyTime.ite hCond0 (const yesSub)
    (ComputableInPolyTime.ite hCond1 h1 h2)
  have hfun : cliqueToConvexSuperset = (fun x : CliqueInstance ↦
      if decide (x.m = 0) = true then yesSub
      else if decide (x.m = 1) = true then
        if decide (1 ≤ (graphAdjMatrix x.graph).length) = true then yesSub else noSub
      else if decide (x.m ≤ (graphAdjMatrix x.graph).length) = true then
        let n := (graphAdjMatrix x.graph).length
        let k := min x.m n
        let M := n * k
        NDDSSubsetInstance.mk (cliqueConvexBase (graphAdjMatrix x.graph) k M)
          ((List.range (n + M)).map fun i ↦ decide (n ≤ i))
      else noSub) := funext fun x ↦ by
    unfold cliqueToConvexSuperset
    by_cases h0 : x.m = 0
    · simp [h0, yesSub]
    · by_cases h1' : x.m = 1
      · simp [h1', yesSub, noSub]
      · by_cases hle : x.m ≤ (graphAdjMatrix x.graph).length
        · simp [h0, h1', hle]
        · simp [h0, h1', hle, noSub]
  rw [hfun]; exact hAll

/-- Exact correctness of Theorem 3.4 reduction for `NDDS(convex, ⊇ S)`. -/
theorem cliqueToConvexSuperset_mem_iff (x : CliqueInstance) :
    x ∈ Clique ↔ cliqueToConvexSuperset x ∈ NDDSConvexSupersetUnitAddFreeRemove := by
  rw [clique_iff_finGraph]
  let hAdj := graphAdjMatrix x.graph
  let n := hAdj.length
  have hTyes : (NDDSSubsetInstance.mk yesConvexBase [true]).targetSet = Finset.univ := by
    ext i; rw [NDDSSubsetInstance.mem_targetSet_iff]
    have hi : i.1 = 0 := by have := i.2; change i.1 < 1 at this; omega
    simp [hi]
  have hTno : (NDDSSubsetInstance.mk noConvexBase [true]).targetSet = Finset.univ := by
    ext i; rw [NDDSSubsetInstance.mem_targetSet_iff]
    have hi : i.1 = 0 := by have := i.2; change i.1 < 1 at this; omega
    simp [hi]
  by_cases hm0 : x.m = 0
  · have hval : cliqueToConvexSuperset x = ⟨yesConvexBase, [true]⟩ := by
      simp [cliqueToConvexSuperset, hm0]
    rw [hval, mem_NDDSConvexSupersetUnitAddFreeRemove_iff, hTyes]
    have ⟨hc, hu, hs, _⟩ := yesConvexBase_props
    exact ⟨fun _ ↦ ⟨hc, hu, hs⟩, fun _ ↦ ⟨∅, by simp [hm0]⟩⟩
  · by_cases hm1 : x.m = 1
    · by_cases hn1 : 1 ≤ n
      · have hval : cliqueToConvexSuperset x = ⟨yesConvexBase, [true]⟩ := by
          have hn1' : 1 ≤ (graphAdjMatrix x.graph).length := hn1
          simp [cliqueToConvexSuperset, hm1, hn1']
        rw [hval, mem_NDDSConvexSupersetUnitAddFreeRemove_iff, hTyes]
        have ⟨hc, hu, hs, _⟩ := yesConvexBase_props
        have hpos : 0 < hAdj.length := hn1
        exact ⟨fun _ ↦ ⟨hc, hu, hs⟩, fun _ ↦ ⟨{⟨0, hpos⟩}, by simp [hm1]⟩⟩
      · have hval : cliqueToConvexSuperset x = ⟨noConvexBase, [true]⟩ := by
          have hn1' : ¬ 1 ≤ (graphAdjMatrix x.graph).length := hn1
          simp [cliqueToConvexSuperset, hm1, hn1']
        rw [hval, mem_NDDSConvexSupersetUnitAddFreeRemove_iff, hTno]
        have ⟨_, _, hns, _⟩ := noConvexBase_props
        constructor
        · rintro ⟨S, hS⟩
          have : S.card ≤ n := by simpa using Finset.card_le_univ S
          have := hS.2; omega
        · rintro ⟨_, _, hs⟩; exact (hns hs).elim
    · by_cases hmn : x.m ≤ n
      · have hk2 : 2 ≤ x.m := by omega
        let M := n * x.m
        let base := cliqueConvexBase hAdj x.m M
        let tgt : List Bool := (List.range (n + M)).map fun i ↦ decide (n ≤ i)
        have hval : cliqueToConvexSuperset x = ⟨base, tgt⟩ := by
          have hmn' : x.m ≤ (graphAdjMatrix x.graph).length := hmn
          simp [cliqueToConvexSuperset, hm0, hm1, hmn', base, tgt, M, n, hAdj]
        rw [hval, mem_NDDSConvexSupersetUnitAddFreeRemove_iff]
        have hN : base.numPlayers = n + M := cliqueConvexBase_numPlayers hAdj x.m M
        have hTgt : ∀ i : Fin base.numPlayers,
            i ∈ (NDDSSubsetInstance.mk base tgt).targetSet ↔ n ≤ i.1 := by
          intro i
          rw [NDDSSubsetInstance.mem_targetSet_iff]
          have hiN : i.1 < n + M := hN ▸ i.2
          simp only [tgt, list_getD_range_map _ _ _ hiN, decide_eq_true_eq]
        have hc : base.IsConvex := cliqueConvexBase_isConvex hAdj x.m M
        have hu : base.IsUnitAddFreeRemove := cliqueConvexBase_isUnitAddFreeRemove hAdj x.m M
        simp only [hc, hu, true_and, NDDSBase.hasSolution_iff, hasNDDSDesign_iff,
          mem_psneSuperset_iff]
        constructor
        · rintro ⟨S, hS⟩
          obtain ⟨G, hcost, I, hV', _, heq⟩ := cliqueConvexBase_forward hk2 hmn le_rfl hS
          exact ⟨G, hcost, I, fun i hi ↦ hV' i ((hTgt i).mp hi), heq⟩
        · rintro ⟨G, hcost, I, hsub, heq⟩
          exact cliqueConvexBase_converse_of_superset hk2 hmn le_rfl hcost
            (fun i hi ↦ hsub ((hTgt i).mpr hi)) heq
      · have hval : cliqueToConvexSuperset x = ⟨noConvexBase, [true]⟩ := by
          have hmn' : ¬ x.m ≤ (graphAdjMatrix x.graph).length := hmn
          simp [cliqueToConvexSuperset, hm0, hm1, hmn']
        rw [hval, mem_NDDSConvexSupersetUnitAddFreeRemove_iff, hTno]
        have ⟨_, _, hns, _⟩ := noConvexBase_props
        constructor
        · rintro ⟨S, hS⟩
          have : S.card ≤ n := by simpa using Finset.card_le_univ S
          have := hS.2; omega
        · rintro ⟨_, _, hs⟩; exact (hns hs).elim

private theorem cliqueToConvexSuperset_isConvex_and_unit (x : CliqueInstance) :
    (cliqueToConvexSuperset x).base.IsConvex ∧
      (cliqueToConvexSuperset x).base.IsUnitAddFreeRemove := by
  unfold cliqueToConvexSuperset
  dsimp only
  split_ifs
  · exact ⟨yesConvexBase_props.1, yesConvexBase_props.2.1⟩
  · exact ⟨yesConvexBase_props.1, yesConvexBase_props.2.1⟩
  · exact ⟨noConvexBase_props.1, noConvexBase_props.2.1⟩
  · exact ⟨cliqueConvexBase_isConvex _ _ _, cliqueConvexBase_isUnitAddFreeRemove _ _ _⟩
  · exact ⟨noConvexBase_props.1, noConvexBase_props.2.1⟩

/-- Theorem 3.4 (`th:convex-supS-hardness`): `NDDS(convex, ⊇ S)` with unit edge additions and
free edge removals is `NP`-hard. -/
theorem nddsConvexSupersetUnitAddFreeRemove_npHard :
    NPHard encNDDSSubsetInstance NDDSConvexSupersetUnitAddFreeRemove :=
  Clique_npHard.trans
    ⟨cliqueToConvexSuperset, computableInPolyTime_cliqueToConvexSuperset,
      cliqueToConvexSuperset_mem_iff⟩

/-- Theorem 3.4 (`th:convex-supS-hardness`): `NDDS(convex, ⊇ S)` with unit edge additions and
free edge removals is `NP`-complete. -/
theorem nddsConvexSupersetUnitAddFreeRemove_npComplete :
    NPComplete encNDDSSubsetInstance NDDSConvexSupersetUnitAddFreeRemove :=
  ⟨nddsConvexSupersetUnitAddFreeRemove_mem_NP, nddsConvexSupersetUnitAddFreeRemove_npHard⟩

/-- Theorem 3.4 (`th:convex-supS-hardness`): `NDDS(convex, ⊇ S)` is `NP`-hard. -/
theorem nddsConvexSuperset_npHard : NPHard encNDDSSubsetInstance NDDSConvexSuperset :=
  Clique_npHard.trans
    ⟨cliqueToConvexSuperset, computableInPolyTime_cliqueToConvexSuperset, fun x ↦ by
      rw [cliqueToConvexSuperset_mem_iff x, mem_NDDSConvexSupersetUnitAddFreeRemove_iff,
        mem_NDDSConvexSuperset_iff]
      obtain ⟨_, hu⟩ := cliqueToConvexSuperset_isConvex_and_unit x
      simp [hu]⟩

/-- Theorem 3.4 (`th:convex-supS-hardness`): `NDDS(convex, ⊇ S)` is `NP`-complete (Table 1). -/
theorem nddsConvexSuperset_npComplete : NPComplete encNDDSSubsetInstance NDDSConvexSuperset :=
  ⟨nddsConvexSuperset_mem_NP, nddsConvexSuperset_npHard⟩

/-! ### Section 3 & Table 1: `NDDS(convex, ≥ r)` with unit additions and free removals -/

/-- Reduction from `Clique` to `NDDS(convex, ≥ r)` with unit additions and free removals,
using clique size `M = n * (k + 1)` and threshold `r = M + k`. -/
def cliqueToConvexAtLeast (x : CliqueInstance) : NDDSCardInstance :=
  let hAdj := graphAdjMatrix x.graph
  let n := hAdj.length
  if decide (x.m = 0) then ⟨yesConvexBase, 1⟩
  else if decide (x.m = 1) then
    if decide (1 ≤ n) then ⟨yesConvexBase, 1⟩ else ⟨noConvexBase, 1⟩
  else if decide (x.m ≤ n) then
    let M := n * (x.m + 1)
    ⟨cliqueConvexBase hAdj x.m M, M + x.m⟩
  else
    ⟨noConvexBase, 1⟩

/-- `cliqueToConvexAtLeast` is polynomial-time. -/
theorem computableInPolyTime_cliqueToConvexAtLeast :
    ComputableInPolyTime cliqueToConvexAtLeast encCliqueInstance encNDDSCardInstance := by
  have hHAdj : ComputableInPolyTime (fun x : CliqueInstance ↦ graphAdjMatrix x.graph)
      encCliqueInstance (encList (encList encBool)) := by fun_prop
  have hn : ComputableInPolyTime (fun x : CliqueInstance ↦ (graphAdjMatrix x.graph).length)
      encCliqueInstance encUnary := (length_list (encList encBool)).comp hHAdj
  have hmBin : ComputableInPolyTime (fun x : CliqueInstance ↦ x.m)
      encCliqueInstance encNat := by fun_prop
  have hCond0 : ComputableInPolyTime (fun x : CliqueInstance ↦ decide (x.m = 0))
      encCliqueInstance encBool := hmBin.decide_eq' (const 0)
  have hCond1 : ComputableInPolyTime (fun x : CliqueInstance ↦ decide (x.m = 1))
      encCliqueInstance encBool := hmBin.decide_eq' (const 1)
  have hCond1n : ComputableInPolyTime
      (fun x : CliqueInstance ↦ decide (1 ≤ (graphAdjMatrix x.graph).length))
      encCliqueInstance encBool := unary_le.comp ((const 1).prod hn)
  have hCondLe : ComputableInPolyTime
      (fun x : CliqueInstance ↦ decide (x.m ≤ (graphAdjMatrix x.graph).length))
      encCliqueInstance encBool :=
    binary_le.comp (hmBin.prod (unary_to_binary.comp hn))
  have hmCap : ComputableInPolyTime
      (fun x : CliqueInstance ↦ min x.m (graphAdjMatrix x.graph).length)
      encCliqueInstance encUnary :=
    computableInPolyTime_min_bin_unary hmBin hn
  have hM : ComputableInPolyTime
      (fun x : CliqueInstance ↦
        (graphAdjMatrix x.graph).length * (min x.m (graphAdjMatrix x.graph).length + 1))
      encCliqueInstance encUnary :=
    unary_mul.comp (hn.prod (unary_add.comp (hmCap.prod (const 1))))
  have hMainCap : ComputableInPolyTime
      (fun x : CliqueInstance ↦
        let n := (graphAdjMatrix x.graph).length
        let k := min x.m n
        let M := n * (k + 1)
        NDDSCardInstance.mk (cliqueConvexBase (graphAdjMatrix x.graph) k M) (M + k))
      encCliqueInstance encNDDSCardInstance :=
    computableInPolyTime_nddsCard_mk
      (computableInPolyTime_cliqueConvexBase.comp ((hHAdj.prod hmCap).prod hM))
      (unary_to_binary.comp (unary_add.comp (hM.prod hmCap)))
  let yesCard : NDDSCardInstance := ⟨yesConvexBase, 1⟩
  let noCard : NDDSCardInstance := ⟨noConvexBase, 1⟩
  have h1 : ComputableInPolyTime
      (fun x : CliqueInstance ↦
        if decide (1 ≤ (graphAdjMatrix x.graph).length) = true then yesCard else noCard)
      encCliqueInstance encNDDSCardInstance :=
    ComputableInPolyTime.ite hCond1n (const yesCard) (const noCard)
  have h2 : ComputableInPolyTime
      (fun x : CliqueInstance ↦
        if decide (x.m ≤ (graphAdjMatrix x.graph).length) = true then
          let n := (graphAdjMatrix x.graph).length
          let k := min x.m n
          let M := n * (k + 1)
          NDDSCardInstance.mk (cliqueConvexBase (graphAdjMatrix x.graph) k M) (M + k)
        else noCard)
      encCliqueInstance encNDDSCardInstance :=
    ComputableInPolyTime.ite hCondLe hMainCap (const noCard)
  have hAll := ComputableInPolyTime.ite hCond0 (const yesCard)
    (ComputableInPolyTime.ite hCond1 h1 h2)
  have hfun : cliqueToConvexAtLeast = (fun x : CliqueInstance ↦
      if decide (x.m = 0) = true then yesCard
      else if decide (x.m = 1) = true then
        if decide (1 ≤ (graphAdjMatrix x.graph).length) = true then yesCard else noCard
      else if decide (x.m ≤ (graphAdjMatrix x.graph).length) = true then
        let n := (graphAdjMatrix x.graph).length
        let k := min x.m n
        let M := n * (k + 1)
        NDDSCardInstance.mk (cliqueConvexBase (graphAdjMatrix x.graph) k M) (M + k)
      else noCard) := funext fun x ↦ by
    unfold cliqueToConvexAtLeast
    by_cases h0 : x.m = 0
    · simp [h0, yesCard]
    · by_cases h1' : x.m = 1
      · simp [h1', yesCard, noCard]
      · by_cases hle : x.m ≤ (graphAdjMatrix x.graph).length
        · simp [h0, h1', hle]
        · simp [h0, h1', hle, noCard]
  rw [hfun]; exact hAll

private theorem cliqueConvexBase_card_implies_superset {hAdj : List (List Bool)} {k : ℕ}
    (hk2 : 2 ≤ k) (hkn : k ≤ hAdj.length)
    {G : SimpleGraph (Fin (cliqueConvexBase hAdj k (hAdj.length * (k + 1))).numPlayers)}
    (hcost : modCost (cliqueConvexBase hAdj k (hAdj.length * (k + 1))).initGraph G
      (cliqueConvexBase hAdj k (hAdj.length * (k + 1))).edgeCost ≤
        ((cliqueConvexBase hAdj k (hAdj.length * (k + 1))).budget : ENNReal))
    {I : Finset (Fin (cliqueConvexBase hAdj k (hAdj.length * (k + 1))).numPlayers)}
    (hcard : hAdj.length * (k + 1) + k ≤ I.card)
    (heq : let _ : DecidableRel G.Adj := Classical.decRel G.Adj
      IsDegreeSetEquilibrium G (cliqueConvexBase hAdj k (hAdj.length * (k + 1))).degSet I) :
    ∀ i : Fin (cliqueConvexBase hAdj k (hAdj.length * (k + 1))).numPlayers,
      hAdj.length ≤ i.1 → i ∈ I := by
  classical
  let M := hAdj.length * (k + 1)
  let base := cliqueConvexBase hAdj k M
  have hN : base.numPlayers = hAdj.length + M := cliqueConvexBase_numPlayers hAdj k M
  have hadded_le : (G.edgeFinset \ base.initGraph.edgeFinset).card ≤ M * k := by
    rw [modCost_of_isUnitAddFreeRemove (cliqueConvexBase_isUnitAddFreeRemove hAdj k M) G] at hcost
    exact_mod_cast hcost
  let V'I : Finset (Fin base.numPlayers) :=
    Finset.univ.filter fun u ↦ u ∈ I ∧ hAdj.length ≤ u.1
  let S'I : Finset (Fin base.numPlayers) :=
    Finset.univ.filter fun u ↦ u ∈ I ∧ u.1 < hAdj.length
  have hdisj : Disjoint V'I S'I := by
    rw [Finset.disjoint_left]
    intro u h1 h2
    have := (Finset.mem_filter.mp h1).2.2
    have := (Finset.mem_filter.mp h2).2.2
    omega
  have hI_eq : I = V'I ∪ S'I := by
    ext u
    simp only [V'I, S'I, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro huI
      by_cases h : hAdj.length ≤ u.1 <;> [exact Or.inl ⟨huI, h⟩; exact Or.inr ⟨huI, by omega⟩]
    · rintro (⟨huI, _⟩ | ⟨huI, _⟩) <;> exact huI
  have hV'I_le : V'I.card ≤ M := by
    rw [← Finset.card_range M]
    exact Finset.card_le_card_of_injOn (fun u ↦ u.1 - hAdj.length)
      (fun u hu ↦ by
        have huN : u.1 < hAdj.length + M := hN ▸ u.2
        have := (Finset.mem_filter.mp hu).2.2
        exact Finset.mem_range.mpr (by dsimp only; omega))
      (fun a ha b hb hab ↦ by
        have ha' := (Finset.mem_filter.mp ha).2.2
        have hb' := (Finset.mem_filter.mp hb).2.2
        have hab' : a.1 - hAdj.length = b.1 - hAdj.length := hab
        exact Fin.ext (by omega))
  have hS'I_le : S'I.card ≤ hAdj.length := by
    rw [← Finset.card_range hAdj.length]
    exact Finset.card_le_card_of_injOn (fun u ↦ u.1)
      (fun u hu ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hu).2.2)
      (fun a _ b _ hab ↦ Fin.ext hab)
  have hcard_sum : I.card = V'I.card + S'I.card := by
    rw [hI_eq, Finset.card_union_of_disjoint hdisj]
  have hV'I_card : V'I.card = M := by
    by_contra hne
    have hlt : V'I.card < M := lt_of_le_of_ne hV'I_le hne
    set t := M - V'I.card
    have ht_pos : 1 ≤ t := by omega
    have ht_le : t ≤ hAdj.length - k := by omega
    have hno : ∀ a ∈ V'I, ∀ b ∈ S'I, ¬ base.initGraph.Adj a b := by
      intro a ha b hb hadj
      have h1 := (Finset.mem_filter.mp ha).2.2
      have h2 := (Finset.mem_filter.mp hb).2.2
      rw [cliqueConvexBase_adj_iff] at hadj
      rcases hadj with ⟨ha', _, _⟩ | ⟨_, hb', _⟩ <;> omega
    rw [isDegreeSetEquilibrium_iff] at heq
    have hcross_each : ∀ v ∈ V'I, k + t ≤ (S'I.filter fun u ↦ G.Adj v u).card := by
      intro v hv
      have hvI : v ∈ I := (Finset.mem_filter.mp hv).2.1
      have hdeg := ((cliqueConvexBase_mem_degSet_iff hAdj k M v _).mp (heq.1 v hvI)).2
      rw [investingNeighbors_eq_card_filter] at hdeg
      have hsplit : (@Finset.filter _ (G.Adj v) (Classical.decRel G.Adj v) I).card =
          (V'I.filter fun j ↦ G.Adj v j).card + (S'I.filter fun j ↦ G.Adj v j).card := by
        rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisj)]
        congr 1
        conv_lhs => rw [hI_eq]
        exact Finset.filter_union _ _ _
      rw [hsplit] at hdeg
      have hle : (V'I.filter fun j ↦ G.Adj v j).card ≤ V'I.card - 1 := by
        have hsub : V'I.filter (fun j ↦ G.Adj v j) ⊆ V'I.erase v := fun j hj ↦
          Finset.mem_erase.mpr
            ⟨(Finset.mem_filter.mp hj).2.ne.symm, (Finset.mem_filter.mp hj).1⟩
        exact (Finset.card_le_card hsub).trans (by rw [Finset.card_erase_of_mem hv])
      have hMpos : 1 ≤ M := by dsimp [M]; nlinarith
      have hVpos : 1 ≤ V'I.card := Finset.card_pos.mpr ⟨v, hv⟩
      omega
    have hsum_ge : V'I.card * (k + t) ≤ ∑ v ∈ V'I, (S'I.filter fun u ↦ G.Adj v u).card := by
      calc V'I.card * (k + t) = ∑ _ ∈ V'I, (k + t) := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ ∑ v ∈ V'I, (S'I.filter fun u ↦ G.Adj v u).card := Finset.sum_le_sum hcross_each
    have htot : V'I.card * (k + t) ≤ M * k :=
      hsum_ge.trans ((card_cross_edges_le_added V'I S'I hdisj hno).trans hadded_le)
    have hVeq : V'I.card + t = M := by omega
    have hMeq : (M : ℤ) = (hAdj.length : ℤ) * ((k : ℤ) + 1) := by simp [M]
    zify at htot hVeq ht_pos ht_le hk2 hkn
    nlinarith
  let V' : Finset (Fin base.numPlayers) := Finset.univ.filter fun u ↦ hAdj.length ≤ u.1
  have hV'card : V'.card = M := card_tail_fin hN
  have hsub : V'I ⊆ V' := fun u hu ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hu).2.2⟩
  have heqV' : V'I = V' := Finset.eq_of_subset_of_card_le hsub (by rw [hV'I_card, hV'card])
  intro i hi
  have hi' : i ∈ V'I := by rw [heqV']; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
  exact (Finset.mem_filter.mp hi').2.1

/-- Exact correctness of `cliqueToConvexAtLeast` for `NDDS(convex, ≥ r)`. -/
theorem cliqueToConvexAtLeast_mem_iff (x : CliqueInstance) :
    x ∈ Clique ↔ cliqueToConvexAtLeast x ∈ NDDSConvexAtLeastUnitAddFreeRemove := by
  rw [clique_iff_finGraph]
  let hAdj := graphAdjMatrix x.graph
  let n := hAdj.length
  by_cases hm0 : x.m = 0
  · have hval : cliqueToConvexAtLeast x = ⟨yesConvexBase, 1⟩ := by
      simp [cliqueToConvexAtLeast, hm0]
    rw [hval, mem_NDDSConvexAtLeastUnitAddFreeRemove_iff]
    have ⟨hc, hu, _, hs⟩ := yesConvexBase_props
    exact ⟨fun _ ↦ ⟨hc, hu, hs⟩, fun _ ↦ ⟨∅, by simp [hm0]⟩⟩
  · by_cases hm1 : x.m = 1
    · by_cases hn1 : 1 ≤ n
      · have hval : cliqueToConvexAtLeast x = ⟨yesConvexBase, 1⟩ := by
          have hn1' : 1 ≤ (graphAdjMatrix x.graph).length := hn1
          simp [cliqueToConvexAtLeast, hm1, hn1']
        rw [hval, mem_NDDSConvexAtLeastUnitAddFreeRemove_iff]
        have ⟨hc, hu, _, hs⟩ := yesConvexBase_props
        have hpos : 0 < hAdj.length := hn1
        exact ⟨fun _ ↦ ⟨hc, hu, hs⟩, fun _ ↦ ⟨{⟨0, hpos⟩}, by simp [hm1]⟩⟩
      · have hval : cliqueToConvexAtLeast x = ⟨noConvexBase, 1⟩ := by
          have hn1' : ¬ 1 ≤ (graphAdjMatrix x.graph).length := hn1
          simp [cliqueToConvexAtLeast, hm1, hn1']
        rw [hval, mem_NDDSConvexAtLeastUnitAddFreeRemove_iff]
        have ⟨_, _, _, hns⟩ := noConvexBase_props
        constructor
        · rintro ⟨S, hS⟩
          have : S.card ≤ n := by simpa using Finset.card_le_univ S
          have := hS.2; omega
        · rintro ⟨_, _, hs⟩; exact (hns hs).elim
    · by_cases hmn : x.m ≤ n
      · have hk2 : 2 ≤ x.m := by omega
        let M := n * (x.m + 1)
        have hMge : n * x.m ≤ M := by dsimp [M]; nlinarith
        let base := cliqueConvexBase hAdj x.m M
        have hval : cliqueToConvexAtLeast x = ⟨base, M + x.m⟩ := by
          have hmn' : x.m ≤ (graphAdjMatrix x.graph).length := hmn
          simp [cliqueToConvexAtLeast, hm0, hm1, hmn', base, M, n, hAdj]
        rw [hval, mem_NDDSConvexAtLeastUnitAddFreeRemove_iff]
        have hc : base.IsConvex := cliqueConvexBase_isConvex hAdj x.m M
        have hu : base.IsUnitAddFreeRemove := cliqueConvexBase_isUnitAddFreeRemove hAdj x.m M
        simp only [hc, hu, true_and, NDDSBase.hasSolution_iff, hasNDDSDesign_iff,
          mem_psneAtLeast_iff]
        constructor
        · rintro ⟨S, hS⟩
          obtain ⟨G, hcost, I, _, hcard, heq⟩ := cliqueConvexBase_forward hk2 hmn hMge hS
          exact ⟨G, hcost, I, hcard.ge, heq⟩
        · rintro ⟨G, hcost, I, hcard, heq⟩
          have hV'all := cliqueConvexBase_card_implies_superset hk2 hmn hcost hcard heq
          exact cliqueConvexBase_converse_of_superset hk2 hmn hMge hcost hV'all heq
      · have hval : cliqueToConvexAtLeast x = ⟨noConvexBase, 1⟩ := by
          have hmn' : ¬ x.m ≤ (graphAdjMatrix x.graph).length := hmn
          simp [cliqueToConvexAtLeast, hm0, hm1, hmn']
        rw [hval, mem_NDDSConvexAtLeastUnitAddFreeRemove_iff]
        have ⟨_, _, _, hns⟩ := noConvexBase_props
        constructor
        · rintro ⟨S, hS⟩
          have : S.card ≤ n := by simpa using Finset.card_le_univ S
          have := hS.2; omega
        · rintro ⟨_, _, hs⟩; exact (hns hs).elim

private theorem cliqueToConvexAtLeast_isConvex_and_unit (x : CliqueInstance) :
    (cliqueToConvexAtLeast x).base.IsConvex ∧
      (cliqueToConvexAtLeast x).base.IsUnitAddFreeRemove := by
  unfold cliqueToConvexAtLeast
  dsimp only
  split_ifs
  · exact ⟨yesConvexBase_props.1, yesConvexBase_props.2.1⟩
  · exact ⟨yesConvexBase_props.1, yesConvexBase_props.2.1⟩
  · exact ⟨noConvexBase_props.1, noConvexBase_props.2.1⟩
  · exact ⟨cliqueConvexBase_isConvex _ _ _, cliqueConvexBase_isUnitAddFreeRemove _ _ _⟩
  · exact ⟨noConvexBase_props.1, noConvexBase_props.2.1⟩

/-- Section 3: `NDDS(convex, ≥ r)` with unit additions and free removals is `NP`-hard. -/
theorem nddsConvexAtLeastUnitAddFreeRemove_npHard :
    NPHard encNDDSCardInstance NDDSConvexAtLeastUnitAddFreeRemove :=
  Clique_npHard.trans
    ⟨cliqueToConvexAtLeast, computableInPolyTime_cliqueToConvexAtLeast,
      cliqueToConvexAtLeast_mem_iff⟩

/-- Section 3: `NDDS(convex, ≥ r)` with unit additions and free removals is `NP`-complete. -/
theorem nddsConvexAtLeastUnitAddFreeRemove_npComplete :
    NPComplete encNDDSCardInstance NDDSConvexAtLeastUnitAddFreeRemove :=
  ⟨nddsConvexAtLeastUnitAddFreeRemove_mem_NP, nddsConvexAtLeastUnitAddFreeRemove_npHard⟩

/-- Section 3 & Table 1: `NDDS(convex, ≥ r)` is `NP`-hard. -/
theorem nddsConvexAtLeast_npHard : NPHard encNDDSCardInstance NDDSConvexAtLeast :=
  Clique_npHard.trans
    ⟨cliqueToConvexAtLeast, computableInPolyTime_cliqueToConvexAtLeast, fun x ↦ by
      rw [cliqueToConvexAtLeast_mem_iff x, mem_NDDSConvexAtLeastUnitAddFreeRemove_iff,
        mem_NDDSConvexAtLeast_iff]
      obtain ⟨_, hu⟩ := cliqueToConvexAtLeast_isConvex_and_unit x
      simp [hu]⟩

/-- Section 3 & Table 1: `NDDS(convex, ≥ r)` is `NP`-complete. -/
theorem nddsConvexAtLeast_npComplete : NPComplete encNDDSCardInstance NDDSConvexAtLeast :=
  ⟨nddsConvexAtLeast_mem_NP, nddsConvexAtLeast_npHard⟩

end Papers.arxiv_2002_10627
