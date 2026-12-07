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

public import Papers.arxiv_2002_10627.TutteGadgetForward
public import CslibFrontier.Computability.Complexity.Reduction

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Nodup
import Mathlib.Tactic.Linarith
import Papers.arxiv_2002_10627.Blossom.Duality
import Papers.arxiv_2002_10627.Blossom.PolyTimeEnc

/-!
# Generalized Tutte Gadget Reduction for `NDDS(sigmoid, all)` (Section 4.1, Theorem 4.1)

Proves the converse direction (`tutteGadgetInst_converse`), **Theorem 4.1
(`thm:polynomial-correctness`, `thm_polynomial_correctness`)**, and the polynomial-time many-one
reduction `polyTimeReducible_NDDSSigmoidAll_MinWeightPerfectMatching` from `NDDSSigmoidAll` to
`MinWeightPerfectMatching`.
-/

public section

namespace Papers.arxiv_2002_10627

open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

/-! ### Edge-Cost Case Classification for Gadget Nodes -/

private theorem tutteEdgeCost_tag0 (x : NDDSBase) (i j : ℕ) (b : ℕ × ℕ × ℕ)
    (h : (tutteEdgeCost x (0, (i, j)) b).isSome = true) :
    (b = (0, (j, i)) ∧ i ≠ j) ∨
    (b.1 = 1 ∧ b.2.1 = i ∧ adjTableBool x.adj i j = false ∧
      (costTableGet x.cost i j).isSome = true) ∨
    (b.1 = 2 ∧ b.2.1 = i ∧ adjTableBool x.adj i j = true ∧
      (costTableGet x.cost i j).isSome = true) := by
  rcases b with ⟨t2, i2, k2⟩
  by_cases ht0 : t2 = 0
  · subst ht0
    simp only [tutteEdgeCost_eq, decide_true, Bool.and_self, ↓reduceIte] at h
    split_ifs at h with hc
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      exact Or.inl ⟨by rw [hc.1.1, hc.1.2], hc.2⟩
    · cases h
  · by_cases ht1 : t2 = 1
    · subst ht1
      have h' : (if i = i2 ∧ adjTableBool x.adj i j = false then costTableGet x.cost i j
          else none).isSome = true := by simpa [tutteEdgeCost_eq] using h
      split_ifs at h' with hc
      · exact Or.inr (Or.inl ⟨rfl, hc.1.symm, hc.2, h'⟩)
      · cases h'
    · by_cases ht2 : t2 = 2
      · subst ht2
        have h' : (if i = i2 ∧ adjTableBool x.adj i j = true then costTableGet x.cost i j
            else none).isSome = true := by simpa [tutteEdgeCost_eq] using h
        split_ifs at h' with hc
        · exact Or.inr (Or.inr ⟨rfl, hc.1.symm, hc.2, h'⟩)
        · cases h'
      · simp [tutteEdgeCost_eq, ht0, ht1, ht2] at h

private theorem tutteEdgeCost_tag1 (x : NDDSBase) (i k : ℕ) (b : ℕ × ℕ × ℕ)
    (h : (tutteEdgeCost x (1, (i, k)) b).isSome = true) :
    (b.1 = 0 ∧ b.2.1 = i ∧ adjTableBool x.adj i b.2.2 = false ∧
      (costTableGet x.cost i b.2.2).isSome = true) ∨
    (b.1 = 2 ∧ b.2.1 = i) ∨
    (b.1 = 3 ∧ b.2.1 = i) := by
  rcases b with ⟨t2, i2, k2⟩
  by_cases ht0 : t2 = 0
  · subst ht0
    have h' : (if i2 = i ∧ adjTableBool x.adj i2 k2 = false then costTableGet x.cost i2 k2
        else none).isSome = true := by simpa [tutteEdgeCost_eq] using h
    split_ifs at h' with hc
    · exact Or.inl ⟨rfl, hc.1, hc.1 ▸ hc.2, hc.1 ▸ h'⟩
    · cases h'
  · by_cases ht2 : t2 = 2
    · subst ht2
      have h' : i = i2 := by simpa [tutteEdgeCost_eq] using h
      exact Or.inr (Or.inl ⟨rfl, h'.symm⟩)
    · by_cases ht3 : t2 = 3
      · subst ht3
        have h' : i = i2 := by simpa [tutteEdgeCost_eq] using h
        exact Or.inr (Or.inr ⟨rfl, h'.symm⟩)
      · simp [tutteEdgeCost_eq, ht0, ht2, ht3] at h

private theorem tutteEdgeCost_tag2 (x : NDDSBase) (i k : ℕ) (b : ℕ × ℕ × ℕ)
    (h : (tutteEdgeCost x (2, (i, k)) b).isSome = true) :
    (b.1 = 0 ∧ b.2.1 = i ∧ adjTableBool x.adj i b.2.2 = true ∧
      (costTableGet x.cost i b.2.2).isSome = true) ∨
    (b.1 = 1 ∧ b.2.1 = i) ∨
    (b.1 = 4 ∧ b.2.1 = i) := by
  rcases b with ⟨t2, i2, k2⟩
  by_cases ht0 : t2 = 0
  · subst ht0
    have h' : (if i2 = i ∧ adjTableBool x.adj i2 k2 = true then costTableGet x.cost i2 k2
        else none).isSome = true := by simpa [tutteEdgeCost_eq] using h
    split_ifs at h' with hc
    · exact Or.inl ⟨rfl, hc.1, hc.1 ▸ hc.2, hc.1 ▸ h'⟩
    · cases h'
  · by_cases ht1 : t2 = 1
    · subst ht1
      have h' : i = i2 := by simpa [tutteEdgeCost_eq] using h
      exact Or.inr (Or.inl ⟨rfl, h'.symm⟩)
    · by_cases ht4 : t2 = 4
      · subst ht4
        have h' : i = i2 := by simpa [tutteEdgeCost_eq] using h
        exact Or.inr (Or.inr ⟨rfl, h'.symm⟩)
      · simp [tutteEdgeCost_eq, ht0, ht1, ht4] at h

/-! ### Converse Direction Helpers -/

private theorem tutteGadget_len (x : NDDSBase) :
    (tutteGadgetInst x).cost.length = (tutteNodes x).length := by
  simp [tutteGadgetInst_eq]

private def tutteNodeAt (x : NDDSBase) (u : Fin (tutteGadgetInst x).cost.length) : ℕ × ℕ × ℕ :=
  (tutteNodes x)[u.1]'(tutteGadget_len x ▸ u.2)

private theorem tutteNodeAt_mem (x : NDDSBase) (u : Fin (tutteGadgetInst x).cost.length) :
    tutteNodeAt x u ∈ tutteNodes x :=
  List.getElem_mem _

private theorem tutteNodeAt_inj (x : NDDSBase) {u v : Fin (tutteGadgetInst x).cost.length}
    (h : tutteNodeAt x u = tutteNodeAt x v) : u = v :=
  Fin.ext (Fin.mk.inj ((List.nodup_iff_injective_getElem.mp (nodup_tutteNodes x))
    (a₁ := ⟨u.1, tutteGadget_len x ▸ u.2⟩)
    (a₂ := ⟨v.1, tutteGadget_len x ▸ v.2⟩) h))

private def tutteIdxOf (x : NDDSBase) (a : ℕ × ℕ × ℕ) (ha : a ∈ tutteNodes x) :
    Fin (tutteGadgetInst x).cost.length :=
  ⟨(tutteNodes x).idxOf a, (tutteGadget_len x).symm ▸ List.idxOf_lt_length_iff.mpr ha⟩

private theorem tutteNodeAt_idxOf (x : NDDSBase) (a : ℕ × ℕ × ℕ) (ha : a ∈ tutteNodes x) :
    tutteNodeAt x (tutteIdxOf x a ha) = a :=
  List.getElem_idxOf _

private def tuttePIdx (x : NDDSBase) (i j : Fin x.numPlayers) (hij : i ≠ j) :
    Fin (tutteGadgetInst x).cost.length :=
  tutteIdxOf x (0, (i.1, j.1))
    ((mem_tutteNodes_iff x _).mpr (Or.inl ⟨rfl, i.2, j.2, fun h ↦ hij (Fin.ext h)⟩))

private theorem tutteNodeAt_pIdx (x : NDDSBase) (i j : Fin x.numPlayers) (hij : i ≠ j) :
    tutteNodeAt x (tuttePIdx x i j hij) = (0, (i.1, j.1)) :=
  tutteNodeAt_idxOf x _ _

private def tutteConverseGraph (x : NDDSBase)
    (f : Fin (tutteGadgetInst x).cost.length → Fin (tutteGadgetInst x).cost.length)
    (hfInv : ∀ u, f (f u) = u) : SimpleGraph (Fin x.numPlayers) where
  Adj i j := ∃ hij : i ≠ j,
    (x.initGraph.Adj i j ∧ f (tuttePIdx x i j hij) = tuttePIdx x j i hij.symm) ∨
    (¬ x.initGraph.Adj i j ∧ f (tuttePIdx x i j hij) ≠ tuttePIdx x j i hij.symm)
  symm := ⟨fun i j ⟨hij, hcase⟩ ↦ ⟨hij.symm, by
    have hsym : f (tuttePIdx x i j hij) = tuttePIdx x j i hij.symm ↔
        f (tuttePIdx x j i hij.symm) = tuttePIdx x i j hij :=
      ⟨fun h ↦ by rw [← h, hfInv], fun h ↦ by rw [← h, hfInv]⟩
    rcases hcase with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨h1.symm, hsym.mp h2⟩
    · exact Or.inr ⟨fun h ↦ h1 h.symm, fun h ↦ h2 (hsym.mpr h)⟩⟩⟩
  loopless := ⟨fun _ ⟨h, _⟩ ↦ h rfl⟩

private theorem tutteConverse_matchedSlot (x : NDDSBase)
    (f : Fin (tutteGadgetInst x).cost.length → Fin (tutteGadgetInst x).cost.length)
    (hfAdj : ∀ u, (pmGraph (tutteGadgetInst x)).Adj u (f u))
    (i j : Fin x.numPlayers) (hij : i ≠ j)
    (hneP : f (tuttePIdx x i j hij) ≠ tuttePIdx x j i hij.symm) :
    (costTableGet x.cost i.1 j.1).isSome = true ∧
      if x.initGraph.Adj i j then
        (tutteNodeAt x (f (tuttePIdx x i j hij))).1 = 2 ∧
        (tutteNodeAt x (f (tuttePIdx x i j hij))).2.1 = i.1
      else
        (tutteNodeAt x (f (tuttePIdx x i j hij))).1 = 1 ∧
        (tutteNodeAt x (f (tuttePIdx x i j hij))).2.1 = i.1 := by
  have hsome : (tutteEdgeCost x (tutteNodeAt x (tuttePIdx x i j hij))
      (tutteNodeAt x (f (tuttePIdx x i j hij)))).isSome = true :=
    (pmGraph_tutteGadgetInst_adj x (tuttePIdx x i j hij) (f (tuttePIdx x i j hij))).mp
      (hfAdj (tuttePIdx x i j hij))
  rw [tutteNodeAt_pIdx] at hsome
  rcases tutteEdgeCost_tag0 x i.1 j.1 _ hsome with
    ⟨hbEq, _⟩ | ⟨hb1, hbi, hadjF, hcostS⟩ | ⟨hb2, hbi, hadjT, hcostS⟩
  · exfalso
    exact hneP (tutteNodeAt_inj x (by rw [hbEq, tutteNodeAt_pIdx]))
  · have hnotAdj : ¬ x.initGraph.Adj i j := fun h ↦ by
      have := (adjTableBool_eq_true_iff x.adj i j).mpr h
      rw [hadjF] at this; cases this
    exact ⟨hcostS, by simp [hnotAdj, hb1, hbi]⟩
  · have hadj : x.initGraph.Adj i j := (adjTableBool_eq_true_iff x.adj i j).mp hadjT
    exact ⟨hcostS, by simp [hadj, hb2, hbi]⟩

private theorem tutteConverse_diff_iff (x : NDDSBase)
    (f : Fin (tutteGadgetInst x).cost.length → Fin (tutteGadgetInst x).cost.length)
    (hfInv : ∀ u, f (f u) = u) (i j : Fin x.numPlayers) (hij : i ≠ j) :
    (x.initGraph.Adj i j ↔ ¬ (tutteConverseGraph x f hfInv).Adj i j) ↔
      f (tuttePIdx x i j hij) ≠ tuttePIdx x j i hij.symm := by
  dsimp only [tutteConverseGraph]
  constructor
  · intro h heq
    by_cases ha : x.initGraph.Adj i j
    · exact (h.mp ha) ⟨hij, Or.inl ⟨ha, heq⟩⟩
    · obtain ⟨_, (⟨h', _⟩ | ⟨_, hne'⟩)⟩ := not_not.mp fun hnot ↦ ha (h.mpr hnot)
      · exact ha h'
      · exact hne' heq
  · intro hne
    by_cases ha : x.initGraph.Adj i j
    · constructor
      · rintro _ ⟨_, (⟨_, heq⟩ | ⟨h', _⟩)⟩
        · exact hne heq
        · exact h' ha
      · intro _; exact ha
    · constructor
      · intro h; exact (ha h).elim
      · intro hnot; exact (hnot ⟨hij, Or.inr ⟨ha, hne⟩⟩).elim

private theorem tutteConverse_cost (x : NDDSBase)
    (M : (pmGraph (tutteGadgetInst x)).Subgraph)
    (hMcost : pmSubgraphCost (tutteGadgetInst x) M ≤ (tutteGadgetInst x).budget)
    (f : Fin (tutteGadgetInst x).cost.length → Fin (tutteGadgetInst x).cost.length)
    (hfInv : ∀ u, f (f u) = u)
    (hfAdj : ∀ u, (pmGraph (tutteGadgetInst x)).Adj u (f u))
    (h2M : 2 * pmSubgraphCost (tutteGadgetInst x) M =
      ∑ u, pmEdgeWeight (tutteGadgetInst x) s(u, f u)) :
    modCost x.initGraph (tutteConverseGraph x f hfInv) x.edgeCost ≤ (x.budget : ENNReal) := by
  classical
  let G := tutteConverseGraph x f hfInv
  let N := (tutteGadgetInst x).cost.length
  let DiffOrd : Finset (Fin x.numPlayers × Fin x.numPlayers) := Finset.univ.filter fun p ↦
    p.1 ≠ p.2 ∧ (x.initGraph.Adj p.1 p.2 ↔ ¬ G.Adj p.1 p.2)
  have hdiffIff : ∀ (i j : Fin x.numPlayers) (hij : i ≠ j),
      (i, j) ∈ DiffOrd ↔ f (tuttePIdx x i j hij) ≠ tuttePIdx x j i hij.symm := by
    intro i j hij
    simp only [DiffOrd, Finset.mem_filter, Finset.mem_univ, true_and, G]
    exact ⟨fun ⟨_, h⟩ ↦ (tutteConverse_diff_iff x f hfInv i j hij).mp h,
      fun h ↦ ⟨hij, (tutteConverse_diff_iff x f hfInv i j hij).mpr h⟩⟩
  let Pdiff : Finset (Fin N) := Finset.univ.filter fun u ↦
    let a := tutteNodeAt x u
    a.1 = 0 ∧ ∃ (hi : a.2.1 < x.numPlayers) (hj : a.2.2 < x.numPlayers),
      (⟨a.2.1, hi⟩, ⟨a.2.2, hj⟩) ∈ DiffOrd
  let Xdiff : Finset (Fin N) := Pdiff.image f
  have hdisjPX : Disjoint Pdiff Xdiff := by
    rw [Finset.disjoint_left]
    intro u huP huX
    obtain ⟨v, hvP, rfl⟩ := Finset.mem_image.mp huX
    obtain ⟨hv0, hi, hj, hmemD⟩ := (Finset.mem_filter.mp hvP).2
    obtain ⟨hneV, _⟩ := (Finset.mem_filter.mp hmemD).2
    have hvEq : v = tuttePIdx x ⟨_, hi⟩ ⟨_, hj⟩ hneV :=
      tutteNodeAt_inj x (by
        rw [tutteNodeAt_pIdx]
        exact Prod.ext hv0 rfl)
    have hneF := (hdiffIff ⟨_, hi⟩ ⟨_, hj⟩ hneV).mp hmemD
    have hsl := (tutteConverse_matchedSlot x f hfAdj ⟨_, hi⟩ ⟨_, hj⟩ hneV hneF).2
    rw [← hvEq] at hsl
    have hu0 := (Finset.mem_filter.mp huP).2.1
    split_ifs at hsl <;> omega
  have hPsum : (∑ u ∈ Pdiff, pmEdgeWeight (tutteGadgetInst x) s(u, f u)) =
      ∑ p ∈ DiffOrd, (costTableGet x.cost p.1.1 p.2.1).getD 0 := by
    refine Finset.sum_bij
      (fun u hu ↦
        (⟨(tutteNodeAt x u).2.1, (Finset.mem_filter.mp hu).2.2.1⟩,
         ⟨(tutteNodeAt x u).2.2, (Finset.mem_filter.mp hu).2.2.2.1⟩)) ?_ ?_ ?_ ?_
    · intro u hu; exact (Finset.mem_filter.mp hu).2.2.2.2
    · intro u1 hu1 u2 hu2 heq
      obtain ⟨h01, _, _, _⟩ := (Finset.mem_filter.mp hu1).2
      obtain ⟨h02, _, _, _⟩ := (Finset.mem_filter.mp hu2).2
      simp only [Prod.mk.injEq, Fin.ext_iff] at heq
      exact tutteNodeAt_inj x (Prod.ext (h01.trans h02.symm) (Prod.ext heq.1 heq.2))
    · intro p hp
      obtain ⟨hneP, _⟩ := (Finset.mem_filter.mp hp).2
      refine ⟨tuttePIdx x p.1 p.2 hneP, ?_, ?_⟩
      · rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        dsimp only; rw [tutteNodeAt_pIdx]; exact ⟨rfl, p.1.2, p.2.2, hp⟩
      · apply Prod.ext <;> apply Fin.ext <;> dsimp only <;> rw [tutteNodeAt_pIdx]
    · intro u hu
      obtain ⟨h0, hi, hj, hmemD⟩ := (Finset.mem_filter.mp hu).2
      obtain ⟨hneD, _⟩ := (Finset.mem_filter.mp hmemD).2
      have huEq : u = tuttePIdx x ⟨_, hi⟩ ⟨_, hj⟩ hneD :=
        tutteNodeAt_inj x (by rw [tutteNodeAt_pIdx]; exact Prod.ext h0 rfl)
      have hneF := (hdiffIff ⟨_, hi⟩ ⟨_, hj⟩ hneD).mp hmemD
      have hsl := (tutteConverse_matchedSlot x f hfAdj ⟨_, hi⟩ ⟨_, hj⟩ hneD hneF).2
      rw [pmEdgeWeight_mk, costTableGet_tutteGadgetInst]
      change (tutteEdgeCost x (tutteNodeAt x u) (tutteNodeAt x (f u))).getD 0 =
        (costTableGet x.cost (tutteNodeAt x u).2.1 (tutteNodeAt x u).2.2).getD 0
      rw [← huEq] at hsl
      set a := tutteNodeAt x u
      set b := tutteNodeAt x (f u)
      have haProd : a = (0, (a.2.1, a.2.2)) := Prod.ext h0 rfl
      have hcostEq : tutteEdgeCost x a b = costTableGet x.cost a.2.1 a.2.2 := by
        split_ifs at hsl with hadj
        · have hadjT : adjTableBool x.adj a.2.1 a.2.2 = true :=
            (adjTableBool_eq_true_iff x.adj ⟨_, hi⟩ ⟨_, hj⟩).mpr hadj
          have hbProd : b = (2, (a.2.1, b.2.2)) := Prod.ext hsl.1 (Prod.ext hsl.2 rfl)
          conv_lhs => rw [haProd, hbProd]
          simp [tutteEdgeCost_eq, hadjT]
        · have hadjF : adjTableBool x.adj a.2.1 a.2.2 = false := by
            cases h : adjTableBool x.adj a.2.1 a.2.2
            · rfl
            · exact (hadj ((adjTableBool_eq_true_iff x.adj ⟨_, hi⟩ ⟨_, hj⟩).mp h)).elim
          have hbProd : b = (1, (a.2.1, b.2.2)) := Prod.ext hsl.1 (Prod.ext hsl.2 rfl)
          conv_lhs => rw [haProd, hbProd]
          simp [tutteEdgeCost_eq, hadjF]
      rw [hcostEq]
  have hsumLe : 2 * (∑ p ∈ DiffOrd, (costTableGet x.cost p.1.1 p.2.1).getD 0) ≤
      2 * (tutteGadgetInst x).budget := by
    have hsub : ∑ u ∈ Pdiff ∪ Xdiff, pmEdgeWeight (tutteGadgetInst x) s(u, f u) ≤
        ∑ u : Fin N, pmEdgeWeight (tutteGadgetInst x) s(u, f u) :=
      Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    rw [Finset.sum_union hdisjPX] at hsub
    have hXeq : (∑ u ∈ Xdiff, pmEdgeWeight (tutteGadgetInst x) s(u, f u)) =
        ∑ u ∈ Pdiff, pmEdgeWeight (tutteGadgetInst x) s(u, f u) := by
      rw [Finset.sum_image (fun a _ b _ h ↦ (Function.Involutive.injective hfInv) h)]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [hfInv u, Sym2.eq_swap]
    rw [hXeq, hPsum] at hsub
    have h2 := h2M.symm ▸ hsub
    omega
  have hcast : ((∑ p ∈ DiffOrd, (costTableGet x.cost p.1.1 p.2.1).getD 0 : ℕ) : ENNReal) =
      ∑ p ∈ DiffOrd, x.edgeCost s(p.1, p.2) := by
    rw [Nat.cast_sum]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    obtain ⟨hneP, _⟩ := (Finset.mem_filter.mp hp).2
    have hs := (tutteConverse_matchedSlot x f hfAdj p.1 p.2 hneP ((hdiffIff p.1 p.2 hneP).mp hp)).1
    obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp hs
    rw [NDDSBase.edgeCost_mk, NDDSBase.edgeCostOpt_eq, hc]; simp
  have h2le : (2 : ENNReal) * modCost x.initGraph G x.edgeCost ≤
      (2 : ENNReal) * (x.budget : ENNReal) := by
    rw [two_mul_modCost_eq_sum_ordered, ← hcast]
    have hnat : (∑ p ∈ DiffOrd, (costTableGet x.cost p.1.1 p.2.1).getD 0) ≤ 2 * x.budget := by
      have hbud : (tutteGadgetInst x).budget = 2 * x.budget := rfl
      omega
    have h2eq : (2 : ENNReal) * (x.budget : ENNReal) = ((2 * x.budget : ℕ) : ENNReal) := by
      push_cast; rfl
    rw [h2eq]
    exact_mod_cast hnat
  change modCost x.initGraph G x.edgeCost ≤ (x.budget : ENNReal)
  rcases eq_or_ne (modCost x.initGraph G x.edgeCost) ⊤ with htop | hfin
  · rw [htop] at h2le
    have hlt : (2 : ENNReal) * (x.budget : ENNReal) < ⊤ :=
      ENNReal.mul_lt_top ENNReal.ofNat_lt_top (ENNReal.natCast_lt_top x.budget)
    have htop2 : (2 : ENNReal) * ⊤ = ⊤ := ENNReal.mul_top (by norm_num)
    rw [htop2] at h2le
    exact (not_lt_of_ge h2le hlt).elim
  · lift modCost x.initGraph G x.edgeCost to NNReal using hfin with m
    have hm : (2 : ℝ) * (m : ℝ) ≤ (2 : ℝ) * (x.budget : ℝ) := by
      have h' : (((2 : NNReal) * m : NNReal) : ENNReal) ≤
          (((2 : NNReal) * (x.budget : NNReal) : NNReal) : ENNReal) := by
        simpa using h2le
      have hnn : (2 : NNReal) * m ≤ (2 : NNReal) * (x.budget : NNReal) := by exact_mod_cast h'
      exact_mod_cast hnn
    have hmle : m ≤ (x.budget : NNReal) := by
      have : (m : ℝ) ≤ (x.budget : ℝ) := by linarith
      exact_mod_cast this
    simpa using ENNReal.coe_le_coe.mpr hmle

private theorem tutteConverse_deg (x : NDDSBase) (hsig : x.IsSigmoid)
    (hne : ∀ i : Fin x.numPlayers, (x.degSet i).Nonempty)
    (f : Fin (tutteGadgetInst x).cost.length → Fin (tutteGadgetInst x).cost.length)
    (hfInv : ∀ u, f (f u) = u)
    (hfAdj : ∀ u, (pmGraph (tutteGadgetInst x)).Adj u (f u))
    (i : Fin x.numPlayers) [DecidableRel (tutteConverseGraph x f hfInv).Adj] :
    (tutteConverseGraph x f hfInv).degree i ∈ x.degSet i := by
  classical
  let G := tutteConverseGraph x f hfInv
  let N := (tutteGadgetInst x).cost.length
  have hnodeF : ∀ u : Fin N,
      (tutteEdgeCost x (tutteNodeAt x u) (tutteNodeAt x (f u))).isSome = true :=
    fun u ↦ (pmGraph_tutteGadgetInst_adj x u (f u)).mp (hfAdj u)
  obtain ⟨hLR, hR, hiff⟩ := degMin_degMax_spec x i ((NDDSBase.isSigmoid_iff x).mp hsig i) (hne i)
  obtain ⟨_, hsigLo, hsigHi, hsigEq⟩ := sigmaVal_bounds x i hLR hR
  let addSet : Finset (Fin x.numPlayers) :=
    Finset.univ.filter fun j ↦ G.Adj i j ∧ ¬ x.initGraph.Adj i j
  let remSet : Finset (Fin x.numPlayers) :=
    Finset.univ.filter fun j ↦ ¬ G.Adj i j ∧ x.initGraph.Adj i j
  have hdegRel : G.degree i + remSet.card = degInit x i.1 + addSet.card := by
    rw [degInit_eq_degree]
    let E1 := x.initGraph.neighborFinset i
    let E2 := G.neighborFinset i
    have hA : addSet = E2 \ E1 := by ext j; simp [addSet, E1, E2]
    have hR' : remSet = E1 \ E2 := by ext j; simp [remSet, E1, E2, and_comm]
    have h1 := Finset.card_sdiff_add_card_inter E2 E1
    have h2 := Finset.card_sdiff_add_card_inter E1 E2
    rw [Finset.inter_comm] at h2
    rw [hA, hR']; change E2.card + (E1 \ E2).card = E1.card + (E2 \ E1).card; omega
  let XP : Finset (Fin N) := Finset.univ.filter fun u ↦
    (tutteNodeAt x u).1 = 1 ∧ (tutteNodeAt x u).2.1 = i.1
  let XM : Finset (Fin N) := Finset.univ.filter fun u ↦
    (tutteNodeAt x u).1 = 2 ∧ (tutteNodeAt x u).2.1 = i.1
  let ZP : Finset (Fin N) := Finset.univ.filter fun u ↦
    (tutteNodeAt x u).1 = 3 ∧ (tutteNodeAt x u).2.1 = i.1
  let ZM : Finset (Fin N) := Finset.univ.filter fun u ↦
    (tutteNodeAt x u).1 = 4 ∧ (tutteNodeAt x u).2.1 = i.1
  have hcardTag : ∀ (tag cnt : ℕ),
      (∀ a : ℕ × ℕ × ℕ, a.1 = tag → a.2.1 = i.1 → (a ∈ tutteNodes x ↔ a.2.2 < cnt)) →
      (Finset.univ.filter fun u : Fin N ↦
        (tutteNodeAt x u).1 = tag ∧ (tutteNodeAt x u).2.1 = i.1).card = cnt := by
    intro tag cnt hmemC
    rw [← Fintype.card_fin cnt]
    refine Finset.card_bij (fun u hu ↦
        ⟨(tutteNodeAt x u).2.2,
          (hmemC _ (Finset.mem_filter.mp hu).2.1 (Finset.mem_filter.mp hu).2.2).mp
            (tutteNodeAt_mem x u)⟩) ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro u1 hu1 u2 hu2 heq
      have h1 := (Finset.mem_filter.mp hu1).2
      have h2 := (Finset.mem_filter.mp hu2).2
      have hk : (tutteNodeAt x u1).2.2 = (tutteNodeAt x u2).2.2 := congrArg Fin.val heq
      exact tutteNodeAt_inj x (Prod.ext (h1.1.trans h2.1.symm)
        (Prod.ext (h1.2.trans h2.2.symm) hk))
    · intro k _
      have hm : (tag, (i.1, k.1)) ∈ tutteNodes x := (hmemC _ rfl rfl).mpr k.2
      refine ⟨tutteIdxOf x _ hm, ?_, ?_⟩
      · rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
        rw [tutteNodeAt_idxOf x _ hm]; exact ⟨rfl, rfl⟩
      · apply Fin.ext; dsimp only; rw [tutteNodeAt_idxOf x _ hm]
  have hXPcard : XP.card = xPlusCount x i.1 := hcardTag 1 _ fun a h1 h2 ↦ by
    rcases a with ⟨t, i', k'⟩; dsimp only at h1 h2; subst h1; subst h2
    rw [mem_tutteNodes_iff]; simp [i.2]
  have hXMcard : XM.card = xMinusCount x i.1 := hcardTag 2 _ fun a h1 h2 ↦ by
    rcases a with ⟨t, i', k'⟩; dsimp only at h1 h2; subst h1; subst h2
    rw [mem_tutteNodes_iff]; simp [i.2]
  have hZPcard : ZP.card = zPlusCount x i.1 := hcardTag 3 _ fun a h1 h2 ↦ by
    rcases a with ⟨t, i', k'⟩; dsimp only at h1 h2; subst h1; subst h2
    rw [mem_tutteNodes_iff]; simp [i.2]
  have hZMcard : ZM.card = zMinusCount x i.1 := hcardTag 4 _ fun a h1 h2 ↦ by
    rcases a with ⟨t, i', k'⟩; dsimp only at h1 h2; subst h1; subst h2
    rw [mem_tutteNodes_iff]; simp [i.2]
  have hXPnb : ∀ u ∈ XP, (tutteNodeAt x (f u)).1 = 0 ∨ f u ∈ XM ∨ f u ∈ ZP := by
    intro u hu
    obtain ⟨hu1, hui⟩ := (Finset.mem_filter.mp hu).2
    have hs := hnodeF u
    have huEq : tutteNodeAt x u = (1, (i.1, (tutteNodeAt x u).2.2)) :=
      Prod.ext hu1 (Prod.ext hui rfl)
    rw [huEq] at hs
    rcases tutteEdgeCost_tag1 x i.1 _ _ hs with ⟨h0, _⟩ | ⟨h2, hi2⟩ | ⟨h3, hi3⟩
    · exact Or.inl h0
    · exact Or.inr (Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2, hi2⟩))
    · exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h3, hi3⟩))
  have hXMnb : ∀ u ∈ XM, (tutteNodeAt x (f u)).1 = 0 ∨ f u ∈ XP ∨ f u ∈ ZM := by
    intro u hu
    obtain ⟨hu2, hui⟩ := (Finset.mem_filter.mp hu).2
    have hs := hnodeF u
    have huEq : tutteNodeAt x u = (2, (i.1, (tutteNodeAt x u).2.2)) :=
      Prod.ext hu2 (Prod.ext hui rfl)
    rw [huEq] at hs
    rcases tutteEdgeCost_tag2 x i.1 _ _ hs with ⟨h0, _⟩ | ⟨h1, hi1⟩ | ⟨h4, hi4⟩
    · exact Or.inl h0
    · exact Or.inr (Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, hi1⟩))
    · exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h4, hi4⟩))
  let XP0 := XP.filter fun u ↦ (tutteNodeAt x (f u)).1 = 0
  let XP2 := XP.filter fun u ↦ f u ∈ XM
  let XP3 := XP.filter fun u ↦ f u ∈ ZP
  let XM0 := XM.filter fun u ↦ (tutteNodeAt x (f u)).1 = 0
  let XM1 := XM.filter fun u ↦ f u ∈ XP
  let XM4 := XM.filter fun u ↦ f u ∈ ZM
  have hXPsplit : XP.card = XP0.card + XP2.card + XP3.card := by
    have hu : XP = XP0 ∪ XP2 ∪ XP3 := by
      ext u; simp only [XP0, XP2, XP3, Finset.mem_union, Finset.mem_filter]
      constructor
      · intro h; rcases hXPnb u h with h0 | h2 | h3
        · exact Or.inl (Or.inl ⟨h, h0⟩)
        · exact Or.inl (Or.inr ⟨h, h2⟩)
        · exact Or.inr ⟨h, h3⟩
      · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
    have hd1 : Disjoint XP0 XP2 := Finset.disjoint_left.mpr fun u h1 h2 ↦ by
      have ht0 := (Finset.mem_filter.mp h1).2
      have ht2 := (Finset.mem_filter.mp (Finset.mem_filter.mp h2).2).2.1
      omega
    have hd2 : Disjoint (XP0 ∪ XP2) XP3 := Finset.disjoint_left.mpr fun u h1 h2 ↦ by
      have ht3 := (Finset.mem_filter.mp (Finset.mem_filter.mp h2).2).2.1
      rcases Finset.mem_union.mp h1 with h | h
      · have ht0 := (Finset.mem_filter.mp h).2; omega
      · have ht2 := (Finset.mem_filter.mp (Finset.mem_filter.mp h).2).2.1; omega
    rw [hu, Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1]
  have hXMsplit : XM.card = XM0.card + XM1.card + XM4.card := by
    have hu : XM = XM0 ∪ XM1 ∪ XM4 := by
      ext u; simp only [XM0, XM1, XM4, Finset.mem_union, Finset.mem_filter]
      constructor
      · intro h; rcases hXMnb u h with h0 | h1 | h4
        · exact Or.inl (Or.inl ⟨h, h0⟩)
        · exact Or.inl (Or.inr ⟨h, h1⟩)
        · exact Or.inr ⟨h, h4⟩
      · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
    have hd1 : Disjoint XM0 XM1 := Finset.disjoint_left.mpr fun u h1 h2 ↦ by
      have ht0 := (Finset.mem_filter.mp h1).2
      have ht1 := (Finset.mem_filter.mp (Finset.mem_filter.mp h2).2).2.1
      omega
    have hd2 : Disjoint (XM0 ∪ XM1) XM4 := Finset.disjoint_left.mpr fun u h1 h2 ↦ by
      have ht4 := (Finset.mem_filter.mp (Finset.mem_filter.mp h2).2).2.1
      rcases Finset.mem_union.mp h1 with h | h
      · have ht0 := (Finset.mem_filter.mp h).2; omega
      · have ht1 := (Finset.mem_filter.mp (Finset.mem_filter.mp h).2).2.1; omega
    rw [hu, Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1]
  have hwEq : XP2.card = XM1.card := by
    refine Finset.card_bij (fun u _ ↦ f u) ?_ ?_ ?_
    · intro u hu
      obtain ⟨huP, hfuM⟩ := Finset.mem_filter.mp hu
      exact Finset.mem_filter.mpr ⟨hfuM, by rw [hfInv u]; exact huP⟩
    · intro a _ b _ h; exact Function.Involutive.injective hfInv h
    · intro v hv
      obtain ⟨hvM, hfvP⟩ := Finset.mem_filter.mp hv
      exact ⟨f v, Finset.mem_filter.mpr ⟨hfvP, by rw [hfInv v]; exact hvM⟩, hfInv v⟩
  have huPlusLe : XP3.card ≤ ZP.card :=
    Finset.card_le_card_of_injOn f (fun u hu ↦ (Finset.mem_filter.mp hu).2)
      (fun a _ b _ h ↦ Function.Involutive.injective hfInv h)
  have huMinusLe : XM4.card ≤ ZM.card :=
    Finset.card_le_card_of_injOn f (fun u hu ↦ (Finset.mem_filter.mp hu).2)
      (fun a _ b _ h ↦ Function.Involutive.injective hfInv h)
  have hXP0Eq : XP0.card = addSet.card := by
    refine Finset.card_bij (fun u hu ↦
        have hbMem := tutteNodeAt_mem x (f u)
        have hb0 := (Finset.mem_filter.mp hu).2
        have hjLt : (tutteNodeAt x (f u)).2.2 < x.numPlayers := by
          rcases (mem_tutteNodes_iff x _).mp hbMem with ⟨_, _, hj, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ |
            ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
          · exact hj
          · omega
          · omega
          · omega
          · omega
          · rw [h] at hb0; simp at hb0
        ⟨(tutteNodeAt x (f u)).2.2, hjLt⟩) ?_ ?_ ?_
    · intro u hu
      obtain ⟨huP, hb0⟩ := Finset.mem_filter.mp hu
      obtain ⟨hu1, hui⟩ := (Finset.mem_filter.mp huP).2
      have hbInfo : (tutteNodeAt x (f u)).2.1 < x.numPlayers ∧
          (tutteNodeAt x (f u)).2.2 < x.numPlayers ∧
          (tutteNodeAt x (f u)).2.1 ≠ (tutteNodeAt x (f u)).2.2 := by
        rcases (mem_tutteNodes_iff x _).mp (tutteNodeAt_mem x (f u)) with
          ⟨_, h1, h2, h3⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
        · exact ⟨h1, h2, h3⟩
        · omega
        · omega
        · omega
        · omega
        · rw [h] at hb0; simp at hb0
      have hs := hnodeF u
      have huEq : tutteNodeAt x u = (1, (i.1, (tutteNodeAt x u).2.2)) :=
        Prod.ext hu1 (Prod.ext hui rfl)
      rw [huEq] at hs
      rcases tutteEdgeCost_tag1 x i.1 _ _ hs with ⟨_, hbi, hadjF, _⟩ | ⟨h2, _⟩ | ⟨h3, _⟩
      · have hnotInit : ¬ x.initGraph.Adj i ⟨(tutteNodeAt x (f u)).2.2, hbInfo.2.1⟩ := fun h ↦ by
          have := (adjTableBool_eq_true_iff x.adj i ⟨_, hbInfo.2.1⟩).mpr h
          rw [hadjF] at this; cases this
        have hneIJ : i ≠ ⟨(tutteNodeAt x (f u)).2.2, hbInfo.2.1⟩ := fun h ↦
          hbInfo.2.2 (by rw [hbi]; exact congrArg Fin.val h)
        have hfuEq : f u = tuttePIdx x i ⟨_, hbInfo.2.1⟩ hneIJ :=
          tutteNodeAt_inj x (by rw [tutteNodeAt_pIdx]; exact Prod.ext hb0 (Prod.ext hbi rfl))
        have hneP : f (tuttePIdx x i ⟨_, hbInfo.2.1⟩ hneIJ) ≠
            tuttePIdx x ⟨_, hbInfo.2.1⟩ i hneIJ.symm := fun h ↦ by
          rw [← hfuEq, hfInv u] at h
          have ht0 : (tutteNodeAt x u).1 = 0 := by rw [h, tutteNodeAt_pIdx]
          omega
        simp only [addSet, Finset.mem_filter, Finset.mem_univ, true_and, G, tutteConverseGraph]
        exact ⟨⟨hneIJ, Or.inr ⟨hnotInit, hneP⟩⟩, hnotInit⟩
      · omega
      · omega
    · intro u1 hu1 u2 hu2 heq
      obtain ⟨hu1P, hb10⟩ := Finset.mem_filter.mp hu1
      obtain ⟨hu2P, hb20⟩ := Finset.mem_filter.mp hu2
      obtain ⟨hu11, hu1i⟩ := (Finset.mem_filter.mp hu1P).2
      obtain ⟨hu21, hu2i⟩ := (Finset.mem_filter.mp hu2P).2
      have hbi1 : (tutteNodeAt x (f u1)).2.1 = i.1 := by
        have hs := hnodeF u1
        have huEq : tutteNodeAt x u1 = (1, (i.1, (tutteNodeAt x u1).2.2)) :=
          Prod.ext hu11 (Prod.ext hu1i rfl)
        rw [huEq] at hs
        rcases tutteEdgeCost_tag1 x i.1 _ _ hs with ⟨_, hbi, _⟩ | ⟨h2, _⟩ | ⟨h3, _⟩
        · exact hbi
        · omega
        · omega
      have hbi2 : (tutteNodeAt x (f u2)).2.1 = i.1 := by
        have hs := hnodeF u2
        have huEq : tutteNodeAt x u2 = (1, (i.1, (tutteNodeAt x u2).2.2)) :=
          Prod.ext hu21 (Prod.ext hu2i rfl)
        rw [huEq] at hs
        rcases tutteEdgeCost_tag1 x i.1 _ _ hs with ⟨_, hbi, _⟩ | ⟨h2, _⟩ | ⟨h3, _⟩
        · exact hbi
        · omega
        · omega
      have hbj : (tutteNodeAt x (f u1)).2.2 = (tutteNodeAt x (f u2)).2.2 := congrArg Fin.val heq
      exact Function.Involutive.injective hfInv (tutteNodeAt_inj x
        (Prod.ext (hb10.trans hb20.symm) (Prod.ext (hbi1.trans hbi2.symm) hbj)))
    · intro j hj
      obtain ⟨⟨hij, hGcase⟩, hnotInit⟩ := (Finset.mem_filter.mp hj).2
      have hneP : f (tuttePIdx x i j hij) ≠ tuttePIdx x j i hij.symm := by
        rcases hGcase with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact (hnotInit h1).elim
        · exact h2
      have hsl := (tutteConverse_matchedSlot x f hfAdj i j hij hneP).2
      simp only [hnotInit, ↓reduceIte] at hsl
      refine ⟨f (tuttePIdx x i j hij), ?_, ?_⟩
      · rw [Finset.mem_filter]
        refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsl.1, hsl.2⟩, ?_⟩
        rw [hfInv, tutteNodeAt_pIdx]
      · apply Fin.ext; dsimp only; rw [hfInv, tutteNodeAt_pIdx]
  have hXM0Eq : XM0.card = remSet.card := by
    refine Finset.card_bij (fun u hu ↦
        have hbMem := tutteNodeAt_mem x (f u)
        have hb0 := (Finset.mem_filter.mp hu).2
        have hjLt : (tutteNodeAt x (f u)).2.2 < x.numPlayers := by
          rcases (mem_tutteNodes_iff x _).mp hbMem with ⟨_, _, hj, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ |
            ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
          · exact hj
          · omega
          · omega
          · omega
          · omega
          · rw [h] at hb0; simp at hb0
        ⟨(tutteNodeAt x (f u)).2.2, hjLt⟩) ?_ ?_ ?_
    · intro u hu
      obtain ⟨huM, hb0⟩ := Finset.mem_filter.mp hu
      obtain ⟨hu2, hui⟩ := (Finset.mem_filter.mp huM).2
      have hbInfo : (tutteNodeAt x (f u)).2.1 < x.numPlayers ∧
          (tutteNodeAt x (f u)).2.2 < x.numPlayers ∧
          (tutteNodeAt x (f u)).2.1 ≠ (tutteNodeAt x (f u)).2.2 := by
        rcases (mem_tutteNodes_iff x _).mp (tutteNodeAt_mem x (f u)) with
          ⟨_, h1, h2, h3⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
        · exact ⟨h1, h2, h3⟩
        · omega
        · omega
        · omega
        · omega
        · rw [h] at hb0; simp at hb0
      have hs := hnodeF u
      have huEq : tutteNodeAt x u = (2, (i.1, (tutteNodeAt x u).2.2)) :=
        Prod.ext hu2 (Prod.ext hui rfl)
      rw [huEq] at hs
      rcases tutteEdgeCost_tag2 x i.1 _ _ hs with ⟨_, hbi, hadjT, _⟩ | ⟨h1, _⟩ | ⟨h4, _⟩
      · have hInit : x.initGraph.Adj i ⟨(tutteNodeAt x (f u)).2.2, hbInfo.2.1⟩ :=
          (adjTableBool_eq_true_iff x.adj i ⟨_, hbInfo.2.1⟩).mp hadjT
        have hneIJ : i ≠ ⟨(tutteNodeAt x (f u)).2.2, hbInfo.2.1⟩ := fun h ↦
          hbInfo.2.2 (by rw [hbi]; exact congrArg Fin.val h)
        have hfuEq : f u = tuttePIdx x i ⟨_, hbInfo.2.1⟩ hneIJ :=
          tutteNodeAt_inj x (by rw [tutteNodeAt_pIdx]; exact Prod.ext hb0 (Prod.ext hbi rfl))
        have hneP : f (tuttePIdx x i ⟨_, hbInfo.2.1⟩ hneIJ) ≠
            tuttePIdx x ⟨_, hbInfo.2.1⟩ i hneIJ.symm := fun h ↦ by
          rw [← hfuEq, hfInv u] at h
          have ht0 : (tutteNodeAt x u).1 = 0 := by rw [h, tutteNodeAt_pIdx]
          omega
        simp only [remSet, Finset.mem_filter, Finset.mem_univ, true_and, G, tutteConverseGraph]
        refine ⟨?_, hInit⟩
        rintro ⟨_, (⟨_, heq⟩ | ⟨hnot, _⟩)⟩
        · exact hneP heq
        · exact hnot hInit
      · omega
      · omega
    · intro u1 hu1 u2 hu2 heq
      obtain ⟨hu1M, hb10⟩ := Finset.mem_filter.mp hu1
      obtain ⟨hu2M, hb20⟩ := Finset.mem_filter.mp hu2
      obtain ⟨hu12, hu1i⟩ := (Finset.mem_filter.mp hu1M).2
      obtain ⟨hu22, hu2i⟩ := (Finset.mem_filter.mp hu2M).2
      have hbi1 : (tutteNodeAt x (f u1)).2.1 = i.1 := by
        have hs := hnodeF u1
        have huEq : tutteNodeAt x u1 = (2, (i.1, (tutteNodeAt x u1).2.2)) :=
          Prod.ext hu12 (Prod.ext hu1i rfl)
        rw [huEq] at hs
        rcases tutteEdgeCost_tag2 x i.1 _ _ hs with ⟨_, hbi, _⟩ | ⟨h1, _⟩ | ⟨h4, _⟩
        · exact hbi
        · omega
        · omega
      have hbi2 : (tutteNodeAt x (f u2)).2.1 = i.1 := by
        have hs := hnodeF u2
        have huEq : tutteNodeAt x u2 = (2, (i.1, (tutteNodeAt x u2).2.2)) :=
          Prod.ext hu22 (Prod.ext hu2i rfl)
        rw [huEq] at hs
        rcases tutteEdgeCost_tag2 x i.1 _ _ hs with ⟨_, hbi, _⟩ | ⟨h1, _⟩ | ⟨h4, _⟩
        · exact hbi
        · omega
        · omega
      have hbj : (tutteNodeAt x (f u1)).2.2 = (tutteNodeAt x (f u2)).2.2 := congrArg Fin.val heq
      exact Function.Involutive.injective hfInv (tutteNodeAt_inj x
        (Prod.ext (hb10.trans hb20.symm) (Prod.ext (hbi1.trans hbi2.symm) hbj)))
    · intro j hj
      obtain ⟨hnotG, hInit⟩ := (Finset.mem_filter.mp hj).2
      have hij : i ≠ j := hInit.ne
      have hneP : f (tuttePIdx x i j hij) ≠ tuttePIdx x j i hij.symm := fun heq ↦
        hnotG ⟨hij, Or.inl ⟨hInit, heq⟩⟩
      have hsl := (tutteConverse_matchedSlot x f hfAdj i j hij hneP).2
      simp only [hInit, ↓reduceIte] at hsl
      refine ⟨f (tuttePIdx x i j hij), ?_, ?_⟩
      · rw [Finset.mem_filter]
        refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsl.1, hsl.2⟩, ?_⟩
        rw [hfInv, tutteNodeAt_pIdx]
      · apply Fin.ext; dsimp only; rw [hfInv, tutteNodeAt_pIdx]
  rw [hiff]
  have hdegEq : (tutteConverseGraph x f hfInv).degree i = G.degree i := by
    dsimp only [G]
  rw [hdegEq]
  simp only [zPlusCount_eq] at hZPcard
  simp only [zMinusCount_eq] at hZMcard
  omega

/-- Converse direction of Theorem 4.1: any perfect matching in `tutteGadgetInst x` of cost at most
`2 * x.budget` induces a budget-respecting edge modification `G` with `G.degree i ∈ D_i` for all
`i`. -/
private theorem tutteGadgetInst_converse (x : NDDSBase) (hsig : x.IsSigmoid)
    (hne : ∀ i : Fin x.numPlayers, (x.degSet i).Nonempty)
    (hpm : HasPerfectMatchingOfCostLe (tutteGadgetInst x)) :
    x.HasSolution psneAll := by
  classical
  rw [hasPerfectMatchingOfCostLe_iff] at hpm
  obtain ⟨M, hM, hMcost⟩ := hpm
  obtain ⟨f, hfInv, _, hfAdj, h2M⟩ := exists_involution_of_isPerfectMatching (tutteGadgetInst x) hM
  rw [NDDSBase.hasSolution_iff, hasNDDSDesign_psneAll_iff]
  exact ⟨tutteConverseGraph x f hfInv,
    tutteConverse_cost x M hMcost f hfInv hfAdj h2M,
    fun i ↦ tutteConverse_deg x hsig hne f hfInv hfAdj i⟩

/-- **Theorem 4.1 (`thm:polynomial-correctness`)**: For every `NDDS(sigmoid, all)` instance with
nonempty degree sets, the generalized Tutte gadget graph `tutteGadgetInst x` has a perfect matching
of total doubled cost at most `2 * B` (equivalently, half-cost at most `B`) if and only if there is
a budget-respecting edge modification placing every node's degree in its investment degree set. -/
theorem thm_polynomial_correctness (x : NDDSBase) (hsig : x.IsSigmoid)
    (hne : ∀ i : Fin x.numPlayers, (x.degSet i).Nonempty) :
    HasPerfectMatchingOfCostLe (tutteGadgetInst x) ↔ x.HasSolution psneAll :=
  ⟨tutteGadgetInst_converse x hsig hne, tutteGadgetInst_forward x hsig hne⟩

/-- Exact reduction equivalence for `nddsAllToMinWeightPM` across all `NDDSBase` instances. -/
theorem nddsAllToMinWeightPM_mem_iff (x : NDDSBase) :
    x ∈ NDDSSigmoidAll ↔ nddsAllToMinWeightPM x ∈ MinWeightPerfectMatching := by
  rw [mem_NDDSSigmoidAll_iff, mem_MinWeightPerfectMatching_iff]
  simp only [nddsAllToMinWeightPM_eq]
  have hallIff : ((List.range x.numPlayers).all fun i ↦ degSetNonempty x i) = true ↔
      ∀ i : Fin x.numPlayers, (x.degSet i).Nonempty := by
    simp only [List.all_eq_true, List.mem_range]
    constructor
    · intro h i; exact (degSetNonempty_eq_true_iff x i).mp (h i.1 i.2)
    · intro h i hi; exact (degSetNonempty_eq_true_iff x ⟨i, hi⟩).mpr (h ⟨i, hi⟩)
  by_cases hcond : (isSigmoidBool x &&
      (List.range x.numPlayers).all fun i ↦ degSetNonempty x i) = true
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hcond)]
    simp only [Bool.and_eq_true, isSigmoidBool_eq_true_iff, hallIff] at hcond
    exact ⟨fun ⟨_, hsol⟩ ↦ (thm_polynomial_correctness x hcond.1 hcond.2).mpr hsol,
      fun hpm ↦ ⟨hcond.1, (thm_polynomial_correctness x hcond.1 hcond.2).mp hpm⟩⟩
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hcond)]
    have hnoPM : ¬ HasPerfectMatchingOfCostLe ⟨[[none]], 0⟩ := by
      rw [hasPerfectMatchingOfCostLe_iff]
      rintro ⟨M, hM, _⟩
      obtain ⟨f, _, _, hfAdj, _⟩ := exists_involution_of_isPerfectMatching ⟨[[none]], 0⟩ hM
      have hlt : (f ⟨0, by simp⟩).1 < 1 := by simp
      exact (pmGraph ⟨[[none]], 0⟩).ne_of_adj (hfAdj ⟨0, by simp⟩) (Fin.ext (by dsimp only; omega))
    simp only [hnoPM, iff_false]
    rintro ⟨hsig, hsol⟩
    apply hcond
    rw [Bool.and_eq_true, isSigmoidBool_eq_true_iff, hallIff]
    refine ⟨hsig, fun i ↦ ?_⟩
    rw [NDDSBase.hasSolution_iff, hasNDDSDesign_psneAll_iff] at hsol
    obtain ⟨G, _, hdeg⟩ := hsol
    exact ⟨_, hdeg i⟩

/-! ### Polynomial-Time Computability of `nddsAllToMinWeightPM` -/

private theorem cpt_degInit :
    ComputableInPolyTime (fun p : NDDSBase × ℕ ↦ degInit p.1 p.2)
      (encPair encNDDSBase encUnary) encUnary := by
  simp only [degInit_eq, NDDSBase.numPlayers_eq]
  apply countPWithInput (by fun_prop)
  exact computableInPolyTime_adjTableBool.comp
    ((((computableInPolyTime_nddsBase_adj.comp (fst _ _)).comp (fst _ _)).prod
      ((snd _ _).comp (fst _ _))).prod (snd _ _))

private theorem cpt_degSetNonempty :
    ComputableInPolyTime (fun p : NDDSBase × ℕ ↦ degSetNonempty p.1 p.2)
      (encPair encNDDSBase encUnary) encBool := by
  simp only [degSetNonempty_eq, NDDSBase.numPlayers_eq]
  apply anyWithInput (by fun_prop)
  have hrow : ComputableInPolyTime
      (fun q : (NDDSBase × ℕ) × ℕ ↦ q.1.1.degSets.getD q.1.2 [])
      (encPair (encPair encNDDSBase encUnary) encUnary) (encList encBool) := by fun_prop
  exact listGetDWithInput hrow (snd _ _) false

private theorem cpt_degMin :
    ComputableInPolyTime (fun p : NDDSBase × ℕ ↦ degMin p.1 p.2)
      (encPair encNDDSBase encUnary) encUnary := by
  simp only [degMin_eq, NDDSBase.numPlayers_eq]
  have hf : ComputableInPolyTime
      (fun p : NDDSBase × ℕ ↦
        (List.range p.1.adj.length).find? fun d ↦ (p.1.degSets.getD p.2 []).getD d false)
      (encPair encNDDSBase encUnary) (encOption encUnary) := by
    apply findWithInput (by fun_prop)
    have hrow : ComputableInPolyTime
        (fun q : (NDDSBase × ℕ) × ℕ ↦ q.1.1.degSets.getD q.1.2 [])
        (encPair (encPair encNDDSBase encUnary) encUnary) (encList encBool) := by fun_prop
    exact listGetDWithInput hrow (snd _ _) false
  exact optionGetDWithInput hf (const 0)

private theorem cpt_degMax :
    ComputableInPolyTime (fun p : NDDSBase × ℕ ↦ degMax p.1 p.2)
      (encPair encNDDSBase encUnary) encUnary := by
  simp only [degMax_eq, NDDSBase.numPlayers_eq]
  have hrev : ComputableInPolyTime
      (fun p : NDDSBase × ℕ ↦ (List.range p.1.adj.length).reverse)
      (encPair encNDDSBase encUnary) (encList encUnary) :=
    (listReverse encUnary).comp (by fun_prop)
  have hf : ComputableInPolyTime
      (fun p : NDDSBase × ℕ ↦
        ((List.range p.1.adj.length).reverse).find? fun d ↦ (p.1.degSets.getD p.2 []).getD d false)
      (encPair encNDDSBase encUnary) (encOption encUnary) := by
    apply findWithInput hrev
    have hrow : ComputableInPolyTime
        (fun q : (NDDSBase × ℕ) × ℕ ↦ q.1.1.degSets.getD q.1.2 [])
        (encPair (encPair encNDDSBase encUnary) encUnary) (encList encBool) := by fun_prop
    exact listGetDWithInput hrow (snd _ _) false
  exact optionGetDWithInput hf (const 0)

private theorem cpt_xPlusCount :
    ComputableInPolyTime (fun p : NDDSBase × ℕ ↦ xPlusCount p.1 p.2)
      (encPair encNDDSBase encUnary) encUnary := by
  simp only [xPlusCount_eq, NDDSBase.numPlayers_eq]
  have h1 : ComputableInPolyTime (fun p : NDDSBase × ℕ ↦ p.1.adj.length - 1 - degInit p.1 p.2)
      (encPair encNDDSBase encUnary) encUnary :=
    unary_sub.comp ((unary_sub.comp ((by fun_prop : ComputableInPolyTime
      (fun p : NDDSBase × ℕ ↦ p.1.adj.length) _ _).prod (const 1))).prod cpt_degInit)
  exact unary_min.comp (cpt_degMax.prod h1)

private theorem cpt_xMinusCount :
    ComputableInPolyTime (fun p : NDDSBase × ℕ ↦ xMinusCount p.1 p.2)
      (encPair encNDDSBase encUnary) encUnary := by
  simp only [xMinusCount_eq, NDDSBase.numPlayers_eq]
  have h1 : ComputableInPolyTime (fun p : NDDSBase × ℕ ↦ p.1.adj.length - 1 - degMin p.1 p.2)
      (encPair encNDDSBase encUnary) encUnary :=
    unary_sub.comp ((unary_sub.comp ((by fun_prop : ComputableInPolyTime
      (fun p : NDDSBase × ℕ ↦ p.1.adj.length) _ _).prod (const 1))).prod cpt_degMin)
  exact unary_min.comp (h1.prod cpt_degInit)

private theorem cpt_sigmaVal :
    ComputableInPolyTime (fun p : NDDSBase × ℕ ↦ sigmaVal p.1 p.2)
      (encPair encNDDSBase encUnary) encUnary := by
  simp only [sigmaVal_eq]
  exact unary_sub.comp ((unary_add.comp (cpt_degInit.prod cpt_xPlusCount)).prod cpt_xMinusCount)

private theorem cpt_zPlusCount :
    ComputableInPolyTime (fun p : NDDSBase × ℕ ↦ zPlusCount p.1 p.2)
      (encPair encNDDSBase encUnary) encUnary := by
  simp only [zPlusCount_eq]
  exact unary_sub.comp (cpt_sigmaVal.prod cpt_degMin)

private theorem cpt_zMinusCount :
    ComputableInPolyTime (fun p : NDDSBase × ℕ ↦ zMinusCount p.1 p.2)
      (encPair encNDDSBase encUnary) encUnary := by
  simp only [zMinusCount_eq]
  exact unary_sub.comp (cpt_degMax.prod cpt_sigmaVal)

private abbrev encNode : (ℕ × ℕ × ℕ) ↪ List Bool :=
  encPair encUnary (encPair encUnary encUnary)

private theorem cpt_tutteNodes :
    ComputableInPolyTime tutteNodes encNDDSBase (encList encNode) := by
  change ComputableInPolyTime (fun x ↦ tutteNodes x) encNDDSBase (encList encNode)
  simp only [tutteNodes_eq, NDDSBase.numPlayers_eq]
  have hr : ComputableInPolyTime (fun x : NDDSBase ↦ List.range x.adj.length)
      encNDDSBase (encList encUnary) := by fun_prop
  have hp : ComputableInPolyTime
      (fun x : NDDSBase ↦ (List.range x.adj.length).flatMap fun i ↦
        ((List.range x.adj.length).filter fun j ↦ decide (i ≠ j)).map fun j ↦ (0, (i, j)))
      encNDDSBase (encList encNode) := by
    have hpred : ComputableInPolyTime
        (fun q : (NDDSBase × ℕ) × ℕ ↦ decide (q.1.2 ≠ q.2))
        (encPair (encPair encNDDSBase encUnary) encUnary) encBool :=
      cpt_congr
        (bool_not.comp (((snd encNDDSBase encUnary).comp
          (fst (encPair encNDDSBase encUnary) encUnary)).decide_eq'
          (snd (encPair encNDDSBase encUnary) encUnary)))
        fun q ↦ by simp
    have hfilt : ComputableInPolyTime
        (fun p : NDDSBase × ℕ ↦ (List.range p.1.adj.length).filter fun j ↦ decide (p.2 ≠ j))
        (encPair encNDDSBase encUnary) (encList encUnary) :=
      cpt_filterWithInput'
        (hr.comp (fst encNDDSBase encUnary)) hpred
    have hmap : ComputableInPolyTime
        (fun p : NDDSBase × ℕ ↦
          ((List.range p.1.adj.length).filter fun j ↦ decide (p.2 ≠ j)).map fun j ↦ (0, (p.2, j)))
        (encPair encNDDSBase encUnary) (encList encNode) :=
      cpt_mapWithInput' hfilt
        ((const 0).prod (((snd _ _).comp (fst _ _)).prod (snd _ _)))
    exact cpt_flatMapWithInput' hr hmap
  have hmk : ∀ (tag : ℕ) (cnt : NDDSBase × ℕ → ℕ),
      ComputableInPolyTime cnt (encPair encNDDSBase encUnary) encUnary →
      ComputableInPolyTime
        (fun x : NDDSBase ↦ (List.range x.adj.length).flatMap fun i ↦
          (List.range (cnt (x, i))).map fun k ↦ (tag, (i, k)))
        encNDDSBase (encList encNode) := fun tag cnt hcnt ↦ by
    have hmap : ComputableInPolyTime
        (fun p : NDDSBase × ℕ ↦ (List.range (cnt p)).map fun k ↦ (tag, (p.2, k)))
        (encPair encNDDSBase encUnary) (encList encNode) :=
      cpt_mapWithInput' (range.comp hcnt)
        ((const tag).prod (((snd _ _).comp (fst _ _)).prod (snd _ _)))
    exact cpt_flatMapWithInput' hr hmap
  have hbase : ComputableInPolyTime
      (fun x : NDDSBase ↦
        ((List.range x.adj.length).flatMap fun i ↦
          ((List.range x.adj.length).filter fun j ↦ decide (i ≠ j)).map fun j ↦ (0, (i, j))) ++
        ((List.range x.adj.length).flatMap fun i ↦
          (List.range (xPlusCount x i)).map fun k ↦ (1, (i, k))) ++
        ((List.range x.adj.length).flatMap fun i ↦
          (List.range (xMinusCount x i)).map fun k ↦ (2, (i, k))) ++
        ((List.range x.adj.length).flatMap fun i ↦
          (List.range (zPlusCount x i)).map fun k ↦ (3, (i, k))) ++
        ((List.range x.adj.length).flatMap fun i ↦
          (List.range (zMinusCount x i)).map fun k ↦ (4, (i, k))))
      encNDDSBase (encList encNode) :=
    (listAppend encNode).comp
      (((listAppend encNode).comp
        (((listAppend encNode).comp
          (((listAppend encNode).comp
            (hp.prod (hmk 1 _ cpt_xPlusCount))).prod
            (hmk 2 _ cpt_xMinusCount))).prod
          (hmk 3 _ cpt_zPlusCount))).prod
        (hmk 4 _ cpt_zMinusCount))
  have hodd : ComputableInPolyTime
      (fun x : NDDSBase ↦ decide (((((List.range x.adj.length).flatMap fun i ↦
          ((List.range x.adj.length).filter fun j ↦ decide (i ≠ j)).map fun j ↦ (0, (i, j))) ++
        ((List.range x.adj.length).flatMap fun i ↦
          (List.range (xPlusCount x i)).map fun k ↦ (1, (i, k))) ++
        ((List.range x.adj.length).flatMap fun i ↦
          (List.range (xMinusCount x i)).map fun k ↦ (2, (i, k))) ++
        ((List.range x.adj.length).flatMap fun i ↦
          (List.range (zPlusCount x i)).map fun k ↦ (3, (i, k))) ++
        ((List.range x.adj.length).flatMap fun i ↦
          (List.range (zMinusCount x i)).map fun k ↦ (4, (i, k)))).length) % 2 = 1))
      encNDDSBase encBool :=
    (unary_mod.comp (((length_list encNode).comp hbase).prod (const 2))).decide_eq' (const 1)
  exact cpt_iteP hodd
    ((listAppend encNode).comp (hbase.prod (const (encOut := encList encNode) [(5, (0, 0))])))
    hbase

private theorem cpt_tutteEdgeCost :
    ComputableInPolyTime (fun p : (NDDSBase × (ℕ × ℕ × ℕ)) × (ℕ × ℕ × ℕ) ↦
        tutteEdgeCost p.1.1 p.1.2 p.2)
      (encPair (encPair encNDDSBase encNode) encNode) (encOption encNat) := by
  simp only [tutteEdgeCost_eq]
  let encP := encPair (encPair encNDDSBase encNode) encNode
  have hx : ComputableInPolyTime (fun p : (NDDSBase × (ℕ × ℕ × ℕ)) × (ℕ × ℕ × ℕ) ↦ p.1.1)
      encP encNDDSBase := (fst _ _).comp (fst _ _)
  have ha : ComputableInPolyTime (fun p : (NDDSBase × (ℕ × ℕ × ℕ)) × (ℕ × ℕ × ℕ) ↦ p.1.2)
      encP encNode := (snd _ _).comp (fst _ _)
  have hb : ComputableInPolyTime (fun p : (NDDSBase × (ℕ × ℕ × ℕ)) × (ℕ × ℕ × ℕ) ↦ p.2)
      encP encNode := snd _ _
  have ht1 : ComputableInPolyTime (fun p : (NDDSBase × (ℕ × ℕ × ℕ)) × (ℕ × ℕ × ℕ) ↦ p.1.2.1)
      encP encUnary := (fst _ _).comp ha
  have hi1 : ComputableInPolyTime (fun p : (NDDSBase × (ℕ × ℕ × ℕ)) × (ℕ × ℕ × ℕ) ↦ p.1.2.2.1)
      encP encUnary := (fst _ _).comp ((snd _ _).comp ha)
  have hk1 : ComputableInPolyTime (fun p : (NDDSBase × (ℕ × ℕ × ℕ)) × (ℕ × ℕ × ℕ) ↦ p.1.2.2.2)
      encP encUnary := (snd _ _).comp ((snd _ _).comp ha)
  have ht2 : ComputableInPolyTime (fun p : (NDDSBase × (ℕ × ℕ × ℕ)) × (ℕ × ℕ × ℕ) ↦ p.2.1)
      encP encUnary := (fst _ _).comp hb
  have hi2 : ComputableInPolyTime (fun p : (NDDSBase × (ℕ × ℕ × ℕ)) × (ℕ × ℕ × ℕ) ↦ p.2.2.1)
      encP encUnary := (fst _ _).comp ((snd _ _).comp hb)
  have hk2 : ComputableInPolyTime (fun p : (NDDSBase × (ℕ × ℕ × ℕ)) × (ℕ × ℕ × ℕ) ↦ p.2.2.2)
      encP encUnary := (snd _ _).comp ((snd _ _).comp hb)
  have hadj1 : ComputableInPolyTime
      (fun p : (NDDSBase × (ℕ × ℕ × ℕ)) × (ℕ × ℕ × ℕ) ↦ adjTableBool p.1.1.adj p.1.2.2.1 p.1.2.2.2)
      encP encBool :=
    computableInPolyTime_adjTableBool.comp
      (((computableInPolyTime_nddsBase_adj.comp hx).prod hi1).prod hk1)
  have hadj2 : ComputableInPolyTime
      (fun p : (NDDSBase × (ℕ × ℕ × ℕ)) × (ℕ × ℕ × ℕ) ↦ adjTableBool p.1.1.adj p.2.2.1 p.2.2.2)
      encP encBool :=
    computableInPolyTime_adjTableBool.comp
      (((computableInPolyTime_nddsBase_adj.comp hx).prod hi2).prod hk2)
  have hcost1 : ComputableInPolyTime
      (fun p : (NDDSBase × (ℕ × ℕ × ℕ)) × (ℕ × ℕ × ℕ) ↦ costTableGet p.1.1.cost p.1.2.2.1 p.1.2.2.2)
      encP (encOption encNat) :=
    computableInPolyTime_costTableGet.comp
      (((computableInPolyTime_nddsBase_cost.comp hx).prod hi1).prod hk1)
  have hcost2 : ComputableInPolyTime
      (fun p : (NDDSBase × (ℕ × ℕ × ℕ)) × (ℕ × ℕ × ℕ) ↦ costTableGet p.1.1.cost p.2.2.1 p.2.2.2)
      encP (encOption encNat) :=
    computableInPolyTime_costTableGet.comp
      (((computableInPolyTime_nddsBase_cost.comp hx).prod hi2).prod hk2)
  have hEq : ∀ (f g : (NDDSBase × (ℕ × ℕ × ℕ)) × (ℕ × ℕ × ℕ) → ℕ),
      ComputableInPolyTime f encP encUnary → ComputableInPolyTime g encP encUnary →
      ComputableInPolyTime (fun p ↦ decide (f p = g p)) encP encBool := fun _ _ hf hg ↦
    hf.decide_eq' hg
  have hLe3 : ∀ (f : (NDDSBase × (ℕ × ℕ × ℕ)) × (ℕ × ℕ × ℕ) → ℕ),
      ComputableInPolyTime f encP encUnary →
      ComputableInPolyTime (fun p ↦ decide (3 ≤ f p)) encP encBool := fun f hf ↦
    unary_le.comp ((const 3).prod hf)
  have hNe : ∀ {β : Type} {encB : β ↪ List Bool} [DecidableEq β]
      (f g : (NDDSBase × (ℕ × ℕ × ℕ)) × (ℕ × ℕ × ℕ) → β),
      ComputableInPolyTime f encP encB → ComputableInPolyTime g encP encB →
      ComputableInPolyTime (fun p ↦ decide (f p ≠ g p)) encP encBool := fun f g hf hg ↦
    cpt_congr (bool_not.comp (hf.decide_eq' hg)) fun p ↦ by simp
  refine ComputableInPolyTime.ite
    (bool_and.comp ((hEq _ _ ht1 (const 0)).prod (hEq _ _ ht2 (const 0))))
    (ComputableInPolyTime.ite
      (bool_and.comp ((bool_and.comp ((hEq _ _ hi1 hk2).prod (hEq _ _ hk1 hi2))).prod
        (hNe _ _ hi1 hk1)))
      (const (some 0)) (const none)) ?_
  refine ComputableInPolyTime.ite
    (bool_and.comp ((hEq _ _ ht1 (const 0)).prod (hEq _ _ ht2 (const 1))))
    (ComputableInPolyTime.ite
      (bool_and.comp ((hEq _ _ hi1 hi2).prod (bool_not.comp hadj1))) hcost1 (const none)) ?_
  refine ComputableInPolyTime.ite
    (bool_and.comp ((hEq _ _ ht1 (const 1)).prod (hEq _ _ ht2 (const 0))))
    (ComputableInPolyTime.ite
      (bool_and.comp ((hEq _ _ hi2 hi1).prod (bool_not.comp hadj2))) hcost2 (const none)) ?_
  refine ComputableInPolyTime.ite
    (bool_and.comp ((hEq _ _ ht1 (const 0)).prod (hEq _ _ ht2 (const 2))))
    (ComputableInPolyTime.ite
      (bool_and.comp ((hEq _ _ hi1 hi2).prod hadj1)) hcost1 (const none)) ?_
  refine ComputableInPolyTime.ite
    (bool_and.comp ((hEq _ _ ht1 (const 2)).prod (hEq _ _ ht2 (const 0))))
    (ComputableInPolyTime.ite
      (bool_and.comp ((hEq _ _ hi2 hi1).prod hadj2)) hcost2 (const none)) ?_
  refine ComputableInPolyTime.ite
    (bool_or.comp
      ((bool_and.comp ((hEq _ _ ht1 (const 1)).prod (hEq _ _ ht2 (const 2)))).prod
       (bool_and.comp ((hEq _ _ ht1 (const 2)).prod (hEq _ _ ht2 (const 1))))))
    (cpt_iteP (hi1.decide_eq' hi2) (const (some 0)) (const none)) ?_
  refine ComputableInPolyTime.ite
    (bool_or.comp
      ((bool_and.comp ((hEq _ _ ht1 (const 1)).prod (hEq _ _ ht2 (const 3)))).prod
       (bool_and.comp ((hEq _ _ ht1 (const 3)).prod (hEq _ _ ht2 (const 1))))))
    (cpt_iteP (hi1.decide_eq' hi2) (const (some 0)) (const none)) ?_
  refine ComputableInPolyTime.ite
    (bool_or.comp
      ((bool_and.comp ((hEq _ _ ht1 (const 2)).prod (hEq _ _ ht2 (const 4)))).prod
       (bool_and.comp ((hEq _ _ ht1 (const 4)).prod (hEq _ _ ht2 (const 2))))))
    (cpt_iteP (hi1.decide_eq' hi2) (const (some 0)) (const none)) ?_
  exact ComputableInPolyTime.ite
    (bool_and.comp ((hLe3 _ ht1).prod (hLe3 _ ht2)))
    (cpt_iteP (hNe _ _ ha hb) (const (some 0)) (const none))
    (const none)

private theorem cpt_mkMinWeightPMInst :
    ComputableInPolyTime
      (fun p : List (List (Option ℕ)) × ℕ ↦ MinWeightPMInst.mk p.1 p.2)
      (encPair (encList (encList (encOption encNat))) encNat) encMinWeightPMInst :=
  of_eq fun ⟨_, _⟩ ↦ rfl

private theorem cpt_tutteCostRow :
    ComputableInPolyTime
      (fun p : NDDSBase × (ℕ × ℕ × ℕ) ↦ (tutteNodes p.1).map (tutteEdgeCost p.1 p.2))
      (encPair encNDDSBase encNode) (encList (encOption encNat)) := by
  have hl : ComputableInPolyTime (fun p : NDDSBase × (ℕ × ℕ × ℕ) ↦ tutteNodes p.1)
      (encPair encNDDSBase encNode) (encList encNode) :=
    cpt_tutteNodes.comp (fst encNDDSBase encNode)
  exact mapWithInput hl cpt_tutteEdgeCost

private theorem cpt_tutteCostMatrix :
    ComputableInPolyTime
      (fun x : NDDSBase ↦ (tutteNodes x).map fun a ↦ (tutteNodes x).map (tutteEdgeCost x a))
      encNDDSBase (encList (encList (encOption encNat))) :=
  mapWithInput cpt_tutteNodes cpt_tutteCostRow

/-- `tutteGadgetInst` is computable in polynomial time. -/
theorem computableInPolyTime_tutteGadgetInst :
    ComputableInPolyTime tutteGadgetInst encNDDSBase encMinWeightPMInst := by
  have hbud : ComputableInPolyTime (fun x : NDDSBase ↦ 2 * x.budget) encNDDSBase encNat :=
    binary_mul.comp ((const 2).prod computableInPolyTime_nddsBase_budget)
  exact cpt_congr (cpt_mkMinWeightPMInst.comp (cpt_tutteCostMatrix.prod hbud)) fun x ↦ by
    simp only [tutteGadgetInst_eq]; rfl

/-- `nddsAllToMinWeightPM` is computable in polynomial time. -/
theorem computableInPolyTime_nddsAllToMinWeightPM :
    ComputableInPolyTime nddsAllToMinWeightPM encNDDSBase encMinWeightPMInst := by
  change ComputableInPolyTime (fun x ↦ nddsAllToMinWeightPM x) encNDDSBase encMinWeightPMInst
  simp only [nddsAllToMinWeightPM_eq, NDDSBase.numPlayers_eq]
  have hall : ComputableInPolyTime
      (fun x : NDDSBase ↦ (List.range x.adj.length).all fun i ↦ degSetNonempty x i)
      encNDDSBase encBool :=
    allWithInput (by fun_prop) cpt_degSetNonempty
  exact ComputableInPolyTime.ite
    (bool_and.comp (computableInPolyTime_isSigmoidBool.prod hall))
    computableInPolyTime_tutteGadgetInst
    (const (encOut := encMinWeightPMInst) ⟨[[none]], 0⟩)

/-- `NDDSSigmoidAll` polynomial-time many-one reduces to `MinWeightPerfectMatching`. -/
theorem polyTimeReducible_NDDSSigmoidAll_MinWeightPerfectMatching :
    PolyTimeReducible encNDDSBase encMinWeightPMInst NDDSSigmoidAll MinWeightPerfectMatching :=
  ⟨nddsAllToMinWeightPM, computableInPolyTime_nddsAllToMinWeightPM, nddsAllToMinWeightPM_mem_iff⟩

end Papers.arxiv_2002_10627
