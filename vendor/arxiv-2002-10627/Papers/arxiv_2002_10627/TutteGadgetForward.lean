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

public import Papers.arxiv_2002_10627.TutteGadgetDefs

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Nodup
import Mathlib.Tactic.Linarith

/-!
# Forward Direction of Theorem 4.1 (`thm:polynomial-correctness`)

Proves `tutteGadgetInst_forward`: any valid budget-respecting edge modification for
`NDDS(sigmoid, all)` with nonempty degree sets induces a perfect matching of doubled cost at most
`2 * B` in `tutteGadgetInst x`.
-/

public section

namespace Papers.arxiv_2002_10627

/-! ### Auxiliary Top-Level Involution for the Forward Matching Construction -/

private noncomputable def fwdAddSet (x : NDDSBase) (G : SimpleGraph (Fin x.numPlayers))
    (i : Fin x.numPlayers) : Finset (Fin x.numPlayers) := by
  classical
  exact Finset.univ.filter fun j ↦ G.Adj i j ∧ ¬ x.initGraph.Adj i j

private noncomputable def fwdRemSet (x : NDDSBase) (G : SimpleGraph (Fin x.numPlayers))
    (i : Fin x.numPlayers) : Finset (Fin x.numPlayers) := by
  classical
  exact Finset.univ.filter fun j ↦ ¬ G.Adj i j ∧ x.initGraph.Adj i j

private noncomputable def fwdAddIso (x : NDDSBase) (G : SimpleGraph (Fin x.numPlayers))
    (i : Fin x.numPlayers) : Fin (fwdAddSet x G i).card ≃o {j // j ∈ fwdAddSet x G i} :=
  (fwdAddSet x G i).orderIsoOfFin rfl

private noncomputable def fwdRemIso (x : NDDSBase) (G : SimpleGraph (Fin x.numPlayers))
    (i : Fin x.numPlayers) : Fin (fwdRemSet x G i).card ≃o {j // j ∈ fwdRemSet x G i} :=
  (fwdRemSet x G i).orderIsoOfFin rfl

private noncomputable def fwdMCnt (x : NDDSBase) (G : SimpleGraph (Fin x.numPlayers))
    (i : Fin x.numPlayers) : ℕ :=
  min (xPlusCount x i.1 - (fwdAddSet x G i).card) (xMinusCount x i.1 - (fwdRemSet x G i).card)

private noncomputable def fwdZPlusUsed (x : NDDSBase) (G : SimpleGraph (Fin x.numPlayers))
    (i : Fin x.numPlayers) : ℕ :=
  xPlusCount x i.1 - (fwdAddSet x G i).card - fwdMCnt x G i

private noncomputable def fwdZMinusUsed (x : NDDSBase) (G : SimpleGraph (Fin x.numPlayers))
    (i : Fin x.numPlayers) : ℕ :=
  xMinusCount x i.1 - (fwdRemSet x G i).card - fwdMCnt x G i

private def fwdIsZFree (x : NDDSBase) (G : SimpleGraph (Fin x.numPlayers))
    (a : ℕ × ℕ × ℕ) : Prop :=
  (a.1 = 3 ∧ ∃ hi : a.2.1 < x.numPlayers, fwdZPlusUsed x G ⟨a.2.1, hi⟩ ≤ a.2.2) ∨
  (a.1 = 4 ∧ ∃ hi : a.2.1 < x.numPlayers, fwdZMinusUsed x G ⟨a.2.1, hi⟩ ≤ a.2.2) ∨
  a.1 = 5

private noncomputable def fwdMapNode (x : NDDSBase) (G : SimpleGraph (Fin x.numPlayers))
    (a : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ := by
  classical
  exact match a with
    | (0, (i, j)) =>
      if h0 : i < x.numPlayers ∧ j < x.numPlayers then
        let fi : Fin x.numPlayers := ⟨i, h0.1⟩
        let fj : Fin x.numPlayers := ⟨j, h0.2⟩
        if hA : fj ∈ fwdAddSet x G fi then (1, (i, ((fwdAddIso x G fi).symm ⟨fj, hA⟩).1))
        else if hR : fj ∈ fwdRemSet x G fi then (2, (i, ((fwdRemIso x G fi).symm ⟨fj, hR⟩).1))
        else (0, (j, i))
      else (0, (i, j))
    | (1, (i, k)) =>
      if h1 : i < x.numPlayers then
        let fi : Fin x.numPlayers := ⟨i, h1⟩
        if hkA : k < (fwdAddSet x G fi).card then (0, (i, ((fwdAddIso x G fi) ⟨k, hkA⟩).1.1))
        else if k < (fwdAddSet x G fi).card + fwdMCnt x G fi then
          (2, (i, (fwdRemSet x G fi).card + (k - (fwdAddSet x G fi).card)))
        else (3, (i, k - (fwdAddSet x G fi).card - fwdMCnt x G fi))
      else (1, (i, k))
    | (2, (i, k)) =>
      if h2 : i < x.numPlayers then
        let fi : Fin x.numPlayers := ⟨i, h2⟩
        if hkR : k < (fwdRemSet x G fi).card then (0, (i, ((fwdRemIso x G fi) ⟨k, hkR⟩).1.1))
        else if k < (fwdRemSet x G fi).card + fwdMCnt x G fi then
          (1, (i, (fwdAddSet x G fi).card + (k - (fwdRemSet x G fi).card)))
        else (4, (i, k - (fwdRemSet x G fi).card - fwdMCnt x G fi))
      else (2, (i, k))
    | (3, (i, k)) =>
      if h3 : i < x.numPlayers then
        let fi : Fin x.numPlayers := ⟨i, h3⟩
        if k < fwdZPlusUsed x G fi then (1, (i, (fwdAddSet x G fi).card + fwdMCnt x G fi + k))
        else (3, (i, k))
      else (3, (i, k))
    | (4, (i, k)) =>
      if h4 : i < x.numPlayers then
        let fi : Fin x.numPlayers := ⟨i, h4⟩
        if k < fwdZMinusUsed x G fi then (2, (i, (fwdRemSet x G fi).card + fwdMCnt x G fi + k))
        else (4, (i, k))
      else (4, (i, k))
    | a => a

private theorem fwdMapNode_zero_add {x : NDDSBase} {G : SimpleGraph (Fin x.numPlayers)}
    {i j : ℕ} (hi : i < x.numPlayers) (hj : j < x.numPlayers)
    (hA : (⟨j, hj⟩ : Fin x.numPlayers) ∈ fwdAddSet x G ⟨i, hi⟩) :
    fwdMapNode x G (0, (i, j)) =
      (1, (i, ((fwdAddIso x G ⟨i, hi⟩).symm ⟨⟨j, hj⟩, hA⟩).1)) := by
  unfold fwdMapNode
  simp only [hi, hj, and_self, ↓reduceDIte, hA]

private theorem fwdMapNode_zero_rem {x : NDDSBase} {G : SimpleGraph (Fin x.numPlayers)}
    {i j : ℕ} (hi : i < x.numPlayers) (hj : j < x.numPlayers)
    (hA : (⟨j, hj⟩ : Fin x.numPlayers) ∉ fwdAddSet x G ⟨i, hi⟩)
    (hR : (⟨j, hj⟩ : Fin x.numPlayers) ∈ fwdRemSet x G ⟨i, hi⟩) :
    fwdMapNode x G (0, (i, j)) =
      (2, (i, ((fwdRemIso x G ⟨i, hi⟩).symm ⟨⟨j, hj⟩, hR⟩).1)) := by
  unfold fwdMapNode
  simp only [hi, hj, and_self, ↓reduceDIte, hA, hR]

private theorem fwdMapNode_zero_same {x : NDDSBase} {G : SimpleGraph (Fin x.numPlayers)}
    {i j : ℕ} (hi : i < x.numPlayers) (hj : j < x.numPlayers)
    (hA : (⟨j, hj⟩ : Fin x.numPlayers) ∉ fwdAddSet x G ⟨i, hi⟩)
    (hR : (⟨j, hj⟩ : Fin x.numPlayers) ∉ fwdRemSet x G ⟨i, hi⟩) :
    fwdMapNode x G (0, (i, j)) = (0, (j, i)) := by
  unfold fwdMapNode
  simp only [hi, hj, and_self, ↓reduceDIte, hA, hR]

private theorem fwdMapNode_one_add {x : NDDSBase} {G : SimpleGraph (Fin x.numPlayers)}
    {i k : ℕ} (hi : i < x.numPlayers) (hkA : k < (fwdAddSet x G ⟨i, hi⟩).card) :
    fwdMapNode x G (1, (i, k)) = (0, (i, ((fwdAddIso x G ⟨i, hi⟩) ⟨k, hkA⟩).1.1)) := by
  unfold fwdMapNode
  simp only [hi, ↓reduceDIte, hkA]

private theorem fwdMapNode_one_mid {x : NDDSBase} {G : SimpleGraph (Fin x.numPlayers)}
    {i k : ℕ} (hi : i < x.numPlayers)
    (hkA : ¬ k < (fwdAddSet x G ⟨i, hi⟩).card)
    (hkM : k < (fwdAddSet x G ⟨i, hi⟩).card + fwdMCnt x G ⟨i, hi⟩) :
    fwdMapNode x G (1, (i, k)) =
      (2, (i, (fwdRemSet x G ⟨i, hi⟩).card + (k - (fwdAddSet x G ⟨i, hi⟩).card))) := by
  unfold fwdMapNode
  simp only [hi, ↓reduceDIte, hkA, hkM, ↓reduceIte]

private theorem fwdMapNode_one_z {x : NDDSBase} {G : SimpleGraph (Fin x.numPlayers)}
    {i k : ℕ} (hi : i < x.numPlayers)
    (hkA : ¬ k < (fwdAddSet x G ⟨i, hi⟩).card)
    (hkM : ¬ k < (fwdAddSet x G ⟨i, hi⟩).card + fwdMCnt x G ⟨i, hi⟩) :
    fwdMapNode x G (1, (i, k)) =
      (3, (i, k - (fwdAddSet x G ⟨i, hi⟩).card - fwdMCnt x G ⟨i, hi⟩)) := by
  unfold fwdMapNode
  simp only [hi, ↓reduceDIte, hkA, hkM, ↓reduceIte]

private theorem fwdMapNode_two_rem {x : NDDSBase} {G : SimpleGraph (Fin x.numPlayers)}
    {i k : ℕ} (hi : i < x.numPlayers) (hkR : k < (fwdRemSet x G ⟨i, hi⟩).card) :
    fwdMapNode x G (2, (i, k)) = (0, (i, ((fwdRemIso x G ⟨i, hi⟩) ⟨k, hkR⟩).1.1)) := by
  unfold fwdMapNode
  simp only [hi, ↓reduceDIte, hkR]

private theorem fwdMapNode_two_mid {x : NDDSBase} {G : SimpleGraph (Fin x.numPlayers)}
    {i k : ℕ} (hi : i < x.numPlayers)
    (hkR : ¬ k < (fwdRemSet x G ⟨i, hi⟩).card)
    (hkM : k < (fwdRemSet x G ⟨i, hi⟩).card + fwdMCnt x G ⟨i, hi⟩) :
    fwdMapNode x G (2, (i, k)) =
      (1, (i, (fwdAddSet x G ⟨i, hi⟩).card + (k - (fwdRemSet x G ⟨i, hi⟩).card))) := by
  unfold fwdMapNode
  simp only [hi, ↓reduceDIte, hkR, hkM, ↓reduceIte]

private theorem fwdMapNode_two_z {x : NDDSBase} {G : SimpleGraph (Fin x.numPlayers)}
    {i k : ℕ} (hi : i < x.numPlayers)
    (hkR : ¬ k < (fwdRemSet x G ⟨i, hi⟩).card)
    (hkM : ¬ k < (fwdRemSet x G ⟨i, hi⟩).card + fwdMCnt x G ⟨i, hi⟩) :
    fwdMapNode x G (2, (i, k)) =
      (4, (i, k - (fwdRemSet x G ⟨i, hi⟩).card - fwdMCnt x G ⟨i, hi⟩)) := by
  unfold fwdMapNode
  simp only [hi, ↓reduceDIte, hkR, hkM, ↓reduceIte]

private theorem fwdMapNode_three {x : NDDSBase} {G : SimpleGraph (Fin x.numPlayers)}
    {i k : ℕ} (hi : i < x.numPlayers) (hkU : k < fwdZPlusUsed x G ⟨i, hi⟩) :
    fwdMapNode x G (3, (i, k)) =
      (1, (i, (fwdAddSet x G ⟨i, hi⟩).card + fwdMCnt x G ⟨i, hi⟩ + k)) := by
  unfold fwdMapNode
  simp only [hi, ↓reduceDIte, hkU, ↓reduceIte]

private theorem fwdMapNode_four {x : NDDSBase} {G : SimpleGraph (Fin x.numPlayers)}
    {i k : ℕ} (hi : i < x.numPlayers) (hkU : k < fwdZMinusUsed x G ⟨i, hi⟩) :
    fwdMapNode x G (4, (i, k)) =
      (2, (i, (fwdRemSet x G ⟨i, hi⟩).card + fwdMCnt x G ⟨i, hi⟩ + k)) := by
  unfold fwdMapNode
  simp only [hi, ↓reduceDIte, hkU, ↓reduceIte]

private theorem tutteEdgeCost_of_ge_three (x : NDDSBase) {a b : ℕ × ℕ × ℕ}
    (ha : 3 ≤ a.1) (hb : 3 ≤ b.1) :
    tutteEdgeCost x a b = if a ≠ b then some 0 else none := by
  simp only [tutteEdgeCost_eq]
  have h1 : a.1 ≠ 0 := by omega
  have h2 : a.1 ≠ 1 := by omega
  have h3 : a.1 ≠ 2 := by omega
  have h4 : b.1 ≠ 0 := by omega
  have h5 : b.1 ≠ 1 := by omega
  have h6 : b.1 ≠ 2 := by omega
  simp [h1, h2, h3, h4, h5, h6, ha, hb]

/-- Forward direction of Theorem 4.1: any valid budget-respecting edge modification `G` for
`NDDS(sigmoid, all)` with nonempty degree sets induces a perfect matching in `tutteGadgetInst x`
of doubled cost at most `2 * x.budget`. -/
theorem tutteGadgetInst_forward (x : NDDSBase) (hsig : x.IsSigmoid)
    (hne : ∀ i : Fin x.numPlayers, (x.degSet i).Nonempty)
    (hsol : x.HasSolution psneAll) :
    HasPerfectMatchingOfCostLe (tutteGadgetInst x) := by
  classical
  rw [NDDSBase.hasSolution_iff, hasNDDSDesign_psneAll_iff] at hsol
  obtain ⟨G, hcost, hdeg⟩ := hsol
  let nodes := tutteNodes x
  let N := (tutteGadgetInst x).cost.length
  have hN : N = nodes.length := by simp [N, tutteGadgetInst_eq, nodes]
  have hnd : nodes.Nodup := nodup_tutteNodes x
  let idxOf (a : ℕ × ℕ × ℕ) (ha : a ∈ nodes) : Fin N :=
    ⟨nodes.idxOf a, hN.symm ▸ List.idxOf_lt_length_iff.mpr ha⟩
  have hgetIdx : ∀ (a : ℕ × ℕ × ℕ) (ha : a ∈ nodes),
      nodes[(idxOf a ha).1]'(hN ▸ (idxOf a ha).2) = a := fun a ha ↦ List.getElem_idxOf _
  have hidxGet : ∀ (u : Fin N),
      idxOf (nodes[u.1]'(hN ▸ u.2)) (List.getElem_mem (hN ▸ u.2)) = u := fun u ↦ by
    have hlt : nodes.idxOf (nodes[u.1]'(hN ▸ u.2)) < nodes.length :=
      List.idxOf_lt_length_iff.mpr (List.getElem_mem (hN ▸ u.2))
    have hget : nodes[nodes.idxOf (nodes[u.1]'(hN ▸ u.2))]'hlt = nodes[u.1]'(hN ▸ u.2) :=
      List.getElem_idxOf _
    have hfin : (⟨nodes.idxOf (nodes[u.1]'(hN ▸ u.2)), hlt⟩ : Fin nodes.length) =
        ⟨u.1, hN ▸ u.2⟩ := List.nodup_iff_injective_getElem.mp hnd hget
    exact Fin.ext (Fin.mk.inj hfin)
  have hdegRel : ∀ i : Fin x.numPlayers,
      G.degree i + (fwdRemSet x G i).card = degInit x i.1 + (fwdAddSet x G i).card := by
    intro i
    rw [degInit_eq_degree]
    let E1 := x.initGraph.neighborFinset i
    let E2 := G.neighborFinset i
    have hA : fwdAddSet x G i = E2 \ E1 := by
      ext j; simp [fwdAddSet, E1, E2]
    have hR : fwdRemSet x G i = E1 \ E2 := by
      ext j; simp [fwdRemSet, E1, E2, and_comm]
    have h1 : (E2 \ E1).card + (E2 ∩ E1).card = E2.card := Finset.card_sdiff_add_card_inter E2 E1
    have h2 : (E1 \ E2).card + (E1 ∩ E2).card = E1.card := Finset.card_sdiff_add_card_inter E1 E2
    rw [Finset.inter_comm] at h2
    rw [hA, hR]
    change E2.card + (E1 \ E2).card = E1.card + (E2 \ E1).card
    omega
  have hbounds : ∀ i : Fin x.numPlayers,
      degMin x i.1 ≤ G.degree i ∧ G.degree i ≤ degMax x i.1 ∧
      degMin x i.1 ≤ degMax x i.1 ∧ degMax x i.1 < x.numPlayers ∧
      (fwdAddSet x G i).card ≤ xPlusCount x i.1 ∧ (fwdRemSet x G i).card ≤ xMinusCount x i.1 ∧
      xMinusCount x i.1 ≤ degInit x i.1 ∧
      degMin x i.1 ≤ sigmaVal x i.1 ∧ sigmaVal x i.1 ≤ degMax x i.1 ∧
      sigmaVal x i.1 + xMinusCount x i.1 = degInit x i.1 + xPlusCount x i.1 := by
    intro i
    obtain ⟨hLR, hR, hiff⟩ := degMin_degMax_spec x i ((NDDSBase.isSigmoid_iff x).mp hsig i) (hne i)
    obtain ⟨hLo, hHi⟩ := (hiff (G.degree i)).mp (hdeg i)
    obtain ⟨hxmLe, hsigLo, hsigHi, hsigEq⟩ := sigmaVal_bounds x i hLR hR
    have haddLe1 : (fwdAddSet x G i).card ≤ G.degree i := by
      calc (fwdAddSet x G i).card ≤ (G.neighborFinset i).card :=
            Finset.card_le_card fun j hj ↦ by
              simp only [fwdAddSet, Finset.mem_filter, Finset.mem_univ, true_and] at hj
              simpa using hj.1
        _ = G.degree i := rfl
    have haddLe2 : (fwdAddSet x G i).card ≤ x.numPlayers - 1 - degInit x i.1 := by
      rw [degInit_eq_degree]
      have hdisj : Disjoint (fwdAddSet x G i) (x.initGraph.neighborFinset i) := by
        rw [Finset.disjoint_left]; intro j hj1 hj2
        simp only [fwdAddSet, Finset.mem_filter, Finset.mem_univ, true_and] at hj1
        exact hj1.2 (by simpa using hj2)
      have hsub : fwdAddSet x G i ∪ x.initGraph.neighborFinset i ⊆ Finset.univ.erase i := by
        intro j hj
        rw [Finset.mem_erase]
        refine ⟨?_, Finset.mem_univ j⟩
        rcases Finset.mem_union.mp hj with h1 | h2
        · simp only [fwdAddSet, Finset.mem_filter, Finset.mem_univ, true_and] at h1
          exact h1.1.ne.symm
        · have hadj : x.initGraph.Adj i j := by simpa using h2
          exact hadj.ne.symm
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_union_of_disjoint hdisj, Finset.card_erase_of_mem (Finset.mem_univ i),
        Finset.card_univ, Fintype.card_fin] at hcard
      change (fwdAddSet x G i).card + x.initGraph.degree i ≤ x.numPlayers - 1 at hcard
      omega
    have hremLe1 : (fwdRemSet x G i).card ≤ degInit x i.1 := by
      rw [degInit_eq_degree]
      exact Finset.card_le_card fun j hj ↦ by
        simp only [fwdRemSet, Finset.mem_filter, Finset.mem_univ, true_and] at hj
        simpa using hj.2
    have hremLe2 : (fwdRemSet x G i).card ≤ x.numPlayers - 1 - G.degree i := by
      have hdisj : Disjoint (fwdRemSet x G i) (G.neighborFinset i) := by
        rw [Finset.disjoint_left]; intro j hj1 hj2
        simp only [fwdRemSet, Finset.mem_filter, Finset.mem_univ, true_and] at hj1
        exact hj1.1 (by simpa using hj2)
      have hsub : fwdRemSet x G i ∪ G.neighborFinset i ⊆ Finset.univ.erase i := by
        intro j hj
        rw [Finset.mem_erase]
        refine ⟨?_, Finset.mem_univ j⟩
        rcases Finset.mem_union.mp hj with h1 | h2
        · simp only [fwdRemSet, Finset.mem_filter, Finset.mem_univ, true_and] at h1
          exact h1.2.ne.symm
        · have hadj : G.Adj i j := by simpa using h2
          exact hadj.ne.symm
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_union_of_disjoint hdisj, Finset.card_erase_of_mem (Finset.mem_univ i),
        Finset.card_univ, Fintype.card_fin] at hcard
      change (fwdRemSet x G i).card + G.degree i ≤ x.numPlayers - 1 at hcard
      omega
    exact ⟨hLo, hHi, hLR, hR, le_min (haddLe1.trans hHi) haddLe2,
      le_min (hremLe2.trans (by omega)) hremLe1, hxmLe, hsigLo, hsigHi, hsigEq⟩
  have hfinCost : ∀ i j : Fin x.numPlayers, i ≠ j → (x.initGraph.Adj i j ↔ ¬ G.Adj i j) →
      (costTableGet x.cost i.1 j.1).isSome = true := by
    intro i j hij hdiff
    have hmem : s(i, j) ∈ symmDiff x.initGraph.edgeFinset G.edgeFinset := by
      rw [Finset.mem_symmDiff, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeFinset]
      change (x.initGraph.Adj i j ∧ ¬ G.Adj i j) ∨ (G.Adj i j ∧ ¬ x.initGraph.Adj i j)
      by_cases h1 : x.initGraph.Adj i j
      · exact Or.inl ⟨h1, hdiff.mp h1⟩
      · exact Or.inr ⟨by by_contra h2; exact h1 (hdiff.mpr h2), h1⟩
    have hle : x.edgeCost s(i, j) ≤ (x.budget : ENNReal) := by
      calc x.edgeCost s(i, j) ≤ ∑ e ∈ symmDiff x.initGraph.edgeFinset G.edgeFinset, x.edgeCost e :=
            Finset.single_le_sum (fun _ _ ↦ bot_le) hmem
        _ = modCost x.initGraph G x.edgeCost := (modCost_eq_sum_symmDiff _ _ _).symm
        _ ≤ (x.budget : ENNReal) := hcost
    rw [NDDSBase.edgeCost_mk, NDDSBase.edgeCostOpt_eq] at hle
    cases hc : costTableGet x.cost i.1 j.1 with
    | none =>
      rw [hc, optCostToENNReal_none] at hle
      exact absurd (top_le_iff.mp hle) (ENNReal.natCast_ne_top x.budget)
    | some _ => rfl
  have hzUsedLe : ∀ i : Fin x.numPlayers,
      fwdZPlusUsed x G i ≤ zPlusCount x i.1 ∧ fwdZMinusUsed x G i ≤ zMinusCount x i.1 := by
    intro i
    have hdr := hdegRel i
    obtain ⟨hLo, hHi, _, _, haLe, hrLe, _, hsigLo, hsigHi, hsigEq⟩ := hbounds i
    unfold fwdZPlusUsed fwdZMinusUsed fwdMCnt; simp only [zPlusCount_eq, zMinusCount_eq]
    simp only [min_def]
    split_ifs <;> omega
  let zFreeFin : Finset (Fin N) :=
    Finset.univ.filter fun u ↦ fwdIsZFree x G (nodes[u.1]'(hN ▸ u.2))
  have hmapCore : ∀ a ∈ nodes, ¬ fwdIsZFree x G a →
      fwdMapNode x G a ∈ nodes ∧ ¬ fwdIsZFree x G (fwdMapNode x G a) ∧
      fwdMapNode x G (fwdMapNode x G a) = a ∧
      (tutteEdgeCost x a (fwdMapNode x G a)).isSome = true := by
    intro a ha hnotZ
    rcases a with ⟨t, i, k⟩
    rcases (mem_tutteNodes_iff x (t, i, k)).mp ha with
      ⟨rfl, hi, hj, hneIJ⟩ | ⟨rfl, hi, hk⟩ | ⟨rfl, hi, hk⟩ | ⟨rfl, hi, hk⟩ | ⟨rfl, hi, hk⟩ |
      ⟨heq5, _⟩
    · dsimp only at hi hj hneIJ
      let fi : Fin x.numPlayers := ⟨i, hi⟩
      let fj : Fin x.numPlayers := ⟨k, hj⟩
      by_cases hA : fj ∈ fwdAddSet x G fi
      · rw [fwdMapNode_zero_add hi hj hA]
        set k0 := ((fwdAddIso x G fi).symm ⟨fj, hA⟩).1
        have hk0Lt : k0 < (fwdAddSet x G fi).card := ((fwdAddIso x G fi).symm ⟨fj, hA⟩).2
        have hkaLe : (fwdAddSet x G fi).card ≤ xPlusCount x fi.1 := (hbounds fi).2.2.2.2.1
        have hmem1 : (1, (i, k0)) ∈ nodes := (mem_tutteNodes_iff x _).mpr
          (Or.inr (Or.inl ⟨rfl, hi, lt_of_lt_of_le hk0Lt hkaLe⟩))
        have hnotZ1 : ¬ fwdIsZFree x G (1, (i, k0)) := by simp [fwdIsZFree]
        have hback : fwdMapNode x G (1, (i, k0)) = (0, i, k) := by
          rw [fwdMapNode_one_add hi hk0Lt]
          have heq : (fwdAddIso x G fi ⟨k0, hk0Lt⟩).1 = fj :=
            congrArg Subtype.val ((fwdAddIso x G fi).apply_symm_apply ⟨fj, hA⟩)
          exact Prod.ext rfl (Prod.ext rfl (congrArg Fin.val heq))
        have hA' : G.Adj fi fj ∧ ¬ x.initGraph.Adj fi fj := by
          simpa [fwdAddSet] using hA
        have hadjF : adjTableBool x.adj i k = false := by
          cases h : adjTableBool x.adj i k
          · rfl
          · exact (hA'.2 ((adjTableBool_eq_true_iff x.adj fi fj).mp h)).elim
        have hcostSome : (costTableGet x.cost i k).isSome = true :=
          hfinCost fi fj (fun h ↦ hneIJ (congrArg Fin.val h))
            ⟨fun h ↦ absurd h hA'.2, fun h ↦ absurd hA'.1 h⟩
        refine ⟨hmem1, hnotZ1, hback, ?_⟩
        simp only [tutteEdgeCost_eq]; simp [hadjF, hcostSome]
      · by_cases hR : fj ∈ fwdRemSet x G fi
        · rw [fwdMapNode_zero_rem hi hj hA hR]
          set k0 := ((fwdRemIso x G fi).symm ⟨fj, hR⟩).1
          have hk0Lt : k0 < (fwdRemSet x G fi).card := ((fwdRemIso x G fi).symm ⟨fj, hR⟩).2
          have hkrLe : (fwdRemSet x G fi).card ≤ xMinusCount x fi.1 := (hbounds fi).2.2.2.2.2.1
          have hmem2 : (2, (i, k0)) ∈ nodes := (mem_tutteNodes_iff x _).mpr
            (Or.inr (Or.inr (Or.inl ⟨rfl, hi, lt_of_lt_of_le hk0Lt hkrLe⟩)))
          have hnotZ2 : ¬ fwdIsZFree x G (2, (i, k0)) := by simp [fwdIsZFree]
          have hback : fwdMapNode x G (2, (i, k0)) = (0, i, k) := by
            rw [fwdMapNode_two_rem hi hk0Lt]
            have heq : (fwdRemIso x G fi ⟨k0, hk0Lt⟩).1 = fj :=
              congrArg Subtype.val ((fwdRemIso x G fi).apply_symm_apply ⟨fj, hR⟩)
            exact Prod.ext rfl (Prod.ext rfl (congrArg Fin.val heq))
          have hR' : ¬ G.Adj fi fj ∧ x.initGraph.Adj fi fj := by
            simpa [fwdRemSet] using hR
          have hadjT : adjTableBool x.adj i k = true :=
            (adjTableBool_eq_true_iff x.adj fi fj).mpr hR'.2
          have hcostSome : (costTableGet x.cost i k).isSome = true :=
            hfinCost fi fj (fun h ↦ hneIJ (congrArg Fin.val h))
              ⟨fun _ ↦ hR'.1, fun _ ↦ hR'.2⟩
          refine ⟨hmem2, hnotZ2, hback, ?_⟩
          simp only [tutteEdgeCost_eq]; simp [hadjT, hcostSome]
        · rw [fwdMapNode_zero_same hi hj hA hR]
          have hsame : G.Adj fi fj ↔ x.initGraph.Adj fi fj := by
            simp only [fwdAddSet, fwdRemSet, Finset.mem_filter, Finset.mem_univ, true_and] at hA hR
            exact ⟨fun hG ↦ by by_contra hI; exact hA ⟨hG, hI⟩,
              fun hI ↦ by by_contra hG; exact hR ⟨hG, hI⟩⟩
          have hArev : fi ∉ fwdAddSet x G fj := by
            simp only [fwdAddSet, Finset.mem_filter, Finset.mem_univ, true_and, G.adj_comm,
              x.initGraph.adj_comm]
            rintro ⟨hG, hI⟩; exact hI (hsame.mp hG)
          have hRrev : fi ∉ fwdRemSet x G fj := by
            simp only [fwdRemSet, Finset.mem_filter, Finset.mem_univ, true_and, G.adj_comm,
              x.initGraph.adj_comm]
            rintro ⟨hG, hI⟩; exact hG (hsame.mpr hI)
          have hmem0 : (0, (k, i)) ∈ nodes := (mem_tutteNodes_iff x _).mpr
            (Or.inl ⟨rfl, hj, hi, hneIJ.symm⟩)
          have hnotZ0 : ¬ fwdIsZFree x G (0, (k, i)) := by simp [fwdIsZFree]
          have hback : fwdMapNode x G (0, (k, i)) = (0, i, k) :=
            fwdMapNode_zero_same hj hi hArev hRrev
          refine ⟨hmem0, hnotZ0, hback, ?_⟩
          simp only [tutteEdgeCost_eq]; simp [hneIJ]
    · dsimp only at hi hk
      let fi : Fin x.numPlayers := ⟨i, hi⟩
      by_cases hkA : k < (fwdAddSet x G fi).card
      · rw [fwdMapNode_one_add hi hkA]
        set fj := ((fwdAddIso x G fi) ⟨k, hkA⟩).1
        have hfjA : fj ∈ fwdAddSet x G fi := ((fwdAddIso x G fi) ⟨k, hkA⟩).2
        have hfj' : G.Adj fi fj ∧ ¬ x.initGraph.Adj fi fj := by simpa [fwdAddSet] using hfjA
        have hneIJ : i ≠ fj.1 := fun h ↦ hfj'.1.ne (Fin.ext h)
        have hmem0 : (0, (i, fj.1)) ∈ nodes := (mem_tutteNodes_iff x _).mpr
          (Or.inl ⟨rfl, hi, fj.2, hneIJ⟩)
        have hnotZ0 : ¬ fwdIsZFree x G (0, (i, fj.1)) := by simp [fwdIsZFree]
        have hback : fwdMapNode x G (0, (i, fj.1)) = (1, i, k) := by
          rw [fwdMapNode_zero_add hi fj.2 hfjA]
          have hsym := (fwdAddIso x G fi).symm_apply_apply ⟨k, hkA⟩
          exact Prod.ext rfl (Prod.ext rfl (congrArg Fin.val hsym))
        have hadjF : adjTableBool x.adj i fj.1 = false := by
          cases h : adjTableBool x.adj i fj.1
          · rfl
          · exact (hfj'.2 ((adjTableBool_eq_true_iff x.adj fi fj).mp h)).elim
        have hcostSome : (costTableGet x.cost i fj.1).isSome = true :=
          hfinCost fi fj (fun h ↦ hneIJ (congrArg Fin.val h))
            ⟨fun h ↦ absurd h hfj'.2, fun h ↦ absurd hfj'.1 h⟩
        refine ⟨hmem0, hnotZ0, hback, ?_⟩
        simp only [tutteEdgeCost_eq]; simp [hadjF, hcostSome]
      · by_cases hkM : k < (fwdAddSet x G fi).card + fwdMCnt x G fi
        · rw [fwdMapNode_one_mid hi hkA hkM]
          have hlt2 : (fwdRemSet x G fi).card + (k - (fwdAddSet x G fi).card) <
              xMinusCount x fi.1 := by
            have := (hbounds fi).2.2.2.2.2.1; unfold fwdMCnt at hkM; omega
          have hmem2 : (2, (i, (fwdRemSet x G fi).card + (k - (fwdAddSet x G fi).card))) ∈
              nodes :=
            (mem_tutteNodes_iff x _).mpr (Or.inr (Or.inr (Or.inl ⟨rfl, hi, hlt2⟩)))
          have hnotZ2 : ¬ fwdIsZFree x G
              (2, (i, (fwdRemSet x G fi).card + (k - (fwdAddSet x G fi).card))) := by
            simp [fwdIsZFree]
          have hback : fwdMapNode x G
              (2, (i, (fwdRemSet x G fi).card + (k - (fwdAddSet x G fi).card))) = (1, i, k) := by
            have hc1 : ¬ (fwdRemSet x G fi).card + (k - (fwdAddSet x G fi).card) <
                (fwdRemSet x G fi).card := by omega
            have hc2 : (fwdRemSet x G fi).card + (k - (fwdAddSet x G fi).card) <
                (fwdRemSet x G fi).card + fwdMCnt x G fi := by omega
            rw [fwdMapNode_two_mid hi hc1 hc2]
            exact congrArg (fun z ↦ (1, (i, z))) (by dsimp only [fi] at hkA hkM ⊢; omega)
          refine ⟨hmem2, hnotZ2, hback, ?_⟩
          simp only [tutteEdgeCost_eq]; simp
        · rw [fwdMapNode_one_z hi hkA hkM]
          have hzLtU : k - (fwdAddSet x G fi).card - fwdMCnt x G fi < fwdZPlusUsed x G fi := by
            unfold fwdZPlusUsed; dsimp only [fi] at hk hkA hkM ⊢; omega
          have hzLtC : k - (fwdAddSet x G fi).card - fwdMCnt x G fi < zPlusCount x fi.1 :=
            lt_of_lt_of_le hzLtU (hzUsedLe fi).1
          have hmem3 : (3, (i, k - (fwdAddSet x G fi).card - fwdMCnt x G fi)) ∈ nodes :=
            (mem_tutteNodes_iff x _).mpr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hi, hzLtC⟩))))
          have hnotZ3 : ¬ fwdIsZFree x G
              (3, (i, k - (fwdAddSet x G fi).card - fwdMCnt x G fi)) := by
            rintro (⟨_, _, hge⟩ | ⟨h4, _⟩ | h5)
            · dsimp only [fi] at hzLtU hge; omega
            · omega
            · omega
          have hback : fwdMapNode x G
              (3, (i, k - (fwdAddSet x G fi).card - fwdMCnt x G fi)) = (1, i, k) := by
            rw [fwdMapNode_three hi hzLtU]
            exact congrArg (fun z ↦ (1, (i, z))) (by dsimp only [fi] at hkA hkM ⊢; omega)
          refine ⟨hmem3, hnotZ3, hback, ?_⟩
          simp only [tutteEdgeCost_eq]; simp
    · dsimp only at hi hk
      let fi : Fin x.numPlayers := ⟨i, hi⟩
      by_cases hkR : k < (fwdRemSet x G fi).card
      · rw [fwdMapNode_two_rem hi hkR]
        set fj := ((fwdRemIso x G fi) ⟨k, hkR⟩).1
        have hfjR : fj ∈ fwdRemSet x G fi := ((fwdRemIso x G fi) ⟨k, hkR⟩).2
        have hfj' : ¬ G.Adj fi fj ∧ x.initGraph.Adj fi fj := by simpa [fwdRemSet] using hfjR
        have hneIJ : i ≠ fj.1 := fun h ↦ hfj'.2.ne (Fin.ext h)
        have hmem0 : (0, (i, fj.1)) ∈ nodes := (mem_tutteNodes_iff x _).mpr
          (Or.inl ⟨rfl, hi, fj.2, hneIJ⟩)
        have hnotZ0 : ¬ fwdIsZFree x G (0, (i, fj.1)) := by simp [fwdIsZFree]
        have hnotA : fj ∉ fwdAddSet x G fi := by
          simp only [fwdAddSet, Finset.mem_filter, Finset.mem_univ, true_and]
          exact fun h ↦ hfj'.1 h.1
        have hback : fwdMapNode x G (0, (i, fj.1)) = (2, i, k) := by
          rw [fwdMapNode_zero_rem hi fj.2 hnotA hfjR]
          have hsym := (fwdRemIso x G fi).symm_apply_apply ⟨k, hkR⟩
          exact Prod.ext rfl (Prod.ext rfl (congrArg Fin.val hsym))
        have hadjT : adjTableBool x.adj i fj.1 = true :=
          (adjTableBool_eq_true_iff x.adj fi fj).mpr hfj'.2
        have hcostSome : (costTableGet x.cost i fj.1).isSome = true :=
          hfinCost fi fj (fun h ↦ hneIJ (congrArg Fin.val h)) ⟨fun _ ↦ hfj'.1, fun _ ↦ hfj'.2⟩
        refine ⟨hmem0, hnotZ0, hback, ?_⟩
        simp only [tutteEdgeCost_eq]; simp [hadjT, hcostSome]
      · by_cases hkM : k < (fwdRemSet x G fi).card + fwdMCnt x G fi
        · rw [fwdMapNode_two_mid hi hkR hkM]
          have hlt1 : (fwdAddSet x G fi).card + (k - (fwdRemSet x G fi).card) <
              xPlusCount x fi.1 := by
            have := (hbounds fi).2.2.2.2.1; unfold fwdMCnt at hkM; omega
          have hmem1 : (1, (i, (fwdAddSet x G fi).card + (k - (fwdRemSet x G fi).card))) ∈
              nodes :=
            (mem_tutteNodes_iff x _).mpr (Or.inr (Or.inl ⟨rfl, hi, hlt1⟩))
          have hnotZ1 : ¬ fwdIsZFree x G
              (1, (i, (fwdAddSet x G fi).card + (k - (fwdRemSet x G fi).card))) := by
            simp [fwdIsZFree]
          have hback : fwdMapNode x G
              (1, (i, (fwdAddSet x G fi).card + (k - (fwdRemSet x G fi).card))) = (2, i, k) := by
            have hc1 : ¬ (fwdAddSet x G fi).card + (k - (fwdRemSet x G fi).card) <
                (fwdAddSet x G fi).card := by omega
            have hc2 : (fwdAddSet x G fi).card + (k - (fwdRemSet x G fi).card) <
                (fwdAddSet x G fi).card + fwdMCnt x G fi := by omega
            rw [fwdMapNode_one_mid hi hc1 hc2]
            exact congrArg (fun z ↦ (2, (i, z))) (by dsimp only [fi] at hkR hkM ⊢; omega)
          refine ⟨hmem1, hnotZ1, hback, ?_⟩
          simp only [tutteEdgeCost_eq]; simp
        · rw [fwdMapNode_two_z hi hkR hkM]
          have hzLtU : k - (fwdRemSet x G fi).card - fwdMCnt x G fi < fwdZMinusUsed x G fi := by
            unfold fwdZMinusUsed; dsimp only [fi] at hk hkR hkM ⊢; omega
          have hzLtC : k - (fwdRemSet x G fi).card - fwdMCnt x G fi < zMinusCount x fi.1 :=
            lt_of_lt_of_le hzLtU (hzUsedLe fi).2
          have hmem4 : (4, (i, k - (fwdRemSet x G fi).card - fwdMCnt x G fi)) ∈ nodes :=
            (mem_tutteNodes_iff x _).mpr
              (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hi, hzLtC⟩)))))
          have hnotZ4 : ¬ fwdIsZFree x G
              (4, (i, k - (fwdRemSet x G fi).card - fwdMCnt x G fi)) := by
            rintro (⟨h3, _⟩ | ⟨_, _, hge⟩ | h5)
            · omega
            · dsimp only [fi] at hzLtU hge; omega
            · omega
          have hback : fwdMapNode x G
              (4, (i, k - (fwdRemSet x G fi).card - fwdMCnt x G fi)) = (2, i, k) := by
            rw [fwdMapNode_four hi hzLtU]
            exact congrArg (fun z ↦ (2, (i, z))) (by dsimp only [fi] at hkR hkM ⊢; omega)
          refine ⟨hmem4, hnotZ4, hback, ?_⟩
          simp only [tutteEdgeCost_eq]; simp
    · dsimp only at hi hk
      let fi : Fin x.numPlayers := ⟨i, hi⟩
      have hkU : k < fwdZPlusUsed x G fi := by
        by_contra hge
        exact hnotZ (Or.inl ⟨rfl, hi, by dsimp only [fi] at hge ⊢; omega⟩)
      rw [fwdMapNode_three hi hkU]
      have hlt1 : (fwdAddSet x G fi).card + fwdMCnt x G fi + k < xPlusCount x fi.1 := by
        unfold fwdZPlusUsed at hkU; omega
      have hmem1 : (1, (i, (fwdAddSet x G fi).card + fwdMCnt x G fi + k)) ∈ nodes :=
        (mem_tutteNodes_iff x _).mpr (Or.inr (Or.inl ⟨rfl, hi, hlt1⟩))
      have hnotZ1 : ¬ fwdIsZFree x G (1, (i, (fwdAddSet x G fi).card + fwdMCnt x G fi + k)) := by
        simp [fwdIsZFree]
      have hback : fwdMapNode x G (1, (i, (fwdAddSet x G fi).card + fwdMCnt x G fi + k)) =
          (3, i, k) := by
        have hc1 : ¬ (fwdAddSet x G fi).card + fwdMCnt x G fi + k <
            (fwdAddSet x G fi).card := by omega
        have hc2 : ¬ (fwdAddSet x G fi).card + fwdMCnt x G fi + k <
            (fwdAddSet x G fi).card + fwdMCnt x G fi := by omega
        rw [fwdMapNode_one_z hi hc1 hc2]
        exact congrArg (fun z ↦ (3, (i, z))) (by dsimp only [fi]; omega)
      refine ⟨hmem1, hnotZ1, hback, ?_⟩
      simp only [tutteEdgeCost_eq]; simp
    · dsimp only at hi hk
      let fi : Fin x.numPlayers := ⟨i, hi⟩
      have hkU : k < fwdZMinusUsed x G fi := by
        by_contra hge
        exact hnotZ (Or.inr (Or.inl ⟨rfl, hi, by dsimp only [fi] at hge ⊢; omega⟩))
      rw [fwdMapNode_four hi hkU]
      have hlt2 : (fwdRemSet x G fi).card + fwdMCnt x G fi + k < xMinusCount x fi.1 := by
        unfold fwdZMinusUsed at hkU; omega
      have hmem2 : (2, (i, (fwdRemSet x G fi).card + fwdMCnt x G fi + k)) ∈ nodes :=
        (mem_tutteNodes_iff x _).mpr (Or.inr (Or.inr (Or.inl ⟨rfl, hi, hlt2⟩)))
      have hnotZ2 : ¬ fwdIsZFree x G (2, (i, (fwdRemSet x G fi).card + fwdMCnt x G fi + k)) := by
        simp [fwdIsZFree]
      have hback : fwdMapNode x G (2, (i, (fwdRemSet x G fi).card + fwdMCnt x G fi + k)) =
          (4, i, k) := by
        have hc1 : ¬ (fwdRemSet x G fi).card + fwdMCnt x G fi + k <
            (fwdRemSet x G fi).card := by omega
        have hc2 : ¬ (fwdRemSet x G fi).card + fwdMCnt x G fi + k <
            (fwdRemSet x G fi).card + fwdMCnt x G fi := by omega
        rw [fwdMapNode_two_z hi hc1 hc2]
        exact congrArg (fun z ↦ (4, (i, z))) (by dsimp only [fi]; omega)
      refine ⟨hmem2, hnotZ2, hback, ?_⟩
      simp only [tutteEdgeCost_eq]; simp
    · exact (hnotZ (Or.inr (Or.inr (by cases heq5; rfl)))).elim
  have hzFreeEven : Even zFreeFin.card := by
    let coreFin : Finset (Fin N) :=
      Finset.univ.filter fun u ↦ ¬ fwdIsZFree x G (nodes[u.1]'(hN ▸ u.2))
    have hcoreEven : Even coreFin.card := by
      let g : Fin N → Fin N := fun u ↦
        if hu : ¬ fwdIsZFree x G (nodes[u.1]'(hN ▸ u.2)) then
          idxOf (fwdMapNode x G (nodes[u.1]'(hN ▸ u.2)))
            (hmapCore _ (List.getElem_mem (hN ▸ u.2)) hu).1
        else u
      have hinvG : ∀ u ∈ coreFin, g u ∈ coreFin ∧ g (g u) = u ∧ g u ≠ u := by
        intro u hu
        have hnotZ : ¬ fwdIsZFree x G (nodes[u.1]'(hN ▸ u.2)) := (Finset.mem_filter.mp hu).2
        have hc := hmapCore _ (List.getElem_mem (hN ▸ u.2)) hnotZ
        have hgu : g u = idxOf (fwdMapNode x G (nodes[u.1]'(hN ▸ u.2))) hc.1 := by
          simp only [g, hnotZ, not_false_eq_true, ↓reduceDIte]
        have hnodeGu : nodes[(g u).1]'(hN ▸ (g u).2) = fwdMapNode x G (nodes[u.1]'(hN ▸ u.2)) := by
          rw [hgu]; exact hgetIdx _ hc.1
        refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnodeGu.symm ▸ hc.2.1⟩, ?_, ?_⟩
        · have hnotZ2 : ¬ fwdIsZFree x G (nodes[(g u).1]'(hN ▸ (g u).2)) := hnodeGu.symm ▸ hc.2.1
          have hgStep : ∀ v : Fin N, (hv : ¬ fwdIsZFree x G (nodes[v.1]'(hN ▸ v.2))) →
              g v = idxOf (fwdMapNode x G (nodes[v.1]'(hN ▸ v.2)))
                (hmapCore _ (List.getElem_mem (hN ▸ v.2)) hv).1 := fun v hv ↦ by
            simp only [g, hv, not_false_eq_true, ↓reduceDIte]
          rw [hgStep (g u) hnotZ2]
          apply Fin.ext
          change nodes.idxOf (fwdMapNode x G (nodes[(g u).1]'(hN ▸ (g u).2))) = u.1
          rw [hnodeGu, hc.2.2.1]
          exact congrArg Fin.val (hidxGet u)
        · intro heq
          have hself : fwdMapNode x G (nodes[u.1]'(hN ▸ u.2)) = nodes[u.1]'(hN ▸ u.2) := by
            rw [← hnodeGu, heq]
          have hsome := hc.2.2.2
          rw [hself, tutteEdgeCost_self] at hsome; cases hsome
      exact even_card_of_involution_ne coreFin g hinvG
    have hsumCard : zFreeFin.card + coreFin.card = N := by
      rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1)]
      have hun : zFreeFin ∪ coreFin = Finset.univ := by
        ext u; simp [zFreeFin, coreFin, em]
      rw [hun, Finset.card_univ, Fintype.card_fin]
    have hNeven : Even N := hN.symm ▸ even_length_tutteNodes x
    obtain ⟨k1, hk1⟩ := hNeven
    obtain ⟨k2, hk2⟩ := hcoreEven
    exact ⟨k1 - k2, by omega⟩
  let zIso : Fin zFreeFin.card ≃o {u // u ∈ zFreeFin} := zFreeFin.orderIsoOfFin rfl
  let pairIdx (i : Fin zFreeFin.card) : Fin zFreeFin.card :=
    if h : i.1 % 2 = 0 then ⟨i.1 + 1, by obtain ⟨m, hm⟩ := hzFreeEven; omega⟩
    else ⟨i.1 - 1, by omega⟩
  have hpairInv : Function.Involutive pairIdx := fun i ↦ by
    apply Fin.ext
    by_cases h1 : i.1 % 2 = 0
    · have hstep1 : (pairIdx i).1 = i.1 + 1 := by simp [pairIdx, h1]
      have h2 : ¬ (pairIdx i).1 % 2 = 0 := by omega
      have hstep2 : (pairIdx (pairIdx i)).1 = (pairIdx i).1 - 1 := by simp [pairIdx, h2]
      omega
    · have hstep1 : (pairIdx i).1 = i.1 - 1 := by simp [pairIdx, h1]
      have h2 : (pairIdx i).1 % 2 = 0 := by omega
      have hstep2 : (pairIdx (pairIdx i)).1 = (pairIdx i).1 + 1 := by simp [pairIdx, h2]
      omega
  have hpairNe : ∀ i : Fin zFreeFin.card, pairIdx i ≠ i := fun i h ↦ by
    have hv := congrArg Fin.val h
    dsimp only [pairIdx] at hv
    split_ifs at hv <;> dsimp only at hv <;> omega
  let f : Fin N → Fin N := fun u ↦
    if hu : u ∈ zFreeFin then (zIso (pairIdx (zIso.symm ⟨u, hu⟩))).1
    else idxOf (fwdMapNode x G (nodes[u.1]'(hN ▸ u.2)))
      (hmapCore _ (List.getElem_mem (hN ▸ u.2)) fun h ↦
        hu (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)).1
  have hfInv : Function.Involutive f := fun u ↦ by
    by_cases hu : u ∈ zFreeFin
    · have hfuMem : f u ∈ zFreeFin := by
        simp only [f, hu, ↓reduceDIte]; exact (zIso _).2
      have hfuEq : f u = (zIso (pairIdx (zIso.symm ⟨u, hu⟩))).1 := by
        simp only [f, hu, ↓reduceDIte]
      have h1 : f (f u) = (zIso (pairIdx (zIso.symm ⟨f u, hfuMem⟩))).1 := by
        simp only [f, hfuMem, ↓reduceDIte]
      rw [h1]
      have hsub : (⟨f u, hfuMem⟩ : {v // v ∈ zFreeFin}) = zIso (pairIdx (zIso.symm ⟨u, hu⟩)) :=
        Subtype.ext hfuEq
      rw [hsub, zIso.symm_apply_apply, hpairInv, zIso.apply_symm_apply]
    · have hnotZ : ¬ fwdIsZFree x G (nodes[u.1]'(hN ▸ u.2)) := fun h ↦
        hu (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      have hc := hmapCore _ (List.getElem_mem (hN ▸ u.2)) hnotZ
      have hfuEq : f u = idxOf (fwdMapNode x G (nodes[u.1]'(hN ▸ u.2))) hc.1 := by
        simp only [f, hu, ↓reduceDIte]
      have hnodeFu : nodes[(f u).1]'(hN ▸ (f u).2) = fwdMapNode x G (nodes[u.1]'(hN ▸ u.2)) := by
        rw [hfuEq]; exact hgetIdx _ hc.1
      have hfuNotZ : f u ∉ zFreeFin := fun h ↦ hc.2.1 (hnodeFu ▸ (Finset.mem_filter.mp h).2)
      have hff : f (f u) = idxOf (fwdMapNode x G (nodes[(f u).1]'(hN ▸ (f u).2)))
          (hmapCore _ (List.getElem_mem (hN ▸ (f u).2)) fun h ↦
            hfuNotZ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)).1 := by
        simp only [f, hfuNotZ, ↓reduceDIte]
      rw [hff]
      apply Fin.ext
      change nodes.idxOf (fwdMapNode x G (nodes[(f u).1]'(hN ▸ (f u).2))) = u.1
      rw [hnodeFu, hc.2.2.1]
      exact congrArg Fin.val (hidxGet u)
  have hfAdj : ∀ u : Fin N, (pmGraph (tutteGadgetInst x)).Adj u (f u) := fun u ↦ by
    rw [pmGraph_tutteGadgetInst_adj]
    by_cases hu : u ∈ zFreeFin
    · have hfuEq : f u = (zIso (pairIdx (zIso.symm ⟨u, hu⟩))).1 := by
        simp only [f, hu, ↓reduceDIte]
      have hfuMem : f u ∈ zFreeFin := hfuEq ▸ (zIso _).2
      have hneU : u ≠ f u := fun h ↦ by
        have hsub : (⟨u, hu⟩ : {v // v ∈ zFreeFin}) = zIso (pairIdx (zIso.symm ⟨u, hu⟩)) :=
          Subtype.ext (h.trans hfuEq)
        have h2 := congrArg zIso.symm hsub
        rw [zIso.symm_apply_apply] at h2
        exact hpairNe _ h2.symm
      have hneNode : nodes[u.1]'(hN ▸ u.2) ≠ nodes[(f u).1]'(hN ▸ (f u).2) := fun h ↦ by
        have hfin : (⟨u.1, hN ▸ u.2⟩ : Fin nodes.length) = ⟨(f u).1, hN ▸ (f u).2⟩ :=
          List.nodup_iff_injective_getElem.mp hnd h
        exact hneU (Fin.ext (Fin.mk.inj hfin))
      have hge1 : 3 ≤ (nodes[u.1]'(hN ▸ u.2)).1 := by
        rcases (Finset.mem_filter.mp hu).2 with ⟨h, _⟩ | ⟨h, _⟩ | h <;> omega
      have hge2 : 3 ≤ (nodes[(f u).1]'(hN ▸ (f u).2)).1 := by
        rcases (Finset.mem_filter.mp hfuMem).2 with ⟨h, _⟩ | ⟨h, _⟩ | h <;> omega
      rw [tutteEdgeCost_of_ge_three x hge1 hge2, ite_eq_left_of_eq_true _ _ (eq_true hneNode)]
      rfl
    · have hnotZ : ¬ fwdIsZFree x G (nodes[u.1]'(hN ▸ u.2)) := fun h ↦
        hu (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      have hc := hmapCore _ (List.getElem_mem (hN ▸ u.2)) hnotZ
      have hfuEq : f u = idxOf (fwdMapNode x G (nodes[u.1]'(hN ▸ u.2))) hc.1 := by
        simp only [f, hu, ↓reduceDIte]
      have hnodeFu : nodes[(f u).1]'(hN ▸ (f u).2) = fwdMapNode x G (nodes[u.1]'(hN ▸ u.2)) := by
        rw [hfuEq]; exact hgetIdx _ hc.1
      rw [hnodeFu]; exact hc.2.2.2
  have hcostBound :
      (∑ u : Fin N, pmEdgeWeight (tutteGadgetInst x) s(u, f u)) ≤
        2 * (tutteGadgetInst x).budget := by
    let DiffOrd : Finset (Fin x.numPlayers × Fin x.numPlayers) := Finset.univ.filter fun p ↦
      p.1 ≠ p.2 ∧ (x.initGraph.Adj p.1 p.2 ↔ ¬ G.Adj p.1 p.2)
    let Pdiff : Finset (Fin N) := Finset.univ.filter fun u ↦
      let a := nodes[u.1]'(hN ▸ u.2)
      a.1 = 0 ∧ ∃ (hi : a.2.1 < x.numPlayers) (hj : a.2.2 < x.numPlayers),
        (⟨a.2.1, hi⟩, ⟨a.2.2, hj⟩) ∈ DiffOrd
    let Xdiff : Finset (Fin N) := Pdiff.image f
    have hdisjPX : Disjoint Pdiff Xdiff := by
      rw [Finset.disjoint_left]
      intro u huP huX
      obtain ⟨v, hvP, rfl⟩ := Finset.mem_image.mp huX
      have hv0 := (Finset.mem_filter.mp hvP).2
      have hvNotZ : v ∉ zFreeFin := fun h ↦ by
        rcases (Finset.mem_filter.mp h).2 with ⟨h3, _⟩ | ⟨h4, _⟩ | h5 <;> omega
      have hnodeFv : nodes[(f v).1]'(hN ▸ (f v).2) = fwdMapNode x G (nodes[v.1]'(hN ▸ v.2)) := by
        simp only [f, hvNotZ, ↓reduceDIte]
        exact hgetIdx _ (hmapCore _ (List.getElem_mem (hN ▸ v.2)) fun h ↦
          hvNotZ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)).1
      obtain ⟨hvT0, hi, hj, hvDiff⟩ := hv0
      simp only [DiffOrd, Finset.mem_filter, Finset.mem_univ, true_and] at hvDiff
      have htag12 : (nodes[(f v).1]'(hN ▸ (f v).2)).1 = 1 ∨
          (nodes[(f v).1]'(hN ▸ (f v).2)).1 = 2 := by
        rw [hnodeFv]
        generalize nodes[v.1]'(hN ▸ v.2) = a at hvT0 hi hj hvDiff ⊢
        rcases a with ⟨tv, iv, jv⟩
        dsimp only at hvT0 hi hj hvDiff; subst hvT0
        by_cases hA : (⟨jv, hj⟩ : Fin x.numPlayers) ∈ fwdAddSet x G ⟨iv, hi⟩
        · rw [fwdMapNode_zero_add hi hj hA]; left; rfl
        · have hR : (⟨jv, hj⟩ : Fin x.numPlayers) ∈ fwdRemSet x G ⟨iv, hi⟩ := by
            simp only [fwdAddSet, fwdRemSet, Finset.mem_filter, Finset.mem_univ, true_and] at hA ⊢
            by_cases hI : x.initGraph.Adj ⟨iv, hi⟩ ⟨jv, hj⟩
            · exact ⟨hvDiff.2.mp hI, hI⟩
            · exact absurd (by by_contra hG; exact hI (hvDiff.2.mpr hG)) fun hG ↦ hA ⟨hG, hI⟩
          rw [fwdMapNode_zero_rem hi hj hA hR]; right; rfl
      have huT0 := (Finset.mem_filter.mp huP).2.1
      rcases htag12 with h | h <;> omega
    have hzeroOut : ∀ u : Fin N, u ∉ Pdiff ∪ Xdiff →
        pmEdgeWeight (tutteGadgetInst x) s(u, f u) = 0 := by
      intro u huNot
      rw [pmEdgeWeight_mk, costTableGet_tutteGadgetInst]
      by_cases huZ : u ∈ zFreeFin
      · have hfuEq : f u = (zIso (pairIdx (zIso.symm ⟨u, huZ⟩))).1 := by
          simp only [f, huZ, ↓reduceDIte]
        have hfuMem : f u ∈ zFreeFin := hfuEq ▸ (zIso _).2
        have hge1 : 3 ≤ (nodes[u.1]'(hN ▸ u.2)).1 := by
          rcases (Finset.mem_filter.mp huZ).2 with ⟨h, _⟩ | ⟨h, _⟩ | h <;> omega
        have hge2 : 3 ≤ (nodes[(f u).1]'(hN ▸ (f u).2)).1 := by
          rcases (Finset.mem_filter.mp hfuMem).2 with ⟨h, _⟩ | ⟨h, _⟩ | h <;> omega
        rw [tutteEdgeCost_of_ge_three x hge1 hge2]
        split_ifs <;> rfl
      · have hnotZ : ¬ fwdIsZFree x G (nodes[u.1]'(hN ▸ u.2)) := fun h ↦
          huZ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        have hc := hmapCore _ (List.getElem_mem (hN ▸ u.2)) hnotZ
        have hnodeFu : nodes[(f u).1]'(hN ▸ (f u).2) = fwdMapNode x G (nodes[u.1]'(hN ▸ u.2)) := by
          simp only [f, huZ, ↓reduceDIte]; exact hgetIdx _ hc.1
        rw [hnodeFu]
        have huNotP : u ∉ Pdiff := fun h ↦ huNot (Finset.mem_union_left _ h)
        have huNotX : u ∉ Xdiff := fun h ↦ huNot (Finset.mem_union_right _ h)
        have haMem : nodes[u.1]'(hN ▸ u.2) ∈ nodes := List.getElem_mem (hN ▸ u.2)
        rcases haEq : nodes[u.1]'(hN ▸ u.2) with ⟨ta, ia, ka⟩
        rw [haEq] at haMem hnotZ hnodeFu
        rcases (mem_tutteNodes_iff x (ta, ia, ka)).mp haMem with
          ⟨rfl, hi, hj, hneIJ⟩ | ⟨rfl, hi, hk⟩ | ⟨rfl, hi, hk⟩ | ⟨rfl, hi, hk⟩ | ⟨rfl, hi, hk⟩ |
          ⟨heq5, _⟩
        · have hnotDiff : (⟨ia, hi⟩, ⟨ka, hj⟩) ∉ DiffOrd := fun h ↦
            huNotP (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [haEq]; exact ⟨rfl, hi, hj, h⟩⟩)
          have hA : (⟨ka, hj⟩ : Fin x.numPlayers) ∉ fwdAddSet x G ⟨ia, hi⟩ := by
            simp only [fwdAddSet, DiffOrd, Finset.mem_filter, Finset.mem_univ,
              true_and] at hnotDiff ⊢
            rintro ⟨hG, hI⟩
            exact hnotDiff ⟨fun heq ↦ hneIJ (congrArg Fin.val heq),
              ⟨fun h ↦ absurd h hI, fun h ↦ absurd hG h⟩⟩
          have hR : (⟨ka, hj⟩ : Fin x.numPlayers) ∉ fwdRemSet x G ⟨ia, hi⟩ := by
            simp only [fwdRemSet, DiffOrd, Finset.mem_filter, Finset.mem_univ,
              true_and] at hnotDiff ⊢
            rintro ⟨hG, hI⟩
            exact hnotDiff ⟨fun heq ↦ hneIJ (congrArg Fin.val heq), ⟨fun _ ↦ hG, fun _ ↦ hI⟩⟩
          rw [fwdMapNode_zero_same hi hj hA hR]; simp only [tutteEdgeCost_eq]; simp [hneIJ]
        · dsimp only at hi hk
          have hnotA : ¬ ka < (fwdAddSet x G ⟨ia, hi⟩).card := by
            intro hkA
            have hfuP : f u ∈ Pdiff := by
              have hfjA := ((fwdAddIso x G ⟨ia, hi⟩) ⟨ka, hkA⟩).2
              have hfj' : G.Adj ⟨ia, hi⟩ ((fwdAddIso x G ⟨ia, hi⟩) ⟨ka, hkA⟩).1 ∧
                  ¬ x.initGraph.Adj ⟨ia, hi⟩ ((fwdAddIso x G ⟨ia, hi⟩) ⟨ka, hkA⟩).1 :=
                (Finset.mem_filter.mp hfjA).2
              rw [Finset.mem_filter]
              refine ⟨Finset.mem_univ _, ?_⟩
              dsimp only; rw [hnodeFu, fwdMapNode_one_add hi hkA]
              refine ⟨rfl, hi, ((fwdAddIso x G ⟨ia, hi⟩) ⟨ka, hkA⟩).1.2, ?_⟩
              simp only [DiffOrd, Finset.mem_filter, Finset.mem_univ, true_and]
              exact ⟨hfj'.1.ne, ⟨fun h ↦ absurd h hfj'.2, fun h ↦ absurd hfj'.1 h⟩⟩
            exact huNotX (Finset.mem_image.mpr ⟨f u, hfuP, hfInv u⟩)
          by_cases hkM : ka < (fwdAddSet x G ⟨ia, hi⟩).card + fwdMCnt x G ⟨ia, hi⟩
          · rw [fwdMapNode_one_mid hi hnotA hkM]; simp only [tutteEdgeCost_eq]; simp
          · rw [fwdMapNode_one_z hi hnotA hkM]; simp only [tutteEdgeCost_eq]; simp
        · dsimp only at hi hk
          have hnotR : ¬ ka < (fwdRemSet x G ⟨ia, hi⟩).card := by
            intro hkR
            have hfuP : f u ∈ Pdiff := by
              have hfjR := ((fwdRemIso x G ⟨ia, hi⟩) ⟨ka, hkR⟩).2
              have hfj' : ¬ G.Adj ⟨ia, hi⟩ ((fwdRemIso x G ⟨ia, hi⟩) ⟨ka, hkR⟩).1 ∧
                  x.initGraph.Adj ⟨ia, hi⟩ ((fwdRemIso x G ⟨ia, hi⟩) ⟨ka, hkR⟩).1 :=
                (Finset.mem_filter.mp hfjR).2
              rw [Finset.mem_filter]
              refine ⟨Finset.mem_univ _, ?_⟩
              dsimp only; rw [hnodeFu, fwdMapNode_two_rem hi hkR]
              refine ⟨rfl, hi, ((fwdRemIso x G ⟨ia, hi⟩) ⟨ka, hkR⟩).1.2, ?_⟩
              simp only [DiffOrd, Finset.mem_filter, Finset.mem_univ, true_and]
              exact ⟨hfj'.2.ne, ⟨fun _ ↦ hfj'.1, fun _ ↦ hfj'.2⟩⟩
            exact huNotX (Finset.mem_image.mpr ⟨f u, hfuP, hfInv u⟩)
          by_cases hkM : ka < (fwdRemSet x G ⟨ia, hi⟩).card + fwdMCnt x G ⟨ia, hi⟩
          · rw [fwdMapNode_two_mid hi hnotR hkM]; simp only [tutteEdgeCost_eq]; simp
          · rw [fwdMapNode_two_z hi hnotR hkM]; simp only [tutteEdgeCost_eq]; simp
        · dsimp only at hi hk
          have hkU : ka < fwdZPlusUsed x G ⟨ia, hi⟩ := by
            by_contra hge; exact hnotZ (Or.inl ⟨rfl, hi, by dsimp only; omega⟩)
          rw [fwdMapNode_three hi hkU]; simp only [tutteEdgeCost_eq]; simp
        · dsimp only at hi hk
          have hkU : ka < fwdZMinusUsed x G ⟨ia, hi⟩ := by
            by_contra hge; exact hnotZ (Or.inr (Or.inl ⟨rfl, hi, by dsimp only; omega⟩))
          rw [fwdMapNode_four hi hkU]; simp only [tutteEdgeCost_eq]; simp
        · exact (hnotZ (Or.inr (Or.inr (by cases heq5; rfl)))).elim
    have hsumSplit : (∑ u : Fin N, pmEdgeWeight (tutteGadgetInst x) s(u, f u)) =
        2 * ∑ u ∈ Pdiff, pmEdgeWeight (tutteGadgetInst x) s(u, f u) := by
      have hsub : (∑ u : Fin N, pmEdgeWeight (tutteGadgetInst x) s(u, f u)) =
          ∑ u ∈ Pdiff ∪ Xdiff, pmEdgeWeight (tutteGadgetInst x) s(u, f u) := by
        symm
        exact Finset.sum_subset (Finset.subset_univ _) fun u _ hu ↦ hzeroOut u hu
      rw [hsub, Finset.sum_union hdisjPX]
      have hXeq : (∑ u ∈ Xdiff, pmEdgeWeight (tutteGadgetInst x) s(u, f u)) =
          ∑ u ∈ Pdiff, pmEdgeWeight (tutteGadgetInst x) s(u, f u) := by
        rw [Finset.sum_image (fun a _ b _ h ↦ hfInv.injective h)]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        rw [hfInv u, Sym2.eq_swap]
      rw [hXeq]; ring
    have hPsum : (∑ u ∈ Pdiff, pmEdgeWeight (tutteGadgetInst x) s(u, f u)) =
        ∑ p ∈ DiffOrd, (costTableGet x.cost p.1.1 p.2.1).getD 0 := by
      by_cases hn0 : x.numPlayers = 0
      · have hPemp : Pdiff = ∅ := by
          ext u; simp only [Pdiff, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.notMem_empty, iff_false]
          rintro ⟨_, hi, _⟩; omega
        have hDemp : DiffOrd = ∅ := by
          ext p; simp only [Finset.notMem_empty, iff_false]; exact fun _ ↦ absurd p.1.2 (by omega)
        rw [hPemp, hDemp]; simp
      refine Finset.sum_nbij
        (fun u ↦
          let a := nodes[u.1]'(hN ▸ u.2)
          if h : a.2.1 < x.numPlayers ∧ a.2.2 < x.numPlayers then (⟨a.2.1, h.1⟩, ⟨a.2.2, h.2⟩)
          else (⟨0, by omega⟩, ⟨0, by omega⟩)) ?_ ?_ ?_ ?_
      · intro u hu
        obtain ⟨_, hi, hj, hmem⟩ := (Finset.mem_filter.mp hu).2
        simp [hi, hj, hmem]
      · intro u1 hu1 u2 hu2 heq
        obtain ⟨h01, hi1, hj1, _⟩ := (Finset.mem_filter.mp hu1).2
        obtain ⟨h02, hi2, hj2, _⟩ := (Finset.mem_filter.mp hu2).2
        simp only [hi1, hj1, hi2, hj2, and_self, ↓reduceDIte, Prod.mk.injEq, Fin.ext_iff] at heq
        have hnodeEq : nodes[u1.1]'(hN ▸ u1.2) = nodes[u2.1]'(hN ▸ u2.2) := by
          rcases h1 : nodes[u1.1]'(hN ▸ u1.2) with ⟨t1, i1, j1⟩
          rcases h2 : nodes[u2.1]'(hN ▸ u2.2) with ⟨t2, i2, j2⟩
          rw [h1] at h01 heq; rw [h2] at h02 heq
          dsimp only at h01 h02 heq
          rw [h01, h02, heq.1, heq.2]
        have hfin : (⟨u1.1, hN ▸ u1.2⟩ : Fin nodes.length) = ⟨u2.1, hN ▸ u2.2⟩ :=
          List.nodup_iff_injective_getElem.mp hnd hnodeEq
        exact Fin.ext (Fin.mk.inj hfin)
      · intro p hp
        have hp' : p ∈ DiffOrd := Finset.mem_coe.mp hp
        obtain ⟨hneP, hdiffP⟩ := (Finset.mem_filter.mp hp').2
        have hmemN : (0, (p.1.1, p.2.1)) ∈ nodes := (mem_tutteNodes_iff x _).mpr
          (Or.inl ⟨rfl, p.1.2, p.2.2, fun h ↦ hneP (Fin.ext h)⟩)
        refine ⟨idxOf _ hmemN, ?_, ?_⟩
        · rw [Finset.mem_coe, Finset.mem_filter]
          refine ⟨Finset.mem_univ _, ?_⟩
          dsimp only; rw [hgetIdx _ hmemN]
          exact ⟨rfl, p.1.2, p.2.2, hp'⟩
        · dsimp only
          simp only [hgetIdx _ hmemN, p.1.2, p.2.2, and_self, ↓reduceDIte]
      · intro u hu
        obtain ⟨h0, hi, hj, hmemD⟩ := (Finset.mem_filter.mp hu).2
        simp only [hi, hj, and_self, ↓reduceDIte]
        have huNotZ : u ∉ zFreeFin := fun h ↦ by
          rcases (Finset.mem_filter.mp h).2 with ⟨h3, _⟩ | ⟨h4, _⟩ | h5 <;> omega
        have hnodeFu : nodes[(f u).1]'(hN ▸ (f u).2) = fwdMapNode x G (nodes[u.1]'(hN ▸ u.2)) := by
          simp only [f, huNotZ, ↓reduceDIte]
          exact hgetIdx _ (hmapCore _ (List.getElem_mem (hN ▸ u.2)) fun h ↦
            huNotZ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)).1
        rw [pmEdgeWeight_mk, costTableGet_tutteGadgetInst, hnodeFu]
        obtain ⟨hneD, hdiffD⟩ := (Finset.mem_filter.mp hmemD).2
        generalize nodes[u.1]'(hN ▸ u.2) = a at h0 hi hj hdiffD hneD ⊢
        rcases a with ⟨tu, iu, ju⟩
        dsimp only at h0 hi hj hdiffD hneD ⊢; subst h0
        set fi : Fin x.numPlayers := ⟨iu, hi⟩
        set fj : Fin x.numPlayers := ⟨ju, hj⟩
        by_cases hA : fj ∈ fwdAddSet x G fi
        · rw [fwdMapNode_zero_add hi hj hA]
          have hA' : G.Adj fi fj ∧ ¬ x.initGraph.Adj fi fj := by simpa [fwdAddSet] using hA
          have hadjF : adjTableBool x.adj iu ju = false := by
            cases h : adjTableBool x.adj iu ju
            · rfl
            · exact (hA'.2 ((adjTableBool_eq_true_iff x.adj fi fj).mp h)).elim
          simp only [tutteEdgeCost_eq]; simp [hadjF]
        · have hR : fj ∈ fwdRemSet x G fi := by
            simp only [fwdAddSet, fwdRemSet, Finset.mem_filter, Finset.mem_univ, true_and] at hA ⊢
            by_cases hI : x.initGraph.Adj fi fj
            · exact ⟨hdiffD.mp hI, hI⟩
            · exact absurd (by by_contra hG; exact hI (hdiffD.mpr hG)) fun hG ↦ hA ⟨hG, hI⟩
          rw [fwdMapNode_zero_rem hi hj hA hR]
          have hR' : ¬ G.Adj fi fj ∧ x.initGraph.Adj fi fj := by simpa [fwdRemSet] using hR
          have hadjT : adjTableBool x.adj iu ju = true :=
            (adjTableBool_eq_true_iff x.adj fi fj).mpr hR'.2
          simp only [tutteEdgeCost_eq]; simp [hadjT]
    have hdiffLe : (∑ p ∈ DiffOrd, (costTableGet x.cost p.1.1 p.2.1).getD 0) ≤ 2 * x.budget := by
      have h2m := two_mul_modCost_eq_sum_ordered x.initGraph G x.edgeCost
      have hcast : ((∑ p ∈ DiffOrd, (costTableGet x.cost p.1.1 p.2.1).getD 0 : ℕ) : ENNReal) =
          ∑ p ∈ DiffOrd, x.edgeCost s(p.1, p.2) := by
        rw [Nat.cast_sum]
        refine Finset.sum_congr rfl fun p hp ↦ ?_
        obtain ⟨hneP, hdiffP⟩ := (Finset.mem_filter.mp hp).2
        have hs := hfinCost p.1 p.2 hneP hdiffP
        obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp hs
        rw [NDDSBase.edgeCost_mk, NDDSBase.edgeCostOpt_eq, hc]; simp
      have hleE : ((∑ p ∈ DiffOrd, (costTableGet x.cost p.1.1 p.2.1).getD 0 : ℕ) : ENNReal) ≤
          ((2 * x.budget : ℕ) : ENNReal) := by
        rw [hcast, ← h2m, Nat.cast_mul, Nat.cast_ofNat]
        exact mul_le_mul_of_nonneg_left hcost bot_le
      exact_mod_cast hleE
    have hbud : (tutteGadgetInst x).budget = 2 * x.budget := rfl
    rw [hsumSplit, hPsum, hbud]
    omega
  exact hasPerfectMatchingOfCostLe_of_involution (tutteGadgetInst x) f hfInv hfAdj hcostBound

end Papers.arxiv_2002_10627
