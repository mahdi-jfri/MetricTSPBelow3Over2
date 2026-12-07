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

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Fold
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.Perm.Basic
import Mathlib.Tactic.Linarith
import Papers.arxiv_2002_10627.Blossom.PolyTimeEnc

/-!
# Exact-Subset Reduction for `NDDS(sigmoid, = S)` (Section 4.2, Theorem 4.2)

Implements polynomial-time binary natural-number sorting (`sortNatList`), the node-by-node
minimum-cost outside-set elimination (`outsideMinCost`, `outsideValid`, `outsideCost`), the
induced `NDDS(sigmoid, all)` reduction (`nddsExactToAll`), and its exact correctness proof
(`nddsExactToAll_mem_iff`) for **Theorem 4.2 (`th:sigmoid-S-poly`)**.
-/

public section

namespace Papers.arxiv_2002_10627

open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

/-! ### Polynomial-Time Binary Natural-Number Sorting -/

/-- Insert `a` into a sorted list `acc` by partitioning elements `≤ a` and `> a`. -/
def insertSorted (acc : List ℕ) (a : ℕ) : List ℕ :=
  (acc.filter fun x ↦ decide (x ≤ a)) ++ a :: (acc.filter fun x ↦ decide (a < x))

/-- Sort a list of natural numbers in non-decreasing order by folding `insertSorted`. -/
def sortNatList (l : List ℕ) : List ℕ :=
  l.foldl insertSorted []

private theorem perm_filter_le_append_gt (acc : List ℕ) (a : ℕ) :
    ((acc.filter fun x ↦ decide (x ≤ a)) ++ (acc.filter fun x ↦ decide (a < x))).Perm acc := by
  induction acc with
  | nil => simp
  | cons b t ih =>
    by_cases h : b ≤ a
    · have hgt : ¬ a < b := by omega
      simp only [List.filter_cons, h, decide_true, hgt, decide_false, Bool.false_eq_true,
        ↓reduceIte, List.cons_append]
      exact ih.cons b
    · have hgt : a < b := by omega
      simp only [List.filter_cons, h, decide_false, hgt, decide_true, Bool.false_eq_true,
        ↓reduceIte]
      exact List.perm_middle.trans (ih.cons b)

private theorem insertSorted_perm (acc : List ℕ) (a : ℕ) :
    (insertSorted acc a).Perm (a :: acc) := by
  unfold insertSorted
  exact List.perm_middle.trans ((perm_filter_le_append_gt acc a).cons a)

private theorem insertSorted_pairwise {acc : List ℕ} (h : acc.Pairwise (· ≤ ·)) (a : ℕ) :
    (insertSorted acc a).Pairwise (· ≤ ·) := by
  unfold insertSorted
  rw [List.pairwise_append]
  refine ⟨h.filter _, List.pairwise_cons.mpr ⟨fun x hx ↦ ?_, h.filter _⟩, fun x hx y hy ↦ ?_⟩
  · have := (List.mem_filter.mp hx).2
    simp only [decide_eq_true_eq] at this
    omega
  · have hxle := (List.mem_filter.mp hx).2
    simp only [decide_eq_true_eq] at hxle
    rcases List.mem_cons.mp hy with rfl | hygt
    · exact hxle
    · have := (List.mem_filter.mp hygt).2
      simp only [decide_eq_true_eq] at this
      omega

private theorem foldl_insertSorted_perm (l acc : List ℕ) :
    (l.foldl insertSorted acc).Perm (l ++ acc) := by
  induction l generalizing acc with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldl_cons, List.cons_append]
    exact (ih (insertSorted acc a)).trans
      ((List.Perm.append_left t (insertSorted_perm acc a)).trans List.perm_middle)

private theorem foldl_insertSorted_pairwise (l : List ℕ) {acc : List ℕ}
    (h : acc.Pairwise (· ≤ ·)) : (l.foldl insertSorted acc).Pairwise (· ≤ ·) := by
  induction l generalizing acc with
  | nil => exact h
  | cons a t ih =>
    simp only [List.foldl_cons]
    exact ih (insertSorted_pairwise h a)

/-- `sortNatList l` is a permutation of `l`. -/
theorem sortNatList_perm (l : List ℕ) : (sortNatList l).Perm l := by
  simpa [sortNatList] using foldl_insertSorted_perm l []

/-- `sortNatList l` is sorted in non-decreasing order. -/
theorem sortNatList_pairwise (l : List ℕ) : (sortNatList l).Pairwise (· ≤ ·) :=
  foldl_insertSorted_pairwise l List.Pairwise.nil

private theorem length_encList_eq_of_perm {α : Type} (e : α ↪ List Bool) {l₁ l₂ : List α}
    (h : l₁.Perm l₂) : (encList e l₁).length = (encList e l₂).length := by
  induction h with
  | nil => rfl
  | cons a _ ih =>
    simp only [encList_cons, List.length_append]
    omega
  | swap a b l =>
    simp only [encList_cons, List.length_append]
    omega
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

/-- `sortNatList` is computable in polynomial time on binary-encoded natural-number lists. -/
theorem computableInPolyTime_sortNatList :
    ComputableInPolyTime sortNatList (encList encNat) (encList encNat) := by
  have hstep : ComputableInPolyTime (fun p : List ℕ × ℕ ↦ insertSorted p.1 p.2)
      (encPair (encList encNat) encNat) (encList encNat) := by
    unfold insertSorted
    have hle : ComputableInPolyTime
        (fun p : List ℕ × ℕ ↦ p.1.filter fun x ↦ decide (x ≤ p.2))
        (encPair (encList encNat) encNat) (encList encNat) :=
      cpt_filterWithInput' (fst (encList encNat) encNat)
        (binary_le.comp ((snd (encPair (encList encNat) encNat) encNat).prod
          ((snd (encList encNat) encNat).comp (fst (encPair (encList encNat) encNat) encNat))))
    have hgt : ComputableInPolyTime
        (fun p : List ℕ × ℕ ↦ p.1.filter fun x ↦ decide (p.2 < x))
        (encPair (encList encNat) encNat) (encList encNat) :=
      cpt_filterWithInput' (fst (encList encNat) encNat)
        (binary_lt.comp (((snd (encList encNat) encNat).comp
          (fst (encPair (encList encNat) encNat) encNat)).prod
          (snd (encPair (encList encNat) encNat) encNat)))
    exact (listAppend encNat).comp
      (hle.prod ((cons encNat).comp ((snd (encList encNat) encNat).prod hgt)))
  have h := foldl' (encA := encNat) (encL := encList encNat) (encB := encList encNat)
    (list := id) (step := insertSorted) id' (const []) hstep
    (B := fun l ↦ (encList encNat l).length) .self fun l i _ ↦ by
      have hperm : ((l.take i).foldl insertSorted []).Perm (l.take i) := by
        simpa using foldl_insertSorted_perm (l.take i) []
      exact (length_encList_eq_of_perm encNat hperm).le.trans (length_encList_take_le encNat l i)
  exact cpt_congr h fun _ ↦ rfl

/-! ### Minimum `k`-Subset Sum Optimality via `sortNatList` -/

private theorem sum_take_le_of_sorted_multiset_le :
    ∀ (s t : List ℕ), s.Pairwise (· ≤ ·) → t.Pairwise (· ≤ ·) →
      (t : Multiset ℕ) ≤ (s : Multiset ℕ) → (s.take t.length).sum ≤ t.sum
  | [], t, _, _, hle => by
    have hcard : t.length ≤ 0 := by
      have h := Multiset.card_le_card hle; simpa using h
    cases t with
    | nil => simp
    | cons _ _ => simp at hcard
  | a :: s', [], _, _, _ => by simp
  | a :: s', b :: t', hs, ht, hle => by
    obtain ⟨ha_le, hs'⟩ := List.pairwise_cons.mp hs
    obtain ⟨hb_le, ht'⟩ := List.pairwise_cons.mp ht
    have hb_mem : b ∈ a :: s' :=
      Multiset.mem_coe.mp (Multiset.mem_of_le hle (Multiset.mem_coe.mpr (List.mem_cons_self ..)))
    have ha_le_b : a ≤ b := by
      rcases List.mem_cons.mp hb_mem with rfl | hb'
      · exact le_rfl
      · exact ha_le b hb'
    by_cases hab : a = b
    · subst hab
      have hle' : (t' : Multiset ℕ) ≤ (s' : Multiset ℕ) := by
        have hcons : a ::ₘ (t' : Multiset ℕ) ≤ a ::ₘ (s' : Multiset ℕ) := by simpa using hle
        exact (Multiset.cons_le_cons_iff a).mp hcons
      have ih := sum_take_le_of_sorted_multiset_le s' t' hs' ht' hle'
      simp only [List.length_cons, List.take_succ_cons, List.sum_cons]
      omega
    · have ha_not_mem : a ∉ b :: t' := by
        intro hmem
        rcases List.mem_cons.mp hmem with rfl | hmem'
        · exact hab rfl
        · have := hb_le a hmem'; omega
      have hle' : ((b :: t' : List ℕ) : Multiset ℕ) ≤ (s' : Multiset ℕ) := by
        rw [Multiset.le_iff_count] at hle ⊢
        intro x
        have hx := hle x
        by_cases hxa : x = a
        · subst hxa
          have h0 : Multiset.count x ((b :: t' : List ℕ) : Multiset ℕ) = 0 :=
            Multiset.count_eq_zero.mpr (by simpa using ha_not_mem)
          omega
        · have hcnt : Multiset.count x ((a :: s' : List ℕ) : Multiset ℕ) =
              Multiset.count x (s' : Multiset ℕ) := by
            change Multiset.count x (a ::ₘ (s' : Multiset ℕ)) = _
            rw [Multiset.count_cons_of_ne hxa]
          rw [hcnt] at hx
          exact hx
      have ih := sum_take_le_of_sorted_multiset_le s' (b :: t') hs' ht hle'
      have hlen : (b :: t').length ≤ s'.length := by
        have hcard := Multiset.card_le_card hle'
        simpa using hcard
      have htake : (s'.take (t'.length + 1)).sum =
          (s'.take t'.length).sum + s'[t'.length]'(by simp at hlen; omega) := by
        rw [List.take_succ_eq_append_getElem (by simp at hlen; omega), List.sum_append,
          List.sum_singleton]
      have ha_le_el : a ≤ s'[t'.length]'(by simp at hlen; omega) :=
        ha_le _ (List.getElem_mem _)
      simp only [List.length_cons, List.take_succ_cons, List.sum_cons] at ih ⊢
      omega

private theorem sum_take_sortNatList_le {α : Type*} (A : Finset α)
    (f : α → ℕ) (L : List ℕ) (hperm : L.Perm (A.toList.map f))
    (T : Finset α) (hT : T ⊆ A) :
    ((sortNatList L).take T.card).sum ≤ ∑ j ∈ T, f j := by
  let s := sortNatList L
  let t := sortNatList (T.toList.map f)
  have hsPerm : s.Perm (A.toList.map f) := (sortNatList_perm L).trans hperm
  have htPerm : t.Perm (T.toList.map f) := sortNatList_perm _
  have htLen : t.length = T.card := by
    rw [htPerm.length_eq, List.length_map, Finset.length_toList]
  have hsubM : (t : Multiset ℕ) ≤ (s : Multiset ℕ) := by
    rw [show (t : Multiset ℕ) = (T.toList.map f : Multiset ℕ) from Multiset.coe_eq_coe.mpr htPerm]
    rw [show (s : Multiset ℕ) = (A.toList.map f : Multiset ℕ) from Multiset.coe_eq_coe.mpr hsPerm]
    have h1 : (T.toList.map f : Multiset ℕ) = T.val.map f := by
      rw [← Multiset.map_coe, Finset.coe_toList]
    have h2 : (A.toList.map f : Multiset ℕ) = A.val.map f := by
      rw [← Multiset.map_coe, Finset.coe_toList]
    rw [h1, h2]
    exact Multiset.map_le_map (Finset.val_le_iff.mpr hT)
  have hsumT : t.sum = ∑ j ∈ T, f j := by
    rw [htPerm.sum_eq]
    have h1 : (T.toList.map f).sum = (T.val.map f).sum := by
      rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]
    rw [h1, Finset.sum_eq_multiset_sum]
  rw [← htLen, ← hsumT]
  exact sum_take_le_of_sorted_multiset_le s t
    (sortNatList_pairwise L) (sortNatList_pairwise _) hsubM

private theorem exists_subset_sum_eq_take_of_perm {α : Type*} :
    ∀ (k : ℕ) (s : List ℕ) (A : Finset α) (f : α → ℕ),
      s.Perm (A.toList.map f) → k ≤ A.card →
      ∃ T ⊆ A, T.card = k ∧ ∑ j ∈ T, f j = (s.take k).sum
  | 0, _, _, _, _, _ => ⟨∅, Finset.empty_subset _, by simp, by simp⟩
  | k + 1, [], A, _, hperm, hk => by
    have : A.card = 0 := by
      have := hperm.length_eq; simp at this; omega
    omega
  | k + 1, a :: s', A, f, hperm, hk => by
    classical
    have ha_mem : a ∈ A.toList.map f := hperm.subset (List.mem_cons_self ..)
    obtain ⟨j₀, hj₀L, hfj₀⟩ := List.mem_map.mp ha_mem
    have hj₀ : j₀ ∈ A := Finset.mem_toList.mp hj₀L
    have hpermA : A.toList.Perm (j₀ :: (A.erase j₀).toList) := by
      rw [← Multiset.coe_eq_coe, Finset.coe_toList]
      change A.val = j₀ ::ₘ ((A.erase j₀).toList : Multiset α)
      rw [Finset.coe_toList]
      exact (Multiset.cons_erase hj₀).symm
    have hperm' : s'.Perm ((A.erase j₀).toList.map f) := by
      have h1 : (a :: s').Perm (a :: (A.erase j₀).toList.map f) := by
        refine hperm.trans ?_
        rw [← hfj₀]
        simpa [List.map_cons] using hpermA.map f
      exact (List.perm_cons a).mp h1
    have hk' : k ≤ (A.erase j₀).card := by
      rw [Finset.card_erase_of_mem hj₀]; omega
    obtain ⟨T', hT'sub, hT'card, hT'sum⟩ :=
      exists_subset_sum_eq_take_of_perm k s' (A.erase j₀) f hperm' hk'
    have hj₀_not : j₀ ∉ T' := fun h ↦ (Finset.mem_erase.mp (hT'sub h)).1 rfl
    refine ⟨insert j₀ T', Finset.insert_subset hj₀ (hT'sub.trans (Finset.erase_subset _ _)),
      by rw [Finset.card_insert_of_notMem hj₀_not, hT'card], ?_⟩
    rw [Finset.sum_insert hj₀_not, hfj₀, hT'sum, List.take_succ_cons, List.sum_cons]

private theorem exists_subset_sum_eq_take_sortNatList {α : Type*} (A : Finset α)
    (f : α → ℕ) (L : List ℕ) (hperm : L.Perm (A.toList.map f)) (k : ℕ) (hk : k ≤ A.card) :
    ∃ T ⊆ A, T.card = k ∧ ∑ j ∈ T, f j = ((sortNatList L).take k).sum :=
  exists_subset_sum_eq_take_of_perm k (sortNatList L) A f ((sortNatList_perm L).trans hperm) hk

/-! ### Section 4.2: Reduction Definitions for `NDDS(sigmoid, = S)` -/

/-- Minimum of two optional natural numbers (`none` represents `+∞`). -/
@[expose] def optMinNat (a b : Option ℕ) : Option ℕ :=
  match a, b with
  | none, b => b
  | some x, none => some x
  | some x, some y => some (min x y)

/-- List of player indices belonging to target subset `S`. -/
@[expose] def targetVerts (x : NDDSSubsetInstance) : List ℕ :=
  (List.range x.base.numPlayers).filter fun j ↦ x.target.getD j false

/-- Minimum cost to ensure non-target player `i ∉ S` does not invest when exactly `S` invests
(`none` if no finite-cost modification of edges between `i` and `S` suffices). -/
@[expose] def outsideMinCost (x : NDDSSubsetInstance) (i : ℕ) : Option ℕ :=
  let sList := targetVerts x
  let dS := sList.countP fun j ↦ adjTableBool x.base.adj i j
  if !(x.base.degSets.getD i []).getD dS false then some 0
  else
    let lo := degMin x.base i
    let hi := degMax x.base i
    let kPlus := hi + 1 - dS
    let addCosts := (sList.filter fun j ↦
      !adjTableBool x.base.adj i j && (costTableGet x.base.cost i j).isSome).map fun j ↦
      (costTableGet x.base.cost i j).getD 0
    let optA := if decide (kPlus ≤ addCosts.length) then
      some ((sortNatList addCosts).take kPlus).sum else none
    let kMinus := dS + 1 - lo
    let remCosts := (sList.filter fun j ↦
      adjTableBool x.base.adj i j && (costTableGet x.base.cost i j).isSome).map fun j ↦
      (costTableGet x.base.cost i j).getD 0
    let optB := if decide (1 ≤ lo) && decide (kMinus ≤ remCosts.length) then
      some ((sortNatList remCosts).take kMinus).sum else none
    optMinNat optA optB

/-- Whether every player `i ∉ S` can be prevented from investing at finite cost. -/
@[expose] def outsideValid (x : NDDSSubsetInstance) : Bool :=
  (List.range x.base.numPlayers).all fun i ↦ x.target.getD i false || (outsideMinCost x i).isSome

/-- Total minimum cost across all players `i ∉ S` to keep every `i ∉ S` from investing. -/
@[expose] def outsideCost (x : NDDSSubsetInstance) : ℕ :=
  ((List.range x.base.numPlayers).map fun i ↦
    if x.target.getD i false then 0 else (outsideMinCost x i).getD 0).sum

/-- Induced `NDDS(sigmoid, all)` instance on target subset `S` with residual budget `budget'`. -/
@[expose] def inducedTargetBase (x : NDDSSubsetInstance) (budget' : ℕ) : NDDSBase :=
  let sList := targetVerts x
  let m := sList.length
  let adj' := sList.map fun u ↦ sList.map fun v ↦ adjTableBool x.base.adj u v
  let cost' := sList.map fun u ↦ sList.map fun v ↦ costTableGet x.base.cost u v
  let degSets' := sList.map fun u ↦ (List.range m).map fun d ↦
    (x.base.degSets.getD u []).getD d false
  ⟨adj', cost', degSets', budget'⟩

/-- Polynomial-time many-one reduction from `NDDSSigmoidExact` to `NDDSSigmoidAll`
(Theorem 4.2, `th:sigmoid-S-poly`). -/
@[expose] def nddsExactToAll (x : NDDSSubsetInstance) : NDDSBase :=
  let cOut := outsideCost x
  if isSigmoidBool x.base && outsideValid x && decide (cOut ≤ x.base.budget) then
    inducedTargetBase x (x.base.budget - cOut)
  else ⟨[[false]], [[none]], [[false]], 0⟩

/-- Characterization of `targetVerts`. -/
theorem targetVerts_eq (x : NDDSSubsetInstance) :
    targetVerts x = (List.range x.base.numPlayers).filter fun j ↦ x.target.getD j false :=
  rfl

/-- Characterization of `outsideMinCost`. -/
theorem outsideMinCost_eq (x : NDDSSubsetInstance) (i : ℕ) :
    outsideMinCost x i =
      let sList := targetVerts x
      let dS := sList.countP fun j ↦ adjTableBool x.base.adj i j
      if !(x.base.degSets.getD i []).getD dS false then some 0
      else
        let lo := degMin x.base i
        let hi := degMax x.base i
        let kPlus := hi + 1 - dS
        let addCosts := (sList.filter fun j ↦
          !adjTableBool x.base.adj i j && (costTableGet x.base.cost i j).isSome).map fun j ↦
          (costTableGet x.base.cost i j).getD 0
        let optA := if decide (kPlus ≤ addCosts.length) then
          some ((sortNatList addCosts).take kPlus).sum else none
        let kMinus := dS + 1 - lo
        let remCosts := (sList.filter fun j ↦
          adjTableBool x.base.adj i j && (costTableGet x.base.cost i j).isSome).map fun j ↦
          (costTableGet x.base.cost i j).getD 0
        let optB := if decide (1 ≤ lo) && decide (kMinus ≤ remCosts.length) then
          some ((sortNatList remCosts).take kMinus).sum else none
        optMinNat optA optB :=
  rfl

/-- Characterization of `outsideValid`. -/
theorem outsideValid_eq (x : NDDSSubsetInstance) :
    outsideValid x =
      (List.range x.base.numPlayers).all fun i ↦
        x.target.getD i false || (outsideMinCost x i).isSome :=
  rfl

/-- Characterization of `outsideCost`. -/
theorem outsideCost_eq (x : NDDSSubsetInstance) :
    outsideCost x =
      ((List.range x.base.numPlayers).map fun i ↦
        if x.target.getD i false then 0 else (outsideMinCost x i).getD 0).sum :=
  rfl

/-- Characterization of `inducedTargetBase`. -/
theorem inducedTargetBase_eq (x : NDDSSubsetInstance) (budget' : ℕ) :
    inducedTargetBase x budget' =
      let sList := targetVerts x
      let m := sList.length
      let adj' := sList.map fun u ↦ sList.map fun v ↦ adjTableBool x.base.adj u v
      let cost' := sList.map fun u ↦ sList.map fun v ↦ costTableGet x.base.cost u v
      let degSets' := sList.map fun u ↦ (List.range m).map fun d ↦
        (x.base.degSets.getD u []).getD d false
      ⟨adj', cost', degSets', budget'⟩ :=
  rfl

/-- Characterization of `nddsExactToAll`. -/
theorem nddsExactToAll_eq (x : NDDSSubsetInstance) :
    nddsExactToAll x =
      let cOut := outsideCost x
      if isSigmoidBool x.base && outsideValid x && decide (cOut ≤ x.base.budget) then
        inducedTargetBase x (x.base.budget - cOut)
      else ⟨[[false]], [[none]], [[false]], 0⟩ :=
  rfl

/-! ### Correctness of `nddsExactToAll` (Theorem 4.2) -/

private theorem mem_targetVerts_iff (x : NDDSSubsetInstance) (j : ℕ) :
    j ∈ targetVerts x ↔ ∃ hj : j < x.base.numPlayers, (⟨j, hj⟩ : Fin x.base.numPlayers) ∈
      x.targetSet := by
  simp only [targetVerts, List.mem_filter, List.mem_range, NDDSSubsetInstance.mem_targetSet_iff]
  exact ⟨fun ⟨hj, ht⟩ ↦ ⟨hj, ht⟩, fun ⟨hj, ht⟩ ↦ ⟨hj, ht⟩⟩

private theorem nodup_targetVerts (x : NDDSSubsetInstance) : (targetVerts x).Nodup :=
  List.nodup_range.filter _

private theorem targetVerts_length_eq_card (x : NDDSSubsetInstance) :
    (targetVerts x).length = x.targetSet.card := by
  rw [← List.toFinset_card_of_nodup (nodup_targetVerts x)]
  refine Finset.card_bij (fun j hj ↦
      ⟨j, ((mem_targetVerts_iff x j).mp (List.mem_toFinset.mp hj)).1⟩) ?_ ?_ ?_
  · intro j hj; exact ((mem_targetVerts_iff x j).mp (List.mem_toFinset.mp hj)).2
  · intro a _ b _ h; exact congrArg Fin.val h
  · intro j hj
    exact ⟨j.1, List.mem_toFinset.mpr ((mem_targetVerts_iff x j.1).mpr ⟨j.2, hj⟩), Fin.ext rfl⟩

private def targetEmb (x : NDDSSubsetInstance) :
    Fin (targetVerts x).length ↪ Fin x.base.numPlayers :=
  ⟨fun idx ↦ ⟨(targetVerts x)[idx.1], ((mem_targetVerts_iff x _).mp (List.getElem_mem idx.2)).1⟩,
    fun a b h ↦ by
      have hv : (targetVerts x)[a.1] = (targetVerts x)[b.1] := congrArg Fin.val h
      exact (List.nodup_iff_injective_getElem.mp (nodup_targetVerts x)) hv⟩

private theorem targetEmb_mem (x : NDDSSubsetInstance) (idx : Fin (targetVerts x).length) :
    targetEmb x idx ∈ x.targetSet :=
  ((mem_targetVerts_iff x _).mp (List.getElem_mem idx.2)).2

private theorem exists_targetEmb_eq (x : NDDSSubsetInstance) {j : Fin x.base.numPlayers}
    (hj : j ∈ x.targetSet) : ∃ idx : Fin (targetVerts x).length, targetEmb x idx = j := by
  have hmem : j.1 ∈ targetVerts x := (mem_targetVerts_iff x j.1).mpr ⟨j.2, hj⟩
  refine ⟨⟨(targetVerts x).idxOf j.1, List.idxOf_lt_length_iff.mpr hmem⟩, ?_⟩
  apply Fin.ext; exact List.getElem_idxOf _

private theorem inducedTargetBase_numPlayers (x : NDDSSubsetInstance) (b : ℕ) :
    (inducedTargetBase x b).numPlayers = (targetVerts x).length := by
  simp [inducedTargetBase, NDDSBase.numPlayers_eq]

private theorem inducedTargetBase_isSigmoid (x : NDDSSubsetInstance) (b : ℕ)
    (hsig : x.base.IsSigmoid) : (inducedTargetBase x b).IsSigmoid := by
  rw [NDDSBase.isSigmoid_iff] at hsig ⊢
  intro idx
  have hlen' : (inducedTargetBase x b).numPlayers = (targetVerts x).length :=
    inducedTargetBase_numPlayers x b
  have hidxLt : idx.1 < (targetVerts x).length := hlen' ▸ idx.2
  let u : Fin x.base.numPlayers := targetEmb x ⟨idx.1, hidxLt⟩
  have hmemIff : ∀ d : ℕ, d ∈ (inducedTargetBase x b).degSet idx ↔
      d < (targetVerts x).length ∧ d ∈ x.base.degSet u := by
    intro d
    rw [NDDSBase.mem_degSet_iff, NDDSBase.mem_degSet_iff]
    constructor
    · rintro ⟨hd, hget⟩
      have hd' : d < (targetVerts x).length := hlen' ▸ hd
      dsimp only [inducedTargetBase] at hget
      rw [list_getD_map _ _ _ hidxLt, list_getD_range_map _ _ _ hd'] at hget
      have hlen : (targetVerts x).length ≤ x.base.numPlayers := by
        rw [targetVerts_length_eq_card]
        simpa using Finset.card_le_univ x.targetSet
      exact ⟨hd', hd'.trans_le hlen, hget⟩
    · rintro ⟨hd, _, hget⟩
      refine ⟨hlen'.symm ▸ hd, ?_⟩
      dsimp only [inducedTargetBase]
      rw [list_getD_map _ _ _ hidxLt, list_getD_range_map _ _ _ hd]
      exact hget
  rw [isInterval_iff]
  refine ⟨fun z hz ↦ hlen'.symm ▸ ((hmemIff z).mp hz).1, fun a c e hac hce ha he ↦ ?_⟩
  rw [hmemIff] at ha he ⊢
  exact ⟨hce.trans_lt he.1, (isInterval_iff.mp (hsig u)).2 a c e hac hce ha.2 he.2⟩

private theorem inducedTargetBase_initAdj_iff (x : NDDSSubsetInstance) (b : ℕ)
    (p q : Fin (inducedTargetBase x b).numPlayers) :
    (inducedTargetBase x b).initGraph.Adj p q ↔
      x.base.initGraph.Adj
        (targetEmb x ⟨p.1, by simpa [inducedTargetBase_numPlayers] using p.2⟩)
        (targetEmb x ⟨q.1, by simpa [inducedTargetBase_numPlayers] using q.2⟩) := by
  have hp : p.1 < (targetVerts x).length := by simpa [inducedTargetBase_numPlayers] using p.2
  have hq : q.1 < (targetVerts x).length := by simpa [inducedTargetBase_numPlayers] using q.2
  have hget1 : ((inducedTargetBase x b).adj.getD p.1 []).getD q.1 false =
      adjTableBool x.base.adj (targetVerts x)[p.1] (targetVerts x)[q.1] := by
    dsimp only [inducedTargetBase]
    rw [list_getD_map _ _ _ hp, list_getD_map _ _ _ hq]
  have hget2 : ((inducedTargetBase x b).adj.getD q.1 []).getD p.1 false =
      adjTableBool x.base.adj (targetVerts x)[q.1] (targetVerts x)[p.1] := by
    dsimp only [inducedTargetBase]
    rw [list_getD_map _ _ _ hq, list_getD_map _ _ _ hp]
  rw [adjTableGraph_adj_iff, hget1, hget2,
    adjTableBool_symm x.base.adj (targetVerts x)[p.1] (targetVerts x)[q.1], or_self]
  change (p ≠ q ∧ adjTableBool x.base.adj (targetEmb x ⟨p.1, hp⟩).1 (targetEmb x ⟨q.1, hq⟩).1 =
      true) ↔ x.base.initGraph.Adj (targetEmb x ⟨p.1, hp⟩) (targetEmb x ⟨q.1, hq⟩)
  rw [adjTableBool_eq_true_iff x.base.adj (targetEmb x ⟨p.1, hp⟩) (targetEmb x ⟨q.1, hq⟩)]
  exact ⟨fun ⟨_, h⟩ ↦ h,
    fun h ↦ ⟨fun hpq ↦ h.ne (by cases p; cases q; simp only [Fin.mk.injEq] at hpq; subst hpq; rfl),
      h⟩⟩

private theorem inducedTargetBase_edgeCost_eq (x : NDDSSubsetInstance) (b : ℕ)
    (p q : Fin (inducedTargetBase x b).numPlayers) :
    (inducedTargetBase x b).edgeCost s(p, q) =
      x.base.edgeCost s(targetEmb x ⟨p.1, by simpa [inducedTargetBase_numPlayers] using p.2⟩,
        targetEmb x ⟨q.1, by simpa [inducedTargetBase_numPlayers] using q.2⟩) := by
  have hp : p.1 < (targetVerts x).length := by simpa [inducedTargetBase_numPlayers] using p.2
  have hq : q.1 < (targetVerts x).length := by simpa [inducedTargetBase_numPlayers] using q.2
  simp only [NDDSBase.edgeCost_mk, NDDSBase.edgeCostOpt_eq]
  congr 1
  change costTableGet (inducedTargetBase x b).cost p.1 q.1 =
    costTableGet x.base.cost (targetVerts x)[p.1] (targetVerts x)[q.1]
  by_cases hle : p.1 ≤ q.1
  · rw [costTableGet_of_le _ hle]
    simp only [inducedTargetBase, list_getD_map _ _ _ hp, list_getD_map _ _ _ hq]
  · rw [costTableGet_of_gt _ (by omega)]
    simp only [inducedTargetBase, list_getD_map _ _ _ hq, list_getD_map _ _ _ hp, costTableGet_symm]

private theorem inducedTargetBase_mem_degSet_iff (x : NDDSSubsetInstance) (b : ℕ)
    (p : Fin (inducedTargetBase x b).numPlayers) {d : ℕ}
    (hd : d < (targetVerts x).length) :
    d ∈ (inducedTargetBase x b).degSet p ↔
      d ∈ x.base.degSet (targetEmb x ⟨p.1, by simpa [inducedTargetBase_numPlayers] using p.2⟩) := by
  have hlen' : (inducedTargetBase x b).numPlayers = (targetVerts x).length :=
    inducedTargetBase_numPlayers x b
  have hp : p.1 < (targetVerts x).length := hlen' ▸ p.2
  have hlen : (targetVerts x).length ≤ x.base.numPlayers := by
    rw [targetVerts_length_eq_card]
    simpa using Finset.card_le_univ x.targetSet
  rw [NDDSBase.mem_degSet_iff, NDDSBase.mem_degSet_iff]
  have hd' : d < (inducedTargetBase x b).numPlayers := hlen'.symm ▸ hd
  have hget : ((inducedTargetBase x b).degSets.getD p.1 []).getD d false =
      (x.base.degSets.getD (targetEmb x ⟨p.1, hp⟩).1 []).getD d false := by
    dsimp only [inducedTargetBase]
    rw [list_getD_map _ _ _ hp, list_getD_range_map _ _ _ hd]
    rfl
  rw [hget]
  simp only [hd', hd.trans_le hlen, true_and]

private theorem countP_targetVerts_adj (x : NDDSSubsetInstance) (i : Fin x.base.numPlayers) :
    ((targetVerts x).countP fun j ↦ adjTableBool x.base.adj i.1 j) =
      investingNeighbors x.base.initGraph x.targetSet i := by
  classical
  rw [investingNeighbors_eq_card_filter, List.countP_eq_length_filter]
  rw [← List.toFinset_card_of_nodup ((nodup_targetVerts x).filter _)]
  refine Finset.card_bij (fun j hj ↦
      ⟨j, ((mem_targetVerts_iff x j).mp (List.mem_filter.mp (List.mem_toFinset.mp hj)).1).1⟩)
    ?_ ?_ ?_
  · intro j hj
    obtain ⟨hmem, hadj⟩ := List.mem_filter.mp (List.mem_toFinset.mp hj)
    obtain ⟨hjLt, hjS⟩ := (mem_targetVerts_iff x j).mp hmem
    exact Finset.mem_filter.mpr ⟨hjS, (adjTableBool_eq_true_iff x.base.adj i ⟨j, hjLt⟩).mp hadj⟩
  · intro a _ b _ h; exact congrArg Fin.val h
  · intro j hj
    obtain ⟨hjS, hadj⟩ := Finset.mem_filter.mp hj
    refine ⟨j.1, List.mem_toFinset.mpr (List.mem_filter.mpr
      ⟨(mem_targetVerts_iff x j.1).mpr ⟨j.2, hjS⟩,
        (adjTableBool_eq_true_iff x.base.adj i j).mpr hadj⟩), Fin.ext rfl⟩

private noncomputable def starDiffCost (x : NDDSSubsetInstance)
    (G : SimpleGraph (Fin x.base.numPlayers)) (i : Fin x.base.numPlayers) : ENNReal := by
  classical
  exact ∑ j ∈ x.targetSet.filter (fun j ↦ x.base.initGraph.Adj i j ↔ ¬ G.Adj i j),
    x.base.edgeCost s(i, j)

private noncomputable def flippedTargetDeg (x : NDDSSubsetInstance) (i : Fin x.base.numPlayers)
    (T : Finset (Fin x.base.numPlayers)) : ℕ := by
  classical
  exact (x.targetSet.filter fun j ↦
    (x.base.initGraph.Adj i j ∧ j ∉ T) ∨ (¬ x.base.initGraph.Adj i j ∧ j ∈ T)).card

private theorem outsideMinCost_spec (x : NDDSSubsetInstance) (hsig : x.base.IsSigmoid)
    (i : Fin x.base.numPlayers) :
    (∀ (G : SimpleGraph (Fin x.base.numPlayers)) [DecidableRel G.Adj],
      investingNeighbors G x.targetSet i ∉ x.base.degSet i →
      starDiffCost x G i < ⊤ →
      ∃ c : ℕ, outsideMinCost x i.1 = some c ∧ (c : ENNReal) ≤ starDiffCost x G i) ∧
    (∀ c : ℕ, outsideMinCost x i.1 = some c →
      ∃ T ⊆ x.targetSet,
        (∀ j ∈ T, (x.base.edgeCostOpt i j).isSome = true) ∧
        (∑ j ∈ T, x.base.edgeCost s(i, j)) = (c : ENNReal) ∧
        flippedTargetDeg x i T ∉ x.base.degSet i) := by
  classical
  let sList := targetVerts x
  let dS := sList.countP fun j ↦ adjTableBool x.base.adj i.1 j
  have hdS_eq : dS = investingNeighbors x.base.initGraph x.targetSet i :=
    countP_targetVerts_adj x i
  have hdS_lt : dS < x.base.numPlayers := by
    rw [hdS_eq, investingNeighbors_eq_card_filter]
    have hsub : (x.targetSet.filter (x.base.initGraph.Adj i)) ⊆ Finset.univ.erase i := fun j hj ↦
      Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hj).2.ne.symm, Finset.mem_univ _⟩
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin] at hcard
    have hpos : 0 < x.base.numPlayers := Nat.zero_lt_of_lt i.2
    omega
  by_cases hmemD : (x.base.degSets.getD i.1 []).getD dS false = true
  · have hdS_mem : dS ∈ x.base.degSet i := (NDDSBase.mem_degSet_iff x.base i dS).mpr ⟨hdS_lt, hmemD⟩
    have hne : (x.base.degSet i).Nonempty := ⟨dS, hdS_mem⟩
    obtain ⟨hLR, hR, hiff⟩ :=
      degMin_degMax_spec x.base i ((NDDSBase.isSigmoid_iff x.base).mp hsig i) hne
    have hdS_bounds : degMin x.base i.1 ≤ dS ∧ dS ≤ degMax x.base i.1 := (hiff dS).mp hdS_mem
    let lo := degMin x.base i.1
    let hi := degMax x.base i.1
    let kPlus := hi + 1 - dS
    let kMinus := dS + 1 - lo
    let addA : Finset (Fin x.base.numPlayers) := x.targetSet.filter fun j ↦
      ¬ x.base.initGraph.Adj i j ∧ (x.base.edgeCostOpt i j).isSome = true
    let remA : Finset (Fin x.base.numPlayers) := x.targetSet.filter fun j ↦
      x.base.initGraph.Adj i j ∧ (x.base.edgeCostOpt i j).isSome = true
    let costFn : Fin x.base.numPlayers → ℕ := fun j ↦ (x.base.edgeCostOpt i j).getD 0
    let addList := (sList.filter fun j ↦
      !adjTableBool x.base.adj i.1 j && (costTableGet x.base.cost i.1 j).isSome).map fun j ↦
      (costTableGet x.base.cost i.1 j).getD 0
    let remList := (sList.filter fun j ↦
      adjTableBool x.base.adj i.1 j && (costTableGet x.base.cost i.1 j).isSome).map fun j ↦
      (costTableGet x.base.cost i.1 j).getD 0
    have haddPerm : addList.Perm (addA.toList.map costFn) := by
      let addIdx := sList.filter fun j ↦
        !adjTableBool x.base.adj i.1 j && (costTableGet x.base.cost i.1 j).isSome
      have hnd1 : addIdx.Nodup := (nodup_targetVerts x).filter _
      have hnd2 : (addA.toList.map Fin.val).Nodup :=
        (Finset.nodup_toList addA).map Fin.val_injective
      have hidxPerm : addIdx.Perm (addA.toList.map Fin.val) :=
        (List.perm_ext_iff_of_nodup hnd1 hnd2).mpr fun j ↦ by
          simp only [addIdx, sList, List.mem_filter, List.mem_map, Finset.mem_toList,
            Bool.and_eq_true, Bool.not_eq_true', mem_targetVerts_iff]
          constructor
          · rintro ⟨⟨hjLt, hjS⟩, hadjF, hcostS⟩
            refine ⟨⟨j, hjLt⟩, Finset.mem_filter.mpr ⟨hjS, fun hadj ↦ ?_,
              by rw [NDDSBase.edgeCostOpt_eq]; exact hcostS⟩, rfl⟩
            have := (adjTableBool_eq_true_iff x.base.adj i ⟨j, hjLt⟩).mpr hadj
            rw [hadjF] at this; cases this
          · rintro ⟨j', hj', rfl⟩
            obtain ⟨hjS, hnotAdj, hcostS⟩ := Finset.mem_filter.mp hj'
            rw [NDDSBase.edgeCostOpt_eq] at hcostS
            refine ⟨⟨j'.2, hjS⟩, ?_, hcostS⟩
            cases hb : adjTableBool x.base.adj i.1 j'.1
            · rfl
            · exact (hnotAdj ((adjTableBool_eq_true_iff x.base.adj i j').mp hb)).elim
      have hmap := hidxPerm.map fun j ↦ (costTableGet x.base.cost i.1 j).getD 0
      simpa [addList, addIdx, List.map_map, Function.comp_def, costFn, NDDSBase.edgeCostOpt_eq]
        using hmap
    have hremPerm : remList.Perm (remA.toList.map costFn) := by
      let remIdx := sList.filter fun j ↦
        adjTableBool x.base.adj i.1 j && (costTableGet x.base.cost i.1 j).isSome
      have hnd1 : remIdx.Nodup := (nodup_targetVerts x).filter _
      have hnd2 : (remA.toList.map Fin.val).Nodup :=
        (Finset.nodup_toList remA).map Fin.val_injective
      have hidxPerm : remIdx.Perm (remA.toList.map Fin.val) :=
        (List.perm_ext_iff_of_nodup hnd1 hnd2).mpr fun j ↦ by
          simp only [remIdx, sList, List.mem_filter, List.mem_map, Finset.mem_toList,
            Bool.and_eq_true, mem_targetVerts_iff]
          constructor
          · rintro ⟨⟨hjLt, hjS⟩, hadjT, hcostS⟩
            exact ⟨⟨j, hjLt⟩, Finset.mem_filter.mpr
              ⟨hjS, (adjTableBool_eq_true_iff x.base.adj i ⟨j, hjLt⟩).mp hadjT,
                by rw [NDDSBase.edgeCostOpt_eq]; exact hcostS⟩, rfl⟩
          · rintro ⟨j', hj', rfl⟩
            obtain ⟨hjS, hadj, hcostS⟩ := Finset.mem_filter.mp hj'
            rw [NDDSBase.edgeCostOpt_eq] at hcostS
            exact ⟨⟨j'.2, hjS⟩, (adjTableBool_eq_true_iff x.base.adj i j').mpr hadj, hcostS⟩
      have hmap := hidxPerm.map fun j ↦ (costTableGet x.base.cost i.1 j).getD 0
      simpa [remList, remIdx, List.map_map, Function.comp_def, costFn, NDDSBase.edgeCostOpt_eq]
        using hmap
    have haddLen : addList.length = addA.card := by
      rw [haddPerm.length_eq, List.length_map, Finset.length_toList]
    have hremLen : remList.length = remA.card := by
      rw [hremPerm.length_eq, List.length_map, Finset.length_toList]
    have houtEq : outsideMinCost x i.1 =
        optMinNat
          (if decide (kPlus ≤ addList.length) then some ((sortNatList addList).take kPlus).sum
            else none)
          (if decide (1 ≤ lo) && decide (kMinus ≤ remList.length) then
            some ((sortNatList remList).take kMinus).sum else none) := by
      unfold outsideMinCost
      dsimp only
      change (if !(x.base.degSets.getD i.1 []).getD dS false then some 0 else _) = _
      rw [hmemD]
      rfl
    constructor
    · intro G _ hdegNot hfin
      let diffS := x.targetSet.filter fun j ↦ x.base.initGraph.Adj i j ↔ ¬ G.Adj i j
      have hstarEq : starDiffCost x G i = ∑ j ∈ diffS, x.base.edgeCost s(i, j) := by
        unfold starDiffCost; congr 1; ext j; simp [diffS]
      rw [hstarEq] at hfin ⊢
      let addG := x.targetSet.filter fun j ↦ ¬ x.base.initGraph.Adj i j ∧ G.Adj i j
      let remG := x.targetSet.filter fun j ↦ x.base.initGraph.Adj i j ∧ ¬ G.Adj i j
      have hfinEach : ∀ j ∈ diffS, (x.base.edgeCostOpt i j).isSome = true := by
        intro j hj
        have hlt : x.base.edgeCost s(i, j) < ⊤ :=
          lt_of_le_of_lt (Finset.single_le_sum (f := fun k ↦ x.base.edgeCost s(i, k))
            (fun _ _ ↦ bot_le) hj) hfin
        rw [NDDSBase.edgeCost_mk] at hlt
        cases hc : x.base.edgeCostOpt i j with
        | none => rw [hc, optCostToENNReal_none] at hlt; exact (lt_irrefl _ hlt).elim
        | some _ => rfl
      have haddSub : addG ⊆ addA := fun j hj ↦ by
        obtain ⟨hjS, h1, h2⟩ := Finset.mem_filter.mp hj
        have hjD : j ∈ diffS := Finset.mem_filter.mpr ⟨hjS, by simp [h1, h2]⟩
        exact Finset.mem_filter.mpr ⟨hjS, h1, hfinEach j hjD⟩
      have hremSub : remG ⊆ remA := fun j hj ↦ by
        obtain ⟨hjS, h1, h2⟩ := Finset.mem_filter.mp hj
        have hjD : j ∈ diffS := Finset.mem_filter.mpr ⟨hjS, by simp [h1, h2]⟩
        exact Finset.mem_filter.mpr ⟨hjS, h1, hfinEach j hjD⟩
      have hdegRel : investingNeighbors G x.targetSet i + remG.card = dS + addG.card := by
        rw [hdS_eq, investingNeighbors_eq_card_filter, investingNeighbors_eq_card_filter]
        let E1 := x.targetSet.filter (x.base.initGraph.Adj i)
        let E2 := x.targetSet.filter (G.Adj i)
        have hA : addG = E2 \ E1 := by ext j; simp [addG, E1, E2]; tauto
        have hR' : remG = E1 \ E2 := by ext j; simp [remG, E1, E2]; tauto
        have h1 := Finset.card_sdiff_add_card_inter E2 E1
        have h2 := Finset.card_sdiff_add_card_inter E1 E2
        rw [Finset.inter_comm] at h2
        rw [hA, hR']
        change E2.card + (E1 \ E2).card = E1.card + (E2 \ E1).card
        omega
      have hnotRange : investingNeighbors G x.targetSet i < lo ∨
          hi < investingNeighbors G x.targetSet i := by
        have h := mt (hiff (investingNeighbors G x.targetSet i)).mpr hdegNot
        dsimp only [lo, hi]; omega
      have hsumNat : ∀ T ⊆ diffS,
          ((∑ j ∈ T, costFn j : ℕ) : ENNReal) ≤ ∑ j ∈ diffS, x.base.edgeCost s(i, j) := by
        intro T hT
        have hle : ∑ j ∈ T, x.base.edgeCost s(i, j) ≤ ∑ j ∈ diffS, x.base.edgeCost s(i, j) :=
          Finset.sum_le_sum_of_subset hT
        refine le_trans (le_of_eq ?_) hle
        rw [Nat.cast_sum]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp (hfinEach j (hT hj))
        simp [costFn, NDDSBase.edgeCost_mk, hc]
      rcases hnotRange with hltLo | hgtHi
      · have hloPos : 1 ≤ lo := by omega
        have hkLe : kMinus ≤ remG.card := by omega
        have hkLeA : kMinus ≤ remList.length := by
          rw [hremLen]; exact hkLe.trans (Finset.card_le_card hremSub)
        obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq hkLe
        have hminLe : ((sortNatList remList).take kMinus).sum ≤ ∑ j ∈ T, costFn j := by
          rw [← hTcard]
          exact sum_take_sortNatList_le remA costFn remList hremPerm T (hTsub.trans hremSub)
        have hTdiff : T ⊆ diffS := hTsub.trans fun j hj ↦ by
          obtain ⟨hjS, h1, h2⟩ := Finset.mem_filter.mp hj
          exact Finset.mem_filter.mpr ⟨hjS, by simp [h1, h2]⟩
        rw [houtEq]
        simp only [hloPos, hkLeA, decide_true, Bool.and_self, ↓reduceIte]
        by_cases hA : kPlus ≤ addList.length
        · simp only [hA, decide_true, ↓reduceIte, optMinNat]
          refine ⟨min ((sortNatList addList).take kPlus).sum
              ((sortNatList remList).take kMinus).sum, rfl, ?_⟩
          exact le_trans (Nat.cast_le.mpr (Nat.min_le_right _ _))
            ((Nat.cast_le.mpr hminLe).trans (hsumNat T hTdiff))
        · simp only [hA, decide_false, Bool.false_eq_true, ↓reduceIte, optMinNat]
          exact ⟨((sortNatList remList).take kMinus).sum, rfl,
            (Nat.cast_le.mpr hminLe).trans (hsumNat T hTdiff)⟩
      · have hkLe : kPlus ≤ addG.card := by omega
        have hkLeA : kPlus ≤ addList.length := by
          rw [haddLen]; exact hkLe.trans (Finset.card_le_card haddSub)
        obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq hkLe
        have hminLe : ((sortNatList addList).take kPlus).sum ≤ ∑ j ∈ T, costFn j := by
          rw [← hTcard]
          exact sum_take_sortNatList_le addA costFn addList haddPerm T (hTsub.trans haddSub)
        have hTdiff : T ⊆ diffS := hTsub.trans fun j hj ↦ by
          obtain ⟨hjS, h1, h2⟩ := Finset.mem_filter.mp hj
          exact Finset.mem_filter.mpr ⟨hjS, by simp [h1, h2]⟩
        rw [houtEq]
        simp only [hkLeA, decide_true, ↓reduceIte]
        by_cases hB : 1 ≤ lo ∧ kMinus ≤ remList.length
        · simp only [hB.1, hB.2, decide_true, Bool.and_self, ↓reduceIte, optMinNat]
          refine ⟨min ((sortNatList addList).take kPlus).sum
              ((sortNatList remList).take kMinus).sum, rfl, ?_⟩
          exact le_trans (Nat.cast_le.mpr (Nat.min_le_left _ _))
            ((Nat.cast_le.mpr hminLe).trans (hsumNat T hTdiff))
        · have hBf : (decide (1 ≤ lo) && decide (kMinus ≤ remList.length)) = false := by
            simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; tauto
          simp only [hBf, Bool.false_eq_true, ↓reduceIte, optMinNat]
          exact ⟨((sortNatList addList).take kPlus).sum, rfl,
            (Nat.cast_le.mpr hminLe).trans (hsumNat T hTdiff)⟩
    · intro c hc
      rw [houtEq] at hc
      have hbuildAdd : kPlus ≤ addList.length →
          c = ((sortNatList addList).take kPlus).sum →
          ∃ T ⊆ x.targetSet, (∀ j ∈ T, (x.base.edgeCostOpt i j).isSome = true) ∧
            (∑ j ∈ T, x.base.edgeCost s(i, j)) = (c : ENNReal) ∧
            flippedTargetDeg x i T ∉ x.base.degSet i := by
        intro hkLe hcEq
        obtain ⟨T, hTsub, hTcard, hTsum⟩ :=
          exists_subset_sum_eq_take_sortNatList addA costFn addList haddPerm kPlus (haddLen ▸ hkLe)
        refine ⟨T, hTsub.trans (Finset.filter_subset _ _),
          fun j hj ↦ (Finset.mem_filter.mp (hTsub hj)).2.2, ?_, ?_⟩
        · rw [hcEq, ← hTsum, Nat.cast_sum]
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp (Finset.mem_filter.mp (hTsub hj)).2.2
          simp [costFn, NDDSBase.edgeCost_mk, hw]
        · have hdisj : Disjoint (x.targetSet.filter (x.base.initGraph.Adj i)) T :=
            Finset.disjoint_left.mpr fun j h1 h2 ↦
              (Finset.mem_filter.mp (hTsub h2)).2.1 (Finset.mem_filter.mp h1).2
          have hft : flippedTargetDeg x i T =
              ((x.targetSet.filter (x.base.initGraph.Adj i)) ∪ T).card := by
            unfold flippedTargetDeg
            congr 1; ext j; simp only [Finset.mem_filter, Finset.mem_union]
            constructor
            · rintro ⟨hjS, ⟨ha, _⟩ | ⟨_, hjT⟩⟩
              · exact Or.inl ⟨hjS, ha⟩
              · exact Or.inr hjT
            · rintro (⟨hjS, ha⟩ | hjT)
              · exact ⟨hjS, Or.inl ⟨ha, fun h ↦ (Finset.mem_filter.mp (hTsub h)).2.1 ha⟩⟩
              · exact ⟨(Finset.mem_filter.mp (hTsub hjT)).1,
                  Or.inr ⟨(Finset.mem_filter.mp (hTsub hjT)).2.1, hjT⟩⟩
          rw [hft, Finset.card_union_of_disjoint hdisj, hTcard,
            ← investingNeighbors_eq_card_filter, ← hdS_eq, hiff]
          dsimp only [lo, hi, kPlus] at *; omega
      have hbuildRem : 1 ≤ lo → kMinus ≤ remList.length →
          c = ((sortNatList remList).take kMinus).sum →
          ∃ T ⊆ x.targetSet, (∀ j ∈ T, (x.base.edgeCostOpt i j).isSome = true) ∧
            (∑ j ∈ T, x.base.edgeCost s(i, j)) = (c : ENNReal) ∧
            flippedTargetDeg x i T ∉ x.base.degSet i := by
        intro hloPos hkLe hcEq
        obtain ⟨T, hTsub, hTcard, hTsum⟩ :=
          exists_subset_sum_eq_take_sortNatList remA costFn remList hremPerm kMinus (hremLen ▸ hkLe)
        refine ⟨T, hTsub.trans (Finset.filter_subset _ _),
          fun j hj ↦ (Finset.mem_filter.mp (hTsub hj)).2.2, ?_, ?_⟩
        · rw [hcEq, ← hTsum, Nat.cast_sum]
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp (Finset.mem_filter.mp (hTsub hj)).2.2
          simp [costFn, NDDSBase.edgeCost_mk, hw]
        · have hsubE : T ⊆ x.targetSet.filter (x.base.initGraph.Adj i) := fun j hj ↦
            Finset.mem_filter.mpr
              ⟨(Finset.mem_filter.mp (hTsub hj)).1, (Finset.mem_filter.mp (hTsub hj)).2.1⟩
          have hft : flippedTargetDeg x i T =
              ((x.targetSet.filter (x.base.initGraph.Adj i)) \ T).card := by
            unfold flippedTargetDeg
            congr 1; ext j; simp only [Finset.mem_filter, Finset.mem_sdiff]
            constructor
            · rintro ⟨hjS, ⟨ha, hjT⟩ | ⟨hna, hjT⟩⟩
              · exact ⟨⟨hjS, ha⟩, hjT⟩
              · exact (hna (Finset.mem_filter.mp (hTsub hjT)).2.1).elim
            · rintro ⟨⟨hjS, ha⟩, hjT⟩
              exact ⟨hjS, Or.inl ⟨ha, hjT⟩⟩
          rw [hft, Finset.card_sdiff_of_subset hsubE, hTcard,
            ← investingNeighbors_eq_card_filter, ← hdS_eq, hiff]
          dsimp only [lo, hi, kMinus] at *; omega
      by_cases hA : kPlus ≤ addList.length
      · by_cases hB : 1 ≤ lo ∧ kMinus ≤ remList.length
        · simp only [hA, hB.1, hB.2, decide_true, Bool.and_self, ↓reduceIte, optMinNat,
            Option.some.injEq] at hc
          by_cases hle : ((sortNatList addList).take kPlus).sum ≤
              ((sortNatList remList).take kMinus).sum
          · exact hbuildAdd hA (by rw [← hc, min_eq_left hle])
          · exact hbuildRem hB.1 hB.2 (by rw [← hc, min_eq_right (le_of_not_ge hle)])
        · have hBf : (decide (1 ≤ lo) && decide (kMinus ≤ remList.length)) = false := by
            simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; tauto
          simp only [hA, hBf, decide_true, Bool.false_eq_true, ↓reduceIte, optMinNat,
            Option.some.injEq] at hc
          exact hbuildAdd hA hc.symm
      · by_cases hB : 1 ≤ lo ∧ kMinus ≤ remList.length
        · simp only [hA, hB.1, hB.2, decide_false, decide_true, Bool.false_eq_true, Bool.and_self,
            ↓reduceIte, optMinNat, Option.some.injEq] at hc
          exact hbuildRem hB.1 hB.2 hc.symm
        · have hBf : (decide (1 ≤ lo) && decide (kMinus ≤ remList.length)) = false := by
            simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; tauto
          simp only [hA, hBf, decide_false, Bool.false_eq_true, ↓reduceIte, optMinNat] at hc
          cases hc
  · have hF : (x.base.degSets.getD i.1 []).getD dS false = false := by
      cases hv : (x.base.degSets.getD i.1 []).getD dS false
      · rfl
      · exact (hmemD hv).elim
    have hnotMem : dS ∉ x.base.degSet i := by
      rw [NDDSBase.mem_degSet_iff]
      intro h; rw [hF] at h; cases h.2
    have hout0 : outsideMinCost x i.1 = some 0 := by
      unfold outsideMinCost; dsimp only
      change (if !(x.base.degSets.getD i.1 []).getD dS false then some 0 else _) = some 0
      rw [hF]; rfl
    refine ⟨fun G _ _ _ ↦ ⟨0, hout0, by simp⟩, fun c hc ↦ ?_⟩
    rw [hout0, Option.some.injEq] at hc
    subst hc
    refine ⟨∅, Finset.empty_subset _, by simp, by simp, ?_⟩
    have hft : flippedTargetDeg x i ∅ = (x.targetSet.filter (x.base.initGraph.Adj i)).card := by
      unfold flippedTargetDeg; congr 1; ext j; simp
    rw [hft, ← investingNeighbors_eq_card_filter, ← hdS_eq]
    exact hnotMem

private theorem list_sum_map_range_eq_fin (n : ℕ) (f : ℕ → ℕ) :
    ((List.range n).map f).sum = ∑ i : Fin n, f i.1 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton,
      List.sum_singleton, ih, Fin.sum_univ_castSucc]
    rfl

private theorem outsideCost_eq_sum (x : NDDSSubsetInstance) :
    outsideCost x = ∑ i ∈ (Finset.univ : Finset (Fin x.base.numPlayers)).filter (· ∉ x.targetSet),
      (outsideMinCost x i.1).getD 0 := by
  classical
  unfold outsideCost
  rw [list_sum_map_range_eq_fin, Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hi : i ∈ x.targetSet
  · have ht := (NDDSSubsetInstance.mem_targetSet_iff x i).mp hi
    simp only [hi, ht, ↓reduceIte, not_true_eq_false]
  · have hf : x.target.getD i.1 false = false := by
      cases hv : x.target.getD i.1 false
      · rfl
      · exact (hi ((NDDSSubsetInstance.mem_targetSet_iff x i).mpr hv)).elim
    simp only [hi, hf, Bool.false_eq_true, ↓reduceIte, not_false_eq_true]

/-- Exact correctness of `nddsExactToAll` (Theorem 4.2, `th:sigmoid-S-poly`). -/
theorem nddsExactToAll_mem_iff (x : NDDSSubsetInstance) :
    x ∈ NDDSSigmoidExact ↔ nddsExactToAll x ∈ NDDSSigmoidAll := by
  classical
  rw [mem_NDDSSigmoidExact_iff, mem_NDDSSigmoidAll_iff]
  unfold nddsExactToAll
  have hnoFallback : ¬ (NDDSBase.mk [[false]] [[none]] [[false]] 0).HasSolution psneAll := by
    rw [NDDSBase.hasSolution_iff, hasNDDSDesign_psneAll_iff]
    rintro ⟨G, _, hdeg⟩
    have h0 := hdeg ⟨0, by simp [NDDSBase.numPlayers_eq]⟩
    rw [NDDSBase.mem_degSet_iff] at h0
    have hlt : G.degree ⟨0, by simp [NDDSBase.numPlayers_eq]⟩ < 1 := h0.1
    have hval := h0.2
    have hdeg0 : G.degree ⟨0, by simp [NDDSBase.numPlayers_eq]⟩ = 0 := by omega
    rw [hdeg0] at hval; simp at hval
  have hvalidIff : outsideValid x = true ↔
      ∀ i : Fin x.base.numPlayers, i ∉ x.targetSet → (outsideMinCost x i.1).isSome = true := by
    simp only [outsideValid, List.all_eq_true, List.mem_range, Bool.or_eq_true]
    constructor
    · intro h i hi
      rcases h i.1 i.2 with ht | hs
      · exact (hi ((NDDSSubsetInstance.mem_targetSet_iff x i).mpr ht)).elim
      · exact hs
    · intro h i hi
      by_cases hmem : (⟨i, hi⟩ : Fin x.base.numPlayers) ∈ x.targetSet
      · exact Or.inl ((NDDSSubsetInstance.mem_targetSet_iff x ⟨i, hi⟩).mp hmem)
      · exact Or.inr (h ⟨i, hi⟩ hmem)
  let emb : Fin (targetVerts x).length ↪ Fin x.base.numPlayers := targetEmb x
  let S := x.targetSet
  let Sc := (Finset.univ : Finset (Fin x.base.numPlayers)).filter (· ∉ S)
  by_cases hcond : (isSigmoidBool x.base && outsideValid x &&
      decide (outsideCost x ≤ x.base.budget)) = true
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hcond)]
    simp only [Bool.and_eq_true, isSigmoidBool_eq_true_iff, hvalidIff, decide_eq_true_eq] at hcond
    obtain ⟨⟨hsig, hvalid⟩, hbudLe⟩ := hcond
    let base' := inducedTargetBase x (x.base.budget - outsideCost x)
    have hsig' : base'.IsSigmoid :=
      inducedTargetBase_isSigmoid x (x.base.budget - outsideCost x) hsig
    change (x.base.IsSigmoid ∧ x.base.HasSolution (psneExact x.targetSet)) ↔
      (base'.IsSigmoid ∧ base'.HasSolution psneAll)
    simp only [hsig, hsig', true_and, NDDSBase.hasSolution_iff, hasNDDSDesign_iff,
      mem_psneExact_iff]
    rw [← hasNDDSDesign_iff, hasNDDSDesign_psneAll_iff]
    have hlen' : base'.numPlayers = (targetVerts x).length :=
      inducedTargetBase_numPlayers x (x.base.budget - outsideCost x)
    let emb' : Fin base'.numPlayers ↪ Fin x.base.numPlayers :=
      ⟨fun p ↦ emb ⟨p.1, hlen' ▸ p.2⟩, fun a b h ↦ by
        have := emb.injective h; exact Fin.ext (Fin.mk.inj this)⟩
    let mapS2 : Sym2 (Fin base'.numPlayers) ↪ Sym2 (Fin x.base.numPlayers) :=
      ⟨Sym2.map emb', Sym2.map.injective emb'.injective⟩
    have hemb'_mem : ∀ p, emb' p ∈ S := fun p ↦ targetEmb_mem x ⟨p.1, hlen' ▸ p.2⟩
    constructor
    · rintro ⟨G, hcostG, I, rfl, hpsne⟩
      have hpsne' := (isDegreeSetEquilibrium_iff G x.base.degSet x.targetSet).mp hpsne
      let H : SimpleGraph (Fin base'.numPlayers) := G.comap emb'
      let Ein : Finset (Sym2 (Fin x.base.numPlayers)) :=
        (symmDiff base'.initGraph.edgeFinset H.edgeFinset).map mapS2
      let Estar (i : Fin x.base.numPlayers) : Finset (Sym2 (Fin x.base.numPlayers)) :=
        (S.filter fun j ↦ x.base.initGraph.Adj i j ↔ ¬ G.Adj i j).image fun j ↦ s(i, j)
      have hEin_sub : Ein ⊆ symmDiff x.base.initGraph.edgeFinset G.edgeFinset := by
        intro e he
        obtain ⟨e0, he0, rfl⟩ := Finset.mem_map.mp he
        induction e0 using Sym2.ind with
        | _ p q =>
          change s(emb' p, emb' q) ∈ symmDiff x.base.initGraph.edgeFinset G.edgeFinset
          rw [Finset.mem_symmDiff] at he0 ⊢
          simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, H, SimpleGraph.comap_adj,
            base', inducedTargetBase_initAdj_iff] at he0 ⊢
          exact he0
      have hEstar_sub : ∀ i ∈ Sc, Estar i ⊆ symmDiff x.base.initGraph.edgeFinset G.edgeFinset := by
        intro i _ e he
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp he
        obtain ⟨_, hdiff⟩ := Finset.mem_filter.mp hj
        rw [Finset.mem_symmDiff]
        simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
        by_cases ha : x.base.initGraph.Adj i j
        · exact Or.inl ⟨ha, hdiff.mp ha⟩
        · exact Or.inr ⟨not_not.mp fun hnot ↦ ha (hdiff.mpr hnot), ha⟩
      have hdisj_in_star : ∀ i ∈ Sc, Disjoint Ein (Estar i) := by
        intro i hi
        have hiNot : i ∉ S := (Finset.mem_filter.mp hi).2
        rw [Finset.disjoint_left]
        intro e he1 he2
        obtain ⟨e0, _, rfl⟩ := Finset.mem_map.mp he1
        obtain ⟨j, _, heq⟩ := Finset.mem_image.mp he2
        induction e0 using Sym2.ind with
        | _ p q =>
          change s(i, j) = s(emb' p, emb' q) at heq
          rw [Sym2.eq_iff] at heq
          rcases heq with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact hiNot (h1 ▸ hemb'_mem p)
          · exact hiNot (h1 ▸ hemb'_mem q)
      have hdisj_stars : (Sc : Set (Fin x.base.numPlayers)).PairwiseDisjoint Estar := by
        intro i1 hi1 i2 _ hne
        have h1Not : i1 ∉ S := (Finset.mem_filter.mp hi1).2
        change Disjoint (Estar i1) (Estar i2)
        rw [Finset.disjoint_left]
        intro e he1 he2
        obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp he1
        obtain ⟨j2, hj2, heq⟩ := Finset.mem_image.mp he2
        have hj2S : j2 ∈ S := (Finset.mem_filter.mp hj2).1
        rw [Sym2.eq_iff] at heq
        rcases heq with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact hne h1.symm
        · exact h1Not (h2 ▸ hj2S)
      have hcostIn : modCost base'.initGraph H base'.edgeCost = ∑ e ∈ Ein, x.base.edgeCost e := by
        rw [modCost_eq_sum_symmDiff, Finset.sum_map]
        refine Finset.sum_congr rfl fun e _ ↦ ?_
        induction e using Sym2.ind with
        | _ p q =>
          change base'.edgeCost s(p, q) = x.base.edgeCost s(emb' p, emb' q)
          exact inducedTargetBase_edgeCost_eq x (x.base.budget - outsideCost x) p q
      have hcostStar : ∀ i ∈ Sc, (∑ e ∈ Estar i, x.base.edgeCost e) = starDiffCost x G i := by
        intro i hi
        have hiNot : i ∉ S := (Finset.mem_filter.mp hi).2
        unfold starDiffCost
        exact Finset.sum_image (fun j1 _ j2 hj2 heq ↦ by
          rw [Sym2.eq_iff] at heq
          rcases heq with ⟨_, h⟩ | ⟨h, _⟩
          · exact h
          · exact (hiNot (h ▸ (Finset.mem_filter.mp hj2).1)).elim)
      have hunionSub : Ein ∪ Sc.biUnion Estar ⊆
          symmDiff x.base.initGraph.edgeFinset G.edgeFinset :=
        Finset.union_subset hEin_sub (Finset.biUnion_subset.mpr hEstar_sub)
      have htotGe : modCost base'.initGraph H base'.edgeCost +
          ∑ i ∈ Sc, starDiffCost x G i ≤ modCost x.base.initGraph G x.base.edgeCost := by
        rw [modCost_eq_sum_symmDiff x.base.initGraph G x.base.edgeCost]
        refine le_trans (le_of_eq ?_) (Finset.sum_le_sum_of_subset hunionSub)
        rw [Finset.sum_union ((Finset.disjoint_biUnion_right Ein Sc Estar).mpr hdisj_in_star),
          Finset.sum_biUnion hdisj_stars, ← hcostIn]
        congr 1
        exact Finset.sum_congr rfl fun i hi ↦ (hcostStar i hi).symm
      have hcOutLe : (outsideCost x : ENNReal) ≤ ∑ i ∈ Sc, starDiffCost x G i := by
        rw [outsideCost_eq_sum, Nat.cast_sum]
        refine Finset.sum_le_sum fun i hi ↦ ?_
        have hiNot : i ∉ S := (Finset.mem_filter.mp hi).2
        have hdegNot : investingNeighbors G S i ∉ x.base.degSet i := hpsne'.2 i hiNot
        have hfinI : starDiffCost x G i < ⊤ := by
          have h1 : starDiffCost x G i ≤ (x.base.budget : ENNReal) :=
            le_trans (Finset.single_le_sum (fun _ _ ↦ bot_le) hi)
              (le_trans (le_add_self : _ ≤ modCost base'.initGraph H base'.edgeCost + _)
                (htotGe.trans hcostG))
          exact lt_of_le_of_lt h1 (ENNReal.natCast_lt_top x.base.budget)
        obtain ⟨ci, hciEq, hciLe⟩ := (outsideMinCost_spec x hsig i).1 G hdegNot hfinI
        rw [hciEq]; simpa using hciLe
      have hHcost : modCost base'.initGraph H base'.edgeCost ≤
          ((x.base.budget - outsideCost x : ℕ) : ENNReal) := by
        have hsumLe : modCost base'.initGraph H base'.edgeCost + (outsideCost x : ENNReal) ≤
            (x.base.budget : ENNReal) :=
          (add_le_add le_rfl hcOutLe).trans (htotGe.trans hcostG)
        have haddEq : ((x.base.budget - outsideCost x : ℕ) : ENNReal) +
            (outsideCost x : ENNReal) = (x.base.budget : ENNReal) := by
          rw [← Nat.cast_add, Nat.sub_add_cancel hbudLe]
        rw [← haddEq] at hsumLe
        exact (ENNReal.add_le_add_iff_right (ENNReal.natCast_ne_top (outsideCost x))).mp hsumLe
      refine ⟨H, hHcost, fun p ↦ ?_⟩
      have hdegEq : H.degree p = investingNeighbors G S (emb' p) := by
        rw [investingNeighbors_eq_card_filter, SimpleGraph.degree, SimpleGraph.neighborFinset]
        refine Finset.card_bij (fun q _ ↦ emb' q) ?_ ?_ ?_
        · intro q hq
          rw [Set.mem_toFinset, SimpleGraph.mem_neighborSet] at hq
          exact Finset.mem_filter.mpr ⟨hemb'_mem q, hq⟩
        · intro a _ b _ h; exact emb'.injective h
        · intro j hj
          obtain ⟨hjS, hadj⟩ := Finset.mem_filter.mp hj
          obtain ⟨idx, rfl⟩ := exists_targetEmb_eq x hjS
          refine ⟨⟨idx.1, hlen'.symm ▸ idx.2⟩, ?_, rfl⟩
          rw [Set.mem_toFinset, SimpleGraph.mem_neighborSet]
          exact hadj
      have hltDeg : H.degree p < (targetVerts x).length := by
        rw [← hlen']; simpa using H.degree_lt_card_verts p
      have hmemP : H.degree p ∈ base'.degSet p :=
        (inducedTargetBase_mem_degSet_iff x (x.base.budget - outsideCost x) p hltDeg).mpr
          (hdegEq.symm ▸ hpsne'.1 (emb' p) (hemb'_mem p))
      convert hmemP using 2
    · rintro ⟨H, hHcost, hHdeg⟩
      have hTexists : ∀ i ∈ Sc, ∃ T ⊆ S,
          (∀ j ∈ T, (x.base.edgeCostOpt i j).isSome = true) ∧
          (∑ j ∈ T, x.base.edgeCost s(i, j)) = ((outsideMinCost x i.1).getD 0 : ENNReal) ∧
          flippedTargetDeg x i T ∉ x.base.degSet i := by
        intro i hi
        have hiNot : i ∉ S := (Finset.mem_filter.mp hi).2
        obtain ⟨ci, hci⟩ := Option.isSome_iff_exists.mp (hvalid i hiNot)
        simpa [hci] using (outsideMinCost_spec x hsig i).2 ci hci
      choose Tfn hTsub _ hTsum hTdeg using hTexists
      let G : SimpleGraph (Fin x.base.numPlayers) :=
        { Adj := fun u v ↦
            if hu : u ∈ S then
              if hv : v ∈ S then
                ∃ (p q : Fin base'.numPlayers), emb' p = u ∧ emb' q = v ∧ H.Adj p q
              else
                (x.base.initGraph.Adj v u ∧
                  u ∉ Tfn v (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩)) ∨
                (¬ x.base.initGraph.Adj v u ∧
                  u ∈ Tfn v (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩))
            else
              if hv : v ∈ S then
                (x.base.initGraph.Adj u v ∧
                  v ∉ Tfn u (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩)) ∨
                (¬ x.base.initGraph.Adj u v ∧
                  v ∈ Tfn u (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩))
              else x.base.initGraph.Adj u v
          symm := ⟨fun u v huv ↦ by
            by_cases hu : u ∈ S <;> by_cases hv : v ∈ S
            · simp only [hu, hv, ↓reduceDIte] at huv ⊢
              obtain ⟨p, q, rfl, rfl, h⟩ := huv
              exact ⟨q, p, rfl, rfl, h.symm⟩
            · simp only [hu, hv, ↓reduceDIte] at huv ⊢; exact huv
            · simp only [hu, hv, ↓reduceDIte] at huv ⊢; exact huv
            · simp only [hu, hv, ↓reduceDIte] at huv ⊢; exact huv.symm⟩
          loopless := ⟨fun u huu ↦ by
            by_cases hu : u ∈ S
            · simp only [hu, ↓reduceDIte] at huu
              obtain ⟨p, q, hp, hq, h⟩ := huu
              have : p = q := emb'.injective (hp.trans hq.symm)
              subst this; exact H.loopless.irrefl p h
            · simp only [hu, ↓reduceDIte] at huu
              exact x.base.initGraph.loopless.irrefl u huu⟩ }
      have hG_in : ∀ p q : Fin base'.numPlayers, G.Adj (emb' p) (emb' q) ↔ H.Adj p q := by
        intro p q
        simp only [G, hemb'_mem p, hemb'_mem q, ↓reduceDIte]
        exact ⟨fun ⟨p', q', hp, hq, h⟩ ↦ by
            rw [← emb'.injective hp, ← emb'.injective hq]; exact h,
          fun h ↦ ⟨p, q, rfl, rfl, h⟩⟩
      let Ein : Finset (Sym2 (Fin x.base.numPlayers)) :=
        (symmDiff base'.initGraph.edgeFinset H.edgeFinset).map mapS2
      let Estar (i : Fin x.base.numPlayers) : Finset (Sym2 (Fin x.base.numPlayers)) :=
        if hi : i ∈ Sc then (Tfn i hi).image fun j ↦ s(i, j) else ∅
      have hsymmSub : symmDiff x.base.initGraph.edgeFinset G.edgeFinset ⊆
          Ein ∪ Sc.biUnion Estar := by
        intro e he
        induction e using Sym2.ind with
        | _ u v =>
          rw [Finset.mem_symmDiff] at he
          simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he
          by_cases hu : u ∈ S
          · by_cases hv : v ∈ S
            · apply Finset.mem_union_left
              obtain ⟨p, hp⟩ := exists_targetEmb_eq x hu
              obtain ⟨q, hq⟩ := exists_targetEmb_eq x hv
              let p' : Fin base'.numPlayers := ⟨p.1, hlen'.symm ▸ p.2⟩
              let q' : Fin base'.numPlayers := ⟨q.1, hlen'.symm ▸ q.2⟩
              have hp' : emb' p' = u := hp
              have hq' : emb' q' = v := hq
              rw [Finset.mem_map]
              refine ⟨s(p', q'), ?_, by change s(emb' p', emb' q') = s(u, v); rw [hp', hq']⟩
              rw [Finset.mem_symmDiff]
              simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, base',
                inducedTargetBase_initAdj_iff]
              change (x.base.initGraph.Adj (emb' p') (emb' q') ∧ ¬ H.Adj p' q') ∨
                (H.Adj p' q' ∧ ¬ x.base.initGraph.Adj (emb' p') (emb' q'))
              rw [← hG_in p' q', hp', hq']
              exact he
            · apply Finset.mem_union_right
              have hvSc : v ∈ Sc := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩
              rw [Finset.mem_biUnion]
              refine ⟨v, hvSc, ?_⟩
              simp only [Estar, hvSc, ↓reduceDIte, Finset.mem_image]
              refine ⟨u, ?_, Sym2.eq_swap⟩
              simp only [G, hu, hv, ↓reduceDIte] at he
              rcases he with ⟨ha, hnotG⟩ | ⟨hG, hna⟩
              · by_contra huNot
                exact hnotG (Or.inl ⟨ha.symm, huNot⟩)
              · rcases hG with ⟨ha, _⟩ | ⟨_, huT⟩
                · exact (hna ha.symm).elim
                · exact huT
          · by_cases hv : v ∈ S
            · apply Finset.mem_union_right
              have huSc : u ∈ Sc := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩
              rw [Finset.mem_biUnion]
              refine ⟨u, huSc, ?_⟩
              simp only [Estar, huSc, ↓reduceDIte, Finset.mem_image]
              refine ⟨v, ?_, rfl⟩
              simp only [G, hu, hv, ↓reduceDIte] at he
              rcases he with ⟨ha, hnotG⟩ | ⟨hG, hna⟩
              · by_contra hvNot
                exact hnotG (Or.inl ⟨ha, hvNot⟩)
              · rcases hG with ⟨ha, _⟩ | ⟨_, hvT⟩
                · exact (hna ha).elim
                · exact hvT
            · simp only [G, hu, hv, ↓reduceDIte] at he
              rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact (h2 h1).elim
      have hdisj_in_star : ∀ i ∈ Sc, Disjoint Ein (Estar i) := by
        intro i hi
        have hiNot : i ∉ S := (Finset.mem_filter.mp hi).2
        rw [Finset.disjoint_left]
        intro e he1 he2
        obtain ⟨e0, _, rfl⟩ := Finset.mem_map.mp he1
        simp only [Estar, hi, ↓reduceDIte, Finset.mem_image] at he2
        obtain ⟨j, _, heq⟩ := he2
        induction e0 using Sym2.ind with
        | _ p q =>
          change s(i, j) = s(emb' p, emb' q) at heq
          rw [Sym2.eq_iff] at heq
          rcases heq with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact hiNot (h1 ▸ hemb'_mem p)
          · exact hiNot (h1 ▸ hemb'_mem q)
      have hdisj_stars : (Sc : Set (Fin x.base.numPlayers)).PairwiseDisjoint Estar := by
        intro i1 hi1 i2 hi2 hne
        have hi1' : i1 ∈ Sc := hi1
        have hi2' : i2 ∈ Sc := hi2
        have h1Not : i1 ∉ S := (Finset.mem_filter.mp hi1').2
        change Disjoint (Estar i1) (Estar i2)
        rw [Finset.disjoint_left]
        intro e he1 he2
        simp only [Estar, hi1', hi2', ↓reduceDIte, Finset.mem_image] at he1 he2
        obtain ⟨j1, _, rfl⟩ := he1
        obtain ⟨j2, hj2, heq⟩ := he2
        have hj2S : j2 ∈ S := hTsub i2 hi2' hj2
        rw [Sym2.eq_iff] at heq
        rcases heq with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact hne h1.symm
        · exact h1Not (h2 ▸ hj2S)
      have hcostIn : ∑ e ∈ Ein, x.base.edgeCost e = modCost base'.initGraph H base'.edgeCost := by
        rw [modCost_eq_sum_symmDiff, Finset.sum_map]
        refine Finset.sum_congr rfl fun e _ ↦ ?_
        induction e using Sym2.ind with
        | _ p q =>
          change x.base.edgeCost s(emb' p, emb' q) = base'.edgeCost s(p, q)
          exact (inducedTargetBase_edgeCost_eq x (x.base.budget - outsideCost x) p q).symm
      have hcostStar : ∀ i ∈ Sc,
          (∑ e ∈ Estar i, x.base.edgeCost e) = ((outsideMinCost x i.1).getD 0 : ENNReal) := by
        intro i hi
        have hiNot : i ∉ S := (Finset.mem_filter.mp hi).2
        simp only [Estar, hi, ↓reduceDIte]
        rw [Finset.sum_image, hTsum i hi]
        intro j1 _ j2 hj2 heq
        rw [Sym2.eq_iff] at heq
        rcases heq with ⟨_, h⟩ | ⟨h, _⟩
        · exact h
        · exact (hiNot (h ▸ hTsub i hi hj2)).elim
      have hcostG : modCost x.base.initGraph G x.base.edgeCost ≤ (x.base.budget : ENNReal) := by
        rw [modCost_eq_sum_symmDiff]
        calc ∑ e ∈ symmDiff x.base.initGraph.edgeFinset G.edgeFinset, x.base.edgeCost e
            ≤ ∑ e ∈ Ein ∪ Sc.biUnion Estar, x.base.edgeCost e :=
              Finset.sum_le_sum_of_subset hsymmSub
          _ = modCost base'.initGraph H base'.edgeCost + (outsideCost x : ENNReal) := by
              rw [Finset.sum_union ((Finset.disjoint_biUnion_right Ein Sc Estar).mpr hdisj_in_star),
                Finset.sum_biUnion hdisj_stars, hcostIn]
              congr 1
              rw [outsideCost_eq_sum, Nat.cast_sum]
              exact Finset.sum_congr rfl fun i hi ↦ hcostStar i hi
          _ ≤ ((x.base.budget - outsideCost x : ℕ) : ENNReal) + (outsideCost x : ENNReal) :=
              add_le_add hHcost le_rfl
          _ = (x.base.budget : ENNReal) := by
              rw [← Nat.cast_add, Nat.sub_add_cancel hbudLe]
      refine ⟨G, hcostG, S, rfl, ?_⟩
      let _ : DecidableRel G.Adj := Classical.decRel G.Adj
      rw [isDegreeSetEquilibrium_iff]
      refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩
      · obtain ⟨p, rfl⟩ := exists_targetEmb_eq x hi
        let p' : Fin base'.numPlayers := ⟨p.1, hlen'.symm ▸ p.2⟩
        have hdegEq : investingNeighbors G S (emb' p') = H.degree p' := by
          rw [investingNeighbors_eq_card_filter, SimpleGraph.degree, SimpleGraph.neighborFinset]
          refine Finset.card_bij (fun j hj ↦
              let idx := (exists_targetEmb_eq x (Finset.mem_filter.mp hj).1).choose
              ⟨idx.1, hlen'.symm ▸ idx.2⟩) ?_ ?_ ?_
          · intro j hj
            obtain ⟨hjS, hadj⟩ := Finset.mem_filter.mp hj
            rw [Set.mem_toFinset, SimpleGraph.mem_neighborSet]
            have hspec : emb' ⟨(exists_targetEmb_eq x hjS).choose.1,
                hlen'.symm ▸ (exists_targetEmb_eq x hjS).choose.2⟩ = j :=
              (exists_targetEmb_eq x hjS).choose_spec
            exact (hG_in p' _).mp (hspec.symm ▸ hadj)
          · intro a ha b hb heq
            have haS := (Finset.mem_filter.mp ha).1
            have hbS := (Finset.mem_filter.mp hb).1
            have h1 := (exists_targetEmb_eq x haS).choose_spec
            have h2 := (exists_targetEmb_eq x hbS).choose_spec
            have hidx : (exists_targetEmb_eq x haS).choose = (exists_targetEmb_eq x hbS).choose :=
              Fin.ext (Fin.mk.inj heq)
            rw [← h1, ← h2, hidx]
          · intro q hq
            rw [Set.mem_toFinset, SimpleGraph.mem_neighborSet] at hq
            refine ⟨emb' q, Finset.mem_filter.mpr ⟨hemb'_mem q, (hG_in p' q).mpr hq⟩, ?_⟩
            apply Fin.ext
            have hspec := (exists_targetEmb_eq x (hemb'_mem q)).choose_spec
            exact Fin.mk.inj (emb.injective hspec)
        have hltDeg : H.degree p' < (targetVerts x).length := by
          rw [← hlen']; simpa using H.degree_lt_card_verts p'
        have hd := (inducedTargetBase_mem_degSet_iff x (x.base.budget - outsideCost x) p'
          hltDeg).mp (hHdeg p')
        change investingNeighbors G S (emb' p') ∈ x.base.degSet (emb' p')
        rw [hdegEq]; exact hd
      · have hiSc : i ∈ Sc := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
        have heq : investingNeighbors G S i = flippedTargetDeg x i (Tfn i hiSc) := by
          unfold flippedTargetDeg
          rw [investingNeighbors_eq_card_filter]
          congr 1; ext j
          simp only [S, Finset.mem_filter, and_congr_right_iff]
          intro hjS
          have hjS' : j ∈ S := hjS
          simp [G, hi, hjS']
        rw [heq]
        exact hTdeg i hiSc
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hcond)]
    simp only [hnoFallback, and_false, iff_false]
    rintro ⟨hsig, hsol⟩
    apply hcond
    rw [Bool.and_eq_true, Bool.and_eq_true, isSigmoidBool_eq_true_iff, hvalidIff, decide_eq_true_eq]
    rw [NDDSBase.hasSolution_iff, hasNDDSDesign_iff] at hsol
    obtain ⟨G, hcostG, I, hIeq, hpsne⟩ := hsol
    have hpsne' := (isDegreeSetEquilibrium_iff G x.base.degSet I).mp hpsne
    rw [mem_psneExact_iff] at hIeq
    subst hIeq
    let Estar (i : Fin x.base.numPlayers) : Finset (Sym2 (Fin x.base.numPlayers)) :=
      (S.filter fun j ↦ x.base.initGraph.Adj i j ↔ ¬ G.Adj i j).image fun j ↦ s(i, j)
    have hEstar_sub : ∀ i ∈ Sc, Estar i ⊆ symmDiff x.base.initGraph.edgeFinset G.edgeFinset := by
      intro i _ e he
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp he
      obtain ⟨_, hdiff⟩ := Finset.mem_filter.mp hj
      rw [Finset.mem_symmDiff]
      simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
      by_cases ha : x.base.initGraph.Adj i j
      · exact Or.inl ⟨ha, hdiff.mp ha⟩
      · exact Or.inr ⟨not_not.mp fun hnot ↦ ha (hdiff.mpr hnot), ha⟩
    have hdisj_stars : (Sc : Set (Fin x.base.numPlayers)).PairwiseDisjoint Estar := by
      intro i1 hi1 i2 _ hne
      have h1Not : i1 ∉ S := (Finset.mem_filter.mp hi1).2
      change Disjoint (Estar i1) (Estar i2)
      rw [Finset.disjoint_left]
      intro e he1 he2
      obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp he1
      obtain ⟨j2, hj2, heq⟩ := Finset.mem_image.mp he2
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact hne h1.symm
      · exact h1Not (h2 ▸ (Finset.mem_filter.mp hj2).1)
    have hcostStar : ∀ i ∈ Sc, (∑ e ∈ Estar i, x.base.edgeCost e) = starDiffCost x G i := by
      intro i hi
      have hiNot : i ∉ S := (Finset.mem_filter.mp hi).2
      unfold starDiffCost
      exact Finset.sum_image (fun j1 _ j2 hj2 heq ↦ by
        rw [Sym2.eq_iff] at heq
        rcases heq with ⟨_, h⟩ | ⟨h, _⟩
        · exact h
        · exact (hiNot (h ▸ (Finset.mem_filter.mp hj2).1)).elim)
    have hsumStarLe : (∑ i ∈ Sc, starDiffCost x G i) ≤ (x.base.budget : ENNReal) := by
      calc (∑ i ∈ Sc, starDiffCost x G i)
          = ∑ e ∈ Sc.biUnion Estar, x.base.edgeCost e := by
            rw [Finset.sum_biUnion hdisj_stars]
            exact Finset.sum_congr rfl fun i hi ↦ (hcostStar i hi).symm
        _ ≤ ∑ e ∈ symmDiff x.base.initGraph.edgeFinset G.edgeFinset, x.base.edgeCost e :=
            Finset.sum_le_sum_of_subset (Finset.biUnion_subset.mpr hEstar_sub)
        _ = modCost x.base.initGraph G x.base.edgeCost := (modCost_eq_sum_symmDiff _ _ _).symm
        _ ≤ (x.base.budget : ENNReal) := hcostG
    have heach : ∀ i ∈ Sc, ∃ c : ℕ, outsideMinCost x i.1 = some c ∧
        (c : ENNReal) ≤ starDiffCost x G i := by
      intro i hi
      have hiNot : i ∉ S := (Finset.mem_filter.mp hi).2
      have hfinI : starDiffCost x G i < ⊤ :=
        lt_of_le_of_lt ((Finset.single_le_sum (fun _ _ ↦ bot_le) hi).trans hsumStarLe)
          (ENNReal.natCast_lt_top x.base.budget)
      exact (outsideMinCost_spec x hsig i).1 G (hpsne'.2 i hiNot) hfinI
    refine ⟨⟨hsig, fun i hiNot ↦ ?_⟩, ?_⟩
    · obtain ⟨c, hc, _⟩ := heach i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hiNot⟩)
      rw [hc]; rfl
    · have hleE : (outsideCost x : ENNReal) ≤ (x.base.budget : ENNReal) := by
        rw [outsideCost_eq_sum, Nat.cast_sum]
        refine le_trans (Finset.sum_le_sum fun i hi ↦ ?_) hsumStarLe
        obtain ⟨c, hc, hcle⟩ := heach i hi
        rw [hc]; exact hcle
      exact_mod_cast hleE

end Papers.arxiv_2002_10627
