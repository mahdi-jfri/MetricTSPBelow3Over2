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

public import Papers.arxiv_2002_10627.Blossom.Defs
public import Papers.arxiv_2002_10627.NP

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Nodup
import Mathlib.Tactic.Linarith

/-!
# Generalized Tutte Gadget Construction for `NDDS(sigmoid, all)` (Section 4.1)

Defines the executable generalized Tutte gadget (`tutteNodes`, `tutteEdgeCost`, `tutteGadgetInst`,
`nddsAllToMinWeightPM`) of Section 4.1 (`sec:construction`) of `arXiv:2002.10627` and proves its
structural graph and parity properties.
-/

public section

namespace Papers.arxiv_2002_10627

/-! ### Executable Generalized Tutte Gadget Construction -/

/-- Initial degree `d_{G'}(i)` computed directly from the adjacency table of `x`. -/
@[expose] def degInit (x : NDDSBase) (i : ℕ) : ℕ :=
  (List.range x.numPlayers).countP fun j ↦ adjTableBool x.adj i j

/-- Executable test that player `i`'s degree set `D_i` is nonempty. -/
@[expose] def degSetNonempty (x : NDDSBase) (i : ℕ) : Bool :=
  (List.range x.numPlayers).any fun d ↦ (x.degSets.getD i []).getD d false

/-- Minimum element `L_i = min D_i` of player `i`'s degree set (or `0` if empty). -/
@[expose] def degMin (x : NDDSBase) (i : ℕ) : ℕ :=
  ((List.range x.numPlayers).find? fun d ↦ (x.degSets.getD i []).getD d false).getD 0

/-- Maximum element `R_i = max D_i` of player `i`'s degree set (or `0` if empty). -/
@[expose] def degMax (x : NDDSBase) (i : ℕ) : ℕ :=
  (((List.range x.numPlayers).reverse).find? fun d ↦ (x.degSets.getD i []).getD d false).getD 0

/-- Number of addition-slot nodes `|X⁺_i| = min(R_i, n - 1 - d_{G'}(i))`. -/
@[expose] def xPlusCount (x : NDDSBase) (i : ℕ) : ℕ :=
  min (degMax x i) (x.numPlayers - 1 - degInit x i)

/-- Number of removal-slot nodes `|X⁻_i| = min(n - 1 - L_i, d_{G'}(i))`. -/
@[expose] def xMinusCount (x : NDDSBase) (i : ℕ) : ℕ :=
  min (x.numPlayers - 1 - degMin x i) (degInit x i)

/-- Shift parameter `σ_i = d_{G'}(i) + |X⁺_i| - |X⁻_i| ∈ [L_i, R_i]`. -/
@[expose] def sigmaVal (x : NDDSBase) (i : ℕ) : ℕ :=
  degInit x i + xPlusCount x i - xMinusCount x i

/-- Number of upper-slack nodes `|Z⁺_i| = σ_i - L_i`. -/
@[expose] def zPlusCount (x : NDDSBase) (i : ℕ) : ℕ :=
  sigmaVal x i - degMin x i

/-- Number of lower-slack nodes `|Z⁻_i| = R_i - σ_i`. -/
@[expose] def zMinusCount (x : NDDSBase) (i : ℕ) : ℕ :=
  degMax x i - sigmaVal x i

/-- Tagged node list of the generalized Tutte gadget graph `H`:
* `(0, (i, j))` (`i ≠ j`): edge-endpoint node `p⁺(e, i)` or `p⁻(e, i)`
* `(1, (i, k))`: addition-slot node `x_{i,k} ∈ X⁺_i`
* `(2, (i, k))`: removal-slot node `y_{i,k} ∈ X⁻_i`
* `(3, (i, k))`: slack node `z⁺_{i,k} ∈ Z⁺_i`
* `(4, (i, k))`: slack node `z⁻_{i,k} ∈ Z⁻_i`
* `(5, (0, 0))`: parity node `ẑ` (present iff the preceding count is odd). -/
@[expose] def tutteNodes (x : NDDSBase) : List (ℕ × ℕ × ℕ) :=
  let n := x.numPlayers
  let pNodes := (List.range n).flatMap fun i ↦
    ((List.range n).filter fun j ↦ decide (i ≠ j)).map fun j ↦ (0, (i, j))
  let xpNodes := (List.range n).flatMap fun i ↦
    (List.range (xPlusCount x i)).map fun k ↦ (1, (i, k))
  let xmNodes := (List.range n).flatMap fun i ↦
    (List.range (xMinusCount x i)).map fun k ↦ (2, (i, k))
  let zpNodes := (List.range n).flatMap fun i ↦
    (List.range (zPlusCount x i)).map fun k ↦ (3, (i, k))
  let zmNodes := (List.range n).flatMap fun i ↦
    (List.range (zMinusCount x i)).map fun k ↦ (4, (i, k))
  let baseNodes := pNodes ++ xpNodes ++ xmNodes ++ zpNodes ++ zmNodes
  if baseNodes.length % 2 = 1 then baseNodes ++ [(5, (0, 0))] else baseNodes

/-- Symmetric edge-weight table on tagged gadget nodes (doubled weights `2 · (γ_e / 2) = γ_e` on
addition/removal gadget edges so all weights are integral; `some 0` on structural edges; `none` on
absent or infinite-cost edges). -/
@[expose] def tutteEdgeCost (x : NDDSBase) (a b : ℕ × ℕ × ℕ) : Option ℕ :=
  let t1 := a.1; let i1 := a.2.1; let k1 := a.2.2
  let t2 := b.1; let i2 := b.2.1; let k2 := b.2.2
  if t1 = 0 && t2 = 0 then
    if i1 = k2 && k1 = i2 && i1 ≠ k1 then some 0 else none
  else if t1 = 0 && t2 = 1 then
    if i1 = i2 && !adjTableBool x.adj i1 k1 then costTableGet x.cost i1 k1 else none
  else if t1 = 1 && t2 = 0 then
    if i2 = i1 && !adjTableBool x.adj i2 k2 then costTableGet x.cost i2 k2 else none
  else if t1 = 0 && t2 = 2 then
    if i1 = i2 && adjTableBool x.adj i1 k1 then costTableGet x.cost i1 k1 else none
  else if t1 = 2 && t2 = 0 then
    if i2 = i1 && adjTableBool x.adj i2 k2 then costTableGet x.cost i2 k2 else none
  else if (t1 = 1 && t2 = 2) || (t1 = 2 && t2 = 1) then
    if i1 = i2 then some 0 else none
  else if (t1 = 1 && t2 = 3) || (t1 = 3 && t2 = 1) then
    if i1 = i2 then some 0 else none
  else if (t1 = 2 && t2 = 4) || (t1 = 4 && t2 = 2) then
    if i1 = i2 then some 0 else none
  else if 3 ≤ t1 && 3 ≤ t2 then
    if a ≠ b then some 0 else none
  else none

/-- The `MinWeightPMInst` constructed by the generalized Tutte reduction (with doubled integer
weights and budget `2 * x.budget`). -/
@[expose] def tutteGadgetInst (x : NDDSBase) : MinWeightPMInst :=
  let nodes := tutteNodes x
  ⟨nodes.map fun a ↦ nodes.map fun b ↦ tutteEdgeCost x a b, 2 * x.budget⟩

/-- Full polynomial-time reduction from `NDDSSigmoidAll` to `MinWeightPerfectMatching`, rejecting
non-sigmoid instances or instances with an empty degree set via the infeasible 1-vertex graph. -/
@[expose] def nddsAllToMinWeightPM (x : NDDSBase) : MinWeightPMInst :=
  let allNonempty := (List.range x.numPlayers).all fun i ↦ degSetNonempty x i
  if isSigmoidBool x && allNonempty then tutteGadgetInst x
  else ⟨[[none]], 0⟩

/-- Characterization of `degInit`. -/
theorem degInit_eq (x : NDDSBase) (i : ℕ) :
    degInit x i = (List.range x.numPlayers).countP fun j ↦ adjTableBool x.adj i j :=
  rfl

/-- Characterization of `degSetNonempty`. -/
theorem degSetNonempty_eq (x : NDDSBase) (i : ℕ) :
    degSetNonempty x i = (List.range x.numPlayers).any fun d ↦ (x.degSets.getD i []).getD d false :=
  rfl

/-- Characterization of `degMin`. -/
theorem degMin_eq (x : NDDSBase) (i : ℕ) :
    degMin x i =
      ((List.range x.numPlayers).find? fun d ↦ (x.degSets.getD i []).getD d false).getD 0 :=
  rfl

/-- Characterization of `degMax`. -/
theorem degMax_eq (x : NDDSBase) (i : ℕ) :
    degMax x i =
      (((List.range x.numPlayers).reverse).find? fun d ↦
        (x.degSets.getD i []).getD d false).getD 0 :=
  rfl

/-- Characterization of `xPlusCount`. -/
theorem xPlusCount_eq (x : NDDSBase) (i : ℕ) :
    xPlusCount x i = min (degMax x i) (x.numPlayers - 1 - degInit x i) :=
  rfl

/-- Characterization of `xMinusCount`. -/
theorem xMinusCount_eq (x : NDDSBase) (i : ℕ) :
    xMinusCount x i = min (x.numPlayers - 1 - degMin x i) (degInit x i) :=
  rfl

/-- Characterization of `sigmaVal`. -/
theorem sigmaVal_eq (x : NDDSBase) (i : ℕ) :
    sigmaVal x i = degInit x i + xPlusCount x i - xMinusCount x i :=
  rfl

/-- Characterization of `zPlusCount`. -/
theorem zPlusCount_eq (x : NDDSBase) (i : ℕ) :
    zPlusCount x i = sigmaVal x i - degMin x i :=
  rfl

/-- Characterization of `zMinusCount`. -/
theorem zMinusCount_eq (x : NDDSBase) (i : ℕ) :
    zMinusCount x i = degMax x i - sigmaVal x i :=
  rfl

/-- Characterization of `tutteNodes`. -/
theorem tutteNodes_eq (x : NDDSBase) :
    tutteNodes x =
      let n := x.numPlayers
      let pNodes := (List.range n).flatMap fun i ↦
        ((List.range n).filter fun j ↦ decide (i ≠ j)).map fun j ↦ (0, (i, j))
      let xpNodes := (List.range n).flatMap fun i ↦
        (List.range (xPlusCount x i)).map fun k ↦ (1, (i, k))
      let xmNodes := (List.range n).flatMap fun i ↦
        (List.range (xMinusCount x i)).map fun k ↦ (2, (i, k))
      let zpNodes := (List.range n).flatMap fun i ↦
        (List.range (zPlusCount x i)).map fun k ↦ (3, (i, k))
      let zmNodes := (List.range n).flatMap fun i ↦
        (List.range (zMinusCount x i)).map fun k ↦ (4, (i, k))
      let baseNodes := pNodes ++ xpNodes ++ xmNodes ++ zpNodes ++ zmNodes
      if baseNodes.length % 2 = 1 then baseNodes ++ [(5, (0, 0))] else baseNodes :=
  rfl

/-- Characterization of `tutteEdgeCost`. -/
theorem tutteEdgeCost_eq (x : NDDSBase) (a b : ℕ × ℕ × ℕ) :
    tutteEdgeCost x a b =
      let t1 := a.1; let i1 := a.2.1; let k1 := a.2.2
      let t2 := b.1; let i2 := b.2.1; let k2 := b.2.2
      if t1 = 0 && t2 = 0 then
        if i1 = k2 && k1 = i2 && i1 ≠ k1 then some 0 else none
      else if t1 = 0 && t2 = 1 then
        if i1 = i2 && !adjTableBool x.adj i1 k1 then costTableGet x.cost i1 k1 else none
      else if t1 = 1 && t2 = 0 then
        if i2 = i1 && !adjTableBool x.adj i2 k2 then costTableGet x.cost i2 k2 else none
      else if t1 = 0 && t2 = 2 then
        if i1 = i2 && adjTableBool x.adj i1 k1 then costTableGet x.cost i1 k1 else none
      else if t1 = 2 && t2 = 0 then
        if i2 = i1 && adjTableBool x.adj i2 k2 then costTableGet x.cost i2 k2 else none
      else if (t1 = 1 && t2 = 2) || (t1 = 2 && t2 = 1) then
        if i1 = i2 then some 0 else none
      else if (t1 = 1 && t2 = 3) || (t1 = 3 && t2 = 1) then
        if i1 = i2 then some 0 else none
      else if (t1 = 2 && t2 = 4) || (t1 = 4 && t2 = 2) then
        if i1 = i2 then some 0 else none
      else if 3 ≤ t1 && 3 ≤ t2 then
        if a ≠ b then some 0 else none
      else none :=
  rfl

/-- Characterization of `tutteGadgetInst`. -/
theorem tutteGadgetInst_eq (x : NDDSBase) :
    tutteGadgetInst x =
      let nodes := tutteNodes x
      ⟨nodes.map fun a ↦ nodes.map fun b ↦ tutteEdgeCost x a b, 2 * x.budget⟩ :=
  rfl

/-- Characterization of `nddsAllToMinWeightPM`. -/
theorem nddsAllToMinWeightPM_eq (x : NDDSBase) :
    nddsAllToMinWeightPM x =
      let allNonempty := (List.range x.numPlayers).all fun i ↦ degSetNonempty x i
      if isSigmoidBool x && allNonempty then tutteGadgetInst x
      else ⟨[[none]], 0⟩ :=
  rfl

/-! ### Basic Properties of Degree Bounds and the Gadget Graph -/

/-- `degInit x i` equals the degree of `i` in `x.initGraph`. -/
theorem degInit_eq_degree (x : NDDSBase) (i : Fin x.numPlayers) :
    degInit x i.1 = x.initGraph.degree i := by
  classical
  unfold degInit SimpleGraph.degree SimpleGraph.neighborFinset SimpleGraph.neighborSet
  rw [List.countP_eq_length_filter]
  have h1 : ((List.range x.numPlayers).filter fun j ↦ adjTableBool x.adj i.1 j).length =
      ((Finset.range x.numPlayers).filter fun j ↦ adjTableBool x.adj i.1 j = true).card := by
    rw [← List.toFinset_card_of_nodup (List.nodup_range.filter _)]
    congr 1; ext j; simp [List.mem_toFinset]
  rw [h1]
  refine Finset.card_bij (fun j hj ↦ ⟨j, Finset.mem_range.mp (Finset.mem_filter.mp hj).1⟩)
    ?_ ?_ ?_
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_range] at hj
    simp only [Set.mem_toFinset, Set.mem_ofPred_eq]
    exact (adjTableBool_eq_true_iff x.adj i ⟨j, hj.1⟩).mp hj.2
  · intro a _ b _ hab; exact congrArg Fin.val hab
  · intro j hj
    simp only [Set.mem_toFinset, Set.mem_ofPred_eq] at hj
    refine ⟨j.1, ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨j.2, (adjTableBool_eq_true_iff x.adj i j).mpr hj⟩

/-- `degSetNonempty x i = true` iff `(x.degSet i).Nonempty`. -/
theorem degSetNonempty_eq_true_iff (x : NDDSBase) (i : Fin x.numPlayers) :
    degSetNonempty x i.1 = true ↔ (x.degSet i).Nonempty := by
  simp only [degSetNonempty, List.any_eq_true, List.mem_range, Finset.Nonempty,
    NDDSBase.mem_degSet_iff]

/-- Exact characterization of `degMin` and `degMax` on a nonempty interval degree set. -/
theorem degMin_degMax_spec (x : NDDSBase) (i : Fin x.numPlayers)
    (hint : IsInterval x.numPlayers (x.degSet i)) (hne : (x.degSet i).Nonempty) :
    degMin x i.1 ≤ degMax x i.1 ∧ degMax x i.1 < x.numPlayers ∧
    ∀ d : ℕ, d ∈ x.degSet i ↔ degMin x i.1 ≤ d ∧ d ≤ degMax x i.1 := by
  have hminSpec : degMin x i.1 ∈ x.degSet i ∧ ∀ d ∈ x.degSet i, degMin x i.1 ≤ d := by
    unfold degMin
    cases hf : (List.range x.numPlayers).find?
        (fun d ↦ (x.degSets.getD i.1 []).getD d false) with
    | none =>
      exfalso
      obtain ⟨d0, hd0⟩ := hne
      obtain ⟨hd0Lt, hd0Val⟩ := (NDDSBase.mem_degSet_iff x i d0).mp hd0
      have hfalse := List.find?_eq_none.mp hf d0 (List.mem_range.mpr hd0Lt)
      rw [hd0Val] at hfalse; exact hfalse rfl
    | some m =>
      simp only [Option.getD_some]
      obtain ⟨hmPred, idx, hidx, hval, hprev⟩ := List.find?_eq_some_iff_getElem.mp hf
      have hmLt : m < x.numPlayers := by
        have := List.mem_of_find?_eq_some hf; exact List.mem_range.mp this
      have hidxEq : idx = m := by
        simpa [List.getElem_range] using hval
      refine ⟨(NDDSBase.mem_degSet_iff x i m).mpr ⟨hmLt, hmPred⟩, fun d hd ↦ ?_⟩
      obtain ⟨hdLt, hdVal⟩ := (NDDSBase.mem_degSet_iff x i d).mp hd
      by_contra hlt
      have hdLtIdx : d < idx := by omega
      have hfalse := hprev d hdLtIdx
      simp only [List.getElem_range] at hfalse
      rw [hdVal] at hfalse; cases hfalse
  have hmaxSpec : degMax x i.1 ∈ x.degSet i ∧ ∀ d ∈ x.degSet i, d ≤ degMax x i.1 := by
    unfold degMax
    cases hf : ((List.range x.numPlayers).reverse).find?
        (fun d ↦ (x.degSets.getD i.1 []).getD d false) with
    | none =>
      exfalso
      obtain ⟨d0, hd0⟩ := hne
      obtain ⟨hd0Lt, hd0Val⟩ := (NDDSBase.mem_degSet_iff x i d0).mp hd0
      have hmem : d0 ∈ (List.range x.numPlayers).reverse :=
        List.mem_reverse.mpr (List.mem_range.mpr hd0Lt)
      have hfalse := List.find?_eq_none.mp hf d0 hmem
      rw [hd0Val] at hfalse; exact hfalse rfl
    | some M =>
      simp only [Option.getD_some]
      obtain ⟨hMPred, idx, hidx, hval, hprev⟩ := List.find?_eq_some_iff_getElem.mp hf
      have hMLt : M < x.numPlayers :=
        List.mem_range.mp (List.mem_reverse.mp (List.mem_of_find?_eq_some hf))
      have hidxLen : idx < x.numPlayers := by simpa using hidx
      have hMeq : x.numPlayers - 1 - idx = M := by
        simpa [List.getElem_reverse, List.getElem_range] using hval
      refine ⟨(NDDSBase.mem_degSet_iff x i M).mpr ⟨hMLt, hMPred⟩, fun d hd ↦ ?_⟩
      obtain ⟨hdLt, hdVal⟩ := (NDDSBase.mem_degSet_iff x i d).mp hd
      by_contra hgt
      have hpos : x.numPlayers - 1 - d < idx := by omega
      have hfalse := hprev (x.numPlayers - 1 - d) hpos
      have hval2 : ((List.range x.numPlayers).reverse)[x.numPlayers - 1 - d]'(by
          simp; omega) = d := by
        simp only [List.getElem_reverse, List.length_range, List.getElem_range]; omega
      rw [hval2, hdVal] at hfalse; cases hfalse
  refine ⟨hminSpec.2 _ hmaxSpec.1, (NDDSBase.mem_degSet_iff x i _).mp hmaxSpec.1 |>.1, fun d ↦ ?_⟩
  constructor
  · intro hd; exact ⟨hminSpec.2 d hd, hmaxSpec.2 d hd⟩
  · rintro ⟨hlo, hhi⟩; exact (isInterval_iff.mp hint).2 _ d _ hlo hhi hminSpec.1 hmaxSpec.1

/-- Arithmetic bounds on `σ_i = d_{G'}(i) + |X⁺_i| - |X⁻_i|`: always `L_i ≤ σ_i ≤ R_i` and
`|X⁻_i| ≤ d_{G'}(i)`. -/
theorem sigmaVal_bounds (x : NDDSBase) (i : Fin x.numPlayers)
    (hLR : degMin x i.1 ≤ degMax x i.1) (hR : degMax x i.1 < x.numPlayers) :
    xMinusCount x i.1 ≤ degInit x i.1 ∧
    degMin x i.1 ≤ sigmaVal x i.1 ∧ sigmaVal x i.1 ≤ degMax x i.1 ∧
    sigmaVal x i.1 + xMinusCount x i.1 = degInit x i.1 + xPlusCount x i.1 := by
  have hdLt : degInit x i.1 < x.numPlayers := by
    rw [degInit_eq_degree]
    have hlt := x.initGraph.degree_lt_card_verts i
    simpa [Fintype.card_fin] using hlt
  unfold sigmaVal xPlusCount xMinusCount
  simp only [min_def]
  split_ifs <;> omega

/-- `tutteEdgeCost` is symmetric. -/
theorem tutteEdgeCost_symm (x : NDDSBase) (a b : ℕ × ℕ × ℕ) :
    tutteEdgeCost x a b = tutteEdgeCost x b a := by
  rcases a with ⟨t1, i1, k1⟩
  rcases b with ⟨t2, i2, k2⟩
  unfold tutteEdgeCost
  dsimp only
  by_cases h1 : t1 = 0 <;> by_cases h2 : t2 = 0
  · subst h1; subst h2
    simp only [decide_true, Bool.and_self, ↓reduceIte]
    by_cases hcond : i1 = k2 ∧ k1 = i2 ∧ i1 ≠ k1
    · obtain ⟨rfl, rfl, hne⟩ := hcond
      simp [hne, hne.symm]
    · have h1f : (decide (i1 = k2) && decide (k1 = i2) && decide (i1 ≠ k1)) = false := by
        cases hv : (decide (i1 = k2) && decide (k1 = i2) && decide (i1 ≠ k1))
        · rfl
        · exfalso
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hv
          exact hcond ⟨hv.1.1, hv.1.2, hv.2⟩
      have h2f : (decide (i2 = k1) && decide (k2 = i1) && decide (i2 ≠ k2)) = false := by
        cases hv : (decide (i2 = k1) && decide (k2 = i1) && decide (i2 ≠ k2))
        · rfl
        · exfalso
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hv
          exact hcond ⟨hv.1.2.symm, hv.1.1.symm, by rw [← hv.1.2, ← hv.1.1]; exact hv.2.symm⟩
      rw [h1f, h2f]
  · subst h1
    by_cases h21 : t2 = 1
    · subst h21; by_cases hi : i1 = i2
      · subst hi; simp
      · simp [hi]
    · by_cases h22 : t2 = 2
      · subst h22; by_cases hi : i1 = i2
        · subst hi; simp
        · simp [hi]
      · simp [h2, h21, h22]
  · subst h2
    by_cases h11 : t1 = 1
    · subst h11; by_cases hi : i1 = i2
      · subst hi; simp
      · simp [Ne.symm hi]
    · by_cases h12 : t1 = 2
      · subst h12; by_cases hi : i1 = i2
        · subst hi; simp
        · simp [Ne.symm hi]
      · simp [h1, h11, h12]
  · by_cases h11 : t1 = 1 <;> by_cases h21 : t2 = 1
    · subst h11; subst h21; simp
    · subst h11
      by_cases h22 : t2 = 2
      · subst h22; by_cases hi : i1 = i2
        · subst hi; simp
        · simp [hi, Ne.symm hi]
      · by_cases h23 : t2 = 3
        · subst h23; by_cases hi : i1 = i2
          · subst hi; simp
          · simp [hi, Ne.symm hi]
        · simp [h2, h21, h22, h23]
    · subst h21
      by_cases h12 : t1 = 2
      · subst h12; by_cases hi : i1 = i2
        · subst hi; simp
        · simp [hi, Ne.symm hi]
      · by_cases h13 : t1 = 3
        · subst h13; by_cases hi : i1 = i2
          · subst hi; simp
          · simp [hi, Ne.symm hi]
        · simp [h1, h11, h12, h13]
    · by_cases h12 : t1 = 2 <;> by_cases h22 : t2 = 2
      · subst h12; subst h22; simp
      · subst h12
        by_cases h24 : t2 = 4
        · subst h24; by_cases hi : i1 = i2
          · subst hi; simp
          · simp [hi, Ne.symm hi]
        · simp [h2, h21, h22, h24]
      · subst h22
        by_cases h14 : t1 = 4
        · subst h14; by_cases hi : i1 = i2
          · subst hi; simp
          · simp [hi, Ne.symm hi]
        · simp [h1, h11, h12, h14]
      · have hge1 : 3 ≤ t1 := by omega
        have hge2 : 3 ≤ t2 := by omega
        simp only [h1, h2, h11, h21, h12, h22, hge1, hge2, decide_false, decide_true,
          Bool.false_and, Bool.and_false, Bool.or_self, Bool.and_self, Bool.false_eq_true,
          ↓reduceIte]
        by_cases hab : (t1, i1, k1) = (t2, i2, k2)
        · rw [hab]
        · rw [ite_eq_left_of_eq_true _ _ (eq_true hab),
            ite_eq_left_of_eq_true _ _ (eq_true (Ne.symm hab))]

/-- `tutteEdgeCost` has no self-loops (`tutteEdgeCost x a a = none`). -/
theorem tutteEdgeCost_self (x : NDDSBase) (a : ℕ × ℕ × ℕ) :
    tutteEdgeCost x a a = none := by
  rcases a with ⟨t, i, k⟩
  unfold tutteEdgeCost
  dsimp only
  by_cases h0 : t = 0
  · subst h0
    simp only [decide_true, Bool.and_self, ↓reduceIte]
    by_cases hik : i = k
    · subst hik; simp
    · simp [hik]
  · by_cases h1 : t = 1
    · subst h1; simp
    · by_cases h2 : t = 2
      · subst h2; simp
      · have hge : 3 ≤ t := by omega
        simp [h0, h1, h2, hge]

/-- Length of `tutteNodes x` is always even. -/
theorem even_length_tutteNodes (x : NDDSBase) : Even (tutteNodes x).length := by
  have haux : ∀ l : List (ℕ × ℕ × ℕ),
      Even (if l.length % 2 = 1 then l ++ [(5, (0, 0))] else l).length := by
    intro l
    split_ifs with hodd
    · rw [List.length_append, List.length_singleton]; exact ⟨l.length / 2 + 1, by omega⟩
    · exact ⟨l.length / 2, by omega⟩
  exact haux _

/-- Helper: `Nodup` of `flatMap` of distinct tagged ranges. -/
private theorem nodup_flatMap_tag (t n : ℕ) (f : ℕ → ℕ) :
    ((List.range n).flatMap fun i ↦ (List.range (f i)).map fun k ↦ (t, (i, k))).Nodup := by
  rw [List.nodup_flatMap]
  refine ⟨fun i _ ↦ (List.nodup_range).map fun a b h ↦ by cases h; rfl, ?_⟩
  rw [List.pairwise_iff_getElem]
  intro i1 i2 hi1 hi2 hlt x hx1 hx2
  obtain ⟨k1, _, rfl⟩ := List.mem_map.mp hx1
  obtain ⟨k2, _, hEq⟩ := List.mem_map.mp hx2
  simp only [List.getElem_range] at hEq
  cases hEq
  exact Nat.ne_of_lt hlt rfl

/-- All nodes in `tutteNodes x` are pairwise distinct. -/
theorem nodup_tutteNodes (x : NDDSBase) : (tutteNodes x).Nodup := by
  let n := x.numPlayers
  let pNodes := (List.range n).flatMap fun i ↦
    ((List.range n).filter fun j ↦ decide (i ≠ j)).map fun j ↦ (0, (i, j))
  let xpNodes := (List.range n).flatMap fun i ↦
    (List.range (xPlusCount x i)).map fun k ↦ (1, (i, k))
  let xmNodes := (List.range n).flatMap fun i ↦
    (List.range (xMinusCount x i)).map fun k ↦ (2, (i, k))
  let zpNodes := (List.range n).flatMap fun i ↦
    (List.range (zPlusCount x i)).map fun k ↦ (3, (i, k))
  let zmNodes := (List.range n).flatMap fun i ↦
    (List.range (zMinusCount x i)).map fun k ↦ (4, (i, k))
  have hpNd : pNodes.Nodup := by
    rw [List.nodup_flatMap]
    refine ⟨fun i _ ↦ (List.nodup_range.filter _).map fun a b h ↦ by cases h; rfl, ?_⟩
    rw [List.pairwise_iff_getElem]
    intro i1 i2 hi1 hi2 hlt a ha1 ha2
    obtain ⟨j1, _, rfl⟩ := List.mem_map.mp ha1
    obtain ⟨j2, _, hEq⟩ := List.mem_map.mp ha2
    simp only [List.getElem_range] at hEq
    cases hEq; exact Nat.ne_of_lt hlt rfl
  have htagP : ∀ a ∈ pNodes, a.1 = 0 := fun a ha ↦ by
    obtain ⟨i, _, ha'⟩ := List.mem_flatMap.mp ha
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp ha'; rfl
  have htagXP : ∀ a ∈ xpNodes, a.1 = 1 := fun a ha ↦ by
    obtain ⟨i, _, ha'⟩ := List.mem_flatMap.mp ha
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp ha'; rfl
  have htagXM : ∀ a ∈ xmNodes, a.1 = 2 := fun a ha ↦ by
    obtain ⟨i, _, ha'⟩ := List.mem_flatMap.mp ha
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp ha'; rfl
  have htagZP : ∀ a ∈ zpNodes, a.1 = 3 := fun a ha ↦ by
    obtain ⟨i, _, ha'⟩ := List.mem_flatMap.mp ha
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp ha'; rfl
  have htagZM : ∀ a ∈ zmNodes, a.1 = 4 := fun a ha ↦ by
    obtain ⟨i, _, ha'⟩ := List.mem_flatMap.mp ha
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp ha'; rfl
  have hbaseNd : (pNodes ++ xpNodes ++ xmNodes ++ zpNodes ++ zmNodes).Nodup := by
    simp only [List.nodup_append, List.mem_append]
    refine ⟨⟨⟨⟨hpNd, nodup_flatMap_tag 1 n (xPlusCount x),
        fun a ha b hb h ↦ by subst h; have := htagP a ha; have := htagXP a hb; omega⟩,
      nodup_flatMap_tag 2 n (xMinusCount x), fun a ha b hb h ↦ by
        subst h; have := htagXM a hb
        rcases ha with h1 | h1
        · have := htagP a h1; omega
        · have := htagXP a h1; omega⟩,
      nodup_flatMap_tag 3 n (zPlusCount x), fun a ha b hb h ↦ by
        subst h; have := htagZP a hb
        rcases ha with (h1 | h1) | h1
        · have := htagP a h1; omega
        · have := htagXP a h1; omega
        · have := htagXM a h1; omega⟩,
      nodup_flatMap_tag 4 n (zMinusCount x), fun a ha b hb h ↦ by
        subst h; have := htagZM a hb
        rcases ha with ((h1 | h1) | h1) | h1
        · have := htagP a h1; omega
        · have := htagXP a h1; omega
        · have := htagXM a h1; omega
        · have := htagZP a h1; omega⟩
  unfold tutteNodes
  dsimp only
  split_ifs with hodd
  · rw [List.nodup_append]
    refine ⟨hbaseNd, List.nodup_singleton _, fun a ha b hb h ↦ ?_⟩
    rw [List.mem_singleton.mp hb] at h; subst h
    simp only [List.mem_append] at ha
    rcases ha with (((h1 | h1) | h1) | h1) | h1
    · have := htagP _ h1; cases this
    · have := htagXP _ h1; cases this
    · have := htagXM _ h1; cases this
    · have := htagZP _ h1; cases this
    · have := htagZM _ h1; cases this
  · exact hbaseNd

/-- Exact membership characterization of `tutteNodes x`. -/
theorem mem_tutteNodes_iff (x : NDDSBase) (a : ℕ × ℕ × ℕ) :
    a ∈ tutteNodes x ↔
      (a.1 = 0 ∧ a.2.1 < x.numPlayers ∧ a.2.2 < x.numPlayers ∧ a.2.1 ≠ a.2.2) ∨
      (a.1 = 1 ∧ a.2.1 < x.numPlayers ∧ a.2.2 < xPlusCount x a.2.1) ∨
      (a.1 = 2 ∧ a.2.1 < x.numPlayers ∧ a.2.2 < xMinusCount x a.2.1) ∨
      (a.1 = 3 ∧ a.2.1 < x.numPlayers ∧ a.2.2 < zPlusCount x a.2.1) ∨
      (a.1 = 4 ∧ a.2.1 < x.numPlayers ∧ a.2.2 < zMinusCount x a.2.1) ∨
      (a = (5, (0, 0)) ∧
        ((List.range x.numPlayers).flatMap (fun i ↦
            ((List.range x.numPlayers).filter fun j ↦ decide (i ≠ j)).map fun j ↦ (0, (i, j))) ++
          (List.range x.numPlayers).flatMap (fun i ↦
            (List.range (xPlusCount x i)).map fun k ↦ (1, (i, k))) ++
          (List.range x.numPlayers).flatMap (fun i ↦
            (List.range (xMinusCount x i)).map fun k ↦ (2, (i, k))) ++
          (List.range x.numPlayers).flatMap (fun i ↦
            (List.range (zPlusCount x i)).map fun k ↦ (3, (i, k))) ++
          (List.range x.numPlayers).flatMap (fun i ↦
            (List.range (zMinusCount x i)).map fun k ↦ (4, (i, k)))).length % 2 = 1) := by
  unfold tutteNodes
  rcases a with ⟨t, i, k⟩
  dsimp only
  split_ifs with hodd
  · simp only [List.mem_append, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range,
      List.mem_singleton, decide_eq_true_eq, Prod.mk.injEq, hodd, and_true]
    constructor
    · rintro (((((⟨i', hi', j', ⟨hj', hne⟩, rfl, rfl, rfl⟩ |
          ⟨i', hi', k', hk', rfl, rfl, rfl⟩) |
          ⟨i', hi', k', hk', rfl, rfl, rfl⟩) |
          ⟨i', hi', k', hk', rfl, rfl, rfl⟩) |
          ⟨i', hi', k', hk', rfl, rfl, rfl⟩) | ⟨rfl, rfl, rfl⟩)
      · exact Or.inl ⟨rfl, hi', hj', hne⟩
      · exact Or.inr (Or.inl ⟨rfl, hi', hk'⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨rfl, hi', hk'⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hi', hk'⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hi', hk'⟩))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))))
    · rintro (⟨rfl, hi, hk, hne⟩ | ⟨rfl, hi, hk⟩ | ⟨rfl, hi, hk⟩ | ⟨rfl, hi, hk⟩ |
        ⟨rfl, hi, hk⟩ | ⟨rfl, rfl, rfl⟩)
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨i, hi, k, ⟨hk, hne⟩, rfl, rfl, rfl⟩))))
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨i, hi, k, hk, rfl, rfl, rfl⟩))))
      · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨i, hi, k, hk, rfl, rfl, rfl⟩)))
      · exact Or.inl (Or.inl (Or.inr ⟨i, hi, k, hk, rfl, rfl, rfl⟩))
      · exact Or.inl (Or.inr ⟨i, hi, k, hk, rfl, rfl, rfl⟩)
      · exact Or.inr ⟨rfl, rfl, rfl⟩
  · simp only [List.mem_append, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range,
      decide_eq_true_eq, Prod.mk.injEq, hodd, and_false, or_false]
    constructor
    · rintro ((((⟨i', hi', j', ⟨hj', hne⟩, rfl, rfl, rfl⟩ |
          ⟨i', hi', k', hk', rfl, rfl, rfl⟩) |
          ⟨i', hi', k', hk', rfl, rfl, rfl⟩) |
          ⟨i', hi', k', hk', rfl, rfl, rfl⟩) |
          ⟨i', hi', k', hk', rfl, rfl, rfl⟩)
      · exact Or.inl ⟨rfl, hi', hj', hne⟩
      · exact Or.inr (Or.inl ⟨rfl, hi', hk'⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨rfl, hi', hk'⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hi', hk'⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, hi', hk'⟩)))
    · rintro (⟨rfl, hi, hk, hne⟩ | ⟨rfl, hi, hk⟩ | ⟨rfl, hi, hk⟩ | ⟨rfl, hi, hk⟩ | ⟨rfl, hi, hk⟩)
      · exact Or.inl (Or.inl (Or.inl (Or.inl ⟨i, hi, k, ⟨hk, hne⟩, rfl, rfl, rfl⟩)))
      · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨i, hi, k, hk, rfl, rfl, rfl⟩)))
      · exact Or.inl (Or.inl (Or.inr ⟨i, hi, k, hk, rfl, rfl, rfl⟩))
      · exact Or.inl (Or.inr ⟨i, hi, k, hk, rfl, rfl, rfl⟩)
      · exact Or.inr ⟨i, hi, k, hk, rfl, rfl, rfl⟩

/-- `costTableGet` on `tutteGadgetInst x` evaluates directly to `tutteEdgeCost`. -/
theorem costTableGet_tutteGadgetInst (x : NDDSBase)
    (u v : Fin (tutteGadgetInst x).cost.length) :
    costTableGet (tutteGadgetInst x).cost u.1 v.1 =
      tutteEdgeCost x ((tutteNodes x)[u.1]'(by simpa [tutteGadgetInst] using u.2))
        ((tutteNodes x)[v.1]'(by simpa [tutteGadgetInst] using v.2)) := by
  have hu : u.1 < (tutteNodes x).length := by simpa [tutteGadgetInst] using u.2
  have hv : v.1 < (tutteNodes x).length := by simpa [tutteGadgetInst] using v.2
  have hget : ∀ (a b : ℕ) (ha : a < (tutteNodes x).length) (hb : b < (tutteNodes x).length),
      (((tutteNodes x).map fun p ↦ (tutteNodes x).map fun q ↦ tutteEdgeCost x p q).getD a []).getD
        b none = tutteEdgeCost x ((tutteNodes x)[a]'ha) ((tutteNodes x)[b]'hb) := by
    intro a b ha hb
    rw [List.getD_eq_getElem ((tutteNodes x).map _) [] (by simpa using ha), List.getElem_map,
      List.getD_eq_getElem ((tutteNodes x).map _) none (by simpa using hb), List.getElem_map]
  unfold tutteGadgetInst; dsimp only
  by_cases hle : u.1 ≤ v.1
  · rw [costTableGet_of_le _ hle]; exact hget u.1 v.1 hu hv
  · rw [costTableGet_of_gt _ (by omega), hget v.1 u.1 hv hu, tutteEdgeCost_symm]

/-- Adjacency in `pmGraph (tutteGadgetInst x)` is equivalent to `(tutteEdgeCost ...).isSome`. -/
theorem pmGraph_tutteGadgetInst_adj (x : NDDSBase)
    (u v : Fin (tutteGadgetInst x).cost.length) :
    (pmGraph (tutteGadgetInst x)).Adj u v ↔
      (tutteEdgeCost x ((tutteNodes x)[u.1]'(by simpa [tutteGadgetInst] using u.2))
        ((tutteNodes x)[v.1]'(by simpa [tutteGadgetInst] using v.2))).isSome = true := by
  rw [pmGraph_adj_iff, costTableGet_tutteGadgetInst]
  constructor
  · exact fun h ↦ h.2
  · intro h
    refine ⟨fun heq ↦ ?_, h⟩
    subst heq
    rw [tutteEdgeCost_self] at h
    cases h

/-- Helper: construct a perfect matching subgraph from a fixed-point-free adjacent involution `f`
on `pmGraph inst`, together with the doubled cost formula. -/
theorem hasPerfectMatchingOfCostLe_of_involution (inst : MinWeightPMInst)
    (f : Fin inst.cost.length → Fin inst.cost.length)
    (hinv : Function.Involutive f)
    (hadj : ∀ u, (pmGraph inst).Adj u (f u))
    (hcost : (∑ u : Fin inst.cost.length, pmEdgeWeight inst s(u, f u)) ≤ 2 * inst.budget) :
    HasPerfectMatchingOfCostLe inst := by
  classical
  let M : (pmGraph inst).Subgraph :=
    { verts := Set.univ
      Adj := fun u v ↦ v = f u
      adj_sub := fun {u v} h ↦ h ▸ hadj u
      edge_vert := fun _ ↦ Set.mem_univ _
      symm := ⟨fun {u v} h ↦ by rw [h, hinv u]⟩ }
  have hM : M.IsPerfectMatching := by
    refine ⟨?_, fun _ ↦ Set.mem_univ _⟩
    intro u _
    refine ⟨f u, rfl, fun w hw ↦ hw⟩
  -- Compute `2 * pmSubgraphCost inst M = ∑ u, pmEdgeWeight inst s(u, f u)` directly:
  have hsumM : 2 * pmSubgraphCost inst M =
      ∑ u : Fin inst.cost.length, pmEdgeWeight inst s(u, f u) := by
    have hbij : ∀ u : Fin inst.cost.length, s(u, f u) ∈ M.edgeSet.toFinset := fun u ↦ by
      rw [Set.mem_toFinset, SimpleGraph.Subgraph.mem_edgeSet]
    have h2 : ∑ u : Fin inst.cost.length, pmEdgeWeight inst s(u, f u) =
        ∑ e ∈ M.edgeSet.toFinset, ∑ u ∈ Finset.univ.filter (fun u ↦ s(u, f u) = e),
          pmEdgeWeight inst e := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun u ↦ s(u, f u)) (fun u _ ↦ hbij u)]
      refine Finset.sum_congr rfl fun e _ ↦ Finset.sum_congr rfl fun u hu ↦ ?_
      rw [(Finset.mem_filter.mp hu).2]
    rw [h2, pmSubgraphCost_eq, Finset.mul_sum]
    refine (Finset.sum_congr rfl fun e he ↦ ?_).symm
    rw [Set.mem_toFinset] at he
    induction e using Sym2.ind with
    | _ a b =>
      rw [SimpleGraph.Subgraph.mem_edgeSet] at he
      have hab : b = f a := he
      have hne : a ≠ b := hab ▸ (hadj a).ne
      have hfib : (Finset.univ.filter fun u : Fin inst.cost.length ↦ s(u, f u) = s(a, b)) =
          {a, b} := by
        ext u
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, Sym2.eq_iff]
        constructor
        · rintro (⟨rfl, _⟩ | ⟨rfl, _⟩)
          · exact Or.inl rfl
          · exact Or.inr rfl
        · rintro (rfl | rfl)
          · exact Or.inl ⟨rfl, hab.symm⟩
          · exact Or.inr ⟨rfl, by rw [hab, hinv a]⟩
      rw [hfib, Finset.sum_pair hne]; ring
  rw [hasPerfectMatchingOfCostLe_iff]
  exact ⟨M, hM, by omega⟩

/-- Helper: `2 * modCost G' G γ = ∑_{(i,j), i≠j, G'≠G} γ(i,j)` in `ENNReal`. -/
theorem two_mul_modCost_eq_sum_ordered {n : ℕ} (G' G : SimpleGraph (Fin n))
    [DecidableRel G'.Adj] [DecidableRel G.Adj] (γ : Sym2 (Fin n) → ENNReal) :
    2 * modCost G' G γ =
      ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦
          p.1 ≠ p.2 ∧ (G'.Adj p.1 p.2 ↔ ¬ G.Adj p.1 p.2)), γ s(p.1, p.2) := by
  classical
  let E : Finset (Sym2 (Fin n)) := symmDiff G'.edgeFinset G.edgeFinset
  let P : Finset (Fin n × Fin n) := Finset.univ.filter fun p : Fin n × Fin n ↦
    p.1 ≠ p.2 ∧ (G'.Adj p.1 p.2 ↔ ¬ G.Adj p.1 p.2)
  have hmaps : ∀ p ∈ P, s(p.1, p.2) ∈ E := by
    intro p hp
    simp only [P, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    simp only [E, Finset.mem_symmDiff, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
    by_cases h : G'.Adj p.1 p.2
    · exact Or.inl ⟨h, hp.2.mp h⟩
    · exact Or.inr ⟨by by_contra hG; exact h (hp.2.mpr hG), h⟩
  have hfib : ∀ e ∈ E,
      (∑ p ∈ P.filter (fun p ↦ s(p.1, p.2) = e), γ s(p.1, p.2)) = 2 * γ e := by
    intro e he
    simp only [E, Finset.mem_symmDiff, SimpleGraph.mem_edgeFinset] at he
    induction e using Sym2.ind with
    | _ a b =>
      simp only [SimpleGraph.mem_edgeSet] at he
      have hne : a ≠ b := by
        rcases he with ⟨h1, _⟩ | ⟨h2, _⟩
        · exact h1.ne
        · exact h2.ne
      have hdiff : G'.Adj a b ↔ ¬ G.Adj a b := by
        rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact ⟨fun _ ↦ h2, fun _ ↦ h1⟩
        · exact ⟨fun h ↦ absurd h h2, fun h ↦ absurd h1 h⟩
      have hset : P.filter (fun p ↦ s(p.1, p.2) = s(a, b)) = {(a, b), (b, a)} := by
        ext ⟨x, y⟩
        simp only [P, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, Sym2.eq_iff, Prod.mk.injEq]
        constructor
        · rintro ⟨_, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
          · exact Or.inl ⟨rfl, rfl⟩
          · exact Or.inr ⟨rfl, rfl⟩
        · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · exact ⟨⟨hne, hdiff⟩, Or.inl ⟨rfl, rfl⟩⟩
          · exact ⟨⟨hne.symm, by simpa only [G'.adj_comm, G.adj_comm] using hdiff⟩,
              Or.inr ⟨rfl, rfl⟩⟩
      have hpairNe : (a, b) ≠ (b, a) := fun h ↦ hne (Prod.mk.inj h).1
      rw [hset, Finset.sum_pair hpairNe, Sym2.eq_swap, two_mul]
  rw [modCost_eq_sum_symmDiff, Finset.mul_sum]
  symm
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun p : Fin n × Fin n ↦ s(p.1, p.2)) hmaps]
  exact Finset.sum_congr rfl hfib

/-- Any finite set carrying a fixed-point-free involution has even cardinality. -/
theorem even_card_of_involution_ne {α : Type*}
    (S : Finset α) (g : α → α)
    (hclosed : ∀ u ∈ S, g u ∈ S ∧ g (g u) = u ∧ g u ≠ u) :
    Even S.card := by
  classical
  induction hn : S.card using Nat.strong_induction_on generalizing S with
  | ind k ih =>
    by_cases hemp : S = ∅
    · rw [← hn, hemp]; simp
    · obtain ⟨u, hu⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
      obtain ⟨hgu, hgg, hne⟩ := hclosed u hu
      let S' := (S.erase u).erase (g u)
      have hguIn : g u ∈ S.erase u := Finset.mem_erase.mpr ⟨hne, hgu⟩
      have hcard' : S'.card + 2 = k := by
        have h1 := Finset.card_erase_add_one hguIn
        have h2 := Finset.card_erase_add_one hu
        dsimp only [S']; omega
      have hclosed' : ∀ v ∈ S', g v ∈ S' ∧ g (g v) = v ∧ g v ≠ v := by
        intro v hv
        simp only [S', Finset.mem_erase] at hv ⊢
        obtain ⟨hvNeGu, hvNeU, hvS⟩ := hv
        obtain ⟨hgvS, hggv, hgvNe⟩ := hclosed v hvS
        refine ⟨⟨fun h ↦ hvNeU (by rw [← hggv, h, hgg]),
            fun h ↦ hvNeGu (by rw [← hggv, h]), hgvS⟩, hggv, hgvNe⟩
      obtain ⟨m, hm⟩ := ih S'.card (by omega) S' hclosed' rfl
      exact ⟨m + 1, by omega⟩


end Papers.arxiv_2002_10627
