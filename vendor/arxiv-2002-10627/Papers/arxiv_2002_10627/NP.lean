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

public import CslibFrontier.Computability.Complexity.Classes.NP
public import Papers.arxiv_2002_10627.Encoding

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith

/-!
# Polynomial-Time Verifiers and `NP` Membership for NDDS and General Factor

Constructs polynomial-time checkers for the degree-set classes (`IsConcave`, `IsConvex`,
`IsSigmoid`), cost restrictions (`IsFixedGraph`, `IsFreeRemovalOnly`, `IsUnitAddFreeRemove`),
and the `NDDS` and `GeneralFactor` certificates, proving membership in `NP` for every decision
problem in Table 1 and Theorem 3.2 of `arXiv:2002.10627` (Section 3, line 635).
-/

public section

namespace Papers.arxiv_2002_10627

open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

/-! ### Polynomial-time checkers for degree-set and cost classes -/

/-- Executable check that a degree-set mask represents a downward-closed subset of `{0, …, n-1}`. -/
def isDownwardClosedBool (n : ℕ) (mask : List Bool) : Bool :=
  (List.range n).all fun a ↦
    (List.range n).all fun b ↦
      !decide (a ≤ b) || !mask.getD b false || mask.getD a false

/-- Executable check that a degree-set mask represents an upward-closed subset of `{0, …, n-1}`. -/
def isUpwardClosedBool (n : ℕ) (mask : List Bool) : Bool :=
  (List.range n).all fun a ↦
    (List.range n).all fun b ↦
      !decide (a ≤ b) || !mask.getD a false || mask.getD b false

/-- Executable check that a degree-set mask represents an interval in `{0, …, n-1}`. -/
def isIntervalBool (n : ℕ) (mask : List Bool) : Bool :=
  (List.range n).all fun a ↦
    (List.range n).all fun b ↦
      (List.range n).all fun c ↦
        !decide (a ≤ b) || !decide (b ≤ c) || !mask.getD a false || !mask.getD c false ||
          mask.getD b false

/-- Executable check for `NDDSBase.IsConcave`. -/
def isConcaveBool (x : NDDSBase) : Bool :=
  (List.range x.numPlayers).all fun i ↦ isDownwardClosedBool x.numPlayers (x.degSets.getD i [])

/-- Executable check for `NDDSBase.IsConvex`. -/
def isConvexBool (x : NDDSBase) : Bool :=
  (List.range x.numPlayers).all fun i ↦ isUpwardClosedBool x.numPlayers (x.degSets.getD i [])

/-- Executable check for `NDDSBase.IsSigmoid`. -/
def isSigmoidBool (x : NDDSBase) : Bool :=
  (List.range x.numPlayers).all fun i ↦ isIntervalBool x.numPlayers (x.degSets.getD i [])

/-- Executable check for `NDDSBase.IsFixedGraph`. -/
def isFixedGraphBool (x : NDDSBase) : Bool :=
  (List.range x.numPlayers).all fun u ↦
    (List.range x.numPlayers).all fun v ↦
      decide (u = v) || !(costTableGet x.cost u v).isSome

/-- Executable check for `NDDSBase.IsFreeRemovalOnly`. -/
def isFreeRemovalOnlyBool (x : NDDSBase) : Bool :=
  (List.range x.numPlayers).all fun u ↦
    (List.range x.numPlayers).all fun v ↦
      decide (u = v) ||
        if adjTableBool x.adj u v then
          (costTableGet x.cost u v).isSome && decide ((costTableGet x.cost u v).getD 0 = 0)
        else !(costTableGet x.cost u v).isSome

/-- Executable check for `NDDSBase.IsUnitAddFreeRemove`. -/
def isUnitAddFreeRemoveBool (x : NDDSBase) : Bool :=
  (List.range x.numPlayers).all fun u ↦
    (List.range x.numPlayers).all fun v ↦
      decide (u = v) ||
        if adjTableBool x.adj u v then
          (costTableGet x.cost u v).isSome && decide ((costTableGet x.cost u v).getD 0 = 0)
        else
          (costTableGet x.cost u v).isSome && decide ((costTableGet x.cost u v).getD 0 = 1)

/-- `isConcaveBool` decides `NDDSBase.IsConcave`. -/
theorem isConcaveBool_eq_true_iff (x : NDDSBase) :
    isConcaveBool x = true ↔ x.IsConcave := by
  simp only [isConcaveBool, isDownwardClosedBool, List.all_eq_true, List.mem_range,
    Bool.or_eq_true, Bool.not_eq_true',
    NDDSBase.isConcave_iff, isDownwardClosed_iff, NDDSBase.mem_degSet_iff]
  constructor
  · intro h i
    refine ⟨fun z hz ↦ hz.1, fun a b hab ⟨hblt, hb⟩ ↦ ⟨hab.trans_lt hblt, ?_⟩⟩
    have h0 := h i.1 i.2 a (hab.trans_lt hblt) b hblt
    simp only [decide_eq_false_iff_not, not_le, hb, Bool.true_eq_false, or_false] at h0
    exact h0.resolve_left (not_lt.mpr hab)
  · intro h i hi a ha b hb
    by_cases hab : a ≤ b
    · cases hbm : (x.degSets.getD i []).getD b false
      · exact Or.inl (Or.inr rfl)
      · exact Or.inr ((h ⟨i, hi⟩).2 a b hab ⟨hb, hbm⟩).2
    · exact Or.inl (Or.inl (decide_eq_false hab))

/-- `isConvexBool` decides `NDDSBase.IsConvex`. -/
theorem isConvexBool_eq_true_iff (x : NDDSBase) :
    isConvexBool x = true ↔ x.IsConvex := by
  simp only [isConvexBool, isUpwardClosedBool, List.all_eq_true, List.mem_range,
    Bool.or_eq_true, Bool.not_eq_true',
    NDDSBase.isConvex_iff, isUpwardClosed_iff, NDDSBase.mem_degSet_iff]
  constructor
  · intro h i
    refine ⟨fun z hz ↦ hz.1, fun a b hab hblt ⟨halt, ha⟩ ↦ ⟨hblt, ?_⟩⟩
    have h0 := h i.1 i.2 a halt b hblt
    simp only [decide_eq_false_iff_not, not_le, ha, Bool.true_eq_false, or_false] at h0
    exact h0.resolve_left (not_lt.mpr hab)
  · intro h i hi a ha b hb
    by_cases hab : a ≤ b
    · cases ham : (x.degSets.getD i []).getD a false
      · exact Or.inl (Or.inr rfl)
      · exact Or.inr ((h ⟨i, hi⟩).2 a b hab hb ⟨ha, ham⟩).2
    · exact Or.inl (Or.inl (decide_eq_false hab))

/-- `isSigmoidBool` decides `NDDSBase.IsSigmoid`. -/
theorem isSigmoidBool_eq_true_iff (x : NDDSBase) :
    isSigmoidBool x = true ↔ x.IsSigmoid := by
  simp only [isSigmoidBool, isIntervalBool, List.all_eq_true, List.mem_range,
    Bool.or_eq_true, Bool.not_eq_true',
    NDDSBase.isSigmoid_iff, isInterval_iff, NDDSBase.mem_degSet_iff]
  constructor
  · intro h i
    refine ⟨fun z hz ↦ hz.1, fun a b c hab hbc ⟨halt, ha⟩ ⟨hclt, hc⟩ ↦ ⟨hbc.trans_lt hclt, ?_⟩⟩
    have h0 := h i.1 i.2 a halt b (hbc.trans_lt hclt) c hclt
    simp only [decide_eq_false_iff_not, not_le, ha, hc, Bool.true_eq_false, or_false] at h0
    rcases h0 with (h1 | h2) | h3
    · exact (not_lt.mpr hab h1).elim
    · exact (not_lt.mpr hbc h2).elim
    · exact h3
  · intro h i hi a ha b hb c hc
    by_cases hab : a ≤ b
    · by_cases hbc : b ≤ c
      · cases ham : (x.degSets.getD i []).getD a false
        · exact Or.inl (Or.inl (Or.inr rfl))
        · cases hcm : (x.degSets.getD i []).getD c false
          · exact Or.inl (Or.inr rfl)
          · exact Or.inr ((h ⟨i, hi⟩).2 a b c hab hbc ⟨ha, ham⟩ ⟨hc, hcm⟩).2
      · exact Or.inl (Or.inl (Or.inl (Or.inr (decide_eq_false hbc))))
    · exact Or.inl (Or.inl (Or.inl (Or.inl (decide_eq_false hab))))

/-- `isFixedGraphBool` decides `NDDSBase.IsFixedGraph`. -/
theorem isFixedGraphBool_eq_true_iff (x : NDDSBase) :
    isFixedGraphBool x = true ↔ x.IsFixedGraph := by
  simp only [isFixedGraphBool, List.all_eq_true, List.mem_range, Bool.or_eq_true,
    decide_eq_true_eq, Bool.not_eq_true', Option.isSome_eq_false_iff, Option.isNone_iff_eq_none,
    NDDSBase.isFixedGraph_iff, NDDSBase.edgeCostOpt_eq]
  constructor
  · intro h u v huv
    have h0 := h u.1 u.2 v.1 v.2
    exact h0.resolve_left (fun heq ↦ huv (Fin.ext heq))
  · intro h u hu v hv
    by_cases heq : u = v
    · exact Or.inl heq
    · exact Or.inr (h ⟨u, hu⟩ ⟨v, hv⟩ (fun hf ↦ heq (congrArg Fin.val hf)))

private theorem opt_eq_some_iff (o : Option ℕ) (k : ℕ) :
    (o.isSome && decide (o.getD 0 = k)) = true ↔ o = some k := by
  cases o <;> simp

/-- `isFreeRemovalOnlyBool` decides `NDDSBase.IsFreeRemovalOnly`. -/
theorem isFreeRemovalOnlyBool_eq_true_iff (x : NDDSBase) :
    isFreeRemovalOnlyBool x = true ↔ x.IsFreeRemovalOnly := by
  simp only [isFreeRemovalOnlyBool, List.all_eq_true, List.mem_range, Bool.or_eq_true,
    decide_eq_true_eq, NDDSBase.isFreeRemovalOnly_iff, NDDSBase.edgeCostOpt_eq]
  constructor
  · intro h u v huv
    have h0 := (h u.1 u.2 v.1 v.2).resolve_left (fun heq ↦ huv (Fin.ext heq))
    by_cases hadj : x.initGraph.Adj u v
    · have hb : adjTableBool x.adj u.1 v.1 = true := (adjTableBool_eq_true_iff x.adj u v).mpr hadj
      simp only [hadj, ↓reduceIte]
      simp only [hb, ↓reduceIte, opt_eq_some_iff] at h0
      exact h0
    · have hb : adjTableBool x.adj u.1 v.1 = false := by
        cases hval : adjTableBool x.adj u.1 v.1
        · rfl
        · exact (hadj ((adjTableBool_eq_true_iff x.adj u v).mp hval)).elim
      simp only [hadj, ↓reduceIte]
      simp only [hb, Bool.false_eq_true, ↓reduceIte, Bool.not_eq_true',
        Option.isSome_eq_false_iff, Option.isNone_iff_eq_none] at h0
      exact h0
  · intro h u hu v hv
    by_cases heq : u = v
    · exact Or.inl heq
    · right
      have h0 := h ⟨u, hu⟩ ⟨v, hv⟩ (fun hf ↦ heq (congrArg Fin.val hf))
      cases hb : adjTableBool x.adj u v
      · have hnot : ¬ x.initGraph.Adj ⟨u, hu⟩ ⟨v, hv⟩ := fun hadj ↦ by
          have := (adjTableBool_eq_true_iff x.adj ⟨u, hu⟩ ⟨v, hv⟩).mpr hadj
          rw [hb] at this
          exact Bool.false_ne_true this
        simp only [hnot, ↓reduceIte] at h0
        simp [h0]
      · have hadj : x.initGraph.Adj ⟨u, hu⟩ ⟨v, hv⟩ :=
          (adjTableBool_eq_true_iff x.adj ⟨u, hu⟩ ⟨v, hv⟩).mp hb
        simp only [hadj, ↓reduceIte] at h0
        simp [h0]

/-- `isUnitAddFreeRemoveBool` decides `NDDSBase.IsUnitAddFreeRemove`. -/
theorem isUnitAddFreeRemoveBool_eq_true_iff (x : NDDSBase) :
    isUnitAddFreeRemoveBool x = true ↔ x.IsUnitAddFreeRemove := by
  simp only [isUnitAddFreeRemoveBool, List.all_eq_true, List.mem_range, Bool.or_eq_true,
    decide_eq_true_eq, NDDSBase.isUnitAddFreeRemove_iff, NDDSBase.edgeCostOpt_eq]
  constructor
  · intro h u v huv
    have h0 := (h u.1 u.2 v.1 v.2).resolve_left (fun heq ↦ huv (Fin.ext heq))
    by_cases hadj : x.initGraph.Adj u v
    · have hb : adjTableBool x.adj u.1 v.1 = true := (adjTableBool_eq_true_iff x.adj u v).mpr hadj
      simp only [hadj, ↓reduceIte]
      simp only [hb, ↓reduceIte, opt_eq_some_iff] at h0
      exact h0
    · have hb : adjTableBool x.adj u.1 v.1 = false := by
        cases hval : adjTableBool x.adj u.1 v.1
        · rfl
        · exact (hadj ((adjTableBool_eq_true_iff x.adj u v).mp hval)).elim
      simp only [hadj, ↓reduceIte]
      simp only [hb, Bool.false_eq_true, ↓reduceIte, opt_eq_some_iff] at h0
      exact h0
  · intro h u hu v hv
    by_cases heq : u = v
    · exact Or.inl heq
    · right
      have h0 := h ⟨u, hu⟩ ⟨v, hv⟩ (fun hf ↦ heq (congrArg Fin.val hf))
      cases hb : adjTableBool x.adj u v
      · have hnot : ¬ x.initGraph.Adj ⟨u, hu⟩ ⟨v, hv⟩ := fun hadj ↦ by
          have := (adjTableBool_eq_true_iff x.adj ⟨u, hu⟩ ⟨v, hv⟩).mpr hadj
          rw [hb] at this
          exact Bool.false_ne_true this
        simp only [hnot, ↓reduceIte] at h0
        simp [h0]
      · have hadj : x.initGraph.Adj ⟨u, hu⟩ ⟨v, hv⟩ :=
          (adjTableBool_eq_true_iff x.adj ⟨u, hu⟩ ⟨v, hv⟩).mp hb
        simp only [hadj, ↓reduceIte] at h0
        simp [h0]

/-- `isConcaveBool` is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_isConcaveBool :
    ComputableInPolyTime isConcaveBool encNDDSBase encBool := by
  unfold isConcaveBool isDownwardClosedBool; simp only [NDDSBase.numPlayers_eq]
  apply allWithInput (by fun_prop)
  apply allWithInput (by fun_prop)
  apply allWithInput (by fun_prop)
  fun_prop

/-- `isConvexBool` is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_isConvexBool :
    ComputableInPolyTime isConvexBool encNDDSBase encBool := by
  unfold isConvexBool isUpwardClosedBool; simp only [NDDSBase.numPlayers_eq]
  apply allWithInput (by fun_prop)
  apply allWithInput (by fun_prop)
  apply allWithInput (by fun_prop)
  fun_prop

/-- `isSigmoidBool` is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_isSigmoidBool :
    ComputableInPolyTime isSigmoidBool encNDDSBase encBool := by
  unfold isSigmoidBool isIntervalBool; simp only [NDDSBase.numPlayers_eq]
  apply allWithInput (by fun_prop)
  apply allWithInput (by fun_prop)
  apply allWithInput (by fun_prop)
  apply allWithInput (by fun_prop)
  fun_prop

private theorem cpt_nddsCostGet_pair :
    ComputableInPolyTime
      (fun q : (NDDSBase × ℕ) × ℕ ↦ costTableGet q.1.1.cost q.1.2 q.2)
      (encPair (encPair encNDDSBase encUnary) encUnary) (encOption encNat) :=
  computableInPolyTime_costTableGet.comp
    (show ComputableInPolyTime (fun q : (NDDSBase × ℕ) × ℕ ↦ ((q.1.1.cost, q.1.2), q.2)) _ _
      from by fun_prop)

private theorem cpt_nddsAdjBool_pair :
    ComputableInPolyTime
      (fun q : (NDDSBase × ℕ) × ℕ ↦ adjTableBool q.1.1.adj q.1.2 q.2)
      (encPair (encPair encNDDSBase encUnary) encUnary) encBool :=
  computableInPolyTime_adjTableBool.comp
    (show ComputableInPolyTime (fun q : (NDDSBase × ℕ) × ℕ ↦ ((q.1.1.adj, q.1.2), q.2)) _ _
      from by fun_prop)

private theorem cpt_allPairs_offDiag {P : (NDDSBase × ℕ) × ℕ → Bool}
    (hP : ComputableInPolyTime P (encPair (encPair encNDDSBase encUnary) encUnary) encBool) :
    ComputableInPolyTime
      (fun x : NDDSBase ↦
        (List.range x.adj.length).all fun u ↦
          (List.range x.adj.length).all fun v ↦ decide (u = v) || P ((x, u), v))
      encNDDSBase encBool := by
  apply allWithInput (by fun_prop)
  apply allWithInput (by fun_prop)
  exact bool_or.comp ((by fun_prop : ComputableInPolyTime
    (fun q : (NDDSBase × ℕ) × ℕ ↦ decide (q.1.2 = q.2)) _ encBool).prod hP)

/-- `isFixedGraphBool` is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_isFixedGraphBool :
    ComputableInPolyTime isFixedGraphBool encNDDSBase encBool := by
  unfold isFixedGraphBool
  simp only [NDDSBase.numPlayers_eq]
  exact cpt_allPairs_offDiag (bool_not.comp cpt_nddsCostGet_pair.optionIsSome)

/-- `isFreeRemovalOnlyBool` is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_isFreeRemovalOnlyBool :
    ComputableInPolyTime isFreeRemovalOnlyBool encNDDSBase encBool := by
  unfold isFreeRemovalOnlyBool
  simp only [NDDSBase.numPlayers_eq]
  have hg := cpt_nddsCostGet_pair
  have hzero := bool_and.comp
    (hg.optionIsSome.prod ((hg.optionGetDWithInput (const 0)).decide_eq' (const 0)))
  have hnone := bool_not.comp hg.optionIsSome
  exact cpt_allPairs_offDiag (ComputableInPolyTime.ite cpt_nddsAdjBool_pair hzero hnone)

/-- `isUnitAddFreeRemoveBool` is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_isUnitAddFreeRemoveBool :
    ComputableInPolyTime isUnitAddFreeRemoveBool encNDDSBase encBool := by
  unfold isUnitAddFreeRemoveBool
  simp only [NDDSBase.numPlayers_eq]
  have hg := cpt_nddsCostGet_pair
  have hzero := bool_and.comp
    (hg.optionIsSome.prod ((hg.optionGetDWithInput (const 0)).decide_eq' (const 0)))
  have hone := bool_and.comp
    (hg.optionIsSome.prod ((hg.optionGetDWithInput (const 0)).decide_eq' (const 1)))
  exact cpt_allPairs_offDiag (ComputableInPolyTime.ite cpt_nddsAdjBool_pair hzero hone)

/-! ### Certificate decoding and core `NDDS` verifier -/

/-- Read a modified graph on `Fin n` from the first `n * n` bits of a certificate `w`. -/
def certGraph (n : ℕ) (w : List Bool) : SimpleGraph (Fin n) :=
  SimpleGraph.fromRel fun u v : Fin n ↦ w.getD (u.1 * n + v.1) false = true

/-- Executable adjacency test for `certGraph`. -/
def certAdjBool (n : ℕ) (w : List Bool) (u v : ℕ) : Bool :=
  decide (u ≠ v) && (w.getD (u * n + v) false || w.getD (v * n + u) false)

/-- `certAdjBool` agrees with `(certGraph n w).Adj`. -/
theorem certAdjBool_eq_true_iff (n : ℕ) (w : List Bool) (u v : Fin n) :
    certAdjBool n w u.1 v.1 = true ↔ (certGraph n w).Adj u v := by
  simp [certAdjBool, certGraph, SimpleGraph.fromRel_adj, Fin.ext_iff]

/-- Decidable adjacency instance on `certGraph`. -/
instance instDecidableRelCertGraph (n : ℕ) (w : List Bool) :
    DecidableRel (certGraph n w).Adj := fun u v ↦
  decidable_of_iff (certAdjBool n w u.1 v.1 = true) (certAdjBool_eq_true_iff n w u v)

/-- Read the investing player set `I` from bits `n * n .. n * n + n - 1` of a certificate `w`. -/
def certInvestSet (n : ℕ) (w : List Bool) : Finset (Fin n) :=
  Finset.univ.filter fun i ↦ w.getD (n * n + i.1) false = true

/-- All unordered pairs `(u, v)` with `u < v < n` where `G'` and `certGraph n w` differ. -/
def diffPairs (x : NDDSBase) (w : List Bool) : List (ℕ × ℕ) :=
  (List.range x.numPlayers).flatMap fun u ↦
    ((List.range x.numPlayers).filter fun v ↦
      decide (u < v) && decide (adjTableBool x.adj u v ≠ certAdjBool x.numPlayers w u v)).map
        fun v ↦ (u, v)

/-- Executable check that the modification from `x.initGraph` to `certGraph x.numPlayers w`
has finite cost at most `x.budget` and that `certInvestSet x.numPlayers w` is a degree-set
equilibrium. -/
def nddsCoreCheck (x : NDDSBase) (w : List Bool) : Bool :=
  let n := x.numPlayers
  let diffs := diffPairs x w
  let costsOk := diffs.all fun e ↦ (costTableGet x.cost e.1 e.2).isSome
  let totalCost := (diffs.map fun e ↦ (costTableGet x.cost e.1 e.2).getD 0).sum
  let eqOk := (List.range n).all fun i ↦
    let deg := (List.range n).countP fun j ↦
      certAdjBool n w i j && w.getD (n * n + j) false
    decide (w.getD (n * n + i) false = (x.degSets.getD i []).getD deg false)
  costsOk && decide (totalCost ≤ x.budget) && eqOk

private theorem mem_diffPairs_iff (x : NDDSBase) (w : List Bool) (u v : ℕ) :
    (u, v) ∈ diffPairs x w ↔
      u < x.numPlayers ∧ v < x.numPlayers ∧ u < v ∧
        adjTableBool x.adj u v ≠ certAdjBool x.numPlayers w u v := by
  simp only [diffPairs, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range,
    Bool.and_eq_true, decide_eq_true_eq, Prod.mk.injEq]
  constructor
  · rintro ⟨a, ha, b, ⟨hb, hlt, hne⟩, rfl, rfl⟩
    exact ⟨ha, hb, hlt, hne⟩
  · rintro ⟨ha, hb, hlt, hne⟩
    exact ⟨u, ha, v, ⟨hb, hlt, hne⟩, rfl, rfl⟩

private theorem nodup_diffPairs (x : NDDSBase) (w : List Bool) :
    (diffPairs x w).Nodup := by
  unfold diffPairs
  refine List.nodup_flatMap.mpr ⟨fun u _ ↦ ?_, ?_⟩
  · exact (List.nodup_range.filter _).map fun a b h ↦ (Prod.mk.inj h).2
  · refine List.nodup_range.imp_of_mem fun {u v} _ _ huv p hp1 hp2 ↦ ?_
    simp only [List.mem_map] at hp1 hp2
    obtain ⟨_, _, rfl⟩ := hp1
    obtain ⟨_, _, h2⟩ := hp2
    exact huv (Prod.mk.inj h2).1.symm

private theorem sum_optCostToENNReal_le_iff {α : Type*} [DecidableEq α]
    {l : List α} (hnd : l.Nodup) (c : α → Option ℕ) (B : ℕ) :
    (∑ a ∈ l.toFinset, optCostToENNReal (c a)) ≤ (B : ENNReal) ↔
      (l.all fun a ↦ (c a).isSome) = true ∧ (l.map fun a ↦ (c a).getD 0).sum ≤ B := by
  induction l generalizing B with
  | nil => simp
  | cons a t ih =>
    obtain ⟨hat, htd⟩ := List.nodup_cons.mp hnd
    have hmem : a ∉ t.toFinset := by simpa using hat
    rw [List.toFinset_cons, Finset.sum_insert hmem]
    cases hc : c a with
    | none =>
      simp [optCostToENNReal_none, hc]
    | some v =>
      simp only [optCostToENNReal_some, List.all_cons, hc, Option.isSome_some, Bool.true_and,
        List.map_cons, Option.getD_some, List.sum_cons]
      constructor
      · intro hle
        have hv : v ≤ B := by
          have hv' : (v : ENNReal) ≤ (B : ENNReal) := le_trans le_self_add hle
          exact_mod_cast hv'
        have hrest : (∑ x ∈ t.toFinset, optCostToENNReal (c x)) ≤ ((B - v : ℕ) : ENNReal) := by
          have hcast : ((B - v : ℕ) : ENNReal) + (v : ENNReal) = (B : ENNReal) := by
            norm_cast
            omega
          rw [add_comm] at hle
          rw [← hcast] at hle
          exact (ENNReal.add_le_add_iff_right (ENNReal.natCast_ne_top v)).mp hle
        obtain ⟨hall, hsum⟩ := (ih htd (B - v)).mp hrest
        exact ⟨hall, by omega⟩
      · rintro ⟨hall, hsum⟩
        have hv : v ≤ B := by omega
        have hrest := (ih htd (B - v)).mpr ⟨hall, by omega⟩
        calc (v : ENNReal) + ∑ x ∈ t.toFinset, optCostToENNReal (c x)
            ≤ (v : ENNReal) + ((B - v : ℕ) : ENNReal) := add_le_add_right hrest _
          _ = (B : ENNReal) := by norm_cast; omega

private theorem modCost_eq_sum_lt {n : ℕ} (G' G : SimpleGraph (Fin n))
    [DecidableRel G'.Adj] [DecidableRel G.Adj] (γ : Sym2 (Fin n) → ENNReal) :
    modCost G' G γ =
      ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦
          p.1 < p.2 ∧ (G'.Adj p.1 p.2 ↔ ¬ G.Adj p.1 p.2)),
        γ s(p.1, p.2) := by
  classical
  rw [modCost_eq_sum_symmDiff]
  symm
  refine Finset.sum_nbij (fun p : Fin n × Fin n ↦ s(p.1, p.2)) ?_ ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    rw [Finset.mem_symmDiff]
    simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
    tauto
  · intro p hp q hq heq
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hp hq
    rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Prod.ext h1 h2
    · exfalso
      rw [h1, h2] at hp
      exact lt_asymm hp.1 hq.1
  · intro e he
    rw [Finset.mem_coe, Finset.mem_symmDiff] at he
    induction e using Sym2.ind with
    | _ u v =>
      simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he
      have huv : u ≠ v := by
        rcases he with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact h1.ne
        · exact h1.ne
      rcases lt_or_gt_of_ne huv with hlt | hgt
      · refine ⟨(u, v), ?_, rfl⟩
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨hlt, by tauto⟩
      · refine ⟨(v, u), ?_, Sym2.eq_swap⟩
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
        have h1 : G'.Adj v u ↔ G'.Adj u v := ⟨fun h ↦ h.symm, fun h ↦ h.symm⟩
        have h2 : G.Adj v u ↔ G.Adj u v := ⟨fun h ↦ h.symm, fun h ↦ h.symm⟩
        exact ⟨hgt, by tauto⟩
  · intro _ _; rfl

private theorem modCost_certGraph_iff (x : NDDSBase) (w : List Bool) :
    modCost x.initGraph (certGraph x.numPlayers w) x.edgeCost ≤ (x.budget : ENNReal) ↔
      ((diffPairs x w).all fun e ↦ (costTableGet x.cost e.1 e.2).isSome) = true ∧
        ((diffPairs x w).map fun e ↦ (costTableGet x.cost e.1 e.2).getD 0).sum ≤ x.budget := by
  classical
  rw [← sum_optCostToENNReal_le_iff (nodup_diffPairs x w)
      (fun e ↦ costTableGet x.cost e.1 e.2) x.budget]
  rw [modCost_eq_sum_lt]
  have hsum :
      (∑ p ∈ Finset.univ.filter (fun p : Fin x.numPlayers × Fin x.numPlayers ↦
          p.1 < p.2 ∧ (x.initGraph.Adj p.1 p.2 ↔ ¬ (certGraph x.numPlayers w).Adj p.1 p.2)),
        x.edgeCost s(p.1, p.2)) =
      ∑ e ∈ (diffPairs x w).toFinset, optCostToENNReal (costTableGet x.cost e.1 e.2) := by
    refine Finset.sum_nbij (fun p : Fin x.numPlayers × Fin x.numPlayers ↦ (p.1.1, p.2.1))
      ?_ ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      rw [List.mem_toFinset, mem_diffPairs_iff]
      refine ⟨p.1.2, p.2.2, hp.1, ?_⟩
      intro heq
      have h1 := adjTableBool_eq_true_iff x.adj p.1 p.2
      have h2 := certAdjBool_eq_true_iff x.numPlayers w p.1 p.2
      rw [heq] at h1
      have hiff : x.initGraph.Adj p.1 p.2 ↔ (certGraph x.numPlayers w).Adj p.1 p.2 :=
        h1.symm.trans h2
      tauto
    · intro p _ q _ heq
      simp only [Prod.mk.injEq] at heq
      exact Prod.ext (Fin.ext heq.1) (Fin.ext heq.2)
    · intro e he
      rw [Finset.mem_coe, List.mem_toFinset, mem_diffPairs_iff] at he
      obtain ⟨hu, hv, hlt, hne⟩ := he
      refine ⟨(⟨e.1, hu⟩, ⟨e.2, hv⟩), ?_, rfl⟩
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def]
      refine ⟨hlt, ?_⟩
      have h1 := adjTableBool_eq_true_iff x.adj ⟨e.1, hu⟩ ⟨e.2, hv⟩
      have h2 := certAdjBool_eq_true_iff x.numPlayers w ⟨e.1, hu⟩ ⟨e.2, hv⟩
      cases hb1 : adjTableBool x.adj e.1 e.2 <;>
        cases hb2 : certAdjBool x.numPlayers w e.1 e.2 <;> simp_all
    · intro p _
      simp [NDDSBase.edgeCost_mk, NDDSBase.edgeCostOpt_eq]
  rw [hsum]

private theorem countP_certInvest_eq_investingNeighbors (n : ℕ) (w : List Bool) (i : Fin n) :
    ((List.range n).countP fun j ↦ certAdjBool n w i.1 j && w.getD (n * n + j) false) =
      investingNeighbors (certGraph n w) (certInvestSet n w) i := by
  classical
  rw [investingNeighbors_eq_card_filter]
  unfold certInvestSet
  rw [List.countP_eq_length_filter]
  have h1 : ((List.range n).filter fun j ↦
      certAdjBool n w i.1 j && w.getD (n * n + j) false).length =
      ((Finset.range n).filter fun j ↦
        certAdjBool n w i.1 j = true ∧ w.getD (n * n + j) false = true).card := by
    rw [← List.toFinset_card_of_nodup (List.nodup_range.filter _)]
    congr 1
    ext j
    simp [List.mem_toFinset, Bool.and_eq_true]
  rw [h1]
  refine Finset.card_bij (fun j hj ↦ ⟨j, Finset.mem_range.mp (Finset.mem_filter.mp hj).1⟩)
    ?_ ?_ ?_
  · intro j hj
    obtain ⟨hjlt, hadj, hmem⟩ := Finset.mem_filter.mp hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨hmem, (certAdjBool_eq_true_iff n w i ⟨j, Finset.mem_range.mp hjlt⟩).mp hadj⟩
  · intro a _ b _ hab
    exact congrArg Fin.val hab
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    refine ⟨j.1, ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨j.2, (certAdjBool_eq_true_iff n w i j).mpr hj.2, hj.1⟩

/-- `nddsCoreCheck x w = true` iff `certGraph` and `certInvestSet` form a valid budget-respecting
degree-set equilibrium for `x`. -/
theorem nddsCoreCheck_eq_true_iff (x : NDDSBase) (w : List Bool) :
    nddsCoreCheck x w = true ↔
      modCost x.initGraph (certGraph x.numPlayers w) x.edgeCost ≤ (x.budget : ENNReal) ∧
        IsDegreeSetEquilibrium (certGraph x.numPlayers w) x.degSet
          (certInvestSet x.numPlayers w) := by
  unfold nddsCoreCheck
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  rw [← modCost_certGraph_iff x w]
  refine and_congr_right fun _ ↦ ?_
  simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq]
  rw [isDegreeSetEquilibrium_iff]
  constructor
  · intro h
    constructor <;> intro i hi
    · have hi' := h i.1 i.2
      rw [countP_certInvest_eq_investingNeighbors] at hi'
      have hw : w.getD (x.numPlayers * x.numPlayers + i.1) false = true :=
        (Finset.mem_filter.mp hi).2
      rw [NDDSBase.mem_degSet_iff]
      exact ⟨(investingNeighbors_lt_card _ _ i).trans_eq (Fintype.card_fin x.numPlayers),
        (hw ▸ hi').symm⟩
    · have hi' := h i.1 i.2
      rw [countP_certInvest_eq_investingNeighbors] at hi'
      have hw : w.getD (x.numPlayers * x.numPlayers + i.1) false = false := by
        simp only [certInvestSet, Finset.mem_filter, Finset.mem_univ, true_and] at hi
        cases hval : w.getD (x.numPlayers * x.numPlayers + i.1) false <;> simp_all
      rw [NDDSBase.mem_degSet_iff]
      rintro ⟨_, hdeg⟩
      rw [hw, hdeg] at hi'
      exact Bool.false_ne_true hi'
  · rintro ⟨hin, hout⟩ i hi
    let fi : Fin x.numPlayers := ⟨i, hi⟩
    change w.getD (x.numPlayers * x.numPlayers + fi.1) false =
      (x.degSets.getD fi.1 []).getD
        ((List.range x.numPlayers).countP fun j ↦
          certAdjBool x.numPlayers w fi.1 j && w.getD (x.numPlayers * x.numPlayers + j) false)
        false
    rw [countP_certInvest_eq_investingNeighbors]
    cases hw : w.getD (x.numPlayers * x.numPlayers + fi.1) false
    · have hnot : fi ∉ certInvestSet x.numPlayers w := by
        simp only [certInvestSet, Finset.mem_filter, Finset.mem_univ, true_and, hw]
        exact Bool.false_ne_true
      have hnd := hout fi hnot
      rw [NDDSBase.mem_degSet_iff] at hnd
      have hlt : investingNeighbors (certGraph x.numPlayers w) (certInvestSet x.numPlayers w) fi <
          x.numPlayers :=
        (investingNeighbors_lt_card _ _ fi).trans_eq (Fintype.card_fin x.numPlayers)
      cases hdeg : (x.degSets.getD fi.1 []).getD
          (investingNeighbors (certGraph x.numPlayers w) (certInvestSet x.numPlayers w) fi) false
      · rfl
      · exact (hnd ⟨hlt, hdeg⟩).elim
    · have hmem : fi ∈ certInvestSet x.numPlayers w := by
        simp only [certInvestSet, Finset.mem_filter, Finset.mem_univ, true_and, hw]
      have hd := (NDDSBase.mem_degSet_iff x fi _).mp (hin fi hmem)
      exact hd.2.symm

/-- Encode a graph `G` and investing set `I` on `Fin n` into a certificate bitstring of length
`n * n + n`. -/
def encodeCert {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (I : Finset (Fin n)) : List Bool :=
  ((List.range (n * n)).map fun k ↦
    if h : k / n < n ∧ k % n < n then decide (G.Adj ⟨k / n, h.1⟩ ⟨k % n, h.2⟩) else false) ++
  ((List.range n).map fun i ↦
    if h : i < n then decide (⟨i, h⟩ ∈ I) else false)

private theorem length_encodeCert {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (I : Finset (Fin n)) : (encodeCert G I).length = n * n + n := by
  simp [encodeCert]

private theorem getD_encodeCert_edge {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (I : Finset (Fin n)) (a b : Fin n) :
    (encodeCert G I).getD (a.1 * n + b.1) false = decide (G.Adj a b) := by
  have hn : 0 < n := Nat.pos_of_ne_zero (by intro h; have := a.2; omega)
  have hlt : a.1 * n + b.1 < n * n := by nlinarith [a.2, b.2]
  have hdiv : (a.1 * n + b.1) / n = a.1 := by
    rw [Nat.mul_comm, Nat.mul_add_div hn, Nat.div_eq_of_lt b.2, Nat.add_zero]
  have hmod : (a.1 * n + b.1) % n = b.1 := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt b.2]
  rw [encodeCert, List.getD_eq_getElem _ _ (by simp; omega)]
  rw [List.getElem_append_left (by simp [hlt])]
  simp only [List.getElem_map, List.getElem_range, hdiv, hmod, a.2, b.2, and_self, ↓reduceDIte,
    Fin.eta]

private theorem getD_encodeCert_invest {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (I : Finset (Fin n)) (i : Fin n) :
    (encodeCert G I).getD (n * n + i.1) false = decide (i ∈ I) := by
  rw [encodeCert, List.getD_eq_getElem _ _ (by simp [i.2])]
  rw [List.getElem_append_right (by simp)]
  simp only [List.length_map, List.length_range, Nat.add_sub_cancel_left, List.getElem_map,
    List.getElem_range, i.2, ↓reduceDIte, Fin.eta]

private theorem certGraph_encodeCert {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (I : Finset (Fin n)) : certGraph n (encodeCert G I) = G := by
  ext u v
  rw [certGraph, SimpleGraph.fromRel_adj, getD_encodeCert_edge, getD_encodeCert_edge]
  simp only [decide_eq_true_eq]
  exact ⟨fun ⟨_, h⟩ ↦ h.elim id SimpleGraph.Adj.symm, fun h ↦ ⟨h.ne, Or.inl h⟩⟩

private theorem certInvestSet_encodeCert {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (I : Finset (Fin n)) : certInvestSet n (encodeCert G I) = I := by
  ext i
  rw [certInvestSet, Finset.mem_filter]
  simp only [Finset.mem_univ, true_and, getD_encodeCert_invest, decide_eq_true_eq]

private theorem computableInPolyTime_certAdjBool :
    ComputableInPolyTime
      (fun p : ((ℕ × List Bool) × ℕ) × ℕ ↦ certAdjBool p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair encUnary encBits) encUnary) encUnary) encBool := by
  unfold certAdjBool
  have h1 : ComputableInPolyTime
      (fun p : ((ℕ × List Bool) × ℕ) × ℕ ↦
        p.1.1.2.getD (p.1.2 * p.1.1.1 + p.2) false)
      (encPair (encPair (encPair encUnary encBits) encUnary) encUnary) encBool :=
    bitsGetDWithInput (by fun_prop) (by fun_prop) false
  have h2 : ComputableInPolyTime
      (fun p : ((ℕ × List Bool) × ℕ) × ℕ ↦
        p.1.1.2.getD (p.2 * p.1.1.1 + p.1.2) false)
      (encPair (encPair (encPair encUnary encBits) encUnary) encUnary) encBool :=
    bitsGetDWithInput (by fun_prop) (by fun_prop) false
  exact bool_and.comp ((by fun_prop : ComputableInPolyTime
    (fun p : ((ℕ × List Bool) × ℕ) × ℕ ↦ decide (p.1.2 ≠ p.2)) _ encBool).prod
      (bool_or.comp (h1.prod h2)))

private theorem computableInPolyTime_diffPairs :
    ComputableInPolyTime (fun p : NDDSBase × List Bool ↦ diffPairs p.1 p.2)
      (encPair encNDDSBase encBits) (encList (encPair encUnary encUnary)) := by
  unfold diffPairs; simp only [NDDSBase.numPlayers_eq]
  apply flatMapWithInput (by fun_prop)
  apply mapWithInput
  · apply filterWithInput (by fun_prop)
    have h1 : ComputableInPolyTime
        (fun q : ((NDDSBase × List Bool) × ℕ) × ℕ ↦ adjTableBool q.1.1.1.adj q.1.2 q.2)
        (encPair (encPair (encPair encNDDSBase encBits) encUnary) encUnary) encBool :=
      computableInPolyTime_adjTableBool.comp
        (show ComputableInPolyTime
          (fun q : ((NDDSBase × List Bool) × ℕ) × ℕ ↦ ((q.1.1.1.adj, q.1.2), q.2)) _ _ from by
            fun_prop)
    have h2 : ComputableInPolyTime
        (fun q : ((NDDSBase × List Bool) × ℕ) × ℕ ↦
          certAdjBool q.1.1.1.adj.length q.1.1.2 q.1.2 q.2)
        (encPair (encPair (encPair encNDDSBase encBits) encUnary) encUnary) encBool :=
      computableInPolyTime_certAdjBool.comp
        (show ComputableInPolyTime
          (fun q : ((NDDSBase × List Bool) × ℕ) × ℕ ↦
            (((q.1.1.1.adj.length, q.1.1.2), q.1.2), q.2)) _ _ from by fun_prop)
    have hlt : ComputableInPolyTime
        (fun q : ((NDDSBase × List Bool) × ℕ) × ℕ ↦ decide (q.1.2 < q.2))
        (encPair (encPair (encPair encNDDSBase encBits) encUnary) encUnary) encBool := by
      fun_prop
    exact bool_and.comp (hlt.prod (bool_not.comp (h1.decide_eq' h2)))
  · fun_prop

/-- `nddsCoreCheck` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_nddsCoreCheck :
    ComputableInPolyTime (fun p : NDDSBase × List Bool ↦ nddsCoreCheck p.1 p.2)
      (encPair encNDDSBase encBits) encBool := by
  unfold nddsCoreCheck; simp only [NDDSBase.numPlayers_eq]
  have h1 : ComputableInPolyTime
      (fun p : NDDSBase × List Bool ↦
        (diffPairs p.1 p.2).all fun e ↦ (costTableGet p.1.cost e.1 e.2).isSome)
      (encPair encNDDSBase encBits) encBool := by
    apply allWithInput computableInPolyTime_diffPairs
    have hg : ComputableInPolyTime
        (fun q : (NDDSBase × List Bool) × (ℕ × ℕ) ↦ costTableGet q.1.1.cost q.2.1 q.2.2)
        (encPair (encPair encNDDSBase encBits) (encPair encUnary encUnary)) (encOption encNat) :=
      computableInPolyTime_costTableGet.comp
        (show ComputableInPolyTime
          (fun q : (NDDSBase × List Bool) × (ℕ × ℕ) ↦ ((q.1.1.cost, q.2.1), q.2.2)) _ _ from by
            fun_prop)
    exact hg.optionIsSome
  have h2 : ComputableInPolyTime
      (fun p : NDDSBase × List Bool ↦
        ((diffPairs p.1 p.2).map fun e ↦ (costTableGet p.1.cost e.1 e.2).getD 0).sum)
      (encPair encNDDSBase encBits) encNat := by
    have hm : ComputableInPolyTime
        (fun p : NDDSBase × List Bool ↦
          (diffPairs p.1 p.2).map fun e ↦ (costTableGet p.1.cost e.1 e.2).getD 0)
        (encPair encNDDSBase encBits) (encList encNat) := by
      apply mapWithInput computableInPolyTime_diffPairs
      have hg : ComputableInPolyTime
          (fun q : (NDDSBase × List Bool) × (ℕ × ℕ) ↦ costTableGet q.1.1.cost q.2.1 q.2.2)
          (encPair (encPair encNDDSBase encBits) (encPair encUnary encUnary)) (encOption encNat) :=
        computableInPolyTime_costTableGet.comp
          (show ComputableInPolyTime
            (fun q : (NDDSBase × List Bool) × (ℕ × ℕ) ↦ ((q.1.1.cost, q.2.1), q.2.2)) _ _ from by
              fun_prop)
      exact hg.optionGetDWithInput (const 0)
    exact binary_sum.comp hm
  have h3 : ComputableInPolyTime
      (fun p : NDDSBase × List Bool ↦
        decide (((diffPairs p.1 p.2).map fun e ↦ (costTableGet p.1.cost e.1 e.2).getD 0).sum ≤
          p.1.budget))
      (encPair encNDDSBase encBits) encBool :=
    binary_le.comp (h2.prod (computableInPolyTime_nddsBase_budget.comp (fst _ _)))
  have h4 : ComputableInPolyTime
      (fun p : NDDSBase × List Bool ↦
        (List.range p.1.adj.length).all fun i ↦
          let deg := (List.range p.1.adj.length).countP fun j ↦
            certAdjBool p.1.adj.length p.2 i j && p.2.getD (p.1.adj.length * p.1.adj.length + j)
              false
          decide (p.2.getD (p.1.adj.length * p.1.adj.length + i) false =
            (p.1.degSets.getD i []).getD deg false))
      (encPair encNDDSBase encBits) encBool := by
    apply allWithInput (by fun_prop)
    have hdeg : ComputableInPolyTime
        (fun q : (NDDSBase × List Bool) × ℕ ↦
          (List.range q.1.1.adj.length).countP fun j ↦
            certAdjBool q.1.1.adj.length q.1.2 q.2 j &&
              q.1.2.getD (q.1.1.adj.length * q.1.1.adj.length + j) false)
        (encPair (encPair encNDDSBase encBits) encUnary) encUnary := by
      apply countPWithInput (by fun_prop)
      have ha : ComputableInPolyTime
          (fun r : ((NDDSBase × List Bool) × ℕ) × ℕ ↦
            certAdjBool r.1.1.1.adj.length r.1.1.2 r.1.2 r.2)
          (encPair (encPair (encPair encNDDSBase encBits) encUnary) encUnary) encBool :=
        computableInPolyTime_certAdjBool.comp
          (show ComputableInPolyTime
            (fun r : ((NDDSBase × List Bool) × ℕ) × ℕ ↦
              (((r.1.1.1.adj.length, r.1.1.2), r.1.2), r.2)) _ _ from by fun_prop)
      have hb : ComputableInPolyTime
          (fun r : ((NDDSBase × List Bool) × ℕ) × ℕ ↦
            r.1.1.2.getD (r.1.1.1.adj.length * r.1.1.1.adj.length + r.2) false)
          (encPair (encPair (encPair encNDDSBase encBits) encUnary) encUnary) encBool :=
        bitsGetDWithInput (by fun_prop) (by fun_prop) false
      exact bool_and.comp (ha.prod hb)
    have hmask : ComputableInPolyTime
        (fun q : (NDDSBase × List Bool) × ℕ ↦
          (q.1.1.degSets.getD q.2 []).getD
            ((List.range q.1.1.adj.length).countP fun j ↦
              certAdjBool q.1.1.adj.length q.1.2 q.2 j &&
                q.1.2.getD (q.1.1.adj.length * q.1.1.adj.length + j) false)
            false)
        (encPair (encPair encNDDSBase encBits) encUnary) encBool := by
      have hrow : ComputableInPolyTime
          (fun q : (NDDSBase × List Bool) × ℕ ↦ q.1.1.degSets.getD q.2 [])
          (encPair (encPair encNDDSBase encBits) encUnary) (encList encBool) := by fun_prop
      exact (listGetD (encA := encBool) (encL := encList encBool) false).comp (hrow.prod hdeg)
    have hbit : ComputableInPolyTime
        (fun q : (NDDSBase × List Bool) × ℕ ↦
          q.1.2.getD (q.1.1.adj.length * q.1.1.adj.length + q.2) false)
        (encPair (encPair encNDDSBase encBits) encUnary) encBool :=
      bitsGetDWithInput (by fun_prop) (by fun_prop) false
    exact hbit.decide_eq' hmask
  exact bool_and.comp ((bool_and.comp (h1.prod h3)).prod h4)

private def padCert (w : List Bool) (N : ℕ) : List Bool :=
  w ++ List.replicate (N - w.length) false

private theorem getD_padCert (w : List Bool) (N k : ℕ) :
    (padCert w N).getD k false = w.getD k false := by
  unfold padCert
  by_cases hk : k < w.length
  · rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_left hk,
      List.getD_eq_getElem _ _ hk]
  · rw [List.getD_eq_default _ _ (not_lt.mp hk)]
    by_cases hk2 : k < (w ++ List.replicate (N - w.length) false).length
    · rw [List.getD_eq_getElem _ _ hk2, List.getElem_append_right (not_lt.mp hk)]
      simp
    · rw [List.getD_eq_default _ _ (not_lt.mp hk2)]

private theorem certGraph_padCert (n : ℕ) (w : List Bool) (N : ℕ) :
    certGraph n (padCert w N) = certGraph n w := by
  ext u v
  rw [certGraph, certGraph, SimpleGraph.fromRel_adj, SimpleGraph.fromRel_adj,
    getD_padCert, getD_padCert]

private theorem certInvestSet_padCert (n : ℕ) (w : List Bool) (N : ℕ) :
    certInvestSet n (padCert w N) = certInvestSet n w := by
  ext i
  rw [certInvestSet, certInvestSet, Finset.mem_filter, Finset.mem_filter, getD_padCert]

/-- Generic `NP` membership builder for `NDDS` languages whose base check is `nddsCoreCheck`. -/
theorem ndds_mem_NP {α : Type} {enc : α ↪ List Bool}
    (base : α → NDDSBase) (hbase : ComputableInPolyTime base enc encNDDSBase)
    (hlen : ∀ a, (base a).numPlayers ≤ (enc a).length)
    (instCheck : α → Bool) (hinst : ComputableInPolyTime instCheck enc encBool)
    (setCheck : α → List Bool → Bool)
    (hset : ComputableInPolyTime (fun p : α × List Bool ↦ setCheck p.1 p.2)
      (encPair enc encBits) encBool)
    (PInst : α → Prop) (X : (a : α) → Set (Finset (Fin (base a).numPlayers)))
    (hPInst : ∀ a, instCheck a = true ↔ PInst a)
    (hX : ∀ a w, setCheck a w = true ↔ certInvestSet (base a).numPlayers w ∈ X a) :
    {a : α | PInst a ∧ (base a).HasSolution (X a)} ∈ NP enc := by
  refine ⟨Polynomial.X ^ 2 + Polynomial.X,
    fun p ↦ instCheck p.1 && nddsCoreCheck (base p.1) p.2 && setCheck p.1 p.2,
    ?_, fun a ↦ ?_⟩
  · have h1 : ComputableInPolyTime (fun p : α × List Bool ↦ instCheck p.1)
        (encPair enc encBits) encBool := hinst.comp (fst _ _)
    have h2 : ComputableInPolyTime (fun p : α × List Bool ↦ nddsCoreCheck (base p.1) p.2)
        (encPair enc encBits) encBool :=
      computableInPolyTime_nddsCoreCheck.comp ((hbase.comp (fst _ _)).prod (snd _ _))
    exact bool_and.comp ((bool_and.comp (h1.prod h2)).prod hset)
  · simp only [Set.mem_ofPred_eq, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
      Bool.and_eq_true, hPInst, nddsCoreCheck_eq_true_iff, hX, NDDSBase.hasSolution_iff,
      hasNDDSDesign_iff]
    constructor
    · rintro ⟨hP, G, hcost, I, hIX, heq⟩
      classical
      let w0 := encodeCert G I
      let N := (enc a).length ^ 2 + (enc a).length
      have hn : (base a).numPlayers ≤ (enc a).length := hlen a
      have hw0len : w0.length ≤ N := by
        dsimp only [w0, N]
        rw [length_encodeCert]
        nlinarith
      have hGeq : certGraph (base a).numPlayers (padCert w0 N) = G := by
        rw [certGraph_padCert, certGraph_encodeCert]
      have hIeq : certInvestSet (base a).numPlayers (padCert w0 N) = I := by
        rw [certInvestSet_padCert, certInvestSet_encodeCert]
      refine ⟨padCert w0 N, ?_, ⟨hP, ?_⟩, ?_⟩
      · simp only [padCert, List.length_append, List.length_replicate, Nat.add_sub_of_le hw0len, N]
      · refine ⟨hGeq ▸ hcost, ?_⟩
        rw [hIeq]
        exact (isDegreeSetEquilibrium_congr hGeq (base a).degSet I).mpr heq
      · rwa [hIeq]
    · rintro ⟨w, -, ⟨hP, hcost, heq⟩, hIX⟩
      refine ⟨hP, certGraph (base a).numPlayers w, hcost,
        certInvestSet (base a).numPlayers w, hIX, ?_⟩
      exact (isDegreeSetEquilibrium_congr
        (inst₁ := instDecidableRelCertGraph (base a).numPlayers w)
        (inst₂ := Classical.decRel (certGraph (base a).numPlayers w).Adj)
        rfl (base a).degSet _).mp heq

/-! ### Factory `NP` lemmas for `all`, `=S`, `⊇ S`, and `≥ r` subclasses -/

private theorem nddsAll_mem_NP_of (instCheck : NDDSBase → Bool)
    (hinst : ComputableInPolyTime instCheck encNDDSBase encBool)
    (PInst : NDDSBase → Prop) (hP : ∀ x, instCheck x = true ↔ PInst x) :
    {x : NDDSBase | PInst x ∧ x.HasSolution psneAll} ∈ NP encNDDSBase :=
  ndds_mem_NP (enc := encNDDSBase) id (ComputableInPolyTime.id' (encIn := encNDDSBase))
    NDDSBase.numPlayers_le_encLength instCheck hinst
    (fun x w ↦ (List.range x.numPlayers).all fun i ↦ w.getD (x.numPlayers * x.numPlayers + i) false)
    (by
      simp only [NDDSBase.numPlayers_eq]
      apply allWithInput (by fun_prop)
      exact bitsGetDWithInput (by fun_prop) (by fun_prop) false)
    PInst (fun _ ↦ psneAll) hP (fun x w ↦ by
      simp only [List.all_eq_true, List.mem_range, mem_psneAll_iff,
        Finset.ext_iff, Finset.mem_univ, iff_true, certInvestSet, Finset.mem_filter, true_and]
      exact ⟨fun h i ↦ h i.1 i.2, fun h i hi ↦ h ⟨i, hi⟩⟩)

private theorem nddsExact_mem_NP_of (instCheck : NDDSSubsetInstance → Bool)
    (hinst : ComputableInPolyTime instCheck encNDDSSubsetInstance encBool)
    (PInst : NDDSSubsetInstance → Prop) (hP : ∀ x, instCheck x = true ↔ PInst x) :
    {x : NDDSSubsetInstance | PInst x ∧ x.base.HasSolution (psneExact x.targetSet)} ∈
      NP encNDDSSubsetInstance := by
  have hlenP : ComputableInPolyTime
      (fun p : NDDSSubsetInstance × List Bool ↦ p.1.base.adj.length)
      (encPair encNDDSSubsetInstance encBits) encUnary :=
    (length_list (encList encBool)).comp (computableInPolyTime_nddsSubset_adj.comp (fst _ _))
  exact ndds_mem_NP (enc := encNDDSSubsetInstance) NDDSSubsetInstance.base
    computableInPolyTime_nddsSubset_base NDDSSubsetInstance.numPlayers_le_encLength
    instCheck hinst
    (fun x w ↦ (List.range x.base.numPlayers).all fun i ↦
      decide (w.getD (x.base.numPlayers * x.base.numPlayers + i) false = x.target.getD i false))
    (by
      simp only [NDDSBase.numPlayers_eq]
      apply allWithInput (range.comp hlenP)
      have hlenQ : ComputableInPolyTime
          (fun q : (NDDSSubsetInstance × List Bool) × ℕ ↦ q.1.1.base.adj.length)
          (encPair (encPair encNDDSSubsetInstance encBits) encUnary) encUnary :=
        hlenP.comp (fst _ _)
      have hidx : ComputableInPolyTime
          (fun q : (NDDSSubsetInstance × List Bool) × ℕ ↦
            q.1.1.base.adj.length * q.1.1.base.adj.length + q.2)
          (encPair (encPair encNDDSSubsetInstance encBits) encUnary) encUnary :=
        unary_add.comp ((unary_mul.comp (hlenQ.prod hlenQ)).prod (snd _ _))
      have hb : ComputableInPolyTime
          (fun q : (NDDSSubsetInstance × List Bool) × ℕ ↦
            q.1.2.getD (q.1.1.base.adj.length * q.1.1.base.adj.length + q.2) false)
          (encPair (encPair encNDDSSubsetInstance encBits) encUnary) encBool :=
        bitsGetDWithInput ((snd _ _).comp (fst _ _)) hidx false
      have ht : ComputableInPolyTime
          (fun q : (NDDSSubsetInstance × List Bool) × ℕ ↦ q.1.1.target.getD q.2 false)
          (encPair (encPair encNDDSSubsetInstance encBits) encUnary) encBool :=
        listGetDWithInput (computableInPolyTime_nddsSubset_target.comp ((fst _ _).comp (fst _ _)))
          (snd _ _) false
      exact hb.decide_eq' ht)
    PInst (fun x ↦ psneExact x.targetSet) hP (fun x w ↦ by
      simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq, mem_psneExact_iff,
        Finset.ext_iff, certInvestSet, NDDSSubsetInstance.mem_targetSet_iff,
        Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro h i; rw [h i.1 i.2]
      · intro h i hi
        have := h ⟨i, hi⟩
        cases hb1 : w.getD (x.base.numPlayers * x.base.numPlayers + i) false <;>
          cases hb2 : x.target.getD i false <;> simp_all)

private theorem nddsSuperset_mem_NP_of (instCheck : NDDSSubsetInstance → Bool)
    (hinst : ComputableInPolyTime instCheck encNDDSSubsetInstance encBool)
    (PInst : NDDSSubsetInstance → Prop) (hP : ∀ x, instCheck x = true ↔ PInst x) :
    {x : NDDSSubsetInstance | PInst x ∧ x.base.HasSolution (psneSuperset x.targetSet)} ∈
      NP encNDDSSubsetInstance := by
  have hlenP : ComputableInPolyTime
      (fun p : NDDSSubsetInstance × List Bool ↦ p.1.base.adj.length)
      (encPair encNDDSSubsetInstance encBits) encUnary :=
    (length_list (encList encBool)).comp (computableInPolyTime_nddsSubset_adj.comp (fst _ _))
  exact ndds_mem_NP (enc := encNDDSSubsetInstance) NDDSSubsetInstance.base
    computableInPolyTime_nddsSubset_base NDDSSubsetInstance.numPlayers_le_encLength
    instCheck hinst
    (fun x w ↦ (List.range x.base.numPlayers).all fun i ↦
      !x.target.getD i false || w.getD (x.base.numPlayers * x.base.numPlayers + i) false)
    (by
      simp only [NDDSBase.numPlayers_eq]
      apply allWithInput (range.comp hlenP)
      have hlenQ : ComputableInPolyTime
          (fun q : (NDDSSubsetInstance × List Bool) × ℕ ↦ q.1.1.base.adj.length)
          (encPair (encPair encNDDSSubsetInstance encBits) encUnary) encUnary :=
        hlenP.comp (fst _ _)
      have hidx : ComputableInPolyTime
          (fun q : (NDDSSubsetInstance × List Bool) × ℕ ↦
            q.1.1.base.adj.length * q.1.1.base.adj.length + q.2)
          (encPair (encPair encNDDSSubsetInstance encBits) encUnary) encUnary :=
        unary_add.comp ((unary_mul.comp (hlenQ.prod hlenQ)).prod (snd _ _))
      have hb : ComputableInPolyTime
          (fun q : (NDDSSubsetInstance × List Bool) × ℕ ↦
            q.1.2.getD (q.1.1.base.adj.length * q.1.1.base.adj.length + q.2) false)
          (encPair (encPair encNDDSSubsetInstance encBits) encUnary) encBool :=
        bitsGetDWithInput ((snd _ _).comp (fst _ _)) hidx false
      have ht : ComputableInPolyTime
          (fun q : (NDDSSubsetInstance × List Bool) × ℕ ↦ !q.1.1.target.getD q.2 false)
          (encPair (encPair encNDDSSubsetInstance encBits) encUnary) encBool :=
        bool_not.comp (listGetDWithInput
          (computableInPolyTime_nddsSubset_target.comp ((fst _ _).comp (fst _ _))) (snd _ _) false)
      exact bool_or.comp (ht.prod hb))
    PInst (fun x ↦ psneSuperset x.targetSet) hP (fun x w ↦ by
      simp only [List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
        mem_psneSuperset_iff, Finset.subset_iff, certInvestSet,
        NDDSSubsetInstance.mem_targetSet_iff, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro h i hi
        have h0 := h i.1 i.2
        rw [hi] at h0
        exact h0.resolve_left (by simp)
      · intro h i hi
        cases ht : x.target.getD i false
        · exact Or.inl rfl
        · exact Or.inr (h (x := ⟨i, hi⟩) ht))

private theorem nddsAtLeast_mem_NP_of (instCheck : NDDSCardInstance → Bool)
    (hinst : ComputableInPolyTime instCheck encNDDSCardInstance encBool)
    (PInst : NDDSCardInstance → Prop) (hP : ∀ x, instCheck x = true ↔ PInst x) :
    {x : NDDSCardInstance | PInst x ∧ x.base.HasSolution (psneAtLeast x.threshold)} ∈
      NP encNDDSCardInstance := by
  have hlenP : ComputableInPolyTime
      (fun p : NDDSCardInstance × List Bool ↦ p.1.base.adj.length)
      (encPair encNDDSCardInstance encBits) encUnary :=
    (length_list (encList encBool)).comp (computableInPolyTime_nddsCard_adj.comp (fst _ _))
  exact ndds_mem_NP (enc := encNDDSCardInstance) NDDSCardInstance.base
    computableInPolyTime_nddsCard_base NDDSCardInstance.numPlayers_le_encLength
    instCheck hinst
    (fun x w ↦ decide (x.threshold ≤ (List.range x.base.numPlayers).countP fun i ↦
      w.getD (x.base.numPlayers * x.base.numPlayers + i) false))
    (by
      have hc : ComputableInPolyTime
          (fun p : NDDSCardInstance × List Bool ↦
            (List.range p.1.base.adj.length).countP fun i ↦
              p.2.getD (p.1.base.adj.length * p.1.base.adj.length + i) false)
          (encPair encNDDSCardInstance encBits) encUnary := by
        apply countPWithInput (range.comp hlenP)
        have hlenQ : ComputableInPolyTime
            (fun q : (NDDSCardInstance × List Bool) × ℕ ↦ q.1.1.base.adj.length)
            (encPair (encPair encNDDSCardInstance encBits) encUnary) encUnary :=
          hlenP.comp (fst _ _)
        have hidx : ComputableInPolyTime
            (fun q : (NDDSCardInstance × List Bool) × ℕ ↦
              q.1.1.base.adj.length * q.1.1.base.adj.length + q.2)
            (encPair (encPair encNDDSCardInstance encBits) encUnary) encUnary :=
          unary_add.comp ((unary_mul.comp (hlenQ.prod hlenQ)).prod (snd _ _))
        exact bitsGetDWithInput ((snd _ _).comp (fst _ _)) hidx false
      exact binary_le.comp
        ((computableInPolyTime_nddsCard_threshold.comp (fst _ _)).prod (unary_to_binary.comp hc)))
    PInst (fun x ↦ psneAtLeast x.threshold) hP (fun x w ↦ by
      simp only [decide_eq_true_eq, mem_psneAtLeast_iff]
      have hcard : ((List.range x.base.numPlayers).countP fun i ↦
          w.getD (x.base.numPlayers * x.base.numPlayers + i) false) =
          (certInvestSet x.base.numPlayers w).card := by
        rw [List.countP_eq_length_filter]
        have h1 : ((List.range x.base.numPlayers).filter fun i ↦
            w.getD (x.base.numPlayers * x.base.numPlayers + i) false).length =
            ((Finset.range x.base.numPlayers).filter fun i ↦
              w.getD (x.base.numPlayers * x.base.numPlayers + i) false = true).card := by
          rw [← List.toFinset_card_of_nodup (List.nodup_range.filter _)]
          congr 1; ext j; simp [List.mem_toFinset]
        rw [h1]
        refine Finset.card_bij (fun j hj ↦ ⟨j, Finset.mem_range.mp (Finset.mem_filter.mp hj).1⟩)
          (fun j hj ↦ by
            simp only [certInvestSet, Finset.mem_filter, Finset.mem_univ, true_and]
            exact (Finset.mem_filter.mp hj).2)
          (fun _ _ _ _ h ↦ congrArg Fin.val h)
          (fun j hj ↦ ⟨j.1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr j.2,
            (Finset.mem_filter.mp hj).2⟩, rfl⟩)
      rw [hcard])

/-! ### `NP` membership for `GeneralFactor` and all Table 1 `NDDS` languages -/

private theorem generalFactor_deg_eq (n : ℕ) (w : List Bool) (i : Fin n) :
    ((List.range n).countP fun j ↦ certAdjBool n w i.1 j) =
      (certGraph n w).degree i := by
  classical
  rw [SimpleGraph.degree, SimpleGraph.neighborFinset, List.countP_eq_length_filter]
  have h1 : ((List.range n).filter fun j ↦ certAdjBool n w i.1 j).length =
      ((Finset.range n).filter fun j ↦ certAdjBool n w i.1 j = true).card := by
    rw [← List.toFinset_card_of_nodup (List.nodup_range.filter _)]
    congr 1; ext j; simp [List.mem_toFinset]
  rw [h1]
  refine Finset.card_bij (fun j hj ↦ ⟨j, Finset.mem_range.mp (Finset.mem_filter.mp hj).1⟩)
    (fun j hj ↦ by
      rw [Set.mem_toFinset, SimpleGraph.mem_neighborSet]
      exact (certAdjBool_eq_true_iff n w i ⟨j, Finset.mem_range.mp (Finset.mem_filter.mp hj).1⟩).mp
        (Finset.mem_filter.mp hj).2)
    (fun _ _ _ _ h ↦ congrArg Fin.val h)
    (fun j hj ↦ by
      rw [Set.mem_toFinset, SimpleGraph.mem_neighborSet] at hj
      exact ⟨j.1, Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr j.2, (certAdjBool_eq_true_iff n w i j).mpr hj⟩, rfl⟩)

/-- `GeneralFactor` belongs to `NP` (Theorem 3.2). -/
theorem generalFactor_mem_NP : GeneralFactorLang ∈ NP encGeneralFactorInstance := by
  refine ⟨Polynomial.X ^ 2 + Polynomial.X,
    fun p ↦
      let n := p.1.adj.length
      ((List.range n).all fun u ↦ (List.range n).all fun v ↦
        !certAdjBool n p.2 u v || adjTableBool p.1.adj u v) &&
      ((List.range n).all fun i ↦
        (p.1.degSets.getD i []).getD ((List.range n).countP fun j ↦ certAdjBool n p.2 i j) false),
    ?_, fun x ↦ ?_⟩
  · have hlenP : ComputableInPolyTime
        (fun p : GeneralFactorInstance × List Bool ↦ p.1.adj.length)
        (encPair encGeneralFactorInstance encBits) encUnary :=
      (length_list (encList encBool)).comp (computableInPolyTime_generalFactor_adj.comp (fst _ _))
    have hsub : ComputableInPolyTime
        (fun p : GeneralFactorInstance × List Bool ↦
          (List.range p.1.adj.length).all fun u ↦ (List.range p.1.adj.length).all fun v ↦
            !certAdjBool p.1.adj.length p.2 u v || adjTableBool p.1.adj u v)
        (encPair encGeneralFactorInstance encBits) encBool := by
      apply allWithInput (range.comp hlenP)
      apply allWithInput (range.comp (hlenP.comp (fst _ _)))
      have hlenR : ComputableInPolyTime
          (fun r : ((GeneralFactorInstance × List Bool) × ℕ) × ℕ ↦ r.1.1.1.adj.length)
          (encPair (encPair (encPair encGeneralFactorInstance encBits) encUnary) encUnary)
          encUnary :=
        hlenP.comp ((fst _ _).comp (fst _ _))
      have hc : ComputableInPolyTime
          (fun r : ((GeneralFactorInstance × List Bool) × ℕ) × ℕ ↦
            certAdjBool r.1.1.1.adj.length r.1.1.2 r.1.2 r.2)
          (encPair (encPair (encPair encGeneralFactorInstance encBits) encUnary) encUnary)
          encBool :=
        computableInPolyTime_certAdjBool.comp
          (((hlenR.prod ((snd _ _).comp ((fst _ _).comp (fst _ _)))).prod
            ((snd _ _).comp (fst _ _))).prod (snd _ _))
      have ha : ComputableInPolyTime
          (fun r : ((GeneralFactorInstance × List Bool) × ℕ) × ℕ ↦
            adjTableBool r.1.1.1.adj r.1.2 r.2)
          (encPair (encPair (encPair encGeneralFactorInstance encBits) encUnary) encUnary)
          encBool :=
        computableInPolyTime_adjTableBool.comp
          (((computableInPolyTime_generalFactor_adj.comp
              ((fst _ _).comp ((fst _ _).comp (fst _ _)))).prod
            ((snd _ _).comp (fst _ _))).prod (snd _ _))
      exact bool_or.comp ((bool_not.comp hc).prod ha)
    have hdegAll : ComputableInPolyTime
        (fun p : GeneralFactorInstance × List Bool ↦
          (List.range p.1.adj.length).all fun i ↦
            (p.1.degSets.getD i []).getD
              ((List.range p.1.adj.length).countP fun j ↦ certAdjBool p.1.adj.length p.2 i j)
              false)
        (encPair encGeneralFactorInstance encBits) encBool := by
      apply allWithInput (range.comp hlenP)
      have hdeg : ComputableInPolyTime
          (fun q : (GeneralFactorInstance × List Bool) × ℕ ↦
            (List.range q.1.1.adj.length).countP fun j ↦ certAdjBool q.1.1.adj.length q.1.2 q.2 j)
          (encPair (encPair encGeneralFactorInstance encBits) encUnary) encUnary := by
        apply countPWithInput (range.comp (hlenP.comp (fst _ _)))
        have hlenR : ComputableInPolyTime
            (fun r : ((GeneralFactorInstance × List Bool) × ℕ) × ℕ ↦ r.1.1.1.adj.length)
            (encPair (encPair (encPair encGeneralFactorInstance encBits) encUnary) encUnary)
            encUnary :=
          hlenP.comp ((fst _ _).comp (fst _ _))
        exact computableInPolyTime_certAdjBool.comp
          (((hlenR.prod ((snd _ _).comp ((fst _ _).comp (fst _ _)))).prod
            ((snd _ _).comp (fst _ _))).prod (snd _ _))
      have hrow : ComputableInPolyTime
          (fun q : (GeneralFactorInstance × List Bool) × ℕ ↦ q.1.1.degSets.getD q.2 [])
          (encPair (encPair encGeneralFactorInstance encBits) encUnary) (encList encBool) :=
        listGetDWithInput
          (computableInPolyTime_generalFactor_degSets.comp ((fst _ _).comp (fst _ _))) (snd _ _) []
      exact (listGetD (encA := encBool) (encL := encList encBool) false).comp (hrow.prod hdeg)
    exact bool_and.comp (hsub.prod hdegAll)
  · simp only [mem_GeneralFactorLang_iff, Polynomial.eval_add, Polynomial.eval_pow,
      Polynomial.eval_X, Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true,
      Bool.not_eq_true']
    constructor
    · rintro ⟨H, hle, hdeg⟩
      classical
      let w0 := encodeCert H ∅
      let N := (encGeneralFactorInstance x).length ^ 2 + (encGeneralFactorInstance x).length
      have hn : x.adj.length ≤ (encGeneralFactorInstance x).length := x.numPlayers_le_encLength
      have hw0len : w0.length ≤ N := by
        dsimp only [w0, N]; rw [length_encodeCert]; nlinarith
      have hGeq : certGraph x.adj.length (padCert w0 N) = H := by
        rw [certGraph_padCert, certGraph_encodeCert]
      refine ⟨padCert w0 N, ?_, ?_, ?_⟩
      · simp only [padCert, List.length_append, List.length_replicate, Nat.add_sub_of_le hw0len, N]
      · intro u hu v hv
        cases hc : certAdjBool x.adj.length (padCert w0 N) u v
        · exact Or.inl rfl
        · right
          have hadj : (certGraph x.adj.length (padCert w0 N)).Adj ⟨u, hu⟩ ⟨v, hv⟩ :=
            (certAdjBool_eq_true_iff _ _ _ _).mp hc
          rw [hGeq] at hadj
          exact (adjTableBool_eq_true_iff x.adj ⟨u, hu⟩ ⟨v, hv⟩).mpr (hle hadj)
      · intro i hi
        have hdi := hdeg ⟨i, hi⟩
        rw [Finset.mem_filter] at hdi
        have hcnt := generalFactor_deg_eq x.adj.length (padCert w0 N) ⟨i, hi⟩
        rw [hcnt]
        have hdegeq : (certGraph x.adj.length (padCert w0 N)).degree ⟨i, hi⟩ =
            @SimpleGraph.degree _ H ⟨i, hi⟩
              (@Subtype.fintype _ _ (fun a ↦
                @SimpleGraph.neighborSet.memDecidable _ H ⟨i, hi⟩
                  (Classical.decRel H.Adj) a) _) := by
          simp only [SimpleGraph.degree, SimpleGraph.neighborFinset]
          refine Finset.card_bij (fun a _ ↦ a) (fun a ha ↦ ?_)
            (fun _ _ _ _ h ↦ h) (fun a ha ↦ ?_)
          · simp only [Set.mem_toFinset, SimpleGraph.mem_neighborSet] at ha ⊢
            rwa [← hGeq]
          · refine ⟨a, ?_, rfl⟩
            simp only [Set.mem_toFinset, SimpleGraph.mem_neighborSet] at ha ⊢
            rwa [hGeq]
        rw [hdegeq]
        exact hdi.2
    · rintro ⟨w, -, hsub, hdeg⟩
      refine ⟨certGraph x.adj.length w, fun {u v} huv ↦ ?_, fun i ↦ ?_⟩
      · have h0 := hsub u.1 u.2 v.1 v.2
        have hc := (certAdjBool_eq_true_iff x.adj.length w u v).mpr huv
        rw [hc] at h0
        exact (adjTableBool_eq_true_iff x.adj u v).mp (h0.resolve_left (by simp))
      · have hcnt := generalFactor_deg_eq x.adj.length w i
        have hi := hdeg i.1 i.2
        rw [hcnt] at hi
        have hdegeq : @SimpleGraph.degree _ (certGraph x.adj.length w) i
              (@Subtype.fintype _ _ (fun a ↦
                @SimpleGraph.neighborSet.memDecidable _ (certGraph x.adj.length w) i
                  (Classical.decRel (certGraph x.adj.length w).Adj) a) _) =
            (certGraph x.adj.length w).degree i := by
          simp only [SimpleGraph.degree, SimpleGraph.neighborFinset]
          exact Finset.card_bij (fun a _ ↦ a) (fun a ha ↦ by simpa using ha)
            (fun _ _ _ _ h ↦ h) (fun a ha ↦ ⟨a, by simpa using ha, rfl⟩)
        rw [Finset.mem_filter, Finset.mem_range, hdegeq]
        refine ⟨?_, hi⟩
        have := SimpleGraph.degree_lt_card_verts (G := certGraph x.adj.length w) i
        simpa using this

/-- `NDDS(general, all)` belongs to `NP`. -/
theorem nddsGeneralAll_mem_NP : NDDSGeneralAll ∈ NP encNDDSBase := by
  have h := nddsAll_mem_NP_of (fun _ ↦ true) (const true) (fun _ ↦ True) (fun _ ↦ by simp)
  convert h using 1; ext x; simp [mem_NDDSGeneralAll_iff]

/-- `NDDS(general, all)` with free removals only belongs to `NP`. -/
theorem nddsGeneralAllFreeRemovalOnly_mem_NP :
    NDDSGeneralAllFreeRemovalOnly ∈ NP encNDDSBase := by
  have h := nddsAll_mem_NP_of isFreeRemovalOnlyBool computableInPolyTime_isFreeRemovalOnlyBool
    NDDSBase.IsFreeRemovalOnly isFreeRemovalOnlyBool_eq_true_iff
  convert h using 1; ext x; exact mem_NDDSGeneralAllFreeRemovalOnly_iff x

/-- `NDDS(sigmoid, all)` belongs to `NP`. -/
theorem nddsSigmoidAll_mem_NP : NDDSSigmoidAll ∈ NP encNDDSBase := by
  have h := nddsAll_mem_NP_of isSigmoidBool computableInPolyTime_isSigmoidBool
    NDDSBase.IsSigmoid isSigmoidBool_eq_true_iff
  convert h using 1; ext x; exact mem_NDDSSigmoidAll_iff x

/-- `NDDS(convex, all)` belongs to `NP`. -/
theorem nddsConvexAll_mem_NP : NDDSConvexAll ∈ NP encNDDSBase := by
  have h := nddsAll_mem_NP_of isConvexBool computableInPolyTime_isConvexBool
    NDDSBase.IsConvex isConvexBool_eq_true_iff
  convert h using 1; ext x; exact mem_NDDSConvexAll_iff x

/-- `NDDS(concave, all)` belongs to `NP`. -/
theorem nddsConcaveAll_mem_NP : NDDSConcaveAll ∈ NP encNDDSBase := by
  have h := nddsAll_mem_NP_of isConcaveBool computableInPolyTime_isConcaveBool
    NDDSBase.IsConcave isConcaveBool_eq_true_iff
  convert h using 1; ext x; exact mem_NDDSConcaveAll_iff x

/-- `NDDS(general, =S)` belongs to `NP`. -/
theorem nddsGeneralExact_mem_NP : NDDSGeneralExact ∈ NP encNDDSSubsetInstance := by
  have h := nddsExact_mem_NP_of (fun _ ↦ true) (const true) (fun _ ↦ True) (fun _ ↦ by simp)
  convert h using 1; ext x; simp [mem_NDDSGeneralExact_iff]

/-- `NDDS(sigmoid, =S)` belongs to `NP`. -/
theorem nddsSigmoidExact_mem_NP : NDDSSigmoidExact ∈ NP encNDDSSubsetInstance := by
  have h := nddsExact_mem_NP_of (fun x ↦ isSigmoidBool x.base)
    (computableInPolyTime_isSigmoidBool.comp computableInPolyTime_nddsSubset_base)
    (fun x ↦ x.base.IsSigmoid) (fun x ↦ isSigmoidBool_eq_true_iff x.base)
  convert h using 1; ext x; exact mem_NDDSSigmoidExact_iff x

/-- `NDDS(convex, =S)` belongs to `NP`. -/
theorem nddsConvexExact_mem_NP : NDDSConvexExact ∈ NP encNDDSSubsetInstance := by
  have h := nddsExact_mem_NP_of (fun x ↦ isConvexBool x.base)
    (computableInPolyTime_isConvexBool.comp computableInPolyTime_nddsSubset_base)
    (fun x ↦ x.base.IsConvex) (fun x ↦ isConvexBool_eq_true_iff x.base)
  convert h using 1; ext x; exact mem_NDDSConvexExact_iff x

/-- `NDDS(concave, =S)` belongs to `NP`. -/
theorem nddsConcaveExact_mem_NP : NDDSConcaveExact ∈ NP encNDDSSubsetInstance := by
  have h := nddsExact_mem_NP_of (fun x ↦ isConcaveBool x.base)
    (computableInPolyTime_isConcaveBool.comp computableInPolyTime_nddsSubset_base)
    (fun x ↦ x.base.IsConcave) (fun x ↦ isConcaveBool_eq_true_iff x.base)
  convert h using 1; ext x; exact mem_NDDSConcaveExact_iff x

/-- `NDDS(general, ⊇ S)` belongs to `NP`. -/
theorem nddsGeneralSuperset_mem_NP : NDDSGeneralSuperset ∈ NP encNDDSSubsetInstance := by
  have h := nddsSuperset_mem_NP_of (fun _ ↦ true) (const true) (fun _ ↦ True) (fun _ ↦ by simp)
  convert h using 1; ext x; simp [mem_NDDSGeneralSuperset_iff]

/-- `NDDS(sigmoid, ⊇ S)` belongs to `NP`. -/
theorem nddsSigmoidSuperset_mem_NP : NDDSSigmoidSuperset ∈ NP encNDDSSubsetInstance := by
  have h := nddsSuperset_mem_NP_of (fun x ↦ isSigmoidBool x.base)
    (computableInPolyTime_isSigmoidBool.comp computableInPolyTime_nddsSubset_base)
    (fun x ↦ x.base.IsSigmoid) (fun x ↦ isSigmoidBool_eq_true_iff x.base)
  convert h using 1; ext x; exact mem_NDDSSigmoidSuperset_iff x

/-- `NDDS(concave, ⊇ S)` belongs to `NP`. -/
theorem nddsConcaveSuperset_mem_NP : NDDSConcaveSuperset ∈ NP encNDDSSubsetInstance := by
  have h := nddsSuperset_mem_NP_of (fun x ↦ isConcaveBool x.base)
    (computableInPolyTime_isConcaveBool.comp computableInPolyTime_nddsSubset_base)
    (fun x ↦ x.base.IsConcave) (fun x ↦ isConcaveBool_eq_true_iff x.base)
  convert h using 1; ext x; exact mem_NDDSConcaveSuperset_iff x

/-- `NDDS(concave, ⊇ S)` on fixed graphs belongs to `NP`. -/
theorem nddsConcaveSupersetFixedGraph_mem_NP :
    NDDSConcaveSupersetFixedGraph ∈ NP encNDDSSubsetInstance := by
  have h := nddsSuperset_mem_NP_of (fun x ↦ isConcaveBool x.base && isFixedGraphBool x.base)
    (bool_and.comp
      ((computableInPolyTime_isConcaveBool.comp computableInPolyTime_nddsSubset_base).prod
        (computableInPolyTime_isFixedGraphBool.comp computableInPolyTime_nddsSubset_base)))
    (fun x ↦ x.base.IsConcave ∧ x.base.IsFixedGraph)
    (fun x ↦ by simp [isConcaveBool_eq_true_iff, isFixedGraphBool_eq_true_iff])
  convert h using 1; ext x; simp [mem_NDDSConcaveSupersetFixedGraph_iff, and_assoc]

/-- `NDDS(convex, ⊇ S)` belongs to `NP`. -/
theorem nddsConvexSuperset_mem_NP : NDDSConvexSuperset ∈ NP encNDDSSubsetInstance := by
  have h := nddsSuperset_mem_NP_of (fun x ↦ isConvexBool x.base)
    (computableInPolyTime_isConvexBool.comp computableInPolyTime_nddsSubset_base)
    (fun x ↦ x.base.IsConvex) (fun x ↦ isConvexBool_eq_true_iff x.base)
  convert h using 1; ext x; exact mem_NDDSConvexSuperset_iff x

/-- `NDDS(convex, ⊇ S)` with unit additions and free removals belongs to `NP`. -/
theorem nddsConvexSupersetUnitAddFreeRemove_mem_NP :
    NDDSConvexSupersetUnitAddFreeRemove ∈ NP encNDDSSubsetInstance := by
  have h := nddsSuperset_mem_NP_of
    (fun x ↦ isConvexBool x.base && isUnitAddFreeRemoveBool x.base)
    (bool_and.comp
      ((computableInPolyTime_isConvexBool.comp computableInPolyTime_nddsSubset_base).prod
        (computableInPolyTime_isUnitAddFreeRemoveBool.comp computableInPolyTime_nddsSubset_base)))
    (fun x ↦ x.base.IsConvex ∧ x.base.IsUnitAddFreeRemove)
    (fun x ↦ by simp [isConvexBool_eq_true_iff, isUnitAddFreeRemoveBool_eq_true_iff])
  convert h using 1; ext x; simp [mem_NDDSConvexSupersetUnitAddFreeRemove_iff, and_assoc]

/-- `NDDS(general, ≥ r)` belongs to `NP`. -/
theorem nddsGeneralAtLeast_mem_NP : NDDSGeneralAtLeast ∈ NP encNDDSCardInstance := by
  have h := nddsAtLeast_mem_NP_of (fun _ ↦ true) (const true) (fun _ ↦ True) (fun _ ↦ by simp)
  convert h using 1; ext x; simp [mem_NDDSGeneralAtLeast_iff]

/-- `NDDS(sigmoid, ≥ r)` belongs to `NP`. -/
theorem nddsSigmoidAtLeast_mem_NP : NDDSSigmoidAtLeast ∈ NP encNDDSCardInstance := by
  have h := nddsAtLeast_mem_NP_of (fun x ↦ isSigmoidBool x.base)
    (computableInPolyTime_isSigmoidBool.comp computableInPolyTime_nddsCard_base)
    (fun x ↦ x.base.IsSigmoid) (fun x ↦ isSigmoidBool_eq_true_iff x.base)
  convert h using 1; ext x; exact mem_NDDSSigmoidAtLeast_iff x

/-- `NDDS(concave, ≥ r)` belongs to `NP`. -/
theorem nddsConcaveAtLeast_mem_NP : NDDSConcaveAtLeast ∈ NP encNDDSCardInstance := by
  have h := nddsAtLeast_mem_NP_of (fun x ↦ isConcaveBool x.base)
    (computableInPolyTime_isConcaveBool.comp computableInPolyTime_nddsCard_base)
    (fun x ↦ x.base.IsConcave) (fun x ↦ isConcaveBool_eq_true_iff x.base)
  convert h using 1; ext x; exact mem_NDDSConcaveAtLeast_iff x

/-- `NDDS(concave, ≥ r)` on fixed graphs belongs to `NP`. -/
theorem nddsConcaveAtLeastFixedGraph_mem_NP :
    NDDSConcaveAtLeastFixedGraph ∈ NP encNDDSCardInstance := by
  have h := nddsAtLeast_mem_NP_of (fun x ↦ isConcaveBool x.base && isFixedGraphBool x.base)
    (bool_and.comp
      ((computableInPolyTime_isConcaveBool.comp computableInPolyTime_nddsCard_base).prod
        (computableInPolyTime_isFixedGraphBool.comp computableInPolyTime_nddsCard_base)))
    (fun x ↦ x.base.IsConcave ∧ x.base.IsFixedGraph)
    (fun x ↦ by simp [isConcaveBool_eq_true_iff, isFixedGraphBool_eq_true_iff])
  convert h using 1; ext x; simp [mem_NDDSConcaveAtLeastFixedGraph_iff, and_assoc]

/-- `NDDS(convex, ≥ r)` belongs to `NP`. -/
theorem nddsConvexAtLeast_mem_NP : NDDSConvexAtLeast ∈ NP encNDDSCardInstance := by
  have h := nddsAtLeast_mem_NP_of (fun x ↦ isConvexBool x.base)
    (computableInPolyTime_isConvexBool.comp computableInPolyTime_nddsCard_base)
    (fun x ↦ x.base.IsConvex) (fun x ↦ isConvexBool_eq_true_iff x.base)
  convert h using 1; ext x; exact mem_NDDSConvexAtLeast_iff x

/-- `NDDS(convex, ≥ r)` with unit additions and free removals belongs to `NP`. -/
theorem nddsConvexAtLeastUnitAddFreeRemove_mem_NP :
    NDDSConvexAtLeastUnitAddFreeRemove ∈ NP encNDDSCardInstance := by
  have h := nddsAtLeast_mem_NP_of
    (fun x ↦ isConvexBool x.base && isUnitAddFreeRemoveBool x.base)
    (bool_and.comp
      ((computableInPolyTime_isConvexBool.comp computableInPolyTime_nddsCard_base).prod
        (computableInPolyTime_isUnitAddFreeRemoveBool.comp computableInPolyTime_nddsCard_base)))
    (fun x ↦ x.base.IsConvex ∧ x.base.IsUnitAddFreeRemove)
    (fun x ↦ by simp [isConvexBool_eq_true_iff, isUnitAddFreeRemoveBool_eq_true_iff])
  convert h using 1; ext x; simp [mem_NDDSConvexAtLeastUnitAddFreeRemove_iff, and_assoc]

/-- `NDDS(convex, ≥ r)` on fixed graphs belongs to `NP`. -/
theorem nddsConvexAtLeastFixedGraph_mem_NP :
    NDDSConvexAtLeastFixedGraph ∈ NP encNDDSCardInstance := by
  have h := nddsAtLeast_mem_NP_of (fun x ↦ isConvexBool x.base && isFixedGraphBool x.base)
    (bool_and.comp
      ((computableInPolyTime_isConvexBool.comp computableInPolyTime_nddsCard_base).prod
        (computableInPolyTime_isFixedGraphBool.comp computableInPolyTime_nddsCard_base)))
    (fun x ↦ x.base.IsConvex ∧ x.base.IsFixedGraph)
    (fun x ↦ by simp [isConvexBool_eq_true_iff, isFixedGraphBool_eq_true_iff])
  convert h using 1; ext x; simp [mem_NDDSConvexAtLeastFixedGraph_iff, and_assoc]

end Papers.arxiv_2002_10627
