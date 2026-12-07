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
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.Bits
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Option
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import Papers.arxiv_2002_10627.Model

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import Mathlib.Data.List.GetD

/-!
# Binary Encodings and Complexity Languages for NDDS

Defines the binary-encoded decision instances (`NDDSBase`, `NDDSSubsetInstance`,
`NDDSCardInstance`, `GeneralFactorInstance`), their encodings into `List Bool`, their semantic
decodings to `SimpleGraph` and `HasNDDSDesign`, list-indexing helpers (`list_getD_map`,
`list_getD_range_map`, `list_getD_replicate`), and the decision languages corresponding to all
entries of Table 1 and Theorem 3.2 of `arXiv:2002.10627`.
-/

public section

namespace Papers.arxiv_2002_10627

open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

/-! ### Binary-encoded complexity instances -/

/-- Convert an optional finite natural-number edge cost (`none` = `∞`) to `ENNReal`. -/
def optCostToENNReal : Option ℕ → ENNReal
  | none => ⊤
  | some c => (c : ENNReal)

/-- `optCostToENNReal` maps `none` to `⊤`. -/
@[simp]
theorem optCostToENNReal_none : optCostToENNReal none = ⊤ := by
  unfold optCostToENNReal; rfl

/-- `optCostToENNReal` maps `some c` to `(c : ENNReal)`. -/
@[simp]
theorem optCostToENNReal_some (c : ℕ) : optCostToENNReal (some c) = (c : ENNReal) := by
  unfold optCostToENNReal; rfl

/-- Core binary-encoded instance of `NDDS`: an `n × n` adjacency matrix (`n = adj.length`),
an `n × n` matrix of optional binary edge costs (`none` = `∞`), `n` degree-set masks of length
`n`, and a binary budget `B`. -/
@[ext]
structure NDDSBase where
  /-- `n × n` adjacency matrix of initial graph `G'` (`n = adj.length`). -/
  adj : List (List Bool)
  /-- `n × n` matrix of edge modification costs (`none` = `∞`, `some c` = cost `c`). -/
  cost : List (List (Option ℕ))
  /-- For each player `i < n`, characteristic mask of `D_i ⊆ {0, …, n - 1}`. -/
  degSets : List (List Bool)
  /-- Binary budget `B`. -/
  budget : ℕ
  deriving DecidableEq, Repr, Inhabited

/-- Tuple representation of `NDDSBase` used for its binary encoding. -/
abbrev NDDSBaseTuple :=
  ((List (List Bool) × List (List (Option ℕ))) × List (List Bool)) × ℕ

/-- Encoding of `NDDSBaseTuple`. -/
abbrev encNDDSBaseTuple : NDDSBaseTuple ↪ List Bool :=
  encPair (encPair (encPair (encList (encList encBool)) (encList (encList (encOption encNat))))
    (encList (encList encBool))) encNat

/-- Convert `NDDSBase` to its field tuple. -/
def NDDSBase.toTuple (x : NDDSBase) : NDDSBaseTuple :=
  (((x.adj, x.cost), x.degSets), x.budget)

/-- Reconstruct `NDDSBase` from its field tuple. -/
def NDDSBase.ofTuple (t : NDDSBaseTuple) : NDDSBase :=
  ⟨t.1.1.1, t.1.1.2, t.1.2, t.2⟩

/-- Binary encoding of `NDDSBase`. -/
def encNDDSBase : NDDSBase ↪ List Bool :=
  ⟨fun x ↦ encNDDSBaseTuple x.toTuple, fun a b h ↦ by
    have ht := encNDDSBaseTuple.injective h
    cases a; cases b
    simp only [NDDSBase.toTuple, Prod.mk.injEq] at ht
    obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩ := ht
    rfl⟩

/-- `encNDDSBase` unfolds to `encNDDSBaseTuple` on `toTuple`. -/
theorem encNDDSBase_apply (x : NDDSBase) :
    encNDDSBase x = encNDDSBaseTuple x.toTuple := by
  unfold encNDDSBase
  rfl

/-- `NDDSBase.toTuple` is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_nddsBase_toTuple :
    ComputableInPolyTime NDDSBase.toTuple encNDDSBase encNDDSBaseTuple :=
  (ComputableInPolyTime.id' (encIn := encNDDSBase)).of_enc_eq
    (g := NDDSBase.toTuple) (encD := encNDDSBaseTuple) fun x ↦ (encNDDSBase_apply x).symm

/-- `NDDSBase.ofTuple` is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_nddsBase_ofTuple :
    ComputableInPolyTime NDDSBase.ofTuple encNDDSBaseTuple encNDDSBase :=
  (ComputableInPolyTime.id' (encIn := encNDDSBaseTuple)).of_enc_eq
    (g := NDDSBase.ofTuple) (encD := encNDDSBase) fun t ↦ by
      rw [encNDDSBase_apply]
      cases t with | mk a d =>
      cases a with | mk b c =>
      cases b with | mk u v =>
      rfl

/-- Field projection `NDDSBase.adj` is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_nddsBase_adj :
    ComputableInPolyTime NDDSBase.adj encNDDSBase (encList (encList encBool)) :=
  (ComputableInPolyTime.fst _ _).comp
    ((ComputableInPolyTime.fst _ _).comp
      ((ComputableInPolyTime.fst _ _).comp computableInPolyTime_nddsBase_toTuple))

/-- Field projection `NDDSBase.cost` is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_nddsBase_cost :
    ComputableInPolyTime NDDSBase.cost encNDDSBase (encList (encList (encOption encNat))) :=
  (ComputableInPolyTime.snd _ _).comp
    ((ComputableInPolyTime.fst _ _).comp
      ((ComputableInPolyTime.fst _ _).comp computableInPolyTime_nddsBase_toTuple))

/-- Field projection `NDDSBase.degSets` is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_nddsBase_degSets :
    ComputableInPolyTime NDDSBase.degSets encNDDSBase (encList (encList encBool)) :=
  (ComputableInPolyTime.snd _ _).comp
    ((ComputableInPolyTime.fst _ _).comp computableInPolyTime_nddsBase_toTuple)

/-- Field projection `NDDSBase.budget` is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_nddsBase_budget :
    ComputableInPolyTime NDDSBase.budget encNDDSBase encNat :=
  (ComputableInPolyTime.snd _ _).comp computableInPolyTime_nddsBase_toTuple

/-- Constructor `NDDSBase.mk` is polynomial-time. -/
theorem computableInPolyTime_nddsBase_mk {α : Type} {enc : α ↪ List Bool}
    {fAdj : α → List (List Bool)} {fCost : α → List (List (Option ℕ))}
    {fDeg : α → List (List Bool)} {fBud : α → ℕ}
    (hAdj : ComputableInPolyTime fAdj enc (encList (encList encBool)))
    (hCost : ComputableInPolyTime fCost enc (encList (encList (encOption encNat))))
    (hDeg : ComputableInPolyTime fDeg enc (encList (encList encBool)))
    (hBud : ComputableInPolyTime fBud enc encNat) :
    ComputableInPolyTime (fun a ↦ NDDSBase.mk (fAdj a) (fCost a) (fDeg a) (fBud a))
      enc encNDDSBase :=
  (((hAdj.prod hCost).prod hDeg).prod hBud).of_enc_eq
    (g := fun a ↦ NDDSBase.mk (fAdj a) (fCost a) (fDeg a) (fBud a))
    (encD := encNDDSBase)
    fun _ ↦ encNDDSBase_apply _

/-- An `NDDS` instance paired with a target subset `S` (encoded as a Boolean mask). -/
@[ext]
structure NDDSSubsetInstance where
  /-- Core `NDDS` instance. -/
  base : NDDSBase
  /-- Characteristic mask of target player subset `S`. -/
  target : List Bool
  deriving DecidableEq, Repr, Inhabited

/-- Binary encoding of `NDDSSubsetInstance`. -/
def encNDDSSubsetInstance : NDDSSubsetInstance ↪ List Bool :=
  ⟨fun x ↦ encPair encNDDSBase (encList encBool) (x.base, x.target), fun a b h ↦ by
    have ht := (encPair encNDDSBase (encList encBool)).injective h
    cases a; cases b
    simp only [Prod.mk.injEq] at ht
    obtain ⟨rfl, rfl⟩ := ht
    rfl⟩

/-- `encNDDSSubsetInstance` unfolds to `encPair`. -/
theorem encNDDSSubsetInstance_apply (x : NDDSSubsetInstance) :
    encNDDSSubsetInstance x = encPair encNDDSBase (encList encBool) (x.base, x.target) := by
  unfold encNDDSSubsetInstance
  rfl

/-- Projection `NDDSSubsetInstance.base` is polynomial-time. -/
theorem computableInPolyTime_nddsSubset_base :
    ComputableInPolyTime NDDSSubsetInstance.base encNDDSSubsetInstance encNDDSBase :=
  ((ComputableInPolyTime.id' (encIn := encNDDSSubsetInstance)).of_enc_eq
    (g := fun x : NDDSSubsetInstance ↦ (x.base, x.target))
    (encD := encPair encNDDSBase (encList encBool))
    fun x ↦ (encNDDSSubsetInstance_apply x).symm).fst'

/-- Projection `NDDSSubsetInstance.target` is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_nddsSubset_target :
    ComputableInPolyTime NDDSSubsetInstance.target encNDDSSubsetInstance (encList encBool) :=
  ((ComputableInPolyTime.id' (encIn := encNDDSSubsetInstance)).of_enc_eq
    (g := fun x : NDDSSubsetInstance ↦ (x.base, x.target))
    (encD := encPair encNDDSBase (encList encBool))
    fun x ↦ (encNDDSSubsetInstance_apply x).symm).snd'

/-- Projection `fun x ↦ x.base.adj` on `NDDSSubsetInstance` is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_nddsSubset_adj :
    ComputableInPolyTime (fun x : NDDSSubsetInstance ↦ x.base.adj)
      encNDDSSubsetInstance (encList (encList encBool)) :=
  computableInPolyTime_nddsBase_adj.comp computableInPolyTime_nddsSubset_base

/-- Constructor `NDDSSubsetInstance.mk` is polynomial-time. -/
theorem computableInPolyTime_nddsSubset_mk {α : Type} {enc : α ↪ List Bool}
    {fBase : α → NDDSBase} {fTarget : α → List Bool}
    (hBase : ComputableInPolyTime fBase enc encNDDSBase)
    (hTarget : ComputableInPolyTime fTarget enc (encList encBool)) :
    ComputableInPolyTime (fun a ↦ NDDSSubsetInstance.mk (fBase a) (fTarget a))
      enc encNDDSSubsetInstance :=
  (hBase.prod hTarget).of_enc_eq
    (g := fun a ↦ NDDSSubsetInstance.mk (fBase a) (fTarget a))
    (encD := encNDDSSubsetInstance)
    fun _ ↦ encNDDSSubsetInstance_apply _

/-- An `NDDS` instance paired with a cardinality threshold `r` (binary). -/
@[ext]
structure NDDSCardInstance where
  /-- Core `NDDS` instance. -/
  base : NDDSBase
  /-- Minimum required number of investing players `r`. -/
  threshold : ℕ
  deriving DecidableEq, Repr, Inhabited

/-- Binary encoding of `NDDSCardInstance`. -/
def encNDDSCardInstance : NDDSCardInstance ↪ List Bool :=
  ⟨fun x ↦ encPair encNDDSBase encNat (x.base, x.threshold), fun a b h ↦ by
    have ht := (encPair encNDDSBase encNat).injective h
    cases a; cases b
    simp only [Prod.mk.injEq] at ht
    obtain ⟨rfl, rfl⟩ := ht
    rfl⟩

/-- `encNDDSCardInstance` unfolds to `encPair`. -/
theorem encNDDSCardInstance_apply (x : NDDSCardInstance) :
    encNDDSCardInstance x = encPair encNDDSBase encNat (x.base, x.threshold) := by
  unfold encNDDSCardInstance
  rfl

/-- Projection `NDDSCardInstance.base` is polynomial-time. -/
theorem computableInPolyTime_nddsCard_base :
    ComputableInPolyTime NDDSCardInstance.base encNDDSCardInstance encNDDSBase :=
  ((ComputableInPolyTime.id' (encIn := encNDDSCardInstance)).of_enc_eq
    (g := fun x : NDDSCardInstance ↦ (x.base, x.threshold))
    (encD := encPair encNDDSBase encNat)
    fun x ↦ (encNDDSCardInstance_apply x).symm).fst'

/-- Projection `NDDSCardInstance.threshold` is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_nddsCard_threshold :
    ComputableInPolyTime NDDSCardInstance.threshold encNDDSCardInstance encNat :=
  ((ComputableInPolyTime.id' (encIn := encNDDSCardInstance)).of_enc_eq
    (g := fun x : NDDSCardInstance ↦ (x.base, x.threshold))
    (encD := encPair encNDDSBase encNat)
    fun x ↦ (encNDDSCardInstance_apply x).symm).snd'

/-- Projection `fun x ↦ x.base.adj` on `NDDSCardInstance` is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_nddsCard_adj :
    ComputableInPolyTime (fun x : NDDSCardInstance ↦ x.base.adj)
      encNDDSCardInstance (encList (encList encBool)) :=
  computableInPolyTime_nddsBase_adj.comp computableInPolyTime_nddsCard_base

/-- Constructor `NDDSCardInstance.mk` is polynomial-time. -/
theorem computableInPolyTime_nddsCard_mk {α : Type} {enc : α ↪ List Bool}
    {fBase : α → NDDSBase} {fThr : α → ℕ}
    (hBase : ComputableInPolyTime fBase enc encNDDSBase)
    (hThr : ComputableInPolyTime fThr enc encNat) :
    ComputableInPolyTime (fun a ↦ NDDSCardInstance.mk (fBase a) (fThr a))
      enc encNDDSCardInstance :=
  (hBase.prod hThr).of_enc_eq
    (g := fun a ↦ NDDSCardInstance.mk (fBase a) (fThr a))
    (encD := encNDDSCardInstance)
    fun _ ↦ encNDDSCardInstance_apply _

/-- Instance of the General Factor problem (Theorem 3.2, `thm:general-hardness-cornuejols`):
an undirected graph `G` (adjacency matrix) and prescribed degree sets `D_i`. -/
@[ext]
structure GeneralFactorInstance where
  /-- `n × n` adjacency matrix of `G`. -/
  adj : List (List Bool)
  /-- For each vertex `i < n`, characteristic mask of `D_i ⊆ {0, …, n - 1}`. -/
  degSets : List (List Bool)
  deriving DecidableEq, Repr, Inhabited

/-- Binary encoding of `GeneralFactorInstance`. -/
def encGeneralFactorInstance : GeneralFactorInstance ↪ List Bool :=
  ⟨fun x ↦ encPair (encList (encList encBool)) (encList (encList encBool)) (x.adj, x.degSets),
    fun a b h ↦ by
      have ht := (encPair (encList (encList encBool)) (encList (encList encBool))).injective h
      cases a; cases b
      simp only [Prod.mk.injEq] at ht
      obtain ⟨rfl, rfl⟩ := ht
      rfl⟩

/-- `encGeneralFactorInstance` unfolds to `encPair`. -/
theorem encGeneralFactorInstance_apply (x : GeneralFactorInstance) :
    encGeneralFactorInstance x =
      encPair (encList (encList encBool)) (encList (encList encBool)) (x.adj, x.degSets) := by
  unfold encGeneralFactorInstance
  rfl

/-- Projection `GeneralFactorInstance.adj` is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_generalFactor_adj :
    ComputableInPolyTime GeneralFactorInstance.adj encGeneralFactorInstance
      (encList (encList encBool)) :=
  (ComputableInPolyTime.fst (encList (encList encBool)) (encList (encList encBool))).comp
    ((ComputableInPolyTime.id' (encIn := encGeneralFactorInstance)).of_enc_eq
      (g := fun x : GeneralFactorInstance ↦ (x.adj, x.degSets))
      (encD := encPair (encList (encList encBool)) (encList (encList encBool)))
      fun x ↦ (encGeneralFactorInstance_apply x).symm)

/-- Projection `GeneralFactorInstance.degSets` is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_generalFactor_degSets :
    ComputableInPolyTime GeneralFactorInstance.degSets encGeneralFactorInstance
      (encList (encList encBool)) :=
  (ComputableInPolyTime.snd (encList (encList encBool)) (encList (encList encBool))).comp
    ((ComputableInPolyTime.id' (encIn := encGeneralFactorInstance)).of_enc_eq
      (g := fun x : GeneralFactorInstance ↦ (x.adj, x.degSets))
      (encD := encPair (encList (encList encBool)) (encList (encList encBool)))
      fun x ↦ (encGeneralFactorInstance_apply x).symm)

/-- Constructor `GeneralFactorInstance.mk` is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_generalFactor_mk {α : Type} {enc : α ↪ List Bool}
    {fAdj fDeg : α → List (List Bool)}
    (hAdj : ComputableInPolyTime fAdj enc (encList (encList encBool)))
    (hDeg : ComputableInPolyTime fDeg enc (encList (encList encBool))) :
    ComputableInPolyTime (fun a ↦ GeneralFactorInstance.mk (fAdj a) (fDeg a))
      enc encGeneralFactorInstance :=
  ((ComputableInPolyTime.id'
      (encIn := encPair (encList (encList encBool)) (encList (encList encBool)))).of_enc_eq
    (g := fun p : List (List Bool) × List (List Bool) ↦ GeneralFactorInstance.mk p.1 p.2)
    (encD := encGeneralFactorInstance)
    fun p ↦ by rw [encGeneralFactorInstance_apply]).comp (hAdj.prod hDeg)

/-! ### Semantic reading of `NDDSBase` and `GeneralFactorInstance` -/

/-- Symmetrized, loop-free simple graph on `Fin adj.length` read from a raw adjacency table. -/
def adjTableGraph (adj : List (List Bool)) : SimpleGraph (Fin adj.length) :=
  SimpleGraph.fromRel fun u v : Fin adj.length ↦ (adj.getD u.1 []).getD v.1 false = true

/-- Executable adjacency test for `adjTableGraph`. -/
def adjTableBool (adj : List (List Bool)) (u v : ℕ) : Bool :=
  decide (u ≠ v) && ((adj.getD u []).getD v false || (adj.getD v []).getD u false)

/-- `adjTableBool` agrees with `adjTableGraph.Adj`. -/
theorem adjTableBool_eq_true_iff (adj : List (List Bool)) (u v : Fin adj.length) :
    adjTableBool adj u.1 v.1 = true ↔ (adjTableGraph adj).Adj u v := by
  simp [adjTableBool, adjTableGraph, SimpleGraph.fromRel_adj, Fin.ext_iff]

/-- Decidable adjacency instance on `adjTableGraph`. -/
instance instDecidableRelAdjTableGraph (adj : List (List Bool)) :
    DecidableRel (adjTableGraph adj).Adj := fun u v ↦
  decidable_of_iff (adjTableBool adj u.1 v.1 = true) (adjTableBool_eq_true_iff adj u v)

/-- Adjacency characterization for `adjTableGraph`. -/
theorem adjTableGraph_adj_iff (adj : List (List Bool)) (u v : Fin adj.length) :
    (adjTableGraph adj).Adj u v ↔
      u ≠ v ∧ ((adj.getD u.1 []).getD v.1 false = true ∨
        (adj.getD v.1 []).getD u.1 false = true) := by
  simp [adjTableGraph, SimpleGraph.fromRel_adj]

/-- `adjTableBool` is symmetric in `u` and `v`. -/
theorem adjTableBool_symm (adj : List (List Bool)) (u v : ℕ) :
    adjTableBool adj v u = adjTableBool adj u v := by
  unfold adjTableBool
  by_cases h : u = v
  · subst h; simp
  · have h' : v ≠ u := Ne.symm h
    simp [h, h', Bool.or_comm]

/-- If `adjTableBool adj u v = true`, then `u ≠ v`. -/
theorem adjTableBool_ne_of_eq_true {adj : List (List Bool)} {u v : ℕ}
    (h : adjTableBool adj u v = true) : u ≠ v := by
  unfold adjTableBool at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1

/-- Indexing into `List.map` via `List.getD`. -/
theorem list_getD_map {α β : Type*} (l : List α) (f : α → β) (d : β) {i : ℕ} (hi : i < l.length) :
    (l.map f).getD i d = f (l[i]'hi) := by
  rw [List.getD_eq_getElem _ _ (by simp [hi]), List.getElem_map]

/-- Indexing into `(List.range n).map f` via `List.getD`. -/
theorem list_getD_range_map {β : Type*} (n : ℕ) (f : ℕ → β) (d : β) {i : ℕ} (hi : i < n) :
    ((List.range n).map f).getD i d = f i := by
  rw [list_getD_map _ _ _ (by simp [hi]), List.getElem_range]

/-- Indexing into `List.replicate n a` via `List.getD`. -/
theorem list_getD_replicate {α : Type*} (n : ℕ) (a d : α) {i : ℕ} (hi : i < n) :
    (List.replicate n a).getD i d = a := by
  rw [List.getD_eq_getElem _ _ (by simp [hi]), List.getElem_replicate]

/-- `adjTableBool` is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_adjTableBool :
    ComputableInPolyTime
      (fun p : (List (List Bool) × ℕ) × ℕ ↦ adjTableBool p.1.1 p.1.2 p.2)
      (encPair (encPair (encList (encList encBool)) encUnary) encUnary) encBool := by
  unfold adjTableBool
  fun_prop

/-- Symmetrized edge modification cost lookup on `ℕ × ℕ`. -/
def costTableGet (cost : List (List (Option ℕ))) (u v : ℕ) : Option ℕ :=
  if u ≤ v then (cost.getD u []).getD v none else (cost.getD v []).getD u none

/-- `costTableGet` for `u ≤ v`. -/
theorem costTableGet_of_le (cost : List (List (Option ℕ))) {u v : ℕ} (h : u ≤ v) :
    costTableGet cost u v = (cost.getD u []).getD v none := by
  simp [costTableGet, h]

/-- `costTableGet` for `v < u`. -/
theorem costTableGet_of_gt (cost : List (List (Option ℕ))) {u v : ℕ} (h : v < u) :
    costTableGet cost u v = (cost.getD v []).getD u none := by
  simp [costTableGet, not_le.mpr h]

/-- `costTableGet` is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_costTableGet :
    ComputableInPolyTime
      (fun p : (List (List (Option ℕ)) × ℕ) × ℕ ↦ costTableGet p.1.1 p.1.2 p.2)
      (encPair (encPair (encList (encList (encOption encNat))) encUnary) encUnary)
      (encOption encNat) := by
  unfold costTableGet
  fun_prop

/-- `costTableGet` is symmetric in `u` and `v`. -/
theorem costTableGet_symm (cost : List (List (Option ℕ))) (u v : ℕ) :
    costTableGet cost u v = costTableGet cost v u := by
  unfold costTableGet
  by_cases h : u ≤ v
  · by_cases heq : u = v
    · subst heq; simp
    · have hlt : ¬ v ≤ u := by omega
      simp [h, hlt]
  · have hle : v ≤ u := by omega
    simp [h, hle]

/-- Number of players `n = x.adj.length` in `NDDSBase`. -/
abbrev NDDSBase.numPlayers (x : NDDSBase) : ℕ :=
  x.adj.length

/-- Characterization of `NDDSBase.numPlayers`. -/
theorem NDDSBase.numPlayers_eq (x : NDDSBase) : x.numPlayers = x.adj.length :=
  rfl

/-- Initial simple graph `G'` on `Fin x.numPlayers`. -/
abbrev NDDSBase.initGraph (x : NDDSBase) : SimpleGraph (Fin x.numPlayers) :=
  adjTableGraph x.adj

/-- Characterization of `NDDSBase.initGraph`. -/
theorem NDDSBase.initGraph_eq (x : NDDSBase) : x.initGraph = adjTableGraph x.adj :=
  rfl

/-- Symmetrized optional finite cost `γ(u, v)` on `Fin x.numPlayers`. -/
def NDDSBase.edgeCostOpt (x : NDDSBase) (u v : Fin x.numPlayers) : Option ℕ :=
  costTableGet x.cost u.1 v.1

/-- Characterization of `NDDSBase.edgeCostOpt`. -/
theorem NDDSBase.edgeCostOpt_eq (x : NDDSBase) (u v : Fin x.numPlayers) :
    x.edgeCostOpt u v = costTableGet x.cost u.1 v.1 := by
  unfold NDDSBase.edgeCostOpt; rfl

/-- Symmetrized `ENNReal` edge cost `γ : Sym2 (Fin x.numPlayers) → ENNReal`. -/
def NDDSBase.edgeCost (x : NDDSBase) : Sym2 (Fin x.numPlayers) → ENNReal :=
  Sym2.lift ⟨fun u v ↦ optCostToENNReal (x.edgeCostOpt u v),
    fun u v ↦ by simp [edgeCostOpt, costTableGet_symm]⟩

/-- Evaluation of `NDDSBase.edgeCost` on `s(u, v)`. -/
@[simp]
theorem NDDSBase.edgeCost_mk (x : NDDSBase) (u v : Fin x.numPlayers) :
    x.edgeCost s(u, v) = optCostToENNReal (x.edgeCostOpt u v) := by
  unfold NDDSBase.edgeCost
  rfl

/-- Investment degree set `D_i ⊆ {0, …, n - 1}` of player `i`. -/
def NDDSBase.degSet (x : NDDSBase) (i : Fin x.numPlayers) : Finset ℕ :=
  (Finset.range x.numPlayers).filter fun d ↦ (x.degSets.getD i.1 []).getD d false = true

/-- Membership in `NDDSBase.degSet`. -/
theorem NDDSBase.mem_degSet_iff (x : NDDSBase) (i : Fin x.numPlayers) (d : ℕ) :
    d ∈ x.degSet i ↔ d < x.numPlayers ∧ (x.degSets.getD i.1 []).getD d false = true := by
  simp [NDDSBase.degSet]

/-- Every player's degree set is downward-closed (concave externalities). -/
def NDDSBase.IsConcave (x : NDDSBase) : Prop :=
  ∀ i : Fin x.numPlayers, IsDownwardClosed x.numPlayers (x.degSet i)

/-- Characterization of `NDDSBase.IsConcave`. -/
theorem NDDSBase.isConcave_iff (x : NDDSBase) :
    x.IsConcave ↔ ∀ i : Fin x.numPlayers, IsDownwardClosed x.numPlayers (x.degSet i) := by
  unfold NDDSBase.IsConcave; rfl

/-- Every player's degree set is upward-closed (convex externalities). -/
def NDDSBase.IsConvex (x : NDDSBase) : Prop :=
  ∀ i : Fin x.numPlayers, IsUpwardClosed x.numPlayers (x.degSet i)

/-- Characterization of `NDDSBase.IsConvex`. -/
theorem NDDSBase.isConvex_iff (x : NDDSBase) :
    x.IsConvex ↔ ∀ i : Fin x.numPlayers, IsUpwardClosed x.numPlayers (x.degSet i) := by
  unfold NDDSBase.IsConvex; rfl

/-- Every player's degree set is an interval (sigmoid externalities). -/
def NDDSBase.IsSigmoid (x : NDDSBase) : Prop :=
  ∀ i : Fin x.numPlayers, IsInterval x.numPlayers (x.degSet i)

/-- Characterization of `NDDSBase.IsSigmoid`. -/
theorem NDDSBase.isSigmoid_iff (x : NDDSBase) :
    x.IsSigmoid ↔ ∀ i : Fin x.numPlayers, IsInterval x.numPlayers (x.degSet i) := by
  unfold NDDSBase.IsSigmoid; rfl

/-- Concave implies sigmoid. -/
theorem NDDSBase.IsConcave.isSigmoid {x : NDDSBase} (h : x.IsConcave) : x.IsSigmoid :=
  fun i ↦ (h i).isInterval

/-- Convex implies sigmoid. -/
theorem NDDSBase.IsConvex.isSigmoid {x : NDDSBase} (h : x.IsConvex) : x.IsSigmoid :=
  fun i ↦ (h i).isInterval

/-- Cost restriction: all edge modifications forbidden (`γ_e = ∞`). -/
def NDDSBase.IsFixedGraph (x : NDDSBase) : Prop :=
  ∀ u v : Fin x.numPlayers, u ≠ v → x.edgeCostOpt u v = none

/-- Characterization of `NDDSBase.IsFixedGraph`. -/
theorem NDDSBase.isFixedGraph_iff (x : NDDSBase) :
    x.IsFixedGraph ↔ ∀ u v : Fin x.numPlayers, u ≠ v → x.edgeCostOpt u v = none := by
  unfold NDDSBase.IsFixedGraph; rfl

/-- Cost restriction: edge removal is free (`γ_e = 0`) and edge addition is forbidden (`∞`). -/
def NDDSBase.IsFreeRemovalOnly (x : NDDSBase) : Prop :=
  ∀ u v : Fin x.numPlayers, u ≠ v →
    if x.initGraph.Adj u v then x.edgeCostOpt u v = some 0 else x.edgeCostOpt u v = none

/-- Characterization of `NDDSBase.IsFreeRemovalOnly`. -/
theorem NDDSBase.isFreeRemovalOnly_iff (x : NDDSBase) :
    x.IsFreeRemovalOnly ↔
      ∀ u v : Fin x.numPlayers, u ≠ v →
        if x.initGraph.Adj u v then x.edgeCostOpt u v = some 0
        else x.edgeCostOpt u v = none := by
  unfold NDDSBase.IsFreeRemovalOnly; rfl

/-- Cost restriction: edge addition costs `1` and edge removal is free (`0`). -/
def NDDSBase.IsUnitAddFreeRemove (x : NDDSBase) : Prop :=
  ∀ u v : Fin x.numPlayers, u ≠ v →
    if x.initGraph.Adj u v then x.edgeCostOpt u v = some 0 else x.edgeCostOpt u v = some 1

/-- Characterization of `NDDSBase.IsUnitAddFreeRemove`. -/
theorem NDDSBase.isUnitAddFreeRemove_iff (x : NDDSBase) :
    x.IsUnitAddFreeRemove ↔
      ∀ u v : Fin x.numPlayers, u ≠ v →
        if x.initGraph.Adj u v then x.edgeCostOpt u v = some 0
        else x.edgeCostOpt u v = some 1 := by
  unfold NDDSBase.IsUnitAddFreeRemove; rfl

/-- Whether `x` admits an `NDDS` solution for target PSNE class `X`. -/
def NDDSBase.HasSolution (x : NDDSBase) (X : Set (Finset (Fin x.numPlayers))) : Prop :=
  HasNDDSDesign x.initGraph x.degSet x.edgeCost (x.budget : ENNReal) X

/-- Characterization of `NDDSBase.HasSolution`. -/
theorem NDDSBase.hasSolution_iff (x : NDDSBase) (X : Set (Finset (Fin x.numPlayers))) :
    x.HasSolution X ↔ HasNDDSDesign x.initGraph x.degSet x.edgeCost (x.budget : ENNReal) X := by
  unfold NDDSBase.HasSolution; rfl

/-- `x.numPlayers` is bounded by `(encNDDSBase x).length`. -/
theorem NDDSBase.numPlayers_le_encLength (x : NDDSBase) :
    x.numPlayers ≤ (encNDDSBase x).length := by
  have h1 : x.adj.length ≤ (encList (encList encBool) x.adj).length :=
    length_le_length_encList _ _
  have h2 : (encList (encList encBool) x.adj).length ≤ (encNDDSBase x).length := by
    rw [encNDDSBase_apply]
    simp only [NDDSBase.toTuple, encNDDSBaseTuple, length_encPair]
    omega
  exact h1.trans h2

/-- Target player subset `S ⊆ Fin x.base.numPlayers` decoded from `x.target`. -/
def NDDSSubsetInstance.targetSet (x : NDDSSubsetInstance) : Finset (Fin x.base.numPlayers) :=
  Finset.univ.filter fun i ↦ x.target.getD i.1 false = true

/-- Membership in `NDDSSubsetInstance.targetSet`. -/
theorem NDDSSubsetInstance.mem_targetSet_iff (x : NDDSSubsetInstance)
    (i : Fin x.base.numPlayers) :
    i ∈ x.targetSet ↔ x.target.getD i.1 false = true := by
  simp [NDDSSubsetInstance.targetSet]

/-- `x.base.numPlayers` is bounded by `(encNDDSSubsetInstance x).length`. -/
theorem NDDSSubsetInstance.numPlayers_le_encLength (x : NDDSSubsetInstance) :
    x.base.numPlayers ≤ (encNDDSSubsetInstance x).length :=
  x.base.numPlayers_le_encLength.trans (by
    rw [encNDDSSubsetInstance_apply, length_encPair]
    dsimp only
    omega)

/-- `x.base.numPlayers` is bounded by `(encNDDSCardInstance x).length`. -/
theorem NDDSCardInstance.numPlayers_le_encLength (x : NDDSCardInstance) :
    x.base.numPlayers ≤ (encNDDSCardInstance x).length :=
  x.base.numPlayers_le_encLength.trans (by
    rw [encNDDSCardInstance_apply, length_encPair]
    dsimp only
    omega)

/-- `x.adj.length` is bounded by `(encGeneralFactorInstance x).length`. -/
theorem GeneralFactorInstance.numPlayers_le_encLength (x : GeneralFactorInstance) :
    x.adj.length ≤ (encGeneralFactorInstance x).length := by
  have h1 : x.adj.length ≤ (encList (encList encBool) x.adj).length :=
    length_le_length_encList _ _
  have h2 : (encList (encList encBool) x.adj).length ≤ (encGeneralFactorInstance x).length := by
    rw [encGeneralFactorInstance_apply, length_encPair]
    dsimp only
    omega
  exact h1.trans h2

/-! ### Decision Languages (Table 1 and Theorem 3.2) -/

/-- `GeneralFactor` language (Theorem 3.2): `G` has a subgraph with every vertex degree in `D_i`. -/
def GeneralFactorLang : Set GeneralFactorInstance :=
  {x | ∃ H : SimpleGraph (Fin x.adj.length),
    H ≤ adjTableGraph x.adj ∧
      let _ : DecidableRel H.Adj := Classical.decRel H.Adj
      ∀ i : Fin x.adj.length,
        H.degree i ∈ (Finset.range x.adj.length).filter
          fun d ↦ (x.degSets.getD i.1 []).getD d false = true}

/-- Membership in `GeneralFactorLang`. -/
theorem mem_GeneralFactorLang_iff (x : GeneralFactorInstance) :
    x ∈ GeneralFactorLang ↔
      ∃ H : SimpleGraph (Fin x.adj.length),
        H ≤ adjTableGraph x.adj ∧
          let _ : DecidableRel H.Adj := Classical.decRel H.Adj
          ∀ i : Fin x.adj.length,
            H.degree i ∈ (Finset.range x.adj.length).filter
              fun d ↦ (x.degSets.getD i.1 []).getD d false = true := by
  unfold GeneralFactorLang; rfl

/-- `NDDS(general, all)`. -/
def NDDSGeneralAll : Set NDDSBase :=
  {x | x.HasSolution psneAll}

/-- Membership in `NDDSGeneralAll`. -/
theorem mem_NDDSGeneralAll_iff (x : NDDSBase) :
    x ∈ NDDSGeneralAll ↔ x.HasSolution psneAll := by
  unfold NDDSGeneralAll; rfl

/-- `NDDS(general, all)` restricted to free removals and forbidden additions (Theorem 3.3). -/
def NDDSGeneralAllFreeRemovalOnly : Set NDDSBase :=
  {x | x.IsFreeRemovalOnly ∧ x.HasSolution psneAll}

/-- Membership in `NDDSGeneralAllFreeRemovalOnly`. -/
theorem mem_NDDSGeneralAllFreeRemovalOnly_iff (x : NDDSBase) :
    x ∈ NDDSGeneralAllFreeRemovalOnly ↔ x.IsFreeRemovalOnly ∧ x.HasSolution psneAll := by
  unfold NDDSGeneralAllFreeRemovalOnly; rfl

/-- `NDDS(sigmoid, all)`. -/
def NDDSSigmoidAll : Set NDDSBase :=
  {x | x.IsSigmoid ∧ x.HasSolution psneAll}

/-- Membership in `NDDSSigmoidAll`. -/
theorem mem_NDDSSigmoidAll_iff (x : NDDSBase) :
    x ∈ NDDSSigmoidAll ↔ x.IsSigmoid ∧ x.HasSolution psneAll := by
  unfold NDDSSigmoidAll; rfl

/-- `NDDS(convex, all)`. -/
def NDDSConvexAll : Set NDDSBase :=
  {x | x.IsConvex ∧ x.HasSolution psneAll}

/-- Membership in `NDDSConvexAll`. -/
theorem mem_NDDSConvexAll_iff (x : NDDSBase) :
    x ∈ NDDSConvexAll ↔ x.IsConvex ∧ x.HasSolution psneAll := by
  unfold NDDSConvexAll; rfl

/-- `NDDS(concave, all)`. -/
def NDDSConcaveAll : Set NDDSBase :=
  {x | x.IsConcave ∧ x.HasSolution psneAll}

/-- Membership in `NDDSConcaveAll`. -/
theorem mem_NDDSConcaveAll_iff (x : NDDSBase) :
    x ∈ NDDSConcaveAll ↔ x.IsConcave ∧ x.HasSolution psneAll := by
  unfold NDDSConcaveAll; rfl

/-- `NDDS(general, =S)`. -/
def NDDSGeneralExact : Set NDDSSubsetInstance :=
  {x | x.base.HasSolution (psneExact x.targetSet)}

/-- Membership in `NDDSGeneralExact`. -/
theorem mem_NDDSGeneralExact_iff (x : NDDSSubsetInstance) :
    x ∈ NDDSGeneralExact ↔ x.base.HasSolution (psneExact x.targetSet) := by
  unfold NDDSGeneralExact; rfl

/-- `NDDS(sigmoid, =S)` (Theorem 4.2). -/
def NDDSSigmoidExact : Set NDDSSubsetInstance :=
  {x | x.base.IsSigmoid ∧ x.base.HasSolution (psneExact x.targetSet)}

/-- Membership in `NDDSSigmoidExact`. -/
theorem mem_NDDSSigmoidExact_iff (x : NDDSSubsetInstance) :
    x ∈ NDDSSigmoidExact ↔ x.base.IsSigmoid ∧ x.base.HasSolution (psneExact x.targetSet) := by
  unfold NDDSSigmoidExact; rfl

/-- `NDDS(convex, =S)`. -/
def NDDSConvexExact : Set NDDSSubsetInstance :=
  {x | x.base.IsConvex ∧ x.base.HasSolution (psneExact x.targetSet)}

/-- Membership in `NDDSConvexExact`. -/
theorem mem_NDDSConvexExact_iff (x : NDDSSubsetInstance) :
    x ∈ NDDSConvexExact ↔ x.base.IsConvex ∧ x.base.HasSolution (psneExact x.targetSet) := by
  unfold NDDSConvexExact; rfl

/-- `NDDS(concave, =S)`. -/
def NDDSConcaveExact : Set NDDSSubsetInstance :=
  {x | x.base.IsConcave ∧ x.base.HasSolution (psneExact x.targetSet)}

/-- Membership in `NDDSConcaveExact`. -/
theorem mem_NDDSConcaveExact_iff (x : NDDSSubsetInstance) :
    x ∈ NDDSConcaveExact ↔ x.base.IsConcave ∧ x.base.HasSolution (psneExact x.targetSet) := by
  unfold NDDSConcaveExact; rfl

/-- `NDDS(general, ⊇ S)`. -/
def NDDSGeneralSuperset : Set NDDSSubsetInstance :=
  {x | x.base.HasSolution (psneSuperset x.targetSet)}

/-- Membership in `NDDSGeneralSuperset`. -/
theorem mem_NDDSGeneralSuperset_iff (x : NDDSSubsetInstance) :
    x ∈ NDDSGeneralSuperset ↔ x.base.HasSolution (psneSuperset x.targetSet) := by
  unfold NDDSGeneralSuperset; rfl

/-- `NDDS(sigmoid, ⊇ S)`. -/
def NDDSSigmoidSuperset : Set NDDSSubsetInstance :=
  {x | x.base.IsSigmoid ∧ x.base.HasSolution (psneSuperset x.targetSet)}

/-- Membership in `NDDSSigmoidSuperset`. -/
theorem mem_NDDSSigmoidSuperset_iff (x : NDDSSubsetInstance) :
    x ∈ NDDSSigmoidSuperset ↔ x.base.IsSigmoid ∧ x.base.HasSolution (psneSuperset x.targetSet) := by
  unfold NDDSSigmoidSuperset; rfl

/-- `NDDS(concave, ⊇ S)` (Theorem 3.1). -/
def NDDSConcaveSuperset : Set NDDSSubsetInstance :=
  {x | x.base.IsConcave ∧ x.base.HasSolution (psneSuperset x.targetSet)}

/-- Membership in `NDDSConcaveSuperset`. -/
theorem mem_NDDSConcaveSuperset_iff (x : NDDSSubsetInstance) :
    x ∈ NDDSConcaveSuperset ↔ x.base.IsConcave ∧ x.base.HasSolution (psneSuperset x.targetSet) := by
  unfold NDDSConcaveSuperset; rfl

/-- `NDDS(concave, ⊇ S)` restricted to fixed graphs (`γ = ∞`, Theorem 3.1). -/
def NDDSConcaveSupersetFixedGraph : Set NDDSSubsetInstance :=
  {x | x.base.IsConcave ∧ x.base.IsFixedGraph ∧ x.base.HasSolution (psneSuperset x.targetSet)}

/-- Membership in `NDDSConcaveSupersetFixedGraph`. -/
theorem mem_NDDSConcaveSupersetFixedGraph_iff (x : NDDSSubsetInstance) :
    x ∈ NDDSConcaveSupersetFixedGraph ↔
      x.base.IsConcave ∧ x.base.IsFixedGraph ∧ x.base.HasSolution (psneSuperset x.targetSet) := by
  unfold NDDSConcaveSupersetFixedGraph; rfl

/-- `NDDS(convex, ⊇ S)` (Theorem 3.4). -/
def NDDSConvexSuperset : Set NDDSSubsetInstance :=
  {x | x.base.IsConvex ∧ x.base.HasSolution (psneSuperset x.targetSet)}

/-- Membership in `NDDSConvexSuperset`. -/
theorem mem_NDDSConvexSuperset_iff (x : NDDSSubsetInstance) :
    x ∈ NDDSConvexSuperset ↔ x.base.IsConvex ∧ x.base.HasSolution (psneSuperset x.targetSet) := by
  unfold NDDSConvexSuperset; rfl

/-- `NDDS(convex, ⊇ S)` restricted to unit additions and free removals (Theorem 3.4). -/
def NDDSConvexSupersetUnitAddFreeRemove : Set NDDSSubsetInstance :=
  {x | x.base.IsConvex ∧ x.base.IsUnitAddFreeRemove ∧
    x.base.HasSolution (psneSuperset x.targetSet)}

/-- Membership in `NDDSConvexSupersetUnitAddFreeRemove`. -/
theorem mem_NDDSConvexSupersetUnitAddFreeRemove_iff (x : NDDSSubsetInstance) :
    x ∈ NDDSConvexSupersetUnitAddFreeRemove ↔
      x.base.IsConvex ∧ x.base.IsUnitAddFreeRemove ∧
        x.base.HasSolution (psneSuperset x.targetSet) := by
  unfold NDDSConvexSupersetUnitAddFreeRemove; rfl

/-- `NDDS(general, ≥ r)`. -/
def NDDSGeneralAtLeast : Set NDDSCardInstance :=
  {x | x.base.HasSolution (psneAtLeast x.threshold)}

/-- Membership in `NDDSGeneralAtLeast`. -/
theorem mem_NDDSGeneralAtLeast_iff (x : NDDSCardInstance) :
    x ∈ NDDSGeneralAtLeast ↔ x.base.HasSolution (psneAtLeast x.threshold) := by
  unfold NDDSGeneralAtLeast; rfl

/-- `NDDS(sigmoid, ≥ r)`. -/
def NDDSSigmoidAtLeast : Set NDDSCardInstance :=
  {x | x.base.IsSigmoid ∧ x.base.HasSolution (psneAtLeast x.threshold)}

/-- Membership in `NDDSSigmoidAtLeast`. -/
theorem mem_NDDSSigmoidAtLeast_iff (x : NDDSCardInstance) :
    x ∈ NDDSSigmoidAtLeast ↔ x.base.IsSigmoid ∧ x.base.HasSolution (psneAtLeast x.threshold) := by
  unfold NDDSSigmoidAtLeast; rfl

/-- `NDDS(concave, ≥ r)` (§3). -/
def NDDSConcaveAtLeast : Set NDDSCardInstance :=
  {x | x.base.IsConcave ∧ x.base.HasSolution (psneAtLeast x.threshold)}

/-- Membership in `NDDSConcaveAtLeast`. -/
theorem mem_NDDSConcaveAtLeast_iff (x : NDDSCardInstance) :
    x ∈ NDDSConcaveAtLeast ↔ x.base.IsConcave ∧ x.base.HasSolution (psneAtLeast x.threshold) := by
  unfold NDDSConcaveAtLeast; rfl

/-- `NDDS(concave, ≥ r)` restricted to fixed graphs (`γ = ∞`, §2.1 & §3). -/
def NDDSConcaveAtLeastFixedGraph : Set NDDSCardInstance :=
  {x | x.base.IsConcave ∧ x.base.IsFixedGraph ∧ x.base.HasSolution (psneAtLeast x.threshold)}

/-- Membership in `NDDSConcaveAtLeastFixedGraph`. -/
theorem mem_NDDSConcaveAtLeastFixedGraph_iff (x : NDDSCardInstance) :
    x ∈ NDDSConcaveAtLeastFixedGraph ↔
      x.base.IsConcave ∧ x.base.IsFixedGraph ∧ x.base.HasSolution (psneAtLeast x.threshold) := by
  unfold NDDSConcaveAtLeastFixedGraph; rfl

/-- `NDDS(convex, ≥ r)` (§3). -/
def NDDSConvexAtLeast : Set NDDSCardInstance :=
  {x | x.base.IsConvex ∧ x.base.HasSolution (psneAtLeast x.threshold)}

/-- Membership in `NDDSConvexAtLeast`. -/
theorem mem_NDDSConvexAtLeast_iff (x : NDDSCardInstance) :
    x ∈ NDDSConvexAtLeast ↔ x.base.IsConvex ∧ x.base.HasSolution (psneAtLeast x.threshold) := by
  unfold NDDSConvexAtLeast; rfl

/-- `NDDS(convex, ≥ r)` restricted to unit additions and free removals (§3). -/
def NDDSConvexAtLeastUnitAddFreeRemove : Set NDDSCardInstance :=
  {x | x.base.IsConvex ∧ x.base.IsUnitAddFreeRemove ∧
    x.base.HasSolution (psneAtLeast x.threshold)}

/-- Membership in `NDDSConvexAtLeastUnitAddFreeRemove`. -/
theorem mem_NDDSConvexAtLeastUnitAddFreeRemove_iff (x : NDDSCardInstance) :
    x ∈ NDDSConvexAtLeastUnitAddFreeRemove ↔
      x.base.IsConvex ∧ x.base.IsUnitAddFreeRemove ∧
        x.base.HasSolution (psneAtLeast x.threshold) := by
  unfold NDDSConvexAtLeastUnitAddFreeRemove; rfl

/-- `NDDS(convex, ≥ r)` restricted to fixed graphs (`γ = ∞`). -/
def NDDSConvexAtLeastFixedGraph : Set NDDSCardInstance :=
  {x | x.base.IsConvex ∧ x.base.IsFixedGraph ∧ x.base.HasSolution (psneAtLeast x.threshold)}

/-- Membership in `NDDSConvexAtLeastFixedGraph`. -/
theorem mem_NDDSConvexAtLeastFixedGraph_iff (x : NDDSCardInstance) :
    x ∈ NDDSConvexAtLeastFixedGraph ↔
      x.base.IsConvex ∧ x.base.IsFixedGraph ∧ x.base.HasSolution (psneAtLeast x.threshold) := by
  unfold NDDSConvexAtLeastFixedGraph; rfl

end Papers.arxiv_2002_10627
