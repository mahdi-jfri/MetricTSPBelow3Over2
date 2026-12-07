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

public import Papers.arxiv_2002_10627.Encoding
public import Mathlib.Combinatorics.SimpleGraph.Matching
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.IntBinary

import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith

/-!
# Minimum-Weight Perfect Matching: Problem Definition and Edmonds' Blossom Algorithm

This module defines the `MinWeightPerfectMatching` decision problem (Section 4.1 of
`arXiv:2002.10627`, citing Edmonds 1965) together with the executable integer primal-dual
weighted blossom algorithm using doubled edge costs `2 * w(u, v)` and fixed-length flat arrays
for polynomial-time Turing computability.

## Main definitions

* `MinWeightPMInst`, `encMinWeightPMInst`: weighted graph instance and binary encoding.
* `pmGraph`, `pmEdgeWeight`, `HasPerfectMatchingOfCostLe`, `MinWeightPerfectMatching`.
* `BlossomRec`, `BlossomState`: flat primal-dual state for Edmonds' weighted blossom algorithm.
* `blossomStep`, `edmondsFinalState`, `decideMinWeightPM`: executable primal-dual solver.
-/

public section

namespace Papers.arxiv_2002_10627

open Turing.MultiTapeTM

/-! ### Minimum-Weight Perfect Matching Instance and Language -/

/-- An instance of the decision version of `Minimum-Cost Perfect Matching`: an `n × n` symmetric
table of optional nonnegative edge costs (`none` = absent edge, `some w` = edge of cost `w`)
and a nonnegative budget `budget`. -/
@[ext]
structure MinWeightPMInst where
  /-- Cost matrix of length `n`: entry `(i, j)` gives `some w` if `{i, j}` is an edge of cost
  `w`, or `none` if absent (symmetrized via `costTableGet`). -/
  cost : List (List (Option ℕ))
  /-- Maximum allowed total matching cost. -/
  budget : ℕ
  deriving DecidableEq

/-- Binary encoding of `MinWeightPMInst`. -/
@[expose] def encMinWeightPMInst : MinWeightPMInst ↪ List Bool :=
  ⟨fun x ↦ encPair (encList (encList (encOption encNat))) encNat (x.cost, x.budget),
    fun a b h ↦ by
      have hp := (encPair (encList (encList (encOption encNat))) encNat).injective h
      cases a; cases b; simp only [Prod.mk.injEq] at hp
      rw [hp.1, hp.2]⟩

/-- Underlying simple graph on `Fin inst.cost.length` whose edges are pairs `{u, v}` with
`u ≠ v` and finite cost in `costTableGet inst.cost`. -/
def pmGraph (inst : MinWeightPMInst) : SimpleGraph (Fin inst.cost.length) where
  Adj u v := u ≠ v ∧ (costTableGet inst.cost u.1 v.1).isSome
  symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, by rw [costTableGet_symm]; exact h⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

/-- Adjacency characterization for `pmGraph`. -/
theorem pmGraph_adj_iff (inst : MinWeightPMInst) (u v : Fin inst.cost.length) :
    (pmGraph inst).Adj u v ↔ u ≠ v ∧ (costTableGet inst.cost u.1 v.1).isSome := by
  unfold pmGraph; rfl

/-- Decidability of adjacency in `pmGraph inst`. -/
instance instDecidableRelPMGraph (inst : MinWeightPMInst) : DecidableRel (pmGraph inst).Adj :=
  fun u v ↦ decidable_of_iff' _ (pmGraph_adj_iff inst u v)

/-- Symmetric nonnegative weight of an unordered pair in `inst`. -/
def pmEdgeWeight (inst : MinWeightPMInst) : Sym2 (Fin inst.cost.length) → ℕ :=
  Sym2.lift ⟨fun u v ↦ (costTableGet inst.cost u.1 v.1).getD 0,
    fun u v ↦ by simp [costTableGet_symm]⟩

/-- Evaluation of `pmEdgeWeight` on an unordered pair `s(u, v)`. -/
@[simp]
theorem pmEdgeWeight_mk (inst : MinWeightPMInst) (u v : Fin inst.cost.length) :
    pmEdgeWeight inst s(u, v) = (costTableGet inst.cost u.1 v.1).getD 0 := by
  unfold pmEdgeWeight; rfl

/-- Total weight of a subgraph `M` of `pmGraph inst`. -/
noncomputable def pmSubgraphCost (inst : MinWeightPMInst) (M : (pmGraph inst).Subgraph) : ℕ := by
  classical
  exact ∑ e ∈ M.edgeSet.toFinset, pmEdgeWeight inst e

/-- Sum characterization of `pmSubgraphCost`. -/
theorem pmSubgraphCost_eq (inst : MinWeightPMInst) (M : (pmGraph inst).Subgraph)
    [Fintype M.edgeSet] :
    pmSubgraphCost inst M = ∑ e ∈ M.edgeSet.toFinset, pmEdgeWeight inst e := by
  unfold pmSubgraphCost
  congr 1; ext e; simp

/-- Existence of a perfect matching of `pmGraph inst` with total cost at most `inst.budget`. -/
def HasPerfectMatchingOfCostLe (inst : MinWeightPMInst) : Prop :=
  ∃ M : (pmGraph inst).Subgraph, M.IsPerfectMatching ∧ pmSubgraphCost inst M ≤ inst.budget

/-- Unfolding lemma for `HasPerfectMatchingOfCostLe`. -/
theorem hasPerfectMatchingOfCostLe_iff (inst : MinWeightPMInst) :
    HasPerfectMatchingOfCostLe inst ↔
      ∃ M : (pmGraph inst).Subgraph, M.IsPerfectMatching ∧ pmSubgraphCost inst M ≤ inst.budget := by
  unfold HasPerfectMatchingOfCostLe; rfl

/-- Decision language for `Minimum-Cost Perfect Matching`. -/
def MinWeightPerfectMatching : Set MinWeightPMInst :=
  {inst | HasPerfectMatchingOfCostLe inst}

/-- Membership characterization for `MinWeightPerfectMatching`. -/
theorem mem_MinWeightPerfectMatching_iff (inst : MinWeightPMInst) :
    inst ∈ MinWeightPerfectMatching ↔ HasPerfectMatchingOfCostLe inst := by
  unfold MinWeightPerfectMatching; rfl

/-- Doubled integer edge cost `2 * w(u, v)` (`none` on diagonal or absent edges). -/
@[expose] def pmCost2 (cost : List (List (Option ℕ))) (u v : ℕ) : Option ℤ :=
  if u = v then none else (costTableGet cost u v).map fun w ↦ (2 * (w : ℤ))

/-- Symmetry of `pmCost2`. -/
theorem pmCost2_symm (cost : List (List (Option ℕ))) (u v : ℕ) :
    pmCost2 cost u v = pmCost2 cost v u := by
  unfold pmCost2
  by_cases h : u = v
  · subst h; simp
  · have h' : v ≠ u := Ne.symm h
    simp [h, h', costTableGet_symm]

/-- Diagonal entries of `pmCost2` are `none`. -/
theorem pmCost2_self (cost : List (List (Option ℕ))) (u : ℕ) :
    pmCost2 cost u u = none := by
  simp [pmCost2]

/-- Characterization of `pmCost2` returning `some c`. -/
theorem pmCost2_eq_some_iff (cost : List (List (Option ℕ))) (u v : ℕ) (c : ℤ) :
    pmCost2 cost u v = some c ↔
      u ≠ v ∧ ∃ w : ℕ, costTableGet cost u v = some w ∧ c = 2 * (w : ℤ) := by
  unfold pmCost2
  by_cases h : u = v
  · simp [h]
  · simp only [h, ↓reduceIte, ne_eq, not_false_eq_true, true_and]
    cases hget : costTableGet cost u v with
    | none => simp
    | some w => simp [eq_comm]

/-- Halving a nonnegative integer via bit shift (exact for nonnegative even integers). -/
@[expose] def halfNonneg (x : ℤ) : ℤ := ((x.toNat >>> 1) : ℤ)

/-- `2 * halfNonneg x = x` for nonnegative even `x : ℤ`. -/
theorem two_mul_halfNonneg {x : ℤ} (hx : 0 ≤ x) (heven : 2 ∣ x) :
    2 * halfNonneg x = x := by
  obtain ⟨k, rfl⟩ := heven
  have h1 : (2 * k).toNat = 2 * k.toNat := by omega
  unfold halfNonneg
  rw [h1, Nat.shiftRight_eq_div_pow]
  omega

/-- `halfNonneg x ≥ 0` always. -/
theorem halfNonneg_nonneg (x : ℤ) : 0 ≤ halfNonneg x := by
  unfold halfNonneg; exact Int.natCast_nonneg _

/-- `2 * halfNonneg x ≤ x` for all `x ≥ 0`. -/
theorem two_mul_halfNonneg_le {x : ℤ} (hx : 0 ≤ x) : 2 * halfNonneg x ≤ x := by
  unfold halfNonneg
  rw [Nat.shiftRight_eq_div_pow]
  omega

/-! ### List Combinators with Direct Poly-Time Implementations -/

/-- Functional single-index list update implemented via `zipIdx` and `map`. -/
@[expose] def listSet {α : Type*} (l : List α) (idx : ℕ) (val : α) : List α :=
  l.zipIdx.map fun p ↦ if p.2 = idx then val else p.1

/-- `listSet` preserves list length. -/
theorem listSet_length {α : Type*} (l : List α) (idx : ℕ) (val : α) :
    (listSet l idx val).length = l.length := by
  simp [listSet]

/-- Indexing into `listSet` via `getD`. -/
theorem listSet_getD {α : Type*} (l : List α) (idx i : ℕ) (val d : α) (hi : i < l.length) :
    (listSet l idx val).getD i d = if i = idx then val else l.getD i d := by
  unfold listSet
  have hlen : (l.zipIdx.map fun p ↦ if p.2 = idx then val else p.1).length = l.length := by simp
  rw [List.getD_eq_getElem _ _ (hlen.symm ▸ hi), List.getElem_map, List.getElem_zipIdx,
    List.getD_eq_getElem _ _ hi]
  simp

/-- List membership test for `ℕ` via `List.any`. -/
@[expose] def natMem (l : List ℕ) (x : ℕ) : Bool :=
  l.any fun y ↦ decide (y = x)

/-- `natMem l x = true` iff `x ∈ l`. -/
theorem natMem_eq_true_iff (l : List ℕ) (x : ℕ) : natMem l x = true ↔ x ∈ l := by
  simp [natMem]

/-- Length of the longest common prefix of two `ℕ` lists. -/
@[expose] def commonPrefixLen (a b : List ℕ) : ℕ :=
  let m := min a.length b.length
  ((List.range m).find? fun i ↦ decide (a.getD i 0 ≠ b.getD i 0)).getD m

/-- Rotate a list left by `k` positions. -/
@[expose] def rotateList {α : Type*} (l : List α) (k : ℕ) : List α :=
  l.drop k ++ l.take k

/-- First index `j < l.length` satisfying predicate `p`, or `0` if none. -/
@[expose] def findIdxDefault {α : Type*} (l : List α) (p : α → Bool) : ℕ :=
  ((l.zipIdx.find? fun q ↦ p q.1).map Prod.snd).getD 0

/-- Optional minimum of two `Option ℤ` values (`none` represents `+∞`). -/
@[expose] def optMinInt : Option ℤ → Option ℤ → Option ℤ
  | none, b => b
  | a, none => a
  | some a, some b => some (if a ≤ b then a else b)

/-- Minimum of a list of `Option ℤ` values (`none` represents `+∞`). -/
@[expose] def optMinList (l : List (Option ℤ)) : Option ℤ :=
  l.foldl optMinInt none

/-- Characterization of `optMinList l = none`. -/
theorem optMinList_eq_none_iff (l : List (Option ℤ)) :
    optMinList l = none ↔ ∀ x ∈ l, x = none := by
  have hgen : ∀ (init : Option ℤ) (xs : List (Option ℤ)),
      xs.foldl optMinInt init = none ↔ init = none ∧ ∀ x ∈ xs, x = none := by
    intro init xs
    induction xs generalizing init with
    | nil => simp
    | cons a t ih =>
      rw [List.foldl_cons, ih]
      cases init <;> cases a <;> simp [optMinInt]
  simpa [optMinList] using hgen none l

/-- Characterization of `optMinList l = some d`. -/
theorem optMinList_eq_some_iff (l : List (Option ℤ)) (d : ℤ) :
    optMinList l = some d ↔
      some d ∈ l ∧ ∀ v : ℤ, some v ∈ l → d ≤ v := by
  have hgen : ∀ (init : Option ℤ) (xs : List (Option ℤ)),
      xs.foldl optMinInt init = some d ↔
        (init = some d ∨ some d ∈ xs) ∧
        (∀ v, init = some v → d ≤ v) ∧
        (∀ v, some v ∈ xs → d ≤ v) := by
    intro init xs
    induction xs generalizing init with
    | nil =>
      cases init with
      | none => simp
      | some a =>
        simp only [List.foldl_nil, Option.some.injEq, List.not_mem_nil, or_false,
          IsEmpty.forall_iff, implies_true, and_true, forall_eq']
        exact ⟨fun h ↦ ⟨h, h.ge⟩, fun ⟨h, _⟩ ↦ h⟩
    | cons a t ih =>
      rw [List.foldl_cons, ih]
      cases init with
      | none =>
        cases a with
        | none => simp [optMinInt]
        | some a =>
          simp only [optMinInt, List.mem_cons, Option.some.injEq, reduceCtorEq, false_or,
            IsEmpty.forall_iff, implies_true, true_and, forall_eq_or_imp, forall_eq']
          tauto
      | some init =>
        cases a with
        | none =>
          simp [optMinInt]
        | some a =>
          simp only [optMinInt, List.mem_cons, Option.some.injEq, forall_eq', forall_eq_or_imp]
          by_cases h : init ≤ a
          · simp only [h, ↓reduceIte]
            constructor
            · rintro ⟨rfl | hmem, hle1, hle2⟩
              · exact ⟨Or.inl rfl, le_rfl, h, hle2⟩
              · exact ⟨Or.inr (Or.inr hmem), hle1, hle1.trans h, hle2⟩
            · rintro ⟨(rfl | rfl | hmem), h1, h2, h3⟩
              · exact ⟨Or.inl rfl, le_rfl, h3⟩
              · exact ⟨Or.inl (le_antisymm h h1), h1, h3⟩
              · exact ⟨Or.inr hmem, h1, h3⟩
          · simp only [h, ↓reduceIte]
            have hlt : a ≤ init := by omega
            constructor
            · rintro ⟨rfl | hmem, hle1, hle2⟩
              · exact ⟨Or.inr (Or.inl rfl), hlt, le_rfl, hle2⟩
              · exact ⟨Or.inr (Or.inr hmem), hle1.trans hlt, hle1, hle2⟩
            · rintro ⟨(rfl | rfl | hmem), h1, h2, h3⟩
              · exact ⟨Or.inl (le_antisymm hlt h2), h2, h3⟩
              · exact ⟨Or.inl rfl, le_rfl, h3⟩
              · exact ⟨Or.inr hmem, h2, h3⟩
  simpa [optMinList] using hgen none l

/-! ### Flat State Representation for Edmonds' Primal-Dual Weighted Blossom Algorithm -/

/-- A non-trivial odd blossom stored in the laminar family. -/
@[ext]
structure BlossomRec where
  /-- Nonnegative even dual variable `z_B`. -/
  z : ℤ
  /-- Odd-length (`≥ 3`) cycle of direct child blossom IDs `[c_0, c_1, ..., c_{2k}]`,
  where `c_0` is the base sub-blossom. -/
  sub : List ℕ
  /-- Original tight edges `[(u_0, v_0), ..., (u_{2k}, v_{2k})]` with `u_t ∈ c_t` and
  `v_t ∈ c_{(t + 1) % L}`; odd indices `1, 3, ..., 2k - 1` are matched. -/
  bridge : List (ℕ × ℕ)
  /-- Length-`n` Boolean membership mask of original vertices in this blossom. -/
  verts : List Bool
  /-- Original base vertex `r(B) ∈ B`. -/
  base : ℕ
  deriving DecidableEq

/-- Full primal-dual state of Edmonds' weighted blossom algorithm on `n` vertices. -/
@[ext]
structure BlossomState where
  /-- Length-`n` matching vector on original vertices. -/
  mate : List (Option ℕ)
  /-- Length-`n` integer vertex duals `y_v`. -/
  y : List ℤ
  /-- Length-`n` table of active non-trivial blossoms; slot `k` has blossom ID `n + k`. -/
  blossoms : List (Option BlossomRec)
  /-- Length-`n` map from each original vertex to its enclosing surface blossom ID in `[0, 2n)`. -/
  surface : List ℕ
  /-- Length-`2n` Hungarian forest labels: `0` = Free, `1` = Outer (`+`), `2` = Inner (`-`). -/
  label : List ℕ
  /-- Length-`2n` parent edge `(parV, childV)` (in original vertices) for non-root tree blossoms. -/
  parentEdge : List (Option (ℕ × ℕ))
  /-- Length-`2n` root surface blossom ID of the alternating tree containing each blossom. -/
  root : List ℕ
  /-- Termination flag: `none` = running, `some true` = optimal PM found, `some false` = no PM. -/
  done : Option Bool
  deriving DecidableEq

/-- Membership of original vertex `v` in blossom `b` (singleton if `b < n`, else table lookup). -/
@[expose] def blossomVerts (n : ℕ) (blossoms : List (Option BlossomRec)) (b v : ℕ) : Bool :=
  if b < n then decide (v = b)
  else match blossoms.getD (b - n) none with
    | some r => r.verts.getD v false
    | none => false

/-- Original base vertex of blossom `b` (`b` itself if singleton `b < n`). -/
@[expose] def blossomBase (n : ℕ) (blossoms : List (Option BlossomRec)) (b : ℕ) : ℕ :=
  if b < n then b
  else match blossoms.getD (b - n) none with
    | some r => r.base
    | none => b

/-- Inter-surface slack `2 * w(u, v) - y[u] - y[v]` for an edge `(u, v)`. -/
@[expose] def edgeSlack (cost : List (List (Option ℕ))) (y : List ℤ) (u v : ℕ) : Option ℤ :=
  (pmCost2 cost u v).map fun c ↦ c - y.getD u 0 - y.getD v 0

/-- Whether `(u, v)` is a tight edge between distinct surface blossoms (`slack = 0`). -/
@[expose] def isTightEdge (cost : List (List (Option ℕ))) (y : List ℤ) (u v : ℕ) : Bool :=
  match edgeSlack cost y u v with
  | some d => decide (d = 0)
  | none => false

/-- Parent surface blossom of `b` in the alternating forest (via `parentEdge[b]`). -/
@[expose] def parentBlossom (s : BlossomState) (b : ℕ) : Option ℕ :=
  match s.parentEdge.getD b none with
  | none => none
  | some (p, _) => some (s.surface.getD p p)

/-- One upward step for building the path from root down to `b`. -/
@[expose] def pathStep (s : BlossomState) (st : ℕ × List ℕ) : ℕ × List ℕ :=
  match parentBlossom s st.1 with
  | none => st
  | some p => (p, p :: st.2)

/-- Path of surface blossoms from the tree root down to `b`, computed in `n` bounded steps. -/
@[expose] def pathFromRoot (n : ℕ) (s : BlossomState) (b : ℕ) : List ℕ :=
  ((pathStep s)^[n] (b, [b])).2

/-- First free slot `k < n` in `blossoms`, or `0` if full. -/
@[expose] def allocBlossomSlot (n : ℕ) (blossoms : List (Option BlossomRec)) : ℕ :=
  ((List.range n).find? fun k ↦ (blossoms.getD k none).isNone).getD 0

/-- First pair `(u, v) ∈ [0, n) × [0, n)` satisfying predicate `p`. -/
@[expose] def findPair (n : ℕ) (p : ℕ → ℕ → Bool) : Option (ℕ × ℕ) :=
  ((List.range n).flatMap fun u ↦ (List.range n).map fun v ↦ (u, v)).find? fun q ↦ p q.1 q.2

/-! ### Rerooting Nested Blossoms via Bounded Worklist -/

/-- Apply a list of vertex-disjoint symmetric matching assignments `(a, b)` to `mate`. -/
@[expose] def applyMatchPairs (mate : List (Option ℕ)) (pairs : List (ℕ × ℕ)) : List (Option ℕ) :=
  (List.range mate.length).map fun x ↦
    match pairs.find? fun e ↦ decide (e.1 = x) || decide (e.2 = x) with
    | some e => some (if e.1 = x then e.2 else e.1)
    | none => mate.getD x none

/-- One step of the bounded-worklist blossom rerooting procedure. -/
@[expose] def rerootStep (n : ℕ)
    (st : (List (Option ℕ) × List (Option BlossomRec)) × List (ℕ × ℕ)) :
    (List (Option ℕ) × List (Option BlossomRec)) × List (ℕ × ℕ) :=
  match st.2 with
  | [] => st
  | (b, w) :: rest =>
    if b < n then (st.1, rest)
    else
      match st.1.2.getD (b - n) none with
      | none => (st.1, rest)
      | some r =>
        let L := r.sub.length
        let j := findIdxDefault r.sub fun c ↦ blossomVerts n st.1.2 c w
        let childJ := r.sub.getD j 0
        if j = 0 then
          let r' : BlossomRec := { r with base := w }
          let bl' := listSet st.1.2 (b - n) (some r')
          let tasks := (if childJ < n then rest else (childJ, w) :: rest).take (2 * n)
          ((st.1.1, bl'), tasks)
        else
          let idxs : List ℕ :=
            if j % 2 = 0 then
              (List.range j).filter fun t ↦ decide (t % 2 = 0)
            else
              (List.range L).filter fun t ↦ decide (j < t ∧ t % 2 = 0)
          let newEdges := idxs.map fun t ↦ r.bridge.getD t (0, 0)
          let mate' := applyMatchPairs st.1.1 newEdges
          let childTasks := idxs.flatMap fun t ↦
            let e := r.bridge.getD t (0, 0)
            let c1 := r.sub.getD t 0
            let c2 := r.sub.getD ((t + 1) % L) 0
            (if c1 < n then [] else [(c1, e.1)]) ++ (if c2 < n then [] else [(c2, e.2)])
          let r' : BlossomRec :=
            { r with
              sub := rotateList r.sub j
              bridge := rotateList r.bridge j
              base := w }
          let bl' := listSet st.1.2 (b - n) (some r')
          let tasks :=
            ((if childJ < n then [] else [(childJ, w)]) ++ childTasks ++ rest).take (2 * n)
          ((mate', bl'), tasks)

/-- Execute `n` steps of `rerootStep` on an initial list of `(blossom, newBase)` tasks. -/
@[expose] def runReroot (n : ℕ) (mate : List (Option ℕ)) (blossoms : List (Option BlossomRec))
    (tasks : List (ℕ × ℕ)) : List (Option ℕ) × List (Option BlossomRec) :=
  ((rerootStep n)^[n] ((mate, blossoms), tasks)).1

/-! ### The Six Primal-Dual Operations -/

/-- Initialize the primal-dual state on `inst`. -/
@[expose] def initState (inst : MinWeightPMInst) : BlossomState :=
  let n := inst.cost.length
  { mate := List.replicate n none
    y := List.replicate n 0
    blossoms := List.replicate n none
    surface := List.range n
    label := (List.range (2 * n)).map fun b ↦ if b < n then 1 else 0
    parentEdge := List.replicate (2 * n) none
    root := List.range (2 * n)
    done := if n = 0 then some true else if n % 2 = 1 then some false else none }

/-- Reset the Hungarian alternating forest after an augmentation, keeping all blossoms. -/
@[expose] def resetForest (n : ℕ) (mate : List (Option ℕ)) (y : List ℤ)
    (blossoms : List (Option BlossomRec)) (surface : List ℕ) : BlossomState :=
  let hasExposed := (List.range n).any fun v ↦ (mate.getD v none).isNone
  let label := (List.range (2 * n)).map fun b ↦
    if natMem surface b && (mate.getD (blossomBase n blossoms b) none).isNone then 1 else 0
  { mate := mate
    y := y
    blossoms := blossoms
    surface := surface
    label := label
    parentEdge := List.replicate (2 * n) none
    root := List.range (2 * n)
    done := if hasExposed then none else some true }

/-- Augment the matching along the alternating path between two distinct trees via `(u, v)`. -/
@[expose] def doAugment (n : ℕ) (s : BlossomState) (u v : ℕ) : BlossomState :=
  let bu := s.surface.getD u u
  let bv := s.surface.getD v v
  let pathU := pathFromRoot n s bu
  let pathV := pathFromRoot n s bv
  let edgesOf (p : List ℕ) : List (ℕ × ℕ) :=
    ((List.range p.length).filter fun idx ↦ decide (idx % 2 = 1)).map fun idx ↦
      (s.parentEdge.getD (p.getD idx 0) none).getD (0, 0)
  let newEdges := edgesOf pathU ++ [(u, v)] ++ edgesOf pathV
  let tasks := newEdges.flatMap fun e ↦
    let b1 := s.surface.getD e.1 e.1
    let b2 := s.surface.getD e.2 e.2
    (if b1 < n then [] else [(b1, e.1)]) ++ (if b2 < n then [] else [(b2, e.2)])
  let (mate1, bl1) := runReroot n s.mate s.blossoms tasks
  let mate2 := applyMatchPairs mate1 newEdges
  resetForest n mate2 s.y bl1 s.surface

/-- Grow the alternating tree across tight Outer–Free edge `(u, v)`. -/
@[expose] def doGrow (n : ℕ) (s : BlossomState) (u v : ℕ) : BlossomState :=
  let bu := s.surface.getD u u
  let bv := s.surface.getD v v
  let r := blossomBase n s.blossoms bv
  let m := (s.mate.getD r none).getD r
  let bm := s.surface.getD m m
  let rt := s.root.getD bu bu
  { s with
    label := listSet (listSet s.label bv 2) bm 1
    parentEdge := listSet (listSet s.parentEdge bv (some (u, v))) bm (some (r, m))
    root := listSet (listSet s.root bv rt) bm rt }

/-- Shrink the odd cycle formed by tight same-tree Outer–Outer edge `(u, v)`. -/
@[expose] def doShrink (n : ℕ) (s : BlossomState) (u v : ℕ) : BlossomState :=
  let bu := s.surface.getD u u
  let bv := s.surface.getD v v
  let pathU := pathFromRoot n s bu
  let pathV := pathFromRoot n s bv
  let l := commonPrefixLen pathU pathV
  let a := pathU.getD (l - 1) bu
  let downU := pathU.drop (l - 1)
  let downV := pathV.drop l
  let cycle := downU ++ downV.reverse
  let bridgesU := (downU.drop 1).map fun c ↦ (s.parentEdge.getD c none).getD (0, 0)
  let bridgesV := downV.reverse.map fun c ↦
    let e := (s.parentEdge.getD c none).getD (0, 0); (e.2, e.1)
  let cycleBridges := bridgesU ++ [(u, v)] ++ bridgesV
  let slot := allocBlossomSlot n s.blossoms
  let newId := n + slot
  let verts := (List.range n).map fun x ↦ natMem cycle (s.surface.getD x x)
  let base := blossomBase n s.blossoms a
  let recB : BlossomRec := ⟨0, cycle, cycleBridges, verts, base⟩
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
    else
      listSet s.root newId rootA
  { s with
    blossoms := bl'
    surface := surface'
    label := label'
    parentEdge := parentEdge'
    root := root' }

/-- Expand an Inner surface blossom `b ≥ n` with `z = 0`. -/
@[expose] def doExpand (n : ℕ) (s : BlossomState) (b : ℕ) : BlossomState :=
  match s.blossoms.getD (b - n) none with
  | none => s
  | some r =>
    let L := r.sub.length
    let entry := (s.parentEdge.getD b none).getD (0, 0)
    let rt := s.root.getD b b
    let j := findIdxDefault r.sub fun c ↦ blossomVerts n s.blossoms c entry.2
    let updates : List (ℕ × ℕ × Option (ℕ × ℕ) × ℕ) :=
      let first := [(r.sub.getD j 0, 2, some entry, rt)]
      if j = 0 then first
      else if j % 2 = 1 then
        first ++ ((List.range (L - j)).map fun step ↦
          let t := j + step
          let cNext := r.sub.getD ((t + 1) % L) 0
          let e := r.bridge.getD t (0, 0)
          let lbl := if step % 2 = 0 then 1 else 2
          (cNext, lbl, some e, rt))
      else
        first ++ ((List.range j).map fun step ↦
          let t := j - 1 - step
          let cNext := r.sub.getD t 0
          let e := r.bridge.getD t (0, 0)
          let lbl := if step % 2 = 0 then 1 else 2
          (cNext, lbl, some (e.2, e.1), rt))
    let bl' := listSet s.blossoms (b - n) none
    let surface' := (List.range n).map fun x ↦
      if s.surface.getD x x = b then
        (r.sub.find? fun c ↦ blossomVerts n bl' c x).getD x
      else s.surface.getD x x
    let label' := (List.range (2 * n)).map fun c ↦
      match updates.find? fun u ↦ decide (u.1 = c) with
      | some u => u.2.1
      | none => if c = b || natMem r.sub c then 0 else s.label.getD c 0
    let parent' := (List.range (2 * n)).map fun c ↦
      match updates.find? fun u ↦ decide (u.1 = c) with
      | some u => u.2.2.1
      | none => if c = b || natMem r.sub c then none else s.parentEdge.getD c none
    let root' := (List.range (2 * n)).map fun c ↦
      match updates.find? fun u ↦ decide (u.1 = c) with
      | some u => u.2.2.2
      | none => if c = b || natMem r.sub c then c else s.root.getD c c
    { s with
      blossoms := bl'
      surface := surface'
      label := label'
      parentEdge := parent'
      root := root' }

/-- List of all candidate dual steps `δ₁`, `δ₂`, `δ₃` (`none` = no constraint). -/
@[expose] def deltaCandidates (cost : List (List (Option ℕ))) (s : BlossomState) :
    List (Option ℤ) :=
  let n := cost.length
  let c12 := (List.range n).flatMap fun u ↦
    let bu := s.surface.getD u u
    if s.label.getD bu 0 = 1 then
      (List.range n).map fun v ↦
        let bv := s.surface.getD v v
        if bu = bv then none
        else match edgeSlack cost s.y u v with
          | none => none
          | some sl =>
            let lbv := s.label.getD bv 0
            if lbv = 1 then some (halfNonneg sl)
            else if lbv = 0 then some sl
            else none
    else []
  let c3 := (List.range n).map fun k ↦
    if s.label.getD (n + k) 0 = 2 then
      match s.blossoms.getD k none with
      | some r => some (halfNonneg r.z)
      | none => none
    else none
  c12 ++ c3

/-- Compute the maximum dual step `δ = min(δ₁, δ₂, δ₃)` (`none` if `+∞`). -/
@[expose] def computeDelta (cost : List (List (Option ℕ))) (s : BlossomState) : Option ℤ :=
  optMinList (deltaCandidates cost s)

/-- Apply dual step `d` to all Outer/Inner vertex duals `y` and surface blossom duals `z`. -/
@[expose] def doDualUpdate (n : ℕ) (s : BlossomState) (d : ℤ) : BlossomState :=
  let y' := (List.range n).map fun v ↦
    let lb := s.label.getD (s.surface.getD v v) 0
    if lb = 1 then s.y.getD v 0 + d
    else if lb = 2 then s.y.getD v 0 - d
    else s.y.getD v 0
  let bl' := (List.range n).map fun k ↦
    match s.blossoms.getD k none with
    | none => none
    | some r =>
      let lb := s.label.getD (n + k) 0
      if lb = 1 then some { r with z := r.z + 2 * d }
      else if lb = 2 then some { r with z := r.z - 2 * d }
      else some r
  { s with y := y', blossoms := bl' }

/-- One step of Edmonds' primal-dual weighted blossom algorithm. -/
@[expose] def blossomStep (cost : List (List (Option ℕ))) (s : BlossomState) : BlossomState :=
  if s.done.isSome then s
  else
    let n := cost.length
    match (List.range n).find? fun k ↦
        decide (s.label.getD (n + k) 0 = 2) &&
          match s.blossoms.getD k none with
          | some r => decide (r.z = 0)
          | none => false with
    | some k => doExpand n s (n + k)
    | none =>
      match findPair n fun u v ↦
          let bu := s.surface.getD u u
          let bv := s.surface.getD v v
          decide (s.label.getD bu 0 = 1) && decide (s.label.getD bv 0 = 1) &&
            decide (s.root.getD bu bu ≠ s.root.getD bv bv) && isTightEdge cost s.y u v with
      | some (u, v) => doAugment n s u v
      | none =>
        match findPair n fun u v ↦
            let bu := s.surface.getD u u
            let bv := s.surface.getD v v
            decide (s.label.getD bu 0 = 1) && decide (s.label.getD bv 0 = 1) &&
              decide (bu ≠ bv) && decide (s.root.getD bu bu = s.root.getD bv bv) &&
              isTightEdge cost s.y u v with
        | some (u, v) => doShrink n s u v
        | none =>
          match findPair n fun u v ↦
              let bu := s.surface.getD u u
              let bv := s.surface.getD v v
              decide (s.label.getD bu 0 = 1) && decide (s.label.getD bv 0 = 0) &&
                isTightEdge cost s.y u v with
          | some (u, v) => doGrow n s u v
          | none =>
            match computeDelta cost s with
            | none => { s with done := some false }
            | some d => doDualUpdate n s d

/-- Number of iterations sufficient for Edmonds' algorithm to terminate on `n` vertices. -/
@[expose] def edmondsSteps (n : ℕ) : ℕ := 2 * n * n + 6 * n + 2

/-- Run Edmonds' primal-dual weighted blossom algorithm on `inst`. -/
@[expose] def edmondsFinalState (inst : MinWeightPMInst) : BlossomState :=
  (blossomStep inst.cost)^[edmondsSteps inst.cost.length] (initState inst)

/-- Doubled total cost of a matching vector `mate` on `cost` (`∑_v w(v, mate[v])`, which equals
`2 * ∑_{e ∈ M} w(e)`). -/
@[expose] def matchingDoubleCost (cost : List (List (Option ℕ))) (mate : List (Option ℕ)) : ℕ :=
  ((List.range cost.length).map fun u ↦
    match mate.getD u none with
    | none => 0
    | some v => (costTableGet cost u v).getD 0).sum

/-- Evaluation lemma for `matchingDoubleCost`. -/
theorem matchingDoubleCost_eq (cost : List (List (Option ℕ))) (mate : List (Option ℕ)) :
    matchingDoubleCost cost mate =
      ((List.range cost.length).map fun u ↦
        match mate.getD u none with
        | none => 0
        | some v => (costTableGet cost u v).getD 0).sum := by
  unfold matchingDoubleCost; rfl

/-- Polynomial-time decider for `MinWeightPerfectMatching`. -/
@[expose] def decideMinWeightPM (inst : MinWeightPMInst) : Bool :=
  let s := edmondsFinalState inst
  match s.done with
  | some true => decide (matchingDoubleCost inst.cost s.mate ≤ 2 * inst.budget)
  | _ => false

/-- Evaluation lemma for `decideMinWeightPM`. -/
theorem decideMinWeightPM_eq (inst : MinWeightPMInst) :
    decideMinWeightPM inst =
      match (edmondsFinalState inst).done with
      | some true => decide (matchingDoubleCost inst.cost (edmondsFinalState inst).mate ≤
          2 * inst.budget)
      | _ => false := by
  unfold decideMinWeightPM; rfl

/-! ### Characterization Lemmas for Public Definitions -/

/-- Characterization of `pmCost2`. -/
theorem pmCost2_eq (cost : List (List (Option ℕ))) (u v : ℕ) :
    pmCost2 cost u v =
      if u = v then none else (costTableGet cost u v).map fun w ↦ (2 * (w : ℤ)) :=
  rfl

/-- Characterization of `halfNonneg`. -/
theorem halfNonneg_eq (x : ℤ) : halfNonneg x = ((x.toNat >>> 1) : ℤ) :=
  rfl

/-- Characterization of `listSet`. -/
theorem listSet_eq {α : Type*} (l : List α) (idx : ℕ) (val : α) :
    listSet l idx val = l.zipIdx.map fun p ↦ if p.2 = idx then val else p.1 :=
  rfl

/-- Characterization of `natMem`. -/
theorem natMem_eq (l : List ℕ) (x : ℕ) : natMem l x = l.any fun y ↦ decide (y = x) :=
  rfl

/-- Characterization of `commonPrefixLen`. -/
theorem commonPrefixLen_eq (a b : List ℕ) :
    commonPrefixLen a b =
      let m := min a.length b.length
      ((List.range m).find? fun i ↦ decide (a.getD i 0 ≠ b.getD i 0)).getD m :=
  rfl

/-- Characterization of `rotateList`. -/
theorem rotateList_eq {α : Type*} (l : List α) (k : ℕ) :
    rotateList l k = l.drop k ++ l.take k :=
  rfl

/-- Characterization of `findIdxDefault`. -/
theorem findIdxDefault_eq {α : Type*} (l : List α) (p : α → Bool) :
    findIdxDefault l p = ((l.zipIdx.find? fun q ↦ p q.1).map Prod.snd).getD 0 :=
  rfl

/-- Characterization of `optMinInt`. -/
theorem optMinInt_eq (a b : Option ℤ) :
    optMinInt a b =
      match a, b with
      | none, b => b
      | a, none => a
      | some a, some b => some (if a ≤ b then a else b) := by
  cases a <;> cases b <;> rfl

/-- Characterization of `optMinList`. -/
theorem optMinList_eq (l : List (Option ℤ)) : optMinList l = l.foldl optMinInt none :=
  rfl

/-- Characterization of `blossomVerts`. -/
theorem blossomVerts_eq (n : ℕ) (blossoms : List (Option BlossomRec)) (b v : ℕ) :
    blossomVerts n blossoms b v =
      if b < n then decide (v = b)
      else match blossoms.getD (b - n) none with
        | some r => r.verts.getD v false
        | none => false :=
  rfl

/-- Characterization of `blossomBase`. -/
theorem blossomBase_eq (n : ℕ) (blossoms : List (Option BlossomRec)) (b : ℕ) :
    blossomBase n blossoms b =
      if b < n then b
      else match blossoms.getD (b - n) none with
        | some r => r.base
        | none => b :=
  rfl

/-- Characterization of `edgeSlack`. -/
theorem edgeSlack_eq (cost : List (List (Option ℕ))) (y : List ℤ) (u v : ℕ) :
    edgeSlack cost y u v = (pmCost2 cost u v).map fun c ↦ c - y.getD u 0 - y.getD v 0 :=
  rfl

/-- Characterization of `isTightEdge`. -/
theorem isTightEdge_eq (cost : List (List (Option ℕ))) (y : List ℤ) (u v : ℕ) :
    isTightEdge cost y u v =
      match edgeSlack cost y u v with
      | some d => decide (d = 0)
      | none => false :=
  rfl

/-- Characterization of `parentBlossom`. -/
theorem parentBlossom_eq (s : BlossomState) (b : ℕ) :
    parentBlossom s b =
      match s.parentEdge.getD b none with
      | none => none
      | some (p, _) => some (s.surface.getD p p) :=
  rfl

/-- Characterization of `pathStep`. -/
theorem pathStep_eq (s : BlossomState) (st : ℕ × List ℕ) :
    pathStep s st =
      match parentBlossom s st.1 with
      | none => st
      | some p => (p, p :: st.2) :=
  rfl

/-- Characterization of `pathFromRoot`. -/
theorem pathFromRoot_eq (n : ℕ) (s : BlossomState) (b : ℕ) :
    pathFromRoot n s b = ((pathStep s)^[n] (b, [b])).2 :=
  rfl

/-- Characterization of `allocBlossomSlot`. -/
theorem allocBlossomSlot_eq (n : ℕ) (blossoms : List (Option BlossomRec)) :
    allocBlossomSlot n blossoms =
      ((List.range n).find? fun k ↦ (blossoms.getD k none).isNone).getD 0 :=
  rfl

/-- Characterization of `findPair`. -/
theorem findPair_eq (n : ℕ) (p : ℕ → ℕ → Bool) :
    findPair n p =
      ((List.range n).flatMap fun u ↦ (List.range n).map fun v ↦ (u, v)).find?
        fun q ↦ p q.1 q.2 :=
  rfl

/-- Characterization of `applyMatchPairs`. -/
theorem applyMatchPairs_eq (mate : List (Option ℕ)) (pairs : List (ℕ × ℕ)) :
    applyMatchPairs mate pairs =
      (List.range mate.length).map fun x ↦
        match pairs.find? fun e ↦ decide (e.1 = x) || decide (e.2 = x) with
        | some e => some (if e.1 = x then e.2 else e.1)
        | none => mate.getD x none :=
  rfl

/-- Characterization of `rerootStep`. -/
theorem rerootStep_eq (n : ℕ)
    (st : (List (Option ℕ) × List (Option BlossomRec)) × List (ℕ × ℕ)) :
    rerootStep n st =
      match st.2 with
      | [] => st
      | (b, w) :: rest =>
        if b < n then (st.1, rest)
        else
          match st.1.2.getD (b - n) none with
          | none => (st.1, rest)
          | some r =>
            let L := r.sub.length
            let j := findIdxDefault r.sub fun c ↦ blossomVerts n st.1.2 c w
            let childJ := r.sub.getD j 0
            if j = 0 then
              let r' : BlossomRec := { r with base := w }
              let bl' := listSet st.1.2 (b - n) (some r')
              let tasks := (if childJ < n then rest else (childJ, w) :: rest).take (2 * n)
              ((st.1.1, bl'), tasks)
            else
              let idxs : List ℕ :=
                if j % 2 = 0 then
                  (List.range j).filter fun t ↦ decide (t % 2 = 0)
                else
                  (List.range L).filter fun t ↦ decide (j < t ∧ t % 2 = 0)
              let newEdges := idxs.map fun t ↦ r.bridge.getD t (0, 0)
              let mate' := applyMatchPairs st.1.1 newEdges
              let childTasks := idxs.flatMap fun t ↦
                let e := r.bridge.getD t (0, 0)
                let c1 := r.sub.getD t 0
                let c2 := r.sub.getD ((t + 1) % L) 0
                (if c1 < n then [] else [(c1, e.1)]) ++ (if c2 < n then [] else [(c2, e.2)])
              let r' : BlossomRec :=
                { r with
                  sub := rotateList r.sub j
                  bridge := rotateList r.bridge j
                  base := w }
              let bl' := listSet st.1.2 (b - n) (some r')
              let tasks :=
                ((if childJ < n then [] else [(childJ, w)]) ++ childTasks ++ rest).take (2 * n)
              ((mate', bl'), tasks) :=
  rfl

/-- Characterization of `runReroot`. -/
theorem runReroot_eq (n : ℕ) (mate : List (Option ℕ)) (blossoms : List (Option BlossomRec))
    (tasks : List (ℕ × ℕ)) :
    runReroot n mate blossoms tasks = ((rerootStep n)^[n] ((mate, blossoms), tasks)).1 :=
  rfl

/-- Characterization of `initState`. -/
theorem initState_eq (inst : MinWeightPMInst) :
    initState inst =
      let n := inst.cost.length
      { mate := List.replicate n none
        y := List.replicate n 0
        blossoms := List.replicate n none
        surface := List.range n
        label := (List.range (2 * n)).map fun b ↦ if b < n then 1 else 0
        parentEdge := List.replicate (2 * n) none
        root := List.range (2 * n)
        done := if n = 0 then some true else if n % 2 = 1 then some false else none } :=
  rfl

/-- Characterization of `resetForest`. -/
theorem resetForest_eq (n : ℕ) (mate : List (Option ℕ)) (y : List ℤ)
    (blossoms : List (Option BlossomRec)) (surface : List ℕ) :
    resetForest n mate y blossoms surface =
      let hasExposed := (List.range n).any fun v ↦ (mate.getD v none).isNone
      let label := (List.range (2 * n)).map fun b ↦
        if natMem surface b && (mate.getD (blossomBase n blossoms b) none).isNone then 1 else 0
      { mate := mate
        y := y
        blossoms := blossoms
        surface := surface
        label := label
        parentEdge := List.replicate (2 * n) none
        root := List.range (2 * n)
        done := if hasExposed then none else some true } :=
  rfl

/-- Characterization of `doAugment`. -/
theorem doAugment_eq (n : ℕ) (s : BlossomState) (u v : ℕ) :
    doAugment n s u v =
      let bu := s.surface.getD u u
      let bv := s.surface.getD v v
      let pathU := pathFromRoot n s bu
      let pathV := pathFromRoot n s bv
      let edgesOf (p : List ℕ) : List (ℕ × ℕ) :=
        ((List.range p.length).filter fun idx ↦ decide (idx % 2 = 1)).map fun idx ↦
          (s.parentEdge.getD (p.getD idx 0) none).getD (0, 0)
      let newEdges := edgesOf pathU ++ [(u, v)] ++ edgesOf pathV
      let tasks := newEdges.flatMap fun e ↦
        let b1 := s.surface.getD e.1 e.1
        let b2 := s.surface.getD e.2 e.2
        (if b1 < n then [] else [(b1, e.1)]) ++ (if b2 < n then [] else [(b2, e.2)])
      let (mate1, bl1) := runReroot n s.mate s.blossoms tasks
      let mate2 := applyMatchPairs mate1 newEdges
      resetForest n mate2 s.y bl1 s.surface :=
  rfl

/-- Characterization of `doGrow`. -/
theorem doGrow_eq (n : ℕ) (s : BlossomState) (u v : ℕ) :
    doGrow n s u v =
      let bu := s.surface.getD u u
      let bv := s.surface.getD v v
      let r := blossomBase n s.blossoms bv
      let m := (s.mate.getD r none).getD r
      let bm := s.surface.getD m m
      let rt := s.root.getD bu bu
      { s with
        label := listSet (listSet s.label bv 2) bm 1
        parentEdge := listSet (listSet s.parentEdge bv (some (u, v))) bm (some (r, m))
        root := listSet (listSet s.root bv rt) bm rt } :=
  rfl

/-- Characterization of `doShrink`. -/
theorem doShrink_eq (n : ℕ) (s : BlossomState) (u v : ℕ) :
    doShrink n s u v =
      let bu := s.surface.getD u u
      let bv := s.surface.getD v v
      let pathU := pathFromRoot n s bu
      let pathV := pathFromRoot n s bv
      let l := commonPrefixLen pathU pathV
      let a := pathU.getD (l - 1) bu
      let downU := pathU.drop (l - 1)
      let downV := pathV.drop l
      let cycle := downU ++ downV.reverse
      let bridgesU := (downU.drop 1).map fun c ↦ (s.parentEdge.getD c none).getD (0, 0)
      let bridgesV := downV.reverse.map fun c ↦
        let e := (s.parentEdge.getD c none).getD (0, 0); (e.2, e.1)
      let cycleBridges := bridgesU ++ [(u, v)] ++ bridgesV
      let slot := allocBlossomSlot n s.blossoms
      let newId := n + slot
      let verts := (List.range n).map fun x ↦ natMem cycle (s.surface.getD x x)
      let base := blossomBase n s.blossoms a
      let recB : BlossomRec := ⟨0, cycle, cycleBridges, verts, base⟩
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
        else
          listSet s.root newId rootA
      { s with
        blossoms := bl'
        surface := surface'
        label := label'
        parentEdge := parentEdge'
        root := root' } :=
  rfl

/-- Characterization of `doExpand`. -/
theorem doExpand_eq (n : ℕ) (s : BlossomState) (b : ℕ) :
    doExpand n s b =
      match s.blossoms.getD (b - n) none with
      | none => s
      | some r =>
        let L := r.sub.length
        let entry := (s.parentEdge.getD b none).getD (0, 0)
        let rt := s.root.getD b b
        let j := findIdxDefault r.sub fun c ↦ blossomVerts n s.blossoms c entry.2
        let updates : List (ℕ × ℕ × Option (ℕ × ℕ) × ℕ) :=
          let first := [(r.sub.getD j 0, 2, some entry, rt)]
          if j = 0 then first
          else if j % 2 = 1 then
            first ++ ((List.range (L - j)).map fun step ↦
              let t := j + step
              let cNext := r.sub.getD ((t + 1) % L) 0
              let e := r.bridge.getD t (0, 0)
              let lbl := if step % 2 = 0 then 1 else 2
              (cNext, lbl, some e, rt))
          else
            first ++ ((List.range j).map fun step ↦
              let t := j - 1 - step
              let cNext := r.sub.getD t 0
              let e := r.bridge.getD t (0, 0)
              let lbl := if step % 2 = 0 then 1 else 2
              (cNext, lbl, some (e.2, e.1), rt))
        let bl' := listSet s.blossoms (b - n) none
        let surface' := (List.range n).map fun x ↦
          if s.surface.getD x x = b then
            (r.sub.find? fun c ↦ blossomVerts n bl' c x).getD x
          else s.surface.getD x x
        let label' := (List.range (2 * n)).map fun c ↦
          match updates.find? fun u ↦ decide (u.1 = c) with
          | some u => u.2.1
          | none => if c = b || natMem r.sub c then 0 else s.label.getD c 0
        let parent' := (List.range (2 * n)).map fun c ↦
          match updates.find? fun u ↦ decide (u.1 = c) with
          | some u => u.2.2.1
          | none => if c = b || natMem r.sub c then none else s.parentEdge.getD c none
        let root' := (List.range (2 * n)).map fun c ↦
          match updates.find? fun u ↦ decide (u.1 = c) with
          | some u => u.2.2.2
          | none => if c = b || natMem r.sub c then c else s.root.getD c c
        { s with
          blossoms := bl'
          surface := surface'
          label := label'
          parentEdge := parent'
          root := root' } :=
  rfl

/-- Characterization of `deltaCandidates`. -/
theorem deltaCandidates_eq (cost : List (List (Option ℕ))) (s : BlossomState) :
    deltaCandidates cost s =
      let n := cost.length
      let c12 := (List.range n).flatMap fun u ↦
        let bu := s.surface.getD u u
        if s.label.getD bu 0 = 1 then
          (List.range n).map fun v ↦
            let bv := s.surface.getD v v
            if bu = bv then none
            else match edgeSlack cost s.y u v with
              | none => none
              | some sl =>
                let lbv := s.label.getD bv 0
                if lbv = 1 then some (halfNonneg sl)
                else if lbv = 0 then some sl
                else none
        else []
      let c3 := (List.range n).map fun k ↦
        if s.label.getD (n + k) 0 = 2 then
          match s.blossoms.getD k none with
          | some r => some (halfNonneg r.z)
          | none => none
        else none
      c12 ++ c3 :=
  rfl

/-- Characterization of `doDualUpdate`. -/
theorem doDualUpdate_eq (n : ℕ) (s : BlossomState) (d : ℤ) :
    doDualUpdate n s d =
      let y' := (List.range n).map fun v ↦
        let lb := s.label.getD (s.surface.getD v v) 0
        if lb = 1 then s.y.getD v 0 + d
        else if lb = 2 then s.y.getD v 0 - d
        else s.y.getD v 0
      let bl' := (List.range n).map fun k ↦
        match s.blossoms.getD k none with
        | none => none
        | some r =>
          let lb := s.label.getD (n + k) 0
          if lb = 1 then some { r with z := r.z + 2 * d }
          else if lb = 2 then some { r with z := r.z - 2 * d }
          else some r
      { s with y := y', blossoms := bl' } :=
  rfl

/-- Characterization of `blossomStep`. -/
theorem blossomStep_eq (cost : List (List (Option ℕ))) (s : BlossomState) :
    blossomStep cost s =
      if s.done.isSome then s
      else
        let n := cost.length
        match (List.range n).find? fun k ↦
            decide (s.label.getD (n + k) 0 = 2) &&
              match s.blossoms.getD k none with
              | some r => decide (r.z = 0)
              | none => false with
        | some k => doExpand n s (n + k)
        | none =>
          match findPair n fun u v ↦
              let bu := s.surface.getD u u
              let bv := s.surface.getD v v
              decide (s.label.getD bu 0 = 1) && decide (s.label.getD bv 0 = 1) &&
                decide (s.root.getD bu bu ≠ s.root.getD bv bv) && isTightEdge cost s.y u v with
          | some (u, v) => doAugment n s u v
          | none =>
            match findPair n fun u v ↦
                let bu := s.surface.getD u u
                let bv := s.surface.getD v v
                decide (s.label.getD bu 0 = 1) && decide (s.label.getD bv 0 = 1) &&
                  decide (bu ≠ bv) && decide (s.root.getD bu bu = s.root.getD bv bv) &&
                  isTightEdge cost s.y u v with
            | some (u, v) => doShrink n s u v
            | none =>
              match findPair n fun u v ↦
                  let bu := s.surface.getD u u
                  let bv := s.surface.getD v v
                  decide (s.label.getD bu 0 = 1) && decide (s.label.getD bv 0 = 0) &&
                    isTightEdge cost s.y u v with
              | some (u, v) => doGrow n s u v
              | none =>
                match computeDelta cost s with
                | none => { s with done := some false }
                | some d => doDualUpdate n s d :=
  rfl

/-- Characterization of `edmondsSteps`. -/
theorem edmondsSteps_eq (n : ℕ) : edmondsSteps n = 2 * n * n + 6 * n + 2 :=
  rfl

/-- Characterization of `edmondsFinalState`. -/
theorem edmondsFinalState_eq (inst : MinWeightPMInst) :
    edmondsFinalState inst =
      (blossomStep inst.cost)^[edmondsSteps inst.cost.length] (initState inst) :=
  rfl

end Papers.arxiv_2002_10627
