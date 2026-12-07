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

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Edmonds Matching Polytope Duality and Odd-Set Obstruction

This module establishes the primal-dual optimality and infeasibility certificates used by Edmonds'
weighted blossom algorithm:

* Equivalence between symmetric matching vectors (`IsPerfectMatchingVec`) and Mathlib
  `SimpleGraph.Subgraph.IsPerfectMatching`, with exact doubled-cost identity.
* Weak duality for integer vertex duals `y` and nonnegative odd-set duals `z_B`.
* Complementary slackness optimality: a tight perfect matching in which every active odd blossom is
  full achieves the minimum weight over all perfect matchings.
* Elementary Tutte–Berge odd-set infeasibility certificate when no augmenting/dual step exists.
-/

public section

namespace Papers.arxiv_2002_10627

/-! ### Matching Vectors vs. `SimpleGraph.Subgraph.IsPerfectMatching` -/

/-- A list `mate` of length `n` encodes a valid partial matching in `pmGraph inst`. -/
@[expose] def IsValidMatchingVec (inst : MinWeightPMInst) (mate : List (Option ℕ)) : Prop :=
  mate.length = inst.cost.length ∧
    ∀ u : Fin inst.cost.length, ∀ v : ℕ, mate.getD u.1 none = some v →
      ∃ hv : v < inst.cost.length,
        (pmGraph inst).Adj u ⟨v, hv⟩ ∧ mate.getD v none = some u.1

/-- A list `mate` encodes a perfect matching in `pmGraph inst`. -/
@[expose] def IsPerfectMatchingVec (inst : MinWeightPMInst) (mate : List (Option ℕ)) : Prop :=
  IsValidMatchingVec inst mate ∧ ∀ u : Fin inst.cost.length, (mate.getD u.1 none).isSome

/-- Every perfect matching `M` of `pmGraph inst` induces a fixed-point-free involution `f` on
`Fin n` along edges of `M`, with `2 * pmSubgraphCost = ∑ u, pmEdgeWeight s(u, f u)`. -/
theorem exists_involution_of_isPerfectMatching (inst : MinWeightPMInst)
    {M : (pmGraph inst).Subgraph} (hM : M.IsPerfectMatching) :
    ∃ f : Fin inst.cost.length → Fin inst.cost.length,
      (∀ u, f (f u) = u) ∧ (∀ u, M.Adj u (f u)) ∧ (∀ u, (pmGraph inst).Adj u (f u)) ∧
      2 * pmSubgraphCost inst M = ∑ u : Fin inst.cost.length, pmEdgeWeight inst s(u, f u) := by
  classical
  have hex : ∀ u : Fin inst.cost.length, ∃! v, M.Adj u v :=
    SimpleGraph.Subgraph.isPerfectMatching_iff.mp hM
  let f : Fin inst.cost.length → Fin inst.cost.length := fun u ↦ (hex u).exists.choose
  have hf_adj : ∀ u, M.Adj u (f u) := fun u ↦ (hex u).exists.choose_spec
  have hf_inv : ∀ u, f (f u) = u := fun u ↦
    (hex (f u)).unique (hf_adj (f u)) (M.adj_symm (hf_adj u))
  have hf_g : ∀ u, (pmGraph inst).Adj u (f u) := fun u ↦ M.adj_sub (hf_adj u)
  refine ⟨f, hf_inv, hf_adj, hf_g, ?_⟩
  rw [pmSubgraphCost_eq]
  have hsum : ∑ u : Fin inst.cost.length, pmEdgeWeight inst s(u, f u) =
      ∑ e ∈ M.edgeSet.toFinset, 2 * pmEdgeWeight inst e := by
    let φ : Fin inst.cost.length → Sym2 (Fin inst.cost.length) := fun u ↦ s(u, f u)
    have hmaps : ∀ u ∈ (Finset.univ : Finset (Fin inst.cost.length)),
        φ u ∈ M.edgeSet.toFinset := fun u _ ↦
      Set.mem_toFinset.mpr (SimpleGraph.Subgraph.mem_edgeSet.mpr (hf_adj u))
    rw [← Finset.sum_fiberwise_of_maps_to hmaps (fun u ↦ pmEdgeWeight inst (φ u))]
    refine Finset.sum_congr rfl fun e he ↦ ?_
    induction e using Sym2.ind with
    | _ a b =>
      have hab : M.Adj a b := SimpleGraph.Subgraph.mem_edgeSet.mp (Set.mem_toFinset.mp he)
      have hne : a ≠ b := hab.ne
      have hfa : f a = b := (hex a).unique (hf_adj a) hab
      have hfb : f b = a := (hex b).unique (hf_adj b) (M.adj_symm hab)
      have hfib : (Finset.univ.filter fun u ↦ φ u = s(a, b)) = {a, b} := by
        ext u
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, φ, Sym2.eq_iff]
        constructor
        · rintro (⟨rfl, _⟩ | ⟨rfl, _⟩)
          · exact Or.inl rfl
          · exact Or.inr rfl
        · rintro (rfl | rfl)
          · exact Or.inl ⟨rfl, hfa⟩
          · exact Or.inr ⟨rfl, hfb⟩
      rw [hfib, Finset.sum_pair hne]
      simp only [φ, hfa, hfb, Sym2.eq_swap]
      omega
  rw [hsum, ← Finset.mul_sum]

/-- Construct the subgraph corresponding to a valid perfect matching vector `mate`. -/
def subgraphOfMate (inst : MinWeightPMInst) (mate : List (Option ℕ))
    (h : IsPerfectMatchingVec inst mate) : (pmGraph inst).Subgraph where
  verts := Set.univ
  Adj u v := mate.getD u.1 none = some v.1
  adj_sub {u v} huv := by
    obtain ⟨hv, hadj, _⟩ := h.1.2 u v.1 huv
    exact hadj
  edge_vert _ := Set.mem_univ _
  symm := ⟨fun {u v} huv ↦ by
    obtain ⟨_, _, hsym⟩ := h.1.2 u v.1 huv
    exact hsym⟩

/-- `subgraphOfMate` is a perfect matching of `pmGraph inst`. -/
theorem subgraphOfMate_isPerfectMatching (inst : MinWeightPMInst) (mate : List (Option ℕ))
    (h : IsPerfectMatchingVec inst mate) :
    (subgraphOfMate inst mate h).IsPerfectMatching := by
  rw [SimpleGraph.Subgraph.isPerfectMatching_iff]
  intro u
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (h.2 u)
  obtain ⟨hvlt, _, _⟩ := h.1.2 u v hv
  refine ⟨⟨v, hvlt⟩, hv, fun w hw ↦ ?_⟩
  change mate.getD u.1 none = some w.1 at hw
  rw [hv] at hw
  exact Fin.ext (Option.some.inj hw).symm

/-- Express a `List.map` sum over `List.range n` as a `Finset.univ` sum over `Fin n`. -/
theorem list_sum_map_range_eq_fin_sum {n : ℕ} (g : ℕ → ℕ) :
    ((List.range n).map g).sum = ∑ u : Fin n, g u.1 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, add_zero, Fin.sum_univ_castSucc]
    rfl

/-- `matchingDoubleCost` equals twice the subgraph cost of `subgraphOfMate`. -/
theorem two_mul_pmSubgraphCost_subgraphOfMate (inst : MinWeightPMInst) (mate : List (Option ℕ))
    (h : IsPerfectMatchingVec inst mate) :
    2 * pmSubgraphCost inst (subgraphOfMate inst mate h) = matchingDoubleCost inst.cost mate := by
  have hM := subgraphOfMate_isPerfectMatching inst mate h
  obtain ⟨f, _, hfM, _, h2⟩ := exists_involution_of_isPerfectMatching inst hM
  rw [h2, matchingDoubleCost_eq, list_sum_map_range_eq_fin_sum]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  have hm : mate.getD u.1 none = some (f u).1 := hfM u
  rw [hm, pmEdgeWeight_mk]

/-! ### Dual Variables, Weak Duality, and Complementary Slackness -/

/-- Original vertices contained in blossom record `r`. -/
@[expose] def blossomVertFinset (n : ℕ) (r : BlossomRec) : Finset (Fin n) :=
  Finset.univ.filter fun v ↦ r.verts.getD v.1 false = true

/-- Characterization of `blossomVertFinset`. -/
theorem blossomVertFinset_eq (n : ℕ) (r : BlossomRec) :
    blossomVertFinset n r = Finset.univ.filter fun v ↦ r.verts.getD v.1 false = true :=
  rfl

/-- Sum of `z_B` over all active blossoms `B` containing both `u` and `v`. -/
@[expose] def blossomInternalSum (n : ℕ) (blossoms : List (Option BlossomRec)) (u v : Fin n) : ℤ :=
  ∑ k : Fin n,
    match blossoms.getD k.1 none with
    | none => 0
    | some r => if u ∈ blossomVertFinset n r ∧ v ∈ blossomVertFinset n r then r.z else 0

/-- Characterization of `blossomInternalSum`. -/
theorem blossomInternalSum_eq (n : ℕ) (blossoms : List (Option BlossomRec)) (u v : Fin n) :
    blossomInternalSum n blossoms u v =
      ∑ k : Fin n,
        match blossoms.getD k.1 none with
        | none => 0
        | some r => if u ∈ blossomVertFinset n r ∧ v ∈ blossomVertFinset n r then r.z else 0 :=
  rfl

/-- Dual objective value `∑_v y_v - ∑_{B} ((|B| - 1) / 2) * z_B`. -/
@[expose] def dualObj (n : ℕ) (y : List ℤ) (blossoms : List (Option BlossomRec)) : ℤ :=
  (∑ v : Fin n, y.getD v.1 0) -
    ∑ k : Fin n,
      match blossoms.getD k.1 none with
      | none => 0
      | some r => ((((blossomVertFinset n r).card - 1) / 2 : ℕ) : ℤ) * r.z

/-- Feasibility of integer vertex duals `y` and nonnegative odd-set duals `blossoms` for the
doubled-cost matching LP. -/
@[expose] def DualFeasible (inst : MinWeightPMInst) (y : List ℤ)
    (blossoms : List (Option BlossomRec)) : Prop :=
  (∀ k : Fin inst.cost.length, ∀ r : BlossomRec,
    blossoms.getD k.1 none = some r →
      0 ≤ r.z ∧ Odd (blossomVertFinset inst.cost.length r).card) ∧
  (∀ u v : Fin inst.cost.length, (pmGraph inst).Adj u v →
    y.getD u.1 0 + y.getD v.1 0 - blossomInternalSum inst.cost.length blossoms u v ≤
      (2 * pmEdgeWeight inst s(u, v) : ℤ))

/-- Any fixed-point-free involution `f` on `Fin n` has evenly many vertices `u ∈ B` with `f u ∈ B`,
hence at most `|B| - 1` when `|B|` is odd. -/
theorem card_filter_involution_le_of_odd {n : ℕ} (B : Finset (Fin n)) (hodd : Odd B.card)
    {f : Fin n → Fin n} (hinv : ∀ u, f (f u) = u) (hne : ∀ u, f u ≠ u) :
    (B.filter fun u ↦ f u ∈ B).card ≤ B.card - 1 := by
  let A : Finset (Fin n) := B.filter fun u ↦ f u ∈ B
  let A₁ : Finset (Fin n) := A.filter fun u ↦ u < f u
  let A₂ : Finset (Fin n) := A.filter fun u ↦ f u < u
  have hdisj : Disjoint A₁ A₂ := by
    rw [Finset.disjoint_left]
    intro u h1 h2
    have := (Finset.mem_filter.mp h1).2
    have := (Finset.mem_filter.mp h2).2
    omega
  have hunion : A = A₁ ∪ A₂ := by
    ext u
    simp only [A₁, A₂, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hu
      rcases lt_or_gt_of_ne (hne u).symm with hlt | hgt
      · exact Or.inl ⟨hu, hlt⟩
      · exact Or.inr ⟨hu, hgt⟩
    · rintro (⟨hu, _⟩ | ⟨hu, _⟩) <;> exact hu
  have hbij : A₁.card = A₂.card := by
    refine Finset.card_bij (fun u _ ↦ f u) ?_ ?_ ?_
    · intro u hu
      simp only [A₁, A₂, A, Finset.mem_filter] at hu ⊢
      exact ⟨⟨hu.1.2, by rw [hinv]; exact hu.1.1⟩, by rw [hinv]; exact hu.2⟩
    · intro a _ b _ hab
      have := congrArg f hab
      simpa [hinv] using this
    · intro v hv
      simp only [A₁, A₂, A, Finset.mem_filter] at hv ⊢
      exact ⟨f v, ⟨⟨hv.1.2, by rw [hinv]; exact hv.1.1⟩, by rw [hinv]; exact hv.2⟩, hinv v⟩
  have heven : (B.filter fun u ↦ f u ∈ B).card = 2 * A₁.card := by
    change A.card = 2 * A₁.card
    rw [hunion, Finset.card_union_of_disjoint hdisj, hbij]; omega
  have hle : (B.filter fun u ↦ f u ∈ B).card ≤ B.card := Finset.card_filter_le B _
  obtain ⟨m, hm⟩ := hodd
  omega

/-- Key algebraic identity: summing `y u + y (f u) - blossomInternalSum u (f u)` over all `u`
for an involution `f`. -/
private theorem sum_dual_involution {n : ℕ} (y : List ℤ) (blossoms : List (Option BlossomRec))
    {f : Fin n → Fin n} (hinv : ∀ u, f (f u) = u) :
    (∑ u : Fin n, (y.getD u.1 0 + y.getD (f u).1 0 - blossomInternalSum n blossoms u (f u))) =
      2 * (∑ u : Fin n, y.getD u.1 0) -
        ∑ k : Fin n,
          match blossoms.getD k.1 none with
          | none => 0
          | some r =>
            (((blossomVertFinset n r).filter fun u ↦ f u ∈ blossomVertFinset n r).card : ℤ) *
              r.z := by
  have hsplit : (∑ u : Fin n,
      (y.getD u.1 0 + y.getD (f u).1 0 - blossomInternalSum n blossoms u (f u))) =
      (∑ u : Fin n, y.getD u.1 0) + (∑ u : Fin n, y.getD (f u).1 0) -
        ∑ u : Fin n, blossomInternalSum n blossoms u (f u) := by
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have hf_sum : (∑ u : Fin n, y.getD (f u).1 0) = ∑ u : Fin n, y.getD u.1 0 := by
    refine Finset.sum_bij (fun u _ ↦ f u) (fun _ _ ↦ Finset.mem_univ _)
      (fun a _ b _ hab ↦ by have := congrArg f hab; simpa [hinv] using this)
      (fun v _ ↦ ⟨f v, Finset.mem_univ _, hinv v⟩) (fun _ _ ↦ rfl)
  have hbl_sum : (∑ u : Fin n, blossomInternalSum n blossoms u (f u)) =
      ∑ k : Fin n,
        match blossoms.getD k.1 none with
        | none => 0
        | some r =>
          (((blossomVertFinset n r).filter fun u ↦
            f u ∈ blossomVertFinset n r).card : ℤ) * r.z := by
    unfold blossomInternalSum
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    cases blossoms.getD k.1 none with
    | none => simp
    | some r =>
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      congr 1
      exact_mod_cast congrArg Finset.card (by ext u; simp [Finset.mem_filter])
  rw [hsplit, hf_sum, hbl_sum]
  ring

/-- Weak duality for the Edmonds matching polytope: twice the weight of any perfect matching `M`
is at least the dual objective `dualObj`. -/
theorem weak_duality (inst : MinWeightPMInst) (y : List ℤ)
    (blossoms : List (Option BlossomRec)) (hdual : DualFeasible inst y blossoms)
    {M : (pmGraph inst).Subgraph} (hM : M.IsPerfectMatching) :
    dualObj inst.cost.length y blossoms ≤ (2 * pmSubgraphCost inst M : ℤ) := by
  obtain ⟨f, hinv, _, hfg, hcost⟩ := exists_involution_of_isPerfectMatching inst hM
  have h2cost : (4 * pmSubgraphCost inst M : ℤ) =
      ∑ u : Fin inst.cost.length, (2 * pmEdgeWeight inst s(u, f u) : ℤ) := by
    have h1 : 4 * pmSubgraphCost inst M =
        ∑ u : Fin inst.cost.length, 2 * pmEdgeWeight inst s(u, f u) := by
      rw [← Finset.mul_sum, ← hcost]; omega
    exact_mod_cast h1
  have hge1 : (∑ u : Fin inst.cost.length,
        (y.getD u.1 0 + y.getD (f u).1 0 -
          blossomInternalSum inst.cost.length blossoms u (f u))) ≤
      ∑ u : Fin inst.cost.length, (2 * pmEdgeWeight inst s(u, f u) : ℤ) :=
    Finset.sum_le_sum fun u _ ↦ hdual.2 u (f u) (hfg u)
  rw [sum_dual_involution y blossoms hinv, ← h2cost] at hge1
  have hbl_le : (∑ k : Fin inst.cost.length,
        match blossoms.getD k.1 none with
        | none => (0 : ℤ)
        | some r =>
          (((blossomVertFinset inst.cost.length r).filter fun u ↦
            f u ∈ blossomVertFinset inst.cost.length r).card : ℤ) * r.z) ≤
      2 * ∑ k : Fin inst.cost.length,
        match blossoms.getD k.1 none with
        | none => (0 : ℤ)
        | some r =>
          ((((blossomVertFinset inst.cost.length r).card - 1) / 2 : ℕ) : ℤ) * r.z := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    cases hk : blossoms.getD k.1 none with
    | none => simp
    | some r =>
      obtain ⟨hz, hodd⟩ := hdual.1 k r hk
      have hcard := card_filter_involution_le_of_odd (blossomVertFinset inst.cost.length r) hodd
        hinv (fun u ↦ (hfg u).ne.symm)
      obtain ⟨m, hm⟩ := hodd
      have h2div : 2 * (((blossomVertFinset inst.cost.length r).card - 1) / 2) =
          (blossomVertFinset inst.cost.length r).card - 1 := by omega
      have hleZ : ((((blossomVertFinset inst.cost.length r).filter fun u ↦
            f u ∈ blossomVertFinset inst.cost.length r).card : ℤ)) ≤
          2 * ((((blossomVertFinset inst.cost.length r).card - 1) / 2 : ℕ) : ℤ) := by
        exact_mod_cast hcard.trans_eq h2div.symm
      calc (((blossomVertFinset inst.cost.length r).filter fun u ↦
              f u ∈ blossomVertFinset inst.cost.length r).card : ℤ) * r.z
          ≤ (2 * ((((blossomVertFinset inst.cost.length r).card - 1) / 2 : ℕ) : ℤ)) * r.z :=
            mul_le_mul_of_nonneg_right hleZ hz
        _ = 2 * (((((blossomVertFinset inst.cost.length r).card - 1) / 2 : ℕ) : ℤ) * r.z) := by
            ring
  unfold dualObj
  linarith

/-- Complementary slackness optimality: if `mate` is a perfect matching vector whose matched edges
are all dual-tight and in which every active blossom with `z > 0` (or every active blossom) is
full, then `mate` achieves the exact minimum weight over all perfect matchings. -/
theorem optimal_of_complementary_slackness (inst : MinWeightPMInst)
    (mate : List (Option ℕ)) (y : List ℤ) (blossoms : List (Option BlossomRec))
    (hpm : IsPerfectMatchingVec inst mate) (hdual : DualFeasible inst y blossoms)
    (htight : ∀ u v : Fin inst.cost.length, mate.getD u.1 none = some v.1 →
      y.getD u.1 0 + y.getD v.1 0 - blossomInternalSum inst.cost.length blossoms u v =
        (2 * pmEdgeWeight inst s(u, v) : ℤ))
    (hfull : ∀ k : Fin inst.cost.length, ∀ r : BlossomRec,
      blossoms.getD k.1 none = some r →
        ((blossomVertFinset inst.cost.length r).filter fun u ↦
          ∃ v : Fin inst.cost.length,
            mate.getD u.1 none = some v.1 ∧ v ∈ blossomVertFinset inst.cost.length r).card =
          (blossomVertFinset inst.cost.length r).card - 1) :
    (matchingDoubleCost inst.cost mate : ℤ) = dualObj inst.cost.length y blossoms ∧
      (HasPerfectMatchingOfCostLe inst ↔ matchingDoubleCost inst.cost mate ≤ 2 * inst.budget) := by
  let M := subgraphOfMate inst mate hpm
  have hM : M.IsPerfectMatching := subgraphOfMate_isPerfectMatching inst mate hpm
  obtain ⟨f, hinv, hfM, _, h2M⟩ := exists_involution_of_isPerfectMatching inst hM
  have h2eq : matchingDoubleCost inst.cost mate = 2 * pmSubgraphCost inst M :=
    (two_mul_pmSubgraphCost_subgraphOfMate inst mate hpm).symm
  have heq_dual : (matchingDoubleCost inst.cost mate : ℤ) =
      dualObj inst.cost.length y blossoms := by
    have h4 : (2 * matchingDoubleCost inst.cost mate : ℤ) =
        ∑ u : Fin inst.cost.length, (2 * pmEdgeWeight inst s(u, f u) : ℤ) := by
      have h1 : 2 * matchingDoubleCost inst.cost mate =
          ∑ u : Fin inst.cost.length, 2 * pmEdgeWeight inst s(u, f u) := by
        rw [← Finset.mul_sum, ← h2M, h2eq]
      exact_mod_cast h1
    have hsum_tight : (∑ u : Fin inst.cost.length, (2 * pmEdgeWeight inst s(u, f u) : ℤ)) =
        ∑ u : Fin inst.cost.length,
          (y.getD u.1 0 + y.getD (f u).1 0 -
            blossomInternalSum inst.cost.length blossoms u (f u)) :=
      Finset.sum_congr rfl fun u _ ↦ (htight u (f u) (hfM u)).symm
    rw [hsum_tight, sum_dual_involution y blossoms hinv] at h4
    have hbl_eq : (∑ k : Fin inst.cost.length,
          match blossoms.getD k.1 none with
          | none => (0 : ℤ)
          | some r =>
            (((blossomVertFinset inst.cost.length r).filter fun u ↦
              f u ∈ blossomVertFinset inst.cost.length r).card : ℤ) * r.z) =
        2 * ∑ k : Fin inst.cost.length,
          match blossoms.getD k.1 none with
          | none => (0 : ℤ)
          | some r =>
            ((((blossomVertFinset inst.cost.length r).card - 1) / 2 : ℕ) : ℤ) * r.z := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      cases hk : blossoms.getD k.1 none with
      | none => simp
      | some r =>
        obtain ⟨_, hodd⟩ := hdual.1 k r hk
        have hfilt_eq : ((blossomVertFinset inst.cost.length r).filter fun u ↦
            f u ∈ blossomVertFinset inst.cost.length r) =
            ((blossomVertFinset inst.cost.length r).filter fun u ↦
              ∃ v : Fin inst.cost.length,
                mate.getD u.1 none = some v.1 ∧ v ∈ blossomVertFinset inst.cost.length r) := by
          ext u
          simp only [Finset.mem_filter]
          refine and_congr_right fun _ ↦ ?_
          constructor
          · intro hfu; exact ⟨f u, hfM u, hfu⟩
          · rintro ⟨v, hv, hvB⟩
            have hfu : mate.getD u.1 none = some (f u).1 := hfM u
            rw [hfu] at hv
            have heq : f u = v := Fin.ext (Option.some.inj hv)
            exact heq ▸ hvB
        dsimp only
        rw [hfilt_eq, hfull k r hk]
        obtain ⟨m, hm⟩ := hodd
        have h2div : 2 * (((blossomVertFinset inst.cost.length r).card - 1) / 2) =
            (blossomVertFinset inst.cost.length r).card - 1 := by omega
        have hZ : (((blossomVertFinset inst.cost.length r).card - 1 : ℕ) : ℤ) =
            2 * ((((blossomVertFinset inst.cost.length r).card - 1) / 2 : ℕ) : ℤ) := by
          exact_mod_cast h2div.symm
        rw [hZ]; ring
    rw [hbl_eq] at h4
    unfold dualObj
    linarith
  refine ⟨heq_dual, ?_⟩
  rw [hasPerfectMatchingOfCostLe_iff]
  constructor
  · rintro ⟨M', hM', hle'⟩
    have hwd := weak_duality inst y blossoms hdual hM'
    rw [← heq_dual] at hwd
    have hnat : matchingDoubleCost inst.cost mate ≤ 2 * pmSubgraphCost inst M' := by
      exact_mod_cast hwd
    omega
  · intro hle
    exact ⟨M, hM, by omega⟩

/-! ### Elementary Tutte–Berge Odd-Set Infeasibility Certificate -/

/-- If there are `k` pairwise-disjoint odd vertex sets `B_i` and a separator `U` with `|U| < k`
such that every edge leaving `B_i` enters `U`, then `pmGraph inst` has no perfect matching. -/
theorem not_hasPerfectMatching_of_odd_obstruction {ι : Type*}
    (inst : MinWeightPMInst) (U : Finset (Fin inst.cost.length))
    (I : Finset ι) (B : ι → Finset (Fin inst.cost.length))
    (hodd : ∀ i ∈ I, Odd (B i).card)
    (hpair : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (B i) (B j))
    (hnb : ∀ i ∈ I, ∀ u ∈ B i, ∀ v : Fin inst.cost.length,
      (pmGraph inst).Adj u v → v ∈ B i ∨ v ∈ U)
    (hlt : U.card < I.card) :
    ¬ HasPerfectMatchingOfCostLe inst := by
  classical
  rw [hasPerfectMatchingOfCostLe_iff]
  rintro ⟨M, hM, _⟩
  obtain ⟨f, hinv, _, hfg, _⟩ := exists_involution_of_isPerfectMatching inst hM
  have hex_out : ∀ i ∈ I, ∃ u ∈ B i, f u ∈ U := by
    intro i hi
    have hcard := card_filter_involution_le_of_odd (B i) (hodd i hi)
      hinv (fun u ↦ (hfg u).ne.symm)
    have hne_sub : (B i).filter (fun u ↦ f u ∈ B i) ⊂ B i := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, fun heq ↦ ?_⟩
      rw [heq] at hcard
      obtain ⟨m, hm⟩ := hodd i hi
      omega
    obtain ⟨u, huB, huNot⟩ := Finset.exists_of_ssubset hne_sub
    have hfuNot : f u ∉ B i := fun hmem ↦ huNot (Finset.mem_filter.mpr ⟨huB, hmem⟩)
    rcases hnb i hi u huB (f u) (hfg u) with h1 | h2
    · exact (hfuNot h1).elim
    · exact ⟨u, huB, h2⟩
  let g : ι → Fin inst.cost.length := fun i ↦
    if hi : i ∈ I then f (hex_out i hi).choose else ⟨0, by
      obtain ⟨i0, hi0⟩ := Finset.card_pos.mp (by omega : 0 < I.card)
      exact Nat.zero_lt_of_lt (hex_out i0 hi0).choose.isLt⟩
  have hle : I.card ≤ U.card := by
    refine Finset.card_le_card_of_injOn g ?_ ?_
    · intro i hi
      simp only [Finset.mem_coe] at hi ⊢
      simp only [g, hi, ↓reduceDIte]
      exact (hex_out i hi).choose_spec.2
    · intro i hi j hj hij
      simp only [Finset.mem_coe] at hi hj
      simp only [g, hi, hj, ↓reduceDIte] at hij
      have heq_u : (hex_out i hi).choose = (hex_out j hj).choose := by
        have := congrArg f hij; simpa [hinv] using this
      by_contra hne
      exact Finset.disjoint_left.mp (hpair i hi j hj hne)
        (hex_out i hi).choose_spec.1 (heq_u ▸ (hex_out j hj).choose_spec.1)
  omega

end Papers.arxiv_2002_10627
