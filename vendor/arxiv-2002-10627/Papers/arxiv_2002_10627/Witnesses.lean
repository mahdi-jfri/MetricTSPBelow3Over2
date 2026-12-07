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

public import Papers.arxiv_2002_10627.Tractable

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Non-Vacuity and Intended-Domain Witnesses (`n = 4`)

Provides concrete, non-degenerate `n = 4` intended-domain witnesses (both positive and negative
where applicable) demonstrating joint satisfiability and semantic non-triviality of:

- **Lemma 2.1 (`lemma_degree_set_forward`, `lemma_degree_set_converse`)**: a sigmoid externality
  function on `{0, …, 4}` realizing the strict interior interval `{1, 2}` (neither downward-closed
  nor upward-closed).
- **Definitions 2.1–2.3 (`BNPGGame.IsPSNE`, `HasBNPGDesign`, `HasNDDSDesign`)**: a 4-player BNPG
  game on the path `0 - 1 - 2 - 3` admitting the proper nontrivial PSNE `I = {0, 1}`.
- **Theorem 4.1 (`thm_polynomial_correctness`) & Section 4.1 (`NDDSSigmoidAll`)**: a 4-player
  sigmoid instance requiring an edge addition to form `C_4` (`B = 1`, YES) and its infeasible
  `B = 0` counterpart (NO).
- **Theorem 4.2 (`nddsExactToAll_mem_iff`) & Section 4.2 (`NDDSSigmoidExact`)**: a 4-player
  sigmoid exact-subset instance with `S = {0, 1}` requiring an outside-star edge removal (`B = 1`,
  YES) and its infeasible `B = 0` counterpart (NO).
- **Section 3 Formalization Note (`NDDSConvexAtLeastFixedGraph`)**: a 4-player fixed-graph convex
  instance whose unique maximum PSNE is strictly proper (`{0, 1}`), giving both YES (`r = 2`) and
  NO (`r = 3`) witnesses.
-/

public section

namespace Papers.arxiv_2002_10627

/-! ### Lemma 2.1 Witness: Strict Interior Sigmoid Degree Set on `n = 4` -/

/-- Non-vacuity witness for Lemma 2.1: there exist a non-negative, non-decreasing, sigmoid
externality function `g` on `{0, …, 4}` and cost `c` whose induced investment degree set is the
strict interior interval `{1, 2}` (neither downward-closed nor upward-closed). -/
theorem witness_lemma21_sigmoid :
    ∃ (g : ℕ → ℝ) (c : ℝ),
      IsNonNegOn 4 g ∧
      IsNonDecreasingOn 4 g ∧
      IsSigmoidOn 4 g ∧
      inducedDegreeSet 4 g c = {1, 2} ∧
      ¬ IsDownwardClosed 4 {1, 2} ∧
      ¬ IsUpwardClosed 4 {1, 2} := by
  have hD : ∀ z ∈ ({1, 2} : Finset ℕ), z < 4 := by decide
  obtain ⟨g, c, hnn, hnd, hiff, _, _, hsig⟩ := lemma_degree_set_converse 4 {1, 2} hD
  have hint : IsInterval 4 {1, 2} := by
    rw [isInterval_iff]
    refine ⟨hD, fun a b d hab hbd ha hd ↦ ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hd ⊢
    omega
  have hind : inducedDegreeSet 4 g c = {1, 2} := by
    ext z
    rw [mem_inducedDegreeSet_iff, discreteDeriv_eq]
    by_cases hz : z < 4
    · rw [← hiff z hz]
      simp only [hz, true_and, ge_iff_le]
      constructor <;> intro h <;> linarith
    · exact ⟨fun h ↦ (hz h.1).elim, fun h ↦ (hz (hD z h)).elim⟩
  refine ⟨g, c, hnn, hnd, hsig hint, hind, ?_, ?_⟩
  · rw [isDownwardClosed_iff]
    intro h
    have h0 : (0 : ℕ) ∈ ({1, 2} : Finset ℕ) := h.2 0 1 (by omega) (by decide)
    exact absurd h0 (by decide)
  · rw [isUpwardClosed_iff]
    intro h
    have h3 : (3 : ℕ) ∈ ({1, 2} : Finset ℕ) := h.2 2 3 (by omega) (by omega) (by decide)
    exact absurd h3 (by decide)

/-! ### Shared 4-Player Concrete Tables -/

/-- Adjacency table of the 4-vertex path `0 - 1 - 2 - 3`. -/
abbrev path4Adj : List (List Bool) :=
  [[false, true, false, false],
   [true, false, true, false],
   [false, true, false, true],
   [false, false, true, false]]

/-- Unit-cost modification table on 4 vertices (`some 1` off-diagonal, `none` on diagonal). -/
abbrev unitCost4 : List (List (Option ℕ)) :=
  [[none, some 1, some 1, some 1],
   [some 1, none, some 1, some 1],
   [some 1, some 1, none, some 1],
   [some 1, some 1, some 1, none]]

private theorem costTableGet_unitCost4 {u v : Fin 4} (huv : u ≠ v) :
    costTableGet unitCost4 u.1 v.1 = some 1 := by
  by_cases hle : u.1 ≤ v.1
  · rw [costTableGet_of_le _ hle]
    fin_cases u <;> fin_cases v <;> first | contradiction | omega | decide
  · rw [costTableGet_of_gt _ (by omega)]
    fin_cases u <;> fin_cases v <;> first | contradiction | omega | decide

private theorem pair01_investingNeighbors_one {adj : List (List Bool)} (hlen : adj.length = 4)
    (h01 : adjTableGraph adj |>.Adj ⟨0, by omega⟩ ⟨1, by omega⟩)
    {i : Fin adj.length} (hi : i ∈ ({⟨0, by omega⟩, ⟨1, by omega⟩} : Finset (Fin adj.length))) :
    @investingNeighbors _ (adjTableGraph adj) (instDecidableRelAdjTableGraph adj)
      {⟨0, by omega⟩, ⟨1, by omega⟩} i = 1 := by
  rw [investingNeighbors_eq_card_filter]
  have hflt : ({⟨0, by omega⟩, ⟨1, by omega⟩} : Finset (Fin adj.length)).filter
      (fun j ↦ (adjTableGraph adj).Adj i j) =
      if i = ⟨0, by omega⟩ then {⟨1, by omega⟩} else {⟨0, by omega⟩} := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    rcases Finset.mem_insert.mp hi with rfl | hi1
    · simp only [↓reduceIte, Finset.mem_singleton]
      exact ⟨fun ⟨hj, hadj⟩ ↦
          hj.resolve_left fun h0 ↦ (adjTableGraph adj).ne_of_adj (h0 ▸ hadj) rfl,
        fun h1 ↦ ⟨Or.inr h1, h1 ▸ h01⟩⟩
    · have hi1' : i = ⟨1, by omega⟩ := Finset.mem_singleton.mp hi1
      subst hi1'
      have hne10 : (⟨1, by omega⟩ : Fin adj.length) ≠ ⟨0, by omega⟩ := by
        intro h; have := congrArg Fin.val h; dsimp only at this; omega
      simp only [hne10, ↓reduceIte, Finset.mem_singleton]
      exact ⟨fun ⟨hj, hadj⟩ ↦
          hj.resolve_right fun h1 ↦ (adjTableGraph adj).ne_of_adj (h1 ▸ hadj) rfl,
        fun h0 ↦ ⟨Or.inl h0, h0 ▸ h01.symm⟩⟩
  change (({⟨0, by omega⟩, ⟨1, by omega⟩} : Finset (Fin adj.length)).filter
    (fun j ↦ (adjTableGraph adj).Adj i j)).card = 1
  rw [hflt]; split_ifs <;> simp

/-! ### Definitions 2.1–2.3 Witness: Proper Nontrivial PSNE on `Fin 4` -/

/-- Non-vacuity witness for Definitions 2.1–2.3 (`BNPGGame.IsPSNE`, `HasBNPGDesign`,
`HasNDDSDesign`): there exists a 4-player BNPG game on the path `0 - 1 - 2 - 3` admitting the
proper nontrivial PSNE `I = {0, 1}` (`0 < |I| < 4`) with zero network modifications. -/
theorem witness_bnpg_psne4 :
    ∃ (Γ : BNPGGame (Fin 4)) (x : Fin 4 → Bool),
      Γ.graph = adjTableGraph path4Adj ∧
      investingSet x = {0, 1} ∧
      let _ : DecidableRel Γ.graph.Adj := Classical.decRel Γ.graph.Adj
      Γ.IsPSNE x := by
  have hD0 : ∀ z ∈ ({1, 2, 3} : Finset ℕ), z < 4 := by decide
  have hD2 : ∀ z ∈ ({2, 3} : Finset ℕ), z < 4 := by decide
  obtain ⟨g0, c0, hnn0, hnd0, hiff0, _, _, _⟩ := lemma_degree_set_converse 4 {1, 2, 3} hD0
  obtain ⟨g2, c2, hnn2, hnd2, hiff2, _, _, _⟩ := lemma_degree_set_converse 4 {2, 3} hD2
  have hindEq : ∀ (g : ℕ → ℝ) (c : ℝ) (D : Finset ℕ), (∀ z ∈ D, z < 4) →
      (∀ z < 4, g (z + 1) - c ≥ g z ↔ z ∈ D) → inducedDegreeSet 4 g c = D := by
    intro g c D hD hiff
    ext z
    rw [mem_inducedDegreeSet_iff, discreteDeriv_eq]
    by_cases hz : z < 4
    · rw [← hiff z hz]
      simp only [hz, true_and, ge_iff_le]
      constructor <;> intro h <;> linarith
    · exact ⟨fun h ↦ (hz h.1).elim, fun h ↦ (hz (hD z h)).elim⟩
  let Γ : BNPGGame (Fin 4) :=
    { graph := adjTableGraph path4Adj
      ext := fun i ↦ if i.1 < 2 then g0 else g2
      cost := fun i ↦ if i.1 < 2 then c0 else c2
      ext_nonneg := fun i ↦ by split_ifs <;> assumption
      ext_mono := fun i ↦ by split_ifs <;> assumption }
  have hdes : HasBNPGDesign Γ (fun _ ↦ ⊤) 0 (psneExact {0, 1}) := by
    rw [hasBNPGDesign_iff_hasNDDSDesign, hasNDDSDesign_iff]
    refine ⟨Γ.graph, ?_, {0, 1}, mem_psneExact_iff.mpr rfl, ?_⟩
    · rw [modCost_eq_sum_symmDiff, symmDiff_self, Finset.bot_eq_empty, Finset.sum_empty]
    · refine (@isDegreeSetEquilibrium_congr _ _ _ rfl
        (instDecidableRelAdjTableGraph path4Adj) (Classical.decRel _) _ _).mp ?_
      rw [isDegreeSetEquilibrium_iff]
      have hdeg0 : ∀ i : Fin 4, i ∈ ({0, 1} : Finset (Fin 4)) →
          @investingNeighbors _ Γ.graph (instDecidableRelAdjTableGraph path4Adj) {0, 1} i = 1 :=
        fun _ hi ↦ pair01_investingNeighbors_one rfl ((adjTableGraph_adj_iff _ _ _).mpr (by decide))
          hi
      have hdegOut : ∀ i : Fin 4, i ∉ ({0, 1} : Finset (Fin 4)) →
          @investingNeighbors _ Γ.graph (instDecidableRelAdjTableGraph path4Adj) {0, 1} i ≤ 1 := by
        intro i hi
        rw [investingNeighbors_eq_card_filter]
        have hsub : ({0, 1} : Finset (Fin 4)).filter
            (fun j ↦ (adjTableGraph path4Adj).Adj i j) ⊆ {1} := by
          intro j hj
          have ⟨hjS, hadj⟩ := Finset.mem_filter.mp hj
          rw [adjTableGraph_adj_iff] at hadj
          fin_cases i <;> fin_cases j <;> simp at hi hjS hadj ⊢
        exact (Finset.card_le_card hsub).trans (by simp)
      refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩
      · have hlt2 : i.1 < 2 := by fin_cases i <;> simp at hi ⊢
        rw [hdeg0 i hi]
        have hind0 : inducedDegreeSet (Fintype.card (Fin 4)) (Γ.ext i) (Γ.cost i) = {1, 2, 3} := by
          simp only [Γ, Fintype.card_fin, hlt2, ↓reduceIte]
          exact hindEq g0 c0 {1, 2, 3} hD0 hiff0
        rw [hind0]; decide
      · have hge2 : ¬ i.1 < 2 := by fin_cases i <;> simp at hi ⊢
        have hind2 : inducedDegreeSet (Fintype.card (Fin 4)) (Γ.ext i) (Γ.cost i) = {2, 3} := by
          simp only [Γ, Fintype.card_fin, hge2, ↓reduceIte]
          exact hindEq g2 c2 {2, 3} hD2 hiff2
        rw [hind2]
        have hle := hdegOut i hi
        intro hmem
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with h | h <;> (rw [h] at hle; omega)
  rw [hasBNPGDesign_iff] at hdes
  obtain ⟨G, hcost, x, hx, hpsne⟩ := hdes
  have hGeq : G = Γ.graph := by
    classical
    ext u v
    by_contra hne
    have hmem : s(u, v) ∈ symmDiff Γ.graph.edgeFinset G.edgeFinset := by
      rw [Finset.mem_symmDiff]
      simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
      tauto
    have htop : (⊤ : ENNReal) ≤ 0 :=
      (modCost_eq_sum_symmDiff Γ.graph G (fun _ ↦ ⊤) ▸
        Finset.single_le_sum (f := fun _ : Sym2 (Fin 4) ↦ (⊤ : ENNReal))
          (fun _ _ ↦ bot_le) hmem).trans hcost
    exact absurd (top_unique htop) (by simp)
  subst hGeq
  exact ⟨Γ, x, rfl, mem_psneExact_iff.mp hx, hpsne⟩

/-! ### Theorem 4.1 & Section 4.1 Witnesses: 4-Cycle Design in `NDDSSigmoidAll` -/

/-- 4-player sigmoid `NDDS(sigmoid, all)` instance: initial graph is the path `0 - 1 - 2 - 3`,
every player requires degree `2` (`D_i = {2}`), all off-diagonal edge changes cost `1`, and budget
is `B`. With `B = 1`, adding `{0, 3}` produces `C_4`; with `B = 0`, no solution exists. -/
abbrev witnessSigmoidAll (B : ℕ) : NDDSBase :=
  ⟨path4Adj, unitCost4, List.replicate 4 [false, false, true, false], B⟩

private theorem witnessSigmoidAll_isSigmoid (B : ℕ) : (witnessSigmoidAll B).IsSigmoid := by
  rw [NDDSBase.isSigmoid_iff]
  intro i
  rw [isInterval_iff]
  refine ⟨fun z hz ↦ (NDDSBase.mem_degSet_iff _ _ _).mp hz |>.1, fun a b d hab hbd ha hd ↦ ?_⟩
  rw [NDDSBase.mem_degSet_iff] at ha hd ⊢
  have ha4 : a < 4 := ha.1
  have hd4 : d < 4 := hd.1
  have ha2 : a = 2 := by fin_cases i <;> (interval_cases a <;> simp_all [witnessSigmoidAll])
  have hd2 : d = 2 := by fin_cases i <;> (interval_cases d <;> simp_all [witnessSigmoidAll])
  have hb2 : b = 2 := by omega
  subst hb2; rw [← ha2]; exact ha

/-- Positive intended-domain witness for Theorem 4.1 & Section 4.1 (`B = 1`): adding edge `{0, 3}`
achieves degree `2 ∈ D_i` for every vertex, and `tutteGadgetInst` admits a matching of cost `≤ 2`.
-/
theorem witness_sigmoidAll_yes :
    witnessSigmoidAll 1 ∈ NDDSSigmoidAll ∧
      HasPerfectMatchingOfCostLe (tutteGadgetInst (witnessSigmoidAll 1)) := by
  have hsig := witnessSigmoidAll_isSigmoid 1
  have hne : ∀ i : Fin (witnessSigmoidAll 1).numPlayers,
      ((witnessSigmoidAll 1).degSet i).Nonempty := by
    intro i
    refine ⟨2, ?_⟩
    rw [NDDSBase.mem_degSet_iff]
    fin_cases i <;> decide
  have hmem : witnessSigmoidAll 1 ∈ NDDSSigmoidAll := by
    rw [mem_NDDSSigmoidAll_iff, NDDSBase.hasSolution_iff, hasNDDSDesign_psneAll_iff]
    refine ⟨hsig, ?_⟩
    let c4Adj : List (List Bool) :=
      [[false, true, false, true],
       [true, false, true, false],
       [false, true, false, true],
       [true, false, true, false]]
    let C4 : SimpleGraph (Fin 4) := adjTableGraph c4Adj
    refine ⟨C4, ?_, ?_⟩
    · rw [modCost_eq_sum_symmDiff]
      have hsd : symmDiff (witnessSigmoidAll 1).initGraph.edgeFinset C4.edgeFinset =
          {s((0 : Fin 4), (3 : Fin 4))} := by
        ext e
        induction e using Sym2.ind with
        | _ u v =>
          simp only [Finset.mem_symmDiff, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet,
            Finset.mem_singleton, Sym2.eq_iff, C4]
          rw [adjTableGraph_adj_iff, adjTableGraph_adj_iff]
          fin_cases u <;> fin_cases v <;> decide
      rw [hsd, Finset.sum_singleton, NDDSBase.edgeCost_mk, NDDSBase.edgeCostOpt_eq]
      rw [costTableGet_unitCost4 (by decide)]; simp
    · intro _ i
      rw [NDDSBase.mem_degSet_iff]
      have hdegFin : @SimpleGraph.degree _ C4 i (Fintype.ofFinite _) = 2 := by
        have hnf : @SimpleGraph.neighborFinset _ C4 i (Fintype.ofFinite _) =
            match i with
            | ⟨0, _⟩ => {1, 3}
            | ⟨1, _⟩ => {0, 2}
            | ⟨2, _⟩ => {1, 3}
            | ⟨3, _⟩ => {0, 2} := by
          ext j
          rw [SimpleGraph.mem_neighborFinset]
          change (adjTableGraph c4Adj).Adj i j ↔ _
          rw [adjTableGraph_adj_iff]
          fin_cases i <;> fin_cases j <;> decide
        change (@SimpleGraph.neighborFinset _ C4 i (Fintype.ofFinite _)).card = 2
        rw [hnf]; fin_cases i <;> decide
      have hdeg : ∀ (inst : Fintype (C4.neighborSet i)), @SimpleGraph.degree _ C4 i inst = 2 :=
        fun inst ↦ by rw [Subsingleton.elim inst (Fintype.ofFinite _)]; exact hdegFin
      rw [hdeg _]
      fin_cases i <;> decide
  exact ⟨hmem, (thm_polynomial_correctness (witnessSigmoidAll 1) hsig hne).mpr
    ((mem_NDDSSigmoidAll_iff _).mp hmem).2⟩

/-- Negative intended-domain witness for Section 4.1 (`B = 0`): no zero-cost modification satisfies
`D_i = {2}` on the path `0 - 1 - 2 - 3`. -/
theorem witness_sigmoidAll_no : witnessSigmoidAll 0 ∉ NDDSSigmoidAll := by
  rw [mem_NDDSSigmoidAll_iff, NDDSBase.hasSolution_iff, hasNDDSDesign_psneAll_iff]
  rintro ⟨_, G, hcost, hdeg⟩
  have hGeq : G = (witnessSigmoidAll 0).initGraph := by
    classical
    ext u v
    by_contra hne
    have huv : u ≠ v := fun h ↦ hne (by subst h; simp)
    have hmem : s(u, v) ∈ symmDiff (witnessSigmoidAll 0).initGraph.edgeFinset G.edgeFinset := by
      rw [Finset.mem_symmDiff]
      simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
      tauto
    have h1 : (1 : ENNReal) ≤ (witnessSigmoidAll 0).edgeCost s(u, v) := by
      rw [NDDSBase.edgeCost_mk, NDDSBase.edgeCostOpt_eq, costTableGet_unitCost4 huv]
      simp
    have hcost0 : modCost (witnessSigmoidAll 0).initGraph G (witnessSigmoidAll 0).edgeCost ≤ 0 := by
      simpa using hcost
    have hle : (1 : ENNReal) ≤ (0 : ENNReal) :=
      h1.trans ((modCost_eq_sum_symmDiff (witnessSigmoidAll 0).initGraph G
        (witnessSigmoidAll 0).edgeCost ▸
        Finset.single_le_sum (f := (witnessSigmoidAll 0).edgeCost) (fun _ _ ↦ bot_le) hmem).trans
        hcost0)
    exact (by norm_num : ¬ ((1 : ENNReal) ≤ 0)) hle
  have h0 := hdeg 0
  subst hGeq
  have hdeg0 : ∀ (inst : Fintype ((witnessSigmoidAll 0).initGraph.neighborSet 0)),
      @SimpleGraph.degree _ (witnessSigmoidAll 0).initGraph 0 inst = 1 := by
    intro inst
    rw [Subsingleton.elim inst (Fintype.ofFinite _)]
    have hnf : @SimpleGraph.neighborFinset _ (witnessSigmoidAll 0).initGraph 0
        (Fintype.ofFinite _) = {1} := by
      ext j
      rw [SimpleGraph.mem_neighborFinset, adjTableGraph_adj_iff]
      fin_cases j <;> decide
    change (@SimpleGraph.neighborFinset _ (witnessSigmoidAll 0).initGraph 0
      (Fintype.ofFinite _)).card = 1
    rw [hnf]; simp
  rw [NDDSBase.mem_degSet_iff, hdeg0 _] at h0
  exact absurd h0.2 (by decide)

/-! ### Theorem 4.2 & Section 4.2 Witnesses: Exact Subset `S = {0, 1}` on `Fin 4` -/

/-- 4-player sigmoid `NDDS(sigmoid, = S)` instance on `0 - 1 - 2 - 3` with `S = {0, 1}`, degree
sets `D_0 = D_1 = D_2 = {1}`, `D_3 = {2}`, unit edge costs, and budget `B`. Removing `{1, 2}`
(cost `1`) drops player `2 ∉ S` to `0 ∉ D_2` investing neighbors while keeping `0, 1` at `1 ∈ D`.
-/
abbrev witnessSigmoidExact (B : ℕ) : NDDSSubsetInstance :=
  ⟨⟨path4Adj, unitCost4,
    [[false, true, false, false],
     [false, true, false, false],
     [false, true, false, false],
     [false, false, true, false]], B⟩,
   [true, true, false, false]⟩

private theorem witnessSigmoidExact_isSigmoid (B : ℕ) : (witnessSigmoidExact B).base.IsSigmoid := by
  rw [NDDSBase.isSigmoid_iff]
  intro i
  rw [isInterval_iff]
  refine ⟨fun z hz ↦ (NDDSBase.mem_degSet_iff _ _ _).mp hz |>.1, fun a b d hab hbd ha hd ↦ ?_⟩
  rw [NDDSBase.mem_degSet_iff] at ha hd ⊢
  have ha4 : a < 4 := ha.1
  have hd4 : d < 4 := hd.1
  have heq : a = d := by
    fin_cases i
    · interval_cases a <;> interval_cases d <;> simp_all
    · interval_cases a <;> interval_cases d <;> simp_all
    · interval_cases a <;> interval_cases d <;> simp_all
    · interval_cases a <;> interval_cases d <;> simp_all
  have hb : b = a := by omega
  subst hb; exact ha

/-- Positive intended-domain witness for Theorem 4.2 (`B = 1`): `witnessSigmoidExact 1` lies in
`NDDSSigmoidExact` and reduces to a YES instance of `NDDSSigmoidAll`. -/
theorem witness_sigmoidExact_yes :
    witnessSigmoidExact 1 ∈ NDDSSigmoidExact ∧
      nddsExactToAll (witnessSigmoidExact 1) ∈ NDDSSigmoidAll := by
  have hmem : witnessSigmoidExact 1 ∈ NDDSSigmoidExact := by
    rw [mem_NDDSSigmoidExact_iff, NDDSBase.hasSolution_iff, hasNDDSDesign_iff]
    refine ⟨witnessSigmoidExact_isSigmoid 1, ?_⟩
    let gAdj : List (List Bool) :=
      [[false, true, false, false],
       [true, false, false, false],
       [false, false, false, true],
       [false, false, true, false]]
    let G : SimpleGraph (Fin 4) := adjTableGraph gAdj
    refine ⟨G, ?_, (witnessSigmoidExact 1).targetSet, mem_psneExact_iff.mpr rfl, ?_⟩
    · rw [modCost_eq_sum_symmDiff]
      have hsd : symmDiff (witnessSigmoidExact 1).base.initGraph.edgeFinset G.edgeFinset =
          {s((1 : Fin 4), (2 : Fin 4))} := by
        ext e
        induction e using Sym2.ind with
        | _ u v =>
          simp only [Finset.mem_symmDiff, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet,
            Finset.mem_singleton, Sym2.eq_iff, G]
          rw [adjTableGraph_adj_iff, adjTableGraph_adj_iff]
          fin_cases u <;> fin_cases v <;> decide
      rw [hsd, Finset.sum_singleton, NDDSBase.edgeCost_mk, NDDSBase.edgeCostOpt_eq]
      rw [costTableGet_unitCost4 (by decide)]; simp
    · have hS : (witnessSigmoidExact 1).targetSet = {0, 1} := by
        ext i; rw [NDDSSubsetInstance.mem_targetSet_iff]; fin_cases i <;> decide
      rw [hS]
      refine (@isDegreeSetEquilibrium_congr _ _ _ rfl
        (instDecidableRelAdjTableGraph gAdj) (Classical.decRel _) _ _).mp ?_
      rw [isDegreeSetEquilibrium_iff]
      refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩
      · have hdeg : @investingNeighbors _ G (instDecidableRelAdjTableGraph gAdj) {0, 1} i = 1 :=
          pair01_investingNeighbors_one rfl ((adjTableGraph_adj_iff _ _ _).mpr (by decide)) hi
        rw [hdeg, NDDSBase.mem_degSet_iff]
        fin_cases i <;> first | exact absurd hi (by decide) | decide
      · have hdeg : @investingNeighbors _ G (instDecidableRelAdjTableGraph gAdj) {0, 1} i = 0 := by
          rw [investingNeighbors_eq_card_filter]
          have hflt : ({0, 1} : Finset (Fin 4)).filter
              (fun j ↦ (adjTableGraph gAdj).Adj i j) = ∅ := by
            ext j
            simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton,
              Finset.notMem_empty, iff_false, not_and]
            intro hj hadj
            rw [adjTableGraph_adj_iff] at hadj
            fin_cases i <;> fin_cases j <;> simp [gAdj] at hi hj hadj
          change (({0, 1} : Finset (Fin 4)).filter
            (fun j ↦ (adjTableGraph gAdj).Adj i j)).card = 0
          rw [hflt]; simp
        rw [hdeg, NDDSBase.mem_degSet_iff]
        fin_cases i <;> simp at hi ⊢
  exact ⟨hmem, (nddsExactToAll_mem_iff _).mp hmem⟩

/-- Negative intended-domain witness for Theorem 4.2 (`B = 0`): player `2 ∉ S` already has `1 ∈ D_2`
neighbor in `S`, and zero budget prevents modifying any edge. -/
theorem witness_sigmoidExact_no : witnessSigmoidExact 0 ∉ NDDSSigmoidExact := by
  rw [mem_NDDSSigmoidExact_iff, NDDSBase.hasSolution_iff, hasNDDSDesign_iff]
  rintro ⟨_, G, hcost, I, hI, hpsne⟩
  have hGeq : G = (witnessSigmoidExact 0).base.initGraph := by
    classical
    ext u v
    by_contra hne
    have huv : u ≠ v := fun h ↦ hne (by subst h; simp)
    have hmem : s(u, v) ∈ symmDiff (witnessSigmoidExact 0).base.initGraph.edgeFinset
        G.edgeFinset := by
      rw [Finset.mem_symmDiff]
      simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
      tauto
    have h1 : (1 : ENNReal) ≤ (witnessSigmoidExact 0).base.edgeCost s(u, v) := by
      rw [NDDSBase.edgeCost_mk, NDDSBase.edgeCostOpt_eq, costTableGet_unitCost4 huv]
      simp
    have hcost0 : modCost (witnessSigmoidExact 0).base.initGraph G
        (witnessSigmoidExact 0).base.edgeCost ≤ 0 := by
      simpa using hcost
    have hle : (1 : ENNReal) ≤ (0 : ENNReal) :=
      h1.trans ((modCost_eq_sum_symmDiff (witnessSigmoidExact 0).base.initGraph G
        (witnessSigmoidExact 0).base.edgeCost ▸
        Finset.single_le_sum (f := (witnessSigmoidExact 0).base.edgeCost)
          (fun _ _ ↦ bot_le) hmem).trans hcost0)
    exact (by norm_num : ¬ ((1 : ENNReal) ≤ 0)) hle
  have hIeq : I = {0, 1} := by
    rw [mem_psneExact_iff.mp hI]
    ext i; rw [NDDSSubsetInstance.mem_targetSet_iff]; fin_cases i <;> decide
  subst hGeq hIeq
  have hpsne' := (@isDegreeSetEquilibrium_congr _ _ _ rfl
    (Classical.decRel _) (instDecidableRelAdjTableGraph path4Adj) _ _).mp hpsne
  have hout := ((isDegreeSetEquilibrium_iff _ _ _).mp hpsne').2 2 (by decide)
  have hdeg2 : @investingNeighbors _ (witnessSigmoidExact 0).base.initGraph
      (instDecidableRelAdjTableGraph path4Adj) {0, 1} 2 = 1 := by
    rw [investingNeighbors_eq_card_filter]
    have hflt : ({0, 1} : Finset (Fin 4)).filter
        (fun j ↦ (adjTableGraph path4Adj).Adj 2 j) = {1} := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      rw [adjTableGraph_adj_iff]
      fin_cases j <;> decide
    change (({0, 1} : Finset (Fin 4)).filter (fun j ↦ (adjTableGraph path4Adj).Adj 2 j)).card = 1
    rw [hflt]; simp
  rw [hdeg2, NDDSBase.mem_degSet_iff] at hout
  exact hout (by decide)

/-! ### Section 3 Formalization Note Witness: Fixed-Graph Convex `≥ r` on `Fin 4` -/

/-- Adjacency table for the single-edge 4-vertex graph `{0, 1}` with isolated vertices `2, 3`. -/
abbrev singleEdge4Adj : List (List Bool) :=
  [[false, true, false, false],
   [true, false, false, false],
   [false, false, false, false],
   [false, false, false, false]]

/-- 4-player fixed-graph convex `NDDS(convex, ≥ r)` instance: single edge `{0, 1}` with isolated
vertices `2, 3`, threshold degree sets `D_i = {1, 2, 3}`, all costs `∞`, and threshold `r`.
Its unique maximum PSNE is `{0, 1}` (cardinality `2`). -/
abbrev witnessConvexFixed (r : ℕ) : NDDSCardInstance :=
  ⟨⟨singleEdge4Adj,
    List.replicate 4 (List.replicate 4 none),
    List.replicate 4 [false, true, true, true],
    0⟩,
   r⟩

private theorem witnessConvexFixed_isConvex (r : ℕ) : (witnessConvexFixed r).base.IsConvex := by
  rw [NDDSBase.isConvex_iff]
  intro i
  rw [isUpwardClosed_iff]
  refine ⟨fun z hz ↦ (NDDSBase.mem_degSet_iff _ _ _).mp hz |>.1, fun a b hab hb ha ↦ ?_⟩
  rw [NDDSBase.mem_degSet_iff] at ha ⊢
  refine ⟨hb, ?_⟩
  have hb4 : b < 4 := hb
  have ha0 : a ≠ 0 := by intro h0; subst h0; fin_cases i <;> simp_all
  have hbpos : 1 ≤ b := by omega
  fin_cases i <;> (interval_cases b <;> simp)

private theorem witnessConvexFixed_isFixed (r : ℕ) : (witnessConvexFixed r).base.IsFixedGraph := by
  rw [NDDSBase.isFixedGraph_iff]
  intro u v _
  rw [NDDSBase.edgeCostOpt_eq]
  by_cases hle : u.1 ≤ v.1
  · rw [costTableGet_of_le _ hle]
    fin_cases u <;> fin_cases v <;> simp
  · rw [costTableGet_of_gt _ (by omega)]
    fin_cases u <;> fin_cases v <;> simp

/-- Positive and negative intended-domain witnesses for the Section 3 Formalization Note
(`nddsConvexAtLeastFixedGraph_mem_P`): `r = 2` is accepted (`I* = {0, 1}`), while `r = 3` is
rejected. -/
theorem witness_convexFixed_yes_and_no :
    witnessConvexFixed 2 ∈ NDDSConvexAtLeastFixedGraph ∧
      witnessConvexFixed 3 ∉ NDDSConvexAtLeastFixedGraph := by
  constructor
  · rw [mem_NDDSConvexAtLeastFixedGraph_iff, NDDSBase.hasSolution_iff, hasNDDSDesign_iff]
    refine ⟨witnessConvexFixed_isConvex 2, witnessConvexFixed_isFixed 2,
      (witnessConvexFixed 2).base.initGraph, ?_, {0, 1}, by simp [mem_psneAtLeast_iff], ?_⟩
    · rw [modCost_eq_sum_symmDiff, symmDiff_self, Finset.bot_eq_empty, Finset.sum_empty]
      exact zero_le
    · refine (@isDegreeSetEquilibrium_congr _ _ _ rfl
        (instDecidableRelAdjTableGraph singleEdge4Adj) (Classical.decRel _) _ _).mp ?_
      rw [isDegreeSetEquilibrium_iff]
      refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩
      · have hdeg : @investingNeighbors _ (witnessConvexFixed 2).base.initGraph
            (instDecidableRelAdjTableGraph singleEdge4Adj) {0, 1} i = 1 :=
          pair01_investingNeighbors_one rfl ((adjTableGraph_adj_iff _ _ _).mpr (by decide)) hi
        rw [hdeg, NDDSBase.mem_degSet_iff]
        fin_cases i <;> first | exact absurd hi (by decide) | decide
      · have hdeg : @investingNeighbors _ (witnessConvexFixed 2).base.initGraph
            (instDecidableRelAdjTableGraph singleEdge4Adj) {0, 1} i = 0 := by
          rw [investingNeighbors_eq_card_filter]
          have hflt : ({0, 1} : Finset (Fin 4)).filter
              (fun j ↦ (adjTableGraph singleEdge4Adj).Adj i j) = ∅ := by
            ext j
            simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton,
              Finset.notMem_empty, iff_false, not_and]
            intro hj hadj
            rw [adjTableGraph_adj_iff] at hadj
            fin_cases i <;> fin_cases j <;> simp at hi hj hadj
          change (({0, 1} : Finset (Fin 4)).filter
            (fun j ↦ (adjTableGraph singleEdge4Adj).Adj i j)).card = 0
          rw [hflt]; simp
        rw [hdeg, NDDSBase.mem_degSet_iff]
        fin_cases i <;> simp at hi ⊢
  · rw [mem_NDDSConvexAtLeastFixedGraph_iff, NDDSBase.hasSolution_iff, hasNDDSDesign_iff]
    rintro ⟨_, hfix, G, hcost, I, hcard, hpsne⟩
    have hGeq : G = (witnessConvexFixed 3).base.initGraph := eq_initGraph_of_isFixedGraph hfix hcost
    subst hGeq
    have hpsne' := (@isDegreeSetEquilibrium_congr _ _ _ rfl
      (Classical.decRel _) (instDecidableRelAdjTableGraph singleEdge4Adj) _ _).mp hpsne
    have hin := ((isDegreeSetEquilibrium_iff _ _ _).mp hpsne').1
    have hsub : I ⊆ {0, 1} := by
      intro i hi
      by_contra hnot
      have hdeg0 : @investingNeighbors _ (witnessConvexFixed 3).base.initGraph
          (instDecidableRelAdjTableGraph singleEdge4Adj) I i = 0 := by
        rw [investingNeighbors_eq_card_filter]
        have hflt : I.filter (fun j ↦ (adjTableGraph singleEdge4Adj).Adj i j) = ∅ := by
          ext j
          simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
          intro _ hadj
          rw [adjTableGraph_adj_iff] at hadj
          fin_cases i <;> fin_cases j <;> simp at hnot hadj
        change (I.filter (fun j ↦ (adjTableGraph singleEdge4Adj).Adj i j)).card = 0
        rw [hflt]; simp
      have hmem := hin i hi
      rw [hdeg0, NDDSBase.mem_degSet_iff] at hmem
      fin_cases i <;> simp at hnot hmem
    have hle : I.card ≤ 2 := (Finset.card_le_card hsub).trans (by decide)
    have hge : 3 ≤ I.card := mem_psneAtLeast_iff.mp hcard
    omega

end Papers.arxiv_2002_10627
