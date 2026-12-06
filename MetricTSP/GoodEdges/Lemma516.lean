module

public import MetricTSP.Hierarchy.Defs
public import MetricTSP.Basic.Polytopes
public import MetricTSP.Basic.SpanningTrees
public import MetricTSP.GoodEdges.Defs

import MetricTSP.Hierarchy.Basic
import MetricTSP.Cuts.Basic
import MetricTSP.Cited.Proofs.Fact211
import MetricTSP.Cited.Proofs.MaxEntropy
import MetricTSP.Prelim.RandomSpanningTrees
import MetricTSP.Prelim.MaxEntropyTreeIndep
import MetricTSP.Prelim.StronglyRayleigh
import MetricTSP.Gurvits.UpDownTruncation
import MetricTSP.GoodEdges.ProbHelpers
import MetricTSP.GoodEdges.Lemma515
import MetricTSP.GoodEdges.Lemma516Cases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Lemma 5.16 (`lem:1/2+eps_1/2sendhigher`, Section 5.3)

This file formalizes **Lemma 5.16** (`lem:1/2+eps_1/2sendhigher`, `probabilistic.tex:128–206`):
for a half edge bundle `e = (u, v)` in a degree cut `S ∈ ℋ` with `x(δ↑(u)) ≥ 1/2 + k ε_{1/2}`,
if `k ≥ 9`, `ε_{1/2} ≤ 0.0002`, and `ε_η ≤ ε_{1/2}²`, then `e` is (2-2) good.

Departure from the paper: at `probabilistic.tex:185`, the paper writes
`(2k - 1) ε_{1/2} e^{-(2k - 1) ε_{1/2}} ≥ (2k - 2) ε_{1/2}`, which fails for large `k` (all
integers `k ≥ 36` at `ε_{1/2} = 0.0002`), and at `probabilistic.tex:163`, Lemma 2.22 applies only
at `k = ⌈p⌉`, whereas `E_ν[X]` and `E_ν[Y]` can exceed `1`. Because `k ≥ 9` and `ε_{1/2} ≥ 0` give
`x(δ↑(u)) ≥ 1/2 + 9 ε_{1/2}`, we replace `k` by `9` at the start of the proof and carry out the
paper's argument with `k = 9`, and we use the direct inequality `P[BS(p) ≥ 1] ≥ 1 - e^{-p}` in
Case 1. See `corrections/paper.md`, "Lemma 5.16, large `k` and the use of Lemma 2.22".
-/

public section

namespace MetricTSP

open Finset

private theorem edgesIn_subset_of_subset {V : Type*} [DecidableEq V]
    {E : Finset (Sym2 V)} {A B : Finset V} (hAB : A ⊆ B) :
    edgesIn E A ⊆ edgesIn E B := by
  intro e he
  induction e using Sym2.ind with
  | _ a b =>
    rcases mem_edgesIn.mp he with ⟨hE, ha, hb⟩
    exact mem_edgesIn.mpr ⟨hE, hAB ha, hAB hb⟩

/-- **Lemma 5.16** (`lem:1/2+eps_1/2sendhigher`, `probabilistic.tex:128–206`):
Let `e = (u, v)` be a half edge bundle in a degree cut `S ∈ ℋ`, and suppose
`x(δ↑(u)) ≥ 1/2 + k ε_{1/2}`. If `k ≥ 9`, `ε_{1/2} ≤ 0.0002`, and `ε_η ≤ ε_{1/2}²`, then
`e` is (2-2) good.

Departure from the paper: the proof replaces `k` by `9` at the outset (using
`x(δ↑(u)) ≥ 1/2 + k ε_{1/2} ≥ 1/2 + 9 ε_{1/2}`), avoiding the large-`k` failure of
`(2k - 1) ε_{1/2} e^{-(2k - 1) ε_{1/2}} ≥ (2k - 2) ε_{1/2}` (`probabilistic.tex:185`), and uses
`P[BS(p) ≥ 1] ≥ 1 - e^{-p}` directly in Case 1 instead of Lemma 2.22 (`probabilistic.tex:163`).
See `corrections/paper.md`, "Lemma 5.16, large `k` and the use of Lemma 2.22". -/
theorem lemma_5_16 {V : Type} [Fintype V] [DecidableEq V]
    {x₀ : Sym2 V → ℝ} {u₀ v₀ : V} {ε_η ε₁₂ k : ℝ}
    {H : Hierarchy x₀ u₀ v₀ ε_η} {μ : Finset (Sym2 V) → ℝ}
    {S u v : Finset V}
    (hx₀ : IsHeldKarpFeasible x₀)
    (hmax : IsMaxEntropyDist H.E x₀ μ)
    (hS : H.IsDegreeCut S)
    (hu : u ∈ H.children S) (hv : v ∈ H.children S) (huv : u ≠ v)
    (hhalf : IsHalfEdge H ε₁₂ u v)
    (hup : 1 / 2 + k * ε₁₂ ≤ H.bundleWeight (H.cutUp u))
    (hk : 9 ≤ k)
    (hε₁₂ : ε₁₂ ≤ 2 / 10000)
    (hεη : ε_η ≤ ε₁₂ ^ 2) :
    IsGoodTopBundle H μ ε₁₂ u v := by
  classical
  have hε₁₂_nn : 0 ≤ ε₁₂ := le_trans (abs_nonneg _) hhalf
  -- Trivial case `ε₁₂ = 0`.
  by_cases hε0 : ε₁₂ = 0
  · rw [isGoodTopBundle_iff]
    right
    rw [hε0, mul_zero]
    unfold probTwoTwoCond
    by_cases hpos : 0 < prob μ (fun T => IsTreeOn H.E u T ∧ IsTreeOn H.E v T)
    · exact prob_nonneg (isProbMeasure_cond hmax.1.1 hpos) _
    · have h0 : prob μ (fun T => IsTreeOn H.E u T ∧ IsTreeOn H.E v T) = 0 :=
        le_antisymm (le_of_not_gt hpos) (prob_nonneg hmax.1.1 _)
      have hcond0 : cond μ (fun T => IsTreeOn H.E u T ∧ IsTreeOn H.E v T) = fun _ => 0 := by
        ext T; simp [cond, h0]
      rw [hcond0]; simp [prob]
  have hε₁₂_pos : 0 < ε₁₂ := lt_of_le_of_ne hε₁₂_nn (Ne.symm hε0)
  rw [isGoodTopBundle_iff]; right
  -- Replace `k` by `9` immediately.
  have hup9 : 1 / 2 + 9 * ε₁₂ ≤ H.bundleWeight (H.cutUp u) := by
    nlinarith only [hup, hk, hε₁₂_pos]
  -- Basic cut and set facts.
  have hSC : S ∈ H.cuts := hS.1
  have huC : u ∈ H.cuts := H.children_subset_cuts S hu
  have hvC : v ∈ H.cuts := H.children_subset_cuts S hv
  have hdisj_uv : Disjoint u v := H.children_pairwiseDisjoint S hu hv huv
  have hu_ne : u.Nonempty := H.nonempty u huC
  have hv_ne : v.Nonempty := H.nonempty v hvC
  have hS_ne : S.Nonempty := H.nonempty S hSC
  have huS : u ⊂ S := H.child_ssubset hu
  have hvS : v ⊂ S := H.child_ssubset hv
  have hu_ne_root : u ≠ H.root := ((H.mem_children_iff hSC).mp hu).2.1
  have hpar_u : H.parent u = S := ((H.mem_children_iff hSC).mp hu).2.2
  have hcut_u_lo : 2 ≤ ∑ f ∈ cut H.E u, x₀ f := H.two_le_cut_of_isHeldKarpFeasible hx₀ huC
  have hcut_u_hi : ∑ f ∈ cut H.E u, x₀ f ≤ 2 + ε_η := H.nearMinCut u huC
  have hcut_v_lo : 2 ≤ ∑ f ∈ cut H.E v, x₀ f := H.two_le_cut_of_isHeldKarpFeasible hx₀ hvC
  have hcut_v_hi : ∑ f ∈ cut H.E v, x₀ f ≤ 2 + ε_η := H.nearMinCut v hvC
  have hcut_S_hi : ∑ f ∈ cut H.E S, x₀ f ≤ 2 + ε_η := H.nearMinCut S hSC
  have hεη_nn : 0 ≤ ε_η := by linarith only [hcut_u_lo, hcut_u_hi]
  have hεη_small : ε_η ≤ 4 / 10 ^ 8 := by nlinarith only [hεη, hε₁₂, hε₁₂_pos]
  let W := S \ u
  have hvW : v ⊆ W := subset_sdiff.mpr ⟨hvS.subset, hdisj_uv.symm⟩
  have hW_ne : W.Nonempty := hv_ne.mono hvW
  have hu₀W : u₀ ∉ W := fun h => H.u₀_not_mem S hSC (sdiff_subset h)
  have hv₀W : v₀ ∉ W := fun h => H.v₀_not_mem S hSC (sdiff_subset h)
  let G := weightedGraphOfHeldKarp x₀ u₀ v₀ hx₀
  have hcut_W_lo : 2 ≤ ∑ f ∈ cut H.E W, x₀ f := G.two_le_cut' hW_ne hu₀W hv₀W
  have hcutUp_eq : H.cutUp u = edgesBetween H.E u Sᶜ := by
    rw [H.cutUp_eq_edgesBetween huC hu_ne_root, hpar_u]
  have hcut_W_eq : ∑ f ∈ cut H.E W, x₀ f =
      (∑ f ∈ cut H.E S, x₀ f) + (∑ f ∈ cut H.E u, x₀ f) - 2 * H.bundleWeight (H.cutUp u) := by
    have h1 := sum_cut_of_subset H.E x₀ huS.subset
    have h2 := sum_cut_superset_of_subset H.E x₀ huS.subset
    have h3 := sum_cut_sdiff_of_subset H.E x₀ huS.subset
    dsimp only [W, Hierarchy.bundleWeight]
    rw [hcutUp_eq]
    linarith only [h1, h2, h3]
  have hcut_W_hi : ∑ f ∈ cut H.E W, x₀ f ≤ 3 - 18 * ε₁₂ + 2 * ε_η := by
    linarith only [hcut_W_eq, hcut_S_hi, hcut_u_hi, hup9]
  have hup_hi : H.bundleWeight (H.cutUp u) ≤ 1 + ε_η := by
    linarith only [hcut_W_lo, hcut_W_eq, hcut_S_hi, hcut_u_hi]
  -- Measure conditioning chain: `μ → μ₁ (u, v trees) → μ₂ (S tree) → ν (W tree)`.
  have hSR_μ : IsStronglyRayleigh μ := maxEntropyIsSR V H.E x₀ μ G.not_isDiag hmax
  have hhom_μ : IsHomogeneous μ (Fintype.card V - 1) :=
    isSpanningTreeDist_isHomogeneous G.not_isDiag hmax.1
  -- Step A: `μ → μ₁` (`u, v` trees).
  let μ₁ := cond μ fun T => IsTreeOn H.E u T ∧ IsTreeOn H.E v T
  have hprob_u : 1 - ε_η / 2 ≤ prob μ (IsTreeOn H.E u) :=
    lemma_2_23_prob (G := G) hmax.1 hmax.2.1 hu_ne
      (H.u₀_not_mem u huC) (H.v₀_not_mem u huC) (H.nearMinCut u huC)
  have hprob_v : 1 - ε_η / 2 ≤ prob μ (IsTreeOn H.E v) :=
    lemma_2_23_prob (G := G) hmax.1 hmax.2.1 hv_ne
      (H.u₀_not_mem v hvC) (H.v₀_not_mem v hvC) (H.nearMinCut v hvC)
  have hpos_uv : 0 < prob μ (fun T => IsTreeOn H.E u T ∧ IsTreeOn H.E v T) := by
    have hu_union := prob_and_ge_union hmax.1.1 (IsTreeOn H.E u) (IsTreeOn H.E v)
    linarith only [hprob_u, hprob_v, hu_union, hεη_small]
  let F_uv := edgesIn H.E u ∪ edgesIn H.E v
  let k_uv := (u.card - 1) + (v.card - 1)
  have hF_uv_le : ∀ T, μ T ≠ 0 → (F_uv ∩ T).card ≤ k_uv := fun T hT =>
    (isTreeOn_two_iff_union G.not_isDiag (hmax.1.2 T hT) hu_ne hv_ne hdisj_uv).1
  have hF_uv_iff : ∀ T, μ T ≠ 0 → ((F_uv ∩ T).card = k_uv ↔ IsTreeOn H.E u T ∧ IsTreeOn H.E v T) :=
    fun T hT => (isTreeOn_two_iff_union G.not_isDiag (hmax.1.2 T hT) hu_ne hv_ne hdisj_uv).2
  have hpos_Fuv : 0 < prob μ (fun T => (F_uv ∩ T).card = k_uv) := by
    rwa [prob_congr fun T hT => hF_uv_iff T hT]
  have hμ₁_eq : μ₁ = cond μ (fun T => (F_uv ∩ T).card = k_uv) :=
    cond_congr_support fun T hT => (hF_uv_iff T hT).symm
  have h12_uv := fact_2_12_maxCard hmax.1.1 hSR_μ hhom_μ hF_uv_le hpos_Fuv
  have hμ₁_prob : IsProbMeasure μ₁ := isProbMeasure_cond hmax.1.1 hpos_uv
  have hμ₁_SR : IsStronglyRayleigh μ₁ := hμ₁_eq ▸ h12_uv.1
  have hμ₁_tree : IsSpanningTreeDist H.E μ₁ := ⟨hμ₁_prob, fun T hT => by
    have hμT : μ T ≠ 0 := fun h0 => hT (by simp [μ₁, cond, h0])
    exact hmax.1.2 T hμT⟩
  have hμ₁_hom : IsHomogeneous μ₁ (Fintype.card V - 1) :=
    isSpanningTreeDist_isHomogeneous G.not_isDiag hμ₁_tree
  have hEu := expect_edgesIn_ge_of_hierarchy hx₀ hmax huC (by linarith only [hεη_small])
  have hEv := expect_edgesIn_ge_of_hierarchy hx₀ hmax hvC (by linarith only [hεη_small])
  have hES_μ := expect_edgesIn_ge_of_hierarchy hx₀ hmax hSC (by linarith only [hεη_small])
  have hq_uv_le : (k_uv : ℝ) - expect μ (fun T => ((F_uv ∩ T).card : ℝ)) ≤ ε_η := by
    rw [expect_card_union_of_disjoint μ (disjoint_edgesIn_of_disjoint H.E hdisj_uv)]
    push_cast [k_uv]; linarith only [hEu, hEv]
  -- Under `μ₁`, `E_{μ₁}[E(S)_T] ≥ |S| - 1 - ε_η / 2`.
  have hFuv_sub_ES : F_uv ⊆ edgesIn H.E S :=
    union_subset (edgesIn_subset_of_subset huS.subset) (edgesIn_subset_of_subset hvS.subset)
  have hES_μ₁ : ((S.card - 1 : ℕ) : ℝ) - ε_η / 2 ≤
      expect μ₁ (fun T => ((edgesIn H.E S ∩ T).card : ℝ)) := by
    have hsplit_ES : edgesIn H.E S = F_uv ∪ (edgesIn H.E S \ F_uv) :=
      (union_sdiff_of_subset hFuv_sub_ES).symm
    have h1 : expect μ₁ (fun T => ((edgesIn H.E S ∩ T).card : ℝ)) =
        expect μ₁ (fun T => ((F_uv ∩ T).card : ℝ)) +
        expect μ₁ (fun T => (((edgesIn H.E S \ F_uv) ∩ T).card : ℝ)) := by
      conv_lhs => rw [hsplit_ES]
      exact expect_card_union_of_disjoint μ₁ disjoint_sdiff_self_right
    have h2 : expect μ (fun T => ((edgesIn H.E S ∩ T).card : ℝ)) =
        expect μ (fun T => ((F_uv ∩ T).card : ℝ)) +
        expect μ (fun T => (((edgesIn H.E S \ F_uv) ∩ T).card : ℝ)) := by
      conv_lhs => rw [hsplit_ES]
      exact expect_card_union_of_disjoint μ disjoint_sdiff_self_right
    have hFuv_val : expect μ₁ (fun T => ((F_uv ∩ T).card : ℝ)) = (k_uv : ℝ) := by
      have hconst : expect μ₁ (fun T => ((F_uv ∩ T).card : ℝ)) = expect μ₁ (fun _ => (k_uv : ℝ)) := by
        simp only [expect]
        refine sum_congr rfl fun T _ => ?_
        by_cases hT : μ₁ T = 0
        · simp [hT]
        · have hμT : μ T ≠ 0 := fun h0 => hT (by simp [μ₁, cond, h0])
          have huvT : IsTreeOn H.E u T ∧ IsTreeOn H.E v T := by
            by_contra h; exact hT (by simp [μ₁, cond, h])
          rw [(hF_uv_iff T hμT).mpr huvT]
      rw [hconst]; simp only [expect, ← sum_mul, hμ₁_prob.2, one_mul]
    have hsdiff_lo := (h12_uv.2.1 (edgesIn H.E S \ F_uv) disjoint_sdiff_self_left).1
    rw [← hμ₁_eq] at hsdiff_lo
    linarith only [h1, h2, hFuv_val, hsdiff_lo, hES_μ]
  -- Step B: `μ₁ → μ₂` (`S` tree).
  have hprob_S_μ₁ : 1 - ε_η / 2 ≤ prob μ₁ (IsTreeOn H.E S) := by
    have h := prob_maxCard_ge hμ₁_prob (F := edgesIn H.E S) (k := S.card - 1)
      (fun T hT => isSpanningTree_edgesIn_card_le G.not_isDiag (hμ₁_tree.2 T hT) hS_ne)
    change _ ≤ prob μ₁ (IsTreeOn H.E S) at h
    linarith only [h, hES_μ₁]
  have hpos_S_μ₁ : 0 < prob μ₁ (IsTreeOn H.E S) := by linarith only [hprob_S_μ₁, hεη_small]
  let μ₂ := cond μ₁ (IsTreeOn H.E S)
  have h12_S := fact_2_12_maxCard hμ₁_prob hμ₁_SR hμ₁_hom (F := edgesIn H.E S) (k := S.card - 1)
    (fun T hT => isSpanningTree_edgesIn_card_le G.not_isDiag (hμ₁_tree.2 T hT) hS_ne) hpos_S_μ₁
  have hμ₂_prob : IsProbMeasure μ₂ := isProbMeasure_cond hμ₁_prob hpos_S_μ₁
  have hμ₂_SR : IsStronglyRayleigh μ₂ := h12_S.1
  have hμ₂_tree : IsSpanningTreeDist H.E μ₂ := ⟨hμ₂_prob, fun T hT => by
    have h1 : μ₁ T ≠ 0 := fun h0 => hT (by simp [μ₂, cond, h0])
    exact hμ₁_tree.2 T h1⟩
  have hμ₂_hom : IsHomogeneous μ₂ (Fintype.card V - 1) :=
    isSpanningTreeDist_isHomogeneous G.not_isDiag hμ₂_tree
  have hqS_le : ((S.card - 1 : ℕ) : ℝ) - expect μ₁ (fun T => ((edgesIn H.E S ∩ T).card : ℝ)) ≤ ε_η / 2 := by
    linarith only [hES_μ₁]
  -- Bound `E_{μ₂}[E(W)_T] ≥ |W| - 1 - (1/2 - 9 ε₁₂ + 3/2 ε_η)`.
  have hEW_μ : ((W.card - 1 : ℕ) : ℝ) - (1 / 2 - 9 * ε₁₂ + ε_η) ≤
      expect μ (fun T => ((edgesIn H.E W ∩ T).card : ℝ)) := by
    have hcutW : IsNearMinCut G.E G.x (1 - 18 * ε₁₂ + 2 * ε_η) W := by
      unfold IsNearMinCut; change ∑ f ∈ cut H.E W, x₀ f ≤ 2 + (1 - 18 * ε₁₂ + 2 * ε_η)
      linarith only [hcut_W_hi]
    have h23W := lemma_2_23_maxEntropy maxEntropyIsSR fact_2_11 (G := G) hmax hW_ne hu₀W hv₀W
      hcutW (by linarith only [hεη_small, hε₁₂_pos])
    have hposW : 0 < prob μ (IsTreeOn H.E W) := by
      have h1 : 1 - (1 - 18 * ε₁₂ + 2 * ε_η) / 2 ≤ prob μ (IsTreeOn H.E W) := h23W.1
      linarith only [h1, hεη_small, hε₁₂_pos]
    have hboundW := (h23W.2 (edgesIn H.E W) ∅ subset_rfl (disjoint_empty_left _)).1.2
    have hLHS : expect (cond μ (IsTreeOn H.E W)) (fun T => ((edgesIn H.E W ∩ T).card : ℝ)) =
        ((W.card - 1 : ℕ) : ℝ) := by
      have hp := isProbMeasure_cond hmax.1.1 hposW
      have hc : expect (cond μ (IsTreeOn H.E W)) (fun T => ((edgesIn H.E W ∩ T).card : ℝ)) =
          expect (cond μ (IsTreeOn H.E W)) (fun _ => ((W.card - 1 : ℕ) : ℝ)) := by
        simp only [expect]
        refine sum_congr rfl fun T _ => ?_
        by_cases hT : cond μ (IsTreeOn H.E W) T = 0
        · simp [hT]
        · have hTon : IsTreeOn H.E W T := by by_contra h; exact hT (by simp [cond, h])
          rw [hTon]
      rw [hc]; simp only [expect, ← sum_mul, hp.2, one_mul]
    change expect (cond μ (IsTreeOn H.E W)) (fun T => ((edgesIn H.E W ∩ T).card : ℝ)) ≤
      expect μ (fun T => ((edgesIn H.E W ∩ T).card : ℝ)) + (1 - 18 * ε₁₂ + 2 * ε_η) / 2 at hboundW
    rw [hLHS] at hboundW
    linarith only [hboundW]
  have hEW_μ₁ : ((W.card - 1 : ℕ) : ℝ) - (1 / 2 - 9 * ε₁₂ + 3 / 2 * ε_η) ≤
      expect μ₁ (fun T => ((edgesIn H.E W ∩ T).card : ℝ)) := by
    have hEv_sub_EW : edgesIn H.E v ⊆ edgesIn H.E W := edgesIn_subset_of_subset hvW
    have hdisj_uW : Disjoint u W := disjoint_sdiff_self_right
    have hdisj_EW_Fuv : Disjoint (edgesIn H.E W \ edgesIn H.E v) F_uv := by
      refine disjoint_union_right.mpr ⟨?_, disjoint_sdiff_self_left⟩
      exact (disjoint_edgesIn_of_disjoint H.E hdisj_uW).symm.mono_left sdiff_subset
    have hsplit_W : edgesIn H.E W = edgesIn H.E v ∪ (edgesIn H.E W \ edgesIn H.E v) :=
      (union_sdiff_of_subset hEv_sub_EW).symm
    have h1 : expect μ₁ (fun T => ((edgesIn H.E W ∩ T).card : ℝ)) =
        expect μ₁ (fun T => ((edgesIn H.E v ∩ T).card : ℝ)) +
        expect μ₁ (fun T => (((edgesIn H.E W \ edgesIn H.E v) ∩ T).card : ℝ)) := by
      conv_lhs => rw [hsplit_W]
      exact expect_card_union_of_disjoint μ₁ disjoint_sdiff_self_right
    have h2 : expect μ (fun T => ((edgesIn H.E W ∩ T).card : ℝ)) =
        expect μ (fun T => ((edgesIn H.E v ∩ T).card : ℝ)) +
        expect μ (fun T => (((edgesIn H.E W \ edgesIn H.E v) ∩ T).card : ℝ)) := by
      conv_lhs => rw [hsplit_W]
      exact expect_card_union_of_disjoint μ disjoint_sdiff_self_right
    have hEv_μ₁ : expect μ₁ (fun T => ((edgesIn H.E v ∩ T).card : ℝ)) = ((v.card - 1 : ℕ) : ℝ) := by
      have hc : expect μ₁ (fun T => ((edgesIn H.E v ∩ T).card : ℝ)) =
          expect μ₁ (fun _ => ((v.card - 1 : ℕ) : ℝ)) := by
        simp only [expect]
        refine sum_congr rfl fun T _ => ?_
        by_cases hT : μ₁ T = 0
        · simp [hT]
        · have huvT : IsTreeOn H.E u T ∧ IsTreeOn H.E v T := by
            by_contra h; exact hT (by simp [μ₁, cond, h])
          rw [huvT.2]
      rw [hc]; simp only [expect, ← sum_mul, hμ₁_prob.2, one_mul]
    have hsdiff_lo := (h12_uv.2.1 (edgesIn H.E W \ edgesIn H.E v) hdisj_EW_Fuv).1
    rw [← hμ₁_eq] at hsdiff_lo
    have hFuv_split : expect μ (fun T => ((F_uv ∩ T).card : ℝ)) =
        expect μ (fun T => ((edgesIn H.E u ∩ T).card : ℝ)) +
        expect μ (fun T => ((edgesIn H.E v ∩ T).card : ℝ)) :=
      expect_card_union_of_disjoint μ (disjoint_edgesIn_of_disjoint H.E hdisj_uv)
    have hk_cast : (k_uv : ℝ) = ((u.card - 1 : ℕ) : ℝ) + ((v.card - 1 : ℕ) : ℝ) := by push_cast [k_uv]; ring
    linarith only [h1, h2, hEv_μ₁, hsdiff_lo, hFuv_split, hk_cast, hEu, hEW_μ]
  have hEW_μ₂ : ((W.card - 1 : ℕ) : ℝ) - (1 / 2 - 9 * ε₁₂ + 3 / 2 * ε_η) ≤
      expect μ₂ (fun T => ((edgesIn H.E W ∩ T).card : ℝ)) := by
    have hinc := (h12_S.2.2 (edgesIn H.E W) (edgesIn_subset_of_subset sdiff_subset)).1
    change _ ≤ expect μ₂ (fun T => ((edgesIn H.E W ∩ T).card : ℝ)) at hinc
    linarith only [hinc, hEW_μ₁]
  -- Step C: `μ₂ → ν` (`W` tree), and `P_{μ₁}[S, W trees] ≥ 1/2`.
  have hprob_W_μ₂ : 1 / 2 + 9 * ε₁₂ - 3 / 2 * ε_η ≤ prob μ₂ (IsTreeOn H.E W) := by
    have h := prob_maxCard_ge hμ₂_prob (F := edgesIn H.E W) (k := W.card - 1)
      (fun T hT => isSpanningTree_edgesIn_card_le G.not_isDiag (hμ₂_tree.2 T hT) hW_ne)
    change _ ≤ prob μ₂ (IsTreeOn H.E W) at h
    linarith only [h, hEW_μ₂]
  have hpos_W_μ₂ : 0 < prob μ₂ (IsTreeOn H.E W) := by linarith only [hprob_W_μ₂, hεη_small, hε₁₂_pos]
  have hprob_SW : (1 / 2 : ℝ) ≤ prob μ₁ (fun T => IsTreeOn H.E S T ∧ IsTreeOn H.E W T) := by
    have h1 : prob μ₁ (fun T => IsTreeOn H.E S T ∧ IsTreeOn H.E W T) =
        prob μ₁ (IsTreeOn H.E S) * prob μ₂ (IsTreeOn H.E W) := by
      rw [prob_congr (Q := fun T => IsTreeOn H.E W T ∧ IsTreeOn H.E S T) fun _ _ => and_comm]
      exact goodEdges_prob_and_eq_mul_cond hpos_S_μ₁
    rw [h1]
    have hεη_le : ε_η ≤ 2 / 10000 * ε₁₂ := by nlinarith only [hεη, hε₁₂, hε₁₂_pos]
    have h1_nn : 0 ≤ 1 - ε_η / 2 := by linarith only [hεη_small]
    have h2_nn : 0 ≤ 1 / 2 + 9 * ε₁₂ - 3 / 2 * ε_η := by linarith only [hεη_small, hε₁₂_pos]
    have hprod := mul_le_mul hprob_S_μ₁ hprob_W_μ₂ h2_nn (by linarith only [hprob_S_μ₁, h1_nn])
    nlinarith only [hprod, hεη_le, hεη_nn, hε₁₂_pos, hε₁₂]
  let ν := cond μ₂ (IsTreeOn H.E W)
  have h12_W := fact_2_12_maxCard hμ₂_prob hμ₂_SR hμ₂_hom (F := edgesIn H.E W) (k := W.card - 1)
    (fun T hT => isSpanningTree_edgesIn_card_le G.not_isDiag (hμ₂_tree.2 T hT) hW_ne) hpos_W_μ₂
  have hν_prob : IsProbMeasure ν := isProbMeasure_cond hμ₂_prob hpos_W_μ₂
  have hν_SR : IsStronglyRayleigh ν := h12_W.1
  have hν_tree : IsSpanningTreeDist H.E ν := ⟨hν_prob, fun T hT => by
    have h2 : μ₂ T ≠ 0 := fun h0 => hT (by simp [ν, cond, h0])
    exact hμ₂_tree.2 T h2⟩
  have hqW_le : ((W.card - 1 : ℕ) : ℝ) - expect μ₂ (fun T => ((edgesIn H.E W ∩ T).card : ℝ)) ≤
      1 / 2 - 9 * ε₁₂ + 3 / 2 * ε_η := by
    linarith only [hEW_μ₂]
  -- Step D: Bounds on `E_ν[X]` (via Fact 2.8 independence) and `E_ν[δ(v)_T]`.
  let F_A := H.cutUp u
  let F_B := cut H.E v
  have hFA_sub_compl : F_A ⊆ H.E \ edgesIn H.E S := by
    intro f hf
    have h1 : f ∈ edgesBetween H.E u Sᶜ := by rwa [← hcutUp_eq]
    induction f using Sym2.ind with
    | _ a b =>
      rcases mem_edgesBetween.mp h1 with ⟨hfE, ⟨_, hb⟩ | ⟨_, ha⟩⟩
      · exact mem_sdiff.mpr ⟨hfE, fun hm => mem_compl.mp hb (mem_edgesIn.mp hm).2.2⟩
      · exact mem_sdiff.mpr ⟨hfE, fun hm => mem_compl.mp ha (mem_edgesIn.mp hm).2.1⟩
  have hEX_ν : 1 / 2 + 9 * ε₁₂ - ε_η / 2 ≤ expect ν (fun T => ((F_A ∩ T).card : ℝ)) ∧
      expect ν (fun T => ((F_A ∩ T).card : ℝ)) ≤ 1 + ε_η := by
    have hprob_S_μ : 1 - ε_η / 2 ≤ prob μ (IsTreeOn H.E S) :=
      lemma_2_23_prob (G := G) hmax.1 hmax.2.1 hS_ne
        (H.u₀_not_mem S hSC) (H.v₀_not_mem S hSC) (H.nearMinCut S hSC)
    have hpos_S_μ : 0 < prob μ (IsTreeOn H.E S) := by linarith only [hprob_S_μ, hεη_small]
    let μ_S := cond μ (IsTreeOn H.E S)
    have h28 := fact_2_8_maxEntropy G.not_isDiag hS_ne hmax hpos_S_μ
    let P_in : Finset (Sym2 V) → Prop := fun T => IsTreeOn H.E u T ∧ IsTreeOn H.E v T ∧ IsTreeOn H.E W T
    have hP_dep : ∀ T, P_in T ↔ P_in (T ∩ edgesIn H.E S) := fun T => by
      have hint : ∀ A ⊆ S, edgesIn H.E A ∩ (T ∩ edgesIn H.E S) = edgesIn H.E A ∩ T := fun A hA => by
        ext e; simp only [mem_inter]; exact ⟨fun ⟨h1, h2, _⟩ => ⟨h1, h2⟩,
          fun ⟨h1, h2⟩ => ⟨h1, h2, edgesIn_subset_of_subset hA h1⟩⟩
      simp only [P_in, IsTreeOn, hint u huS.subset, hint v hvS.subset, hint W sdiff_subset]
    have hpos_Pin : 0 < prob μ_S P_in := by
      have hnum_pos : 0 < prob μ (fun T => P_in T ∧ IsTreeOn H.E S T) := by
        have heq : prob μ (fun T => P_in T ∧ IsTreeOn H.E S T) =
            prob μ (fun T => IsTreeOn H.E u T ∧ IsTreeOn H.E v T) *
              prob μ₁ (fun T => IsTreeOn H.E S T ∧ IsTreeOn H.E W T) := by
          rw [← goodEdges_prob_and_eq_mul_cond hpos_uv]
          exact prob_congr fun T _ => by dsimp only [P_in]; tauto
        rw [heq]; nlinarith only [hpos_uv, hprob_SW]
      rw [prob_cond_eq_div]
      exact div_pos hnum_pos hpos_S_μ
    have hν_eq_μS : ν = cond μ_S P_in := by
      have hpos1 : 0 < prob μ (fun T => IsTreeOn H.E S T ∧ (IsTreeOn H.E u T ∧ IsTreeOn H.E v T)) := by
        have h := goodEdges_prob_and_eq_mul_cond (μ := μ) (P := IsTreeOn H.E S)
          (Q := fun T => IsTreeOn H.E u T ∧ IsTreeOn H.E v T) hpos_uv
        rw [h]; exact mul_pos hpos_uv hpos_S_μ₁
      have hpos2 : 0 < prob μ (fun T => IsTreeOn H.E W T ∧
          (IsTreeOn H.E S T ∧ (IsTreeOn H.E u T ∧ IsTreeOn H.E v T))) := by
        have h := goodEdges_prob_and_eq_mul_cond (μ := μ₁) (P := IsTreeOn H.E W) (Q := IsTreeOn H.E S) hpos_S_μ₁
        have h' := goodEdges_prob_and_eq_mul_cond (μ := μ) (P := fun T => IsTreeOn H.E W T ∧ IsTreeOn H.E S T)
          (Q := fun T => IsTreeOn H.E u T ∧ IsTreeOn H.E v T) hpos_uv
        have hpos_mid : 0 < prob μ₁ (fun T => IsTreeOn H.E W T ∧ IsTreeOn H.E S T) := by
          rw [h]; exact mul_pos hpos_S_μ₁ hpos_W_μ₂
        have heq : prob μ (fun T => IsTreeOn H.E W T ∧ (IsTreeOn H.E S T ∧ (IsTreeOn H.E u T ∧ IsTreeOn H.E v T))) =
            prob μ (fun T => (IsTreeOn H.E W T ∧ IsTreeOn H.E S T) ∧ (IsTreeOn H.E u T ∧ IsTreeOn H.E v T)) :=
          prob_congr fun _ _ => by tauto
        rw [heq, h']; exact mul_pos hpos_uv hpos_mid
      have hpos3 : 0 < prob μ (fun T => P_in T ∧ IsTreeOn H.E S T) := by
        have heq : prob μ (fun T => P_in T ∧ IsTreeOn H.E S T) =
            prob μ (fun T => IsTreeOn H.E W T ∧ (IsTreeOn H.E S T ∧ (IsTreeOn H.E u T ∧ IsTreeOn H.E v T))) :=
          prob_congr fun _ _ => by dsimp only [P_in]; tauto
        rwa [heq]
      dsimp only [ν, μ₂, μ₁, μ_S]
      rw [cond_cond hpos1 hmax.1.1, cond_cond hpos2 hmax.1.1, cond_cond hpos3 hmax.1.1]
      exact cond_congr_support fun _ _ => by dsimp only [P_in]; tauto
    have hEX_eq : expect ν (fun T => ((F_A ∩ T).card : ℝ)) =
        expect μ_S (fun T => ((F_A ∩ T).card : ℝ)) := by
      rw [hν_eq_μS]
      have hμS_prod : μ_S = product (projection μ_S (edgesIn H.E S))
          (projection μ_S (H.E \ edgesIn H.E S)) (edgesIn H.E S) (H.E \ edgesIn H.E S) := h28.1
      have h₁_prob : IsProbMeasure (projection μ_S (edgesIn H.E S)) := h28.2.1.1.1
      have h₂_prob : IsProbMeasure (projection μ_S (H.E \ edgesIn H.E S)) := h28.2.2.1.1
      have h₁_supp : IsSupportedOn (projection μ_S (edgesIn H.E S)) (edgesIn H.E S) :=
        isSupportedOn_projection _ _
      have h₂_supp : IsSupportedOn (projection μ_S (H.E \ edgesIn H.E S)) (H.E \ edgesIn H.E S) :=
        isSupportedOn_projection _ _
      have hpos_prod : 0 < prob (product (projection μ_S (edgesIn H.E S))
          (projection μ_S (H.E \ edgesIn H.E S)) (edgesIn H.E S) (H.E \ edgesIn H.E S)) P_in := by
        rwa [← hμS_prod]
      have h := expect_cond_eq_of_product disjoint_sdiff h₁_prob h₂_prob h₁_supp h₂_supp
        hFA_sub_compl hP_dep hpos_prod
      rwa [← hμS_prod] at h
    have h23S := lemma_2_23_maxEntropy maxEntropyIsSR fact_2_11 (G := G) hmax hS_ne
      (H.u₀_not_mem S hSC) (H.v₀_not_mem S hSC) (H.nearMinCut S hSC) (by linarith only [hεη_small])
    have hdisj_FA_ES : Disjoint F_A (edgesIn H.E S) :=
      disjoint_sdiff_self_left.mono_left hFA_sub_compl
    have hFA_bounds := (h23S.2 ∅ F_A (empty_subset _) hdisj_FA_ES).2
    have hEμ_FA : expect μ (fun T => ((F_A ∩ T).card : ℝ)) = H.bundleWeight F_A :=
      goodEdges_expect_card_inter_eq_sum hmax.2.1 (hFA_sub_compl.trans sdiff_subset)
    rw [hEX_eq]
    have hlo : expect μ (fun T => ((F_A ∩ T).card : ℝ)) - ε_η / 2 ≤
        expect μ_S (fun T => ((F_A ∩ T).card : ℝ)) := hFA_bounds.1
    have hhi : expect μ_S (fun T => ((F_A ∩ T).card : ℝ)) ≤
        expect μ (fun T => ((F_A ∩ T).card : ℝ)) := hFA_bounds.2
    rw [hEμ_FA] at hlo hhi
    exact ⟨by linarith only [hlo, hup9], by linarith only [hhi, hup_hi]⟩
  -- Bound `E_ν[δ(v)_T]` via `μ → μ₁ → μ₂ → ν`.
  have hEB_ν : 3 / 2 + 9 * ε₁₂ - 3 * ε_η ≤ expect ν (fun T => ((F_B ∩ T).card : ℝ)) ∧
      expect ν (fun T => ((F_B ∩ T).card : ℝ)) ≤ 5 / 2 - 9 * ε₁₂ + 3 * ε_η := by
    have hEμ_FB : expect μ (fun T => ((F_B ∩ T).card : ℝ)) = ∑ f ∈ cut H.E v, x₀ f :=
      goodEdges_expect_card_inter_eq_sum hmax.2.1 (cut_subset H.E v)
    have hdisj_FB_Fuv : Disjoint F_B F_uv := by
      rw [disjoint_left]
      intro f hfB hfF
      induction f using Sym2.ind with
      | _ a b =>
        rcases mem_cut.mp hfB with ⟨_, ⟨hav, hbv⟩ | ⟨hbv, hav⟩⟩ <;>
        rcases mem_union.mp hfF with h | h
        · exact disjoint_left.mp hdisj_uv (mem_edgesIn.mp h).2.1 hav
        · exact hbv (mem_edgesIn.mp h).2.2
        · exact disjoint_left.mp hdisj_uv (mem_edgesIn.mp h).2.2 hbv
        · exact hav (mem_edgesIn.mp h).2.1
    have hFB_μ₁ := h12_uv.2.1 F_B hdisj_FB_Fuv
    rw [← hμ₁_eq] at hFB_μ₁
    have hFB_S_split : F_B = (F_B \ edgesIn H.E S) ∪ (F_B ∩ edgesIn H.E S) :=
      (sdiff_union_inter F_B (edgesIn H.E S)).symm
    have hFB_μ₂_1 : expect μ₁ (fun T => (((F_B ∩ edgesIn H.E S) ∩ T).card : ℝ)) ≤
        expect μ₂ (fun T => (((F_B ∩ edgesIn H.E S) ∩ T).card : ℝ)) ∧
        expect μ₂ (fun T => (((F_B ∩ edgesIn H.E S) ∩ T).card : ℝ)) ≤
        expect μ₁ (fun T => (((F_B ∩ edgesIn H.E S) ∩ T).card : ℝ)) +
        (((S.card - 1 : ℕ) : ℝ) - expect μ₁ (fun T => ((edgesIn H.E S ∩ T).card : ℝ))) :=
      h12_S.2.2 (F_B ∩ edgesIn H.E S) inter_subset_right
    have hFB_μ₂_2 : expect μ₁ (fun T => (((F_B \ edgesIn H.E S) ∩ T).card : ℝ)) -
        (((S.card - 1 : ℕ) : ℝ) - expect μ₁ (fun T => ((edgesIn H.E S ∩ T).card : ℝ))) ≤
        expect μ₂ (fun T => (((F_B \ edgesIn H.E S) ∩ T).card : ℝ)) ∧
        expect μ₂ (fun T => (((F_B \ edgesIn H.E S) ∩ T).card : ℝ)) ≤
        expect μ₁ (fun T => (((F_B \ edgesIn H.E S) ∩ T).card : ℝ)) :=
      h12_S.2.1 (F_B \ edgesIn H.E S) disjoint_sdiff_self_left
    have hE_μ₁_S : expect μ₁ (fun T => ((F_B ∩ T).card : ℝ)) =
        expect μ₁ (fun T => (((F_B \ edgesIn H.E S) ∩ T).card : ℝ)) +
        expect μ₁ (fun T => (((F_B ∩ edgesIn H.E S) ∩ T).card : ℝ)) := by
      conv_lhs => rw [hFB_S_split]
      exact expect_card_union_of_disjoint μ₁ (disjoint_sdiff_self_left.mono_right inter_subset_right)
    have hE_μ₂_S : expect μ₂ (fun T => ((F_B ∩ T).card : ℝ)) =
        expect μ₂ (fun T => (((F_B \ edgesIn H.E S) ∩ T).card : ℝ)) +
        expect μ₂ (fun T => (((F_B ∩ edgesIn H.E S) ∩ T).card : ℝ)) := by
      conv_lhs => rw [hFB_S_split]
      exact expect_card_union_of_disjoint μ₂ (disjoint_sdiff_self_left.mono_right inter_subset_right)
    have hFB_W_split : F_B = (F_B \ edgesIn H.E W) ∪ (F_B ∩ edgesIn H.E W) :=
      (sdiff_union_inter F_B (edgesIn H.E W)).symm
    have hFB_ν_1 : expect μ₂ (fun T => (((F_B ∩ edgesIn H.E W) ∩ T).card : ℝ)) ≤
        expect ν (fun T => (((F_B ∩ edgesIn H.E W) ∩ T).card : ℝ)) ∧
        expect ν (fun T => (((F_B ∩ edgesIn H.E W) ∩ T).card : ℝ)) ≤
        expect μ₂ (fun T => (((F_B ∩ edgesIn H.E W) ∩ T).card : ℝ)) +
        (((W.card - 1 : ℕ) : ℝ) - expect μ₂ (fun T => ((edgesIn H.E W ∩ T).card : ℝ))) :=
      h12_W.2.2 (F_B ∩ edgesIn H.E W) inter_subset_right
    have hFB_ν_2 : expect μ₂ (fun T => (((F_B \ edgesIn H.E W) ∩ T).card : ℝ)) -
        (((W.card - 1 : ℕ) : ℝ) - expect μ₂ (fun T => ((edgesIn H.E W ∩ T).card : ℝ))) ≤
        expect ν (fun T => (((F_B \ edgesIn H.E W) ∩ T).card : ℝ)) ∧
        expect ν (fun T => (((F_B \ edgesIn H.E W) ∩ T).card : ℝ)) ≤
        expect μ₂ (fun T => (((F_B \ edgesIn H.E W) ∩ T).card : ℝ)) :=
      h12_W.2.1 (F_B \ edgesIn H.E W) disjoint_sdiff_self_left
    have hE_μ₂_W : expect μ₂ (fun T => ((F_B ∩ T).card : ℝ)) =
        expect μ₂ (fun T => (((F_B \ edgesIn H.E W) ∩ T).card : ℝ)) +
        expect μ₂ (fun T => (((F_B ∩ edgesIn H.E W) ∩ T).card : ℝ)) := by
      conv_lhs => rw [hFB_W_split]
      exact expect_card_union_of_disjoint μ₂ (disjoint_sdiff_self_left.mono_right inter_subset_right)
    have hE_ν_W : expect ν (fun T => ((F_B ∩ T).card : ℝ)) =
        expect ν (fun T => (((F_B \ edgesIn H.E W) ∩ T).card : ℝ)) +
        expect ν (fun T => (((F_B ∩ edgesIn H.E W) ∩ T).card : ℝ)) := by
      conv_lhs => rw [hFB_W_split]
      exact expect_card_union_of_disjoint ν (disjoint_sdiff_self_left.mono_right inter_subset_right)
    constructor
    · linarith only [hEμ_FB, hcut_v_lo, hFB_μ₁.1, hq_uv_le, hE_μ₁_S, hE_μ₂_S, hFB_μ₂_1.1,
        hFB_μ₂_2.1, hqS_le, hE_μ₂_W, hE_ν_W, hFB_ν_1.1, hFB_ν_2.1, hqW_le]
    · linarith only [hEμ_FB, hcut_v_hi, hFB_μ₁.2, hE_μ₁_S, hE_μ₂_S, hFB_μ₂_1.2,
        hFB_μ₂_2.2, hqS_le, hE_μ₂_W, hE_ν_W, hFB_ν_1.2, hFB_ν_2.2, hqW_le]
  -- Step E: Disjointness of `F_A` and `F_B`, `F_B ≥ 1` a.s., and case split.
  have hdisj_AB : Disjoint F_A F_B := by
    rw [disjoint_left]
    intro f hfA hfB
    have h1 : f ∈ edgesBetween H.E u Sᶜ := by rwa [← hcutUp_eq]
    induction f using Sym2.ind with
    | _ a b =>
      rcases mem_edgesBetween.mp h1 with ⟨_, ⟨hau, hbS⟩ | ⟨hbu, haS⟩⟩ <;>
      rcases mem_cut.mp hfB with ⟨_, ⟨hav, _⟩ | ⟨hbv, _⟩⟩
      · exact disjoint_left.mp hdisj_uv hau hav
      · exact mem_compl.mp hbS (hvS.subset hbv)
      · exact mem_compl.mp haS (hvS.subset hav)
      · exact disjoint_left.mp hdisj_uv hbu hbv
  have hBge1 : ∀ T, ν T ≠ 0 → 1 ≤ (F_B ∩ T).card := fun T hT =>
    isSpanningTree_cut_pos (hν_tree.2 T hT) hv_ne fun h => H.u₀_not_mem v hvC (h.symm ▸ mem_univ u₀)
  have hν_good : 6 * ε₁₂ ≤ prob ν (fun T => (F_A ∩ T).card = 1 ∧ (F_B ∩ T).card = 2) := by
    by_cases hcase : 48 * ε₁₂ ≤ prob ν (fun T => (F_A ∩ T).card + (F_B ∩ T).card = 3)
    · exact lemma_5_16_case1 hν_prob hν_SR hdisj_AB hBge1 hε₁₂_pos
        (by nlinarith only [hEX_ν.1, hεη, hε₁₂, hε₁₂_pos])
        (by linarith only [hEX_ν.2, hεη_small])
        (by nlinarith only [hEB_ν.1, hεη, hε₁₂, hε₁₂_pos])
        (by nlinarith only [hEB_ν.2, hεη, hε₁₂, hε₁₂_pos])
        hcase
    · push Not at hcase
      exact lemma_5_16_case2 hν_prob hν_SR hdisj_AB hBge1 hε₁₂_pos hε₁₂
        (by nlinarith only [hEX_ν.1, hεη, hε₁₂, hε₁₂_pos])
        (by nlinarith only [hEB_ν.1, hεη, hε₁₂, hε₁₂_pos])
        (by nlinarith only [hEX_ν.1, hEB_ν.1, hεη, hε₁₂, hε₁₂_pos])
        (by nlinarith only [hEX_ν.2, hEB_ν.2, hεη, hε₁₂, hε₁₂_pos])
        hcase
  -- Step F: Translate back to `probTwoTwoCond H μ u v ≥ 3 ε₁₂`.
  have hν_eq_condSW : ν = cond μ₁ (fun T => IsTreeOn H.E S T ∧ IsTreeOn H.E W T) := by
    have hpos_WS : 0 < prob μ₁ (fun T => IsTreeOn H.E W T ∧ IsTreeOn H.E S T) := by
      have heq : prob μ₁ (fun T => IsTreeOn H.E W T ∧ IsTreeOn H.E S T) =
          prob μ₁ (fun T => IsTreeOn H.E S T ∧ IsTreeOn H.E W T) := prob_congr fun _ _ => and_comm
      linarith only [heq, hprob_SW]
    dsimp only [ν, μ₂]
    rw [cond_cond hpos_WS hμ₁_prob]
    exact cond_congr_support fun _ _ => and_comm
  have himp : ∀ T, ν T ≠ 0 → (F_A ∩ T).card = 1 ∧ (F_B ∩ T).card = 2 →
      (cut H.E u ∩ T).card = 2 ∧ (cut H.E v ∩ T).card = 2 := by
    intro T hT ⟨hA1, hB2⟩
    have h2 : μ₂ T ≠ 0 := fun h0 => hT (by simp [ν, cond, h0])
    have h1 : μ₁ T ≠ 0 := fun h0 => h2 (by simp [μ₂, cond, h0])
    have hTW : IsTreeOn H.E W T := by by_contra h; exact hT (by simp [ν, cond, h])
    have hTS : IsTreeOn H.E S T := by by_contra h; exact h2 (by simp [μ₂, cond, h])
    have hTu : IsTreeOn H.E u T := (by by_contra h; exact h1 (by simp [μ₁, cond, h]) :
      IsTreeOn H.E u T ∧ IsTreeOn H.E v T).1
    have huW_union : u ∪ W = S := union_sdiff_of_subset huS.subset
    have hdisj_uW : Disjoint u W := disjoint_sdiff_self_right
    have hbet1 : (edgesBetween H.E u W ∩ T).card = 1 :=
      (isSpanningTree_edgesBetween_card_le_one G.not_isDiag (hν_tree.2 T hT) hu_ne hW_ne
        hdisj_uW hTu hTW).2.mpr (huW_union.symm ▸ hTS)
    have hacross : H.cutAcross u = edgesBetween H.E u W := by
      rw [H.cutAcross_eq_edgesBetween huC hu_ne_root, hpar_u]
    have hcut_u_split : (cut H.E u ∩ T).card = (F_A ∩ T).card + (H.cutAcross u ∩ T).card := by
      rw [H.cut_eq_cutUp_union_cutAcross u, union_inter_distrib_right,
        card_union_of_disjoint ((H.disjoint_cutUp_cutAcross u).mono inter_subset_left inter_subset_left)]
    rw [hcut_u_split, hacross, hA1, hbet1]
    exact ⟨rfl, hB2⟩
  have hν_22 : 6 * ε₁₂ ≤ prob ν (fun T => (cut H.E u ∩ T).card = 2 ∧ (cut H.E v ∩ T).card = 2) := by
    refine le_trans hν_good ?_
    have h1 : prob ν (fun T => (F_A ∩ T).card = 1 ∧ (F_B ∩ T).card = 2) =
        prob ν (fun T => ((F_A ∩ T).card = 1 ∧ (F_B ∩ T).card = 2) ∧ ν T ≠ 0) :=
      prob_congr fun T hT => by simp [hT]
    rw [h1]
    exact prob_mono hν_prob fun T ⟨hAB, hT⟩ => himp T hT hAB
  unfold probTwoTwoCond
  change 3 * ε₁₂ ≤ prob μ₁ (fun T => (cut H.E u ∩ T).card = 2 ∧ (cut H.E v ∩ T).card = 2)
  have hle : prob μ₁ (fun T => ((cut H.E u ∩ T).card = 2 ∧ (cut H.E v ∩ T).card = 2) ∧
      (IsTreeOn H.E S T ∧ IsTreeOn H.E W T)) ≤
      prob μ₁ (fun T => (cut H.E u ∩ T).card = 2 ∧ (cut H.E v ∩ T).card = 2) :=
    prob_mono hμ₁_prob fun _ h => h.1
  have hmul : prob μ₁ (fun T => ((cut H.E u ∩ T).card = 2 ∧ (cut H.E v ∩ T).card = 2) ∧
      (IsTreeOn H.E S T ∧ IsTreeOn H.E W T)) =
      prob μ₁ (fun T => IsTreeOn H.E S T ∧ IsTreeOn H.E W T) *
        prob ν (fun T => (cut H.E u ∩ T).card = 2 ∧ (cut H.E v ∩ T).card = 2) := by
    rw [hν_eq_condSW]
    exact goodEdges_prob_and_eq_mul_cond (by linarith only [hprob_SW])
  nlinarith only [hle, hmul, hprob_SW, hν_22, hε₁₂_pos]

end MetricTSP
