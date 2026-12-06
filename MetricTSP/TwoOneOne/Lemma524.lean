module

public import MetricTSP.TwoOneOne.Defs

import MetricTSP.TwoOneOne.SRCond
import MetricTSP.TwoOneOne.TreeIndep
import MetricTSP.TwoOneOne.ExpBounds
import MetricTSP.TwoOneOne.PoissonBounds
import MetricTSP.TwoOneOne.Lemma521
import MetricTSP.GoodEdges.Lemma515
import MetricTSP.Hierarchy.Basic
import MetricTSP.Prelim.BernoulliSums
import MetricTSP.Prelim.StronglyRayleigh
import MetricTSP.Gurvits.UpDownTruncation
import MetricTSP.Gurvits.CondCount
import MetricTSP.MaxFlow.SRBounds
import MetricTSP.Cited.Proofs.Hurwitz
import MetricTSP.Cited.Proofs.StronglyRayleigh
import MetricTSP.Cited.Proofs.RankSeq
import MetricTSP.Cited.Proofs.MaxEntropy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Lemma 5.24 (`lem:eABpositive211`)

Formalization of **Lemma 5.24** (`lem:eABpositive211`, `probabilistic.tex:357–361`, proof in
`probabilistic-app.tex:232–260`): if `e = (u, v)` is a (2-2) good half top edge bundle in a
degree cut `S`, `(A, B, C)` is a degree partitioning of `δ(u)`, `0 < ε_{1/2} ≤ 0.001`,
`12 ε_{1/1} ≤ ε_{1/2}`, `ε_η ≤ ε_{1/2}^2`, and `x(e ∩ A), x(e ∩ B) ≥ ε_{1/2}`, then `e` is
2-1-1 happy with respect to `u` with probability at least `0.02 ε_{1/2}^2`.

We first prove the symmetric version `lemma_5_24_of_balanced` for any `IsBalancedCutPartition`
`(A, B, C)` of `δ(u)`, and deduce `lemma_5_24` for `IsDegreePartition` via
`IsDegreePartition.toBalanced_max`.

Departure from the paper: at `probabilistic-app.tex:234–239`, the paper writes `- P[C_T = 0]`
for `- P[C_T ≥ 1]` (and `ε_{1/1} < 12 ε_{1/2}` for `12 ε_{1/1} ≤ ε_{1/2}`), and conditions on
`C_T = 0` and `u, v, u ∪ v` trees without specifying the conditioning order. Conditioning on
`u ∪ v` being a tree before `C_T = 0` fails when `C ⊆ e`, since `P[C_T ≥ 1 | u, v, u ∪ v trees]`
can reach `2 x(C) ≤ (1/3) ε_{1/2}`, leaving less than `0.22 ε_{1/2}`. Conditioning in the order
`u, v` trees, then `C_T = 0` (losing at most `x(C) ≤ 2 ε_{1/1} + ε_η`), then `u ∪ v` tree (which
only increases `P[(X ∪ Y)_T ≤ 2]` by negative association) yields
`P_ν[X_T + Y_T ≤ 2] ≥ 0.4 ε_{1/2} - 2 ε_{1/1} - ε_η ≥ 0.22 ε_{1/2}`. See `corrections/paper.md`,
"Lemma 5.24, a sign and the order of conditioning".
-/

public section

namespace MetricTSP

open Finset TwoOneOne

/-! ### Abstract SR core of Lemma 5.24 -/

/-- Pure SR core of Lemma 5.24 (`probabilistic-app.tex:241–252`): given an SR probability measure
`ν` and disjoint sets `X, Y` with `(X ∪ Y)_T ≥ 1` a.s., `P_ν[(X ∪ Y)_T ≤ 2] ≥ 0.22 ε₁₂`,
`E_ν[X_T], E_ν[Y_T] ∈ [0.995, 1.51]`, and `E_ν[(X ∪ Y)_T] ∈ [2.498, 3.01]`, we have
`P_ν[X_T = 1 ∧ Y_T = 1] ≥ 0.023 ε₁₂`. -/
private lemma lemma_5_24_core {ι : Type} [Fintype ι] [DecidableEq ι]
    {ν : Finset ι → ℝ} (hprob : IsProbMeasure ν) (hSR : IsStronglyRayleigh ν)
    {X Y : Finset ι} (hdisj : Disjoint X Y)
    {ε₁₂ : ℝ} (hε₁₂_pos : 0 < ε₁₂) (hε₁₂ : ε₁₂ ≤ 1 / 1000)
    (hge1 : ∀ T, ν T ≠ 0 → 1 ≤ ((X ∪ Y) ∩ T).card)
    (hle2 : (22 / 100 : ℝ) * ε₁₂ ≤ prob ν (fun T => ((X ∪ Y) ∩ T).card ≤ 2))
    (hEX : (995 / 1000 : ℝ) ≤ expect ν (fun T => ((X ∩ T).card : ℝ)) ∧
      expect ν (fun T => ((X ∩ T).card : ℝ)) ≤ 151 / 100)
    (hEY : (995 / 1000 : ℝ) ≤ expect ν (fun T => ((Y ∩ T).card : ℝ)) ∧
      expect ν (fun T => ((Y ∩ T).card : ℝ)) ≤ 151 / 100)
    (hEXY : (2498 / 1000 : ℝ) ≤ expect ν (fun T => (((X ∪ Y) ∩ T).card : ℝ)) ∧
      expect ν (fun T => (((X ∪ Y) ∩ T).card : ℝ)) ≤ 301 / 100) :
    (23 / 1000 : ℝ) * ε₁₂ ≤
      prob ν (fun T => (X ∩ T).card = 1 ∧ (Y ∩ T).card = 1) := by
  have hcard_add : ∀ T, ((X ∪ Y) ∩ T).card = (X ∩ T).card + (Y ∩ T).card := fun T => by
    rw [union_inter_distrib_right,
      card_union_of_disjoint (hdisj.mono inter_subset_left inter_subset_left)]
  -- Step 1: `P_ν[(X ∪ Y)_T = 2] ≥ 0.2 ε₁₂` by Lemma 2.21 (`bs_prob_eq_three_of_ge_one`) and
  -- log-concavity (`logConcave_prob_eq_two_of_le_two`).
  have hP_eq2 : (2 / 10 : ℝ) * ε₁₂ ≤ prob ν (fun T => ((X ∪ Y) ∩ T).card = 2) := by
    obtain ⟨hBS, hX_k, hX_law⟩ := sr_card_isBernoulliSum hprob hSR (X ∪ Y)
    have hlaw_ge1 : lawProb (rankSeq (projection ν (X ∪ Y))) (1 ≤ ·) = 1 := by
      rw [hX_law (1 ≤ ·)]
      have hcongr : prob ν (fun T => 1 ≤ ((X ∪ Y) ∩ T).card) = prob ν (fun _ => True) :=
        prob_congr fun T hT => by simp [hge1 T hT]
      rw [hcongr, prob_true hprob]
    have hs3 : (1 / 4 : ℝ) ≤ rankSeq (projection ν (X ∪ Y)) 3 :=
      bs_prob_eq_three_of_ge_one hBS hlaw_ge1 hEXY.1 hEXY.2
    have hproj_prob := isProbMeasure_projection hprob (X ∪ Y)
    have hproj_SR := srClosedProjection ι ν (X ∪ Y) hprob hSR
    have hLC := (srRankSeqLogConcave ι (projection ν (X ∪ Y)) hproj_prob hproj_SR).1
    have hcard_ge3 : 3 ≤ Fintype.card ι := by
      by_contra hlt
      push Not at hlt
      have h0 : rankSeq (projection ν (X ∪ Y)) 3 = 0 := by
        rw [hX_k 3]
        have heq : prob ν (fun T => ((X ∪ Y) ∩ T).card = 3) = prob ν (fun _ => False) :=
          prob_congr fun T _ => by
            have hle : ((X ∪ Y) ∩ T).card ≤ Fintype.card ι := card_le_univ _
            simp only [iff_false]; omega
        rw [heq, prob_false]
      linarith only [hs3, h0]
    have hlc2 : rankSeq (projection ν (X ∪ Y)) 1 * rankSeq (projection ν (X ∪ Y)) 3 ≤
        rankSeq (projection ν (X ∪ Y)) 2 ^ 2 := by
      have h := hLC 2 (by omega) (by omega)
      simpa using h
    have hsum12 : (22 / 100 : ℝ) * ε₁₂ ≤
        rankSeq (projection ν (X ∪ Y)) 1 + rankSeq (projection ν (X ∪ Y)) 2 := by
      rw [hX_k 1, hX_k 2]
      have hdisj12 : ∀ T, ¬ (((X ∪ Y) ∩ T).card = 1 ∧ ((X ∪ Y) ∩ T).card = 2) := fun _ h => by omega
      rw [← prob_or_of_disjoint hdisj12]
      refine le_trans hle2 (le_of_eq (prob_congr fun T hT => ?_))
      have h1 := hge1 T hT; omega
    have h2 := logConcave_prob_eq_two_of_le_two
      (hX_k 1 ▸ prob_nonneg hprob _) (hX_k 2 ▸ prob_nonneg hprob _)
      hlc2 hs3 hsum12 hε₁₂_pos hε₁₂
    rwa [hX_k 2] at h2
  have hP_eq2_pos : 0 < prob ν (fun T => ((X ∪ Y) ∩ T).card = 2) := by
    linarith only [hP_eq2, hε₁₂_pos]
  -- Step 2: `P_ν[X_T ≥ 1], P_ν[Y_T ≥ 1] ≥ 0.63` and `P_ν[X_T ≤ 1], P_ν[Y_T ≤ 1] ≥ 0.245`.
  have hP_X_ge1 : (63 / 100 : ℝ) ≤ prob ν (fun T => 1 ≤ (X ∩ T).card) := by
    obtain ⟨hBS, _, hlaw⟩ := sr_card_isBernoulliSum hprob hSR X
    rw [← hlaw (1 ≤ ·)]
    linarith only [bs_prob_ge_one hBS (p₀ := 995 / 1000) (by norm_num) hEX.1, exp_neg_995_le]
  have hP_Y_ge1 : (63 / 100 : ℝ) ≤ prob ν (fun T => 1 ≤ (Y ∩ T).card) := by
    obtain ⟨hBS, _, hlaw⟩ := sr_card_isBernoulliSum hprob hSR Y
    rw [← hlaw (1 ≤ ·)]
    linarith only [bs_prob_ge_one hBS (p₀ := 995 / 1000) (by norm_num) hEY.1, exp_neg_995_le]
  have hP_X_le1 : (245 / 1000 : ℝ) ≤ prob ν (fun T => (X ∩ T).card ≤ 1) := by
    have h := markov_card_le_of_ge hprob X (a := 0) (k := 1) (fun _ _ => Nat.zero_le _) (by omega)
    norm_num at h; linarith only [h, hEX.2]
  have hP_Y_le1 : (245 / 1000 : ℝ) ≤ prob ν (fun T => (Y ∩ T).card ≤ 1) := by
    have h := markov_card_le_of_ge hprob Y (a := 0) (k := 1) (fun _ _ => Nat.zero_le _) (by omega)
    norm_num at h; linarith only [h, hEY.2]
  -- Step 3: Apply Corollary 5.5 (`corollary_5_5_unit` with `k_A = k_B = 0`) to get
  -- `P_ν[X_T = 1 | X_T + Y_T = 2] ≥ 0.119`.
  have hpos_sum2 : 0 < prob ν (fun T => (T ∩ X).card + (T ∩ Y).card = (0 + 1) + (0 + 1)) := by
    convert hP_eq2_pos using 1
    exact prob_congr fun T _ => by rw [inter_comm T X, inter_comm T Y, hcard_add]
  have h55 := (corollary_5_5_unit srNegativelyAssociated srClosedProjection srClosedTruncation
    theorem_2_10 srRankSeqLogConcave hprob hSR hdisj (k_A := 0) (k_B := 0)
    (fun _ _ => Nat.zero_le _) (fun _ _ => Nat.zero_le _)
    hpos_sum2 (ε₁ := 63 / 100) (ε₂ := 245 / 1000) (by norm_num) (by norm_num)
    (by convert hP_X_ge1 using 1; exact prob_congr fun T _ => by rw [inter_comm])
    (by convert hP_Y_ge1 using 1; exact prob_congr fun T _ => by rw [inter_comm])
    (by convert hP_X_le1 using 1; exact prob_congr fun T _ => by rw [inter_comm])
    (by convert hP_Y_le1 using 1; exact prob_congr fun T _ => by rw [inter_comm])).2 (by norm_num)
  have hnum : (119 / 1000 : ℝ) ≤
      max (((63 / 100 : ℝ) * (245 / 1000)) / 2)
        (((63 / 100 : ℝ) * (245 / 1000)) *
          (1 - ((63 / 100 : ℝ) * (245 / 1000)) / (1 - 2 * ((63 / 100 : ℝ) * (245 / 1000))))) :=
    le_trans (by norm_num) (le_max_right _ _)
  have hcond_eq :
      prob (cond ν fun T => (T ∩ X).card + (T ∩ Y).card = (0 + 1) + (0 + 1))
        (fun T => (T ∩ X).card = 0 + 1) =
      prob (cond ν fun T => ((X ∪ Y) ∩ T).card = 2) (fun T => (X ∩ T).card = 1) := by
    rw [prob_cond_eq_div, prob_cond_eq_div]
    congr 1 <;> exact prob_congr fun T _ => by
      rw [inter_comm T X, inter_comm T Y, hcard_add]
  have hcond_ge : (119 / 1000 : ℝ) ≤
      prob (cond ν fun T => ((X ∪ Y) ∩ T).card = 2) (fun T => (X ∩ T).card = 1) := by
    linarith only [h55, hnum, hcond_eq]
  -- Step 4: Multiply `P_ν[X_T = 1 | (X ∪ Y)_T = 2]` by `P_ν[(X ∪ Y)_T = 2]`.
  have hjoint : prob ν (fun T => (X ∩ T).card = 1 ∧ (Y ∩ T).card = 1) =
      prob ν (fun T => ((X ∪ Y) ∩ T).card = 2) *
        prob (cond ν fun T => ((X ∪ Y) ∩ T).card = 2) (fun T => (X ∩ T).card = 1) := by
    rw [← prob_and_eq_mul_cond hP_eq2_pos]
    exact prob_congr fun T _ => by have := hcard_add T; omega
  rw [hjoint]
  have hprod := mul_le_mul hP_eq2 hcond_ge (by norm_num) (prob_nonneg hprob _)
  linarith only [hprod, hε₁₂_pos]

/-! ### Tree-independence parity correction step of Lemma 5.24 -/

/-- Under `ν = cond μ (u, v trees ∧ C_T = 0 ∧ u ∪ v tree)`, if `P_ν[X_T = Y_T = 1] ≥ pXY` and
`P_ν[(e ∩ A)_T = 1], P_ν[(e ∩ B)_T = 1] ≥ pE ≥ 0`, then `P_ν[Is211Happy H A B C u v] ≥ pE * pXY`
by tree independence (`cond_isTreeOn_union_indep`). -/
private lemma lemma_5_24_indep_step {V : Type} [Fintype V] [DecidableEq V]
    {x₀ : Sym2 V → ℝ} {u₀ v₀ : V} {ε_η ε₁₁ : ℝ}
    {H : Hierarchy x₀ u₀ v₀ ε_η} {μ : Finset (Sym2 V) → ℝ}
    {u v : Finset V} {A B C : Finset (Sym2 V)}
    (hμ : IsMaxEntropyDist H.E x₀ μ)
    (hu_cut : u ∈ H.cuts) (hv_cut : v ∈ H.cuts) (hdisj_uv : Disjoint u v)
    (hpart : IsBalancedCutPartition H ε₁₁ u A B C)
    (hpos : 0 < prob μ (fun T => IsTreeOn H.E u T ∧ IsTreeOn H.E v T ∧
      (C ∩ T).card = 0 ∧ IsTreeOn H.E (u ∪ v) T))
    {pXY pE : ℝ} (hpE : 0 ≤ pE)
    (hXY : pXY ≤ prob (cond μ fun T => IsTreeOn H.E u T ∧ IsTreeOn H.E v T ∧
      (C ∩ T).card = 0 ∧ IsTreeOn H.E (u ∪ v) T)
      (fun T => (((A \ H.topBundle u v ∪ B \ H.topBundle u v) ∩ T).card = 1 ∧
        ((cut H.E v \ H.topBundle u v) ∩ T).card = 1)))
    (heA : pE ≤ prob (cond μ fun T => IsTreeOn H.E u T ∧ IsTreeOn H.E v T ∧
      (C ∩ T).card = 0 ∧ IsTreeOn H.E (u ∪ v) T)
      (fun T => ((H.topBundle u v ∩ A) ∩ T).card = 1))
    (heB : pE ≤ prob (cond μ fun T => IsTreeOn H.E u T ∧ IsTreeOn H.E v T ∧
      (C ∩ T).card = 0 ∧ IsTreeOn H.E (u ∪ v) T)
      (fun T => ((H.topBundle u v ∩ B) ∩ T).card = 1)) :
    pE * pXY ≤ prob (cond μ fun T => IsTreeOn H.E u T ∧ IsTreeOn H.E v T ∧
      (C ∩ T).card = 0 ∧ IsTreeOn H.E (u ∪ v) T) (Is211Happy H A B C u v) := by
  classical
  let eB := H.topBundle u v
  let eBA := eB ∩ A
  let eBB := eB ∩ B
  let eBC := eB ∩ C
  let A' := A \ eB
  let B' := B \ eB
  let X := A' ∪ B'
  let Y := cut H.E v \ eB
  let P := fun T => IsTreeOn H.E u T ∧ IsTreeOn H.E v T ∧ (C ∩ T).card = 0 ∧ IsTreeOn H.E (u ∪ v) T
  let ν := cond μ P
  have hE : ∀ e ∈ H.E, ¬ e.IsDiag := fun _ he => H.mem_E_not_isDiag he
  have hTree_ν : IsSpanningTreeDist H.E ν := isSpanningTreeDist_cond hμ.1 hpos
  have heB_inter : cut H.E u ∩ cut H.E v = eB :=
    cut_inter_cut_eq_edgesBetween_of_disjoint H.E hdisj_uv
  have heB_sub_u : eB ⊆ cut H.E u := by rw [← heB_inter]; exact inter_subset_left
  have heB_sub_v : eB ⊆ cut H.E v := by rw [← heB_inter]; exact inter_subset_right
  have heB_sub_Euv_all : eB ⊆ edgesIn H.E (u ∪ v) := by
    rw [edgesIn_union_of_disjoint H.E hdisj_uv]; exact subset_union_right
  have hdisj_A'B' : Disjoint A' B' := hpart.disjoint_AB.mono sdiff_subset sdiff_subset
  have hdisj_eBA_eBB : Disjoint eBA eBB :=
    hpart.disjoint_AB.mono inter_subset_right inter_subset_right
  have hdisj_A'_eBA : Disjoint A' eBA := disjoint_sdiff_self_left.mono_right inter_subset_left
  have hdisj_B'_eBB : Disjoint B' eBB := disjoint_sdiff_self_left.mono_right inter_subset_left
  have hA_eq : A = A' ∪ eBA := by ext e; simp only [A', eBA, mem_union, mem_sdiff, mem_inter]; tauto
  have hB_eq : B = B' ∪ eBB := by ext e; simp only [B', eBB, mem_union, mem_sdiff, mem_inter]; tauto
  have heB_sdiff_C_eq : eB \ C = eBA ∪ eBB := by
    ext e
    simp only [eBA, eBB, mem_sdiff, mem_union, mem_inter]
    constructor
    · rintro ⟨he, heC⟩
      have heu : e ∈ A ∪ B ∪ C := hpart.union_eq ▸ heB_sub_u he
      rcases mem_union.mp heu with hAB | hC
      · rcases mem_union.mp hAB with hA | hB
        · exact Or.inl ⟨he, hA⟩
        · exact Or.inr ⟨he, hB⟩
      · exact absurd hC heC
    · rintro (⟨he, hA⟩ | ⟨he, hB⟩)
      · exact ⟨he, Finset.disjoint_left.mp hpart.disjoint_AC hA⟩
      · exact ⟨he, Finset.disjoint_left.mp hpart.disjoint_BC hB⟩
  have hcut_u_disj_Euv : Disjoint (cut H.E u) (edgesIn H.E u ∪ edgesIn H.E v) :=
    Finset.disjoint_union_right.mpr
      ⟨disjoint_cut_edgesIn_self H.E u, disjoint_cut_edgesIn_of_disjoint H.E hdisj_uv⟩
  have hcut_v_disj_Euv : Disjoint (cut H.E v) (edgesIn H.E u ∪ edgesIn H.E v) :=
    Finset.disjoint_union_right.mpr
      ⟨disjoint_cut_edgesIn_of_disjoint H.E hdisj_uv.symm, disjoint_cut_edgesIn_self H.E v⟩
  have hA'_sub_E2 : A' ⊆ H.E \ edgesIn H.E (u ∪ v) := by
    refine subset_sdiff.mpr ⟨sdiff_subset.trans (hpart.A_subset.trans (cut_subset H.E u)), ?_⟩
    rw [edgesIn_union_of_disjoint H.E hdisj_uv]
    exact Finset.disjoint_union_right.mpr
      ⟨hcut_u_disj_Euv.mono_left (sdiff_subset.trans hpart.A_subset), disjoint_sdiff_self_left⟩
  have hB'_sub_E2 : B' ⊆ H.E \ edgesIn H.E (u ∪ v) := by
    refine subset_sdiff.mpr ⟨sdiff_subset.trans (hpart.B_subset.trans (cut_subset H.E u)), ?_⟩
    rw [edgesIn_union_of_disjoint H.E hdisj_uv]
    exact Finset.disjoint_union_right.mpr
      ⟨hcut_u_disj_Euv.mono_left (sdiff_subset.trans hpart.B_subset), disjoint_sdiff_self_left⟩
  have hY_sub_E2 : Y ⊆ H.E \ edgesIn H.E (u ∪ v) := by
    refine subset_sdiff.mpr ⟨sdiff_subset.trans (cut_subset H.E v), ?_⟩
    rw [edgesIn_union_of_disjoint H.E hdisj_uv]
    exact Finset.disjoint_union_right.mpr
      ⟨hcut_v_disj_Euv.mono_left sdiff_subset, disjoint_sdiff_self_left⟩
  let E₁ : Finset (Sym2 V) → Prop := fun T =>
    (A' ∩ T).card = 1 ∧ (B' ∩ T).card = 0 ∧ (Y ∩ T).card = 1
  let E₂ : Finset (Sym2 V) → Prop := fun T =>
    (A' ∩ T).card = 0 ∧ (B' ∩ T).card = 1 ∧ (Y ∩ T).card = 1
  let F_B : Finset (Sym2 V) → Prop := fun T => (eBB ∩ T).card = 1
  let F_A : Finset (Sym2 V) → Prop := fun T => (eBA ∩ T).card = 1
  have hdep_sub : ∀ (D M : Finset (Sym2 V)) (T : Finset (Sym2 V)), D ⊆ M → D ∩ (T ∩ M) = D ∩ T := by
    intro D M T hDM
    rw [← inter_assoc, inter_comm D T, inter_assoc, inter_eq_left.mpr hDM, inter_comm]
  have hindep1 : prob ν (fun T => F_B T ∧ E₁ T) = prob ν F_B * prob ν E₁ :=
    cond_isTreeOn_union_indep hE hμ (H.nonempty u hu_cut) hpos
      (fun T => by simp only [F_B, hdep_sub eBB _ T (inter_subset_left.trans heB_sub_Euv_all)])
      (fun T => by simp only [E₁, hdep_sub A' _ T hA'_sub_E2, hdep_sub B' _ T hB'_sub_E2, hdep_sub Y _ T hY_sub_E2])
  have hindep2 : prob ν (fun T => F_A T ∧ E₂ T) = prob ν F_A * prob ν E₂ :=
    cond_isTreeOn_union_indep hE hμ (H.nonempty u hu_cut) hpos
      (fun T => by simp only [F_A, hdep_sub eBA _ T (inter_subset_left.trans heB_sub_Euv_all)])
      (fun T => by simp only [E₂, hdep_sub A' _ T hA'_sub_E2, hdep_sub B' _ T hB'_sub_E2, hdep_sub Y _ T hY_sub_E2])
  have hsum_E12 : prob ν E₁ + prob ν E₂ = prob ν (fun T => (X ∩ T).card = 1 ∧ (Y ∩ T).card = 1) := by
    rw [← prob_or_of_disjoint (fun _ h => by omega : ∀ T, ¬ (E₁ T ∧ E₂ T))]
    refine prob_congr fun T _ => ?_
    have hXcard : (X ∩ T).card = (A' ∩ T).card + (B' ∩ T).card := by
      rw [union_inter_distrib_right,
        card_union_of_disjoint (hdisj_A'B'.mono inter_subset_left inter_subset_left)]
    simp only [E₁, E₂]; omega
  have hν_supp : ∀ T, ν T ≠ 0 → P T := fun T hT => by
    by_contra h; exact hT (by simp [ν, cond, h])
  have hν_happy : prob ν (fun T => F_B T ∧ E₁ T) + prob ν (fun T => F_A T ∧ E₂ T) ≤
      prob ν (Is211Happy H A B C u v) := by
    rw [← prob_or_of_disjoint (fun _ h => by have := h.1.2.1; have := h.2.2.1; omega)]
    have hcongr : prob ν (fun T => (F_B T ∧ E₁ T) ∨ (F_A T ∧ E₂ T)) =
        prob ν (fun T => ((F_B T ∧ E₁ T) ∨ (F_A T ∧ E₂ T)) ∧ P T ∧ IsSpanningTree H.E T) :=
      prob_congr fun T hT => by simp [hν_supp T hT, hTree_ν.2 T hT]
    rw [hcongr]
    refine prob_mono hTree_ν.1 fun T ⟨hdisj_ev, ⟨huT, hvT, hC0, huvT⟩, hsp⟩ => ?_
    have heB1 : (eB ∩ T).card = 1 :=
      (bundle_card_le_one_and_isTreeOn_union_iff hE hsp (H.nonempty u hu_cut)
        (H.nonempty v hv_cut) hdisj_uv huT hvT).2.mp huvT
    have heBC0 : (eBC ∩ T).card = 0 :=
      Nat.eq_zero_of_le_zero (hC0 ▸ card_le_card (inter_subset_inter_right inter_subset_right))
    have heB_sum : (eBA ∩ T).card + (eBB ∩ T).card = 1 := by
      have h1 : ((eB \ C) ∩ T).card = (eBA ∩ T).card + (eBB ∩ T).card := by
        rw [heB_sdiff_C_eq, union_inter_distrib_right,
          card_union_of_disjoint (hdisj_eBA_eBB.mono inter_subset_left inter_subset_left)]
      have hcov : (eB \ C) ∪ eBC = eB := by ext e; simp only [eBC, mem_union, mem_sdiff, mem_inter]; tauto
      have h2 : (eB ∩ T).card = ((eB \ C) ∩ T).card + (eBC ∩ T).card := by
        conv_lhs => rw [← hcov]
        rw [union_inter_distrib_right,
          card_union_of_disjoint ((disjoint_sdiff_self_left.mono_right inter_subset_right).mono
            inter_subset_left inter_subset_left)]
      omega
    have hA_card : (A ∩ T).card = (A' ∩ T).card + (eBA ∩ T).card := by
      conv_lhs => rw [hA_eq]
      rw [union_inter_distrib_right,
        card_union_of_disjoint (hdisj_A'_eBA.mono inter_subset_left inter_subset_left)]
    have hB_card : (B ∩ T).card = (B' ∩ T).card + (eBB ∩ T).card := by
      conv_lhs => rw [hB_eq]
      rw [union_inter_distrib_right,
        card_union_of_disjoint (hdisj_B'_eBB.mono inter_subset_left inter_subset_left)]
    have hv_card : (cut H.E v ∩ T).card = (Y ∩ T).card + (eB ∩ T).card := by
      conv_lhs => rw [← sdiff_union_of_subset heB_sub_v]
      rw [union_inter_distrib_right,
        card_union_of_disjoint (disjoint_sdiff_self_left.mono inter_subset_left inter_subset_left)]
    rcases hdisj_ev with ⟨hFB, hA'1, hB'0, hY1⟩ | ⟨hFA, hA'0, hB'1, hY1⟩
    · exact ⟨by omega, by omega, hC0, by omega, huT, hvT⟩
    · exact ⟨by omega, by omega, hC0, by omega, huT, hvT⟩
  have h1 := mul_le_mul_of_nonneg_right heB (prob_nonneg hTree_ν.1 E₁)
  have h2 := mul_le_mul_of_nonneg_right heA (prob_nonneg hTree_ν.1 E₂)
  have h3 : pE * (prob ν E₁ + prob ν E₂) ≤ prob ν (Is211Happy H A B C u v) := by
    linarith only [hν_happy, hindep1, hindep2, h1, h2]
  rw [hsum_E12] at h3
  have h4 := mul_le_mul_of_nonneg_left hXY hpE
  linarith only [h3, h4]

/-! ### Balanced-partition and degree-partition forms of Lemma 5.24 -/

/-- Balanced-partition form of **Lemma 5.24** (`lem:eABpositive211`): for a (2-2) good half top
edge bundle `e = (u, v)` in a degree cut `S`, a balanced cut partition `(A, B, C)` of `δ(u)`,
`0 < ε_{1/2} ≤ 0.001`, `12 ε_{1/1} ≤ ε_{1/2}`, `ε_η ≤ ε_{1/2}^2`, and
`x(e ∩ A), x(e ∩ B) ≥ ε_{1/2}`, we have `prob211Happy H μ A B C u v ≥ 0.02 ε_{1/2}^2`. See
`corrections/paper.md`, "Lemma 5.24, a sign and the order of conditioning". -/
theorem lemma_5_24_of_balanced {V : Type} [Fintype V] [DecidableEq V]
    {x₀ : Sym2 V → ℝ} {u₀ v₀ : V} {ε_η ε₁₁ ε₁₂ : ℝ}
    {H : Hierarchy x₀ u₀ v₀ ε_η} {μ : Finset (Sym2 V) → ℝ}
    {S u v : Finset V} {A B C : Finset (Sym2 V)}
    (hx₀ : IsHeldKarpFeasible x₀)
    (hμ : IsMaxEntropyDist H.E x₀ μ)
    (hε₁₂_pos : 0 < ε₁₂) (hε₁₂ : ε₁₂ ≤ 1 / 1000)
    (hε₁₁_nn : 0 ≤ ε₁₁) (hε₁₁ : 12 * ε₁₁ ≤ ε₁₂)
    (hε_η_nn : 0 ≤ ε_η) (hε_η : ε_η ≤ ε₁₂ ^ 2)
    (hS : H.IsDegreeCut S)
    (hu : u ∈ H.children S) (hv : v ∈ H.children S) (huv : u ≠ v)
    (hhalf : IsHalfEdge H ε₁₂ u v)
    (hgood : IsGoodTopBundle H μ ε₁₂ u v)
    (hpart : IsBalancedCutPartition H ε₁₁ u A B C)
    (heA : ε₁₂ ≤ H.bundleWeight (H.topBundle u v ∩ A))
    (heB : ε₁₂ ≤ H.bundleWeight (H.topBundle u v ∩ B)) :
    (2 / 100 : ℝ) * ε₁₂ ^ 2 ≤ prob211Happy H μ A B C u v := by
  classical
  have hu_cut : u ∈ H.cuts := H.children_subset_cuts S hu
  have hv_cut : v ∈ H.cuts := H.children_subset_cuts S hv
  have hdisj_uv : Disjoint u v := H.children_pairwiseDisjoint S hu hv huv
  have hE : ∀ e ∈ H.E, ¬ e.IsDiag := fun _ he => H.mem_E_not_isDiag he
  have hSR : IsStronglyRayleigh μ := maxEntropyIsSR V H.E x₀ μ hE hμ
  have hη_lt1 : ε_η < 1 := by nlinarith only [hε₁₂_pos, hε₁₂, hε_η]
  have hη_lt_div100 : ε_η < ε₁₂ / 100 := by nlinarith only [hε₁₂_pos, hε₁₂, hε_η]
  -- Structural edge sets.
  let eB := H.topBundle u v
  let eBA := eB ∩ A
  let eBB := eB ∩ B
  let eBC := eB ∩ C
  let A' := A \ eB
  let B' := B \ eB
  let X := A' ∪ B'
  let Y := cut H.E v \ eB
  have heB_inter : cut H.E u ∩ cut H.E v = eB :=
    cut_inter_cut_eq_edgesBetween_of_disjoint H.E hdisj_uv
  have heB_sub_u : eB ⊆ cut H.E u := by rw [← heB_inter]; exact inter_subset_left
  have heB_sub_v : eB ⊆ cut H.E v := by rw [← heB_inter]; exact inter_subset_right
  have heB_sub_E : eB ⊆ H.E := heB_sub_u.trans (cut_subset H.E u)
  have hA_sub_E : A ⊆ H.E := hpart.A_subset.trans (cut_subset H.E u)
  have hB_sub_E : B ⊆ H.E := hpart.B_subset.trans (cut_subset H.E u)
  have hC_sub_E : C ⊆ H.E := hpart.C_subset.trans (cut_subset H.E u)
  have hY_sub_E : Y ⊆ H.E := sdiff_subset.trans (cut_subset H.E v)
  have hX_sub_u_sdiff : X ⊆ cut H.E u \ eB := by
    refine union_subset ?_ ?_
    · exact sdiff_subset_sdiff hpart.A_subset subset_rfl
    · exact sdiff_subset_sdiff hpart.B_subset subset_rfl
  have hX_sub_E : X ⊆ H.E := hX_sub_u_sdiff.trans (sdiff_subset.trans (cut_subset H.E u))
  have hdisj_A'B' : Disjoint A' B' := hpart.disjoint_AB.mono sdiff_subset sdiff_subset
  have hdisj_XY : Disjoint X Y := by
    rw [Finset.disjoint_left]
    intro e heX heY
    have heu : e ∈ cut H.E u := (mem_sdiff.mp (hX_sub_u_sdiff heX)).1
    have hene : e ∉ eB := (mem_sdiff.mp (hX_sub_u_sdiff heX)).2
    have hev : e ∈ cut H.E v := (mem_sdiff.mp heY).1
    exact hene (heB_inter ▸ mem_inter.mpr ⟨heu, hev⟩)
  have hdisj_CX : Disjoint C X :=
    Finset.disjoint_union_right.mpr
      ⟨hpart.disjoint_AC.symm.mono_right sdiff_subset, hpart.disjoint_BC.symm.mono_right sdiff_subset⟩
  have hdisj_CY : Disjoint C Y := by
    rw [Finset.disjoint_left]
    intro e heC heY
    exact (mem_sdiff.mp heY).2 (heB_inter ▸ mem_inter.mpr ⟨hpart.C_subset heC, (mem_sdiff.mp heY).1⟩)
  have hdisj_C_XY : Disjoint C (X ∪ Y) := Finset.disjoint_union_right.mpr ⟨hdisj_CX, hdisj_CY⟩
  have hdisj_eBA_eBB : Disjoint eBA eBB :=
    hpart.disjoint_AB.mono inter_subset_right inter_subset_right
  have hdisj_C_eBA : Disjoint C eBA := hpart.disjoint_AC.symm.mono_right inter_subset_right
  have hdisj_C_eBB : Disjoint C eBB := hpart.disjoint_BC.symm.mono_right inter_subset_right
  have heB_sdiff_C_eq : eB \ C = eBA ∪ eBB := by
    ext e
    simp only [eBA, eBB, mem_sdiff, mem_union, mem_inter]
    constructor
    · rintro ⟨he, heC⟩
      have heu : e ∈ A ∪ B ∪ C := hpart.union_eq ▸ heB_sub_u he
      rcases mem_union.mp heu with hAB | hC
      · rcases mem_union.mp hAB with hA | hB
        · exact Or.inl ⟨he, hA⟩
        · exact Or.inr ⟨he, hB⟩
      · exact absurd hC heC
    · rintro (⟨he, hA⟩ | ⟨he, hB⟩)
      · exact ⟨he, Finset.disjoint_left.mp hpart.disjoint_AC hA⟩
      · exact ⟨he, Finset.disjoint_left.mp hpart.disjoint_BC hB⟩
  have hA_eq : A = A' ∪ eBA := by
    ext e; simp only [A', eBA, mem_union, mem_sdiff, mem_inter]; tauto
  have hB_eq : B = B' ∪ eBB := by
    ext e; simp only [B', eBB, mem_union, mem_sdiff, mem_inter]; tauto
  have hdisj_A'_eBA : Disjoint A' eBA := disjoint_sdiff_self_left.mono_right inter_subset_left
  have hdisj_B'_eBB : Disjoint B' eBB := disjoint_sdiff_self_left.mono_right inter_subset_left
  have hcut_u_disj_Euv : Disjoint (cut H.E u) (edgesIn H.E u ∪ edgesIn H.E v) :=
    Finset.disjoint_union_right.mpr
      ⟨disjoint_cut_edgesIn_self H.E u, disjoint_cut_edgesIn_of_disjoint H.E hdisj_uv⟩
  have hcut_v_disj_Euv : Disjoint (cut H.E v) (edgesIn H.E u ∪ edgesIn H.E v) :=
    Finset.disjoint_union_right.mpr
      ⟨disjoint_cut_edgesIn_of_disjoint H.E hdisj_uv.symm, disjoint_cut_edgesIn_self H.E v⟩
  have hXY_disj_Euv_all : Disjoint (X ∪ Y) (edgesIn H.E (u ∪ v)) := by
    rw [edgesIn_union_of_disjoint H.E hdisj_uv]
    refine Finset.disjoint_union_right.mpr ⟨?_, ?_⟩
    · exact Finset.disjoint_union_left.mpr
        ⟨hcut_u_disj_Euv.mono_left (hX_sub_u_sdiff.trans sdiff_subset),
         hcut_v_disj_Euv.mono_left sdiff_subset⟩
    · exact Finset.disjoint_union_left.mpr
        ⟨disjoint_sdiff_self_left.mono_left hX_sub_u_sdiff, disjoint_sdiff_self_left⟩
  have hX_disj_Euv_all : Disjoint X (edgesIn H.E (u ∪ v)) :=
    hXY_disj_Euv_all.mono_left subset_union_left
  have hY_disj_Euv_all : Disjoint Y (edgesIn H.E (u ∪ v)) :=
    hXY_disj_Euv_all.mono_left subset_union_right
  have heB_sub_Euv_all : eB ⊆ edgesIn H.E (u ∪ v) := by
    rw [edgesIn_union_of_disjoint H.E hdisj_uv]; exact subset_union_right
  -- Weight bounds on `δ(u)`, `δ(v)`, `eB`, `C`, `X`, `Y`.
  have hcut_u_ge : 2 ≤ ∑ e ∈ cut H.E u, x₀ e := H.two_le_cut_of_isHeldKarpFeasible hx₀ hu_cut
  have hcut_u_le : ∑ e ∈ cut H.E u, x₀ e ≤ 2 + ε_η := H.nearMinCut u hu_cut
  have hcut_v_ge : 2 ≤ ∑ e ∈ cut H.E v, x₀ e := H.two_le_cut_of_isHeldKarpFeasible hx₀ hv_cut
  have hcut_v_le : ∑ e ∈ cut H.E v, x₀ e ≤ 2 + ε_η := H.nearMinCut v hv_cut
  have hxe_lo : 1 / 2 - ε₁₂ ≤ ∑ e ∈ eB, x₀ e := by
    have h := (abs_le.mp hhalf).1; change 1 / 2 - ε₁₂ ≤ H.bundleWeight eB; linarith
  have hxe_hi : ∑ e ∈ eB, x₀ e ≤ 1 / 2 + ε₁₂ := by
    have h := (abs_le.mp hhalf).2; change H.bundleWeight eB ≤ 1 / 2 + ε₁₂; linarith
  have hC_le : ∑ e ∈ C, x₀ e ≤ 2 * ε₁₁ + ε_η := hpart.weight_C_le hu_cut
  have hC_nn : 0 ≤ ∑ e ∈ C, x₀ e := sum_nonneg fun e _ => hx₀.2.2.1 e
  have hCsdiff_nn : 0 ≤ ∑ e ∈ C \ eB, x₀ e := sum_nonneg fun e _ => hx₀.2.2.1 e
  have hX_w : (∑ e ∈ X, x₀ e) + (∑ e ∈ C \ eB, x₀ e) + (∑ e ∈ eB, x₀ e) = ∑ e ∈ cut H.E u, x₀ e := by
    have h1 : X ∪ (C \ eB) = cut H.E u \ eB := by
      ext e
      simp only [X, A', B', mem_union, mem_sdiff]
      constructor
      · rintro ((⟨hA, hne⟩ | ⟨hB, hne⟩) | ⟨hC, hne⟩)
        · exact ⟨hpart.A_subset hA, hne⟩
        · exact ⟨hpart.B_subset hB, hne⟩
        · exact ⟨hpart.C_subset hC, hne⟩
      · rintro ⟨heu, hne⟩
        have hmem : e ∈ A ∪ B ∪ C := hpart.union_eq ▸ heu
        rcases mem_union.mp hmem with hAB | hC
        · rcases mem_union.mp hAB with hA | hB
          · exact Or.inl (Or.inl ⟨hA, hne⟩)
          · exact Or.inl (Or.inr ⟨hB, hne⟩)
        · exact Or.inr ⟨hC, hne⟩
    have h2 : (cut H.E u \ eB) ∪ eB = cut H.E u := sdiff_union_of_subset heB_sub_u
    rw [← sum_union (hdisj_CX.symm.mono_right sdiff_subset), h1,
      ← sum_union disjoint_sdiff_self_left, h2]
  have hY_w : (∑ e ∈ Y, x₀ e) + (∑ e ∈ eB, x₀ e) = ∑ e ∈ cut H.E v, x₀ e := by
    rw [← sum_union disjoint_sdiff_self_left, sdiff_union_of_subset heB_sub_v]
  have hC_split_w : (∑ e ∈ C \ eB, x₀ e) + (∑ e ∈ eBC, x₀ e) = ∑ e ∈ C, x₀ e := by
    have h1 : (C \ eB) ∪ eBC = C := by
      ext e; simp only [eBC, mem_union, mem_sdiff, mem_inter]; tauto
    have h2 : Disjoint (C \ eB) eBC := disjoint_sdiff_self_left.mono_right inter_subset_left
    rw [← sum_union h2, h1]
  have heB_split_w : (∑ e ∈ eB \ C, x₀ e) + (∑ e ∈ eBC, x₀ e) = ∑ e ∈ eB, x₀ e := by
    have h1 : (eB \ C) ∪ eBC = eB := by
      ext e; simp only [eBC, mem_union, mem_sdiff, mem_inter]; tauto
    have h2 : Disjoint (eB \ C) eBC := disjoint_sdiff_self_left.mono_right inter_subset_right
    rw [← sum_union h2, h1]
  have heBC_nn : 0 ≤ ∑ e ∈ eBC, x₀ e := sum_nonneg fun e _ => hx₀.2.2.1 e
  have hCsdiff_le : ∑ e ∈ C \ eB, x₀ e ≤ 2 * ε₁₁ + ε_η := by linarith only [hC_split_w, hC_le, heBC_nn]
  -- Step 1: Condition on `u, v` trees (`μ₁`).
  let P1 : Finset (Sym2 V) → Prop := fun T => IsTreeOn H.E u T ∧ IsTreeOn H.E v T
  let μ₁ := cond μ P1
  have hcond1 := sr_cond_two_trees H hx₀ hμ.1 hμ.2.1 hSR hu_cut hv_cut hdisj_uv hη_lt1
  have hP1_ge : 1 - ε_η ≤ prob μ P1 := hcond1.1
  have hP1_pos : 0 < prob μ P1 := by linarith only [hP1_ge, hη_lt1]
  have hTree1 : IsSpanningTreeDist H.E μ₁ := hcond1.2.1
  have hSR1 : IsStronglyRayleigh μ₁ := hcond1.2.2.1
  have hShift1 := hcond1.2.2.2
  have hExp1_of : ∀ F : Finset (Sym2 V), F ⊆ H.E → Disjoint F (edgesIn H.E u ∪ edgesIn H.E v) →
      (∑ e ∈ F, x₀ e) - ε_η ≤ expect μ₁ (fun T => ((F ∩ T).card : ℝ)) ∧
        expect μ₁ (fun T => ((F ∩ T).card : ℝ)) ≤ ∑ e ∈ F, x₀ e := by
    intro F hFE hFdisj
    have h := hShift1 F hFdisj
    rwa [expect_card_inter_of_hasMarginals hμ.2.1 hFE] at h
  -- Lemma 5.15 gives `P_{μ₁}[(X ∪ Y)_T ≤ 2] ≥ 0.4 ε₁₂`.
  have h515 := (lemma_5_15 hx₀ hμ hS hu hv huv hhalf hgood hε₁₂ hη_lt_div100).1
  have hP1_XY_le2 : (4 / 10 : ℝ) * ε₁₂ ≤ prob μ₁ (fun T => ((X ∪ Y) ∩ T).card ≤ 2) := by
    refine le_trans h515 (prob_mono hTree1.1 fun T hT => ?_)
    have hT' : ((cut H.E u \ eB) ∩ T).card + (Y ∩ T).card ≤ 2 := hT
    have hcard_add : ((X ∪ Y) ∩ T).card = (X ∩ T).card + (Y ∩ T).card := by
      rw [union_inter_distrib_right,
        card_union_of_disjoint (hdisj_XY.mono inter_subset_left inter_subset_left)]
    have hXle : (X ∩ T).card ≤ ((cut H.E u \ eB) ∩ T).card :=
      card_le_card (inter_subset_inter_right hX_sub_u_sdiff)
    omega
  -- Step 2: Condition on `C_T = 0` (`μ₂`).
  let P2 : Finset (Sym2 V) → Prop := fun T => (C ∩ T).card = 0
  let μ₂ := cond μ₁ P2
  have hExp1_C : expect μ₁ (fun T => ((C ∩ T).card : ℝ)) ≤ ∑ e ∈ C, x₀ e :=
    (hExp1_of C hC_sub_E (hcut_u_disj_Euv.mono_left hpart.C_subset)).2
  have hP1_C_ge1 : prob μ₁ (fun T => 1 ≤ (C ∩ T).card) ≤ 2 * ε₁₁ + ε_η := by
    have hmark := markov_card_le_of_ge hTree1.1 C (a := 0) (k := 0) (fun _ _ => Nat.zero_le _) le_rfl
    have hcomp := prob_add_prob_not hTree1.1 (fun T => (C ∩ T).card ≤ 0)
    have hnot : prob μ₁ (fun T => ¬ (C ∩ T).card ≤ 0) = prob μ₁ (fun T => 1 ≤ (C ∩ T).card) :=
      prob_congr fun T _ => by omega
    simp only [Nat.cast_zero, sub_zero, zero_add, Nat.sub_zero, Nat.cast_one, div_one] at hmark
    linarith only [hmark, hcomp, hnot, hExp1_C, hC_le]
  have hP2_ge : 1 - (2 * ε₁₁ + ε_η) ≤ prob μ₁ P2 := by
    have hcomp := prob_add_prob_not hTree1.1 P2
    have hnot : prob μ₁ (fun T => ¬ P2 T) = prob μ₁ (fun T => 1 ≤ (C ∩ T).card) :=
      prob_congr fun T _ => by simp only [P2]; omega
    linarith only [hcomp, hnot, hP1_C_ge1]
  have hP2_pos : 0 < prob μ₁ P2 := by nlinarith only [hP2_ge, hε₁₁, hε_η, hε₁₂, hε₁₂_pos]
  have ⟨hTree2, hSR2⟩ := sr_cond_card_zero_spanningTree hTree1 hSR1 C hP2_pos
  have hShift2 : ∀ F : Finset (Sym2 V), Disjoint C F →
      expect μ₁ (fun T => ((F ∩ T).card : ℝ)) ≤ expect μ₂ (fun T => ((F ∩ T).card : ℝ)) ∧
        expect μ₂ (fun T => ((F ∩ T).card : ℝ)) ≤
          expect μ₁ (fun T => ((F ∩ T).card : ℝ)) + expect μ₁ (fun T => ((C ∩ T).card : ℝ)) :=
    fun F hdisj => cond_card_zero_expect_bounds hE hTree1 hSR1 hdisj hP2_pos
  -- `P_{μ₂}[(X ∪ Y)_T ≤ 2] ≥ 0.22 ε₁₂`.
  have hP2_XY_le2 : (22 / 100 : ℝ) * ε₁₂ ≤ prob μ₂ (fun T => ((X ∪ Y) ∩ T).card ≤ 2) := by
    have hle1 : prob μ₁ P2 ≤ 1 := prob_le_one hTree1.1 P2
    have hnum : prob μ₁ (fun T => ((X ∪ Y) ∩ T).card ≤ 2) - prob μ₁ (fun T => ¬ P2 T) ≤
        prob μ₁ (fun T => ((X ∪ Y) ∩ T).card ≤ 2 ∧ P2 T) :=
      prob_card_le_sub_prob_not hTree1.1 _ P2
    have hnot : prob μ₁ (fun T => ¬ P2 T) = prob μ₁ (fun T => 1 ≤ (C ∩ T).card) :=
      prob_congr fun T _ => by simp only [P2]; omega
    have hdiv : prob μ₁ (fun T => ((X ∪ Y) ∩ T).card ≤ 2 ∧ P2 T) ≤
        prob μ₂ (fun T => ((X ∪ Y) ∩ T).card ≤ 2) := by
      conv_rhs => rw [prob_cond_eq_div]
      rw [le_div_iff₀ hP2_pos]
      have hnn := prob_nonneg hTree1.1 (fun T => ((X ∪ Y) ∩ T).card ≤ 2 ∧ P2 T)
      nlinarith only [hle1, hnn]
    nlinarith only [hdiv, hnum, hnot, hP1_XY_le2, hP1_C_ge1, hε₁₁, hε_η, hε₁₂, hε₁₂_pos]
  -- Support facts for `μ₂`.
  have hμ₂_supp : ∀ T, μ₂ T ≠ 0 → IsTreeOn H.E u T ∧ IsTreeOn H.E v T ∧ (C ∩ T).card = 0 := by
    intro T hT
    have h2 : P2 T ∧ μ₁ T ≠ 0 := by
      by_contra h
      apply hT
      simp only [μ₂, cond]
      by_cases hP : P2 T
      · have h0 : μ₁ T = 0 := by tauto
        simp [hP, h0]
      · simp [hP]
    have h1 : P1 T := by
      by_contra h; exact h2.2 (by simp [μ₁, cond, h])
    exact ⟨h1.1, h1.2, h2.1⟩
  -- Step 3: Condition on `IsTreeOn H.E (u ∪ v)` (`ν`).
  let P3 : Finset (Sym2 V) → Prop := fun T => IsTreeOn H.E (u ∪ v) T
  let ν := cond μ₂ P3
  have heB_eq_sdiff_on_μ₂ : ∀ T, μ₂ T ≠ 0 → (eB ∩ T).card = ((eB \ C) ∩ T).card := by
    intro T hT
    have hC0 : (C ∩ T).card = 0 := (hμ₂_supp T hT).2.2
    have h1 : (eBC ∩ T).card = 0 :=
      Nat.eq_zero_of_le_zero (hC0 ▸ card_le_card (inter_subset_inter_right inter_subset_right))
    have hcov : (eB \ C) ∪ eBC = eB := by ext e; simp only [eBC, mem_union, mem_sdiff, mem_inter]; tauto
    have hdisj : Disjoint (eB \ C) eBC := disjoint_sdiff_self_left.mono_right inter_subset_right
    conv_lhs => rw [← hcov]
    rw [union_inter_distrib_right,
      card_union_of_disjoint (hdisj.mono inter_subset_left inter_subset_left), h1, add_zero]
  have hP3_eq_exp : prob μ₂ P3 = expect μ₂ (fun T => ((eB ∩ T).card : ℝ)) := by
    rw [prob_eq_expect_indicator]
    simp only [expect]
    refine sum_congr rfl fun T _ => ?_
    by_cases hT : μ₂ T = 0
    · simp [hT]
    · have ⟨huT, hvT, _⟩ := hμ₂_supp T hT
      have ⟨hle, hiff⟩ := bundle_card_le_one_and_isTreeOn_union_iff hE (hTree2.2 T hT)
        (H.nonempty u hu_cut) (H.nonempty v hv_cut) hdisj_uv huT hvT
      have hle' : (eB ∩ T).card ≤ 1 := hle
      have hiff' : IsTreeOn H.E (u ∪ v) T ↔ (eB ∩ T).card = 1 := hiff
      simp only [P3, hiff']
      by_cases h1 : (eB ∩ T).card = 1
      · simp [h1]
      · have h0 : (eB ∩ T).card = 0 := by omega
        simp [h0]
  have hExp2_eB_eq : expect μ₂ (fun T => ((eB ∩ T).card : ℝ)) =
      expect μ₂ (fun T => (((eB \ C) ∩ T).card : ℝ)) := by
    simp only [expect]
    refine sum_congr rfl fun T _ => ?_
    by_cases hT : μ₂ T = 0
    · simp [hT]
    · rw [heB_eq_sdiff_on_μ₂ T hT]
  have hExp1_eBsC := hExp1_of (eB \ C) (sdiff_subset.trans heB_sub_E)
    (hcut_u_disj_Euv.mono_left (sdiff_subset.trans heB_sub_u))
  have hExp2_eBsC := hShift2 (eB \ C) disjoint_sdiff_self_right
  have hP3_ge : 1 / 2 - ε₁₂ - 2 * ε₁₁ - 2 * ε_η ≤ prob μ₂ P3 := by
    linarith only [hP3_eq_exp, hExp2_eB_eq, hExp2_eBsC.1, hExp1_eBsC.1, hxe_lo, heB_split_w,
      hC_split_w, hC_le, hCsdiff_nn]
  have hP3_le : prob μ₂ P3 ≤ 1 / 2 + ε₁₂ + 2 * ε₁₁ + ε_η := by
    linarith only [hP3_eq_exp, hExp2_eB_eq, hExp2_eBsC.2, hExp1_eBsC.2, hExp1_C, hxe_hi,
      heB_split_w, hC_le, heBC_nn]
  have hP3_pos : 0 < prob μ₂ P3 := by nlinarith only [hP3_ge, hε₁₂_pos, hε₁₂, hε₁₁, hε_η]
  have ⟨hTree_ν, hSR_ν⟩ := sr_cond_isTreeOn hE hTree2 hSR2
    ((H.nonempty u hu_cut).mono subset_union_left) hP3_pos
  have hShift3 : ∀ F : Finset (Sym2 V), Disjoint F (edgesIn H.E (u ∪ v)) →
      expect μ₂ (fun T => ((F ∩ T).card : ℝ)) - (1 - expect μ₂ (fun T => ((eB ∩ T).card : ℝ))) ≤
        expect ν (fun T => ((F ∩ T).card : ℝ)) ∧
      expect ν (fun T => ((F ∩ T).card : ℝ)) ≤ expect μ₂ (fun T => ((F ∩ T).card : ℝ)) :=
    fun F hF => cond_isTreeOn_union_expect_bounds hE hTree2 hSR2 (H.nonempty u hu_cut)
      (H.nonempty v hv_cut) hdisj_uv (fun T hT => ⟨(hμ₂_supp T hT).1, (hμ₂_supp T hT).2.1⟩)
      hP3_pos hF
  -- `P_ν[(X ∪ Y)_T ≤ 2] ≥ 0.22 ε₁₂` by negative association (`prob_card_le_cond_isTreeOn_union_ge`).
  have hν_XY_le2 : (22 / 100 : ℝ) * ε₁₂ ≤ prob ν (fun T => ((X ∪ Y) ∩ T).card ≤ 2) := by
    have hdisj_XY_eB : Disjoint (X ∪ Y) eB :=
      hXY_disj_Euv_all.mono_right heB_sub_Euv_all
    exact le_trans hP2_XY_le2 (prob_card_le_cond_isTreeOn_union_ge hE hTree2 hSR2
      (H.nonempty u hu_cut) (H.nonempty v hv_cut) hdisj_uv
      (fun T hT => ⟨(hμ₂_supp T hT).1, (hμ₂_supp T hT).2.1⟩) hP3_pos hdisj_XY_eB 2)
  -- `1 ≤ ((X ∪ Y) ∩ T).card` on `supp(ν)`.
  have hν_supp : ∀ T, ν T ≠ 0 →
      IsTreeOn H.E u T ∧ IsTreeOn H.E v T ∧ (C ∩ T).card = 0 ∧ IsTreeOn H.E (u ∪ v) T := by
    intro T hT
    have h3 : P3 T ∧ μ₂ T ≠ 0 := by
      by_contra h
      apply hT
      simp only [ν, cond]
      by_cases hP : P3 T
      · have h0 : μ₂ T = 0 := by tauto
        simp [hP, h0]
      · simp [hP]
    have h2 := hμ₂_supp T h3.2
    exact ⟨h2.1, h2.2.1, h2.2.2, h3.1⟩
  have hν_XY_ge1 : ∀ T, ν T ≠ 0 → 1 ≤ ((X ∪ Y) ∩ T).card := by
    intro T hT
    have hsp := hTree_ν.2 T hT
    have hC0 := (hν_supp T hT).2.2.1
    have hcompl : (u ∪ v)ᶜ.Nonempty := ⟨u₀, mem_compl.mpr (by
      simp [H.u₀_not_mem u hu_cut, H.u₀_not_mem v hv_cut])⟩
    have hcut1 : 1 ≤ (cut H.E (u ∪ v) ∩ T).card :=
      isSpanningTree_cut_card_ge_one hsp ((H.nonempty u hu_cut).mono subset_union_left) hcompl
    have hcov : cut H.E (u ∪ v) ⊆ (X ∪ Y) ∪ C := by
      intro e he
      induction e using Sym2.ind with | _ a b =>
        rcases mem_cut.mp he with ⟨heE, ⟨ha, hbn⟩ | ⟨hb, han⟩⟩
        · rcases mem_union.mp ha with hau | hav
          · have heu : s(a, b) ∈ cut H.E u := mem_cut.mpr ⟨heE, Or.inl ⟨hau, fun h => hbn (mem_union_left _ h)⟩⟩
            have hne : s(a, b) ∉ eB := by
              intro h; rcases (mem_edgesBetween.mp h).2 with ⟨_, hbv⟩ | ⟨_, hav'⟩
              · exact hbn (mem_union_right _ hbv)
              · exact Finset.disjoint_left.mp hdisj_uv hau hav'
            rcases mem_union.mp (hpart.union_eq ▸ heu) with hAB | hC
            · rcases mem_union.mp hAB with hA | hB
              · exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_sdiff.mpr ⟨hA, hne⟩)))
              · exact mem_union_left _ (mem_union_left _ (mem_union_right _ (mem_sdiff.mpr ⟨hB, hne⟩)))
            · exact mem_union_right _ hC
          · have hev : s(a, b) ∈ cut H.E v := mem_cut.mpr ⟨heE, Or.inl ⟨hav, fun h => hbn (mem_union_right _ h)⟩⟩
            have hne : s(a, b) ∉ eB := by
              intro h; rcases (mem_edgesBetween.mp h).2 with ⟨hau', _⟩ | ⟨hbu, _⟩
              · exact Finset.disjoint_left.mp hdisj_uv hau' hav
              · exact hbn (mem_union_left _ hbu)
            exact mem_union_left _ (mem_union_right _ (mem_sdiff.mpr ⟨hev, hne⟩))
        · rcases mem_union.mp hb with hbu | hbv
          · have heu : s(a, b) ∈ cut H.E u := mem_cut.mpr ⟨heE, Or.inr ⟨hbu, fun h => han (mem_union_left _ h)⟩⟩
            have hne : s(a, b) ∉ eB := by
              intro h; rcases (mem_edgesBetween.mp h).2 with ⟨_, hbv'⟩ | ⟨_, hav⟩
              · exact Finset.disjoint_left.mp hdisj_uv hbu hbv'
              · exact han (mem_union_right _ hav)
            rcases mem_union.mp (hpart.union_eq ▸ heu) with hAB | hC
            · rcases mem_union.mp hAB with hA | hB
              · exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_sdiff.mpr ⟨hA, hne⟩)))
              · exact mem_union_left _ (mem_union_left _ (mem_union_right _ (mem_sdiff.mpr ⟨hB, hne⟩)))
            · exact mem_union_right _ hC
          · have hev : s(a, b) ∈ cut H.E v := mem_cut.mpr ⟨heE, Or.inr ⟨hbv, fun h => han (mem_union_right _ h)⟩⟩
            have hne : s(a, b) ∉ eB := by
              intro h; rcases (mem_edgesBetween.mp h).2 with ⟨hau, _⟩ | ⟨hbu', _⟩
              · exact han (mem_union_left _ hau)
              · exact Finset.disjoint_left.mp hdisj_uv hbu' hbv
            exact mem_union_left _ (mem_union_right _ (mem_sdiff.mpr ⟨hev, hne⟩))
    have hcard_le : (cut H.E (u ∪ v) ∩ T).card ≤ ((X ∪ Y) ∩ T).card + (C ∩ T).card := by
      calc (cut H.E (u ∪ v) ∩ T).card
          ≤ (((X ∪ Y) ∪ C) ∩ T).card := card_le_card (inter_subset_inter_right hcov)
        _ = ((X ∪ Y) ∩ T).card + (C ∩ T).card := by
            rw [union_inter_distrib_right,
              card_union_of_disjoint (hdisj_C_XY.symm.mono inter_subset_left inter_subset_left)]
    omega
  -- Expectation bounds under `ν` for `X`, `Y`, and `X ∪ Y`.
  have hExp1_X := hExp1_of X hX_sub_E (hcut_u_disj_Euv.mono_left (hX_sub_u_sdiff.trans sdiff_subset))
  have hExp2_X := hShift2 X hdisj_CX
  have hExp3_X := hShift3 X hX_disj_Euv_all
  have hEX_bounds : (995 / 1000 : ℝ) ≤ expect ν (fun T => ((X ∩ T).card : ℝ)) ∧
      expect ν (fun T => ((X ∩ T).card : ℝ)) ≤ 151 / 100 := by
    constructor
    · nlinarith only [hExp3_X.1, hExp2_X.1, hExp1_X.1, hP3_eq_exp, hP3_ge, hX_w, hcut_u_ge,
        hxe_hi, hCsdiff_le, hε₁₂_pos, hε₁₂, hε₁₁, hε_η]
    · nlinarith only [hExp3_X.2, hExp2_X.2, hExp1_X.2, hExp1_C, hX_w, hcut_u_le, hxe_lo,
        hCsdiff_nn, hC_le, hε₁₂_pos, hε₁₂, hε₁₁, hε_η]
  have hExp1_Y := hExp1_of Y hY_sub_E (hcut_v_disj_Euv.mono_left sdiff_subset)
  have hExp2_Y := hShift2 Y hdisj_CY
  have hExp3_Y := hShift3 Y hY_disj_Euv_all
  have hEY_bounds : (995 / 1000 : ℝ) ≤ expect ν (fun T => ((Y ∩ T).card : ℝ)) ∧
      expect ν (fun T => ((Y ∩ T).card : ℝ)) ≤ 151 / 100 := by
    constructor
    · nlinarith only [hExp3_Y.1, hExp2_Y.1, hExp1_Y.1, hP3_eq_exp, hP3_ge, hY_w, hcut_v_ge,
        hxe_hi, hε₁₂_pos, hε₁₂, hε₁₁, hε_η]
    · nlinarith only [hExp3_Y.2, hExp2_Y.2, hExp1_Y.2, hExp1_C, hY_w, hcut_v_le, hxe_lo,
        hC_le, hε₁₂_pos, hε₁₂, hε₁₁, hε_η]
  have hExp3_XY := hShift3 (X ∪ Y) hXY_disj_Euv_all
  have hExp2_XY_eq : expect μ₂ (fun T => (((X ∪ Y) ∩ T).card : ℝ)) =
      expect μ₂ (fun T => ((X ∩ T).card : ℝ)) + expect μ₂ (fun T => ((Y ∩ T).card : ℝ)) :=
    expect_card_inter_union_of_disjoint μ₂ hdisj_XY
  have hEXY_bounds : (2498 / 1000 : ℝ) ≤ expect ν (fun T => (((X ∪ Y) ∩ T).card : ℝ)) ∧
      expect ν (fun T => (((X ∪ Y) ∩ T).card : ℝ)) ≤ 301 / 100 := by
    constructor
    · -- Cancellation: `x(X) + x(Y) + x(eB \ C) = x(δ(u)) + x(δ(v)) - x(eB) - x(C)`.
      have hcancel : (∑ e ∈ X, x₀ e) + (∑ e ∈ Y, x₀ e) + (∑ e ∈ eB \ C, x₀ e) =
          (∑ e ∈ cut H.E u, x₀ e) + (∑ e ∈ cut H.E v, x₀ e) - (∑ e ∈ eB, x₀ e) - ∑ e ∈ C, x₀ e := by
        linarith only [hX_w, hY_w, hC_split_w, heB_split_w]
      nlinarith only [hExp3_XY.1, hExp2_XY_eq, hExp2_X.1, hExp2_Y.1, hExp1_X.1, hExp1_Y.1,
        hExp2_eB_eq, hExp2_eBsC.1, hExp1_eBsC.1, hcancel, hcut_u_ge, hcut_v_ge, hxe_hi, hC_le,
        hε₁₂_pos, hε₁₂, hε₁₁, hε_η]
    · have hExp1_XY := hExp1_of (X ∪ Y) (union_subset hX_sub_E hY_sub_E)
        (Finset.disjoint_union_left.mpr
          ⟨hcut_u_disj_Euv.mono_left (hX_sub_u_sdiff.trans sdiff_subset),
           hcut_v_disj_Euv.mono_left sdiff_subset⟩)
      have hExp2_XY := hShift2 (X ∪ Y) hdisj_C_XY
      have hsumXY : ∑ e ∈ X ∪ Y, x₀ e = (∑ e ∈ X, x₀ e) + ∑ e ∈ Y, x₀ e := sum_union hdisj_XY
      nlinarith only [hExp3_XY.2, hExp2_XY.2, hExp1_XY.2, hExp1_C, hsumXY, hX_w, hY_w,
        hcut_u_le, hcut_v_le, hxe_lo, hCsdiff_nn, hC_le, hε₁₂_pos, hε₁₂, hε₁₁, hε_η]
  -- Step 4: Apply the SR core to get `P_ν[X_T = 1 ∧ Y_T = 1] ≥ 0.023 ε₁₂`.
  have hν_XY11 : (23 / 1000 : ℝ) * ε₁₂ ≤
      prob ν (fun T => (X ∩ T).card = 1 ∧ (Y ∩ T).card = 1) :=
    lemma_5_24_core hTree_ν.1 hSR_ν hdisj_XY hε₁₂_pos hε₁₂ hν_XY_ge1 hν_XY_le2
      hEX_bounds hEY_bounds hEXY_bounds
  -- Step 5: Lower bound `P_ν[eBA_T = 1]` and `P_ν[eBB_T = 1]` by `1.99 ε₁₂`.
  have hν_eB_part : ∀ (D : Finset (Sym2 V)), D ⊆ eB → Disjoint C D →
      ε₁₂ ≤ ∑ e ∈ D, x₀ e →
      (199 / 100 : ℝ) * ε₁₂ ≤ prob ν (fun T => (D ∩ T).card = 1) := by
    intro D hDeB hCD hDw
    have hD_sub_E : D ⊆ H.E := hDeB.trans heB_sub_E
    have hExp1_D := hExp1_of D hD_sub_E (hcut_u_disj_Euv.mono_left (hDeB.trans heB_sub_u))
    have hExp2_D := hShift2 D hCD
    have hnum_eq : prob μ₂ (fun T => (D ∩ T).card = 1 ∧ P3 T) =
        expect μ₂ (fun T => ((D ∩ T).card : ℝ)) := by
      rw [prob_eq_expect_indicator]
      simp only [expect]
      refine sum_congr rfl fun T _ => ?_
      by_cases hT : μ₂ T = 0
      · simp [hT]
      · have ⟨huT, hvT, _⟩ := hμ₂_supp T hT
        have ⟨hle, hiff⟩ := bundle_card_le_one_and_isTreeOn_union_iff hE (hTree2.2 T hT)
          (H.nonempty u hu_cut) (H.nonempty v hv_cut) hdisj_uv huT hvT
        have hle' : (eB ∩ T).card ≤ 1 := hle
        have hiff' : IsTreeOn H.E (u ∪ v) T ↔ (eB ∩ T).card = 1 := hiff
        have hDle : (D ∩ T).card ≤ (eB ∩ T).card := card_le_card (inter_subset_inter_right hDeB)
        simp only [P3, hiff']
        by_cases h1 : (D ∩ T).card = 1
        · have he1 : (eB ∩ T).card = 1 := by omega
          simp [h1, he1]
        · have h0 : (D ∩ T).card = 0 := by omega
          simp [h0]
    have hprob_eq : prob ν (fun T => (D ∩ T).card = 1) =
        expect μ₂ (fun T => ((D ∩ T).card : ℝ)) / prob μ₂ P3 := by
      rw [prob_cond_eq_div, hnum_eq]
    rw [hprob_eq, le_div_iff₀ hP3_pos]
    have hnum_ge : ε₁₂ - ε_η ≤ expect μ₂ (fun T => ((D ∩ T).card : ℝ)) := by
      linarith only [hExp2_D.1, hExp1_D.1, hDw]
    nlinarith only [hnum_ge, hP3_le, hε₁₂_pos, hε₁₂, hε₁₁, hε_η]
  have hν_eBA : (199 / 100 : ℝ) * ε₁₂ ≤ prob ν (fun T => (eBA ∩ T).card = 1) :=
    hν_eB_part eBA inter_subset_left hdisj_C_eBA heA
  have hν_eBB : (199 / 100 : ℝ) * ε₁₂ ≤ prob ν (fun T => (eBB ∩ T).card = 1) :=
    hν_eB_part eBB inter_subset_left hdisj_C_eBB heB
  -- Step 6: Chain conditioning probabilities and invoke tree independence (`cond_isTreeOn_union_indep`).
  have hP12_eq : prob μ (fun T => P2 T ∧ P1 T) = prob μ P1 * prob μ₁ P2 := by
    rw [prob_congr (Q := fun T => P1 T ∧ P2 T) (fun _ _ => and_comm), prob_and_eq_mul_cond hP1_pos]
  have hP12_pos : 0 < prob μ (fun T => P2 T ∧ P1 T) := by
    rw [hP12_eq]; exact mul_pos hP1_pos hP2_pos
  have hμ₂_eq : μ₂ = cond μ (fun T => P2 T ∧ P1 T) := cond_cond hP12_pos hμ.1.1
  have hP123_eq : prob μ (fun T => P3 T ∧ (P2 T ∧ P1 T)) =
      prob μ P1 * prob μ₁ P2 * prob μ₂ P3 := by
    rw [prob_congr (Q := fun T => (P2 T ∧ P1 T) ∧ P3 T) (fun _ _ => and_comm),
      prob_and_eq_mul_cond hP12_pos, ← hμ₂_eq, hP12_eq]
  have hP123_ge : (49 / 100 : ℝ) ≤ prob μ (fun T => P3 T ∧ (P2 T ∧ P1 T)) := by
    rw [hP123_eq]
    have h12 : (1 - ε_η) * (1 - (2 * ε₁₁ + ε_η)) ≤ prob μ P1 * prob μ₁ P2 :=
      mul_le_mul hP1_ge hP2_ge (by nlinarith only [hε₁₁, hε_η, hε₁₂, hε₁₂_pos])
        (prob_nonneg hμ.1.1 _)
    have h123 := mul_le_mul h12 hP3_ge (by nlinarith only [hε₁₁, hε_η, hε₁₂, hε₁₂_pos])
      (mul_nonneg (prob_nonneg hμ.1.1 _) (prob_nonneg hTree1.1 _))
    have halg : (49 / 100 : ℝ) ≤
        (1 - ε_η) * (1 - (2 * ε₁₁ + ε_η)) * (1 / 2 - ε₁₂ - 2 * ε₁₁ - 2 * ε_η) := by
      have ha : (999 / 1000 : ℝ) ≤ (1 - ε_η) * (1 - (2 * ε₁₁ + ε_η)) := by
        nlinarith only [hε₁₁, hε₁₁_nn, hε_η, hε_η_nn, hε₁₂, hε₁₂_pos]
      have hb : (498 / 1000 : ℝ) ≤ 1 / 2 - ε₁₂ - 2 * ε₁₁ - 2 * ε_η := by
        nlinarith only [hε₁₁, hε_η, hε₁₂, hε₁₂_pos]
      nlinarith only [ha, hb]
    linarith only [h123, halg]
  have hP123_pos : 0 < prob μ (fun T => P3 T ∧ (P2 T ∧ P1 T)) := by linarith only [hP123_ge]
  have hν_eq_all : ν = cond μ (fun T => P3 T ∧ (P2 T ∧ P1 T)) := by
    change cond μ₂ P3 = _; rw [hμ₂_eq]; exact cond_cond hP123_pos hμ.1.1
  -- Rewrite `ν` into the argument order of `cond_isTreeOn_union_indep`.
  have hP_all_iff : ∀ T, (P3 T ∧ (P2 T ∧ P1 T)) ↔
      (IsTreeOn H.E u T ∧ IsTreeOn H.E v T ∧ (C ∩ T).card = 0 ∧ IsTreeOn H.E (u ∪ v) T) := by
    intro T; simp only [P1, P2, P3]; tauto
  have hν_eq_indep : ν = cond μ (fun T => IsTreeOn H.E u T ∧ IsTreeOn H.E v T ∧
      (C ∩ T).card = 0 ∧ IsTreeOn H.E (u ∪ v) T) := by
    rw [hν_eq_all]; exact cond_congr_support fun T _ => hP_all_iff T
  have hpos_indep : 0 < prob μ (fun T => IsTreeOn H.E u T ∧ IsTreeOn H.E v T ∧
      (C ∩ T).card = 0 ∧ IsTreeOn H.E (u ∪ v) T) := by
    rwa [prob_congr fun T _ => (hP_all_iff T).symm]
  have hν_happy_ge : (199 / 100 : ℝ) * ε₁₂ * ((23 / 1000 : ℝ) * ε₁₂) ≤
      prob ν (Is211Happy H A B C u v) := by
    rw [hν_eq_indep]
    exact lemma_5_24_indep_step hμ hu_cut hv_cut hdisj_uv hpart hpos_indep
      (by linarith only [hε₁₂_pos]) (hν_eq_indep ▸ hν_XY11) (hν_eq_indep ▸ hν_eBA) (hν_eq_indep ▸ hν_eBB)
  -- Step 7: Uncondition back to `μ`.
  have hhappy_ge : prob μ (fun T => P3 T ∧ (P2 T ∧ P1 T)) * prob ν (Is211Happy H A B C u v) ≤
      prob211Happy H μ A B C u v := by
    rw [hν_eq_all, prob_cond_eq_div, mul_div_cancel₀ _ (ne_of_gt hP123_pos)]
    exact prob_mono hμ.1.1 fun _ h => h.1
  have hprod := mul_le_mul hP123_ge hν_happy_ge
    (mul_nonneg (by linarith only [hε₁₂_pos]) (by linarith only [hε₁₂_pos]))
    (prob_nonneg hμ.1.1 _)
  nlinarith only [hhappy_ge, hprod, hε₁₂_pos]

/-- **Lemma 5.24** (`lem:eABpositive211`, `probabilistic.tex:357–361`, proof in
`probabilistic-app.tex:232–260`): for a (2-2) good half top edge bundle `e = (u, v)` in a
degree cut `S`, degree partitioning `(A, B, C)` of `δ(u)`, `0 < ε_{1/2} ≤ 0.001`,
`12 ε_{1/1} ≤ ε_{1/2}`, `ε_η ≤ ε_{1/2}^2`, and `x(e ∩ A), x(e ∩ B) ≥ ε_{1/2}`, `e` is 2-1-1
happy with respect to `u` with probability at least `0.02 ε_{1/2}^2`.

Departure from the paper: conditions in the order `u, v` trees, then `C_T = 0`, then `u ∪ v`
tree, and fixes `- P[C_T = 0]` to `- P[C_T ≥ 1]` (see the module docstring and
`corrections/paper.md`, "Lemma 5.24, a sign and the order of conditioning"). -/
theorem lemma_5_24 {V : Type} [Fintype V] [DecidableEq V]
    {x₀ : Sym2 V → ℝ} {u₀ v₀ : V} {ε_η ε₁₁ ε₁₂ : ℝ}
    {H : Hierarchy x₀ u₀ v₀ ε_η} {μ : Finset (Sym2 V) → ℝ}
    {S u v : Finset V} {A B C : Finset (Sym2 V)}
    (hx₀ : IsHeldKarpFeasible x₀)
    (hμ : IsMaxEntropyDist H.E x₀ μ)
    (hε₁₂_pos : 0 < ε₁₂) (hε₁₂ : ε₁₂ ≤ 1 / 1000)
    (hε₁₁_nn : 0 ≤ ε₁₁) (hε₁₁ : 12 * ε₁₁ ≤ ε₁₂)
    (hε_η_nn : 0 ≤ ε_η) (hε_η : ε_η ≤ ε₁₂ ^ 2)
    (hS : H.IsDegreeCut S)
    (hu : u ∈ H.children S) (hv : v ∈ H.children S) (huv : u ≠ v)
    (hhalf : IsHalfEdge H ε₁₂ u v)
    (hgood : IsGoodTopBundle H μ ε₁₂ u v)
    (hdeg : IsDegreePartition H ε₁₁ u A B C)
    (heA : ε₁₂ ≤ H.bundleWeight (H.topBundle u v ∩ A))
    (heB : ε₁₂ ≤ H.bundleWeight (H.topBundle u v ∩ B)) :
    (2 / 100 : ℝ) * ε₁₂ ^ 2 ≤ prob211Happy H μ A B C u v := by
  have hu_cut : u ∈ H.cuts := H.children_subset_cuts S hu
  have hbal : IsBalancedCutPartition H (max ε₁₁ ε_η) u A B C := hdeg.toBalanced_max hx₀ hu_cut
  have hmax_nn : 0 ≤ max ε₁₁ ε_η := le_trans hε₁₁_nn (le_max_left _ _)
  have hmax_le : 12 * max ε₁₁ ε_η ≤ ε₁₂ := by
    rcases le_total ε₁₁ ε_η with h | h
    · rw [max_eq_right h]; nlinarith only [hε₁₂_pos, hε₁₂, hε_η]
    · rw [max_eq_left h]; exact hε₁₁
  exact lemma_5_24_of_balanced hx₀ hμ hε₁₂_pos hε₁₂ hmax_nn hmax_le hε_η_nn hε_η
    hS hu hv huv hhalf hgood hbal heA heB

end MetricTSP

end -- public section
