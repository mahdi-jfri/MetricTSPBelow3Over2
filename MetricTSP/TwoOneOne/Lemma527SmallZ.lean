module

public import MetricTSP.TwoOneOne.Defs

import MetricTSP.TwoOneOne.SRCond
import MetricTSP.TwoOneOne.ExpBounds
import MetricTSP.TwoOneOne.PoissonBounds
import MetricTSP.TwoOneOne.Lemma521
import MetricTSP.TwoOneOne.Lemma527Setup
import MetricTSP.Hierarchy.Basic
import MetricTSP.Prelim.BernoulliSums
import MetricTSP.Prelim.StronglyRayleigh
import MetricTSP.Gurvits.UpDownTruncation
import MetricTSP.MaxFlow.SRBounds
import MetricTSP.Cited.Proofs.Hurwitz
import MetricTSP.Cited.Proofs.StronglyRayleigh
import MetricTSP.Cited.Proofs.MaxEntropy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Case 1 (`z ≤ 3 ε`) and shared closing step of Lemma 5.27 (`lem:222`)

This file proves:
* `sr_expect_bounds_of_prob_eq`: wrapper around Corollary 2.19 (`corollary_2_19`) for SR measures.
* `lemma_5_27_finish`: the shared closing step for both cases of Lemma 5.27 (`B''_T = 0`,
  `A''_T = 1` via `bs_prob_eq_one_of_mean_mem`, and unconditional union bound with Eq. (56)).
* `lemma_5_27_case_small_z`: **Case 1** (`E[Z_T | u, v, w trees] ≤ 3 ε`) of **Lemma 5.27**
  (`lem:222`, `probabilistic-app.tex:387–441`), justifying SR preservation via tree conditioning
  and conditioning edges out, and replacing the false `0.39` bound and double-divided union bound
  by tracking tighter Corollary 2.19 windows at each conditioning step (yielding
  `E[B''_T | ℰ] ≤ 0.57`, `P[B''_T = 0 | ℰ] ≥ 0.43`, and `prob222Happy ≥ 0.016 ≥ 0.01`). See
  `corrections/paper.md`, "Lemma 5.27, the strongly Rayleigh property of the conditioned measure"
  and "Lemma 5.27, the bound on `P[(B ∖ f)_T = 0 | ℰ]`".
-/

public section

namespace MetricTSP.TwoOneOne

open Finset

/-! ### Corollary 2.19 wrapper and shared closing step -/

/-- Wrapper around Corollary 2.19 (`corollary_2_19`): if an SR probability measure `ν` satisfies
`1 - δ ≤ P_ν[F_T = k]` with `1 ≤ k` and `δ < 1/10`, then `k(1 - δ) ≤ E_ν[F_T] ≤ k(1 + δ) + 3 δ`. -/
theorem sr_expect_bounds_of_prob_eq {ι : Type} [Fintype ι] [DecidableEq ι]
    {ν : Finset ι → ℝ} (hprob : IsProbMeasure ν) (hSR : IsStronglyRayleigh ν)
    (F : Finset ι) {k : ℕ} (hk : 1 ≤ k) {δ : ℝ} (hδ : δ < 1 / 10)
    (hge : 1 - δ ≤ prob ν (fun T => (F ∩ T).card = k)) :
    (k : ℝ) * (1 - δ) ≤ expect ν (fun T => ((F ∩ T).card : ℝ)) ∧
      expect ν (fun T => ((F ∩ T).card : ℝ)) ≤ (k : ℝ) * (1 + δ) + 3 * δ := by
  obtain ⟨hBS, hX_k, _⟩ := sr_card_isBernoulliSum hprob hSR F
  exact corollary_2_19 hBS hk hδ (hX_k k ▸ hge)

/-- Shared closing step of Lemma 5.27 (used in both Case 1 and Case 2): given a conditioning event
`ℰ` with `0 < c₀ ≤ P_μ[ℰ]` such that `ν = cond μ ℰ` is an SR spanning tree distribution supported
on `{u, v, w, u ∪ v trees, C_T = 0, eBB_T = 0, fB_T = 0}`, with `E_ν[B''_T] ≤ b_hi < 1`,
`0.33 ≤ E_ν[A''_T]`, and `E_ν[A''_T] + b_hi ≤ 1.32`, together with Eq. (56), we obtain
`c₀ * (1 - b_hi) * 0.237 - 2 ε ≤ prob222Happy H μ u v w`. -/
theorem lemma_5_27_finish {V : Type} [Fintype V] [DecidableEq V]
    {x₀ : Sym2 V → ℝ} {u₀ v₀ : V} {ε_η ε₁₁ ε : ℝ}
    {H : Hierarchy x₀ u₀ v₀ ε_η} {μ : Finset (Sym2 V) → ℝ}
    {u v w : Finset V} {A B C : Finset (Sym2 V)}
    {ℰ : Finset (Sym2 V) → Prop} {c₀ b_hi : ℝ}
    (hμ : IsMaxEntropyDist H.E x₀ μ)
    (hu : u ∈ H.cuts) (hv : v ∈ H.cuts)
    (huv : Disjoint u v) (hvw : Disjoint v w) (huw : Disjoint u w)
    (hpart : IsBalancedCutPartition H ε₁₁ v A B C)
    (hc₀_pos : 0 < c₀) (hPℰ : c₀ ≤ prob μ ℰ)
    (hSR_ν : IsStronglyRayleigh (cond μ ℰ))
    (hsupp : ∀ T, cond μ ℰ T ≠ 0 →
      IsTreeOn H.E u T ∧ IsTreeOn H.E v T ∧ IsTreeOn H.E w T ∧ IsTreeOn H.E (u ∪ v) T ∧
      (C ∩ T).card = 0 ∧ ((H.topBundle v u ∩ B) ∩ T).card = 0 ∧ (H.topBundle v w ∩ T).card = 0)
    (hb_lt1 : b_hi < 1)
    (hEB : expect (cond μ ℰ) (fun T => (((B \ (H.topBundle v u ∪ H.topBundle v w)) ∩ T).card : ℝ)) ≤ b_hi)
    (hEA_lo : (33 / 100 : ℝ) ≤
      expect (cond μ ℰ) (fun T => (((A \ (H.topBundle v u ∪ H.topBundle v w)) ∩ T).card : ℝ)))
    (hEA_hi : expect (cond μ ℰ) (fun T => (((A \ (H.topBundle v u ∪ H.topBundle v w)) ∩ T).card : ℝ)) +
      b_hi ≤ 132 / 100)
    (heq56_u : 1 - ε ≤ prob μ (fun T =>
      ((cut H.E u \ H.topBundle v u) ∩ T).card + ((A \ H.topBundle v u) ∩ T).card = 2))
    (heq56_w : 1 - ε ≤ prob μ (fun T =>
      ((cut H.E w \ H.topBundle v w) ∩ T).card + ((B \ H.topBundle v w) ∩ T).card = 2)) :
    c₀ * (1 - b_hi) * (237 / 1000 : ℝ) - 2 * ε ≤ prob222Happy H μ u v w := by
  classical
  let eB := H.topBundle v u
  let fB := H.topBundle v w
  let A'' := A \ (eB ∪ fB)
  let B'' := B \ (eB ∪ fB)
  let ν := cond μ ℰ
  have hE : ∀ e ∈ H.E, ¬ e.IsDiag := fun _ he => H.mem_E_not_isDiag he
  have hPℰ_pos : 0 < prob μ ℰ := lt_of_lt_of_le hc₀_pos hPℰ
  have hTree_ν : IsSpanningTreeDist H.E ν := isSpanningTreeDist_cond hμ.1 hPℰ_pos
  have hdisj_AB'' : Disjoint B'' A'' := hpart.disjoint_AB.symm.mono sdiff_subset sdiff_subset
  -- Condition `ν` on `B''_T = 0`.
  have hP_B0_ge : 1 - b_hi ≤ prob ν (fun T => (B'' ∩ T).card = 0) := by
    have h := prob_card_zero_ge_one_sub_expect hTree_ν.1 B''
    linarith only [h, hEB]
  have hP_B0_pos : 0 < prob ν (fun T => (B'' ∩ T).card = 0) := by linarith only [hP_B0_ge, hb_lt1]
  let νB := cond ν (fun T => (B'' ∩ T).card = 0)
  have ⟨hTree_νB, hSR_νB⟩ := sr_cond_card_zero_spanningTree hTree_ν hSR_ν B'' hP_B0_pos
  have hShiftB := cond_card_zero_expect_bounds hE hTree_ν hSR_ν hdisj_AB'' hP_B0_pos
  -- Bound `P_{νB}[A''_T = 1] ≥ 0.237` via `bs_prob_eq_one_of_mean_mem`.
  have hP_A1_ge : (237 / 1000 : ℝ) ≤ prob νB (fun T => (A'' ∩ T).card = 1) := by
    obtain ⟨hBS, hX_k, _⟩ := sr_card_isBernoulliSum hTree_νB.1 hSR_νB A''
    have h := bs_prob_eq_one_of_mean_mem hBS (by linarith only [hShiftB.1, hEA_lo])
      (by linarith only [hShiftB.2, hEB, hEA_hi])
    rwa [hX_k 1] at h
  -- Uncondition to `μ`: `P_μ[ℰ ∧ B''_T = 0 ∧ A''_T = 1] ≥ c₀ * (1 - b_hi) * 0.237`.
  have hjoint_eq : prob μ (fun T => ℰ T ∧ (B'' ∩ T).card = 0 ∧ (A'' ∩ T).card = 1) =
      prob μ ℰ * prob ν (fun T => (B'' ∩ T).card = 0) * prob νB (fun T => (A'' ∩ T).card = 1) := by
    have h1 : prob μ (fun T => ℰ T ∧ ((B'' ∩ T).card = 0 ∧ (A'' ∩ T).card = 1)) =
        prob μ ℰ * prob ν (fun T => (B'' ∩ T).card = 0 ∧ (A'' ∩ T).card = 1) :=
      prob_and_eq_mul_cond hPℰ_pos
    have h2 : prob ν (fun T => (B'' ∩ T).card = 0 ∧ (A'' ∩ T).card = 1) =
        prob ν (fun T => (B'' ∩ T).card = 0) * prob νB (fun T => (A'' ∩ T).card = 1) :=
      prob_and_eq_mul_cond hP_B0_pos
    rw [h1, h2, mul_assoc]
  have hjoint_ge : c₀ * (1 - b_hi) * (237 / 1000 : ℝ) ≤
      prob μ (fun T => ℰ T ∧ (B'' ∩ T).card = 0 ∧ (A'' ∩ T).card = 1) := by
    rw [hjoint_eq]
    have h12 : c₀ * (1 - b_hi) ≤ prob μ ℰ * prob ν (fun T => (B'' ∩ T).card = 0) :=
      mul_le_mul hPℰ hP_B0_ge (by linarith only [hb_lt1]) (prob_nonneg hμ.1.1 _)
    exact mul_le_mul h12 hP_A1_ge (by norm_num)
      (mul_nonneg (prob_nonneg hμ.1.1 _) (prob_nonneg hTree_ν.1 _))
  -- Intersect with Eq. (56) under `μ` and conclude `Is222Happy`.
  let Q_u : Finset (Sym2 V) → Prop := fun T =>
    ((cut H.E u \ eB) ∩ T).card + ((A \ eB) ∩ T).card = 2
  let Q_w : Finset (Sym2 V) → Prop := fun T =>
    ((cut H.E w \ fB) ∩ T).card + ((B \ fB) ∩ T).card = 2
  have hnot_u : prob μ (fun T => ¬ Q_u T) ≤ ε := by
    have := prob_add_prob_not hμ.1.1 Q_u; linarith only [this, heq56_u]
  have hnot_w : prob μ (fun T => ¬ Q_w T) ≤ ε := by
    have := prob_add_prob_not hμ.1.1 Q_w; linarith only [this, heq56_w]
  have hstep1 := prob_card_le_sub_prob_not hμ.1.1
    (fun T => ℰ T ∧ (B'' ∩ T).card = 0 ∧ (A'' ∩ T).card = 1) Q_u
  have hstep2 := prob_card_le_sub_prob_not hμ.1.1
    (fun T => (ℰ T ∧ (B'' ∩ T).card = 0 ∧ (A'' ∩ T).card = 1) ∧ Q_u T) Q_w
  have hall_le : prob μ (fun T => ((ℰ T ∧ (B'' ∩ T).card = 0 ∧ (A'' ∩ T).card = 1) ∧ Q_u T) ∧ Q_w T) ≤
      prob222Happy H μ u v w := by
    have hcongr : prob μ (fun T => ((ℰ T ∧ (B'' ∩ T).card = 0 ∧ (A'' ∩ T).card = 1) ∧ Q_u T) ∧ Q_w T) =
        prob μ (fun T => (((ℰ T ∧ (B'' ∩ T).card = 0 ∧ (A'' ∩ T).card = 1) ∧ Q_u T) ∧ Q_w T) ∧
          μ T ≠ 0 ∧ IsSpanningTree H.E T) :=
      prob_congr fun T hT => by simp [hT, hμ.1.2 T hT]
    rw [hcongr]
    refine prob_mono hμ.1.1 fun T ⟨⟨⟨⟨hℰ, hB0, hA1⟩, hQu⟩, hQw⟩, hμT, hsp⟩ => ?_
    have hνT : ν T ≠ 0 := by
      simp only [ν, cond, hℰ, ↓reduceIte]
      exact div_ne_zero hμT (ne_of_gt hPℰ_pos)
    obtain ⟨hTu, hTv, hTw, hTuv, hC0, heBB0, hfB0⟩ := hsupp T hνT
    exact is222Happy_of_lemma527_events hu hv huv hvw huw hpart hsp hTu hTv hTw hTuv
      hC0 heBB0 hfB0 hA1 hB0 hQu hQw
  linarith only [hall_le, hstep2, hstep1, hjoint_ge, hnot_u, hnot_w]

/-! ### Case 1 of Lemma 5.27: `E[Z_T | u, v, w trees] ≤ 3 ε` -/

/-- **Case 1** (`z ≤ 3 ε`) of **Lemma 5.27** (`lem:222`, `probabilistic-app.tex:387–441`):
assuming Eq. (56) with `ε = 20 ε₁₂` and `E[Z_T | u, v, w trees] ≤ 3 ε`, we have
`0.01 ≤ prob222Happy H μ u v w`. -/
theorem lemma_5_27_case_small_z {V : Type} [Fintype V] [DecidableEq V]
    {x₀ : Sym2 V → ℝ} {u₀ v₀ : V} {ε_η ε₁₁ ε₁₂ : ℝ}
    {H : Hierarchy x₀ u₀ v₀ ε_η} {μ : Finset (Sym2 V) → ℝ}
    {u v w : Finset V} {A B C : Finset (Sym2 V)}
    (hx₀ : IsHeldKarpFeasible x₀)
    (hμ : IsMaxEntropyDist H.E x₀ μ)
    (hε₁₂_pos : 0 < ε₁₂) (hε₁₂ : ε₁₂ ≤ 2 / 10000)
    (_hε₁₁_nn : 0 ≤ ε₁₁) (hε₁₁ : 12 * ε₁₁ ≤ ε₁₂)
    (hε_η_nn : 0 ≤ ε_η) (hε_η : ε_η ≤ ε₁₂ ^ 2)
    (hu : u ∈ H.cuts) (hv : v ∈ H.cuts) (hw : w ∈ H.cuts)
    (huv : Disjoint u v) (hvw : Disjoint v w) (huw : Disjoint u w)
    (hhalf_e : IsHalfEdge H ε₁₂ v u) (hhalf_f : IsHalfEdge H ε₁₂ v w)
    (hpart : IsBalancedCutPartition H ε₁₁ v A B C)
    (heBB_le : H.bundleWeight (H.topBundle v u ∩ B) ≤ ε₁₂)
    (hfBA_le : H.bundleWeight (H.topBundle v w ∩ A) ≤ ε₁₂)
    (heq56_u : 1 - 20 * ε₁₂ ≤ prob μ (fun T =>
      ((cut H.E u \ H.topBundle v u) ∩ T).card + ((A \ H.topBundle v u) ∩ T).card = 2))
    (heq56_w : 1 - 20 * ε₁₂ ≤ prob μ (fun T =>
      ((cut H.E w \ H.topBundle v w) ∩ T).card + ((B \ H.topBundle v w) ∩ T).card = 2))
    (hz_le : expect (cond μ fun T => IsTreeOn H.E u T ∧ IsTreeOn H.E v T ∧ IsTreeOn H.E w T)
      (fun T => (((cut H.E u ∩ cut H.E w) ∩ T).card : ℝ)) ≤ 3 * (20 * ε₁₂)) :
    (1 / 100 : ℝ) ≤ prob222Happy H μ u v w := by
  classical
  let ε := 20 * ε₁₂
  have hε_pos : 0 < ε := by linarith only [hε₁₂_pos]
  have hε_le : ε ≤ 4 / 1000 := by linarith only [hε₁₂]
  have hE : ∀ e ∈ H.E, ¬ e.IsDiag := fun _ he => H.mem_E_not_isDiag he
  have hSR : IsStronglyRayleigh μ := maxEntropyIsSR V H.E x₀ μ hE hμ
  -- Edge sets.
  let eB := H.topBundle v u
  let fB := H.topBundle v w
  let Z := cut H.E u ∩ cut H.E w
  let eBA := eB ∩ A
  let eBB := eB ∩ B
  let eBC := eB ∩ C
  let fBA := fB ∩ A
  let fBB := fB ∩ B
  let fBC := fB ∩ C
  let A' := A \ eB
  let B' := B \ fB
  let A'' := A \ (eB ∪ fB)
  let B'' := B \ (eB ∪ fB)
  let U := cut H.E u \ eB
  let W := cut H.E w \ fB
  let U' := U \ Z
  let W' := W \ Z
  let K := Z ∪ C ∪ eBB
  -- Structural / disjointness facts.
  have hZ_eq : Z = edgesBetween H.E u w := cut_inter_cut_eq_edgesBetween_of_disjoint H.E huw
  have heB_inter : cut H.E v ∩ cut H.E u = eB := cut_inter_cut_eq_edgesBetween_of_disjoint H.E huv.symm
  have hfB_inter : cut H.E v ∩ cut H.E w = fB := cut_inter_cut_eq_edgesBetween_of_disjoint H.E hvw
  have heB_sub_v : eB ⊆ cut H.E v := by rw [← heB_inter]; exact inter_subset_left
  have hfB_sub_v : fB ⊆ cut H.E v := by rw [← hfB_inter]; exact inter_subset_left
  have hdisj_ef : Disjoint eB fB := disjoint_edgesBetween_right H.E huv hvw huw
  have hZ_disj_v : Disjoint Z (cut H.E v) := by
    rw [hZ_eq]; exact disjoint_edgesBetween_of_disjoint_three H.E huv hvw
  have hUW_eq_Z : U ∩ W = Z := cut_inter_sdiff_eq_Z H.E huv hvw huw
  have hZ_sub_U : Z ⊆ U := by rw [← hUW_eq_Z]; exact inter_subset_left
  have hZ_sub_W : Z ⊆ W := by rw [← hUW_eq_Z]; exact inter_subset_right
  have hU_disj_v : Disjoint U (cut H.E v) := disjoint_cut_sdiff_bundle_cut H.E huv
  have hW_disj_v : Disjoint W (cut H.E v) := disjoint_cut_sdiff_bundle_cut H.E hvw.symm
  have hcut_v_disj_E3 : Disjoint (cut H.E v) (edgesIn H.E u ∪ edgesIn H.E v ∪ edgesIn H.E w) :=
    Finset.disjoint_union_right.mpr
      ⟨Finset.disjoint_union_right.mpr
        ⟨disjoint_cut_edgesIn_of_disjoint H.E huv.symm, disjoint_cut_edgesIn_self H.E v⟩,
       disjoint_cut_edgesIn_of_disjoint H.E hvw⟩
  have hcut_v_sub_E : cut H.E v ⊆ H.E := cut_subset H.E v
  have hdisj_K_A'' : Disjoint K A'' := by
    refine Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨?_, ?_⟩, ?_⟩
    · exact hZ_disj_v.mono_right (sdiff_subset.trans hpart.A_subset)
    · exact hpart.disjoint_AC.symm.mono_right sdiff_subset
    · exact hpart.disjoint_AB.symm.mono inter_subset_right sdiff_subset
  have hdisj_K_B'' : Disjoint K B'' := by
    refine Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨?_, ?_⟩, ?_⟩
    · exact hZ_disj_v.mono_right (sdiff_subset.trans hpart.B_subset)
    · exact hpart.disjoint_BC.symm.mono_right sdiff_subset
    · exact disjoint_sdiff_self_right.mono_left (inter_subset_left.trans subset_union_left)
  have hdisj_K_eBA : Disjoint K eBA := by
    refine Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨?_, ?_⟩, ?_⟩
    · exact hZ_disj_v.mono_right (inter_subset_right.trans hpart.A_subset)
    · exact hpart.disjoint_AC.symm.mono_right inter_subset_right
    · exact hpart.disjoint_AB.symm.mono inter_subset_right inter_subset_right
  have hdisj_K_fBA : Disjoint K fBA := by
    refine Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨?_, ?_⟩, ?_⟩
    · exact hZ_disj_v.mono_right (inter_subset_right.trans hpart.A_subset)
    · exact hpart.disjoint_AC.symm.mono_right inter_subset_right
    · exact hpart.disjoint_AB.symm.mono inter_subset_right inter_subset_right
  have hdisj_K_fBsC : Disjoint K (fB \ C) := by
    refine Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨?_, ?_⟩, ?_⟩
    · exact hZ_disj_v.mono_right (sdiff_subset.trans hfB_sub_v)
    · exact disjoint_sdiff_self_right
    · exact hdisj_ef.mono inter_subset_left sdiff_subset
  have hdisj_K_U' : Disjoint K U' := by
    refine Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨?_, ?_⟩, ?_⟩
    · exact disjoint_sdiff_self_right
    · exact hU_disj_v.symm.mono hpart.C_subset sdiff_subset
    · exact hU_disj_v.symm.mono (inter_subset_right.trans hpart.B_subset) sdiff_subset
  have hdisj_K_W' : Disjoint K W' := by
    refine Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨?_, ?_⟩, ?_⟩
    · exact disjoint_sdiff_self_right
    · exact hW_disj_v.symm.mono hpart.C_subset sdiff_subset
    · exact hW_disj_v.symm.mono (inter_subset_right.trans hpart.B_subset) sdiff_subset
  have hdisj_fB_A'' : Disjoint fB A'' := disjoint_sdiff_self_right.mono_left subset_union_right
  have hdisj_fB_B'' : Disjoint fB B'' := disjoint_sdiff_self_right.mono_left subset_union_right
  have hdisj_fB_eBA : Disjoint fB eBA := hdisj_ef.symm.mono_right inter_subset_left
  have hdisj_fB_U' : Disjoint fB U' := hU_disj_v.symm.mono hfB_sub_v sdiff_subset
  have hdisj_fB_W' : Disjoint fB W' := hW_disj_v.symm.mono hfB_sub_v sdiff_subset
  have hdisj_U'_A' : Disjoint U' A' := hU_disj_v.mono sdiff_subset (sdiff_subset.trans hpart.A_subset)
  have hdisj_U'_A'' : Disjoint U' A'' := hU_disj_v.mono sdiff_subset (sdiff_subset.trans hpart.A_subset)
  have hdisj_W'_B'' : Disjoint W' B'' := hW_disj_v.mono sdiff_subset (sdiff_subset.trans hpart.B_subset)
  have hdisj_Euv_A'' : Disjoint A'' (edgesIn H.E (u ∪ v)) := by
    rw [edgesIn_union_of_disjoint H.E huv]
    refine Finset.disjoint_union_right.mpr ⟨?_, ?_⟩
    · exact Finset.disjoint_union_right.mpr
        ⟨(disjoint_cut_edgesIn_of_disjoint H.E huv.symm).mono_left (sdiff_subset.trans hpart.A_subset),
         (disjoint_cut_edgesIn_self H.E v).mono_left (sdiff_subset.trans hpart.A_subset)⟩
    · rw [edgesBetween_comm]; exact disjoint_sdiff_self_left.mono_right subset_union_left
  have hdisj_Euv_B'' : Disjoint B'' (edgesIn H.E (u ∪ v)) := by
    rw [edgesIn_union_of_disjoint H.E huv]
    refine Finset.disjoint_union_right.mpr ⟨?_, ?_⟩
    · exact Finset.disjoint_union_right.mpr
        ⟨(disjoint_cut_edgesIn_of_disjoint H.E huv.symm).mono_left (sdiff_subset.trans hpart.B_subset),
         (disjoint_cut_edgesIn_self H.E v).mono_left (sdiff_subset.trans hpart.B_subset)⟩
    · rw [edgesBetween_comm]; exact disjoint_sdiff_self_left.mono_right subset_union_left
  have hdisj_Euv_U' : Disjoint U' (edgesIn H.E (u ∪ v)) := by
    rw [edgesIn_union_of_disjoint H.E huv]
    refine Finset.disjoint_union_right.mpr ⟨?_, ?_⟩
    · exact Finset.disjoint_union_right.mpr
        ⟨(disjoint_cut_edgesIn_self H.E u).mono_left (sdiff_subset.trans sdiff_subset),
         (disjoint_cut_edgesIn_of_disjoint H.E huv).mono_left (sdiff_subset.trans sdiff_subset)⟩
    · rw [edgesBetween_comm]; exact disjoint_sdiff_self_left.mono_left sdiff_subset
  -- Weight bounds on `A, B, C, eB, fB, eBA, A'', B''`.
  have hC_le : ∑ e ∈ C, x₀ e ≤ 2 * ε₁₁ + ε_η := hpart.weight_C_le hv
  have hA_ge : 1 - ε₁₁ ≤ ∑ e ∈ A, x₀ e := hpart.weight_A_ge
  have hA_le : ∑ e ∈ A, x₀ e ≤ 1 + ε₁₁ + ε_η := hpart.weight_A_le hx₀ hv
  have hB_le : ∑ e ∈ B, x₀ e ≤ 1 + ε₁₁ + ε_η := hpart.weight_B_le hx₀ hv
  have hxe_lo : 1 / 2 - ε₁₂ ≤ ∑ e ∈ eB, x₀ e := by
    have h := (abs_le.mp hhalf_e).1; change 1 / 2 - ε₁₂ ≤ H.bundleWeight eB; linarith
  have hxe_hi : ∑ e ∈ eB, x₀ e ≤ 1 / 2 + ε₁₂ := by
    have h := (abs_le.mp hhalf_e).2; change H.bundleWeight eB ≤ 1 / 2 + ε₁₂; linarith
  have hxf_lo : 1 / 2 - ε₁₂ ≤ ∑ e ∈ fB, x₀ e := by
    have h := (abs_le.mp hhalf_f).1; change 1 / 2 - ε₁₂ ≤ H.bundleWeight fB; linarith
  have hxf_hi : ∑ e ∈ fB, x₀ e ≤ 1 / 2 + ε₁₂ := by
    have h := (abs_le.mp hhalf_f).2; change H.bundleWeight fB ≤ 1 / 2 + ε₁₂; linarith
  have heBA_ge : 1 / 2 - 2 * ε₁₂ - 2 * ε₁₁ - ε_η ≤ ∑ e ∈ eBA, x₀ e := by
    have hpart_e : eB = eBA ∪ eBB ∪ eBC := by
      ext e; simp only [eBA, eBB, eBC, mem_union, mem_inter]
      constructor
      · intro he
        rcases mem_union.mp (hpart.union_eq ▸ heB_sub_v he) with hAB | hC
        · rcases mem_union.mp hAB with hA | hB
          · exact Or.inl (Or.inl ⟨he, hA⟩)
          · exact Or.inl (Or.inr ⟨he, hB⟩)
        · exact Or.inr ⟨he, hC⟩
      · rintro ((⟨he, _⟩ | ⟨he, _⟩) | ⟨he, _⟩) <;> exact he
    have hd1 : Disjoint eBA eBB := hpart.disjoint_AB.mono inter_subset_right inter_subset_right
    have hd2 : Disjoint (eBA ∪ eBB) eBC :=
      Finset.disjoint_union_left.mpr
        ⟨hpart.disjoint_AC.mono inter_subset_right inter_subset_right,
         hpart.disjoint_BC.mono inter_subset_right inter_subset_right⟩
    have hsum : ∑ e ∈ eB, x₀ e = (∑ e ∈ eBA, x₀ e) + (∑ e ∈ eBB, x₀ e) + ∑ e ∈ eBC, x₀ e := by
      conv_lhs => rw [hpart_e]
      rw [sum_union hd2, sum_union hd1]
    have heBC_le : ∑ e ∈ eBC, x₀ e ≤ ∑ e ∈ C, x₀ e :=
      sum_le_sum_of_subset_of_nonneg inter_subset_right fun e _ _ => hx₀.2.2.1 e
    have heBB_le' : ∑ e ∈ eBB, x₀ e ≤ ε₁₂ := heBB_le
    linarith only [hsum, hxe_lo, heBB_le', heBC_le, hC_le]
  have hfBB_ge : 1 / 2 - 2 * ε₁₂ - 2 * ε₁₁ - ε_η ≤ ∑ e ∈ fBB, x₀ e := by
    have hpart_f : fB = fBA ∪ fBB ∪ fBC := by
      ext e; simp only [fBA, fBB, fBC, mem_union, mem_inter]
      constructor
      · intro he
        rcases mem_union.mp (hpart.union_eq ▸ hfB_sub_v he) with hAB | hC
        · rcases mem_union.mp hAB with hA | hB
          · exact Or.inl (Or.inl ⟨he, hA⟩)
          · exact Or.inl (Or.inr ⟨he, hB⟩)
        · exact Or.inr ⟨he, hC⟩
      · rintro ((⟨he, _⟩ | ⟨he, _⟩) | ⟨he, _⟩) <;> exact he
    have hd1 : Disjoint fBA fBB := hpart.disjoint_AB.mono inter_subset_right inter_subset_right
    have hd2 : Disjoint (fBA ∪ fBB) fBC :=
      Finset.disjoint_union_left.mpr
        ⟨hpart.disjoint_AC.mono inter_subset_right inter_subset_right,
         hpart.disjoint_BC.mono inter_subset_right inter_subset_right⟩
    have hsum : ∑ e ∈ fB, x₀ e = (∑ e ∈ fBA, x₀ e) + (∑ e ∈ fBB, x₀ e) + ∑ e ∈ fBC, x₀ e := by
      conv_lhs => rw [hpart_f]
      rw [sum_union hd2, sum_union hd1]
    have hfBC_le : ∑ e ∈ fBC, x₀ e ≤ ∑ e ∈ C, x₀ e :=
      sum_le_sum_of_subset_of_nonneg inter_subset_right fun e _ _ => hx₀.2.2.1 e
    have hfBA_le' : ∑ e ∈ fBA, x₀ e ≤ ε₁₂ := hfBA_le
    linarith only [hsum, hxf_lo, hfBA_le', hfBC_le, hC_le]
  have hA''_w : (∑ e ∈ A'', x₀ e) + (∑ e ∈ eBA, x₀ e) + (∑ e ∈ fBA, x₀ e) = ∑ e ∈ A, x₀ e := by
    have hcov : A'' ∪ eBA ∪ fBA = A := by
      ext e; simp only [A'', eBA, fBA, mem_union, mem_sdiff, mem_inter]; tauto
    have hd1 : Disjoint A'' eBA := disjoint_sdiff_self_left.mono_right (inter_subset_left.trans subset_union_left)
    have hd2 : Disjoint (A'' ∪ eBA) fBA :=
      Finset.disjoint_union_left.mpr
        ⟨disjoint_sdiff_self_left.mono_right (inter_subset_left.trans subset_union_right),
         hdisj_ef.mono inter_subset_left inter_subset_left⟩
    rw [← sum_union hd1, ← sum_union hd2, hcov]
  have hB''_le : ∑ e ∈ B'', x₀ e ≤ 1 / 2 + 2 * ε₁₂ + 3 * ε₁₁ + 2 * ε_η := by
    have hsub : B'' ∪ fBB ⊆ B := union_subset sdiff_subset inter_subset_right
    have hdisj : Disjoint B'' fBB := disjoint_sdiff_self_left.mono_right (inter_subset_left.trans subset_union_right)
    have hle : (∑ e ∈ B'', x₀ e) + (∑ e ∈ fBB, x₀ e) ≤ ∑ e ∈ B, x₀ e := by
      rw [← sum_union hdisj]
      exact sum_le_sum_of_subset_of_nonneg hsub fun e _ _ => hx₀.2.2.1 e
    linarith only [hle, hB_le, hfBB_ge]
  have hA''_le : ∑ e ∈ A'', x₀ e ≤ 1 / 2 + 2 * ε₁₂ + 3 * ε₁₁ + 2 * ε_η := by
    have hfBA_nn : 0 ≤ ∑ e ∈ fBA, x₀ e := sum_nonneg fun e _ => hx₀.2.2.1 e
    linarith only [hA''_w, hA_le, heBA_ge, hfBA_nn]
  have hA''_ge : 1 / 2 - 2 * ε₁₂ - ε₁₁ ≤ ∑ e ∈ A'', x₀ e := by
    have heBA_le : ∑ e ∈ eBA, x₀ e ≤ ∑ e ∈ eB, x₀ e :=
      sum_le_sum_of_subset_of_nonneg inter_subset_left fun e _ _ => hx₀.2.2.1 e
    have hfBA_le' : ∑ e ∈ fBA, x₀ e ≤ ε₁₂ := hfBA_le
    linarith only [hA''_w, hA_ge, heBA_le, hxe_hi, hfBA_le']
  -- Step 1: Condition on `u, v, w` trees (`μ₁`).
  let P1 : Finset (Sym2 V) → Prop := fun T => IsTreeOn H.E u T ∧ IsTreeOn H.E v T ∧ IsTreeOn H.E w T
  let μ₁ := cond μ P1
  have h3η : 3 * ε_η < 2 := by nlinarith only [hε₁₂_pos, hε₁₂, hε_η]
  have hcond1 := sr_cond_three_trees H hx₀ hμ.1 hμ.2.1 hSR hu hv hw huv hvw huw h3η
  have hP1_ge : 1 - 3 * ε_η / 2 ≤ prob μ P1 := hcond1.1
  have hP1_pos : 0 < prob μ P1 := by linarith only [hP1_ge, h3η]
  have hTree1 : IsSpanningTreeDist H.E μ₁ := hcond1.2.1
  have hSR1 : IsStronglyRayleigh μ₁ := hcond1.2.2.1
  have hShift1 := hcond1.2.2.2
  have hExp1_v : ∀ F : Finset (Sym2 V), F ⊆ cut H.E v →
      (∑ e ∈ F, x₀ e) - 3 * ε_η / 2 ≤ expect μ₁ (fun T => ((F ∩ T).card : ℝ)) ∧
        expect μ₁ (fun T => ((F ∩ T).card : ℝ)) ≤ ∑ e ∈ F, x₀ e := by
    intro F hFv
    have h := hShift1 F (hcut_v_disj_E3.mono_left hFv)
    rwa [expect_card_inter_of_hasMarginals hμ.2.1 (hFv.trans hcut_v_sub_E)] at h
  -- Step 2: Condition on `K_T = 0` (`μ₂`), where `K = Z ∪ C ∪ eBB`.
  let P2 : Finset (Sym2 V) → Prop := fun T => (K ∩ T).card = 0
  let μ₂ := cond μ₁ P2
  have hExp1_K : expect μ₁ (fun T => ((K ∩ T).card : ℝ)) ≤ (306 / 100 : ℝ) * ε := by
    have hd1 : Disjoint Z C := hZ_disj_v.mono_right hpart.C_subset
    have hd2 : Disjoint (Z ∪ C) eBB :=
      Finset.disjoint_union_left.mpr
        ⟨hZ_disj_v.mono_right (inter_subset_right.trans hpart.B_subset),
         hpart.disjoint_BC.symm.mono_right inter_subset_right⟩
    have hK_exp : expect μ₁ (fun T => ((K ∩ T).card : ℝ)) =
        expect μ₁ (fun T => ((Z ∩ T).card : ℝ)) + expect μ₁ (fun T => ((C ∩ T).card : ℝ)) +
          expect μ₁ (fun T => ((eBB ∩ T).card : ℝ)) := by
      rw [expect_card_inter_union_of_disjoint μ₁ hd2, expect_card_inter_union_of_disjoint μ₁ hd1]
    have h1 := (hExp1_v C hpart.C_subset).2
    have h2 := (hExp1_v eBB (inter_subset_right.trans hpart.B_subset)).2
    have heBB_le' : ∑ e ∈ eBB, x₀ e ≤ ε₁₂ := heBB_le
    have hz_le' : expect μ₁ (fun T => ((Z ∩ T).card : ℝ)) ≤ 3 * ε := hz_le
    nlinarith only [hK_exp, hz_le', h1, h2, hC_le, heBB_le', hε₁₁, hε_η, hε₁₂, hε₁₂_pos]
  have hP2_ge : 1 - (306 / 100 : ℝ) * ε ≤ prob μ₁ P2 := by
    linarith only [prob_card_zero_ge_one_sub_expect hTree1.1 K, hExp1_K]
  have hP2_pos : 0 < prob μ₁ P2 := by linarith only [hP2_ge, hε_le]
  have ⟨hTree2, hSR2⟩ := sr_cond_card_zero_spanningTree hTree1 hSR1 K hP2_pos
  have hShift2 : ∀ F, Disjoint K F →
      expect μ₁ (fun T => ((F ∩ T).card : ℝ)) ≤ expect μ₂ (fun T => ((F ∩ T).card : ℝ)) ∧
        expect μ₂ (fun T => ((F ∩ T).card : ℝ)) ≤
          expect μ₁ (fun T => ((F ∩ T).card : ℝ)) + expect μ₁ (fun T => ((K ∩ T).card : ℝ)) :=
    fun F hF => cond_card_zero_expect_bounds hE hTree1 hSR1 hF hP2_pos
  have hP12_eq : prob μ (fun T => P2 T ∧ P1 T) = prob μ P1 * prob μ₁ P2 := by
    rw [prob_congr (Q := fun T => P1 T ∧ P2 T) (fun _ _ => and_comm), prob_and_eq_mul_cond hP1_pos]
  have hP12_ge : (987 / 1000 : ℝ) ≤ prob μ (fun T => P2 T ∧ P1 T) := by
    rw [hP12_eq]
    have hmul := mul_le_mul hP1_ge hP2_ge (by linarith only [hε_le]) (prob_nonneg hμ.1.1 _)
    nlinarith only [hmul, hε₁₂_pos, hε₁₂, hε_η, hε_η_nn]
  have hP12_pos : 0 < prob μ (fun T => P2 T ∧ P1 T) := by linarith only [hP12_ge]
  have hμ₂_eq : μ₂ = cond μ (fun T => P2 T ∧ P1 T) := cond_cond hP12_pos hμ.1.1
  -- Step 3: Condition on `fB_T = 0` (`μ₃`).
  let P3 : Finset (Sym2 V) → Prop := fun T => (fB ∩ T).card = 0
  let μ₃ := cond μ₂ P3
  have hμ₂_supp : ∀ T, μ₂ T ≠ 0 →
      IsTreeOn H.E u T ∧ IsTreeOn H.E v T ∧ IsTreeOn H.E w T ∧
      (Z ∩ T).card = 0 ∧ (C ∩ T).card = 0 ∧ (eBB ∩ T).card = 0 := by
    intro T hT
    have h2 : P2 T ∧ P1 T := by
      rw [hμ₂_eq] at hT; by_contra h; exact hT (by simp [cond, h])
    have hK0 : (K ∩ T).card = 0 := h2.1
    have hZ0 : (Z ∩ T).card = 0 := Nat.eq_zero_of_le_zero (hK0 ▸ card_le_card
      (inter_subset_inter_right (subset_union_left.trans subset_union_left)))
    have hC0 : (C ∩ T).card = 0 := Nat.eq_zero_of_le_zero (hK0 ▸ card_le_card
      (inter_subset_inter_right (subset_union_right.trans subset_union_left)))
    have heBB0 : (eBB ∩ T).card = 0 := Nat.eq_zero_of_le_zero (hK0 ▸ card_le_card
      (inter_subset_inter_right subset_union_right))
    exact ⟨h2.2.1, h2.2.2.1, h2.2.2.2, hZ0, hC0, heBB0⟩
  have hExp2_fB_le : expect μ₂ (fun T => ((fB ∩ T).card : ℝ)) ≤ 1 / 2 + (311 / 100 : ℝ) * ε := by
    have heq : expect μ₂ (fun T => ((fB ∩ T).card : ℝ)) = expect μ₂ (fun T => (((fB \ C) ∩ T).card : ℝ)) := by
      simp only [expect]
      refine sum_congr rfl fun T _ => ?_
      by_cases hT : μ₂ T = 0
      · simp [hT]
      · have hC0 := (hμ₂_supp T hT).2.2.2.2.1
        have hfBC0 : (fBC ∩ T).card = 0 :=
          Nat.eq_zero_of_le_zero (hC0 ▸ card_le_card (inter_subset_inter_right inter_subset_right))
        have hcov : (fB \ C) ∪ fBC = fB := by ext e; simp only [fBC, mem_union, mem_sdiff, mem_inter]; tauto
        have hc : (fB ∩ T).card = ((fB \ C) ∩ T).card + (fBC ∩ T).card := by
          conv_lhs => rw [← hcov]
          rw [union_inter_distrib_right,
            card_union_of_disjoint ((disjoint_sdiff_self_left.mono_right inter_subset_right).mono
              inter_subset_left inter_subset_left)]
        rw [hc, hfBC0, add_zero]
    rw [heq]
    have h1 := (hShift2 (fB \ C) hdisj_K_fBsC).2
    have h2 := (hExp1_v (fB \ C) (sdiff_subset.trans hfB_sub_v)).2
    have hw_le : ∑ e ∈ fB \ C, x₀ e ≤ ∑ e ∈ fB, x₀ e :=
      sum_le_sum_of_subset_of_nonneg sdiff_subset fun e _ _ => hx₀.2.2.1 e
    linarith only [h1, h2, hw_le, hxf_hi, hExp1_K]
  have hP3_ge : 1 / 2 - (311 / 100 : ℝ) * ε ≤ prob μ₂ P3 := by
    linarith only [prob_card_zero_ge_one_sub_expect hTree2.1 fB, hExp2_fB_le]
  have hP3_pos : 0 < prob μ₂ P3 := by linarith only [hP3_ge, hε_le]
  have ⟨hTree3, hSR3⟩ := sr_cond_card_zero_spanningTree hTree2 hSR2 fB hP3_pos
  have hShift3 : ∀ F, Disjoint fB F →
      expect μ₂ (fun T => ((F ∩ T).card : ℝ)) ≤ expect μ₃ (fun T => ((F ∩ T).card : ℝ)) ∧
        expect μ₃ (fun T => ((F ∩ T).card : ℝ)) ≤
          expect μ₂ (fun T => ((F ∩ T).card : ℝ)) + expect μ₂ (fun T => ((fB ∩ T).card : ℝ)) :=
    fun F hF => cond_card_zero_expect_bounds hE hTree2 hSR2 hF hP3_pos
  have hP123_eq : prob μ (fun T => P3 T ∧ (P2 T ∧ P1 T)) =
      prob μ (fun T => P2 T ∧ P1 T) * prob μ₂ P3 := by
    rw [prob_congr (Q := fun T => (P2 T ∧ P1 T) ∧ P3 T) (fun _ _ => and_comm),
      prob_and_eq_mul_cond hP12_pos, ← hμ₂_eq]
  have hP123_ge : (481 / 1000 : ℝ) ≤ prob μ (fun T => P3 T ∧ (P2 T ∧ P1 T)) := by
    rw [hP123_eq]
    have hmul := mul_le_mul hP12_ge hP3_ge (by linarith only [hε_le]) (prob_nonneg hμ.1.1 _)
    nlinarith only [hmul, hε_le]
  have hP123_pos : 0 < prob μ (fun T => P3 T ∧ (P2 T ∧ P1 T)) := by linarith only [hP123_ge]
  have hμ₃_eq : μ₃ = cond μ (fun T => P3 T ∧ (P2 T ∧ P1 T)) := by
    change cond μ₂ P3 = _; rw [hμ₂_eq]; exact cond_cond hP123_pos hμ.1.1
  -- Step 4: Condition on `IsTreeOn H.E (u ∪ v)` (`μ₄`).
  let P4 : Finset (Sym2 V) → Prop := fun T => IsTreeOn H.E (u ∪ v) T
  let μ₄ := cond μ₃ P4
  have hμ₃_supp : ∀ T, μ₃ T ≠ 0 →
      IsTreeOn H.E u T ∧ IsTreeOn H.E v T ∧ IsTreeOn H.E w T ∧
      (Z ∩ T).card = 0 ∧ (C ∩ T).card = 0 ∧ (eBB ∩ T).card = 0 ∧ (fB ∩ T).card = 0 := by
    intro T hT
    have h3 : P3 T ∧ μ₂ T ≠ 0 := by
      by_contra h; apply hT; simp only [μ₃, cond]
      by_cases hP : P3 T
      · have h0 : μ₂ T = 0 := by tauto
        simp [hP, h0]
      · simp [hP]
    obtain ⟨a, b, c, d, e, f⟩ := hμ₂_supp T h3.2
    exact ⟨a, b, c, d, e, f, h3.1⟩
  have hP4_eq_exp : prob μ₃ P4 = expect μ₃ (fun T => ((eBA ∩ T).card : ℝ)) := by
    rw [prob_eq_expect_indicator]
    simp only [expect]
    refine sum_congr rfl fun T _ => ?_
    by_cases hT : μ₃ T = 0
    · simp [hT]
    · obtain ⟨hTu, hTv, _, _, hC0, heBB0, _⟩ := hμ₃_supp T hT
      have ⟨hle, hiff⟩ := bundle_card_le_one_and_isTreeOn_union_iff hE (hTree3.2 T hT)
        (H.nonempty u hu) (H.nonempty v hv) huv hTu hTv
      have heB_eq : (edgesBetween H.E u v ∩ T).card = (eBA ∩ T).card := by
        have hcomm : edgesBetween H.E u v = eB := edgesBetween_comm H.E u v
        rw [hcomm]
        have heBC0 : (eBC ∩ T).card = 0 :=
          Nat.eq_zero_of_le_zero (hC0 ▸ card_le_card (inter_subset_inter_right inter_subset_right))
        have hpart_e : eB = eBA ∪ eBB ∪ eBC := by
          ext e; simp only [eBA, eBB, eBC, mem_union, mem_inter]
          constructor
          · intro he
            rcases mem_union.mp (hpart.union_eq ▸ heB_sub_v he) with hAB | hC
            · rcases mem_union.mp hAB with hA | hB
              · exact Or.inl (Or.inl ⟨he, hA⟩)
              · exact Or.inl (Or.inr ⟨he, hB⟩)
            · exact Or.inr ⟨he, hC⟩
          · rintro ((⟨he, _⟩ | ⟨he, _⟩) | ⟨he, _⟩) <;> exact he
        have hd1 : Disjoint eBA eBB := hpart.disjoint_AB.mono inter_subset_right inter_subset_right
        have hd2 : Disjoint (eBA ∪ eBB) eBC :=
          Finset.disjoint_union_left.mpr
            ⟨hpart.disjoint_AC.mono inter_subset_right inter_subset_right,
             hpart.disjoint_BC.mono inter_subset_right inter_subset_right⟩
        conv_lhs => rw [hpart_e]
        rw [union_inter_distrib_right,
          card_union_of_disjoint (hd2.mono inter_subset_left inter_subset_left),
          union_inter_distrib_right,
          card_union_of_disjoint (hd1.mono inter_subset_left inter_subset_left),
          heBB0, heBC0, add_zero, add_zero]
      rw [heB_eq] at hle hiff
      simp only [P4, hiff]
      by_cases h1 : (eBA ∩ T).card = 1
      · simp [h1]
      · have h0 : (eBA ∩ T).card = 0 := by omega
        simp [h0]
  have hP4_ge : (4995 / 10000 : ℝ) ≤ prob μ₃ P4 := by
    rw [hP4_eq_exp]
    have h1 := (hShift3 eBA hdisj_fB_eBA).1
    have h2 := (hShift2 eBA hdisj_K_eBA).1
    have h3 := (hExp1_v eBA (inter_subset_right.trans hpart.A_subset)).1
    nlinarith only [h1, h2, h3, heBA_ge, hε₁₂_pos, hε₁₂, hε₁₁, hε_η]
  have hP4_pos : 0 < prob μ₃ P4 := by linarith only [hP4_ge]
  have ⟨hTree4, hSR4⟩ := sr_cond_isTreeOn hE hTree3 hSR3
    ((H.nonempty u hu).mono subset_union_left) hP4_pos
  have hShift4 : ∀ F, Disjoint F (edgesIn H.E (u ∪ v)) →
      expect μ₄ (fun T => ((F ∩ T).card : ℝ)) ≤ expect μ₃ (fun T => ((F ∩ T).card : ℝ)) :=
    fun F hF => (cond_isTreeOn_union_expect_bounds hE hTree3 hSR3 (H.nonempty u hu) (H.nonempty v hv)
      huv (fun T hT => ⟨(hμ₃_supp T hT).1, (hμ₃_supp T hT).2.1⟩) hP4_pos hF).2
  let ℰ : Finset (Sym2 V) → Prop := fun T => P4 T ∧ (P3 T ∧ (P2 T ∧ P1 T))
  have hPℰ_eq : prob μ ℰ = prob μ (fun T => P3 T ∧ (P2 T ∧ P1 T)) * prob μ₃ P4 := by
    rw [prob_congr (Q := fun T => (P3 T ∧ (P2 T ∧ P1 T)) ∧ P4 T) (fun _ _ => and_comm),
      prob_and_eq_mul_cond hP123_pos, ← hμ₃_eq]
  have hPℰ_ge : (24 / 100 : ℝ) ≤ prob μ ℰ := by
    rw [hPℰ_eq]
    have hmul := mul_le_mul hP123_ge hP4_ge (by norm_num) (prob_nonneg hμ.1.1 _)
    linarith only [hmul]
  have hPℰ_pos : 0 < prob μ ℰ := by linarith only [hPℰ_ge]
  have hμ₄_eq : μ₄ = cond μ ℰ := by
    change cond μ₃ P4 = _; rw [hμ₃_eq]; exact cond_cond hPℰ_pos hμ.1.1
  -- Step 5: Bound `E_{μ₄}[B''_T] ≤ 0.57` and `0.33 ≤ E_{μ₄}[A''_T] ≤ 0.58` via Corollary 2.19.
  have hcard_WB_μ₂ : ∀ T, μ₂ T ≠ 0 →
      (((W' ∪ B'') ∩ T).card = 2 ↔ (W ∩ T).card + (B' ∩ T).card = 2) := by
    intro T hT
    obtain ⟨_, _, _, hZ0, _, heBB0⟩ := hμ₂_supp T hT
    have hW_c : (W ∩ T).card = (W' ∩ T).card := by
      have hcov : W' ∪ Z = W := sdiff_union_of_subset hZ_sub_W
      conv_lhs => rw [← hcov]
      rw [union_inter_distrib_right,
        card_union_of_disjoint (disjoint_sdiff_self_left.mono inter_subset_left inter_subset_left),
        hZ0, add_zero]
    have hB_c : (B' ∩ T).card = (B'' ∩ T).card := by
      have hcov : B'' ∪ eBB = B' := by
        ext e; simp only [B'', eBB, B', mem_union, mem_sdiff, mem_inter]
        constructor
        · rintro (⟨hB, hnef⟩ | ⟨he, hB⟩)
          · exact ⟨hB, fun hf => hnef (Or.inr hf)⟩
          · exact ⟨hB, Finset.disjoint_left.mp hdisj_ef he⟩
        · rintro ⟨hB, hnf⟩; by_cases he : e ∈ eB
          · exact Or.inr ⟨he, hB⟩
          · exact Or.inl ⟨hB, fun h => h.elim he hnf⟩
      have hd : Disjoint B'' eBB := disjoint_sdiff_self_left.mono_right (inter_subset_left.trans subset_union_left)
      conv_lhs => rw [← hcov]
      rw [union_inter_distrib_right, card_union_of_disjoint (hd.mono inter_subset_left inter_subset_left),
        heBB0, add_zero]
    rw [union_inter_distrib_right,
      card_union_of_disjoint (hdisj_W'_B''.mono inter_subset_left inter_subset_left), hW_c, hB_c]
  have hcard_UA_μ₂ : ∀ T, μ₂ T ≠ 0 →
      (((U' ∪ A') ∩ T).card = 2 ↔ (U ∩ T).card + (A' ∩ T).card = 2) := by
    intro T hT
    obtain ⟨_, _, _, hZ0, _, _⟩ := hμ₂_supp T hT
    have hU_c : (U ∩ T).card = (U' ∩ T).card := by
      have hcov : U' ∪ Z = U := sdiff_union_of_subset hZ_sub_U
      conv_lhs => rw [← hcov]
      rw [union_inter_distrib_right,
        card_union_of_disjoint (disjoint_sdiff_self_left.mono inter_subset_left inter_subset_left),
        hZ0, add_zero]
    rw [union_inter_distrib_right,
      card_union_of_disjoint (hdisj_U'_A'.mono inter_subset_left inter_subset_left), hU_c]
  have hcard_UA''_μ₃ : ∀ T, μ₃ T ≠ 0 →
      (((U' ∪ A'') ∩ T).card = 2 ↔ (U ∩ T).card + (A' ∩ T).card = 2) := by
    intro T hT
    obtain ⟨_, _, _, hZ0, _, _, hfB0⟩ := hμ₃_supp T hT
    have hU_c : (U ∩ T).card = (U' ∩ T).card := by
      have hcov : U' ∪ Z = U := sdiff_union_of_subset hZ_sub_U
      conv_lhs => rw [← hcov]
      rw [union_inter_distrib_right,
        card_union_of_disjoint (disjoint_sdiff_self_left.mono inter_subset_left inter_subset_left),
        hZ0, add_zero]
    have hA_c : (A' ∩ T).card = (A'' ∩ T).card := by
      have hfBA0 : (fBA ∩ T).card = 0 :=
        Nat.eq_zero_of_le_zero (hfB0 ▸ card_le_card (inter_subset_inter_right inter_subset_left))
      have hcov : A'' ∪ fBA = A' := by
        ext e; simp only [A'', fBA, A', mem_union, mem_sdiff, mem_inter]
        constructor
        · rintro (⟨hA, hnef⟩ | ⟨hf, hA⟩)
          · exact ⟨hA, fun he => hnef (Or.inl he)⟩
          · exact ⟨hA, Finset.disjoint_right.mp hdisj_ef hf⟩
        · rintro ⟨hA, hne⟩; by_cases hf : e ∈ fB
          · exact Or.inr ⟨hf, hA⟩
          · exact Or.inl ⟨hA, fun h => h.elim hne hf⟩
      have hd : Disjoint A'' fBA := disjoint_sdiff_self_left.mono_right (inter_subset_left.trans subset_union_right)
      conv_lhs => rw [← hcov]
      rw [union_inter_distrib_right, card_union_of_disjoint (hd.mono inter_subset_left inter_subset_left),
        hfBA0, add_zero]
    rw [union_inter_distrib_right,
      card_union_of_disjoint (hdisj_U'_A''.mono inter_subset_left inter_subset_left), hU_c, hA_c]
  have hμ₃_sub_μ₂ : ∀ T, μ₃ T ≠ 0 → μ₂ T ≠ 0 := fun T hT h0 => hT (by simp [μ₃, cond, h0])
  have hμ₄_sub_μ₃ : ∀ T, μ₄ T ≠ 0 → μ₃ T ≠ 0 := fun T hT h0 => hT (by simp [μ₄, cond, h0])
  -- Corollary 2.19 bounds on `μ₂`, `μ₃`, `μ₄`.
  have hE2_WB := sr_expect_bounds_of_prob_eq hTree2.1 hSR2 (W' ∪ B'') (k := 2) (by omega)
    (δ := (102 / 100 : ℝ) * ε) (by linarith only [hε_le]) (by
      rw [prob_congr hcard_WB_μ₂, hμ₂_eq]
      have h := prob_cond_ge_one_sub_div hμ.1.1 (by norm_num : (0 : ℝ) < 987 / 1000) hP12_ge heq56_w
      have hdiv : ε / (987 / 1000 : ℝ) ≤ (102 / 100 : ℝ) * ε := by linarith only [hε_pos]
      linarith only [h, hdiv])
  have hE3_WB := sr_expect_bounds_of_prob_eq hTree3.1 hSR3 (W' ∪ B'') (k := 2) (by omega)
    (δ := (21 / 10 : ℝ) * ε) (by linarith only [hε_le]) (by
      rw [prob_congr (fun T hT => hcard_WB_μ₂ T (hμ₃_sub_μ₂ T hT)), hμ₃_eq]
      have h := prob_cond_ge_one_sub_div hμ.1.1 (by norm_num : (0 : ℝ) < 481 / 1000) hP123_ge heq56_w
      have hdiv : ε / (481 / 1000 : ℝ) ≤ (21 / 10 : ℝ) * ε := by linarith only [hε_pos]
      linarith only [h, hdiv])
  have hE2_UA' := sr_expect_bounds_of_prob_eq hTree2.1 hSR2 (U' ∪ A') (k := 2) (by omega)
    (δ := (102 / 100 : ℝ) * ε) (by linarith only [hε_le]) (by
      rw [prob_congr hcard_UA_μ₂, hμ₂_eq]
      have h := prob_cond_ge_one_sub_div hμ.1.1 (by norm_num : (0 : ℝ) < 987 / 1000) hP12_ge heq56_u
      have hdiv : ε / (987 / 1000 : ℝ) ≤ (102 / 100 : ℝ) * ε := by linarith only [hε_pos]
      linarith only [h, hdiv])
  have hE3_UA'' := sr_expect_bounds_of_prob_eq hTree3.1 hSR3 (U' ∪ A'') (k := 2) (by omega)
    (δ := (21 / 10 : ℝ) * ε) (by linarith only [hε_le]) (by
      rw [prob_congr hcard_UA''_μ₃, hμ₃_eq]
      have h := prob_cond_ge_one_sub_div hμ.1.1 (by norm_num : (0 : ℝ) < 481 / 1000) hP123_ge heq56_u
      have hdiv : ε / (481 / 1000 : ℝ) ≤ (21 / 10 : ℝ) * ε := by linarith only [hε_pos]
      linarith only [h, hdiv])
  have hE4_UA'' := sr_expect_bounds_of_prob_eq hTree4.1 hSR4 (U' ∪ A'') (k := 2) (by omega)
    (δ := (42 / 10 : ℝ) * ε) (by linarith only [hε_le]) (by
      rw [prob_congr (fun T hT => hcard_UA''_μ₃ T (hμ₄_sub_μ₃ T hT)), hμ₄_eq]
      have h := prob_cond_ge_one_sub_div hμ.1.1 (by norm_num : (0 : ℝ) < 24 / 100) hPℰ_ge heq56_u
      have hdiv : ε / (24 / 100 : ℝ) ≤ (42 / 10 : ℝ) * ε := by linarith only [hε_pos]
      linarith only [h, hdiv])
  -- Upper bound `E_{μ₄}[B''_T] ≤ 0.57`.
  have hE4_B''_le : expect μ₄ (fun T => ((B'' ∩ T).card : ℝ)) ≤ 57 / 100 := by
    have h43 := hShift4 B'' hdisj_Euv_B''
    have hW32 := (hShift3 W' hdisj_fB_W').1
    have h21 := (hShift2 B'' hdisj_K_B'').2
    have h10 := (hExp1_v B'' (sdiff_subset.trans hpart.B_subset)).2
    have hsp2 := expect_card_inter_union_of_disjoint μ₂ hdisj_W'_B''
    have hsp3 := expect_card_inter_union_of_disjoint μ₃ hdisj_W'_B''
    have h2lo : 2 * (1 - (102 / 100 : ℝ) * ε) ≤
        expect μ₂ (fun T => (((W' ∪ B'') ∩ T).card : ℝ)) := by
      have h := hE2_WB.1; push_cast at h; exact h
    have h3hi : expect μ₃ (fun T => (((W' ∪ B'') ∩ T).card : ℝ)) ≤
        2 * (1 + (21 / 10 : ℝ) * ε) + 3 * ((21 / 10 : ℝ) * ε) := by
      have h := hE3_WB.2; push_cast at h; exact h
    nlinarith only [h43, hW32, h21, h10, hsp2, hsp3, h2lo, h3hi, hB''_le, hExp1_K,
      hε₁₂_pos, hε₁₂, hε₁₁, hε_η]
  -- Upper bound `E_{μ₄}[A''_T] ≤ 0.58`.
  have hE4_A''_le : expect μ₄ (fun T => ((A'' ∩ T).card : ℝ)) ≤ 58 / 100 := by
    have h43 := hShift4 A'' hdisj_Euv_A''
    have hU32 := (hShift3 U' hdisj_fB_U').1
    have h21 := (hShift2 A'' hdisj_K_A'').2
    have h10 := (hExp1_v A'' (sdiff_subset.trans hpart.A_subset)).2
    have hA'_split : expect μ₂ (fun T => ((A' ∩ T).card : ℝ)) =
        expect μ₂ (fun T => ((A'' ∩ T).card : ℝ)) + expect μ₂ (fun T => ((fBA ∩ T).card : ℝ)) := by
      have hcov : A'' ∪ fBA = A' := by
        ext e; simp only [A'', fBA, A', mem_union, mem_sdiff, mem_inter]
        constructor
        · rintro (⟨hA, hnef⟩ | ⟨hf, hA⟩)
          · exact ⟨hA, fun he => hnef (Or.inl he)⟩
          · exact ⟨hA, Finset.disjoint_right.mp hdisj_ef hf⟩
        · rintro ⟨hA, hne⟩; by_cases hf : e ∈ fB
          · exact Or.inr ⟨hf, hA⟩
          · exact Or.inl ⟨hA, fun h => h.elim hne hf⟩
      have hd : Disjoint A'' fBA := disjoint_sdiff_self_left.mono_right (inter_subset_left.trans subset_union_right)
      rw [← expect_card_inter_union_of_disjoint μ₂ hd, hcov]
    have hfBA_2 : expect μ₂ (fun T => ((fBA ∩ T).card : ℝ)) ≤ (311 / 100 : ℝ) * ε := by
      have h1 := (hShift2 fBA hdisj_K_fBA).2
      have h2 := (hExp1_v fBA (inter_subset_right.trans hpart.A_subset)).2
      have hfBA_le' : ∑ e ∈ fBA, x₀ e ≤ ε₁₂ := hfBA_le
      linarith only [h1, h2, hfBA_le', hExp1_K]
    have hsp2 := expect_card_inter_union_of_disjoint μ₂ hdisj_U'_A'
    have hsp3 := expect_card_inter_union_of_disjoint μ₃ hdisj_U'_A''
    have h2lo : 2 * (1 - (102 / 100 : ℝ) * ε) ≤
        expect μ₂ (fun T => (((U' ∪ A') ∩ T).card : ℝ)) := by
      have h := hE2_UA'.1; push_cast at h; exact h
    have h3hi : expect μ₃ (fun T => (((U' ∪ A'') ∩ T).card : ℝ)) ≤
        2 * (1 + (21 / 10 : ℝ) * ε) + 3 * ((21 / 10 : ℝ) * ε) := by
      have h := hE3_UA''.2; push_cast at h; exact h
    nlinarith only [h43, hU32, h21, h10, hA'_split, hfBA_2, hsp2, hsp3, h2lo, h3hi,
      hA''_le, hExp1_K, hε₁₂_pos, hε₁₂, hε₁₁, hε_η]
  -- Lower bound `0.33 ≤ E_{μ₄}[A''_T]`.
  have hE4_A''_ge : (33 / 100 : ℝ) ≤ expect μ₄ (fun T => ((A'' ∩ T).card : ℝ)) := by
    have hU43 := hShift4 U' hdisj_Euv_U'
    have h32 := (hShift3 A'' hdisj_fB_A'').1
    have h21 := (hShift2 A'' hdisj_K_A'').1
    have h10 := (hExp1_v A'' (sdiff_subset.trans hpart.A_subset)).1
    have hsp3 := expect_card_inter_union_of_disjoint μ₃ hdisj_U'_A''
    have hsp4 := expect_card_inter_union_of_disjoint μ₄ hdisj_U'_A''
    have h3hi : expect μ₃ (fun T => (((U' ∪ A'') ∩ T).card : ℝ)) ≤
        2 * (1 + (21 / 10 : ℝ) * ε) + 3 * ((21 / 10 : ℝ) * ε) := by
      have h := hE3_UA''.2; push_cast at h; exact h
    have h4lo : 2 * (1 - (42 / 10 : ℝ) * ε) ≤
        expect μ₄ (fun T => (((U' ∪ A'') ∩ T).card : ℝ)) := by
      have h := hE4_UA''.1; push_cast at h; exact h
    nlinarith only [hU43, h32, h21, h10, hsp3, hsp4, h3hi, h4lo, hA''_ge,
      hε₁₂_pos, hε₁₂, hε₁₁, hε_η]
  -- Step 6: Finish via `lemma_5_27_finish`.
  have hsupp_ℰ : ∀ T, cond μ ℰ T ≠ 0 →
      IsTreeOn H.E u T ∧ IsTreeOn H.E v T ∧ IsTreeOn H.E w T ∧ IsTreeOn H.E (u ∪ v) T ∧
      (C ∩ T).card = 0 ∧ ((H.topBundle v u ∩ B) ∩ T).card = 0 ∧ (H.topBundle v w ∩ T).card = 0 := by
    intro T hT
    have h4 : P4 T ∧ μ₃ T ≠ 0 := by
      rw [← hμ₄_eq] at hT
      by_contra h; apply hT; simp only [μ₄, cond]
      by_cases hP : P4 T
      · have h0 : μ₃ T = 0 := by tauto
        simp [hP, h0]
      · simp [hP]
    obtain ⟨hTu, hTv, hTw, _, hC0, heBB0, hfB0⟩ := hμ₃_supp T h4.2
    exact ⟨hTu, hTv, hTw, h4.1, hC0, heBB0, hfB0⟩
  have hfin := lemma_5_27_finish hμ hu hv huv hvw huw hpart
    (c₀ := 24 / 100) (b_hi := 57 / 100) (by norm_num) hPℰ_ge
    (hμ₄_eq ▸ hSR4) hsupp_ℰ (by norm_num)
    (hμ₄_eq ▸ hE4_B''_le) (hμ₄_eq ▸ hE4_A''_ge)
    (by rw [← hμ₄_eq]; linarith only [hE4_A''_le]) heq56_u heq56_w
  linarith only [hfin, hε_le]

end MetricTSP.TwoOneOne

end -- public section
