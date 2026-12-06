module

public import MetricTSP.TwoOneOne.Defs

import MetricTSP.TwoOneOne.SRCond
import MetricTSP.TwoOneOne.ExpBounds
import MetricTSP.TwoOneOne.Lemma521
import MetricTSP.TwoOneOne.Lemma527Setup
import MetricTSP.TwoOneOne.Lemma527SmallZ
import MetricTSP.Hierarchy.Basic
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
# Case 2 (`z ≥ 1 - 3 ε`) of Lemma 5.27 (`lem:222`)

Formalization of the omitted second case of **Lemma 5.27** (`lem:222`,
`probabilistic-app.tex:387`): when `1 - 3 ε ≤ E[Z_T | u, v, w trees]`, we condition in order on:
1. `u, v, w` trees (`μ₁`),
2. `u ∪ w` tree, i.e., `Z_T = 1` (`μ₂`, probability `z ≥ 1 - 3 ε`),
3. `(C ∪ (e ∩ B))_T = 0` (`μ₃`, probability `≥ 1 - 0.06 ε`),
4. `u ∪ v` tree, i.e., `(e ∩ A)_T = 1` (`μ₄`, probability `≥ 0.487`), which automatically forces
   `f_T = 0` by `bundle_vw_card_zero_of_trees` (no cycle `u - v - w - u`).

Every step preserves SR spanning tree distributions (`sr_cond_three_trees`, `sr_cond_isTreeOn`,
`sr_cond_card_zero_spanningTree`). Moreover, conditioning on `u ∪ w` and `u ∪ v` trees can only
decrease `E[A''_T]` and `E[B''_T]`, immediately giving `E_{μ₄}[A''_T], E_{μ₄}[B''_T] ≤ 0.51`,
while Corollary 2.19 at `k = 1` on `(U' ∪ A'')_T` before and after step 4 gives
`E_{μ₄}[A''_T] ≥ 0.33`. Applying `lemma_5_27_finish` yields
`prob222Happy H μ u v w ≥ 0.48 * 0.49 * 0.237 - 2 ε ≥ 0.047 ≥ 0.01`.
See `corrections/paper.md`, "Lemma 5.27, the case of large `Z_T`".
-/

public section

namespace MetricTSP.TwoOneOne

open Finset

/-- **Case 2** (`1 - 3 ε ≤ z`) of **Lemma 5.27** (`lem:222`, omitted at `probabilistic-app.tex:387`):
assuming Eq. (56) with `ε = 20 ε₁₂` and `1 - 3 ε ≤ E[Z_T | u, v, w trees]`, we have
`0.01 ≤ prob222Happy H μ u v w`. -/
theorem lemma_5_27_case_large_z {V : Type} [Fintype V] [DecidableEq V]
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
    (hz_ge : 1 - 3 * (20 * ε₁₂) ≤
      expect (cond μ fun T => IsTreeOn H.E u T ∧ IsTreeOn H.E v T ∧ IsTreeOn H.E w T)
        (fun T => (((cut H.E u ∩ cut H.E w) ∩ T).card : ℝ))) :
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
  let A'' := A \ (eB ∪ fB)
  let B'' := B \ (eB ∪ fB)
  let U := cut H.E u \ eB
  let W := cut H.E w \ fB
  let U' := U \ Z
  let K₂ := C ∪ eBB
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
  have hU_disj_v : Disjoint U (cut H.E v) := disjoint_cut_sdiff_bundle_cut H.E huv
  have hcut_v_disj_E3 : Disjoint (cut H.E v) (edgesIn H.E u ∪ edgesIn H.E v ∪ edgesIn H.E w) :=
    Finset.disjoint_union_right.mpr
      ⟨Finset.disjoint_union_right.mpr
        ⟨disjoint_cut_edgesIn_of_disjoint H.E huv.symm, disjoint_cut_edgesIn_self H.E v⟩,
       disjoint_cut_edgesIn_of_disjoint H.E hvw⟩
  have hcut_v_disj_Euw : Disjoint (cut H.E v) (edgesIn H.E (u ∪ w)) := by
    rw [edgesIn_union_of_disjoint H.E huw]
    refine Finset.disjoint_union_right.mpr ⟨?_, ?_⟩
    · exact Finset.disjoint_union_right.mpr
        ⟨disjoint_cut_edgesIn_of_disjoint H.E huv.symm, disjoint_cut_edgesIn_of_disjoint H.E hvw⟩
    · rw [← hZ_eq]; exact hZ_disj_v.symm
  have hcut_v_sub_E : cut H.E v ⊆ H.E := cut_subset H.E v
  have hdisj_K₂_A'' : Disjoint K₂ A'' :=
    Finset.disjoint_union_left.mpr
      ⟨hpart.disjoint_AC.symm.mono_right sdiff_subset,
       hpart.disjoint_AB.symm.mono inter_subset_right sdiff_subset⟩
  have hdisj_K₂_B'' : Disjoint K₂ B'' :=
    Finset.disjoint_union_left.mpr
      ⟨hpart.disjoint_BC.symm.mono_right sdiff_subset,
       disjoint_sdiff_self_right.mono_left (inter_subset_left.trans subset_union_left)⟩
  have hdisj_K₂_eBA : Disjoint K₂ eBA :=
    Finset.disjoint_union_left.mpr
      ⟨hpart.disjoint_AC.symm.mono_right inter_subset_right,
       hpart.disjoint_AB.symm.mono inter_subset_right inter_subset_right⟩
  have hdisj_U'_A' : Disjoint U' A' := hU_disj_v.mono sdiff_subset (sdiff_subset.trans hpart.A_subset)
  have hdisj_U'_A'' : Disjoint U' A'' := hU_disj_v.mono sdiff_subset (sdiff_subset.trans hpart.A_subset)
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
  -- Weight bounds on `A, B, C, eBA, A'', B''`.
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
  have hμ₁_supp : ∀ T, μ₁ T ≠ 0 → P1 T := fun T hT => by
    by_contra h; exact hT (by simp [μ₁, cond, h])
  -- Step 2: Condition on `IsTreeOn H.E (u ∪ w)` (`μ₂`), i.e. `Z_T = 1`.
  let P2 : Finset (Sym2 V) → Prop := fun T => IsTreeOn H.E (u ∪ w) T
  let μ₂ := cond μ₁ P2
  have hP2_eq_exp : prob μ₁ P2 = expect μ₁ (fun T => ((Z ∩ T).card : ℝ)) := by
    rw [prob_eq_expect_indicator]
    simp only [expect]
    refine sum_congr rfl fun T _ => ?_
    by_cases hT : μ₁ T = 0
    · simp [hT]
    · have ⟨hTu, _, hTw⟩ := hμ₁_supp T hT
      have ⟨hle, hiff⟩ := bundle_card_le_one_and_isTreeOn_union_iff hE (hTree1.2 T hT)
        (H.nonempty u hu) (H.nonempty w hw) huw hTu hTw
      rw [← hZ_eq] at hle hiff
      simp only [P2, hiff]
      by_cases h1 : (Z ∩ T).card = 1
      · simp [h1]
      · have h0 : (Z ∩ T).card = 0 := by omega
        simp [h0]
  have hP2_ge : 1 - 3 * ε ≤ prob μ₁ P2 := by
    rw [hP2_eq_exp]; exact hz_ge
  have hP2_pos : 0 < prob μ₁ P2 := by linarith only [hP2_ge, hε_le]
  have ⟨hTree2, hSR2⟩ := sr_cond_isTreeOn hE hTree1 hSR1
    ((H.nonempty u hu).mono subset_union_left) hP2_pos
  have hShift2 : ∀ F : Finset (Sym2 V), F ⊆ cut H.E v →
      expect μ₁ (fun T => ((F ∩ T).card : ℝ)) - 3 * ε ≤ expect μ₂ (fun T => ((F ∩ T).card : ℝ)) ∧
        expect μ₂ (fun T => ((F ∩ T).card : ℝ)) ≤ expect μ₁ (fun T => ((F ∩ T).card : ℝ)) := by
    intro F hFv
    have h := cond_isTreeOn_union_expect_bounds hE hTree1 hSR1 (H.nonempty u hu) (H.nonempty w hw)
      huw (fun T hT => ⟨(hμ₁_supp T hT).1, (hμ₁_supp T hT).2.2⟩) hP2_pos
      (hcut_v_disj_Euw.mono_left hFv)
    rw [← hZ_eq] at h
    exact ⟨by linarith only [h.1, hP2_eq_exp, hP2_ge], h.2⟩
  have hP12_eq : prob μ (fun T => P2 T ∧ P1 T) = prob μ P1 * prob μ₁ P2 := by
    rw [prob_congr (Q := fun T => P1 T ∧ P2 T) (fun _ _ => and_comm), prob_and_eq_mul_cond hP1_pos]
  have hP12_pos : 0 < prob μ (fun T => P2 T ∧ P1 T) := by rw [hP12_eq]; exact mul_pos hP1_pos hP2_pos
  have hμ₂_eq : μ₂ = cond μ (fun T => P2 T ∧ P1 T) := cond_cond hP12_pos hμ.1.1
  -- Step 3: Condition on `(K₂ ∩ T).card = 0` (`μ₃`), where `K₂ = C ∪ eBB`.
  let P3 : Finset (Sym2 V) → Prop := fun T => (K₂ ∩ T).card = 0
  let μ₃ := cond μ₂ P3
  have hExp2_K₂ : expect μ₂ (fun T => ((K₂ ∩ T).card : ℝ)) ≤ (6 / 100 : ℝ) * ε := by
    have hd : Disjoint C eBB := hpart.disjoint_BC.symm.mono_right inter_subset_right
    have hsp := expect_card_inter_union_of_disjoint μ₂ hd
    have hC2 := (hShift2 C hpart.C_subset).2
    have hC1 := (hExp1_v C hpart.C_subset).2
    have he2 := (hShift2 eBB (inter_subset_right.trans hpart.B_subset)).2
    have he1 := (hExp1_v eBB (inter_subset_right.trans hpart.B_subset)).2
    have heBB_le' : ∑ e ∈ eBB, x₀ e ≤ ε₁₂ := heBB_le
    nlinarith only [hsp, hC2, hC1, he2, he1, hC_le, heBB_le', hε₁₁, hε_η, hε₁₂, hε₁₂_pos]
  have hP3_ge : 1 - (6 / 100 : ℝ) * ε ≤ prob μ₂ P3 := by
    linarith only [prob_card_zero_ge_one_sub_expect hTree2.1 K₂, hExp2_K₂]
  have hP3_pos : 0 < prob μ₂ P3 := by linarith only [hP3_ge, hε_le]
  have ⟨hTree3, hSR3⟩ := sr_cond_card_zero_spanningTree hTree2 hSR2 K₂ hP3_pos
  have hShift3 : ∀ F, Disjoint K₂ F →
      expect μ₂ (fun T => ((F ∩ T).card : ℝ)) ≤ expect μ₃ (fun T => ((F ∩ T).card : ℝ)) ∧
        expect μ₃ (fun T => ((F ∩ T).card : ℝ)) ≤
          expect μ₂ (fun T => ((F ∩ T).card : ℝ)) + expect μ₂ (fun T => ((K₂ ∩ T).card : ℝ)) :=
    fun F hF => cond_card_zero_expect_bounds hE hTree2 hSR2 hF hP3_pos
  have hP123_eq : prob μ (fun T => P3 T ∧ (P2 T ∧ P1 T)) =
      prob μ P1 * prob μ₁ P2 * prob μ₂ P3 := by
    rw [prob_congr (Q := fun T => (P2 T ∧ P1 T) ∧ P3 T) (fun _ _ => and_comm),
      prob_and_eq_mul_cond hP12_pos, ← hμ₂_eq, hP12_eq]
  have hP123_ge : (987 / 1000 : ℝ) ≤ prob μ (fun T => P3 T ∧ (P2 T ∧ P1 T)) := by
    rw [hP123_eq]
    have h12 : (1 - 3 * ε_η / 2) * (1 - 3 * ε) ≤ prob μ P1 * prob μ₁ P2 :=
      mul_le_mul hP1_ge hP2_ge (by linarith only [hε_le]) (prob_nonneg hμ.1.1 _)
    have h123 := mul_le_mul h12 hP3_ge (by linarith only [hε_le])
      (mul_nonneg (prob_nonneg hμ.1.1 _) (prob_nonneg hTree1.1 _))
    have ha : (9879 / 10000 : ℝ) ≤ (1 - 3 * ε_η / 2) * (1 - 3 * ε) := by
      nlinarith only [hε₁₂_pos, hε₁₂, hε_η, hε_η_nn]
    have hb : (9997 / 10000 : ℝ) ≤ 1 - (6 / 100 : ℝ) * ε := by linarith only [hε_le]
    nlinarith only [h123, ha, hb]
  have hP123_pos : 0 < prob μ (fun T => P3 T ∧ (P2 T ∧ P1 T)) := by linarith only [hP123_ge]
  have hμ₃_eq : μ₃ = cond μ (fun T => P3 T ∧ (P2 T ∧ P1 T)) := by
    change cond μ₂ P3 = _; rw [hμ₂_eq]; exact cond_cond hP123_pos hμ.1.1
  have hμ₃_supp : ∀ T, μ₃ T ≠ 0 →
      IsTreeOn H.E u T ∧ IsTreeOn H.E v T ∧ IsTreeOn H.E w T ∧ IsTreeOn H.E (u ∪ w) T ∧
      (C ∩ T).card = 0 ∧ (eBB ∩ T).card = 0 := by
    intro T hT
    have h3 : P3 T ∧ (P2 T ∧ P1 T) := by
      rw [hμ₃_eq] at hT; by_contra h; exact hT (by simp [cond, h])
    have hC0 : (C ∩ T).card = 0 := Nat.eq_zero_of_le_zero (h3.1 ▸ card_le_card
      (inter_subset_inter_right subset_union_left))
    have heBB0 : (eBB ∩ T).card = 0 := Nat.eq_zero_of_le_zero (h3.1 ▸ card_le_card
      (inter_subset_inter_right subset_union_right))
    exact ⟨h3.2.2.1, h3.2.2.2.1, h3.2.2.2.2, h3.2.1, hC0, heBB0⟩
  -- Step 4: Condition on `IsTreeOn H.E (u ∪ v)` (`μ₄`), which automatically forces `fB_T = 0`.
  let P4 : Finset (Sym2 V) → Prop := fun T => IsTreeOn H.E (u ∪ v) T
  let μ₄ := cond μ₃ P4
  have hP4_eq_exp : prob μ₃ P4 = expect μ₃ (fun T => ((eBA ∩ T).card : ℝ)) := by
    rw [prob_eq_expect_indicator]
    simp only [expect]
    refine sum_congr rfl fun T _ => ?_
    by_cases hT : μ₃ T = 0
    · simp [hT]
    · obtain ⟨hTu, hTv, _, _, hC0, heBB0⟩ := hμ₃_supp T hT
      have ⟨hle, hiff⟩ := bundle_card_le_one_and_isTreeOn_union_iff hE (hTree3.2 T hT)
        (H.nonempty u hu) (H.nonempty v hv) huv hTu hTv
      have heB_eq : (edgesBetween H.E u v ∩ T).card = (eBA ∩ T).card := by
        rw [edgesBetween_comm H.E u v]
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
        change (eB ∩ T).card = _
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
  have hP4_ge : (487 / 1000 : ℝ) ≤ prob μ₃ P4 := by
    rw [hP4_eq_exp]
    have h32 := (hShift3 eBA hdisj_K₂_eBA).1
    have h21 := (hShift2 eBA (inter_subset_right.trans hpart.A_subset)).1
    have h10 := (hExp1_v eBA (inter_subset_right.trans hpart.A_subset)).1
    nlinarith only [h32, h21, h10, heBA_ge, hε₁₂_pos, hε₁₂, hε₁₁, hε_η]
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
  have hPℰ_ge : (48 / 100 : ℝ) ≤ prob μ ℰ := by
    rw [hPℰ_eq]
    have hmul := mul_le_mul hP123_ge hP4_ge (by norm_num) (prob_nonneg hμ.1.1 _)
    linarith only [hmul]
  have hPℰ_pos : 0 < prob μ ℰ := by linarith only [hPℰ_ge]
  have hμ₄_eq : μ₄ = cond μ ℰ := by
    change cond μ₃ P4 = _; rw [hμ₃_eq]; exact cond_cond hPℰ_pos hμ.1.1
  have hμ₄_supp : ∀ T, μ₄ T ≠ 0 →
      IsTreeOn H.E u T ∧ IsTreeOn H.E v T ∧ IsTreeOn H.E w T ∧ IsTreeOn H.E (u ∪ w) T ∧
      IsTreeOn H.E (u ∪ v) T ∧ (C ∩ T).card = 0 ∧ (eBB ∩ T).card = 0 ∧ (fB ∩ T).card = 0 := by
    intro T hT
    have h4 : P4 T ∧ μ₃ T ≠ 0 := by
      by_contra h; apply hT; simp only [μ₄, cond]
      by_cases hP : P4 T
      · have h0 : μ₃ T = 0 := by tauto
        simp [hP, h0]
      · simp [hP]
    obtain ⟨hTu, hTv, hTw, hTuw, hC0, heBB0⟩ := hμ₃_supp T h4.2
    have hfB0 : (fB ∩ T).card = 0 :=
      bundle_vw_card_zero_of_trees hE (hTree4.2 T hT) (H.nonempty u hu) (H.nonempty v hv)
        huv hvw huw hTu hTv hTuw h4.1
    exact ⟨hTu, hTv, hTw, hTuw, h4.1, hC0, heBB0, hfB0⟩
  -- Step 5: Expectation bounds under `μ₄`.
  have hE4_B''_le : expect μ₄ (fun T => ((B'' ∩ T).card : ℝ)) ≤ 51 / 100 := by
    have h43 := hShift4 B'' hdisj_Euv_B''
    have h32 := (hShift3 B'' hdisj_K₂_B'').2
    have h21 := (hShift2 B'' (sdiff_subset.trans hpart.B_subset)).2
    have h10 := (hExp1_v B'' (sdiff_subset.trans hpart.B_subset)).2
    nlinarith only [h43, h32, h21, h10, hExp2_K₂, hB''_le, hε₁₂_pos, hε₁₂, hε₁₁, hε_η]
  have hE4_A''_le : expect μ₄ (fun T => ((A'' ∩ T).card : ℝ)) ≤ 51 / 100 := by
    have h43 := hShift4 A'' hdisj_Euv_A''
    have h32 := (hShift3 A'' hdisj_K₂_A'').2
    have h21 := (hShift2 A'' (sdiff_subset.trans hpart.A_subset)).2
    have h10 := (hExp1_v A'' (sdiff_subset.trans hpart.A_subset)).2
    nlinarith only [h43, h32, h21, h10, hExp2_K₂, hA''_le, hε₁₂_pos, hε₁₂, hε₁₁, hε_η]
  -- Lower bound `0.33 ≤ E_{μ₄}[A''_T]` via Corollary 2.19 at `k = 1` on `U' ∪ A'` / `U' ∪ A''`.
  have hcard_UA'_μ₃ : ∀ T, μ₃ T ≠ 0 →
      (((U' ∪ A') ∩ T).card = 1 ↔ (U ∩ T).card + (A' ∩ T).card = 2) := by
    intro T hT
    obtain ⟨hTu, _, hTw, hTuw, _, _⟩ := hμ₃_supp T hT
    have hZ1 : (Z ∩ T).card = 1 := by
      rw [hZ_eq]
      exact (bundle_card_le_one_and_isTreeOn_union_iff hE (hTree3.2 T hT)
        (H.nonempty u hu) (H.nonempty w hw) huw hTu hTw).2.mp hTuw
    have hU_c : (U ∩ T).card = (U' ∩ T).card + 1 := by
      have hcov : U' ∪ Z = U := sdiff_union_of_subset hZ_sub_U
      conv_lhs => rw [← hcov]
      rw [union_inter_distrib_right,
        card_union_of_disjoint (disjoint_sdiff_self_left.mono inter_subset_left inter_subset_left), hZ1]
    rw [union_inter_distrib_right,
      card_union_of_disjoint (hdisj_U'_A'.mono inter_subset_left inter_subset_left), hU_c]
    omega
  have hcard_UA''_μ₄ : ∀ T, μ₄ T ≠ 0 →
      (((U' ∪ A'') ∩ T).card = 1 ↔ (U ∩ T).card + (A' ∩ T).card = 2) := by
    intro T hT
    obtain ⟨hTu, _, hTw, hTuw, _, _, _, hfB0⟩ := hμ₄_supp T hT
    have hZ1 : (Z ∩ T).card = 1 := by
      rw [hZ_eq]
      exact (bundle_card_le_one_and_isTreeOn_union_iff hE (hTree4.2 T hT)
        (H.nonempty u hu) (H.nonempty w hw) huw hTu hTw).2.mp hTuw
    have hU_c : (U ∩ T).card = (U' ∩ T).card + 1 := by
      have hcov : U' ∪ Z = U := sdiff_union_of_subset hZ_sub_U
      conv_lhs => rw [← hcov]
      rw [union_inter_distrib_right,
        card_union_of_disjoint (disjoint_sdiff_self_left.mono inter_subset_left inter_subset_left), hZ1]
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
    omega
  have hE3_UA' := sr_expect_bounds_of_prob_eq hTree3.1 hSR3 (U' ∪ A') (k := 1) le_rfl
    (δ := (102 / 100 : ℝ) * ε) (by linarith only [hε_le]) (by
      rw [prob_congr hcard_UA'_μ₃, hμ₃_eq]
      have h := prob_cond_ge_one_sub_div hμ.1.1 (by norm_num : (0 : ℝ) < 987 / 1000) hP123_ge heq56_u
      have hdiv : ε / (987 / 1000 : ℝ) ≤ (102 / 100 : ℝ) * ε := by linarith only [hε_pos]
      linarith only [h, hdiv])
  have hE4_UA'' := sr_expect_bounds_of_prob_eq hTree4.1 hSR4 (U' ∪ A'') (k := 1) le_rfl
    (δ := (21 / 10 : ℝ) * ε) (by linarith only [hε_le]) (by
      rw [prob_congr hcard_UA''_μ₄, hμ₄_eq]
      have h := prob_cond_ge_one_sub_div hμ.1.1 (by norm_num : (0 : ℝ) < 48 / 100) hPℰ_ge heq56_u
      have hdiv : ε / (48 / 100 : ℝ) ≤ (21 / 10 : ℝ) * ε := by linarith only [hε_pos]
      linarith only [h, hdiv])
  have hE4_A''_ge : (33 / 100 : ℝ) ≤ expect μ₄ (fun T => ((A'' ∩ T).card : ℝ)) := by
    have hU43 := hShift4 U' hdisj_Euv_U'
    have h32 := (hShift3 A'' hdisj_K₂_A'').1
    have h21 := (hShift2 A'' (sdiff_subset.trans hpart.A_subset)).1
    have h10 := (hExp1_v A'' (sdiff_subset.trans hpart.A_subset)).1
    have hsub : U' ∪ A'' ⊆ U' ∪ A' := union_subset_union subset_rfl
      (sdiff_subset_sdiff subset_rfl subset_union_left)
    have hmono := expect_card_inter_le_of_subset hTree3.1 hsub
    have hsp3 := expect_card_inter_union_of_disjoint μ₃ hdisj_U'_A''
    have hsp4 := expect_card_inter_union_of_disjoint μ₄ hdisj_U'_A''
    have h3hi : expect μ₃ (fun T => (((U' ∪ A') ∩ T).card : ℝ)) ≤
        1 * (1 + (102 / 100 : ℝ) * ε) + 3 * ((102 / 100 : ℝ) * ε) := by
      have h := hE3_UA'.2; push_cast at h; exact h
    have h4lo : 1 * (1 - (21 / 10 : ℝ) * ε) ≤
        expect μ₄ (fun T => (((U' ∪ A'') ∩ T).card : ℝ)) := by
      have h := hE4_UA''.1; push_cast at h; exact h
    nlinarith only [hU43, h32, h21, h10, hmono, hsp3, hsp4, h3hi, h4lo, hA''_ge,
      hε₁₂_pos, hε₁₂, hε₁₁, hε_η]
  -- Step 6: Finish via `lemma_5_27_finish`.
  have hsupp_ℰ : ∀ T, cond μ ℰ T ≠ 0 →
      IsTreeOn H.E u T ∧ IsTreeOn H.E v T ∧ IsTreeOn H.E w T ∧ IsTreeOn H.E (u ∪ v) T ∧
      (C ∩ T).card = 0 ∧ ((H.topBundle v u ∩ B) ∩ T).card = 0 ∧ (H.topBundle v w ∩ T).card = 0 := by
    intro T hT
    obtain ⟨hTu, hTv, hTw, _, hTuv, hC0, heBB0, hfB0⟩ := hμ₄_supp T (hμ₄_eq.symm ▸ hT)
    exact ⟨hTu, hTv, hTw, hTuv, hC0, heBB0, hfB0⟩
  have hfin := lemma_5_27_finish hμ hu hv huv hvw huw hpart
    (c₀ := 48 / 100) (b_hi := 51 / 100) (by norm_num) hPℰ_ge
    (hμ₄_eq ▸ hSR4) hsupp_ℰ (by norm_num)
    (hμ₄_eq ▸ hE4_B''_le) (hμ₄_eq ▸ hE4_A''_ge)
    (by rw [← hμ₄_eq]; linarith only [hE4_A''_le]) heq56_u heq56_w
  linarith only [hfin, hε_le]

end MetricTSP.TwoOneOne

end -- public section
