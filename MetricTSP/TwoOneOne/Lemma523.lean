module

public import MetricTSP.TwoOneOne.Defs
public import MetricTSP.GoodEdges.Defs

import MetricTSP.TwoOneOne.SRCond
import MetricTSP.TwoOneOne.ExpBounds
import MetricTSP.TwoOneOne.HoeffdingBounds
import MetricTSP.TwoOneOne.Contract
import MetricTSP.TwoOneOne.Lemma521
import MetricTSP.TwoOneOne.LemmaA1
import MetricTSP.GoodEdges.Lemma515
import MetricTSP.Hierarchy.Basic
import MetricTSP.Prelim.StronglyRayleigh
import MetricTSP.Gurvits.UpDownTruncation
import MetricTSP.MaxFlow.SRBounds
import MetricTSP.Cited.Proofs.MaxEntropy
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Lemma 5.23 (`lem:one-of-two-211`)

Formalization of **Lemma 5.23** (`lem:one-of-two-211`, `probabilistic.tex:351–355`,
`probabilistic-app.tex:178–209`): for two (2-2) good half top edge bundles `e = (v, u)` and
`f = (v, w)` incident to a cut `v ∈ 𝒜(S)` in a degree cut `S ∈ ℋ`, with degree partitioning
`(A, B, C)` of `δ(v)` such that `x(e ∩ B) ≤ ε_{1/2}` and `x(f ∩ B) ≤ ε_{1/2}`, at least one of
`e, f` is 2-1-1 happy with respect to `v` with probability at least `0.005 ε_{1/2}^2`.

Departure from the paper:
1. The printed statement omits an upper bound on `ε_{1/2}`, and its proof assumes `ε_{1/2} ≤ 0.001`,
   at which `ε_{1/2} + 3 ε_η / 2 > 1/1000` violates Lemma 2.27's strict bound. We require
   `ε_{1/2} ≤ 1/2000` (satisfied in Section 7 where `ε_{1/2} = 1/5000`), so that after
   conditioning on `u, v, w` being trees, the marginals of `e, f` lie within
   `ε_{1/2} + 3 ε_η / 2 < 1/1000` of `1/2`, as required by Lemma 2.27 (`lem:crossingcorrelation`).
   See `corrections/paper.md`, "Lemma 5.23, the bound on `ε_{1/2}`".
2. At `probabilistic-app.tex:205–208`, Lemma 2.21 (`thm:rayleigh_expectconstprob`) at `k = 1` and
   `q = 1.91` yields only `0.49 · 1.91 e^{-1.91} (1 - 1.91/2)^{0.91} ≈ 0.00824 < 0.01`. We instead
   bound `P[X ≤ 1]` directly from Hoeffding's Theorem 2.15 (`bs_prob_le_one_of_mean_le`, giving
   `P[X ≤ 1] ≥ 1 - (1.92 / 2)^2 = 0.0784`). Multiplying by `P[f_T = 0 ∧ u, v, w trees] ≥ 0.498`
   yields `P_μ[(A \ e)_T + U_T ≤ 1] ≥ 0.038 > 5 ε_{1/2}`, feeding Lemma A.1. See
   `corrections/paper.md`, "Lemma 5.23, the use of Lemma 2.21".
-/

public section

namespace MetricTSP

open Finset TwoOneOne

/-! ### Private helpers for Lemma 5.23 -/

private lemma disjoint_edgesBetween_of_disjoint {V : Type} [DecidableEq V]
    (E : Finset (Sym2 V)) {u v w : Finset V} (huv : Disjoint u v) (_hvw : Disjoint v w)
    (huw : Disjoint u w) :
    Disjoint (edgesBetween E v u) (edgesBetween E v w) := by
  rw [Finset.disjoint_left]
  intro e he hf
  induction e using Sym2.ind with
  | _ a b =>
    rw [mem_edgesBetween] at he hf
    rcases he.2 with ⟨hav, hbu⟩ | ⟨hbv, hau⟩ <;> rcases hf.2 with ⟨hav', hbw⟩ | ⟨hbv', haw⟩
    · exact Finset.disjoint_left.mp huw hbu hbw
    · exact Finset.disjoint_left.mp huv hbu hbv'
    · exact Finset.disjoint_left.mp huv hau hav'
    · exact Finset.disjoint_left.mp huw hau haw

private lemma expect_cond_le_div {ι : Type} [Fintype ι] [DecidableEq ι]
    {ν : Finset ι → ℝ} (hprob : IsProbMeasure ν) {Q : Finset ι → Prop}
    (hQ : 0 < prob ν Q) {g : Finset ι → ℝ} (hg : ∀ T, 0 ≤ g T) :
    expect (cond ν Q) g ≤ expect ν g / prob ν Q := by
  classical
  have hrew : expect (cond ν Q) g =
      expect ν (fun T => if Q T then g T else 0) / prob ν Q := by
    unfold expect cond
    rw [Finset.sum_div]
    refine sum_congr rfl fun T _ => by by_cases h : Q T <;> simp [h, div_mul_eq_mul_div]
  rw [hrew]
  refine div_le_div_of_nonneg_right ?_ (le_of_lt hQ)
  unfold expect
  refine sum_le_sum fun T _ => ?_
  by_cases h : Q T
  · simp [h]
  · simp only [h, ↓reduceIte, mul_zero]
    exact mul_nonneg (hprob.1 T) (hg T)

/-- One symmetric half of Lemma 5.23: assuming `E_ν[U_T | f_T = 0] ≤ E_ν[U_T] + 0.405` under
`ν = cond μ (u, v, w are trees)`, deduce `P_μ[(A \ e)_T + U_T ≤ 1] ≥ 5 ε₁₂` and conclude by
`lemma_A_1_of_balanced` that `e = (v, u)` is 2-1-1 happy with probability `≥ 0.005 ε₁₂^2`. -/
private lemma lemma_5_23_one_side {V : Type} [Fintype V] [DecidableEq V]
    {x₀ : Sym2 V → ℝ} {u₀ v₀ : V} {ε_η ε₁₁ ε₁₂ : ℝ}
    {H : Hierarchy x₀ u₀ v₀ ε_η} {μ : Finset (Sym2 V) → ℝ}
    {v u w : Finset V} {A B C : Finset (Sym2 V)}
    (hx₀ : IsHeldKarpFeasible x₀) (hμ : IsMaxEntropyDist H.E x₀ μ)
    (hε₁₂_pos : 0 < ε₁₂) (hε₁₂ : ε₁₂ ≤ 1 / 2000)
    (hε₁₁_nn : 0 ≤ ε₁₁) (hε₁₁ : 12 * ε₁₁ ≤ ε₁₂)
    (hε_η_nn : 0 ≤ ε_η) (hε_η : ε_η ≤ ε₁₂ ^ 2)
    (hv : v ∈ H.cuts) (hu : u ∈ H.cuts) (_hw : w ∈ H.cuts)
    (hvu : Disjoint v u) (hvw : Disjoint v w) (huw : Disjoint u w)
    (hpart : IsBalancedCutPartition H ε₁₁ v A B C)
    (he_half : IsHalfEdge H ε₁₂ v u) (hf_half : IsHalfEdge H ε₁₂ v w)
    (h515_u : (4 / 10 : ℝ) * ε₁₂ ≤
      prob (cond μ fun T => IsTreeOn H.E v T ∧ IsTreeOn H.E u T)
        (fun T => ((cut H.E v \ H.topBundle v u) ∩ T).card +
          ((cut H.E u \ H.topBundle v u) ∩ T).card ≤ 2))
    (heB : ∑ e ∈ B ∩ H.topBundle v u, x₀ e ≤ ε₁₂)
    (hfB : ∑ e ∈ B ∩ H.topBundle v w, x₀ e ≤ ε₁₂)
    (hP_ge : 1 - 3 * ε_η / 2 ≤
      prob μ (fun T => IsTreeOn H.E u T ∧ IsTreeOn H.E v T ∧ IsTreeOn H.E w T))
    (hTree_ν : IsSpanningTreeDist H.E
      (cond μ fun T => IsTreeOn H.E u T ∧ IsTreeOn H.E v T ∧ IsTreeOn H.E w T))
    (hSR_ν : IsStronglyRayleigh
      (cond μ fun T => IsTreeOn H.E u T ∧ IsTreeOn H.E v T ∧ IsTreeOn H.E w T))
    (hExp_ν_le : ∀ F : Finset (Sym2 V), F ⊆ H.E →
      Disjoint F (edgesIn H.E u ∪ edgesIn H.E v ∪ edgesIn H.E w) →
      expect (cond μ fun T => IsTreeOn H.E u T ∧ IsTreeOn H.E v T ∧ IsTreeOn H.E w T)
        (fun T => ((F ∩ T).card : ℝ)) ≤ ∑ e ∈ F, x₀ e)
    (hcorr_u :
      expect (cond (cond μ fun T => IsTreeOn H.E u T ∧ IsTreeOn H.E v T ∧ IsTreeOn H.E w T)
          fun T => (H.topBundle v w ∩ T).card = 0)
        (fun T => (((cut H.E u \ H.topBundle v u) ∩ T).card : ℝ)) ≤
      expect (cond μ fun T => IsTreeOn H.E u T ∧ IsTreeOn H.E v T ∧ IsTreeOn H.E w T)
        (fun T => (((cut H.E u \ H.topBundle v u) ∩ T).card : ℝ)) + 405 / 1000) :
    (5 / 1000 : ℝ) * ε₁₂ ^ 2 ≤ prob211Happy H μ A B C v u := by
  have hη_small : ε_η ≤ ε₁₂ / 2000 := by nlinarith only [hε₁₂_pos, hε₁₂, hε_η]
  let P : Finset (Sym2 V) → Prop := fun T =>
    IsTreeOn H.E u T ∧ IsTreeOn H.E v T ∧ IsTreeOn H.E w T
  let ν := cond μ P
  let eB := H.topBundle v u
  let fB := H.topBundle v w
  let U := cut H.E u \ eB
  let A_rem := (A \ eB) \ fB
  have heB_eq : eB = cut H.E v ∩ cut H.E u :=
    (cut_inter_cut_eq_edgesBetween_of_disjoint H.E hvu).symm
  have hfB_eq : fB = cut H.E v ∩ cut H.E w :=
    (cut_inter_cut_eq_edgesBetween_of_disjoint H.E hvw).symm
  have heB_sub_v : eB ⊆ cut H.E v := heB_eq ▸ inter_subset_left
  have heB_sub_u : eB ⊆ cut H.E u := heB_eq ▸ inter_subset_right
  have hfB_sub_v : fB ⊆ cut H.E v := hfB_eq ▸ inter_subset_left
  have hdisj_ef : Disjoint eB fB :=
    disjoint_edgesBetween_of_disjoint H.E hvu.symm hvw huw
  have hdisj_cut_v_in : Disjoint (cut H.E v) (edgesIn H.E u ∪ edgesIn H.E v ∪ edgesIn H.E w) :=
    Finset.disjoint_union_right.mpr
      ⟨Finset.disjoint_union_right.mpr
        ⟨disjoint_cut_edgesIn_of_disjoint H.E hvu, disjoint_cut_edgesIn_self H.E v⟩,
       disjoint_cut_edgesIn_of_disjoint H.E hvw⟩
  have hdisj_cut_u_in : Disjoint (cut H.E u) (edgesIn H.E u ∪ edgesIn H.E v ∪ edgesIn H.E w) :=
    Finset.disjoint_union_right.mpr
      ⟨Finset.disjoint_union_right.mpr
        ⟨disjoint_cut_edgesIn_self H.E u, disjoint_cut_edgesIn_of_disjoint H.E hvu.symm⟩,
       disjoint_cut_edgesIn_of_disjoint H.E huw⟩
  have hdisj_Ae_U : Disjoint (A \ eB) U := by
    rw [Finset.disjoint_left]; intro e h1 h2
    exact (mem_sdiff.mp h1).2
      (heB_eq ▸ mem_inter.mpr ⟨hpart.A_subset (mem_sdiff.mp h1).1, (mem_sdiff.mp h2).1⟩)
  -- Weight bounds.
  have hx_nn : ∀ e, 0 ≤ x₀ e := fun e => hx₀.2.2.1 e
  have hxe_lo : 1 / 2 - ε₁₂ ≤ ∑ e ∈ eB, x₀ e := by
    have := (abs_le.mp he_half).1; dsimp only [Hierarchy.bundleWeight] at this; linarith only [this]
  have hxf_lo : 1 / 2 - ε₁₂ ≤ ∑ e ∈ fB, x₀ e := by
    have := (abs_le.mp hf_half).1; dsimp only [Hierarchy.bundleWeight] at this; linarith only [this]
  have hxf_hi : ∑ e ∈ fB, x₀ e ≤ 1 / 2 + ε₁₂ := by
    have := (abs_le.mp hf_half).2; dsimp only [Hierarchy.bundleWeight] at this; linarith only [this]
  have hC_le : ∑ e ∈ C, x₀ e ≤ 2 * ε₁₁ + ε_η := hpart.weight_C_le hv
  have hA_le : ∑ e ∈ A, x₀ e ≤ 1 + ε₁₁ + ε_η := hpart.weight_A_le hx₀ hv
  have hU_le : ∑ e ∈ U, x₀ e ≤ 3 / 2 + ε₁₂ + ε_η := by
    have hcut_u : ∑ e ∈ cut H.E u, x₀ e ≤ 2 + ε_η := H.nearMinCut u hu
    have hsp : (∑ e ∈ U, x₀ e) + ∑ e ∈ eB, x₀ e = ∑ e ∈ cut H.E u, x₀ e := by
      rw [← sum_union disjoint_sdiff_self_left, sdiff_union_of_subset heB_sub_u]
    linarith only [hsp, hcut_u, hxe_lo]
  -- Lower bound `x(A ∩ eB)` and `x(A ∩ fB)`, hence upper bound `x(A_rem)`.
  have hbundle_A_ge : ∀ S : Finset (Sym2 V), S ⊆ cut H.E v →
      1 / 2 - ε₁₂ ≤ ∑ e ∈ S, x₀ e → ∑ e ∈ B ∩ S, x₀ e ≤ ε₁₂ →
      1 / 2 - 2 * ε₁₂ - 2 * ε₁₁ - ε_η ≤ ∑ e ∈ A ∩ S, x₀ e := by
    intro S hSv hS_lo hBS
    have hcov : ((A ∩ S) ∪ (B ∩ S)) ∪ (C ∩ S) = S := by
      rw [← union_inter_distrib_right, ← union_inter_distrib_right, hpart.union_eq,
        inter_eq_right.mpr hSv]
    have hsum : (∑ e ∈ A ∩ S, x₀ e) + (∑ e ∈ B ∩ S, x₀ e) + ∑ e ∈ C ∩ S, x₀ e = ∑ e ∈ S, x₀ e := by
      rw [← sum_union (hpart.disjoint_AB.mono inter_subset_left inter_subset_left),
        ← sum_union (Finset.disjoint_union_left.mpr
          ⟨hpart.disjoint_AC.mono inter_subset_left inter_subset_left,
           hpart.disjoint_BC.mono inter_subset_left inter_subset_left⟩),
        hcov]
    have hCS : ∑ e ∈ C ∩ S, x₀ e ≤ ∑ e ∈ C, x₀ e :=
      sum_le_sum_of_subset_of_nonneg inter_subset_left fun e _ _ => hx_nn e
    linarith only [hsum, hS_lo, hBS, hCS, hC_le]
  have hAe_ge := hbundle_A_ge eB heB_sub_v hxe_lo heB
  have hAf_ge := hbundle_A_ge fB hfB_sub_v hxf_lo hfB
  have hArem_le : ∑ e ∈ A_rem, x₀ e ≤ 225 / 100000 := by
    have hdisj1 : Disjoint (A ∩ eB) (A ∩ fB) :=
      hdisj_ef.mono inter_subset_right inter_subset_right
    have hdisj2 : Disjoint A_rem ((A ∩ eB) ∪ (A ∩ fB)) := by
      rw [Finset.disjoint_left]; intro e h1 h2
      rcases mem_sdiff.mp h1 with ⟨h1', hnf⟩
      rcases mem_sdiff.mp h1' with ⟨_, hne⟩
      rcases mem_union.mp h2 with he | hf
      · exact hne (mem_inter.mp he).2
      · exact hnf (mem_inter.mp hf).2
    have hcov : A_rem ∪ ((A ∩ eB) ∪ (A ∩ fB)) = A := by
      ext e; simp only [A_rem, mem_union, mem_sdiff, mem_inter]
      by_cases he : e ∈ eB <;> by_cases hf : e ∈ fB <;> simp [he, hf]
    have hsum : (∑ e ∈ A_rem, x₀ e) + (∑ e ∈ A ∩ eB, x₀ e) + ∑ e ∈ A ∩ fB, x₀ e =
        ∑ e ∈ A, x₀ e := by
      have h1 : (∑ e ∈ A_rem, x₀ e) + ∑ e ∈ (A ∩ eB) ∪ (A ∩ fB), x₀ e = ∑ e ∈ A, x₀ e := by
        rw [← sum_union hdisj2, hcov]
      rw [sum_union hdisj1] at h1; linarith only [h1]
    linarith only [hsum, hA_le, hAe_ge, hAf_ge, hε₁₁, hη_small, hε₁₂]
  -- Condition `ν` on `fB_T = 0` (`ν₁`).
  have hExp_ν_fB : expect ν (fun T => ((fB ∩ T).card : ℝ)) ≤ 1 / 2 + ε₁₂ := by
    have h := hExp_ν_le fB (hfB_sub_v.trans (cut_subset H.E v))
      (hdisj_cut_v_in.mono_left hfB_sub_v)
    linarith only [h, hxf_hi]
  have hPf0_ge : (499 / 1000 : ℝ) ≤ prob ν (fun T => (fB ∩ T).card = 0) := by
    have h := one_sub_expect_le_prob_card_zero hTree_ν.1 fB
    linarith only [h, hExp_ν_fB, hε₁₂]
  have hPf0_pos : 0 < prob ν (fun T => (fB ∩ T).card = 0) := by linarith only [hPf0_ge]
  let ν₁ := cond ν fun T => (fB ∩ T).card = 0
  have hTree_ν₁ : IsSpanningTreeDist H.E ν₁ := isSpanningTreeDist_cond hTree_ν hPf0_pos
  have hSR_ν₁ : IsStronglyRayleigh ν₁ :=
    (sr_cond_card_zero_spanningTree hTree_ν hSR_ν fB hPf0_pos).2
  -- Bound `E_{ν₁}[((A \ eB) ∪ U)_T] ≤ 192 / 100`.
  have hE1_Ae_eq : expect ν₁ (fun T => (((A \ eB) ∩ T).card : ℝ)) =
      expect ν₁ (fun T => ((A_rem ∩ T).card : ℝ)) := by
    unfold expect
    refine sum_congr rfl fun T _ => ?_
    dsimp only
    by_cases h0 : ν₁ T = 0
    · simp [h0]
    · have hf0 : (fB ∩ T).card = 0 := by
        by_contra hne; apply h0; dsimp only [ν₁, cond]; rw [ite_eq_right]; exact fun h => absurd h hne
      have hcard : ((A \ eB) ∩ T).card = (A_rem ∩ T).card := by
        have hcov : A_rem ∪ ((A \ eB) ∩ fB) = A \ eB := sdiff_union_inter (A \ eB) fB
        have hf0' : (((A \ eB) ∩ fB) ∩ T).card = 0 :=
          Nat.eq_zero_of_le_zero (hf0 ▸ card_le_card (inter_subset_inter_right inter_subset_right))
        conv_lhs => rw [← hcov]
        rw [union_inter_distrib_right,
          card_union_of_disjoint ((disjoint_sdiff_inter (A \ eB) fB).mono inter_subset_left inter_subset_left),
          hf0', add_zero]
      rw [hcard]
  have hE1_Ae_le : expect ν₁ (fun T => (((A \ eB) ∩ T).card : ℝ)) ≤ 5 / 1000 := by
    rw [hE1_Ae_eq]
    have hdiv := expect_cond_le_div hTree_ν.1 hPf0_pos
      (g := fun T => ((A_rem ∩ T).card : ℝ)) (fun _ => Nat.cast_nonneg _)
    have hExp_ν_Arem : expect ν (fun T => ((A_rem ∩ T).card : ℝ)) ≤ 225 / 100000 := by
      have hsub : A_rem ⊆ cut H.E v := (sdiff_subset.trans sdiff_subset).trans hpart.A_subset
      have h := hExp_ν_le A_rem (hsub.trans (cut_subset H.E v)) (hdisj_cut_v_in.mono_left hsub)
      linarith only [h, hArem_le]
    have hrat : expect ν (fun T => ((A_rem ∩ T).card : ℝ)) / prob ν (fun T => (fB ∩ T).card = 0) ≤
        5 / 1000 := by
      rw [div_le_iff₀ hPf0_pos]
      nlinarith only [hExp_ν_Arem, hPf0_ge]
    linarith only [hdiv, hrat]
  have hE1_U_le : expect ν₁ (fun T => ((U ∩ T).card : ℝ)) ≤ 1906 / 1000 := by
    have hExp_ν_U : expect ν (fun T => ((U ∩ T).card : ℝ)) ≤ 3 / 2 + ε₁₂ + ε_η := by
      have h := hExp_ν_le U (sdiff_subset.trans (cut_subset H.E u))
        (hdisj_cut_u_in.mono_left sdiff_subset)
      linarith only [h, hU_le]
    linarith only [hcorr_u, hExp_ν_U, hε₁₂, hη_small]
  have hE1_sum_le : expect ν₁ (fun T => ((((A \ eB) ∪ U) ∩ T).card : ℝ)) ≤ 192 / 100 := by
    rw [expect_card_inter_union_of_disjoint ν₁ hdisj_Ae_U]
    linarith only [hE1_Ae_le, hE1_U_le]
  -- Apply Hoeffding (`bs_prob_le_one_of_mean_le`) under `ν₁`.
  have hP1_le1 : (78 / 1000 : ℝ) ≤ prob ν₁ (fun T => (((A \ eB) ∪ U) ∩ T).card ≤ 1) := by
    obtain ⟨hX, _, hX_law⟩ := sr_card_isBernoulliSum hTree_ν₁.1 hSR_ν₁ ((A \ eB) ∪ U)
    have h := bs_prob_le_one_of_mean_le hX (q_hi := 192 / 100) (by norm_num) (by norm_num) hE1_sum_le
    rw [hX_law (· ≤ 1)] at h
    linarith only [h]
  -- Lift `P_{ν₁}[(A \ eB) ∪ U ≤ 1] ≥ 0.078` back to `μ`.
  have hP_pos : 0 < prob μ P := by linarith only [hP_ge, hη_small, hε₁₂]
  have hPfP_eq : prob μ (fun T => (fB ∩ T).card = 0 ∧ P T) =
      prob μ P * prob ν (fun T => (fB ∩ T).card = 0) := by
    have hcomm : prob μ (fun T => (fB ∩ T).card = 0 ∧ P T) =
        prob μ (fun T => P T ∧ (fB ∩ T).card = 0) := prob_congr fun _ _ => and_comm
    rw [hcomm, prob_and_eq_mul_cond hP_pos]
  have hPfP_ge : (498 / 1000 : ℝ) ≤ prob μ (fun T => (fB ∩ T).card = 0 ∧ P T) := by
    rw [hPfP_eq]
    have hmul := mul_le_mul hP_ge hPf0_ge (by norm_num) (by linarith only [hP_ge, hη_small, hε₁₂])
    nlinarith only [hmul, hη_small, hε₁₂]
  have hPfP_pos : 0 < prob μ (fun T => (fB ∩ T).card = 0 ∧ P T) := by linarith only [hPfP_ge]
  have hν₁_eq : ν₁ = cond μ (fun T => (fB ∩ T).card = 0 ∧ P T) := cond_cond hPfP_pos hμ.1.1
  have hAV_le1 : 5 * ε₁₂ ≤ prob μ (fun T => ((A \ eB) ∩ T).card + (U ∩ T).card ≤ 1) := by
    have h1 : prob μ (fun T => (fB ∩ T).card = 0 ∧ P T) *
          prob ν₁ (fun T => (((A \ eB) ∪ U) ∩ T).card ≤ 1) ≤
        prob μ (fun T => ((A \ eB) ∩ T).card + (U ∩ T).card ≤ 1) := by
      rw [hν₁_eq, prob_cond_eq_div, mul_div_cancel₀ _ (ne_of_gt hPfP_pos)]
      refine prob_mono hμ.1.1 fun T ⟨hcard, _⟩ => ?_
      rw [union_inter_distrib_right,
        card_union_of_disjoint (hdisj_Ae_U.mono inter_subset_left inter_subset_left)] at hcard
      exact hcard
    have h2 := mul_le_mul hPfP_ge hP1_le1 (by norm_num) (by linarith only [hPfP_ge])
    linarith only [h1, h2, hε₁₂]
  -- Finish via `lemma_A_1_of_balanced`.
  exact lemma_A_1_of_balanced hx₀ hμ hε₁₂_pos (by linarith only [hε₁₂]) hε₁₁_nn hε₁₁ hε_η_nn hε_η
    hv hu hvu hpart he_half h515_u heB hAV_le1

/-! ### Lemma 5.23 (`lem:one-of-two-211`) -/

/-- Symmetric balanced-partition version of Lemma 5.23 (`lem:one-of-two-211`), taking the `≤ 2`
half of Lemma 5.15 for `(v, u)` and `(v, w)` as explicit hypotheses. See `corrections/paper.md`,
"Lemma 5.23, the bound on `ε_{1/2}`" and "Lemma 5.23, the use of Lemma 2.21". -/
theorem lemma_5_23_of_balanced {V : Type} [Fintype V] [DecidableEq V]
    {x₀ : Sym2 V → ℝ} {u₀ v₀ : V} {ε_η ε₁₁ ε₁₂ : ℝ}
    {H : Hierarchy x₀ u₀ v₀ ε_η} {μ : Finset (Sym2 V) → ℝ}
    {v u w : Finset V} {A B C : Finset (Sym2 V)}
    (hx₀ : IsHeldKarpFeasible x₀) (hμ : IsMaxEntropyDist H.E x₀ μ)
    (hε₁₂_pos : 0 < ε₁₂) (hε₁₂ : ε₁₂ ≤ 1 / 2000)
    (hε₁₁_nn : 0 ≤ ε₁₁) (hε₁₁ : 12 * ε₁₁ ≤ ε₁₂)
    (hε_η_nn : 0 ≤ ε_η) (hε_η : ε_η ≤ ε₁₂ ^ 2)
    (hv : v ∈ H.cuts) (hu : u ∈ H.cuts) (hw : w ∈ H.cuts)
    (hvu : Disjoint v u) (hvw : Disjoint v w) (huw : Disjoint u w)
    (hpart : IsBalancedCutPartition H ε₁₁ v A B C)
    (he_half : IsHalfEdge H ε₁₂ v u) (hf_half : IsHalfEdge H ε₁₂ v w)
    (h515_u : (4 / 10 : ℝ) * ε₁₂ ≤
      prob (cond μ fun T => IsTreeOn H.E v T ∧ IsTreeOn H.E u T)
        (fun T => ((cut H.E v \ H.topBundle v u) ∩ T).card +
          ((cut H.E u \ H.topBundle v u) ∩ T).card ≤ 2))
    (h515_w : (4 / 10 : ℝ) * ε₁₂ ≤
      prob (cond μ fun T => IsTreeOn H.E v T ∧ IsTreeOn H.E w T)
        (fun T => ((cut H.E v \ H.topBundle v w) ∩ T).card +
          ((cut H.E w \ H.topBundle v w) ∩ T).card ≤ 2))
    (heB : ∑ e ∈ B ∩ H.topBundle v u, x₀ e ≤ ε₁₂)
    (hfB : ∑ e ∈ B ∩ H.topBundle v w, x₀ e ≤ ε₁₂) :
    (5 / 1000 : ℝ) * ε₁₂ ^ 2 ≤ prob211Happy H μ A B C v u ∨
      (5 / 1000 : ℝ) * ε₁₂ ^ 2 ≤ prob211Happy H μ A B C v w := by
  have hE : ∀ e ∈ H.E, ¬ e.IsDiag := fun _ he => H.mem_E_not_isDiag he
  have hSR_μ : IsStronglyRayleigh μ := maxEntropyIsSR V H.E x₀ μ hE hμ
  have hη_small : ε_η ≤ ε₁₂ / 2000 := by nlinarith only [hε₁₂_pos, hε₁₂, hε_η]
  let P : Finset (Sym2 V) → Prop := fun T =>
    IsTreeOn H.E u T ∧ IsTreeOn H.E v T ∧ IsTreeOn H.E w T
  let ν := cond μ P
  obtain ⟨hP_ge, hTree_ν, hSR_ν, hExp_ν_raw⟩ :=
    sr_cond_three_trees H hx₀ hμ.1 hμ.2.1 hSR_μ hu hv hw hvu.symm hvw huw
      (by linarith only [hη_small, hε₁₂])
  have hExp_ν : ∀ F : Finset (Sym2 V), F ⊆ H.E →
      Disjoint F (edgesIn H.E u ∪ edgesIn H.E v ∪ edgesIn H.E w) →
      (∑ e ∈ F, x₀ e) - 3 * ε_η / 2 ≤ expect ν (fun T => ((F ∩ T).card : ℝ)) ∧
        expect ν (fun T => ((F ∩ T).card : ℝ)) ≤ ∑ e ∈ F, x₀ e := fun F hFE hF => by
    have h := hExp_ν_raw F hF
    rw [expect_card_inter_of_hasMarginals hμ.2.1 hFE] at h; exact h
  have hν_trees : ∀ T, ν T ≠ 0 → IsTreeOn H.E u T ∧ IsTreeOn H.E v T ∧ IsTreeOn H.E w T := by
    intro T hT
    by_contra h; apply hT; simp [ν, cond, P, h]
  have hdisj_cut_v_in : Disjoint (cut H.E v) (edgesIn H.E u ∪ edgesIn H.E v ∪ edgesIn H.E w) :=
    Finset.disjoint_union_right.mpr
      ⟨Finset.disjoint_union_right.mpr
        ⟨disjoint_cut_edgesIn_of_disjoint H.E hvu, disjoint_cut_edgesIn_self H.E v⟩,
       disjoint_cut_edgesIn_of_disjoint H.E hvw⟩
  have heB_comm : edgesBetween H.E u v = H.topBundle v u := edgesBetween_comm H.E u v
  have heB_sub_v : H.topBundle v u ⊆ cut H.E v := by
    change edgesBetween H.E v u ⊆ cut H.E v
    rw [← cut_inter_cut_eq_edgesBetween_of_disjoint H.E hvu]; exact inter_subset_left
  have hfB_sub_v : H.topBundle v w ⊆ cut H.E v := by
    change edgesBetween H.E v w ⊆ cut H.E v
    rw [← cut_inter_cut_eq_edgesBetween_of_disjoint H.E hvw]; exact inter_subset_left
  have he_marg : |expect ν (fun T => ((edgesBetween H.E u v ∩ T).card : ℝ)) - 1 / 2| < 9 / 10000 := by
    rw [heB_comm]
    have h := hExp_ν (H.topBundle v u) (heB_sub_v.trans (cut_subset H.E v))
      (hdisj_cut_v_in.mono_left heB_sub_v)
    have hhalf := abs_le.mp he_half
    dsimp only [Hierarchy.bundleWeight] at hhalf
    rw [abs_lt]; constructor <;> linarith only [h.1, h.2, hhalf.1, hhalf.2, hε₁₂, hη_small]
  have hf_marg : |expect ν (fun T => ((edgesBetween H.E v w ∩ T).card : ℝ)) - 1 / 2| < 9 / 10000 := by
    change |expect ν (fun T => ((H.topBundle v w ∩ T).card : ℝ)) - 1 / 2| < 9 / 10000
    have h := hExp_ν (H.topBundle v w) (hfB_sub_v.trans (cut_subset H.E v))
      (hdisj_cut_v_in.mono_left hfB_sub_v)
    have hhalf := abs_le.mp hf_half
    dsimp only [Hierarchy.bundleWeight] at hhalf
    rw [abs_lt]; constructor <;> linarith only [h.1, h.2, hhalf.1, hhalf.2, hε₁₂, hη_small]
  have h227 := lemma_2_27_bundles hE hTree_ν hSR_ν (H.nonempty u hu) (H.nonempty v hv)
    (H.nonempty w hw) hvu.symm hvw huw
    (fun T hT => (hν_trees T hT).1) (fun T hT => (hν_trees T hT).2.1)
    (fun T hT => (hν_trees T hT).2.2) he_marg hf_marg (by norm_num)
  dsimp only at h227
  rw [heB_comm] at h227
  have h227' :
      expect (cond ν fun T => (H.topBundle v u ∩ T).card = 0)
        (fun T => (((cut H.E w \ H.topBundle v w) ∩ T).card : ℝ)) +
      expect (cond ν fun T => (H.topBundle v w ∩ T).card = 0)
        (fun T => (((cut H.E u \ H.topBundle v u) ∩ T).card : ℝ)) ≤
      expect ν (fun T => (((cut H.E w \ H.topBundle v w) ∩ T).card : ℝ)) +
      expect ν (fun T => (((cut H.E u \ H.topBundle v u) ∩ T).card : ℝ)) + 81 / 100 := h227
  by_cases hcase :
      expect (cond ν fun T => (H.topBundle v w ∩ T).card = 0)
        (fun T => (((cut H.E u \ H.topBundle v u) ∩ T).card : ℝ)) ≤
      expect ν (fun T => (((cut H.E u \ H.topBundle v u) ∩ T).card : ℝ)) + 405 / 1000
  · exact Or.inl (lemma_5_23_one_side hx₀ hμ hε₁₂_pos hε₁₂ hε₁₁_nn hε₁₁ hε_η_nn hε_η
      hv hu hw hvu hvw huw hpart he_half hf_half h515_u heB hfB hP_ge hTree_ν hSR_ν
      (fun F hFE hF => (hExp_ν F hFE hF).2) hcase)
  · have hcase_w :
        expect (cond ν fun T => (H.topBundle v u ∩ T).card = 0)
          (fun T => (((cut H.E w \ H.topBundle v w) ∩ T).card : ℝ)) ≤
        expect ν (fun T => (((cut H.E w \ H.topBundle v w) ∩ T).card : ℝ)) + 405 / 1000 := by
      linarith only [h227', hcase]
    -- Reorder `P` from `(u, v, w)` to `(w, v, u)` to reuse `lemma_5_23_one_side`.
    let P' : Finset (Sym2 V) → Prop := fun T =>
      IsTreeOn H.E w T ∧ IsTreeOn H.E v T ∧ IsTreeOn H.E u T
    have hPP' : ∀ T, P T ↔ P' T := fun T => by simp only [P, P']; tauto
    have hprob_eq : prob μ P' = prob μ P := prob_congr fun T _ => (hPP' T).symm
    have hν_eq : cond μ P' = ν := by
      ext T; dsimp only [ν, cond]; rw [hprob_eq]
      by_cases h : P T <;> simp [h, (hPP' T).mp, mt (hPP' T).mpr]
    refine Or.inr (lemma_5_23_one_side hx₀ hμ hε₁₂_pos hε₁₂ hε₁₁_nn hε₁₁ hε_η_nn hε_η
      hv hw hu hvw hvu huw.symm hpart hf_half he_half h515_w hfB heB
      (hprob_eq.symm ▸ hP_ge) (hν_eq.symm ▸ hTree_ν) (hν_eq.symm ▸ hSR_ν) ?_ (hν_eq.symm ▸ hcase_w))
    intro F hFE hF
    rw [hν_eq]
    have hF' : Disjoint F (edgesIn H.E u ∪ edgesIn H.E v ∪ edgesIn H.E w) := by
      have heq : edgesIn H.E u ∪ edgesIn H.E v ∪ edgesIn H.E w =
          edgesIn H.E w ∪ edgesIn H.E v ∪ edgesIn H.E u := by ac_rfl
      rw [heq]; exact hF
    exact (hExp_ν F hFE hF').2

/-- **Lemma 5.23** (`lem:one-of-two-211`, `probabilistic.tex:351–355`,
`probabilistic-app.tex:178–209`): for two (2-2) good half top edge bundles `e = (v, u)` and
`f = (v, w)` in a degree cut `S ∈ ℋ`, with degree partitioning `(A, B, C)` of `δ(v)` satisfying
`x(e ∩ B) ≤ ε_{1/2}` and `x(f ∩ B) ≤ ε_{1/2}`, if `0 < ε_{1/2} ≤ 1/2000`, `12 ε_{1/1} ≤ ε_{1/2}`,
and `ε_η ≤ ε_{1/2}^2`, then at least one of `e, f` is 2-1-1 happy with respect to `v` with
probability at least `0.005 ε_{1/2}^2`.

Departure from the paper: adds `ε_{1/2} ≤ 1/2000` so that the marginals of `e, f` after tree
conditioning lie within `1/1000` of `1/2` for Lemma 2.27 (the proof's `ε_{1/2} ≤ 0.001` does not
suffice), and replaces the Lemma 2.21 bound at `probabilistic-app.tex:205–208` (which gives below
`0.01`) with Hoeffding's Theorem 2.15 (`bs_prob_le_one_of_mean_le`). See `corrections/paper.md`,
"Lemma 5.23, the bound on `ε_{1/2}`" and "Lemma 5.23, the use of Lemma 2.21". -/
theorem lemma_5_23 {V : Type} [Fintype V] [DecidableEq V]
    {x₀ : Sym2 V → ℝ} {u₀ v₀ : V} {ε_η ε₁₁ ε₁₂ : ℝ}
    {H : Hierarchy x₀ u₀ v₀ ε_η} {μ : Finset (Sym2 V) → ℝ}
    {S v u w : Finset V} {A B C : Finset (Sym2 V)}
    (hx₀ : IsHeldKarpFeasible x₀) (hμ : IsMaxEntropyDist H.E x₀ μ)
    (hε₁₂_pos : 0 < ε₁₂) (hε₁₂ : ε₁₂ ≤ 1 / 2000)
    (hε₁₁_nn : 0 ≤ ε₁₁) (hε₁₁ : 12 * ε₁₁ ≤ ε₁₂)
    (hε_η_nn : 0 ≤ ε_η) (hε_η : ε_η ≤ ε₁₂ ^ 2)
    (hS : H.IsDegreeCut S)
    (hv : v ∈ H.children S) (hu : u ∈ H.children S) (hw : w ∈ H.children S)
    (hvu : v ≠ u) (hvw : v ≠ w) (huw : u ≠ w)
    (hdeg : IsDegreePartition H ε₁₁ v A B C)
    (he_half : IsHalfEdge H ε₁₂ v u) (hf_half : IsHalfEdge H ε₁₂ v w)
    (he_good : IsGoodTopBundle H μ ε₁₂ v u) (hf_good : IsGoodTopBundle H μ ε₁₂ v w)
    (heB : ∑ e ∈ B ∩ H.topBundle v u, x₀ e ≤ ε₁₂)
    (hfB : ∑ e ∈ B ∩ H.topBundle v w, x₀ e ≤ ε₁₂) :
    (5 / 1000 : ℝ) * ε₁₂ ^ 2 ≤ prob211Happy H μ A B C v u ∨
      (5 / 1000 : ℝ) * ε₁₂ ^ 2 ≤ prob211Happy H μ A B C v w := by
  have hv_cut : v ∈ H.cuts := H.children_subset_cuts S hv
  have hu_cut : u ∈ H.cuts := H.children_subset_cuts S hu
  have hw_cut : w ∈ H.cuts := H.children_subset_cuts S hw
  have hdisj_vu : Disjoint v u := H.children_pairwiseDisjoint S hv hu hvu
  have hdisj_vw : Disjoint v w := H.children_pairwiseDisjoint S hv hw hvw
  have hdisj_uw : Disjoint u w := H.children_pairwiseDisjoint S hu hw huw
  have hbal : IsBalancedCutPartition H (max ε₁₁ ε_η) v A B C := hdeg.toBalanced_max hx₀ hv_cut
  have hmax_nn : 0 ≤ max ε₁₁ ε_η := le_trans hε₁₁_nn (le_max_left _ _)
  have hmax_le : 12 * max ε₁₁ ε_η ≤ ε₁₂ := by
    rcases le_total ε₁₁ ε_η with h | h
    · rw [max_eq_right h]; nlinarith only [hε₁₂_pos, hε₁₂, hε_η]
    · rw [max_eq_left h]; exact hε₁₁
  have hε₁₂' : ε₁₂ ≤ 1 / 1000 := by linarith only [hε₁₂]
  have hη' : ε_η < ε₁₂ / 100 := by nlinarith only [hε₁₂_pos, hε₁₂, hε_η]
  have h515_u := (lemma_5_15 hx₀ hμ hS hv hu hvu he_half he_good hε₁₂' hη').1
  have h515_w := (lemma_5_15 hx₀ hμ hS hv hw hvw hf_half hf_good hε₁₂' hη').1
  exact lemma_5_23_of_balanced hx₀ hμ hε₁₂_pos hε₁₂ hmax_nn hmax_le hε_η_nn hε_η
    hv_cut hu_cut hw_cut hdisj_vu hdisj_vw hdisj_uw hbal he_half hf_half h515_u h515_w heB hfB

end MetricTSP

end -- public section
