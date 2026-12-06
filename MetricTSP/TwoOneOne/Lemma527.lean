module

public import MetricTSP.TwoOneOne.Defs
public import MetricTSP.TwoOneOne.Lemma527Setup

import MetricTSP.TwoOneOne.SRCond
import MetricTSP.TwoOneOne.Lemma521
import MetricTSP.TwoOneOne.LemmaA1
import MetricTSP.TwoOneOne.Lemma527SmallZ
import MetricTSP.TwoOneOne.Lemma527LargeZ
import MetricTSP.GoodEdges.Lemma515
import MetricTSP.Hierarchy.Basic
import MetricTSP.Gurvits.UpDownTruncation
import MetricTSP.MaxFlow.SRBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Lemma 5.27 (`lem:222`)

Formalization of **Lemma 5.27** (`lem:222`, `probabilistic.tex:434–439`, proof in
`probabilistic-app.tex:296–441`): let `e = (u, v)` and `f = (v, w)` be two (2-2) good top half
edge bundles in a degree cut `S ∈ ℋ`, and let `(A, B, C)` be a degree partitioning of `δ(v)`
such that `x(e ∩ B) ≤ ε_{1/2}` and `x(f ∩ A) ≤ ε_{1/2}`. If `e` and `f` are not 2-1-1 good with
respect to `v` (at threshold `p ≤ 0.005 ε_{1/2}^2`), `0 < ε_{1/2} ≤ 0.0002`,
`12 ε_{1/1} ≤ ε_{1/2}`, and `ε_η ≤ ε_{1/2}^2`, then `e, f` are 2-2-2 happy with respect to `v`
with probability at least `0.01`.

The proof follows `probabilistic-app.tex:296–441`:
1. Derive Eq. (56) (`P_μ[U_T + (A \ e)_T = 2] ≥ 1 - 20 ε_{1/2}` and
   `P_μ[W_T + (B \ f)_T = 2] ≥ 1 - 20 ε_{1/2}`) via the contrapositive of Lemma A.1 (`lemma_A_1_of_balanced`)
   and Markov's inequality.
2. Apply **Claim A.2** (`claim_A_2`, in `MetricTSP/TwoOneOne/Lemma527Setup.lean`) to split on
   `E[Z_T | u, v, w trees] ≤ 3 ε` vs `1 - 3 ε ≤ E[Z_T | u, v, w trees]`.
3. Close the small-`z` case via `lemma_5_27_case_small_z` (`MetricTSP/TwoOneOne/Lemma527SmallZ.lean`)
   and the omitted large-`z` case via `lemma_5_27_case_large_z` (`MetricTSP/TwoOneOne/Lemma527LargeZ.lean`).

Departure from the paper:
1. The printed statement omits `p ≤ 0.005 ε_{1/2}^2` (without which Lemma 5.27 fails for large `p`,
   since the proof applies the contrapositive of Lemma A.1) and leaves implicit that `u, v, w` are
   pairwise distinct children of a degree cut `S`. We state both explicitly. See
   `corrections/paper.md`, "Lemma 5.27, the hypotheses on `p` and on `u`, `v`, `w`".
2. We define `U = δ(u) \ e` and `W = δ(w) \ f` explicitly from Figure 16.
3. We prove the omitted case `E[Z_T | u, v, w trees] ≥ 1 - 3 ε` (`lemma_5_27_case_large_z`).
   See `corrections/paper.md`, "Lemma 5.27, the case of large `Z_T`".
4. We justify SR closure via tree conditioning and conditioning edges out rather than arbitrary
   upward and downward events. See `corrections/paper.md`, "Lemma 5.27, the strongly Rayleigh
   property of the conditioned measure".
5. We replace the false bound `P[(B \ f)_T = 0 | ℰ] ≥ 0.39` and double-divided union bound at
   `probabilistic-app.tex:435–440` with sharper Corollary 2.19 windows at each conditioning step
   (`E[B''_T | ℰ] ≤ 0.57`, `P[B''_T = 0 | ℰ] ≥ 0.43`) and an unconditional union bound with
   Eq. (56). See `corrections/paper.md`, "Lemma 5.27, the bound on `P[(B ∖ f)_T = 0 | ℰ]`".
-/

public section

namespace MetricTSP

open Finset TwoOneOne

/-! ### Eq. (56) (`eq:211-bad`) via Lemma A.1 and Markov -/

/-- Derivation of Eq. (56) (`probabilistic-app.tex:304–314`): if a (2-2) good half top edge bundle
`e = (v, u)` in a degree cut `S` has `x(e ∩ B) ≤ ε₁₂` and `prob211Happy H μ A B C v u < 0.005 ε₁₂^2`,
then `1 - 20 ε₁₂ ≤ P_μ[(δ(u) \ e)_T + (A \ e)_T = 2]`. -/
private lemma lemma_5_27_eq56 {V : Type} [Fintype V] [DecidableEq V]
    {x₀ : Sym2 V → ℝ} {u₀ v₀ : V} {ε_η ε₁₁ ε₁₂ : ℝ}
    {H : Hierarchy x₀ u₀ v₀ ε_η} {μ : Finset (Sym2 V) → ℝ}
    {S v u : Finset V} {A B C : Finset (Sym2 V)}
    (hx₀ : IsHeldKarpFeasible x₀)
    (hμ : IsMaxEntropyDist H.E x₀ μ)
    (hε₁₂_pos : 0 < ε₁₂) (hε₁₂ : ε₁₂ ≤ 2 / 10000)
    (hε₁₁_nn : 0 ≤ ε₁₁) (hε₁₁ : 12 * ε₁₁ ≤ ε₁₂)
    (hε_η_nn : 0 ≤ ε_η) (hε_η : ε_η ≤ ε₁₂ ^ 2)
    (hS : H.IsDegreeCut S)
    (hv : v ∈ H.children S) (hu : u ∈ H.children S) (hvu : v ≠ u)
    (hpart : IsBalancedCutPartition H ε₁₁ v A B C)
    (hhalf : IsHalfEdge H ε₁₂ v u)
    (hgood : IsGoodTopBundle H μ ε₁₂ v u)
    (heBB_le : H.bundleWeight (H.topBundle v u ∩ B) ≤ ε₁₂)
    (hnot_happy : prob211Happy H μ A B C v u < (5 / 1000 : ℝ) * ε₁₂ ^ 2) :
    1 - 20 * ε₁₂ ≤ prob μ (fun T =>
      ((cut H.E u \ H.topBundle v u) ∩ T).card + ((A \ H.topBundle v u) ∩ T).card = 2) := by
  classical
  have hv_cut : v ∈ H.cuts := H.children_subset_cuts S hv
  have hu_cut : u ∈ H.cuts := H.children_subset_cuts S hu
  have hdisj_vu : Disjoint v u := H.children_pairwiseDisjoint S hv hu hvu
  let eB := H.topBundle v u
  let U := cut H.E u \ eB
  let A' := A \ eB
  -- Step 1: Contrapositive of Lemma A.1 gives `P_μ[U_T + A'_T ≤ 1] < 5 ε₁₂`.
  have h515 := (lemma_5_15 hx₀ hμ hS hv hu hvu hhalf hgood (by linarith only [hε₁₂])
    (by nlinarith only [hε₁₂_pos, hε₁₂, hε_η])).1
  have hr_lt : prob μ (fun T => (U ∩ T).card + (A' ∩ T).card ≤ 1) < 5 * ε₁₂ := by
    by_contra hge
    push Not at hge
    have heBB_le' : ∑ e ∈ B ∩ eB, x₀ e ≤ ε₁₂ := by
      rw [inter_comm]; exact heBB_le
    have hAV_ge : 5 * ε₁₂ ≤ prob μ (fun T => (A' ∩ T).card + (U ∩ T).card ≤ 1) := by
      refine le_trans hge (le_of_eq (prob_congr fun T _ => by omega))
    have hhappy := lemma_A_1_of_balanced hx₀ hμ hε₁₂_pos (by linarith only [hε₁₂])
      hε₁₁_nn hε₁₁ hε_η_nn hε_η hv_cut hu_cut hdisj_vu hpart hhalf h515 heBB_le' hAV_ge
    linarith only [hhappy, hnot_happy]
  -- Step 2: Upper bound `E_μ[U_T + A'_T] = x(U) + x(A') ≤ 2 + 3 ε₁₂ + 3 ε₁₁ + 3 ε_η`.
  have heB_inter : cut H.E v ∩ cut H.E u = eB := cut_inter_cut_eq_edgesBetween_of_disjoint H.E hdisj_vu
  have heB_sub_v : eB ⊆ cut H.E v := by rw [← heB_inter]; exact inter_subset_left
  have heB_sub_u : eB ⊆ cut H.E u := by rw [← heB_inter]; exact inter_subset_right
  have hdisj_UA' : Disjoint U A' :=
    (disjoint_cut_sdiff_bundle_cut H.E hdisj_vu.symm).mono_right (sdiff_subset.trans hpart.A_subset)
  have hUA'_sub_E : U ∪ A' ⊆ H.E :=
    union_subset (sdiff_subset.trans (cut_subset H.E u))
      (sdiff_subset.trans (hpart.A_subset.trans (cut_subset H.E v)))
  have hExp_eq : expect μ (fun T => (((U ∪ A') ∩ T).card : ℝ)) =
      (∑ e ∈ U, x₀ e) + ∑ e ∈ A', x₀ e := by
    rw [expect_card_inter_of_hasMarginals hμ.2.1 hUA'_sub_E, sum_union hdisj_UA']
  have hU_w : (∑ e ∈ U, x₀ e) + (∑ e ∈ eB, x₀ e) = ∑ e ∈ cut H.E u, x₀ e := by
    rw [← sum_union disjoint_sdiff_self_left, sdiff_union_of_subset heB_sub_u]
  have hA'_w : (∑ e ∈ A', x₀ e) + (∑ e ∈ eB ∩ A, x₀ e) = ∑ e ∈ A, x₀ e := by
    have hcov : A' ∪ (eB ∩ A) = A := by ext e; simp only [A', mem_union, mem_sdiff, mem_inter]; tauto
    have hd : Disjoint A' (eB ∩ A) := disjoint_sdiff_self_left.mono_right inter_subset_left
    rw [← sum_union hd, hcov]
  have heBA_ge : (∑ e ∈ eB, x₀ e) - ε₁₂ - (2 * ε₁₁ + ε_η) ≤ ∑ e ∈ eB ∩ A, x₀ e := by
    have hpart_e : eB = (eB ∩ A) ∪ (eB ∩ B) ∪ (eB ∩ C) := by
      ext e; simp only [mem_union, mem_inter]
      constructor
      · intro he
        rcases mem_union.mp (hpart.union_eq ▸ heB_sub_v he) with hAB | hC
        · rcases mem_union.mp hAB with hA | hB
          · exact Or.inl (Or.inl ⟨he, hA⟩)
          · exact Or.inl (Or.inr ⟨he, hB⟩)
        · exact Or.inr ⟨he, hC⟩
      · rintro ((⟨he, _⟩ | ⟨he, _⟩) | ⟨he, _⟩) <;> exact he
    have hd1 : Disjoint (eB ∩ A) (eB ∩ B) := hpart.disjoint_AB.mono inter_subset_right inter_subset_right
    have hd2 : Disjoint ((eB ∩ A) ∪ (eB ∩ B)) (eB ∩ C) :=
      Finset.disjoint_union_left.mpr
        ⟨hpart.disjoint_AC.mono inter_subset_right inter_subset_right,
         hpart.disjoint_BC.mono inter_subset_right inter_subset_right⟩
    have hsum : ∑ e ∈ eB, x₀ e = (∑ e ∈ eB ∩ A, x₀ e) + (∑ e ∈ eB ∩ B, x₀ e) + ∑ e ∈ eB ∩ C, x₀ e := by
      conv_lhs => rw [hpart_e]
      rw [sum_union hd2, sum_union hd1]
    have heBC_le : ∑ e ∈ eB ∩ C, x₀ e ≤ ∑ e ∈ C, x₀ e :=
      sum_le_sum_of_subset_of_nonneg inter_subset_right fun e _ _ => hx₀.2.2.1 e
    have hC_le : ∑ e ∈ C, x₀ e ≤ 2 * ε₁₁ + ε_η := hpart.weight_C_le hv_cut
    have heBB_le' : ∑ e ∈ eB ∩ B, x₀ e ≤ ε₁₂ := heBB_le
    linarith only [hsum, heBB_le', heBC_le, hC_le]
  have hxe_lo : 1 / 2 - ε₁₂ ≤ ∑ e ∈ eB, x₀ e := by
    have h := (abs_le.mp hhalf).1; change 1 / 2 - ε₁₂ ≤ H.bundleWeight eB; linarith
  have hcut_u_le : ∑ e ∈ cut H.E u, x₀ e ≤ 2 + ε_η := H.nearMinCut u hu_cut
  have hA_le : ∑ e ∈ A, x₀ e ≤ 1 + ε₁₁ + ε_η := hpart.weight_A_le hx₀ hv_cut
  have hExp_le : expect μ (fun T => (((U ∪ A') ∩ T).card : ℝ)) ≤ 2 + (33 / 10 : ℝ) * ε₁₂ := by
    nlinarith only [hExp_eq, hU_w, hA'_w, heBA_ge, hxe_lo, hcut_u_le, hA_le,
      hε₁₂_pos, hε₁₂, hε₁₁, hε_η]
  -- Step 3: Markov on `k ≥ 3`: `2 P[k = 2] + 3 P[k ≥ 3] ≤ E[k]`.
  let r := prob μ (fun T => ((U ∪ A') ∩ T).card ≤ 1)
  let p2 := prob μ (fun T => ((U ∪ A') ∩ T).card = 2)
  let q := prob μ (fun T => 3 ≤ ((U ∪ A') ∩ T).card)
  have hcard_add : ∀ T, ((U ∪ A') ∩ T).card = (U ∩ T).card + (A' ∩ T).card := fun T => by
    rw [union_inter_distrib_right,
      card_union_of_disjoint (hdisj_UA'.mono inter_subset_left inter_subset_left)]
  have hr_lt' : r < 5 * ε₁₂ := by
    rwa [show r = prob μ (fun T => (U ∩ T).card + (A' ∩ T).card ≤ 1) from
      prob_congr fun T _ => by rw [hcard_add T]]
  have htot : r + p2 + q = 1 := by
    have h1 : r + p2 = prob μ (fun T => ((U ∪ A') ∩ T).card ≤ 2) := by
      rw [← prob_or_of_disjoint (fun _ h => by omega)]
      exact prob_congr fun T _ => by omega
    have h2 := prob_add_prob_not hμ.1.1 (fun T => ((U ∪ A') ∩ T).card ≤ 2)
    have h3 : prob μ (fun T => ¬ ((U ∪ A') ∩ T).card ≤ 2) = q :=
      prob_congr fun T _ => by omega
    linarith only [h1, h2, h3]
  have hmark : 2 * p2 + 3 * q ≤ expect μ (fun T => (((U ∪ A') ∩ T).card : ℝ)) := by
    simp only [p2, q, prob, expect, mul_sum]
    rw [← sum_add_distrib]
    refine sum_le_sum fun T _ => ?_
    have hnn : 0 ≤ μ T := hμ.1.1.1 T
    split_ifs with h2 h3 h3
    · omega
    · rw [h2]; push_cast; linarith
    · have h3' : (3 : ℝ) ≤ (((U ∪ A') ∩ T).card : ℝ) := by exact_mod_cast h3
      nlinarith only [hnn, h3']
    · have hnn' : 0 ≤ μ T * (((U ∪ A') ∩ T).card : ℝ) := mul_nonneg hnn (Nat.cast_nonneg _)
      linarith only [hnn']
  have hp2_ge : 1 - 20 * ε₁₂ ≤ p2 := by linarith only [hmark, hExp_le, htot, hr_lt', hε₁₂_pos]
  rwa [show p2 = prob μ (fun T => (U ∩ T).card + (A' ∩ T).card = 2) from
    prob_congr fun T _ => by rw [hcard_add T]] at hp2_ge

/-! ### Balanced-partition and degree-partition forms of Lemma 5.27 -/

/-- Balanced-partition form of **Lemma 5.27** (`lem:222`, `probabilistic.tex:434–439`):
for two (2-2) good top half edge bundles `e = (u, v)` and `f = (v, w)` in a degree cut `S`,
a balanced cut partition `(A, B, C)` of `δ(v)` with `x(e ∩ B) ≤ ε_{1/2}` and `x(f ∩ A) ≤ ε_{1/2}`,
if `prob211Happy H μ A B C v u < 0.005 ε_{1/2}^2` and `prob211Happy H μ A B C v w < 0.005 ε_{1/2}^2`,
with `0 < ε_{1/2} ≤ 0.0002`, `12 ε_{1/1} ≤ ε_{1/2}`, and `ε_η ≤ ε_{1/2}^2`, then
`0.01 ≤ prob222Happy H μ u v w`. -/
theorem lemma_5_27_of_balanced {V : Type} [Fintype V] [DecidableEq V]
    {x₀ : Sym2 V → ℝ} {u₀ v₀ : V} {ε_η ε₁₁ ε₁₂ : ℝ}
    {H : Hierarchy x₀ u₀ v₀ ε_η} {μ : Finset (Sym2 V) → ℝ}
    {S u v w : Finset V} {A B C : Finset (Sym2 V)}
    (hx₀ : IsHeldKarpFeasible x₀)
    (hμ : IsMaxEntropyDist H.E x₀ μ)
    (hε₁₂_pos : 0 < ε₁₂) (hε₁₂ : ε₁₂ ≤ 2 / 10000)
    (hε₁₁_nn : 0 ≤ ε₁₁) (hε₁₁ : 12 * ε₁₁ ≤ ε₁₂)
    (hε_η_nn : 0 ≤ ε_η) (hε_η : ε_η ≤ ε₁₂ ^ 2)
    (hS : H.IsDegreeCut S)
    (hu : u ∈ H.children S) (hv : v ∈ H.children S) (hw : w ∈ H.children S)
    (huv : u ≠ v) (hvw : v ≠ w) (huw : u ≠ w)
    (hhalf_e : IsHalfEdge H ε₁₂ u v) (hgood_e : IsGoodTopBundle H μ ε₁₂ u v)
    (hhalf_f : IsHalfEdge H ε₁₂ v w) (hgood_f : IsGoodTopBundle H μ ε₁₂ v w)
    (hpart : IsBalancedCutPartition H ε₁₁ v A B C)
    (heB : H.bundleWeight (H.topBundle u v ∩ B) ≤ ε₁₂)
    (hfA : H.bundleWeight (H.topBundle v w ∩ A) ≤ ε₁₂)
    (hnot_e : prob211Happy H μ A B C v u < (5 / 1000 : ℝ) * ε₁₂ ^ 2)
    (hnot_f : prob211Happy H μ A B C v w < (5 / 1000 : ℝ) * ε₁₂ ^ 2) :
    (1 / 100 : ℝ) ≤ prob222Happy H μ u v w := by
  have hu_cut : u ∈ H.cuts := H.children_subset_cuts S hu
  have hv_cut : v ∈ H.cuts := H.children_subset_cuts S hv
  have hw_cut : w ∈ H.cuts := H.children_subset_cuts S hw
  have hdisj_uv : Disjoint u v := H.children_pairwiseDisjoint S hu hv huv
  have hdisj_vw : Disjoint v w := H.children_pairwiseDisjoint S hv hw hvw
  have hdisj_uw : Disjoint u w := H.children_pairwiseDisjoint S hu hw huw
  have hhalf_e' : IsHalfEdge H ε₁₂ v u := (isHalfEdge_comm H ε₁₂ u v).mp hhalf_e
  have hgood_e' : IsGoodTopBundle H μ ε₁₂ v u := (isGoodTopBundle_comm H μ ε₁₂ u v).mp hgood_e
  have heB' : H.bundleWeight (H.topBundle v u ∩ B) ≤ ε₁₂ := by
    have hcomm : H.topBundle v u = H.topBundle u v := edgesBetween_comm H.E v u
    rw [hcomm]; exact heB
  -- Step 1: Eq. (56) for both `(v, u)` and `(v, w)`.
  have heq56_u := lemma_5_27_eq56 hx₀ hμ hε₁₂_pos hε₁₂ hε₁₁_nn hε₁₁ hε_η_nn hε_η
    hS hv hu huv.symm hpart hhalf_e' hgood_e' heB' hnot_e
  have heq56_w := lemma_5_27_eq56 hx₀ hμ hε₁₂_pos hε₁₂ hε₁₁_nn hε₁₁ hε_η_nn hε_η
    hS hv hw hvw hpart.symm hhalf_f hgood_f hfA
    (by rwa [prob211Happy_comm_AB])
  -- Step 2: Claim A.2 splits on `E[Z_T | u, v, w trees] ≤ 3 ε` vs `≥ 1 - 3 ε`.
  have hclaim := claim_A_2 hx₀ hμ hu_cut hv_cut hw_cut hdisj_uv hdisj_vw hdisj_uw
    hpart.A_subset hpart.B_subset hpart.disjoint_AB
    (by linarith only [hε₁₂_pos] : 0 < 20 * ε₁₂)
    (by linarith only [hε₁₂] : 20 * ε₁₂ ≤ 1 / 15)
    (by nlinarith only [hε₁₂_pos, hε₁₂, hε_η] : 15 * ε_η ≤ 20 * ε₁₂)
    heq56_u heq56_w
  -- Step 3: Dispatch to Case 1 (`z ≤ 3 ε`) and Case 2 (`z ≥ 1 - 3 ε`).
  rcases hclaim with hz_le | hz_ge
  · exact lemma_5_27_case_small_z hx₀ hμ hε₁₂_pos hε₁₂ hε₁₁_nn hε₁₁ hε_η_nn hε_η
      hu_cut hv_cut hw_cut hdisj_uv hdisj_vw hdisj_uw hhalf_e' hhalf_f hpart heB' hfA
      heq56_u heq56_w hz_le
  · exact lemma_5_27_case_large_z hx₀ hμ hε₁₂_pos hε₁₂ hε₁₁_nn hε₁₁ hε_η_nn hε_η
      hu_cut hv_cut hw_cut hdisj_uv hdisj_vw hdisj_uw hhalf_e' hhalf_f hpart heB' hfA
      heq56_u heq56_w hz_ge

/-- **Lemma 5.27** (`lem:222`, `probabilistic.tex:434–439`, proof in
`probabilistic-app.tex:296–441`): let `e = (u, v)` and `f = (v, w)` be two (2-2) good top half
edge bundles in a degree cut `S ∈ ℋ`, and let `(A, B, C)` be a degree partitioning of `δ(v)`
such that `x(e ∩ B) ≤ ε_{1/2}` and `x(f ∩ A) ≤ ε_{1/2}`. If `e` and `f` are not 2-1-1 good with
respect to `v` (at threshold `p ≤ 0.005 ε_{1/2}^2`), `0 < ε_{1/2} ≤ 0.0002`,
`12 ε_{1/1} ≤ ε_{1/2}`, and `ε_η ≤ ε_{1/2}^2`, then `e, f` are 2-2-2 happy with respect to `v`
with probability at least `0.01`.

Departure from the paper: adds the omitted hypotheses `p ≤ 0.005 ε_{1/2}^2` and pairwise
distinctness of `u, v, w` in a degree cut `S`, defines `U, W` from Figure 16, proves the omitted
`z ≥ 1 - 3 ε` case, justifies SR closure via tree and edge-out conditioning, and repairs the
`0.39` bound and double-divided union bound at `probabilistic-app.tex:435–440`. See the module
docstring and `corrections/paper.md`, "Lemma 5.27, the hypotheses on `p` and on `u`, `v`, `w`",
"Lemma 5.27, the case of large `Z_T`", "Lemma 5.27, the strongly Rayleigh property of the
conditioned measure", and "Lemma 5.27, the bound on `P[(B ∖ f)_T = 0 | ℰ]`". -/
theorem lemma_5_27 {V : Type} [Fintype V] [DecidableEq V]
    {x₀ : Sym2 V → ℝ} {u₀ v₀ : V} {ε_η ε₁₁ ε₁₂ p : ℝ}
    {H : Hierarchy x₀ u₀ v₀ ε_η} {μ : Finset (Sym2 V) → ℝ}
    {S u v w : Finset V} {A B C : Finset (Sym2 V)}
    (hx₀ : IsHeldKarpFeasible x₀)
    (hμ : IsMaxEntropyDist H.E x₀ μ)
    (hε₁₂_pos : 0 < ε₁₂) (hε₁₂ : ε₁₂ ≤ 2 / 10000)
    (hε₁₁_nn : 0 ≤ ε₁₁) (hε₁₁ : 12 * ε₁₁ ≤ ε₁₂)
    (hε_η_nn : 0 ≤ ε_η) (hε_η : ε_η ≤ ε₁₂ ^ 2)
    (hp : p ≤ (5 / 1000 : ℝ) * ε₁₂ ^ 2)
    (hS : H.IsDegreeCut S)
    (hu : u ∈ H.children S) (hv : v ∈ H.children S) (hw : w ∈ H.children S)
    (huv : u ≠ v) (hvw : v ≠ w) (huw : u ≠ w)
    (hhalf_e : IsHalfEdge H ε₁₂ u v) (hgood_e : IsGoodTopBundle H μ ε₁₂ u v)
    (hhalf_f : IsHalfEdge H ε₁₂ v w) (hgood_f : IsGoodTopBundle H μ ε₁₂ v w)
    (hdeg : IsDegreePartition H ε₁₁ v A B C)
    (heB : H.bundleWeight (H.topBundle u v ∩ B) ≤ ε₁₂)
    (hfA : H.bundleWeight (H.topBundle v w ∩ A) ≤ ε₁₂)
    (hnot_e : ¬ Is211Good H μ p A B C v u)
    (hnot_f : ¬ Is211Good H μ p A B C v w) :
    (1 / 100 : ℝ) ≤ prob222Happy H μ u v w := by
  have hv_cut : v ∈ H.cuts := H.children_subset_cuts S hv
  have hbal : IsBalancedCutPartition H (max ε₁₁ ε_η) v A B C := hdeg.toBalanced_max hx₀ hv_cut
  have hmax_nn : 0 ≤ max ε₁₁ ε_η := le_trans hε₁₁_nn (le_max_left _ _)
  have hmax_le : 12 * max ε₁₁ ε_η ≤ ε₁₂ := by
    rcases le_total ε₁₁ ε_η with h | h
    · rw [max_eq_right h]; nlinarith only [hε₁₂_pos, hε₁₂, hε_η]
    · rw [max_eq_left h]; exact hε₁₁
  have hnot_e' : prob211Happy H μ A B C v u < (5 / 1000 : ℝ) * ε₁₂ ^ 2 := by
    unfold Is211Good at hnot_e; push Not at hnot_e; linarith only [hnot_e, hp]
  have hnot_f' : prob211Happy H μ A B C v w < (5 / 1000 : ℝ) * ε₁₂ ^ 2 := by
    unfold Is211Good at hnot_f; push Not at hnot_f; linarith only [hnot_f, hp]
  exact lemma_5_27_of_balanced hx₀ hμ hε₁₂_pos hε₁₂ hmax_nn hmax_le hε_η_nn hε_η
    hS hu hv hw huv hvw huw hhalf_e hgood_e hhalf_f hgood_f hbal heB hfA hnot_e' hnot_f'

end MetricTSP

end -- public section
