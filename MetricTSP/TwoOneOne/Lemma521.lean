module

public import MetricTSP.TwoOneOne.Defs

import MetricTSP.TwoOneOne.SRCond
import MetricTSP.TwoOneOne.ExpBounds
import MetricTSP.TwoOneOne.PoissonBounds
import MetricTSP.Hierarchy.Basic
import MetricTSP.Prelim.BernoulliSums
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
# Lemma 5.21 (`lem:x_e<=1/2-eps1`)

Formalization of **Lemma 5.21** (`lem:x_e<=1/2-eps1`, `probabilistic.tex:334–336`, proof in
`probabilistic-app.tex:18–64`): if `e = (u, v)` is a top edge bundle with `x_e ≤ 1/2 - ε_{1/2}`,
`0 < ε_{1/2} ≤ 0.001`, `12 ε_{1/1} ≤ ε_{1/2}`, and `ε_η ≤ ε_{1/2}^2`, then `e` is 2-1-1 happy
with respect to `u` with probability at least `0.005 ε_{1/2}^2`.

We first prove the symmetric version `lemma_5_21_of_balanced` for any `IsBalancedCutPartition`
`(A, B, C)` of `δ(u)`, and deduce `lemma_5_21` for `IsDegreePartition` via
`IsDegreePartition.toBalanced_max`.

Departure from the paper: at `probabilistic-app.tex:46`, the paper writes
`P_ν[A_T + B_T ≤ 2], P_ν[V_T ≤ 2] ≥ 0.5` by Markov's inequality, which fails because the
conditioned expectations can reach `2 + 2 ε_{1/1} + 2 ε_η` (Markov gives only `0.495` at `2.01`,
or `0.499` at `2.0002`). Using `≤ 2.0002` gives `P_ν[· ≤ 2] ≥ 0.499`, and combining with
`1 - e^{-1/2} ≥ 0.393` still yields `ε = 0.393 * 0.499 > 0.196` and
`P_ν[V_T = 2 | A_T + B_T + V_T = 4] ≥ 0.13`, preserving the printed bound `0.005 ε_{1/2}^2`. See
`corrections/paper.md`, "Lemma 5.21, the constant from Markov's inequality".
-/

public section

namespace MetricTSP

open Finset

namespace TwoOneOne

/-! ### Reusable cut, Markov, and truncation helpers -/

/-- For disjoint vertex sets `u, v`, the edges crossing both `u` and `v` are precisely
`edgesBetween E u v`. -/
theorem cut_inter_cut_eq_edgesBetween_of_disjoint {V : Type*} [DecidableEq V]
    (E : Finset (Sym2 V)) {u v : Finset V} (huv : Disjoint u v) :
    cut E u ∩ cut E v = edgesBetween E u v := by
  ext e
  induction e using Sym2.ind with
  | _ a b =>
    simp only [mem_inter, mem_cut, mem_edgesBetween]
    constructor
    · rintro ⟨⟨he, (⟨ha, hb⟩ | ⟨hb, ha⟩)⟩, ⟨_, (⟨hav, hbv⟩ | ⟨hbv, hav⟩)⟩⟩
      · exact absurd hav (Finset.disjoint_left.mp huv ha)
      · exact ⟨he, Or.inl ⟨ha, hbv⟩⟩
      · exact ⟨he, Or.inr ⟨hb, hav⟩⟩
      · exact absurd hbv (Finset.disjoint_left.mp huv hb)
    · rintro ⟨he, (⟨ha, hb⟩ | ⟨hb, ha⟩)⟩
      · exact ⟨⟨he, Or.inl ⟨ha, Finset.disjoint_right.mp huv hb⟩⟩,
          ⟨he, Or.inr ⟨hb, Finset.disjoint_left.mp huv ha⟩⟩⟩
      · exact ⟨⟨he, Or.inr ⟨hb, Finset.disjoint_right.mp huv ha⟩⟩,
          ⟨he, Or.inl ⟨ha, Finset.disjoint_left.mp huv hb⟩⟩⟩

/-- No edge in `cut E u` lies in `edgesIn E u`. -/
theorem disjoint_cut_edgesIn_self {V : Type*} [DecidableEq V]
    (E : Finset (Sym2 V)) (u : Finset V) :
    Disjoint (cut E u) (edgesIn E u) := by
  rw [Finset.disjoint_left]
  intro e hc hi
  induction e using Sym2.ind with
  | _ a b =>
    rw [mem_cut] at hc; rw [mem_edgesIn] at hi
    rcases hc.2 with ⟨_, hb⟩ | ⟨_, ha⟩
    · exact hb hi.2.2
    · exact ha hi.2.1

/-- For disjoint `u, v`, no edge in `cut E u` lies in `edgesIn E v`. -/
theorem disjoint_cut_edgesIn_of_disjoint {V : Type*} [DecidableEq V]
    (E : Finset (Sym2 V)) {u v : Finset V} (huv : Disjoint u v) :
    Disjoint (cut E u) (edgesIn E v) := by
  rw [Finset.disjoint_left]
  intro e hc hi
  induction e using Sym2.ind with
  | _ a b =>
    rw [mem_cut] at hc; rw [mem_edgesIn] at hi
    rcases hc.2 with ⟨ha, _⟩ | ⟨hb, _⟩
    · exact Finset.disjoint_left.mp huv ha hi.2.1
    · exact Finset.disjoint_left.mp huv hb hi.2.2

/-- Shifted Markov lower bound: if `(F ∩ T).card ≥ a` on the support of a probability measure `ν`,
then for any `k ≥ a`, `1 - (E_ν[F_T] - a) / (k + 1 - a) ≤ P_ν[F_T ≤ k]`. Used in Lemma 5.21 (see
`corrections/paper.md`, "Lemma 5.21, the constant from Markov's inequality"). -/
theorem markov_card_le_of_ge {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ν : Finset ι → ℝ} (hprob : IsProbMeasure ν) (F : Finset ι) {a k : ℕ}
    (ha : ∀ T, ν T ≠ 0 → a ≤ (F ∩ T).card) (hak : a ≤ k) :
    1 - (expect ν (fun T => ((F ∩ T).card : ℝ)) - (a : ℝ)) / ((k + 1 - a : ℕ) : ℝ) ≤
      prob ν (fun T => (F ∩ T).card ≤ k) := by
  have hden_pos : (0 : ℝ) < ((k + 1 - a : ℕ) : ℝ) := by
    exact_mod_cast (show 0 < k + 1 - a by omega)
  have hmarkov : ((k + 1 - a : ℕ) : ℝ) * prob ν (fun T => k + 1 ≤ (F ∩ T).card) ≤
      expect ν (fun T => ((F ∩ T).card : ℝ)) - (a : ℝ) := by
    classical
    have hshift : expect ν (fun T => ((F ∩ T).card : ℝ)) - (a : ℝ) =
        ∑ T, ν T * (((F ∩ T).card : ℝ) - (a : ℝ)) := by
      unfold expect
      have h1 : (a : ℝ) = ∑ T, ν T * (a : ℝ) := by rw [← sum_mul, hprob.2, one_mul]
      conv_lhs => rw [h1]
      rw [← sum_sub_distrib]
      exact sum_congr rfl fun T _ => by ring
    rw [hshift, prob, mul_sum]
    refine sum_le_sum fun T _ => ?_
    by_cases hνT : ν T = 0
    · simp [hνT]
    · have hge_a : (a : ℝ) ≤ ((F ∩ T).card : ℝ) := by exact_mod_cast ha T hνT
      have hnn : 0 ≤ ν T := hprob.1 T
      split_ifs with hge
      · have hge' : ((k + 1 : ℕ) : ℝ) ≤ ((F ∩ T).card : ℝ) := by exact_mod_cast hge
        have hsub : ((k + 1 - a : ℕ) : ℝ) = ((k + 1 : ℕ) : ℝ) - (a : ℝ) := by
          rw [Nat.cast_sub (by omega)]
        rw [hsub]; nlinarith
      · rw [mul_zero]; exact mul_nonneg hnn (by linarith)
  have hcomp : prob ν (fun T => (F ∩ T).card ≤ k) + prob ν (fun T => k + 1 ≤ (F ∩ T).card) = 1 := by
    have h1 := prob_add_prob_not hprob (fun T => (F ∩ T).card ≤ k)
    have h2 : prob ν (fun T => ¬ (F ∩ T).card ≤ k) = prob ν (fun T => k + 1 ≤ (F ∩ T).card) :=
      prob_congr fun T _ => by omega
    linarith
  have hdiv : prob ν (fun T => k + 1 ≤ (F ∩ T).card) ≤
      (expect ν (fun T => ((F ∩ T).card : ℝ)) - (a : ℝ)) / ((k + 1 - a : ℕ) : ℝ) :=
    (le_div_iff₀ hden_pos).mpr (by linarith)
  linarith

/-- For an SR probability measure `ν` and set `F` with `(F ∩ T).card ≥ 1` on the support of `ν`,
if `1 + p₀ ≤ E_ν[F_T]` (`0 ≤ p₀`), then `1 - e^{-p₀} ≤ P_ν[F_T ≥ 2]`. -/
theorem sr_prob_ge_two_of_ge_one {ι : Type} [Fintype ι] [DecidableEq ι]
    {ν : Finset ι → ℝ} (hprob : IsProbMeasure ν) (hSR : IsStronglyRayleigh ν)
    (F : Finset ι) {p₀ : ℝ} (hp₀ : 0 ≤ p₀)
    (hge1 : ∀ T, ν T ≠ 0 → 1 ≤ (F ∩ T).card)
    (hmean : 1 + p₀ ≤ expect ν (fun T => ((F ∩ T).card : ℝ))) :
    1 - Real.exp (-p₀) ≤ prob ν (fun T => 2 ≤ (F ∩ T).card) := by
  set X := rankSeq (projection ν F)
  obtain ⟨hX, _, hX_law⟩ := sr_card_isBernoulliSum hprob hSR F
  have hX_ge1 : lawProb X (1 ≤ ·) = 1 := by
    rw [hX_law (1 ≤ ·)]
    have : prob ν (fun T => 1 ≤ (F ∩ T).card) = prob ν (fun _ => True) :=
      prob_congr fun T hT => by simp [hge1 T hT]
    rw [this, prob_true hprob]
  obtain ⟨_, Y, hY, hY_eq, _⟩ := bernoulliSum_shift_of_ge hX hX_ge1
  have hprob_eq : prob ν (fun T => 2 ≤ (F ∩ T).card) = lawProb Y (1 ≤ ·) := by
    rw [← hX_law (2 ≤ ·)]
    classical
    obtain ⟨nX, _, pX, _, _, hXdef⟩ := hX
    obtain ⟨nY, _, pY, _, _, hYdef⟩ := hY
    let M := max nX nY + 2
    have hX_sum : lawProb X (2 ≤ ·) = ∑ k ∈ range (M + 1), if 2 ≤ k then X k else 0 := by
      rw [show X = bernoulliSumLaw pX from hXdef, lawProb_bernoulliSumLaw_eq_sum]
      refine sum_subset (range_mono (by omega)) fun k _ hk => ?_
      have hgt : nX < k := by rw [mem_range, not_lt] at hk; omega
      simp [bernoulliSumLaw_eq_zero_of_gt pX hgt]
    have hY_sum : lawProb Y (1 ≤ ·) = ∑ j ∈ range M, if 1 ≤ j then Y j else 0 := by
      rw [hYdef, lawProb_bernoulliSumLaw_eq_sum]
      refine sum_subset (range_mono (by omega)) fun j _ hj => ?_
      have hgt : nY < j := by rw [mem_range, not_lt] at hj; omega
      simp [bernoulliSumLaw_eq_zero_of_gt pY hgt]
    rw [hX_sum, hY_sum, Finset.sum_range_succ']
    simp only [show ¬ 2 ≤ 0 by omega, ↓reduceIte, add_zero]
    refine sum_congr rfl fun j _ => ?_
    have hiff : 2 ≤ j + 1 ↔ 1 ≤ j := by omega
    by_cases h1 : 1 ≤ j
    · simp [h1, hiff.mpr h1, show X (j + 1) = Y j from hY_eq j]
    · simp [h1, mt hiff.mp h1]
  rw [hprob_eq]
  exact bs_prob_ge_one hY hp₀ (by push_cast; linarith)

/-- Probability of an event depending only on `T ∩ U` under `truncation (projection ν U) k` equals
its probability under `cond ν (fun T => (U ∩ T).card = k)`. -/
theorem prob_truncation_projection_eq_cond {ι : Type} [Fintype ι] [DecidableEq ι]
    {ν : Finset ι → ℝ} (U : Finset ι) (k : ℕ)
    {Q : Finset ι → Prop} (hQ : ∀ T, Q (T ∩ U) ↔ Q T) :
    prob (truncation (projection ν U) k) Q =
      prob (cond ν fun T => (U ∩ T).card = k) Q := by
  rw [truncation_eq_cond, prob_cond_eq_div, prob_cond_eq_div,
    prob_projection, prob_projection]
  congr 1
  · exact prob_congr fun T _ => by rw [hQ T, inter_comm T U]
  · exact prob_congr fun T _ => by rw [inter_comm T U]

end TwoOneOne

open TwoOneOne

/-! ### Abstract SR core of Lemma 5.21 -/

private lemma lemma_5_21_core_V2 {ι : Type} [Fintype ι] [DecidableEq ι]
    {ν : Finset ι → ℝ} (hprob : IsProbMeasure ν) (hSR : IsStronglyRayleigh ν)
    {AB Vset : Finset ι} (hdisj : Disjoint AB Vset)
    {ε₁₂ : ℝ} (hε₁₂_pos : 0 < ε₁₂) (hε₁₂ : ε₁₂ ≤ 1 / 1000)
    (hAB_ge1 : ∀ T, ν T ≠ 0 → 1 ≤ (AB ∩ T).card)
    (hV_ge1 : ∀ T, ν T ≠ 0 → 1 ≤ (Vset ∩ T).card)
    (hEV : (3 / 2 : ℝ) ≤ expect ν (fun T => ((Vset ∩ T).card : ℝ)) ∧
      expect ν (fun T => ((Vset ∩ T).card : ℝ)) ≤ 2001 / 1000)
    (hEAB : (3 / 2 : ℝ) ≤ expect ν (fun T => ((AB ∩ T).card : ℝ)) ∧
      expect ν (fun T => ((AB ∩ T).card : ℝ)) ≤ 2001 / 1000)
    (hEU : 3 + (175 / 100 : ℝ) * ε₁₂ ≤ expect ν (fun T => (((AB ∪ Vset) ∩ T).card : ℝ)) ∧
      expect ν (fun T => (((AB ∪ Vset) ∩ T).card : ℝ)) ≤ 401 / 100) :
    (17 / 10 : ℝ) * ε₁₂ ≤ prob ν (fun T => ((AB ∪ Vset) ∩ T).card = 4) ∧
    (13 / 100 : ℝ) ≤
      prob (cond ν fun T => ((AB ∪ Vset) ∩ T).card = 4) (fun T => (Vset ∩ T).card = 2) := by
  let U := AB ∪ Vset
  have hcard_AB_V : ∀ T, (U ∩ T).card = (AB ∩ T).card + (Vset ∩ T).card := fun T => by
    rw [union_inter_distrib_right,
      card_union_of_disjoint (hdisj.mono inter_subset_left inter_subset_left)]
  have hP_U4 : (17 / 10 : ℝ) * ε₁₂ ≤ prob ν (fun T => (U ∩ T).card = 4) := by
    obtain ⟨hX, hX_k, hX_law⟩ := sr_card_isBernoulliSum hprob hSR U
    have hU_ge2 : lawProb (rankSeq (projection ν U)) (2 ≤ ·) = 1 := by
      rw [hX_law (2 ≤ ·)]
      have : prob ν (fun T => 2 ≤ (U ∩ T).card) = prob ν (fun _ => True) := by
        refine prob_congr fun T hT => ?_
        have h1 := hAB_ge1 T hT; have h2 := hV_ge1 T hT; have hc := hcard_AB_V T
        simp only [iff_true]; omega
      rw [this, prob_true hprob]
    have h4 := bs_prob_eq_four_of_ge_two hX hU_ge2 (δ := (175 / 100 : ℝ) * ε₁₂)
      (by linarith only [hε₁₂_pos]) (by linarith only [hε₁₂]) hEU.1 hEU.2
    rw [hX_k 4] at h4
    have hexp : 1 - (175 / 100 : ℝ) * ε₁₂ ≤ Real.exp (-((175 / 100 : ℝ) * ε₁₂)) := by
      linarith only [Real.add_one_le_exp (-((175 / 100 : ℝ) * ε₁₂))]
    nlinarith only [h4, hexp, hε₁₂_pos, hε₁₂]
  have hP_U4_pos : 0 < prob ν (fun T => (U ∩ T).card = 4) := by linarith only [hP_U4, hε₁₂_pos]
  have hP_V_ge2 : (393 / 1000 : ℝ) ≤ prob ν (fun T => 2 ≤ (Vset ∩ T).card) := by
    have h := sr_prob_ge_two_of_ge_one hprob hSR Vset (p₀ := 1 / 2) (by norm_num) hV_ge1
      (by linarith only [hEV.1])
    linarith only [h, exp_neg_half_le]
  have hP_AB_ge2 : (393 / 1000 : ℝ) ≤ prob ν (fun T => 2 ≤ (AB ∩ T).card) := by
    have h := sr_prob_ge_two_of_ge_one hprob hSR AB (p₀ := 1 / 2) (by norm_num) hAB_ge1
      (by linarith only [hEAB.1])
    linarith only [h, exp_neg_half_le]
  have hP_V_le2 : (499 / 1000 : ℝ) ≤ prob ν (fun T => (Vset ∩ T).card ≤ 2) := by
    have h := markov_card_le_of_ge hprob Vset hV_ge1 (k := 2) (by omega)
    norm_num at h; linarith only [h, hEV.2]
  have hP_AB_le2 : (499 / 1000 : ℝ) ≤ prob ν (fun T => (AB ∩ T).card ≤ 2) := by
    have h := markov_card_le_of_ge hprob AB hAB_ge1 (k := 2) (by omega)
    norm_num at h; linarith only [h, hEAB.2]
  have hP_V2_given_U4 : (13 / 100 : ℝ) ≤
      prob (cond ν fun T => (U ∩ T).card = 4) (fun T => (Vset ∩ T).card = 2) := by
    have hpos : 0 < prob ν (fun T => (T ∩ Vset).card + (T ∩ AB).card = (1 + 1) + (1 + 1)) := by
      convert hP_U4_pos using 1
      exact prob_congr fun T _ => by rw [inter_comm T Vset, inter_comm T AB, hcard_AB_V]; omega
    have h55 := (corollary_5_5_unit srNegativelyAssociated srClosedProjection srClosedTruncation
      theorem_2_10 srRankSeqLogConcave hprob hSR hdisj.symm (k_A := 1) (k_B := 1)
      (fun T hT => by rw [inter_comm]; exact hV_ge1 T hT)
      (fun T hT => by rw [inter_comm]; exact hAB_ge1 T hT)
      hpos (ε₁ := 393 / 1000) (ε₂ := 499 / 1000) (by norm_num) (by norm_num)
      (by convert hP_V_ge2 using 1; exact prob_congr fun T _ => by rw [inter_comm])
      (by convert hP_AB_ge2 using 1; exact prob_congr fun T _ => by rw [inter_comm])
      (by convert hP_V_le2 using 1; exact prob_congr fun T _ => by rw [inter_comm])
      (by convert hP_AB_le2 using 1; exact prob_congr fun T _ => by rw [inter_comm])).2 (by norm_num)
    have hnum : (13 / 100 : ℝ) ≤
        max (((393 / 1000 : ℝ) * (499 / 1000)) / 2)
          (((393 / 1000 : ℝ) * (499 / 1000)) *
            (1 - ((393 / 1000 : ℝ) * (499 / 1000)) / (1 - 2 * ((393 / 1000 : ℝ) * (499 / 1000))))) :=
      le_trans (by norm_num) (le_max_right _ _)
    have hcond_eq :
        prob (cond ν fun T => (T ∩ Vset).card + (T ∩ AB).card = 1 + 1 + (1 + 1))
          (fun T => (T ∩ Vset).card = 1 + 1) =
        prob (cond ν fun T => (U ∩ T).card = 4) (fun T => (Vset ∩ T).card = 2) := by
      rw [prob_cond_eq_div, prob_cond_eq_div]
      congr 1 <;> exact prob_congr fun T _ => by
        rw [inter_comm T Vset, inter_comm T AB, hcard_AB_V]; omega
    linarith only [h55, hnum, hcond_eq]
  exact ⟨hP_U4, hP_V2_given_U4⟩

private lemma lemma_5_21_core_tau_one_side {ι : Type} [Fintype ι] [DecidableEq ι]
    {ν : Finset ι → ℝ} (hprob : IsProbMeasure ν) (hSR : IsStronglyRayleigh ν)
    {X Y U : Finset ι} (hdisj : Disjoint X Y) (hU_eq : U = X ∪ Y)
    {ε₁₂ : ℝ} (hε₁₂_pos : 0 < ε₁₂) (hε₁₂ : ε₁₂ ≤ 1 / 1000)
    (hY_ge1 : ∀ T, ν T ≠ 0 → 1 ≤ (Y ∩ T).card)
    (hP_U4_pos : 0 < prob ν (fun T => (U ∩ T).card = 4))
    (hEX : (1 / 2 : ℝ) ≤ expect ν (fun T => ((X ∩ T).card : ℝ)) ∧
      expect ν (fun T => ((X ∩ T).card : ℝ)) ≤ 3 / 2)
    (hEY : 2 + (18 / 10 : ℝ) * ε₁₂ ≤ expect ν (fun T => ((Y ∩ T).card : ℝ)) ∧
      expect ν (fun T => ((Y ∩ T).card : ℝ)) ≤ 3001 / 1000) :
    let τ := truncation (projection ν U) 4
    (128 / 1000 : ℝ) ≤ prob τ (fun T => 1 ≤ (T ∩ X).card) ∧
    (43 / 100 : ℝ) * ε₁₂ ≤ prob τ (fun T => (T ∩ X).card ≤ 1) := by
  intro τ
  have hX_sub_U : X ⊆ U := hU_eq ▸ subset_union_left
  have hcard_XY : ∀ T, (U ∩ T).card = (X ∩ T).card + (Y ∩ T).card := fun T => by
    rw [hU_eq, union_inter_distrib_right,
      card_union_of_disjoint (hdisj.mono inter_subset_left inter_subset_left)]
  have hP_X_ge1 : (39 / 100 : ℝ) ≤ prob ν (fun T => 1 ≤ (X ∩ T).card) := by
    obtain ⟨hX, _, hX_law⟩ := sr_card_isBernoulliSum hprob hSR X
    rw [← hX_law (1 ≤ ·)]
    linarith only [bs_prob_ge_one hX (p₀ := 1 / 2) (by norm_num) hEX.1, exp_neg_half_le]
  have hP_X_le1 : (1 / 4 : ℝ) ≤ prob ν (fun T => (X ∩ T).card ≤ 1) := by
    have h := markov_card_le_of_ge hprob X (a := 0) (k := 1) (fun _ _ => Nat.zero_le _) (by omega)
    norm_num at h; linarith only [h, hEX.2]
  have hP_Y_le3 : (33 / 100 : ℝ) ≤ prob ν (fun T => (Y ∩ T).card ≤ 3) := by
    have h := markov_card_le_of_ge hprob Y hY_ge1 (k := 3) (by omega)
    norm_num at h; linarith only [h, hEY.2]
  have hP_Y_ge3 : (175 / 100 : ℝ) * ε₁₂ ≤ prob ν (fun T => 3 ≤ (Y ∩ T).card) := by
    obtain ⟨hX, _, hX_law⟩ := sr_card_isBernoulliSum hprob hSR Y
    have hge1 : lawProb (rankSeq (projection ν Y)) (1 ≤ ·) = 1 := by
      rw [hX_law (1 ≤ ·)]
      have : prob ν (fun T => 1 ≤ (Y ∩ T).card) = prob ν (fun _ => True) :=
        prob_congr fun T hT => by simp [hY_ge1 T hT]
      rw [this, prob_true hprob]
    have h3 := bs_prob_ge_three_of_ge_one hX hge1 (δ := (18 / 10 : ℝ) * ε₁₂)
      (by linarith only [hε₁₂_pos]) (by linarith only [hε₁₂]) hEY.1
    rw [hX_law (3 ≤ ·)] at h3
    have hexp := exp_neg_le_one_sub_add_sq_div_two (x := (18 / 10 : ℝ) * ε₁₂)
      (by linarith only [hε₁₂_pos])
    nlinarith only [h3, hexp, hε₁₂_pos, hε₁₂]
  have h54 := lemma_5_4 srNegativelyAssociated srClosedProjection theorem_2_10 srRankSeqLogConcave
    hprob hSR hdisj (n_A := 1) (n_B := 3)
    (by convert hP_U4_pos using 1; exact prob_congr fun T _ => by rw [inter_comm T X, inter_comm T Y, hcard_XY])
  constructor
  · rw [prob_truncation_projection_eq_cond U 4 (fun T => by rw [inter_assoc, inter_eq_right.mpr hX_sub_U])]
    have hcond : prob (cond ν fun T => (U ∩ T).card = 4) (fun T => 1 ≤ (T ∩ X).card) =
        prob (cond ν fun T => (T ∩ X).card + (T ∩ Y).card = 1 + 3) (fun T => 1 ≤ (T ∩ X).card) := by
      rw [prob_cond_eq_div, prob_cond_eq_div]
      congr 1 <;> exact prob_congr fun T _ => by rw [inter_comm T X, inter_comm T Y, hcard_XY]
    rw [hcond]
    have h1a : (39 / 100 : ℝ) ≤ prob ν (fun T => 1 ≤ (T ∩ X).card) := by
      convert hP_X_ge1 using 1; exact prob_congr fun T _ => by rw [inter_comm]
    have h1b : (33 / 100 : ℝ) ≤ prob ν (fun T => (T ∩ Y).card ≤ 3) := by
      convert hP_Y_le3 using 1; exact prob_congr fun T _ => by rw [inter_comm]
    exact le_trans (by norm_num)
      (le_trans (mul_le_mul h1a h1b (by norm_num) (by linarith only [h1a])) h54.1.2)
  · rw [prob_truncation_projection_eq_cond U 4 (fun T => by rw [inter_assoc, inter_eq_right.mpr hX_sub_U])]
    have hcond : prob (cond ν fun T => (U ∩ T).card = 4) (fun T => (T ∩ X).card ≤ 1) =
        prob (cond ν fun T => (T ∩ X).card + (T ∩ Y).card = 1 + 3) (fun T => (T ∩ X).card ≤ 1) := by
      rw [prob_cond_eq_div, prob_cond_eq_div]
      congr 1 <;> exact prob_congr fun T _ => by rw [inter_comm T X, inter_comm T Y, hcard_XY]
    rw [hcond]
    have h1a : (1 / 4 : ℝ) ≤ prob ν (fun T => (T ∩ X).card ≤ 1) := by
      convert hP_X_le1 using 1; exact prob_congr fun T _ => by rw [inter_comm]
    have h1b : (175 / 100 : ℝ) * ε₁₂ ≤ prob ν (fun T => 3 ≤ (T ∩ Y).card) := by
      convert hP_Y_ge3 using 1; exact prob_congr fun T _ => by rw [inter_comm]
    exact le_trans (by linarith only [hε₁₂_pos])
      (le_trans (mul_le_mul h1a h1b (by linarith only [hε₁₂_pos]) (by linarith only [h1a])) h54.2.2)

private lemma lemma_5_21_core {ι : Type} [Fintype ι] [DecidableEq ι]
    {ν : Finset ι → ℝ} (hprob : IsProbMeasure ν) (hSR : IsStronglyRayleigh ν)
    {A' B' Vset : Finset ι}
    (hdisj_AB : Disjoint A' B') (hdisj_AV : Disjoint A' Vset) (hdisj_BV : Disjoint B' Vset)
    {ε₁₂ : ℝ} (hε₁₂_pos : 0 < ε₁₂) (hε₁₂ : ε₁₂ ≤ 1 / 1000)
    (hAB_ge1 : ∀ T, ν T ≠ 0 → 1 ≤ ((A' ∪ B') ∩ T).card)
    (hV_ge1 : ∀ T, ν T ≠ 0 → 1 ≤ (Vset ∩ T).card)
    (hEA : (1 / 2 : ℝ) ≤ expect ν (fun T => ((A' ∩ T).card : ℝ)) ∧
      expect ν (fun T => ((A' ∩ T).card : ℝ)) ≤ 3 / 2)
    (hEB : (1 / 2 : ℝ) ≤ expect ν (fun T => ((B' ∩ T).card : ℝ)) ∧
      expect ν (fun T => ((B' ∩ T).card : ℝ)) ≤ 3 / 2)
    (hEV : (3 / 2 : ℝ) ≤ expect ν (fun T => ((Vset ∩ T).card : ℝ)) ∧
      expect ν (fun T => ((Vset ∩ T).card : ℝ)) ≤ 2001 / 1000)
    (hEAB : (3 / 2 : ℝ) ≤ expect ν (fun T => (((A' ∪ B') ∩ T).card : ℝ)) ∧
      expect ν (fun T => (((A' ∪ B') ∩ T).card : ℝ)) ≤ 2001 / 1000)
    (hEBV : 2 + (18 / 10 : ℝ) * ε₁₂ ≤ expect ν (fun T => (((B' ∪ Vset) ∩ T).card : ℝ)) ∧
      expect ν (fun T => (((B' ∪ Vset) ∩ T).card : ℝ)) ≤ 3001 / 1000)
    (hEAV : 2 + (18 / 10 : ℝ) * ε₁₂ ≤ expect ν (fun T => (((A' ∪ Vset) ∩ T).card : ℝ)) ∧
      expect ν (fun T => (((A' ∪ Vset) ∩ T).card : ℝ)) ≤ 3001 / 1000)
    (hEU : 3 + (175 / 100 : ℝ) * ε₁₂ ≤ expect ν (fun T => ((((A' ∪ B') ∪ Vset) ∩ T).card : ℝ)) ∧
      expect ν (fun T => ((((A' ∪ B') ∪ Vset) ∩ T).card : ℝ)) ≤ 401 / 100) :
    (17 / 10 : ℝ) * ε₁₂ * (13 / 100) * ((5 / 100) * ε₁₂) ≤
      prob ν (fun T => (A' ∩ T).card = 1 ∧ (B' ∩ T).card = 1 ∧ (Vset ∩ T).card = 2) := by
  let U := (A' ∪ B') ∪ Vset
  have hdisj_AB_V : Disjoint (A' ∪ B') Vset := Finset.disjoint_union_left.mpr ⟨hdisj_AV, hdisj_BV⟩
  have hdisj_A_BV : Disjoint A' (B' ∪ Vset) := Finset.disjoint_union_right.mpr ⟨hdisj_AB, hdisj_AV⟩
  have hdisj_B_AV : Disjoint B' (A' ∪ Vset) := Finset.disjoint_union_right.mpr ⟨hdisj_AB.symm, hdisj_BV⟩
  have hcard_U : ∀ T, (U ∩ T).card = (A' ∩ T).card + (B' ∩ T).card + (Vset ∩ T).card := fun T => by
    rw [union_inter_distrib_right,
      card_union_of_disjoint (hdisj_AB_V.mono inter_subset_left inter_subset_left),
      union_inter_distrib_right,
      card_union_of_disjoint (hdisj_AB.mono inter_subset_left inter_subset_left)]
  obtain ⟨hP_U4, hP_V2_given_U4⟩ :=
    lemma_5_21_core_V2 hprob hSR hdisj_AB_V hε₁₂_pos hε₁₂ hAB_ge1 hV_ge1 hEV hEAB hEU
  have hP_U4_pos : 0 < prob ν (fun T => (U ∩ T).card = 4) := by linarith only [hP_U4, hε₁₂_pos]
  let νU := projection ν U
  have hνU_prob : IsProbMeasure νU := isProbMeasure_projection hprob U
  have hνU_SR : IsStronglyRayleigh νU := srClosedProjection ι ν U hprob hSR
  have hνU_pos4 : 0 < rankSeq νU 4 := by
    rw [rankSeq_projection]; convert hP_U4_pos using 1; exact prob_congr fun T _ => by rw [inter_comm]
  let τ := truncation νU 4
  have hτ_prob : IsProbMeasure τ := isProbMeasure_truncation hνU_prob hνU_pos4
  have hτ_SR : IsStronglyRayleigh τ := srClosedTruncation ι νU 4 hνU_prob hνU_SR hνU_pos4
  have hA'_sub_U : A' ⊆ U := subset_union_left.trans subset_union_left
  have hB'_sub_U : B' ⊆ U := subset_union_right.trans subset_union_left
  have hBV_ge1 : ∀ T, ν T ≠ 0 → 1 ≤ ((B' ∪ Vset) ∩ T).card := fun T hT =>
    le_trans (hV_ge1 T hT) (card_le_card (inter_subset_inter_right subset_union_right))
  have hAV_ge1 : ∀ T, ν T ≠ 0 → 1 ≤ ((A' ∪ Vset) ∩ T).card := fun T hT =>
    le_trans (hV_ge1 T hT) (card_le_card (inter_subset_inter_right subset_union_right))
  obtain ⟨hτ_A_ge1, hτ_A_le1⟩ := lemma_5_21_core_tau_one_side hprob hSR hdisj_A_BV
    (show U = A' ∪ (B' ∪ Vset) by dsimp only [U]; ac_rfl) hε₁₂_pos hε₁₂ hBV_ge1 hP_U4_pos hEA hEBV
  obtain ⟨hτ_B_ge1, hτ_B_le1⟩ := lemma_5_21_core_tau_one_side hprob hSR hdisj_B_AV
    (show U = B' ∪ (A' ∪ Vset) by dsimp only [U]; ac_rfl) hε₁₂_pos hε₁₂ hAV_ge1 hP_U4_pos hEB hEAV
  have hτ_AB2 : (13 / 100 : ℝ) ≤ prob τ (fun T => (T ∩ A').card + (T ∩ B').card = 2) := by
    rw [prob_truncation_projection_eq_cond U 4 (fun T => by
      rw [inter_assoc, inter_eq_right.mpr hA'_sub_U, inter_assoc, inter_eq_right.mpr hB'_sub_U])]
    have hEq : prob (cond ν fun T => (U ∩ T).card = 4)
        (fun T => (T ∩ A').card + (T ∩ B').card = 2) =
        prob (cond ν fun T => (U ∩ T).card = 4) (fun T => (Vset ∩ T).card = 2) := by
      rw [prob_cond_eq_div, prob_cond_eq_div]
      congr 1; exact prob_congr fun T _ => by rw [hcard_U, inter_comm T A', inter_comm T B']; omega
    rw [hEq]; exact hP_V2_given_U4
  have hτ_AB2_pos : 0 < prob τ (fun T => (T ∩ A').card + (T ∩ B').card = 2) := by
    linarith only [hτ_AB2]
  have hτ_A1_given_AB2 : (5 / 100 : ℝ) * ε₁₂ ≤
      prob (cond τ fun T => (T ∩ A').card + (T ∩ B').card = 2) (fun T => (T ∩ A').card = 1) := by
    set e55 : ℝ := (128 / 1000 : ℝ) * ((43 / 100 : ℝ) * ε₁₂) with he55
    have h55 := (corollary_5_5_one_one srNegativelyAssociated srClosedProjection srClosedTruncation
      theorem_2_10 srRankSeqLogConcave hτ_prob hτ_SR hdisj_AB hτ_AB2_pos
      (ε₁ := 128 / 1000) (ε₂ := (43 / 100 : ℝ) * ε₁₂) (by norm_num) (by linarith only [hε₁₂_pos])
      hτ_A_ge1 hτ_B_ge1 hτ_A_le1 hτ_B_le1).2 (by linarith only [hε₁₂])
    have h12e : (99 / 100 : ℝ) ≤ 1 - 2 * e55 := by linarith only [hε₁₂, he55]
    have he_small : e55 ≤ 1 / 1000 := by linarith only [hε₁₂, he55]
    have hfrac : e55 / (1 - 2 * e55) ≤ 1 / 100 := by
      rw [div_le_iff₀ (by linarith only [h12e])]; linarith only [h12e, he_small]
    have hlow : (5 / 100 : ℝ) * ε₁₂ ≤ e55 * (1 - e55 / (1 - 2 * e55)) := by
      nlinarith only [hε₁₂_pos, hfrac, he55]
    exact le_trans hlow (le_trans (le_max_right _ _) h55)
  have hτ_joint : prob τ (fun T => (T ∩ A').card = 1 ∧ (T ∩ A').card + (T ∩ B').card = 2) =
      prob (cond ν fun T => (U ∩ T).card = 4)
        (fun T => (A' ∩ T).card = 1 ∧ (B' ∩ T).card = 1 ∧ (Vset ∩ T).card = 2) := by
    rw [prob_truncation_projection_eq_cond U 4 (fun T => by
      rw [inter_assoc, inter_eq_right.mpr hA'_sub_U, inter_assoc, inter_eq_right.mpr hB'_sub_U]),
      prob_cond_eq_div, prob_cond_eq_div]
    congr 1; exact prob_congr fun T _ => by rw [hcard_U, inter_comm T A', inter_comm T B']; omega
  have h1 : prob ν (fun T => (A' ∩ T).card = 1 ∧ (B' ∩ T).card = 1 ∧ (Vset ∩ T).card = 2) =
      prob ν (fun T => (U ∩ T).card = 4) *
        prob (cond ν fun T => (U ∩ T).card = 4)
          (fun T => (A' ∩ T).card = 1 ∧ (B' ∩ T).card = 1 ∧ (Vset ∩ T).card = 2) := by
    rw [prob_cond_eq_div, mul_div_cancel₀ _ (ne_of_gt hP_U4_pos)]
    exact prob_congr fun T _ => by rw [hcard_U]; omega
  have h2 : prob (cond ν fun T => (U ∩ T).card = 4)
      (fun T => (A' ∩ T).card = 1 ∧ (B' ∩ T).card = 1 ∧ (Vset ∩ T).card = 2) =
      prob τ (fun T => (T ∩ A').card + (T ∩ B').card = 2) *
        prob (cond τ fun T => (T ∩ A').card + (T ∩ B').card = 2) (fun T => (T ∩ A').card = 1) := by
    rw [← hτ_joint, prob_cond_eq_div, mul_div_cancel₀ _ (ne_of_gt hτ_AB2_pos)]
  rw [h1, h2]
  have hprod2 := mul_le_mul hτ_AB2 hτ_A1_given_AB2 (by linarith only [hε₁₂_pos]) (by linarith only [hτ_AB2])
  have hprod3 := mul_le_mul hP_U4 hprod2 (by positivity) (by linarith only [hP_U4, hε₁₂_pos])
  linarith only [hprod3]

/-! ### Lemma 5.21 (`lem:x_e<=1/2-eps1`) -/

/-- Symmetric balanced-partition version of Lemma 5.21 (`lem:x_e<=1/2-eps1`). See
`corrections/paper.md`, "Lemma 5.21, the constant from Markov's inequality". -/
theorem lemma_5_21_of_balanced {V : Type} [Fintype V] [DecidableEq V]
    {x₀ : Sym2 V → ℝ} {u₀ v₀ : V} {ε_η ε₁₁ ε₁₂ : ℝ}
    {H : Hierarchy x₀ u₀ v₀ ε_η} {μ : Finset (Sym2 V) → ℝ}
    {u v : Finset V} {A B C : Finset (Sym2 V)}
    (hx₀ : IsHeldKarpFeasible x₀)
    (hμ : IsMaxEntropyDist H.E x₀ μ)
    (hε₁₂_pos : 0 < ε₁₂) (hε₁₂ : ε₁₂ ≤ 1 / 1000)
    (_hε₁₁_nn : 0 ≤ ε₁₁) (hε₁₁ : 12 * ε₁₁ ≤ ε₁₂)
    (hε_η_nn : 0 ≤ ε_η) (hε_η : ε_η ≤ ε₁₂ ^ 2)
    (hu : u ∈ H.cuts) (hv : v ∈ H.cuts) (huv : Disjoint u v)
    (hpart : IsBalancedCutPartition H ε₁₁ u A B C)
    (hxe : H.bundleWeight (H.topBundle u v) ≤ 1 / 2 - ε₁₂) :
    (5 / 1000 : ℝ) * ε₁₂ ^ 2 ≤ prob211Happy H μ A B C u v := by
  have hE : ∀ e ∈ H.E, ¬ e.IsDiag := fun _ he => H.mem_E_not_isDiag he
  have hSR_μ : IsStronglyRayleigh μ := maxEntropyIsSR V H.E x₀ μ hE hμ
  have hη_small : ε_η ≤ ε₁₂ / 1000 := by nlinarith
  let eB : Finset (Sym2 V) := H.topBundle u v
  let A' : Finset (Sym2 V) := A \ eB
  let B' : Finset (Sym2 V) := B \ eB
  let Vset : Finset (Sym2 V) := cut H.E v \ eB
  let K : Finset (Sym2 V) := C ∪ eB
  have heB_eq : eB = cut H.E u ∩ cut H.E v :=
    (cut_inter_cut_eq_edgesBetween_of_disjoint H.E huv).symm
  have heB_sub_u : eB ⊆ cut H.E u := heB_eq ▸ inter_subset_left
  have heB_sub_v : eB ⊆ cut H.E v := heB_eq ▸ inter_subset_right
  have hA'_sub_E : A' ⊆ H.E := sdiff_subset.trans (hpart.A_subset.trans (cut_subset H.E u))
  have hB'_sub_E : B' ⊆ H.E := sdiff_subset.trans (hpart.B_subset.trans (cut_subset H.E u))
  have hV_sub_E : Vset ⊆ H.E := sdiff_subset.trans (cut_subset H.E v)
  have hK_sub_E : K ⊆ H.E :=
    union_subset (hpart.C_subset.trans (cut_subset H.E u)) (heB_sub_u.trans (cut_subset H.E u))
  have hdisj_A'B' : Disjoint A' B' := hpart.disjoint_AB.mono sdiff_subset sdiff_subset
  have hdisj_A'V : Disjoint A' Vset := by
    rw [Finset.disjoint_left]; intro e heA heV
    exact (mem_sdiff.mp heA).2 (heB_eq ▸ mem_inter.mpr ⟨hpart.A_subset (mem_sdiff.mp heA).1, (mem_sdiff.mp heV).1⟩)
  have hdisj_B'V : Disjoint B' Vset := by
    rw [Finset.disjoint_left]; intro e heB' heV
    exact (mem_sdiff.mp heB').2 (heB_eq ▸ mem_inter.mpr ⟨hpart.B_subset (mem_sdiff.mp heB').1, (mem_sdiff.mp heV).1⟩)
  have hdisj_A'K : Disjoint A' K :=
    Finset.disjoint_union_right.mpr
      ⟨hpart.disjoint_AC.mono_left sdiff_subset, disjoint_sdiff_self_left⟩
  have hdisj_B'K : Disjoint B' K :=
    Finset.disjoint_union_right.mpr
      ⟨hpart.disjoint_BC.mono_left sdiff_subset, disjoint_sdiff_self_left⟩
  have hdisj_VK : Disjoint Vset K := by
    refine Finset.disjoint_union_right.mpr ⟨?_, disjoint_sdiff_self_left⟩
    rw [Finset.disjoint_left]; intro e heV heC
    exact (mem_sdiff.mp heV).2 (heB_eq ▸ mem_inter.mpr ⟨hpart.C_subset heC, (mem_sdiff.mp heV).1⟩)
  have hdisj_cut_u_uv : Disjoint (cut H.E u) (edgesIn H.E u ∪ edgesIn H.E v) :=
    Finset.disjoint_union_right.mpr
      ⟨disjoint_cut_edgesIn_self H.E u, disjoint_cut_edgesIn_of_disjoint H.E huv⟩
  have hdisj_cut_v_uv : Disjoint (cut H.E v) (edgesIn H.E u ∪ edgesIn H.E v) :=
    Finset.disjoint_union_right.mpr
      ⟨disjoint_cut_edgesIn_of_disjoint H.E huv.symm, disjoint_cut_edgesIn_self H.E v⟩
  have hx_nonneg : ∀ e, 0 ≤ x₀ e := fun e => hx₀.2.2.1 e
  have hcut_u_le : ∑ e ∈ cut H.E u, x₀ e ≤ 2 + ε_η := H.nearMinCut u hu
  have hcut_v_ge : 2 ≤ ∑ e ∈ cut H.E v, x₀ e := H.two_le_cut_of_isHeldKarpFeasible hx₀ hv
  have hcut_v_le : ∑ e ∈ cut H.E v, x₀ e ≤ 2 + ε_η := H.nearMinCut v hv
  have hxe_le : ∑ e ∈ eB, x₀ e ≤ 1 / 2 - ε₁₂ := hxe
  have hA_ge : 1 - ε₁₁ ≤ ∑ e ∈ A, x₀ e := hpart.weight_A_ge
  have hB_ge : 1 - ε₁₁ ≤ ∑ e ∈ B, x₀ e := hpart.weight_B_ge
  have hA_le : ∑ e ∈ A, x₀ e ≤ 1 + ε₁₁ + ε_η := hpart.weight_A_le hx₀ hu
  have hB_le : ∑ e ∈ B, x₀ e ≤ 1 + ε₁₁ + ε_η := hpart.weight_B_le hx₀ hu
  have hC_le : ∑ e ∈ C, x₀ e ≤ 2 * ε₁₁ + ε_η := hpart.weight_C_le hu
  have hA'_w : ∑ e ∈ A', x₀ e = (∑ e ∈ A, x₀ e) - ∑ e ∈ A ∩ eB, x₀ e := by
    have h : (∑ e ∈ A \ eB, x₀ e) + ∑ e ∈ A ∩ eB, x₀ e = ∑ e ∈ A, x₀ e := by
      rw [← sum_union (disjoint_sdiff_inter A eB), sdiff_union_inter]
    linarith
  have hB'_w : ∑ e ∈ B', x₀ e = (∑ e ∈ B, x₀ e) - ∑ e ∈ B ∩ eB, x₀ e := by
    have h : (∑ e ∈ B \ eB, x₀ e) + ∑ e ∈ B ∩ eB, x₀ e = ∑ e ∈ B, x₀ e := by
      rw [← sum_union (disjoint_sdiff_inter B eB), sdiff_union_inter]
    linarith
  have hV_w : ∑ e ∈ Vset, x₀ e = (∑ e ∈ cut H.E v, x₀ e) - ∑ e ∈ eB, x₀ e := by
    have h : (∑ e ∈ cut H.E v \ eB, x₀ e) + ∑ e ∈ eB, x₀ e = ∑ e ∈ cut H.E v, x₀ e := by
      rw [← sum_union disjoint_sdiff_self_left, sdiff_union_of_subset heB_sub_v]
    linarith
  have heB_split : (∑ e ∈ A ∩ eB, x₀ e) + (∑ e ∈ B ∩ eB, x₀ e) ≤ ∑ e ∈ eB, x₀ e := by
    rw [← sum_union (hpart.disjoint_AB.mono inter_subset_left inter_subset_left)]
    exact sum_le_sum_of_subset_of_nonneg (union_subset inter_subset_right inter_subset_right)
      fun e _ _ => hx_nonneg e
  have hAe_nn : 0 ≤ ∑ e ∈ A ∩ eB, x₀ e := sum_nonneg fun e _ => hx_nonneg e
  have hBe_nn : 0 ≤ ∑ e ∈ B ∩ eB, x₀ e := sum_nonneg fun e _ => hx_nonneg e
  have hK_w_le : ∑ e ∈ K, x₀ e ≤ (∑ e ∈ C, x₀ e) + ∑ e ∈ eB, x₀ e := by
    have h := sum_union_inter (s₁ := C) (s₂ := eB) (f := x₀)
    have hnn : 0 ≤ ∑ e ∈ C ∩ eB, x₀ e := sum_nonneg fun e _ => hx_nonneg e
    linarith
  have hABK_union : (A' ∪ B') ∪ K = cut H.E u := by
    ext e; simp only [A', B', K, mem_union, mem_sdiff]
    rw [← hpart.union_eq, mem_union, mem_union]
    constructor
    · rintro ((⟨h, _⟩ | ⟨h, _⟩) | (h | h))
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr h)
      · exact Or.inr h
      · have := heB_sub_u h; rw [← hpart.union_eq, mem_union, mem_union] at this; exact this
    · rintro ((h | h) | h)
      · by_cases he : e ∈ eB; exact Or.inr (Or.inr he); exact Or.inl (Or.inl ⟨h, he⟩)
      · by_cases he : e ∈ eB; exact Or.inr (Or.inr he); exact Or.inl (Or.inr ⟨h, he⟩)
      · exact Or.inr (Or.inl h)
  have hAB'_K_sum : (∑ e ∈ A' ∪ B', x₀ e) + ∑ e ∈ K, x₀ e = ∑ e ∈ cut H.E u, x₀ e := by
    rw [← sum_union (Finset.disjoint_union_left.mpr ⟨hdisj_A'K, hdisj_B'K⟩), hABK_union]
  -- Step 1: Condition `μ` on `{u, v are trees}` to get `μ₁`.
  let μ₁ := cond μ fun T => IsTreeOn H.E u T ∧ IsTreeOn H.E v T
  obtain ⟨hP1_ge, hTree1, hSR1, hExp1_raw⟩ :=
    sr_cond_two_trees H hx₀ hμ.1 hμ.2.1 hSR_μ hu hv huv (by linarith)
  have hExp1 : ∀ F : Finset (Sym2 V), F ⊆ H.E → Disjoint F (edgesIn H.E u ∪ edgesIn H.E v) →
      (∑ e ∈ F, x₀ e) - ε_η ≤ expect μ₁ (fun T => ((F ∩ T).card : ℝ)) ∧
        expect μ₁ (fun T => ((F ∩ T).card : ℝ)) ≤ ∑ e ∈ F, x₀ e := by
    intro F hFE hFuv
    have h := hExp1_raw F hFuv
    rw [expect_card_inter_of_hasMarginals hμ.2.1 hFE] at h
    exact h
  have hP1_pos : 0 < prob μ (fun T => IsTreeOn H.E u T ∧ IsTreeOn H.E v T) := by linarith
  -- Step 2: Condition `μ₁` on `K_T = 0` (`C_T = 0 ∧ eB_T = 0`) to get `ν`.
  let ν := cond μ₁ fun T => (K ∩ T).card = 0
  have hK_disj_uv : Disjoint K (edgesIn H.E u ∪ edgesIn H.E v) :=
    hdisj_cut_u_uv.mono_left (union_subset hpart.C_subset heB_sub_u)
  have hExp1_K : expect μ₁ (fun T => ((K ∩ T).card : ℝ)) ≤ ∑ e ∈ K, x₀ e :=
    (hExp1 K hK_sub_E hK_disj_uv).2
  have hP2_ge : 1 - (∑ e ∈ K, x₀ e) ≤ prob μ₁ (fun T => (K ∩ T).card = 0) := by
    linarith [one_sub_expect_le_prob_card_zero hTree1.1 K]
  have hP2_pos : 0 < prob μ₁ (fun T => (K ∩ T).card = 0) := by linarith
  have hJoint_ge : (1 / 2 : ℝ) ≤
      prob μ (fun T => (IsTreeOn H.E u T ∧ IsTreeOn H.E v T) ∧ (K ∩ T).card = 0) := by
    rw [prob_and_eq_mul_cond hP1_pos]
    have h1 : 1 / 2 + (5 / 6 : ℝ) * ε₁₂ - ε_η ≤ prob μ₁ (fun T => (K ∩ T).card = 0) := by linarith
    have h2 : (1 / 2 : ℝ) ≤ (1 - ε_η) * (1 / 2 + (5 / 6 : ℝ) * ε₁₂ - ε_η) := by nlinarith
    have h3 := mul_le_mul hP1_ge h1 (by linarith) (by linarith)
    linarith
  have hTree_ν : IsSpanningTreeDist H.E ν := isSpanningTreeDist_cond hTree1 hP2_pos
  have hSR_ν : IsStronglyRayleigh ν := (sr_cond_card_zero_spanningTree hTree1 hSR1 K hP2_pos).2
  have hν_supp : ∀ T, ν T ≠ 0 →
      IsSpanningTree H.E T ∧ IsTreeOn H.E u T ∧ IsTreeOn H.E v T ∧ (K ∩ T).card = 0 := by
    intro T hT
    have hK0 : (K ∩ T).card = 0 := by
      by_contra hne; apply hT
      dsimp only [ν, cond]; rw [ite_eq_right]; exact fun h => absurd h hne
    have hμ₁_ne : μ₁ T ≠ 0 := by
      intro hz; apply hT; simp [ν, cond, hz]
    have hT0 : IsTreeOn H.E u T ∧ IsTreeOn H.E v T := by
      by_contra h; apply hμ₁_ne; simp [μ₁, cond, h]
    exact ⟨hTree_ν.2 T hT, hT0.1, hT0.2, hK0⟩
  have hν_AB_ge1 : ∀ T, ν T ≠ 0 → 1 ≤ ((A' ∪ B') ∩ T).card := by
    intro T hT
    rcases hν_supp T hT with ⟨hsp, _, _, hK0⟩
    have hcut1 := isSpanningTree_cut_card_ge_one hsp (H.nonempty u hu)
      ⟨u₀, mem_compl.mpr (H.u₀_not_mem u hu)⟩
    have heq : (cut H.E u ∩ T).card = ((A' ∪ B') ∩ T).card := by
      rw [← hABK_union, union_inter_distrib_right,
        card_union_of_disjoint ((Finset.disjoint_union_left.mpr ⟨hdisj_A'K, hdisj_B'K⟩).mono
          inter_subset_left inter_subset_left), hK0, add_zero]
    omega
  have hν_V_ge1 : ∀ T, ν T ≠ 0 → 1 ≤ (Vset ∩ T).card := by
    intro T hT
    rcases hν_supp T hT with ⟨hsp, _, _, hK0⟩
    have hcut1 := isSpanningTree_cut_card_ge_one hsp (H.nonempty v hv)
      ⟨u₀, mem_compl.mpr (H.u₀_not_mem v hv)⟩
    have heB0 : (eB ∩ T).card = 0 :=
      Nat.eq_zero_of_le_zero (hK0 ▸ card_le_card (inter_subset_inter_right subset_union_right))
    have heq : (cut H.E v ∩ T).card = (Vset ∩ T).card := by
      have hcov : Vset ∪ eB = cut H.E v := sdiff_union_of_subset heB_sub_v
      rw [← hcov, union_inter_distrib_right,
        card_union_of_disjoint (disjoint_sdiff_self_left.mono inter_subset_left inter_subset_left),
        heB0, add_zero]
    omega
  have hExp_ν : ∀ F : Finset (Sym2 V), F ⊆ H.E → Disjoint F K →
      Disjoint F (edgesIn H.E u ∪ edgesIn H.E v) →
      (∑ e ∈ F, x₀ e) - ε_η ≤ expect ν (fun T => ((F ∩ T).card : ℝ)) ∧
        expect ν (fun T => ((F ∩ T).card : ℝ)) ≤ (∑ e ∈ F, x₀ e) + ∑ e ∈ K, x₀ e := by
    intro F hFE hFK hFuv
    have h1 := hExp1 F hFE hFuv
    have h2 := cond_card_zero_expect_bounds hE hTree1 hSR1 hFK.symm hP2_pos
    exact ⟨by linarith [h1.1, h2.1], by linarith [h1.2, h2.2, hExp1_K]⟩
  have hEA' := hExp_ν A' hA'_sub_E hdisj_A'K (hdisj_cut_u_uv.mono_left (sdiff_subset.trans hpart.A_subset))
  have hEB' := hExp_ν B' hB'_sub_E hdisj_B'K (hdisj_cut_u_uv.mono_left (sdiff_subset.trans hpart.B_subset))
  have hEV := hExp_ν Vset hV_sub_E hdisj_VK (hdisj_cut_v_uv.mono_left sdiff_subset)
  have hEAB_raw := hExp_ν (A' ∪ B') (union_subset hA'_sub_E hB'_sub_E)
    (Finset.disjoint_union_left.mpr ⟨hdisj_A'K, hdisj_B'K⟩)
    (hdisj_cut_u_uv.mono_left (union_subset (sdiff_subset.trans hpart.A_subset) (sdiff_subset.trans hpart.B_subset)))
  have hEBV_raw := hExp_ν (B' ∪ Vset) (union_subset hB'_sub_E hV_sub_E)
    (Finset.disjoint_union_left.mpr ⟨hdisj_B'K, hdisj_VK⟩)
    (Finset.disjoint_union_left.mpr
      ⟨hdisj_cut_u_uv.mono_left (sdiff_subset.trans hpart.B_subset),
       hdisj_cut_v_uv.mono_left sdiff_subset⟩)
  have hEAV_raw := hExp_ν (A' ∪ Vset) (union_subset hA'_sub_E hV_sub_E)
    (Finset.disjoint_union_left.mpr ⟨hdisj_A'K, hdisj_VK⟩)
    (Finset.disjoint_union_left.mpr
      ⟨hdisj_cut_u_uv.mono_left (sdiff_subset.trans hpart.A_subset),
       hdisj_cut_v_uv.mono_left sdiff_subset⟩)
  have hdisj_AB_V : Disjoint (A' ∪ B') Vset := Finset.disjoint_union_left.mpr ⟨hdisj_A'V, hdisj_B'V⟩
  have hEU_raw := hExp_ν ((A' ∪ B') ∪ Vset) (union_subset (union_subset hA'_sub_E hB'_sub_E) hV_sub_E)
    (Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨hdisj_A'K, hdisj_B'K⟩, hdisj_VK⟩)
    (Finset.disjoint_union_left.mpr
      ⟨hdisj_cut_u_uv.mono_left (union_subset (sdiff_subset.trans hpart.A_subset) (sdiff_subset.trans hpart.B_subset)),
       hdisj_cut_v_uv.mono_left sdiff_subset⟩)
  have hE_A'_bounds : (1 / 2 : ℝ) ≤ expect ν (fun T => ((A' ∩ T).card : ℝ)) ∧
      expect ν (fun T => ((A' ∩ T).card : ℝ)) ≤ 3 / 2 := by
    constructor <;> linarith [hEA'.1, hEA'.2, hA'_w, hA_ge, hA_le, hC_le, hK_w_le, heB_split, hAe_nn, hBe_nn, hxe_le]
  have hE_B'_bounds : (1 / 2 : ℝ) ≤ expect ν (fun T => ((B' ∩ T).card : ℝ)) ∧
      expect ν (fun T => ((B' ∩ T).card : ℝ)) ≤ 3 / 2 := by
    constructor <;> linarith [hEB'.1, hEB'.2, hB'_w, hB_ge, hB_le, hC_le, hK_w_le, heB_split, hAe_nn, hBe_nn, hxe_le]
  have hE_V_bounds : (3 / 2 : ℝ) ≤ expect ν (fun T => ((Vset ∩ T).card : ℝ)) ∧
      expect ν (fun T => ((Vset ∩ T).card : ℝ)) ≤ 2001 / 1000 := by
    constructor <;> linarith [hEV.1, hEV.2, hV_w, hcut_v_ge, hcut_v_le, hC_le, hK_w_le, hxe_le]
  have hE_AB_bounds : (3 / 2 : ℝ) ≤ expect ν (fun T => (((A' ∪ B') ∩ T).card : ℝ)) ∧
      expect ν (fun T => (((A' ∪ B') ∩ T).card : ℝ)) ≤ 2001 / 1000 := by
    have hsumAB : ∑ e ∈ A' ∪ B', x₀ e = (∑ e ∈ A', x₀ e) + ∑ e ∈ B', x₀ e := sum_union hdisj_A'B'
    constructor
    · linarith [hEAB_raw.1, hsumAB, hA'_w, hB'_w, hA_ge, hB_ge, heB_split, hxe_le]
    · linarith [hEAB_raw.2, hAB'_K_sum, hcut_u_le]
  have hE_BV_bounds : 2 + (18 / 10 : ℝ) * ε₁₂ ≤ expect ν (fun T => (((B' ∪ Vset) ∩ T).card : ℝ)) ∧
      expect ν (fun T => (((B' ∪ Vset) ∩ T).card : ℝ)) ≤ 3001 / 1000 := by
    have hsumBV : ∑ e ∈ B' ∪ Vset, x₀ e = (∑ e ∈ B', x₀ e) + ∑ e ∈ Vset, x₀ e := sum_union hdisj_B'V
    constructor
    · linarith [hEBV_raw.1, hsumBV, hB'_w, hV_w, hB_ge, hcut_v_ge, heB_split, hAe_nn, hxe_le]
    · linarith [hEBV_raw.2, hsumBV, hB'_w, hV_w, hB_le, hcut_v_le, hC_le, hK_w_le, hBe_nn]
  have hE_AV_bounds : 2 + (18 / 10 : ℝ) * ε₁₂ ≤ expect ν (fun T => (((A' ∪ Vset) ∩ T).card : ℝ)) ∧
      expect ν (fun T => (((A' ∪ Vset) ∩ T).card : ℝ)) ≤ 3001 / 1000 := by
    have hsumAV : ∑ e ∈ A' ∪ Vset, x₀ e = (∑ e ∈ A', x₀ e) + ∑ e ∈ Vset, x₀ e := sum_union hdisj_A'V
    constructor
    · linarith [hEAV_raw.1, hsumAV, hA'_w, hV_w, hA_ge, hcut_v_ge, heB_split, hBe_nn, hxe_le]
    · linarith [hEAV_raw.2, hsumAV, hA'_w, hV_w, hA_le, hcut_v_le, hC_le, hK_w_le, hAe_nn]
  have hE_U_bounds : 3 + (175 / 100 : ℝ) * ε₁₂ ≤ expect ν (fun T => ((((A' ∪ B') ∪ Vset) ∩ T).card : ℝ)) ∧
      expect ν (fun T => ((((A' ∪ B') ∪ Vset) ∩ T).card : ℝ)) ≤ 401 / 100 := by
    have hadd : expect ν (fun T => ((((A' ∪ B') ∪ Vset) ∩ T).card : ℝ)) =
        expect ν (fun T => (((A' ∪ B') ∩ T).card : ℝ)) + expect ν (fun T => ((Vset ∩ T).card : ℝ)) :=
      expect_card_inter_union_of_disjoint ν hdisj_AB_V
    have hsumU : ∑ e ∈ (A' ∪ B') ∪ Vset, x₀ e = (∑ e ∈ A', x₀ e) + (∑ e ∈ B', x₀ e) + ∑ e ∈ Vset, x₀ e := by
      rw [sum_union hdisj_AB_V, sum_union hdisj_A'B']
    constructor
    · linarith [hEU_raw.1, hsumU, hA'_w, hB'_w, hV_w, hA_ge, hB_ge, hcut_v_ge, heB_split, hxe_le]
    · linarith [hadd, hE_AB_bounds.2, hE_V_bounds.2]
  -- Step 3: Apply the SR core bound on `ν`.
  have hν_good := lemma_5_21_core hTree_ν.1 hSR_ν hdisj_A'B' hdisj_A'V hdisj_B'V
    hε₁₂_pos hε₁₂ hν_AB_ge1 hν_V_ge1 hE_A'_bounds hE_B'_bounds hE_V_bounds hE_AB_bounds
    hE_BV_bounds hE_AV_bounds hE_U_bounds
  -- Step 4: Translate back to `prob211Happy H μ A B C u v`.
  have hJoint_pos' : 0 < prob μ (fun T => (K ∩ T).card = 0 ∧ (IsTreeOn H.E u T ∧ IsTreeOn H.E v T)) := by
    have hcomm : prob μ (fun T => (K ∩ T).card = 0 ∧ (IsTreeOn H.E u T ∧ IsTreeOn H.E v T)) =
        prob μ (fun T => (IsTreeOn H.E u T ∧ IsTreeOn H.E v T) ∧ (K ∩ T).card = 0) :=
      prob_congr fun _ _ => and_comm
    linarith only [hJoint_ge, hcomm]
  have hν_eq_cond_joint : ν =
      cond μ (fun T => (K ∩ T).card = 0 ∧ (IsTreeOn H.E u T ∧ IsTreeOn H.E v T)) :=
    cond_cond hJoint_pos' hμ.1.1
  have hhappy_ge :
      prob μ (fun T => (K ∩ T).card = 0 ∧ (IsTreeOn H.E u T ∧ IsTreeOn H.E v T)) *
        prob ν (fun T => (A' ∩ T).card = 1 ∧ (B' ∩ T).card = 1 ∧ (Vset ∩ T).card = 2) ≤
      prob211Happy H μ A B C u v := by
    rw [hν_eq_cond_joint, prob_cond_eq_div, mul_div_cancel₀ _ (ne_of_gt hJoint_pos')]
    refine prob_mono hμ.1.1 fun T ⟨⟨hA1, hB1, hV2⟩, hK0, huT, hvT⟩ => ?_
    have hC0 : (C ∩ T).card = 0 :=
      Nat.eq_zero_of_le_zero (hK0 ▸ card_le_card (inter_subset_inter_right subset_union_left))
    have heB0 : (eB ∩ T).card = 0 :=
      Nat.eq_zero_of_le_zero (hK0 ▸ card_le_card (inter_subset_inter_right subset_union_right))
    have hAe0 : ((A ∩ eB) ∩ T).card = 0 :=
      Nat.eq_zero_of_le_zero (heB0 ▸ card_le_card (inter_subset_inter_right inter_subset_right))
    have hBe0 : ((B ∩ eB) ∩ T).card = 0 :=
      Nat.eq_zero_of_le_zero (heB0 ▸ card_le_card (inter_subset_inter_right inter_subset_right))
    have hA_eq : (A ∩ T).card = (A' ∩ T).card := by
      have hcov : A' ∪ (A ∩ eB) = A := sdiff_union_inter A eB
      rw [← hcov, union_inter_distrib_right,
        card_union_of_disjoint (disjoint_sdiff_self_left.mono_right inter_subset_right |>.mono
          inter_subset_left inter_subset_left), hAe0, add_zero]
    have hB_eq : (B ∩ T).card = (B' ∩ T).card := by
      have hcov : B' ∪ (B ∩ eB) = B := sdiff_union_inter B eB
      rw [← hcov, union_inter_distrib_right,
        card_union_of_disjoint (disjoint_sdiff_self_left.mono_right inter_subset_right |>.mono
          inter_subset_left inter_subset_left), hBe0, add_zero]
    have hV_eq : (cut H.E v ∩ T).card = (Vset ∩ T).card := by
      have hcov : Vset ∪ eB = cut H.E v := sdiff_union_of_subset heB_sub_v
      rw [← hcov, union_inter_distrib_right,
        card_union_of_disjoint (disjoint_sdiff_self_left.mono inter_subset_left inter_subset_left),
        heB0, add_zero]
    exact ⟨hA_eq.trans hA1, hB_eq.trans hB1, hC0, hV_eq.trans hV2, huT, hvT⟩
  have hJoint_ge' : (1 / 2 : ℝ) ≤
      prob μ (fun T => (K ∩ T).card = 0 ∧ (IsTreeOn H.E u T ∧ IsTreeOn H.E v T)) := by
    have hcomm : prob μ (fun T => (K ∩ T).card = 0 ∧ (IsTreeOn H.E u T ∧ IsTreeOn H.E v T)) =
        prob μ (fun T => (IsTreeOn H.E u T ∧ IsTreeOn H.E v T) ∧ (K ∩ T).card = 0) :=
      prob_congr fun _ _ => and_comm
    linarith only [hJoint_ge, hcomm]
  have hfinal := mul_le_mul hJoint_ge' hν_good (by positivity) (by linarith only [hJoint_ge'])
  nlinarith only [hhappy_ge, hfinal, hε₁₂_pos]

/-- **Lemma 5.21** (`lem:x_e<=1/2-eps1`, `probabilistic.tex:334–336`, proof in
`probabilistic-app.tex:18–64`): for a top edge bundle `e = (u, v)` with `x_e ≤ 1/2 - ε_{1/2}`,
degree partitioning `(A, B, C)` of `δ(u)`, `0 < ε_{1/2} ≤ 0.001`, `12 ε_{1/1} ≤ ε_{1/2}`, and
`ε_η ≤ ε_{1/2}^2`, `e` is 2-1-1 happy with respect to `u` with probability at least
`0.005 ε_{1/2}^2`.

Departure from the paper: the Markov step `P_ν[A_T + B_T ≤ 2], P_ν[V_T ≤ 2] ≥ 0.5` at
`probabilistic-app.tex:46` fails when `E_ν[·] > 2`; we replace `0.5` with `0.499` paired with
`1 - e^{-1/2} ≥ 0.393`, yielding the printed bound `0.005 ε_{1/2}^2`. See `corrections/paper.md`,
"Lemma 5.21, the constant from Markov's inequality". -/
theorem lemma_5_21 {V : Type} [Fintype V] [DecidableEq V]
    {x₀ : Sym2 V → ℝ} {u₀ v₀ : V} {ε_η ε₁₁ ε₁₂ : ℝ}
    {H : Hierarchy x₀ u₀ v₀ ε_η} {μ : Finset (Sym2 V) → ℝ}
    {S u v : Finset V} {A B C : Finset (Sym2 V)}
    (hx₀ : IsHeldKarpFeasible x₀)
    (hμ : IsMaxEntropyDist H.E x₀ μ)
    (hε₁₂_pos : 0 < ε₁₂) (hε₁₂ : ε₁₂ ≤ 1 / 1000)
    (hε₁₁_nn : 0 ≤ ε₁₁) (hε₁₁ : 12 * ε₁₁ ≤ ε₁₂)
    (hε_η_nn : 0 ≤ ε_η) (hε_η : ε_η ≤ ε₁₂ ^ 2)
    (hu : u ∈ H.children S) (hv : v ∈ H.children S) (huv : u ≠ v)
    (hdeg : IsDegreePartition H ε₁₁ u A B C)
    (hxe : H.bundleWeight (H.topBundle u v) ≤ 1 / 2 - ε₁₂) :
    (5 / 1000 : ℝ) * ε₁₂ ^ 2 ≤ prob211Happy H μ A B C u v := by
  have hu_cut : u ∈ H.cuts := H.children_subset_cuts S hu
  have hv_cut : v ∈ H.cuts := H.children_subset_cuts S hv
  have hdisj : Disjoint u v := H.children_pairwiseDisjoint S hu hv huv
  have hbal : IsBalancedCutPartition H (max ε₁₁ ε_η) u A B C := hdeg.toBalanced_max hx₀ hu_cut
  have hmax_nn : 0 ≤ max ε₁₁ ε_η := le_trans hε₁₁_nn (le_max_left _ _)
  have hmax_le : 12 * max ε₁₁ ε_η ≤ ε₁₂ := by
    rcases le_total ε₁₁ ε_η with h | h
    · rw [max_eq_right h]; nlinarith
    · rw [max_eq_left h]; exact hε₁₁
  exact lemma_5_21_of_balanced hx₀ hμ hε₁₂_pos hε₁₂ hmax_nn hmax_le hε_η_nn hε_η
    hu_cut hv_cut hdisj hbal hxe

end MetricTSP

end -- public section
