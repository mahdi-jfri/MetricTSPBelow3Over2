module

public import MetricTSP.Basic.Measures
public import MetricTSP.Cited.StronglyRayleigh
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import MetricTSP.Gurvits.UpDownTruncation
import MetricTSP.Gurvits.LogConcavity
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Conditional count bounds for strongly Rayleigh distributions (Corollary 5.5)

This file formalizes Corollary 5.5 (`lem:SRA=nA`, `gurvits.tex:143–157`):
* `cond_count_law_logConcave`: for an SR probability measure `μ`, disjoint `F_A, F_B`, and
  `P[A + B = n] > 0`, the conditional law `k ↦ P[A = k | A + B = n]` is the rank sequence of the
  SR measure `projection (truncation (projection μ (F_A ∪ F_B)) n) F_A`, hence log-concave with
  no internal zeros on every `[0, M]`.
* `corollary_5_5` (`lem:SRA=nA`): both general lower bounds on `P[A = n_A | A + B = n_A + n_B]`
  when `A ≥ k_A` and `B ≥ k_B` almost surely, proved directly by applying `lemma_5_4` and
  `lemma_5_3_of_seq` to the shifted conditional law (avoiding the paper's polarization sketch and
  requiring no cited SR interfaces beyond `MetricTSP/Cited/StronglyRayleigh.lean`).
* `corollary_5_5_unit` and `corollary_5_5_one_one`: the special case `n'_A = n'_B = 1` (and
  `n_A = n_B = 1, k_A = k_B = 0`), giving both the mode bound `p_m ≥ 1 - 2ε` when
  `P[A = n_A | A + B = n_A + n_B] ≤ ε` and the explicit bound
  `max (ε / 2) (ε * (1 - ε / (1 - 2ε)))` when `ε ≤ 1/3`.
-/

public section

namespace MetricTSP

open Finset

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- For an SR probability measure `μ`, disjoint `F_A, F_B`, and `P[A + B = n] > 0`, the conditional
distribution `k ↦ P[A = k | A + B = n]` equals the rank sequence of the SR probability measure
`projection (truncation (projection μ (F_A ∪ F_B)) n) F_A`, and is therefore log-concave with no
internal zeros on `[0, M]` for every `M : ℕ`. -/
theorem cond_count_law_logConcave
    (hProj : SRClosedProjection) (hTrunc : SRClosedTruncation) (hLC : SRRankSeqLogConcave)
    {μ : Finset ι → ℝ} (hprob : IsProbMeasure μ) (hSR : IsStronglyRayleigh μ)
    {F_A F_B : Finset ι} (hdisj : Disjoint F_A F_B) {n : ℕ}
    (hpos : 0 < prob μ (fun S => (S ∩ F_A).card + (S ∩ F_B).card = n)) (M : ℕ) :
    let s : ℕ → ℝ := fun k =>
      prob (cond μ fun S => (S ∩ F_A).card + (S ∩ F_B).card = n) (fun S => (S ∩ F_A).card = k)
    IsLogConcave s M ∧ HasNoInternalZeros s M := by
  let ν₁ := projection μ (F_A ∪ F_B)
  have hν₁_prob : IsProbMeasure ν₁ := isProbMeasure_projection hprob (F_A ∪ F_B)
  have hν₁_SR : IsStronglyRayleigh ν₁ := hProj ι μ (F_A ∪ F_B) hprob hSR
  have hcard_inter : ∀ S : Finset ι,
      (S ∩ (F_A ∪ F_B)).card = (S ∩ F_A).card + (S ∩ F_B).card := fun S => by
    rw [inter_union_distrib_left,
      card_union_of_disjoint (hdisj.mono inter_subset_right inter_subset_right)]
  have hν₁_rank : rankSeq ν₁ n = prob μ (fun S => (S ∩ F_A).card + (S ∩ F_B).card = n) := by
    rw [rankSeq_projection]
    exact prob_congr fun S _ => by simp only [hcard_inter]
  have hν₁_pos : 0 < rankSeq ν₁ n := hν₁_rank.symm ▸ hpos
  let ν₂ := truncation ν₁ n
  have hν₂_prob : IsProbMeasure ν₂ := isProbMeasure_truncation hν₁_prob hν₁_pos
  have hν₂_SR : IsStronglyRayleigh ν₂ := hTrunc ι ν₁ n hν₁_prob hν₁_SR hν₁_pos
  let ν₃ := projection ν₂ F_A
  have hν₃_prob : IsProbMeasure ν₃ := isProbMeasure_projection hν₂_prob F_A
  have hν₃_SR : IsStronglyRayleigh ν₃ := hProj ι ν₂ F_A hν₂_prob hν₂_SR
  have hrank_eq : ∀ k, rankSeq ν₃ k =
      prob (cond μ fun S => (S ∩ F_A).card + (S ∩ F_B).card = n) (fun S => (S ∩ F_A).card = k) := by
    intro k
    dsimp only [ν₃, ν₂, ν₁]
    rw [rankSeq_projection, truncation_eq_cond, prob_cond_eq_div, prob_cond_eq_div,
      prob_projection, prob_projection]
    congr 1
    · refine prob_congr fun S _ => ?_
      rw [inter_assoc, inter_eq_right.mpr subset_union_left, hcard_inter]
    · exact prob_congr fun S _ => by simp only [hcard_inter]
  have ⟨hlc, hniz⟩ := rankSeq_logConcave_of_any_bound hLC hν₃_prob hν₃_SR M
  have hfun : rankSeq ν₃ = fun k =>
      prob (cond μ fun S => (S ∩ F_A).card + (S ∩ F_B).card = n) (fun S => (S ∩ F_A).card = k) :=
    funext hrank_eq
  simpa only [hfun] using And.intro hlc hniz

/-- Shifted conditional count law `j ↦ P[A = k_A + j | A + B = n_A + n_B]` is nonnegative,
log-concave with no internal zeros on `[0, (n_A - k_A) + (n_B - k_B)]`, and sums to `1`. -/
private lemma shifted_cond_law_props
    (hProj : SRClosedProjection) (hTrunc : SRClosedTruncation) (hLC : SRRankSeqLogConcave)
    {μ : Finset ι → ℝ} (hprob : IsProbMeasure μ) (hSR : IsStronglyRayleigh μ)
    {F_A F_B : Finset ι} (hdisj : Disjoint F_A F_B) {k_A k_B n_A n_B : ℕ}
    (hkA_supp : ∀ S, μ S ≠ 0 → k_A ≤ (S ∩ F_A).card)
    (hkB_supp : ∀ S, μ S ≠ 0 → k_B ≤ (S ∩ F_B).card)
    (hkA : k_A ≤ n_A) (hkB : k_B ≤ n_B)
    (hpos : 0 < prob μ (fun S => (S ∩ F_A).card + (S ∩ F_B).card = n_A + n_B)) :
    let μc := cond μ (fun S => (S ∩ F_A).card + (S ∩ F_B).card = n_A + n_B)
    let d := (n_A - k_A) + (n_B - k_B)
    let s : ℕ → ℝ := fun j => prob μc (fun S => (S ∩ F_A).card = k_A + j)
    (∀ j ≤ d, 0 ≤ s j) ∧
    IsLogConcave s d ∧
    HasNoInternalZeros s d ∧
    (∑ j ∈ Icc (n_A - k_A) d, s j = prob μc (fun S => n_A ≤ (S ∩ F_A).card)) ∧
    (∑ j ∈ Icc 0 (n_A - k_A), s j = prob μc (fun S => (S ∩ F_A).card ≤ n_A)) ∧
    (∑ j ∈ Icc 0 d, s j = 1) := by
  intro μc d s
  have hμc_prob : IsProbMeasure μc := isProbMeasure_cond hprob hpos
  have ⟨hlc0, hniz0⟩ := cond_count_law_logConcave hProj hTrunc hLC hprob hSR hdisj hpos (k_A + d)
  -- Under `μc`, every set in the support satisfies `k_A ≤ A ≤ k_A + d`.
  have hμc_range : ∀ S, μc S ≠ 0 → k_A ≤ (S ∩ F_A).card ∧ (S ∩ F_A).card ≤ k_A + d := by
    intro S hS
    have hcond : (S ∩ F_A).card + (S ∩ F_B).card = n_A + n_B ∧ μ S ≠ 0 := by
      by_contra h
      push Not at h
      by_cases heq : (S ∩ F_A).card + (S ∩ F_B).card = n_A + n_B
      · have h0 := h heq
        exact hS (by simp [μc, cond, heq, h0])
      · exact hS (by simp [μc, cond, heq])
    have hA := hkA_supp S hcond.2
    have hB := hkB_supp S hcond.2
    omega
  -- Helper: summing `s j` over `j ∈ Icc a b` equals `P_{μc}[k_A + a ≤ A ≤ k_A + b]`.
  have hsum_Icc : ∀ a b, ∑ j ∈ Icc a b, s j =
      prob μc (fun S => k_A + a ≤ (S ∩ F_A).card ∧ (S ∩ F_A).card ≤ k_A + b) := by
    intro a b
    classical
    simp only [s, prob]
    rw [sum_comm]
    refine sum_congr rfl fun S _ => ?_
    by_cases hS : k_A + a ≤ (S ∩ F_A).card ∧ (S ∩ F_A).card ≤ k_A + b
    · simp only [hS]
      rw [sum_eq_single ((S ∩ F_A).card - k_A)]
      · have heq : k_A + ((S ∩ F_A).card - k_A) = (S ∩ F_A).card := by omega
        simp [heq]
      · intro j _ hne
        have hne' : (S ∩ F_A).card ≠ k_A + j := by omega
        simp [hne']
      · intro hnot
        exact absurd (mem_Icc.mpr (by omega)) hnot
    · simp only [hS]
      refine sum_eq_zero fun j hj => ?_
      rw [mem_Icc] at hj
      have hne : (S ∩ F_A).card ≠ k_A + j := by omega
      simp [hne]
  refine ⟨fun j _ => prob_nonneg hμc_prob _, ?_, ?_, ?_, ?_, ?_⟩
  · -- `IsLogConcave s d`
    intro j hj1 hj2
    have h := hlc0 (k_A + j) (by omega) (by omega)
    have h1 : k_A + j - 1 = k_A + (j - 1) := by omega
    have h2 : k_A + j + 1 = k_A + (j + 1) := by omega
    rwa [h1, h2] at h
  · -- `HasNoInternalZeros s d`
    intro i j l hij hjl hld hi hl
    exact hniz0 (k_A + i) (k_A + j) (k_A + l) (by omega) (by omega) (by omega) hi hl
  · -- `∑ j ∈ Icc (n_A - k_A) d, s j = P_{μc}[n_A ≤ A]`
    rw [hsum_Icc]
    refine prob_congr fun S hS => ?_
    have hr := hμc_range S hS
    omega
  · -- `∑ j ∈ Icc 0 (n_A - k_A), s j = P_{μc}[A ≤ n_A]`
    rw [hsum_Icc]
    refine prob_congr fun S hS => ?_
    have hr := hμc_range S hS
    omega
  · -- `∑ j ∈ Icc 0 d, s j = 1`
    rw [hsum_Icc]
    calc
      prob μc (fun S => k_A + 0 ≤ (S ∩ F_A).card ∧ (S ∩ F_A).card ≤ k_A + d)
          = prob μc (fun _ => True) := by
            refine prob_congr fun S hS => ?_
            have hr := hμc_range S hS
            simp [hr.1, hr.2]
      _ = 1 := prob_true hμc_prob

/-- **Corollary 5.5** (`lem:SRA=nA`, `gurvits.tex:143–150`).

Let `μ` be a strongly Rayleigh probability measure on `2^ι`, and let `F_A, F_B` be disjoint subsets
with `A = |S ∩ F_A| ≥ k_A` and `B = |S ∩ F_B| ≥ k_B` almost surely. Suppose `k_A ≤ n_A`,
`k_B ≤ n_B`, `P[A + B = n_A + n_B] > 0`, `ε₁, ε₂ ≥ 0`, `P[A ≥ n_A], P[B ≥ n_B] ≥ ε₁`, and
`P[A ≤ n_A], P[B ≤ n_B] ≥ ε₂`. Letting `ε = ε₁ * ε₂`, `n'_A = n_A - k_A`, `n'_B = n_B - k_B`, and
letting `p_m` be a lower bound on the conditional mode of `A` on `[k_A, n_A + n_B - k_B]`, we have:
1. `P[A = n_A | A + B = n_A + n_B] ≥ ε * min (1 / (n'_A + 1)) (1 / (n'_B + 1))`,
2. `P[A = n_A | A + B = n_A + n_B] ≥ min p_m (ε * (1 - (ε / p_m) ^ (1 / max n'_A n'_B)))`.

Departure from the paper: the printed statement of Corollary 5.5 (`gurvits.tex:143–153`) omits
the positivity hypothesis `P[A + B = n_A + n_B] > 0` (as well as `k_A ≤ n_A`, `k_B ≤ n_B`,
`0 ≤ ε₁`, `0 ≤ ε₂`), without which the conditional probability is undefined (`0 / 0`). Every
application in the paper proves `P[A + B = n_A + n_B] > 0` before invoking Corollary 5.5. See
`corrections/paper.md`, "Corollary 5.5, the hypothesis `P[A + B = n_A + n_B] > 0`". -/
theorem corollary_5_5
    (hNA : SRNegativelyAssociated) (hProj : SRClosedProjection)
    (hTrunc : SRClosedTruncation) (hSD : Theorem_2_10_Statement) (hLC : SRRankSeqLogConcave)
    {μ : Finset ι → ℝ} (hprob : IsProbMeasure μ) (hSR : IsStronglyRayleigh μ)
    {F_A F_B : Finset ι} (hdisj : Disjoint F_A F_B) {k_A k_B n_A n_B : ℕ}
    (hkA_supp : ∀ S, μ S ≠ 0 → k_A ≤ (S ∩ F_A).card)
    (hkB_supp : ∀ S, μ S ≠ 0 → k_B ≤ (S ∩ F_B).card)
    (hkA : k_A ≤ n_A) (hkB : k_B ≤ n_B)
    (hpos : 0 < prob μ (fun S => (S ∩ F_A).card + (S ∩ F_B).card = n_A + n_B))
    {ε₁ ε₂ p_m : ℝ} (hε₁ : 0 ≤ ε₁) (hε₂ : 0 ≤ ε₂)
    (hAge : ε₁ ≤ prob μ (fun S => n_A ≤ (S ∩ F_A).card))
    (hBge : ε₁ ≤ prob μ (fun S => n_B ≤ (S ∩ F_B).card))
    (hAle : ε₂ ≤ prob μ (fun S => (S ∩ F_A).card ≤ n_A))
    (hBle : ε₂ ≤ prob μ (fun S => (S ∩ F_B).card ≤ n_B))
    (hpm : ∃ r, k_A ≤ r ∧ r ≤ n_A + n_B - k_B ∧
      p_m ≤ prob (cond μ fun S => (S ∩ F_A).card + (S ∩ F_B).card = n_A + n_B)
        (fun S => (S ∩ F_A).card = r)) :
    let ε := ε₁ * ε₂
    let n'_A := n_A - k_A
    let n'_B := n_B - k_B
    ε * min ((1 : ℝ) / ((n'_A : ℝ) + 1)) ((1 : ℝ) / ((n'_B : ℝ) + 1)) ≤
      prob (cond μ fun S => (S ∩ F_A).card + (S ∩ F_B).card = n_A + n_B)
        (fun S => (S ∩ F_A).card = n_A) ∧
    min p_m (ε * (1 - (ε / p_m) ^ ((1 : ℝ) / ((max n'_A n'_B : ℕ) : ℝ)))) ≤
      prob (cond μ fun S => (S ∩ F_A).card + (S ∩ F_B).card = n_A + n_B)
        (fun S => (S ∩ F_A).card = n_A) := by
  intro ε n'_A n'_B
  have h54 := lemma_5_4 hNA hProj hSD hLC hprob hSR hdisj hpos
  have hε_nn : 0 ≤ ε := mul_nonneg hε₁ hε₂
  have hcond_ge : ε ≤ prob (cond μ fun S => (S ∩ F_A).card + (S ∩ F_B).card = n_A + n_B)
      (fun S => n_A ≤ (S ∩ F_A).card) :=
    le_trans (mul_le_mul hAge hBle hε₂ (prob_nonneg hprob _)) h54.1.2
  have hcond_le : ε ≤ prob (cond μ fun S => (S ∩ F_A).card + (S ∩ F_B).card = n_A + n_B)
      (fun S => (S ∩ F_A).card ≤ n_A) := by
    have hmul : ε ≤ prob μ (fun S => (S ∩ F_A).card ≤ n_A) *
        prob μ (fun S => n_B ≤ (S ∩ F_B).card) := by
      rw [show ε = ε₂ * ε₁ by ring]
      exact mul_le_mul hAle hBge hε₁ (prob_nonneg hprob _)
    exact le_trans hmul h54.2.2
  obtain ⟨hnn, hlc, hniz, hsum_ge, hsum_le, _⟩ :=
    shifted_cond_law_props hProj hTrunc hLC hprob hSR hdisj hkA_supp hkB_supp hkA hkB hpos
  let d := n'_A + n'_B
  have hpm_shift : ∃ i ≤ d, p_m ≤
      prob (cond μ fun S => (S ∩ F_A).card + (S ∩ F_B).card = n_A + n_B)
        (fun S => (S ∩ F_A).card = k_A + i) := by
    obtain ⟨r, hr1, hr2, hpr⟩ := hpm
    refine ⟨r - k_A, by omega, ?_⟩
    simpa [Nat.add_sub_cancel' hr1] using hpr
  have h53 := lemma_5_3_of_seq (d := d) (k := n'_A) hnn hlc hniz (Nat.le_add_right _ _)
    hε_nn (hsum_ge.symm ▸ hcond_ge) (hsum_le.symm ▸ hcond_le) hpm_shift
  have hval : k_A + n'_A = n_A := by omega
  have hsub : d - n'_A = n'_B := by omega
  rw [hval, hsub] at h53
  refine ⟨?_, h53.2⟩
  have hmin_eq : ε * min ((1 : ℝ) / ((n'_A : ℝ) + 1)) ((1 : ℝ) / ((n'_B : ℝ) + 1)) =
      min (ε / ((n'_A : ℝ) + 1)) (ε / ((n'_B : ℝ) + 1)) := by
    rw [mul_min_of_nonneg _ _ hε_nn, mul_one_div, mul_one_div]
  rw [hmin_eq]
  exact h53.1

/-- **Corollary 5.5** (`lem:SRA=nA`), shifted unit special case (`n_A = k_A + 1`, `n_B = k_B + 1`,
so `n'_A = n'_B = 1`).
1. If `P[A = k_A + 1 | A + B = k_A + k_B + 2] ≤ ε`, then
   `1 - 2ε ≤ max (P[A = k_A | ...]) (P[A = k_A + 2 | ...])`, providing a mode lower bound
   `p_m = 1 - 2ε`.
2. If moreover `ε ≤ 1/3`, then
   `P[A = k_A + 1 | A + B = k_A + k_B + 2] ≥ max (ε / 2) (ε * (1 - ε / (1 - 2ε)))`.

This shifted form handles both the printed special case (`k_A = k_B = 0`, `n_A = n_B = 1`) and
the shifted calls in Section 5 / Appendix A (such as `V_T - 1`, `A_T + B_T - 1`). -/
theorem corollary_5_5_unit
    (hNA : SRNegativelyAssociated) (hProj : SRClosedProjection)
    (hTrunc : SRClosedTruncation) (hSD : Theorem_2_10_Statement) (hLC : SRRankSeqLogConcave)
    {μ : Finset ι → ℝ} (hprob : IsProbMeasure μ) (hSR : IsStronglyRayleigh μ)
    {F_A F_B : Finset ι} (hdisj : Disjoint F_A F_B) {k_A k_B : ℕ}
    (hkA_supp : ∀ S, μ S ≠ 0 → k_A ≤ (S ∩ F_A).card)
    (hkB_supp : ∀ S, μ S ≠ 0 → k_B ≤ (S ∩ F_B).card)
    (hpos : 0 < prob μ (fun S => (S ∩ F_A).card + (S ∩ F_B).card = (k_A + 1) + (k_B + 1)))
    {ε₁ ε₂ : ℝ} (hε₁ : 0 ≤ ε₁) (hε₂ : 0 ≤ ε₂)
    (hAge : ε₁ ≤ prob μ (fun S => k_A + 1 ≤ (S ∩ F_A).card))
    (hBge : ε₁ ≤ prob μ (fun S => k_B + 1 ≤ (S ∩ F_B).card))
    (hAle : ε₂ ≤ prob μ (fun S => (S ∩ F_A).card ≤ k_A + 1))
    (hBle : ε₂ ≤ prob μ (fun S => (S ∩ F_B).card ≤ k_B + 1)) :
    let ε := ε₁ * ε₂
    let μc := cond μ (fun S => (S ∩ F_A).card + (S ∩ F_B).card = (k_A + 1) + (k_B + 1))
    (prob μc (fun S => (S ∩ F_A).card = k_A + 1) ≤ ε →
      1 - 2 * ε ≤ max (prob μc (fun S => (S ∩ F_A).card = k_A))
        (prob μc (fun S => (S ∩ F_A).card = k_A + 2))) ∧
    (ε ≤ 1 / 3 →
      max (ε / 2) (ε * (1 - ε / (1 - 2 * ε))) ≤ prob μc (fun S => (S ∩ F_A).card = k_A + 1)) := by
  intro ε μc
  have hε_nn : 0 ≤ ε := mul_nonneg hε₁ hε₂
  obtain ⟨hnn, hlc, hniz, _, _, hsum1⟩ :=
    shifted_cond_law_props hProj hTrunc hLC hprob hSR hdisj hkA_supp hkB_supp
      (Nat.le_succ k_A) (Nat.le_succ k_B) hpos
  let s : ℕ → ℝ := fun j => prob μc (fun S => (S ∩ F_A).card = k_A + j)
  have hd_eq : (k_A + 1 - k_A) + (k_B + 1 - k_B) = 2 := by omega
  rw [hd_eq] at hnn hlc hniz hsum1
  have hsum012 : s 0 + s 1 + s 2 = 1 := by
    have hIcc : Icc 0 2 = ({0, 1, 2} : Finset ℕ) := by decide
    rw [hIcc, sum_insert (by decide), sum_insert (by decide), sum_singleton] at hsum1
    change s 0 + (s 1 + s 2) = 1 at hsum1
    linarith
  have hmode_bound : s 1 ≤ ε → 1 - 2 * ε ≤ max (s 0) (s 2) := by
    intro hs1_le
    -- By unimodality (or log-concavity `s 0 * s 2 ≤ s 1 ^ 2`), `min (s 0) (s 2) ≤ s 1`.
    have hmin_le : min (s 0) (s 2) ≤ s 1 := by
      obtain ⟨m, hm2, hinc, hdec, _⟩ := isLogConcave_unimodal hnn hlc hniz
      have hcases : m = 0 ∨ m = 1 ∨ m = 2 := by omega
      rcases hcases with rfl | rfl | rfl
      · exact le_trans (min_le_right _ _) (hdec 1 2 (by omega) (by omega) (by omega))
      · exact le_trans (min_le_left _ _) (hinc 0 1 (by omega) (by omega))
      · exact le_trans (min_le_left _ _) (hinc 0 1 (by omega) (by omega))
    have hmax_add_min : max (s 0) (s 2) + min (s 0) (s 2) = s 0 + s 2 := max_add_min (s 0) (s 2)
    linarith
  refine ⟨by simpa [s] using hmode_bound, ?_⟩
  intro hε_le
  -- Bound 1: `ε / 2 ≤ s 1`
  have hpm0 : ∃ r, k_A ≤ r ∧ r ≤ (k_A + 1) + (k_B + 1) - k_B ∧
      (0 : ℝ) ≤ prob μc (fun S => (S ∩ F_A).card = r) :=
    ⟨k_A, le_rfl, by omega, hnn 0 (by omega)⟩
  have h55_0 := corollary_5_5 hNA hProj hTrunc hSD hLC hprob hSR hdisj
    hkA_supp hkB_supp (Nat.le_succ k_A) (Nat.le_succ k_B) hpos
    hε₁ hε₂ hAge hBge hAle hBle hpm0
  have hhalf : ε / 2 ≤ s 1 := by
    have h1 := h55_0.1
    have hsubA : k_A + 1 - k_A = 1 := by omega
    have hsubB : k_B + 1 - k_B = 1 := by omega
    rw [hsubA, hsubB] at h1
    norm_num at h1
    simpa [s, ε, μc, div_eq_mul_inv] using h1
  -- Bound 2: `ε * (1 - ε / (1 - 2 * ε)) ≤ s 1`
  have hsecond : ε * (1 - ε / (1 - 2 * ε)) ≤ s 1 := by
    have h12ε_pos : 0 < 1 - 2 * ε := by linarith
    by_cases hs1 : ε ≤ s 1
    · have hfrac_nn : 0 ≤ ε / (1 - 2 * ε) := div_nonneg hε_nn h12ε_pos.le
      nlinarith
    · have hs1_le : s 1 ≤ ε := le_of_not_ge hs1
      have hmax_ge : 1 - 2 * ε ≤ max (s 0) (s 2) := hmode_bound hs1_le
      have hpm : ∃ r, k_A ≤ r ∧ r ≤ (k_A + 1) + (k_B + 1) - k_B ∧
          1 - 2 * ε ≤ prob μc (fun S => (S ∩ F_A).card = r) := by
        rcases le_total (s 0) (s 2) with h02 | h20
        · rw [max_eq_right h02] at hmax_ge
          exact ⟨k_A + 2, by omega, by omega, hmax_ge⟩
        · rw [max_eq_left h20] at hmax_ge
          exact ⟨k_A, by omega, by omega, by simpa [s] using hmax_ge⟩
      have h55 := corollary_5_5 hNA hProj hTrunc hSD hLC hprob hSR hdisj
        hkA_supp hkB_supp (Nat.le_succ k_A) (Nat.le_succ k_B) hpos
        hε₁ hε₂ hAge hBge hAle hBle hpm
      have h2 := h55.2
      have hsubA : k_A + 1 - k_A = 1 := by omega
      have hsubB : k_B + 1 - k_B = 1 := by omega
      rw [hsubA, hsubB] at h2
      have hexp : ((1 : ℝ) / ((max 1 1 : ℕ) : ℝ)) = 1 := by norm_num
      rw [hexp, Real.rpow_one] at h2
      have hfrac_nn : 0 ≤ ε / (1 - 2 * ε) := div_nonneg hε_nn h12ε_pos.le
      have hle_pm : ε * (1 - ε / (1 - 2 * ε)) ≤ 1 - 2 * ε := by nlinarith
      rw [min_eq_right hle_pm] at h2
      exact h2
  exact max_le hhalf hsecond

/-- **Corollary 5.5** (`lem:SRA=nA`, `gurvits.tex:151–152`), the printed special case
`n_A = 1, n_B = 1, k_A = 0, k_B = 0`. -/
theorem corollary_5_5_one_one
    (hNA : SRNegativelyAssociated) (hProj : SRClosedProjection)
    (hTrunc : SRClosedTruncation) (hSD : Theorem_2_10_Statement) (hLC : SRRankSeqLogConcave)
    {μ : Finset ι → ℝ} (hprob : IsProbMeasure μ) (hSR : IsStronglyRayleigh μ)
    {F_A F_B : Finset ι} (hdisj : Disjoint F_A F_B)
    (hpos : 0 < prob μ (fun S => (S ∩ F_A).card + (S ∩ F_B).card = 2))
    {ε₁ ε₂ : ℝ} (hε₁ : 0 ≤ ε₁) (hε₂ : 0 ≤ ε₂)
    (hAge : ε₁ ≤ prob μ (fun S => 1 ≤ (S ∩ F_A).card))
    (hBge : ε₁ ≤ prob μ (fun S => 1 ≤ (S ∩ F_B).card))
    (hAle : ε₂ ≤ prob μ (fun S => (S ∩ F_A).card ≤ 1))
    (hBle : ε₂ ≤ prob μ (fun S => (S ∩ F_B).card ≤ 1)) :
    let ε := ε₁ * ε₂
    let μc := cond μ (fun S => (S ∩ F_A).card + (S ∩ F_B).card = 2)
    (prob μc (fun S => (S ∩ F_A).card = 1) ≤ ε →
      1 - 2 * ε ≤ max (prob μc (fun S => (S ∩ F_A).card = 0))
        (prob μc (fun S => (S ∩ F_A).card = 2))) ∧
    (ε ≤ 1 / 3 →
      max (ε / 2) (ε * (1 - ε / (1 - 2 * ε))) ≤ prob μc (fun S => (S ∩ F_A).card = 1)) :=
  corollary_5_5_unit hNA hProj hTrunc hSD hLC hprob hSR hdisj (k_A := 0) (k_B := 0)
    (fun _ _ => Nat.zero_le _) (fun _ _ => Nat.zero_le _) hpos hε₁ hε₂ hAge hBge hAle hBle

end MetricTSP
