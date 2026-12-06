module

public import MetricTSP.Basic.Measures
public import MetricTSP.Cited.StronglyRayleigh
public import MetricTSP.Prelim.LogConcave
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import MetricTSP.Gurvits.UpDownTruncation
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Log-concavity point-probability lower bounds (Lemma 5.3)

This file formalizes Lemma 5.3 (`lem:logconcavity`, `gurvits.tex:78–97`):
* `lemma_5_3_of_seq_linear` and `lemma_5_3_of_seq`: the two lower bounds for any nonnegative
  log-concave sequence `s_0, …, s_d` with no internal zeros.
* `lemma_5_3_of_card_le`: the two lower bounds for any SR probability measure `μ` supported on
  sets of cardinality at most `d` (which is the form used in Proposition 5.1, Claim 5.2, and
  Corollary 5.5, where `μ` is a projection of a homogeneous SR measure).
* `isHomogeneous_support_card_eq`: every `d`-homogeneous probability measure is supported on sets
  of cardinality `d`.
* `lemma_5_3` (`lem:logconcavity`): the printed statement for a `d`-homogeneous SR probability
  measure `μ`.
-/

public section

namespace MetricTSP

open Finset

/-- First bound of Lemma 5.3 (`lem:logconcavity`) for an arbitrary nonnegative log-concave sequence
`s_0, …, s_d` without internal zeros:
if `∑_{j=k}^d s_j ≥ ε` and `∑_{j=0}^k s_j ≥ ε`, then
`s_k ≥ min (ε / (k + 1)) (ε / (d - k + 1))`. -/
theorem lemma_5_3_of_seq_linear {s : ℕ → ℝ} {d k : ℕ} {ε : ℝ}
    (hnn : ∀ j ≤ d, 0 ≤ s j)
    (hlc : IsLogConcave s d)
    (hniz : HasNoInternalZeros s d)
    (hk : k ≤ d)
    (hge : ε ≤ ∑ j ∈ Icc k d, s j)
    (hle : ε ≤ ∑ j ∈ Icc 0 k, s j) :
    min (ε / ((k : ℝ) + 1)) (ε / (((d - k : ℕ) : ℝ) + 1)) ≤ s k := by
  obtain ⟨m, hmd, hinc, hdec, _⟩ := isLogConcave_unimodal hnn hlc hniz
  by_cases hmk : m ≤ k
  · -- Mode `m ≤ k`: `s` is nonincreasing on `[k, d]`, so `ε ≤ (d - k + 1) * s k`.
    have hsum : ∑ j ∈ Icc k d, s j ≤ (((d - k : ℕ) : ℝ) + 1) * s k := by
      calc
        ∑ j ∈ Icc k d, s j ≤ ∑ _j ∈ Icc k d, s k :=
          sum_le_sum fun j hj => hdec k j hmk (mem_Icc.mp hj).1 (mem_Icc.mp hj).2
        _ = ((Icc k d).card : ℝ) * s k := by simp
        _ = (((d - k : ℕ) : ℝ) + 1) * s k := by
          rw [Nat.card_Icc]
          have hsub : d + 1 - k = d - k + 1 := by omega
          rw [hsub]
          push_cast
          ring
    have hpos : (0 : ℝ) < ((d - k : ℕ) : ℝ) + 1 := by positivity
    have hbound : ε / (((d - k : ℕ) : ℝ) + 1) ≤ s k := (div_le_iff₀ hpos).mpr (by linarith)
    exact le_trans (min_le_right _ _) hbound
  · -- Mode `m > k`: `s` is nondecreasing on `[0, k]`, so `ε ≤ (k + 1) * s k`.
    have hkm : k ≤ m := by omega
    have hsum : ∑ j ∈ Icc 0 k, s j ≤ ((k : ℝ) + 1) * s k := by
      calc
        ∑ j ∈ Icc 0 k, s j ≤ ∑ _j ∈ Icc 0 k, s k :=
          sum_le_sum fun j hj => hinc j k (mem_Icc.mp hj).2 hkm
        _ = ((Icc 0 k).card : ℝ) * s k := by simp
        _ = ((k : ℝ) + 1) * s k := by
          rw [Nat.card_Icc]
          push_cast
          ring
    have hpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hbound : ε / ((k : ℝ) + 1) ≤ s k := (div_le_iff₀ hpos).mpr (by linarith)
    exact le_trans (min_le_left _ _) hbound

/-- One-sided helper for the second bound of Lemma 5.3 when the mode `m` satisfies `m ≤ k`. -/
private lemma lemma_5_3_second_of_mode_le {s : ℕ → ℝ} {d k m : ℕ} {ε p_m : ℝ}
    (hnn : ∀ j ≤ d, 0 ≤ s j)
    (hlc : IsLogConcave s d)
    (hniz : HasNoInternalZeros s d)
    (hk : k ≤ d)
    (hmk : m ≤ k)
    (hdec : ∀ a b, m ≤ a → a ≤ b → b ≤ d → s b ≤ s a)
    (hpm_le : p_m ≤ s m)
    (hε : 0 ≤ ε)
    (hge : ε ≤ ∑ j ∈ Icc k d, s j) :
    min p_m (ε * (1 - (ε / p_m) ^ ((1 : ℝ) / ((max k (d - k) : ℕ) : ℝ)))) ≤ s k := by
  by_cases hpm0 : p_m ≤ 0
  · exact le_trans (min_le_left _ _) (le_trans hpm0 (hnn k hk))
  have hpm_pos : 0 < p_m := lt_of_not_ge hpm0
  by_cases hε0 : ε = 0
  · subst hε0
    simpa using le_trans (min_le_right p_m 0) (hnn k hk)
  have hε_pos : 0 < ε := lt_of_le_of_ne hε (Ne.symm hε0)
  by_cases hsk_pm : p_m ≤ s k
  · exact le_trans (min_le_left _ _) hsk_pm
  have hsk_lt_pm : s k < p_m := lt_of_not_ge hsk_pm
  by_cases hsk_ε : ε ≤ s k
  · have hrpow_nn : 0 ≤ (ε / p_m) ^ ((1 : ℝ) / ((max k (d - k) : ℕ) : ℝ)) :=
      Real.rpow_nonneg (div_nonneg hε hpm_pos.le) _
    have hle : ε * (1 - (ε / p_m) ^ ((1 : ℝ) / ((max k (d - k) : ℕ) : ℝ))) ≤ ε := by nlinarith
    exact le_trans (min_le_right _ _) (le_trans hle hsk_ε)
  have hsk_lt_ε : s k < ε := lt_of_not_ge hsk_ε
  -- If `p_m ≤ ε`, then `(ε / p_m)^e ≥ 1` (or `= 1` when `d = 0`), so the second term is `≤ 0 ≤ s k`.
  by_cases hpm_le_ε : p_m ≤ ε
  · have hratio_ge : 1 ≤ ε / p_m := (one_le_div hpm_pos).mpr hpm_le_ε
    have hexp_nn : (0 : ℝ) ≤ (1 : ℝ) / ((max k (d - k) : ℕ) : ℝ) := by positivity
    have hrpow_ge : 1 ≤ (ε / p_m) ^ ((1 : ℝ) / ((max k (d - k) : ℕ) : ℝ)) :=
      Real.one_le_rpow hratio_ge hexp_nn
    have hle0 : ε * (1 - (ε / p_m) ^ ((1 : ℝ) / ((max k (d - k) : ℕ) : ℝ))) ≤ 0 := by nlinarith
    exact le_trans (min_le_right _ _) (le_trans hle0 (hnn k hk))
  have hε_lt_pm : ε < p_m := lt_of_not_ge hpm_le_ε
  -- Main case: `0 ≤ s k < ε < p_m ≤ s m`. In particular `m < k` and `0 < s k`.
  have hm_lt_k : m < k := by
    by_contra hge_mk
    have hmeq : m = k := by omega
    subst hmeq
    linarith
  have hsk_pos : 0 < s k := by
    by_contra hle0
    have hsk0 : s k = 0 := le_antisymm (not_lt.mp hle0) (hnn k hk)
    have hsum0 : ∑ j ∈ Icc k d, s j ≤ 0 := by
      calc
        ∑ j ∈ Icc k d, s j ≤ ∑ _j ∈ Icc k d, s k :=
          sum_le_sum fun j hj => hdec k j hmk (mem_Icc.mp hj).1 (mem_Icc.mp hj).2
        _ = 0 := by simp [hsk0]
    linarith
  have hsm_pos : 0 < s m := lt_of_lt_of_le hpm_pos hpm_le
  have hs_pos : ∀ j, m ≤ j → j ≤ k → 0 < s j := fun j hmj hjk =>
    lt_of_lt_of_le hsk_pos (hdec j k hmj hjk hk)
  -- Find `j` with `m ≤ j ≤ k - 1` such that `s (j + 1) ≤ γ * s j`, where `γ = (s k / s m)^(1/(k-m))`.
  set gap : ℕ := k - m
  have hgap_pos : 0 < gap := by omega
  have hgap_rpos : (0 : ℝ) < (gap : ℝ) := Nat.cast_pos.mpr hgap_pos
  set γ : ℝ := (s k / s m) ^ ((1 : ℝ) / (gap : ℝ))
  have hratio_pos : 0 < s k / s m := div_pos hsk_pos hsm_pos
  have hratio_lt : s k / s m < 1 := (div_lt_one hsm_pos).mpr (by linarith)
  have hγ_pos : 0 < γ := Real.rpow_pos_of_pos hratio_pos _
  have hγ_lt : γ < 1 := Real.rpow_lt_one hratio_pos.le hratio_lt (by positivity)
  have hγ_pow : γ ^ gap = s k / s m := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hratio_pos.le]
    have hmul : (1 : ℝ) / (gap : ℝ) * (gap : ℝ) = 1 := one_div_mul_cancel hgap_rpos.ne'
    rw [hmul, Real.rpow_one]
  have hexists_j : ∃ j, m ≤ j ∧ j < k ∧ s (j + 1) ≤ γ * s j := by
    by_contra hall
    push Not at hall
    have hgrow : ∀ t, 1 ≤ t → t ≤ gap → γ ^ t * s m < s (m + t) := by
      intro t ht1 htgap
      induction t with
      | zero => omega
      | succ r ih =>
        cases r with
        | zero =>
          simpa using hall m le_rfl hm_lt_k
        | succ q =>
          have hprev := ih (by omega) (by omega)
          have hstep := hall (m + (q + 1)) (by omega) (by omega)
          have h1 : γ * (γ ^ (q + 1) * s m) < γ * s (m + (q + 1)) :=
            mul_lt_mul_of_pos_left hprev hγ_pos
          have h2 : γ ^ (q + 2) * s m = γ * (γ ^ (q + 1) * s m) := by
            rw [pow_succ']
            ring
          have h3 : m + (q + 1) + 1 = m + (q + 2) := by omega
          rw [h3] at hstep
          linarith
    have hfinal := hgrow gap hgap_pos le_rfl
    have hidx : m + gap = k := by omega
    rw [hidx, hγ_pow, div_mul_cancel₀ _ hsm_pos.ne'] at hfinal
    exact lt_irrefl _ hfinal
  obtain ⟨j, hmj, hjk, hjratio⟩ := hexists_j
  -- Apply Lemma 2.18 (`lemma_2_18`) from index `j` to `k`.
  have h218 := (lemma_2_18 hnn hlc hniz (i := j) (by omega)
    (hs_pos j hmj hjk.le) hγ_lt hjratio).1 k hjk.le hk
  have h1γ_pos : 0 < 1 - γ := sub_pos.mpr hγ_lt
  have hsk_ge_γ : ε * (1 - γ) ≤ s k := by
    have h1 : ε ≤ s k / (1 - γ) := le_trans hge h218
    exact (le_div_iff₀ h1γ_pos).mp h1
  -- Compare `γ = (s k / s m)^(1/(k - m)) ≤ (ε / p_m)^(1 / max k (d - k))`.
  have hfrac_le : s k / s m ≤ ε / p_m := by
    calc
      s k / s m ≤ ε / s m := div_le_div_of_nonneg_right hsk_lt_ε.le hsm_pos.le
      _ ≤ ε / p_m := div_le_div_of_nonneg_left hε hpm_pos hpm_le
  have hmax_ge : gap ≤ max k (d - k) := le_trans (Nat.sub_le k m) (le_max_left _ _)
  have hmax_rpos : (0 : ℝ) < ((max k (d - k) : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (lt_of_lt_of_le hgap_pos hmax_ge)
  have hexp_le : (1 : ℝ) / ((max k (d - k) : ℕ) : ℝ) ≤ (1 : ℝ) / (gap : ℝ) :=
    one_div_le_one_div_of_le hgap_rpos (Nat.cast_le.mpr hmax_ge)
  have hεpm_pos : 0 < ε / p_m := div_pos hε_pos hpm_pos
  have hεpm_le1 : ε / p_m ≤ 1 := (div_le_one hpm_pos).mpr hε_lt_pm.le
  have hγ_le : γ ≤ (ε / p_m) ^ ((1 : ℝ) / ((max k (d - k) : ℕ) : ℝ)) := by
    calc
      γ = (s k / s m) ^ ((1 : ℝ) / (gap : ℝ)) := rfl
      _ ≤ (ε / p_m) ^ ((1 : ℝ) / (gap : ℝ)) :=
        Real.rpow_le_rpow hratio_pos.le hfrac_le (by positivity)
      _ ≤ (ε / p_m) ^ ((1 : ℝ) / ((max k (d - k) : ℕ) : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_ge hεpm_pos hεpm_le1 hexp_le
  have hfinal : ε * (1 - (ε / p_m) ^ ((1 : ℝ) / ((max k (d - k) : ℕ) : ℝ))) ≤ s k := by
    nlinarith
  exact le_trans (min_le_right _ _) hfinal

/-- **Lemma 5.3** (`lem:logconcavity`, sequence form): for any nonnegative log-concave sequence
`s_0, …, s_d` without internal zeros, `0 ≤ k ≤ d`, `ε ≥ 0` with `∑_{j=k}^d s_j ≥ ε` and
`∑_{j=0}^k s_j ≥ ε`, and any lower bound `p_m` on the mode (`∃ i ≤ d, p_m ≤ s i`),
1. `s_k ≥ min (ε / (k + 1)) (ε / (d - k + 1))`,
2. `s_k ≥ min p_m (ε * (1 - (ε / p_m) ^ (1 / max k (d - k))))`.

Note: when `d = 0` (so `k = 0` and `max k (d - k) = 0`), in Lean `(1 : ℝ) / 0 = 0` and
`(ε / p_m) ^ 0 = 1`, so the second bound evaluates to `min p_m 0 ≤ 0 ≤ s 0` and still holds.
When `d ≥ 1` and `k = 0` or `k = d`, `max k (d - k) = d ≥ 1`, and the case `mode = k` yields
`s k ≥ p_m` directly without dividing by `k - mode = 0`. -/
theorem lemma_5_3_of_seq {s : ℕ → ℝ} {d k : ℕ} {ε p_m : ℝ}
    (hnn : ∀ j ≤ d, 0 ≤ s j)
    (hlc : IsLogConcave s d)
    (hniz : HasNoInternalZeros s d)
    (hk : k ≤ d)
    (hε : 0 ≤ ε)
    (hge : ε ≤ ∑ j ∈ Icc k d, s j)
    (hle : ε ≤ ∑ j ∈ Icc 0 k, s j)
    (hpm : ∃ i ≤ d, p_m ≤ s i) :
    min (ε / ((k : ℝ) + 1)) (ε / (((d - k : ℕ) : ℝ) + 1)) ≤ s k ∧
    min p_m (ε * (1 - (ε / p_m) ^ ((1 : ℝ) / ((max k (d - k) : ℕ) : ℝ)))) ≤ s k := by
  refine ⟨lemma_5_3_of_seq_linear hnn hlc hniz hk hge hle, ?_⟩
  obtain ⟨m, hmd, hinc, hdec, hmax⟩ := isLogConcave_unimodal hnn hlc hniz
  obtain ⟨i, hid, hpi⟩ := hpm
  have hpm_le : p_m ≤ s m := le_trans hpi (hmax i hid)
  by_cases hmk : m ≤ k
  · exact lemma_5_3_second_of_mode_le hnn hlc hniz hk hmk hdec hpm_le hε hge
  · -- Reverse the sequence `q j := s (d - j)` so the mode `d - m` satisfies `d - m ≤ d - k`.
    let q : ℕ → ℝ := fun j => s (d - j)
    have hq_nn : ∀ j ≤ d, 0 ≤ q j := fun j hj => hnn (d - j) (by omega)
    have hq_lc : IsLogConcave q d := by
      intro r hr1 hr2
      have h := hlc (d - r) (by omega) (by omega)
      have h1 : d - r - 1 = d - (r + 1) := by omega
      have h2 : d - r + 1 = d - (r - 1) := by omega
      simp only [q]
      rw [h1, h2] at h
      linarith
    have hq_niz : HasNoInternalZeros q d := by
      intro a b c hab hbc hcd ha hc
      exact hniz (d - c) (d - b) (d - a) (by omega) (by omega) (by omega) hc ha
    have hq_dec : ∀ a b, d - m ≤ a → a ≤ b → b ≤ d → q b ≤ q a := by
      intro a b hma hab hbd
      exact hinc (d - b) (d - a) (by omega) (by omega)
    have hq_pm : p_m ≤ q (d - m) := by
      simpa [q, Nat.sub_sub_self hmd] using hpm_le
    have hq_ge : ε ≤ ∑ j ∈ Icc (d - k) d, q j := by
      have hsum_eq : ∑ j ∈ Icc (d - k) d, q j = ∑ j ∈ Icc 0 k, s j := by
        refine sum_nbij' (fun j => d - j) (fun j => d - j) ?_ ?_ ?_ ?_ ?_
        · intro j hj; rw [mem_Icc] at hj ⊢; omega
        · intro j hj; rw [mem_Icc] at hj ⊢; omega
        · intro j hj; rw [mem_Icc] at hj; omega
        · intro j hj; rw [mem_Icc] at hj; omega
        · intro j _; rfl
      rw [hsum_eq]
      exact hle
    have hres := lemma_5_3_second_of_mode_le hq_nn hq_lc hq_niz (k := d - k) (m := d - m)
      (by omega) (by omega) hq_dec hq_pm hε hq_ge
    have hq_val : q (d - k) = s k := by simp [q, Nat.sub_sub_self hk]
    have hmax_eq : max (d - k) (d - (d - k)) = max k (d - k) := by
      rw [Nat.sub_sub_self hk, max_comm]
    rwa [hq_val, hmax_eq] at hres

/-- Helper: extending `IsLogConcave` and `HasNoInternalZeros` of `rankSeq μ` from `[0, |ι|]` to
any `[0, d]` (since `rankSeq μ j = 0` for `j > |ι|`). -/
theorem rankSeq_logConcave_of_any_bound (hLC : SRRankSeqLogConcave)
    {ι : Type} [Fintype ι] [DecidableEq ι] {μ : Finset ι → ℝ}
    (hprob : IsProbMeasure μ) (hSR : IsStronglyRayleigh μ) (d : ℕ) :
    IsLogConcave (rankSeq μ) d ∧ HasNoInternalZeros (rankSeq μ) d := by
  have ⟨hlc, hniz⟩ := hLC ι μ hprob hSR
  constructor
  · intro k hk1 hk2
    by_cases hle : k + 1 ≤ Fintype.card ι
    · exact hlc k hk1 hle
    · have h0 : rankSeq μ (k + 1) = 0 := rankSeq_eq_zero_of_gt μ (by omega)
      rw [h0, mul_zero]
      exact sq_nonneg _
  · intro i j k hij hjk hkd hi hk
    have hkle : k ≤ Fintype.card ι := by
      by_contra hgt
      exact hk (rankSeq_eq_zero_of_gt μ (by omega))
    exact hniz i j k hij hjk hkle hi hk

/-- **Lemma 5.3** (`lem:logconcavity`), general cardinality-bounded SR form:
for any SR probability measure `μ` supported on sets of cardinality at most `d`
(`∀ S, μ S ≠ 0 → S.card ≤ d`), `0 ≤ k ≤ d`, `ε ≥ 0` with `P[|S| ≥ k] ≥ ε` and `P[|S| ≤ k] ≥ ε`,
and any lower bound `p_m` on the mode (`∃ i ≤ d, p_m ≤ P[|S| = i]`):
1. `P[|S| = k] ≥ min (ε / (k + 1)) (ε / (d - k + 1))`,
2. `P[|S| = k] ≥ min p_m (ε * (1 - (ε / p_m) ^ (1 / max k (d - k))))`.

This is the form actually used by Proposition 5.1, Claim 5.2, and Corollary 5.5 (where `μ` is a
projection of a homogeneous SR distribution and therefore supported on sets of size `≤ d`, rather
than `d`-homogeneous). -/
theorem lemma_5_3_of_card_le (hLC : SRRankSeqLogConcave)
    {ι : Type} [Fintype ι] [DecidableEq ι] {μ : Finset ι → ℝ}
    (hprob : IsProbMeasure μ) (hSR : IsStronglyRayleigh μ)
    {d k : ℕ} (hsupp : ∀ S, μ S ≠ 0 → S.card ≤ d)
    (hk : k ≤ d) {ε p_m : ℝ} (hε : 0 ≤ ε)
    (hge : ε ≤ prob μ (fun S => k ≤ S.card))
    (hle : ε ≤ prob μ (fun S => S.card ≤ k))
    (hpm : ∃ i ≤ d, p_m ≤ rankSeq μ i) :
    min (ε / ((k : ℝ) + 1)) (ε / (((d - k : ℕ) : ℝ) + 1)) ≤ rankSeq μ k ∧
    min p_m (ε * (1 - (ε / p_m) ^ ((1 : ℝ) / ((max k (d - k) : ℕ) : ℝ)))) ≤ rankSeq μ k := by
  have ⟨hlc, hniz⟩ := rankSeq_logConcave_of_any_bound hLC hprob hSR d
  have hge' : ε ≤ ∑ j ∈ Icc k d, rankSeq μ j := by
    have hsum : prob μ (fun S => k ≤ S.card) = ∑ j ∈ Icc k d, rankSeq μ j := by
      have h1 : prob μ (fun S => k ≤ S.card) = prob μ (fun S => k ≤ S.card ∧ S.card ≤ d) :=
        prob_congr fun S hS => ⟨fun h => ⟨h, hsupp S hS⟩, fun h => h.1⟩
      rw [h1, prob_eq_sum_card μ _ (Icc k d) (fun S hS => mem_Icc.mpr hS)]
      refine sum_congr rfl fun j hj => ?_
      rw [mem_Icc] at hj
      exact prob_congr fun S _ => ⟨fun h => h.2, fun h => ⟨⟨h ▸ hj.1, h ▸ hj.2⟩, h⟩⟩
    rwa [← hsum]
  have hle' : ε ≤ ∑ j ∈ Icc 0 k, rankSeq μ j := by
    have hsum : prob μ (fun S => S.card ≤ k) = ∑ j ∈ Icc 0 k, rankSeq μ j := by
      rw [prob_eq_sum_card μ _ (Icc 0 k) (fun S hS => mem_Icc.mpr ⟨Nat.zero_le _, hS⟩)]
      refine sum_congr rfl fun j hj => ?_
      rw [mem_Icc] at hj
      exact prob_congr fun S _ => ⟨fun h => h.2, fun h => ⟨h ▸ hj.2, h⟩⟩
    rwa [← hsum]
  exact lemma_5_3_of_seq (fun j _ => rankSeq_nonneg hprob j) hlc hniz hk hε hge' hle' hpm

/-- Every `d`-homogeneous probability measure is supported on sets of cardinality `d`. -/
theorem isHomogeneous_support_card_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {μ : Finset ι → ℝ} {d : ℕ} (hprob : IsProbMeasure μ) (hHom : IsHomogeneous μ d) :
    ∀ S, μ S ≠ 0 → S.card = d := by
  have hpoly : ∀ t : ℝ, ∑ S : Finset ι, μ S * t ^ S.card = t ^ d := by
    intro t
    have h := congr_arg Complex.re (hHom t (fun _ => 1))
    have hlhs : (genPoly μ (fun _ => (t : ℂ) * 1)).re = ∑ S : Finset ι, μ S * t ^ S.card := by
      simp only [genPoly, mul_one, prod_const, Complex.re_sum]
      refine sum_congr rfl fun S _ => ?_
      rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
    have hrhs : ((t : ℂ) ^ d * genPoly μ (fun _ => 1)).re = t ^ d := by
      have h1 : genPoly μ (fun _ => 1) = (1 : ℂ) := by
        simp only [genPoly, prod_const_one, mul_one, ← Complex.ofReal_sum, hprob.2,
          Complex.ofReal_one]
      rw [h1, mul_one, ← Complex.ofReal_pow, Complex.ofReal_re]
    linarith
  have hle_d : ∀ S, μ S ≠ 0 → S.card ≤ d := by
    intro S₀ hS₀
    by_contra hgt
    have hlt : d < S₀.card := Nat.lt_of_not_ge hgt
    have hpos : 0 < μ S₀ := lt_of_le_of_ne (hprob.1 S₀) (Ne.symm hS₀)
    set t : ℝ := 1 / μ S₀ + 2
    have ht1 : 1 ≤ t := by
      have : 0 < 1 / μ S₀ := one_div_pos.mpr hpos
      linarith
    have htpos : 0 < t := by linarith
    have hterm_le : μ S₀ * t ^ S₀.card ≤ t ^ d := by
      rw [← hpoly t]
      exact single_le_sum (fun S _ => mul_nonneg (hprob.1 S) (pow_nonneg htpos.le _)) (mem_univ S₀)
    have hpow : t ^ (d + 1) ≤ t ^ S₀.card := pow_le_pow_right₀ ht1 (by omega)
    have h1 : μ S₀ * (t ^ d * t) ≤ t ^ d := by
      calc
        μ S₀ * (t ^ d * t) = μ S₀ * t ^ (d + 1) := by rw [pow_succ]
        _ ≤ μ S₀ * t ^ S₀.card := mul_le_mul_of_nonneg_left hpow hpos.le
        _ ≤ t ^ d := hterm_le
    have h2 : μ S₀ * t ≤ 1 := by
      have htd : 0 < t ^ d := pow_pos htpos d
      nlinarith
    have h3 : μ S₀ * t = 1 + 2 * μ S₀ := by
      simp only [t, mul_add]
      rw [mul_one_div_cancel hpos.ne']
      ring
    linarith
  intro S₀ hS₀
  have hsum2 := hpoly 2
  have hdiff : ∑ S : Finset ι, μ S * ((2 : ℝ) ^ d - (2 : ℝ) ^ S.card) = 0 := by
    have h1 : ∑ S : Finset ι, μ S * (2 : ℝ) ^ d = (2 : ℝ) ^ d := by
      rw [← sum_mul, hprob.2, one_mul]
    simp_rw [mul_sub, sum_sub_distrib, h1, hsum2, sub_self]
  have hnn_term : ∀ S ∈ (univ : Finset (Finset ι)), 0 ≤ μ S * ((2 : ℝ) ^ d - (2 : ℝ) ^ S.card) := by
    intro S _
    by_cases hS : μ S = 0
    · simp [hS]
    · have hle := hle_d S hS
      have hpow : (2 : ℝ) ^ S.card ≤ (2 : ℝ) ^ d := pow_le_pow_right₀ (by norm_num) hle
      exact mul_nonneg (hprob.1 S) (sub_nonneg.mpr hpow)
  have hzero := (sum_eq_zero_iff_of_nonneg hnn_term).mp hdiff S₀ (mem_univ S₀)
  rcases mul_eq_zero.mp hzero with h0 | hpow_eq
  · exact absurd h0 hS₀
  · have heq : (2 : ℝ) ^ S₀.card = (2 : ℝ) ^ d := (sub_eq_zero.mp hpow_eq).symm
    have heq_nat : 2 ^ S₀.card = 2 ^ d := by
      have : ((2 ^ S₀.card : ℕ) : ℝ) = ((2 ^ d : ℕ) : ℝ) := by simpa using heq
      exact Nat.cast_injective this
    exact Nat.pow_right_injective (by norm_num) heq_nat

/-- **Lemma 5.3** (`lem:logconcavity`, `gurvits.tex:78–97`), printed statement for a `d`-homogeneous
SR probability measure `μ`.

Note: as shown by `isHomogeneous_support_card_eq`, a `d`-homogeneous probability measure actually
has `|S| = d` almost surely (making this statement trivial for `k = d` and vacuous for `k < d`
when `ε > 0`). The paper's proof and downstream applications (Proposition 5.1, Claim 5.2,
Corollary 5.5) use the general form `lemma_5_3_of_card_le` (for SR distributions supported on sets
of size at most `d`) and `lemma_5_3_of_seq` (for log-concave sequences with no internal zeros).
We require `0 ≤ ε` so `(ε / p_m) ^ (1 / max k (d - k))` is well-behaved as a real power. -/
theorem lemma_5_3 (hLC : SRRankSeqLogConcave)
    {ι : Type} [Fintype ι] [DecidableEq ι] {μ : Finset ι → ℝ}
    (hprob : IsProbMeasure μ) (hSR : IsStronglyRayleigh μ)
    {d k : ℕ} (hHom : IsHomogeneous μ d)
    (hk : k ≤ d) {ε p_m : ℝ} (hε : 0 ≤ ε)
    (hge : ε ≤ prob μ (fun S => k ≤ S.card))
    (hle : ε ≤ prob μ (fun S => S.card ≤ k))
    (hpm : ∃ i ≤ d, p_m ≤ rankSeq μ i) :
    min (ε / ((k : ℝ) + 1)) (ε / (((d - k : ℕ) : ℝ) + 1)) ≤ rankSeq μ k ∧
    min p_m (ε * (1 - (ε / p_m) ^ ((1 : ℝ) / ((max k (d - k) : ℕ) : ℝ)))) ≤ rankSeq μ k :=
  lemma_5_3_of_card_le hLC hprob hSR
    (fun S hS => le_of_eq (isHomogeneous_support_card_eq hprob hHom S hS))
    hk hε hge hle hpm

end MetricTSP
