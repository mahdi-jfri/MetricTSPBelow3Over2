module

public import MetricTSP.Basic.Measures
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Log-concave sequences and Lemma 2.18

This file proves basic consequences of log-concavity without internal zeros for nonnegative
sequences, culminating in Lemma 2.18 (`lem:logconcaveexpecation`, `preliminaries.tex:426–441`):

* `isLogConcave_mul_le_of_step`: for a nonnegative log-concave sequence without internal zeros,
  `p (m - 1) * p (m + 2) ≤ p m * p (m + 1)`.
* `isLogConcave_step_ratio` and `isLogConcave_pow_bound`: geometric decay `p (k + d) ≤ γ^d * p k`
  once `p (i + 1) ≤ γ * p i` with `p i > 0`.
* `isLogConcave_unimodal`: every nonnegative log-concave sequence without internal zeros is
  unimodal.
* `lemma_2_18` (`lem:logconcaveexpecation`): tail sum and first-moment tail bounds for a
  nonnegative log-concave sequence without internal zeros.
-/

public section

namespace MetricTSP

open Finset

/-- For a nonnegative log-concave sequence `p_0, …, p_n` without internal zeros,
`p (m - 1) * p (m + 2) ≤ p m * p (m + 1)` whenever `1 ≤ m` and `m + 2 ≤ n`. -/
theorem isLogConcave_mul_le_of_step {p : ℕ → ℝ} {n m : ℕ}
    (hnonneg : ∀ j ≤ n, 0 ≤ p j)
    (hlc : IsLogConcave p n)
    (hniz : HasNoInternalZeros p n)
    (hm1 : 1 ≤ m) (hm2 : m + 2 ≤ n) :
    p (m - 1) * p (m + 2) ≤ p m * p (m + 1) := by
  have hm_nonneg : 0 ≤ p m := hnonneg m (by omega)
  have hm1_nonneg : 0 ≤ p (m + 1) := hnonneg (m + 1) (by omega)
  by_cases hzm : p m = 0
  · have hzero : p (m - 1) = 0 ∨ p (m + 2) = 0 := by
      by_contra h
      push Not at h
      exact absurd hzm (hniz (m - 1) m (m + 2) (by omega) (by omega) hm2 h.1 h.2)
    rcases hzero with h | h <;> simp [h, hzm]
  · by_cases hzm1 : p (m + 1) = 0
    · have hzero : p (m - 1) = 0 ∨ p (m + 2) = 0 := by
        by_contra h
        push Not at h
        exact absurd hzm1 (hniz (m - 1) (m + 1) (m + 2) (by omega) (by omega) hm2 h.1 h.2)
      rcases hzero with h | h <;> simp [h, hzm1]
    · have hpos : 0 < p m * p (m + 1) :=
        mul_pos (lt_of_le_of_ne hm_nonneg (Ne.symm hzm)) (lt_of_le_of_ne hm1_nonneg (Ne.symm hzm1))
      have h1 : p (m - 1) * p (m + 1) ≤ p m ^ 2 := hlc m hm1 (by omega)
      have h2 : p m * p (m + 2) ≤ p (m + 1) ^ 2 := by
        simpa [Nat.add_sub_cancel] using hlc (m + 1) (by omega) (by omega)
      have hprod :
          (p (m - 1) * p (m + 1)) * (p m * p (m + 2)) ≤ p m ^ 2 * p (m + 1) ^ 2 :=
        mul_le_mul h1 h2 (mul_nonneg hm_nonneg (hnonneg (m + 2) hm2)) (sq_nonneg _)
      have hprod' :
          (p m * p (m + 1)) * (p (m - 1) * p (m + 2)) ≤ (p m * p (m + 1)) * (p m * p (m + 1)) := by
        linarith
      exact le_of_mul_le_mul_left hprod' hpos

/-- Under the hypotheses of Lemma 2.18, the ratio bound propagates to all indices `j ≥ i`:
`p (j + 1) ≤ γ * p j` for all `i ≤ j` with `j + 1 ≤ n`. -/
theorem isLogConcave_step_ratio {p : ℕ → ℝ} {n i : ℕ} {γ : ℝ}
    (hnonneg : ∀ j ≤ n, 0 ≤ p j)
    (hlc : IsLogConcave p n)
    (hniz : HasNoInternalZeros p n)
    (hpi : 0 < p i)
    (hγ : p (i + 1) ≤ γ * p i) :
    ∀ j, i ≤ j → j + 1 ≤ n → p (j + 1) ≤ γ * p j := by
  intro j hj hjn
  induction j with
  | zero =>
    have hi0 : i = 0 := by omega
    subst hi0
    exact hγ
  | succ m ih =>
    by_cases him : i = m + 1
    · subst him
      exact hγ
    · have hle : i ≤ m := by omega
      have hprev : p (m + 1) ≤ γ * p m := ih hle (by omega)
      have hm1_nonneg : 0 ≤ p (m + 1) := hnonneg (m + 1) (by omega)
      by_cases hzm1 : p (m + 1) = 0
      · have hzm2 : p (m + 2) = 0 := by
          by_contra hne
          exact absurd hzm1 (hniz i (m + 1) (m + 2) (by omega) (by omega) hjn (ne_of_gt hpi) hne)
        simp [hzm1, hzm2]
      · have hpm1_pos : 0 < p (m + 1) := lt_of_le_of_ne hm1_nonneg (Ne.symm hzm1)
        have hpm_pos : 0 < p m := by
          have hm_nonneg : 0 ≤ p m := hnonneg m (by omega)
          by_contra hle0
          have hzm : p m = 0 := le_antisymm (not_lt.mp hle0) hm_nonneg
          rw [hzm, mul_zero] at hprev
          linarith
        have hlc_step : p m * p (m + 2) ≤ p (m + 1) ^ 2 := by
          simpa [Nat.add_sub_cancel] using hlc (m + 1) (by omega) (by omega)
        have hbound : p m * p (m + 2) ≤ p m * (γ * p (m + 1)) := by
          calc
            p m * p (m + 2) ≤ p (m + 1) * p (m + 1) := by simpa [sq] using hlc_step
            _ ≤ (γ * p m) * p (m + 1) := mul_le_mul_of_nonneg_right hprev hm1_nonneg
            _ = p m * (γ * p (m + 1)) := by ring
        exact le_of_mul_le_mul_left hbound hpm_pos

/-- Under the hypotheses of Lemma 2.18, `p (k + d) ≤ γ ^ d * p k` for `i ≤ k` and `k + d ≤ n`. -/
theorem isLogConcave_pow_bound {p : ℕ → ℝ} {n i k d : ℕ} {γ : ℝ}
    (hnonneg : ∀ j ≤ n, 0 ≤ p j)
    (hlc : IsLogConcave p n)
    (hniz : HasNoInternalZeros p n)
    (hpi : 0 < p i)
    (hγ : p (i + 1) ≤ γ * p i)
    (hik : i ≤ k) (hkn : k + d ≤ n) :
    p (k + d) ≤ γ ^ d * p k := by
  have hstep := isLogConcave_step_ratio hnonneg hlc hniz hpi hγ
  induction d with
  | zero => simp
  | succ r ih =>
    have hr_nonneg : 0 ≤ γ :=
      nonneg_of_mul_nonneg_left (le_trans (hnonneg (i + 1) (by omega)) hγ) hpi
    have h1 : p (k + r + 1) ≤ γ * p (k + r) := hstep (k + r) (by omega) (by omega)
    have h2 : p (k + r) ≤ γ ^ r * p k := ih (by omega)
    calc
      p (k + (r + 1)) = p (k + r + 1) := by rw [Nat.add_assoc]
      _ ≤ γ * p (k + r) := h1
      _ ≤ γ * (γ ^ r * p k) := mul_le_mul_of_nonneg_left h2 hr_nonneg
      _ = γ ^ (r + 1) * p k := by rw [pow_succ']; ring

/-- A nonnegative log-concave sequence without internal zeros is unimodal: there exists a mode
`m ≤ n` such that `p` is nondecreasing on `[0, m]` and nonincreasing on `[m, n]`. -/
theorem isLogConcave_unimodal {p : ℕ → ℝ} {n : ℕ}
    (hnonneg : ∀ j ≤ n, 0 ≤ p j)
    (hlc : IsLogConcave p n)
    (hniz : HasNoInternalZeros p n) :
    ∃ m ≤ n,
      (∀ a b, a ≤ b → b ≤ m → p a ≤ p b) ∧
      (∀ a b, m ≤ a → a ≤ b → b ≤ n → p b ≤ p a) ∧
      (∀ j ≤ n, p j ≤ p m) := by
  have hne : (Finset.range (n + 1)).Nonempty := ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ n)⟩
  obtain ⟨m, hm_mem, hm_max⟩ := Finset.exists_max_image (Finset.range (n + 1)) p hne
  have hmn : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm_mem)
  have hmax : ∀ j ≤ n, p j ≤ p m := fun j hj =>
    hm_max j (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
  refine ⟨m, hmn, ?_, ?_, hmax⟩
  · -- Nondecreasing on `[0, m]`
    have hstep_le : ∀ a, a + 1 ≤ m → p a ≤ p (a + 1) := by
      intro a ha
      by_contra hlt
      push Not at hlt
      have hpa_pos : 0 < p a := lt_of_le_of_lt (hnonneg (a + 1) (by omega)) hlt
      let γ := p (a + 1) / p a
      have hγ_lt : γ < 1 := (div_lt_one hpa_pos).mpr hlt
      have hγ_nonneg : 0 ≤ γ := div_nonneg (hnonneg (a + 1) (by omega)) (le_of_lt hpa_pos)
      have hγ_eq : p (a + 1) ≤ γ * p a := by
        simp [γ, div_mul_cancel₀ _ (ne_of_gt hpa_pos)]
      have hpow : p m ≤ γ ^ (m - a) * p a := by
        have h := isLogConcave_pow_bound (d := m - a) hnonneg hlc hniz hpa_pos hγ_eq le_rfl (by omega)
        simpa [Nat.add_sub_cancel' (show a ≤ m by omega)] using h
      have hpow_lt : γ ^ (m - a) < 1 := pow_lt_one₀ hγ_nonneg hγ_lt (by omega)
      have hpm_lt : p m < p a := lt_of_le_of_lt hpow (by nlinarith)
      linarith [hmax a (by omega)]
    intro a b hab hbm
    induction b with
    | zero =>
      have : a = 0 := by omega
      subst this; exact le_rfl
    | succ b ih =>
      by_cases h : a = b + 1
      · subst h; exact le_rfl
      · exact le_trans (ih (by omega) (by omega)) (hstep_le b hbm)
  · -- Nonincreasing on `[m, n]`, proved by reversing the sequence
    let q : ℕ → ℝ := fun j => p (n - j)
    have hq_nonneg : ∀ j ≤ n, 0 ≤ q j := fun j hj => hnonneg (n - j) (by omega)
    have hq_lc : IsLogConcave q n := by
      intro k hk1 hk2
      have h := hlc (n - k) (by omega) (by omega)
      have h1 : n - k - 1 = n - (k + 1) := by omega
      have h2 : n - k + 1 = n - (k - 1) := by omega
      simp only [q]
      rw [h1, h2] at h
      linarith
    have hq_niz : HasNoInternalZeros q n := by
      intro i j k hij hjk hkn hi hk
      exact hniz (n - k) (n - j) (n - i) (by omega) (by omega) (by omega) hk hi
    have hstep_ge : ∀ a, m ≤ a → a + 1 ≤ n → p (a + 1) ≤ p a := by
      intro a hma han
      by_contra hlt
      push Not at hlt
      have hpa1_pos : 0 < q (n - (a + 1)) := by
        simpa [q, Nat.sub_sub_self han] using lt_of_le_of_lt (hnonneg a (by omega)) hlt
      let γ := p a / p (a + 1)
      have hγ_lt : γ < 1 := (div_lt_one (by simpa [q, Nat.sub_sub_self han] using hpa1_pos)).mpr hlt
      have hγ_nonneg : 0 ≤ γ :=
        div_nonneg (hnonneg a (by omega))
          (le_of_lt (by simpa [q, Nat.sub_sub_self han] using hpa1_pos))
      have hγ_eq : q (n - (a + 1) + 1) ≤ γ * q (n - (a + 1)) := by
        have hidx1 : n - (n - (a + 1) + 1) = a := by omega
        have hidx2 : n - (n - (a + 1)) = a + 1 := by omega
        simp only [q, hidx1, hidx2, γ]
        rw [div_mul_cancel₀ _ (ne_of_gt (by simpa [q, hidx2] using hpa1_pos))]
      have hpow : q (n - m) ≤ γ ^ (a + 1 - m) * q (n - (a + 1)) := by
        have h := isLogConcave_pow_bound (d := a + 1 - m) hq_nonneg hq_lc hq_niz hpa1_pos hγ_eq le_rfl (by omega)
        have hidx : n - (a + 1) + (a + 1 - m) = n - m := by omega
        rwa [hidx] at h
      have hidxm : n - (n - m) = m := by omega
      have hidxa1 : n - (n - (a + 1)) = a + 1 := by omega
      simp only [q, hidxm, hidxa1] at hpow
      have hpow_lt : γ ^ (a + 1 - m) < 1 := pow_lt_one₀ hγ_nonneg hγ_lt (by omega)
      have hpm_lt : p m < p (a + 1) :=
        lt_of_le_of_lt hpow (by nlinarith [show 0 < p (a + 1) from by simpa [q, hidxa1] using hpa1_pos])
      linarith [hmax (a + 1) han]
    intro a b hma hab hbn
    induction b with
    | zero =>
      have : a = 0 := by omega
      subst this; exact le_rfl
    | succ b ih =>
      by_cases h : a = b + 1
      · subst h; exact le_rfl
      · exact le_trans (hstep_ge b (by omega) hbn) (ih (by omega) (by omega))

private lemma sum_geom_le {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (m : ℕ) :
    ∑ d ∈ Finset.range m, γ ^ d ≤ 1 / (1 - γ) := by
  have h1 : 0 < 1 - γ := sub_pos.mpr hγ1
  have hmul : (1 - γ) * ∑ d ∈ Finset.range m, γ ^ d = 1 - γ ^ m := by
    induction m with
    | zero => simp
    | succ r ih =>
      rw [Finset.sum_range_succ, mul_add, ih, pow_succ]
      ring
  rw [le_div_iff₀ h1]
  linarith [pow_nonneg hγ0 m]

private lemma sum_nat_mul_geom_le {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (m : ℕ) :
    ∑ d ∈ Finset.range m, (d : ℝ) * γ ^ d ≤ γ / (1 - γ) ^ 2 := by
  have h1 : 0 < 1 - γ := sub_pos.mpr hγ1
  have hident :
      (1 - γ) * ∑ d ∈ Finset.range m, (d : ℝ) * γ ^ d =
        (∑ d ∈ Finset.range m, γ ^ d) - (if m = 0 then 0 else 1) -
          (if m = 0 then 0 else ((m - 1 : ℕ) : ℝ) * γ ^ m) := by
    induction m with
    | zero => simp
    | succ r ih =>
      rw [Finset.sum_range_succ, mul_add, ih, Finset.sum_range_succ]
      cases r with
      | zero => simp
      | succ s =>
        simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
        push_cast
        ring
  have hle : (1 - γ) * ∑ d ∈ Finset.range m, (d : ℝ) * γ ^ d ≤ γ / (1 - γ) := by
    cases m with
    | zero =>
      simp only [Finset.range_zero, Finset.sum_empty, mul_zero]
      exact div_nonneg hγ0 (le_of_lt h1)
    | succ r =>
      rw [hident]
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      have htail : 0 ≤ (r : ℝ) * γ ^ (r + 1) := mul_nonneg (Nat.cast_nonneg r) (pow_nonneg hγ0 _)
      have hgeom : (∑ d ∈ Finset.range (r + 1), γ ^ d) - 1 = γ * ∑ d ∈ Finset.range r, γ ^ d := by
        rw [Finset.sum_range_succ', pow_zero, add_sub_cancel_right]
        simp_rw [pow_succ', ← Finset.mul_sum]
      rw [sub_sub]
      calc
        (∑ d ∈ Finset.range (r + 1), γ ^ d) - (1 + (r : ℝ) * γ ^ (r + 1))
            ≤ (∑ d ∈ Finset.range (r + 1), γ ^ d) - 1 := by linarith
        _ = γ * ∑ d ∈ Finset.range r, γ ^ d := hgeom
        _ ≤ γ * (1 / (1 - γ)) := mul_le_mul_of_nonneg_left (sum_geom_le hγ0 hγ1 r) hγ0
        _ = γ / (1 - γ) := by ring
  rw [le_div_iff₀ (pow_pos h1 2)]
  have hle' : (1 - γ) * ((1 - γ) * ∑ d ∈ Finset.range m, (d : ℝ) * γ ^ d) ≤
      (1 - γ) * (γ / (1 - γ)) :=
    mul_le_mul_of_nonneg_left hle (le_of_lt h1)
  rw [mul_div_cancel₀ _ (ne_of_gt h1)] at hle'
  linarith

/-- **Lemma 2.18** (`lem:logconcaveexpecation`, `preliminaries.tex:426–441`).

Let `p_0, …, p_n` be a nonnegative log-concave sequence without internal zeros. If `i + 1 ≤ n`,
`p_i > 0`, `γ < 1`, and `p_{i+1} ≤ γ p_i`, then:
1. `∑_{j=k}^n p_j ≤ p_k / (1 - γ)` for all `i ≤ k ≤ n`;
2. `∑_{j=i+1}^n p_j * j ≤ (p_{i+1} / (1 - γ)) * (i + 1 + γ / (1 - γ))`.

Departure from the paper: the printed statement omits nonnegativity, `HasNoInternalZeros`,
`p_i > 0`, and `i + 1 ≤ n`, without which both bounds fail (for example on `(0, 0, 1)` at `i = 0`,
`γ = 1/2`, or on `(1/2, 0, 0, 1/2)`). Every application in the paper is to a Bernoulli-sum law
with `p_i > 0`, where these conditions hold. See `corrections/paper.md`, "Lemma 2.18, the
hypotheses on the distribution". -/
theorem lemma_2_18 {p : ℕ → ℝ} {n i : ℕ} {γ : ℝ}
    (hnonneg : ∀ j ≤ n, 0 ≤ p j)
    (hlc : IsLogConcave p n)
    (hniz : HasNoInternalZeros p n)
    (hi : i + 1 ≤ n)
    (hpi : 0 < p i)
    (hγ1 : γ < 1)
    (hγ : p (i + 1) ≤ γ * p i) :
    (∀ k, i ≤ k → k ≤ n → ∑ j ∈ Finset.Icc k n, p j ≤ p k / (1 - γ)) ∧
    ∑ j ∈ Finset.Icc (i + 1) n, p j * (j : ℝ) ≤
      p (i + 1) / (1 - γ) * ((i + 1 : ℝ) + γ / (1 - γ)) := by
  have hγ0 : 0 ≤ γ := nonneg_of_mul_nonneg_left (le_trans (hnonneg (i + 1) hi) hγ) hpi
  have h1 : 0 < 1 - γ := sub_pos.mpr hγ1
  constructor
  · intro k hik hkn
    have hreindex :
        ∑ j ∈ Finset.Icc k n, p j = ∑ d ∈ Finset.range (n - k + 1), p (k + d) := by
      refine Finset.sum_nbij' (fun j => j - k) (fun d => k + d) ?_ ?_ ?_ ?_ ?_
      · intro j hj; rw [Finset.mem_Icc] at hj; rw [Finset.mem_range]; omega
      · intro d hd; rw [Finset.mem_range] at hd; rw [Finset.mem_Icc]; omega
      · intro j hj; rw [Finset.mem_Icc] at hj; omega
      · intro d _; omega
      · intro j hj; rw [Finset.mem_Icc] at hj; congr 1; omega
    rw [hreindex]
    calc
      ∑ d ∈ Finset.range (n - k + 1), p (k + d)
          ≤ ∑ d ∈ Finset.range (n - k + 1), γ ^ d * p k := by
            refine Finset.sum_le_sum fun d hd => ?_
            rw [Finset.mem_range] at hd
            exact isLogConcave_pow_bound hnonneg hlc hniz hpi hγ hik (by omega)
      _ = (∑ d ∈ Finset.range (n - k + 1), γ ^ d) * p k := by rw [Finset.sum_mul]
      _ ≤ (1 / (1 - γ)) * p k :=
            mul_le_mul_of_nonneg_right (sum_geom_le hγ0 hγ1 _) (hnonneg k hkn)
      _ = p k / (1 - γ) := by ring
  · have hreindex :
        ∑ j ∈ Finset.Icc (i + 1) n, p j * (j : ℝ) =
          ∑ d ∈ Finset.range (n - i), p (i + 1 + d) * ((i + 1 + d : ℕ) : ℝ) := by
      refine Finset.sum_nbij' (fun j => j - (i + 1)) (fun d => i + 1 + d) ?_ ?_ ?_ ?_ ?_
      · intro j hj; rw [Finset.mem_Icc] at hj; rw [Finset.mem_range]; omega
      · intro d hd; rw [Finset.mem_range] at hd; rw [Finset.mem_Icc]; omega
      · intro j hj; rw [Finset.mem_Icc] at hj; omega
      · intro d _; omega
      · intro j hj
        rw [Finset.mem_Icc] at hj
        have : i + 1 + (j - (i + 1)) = j := by omega
        rw [this]
    rw [hreindex]
    have hpi1 : 0 ≤ p (i + 1) := hnonneg (i + 1) hi
    calc
      ∑ d ∈ Finset.range (n - i), p (i + 1 + d) * ((i + 1 + d : ℕ) : ℝ)
          ≤ ∑ d ∈ Finset.range (n - i), (γ ^ d * p (i + 1)) * ((i + 1 + d : ℕ) : ℝ) := by
            refine Finset.sum_le_sum fun d hd => ?_
            rw [Finset.mem_range] at hd
            exact mul_le_mul_of_nonneg_right
              (isLogConcave_pow_bound hnonneg hlc hniz hpi hγ (by omega) (by omega))
              (Nat.cast_nonneg _)
      _ = p (i + 1) * (((i + 1 : ℝ) * ∑ d ∈ Finset.range (n - i), γ ^ d) +
            ∑ d ∈ Finset.range (n - i), (d : ℝ) * γ ^ d) := by
            rw [Finset.mul_sum (s := Finset.range (n - i)) (a := (i + 1 : ℝ)),
              ← Finset.sum_add_distrib, Finset.mul_sum]
            refine Finset.sum_congr rfl fun d _ => ?_
            push_cast; ring
      _ ≤ p (i + 1) * (((i + 1 : ℝ) * (1 / (1 - γ))) + γ / (1 - γ) ^ 2) := by
            refine mul_le_mul_of_nonneg_left (add_le_add ?_ (sum_nat_mul_geom_le hγ0 hγ1 _)) hpi1
            exact mul_le_mul_of_nonneg_left (sum_geom_le hγ0 hγ1 _) (by positivity)
      _ = p (i + 1) / (1 - γ) * ((i + 1 : ℝ) + γ / (1 - γ)) := by
            field_simp [ne_of_gt h1]

end MetricTSP
