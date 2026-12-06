module

public import MetricTSP.Basic.BernoulliSum
public import MetricTSP.Cited.Hoeffding
public import MetricTSP.Prelim.BernoulliSums
public import MetricTSP.Prelim.Poisson
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Probability bounds for Bernoulli sums: Lemmas 2.21 and 2.22

This file proves the two main probability lower bounds of Section 2.5 and their shifted variants
when `X ≥ a` with probability 1:

* `lemma_2_21` (`thm:rayleigh_expectconstprob`, `preliminaries.tex:489–506`): for `X ~ BS(p)` and
  `k - 1 < p < k + 1`, there exists `0 ≤ ℓ ≤ min(p, k)` with
  `P[X = k] ≥ Poi(p - ℓ, k - ℓ) * (1 - (p - ℓ) / (k - ℓ + 1))^{(p - k)_+}`.
* `lemma_2_21_of_ge`: the remark after Lemma 2.21 (`preliminaries.tex:507`), restricting `ℓ ≥ a`
  when `P[X ≥ a] = 1`.
* `lemma_2_22` (`lem:SR>=`, `preliminaries.tex:510–541`): for `X ~ BS(p)` and `k = ⌈p⌉`, there
  exists `0 ≤ ℓ ≤ p` with `P[X ≥ k] ≥ Poi(p - ℓ, ≥ k - ℓ)`.
* `lemma_2_22_of_ge`: the shifted variant of Lemma 2.22 when `P[X ≥ a] = 1` (used at
  `probabilistic-app.tex:88`).
-/

public section

namespace MetricTSP

open Finset Filter Topology

/-! ### Helper identities for Lemma 2.21 -/

private lemma choose_mul_div_pow_eq_prod {r k : ℕ} (hkr : k ≤ r) (hr : 1 ≤ r) (p : ℝ) :
    (r.choose k : ℝ) * (p / r) ^ k =
      (∏ i ∈ Finset.Ico 1 k, (1 - (i : ℝ) / r)) * (p ^ k / (k.factorial : ℝ)) := by
  have hr_pos : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  have hkfact : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hdesc : (r.choose k : ℝ) * (k.factorial : ℝ) = (r.descFactorial k : ℝ) := by
    have h : r.descFactorial k = k.factorial * r.choose k :=
      Nat.descFactorial_eq_factorial_mul_choose r k
    have h' : (r.descFactorial k : ℝ) = (k.factorial : ℝ) * (r.choose k : ℝ) := by
      exact_mod_cast h
    linarith
  have hdesc_prod : (r.descFactorial k : ℝ) = ∏ i ∈ Finset.range k, ((r : ℝ) - (i : ℝ)) := by
    rw [Nat.descFactorial_eq_prod_range, Nat.cast_prod]
    refine Finset.prod_congr rfl fun i hi => ?_
    have hir : i < r := lt_of_lt_of_le (Finset.mem_range.mp hi) hkr
    rw [Nat.cast_sub (le_of_lt hir)]
  have hprod_div :
      (∏ i ∈ Finset.range k, ((r : ℝ) - (i : ℝ))) / (r : ℝ) ^ k =
        ∏ i ∈ Finset.range k, (1 - (i : ℝ) / r) := by
    have hpow : (r : ℝ) ^ k = ∏ _i ∈ Finset.range k, (r : ℝ) := by simp
    rw [hpow, ← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    field_simp [ne_of_gt hr_pos]
  have hrange_eq_ico :
      ∏ i ∈ Finset.range k, (1 - (i : ℝ) / r) = ∏ i ∈ Finset.Ico 1 k, (1 - (i : ℝ) / r) := by
    cases k with
    | zero => simp
    | succ m =>
      rw [Finset.prod_range_succ']
      simp only [Nat.cast_zero, zero_div, sub_zero, mul_one]
      refine Finset.prod_nbij' (fun j => j + 1) (fun i => i - 1) ?_ ?_ ?_ ?_ ?_
      · intro j hj; rw [Finset.mem_range] at hj; rw [Finset.mem_Ico]; omega
      · intro i hi; rw [Finset.mem_Ico] at hi; rw [Finset.mem_range]; omega
      · intro j _; omega
      · intro i hi; rw [Finset.mem_Ico] at hi; omega
      · intro j _; rfl
  have hchoose : (r.choose k : ℝ) / (r : ℝ) ^ k =
      (∏ i ∈ Finset.Ico 1 k, (1 - (i : ℝ) / r)) / (k.factorial : ℝ) := by
    rw [← hrange_eq_ico, ← hprod_div, ← hdesc_prod, ← hdesc]
    field_simp [hkfact, ne_of_gt hr_pos]
  calc
    (r.choose k : ℝ) * (p / r) ^ k
        = ((r.choose k : ℝ) / (r : ℝ) ^ k) * p ^ k := by rw [div_pow]; ring
    _ = ((∏ i ∈ Finset.Ico 1 k, (1 - (i : ℝ) / r)) / (k.factorial : ℝ)) * p ^ k := by rw [hchoose]
    _ = (∏ i ∈ Finset.Ico 1 k, (1 - (i : ℝ) / r)) * (p ^ k / (k.factorial : ℝ)) := by ring

/-! ### Lemma 2.21 (`thm:rayleigh_expectconstprob`) and `lemma_2_21_of_ge` -/

/-- **Lemma 2.21** (`thm:rayleigh_expectconstprob`, `preliminaries.tex:489–506`).

Let `X` be a Bernoulli sum `BS(p)`. For any integer `k ≥ 0` with `k - 1 < p < k + 1`, there exists
a nonnegative integer `ℓ` with `ℓ ≤ p` and `ℓ ≤ k` such that
`Poi(p - ℓ, k - ℓ) * (1 - (p - ℓ) / (k - ℓ + 1))^{(p - k)_+} ≤ P[X = k]`.

Departure from the paper: the proof in the `k < p < k + 1` case (`preliminaries.tex:501–505`)
incorrectly replaces `(1 - p/n)^{n - p}` by `(1 - p/n)^{n - k}` and invokes Fact 2.20 outside its
range `k - 1 ≤ p ≤ k`. We repair that step using `prod_one_sub_div_mul_rpow_ge_exp`, which bounds
`∏_{i=1}^{k-1} (1 - i/n) * (1 - p/n)^{n - p} ≥ e^{-p}` directly; the statement of Lemma 2.21 is
unchanged. See `corrections/paper.md`, "Lemma 2.21, the case `k < p < k + 1`". -/
theorem lemma_2_21 (hHoeff : Theorem_2_15_Statement) {X : ℕ → ℝ} {p : ℝ} {k : ℕ}
    (hX : IsBernoulliSum X p) (hlo : (k : ℝ) - 1 < p) (hhi : p < (k : ℝ) + 1) :
    ∃ ℓ : ℕ, (ℓ : ℝ) ≤ p ∧ ℓ ≤ k ∧
      poi (p - ℓ) (k - ℓ) *
        (1 - (p - ℓ) / ((k - ℓ + 1 : ℕ) : ℝ)) ^ max (p - (k : ℝ)) 0 ≤ X k := by
  have hp0 : 0 ≤ p := isBernoulliSum_mean_nonneg hX
  obtain ⟨n, hn, pv, hpv, hsum_pv, rfl⟩ := hX
  have hpn : p ≤ (n : ℝ) := by
    rw [← hsum_pv]
    calc
      ∑ i : Fin n, pv i ≤ ∑ _i : Fin n, (1 : ℝ) := Finset.sum_le_sum fun i _ => (hpv i).2
      _ = (n : ℝ) := by simp
  let g : ℕ → ℝ := fun j => if j = k then 1 else 0
  obtain ⟨pStar, x, hx0, hx1, hpStar_vals, hsum_pStar, hmin⟩ :=
    (hHoeff n p hp0 hpn g).1
  have hle_star : bernoulliSumLaw pStar k ≤ bernoulliSumLaw pv k := by
    have h := hmin pv hpv hsum_pv
    have heval : ∀ q : Fin n → ℝ,
        ∑ j ∈ Finset.range (n + 1), bernoulliSumLaw q j * g j = bernoulliSumLaw q k := by
      intro q
      by_cases hkn : k ≤ n
      · rw [Finset.sum_eq_single k]
        · simp [g]
        · intro b _ hbk; simp [g, hbk]
        · intro hk_not; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hkn)) hk_not
      · rw [bernoulliSumLaw_eq_zero_of_gt q (by omega)]
        refine Finset.sum_eq_zero fun j hj => ?_
        have hjk : j ≠ k := by rw [Finset.mem_range] at hj; omega
        simp [g, hjk]
    rwa [heval pStar, heval pv] at h
  set ℓ := (univ.filter (fun i : Fin n => pStar i = 1)).card
  set r := (univ.filter (fun i : Fin n => pStar i = x)).card
  have hp_decomp : p = (ℓ : ℝ) + (r : ℝ) * x := by
    rw [← hsum_pStar]
    exact sum_three_val (ne_of_gt hx0) (ne_of_lt hx1) hpStar_vals
  have hℓp : (ℓ : ℝ) ≤ p := by
    have : 0 ≤ (r : ℝ) * x := mul_nonneg (Nat.cast_nonneg r) (le_of_lt hx0)
    linarith
  have hℓk : ℓ ≤ k := by
    have hlt : (ℓ : ℝ) < (k : ℝ) + 1 := lt_of_le_of_lt hℓp hhi
    have hlt' : ℓ < k + 1 := by exact_mod_cast hlt
    omega
  refine ⟨ℓ, hℓp, hℓk, le_trans ?_ hle_star⟩
  have hstar_eq : bernoulliSumLaw pStar k = bernoulliSumLaw (fun _ : Fin r => x) (k - ℓ) := by
    rw [bernoulliSumLaw_three_val (ne_of_gt hx0) (ne_of_lt hx1) hpStar_vals k]
    change (if k < ℓ then 0 else bernoulliSumLaw (fun _ : Fin r => x) (k - ℓ)) = _
    have hnot : ¬ k < ℓ := by omega
    simp [hnot]
  rw [hstar_eq]
  set p' := p - (ℓ : ℝ)
  set k' := k - ℓ
  have hp'_eq : p' = (r : ℝ) * x := by linarith
  have hp'k' : p - (k : ℝ) = p' - (k' : ℝ) := by
    have hk' : (k' : ℝ) = (k : ℝ) - (ℓ : ℝ) := Nat.cast_sub hℓk
    linarith
  have hlo' : (k' : ℝ) - 1 < p' := by
    have hk' : (k' : ℝ) = (k : ℝ) - (ℓ : ℝ) := Nat.cast_sub hℓk
    linarith
  have hhi' : p' < (k' : ℝ) + 1 := by
    have hk' : (k' : ℝ) = (k : ℝ) - (ℓ : ℝ) := Nat.cast_sub hℓk
    linarith
  rw [hp'k']
  -- Handle `r = 0` separately
  by_cases hr0 : r = 0
  · have hp'0 : p' = 0 := by rw [hp'_eq, hr0]; simp
    have hk'0 : k' = 0 := by
      have h1 : (k' : ℝ) < 1 := by linarith
      have h2 : k' < 1 := by exact_mod_cast h1
      omega
    rw [bernoulliSumLaw_const]
    simp [hr0, hp'0, hk'0]
  · have hr1 : 1 ≤ r := by omega
    have hr_pos : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by omega)
    have hx_eq : x = p' / (r : ℝ) := by
      rw [hp'_eq]; field_simp [ne_of_gt hr_pos]
    have hp'_pos : 0 < p' := by rw [hp'_eq]; exact mul_pos hr_pos hx0
    have hp'_lt_r : p' < (r : ℝ) := by
      rw [hp'_eq]; nlinarith
    rw [bernoulliSumLaw_const, hx_eq]
    by_cases hpk : p' ≤ (k' : ℝ)
    · -- Case 1: `p' ≤ k'` (so `(p' - k')_+ = 0`)
      have hmax0 : max (p' - (k' : ℝ)) 0 = 0 := max_eq_right (sub_nonpos.mpr hpk)
      rw [hmax0, Real.rpow_zero, mul_one]
      have hk'1 : 1 ≤ k' := by
        by_contra h
        have : k' = 0 := by omega
        rw [this] at hpk; simp at hpk; linarith
      have hk'r : k' ≤ r := by
        have hlt : (k' : ℝ) - 1 < (r : ℝ) := lt_trans hlo' hp'_lt_r
        have hlt' : k' < r + 1 := by
          have : (k' : ℝ) < ((r + 1 : ℕ) : ℝ) := by push_cast; linarith
          exact_mod_cast this
        omega
      by_cases hk'lt : k' < r
      · -- Subcase 1a: `k' < r`, apply Fact 2.20
        rw [choose_mul_div_pow_eq_prod hk'r hr1 p']
        have h220 := fact_2_20 hk'1 hk'lt (le_of_lt hlo') hpk
        have hfac_nn : 0 ≤ p' ^ k' / (k'.factorial : ℝ) := by positivity
        unfold poi
        calc
          Real.exp (-p') * p' ^ k' / (k'.factorial : ℝ)
              = Real.exp (-p') * (p' ^ k' / (k'.factorial : ℝ)) := by ring
          _ ≤ ((∏ i ∈ Finset.Ico 1 k', (1 - (i : ℝ) / r)) * (1 - p' / r) ^ (r - k')) *
                (p' ^ k' / (k'.factorial : ℝ)) := mul_le_mul_of_nonneg_right h220 hfac_nn
          _ = (∏ i ∈ Finset.Ico 1 k', (1 - (i : ℝ) / r)) * (p' ^ k' / (k'.factorial : ℝ)) *
                (1 - p' / r) ^ (r - k') := by ring
      · -- Subcase 1b: `r = k'`, use `pow_le_exp_mul_factorial`
        have hreq : r = k' := by omega
        rw [hreq]
        simp only [Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self, pow_zero, mul_one]
        unfold poi
        rw [div_pow]
        have hk'_pos : (0 : ℝ) < (k' : ℝ) ^ k' := pow_pos (hreq ▸ hr_pos) k'
        have hfact_pos : (0 : ℝ) < (k'.factorial : ℝ) := by positivity
        have hpow_fact : (k' : ℝ) ^ k' ≤ Real.exp ((k' : ℝ) - 1) * (k'.factorial : ℝ) :=
          pow_le_exp_mul_factorial hk'1
        have hexp_mono : Real.exp ((k' : ℝ) - 1) ≤ Real.exp p' :=
          Real.exp_le_exp.mpr (le_of_lt hlo')
        have hk'_le : (k' : ℝ) ^ k' ≤ Real.exp p' * (k'.factorial : ℝ) :=
          le_trans hpow_fact (mul_le_mul_of_nonneg_right hexp_mono (le_of_lt hfact_pos))
        have hinv : Real.exp (-p') / (k'.factorial : ℝ) ≤ 1 / (k' : ℝ) ^ k' := by
          rw [div_le_div_iff₀ hfact_pos hk'_pos, one_mul, Real.exp_neg]
          rw [inv_mul_le_iff₀ (Real.exp_pos p')]
          linarith
        have hmul := mul_le_mul_of_nonneg_right hinv (pow_nonneg (le_of_lt hp'_pos) k')
        have h1 : Real.exp (-p') * p' ^ k' / (k'.factorial : ℝ) =
            (Real.exp (-p') / (k'.factorial : ℝ)) * p' ^ k' := by ring
        have h2 : p' ^ k' / (k' : ℝ) ^ k' = (1 / (k' : ℝ) ^ k') * p' ^ k' := by ring
        linarith
    · -- Case 2: `k' < p' < k' + 1`, use `prod_one_sub_div_mul_rpow_ge_exp`
      push Not at hpk
      have hmax_pos : max (p' - (k' : ℝ)) 0 = p' - (k' : ℝ) := max_eq_left (by linarith)
      rw [hmax_pos]
      have hk'1r : k' + 1 ≤ r := by
        have hlt : (k' : ℝ) < (r : ℝ) := lt_trans hpk hp'_lt_r
        have hlt' : k' < r := by exact_mod_cast hlt
        omega
      have hk'r : k' ≤ r := by omega
      rw [choose_mul_div_pow_eq_prod hk'r hr1 p']
      have hbase_pos : 0 < 1 - p' / (r : ℝ) := by
        rw [sub_pos, div_lt_one hr_pos]; exact hp'_lt_r
      have hsplit_pow : (1 - p' / (r : ℝ)) ^ (r - k') =
          (1 - p' / (r : ℝ)) ^ ((r : ℝ) - p') * (1 - p' / (r : ℝ)) ^ (p' - (k' : ℝ)) := by
        rw [← Real.rpow_add hbase_pos]
        have hexp_eq : ((r : ℝ) - p') + (p' - (k' : ℝ)) = ((r - k' : ℕ) : ℝ) := by
          rw [Nat.cast_sub hk'r]; ring
        rw [hexp_eq, Real.rpow_natCast]
      rw [hsplit_pow]
      have hbound1 : Real.exp (-p') ≤
          (∏ i ∈ Finset.Ico 1 k', (1 - (i : ℝ) / r)) * (1 - p' / (r : ℝ)) ^ ((r : ℝ) - p') :=
        prod_one_sub_div_mul_rpow_ge_exp (le_of_lt hpk) hp'_lt_r
      have hbound2 : (1 - p' / ((k' + 1 : ℕ) : ℝ)) ^ (p' - (k' : ℝ)) ≤
          (1 - p' / (r : ℝ)) ^ (p' - (k' : ℝ)) := by
        have hk'1_pos : (0 : ℝ) < ((k' + 1 : ℕ) : ℝ) := by positivity
        have hle_base : 1 - p' / ((k' + 1 : ℕ) : ℝ) ≤ 1 - p' / (r : ℝ) := by
          have : p' / (r : ℝ) ≤ p' / ((k' + 1 : ℕ) : ℝ) :=
            div_le_div_of_nonneg_left (le_of_lt hp'_pos) hk'1_pos (by exact_mod_cast hk'1r)
          linarith
        have hnn_base : 0 ≤ 1 - p' / ((k' + 1 : ℕ) : ℝ) := by
          rw [sub_nonneg, div_le_one hk'1_pos]
          push_cast; linarith
        exact Real.rpow_le_rpow hnn_base hle_base (by linarith)
      have hfac_nn : 0 ≤ p' ^ k' / (k'.factorial : ℝ) := by positivity
      have hrpow_nn : 0 ≤ (1 - p' / ((k' + 1 : ℕ) : ℝ)) ^ (p' - (k' : ℝ)) := by
        have hk'1_pos : (0 : ℝ) < ((k' + 1 : ℕ) : ℝ) := by positivity
        have hnn_base : 0 ≤ 1 - p' / ((k' + 1 : ℕ) : ℝ) := by
          rw [sub_nonneg, div_le_one hk'1_pos]; push_cast; linarith
        exact Real.rpow_nonneg hnn_base _
      unfold poi
      calc
        Real.exp (-p') * p' ^ k' / (k'.factorial : ℝ) *
            (1 - p' / ((k' + 1 : ℕ) : ℝ)) ^ (p' - (k' : ℝ))
            = (Real.exp (-p') * (1 - p' / ((k' + 1 : ℕ) : ℝ)) ^ (p' - (k' : ℝ))) *
                (p' ^ k' / (k'.factorial : ℝ)) := by ring
        _ ≤ (((∏ i ∈ Finset.Ico 1 k', (1 - (i : ℝ) / r)) * (1 - p' / (r : ℝ)) ^ ((r : ℝ) - p')) *
              (1 - p' / (r : ℝ)) ^ (p' - (k' : ℝ))) * (p' ^ k' / (k'.factorial : ℝ)) := by
              refine mul_le_mul_of_nonneg_right ?_ hfac_nn
              exact mul_le_mul hbound1 hbound2 hrpow_nn
                (le_trans (le_of_lt (Real.exp_pos _)) hbound1)
        _ = (∏ i ∈ Finset.Ico 1 k', (1 - (i : ℝ) / r)) * (p' ^ k' / (k'.factorial : ℝ)) *
              ((1 - p' / (r : ℝ)) ^ ((r : ℝ) - p') * (1 - p' / (r : ℝ)) ^ (p' - (k' : ℝ))) := by
              ring

/-- Remark after Lemma 2.21 (`preliminaries.tex:507`): if `X ~ BS(p)` further satisfies
`X ≥ a` with probability 1 (i.e. `lawProb X (a ≤ ·) = 1`), then the witness `ℓ` in Lemma 2.21
can be restricted to `[a, min(p, k)]`. -/
theorem lemma_2_21_of_ge (hHoeff : Theorem_2_15_Statement) {X : ℕ → ℝ} {p : ℝ} {k a : ℕ}
    (hX : IsBernoulliSum X p) (hge : lawProb X (a ≤ ·) = 1)
    (hlo : (k : ℝ) - 1 < p) (hhi : p < (k : ℝ) + 1) :
    ∃ ℓ : ℕ, a ≤ ℓ ∧ (ℓ : ℝ) ≤ p ∧ ℓ ≤ k ∧
      poi (p - ℓ) (k - ℓ) *
        (1 - (p - ℓ) / ((k - ℓ + 1 : ℕ) : ℝ)) ^ max (p - (k : ℝ)) 0 ≤ X k := by
  obtain ⟨hap, Y, hY, hshift, _⟩ := bernoulliSum_shift_of_ge hX hge
  have hak : a ≤ k := by
    have hlt : (a : ℝ) < (k : ℝ) + 1 := lt_of_le_of_lt hap hhi
    have hlt' : a < k + 1 := by exact_mod_cast hlt
    omega
  have hlo' : ((k - a : ℕ) : ℝ) - 1 < p - a := by rw [Nat.cast_sub hak]; linarith
  have hhi' : p - a < ((k - a : ℕ) : ℝ) + 1 := by rw [Nat.cast_sub hak]; linarith
  obtain ⟨ℓ', hℓ'p, hℓ'k, hbound⟩ := lemma_2_21 hHoeff hY hlo' hhi'
  refine ⟨ℓ' + a, by omega, ?_, by omega, ?_⟩
  · push_cast; linarith
  · have hp_eq : p - ((ℓ' + a : ℕ) : ℝ) = (p - a) - ℓ' := by push_cast; ring
    have hk_eq : k - (ℓ' + a) = (k - a) - ℓ' := by omega
    have hpk_eq : p - (k : ℝ) = (p - a) - ((k - a : ℕ) : ℝ) := by rw [Nat.cast_sub hak]; ring
    have hXk : X k = Y (k - a) := by
      have := hshift (k - a)
      rwa [Nat.sub_add_cancel hak] at this
    rw [hp_eq, hk_eq, hpk_eq, hXk]
    exact hbound

/-! ### Lemma 2.22 (`lem:SR>=`) and `lemma_2_22_of_ge` -/

private lemma tendsto_finset_sup'_real {α : Type*} {s : Finset α} (hs : s.Nonempty)
    {f : α → ℕ → ℝ} {a : α → ℝ} (hf : ∀ i ∈ s, Tendsto (f i) atTop (nhds (a i))) :
    Tendsto (fun m => s.sup' hs (fun i => f i m)) atTop (nhds (s.sup' hs a)) := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton i =>
    simpa using hf i (Finset.mem_singleton_self i)
  | cons i s hi hs' ih =>
    have hfun : (fun m => (Finset.cons i s hi).sup' (Finset.cons_nonempty _) (fun j => f j m)) =
        fun m => f i m ⊔ s.sup' hs' (fun j => f j m) :=
      funext fun m => Finset.sup'_cons hs' _
    rw [hfun, Finset.sup'_cons hs' a]
    exact (hf i (Finset.mem_cons_self i s)).max
      (ih fun j hj => hf j (Finset.mem_cons_of_mem hj))

private lemma tendsto_finset_inf'_real {α : Type*} {s : Finset α} (hs : s.Nonempty)
    {f : α → ℕ → ℝ} {a : α → ℝ} (hf : ∀ i ∈ s, Tendsto (f i) atTop (nhds (a i))) :
    Tendsto (fun m => s.inf' hs (fun i => f i m)) atTop (nhds (s.inf' hs a)) := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton i =>
    simpa using hf i (Finset.mem_singleton_self i)
  | cons i s hi hs' ih =>
    have hfun : (fun m => (Finset.cons i s hi).inf' (Finset.cons_nonempty _) (fun j => f j m)) =
        fun m => f i m ⊓ s.inf' hs' (fun j => f j m) :=
      funext fun m => Finset.inf'_cons hs' _
    rw [hfun, Finset.inf'_cons hs' a]
    exact (hf i (Finset.mem_cons_self i s)).min
      (ih fun j hj => hf j (Finset.mem_cons_of_mem hj))

private lemma tendsto_finset_sum_nat {α : Type*} {s : Finset α} {f : α → ℕ → ℝ} {a : α → ℝ}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (nhds (a i))) :
    Tendsto (fun m => ∑ i ∈ s, f i m) atTop (nhds (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

private lemma lemma_2_22_nonint (hHoeff4 : Hoeffding_Theorem_4_Statement)
    {X : ℕ → ℝ} {p : ℝ} {k : ℕ}
    (hX : IsBernoulliSum X p) (hlo : (k : ℝ) - 1 < p) (hhi : p < (k : ℝ)) :
    ∃ ℓ : ℕ, ℓ < k ∧ poiGe (p - ℓ) (k - ℓ) ≤ lawProb X (k ≤ ·) := by
  have hp0 : 0 ≤ p := isBernoulliSum_mean_nonneg hX
  have hk1 : 1 ≤ k := by
    by_contra h
    have : k = 0 := by omega
    rw [this] at hhi; simp at hhi; linarith
  have hne : (Finset.range k).Nonempty := ⟨0, Finset.mem_range.mpr (by omega)⟩
  obtain ⟨n, hn, pv, hpv, hsum_pv, rfl⟩ := hX
  let B : ℕ → ℕ → ℝ := fun ℓ m =>
    ∑ i ∈ Finset.range (k - ℓ),
      ((m - ℓ).choose i : ℝ) * ((p - ℓ) / (m - ℓ)) ^ i * (1 - (p - ℓ) / (m - ℓ)) ^ (m - ℓ - i)
  have hbound_m : ∀ m, n ≤ m →
      lawProb (bernoulliSumLaw pv) (· ≤ k - 1) ≤ (Finset.range k).sup' hne (fun ℓ => B ℓ m) := by
    intro m hnm
    let pv_m : Fin m → ℝ := fun i => if h : i.val < n then pv ⟨i.val, h⟩ else 0
    have hpv_m : ∀ i, 0 ≤ pv_m i ∧ pv_m i ≤ 1 := by
      intro i; dsimp only [pv_m]
      split_ifs with h
      · exact hpv ⟨i.val, h⟩
      · exact ⟨le_rfl, zero_le_one⟩
    have hsum_m : ∑ i, pv_m i = p := by
      rw [sum_pad_zeros hnm pv, hsum_pv]
    have hlaw_m : bernoulliSumLaw pv_m = bernoulliSumLaw pv :=
      funext (bernoulliSumLaw_pad_zeros hnm pv)
    obtain ⟨ℓ, hℓp, hle⟩ := hHoeff4 m pv_m k hpv_m (hsum_m.symm ▸ hlo) (hsum_m.symm ▸ hhi)
    rw [hlaw_m, hsum_m] at hle
    rw [hsum_m] at hℓp
    have hℓk : ℓ ∈ Finset.range k := by
      rw [Finset.mem_range]
      exact_mod_cast lt_trans hℓp hhi
    exact le_trans hle (Finset.le_sup' (fun ℓ => B ℓ m) hℓk)
  have hB_lim : ∀ ℓ ∈ Finset.range k,
      Tendsto (fun m => B ℓ m) atTop (nhds (poiLe (p - ℓ) (k - ℓ - 1))) := by
    intro ℓ hℓ
    have hℓk : ℓ < k := Finset.mem_range.mp hℓ
    have hsub1 : k - ℓ - 1 + 1 = k - ℓ := by omega
    unfold poiLe
    rw [hsub1]
    refine tendsto_finset_sum_nat fun i _ => ?_
    have hsub_atTop : Tendsto (fun m : ℕ => m - ℓ) atTop atTop :=
      tendsto_atTop_atTop.mpr fun b => ⟨b + ℓ, fun m hm => by omega⟩
    have hlim := (tendsto_binomial_pmf_poi (p - ℓ) i).comp hsub_atTop
    refine hlim.congr' ?_
    filter_upwards [eventually_ge_atTop ℓ] with m hm
    simp only [Function.comp_apply, Nat.cast_sub hm]
  have hsup_lim :
      Tendsto (fun m => (Finset.range k).sup' hne (fun ℓ => B ℓ m)) atTop
        (nhds ((Finset.range k).sup' hne (fun ℓ => poiLe (p - ℓ) (k - ℓ - 1)))) :=
    tendsto_finset_sup'_real hne hB_lim
  have hle_sup : lawProb (bernoulliSumLaw pv) (· ≤ k - 1) ≤
      (Finset.range k).sup' hne (fun ℓ => poiLe (p - ℓ) (k - ℓ - 1)) := by
    refine ge_of_tendsto hsup_lim ?_
    filter_upwards [eventually_ge_atTop n] with m hm
    exact hbound_m m hm
  obtain ⟨ℓ, hℓ_mem, hℓ_eq⟩ :=
    Finset.exists_mem_eq_sup' hne (fun ℓ => poiLe (p - ℓ) (k - ℓ - 1))
  have hℓk : ℓ < k := Finset.mem_range.mp hℓ_mem
  rw [hℓ_eq] at hle_sup
  refine ⟨ℓ, hℓk, ?_⟩
  have hcompl := isBernoulliSum_lawProb_add_compl ⟨n, hn, pv, hpv, hsum_pv, rfl⟩ (k ≤ ·)
  have hnot_eq : (fun j : ℕ => ¬ k ≤ j) = (· ≤ k - 1) := by
    ext j; simp only [not_le]; omega
  rw [hnot_eq] at hcompl
  have hpoiGe : poiGe (p - ℓ) (k - ℓ) = 1 - poiLe (p - ℓ) (k - ℓ - 1) := by
    have hsub : k - ℓ = (k - ℓ - 1) + 1 := by omega
    conv_lhs => rw [hsub]
    rfl
  linarith

/-- **Lemma 2.22** (`lem:SR>=`, `preliminaries.tex:510–541`).

Let `X` be a Bernoulli sum `BS(p)`, and let `k = ⌈p⌉`. Then there exists a nonnegative integer
`ℓ ≤ p` such that `Poi(p - ℓ, ≥ k - ℓ) ≤ P[X ≥ k]`.

Note: the proof in `preliminaries.tex:525` states `p - 1 < k - 1 < p`, omitting the corner case
where `p = k` is an integer. We handle `p = 0` directly and `p = k ≥ 1` by perturbing one positive
success probability down by `δ → 0⁺` and using monotonicity of upper tails and continuity of
`Poi(·, ≥ ·)`. -/
theorem lemma_2_22 (hHoeff4 : Hoeffding_Theorem_4_Statement) {X : ℕ → ℝ} {p : ℝ} {k : ℕ}
    (hX : IsBernoulliSum X p) (hk : k = Nat.ceil p) :
    ∃ ℓ : ℕ, (ℓ : ℝ) ≤ p ∧ poiGe (p - ℓ) (k - ℓ) ≤ lawProb X (k ≤ ·) := by
  have hp0 : 0 ≤ p := isBernoulliSum_mean_nonneg hX
  by_cases hp_zero : p = 0
  · subst hp_zero
    have hk0 : k = 0 := by simpa using hk
    subst hk0
    refine ⟨0, by simp, ?_⟩
    have h1 : lawProb X (0 ≤ ·) = 1 := by
      have h := isBernoulliSum_lawProb_add_compl hX (0 ≤ ·)
      have h0 : lawProb X (fun j => ¬ 0 ≤ j) = 0 := by simp [lawProb]
      linarith
    rw [h1]; simp
  · have hp_pos : 0 < p := lt_of_le_of_ne hp0 (Ne.symm hp_zero)
    have hk_pos : 1 ≤ k := by
      rw [hk]
      exact Nat.one_le_iff_ne_zero.mpr (ne_of_gt (Nat.ceil_pos.mpr hp_pos))
    have hlo : (k : ℝ) - 1 < p := by
      rw [hk]
      have hlt : ((Nat.ceil p - 1 : ℕ) : ℝ) < p := by
        by_contra hge
        push Not at hge
        have hle := Nat.ceil_le.mpr hge
        have hpos : 0 < Nat.ceil p := Nat.ceil_pos.mpr hp_pos
        omega
      rwa [Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr (ne_of_gt (Nat.ceil_pos.mpr hp_pos))),
        Nat.cast_one] at hlt
    have hle_k : p ≤ (k : ℝ) := hk ▸ Nat.le_ceil p
    by_cases hlt_k : p < (k : ℝ)
    · -- Non-integer case `k - 1 < p < k`
      obtain ⟨ℓ, hℓk, hbound⟩ := lemma_2_22_nonint hHoeff4 hX hlo hlt_k
      have hℓp : (ℓ : ℝ) ≤ p := by
        have hℓk1 : (ℓ : ℝ) ≤ (k : ℝ) - 1 := by
          have : ℓ ≤ k - 1 := by omega
          have h1 : (ℓ : ℝ) ≤ ((k - 1 : ℕ) : ℝ) := by exact_mod_cast this
          rwa [Nat.cast_sub hk_pos, Nat.cast_one] at h1
        linarith
      exact ⟨ℓ, hℓp, hbound⟩
    · -- Integer case `p = k ≥ 1`: perturb one positive entry down by `δ → 0⁺`
      have hpk : p = (k : ℝ) := le_antisymm hle_k (not_lt.mp hlt_k)
      obtain ⟨n, hn, pv, hpv, hsum_pv, rfl⟩ := hX
      have hex_pos : ∃ i₀ : Fin n, 0 < pv i₀ := by
        by_contra hall
        push Not at hall
        have hsum0 : ∑ i : Fin n, pv i ≤ 0 := Finset.sum_nonpos fun i _ => hall i
        linarith
      obtain ⟨i₀, hi₀_pos⟩ := hex_pos
      have hne : (Finset.range k).Nonempty := ⟨0, Finset.mem_range.mpr (by omega)⟩
      let δ : ℕ → ℝ := fun m => 1 / ((m + 2 : ℕ) : ℝ)
      have hδ_lim : Tendsto δ atTop (nhds 0) := by
        have hshift : Tendsto (fun m : ℕ => ((m + 2 : ℕ) : ℝ)) atTop atTop := by
          have : (fun m : ℕ => ((m + 2 : ℕ) : ℝ)) = (fun m : ℕ => (m : ℝ) + 2) := by
            ext m; push_cast; rfl
          rw [this]
          exact tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
        exact tendsto_const_nhds.div_atTop hshift
      have hδ_small : ∀ᶠ m in atTop, δ m < pv i₀ :=
        hδ_lim.eventually (gt_mem_nhds hi₀_pos)
      have hbound_inf : ∀ᶠ m in atTop,
          (Finset.range k).inf' hne (fun ℓ => poiGe ((p - δ m) - ℓ) (k - ℓ)) ≤
            lawProb (bernoulliSumLaw pv) (k ≤ ·) := by
        filter_upwards [hδ_small] with m hm
        have hδ_pos : 0 < δ m := by dsimp only [δ]; positivity
        have hδ_lt1 : δ m < 1 := by
          dsimp only [δ]
          rw [div_lt_one (by positivity)]
          push_cast; linarith
        let pv' := Function.update pv i₀ (pv i₀ - δ m)
        have hpv' : ∀ i, 0 ≤ pv' i ∧ pv' i ≤ 1 := by
          intro i
          by_cases h : i = i₀
          · subst h
            simp only [pv', Function.update_self]
            exact ⟨by linarith, by linarith [(hpv i).2]⟩
          · simp only [pv', Function.update_of_ne h]
            exact hpv i
        have hsum_pv' : ∑ i, pv' i = p - δ m := by
          have h := Finset.sum_update_of_mem (Finset.mem_univ i₀) pv (pv i₀ - δ m)
          rw [Finset.sdiff_singleton_eq_erase] at h
          have hadd := Finset.add_sum_erase Finset.univ pv (Finset.mem_univ i₀)
          dsimp only [pv']
          linarith
        have hX' : IsBernoulliSum (bernoulliSumLaw pv') (p - δ m) :=
          ⟨n, hn, pv', hpv', hsum_pv', rfl⟩
        obtain ⟨ℓ, hℓk, hbound'⟩ := lemma_2_22_nonint hHoeff4 hX' (by linarith) (by linarith)
        have hmono : lawProb (bernoulliSumLaw pv') (k ≤ ·) ≤
            lawProb (bernoulliSumLaw pv) (k ≤ ·) := by
          have h := lawProb_ge_bernoulliSumLaw_update_mono hpv i₀
            (a := pv i₀ - δ m) (b := pv i₀) (by linarith) k
          simpa [pv', Function.update_eq_self] using h
        have hinf_le : (Finset.range k).inf' hne (fun (j : ℕ) => poiGe ((p - δ m) - (j : ℝ)) (k - j)) ≤
            poiGe ((p - δ m) - (ℓ : ℝ)) (k - ℓ) :=
          Finset.inf'_le (fun (j : ℕ) => poiGe ((p - δ m) - (j : ℝ)) (k - j))
            (Finset.mem_range.mpr hℓk)
        exact le_trans hinf_le (le_trans hbound' hmono)
      have hinf_lim :
          Tendsto (fun m => (Finset.range k).inf' hne (fun ℓ => poiGe ((p - δ m) - ℓ) (k - ℓ)))
            atTop (nhds ((Finset.range k).inf' hne (fun ℓ => poiGe (p - ℓ) (k - ℓ)))) := by
        refine tendsto_finset_inf'_real hne fun ℓ _ => ?_
        have harg : Tendsto (fun m => (p - δ m) - (ℓ : ℝ)) atTop (nhds (p - (ℓ : ℝ))) := by
          simpa using (tendsto_const_nhds.sub hδ_lim).sub tendsto_const_nhds
        exact (poiGe_continuous (k - ℓ)).tendsto _ |>.comp harg
      have hle_lim : (Finset.range k).inf' hne (fun ℓ => poiGe (p - ℓ) (k - ℓ)) ≤
          lawProb (bernoulliSumLaw pv) (k ≤ ·) :=
        le_of_tendsto hinf_lim hbound_inf
      obtain ⟨ℓ, hℓ_mem, hℓ_eq⟩ :=
        Finset.exists_mem_eq_inf' hne (fun ℓ => poiGe (p - ℓ) (k - ℓ))
      have hℓk : ℓ < k := Finset.mem_range.mp hℓ_mem
      refine ⟨ℓ, ?_, hℓ_eq ▸ hle_lim⟩
      rw [hpk]
      exact_mod_cast le_of_lt hℓk

private lemma lawProb_ge_shift_eq {X Y : ℕ → ℝ} {p : ℝ} {k a : ℕ}
    (hX : IsBernoulliSum X p) (hak : a ≤ k) (hshift : ∀ j, X (j + a) = Y j) :
    lawProb X (k ≤ ·) = lawProb Y (k - a ≤ ·) := by
  obtain ⟨n, _, px, _, _, hX_eq⟩ := hX
  have hlhs : lawProb X (k ≤ ·) = ∑' j : ℕ, if k ≤ j then X j else 0 := by
    unfold lawProb; congr 1; ext j; by_cases h : k ≤ j <;> simp [h]
  have hrhs : lawProb Y (k - a ≤ ·) = ∑' j : ℕ, if k - a ≤ j then Y j else 0 := by
    unfold lawProb; congr 1; ext j; by_cases h : k - a ≤ j <;> simp [h]
  rw [hlhs, hrhs]
  have hsumm : Summable (fun j : ℕ => if k ≤ j then X j else 0) := by
    refine summable_of_ne_finset_zero (s := Finset.range (n + 1)) fun j hj => ?_
    rw [hX_eq, bernoulliSumLaw_eq_zero_of_gt px (by rw [Finset.mem_range] at hj; omega)]
    simp
  have hstep : ∀ s : ℕ, (∀ j < s, (if k ≤ j then X j else 0) = 0) →
      (∑' j : ℕ, if k ≤ j then X j else 0) = ∑' j : ℕ, if k ≤ j + s then X (j + s) else 0 := by
    intro s
    induction s with
    | zero => intro _; simp
    | succ s ihs =>
      intro hs
      rw [ihs (fun j hj => hs j (by omega))]
      have hsumm_s : Summable (fun j : ℕ => if k ≤ j + s then X (j + s) else 0) :=
        hsumm.comp_injective (fun _ _ h => Nat.add_right_cancel h)
      rw [hsumm_s.tsum_eq_zero_add]
      have hzero_s : (if k ≤ 0 + s then X (0 + s) else 0) = 0 := by
        simpa using hs s (Nat.lt_succ_self s)
      rw [hzero_s, zero_add]
      congr 1; ext j
      have : j + 1 + s = j + (s + 1) := by omega
      rw [this]
  rw [hstep a (fun j hj => by have hnot : ¬ k ≤ j := (by omega); simp [hnot])]
  congr 1; ext j
  have hiff : k ≤ j + a ↔ k - a ≤ j := by omega
  by_cases h : k - a ≤ j
  · simp [h, hiff.mpr h, hshift j]
  · simp [h, mt hiff.mp h]

/-- Shifted version of Lemma 2.22 (as in the remark after Lemma 2.21, used at
`probabilistic-app.tex:88`): if `X ~ BS(p)` further satisfies `X ≥ a` with probability 1
(`lawProb X (a ≤ ·) = 1`) and `k = ⌈p⌉`, then the witness `ℓ` can be restricted to `[a, p]`. -/
theorem lemma_2_22_of_ge (hHoeff4 : Hoeffding_Theorem_4_Statement) {X : ℕ → ℝ} {p : ℝ} {k a : ℕ}
    (hX : IsBernoulliSum X p) (hge : lawProb X (a ≤ ·) = 1) (hk : k = Nat.ceil p) :
    ∃ ℓ : ℕ, a ≤ ℓ ∧ (ℓ : ℝ) ≤ p ∧ poiGe (p - ℓ) (k - ℓ) ≤ lawProb X (k ≤ ·) := by
  obtain ⟨hap, Y, hY, hshift, _⟩ := bernoulliSum_shift_of_ge hX hge
  have hak : a ≤ k := by
    rw [hk]
    have h1 : (a : ℝ) ≤ ((Nat.ceil p : ℕ) : ℝ) := le_trans hap (Nat.le_ceil p)
    exact_mod_cast h1
  have hceil_sub : k - a = Nat.ceil (p - a) := by
    rw [hk]
    apply le_antisymm
    · rw [Nat.sub_le_iff_le_add]
      refine Nat.ceil_le.mpr ?_
      have h1 := Nat.le_ceil (p - a)
      push_cast; linarith
    · refine Nat.ceil_le.mpr ?_
      rw [Nat.cast_sub (hk ▸ hak)]
      linarith [Nat.le_ceil p]
  obtain ⟨ℓ', hℓ'p, hbound⟩ := lemma_2_22 hHoeff4 hY hceil_sub
  have hprob_eq : lawProb X (k ≤ ·) = lawProb Y (k - a ≤ ·) :=
    lawProb_ge_shift_eq hX hak hshift
  refine ⟨ℓ' + a, by omega, ?_, ?_⟩
  · push_cast; linarith
  · have hp_eq : p - ((ℓ' + a : ℕ) : ℝ) = (p - a) - ℓ' := by push_cast; ring
    have hk_eq : k - (ℓ' + a) = (k - a) - ℓ' := by omega
    rw [hp_eq, hk_eq, hprob_eq]
    exact hbound

private lemma lawProb_ge_bernoulliSumLaw_pointwise_mono {n : ℕ} {p q : Fin n → ℝ}
    (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) (hq : ∀ i, 0 ≤ q i ∧ q i ≤ 1)
    (hle : ∀ i, p i ≤ q i) (k : ℕ) :
    lawProb (bernoulliSumLaw p) (k ≤ ·) ≤ lawProb (bernoulliSumLaw q) (k ≤ ·) := by
  have hstep : ∀ m : ℕ, m ≤ n →
      let r : Fin n → ℝ := fun i => if i.val < m then q i else p i
      lawProb (bernoulliSumLaw p) (k ≤ ·) ≤ lawProb (bernoulliSumLaw r) (k ≤ ·) := by
    intro m hm
    induction m with
    | zero =>
      simp
    | succ m ih =>
      have hprev := ih (by omega)
      let i₀ : Fin n := ⟨m, hm⟩
      let r₁ : Fin n → ℝ := fun i => if i.val < m then q i else p i
      let r₂ : Fin n → ℝ := fun i => if i.val < m + 1 then q i else p i
      have hr₁ : ∀ i, 0 ≤ r₁ i ∧ r₁ i ≤ 1 := fun i => by
        dsimp only [r₁]; split_ifs
        · exact hq i
        · exact hp i
      have hupd1 : Function.update r₁ i₀ (p i₀) = r₁ := by
        ext i
        by_cases h : i = i₀
        · subst h; simp [r₁, i₀]
        · simp [Function.update_of_ne h]
      have hupd2 : Function.update r₁ i₀ (q i₀) = r₂ := by
        ext i
        by_cases h : i = i₀
        · subst h; simp [r₂, i₀]
        · have hne : i.val ≠ m := fun heq => h (Fin.ext heq)
          have hiff : i.val ≤ m ↔ i.val < m := by omega
          simp [Function.update_of_ne h, r₁, r₂, hiff]
      have hmono := lawProb_ge_bernoulliSumLaw_update_mono hr₁ i₀ (hle i₀) k
      rw [hupd1, hupd2] at hmono
      exact le_trans hprev hmono
  have hfull := hstep n le_rfl
  have hr_eq : (fun i : Fin n => if i.val < n then q i else p i) = q := by
    ext i; simp [i.isLt]
  rwa [hr_eq] at hfull

/-- Monotonicity of `P[X ≥ k]` in the mean: if `X ~ BS(p)` satisfies `P[X ≥ a] = 1` and
`a ≤ p₀ ≤ p`, then there exists `Y ~ BS(p₀)` with `P[Y ≥ a] = 1` and `P[Y ≥ k] ≤ P[X ≥ k]`
for all `k`. -/
theorem bernoulliSum_prob_ge_mono {X : ℕ → ℝ} {p p₀ : ℝ} {a : ℕ}
    (hX : IsBernoulliSum X p) (hge : lawProb X (a ≤ ·) = 1)
    (hap₀ : (a : ℝ) ≤ p₀) (hp₀p : p₀ ≤ p) :
    ∃ Y : ℕ → ℝ, IsBernoulliSum Y p₀ ∧ lawProb Y (a ≤ ·) = 1 ∧
      ∀ k : ℕ, lawProb Y (k ≤ ·) ≤ lawProb X (k ≤ ·) := by
  by_cases hpa : p = (a : ℝ)
  · have heq : p₀ = p := le_antisymm hp₀p (hpa ▸ hap₀)
    subst heq
    exact ⟨X, hX, hge, fun _ => le_rfl⟩
  · obtain ⟨hap, Z, hZ, hshift, hzero⟩ := bernoulliSum_shift_of_ge hX hge
    have hp_gt : (a : ℝ) < p := lt_of_le_of_ne hap (Ne.symm hpa)
    obtain ⟨n, hn, qz, hqz, hsum_qz, hZ_eq⟩ := hZ
    let c : ℝ := (p₀ - a) / (p - a)
    have hc0 : 0 ≤ c := div_nonneg (sub_nonneg.mpr hap₀) (sub_nonneg.mpr hap)
    have hc1 : c ≤ 1 := (div_le_one (sub_pos.mpr hp_gt)).mpr (by linarith)
    let q_sc : Fin n → ℝ := fun i => c * qz i
    have hq_sc : ∀ i, 0 ≤ q_sc i ∧ q_sc i ≤ 1 := fun i =>
      ⟨mul_nonneg hc0 (hqz i).1, by nlinarith [(hqz i).1, (hqz i).2]⟩
    have hq_le : ∀ i, q_sc i ≤ qz i := fun i => by nlinarith [(hqz i).1]
    have hsum_sc : ∑ i, q_sc i = p₀ - a := by
      dsimp only [q_sc]
      rw [← Finset.mul_sum, hsum_qz]
      dsimp only [c]
      field_simp [ne_of_gt (sub_pos.mpr hp_gt)]
    -- Prepend `a` ones to `q_sc` to obtain `Y ~ BS(p₀)`.
    let qY : Fin (a + n) → ℝ := Fin.append (fun _ : Fin a => (1 : ℝ)) q_sc
    have hqY : ∀ i, 0 ≤ qY i ∧ qY i ≤ 1 := by
      intro i
      refine Fin.addCases ?_ ?_ i
      · intro _; simp [qY]
      · intro j; simpa [qY] using hq_sc j
    have hsum_qY : ∑ i, qY i = p₀ := by
      rw [Fin.sum_univ_add]
      have h1 : ∑ i : Fin a, qY (Fin.castAdd n i) = (a : ℝ) := by
        simp [qY]
      have h2 : ∑ i : Fin n, qY (Fin.natAdd a i) = ∑ i : Fin n, q_sc i := by
        simp [qY]
      rw [h1, h2, hsum_sc]; ring
    have hY_bs : IsBernoulliSum (bernoulliSumLaw qY) p₀ :=
      ⟨a + n, by omega, qY, hqY, hsum_qY, rfl⟩
    -- Compute `bernoulliSumLaw qY` explicitly by peeling off the `a` ones.
    have hY_law : ∀ m : ℕ, ∀ (r : Fin (m + n) → ℝ),
        (∀ i : Fin m, r (Fin.castAdd n i) = 1) →
        (∀ i : Fin n, r (Fin.natAdd m i) = q_sc i) →
        ∀ k, bernoulliSumLaw r k = if k < m then 0 else bernoulliSumLaw q_sc (k - m) := by
      intro m
      induction m with
      | zero =>
        intro r _ hr2 k
        have hre : r = q_sc ∘ (finCongr (Nat.zero_add n)) := by
          ext i
          have := hr2 (finCongr (Nat.zero_add n) i)
          simpa using this
        rw [hre, bernoulliSumLaw_equiv]
        simp
      | succ m ihm =>
        intro r hr1 hr2 k
        let r' : Fin (m + n) → ℝ := fun i => r (finCongr (Nat.succ_add m n).symm i.succ)
        let e0 : Fin ((m + n) + 1) ≃ Fin ((m + 1) + n) := finCongr (by omega)
        have hcomp : r ∘ e0 = Fin.cons 1 r' := by
          ext i
          refine Fin.cases ?_ ?_ i
          · have h0 := hr1 0
            rw [← h0]; simp only [Function.comp_apply, Fin.cons_zero]; congr 1
          · intro u; simp only [Function.comp_apply, Fin.cons_succ, r', e0]
        have heq1 : bernoulliSumLaw r k = bernoulliSumLaw (r ∘ e0) k :=
          (bernoulliSumLaw_equiv r e0 k).symm
        rw [heq1, hcomp]
        have hr1' : ∀ i : Fin m, r' (Fin.castAdd n i) = 1 := by
          intro i
          have := hr1 i.succ
          convert this using 2; ext; simp
        have hr2' : ∀ i : Fin n, r' (Fin.natAdd m i) = q_sc i := by
          intro i
          have := hr2 i
          convert this using 2; ext; simp; omega
        cases k with
        | zero =>
          rw [bernoulliSumLaw_cons_zero]
          simp
        | succ k =>
          rw [bernoulliSumLaw_cons_succ]
          simp only [sub_self, zero_mul, one_mul, zero_add]
          rw [ihm r' hr1' hr2' k]
          by_cases hlt : k < m
          · have hlt' : k + 1 < m + 1 := by omega
            simp [hlt, hlt']
          · have hlt' : ¬ k + 1 < m + 1 := by omega
            simp [hlt, hlt', Nat.succ_sub_succ]
    have hY_eq : ∀ k, bernoulliSumLaw qY k = if k < a then 0 else bernoulliSumLaw q_sc (k - a) :=
      hY_law a qY (fun i => by simp [qY]) (fun i => by simp [qY])
    have hY_ge : lawProb (bernoulliSumLaw qY) (a ≤ ·) = 1 := by
      rw [isBernoulliSum_lawProb_ge_eq_one_iff hY_bs]
      intro k hka; simp [hY_eq k, hka]
    refine ⟨bernoulliSumLaw qY, hY_bs, hY_ge, fun k => ?_⟩
    by_cases hka : k ≤ a
    · -- Since `P[X ≥ a] = 1` and `k ≤ a`, `P[X ≥ k] = 1`, while `P[Y ≥ k] ≤ 1`.
      have hX_one : lawProb X (k ≤ ·) = 1 := by
        rw [isBernoulliSum_lawProb_ge_eq_one_iff hX]
        intro j hjk; exact hzero j (by omega)
      have hY_le1 : lawProb (bernoulliSumLaw qY) (k ≤ ·) ≤ 1 := by
        have hc := isBernoulliSum_lawProb_add_compl hY_bs (k ≤ ·)
        have hnn : 0 ≤ lawProb (bernoulliSumLaw qY) (fun j => ¬ k ≤ j) := by
          rw [lawProb_bernoulliSumLaw_eq_sum]
          refine Finset.sum_nonneg fun j _ => ?_
          by_cases h : ¬ k ≤ j
          · simp [h, bernoulliSumLaw_nonneg hqY j]
          · simp [h]
        linarith
      linarith
    · -- `a < k`: shift both `Y` and `X` by `a` and apply `lawProb_ge_bernoulliSumLaw_pointwise_mono`.
      have hak : a ≤ k := by omega
      have hY_prob : lawProb (bernoulliSumLaw qY) (k ≤ ·) =
          lawProb (bernoulliSumLaw q_sc) (k - a ≤ ·) :=
        lawProb_ge_shift_eq hY_bs hak fun j => by
          rw [hY_eq (j + a)]
          have hnot : ¬ j + a < a := by omega
          simp [hnot]
      have hX_prob : lawProb X (k ≤ ·) = lawProb (bernoulliSumLaw qz) (k - a ≤ ·) :=
        lawProb_ge_shift_eq hX hak (fun j => by rw [hshift j, hZ_eq])
      rw [hY_prob, hX_prob]
      exact lawProb_ge_bernoulliSumLaw_pointwise_mono hq_sc hqz hq_le (k - a)

end MetricTSP
