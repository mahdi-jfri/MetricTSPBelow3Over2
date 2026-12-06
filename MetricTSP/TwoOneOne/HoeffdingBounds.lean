module

public import MetricTSP.Basic.BernoulliSum

import MetricTSP.Prelim.BernoulliSumLaw
import MetricTSP.Prelim.BernoulliSums
import MetricTSP.Prelim.Poisson
import MetricTSP.Cited.Proofs.Hoeffding
import MetricTSP.TwoOneOne.ExpBounds
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Hoeffding lower-tail and point-probability bounds for Section 5.4 and Appendix A

Applications of Hoeffding's Theorem 2.15 (`theorem_2_15`) used in Lemmas 5.22, A.1, and 5.23:

* `bs_prob_le_one_of_mean_le`: `P[BS(q) ≤ 1] ≥ 1 - (q_hi / 2)^2` for `q ≤ q_hi ∈ [3/2, 2)`.
  Gives `0.435` at `q ≤ 1.503` (used in Lemma A.1; see `corrections/paper.md`, "Lemma A.1, the
  conditional bound on `A_T`") and `0.0784` at `q ≤ 1.92` (used in Lemma 5.23; see
  `corrections/paper.md`, "Lemma 5.23, the use of Lemma 2.21").
* `bs_prob_eq_two_of_mean_mem`: `P[BS(q) = 2] ≥ δ (1 - 2 δ / 3)` for `1.99 ≤ q ≤ 3 - δ`,
  `0 < δ ≤ 0.01` (used in Lemma 5.22 to obtain `0.006 ε_{1/2}^2`; see `corrections/paper.md`,
  "Lemma 5.22, the bound from Markov's inequality").
* `bs_prob_le_two_of_mean_le`: `P[BS(q) ≤ 2] ≥ δ (1 - δ / 3)` for `q ≤ 3 - δ`, `0 < δ ≤ 0.01`
  (replaces the Markov step in Lemma 5.22; see `corrections/paper.md`, "Lemma 5.22, the bound
  from Markov's inequality").
-/

public section

namespace MetricTSP.TwoOneOne

open Finset

/-! ### Shared three-value Hoeffding decomposition -/

/-- For `p' : Fin n → ℝ` with entries in `{0, x, 1}` (`0 < x < 1`), let `ℓ = #{p' i = 1}` and
`m = #{p' i = x}`. Then `ℓ + m * x = ∑ p'` and `bernoulliSumLaw p' k` is the shifted binomial
probability `C(m, k - ℓ) x^(k - ℓ) (1 - x)^(m - (k - ℓ))`. -/
private lemma three_val_shifted_binom {n : ℕ} {p' : Fin n → ℝ} {x q : ℝ}
    (hx0 : 0 < x) (hx1 : x < 1) (hsum : ∑ i, p' i = q)
    (hvals : ∀ i, p' i = 0 ∨ p' i = x ∨ p' i = 1) :
    ∃ ℓ m : ℕ, (ℓ : ℝ) + (m : ℝ) * x = q ∧
      ∀ k, bernoulliSumLaw p' k =
        if ℓ ≤ k ∧ k - ℓ ≤ m then
          (m.choose (k - ℓ) : ℝ) * x ^ (k - ℓ) * (1 - x) ^ (m - (k - ℓ))
        else 0 := by
  classical
  let S₁ := univ.filter fun i : Fin n => p' i = 1
  let Sₓ := univ.filter fun i : Fin n => p' i = x
  have hdisj : Disjoint S₁ Sₓ := by
    rw [Finset.disjoint_left]; intro i h1 hx
    rw [mem_filter] at h1 hx; linarith
  refine ⟨S₁.card, Sₓ.card, ?_, ?_⟩
  · have hsplit : ∑ i : Fin n, p' i = (∑ i ∈ S₁, p' i) + ∑ i ∈ Sₓ, p' i := by
      rw [← sum_union hdisj]
      refine (sum_subset (subset_univ _) fun i _ hi => ?_).symm
      rcases hvals i with h0 | hxv | h1
      · exact h0
      · exfalso; exact hi (mem_union_right _ (mem_filter.mpr ⟨mem_univ i, hxv⟩))
      · exfalso; exact hi (mem_union_left _ (mem_filter.mpr ⟨mem_univ i, h1⟩))
    have h1 : ∑ i ∈ S₁, p' i = (S₁.card : ℝ) := by
      rw [sum_congr rfl fun i hi => (mem_filter.mp hi).2, sum_const, nsmul_eq_mul, mul_one]
    have hx' : ∑ i ∈ Sₓ, p' i = (Sₓ.card : ℝ) * x := by
      rw [sum_congr rfl fun i hi => (mem_filter.mp hi).2, sum_const, nsmul_eq_mul]
    linarith
  · intro k
    rw [bernoulliSumLaw_three_val (ne_of_gt hx0) (ne_of_lt hx1) hvals k, bernoulliSumLaw_const]
    have hS1 : ∀ [DecidablePred fun i : Fin n => p' i = 1], univ.filter (fun i => p' i = 1) = S₁ := by
      intro _; ext i; simp [S₁]
    have hSx : ∀ [DecidablePred fun i : Fin n => p' i = x], univ.filter (fun i => p' i = x) = Sₓ := by
      intro _; ext i; simp [Sₓ]
    rw [hS1, hSx]
    by_cases h1 : S₁.card ≤ k
    · have hnotlt : ¬ k < S₁.card := by omega
      simp only [hnotlt, ↓reduceIte, h1, true_and]
      by_cases h2 : k - S₁.card ≤ Sₓ.card
      · simp [h2]
      · simp only [h2, ↓reduceIte]
        rw [Nat.choose_eq_zero_of_lt (by omega)]; simp
    · have hlt : k < S₁.card := by omega
      simp [hlt, h1]

/-! ### `P[BS(q) ≤ 1]` via Hoeffding -/

private lemma log_one_sub_add_div_ge {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    t ^ 2 / (2 * (1 - t)) ≤ Real.log (1 - t) + t / (1 - t) := by
  let g : ℝ → ℝ := fun s => Real.log (1 - s) + (2 * s - s ^ 2) / (2 * (1 - s))
  have hg_deriv : ∀ s ∈ Set.Ico (0 : ℝ) 1, HasDerivAt g (s ^ 2 / (2 * (1 - s) ^ 2)) s := by
    intro s hs
    have h1s : 1 - s ≠ 0 := by linarith [hs.2]
    have hlog : HasDerivAt (fun x => Real.log (1 - x)) (-1 / (1 - s)) s := by
      have hsub : HasDerivAt (fun x : ℝ => (1 : ℝ) - x) (-1) s := by
        have h := (hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id s)
        have hfun : ((fun _ : ℝ => (1 : ℝ)) - id) = fun x : ℝ => (1 : ℝ) - x := rfl
        rw [hfun] at h; convert h using 1; norm_num
      simpa [div_eq_mul_inv] using hsub.log h1s
    have hnum : HasDerivAt (fun x : ℝ => 2 * x - x ^ 2) (2 - 2 * s) s := by
      have ha : HasDerivAt (fun x : ℝ => 2 * x) 2 s := by simpa using (hasDerivAt_id s).const_mul 2
      have hb : HasDerivAt (fun x : ℝ => x ^ 2) (2 * s) s := by simpa using hasDerivAt_pow 2 s
      have h := ha.sub hb
      have hfun : ((fun x : ℝ => 2 * x) - fun x : ℝ => x ^ 2) = fun x : ℝ => 2 * x - x ^ 2 := rfl
      rwa [hfun] at h
    have hden : HasDerivAt (fun x : ℝ => 2 * (1 - x)) (-2) s := by
      have hsub : HasDerivAt (fun x : ℝ => (1 : ℝ) - x) (-1) s := by
        have h := (hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id s)
        have hfun : ((fun _ : ℝ => (1 : ℝ)) - id) = fun x : ℝ => (1 : ℝ) - x := rfl
        rw [hfun] at h; convert h using 1; norm_num
      simpa using hsub.const_mul 2
    have hq := hnum.div hden (by positivity : (2 * (1 - s)) ≠ 0)
    have hsum := hlog.add hq
    convert hsum using 1
    field_simp [h1s]; ring
  have hmono : MonotoneOn g (Set.Ico 0 1) :=
    monotoneOn_of_deriv_nonneg (convex_Ico 0 1)
      (fun s hs => (hg_deriv s hs).continuousAt.continuousWithinAt)
      (fun s hs => (hg_deriv s (interior_subset hs)).differentiableAt.differentiableWithinAt)
      (fun s hs => by rw [(hg_deriv s (interior_subset hs)).deriv]; positivity)
  have h0le : g 0 ≤ g t := hmono ⟨le_rfl, by norm_num⟩ ⟨ht0, ht1⟩ ht0
  simp only [g, sub_zero, Real.log_one, mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, zero_div, add_zero] at h0le
  have h1t : 1 - t ≠ 0 := by linarith
  have heq : t / (1 - t) - t ^ 2 / (2 * (1 - t)) = (2 * t - t ^ 2) / (2 * (1 - t)) := by
    field_simp [h1t]
  linarith

private lemma binom_le_one_ge_of_three_le {q : ℝ} {m : ℕ}
    (hq_lo : 3 / 2 ≤ q) (hq_hi : q < 2) (hm : 3 ≤ m) :
    1 - (q / 2) ^ 2 ≤ (1 - q / m) ^ (m - 1) * (1 + ((m - 1 : ℕ) : ℝ) * (q / m)) := by
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  let h : ℝ → ℝ := fun x => (x - 1) * Real.log (1 - q / x) + Real.log (1 + q - q / x)
  have hderiv_nonneg : ∀ x ∈ Set.Ici (3 : ℝ),
      HasDerivAt h (Real.log (1 - q / x) + (q / x) / (1 - q / x) -
        (q / x) ^ 2 / ((1 - q / x) * (1 + q - q / x))) x ∧
      0 ≤ Real.log (1 - q / x) + (q / x) / (1 - q / x) -
        (q / x) ^ 2 / ((1 - q / x) * (1 + q - q / x)) := by
    intro x hx
    have hx3 : (3 : ℝ) ≤ x := hx
    have hx0 : x ≠ 0 := by linarith
    have ht0 : 0 ≤ q / x := by positivity
    have ht1 : q / x < 1 := (div_lt_one (by linarith)).mpr (by linarith)
    have h1mt : 0 < 1 - q / x := by linarith
    have h1pqt : 0 < 1 + q - q / x := by linarith
    have hd_qx : HasDerivAt (fun y : ℝ => q / y) (-q / x ^ 2) x := by
      simpa [div_eq_mul_inv, mul_neg] using (hasDerivAt_inv hx0).const_mul q
    have hd_1mqx : HasDerivAt (fun y : ℝ => 1 - q / y) (q / x ^ 2) x := by
      have h := (hasDerivAt_const x (1 : ℝ)).sub hd_qx
      have hfun : ((fun _ : ℝ => (1 : ℝ)) - fun y : ℝ => q / y) = fun y : ℝ => 1 - q / y := rfl
      rw [hfun] at h; convert h using 1; ring
    have hd_log1 : HasDerivAt (fun y : ℝ => Real.log (1 - q / y)) ((q / x ^ 2) / (1 - q / x)) x :=
      hd_1mqx.log (ne_of_gt h1mt)
    have hd_xm1 : HasDerivAt (fun y : ℝ => y - 1) 1 x := by
      have h := (hasDerivAt_id x).sub (hasDerivAt_const x (1 : ℝ))
      have hfun : (id - fun _ : ℝ => (1 : ℝ)) = fun y : ℝ => y - 1 := rfl
      rw [hfun] at h; convert h using 1; ring
    have hd_1p : HasDerivAt (fun y : ℝ => 1 + q - q / y) (q / x ^ 2) x := by
      have h := (hasDerivAt_const x (1 + q)).sub hd_qx
      have hfun : ((fun _ : ℝ => 1 + q) - fun y : ℝ => q / y) = fun y : ℝ => 1 + q - q / y := rfl
      rw [hfun] at h; convert h using 1; ring
    have hd_h : HasDerivAt h (Real.log (1 - q / x) + (q / x) / (1 - q / x) -
        (q / x) ^ 2 / ((1 - q / x) * (1 + q - q / x))) x := by
      have hd_add := (hd_xm1.mul hd_log1).add (hd_1p.log (ne_of_gt h1pqt))
      have hfun : ((fun y : ℝ => y - 1) * (fun y : ℝ => Real.log (1 - q / y)) +
          fun y : ℝ => Real.log (1 + q - q / y)) = h := rfl
      rw [hfun] at hd_add
      convert hd_add using 1
      have hxmq : x - q ≠ 0 := by linarith
      have hxpq : x + x * q - q ≠ 0 := by nlinarith
      have h1 : (q / x) / (1 - q / x) - (q / x) ^ 2 / ((1 - q / x) * (1 + q - q / x)) =
          (x - 1) * (q / x ^ 2 / (1 - q / x)) + q / x ^ 2 / (1 + q - q / x) := by
        have hA : 1 - q / x = (x - q) / x := by field_simp [hx0]
        have hB : 1 + q - q / x = (x + x * q - q) / x := by field_simp [hx0]
        rw [hA, hB]
        field_simp [hx0, hxmq, hxpq]
        have hinv : (x + x * q - q)⁻¹ * (x + x * q - q) = 1 := inv_mul_cancel₀ hxpq
        apply mul_right_cancel₀ hxpq
        linear_combination (q - x * q - x) * hinv
      linarith
    refine ⟨hd_h, ?_⟩
    set t := q / x
    have hlog := log_one_sub_add_div_ge ht0 ht1
    have hq_minus : 0 ≤ q - 1 - t := by
      have : q / x ≤ q / 3 := div_le_div_of_nonneg_left (by linarith) (by norm_num) hx3
      linarith
    have hdiff_nn : 0 ≤ t ^ 2 / (2 * (1 - t)) - t ^ 2 / ((1 - t) * (1 + q - t)) := by
      have heq : t ^ 2 / (2 * (1 - t)) - t ^ 2 / ((1 - t) * (1 + q - t)) =
          t ^ 2 * (q - 1 - t) / (2 * (1 - t) * (1 + q - t)) := by
        field_simp [ne_of_gt h1mt, ne_of_gt h1pqt]; ring
      rw [heq]; exact div_nonneg (mul_nonneg (sq_nonneg t) hq_minus) (by positivity)
    linarith
  have hmono : MonotoneOn h (Set.Ici 3) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 3)
      (fun x hx => (hderiv_nonneg x hx).1.continuousAt.continuousWithinAt)
      (fun x hx => (hderiv_nonneg x (interior_subset hx)).1.differentiableAt.differentiableWithinAt)
      (fun x hx => by
        rw [(hderiv_nonneg x (interior_subset hx)).1.deriv]
        exact (hderiv_nonneg x (interior_subset hx)).2)
  have hm3r : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have h3_le : h 3 ≤ h (m : ℝ) := hmono (le_rfl : (3 : ℝ) ≤ 3) hm3r hm3r
  have h1m3 : 0 < 1 - q / 3 := by linarith
  have h1p3 : 0 < 1 + q - q / 3 := by linarith
  have h1mm : 0 < 1 - q / (m : ℝ) := by
    have : q / (m : ℝ) < 1 := (div_lt_one hm_pos).mpr (by linarith)
    linarith
  have h1pm : 0 < 1 + q - q / (m : ℝ) := by linarith
  have hexp3 : Real.exp (h 3) = (1 - q / 3) ^ 2 * (1 + 2 * q / 3) := by
    simp only [h, Real.exp_add]
    have h2 : ((3 : ℝ) - 1) * Real.log (1 - q / 3) = (2 : ℕ) * Real.log (1 - q / 3) := by norm_num
    rw [h2, ← Real.log_pow, Real.exp_log (pow_pos h1m3 2), Real.exp_log h1p3]; ring
  have hexpm : Real.exp (h (m : ℝ)) =
      (1 - q / m) ^ (m - 1) * (1 + ((m - 1 : ℕ) : ℝ) * (q / m)) := by
    simp only [h, Real.exp_add]
    have hm1 : 1 ≤ m := by omega
    have hcast : ((m : ℝ) - 1) = ((m - 1 : ℕ) : ℝ) := by rw [Nat.cast_sub hm1, Nat.cast_one]
    rw [hcast, ← Real.log_pow, Real.exp_log (pow_pos h1mm (m - 1)), Real.exp_log h1pm]
    congr 1; rw [← hcast]; field_simp [ne_of_gt hm_pos]; ring
  have h3_ge_2 : 1 - (q / 2) ^ 2 ≤ (1 - q / 3) ^ 2 * (1 + 2 * q / 3) := by
    have : (1 - q / 3) ^ 2 * (1 + 2 * q / 3) - (1 - (q / 2) ^ 2) = q ^ 2 * (8 * q - 9) / 108 := by ring
    nlinarith [sq_nonneg q]
  have hmon_exp : Real.exp (h 3) ≤ Real.exp (h (m : ℝ)) := Real.exp_le_exp.mpr h3_le
  rw [hexp3, hexpm] at hmon_exp
  linarith

/-- Hoeffding lower bound on `P[BS(q) ≤ 1]`: for `X ~ BS(q)` with `q ≤ q_hi` and
`3/2 ≤ q_hi < 2`, `1 - (q_hi / 2)^2 ≤ P[X ≤ 1]`. Used in Lemma A.1 and Lemma 5.23 (see
`corrections/paper.md`, "Lemma A.1, the conditional bound on `A_T`" and "Lemma 5.23, the use of
Lemma 2.21"). -/
theorem bs_prob_le_one_of_mean_le {X : ℕ → ℝ} {q q_hi : ℝ}
    (hX : IsBernoulliSum X q) (hq_hi_lo : 3 / 2 ≤ q_hi) (hq_hi_lt : q_hi < 2) (hq : q ≤ q_hi) :
    1 - (q_hi / 2) ^ 2 ≤ lawProb X (· ≤ 1) := by
  rcases hX with ⟨n, hn, p, hp, hsum, rfl⟩
  let g : ℕ → ℝ := fun k => if k ≤ 1 then 1 else 0
  have hg_eq : ∀ p' : Fin n → ℝ,
      ∑ k ∈ range (n + 1), bernoulliSumLaw p' k * g k = lawProb (bernoulliSumLaw p') (· ≤ 1) := by
    intro p'
    rw [lawProb_bernoulliSumLaw_eq_sum]
    refine sum_congr rfl fun k _ => by dsimp only [g]; split_ifs <;> ring
  have hqn : q ≤ (n : ℝ) := by
    rw [← hsum]
    calc ∑ i : Fin n, p i ≤ ∑ _ : Fin n, (1 : ℝ) := sum_le_sum fun i _ => (hp i).2
      _ = (n : ℝ) := by simp
  obtain ⟨p', x, hx0, hx1, hvals, hp'sum, hmin⟩ :=
    (theorem_2_15 n q (isBernoulliSum_mean_nonneg ⟨n, hn, p, hp, hsum, rfl⟩) hqn g).1
  have hle : lawProb (bernoulliSumLaw p') (· ≤ 1) ≤ lawProb (bernoulliSumLaw p) (· ≤ 1) := by
    rw [← hg_eq p', ← hg_eq p]; exact hmin p hp hsum
  refine le_trans ?_ hle
  obtain ⟨ℓ, m, hsum_eq, hlaw⟩ := three_val_shifted_binom hx0 hx1 hp'sum hvals
  have hle1_eq : lawProb (bernoulliSumLaw p') (· ≤ 1) =
      bernoulliSumLaw p' 0 + bernoulliSumLaw p' 1 := by
    classical
    unfold lawProb
    rw [tsum_eq_sum (s := {0, 1})]
    · rw [sum_pair (by norm_num)]; simp
    · intro k hk
      simp only [mem_insert, mem_singleton, not_or] at hk
      have : ¬ k ≤ 1 := by omega
      simp [this]
  rw [hle1_eq, hlaw 0, hlaw 1]
  have hℓ_lt : ℓ < 2 := by
    by_contra hge
    have h2 : (2 : ℝ) ≤ ℓ := by exact_mod_cast (show 2 ≤ ℓ by omega)
    nlinarith [mul_nonneg (Nat.cast_nonneg m) hx0.le]
  have hℓ_cases : ℓ = 0 ∨ ℓ = 1 := by omega
  rcases hℓ_cases with rfl | rfl
  · have hmx : (m : ℝ) * x = q := by simpa using hsum_eq
    by_cases hm0 : m = 0
    · simp [hm0]; nlinarith
    by_cases hm1 : m = 1
    · simp [hm1]; nlinarith
    have hm2 : 2 ≤ m := by omega
    simp only [Nat.zero_le, Nat.sub_zero, true_and, show 0 ≤ m by omega,
      show 1 ≤ m by omega, ↓reduceIte, Nat.choose_zero_right, Nat.cast_one, pow_zero, one_mul,
      Nat.choose_one_right, pow_one]
    have hx_eq : x = q / (m : ℝ) := by
      have hmpos : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp [hmpos]; linarith
    have hmon_t : ∀ t₁ t₂ : ℝ, 0 ≤ t₁ → t₁ ≤ t₂ → t₂ ≤ 1 →
        (1 - t₂) ^ m + (m : ℝ) * t₂ * (1 - t₂) ^ (m - 1) ≤
          (1 - t₁) ^ m + (m : ℝ) * t₁ * (1 - t₁) ^ (m - 1) := by
      intro t₁ t₂ ht₁ h12 ht₂
      let φ : ℝ → ℝ := fun t => (1 - t) ^ m + (m : ℝ) * t * (1 - t) ^ (m - 1)
      have hφ_deriv : ∀ t : ℝ, HasDerivAt φ (-((m : ℝ) * ((m - 1 : ℕ) : ℝ)) * t * (1 - t) ^ (m - 2)) t := by
        intro t
        have hd1 : HasDerivAt (fun s : ℝ => (1 - s) ^ m) (-(m : ℝ) * (1 - t) ^ (m - 1)) t := by
          have hsub : HasDerivAt (fun s : ℝ => (1 : ℝ) - s) (-1) t := by
            have h := (hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)
            have hfun : ((fun _ : ℝ => (1 : ℝ)) - id) = fun s : ℝ => (1 : ℝ) - s := rfl
            rw [hfun] at h; convert h using 1; norm_num
          have h := (hasDerivAt_pow m (1 - t)).comp t hsub
          have hfun : ((fun y : ℝ => y ^ m) ∘ fun s : ℝ => (1 : ℝ) - s) = fun s : ℝ => (1 - s) ^ m := rfl
          rw [hfun] at h; convert h using 1; ring
        have hd2a : HasDerivAt (fun s : ℝ => (m : ℝ) * s) (m : ℝ) t := by
          simpa using (hasDerivAt_id t).const_mul (m : ℝ)
        have hd2b : HasDerivAt (fun s : ℝ => (1 - s) ^ (m - 1))
            (-(((m - 1 : ℕ) : ℝ)) * (1 - t) ^ (m - 2)) t := by
          have hsub : HasDerivAt (fun s : ℝ => (1 : ℝ) - s) (-1) t := by
            have h := (hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)
            have hfun : ((fun _ : ℝ => (1 : ℝ)) - id) = fun s : ℝ => (1 : ℝ) - s := rfl
            rw [hfun] at h; convert h using 1; norm_num
          have hsub2 : m - 1 - 1 = m - 2 := by omega
          have h := (hasDerivAt_pow (m - 1) (1 - t)).comp t hsub
          have hfun : ((fun y : ℝ => y ^ (m - 1)) ∘ fun s : ℝ => (1 : ℝ) - s) = fun s : ℝ => (1 - s) ^ (m - 1) := rfl
          rw [hfun, hsub2] at h; convert h using 1; ring
        convert hd1.add (hd2a.mul hd2b) using 1
        have hpow : (1 - t) ^ (m - 1) = (1 - t) * (1 - t) ^ (m - 2) := by
          have : m - 1 = (m - 2) + 1 := by omega
          rw [this, pow_succ']
        rw [hpow]; ring
      have hanti : AntitoneOn φ (Set.Icc 0 1) :=
        antitoneOn_of_deriv_nonpos (convex_Icc 0 1)
          (fun t _ => (hφ_deriv t).continuousAt.continuousWithinAt)
          (fun t _ => (hφ_deriv t).differentiableAt.differentiableWithinAt)
          (fun t ht => by
            rw [(hφ_deriv t).deriv]
            have ht0 : 0 ≤ t := (interior_subset ht).1
            have ht1' : 0 ≤ 1 - t := by linarith [(interior_subset ht).2]
            have hnn : 0 ≤ (m : ℝ) * ((m - 1 : ℕ) : ℝ) * t * (1 - t) ^ (m - 2) := by positivity
            linarith)
      exact hanti ⟨ht₁, by linarith⟩ ⟨by linarith, ht₂⟩ h12
    have hqhi_m : q_hi / (m : ℝ) ≤ 1 := by
      have hm2r : (2 : ℝ) ≤ m := by exact_mod_cast hm2
      rw [div_le_one (by linarith)]; linarith
    have hx_le : x ≤ q_hi / (m : ℝ) := by
      rw [hx_eq]; exact div_le_div_of_nonneg_right hq (Nat.cast_nonneg m)
    have hstep := hmon_t x (q_hi / m) hx0.le hx_le hqhi_m
    refine le_trans ?_ hstep
    by_cases hm2eq : m = 2
    · subst hm2eq; norm_num; ring_nf; exact le_rfl
    · have hm3 : 3 ≤ m := by omega
      have hbin := binom_le_one_ge_of_three_le hq_hi_lo hq_hi_lt hm3
      have heq : (1 - q_hi / (m : ℝ)) ^ m + (m : ℝ) * (q_hi / (m : ℝ)) * (1 - q_hi / (m : ℝ)) ^ (m - 1) =
          (1 - q_hi / (m : ℝ)) ^ (m - 1) * (1 + ((m - 1 : ℕ) : ℝ) * (q_hi / (m : ℝ))) := by
        have hm1 : 1 ≤ m := by omega
        have hpow : (1 - q_hi / (m : ℝ)) ^ m = (1 - q_hi / (m : ℝ)) * (1 - q_hi / (m : ℝ)) ^ (m - 1) := by
          rw [← pow_succ' (1 - q_hi / (m : ℝ)) (m - 1), show m - 1 + 1 = m by omega]
        rw [hpow, Nat.cast_sub hm1, Nat.cast_one]; ring
      linarith
  · simp only [Nat.not_le.mpr (show 0 < 1 by omega), false_and, ↓reduceIte, zero_add,
      le_refl, Nat.sub_self, Nat.zero_le, true_and, Nat.choose_zero_right, Nat.cast_one,
      pow_zero, one_mul, Nat.sub_zero]
    have hmx : (m : ℝ) * x = q - 1 := by simp at hsum_eq; linarith
    have hbern : 1 - (m : ℝ) * x ≤ (1 - x) ^ m := by
      have h := one_add_mul_le_pow (a := -x) (by linarith) m
      simpa [sub_eq_add_neg, mul_neg] using h
    nlinarith [sq_nonneg (1 - q_hi / 2)]

/-! ### `P[BS(q) = 2]` and `P[BS(q) ≤ 2]` via Hoeffding -/

private lemma binom_eq_two_large_m_ge {q : ℝ} {m : ℕ}
    (hq_lo : 199 / 100 ≤ q) (hq_hi : q ≤ 3) (hm : 4 ≤ m) :
    (2 / 100 : ℝ) ≤ (m.choose 2 : ℝ) * (q / m) ^ 2 * (1 - q / m) ^ (m - 2) := by
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hchoose : (m.choose 2 : ℝ) * (q / m) ^ 2 = (q ^ 2 / 2) * (1 - 1 / (m : ℝ)) := by
    have hc : (m.choose 2 : ℝ) = (m : ℝ) * ((m : ℝ) - 1) / 2 := by
      rw [Nat.choose_two_right]
      have h1 : 1 ≤ m := by omega
      have heven : 2 ∣ m * (m - 1) := Nat.even_mul_pred_self m |>.two_dvd
      rw [Nat.cast_div heven (by norm_num), Nat.cast_mul, Nat.cast_sub h1, Nat.cast_one, Nat.cast_ofNat]
    rw [hc]; field_simp [ne_of_gt hm_pos]
  rw [hchoose]
  have h1m : (1 - q / (m : ℝ)) ^ (m - 2) = (1 - q / (m : ℝ)) * (1 - q / (m : ℝ)) ^ (m - 3) := by
    have : m - 2 = (m - 3) + 1 := by omega
    conv_lhs => rw [this, pow_succ']
  rw [h1m]
  have hf20 := fact_2_20 (k := 3) (t := m) (p := 3) (by omega) (by omega) (by norm_num) (by norm_num)
  have hIco : Finset.Ico 1 3 = {1, 2} := by decide
  rw [hIco, prod_pair (by norm_num)] at hf20
  simp only [Nat.cast_one, Nat.cast_ofNat] at hf20
  have hm4 : (4 : ℝ) ≤ m := by exact_mod_cast hm
  have h3m_nn : 0 ≤ 1 - 3 / (m : ℝ) := by
    have : 3 / (m : ℝ) ≤ 1 := (div_le_one hm_pos).mpr (by linarith); linarith
  have h3_le_q : (1 - 3 / (m : ℝ)) ^ (m - 3) ≤ (1 - q / (m : ℝ)) ^ (m - 3) :=
    pow_le_pow_left₀ h3m_nn (sub_le_sub_left (div_le_div_of_nonneg_right hq_hi hm_pos.le) 1) _
  have h12_le : 1 - 2 / (m : ℝ) ≤ 1 := by
    have : 0 ≤ 2 / (m : ℝ) := by positivity
    linarith
  have h11_nn : 0 ≤ 1 - 1 / (m : ℝ) := by
    have : 1 / (m : ℝ) ≤ 1 := (div_le_one hm_pos).mpr (by linarith); linarith
  have h1q_ge : (1 / 4 : ℝ) ≤ 1 - q / (m : ℝ) := by
    have : q / (m : ℝ) ≤ 3 / 4 := by rw [div_le_div_iff₀ hm_pos (by norm_num)]; linarith
    linarith
  have hprod_ge : Real.exp (-3 : ℝ) ≤ (1 - 1 / (m : ℝ)) * (1 - q / (m : ℝ)) ^ (m - 3) := by
    have hpow_nn : 0 ≤ (1 - 3 / (m : ℝ)) ^ (m - 3) := pow_nonneg h3m_nn _
    have hstep1 : (1 - 1 / (m : ℝ)) * (1 - 2 / (m : ℝ)) ≤ 1 - 1 / (m : ℝ) := by nlinarith
    have hstep2 : (1 - 1 / (m : ℝ)) * (1 - 2 / (m : ℝ)) * (1 - 3 / (m : ℝ)) ^ (m - 3) ≤
        (1 - 1 / (m : ℝ)) * (1 - q / (m : ℝ)) ^ (m - 3) :=
      mul_le_mul hstep1 h3_le_q hpow_nn h11_nn
    linarith
  have hq2 : (199 / 100 : ℝ) ^ 2 / 2 ≤ q ^ 2 / 2 := by nlinarith
  have he3 := exp_neg_3_ge
  have hrew : q ^ 2 / 2 * (1 - 1 / (m : ℝ)) * ((1 - q / (m : ℝ)) * (1 - q / (m : ℝ)) ^ (m - 3)) =
      (q ^ 2 / 2 * (1 - q / (m : ℝ))) * ((1 - 1 / (m : ℝ)) * (1 - q / (m : ℝ)) ^ (m - 3)) := by ring
  rw [hrew]
  have hfirst : (199 / 100 : ℝ) ^ 2 / 8 ≤ q ^ 2 / 2 * (1 - q / (m : ℝ)) := by nlinarith
  nlinarith

/-- Helper: for `m ≥ 3` and `q ∈ [1.99, 3]`, `(q - 1) * (1 - (q - 1)/m)^(m - 1) ≥ 0.02`. -/
private lemma binom_eq_one_large_m_ge {q : ℝ} {m : ℕ}
    (hq_lo : 199 / 100 ≤ q) (hq_hi : q ≤ 3) (hm : 3 ≤ m) :
    (2 / 100 : ℝ) ≤ (q - 1) * (1 - (q - 1) / (m : ℝ)) ^ (m - 1) := by
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hm3r : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have hf20 := fact_2_20 (k := 2) (t := m) (p := 2) (by omega) (by omega) (by norm_num) (by norm_num)
  have hIco : Finset.Ico 1 2 = {1} := by decide
  rw [hIco, prod_singleton] at hf20; simp only [Nat.cast_one] at hf20
  have hpow_split : (1 - (q - 1) / (m : ℝ)) ^ (m - 1) =
      (1 - (q - 1) / (m : ℝ)) * (1 - (q - 1) / (m : ℝ)) ^ (m - 2) := by
    have : m - 1 = (m - 2) + 1 := by omega
    conv_lhs => rw [this, pow_succ']
  rw [hpow_split]
  have h2m_nn : 0 ≤ 1 - 2 / (m : ℝ) := by
    have : 2 / (m : ℝ) ≤ 1 := (div_le_one hm_pos).mpr (by linarith); linarith
  have h2_le : (1 - 2 / (m : ℝ)) ^ (m - 2) ≤ (1 - (q - 1) / (m : ℝ)) ^ (m - 2) :=
    pow_le_pow_left₀ h2m_nn
      (sub_le_sub_left (div_le_div_of_nonneg_right (show q - 1 ≤ 2 by linarith) hm_pos.le) 1) (m - 2)
  have h1m_le : 1 - 1 / (m : ℝ) ≤ 1 := by
    have : 0 ≤ 1 / (m : ℝ) := by positivity
    linarith
  have hge_e2 : Real.exp (-2 : ℝ) ≤ (1 - (q - 1) / (m : ℝ)) ^ (m - 2) := by
    nlinarith [pow_nonneg h2m_nn (m - 2)]
  have h1_ge : (1 / 3 : ℝ) ≤ 1 - (q - 1) / (m : ℝ) := by
    have : (q - 1) / (m : ℝ) ≤ 2 / 3 := by rw [div_le_div_iff₀ hm_pos (by norm_num)]; linarith
    linarith
  have hmid : (1 / 3 : ℝ) * (1353 / 10000 : ℝ) ≤
      (1 - (q - 1) / (m : ℝ)) * (1 - (q - 1) / (m : ℝ)) ^ (m - 2) := by
    nlinarith [exp_neg_2_ge]
  nlinarith

/-- Hoeffding lower bound on `P[BS(q) = 2]`: for `X ~ BS(q)` with `1.99 ≤ q ≤ 3 - δ` and
`0 < δ ≤ 0.01`, `δ * (1 - 2 δ / 3) ≤ X 2`. (Used in Lemma 5.22.) -/
theorem bs_prob_eq_two_of_mean_mem {X : ℕ → ℝ} {q δ : ℝ}
    (hX : IsBernoulliSum X q) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 100)
    (hq_lo : 199 / 100 ≤ q) (hq_hi : q ≤ 3 - δ) :
    δ * (1 - 2 * δ / 3) ≤ X 2 := by
  rcases hX with ⟨n, hn, p, hp, hsum, rfl⟩
  let g : ℕ → ℝ := fun k => if k = 2 then 1 else 0
  have hg_eq : ∀ p' : Fin n → ℝ,
      ∑ k ∈ range (n + 1), bernoulliSumLaw p' k * g k = bernoulliSumLaw p' 2 := by
    intro p'
    by_cases hn2 : 2 ≤ n
    · rw [sum_eq_single 2]
      · simp [g]
      · intro k _ hk; simp [g, hk]
      · intro h2; exact absurd (mem_range.mpr (by omega)) h2
    · rw [bernoulliSumLaw_eq_zero_of_gt p' (by omega)]
      refine sum_eq_zero fun k hk => ?_
      have hk2 : k ≠ 2 := by rw [mem_range] at hk; omega
      simp [g, hk2]
  have hqn : q ≤ (n : ℝ) := by
    rw [← hsum]
    calc ∑ i : Fin n, p i ≤ ∑ _ : Fin n, (1 : ℝ) := sum_le_sum fun i _ => (hp i).2
      _ = (n : ℝ) := by simp
  obtain ⟨p', x, hx0, hx1, hvals, hp'sum, hmin⟩ :=
    (theorem_2_15 n q (by linarith) hqn g).1
  have hle : bernoulliSumLaw p' 2 ≤ bernoulliSumLaw p 2 := by
    rw [← hg_eq p', ← hg_eq p]; exact hmin p hp hsum
  refine le_trans ?_ hle
  obtain ⟨ℓ, m, hsum_eq, hlaw⟩ := three_val_shifted_binom hx0 hx1 hp'sum hvals
  rw [hlaw 2]
  have hℓ_lt : ℓ < 3 := by
    by_contra hge
    have h3 : (3 : ℝ) ≤ ℓ := by exact_mod_cast (show 3 ≤ ℓ by omega)
    nlinarith [mul_nonneg (Nat.cast_nonneg m) hx0.le]
  have hℓ_cases : ℓ = 0 ∨ ℓ = 1 ∨ ℓ = 2 := by omega
  rcases hℓ_cases with rfl | rfl | rfl
  · have hmx : (m : ℝ) * x = q := by simpa using hsum_eq
    have hm2 : 2 ≤ m := by
      by_contra hlt
      have hm1 : (m : ℝ) ≤ 1 := by exact_mod_cast (show m ≤ 1 by omega)
      nlinarith
    simp only [Nat.zero_le, Nat.sub_zero, hm2, and_self, ↓reduceIte]
    have hx_eq : x = q / (m : ℝ) := by
      have hmpos : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp [hmpos]; linarith
    by_cases hm2eq : m = 2
    · subst hm2eq; rw [hx_eq]; norm_num; nlinarith
    · by_cases hm3eq : m = 3
      · subst hm3eq; rw [hx_eq]; norm_num
        have hf_min : δ * (3 - δ) ^ 2 ≤ q ^ 2 * (3 - q) := by
          by_cases hq2 : q ≤ 2
          · nlinarith
          · set t := (3 - δ) - q
            have ht0 : 0 ≤ t := by linarith
            have ht1 : t ≤ 1 := by linarith
            have hq_eq : q = 3 - δ - t := by linarith
            rw [hq_eq]
            have hexp : (3 - δ - t) ^ 2 * (3 - (3 - δ - t)) - δ * (3 - δ) ^ 2 =
                t * ((9 - 12 * δ - 6 * t) + 3 * δ ^ 2 + 3 * δ * t + t ^ 2) := by ring
            nlinarith [sq_nonneg δ, sq_nonneg t]
        have h9 : 9 * (δ * (1 - 2 * δ / 3)) ≤ δ * (3 - δ) ^ 2 := by nlinarith [sq_nonneg δ]
        nlinarith
      · rw [hx_eq]
        have hbig := binom_eq_two_large_m_ge (m := m) hq_lo (by linarith) (by omega)
        nlinarith
  · have hmx : (m : ℝ) * x = q - 1 := by simp at hsum_eq; linarith
    have hm1 : 1 ≤ m := by
      by_contra hlt
      have hm0 : m = 0 := by omega
      rw [hm0] at hmx; simp at hmx; linarith
    simp only [show 1 ≤ 2 by omega, show 2 - 1 = 1 by omega, hm1, and_self, ↓reduceIte,
      Nat.choose_one_right, pow_one]
    have hx_eq : x = (q - 1) / (m : ℝ) := by
      have hmpos : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp [hmpos]; linarith
    by_cases hm1eq : m = 1
    · subst hm1eq; simp only [Nat.cast_one, one_mul, Nat.sub_self, pow_zero, mul_one]
      have hx1' : x = q - 1 := by simpa using hmx
      nlinarith
    · by_cases hm2eq : m = 2
      · subst hm2eq; rw [hx_eq]; norm_num
        have : (q - 1) * (3 - q) - (2 - δ) * δ = (3 - δ - q) * (q - 1 - δ) := by ring
        nlinarith
      · rw [hmx, hx_eq]
        have hbig := binom_eq_one_large_m_ge (m := m) hq_lo (by linarith) (by omega)
        nlinarith
  · have hmx : (m : ℝ) * x = q - 2 := by simp at hsum_eq; linarith
    simp only [le_refl, Nat.sub_self, Nat.zero_le, and_self, ↓reduceIte,
      Nat.choose_zero_right, Nat.cast_one, pow_zero, one_mul, Nat.sub_zero]
    have hbern : 1 - (m : ℝ) * x ≤ (1 - x) ^ m := by
      have h := one_add_mul_le_pow (a := -x) (by linarith) m
      simpa [sub_eq_add_neg, mul_neg] using h
    nlinarith

/-- Markov upper bound `1 - q / 3 ≤ P[X ≤ 2]` for `X ~ BS(q)`. -/
private lemma bs_markov_le_two {X : ℕ → ℝ} {q : ℝ} (hX : IsBernoulliSum X q) :
    1 - q / 3 ≤ lawProb X (· ≤ 2) := by
  classical
  have hmarkov : 3 * lawProb X (3 ≤ ·) ≤ q := by
    have hmean := isBernoulliSum_mean hX
    unfold lawProb
    rw [← tsum_mul_left, ← hmean]
    have hsumm_rhs : Summable fun k : ℕ => (k : ℝ) * X k := by
      rcases hX with ⟨n, _, p, _, _, rfl⟩
      refine summable_of_ne_finset_zero (s := range (n + 1)) fun k hk => ?_
      rw [mem_range, not_lt] at hk; rw [bernoulliSumLaw_eq_zero_of_gt p hk, mul_zero]
    refine Summable.tsum_le_tsum (fun k => by
      split_ifs with h3
      · have h3r : (3 : ℝ) ≤ k := by exact_mod_cast h3
        nlinarith [isBernoulliSum_nonneg hX k]
      · rw [mul_zero]; exact mul_nonneg (Nat.cast_nonneg k) (isBernoulliSum_nonneg hX k)) ?_ hsumm_rhs
    rcases hX with ⟨n, _, p, _, _, rfl⟩
    refine summable_of_ne_finset_zero (s := range (n + 1)) fun k hk => ?_
    rw [mem_range, not_lt] at hk; simp [bernoulliSumLaw_eq_zero_of_gt p hk]
  have hcomp := isBernoulliSum_lawProb_add_compl hX (· ≤ 2)
  have hnot : lawProb X (fun k => ¬ k ≤ 2) = lawProb X (3 ≤ ·) := by
    unfold lawProb
    congr 1; funext k
    split_ifs <;> first | rfl | omega
  linarith

/-- Hoeffding lower bound on `P[BS(q) ≤ 2]`: for `X ~ BS(q)` with `q ≤ 3 - δ` and
`0 < δ ≤ 0.01`, `δ * (1 - δ / 3) ≤ P[X ≤ 2]`. Used in Lemma 5.22 (see `corrections/paper.md`,
"Lemma 5.22, the bound from Markov's inequality"). -/
theorem bs_prob_le_two_of_mean_le {X : ℕ → ℝ} {q δ : ℝ}
    (hX : IsBernoulliSum X q) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 100) (hq_hi : q ≤ 3 - δ) :
    δ * (1 - δ / 3) ≤ lawProb X (· ≤ 2) := by
  by_cases hq295 : q ≤ 295 / 100
  · nlinarith [bs_markov_le_two hX]
  · have hq_lo : 199 / 100 ≤ q := by linarith
    rcases hX with ⟨n, hn, p, hp, hsum, rfl⟩
    let g : ℕ → ℝ := fun k => if k ≤ 2 then 1 else 0
    have hg_eq : ∀ p' : Fin n → ℝ,
        ∑ k ∈ range (n + 1), bernoulliSumLaw p' k * g k = lawProb (bernoulliSumLaw p') (· ≤ 2) := by
      intro p'
      rw [lawProb_bernoulliSumLaw_eq_sum]
      refine sum_congr rfl fun k _ => by dsimp only [g]; split_ifs <;> ring
    have hqn : q ≤ (n : ℝ) := by
      rw [← hsum]
      calc ∑ i : Fin n, p i ≤ ∑ _ : Fin n, (1 : ℝ) := sum_le_sum fun i _ => (hp i).2
        _ = (n : ℝ) := by simp
    obtain ⟨p', x, hx0, hx1, hvals, hp'sum, hmin⟩ :=
      (theorem_2_15 n q (by linarith) hqn g).1
    have hp' : ∀ i, 0 ≤ p' i ∧ p' i ≤ 1 := fun i => by
      rcases hvals i with h | h | h <;> constructor <;> linarith
    have hle : lawProb (bernoulliSumLaw p') (· ≤ 2) ≤ lawProb (bernoulliSumLaw p) (· ≤ 2) := by
      rw [← hg_eq p', ← hg_eq p]; exact hmin p hp hsum
    refine le_trans ?_ hle
    obtain ⟨ℓ, m, hsum_eq, hlaw⟩ := three_val_shifted_binom hx0 hx1 hp'sum hvals
    have hle2_eq : lawProb (bernoulliSumLaw p') (· ≤ 2) =
        bernoulliSumLaw p' 0 + bernoulliSumLaw p' 1 + bernoulliSumLaw p' 2 := by
      classical
      unfold lawProb
      rw [tsum_eq_sum (s := {0, 1, 2})]
      · rw [sum_insert (by decide), sum_pair (by decide)]; simp; ring
      · intro k hk
        simp only [mem_insert, mem_singleton, not_or] at hk
        have : ¬ k ≤ 2 := by omega
        simp [this]
    have hℓ_lt : ℓ < 3 := by
      by_contra hge
      have h3 : (3 : ℝ) ≤ ℓ := by exact_mod_cast (show 3 ≤ ℓ by omega)
      nlinarith [mul_nonneg (Nat.cast_nonneg m) hx0.le]
    have hℓ_cases : ℓ = 0 ∨ ℓ = 1 ∨ ℓ = 2 := by omega
    rcases hℓ_cases with rfl | rfl | rfl
    · have hmx : (m : ℝ) * x = q := by simpa using hsum_eq
      have hm3 : 3 ≤ m := by
        by_contra hlt
        have hm2 : (m : ℝ) ≤ 2 := by exact_mod_cast (show m ≤ 2 by omega)
        nlinarith
      have hx_eq : x = q / (m : ℝ) := by
        have hmpos : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        field_simp [hmpos]; linarith
      by_cases hm3eq : m = 3
      · rw [hle2_eq, hlaw 0, hlaw 1, hlaw 2]
        subst hm3eq
        simp only [Nat.zero_le, Nat.sub_zero, show (0 : ℕ) ≤ 3 by omega,
          show (1 : ℕ) ≤ 3 by omega, show (2 : ℕ) ≤ 3 by omega, and_self, ↓reduceIte]
        rw [hx_eq]; norm_num
        have hsum_id : (1 - q / 3) ^ 3 + 3 * (q / 3) * (1 - q / 3) ^ 2 +
            3 * (q / 3) ^ 2 * (1 - q / 3) = 1 - (q / 3) ^ 3 := by ring
        have hq3 : (q / 3) ^ 3 ≤ (1 - δ / 3) ^ 3 :=
          pow_le_pow_left₀ (by linarith) (by linarith) 3
        nlinarith [pow_nonneg hδ0.le 3]
      · have hnn0 := isBernoulliSum_nonneg ⟨n, hn, p', hp', hp'sum, rfl⟩ 0
        have hnn1 := isBernoulliSum_nonneg ⟨n, hn, p', hp', hp'sum, rfl⟩ 1
        have h2 : (2 / 100 : ℝ) ≤ bernoulliSumLaw p' 2 := by
          rw [hlaw 2]
          simp only [Nat.zero_le, Nat.sub_zero, show (2 : ℕ) ≤ m by omega, and_self, ↓reduceIte, hx_eq]
          exact binom_eq_two_large_m_ge (m := m) hq_lo (by linarith) (by omega)
        rw [hle2_eq]; nlinarith
    · have hmx : (m : ℝ) * x = q - 1 := by simp at hsum_eq; linarith
      have hm2 : 2 ≤ m := by
        by_contra hlt
        have hm1 : (m : ℝ) ≤ 1 := by exact_mod_cast (show m ≤ 1 by omega)
        nlinarith
      have hx_eq : x = (q - 1) / (m : ℝ) := by
        have hmpos : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        field_simp [hmpos]; linarith
      rw [hle2_eq, hlaw 0, hlaw 1, hlaw 2]
      simp only [show ¬ (1 : ℕ) ≤ 0 by omega, false_and, ↓reduceIte, zero_add,
        le_refl, Nat.sub_self, Nat.zero_le, show (1 : ℕ) ≤ 2 by omega,
        show 2 - 1 = 1 by omega, show (1 : ℕ) ≤ m by omega, and_self,
        Nat.choose_zero_right, Nat.choose_one_right, Nat.cast_one, pow_zero, pow_one, one_mul,
        Nat.sub_zero]
      by_cases hm2eq : m = 2
      · subst hm2eq; rw [hx_eq]; norm_num
        have : (1 - (q - 1) / 2) ^ 2 + 2 * ((q - 1) / 2) * (1 - (q - 1) / 2) =
            1 - ((q - 1) / 2) ^ 2 := by ring
        nlinarith [sq_nonneg δ]
      · have h1nn : 0 ≤ (1 - x) ^ m := pow_nonneg (by linarith) m
        have hterm2 : (2 / 100 : ℝ) ≤ (m : ℝ) * x * (1 - x) ^ (m - 1) := by
          rw [hmx, hx_eq]; exact binom_eq_one_large_m_ge (m := m) hq_lo (by linarith) (by omega)
        nlinarith
    · have hmx : (m : ℝ) * x = q - 2 := by simp at hsum_eq; linarith
      rw [hle2_eq, hlaw 0, hlaw 1, hlaw 2]
      simp only [show ¬ (2 : ℕ) ≤ 0 by omega, show ¬ (2 : ℕ) ≤ 1 by omega, false_and,
        ↓reduceIte, zero_add, le_refl, Nat.sub_self, Nat.zero_le, and_self,
        Nat.choose_zero_right, Nat.cast_one, pow_zero, one_mul, Nat.sub_zero]
      have hbern : 1 - (m : ℝ) * x ≤ (1 - x) ^ m := by
        have h := one_add_mul_le_pow (a := -x) (by linarith) m
        simpa [sub_eq_add_neg, mul_neg] using h
      nlinarith

end MetricTSP.TwoOneOne

end -- public section
