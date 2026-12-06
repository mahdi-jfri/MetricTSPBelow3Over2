module

public import MetricTSP.Basic.BernoulliSum
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Poisson probabilities, Poisson limit, and Fact 2.20

This file defines the Poisson probabilities of Section 2.5 (`preliminaries.tex:488`) and proves
the analytic inequalities used in Lemmas 2.21 and 2.22:

* `poi p k`, `poiLe p k`, `poiGe p k`: `Poi(p, k) = e^{-p} p^k / k!`, `Poi(p, ≤ k)`, and
  `Poi(p, ≥ k)`, together with their sum, continuity, and `lawProb` identities.
* `tendsto_binomial_pmf_poi`: Poisson limit of the binomial PMF as `m → ∞`.
* `fact_2_20` (`fact:1-pm^m`, `preliminaries.tex:458–486`): for integers `1 ≤ k < t` and
  `k - 1 ≤ p ≤ k`, `∏_{i=1}^{k-1} (1 - i/t) * (1 - p/t)^{t-k} ≥ e^{-p}`.
* `prod_one_sub_div_mul_rpow_ge_exp`: the companion bound
  `∏_{i=1}^{k-1} (1 - i/t) * (1 - p/t)^{t-p} ≥ e^{-p}` for `k ≤ p < t`, used to repair the
  `k < p < k + 1` case in the proof of Lemma 2.21.
* `pow_le_exp_mul_factorial`: `m^m ≤ e^{m-1} m!` for `m ≥ 1`, used for the `n = k` boundary case
  in Lemma 2.21.
-/

namespace MetricTSP

open Finset Filter Topology

@[expose] public section

/-- `Poi(p, k) = e^{-p} p^k / k!`, the probability that a Poisson random variable with rate `p`
equals `k` (Section 2.5, before Lemma 2.21). -/
noncomputable def poi (p : ℝ) (k : ℕ) : ℝ :=
  Real.exp (-p) * p ^ k / (k.factorial : ℝ)

/-- `Poi(p, ≤ k) = ∑_{i=0}^k Poi(p, i)`, the probability that a Poisson random variable with rate
`p` is at most `k` (Section 2.5). -/
noncomputable def poiLe (p : ℝ) (k : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (k + 1), poi p i

/-- `Poi(p, ≥ k)`, the probability that a Poisson random variable with rate `p` is at least `k`
(Section 2.5): `1` for `k = 0`, and `1 - Poi(p, ≤ k - 1)` for `k ≥ 1`. -/
noncomputable def poiGe (p : ℝ) (k : ℕ) : ℝ :=
  match k with
  | 0 => 1
  | k + 1 => 1 - poiLe p k

end

public section

theorem poi_nonneg {p : ℝ} (hp : 0 ≤ p) (k : ℕ) : 0 ≤ poi p k := by
  unfold poi
  positivity

@[simp]
theorem poi_zero_zero : poi 0 0 = 1 := by
  simp [poi]

@[simp]
theorem poi_zero_succ (k : ℕ) : poi 0 (k + 1) = 0 := by
  simp [poi]

@[simp]
theorem poiGe_zero (p : ℝ) : poiGe p 0 = 1 := rfl

@[simp]
theorem poiGe_succ (p : ℝ) (k : ℕ) : poiGe p (k + 1) = 1 - poiLe p k := rfl

theorem poiLe_add_poiGe_succ (p : ℝ) (k : ℕ) : poiLe p k + poiGe p (k + 1) = 1 := by
  simp [poiGe]

theorem poi_continuous (k : ℕ) : Continuous (fun p : ℝ => poi p k) := by
  unfold poi
  fun_prop

theorem poiLe_continuous (k : ℕ) : Continuous (fun p : ℝ => poiLe p k) := by
  induction k with
  | zero =>
    have : (fun p : ℝ => poiLe p 0) = fun p => poi p 0 := by
      ext p; simp [poiLe]
    rw [this]
    exact poi_continuous 0
  | succ k ih =>
    have : (fun p : ℝ => poiLe p (k + 1)) = fun p => poiLe p k + poi p (k + 1) := by
      ext p; simp [poiLe, Finset.sum_range_succ]
    rw [this]
    exact ih.add (poi_continuous (k + 1))

theorem poiGe_continuous (k : ℕ) : Continuous (fun p : ℝ => poiGe p k) := by
  cases k with
  | zero => exact continuous_const
  | succ k => exact continuous_const.sub (poiLe_continuous k)

theorem hasSum_poi (p : ℝ) : HasSum (poi p) 1 := by
  have hexp : HasSum (fun k : ℕ => p ^ k / (k.factorial : ℝ)) (Real.exp p) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp p
  have hmul : HasSum (fun k : ℕ => Real.exp (-p) * (p ^ k / (k.factorial : ℝ)))
      (Real.exp (-p) * Real.exp p) := hexp.mul_left (Real.exp (-p))
  have h1 : Real.exp (-p) * Real.exp p = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  rw [h1] at hmul
  convert hmul using 1
  ext k
  unfold poi
  ring

theorem tsum_poi (p : ℝ) : ∑' k, poi p k = 1 :=
  (hasSum_poi p).tsum_eq

theorem poiLe_eq_lawProb (p : ℝ) (k : ℕ) : poiLe p k = lawProb (poi p) (· ≤ k) := by
  unfold poiLe lawProb
  rw [tsum_eq_sum (s := Finset.range (k + 1))]
  · refine Finset.sum_congr rfl fun i hi => ?_
    have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    simp only [hik, ↓reduceIte]
  · intro i hi
    have hnot : ¬ i ≤ k := by
      rw [Finset.mem_range] at hi; omega
    simp only [hnot, ↓reduceIte]

theorem poiGe_eq_lawProb (p : ℝ) (k : ℕ) : poiGe p k = lawProb (poi p) (k ≤ ·) := by
  have hsum : Summable (poi p) := (hasSum_poi p).summable
  cases k with
  | zero =>
    simp only [poiGe_zero, lawProb, Nat.zero_le, ↓reduceIte]
    exact (tsum_poi p).symm
  | succ k =>
    have hle_summable : Summable (fun i : ℕ => if i ≤ k then poi p i else 0) := by
      refine summable_of_ne_finset_zero (s := Finset.range (k + 1)) fun i hi => ?_
      have hnot : ¬ i ≤ k := by rw [Finset.mem_range] at hi; omega
      simp [hnot]
    have hge_eq : (fun i : ℕ => if k + 1 ≤ i then poi p i else 0) =
        fun i => poi p i - (if i ≤ k then poi p i else 0) := by
      ext i
      by_cases h : i ≤ k
      · have hnot : ¬ k + 1 ≤ i := by omega
        simp [h, hnot]
      · have hge : k + 1 ≤ i := by omega
        simp [h, hge]
    have hge_summable : Summable (fun i : ℕ => if k + 1 ≤ i then poi p i else 0) := by
      rw [hge_eq]
      exact hsum.sub hle_summable
    have hadd : (∑' i, if i ≤ k then poi p i else 0) +
        (∑' i, if k + 1 ≤ i then poi p i else 0) = ∑' i, poi p i := by
      rw [← hle_summable.tsum_add hge_summable]
      congr 1
      ext i
      rw [congr_fun hge_eq i]; ring
    rw [tsum_poi] at hadd
    have hle : poiLe p k = ∑' i, if i ≤ k then poi p i else 0 := by
      rw [poiLe_eq_lawProb]
      unfold lawProb
      congr 1; ext i; by_cases h : i ≤ k <;> simp [h]
    have hge_law : lawProb (poi p) (k + 1 ≤ ·) = ∑' i, if k + 1 ≤ i then poi p i else 0 := by
      unfold lawProb
      congr 1; ext i; by_cases h : k + 1 ≤ i <;> simp [h]
    rw [poiGe_succ, hge_law]
    linarith

/-! ### Elementary calculus helpers -/

private lemma log_one_add_ge_sub_sq_div_two {u : ℝ} (hu : 0 ≤ u) :
    u - u ^ 2 / 2 ≤ Real.log (1 + u) := by
  let h : ℝ → ℝ := fun x => Real.log (1 + x) - (x - x ^ 2 / 2)
  have hderiv : ∀ x ∈ Set.Ici (0 : ℝ), HasDerivAt h (x ^ 2 / (1 + x)) x := by
    intro x hx
    have hx1 : 0 < 1 + x := by linarith [Set.mem_Ici.mp hx]
    have h1 : HasDerivAt (fun t : ℝ => Real.log (1 + t)) (1 / (1 + x)) x := by
      simpa using ((hasDerivAt_id x).const_add (1 : ℝ)).log (ne_of_gt hx1)
    have h2 : HasDerivAt (fun t : ℝ => t - t ^ 2 / 2) (1 - x) x := by
      have hsq : HasDerivAt (fun t : ℝ => t ^ 2 / 2) (2 * x / 2) x := by
        simpa using ((hasDerivAt_pow 2 x).div_const (2 : ℝ))
      have hsub := (hasDerivAt_id x).sub hsq
      convert hsub using 1
      · ext t; rfl
      · ring
    convert h1.sub h2 using 1
    field_simp [ne_of_gt hx1]
    ring
  have hmono : MonotoneOn h (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact fun x hx => (hderiv x hx).continuousAt.continuousWithinAt
    · intro x hx
      exact (hderiv x (interior_subset hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      have hx' : 0 ≤ x := interior_subset hx
      rw [(hderiv x hx').deriv]
      positivity
  have h0 : h 0 ≤ h u := hmono (show (0 : ℝ) ∈ Set.Ici (0 : ℝ) from le_rfl) hu hu
  simp only [h, add_zero, Real.log_one, sq, mul_zero, zero_div, sub_zero] at h0
  linarith

private lemma sum_div_mul_sub_le {t : ℝ} {m : ℕ} (hmt : (m : ℝ) < t) :
    ∑ i ∈ Finset.Ico 1 m, (i : ℝ) / (t * (t - i)) ≤
      -(m : ℝ) / t - Real.log (1 - (m : ℝ) / t) := by
  have ht_pos : 0 < t := lt_of_le_of_lt (Nat.cast_nonneg m) hmt
  let F : ℝ → ℝ := fun u => -u / t - Real.log (1 - u / t)
  have hF_deriv : ∀ u < t, HasDerivAt F (u / (t * (t - u))) u := by
    intro u hu
    have hsub : 0 < 1 - u / t := by
      rw [sub_pos, div_lt_one ht_pos]; exact hu
    have h1 : HasDerivAt (fun x : ℝ => -x / t) (-1 / t) u := by
      simpa using ((hasDerivAt_id u).neg.div_const t)
    have h2 : HasDerivAt (fun x : ℝ => 1 - x / t) (-1 / t) u := by
      have h := (hasDerivAt_const u (1 : ℝ)).sub ((hasDerivAt_id u).div_const t)
      convert h using 1
      · ext x; rfl
      · ring
    have h3 : HasDerivAt (fun x : ℝ => Real.log (1 - x / t)) ((-1 / t) / (1 - u / t)) u :=
      h2.log (ne_of_gt hsub)
    convert h1.sub h3 using 1
    have htu : t - u ≠ 0 := ne_of_gt (sub_pos.mpr hu)
    field_simp [ne_of_gt ht_pos, htu]
    ring
  have hstep : ∀ i : ℕ, i < m →
      (i : ℝ) / (t * (t - i)) ≤ F ((i + 1 : ℕ) : ℝ) - F (i : ℝ) := by
    intro i hi
    have hi1 : ((i + 1 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast hi
    have hcont : ContinuousOn F (Set.Icc (i : ℝ) ((i + 1 : ℕ) : ℝ)) := by
      intro x hx
      have hxt : x < t := lt_of_le_of_lt hx.2 (lt_of_le_of_lt hi1 hmt)
      exact (hF_deriv x hxt).continuousAt.continuousWithinAt
    have hdiff : DifferentiableOn ℝ F (Set.Ioo (i : ℝ) ((i + 1 : ℕ) : ℝ)) := by
      intro x hx
      have hxt : x < t := lt_of_le_of_lt (le_of_lt hx.2) (lt_of_le_of_lt hi1 hmt)
      exact (hF_deriv x hxt).differentiableAt.differentiableWithinAt
    have hlt_step : (i : ℝ) < ((i + 1 : ℕ) : ℝ) := by push_cast; linarith
    obtain ⟨c, hc_mem, hc_eq⟩ := exists_deriv_eq_slope F hlt_step hcont hdiff
    have hct : c < t := lt_of_lt_of_le hc_mem.2 (le_trans hi1 (le_of_lt hmt))
    have hc_deriv : deriv F c = c / (t * (t - c)) := (hF_deriv c hct).deriv
    rw [hc_deriv] at hc_eq
    have hdiff_one : ((i + 1 : ℕ) : ℝ) - (i : ℝ) = 1 := by push_cast; ring
    rw [hdiff_one, div_one] at hc_eq
    rw [← hc_eq]
    have hti : 0 < t - (i : ℝ) := sub_pos.mpr (lt_trans (by exact_mod_cast hi) hmt)
    have htc : 0 < t - c := sub_pos.mpr hct
    rw [div_le_div_iff₀ (mul_pos ht_pos hti) (mul_pos ht_pos htc)]
    have hdiff_alg : c * (t * (t - (i : ℝ))) - (i : ℝ) * (t * (t - c)) = (c - (i : ℝ)) * t ^ 2 := by
      ring
    have hpos_prod : 0 ≤ (c - (i : ℝ)) * t ^ 2 :=
      mul_nonneg (sub_nonneg.mpr (le_of_lt hc_mem.1)) (sq_nonneg t)
    linarith
  have hsum_range : ∑ i ∈ Finset.range m, (i : ℝ) / (t * (t - i)) ≤ F (m : ℝ) - F 0 := by
    calc
      ∑ i ∈ Finset.range m, (i : ℝ) / (t * (t - i))
          ≤ ∑ i ∈ Finset.range m, (F ((i + 1 : ℕ) : ℝ) - F (i : ℝ)) :=
            Finset.sum_le_sum fun i hi => hstep i (Finset.mem_range.mp hi)
      _ = F (m : ℝ) - F 0 := by
            simpa using Finset.sum_range_sub (fun i : ℕ => F (i : ℝ)) m
  have hF0 : F 0 = 0 := by simp [F]
  rw [hF0, sub_zero] at hsum_range
  have hico_eq : ∑ i ∈ Finset.Ico 1 m, (i : ℝ) / (t * (t - i)) =
      ∑ i ∈ Finset.range m, (i : ℝ) / (t * (t - i)) := by
    cases m with
    | zero => simp
    | succ r =>
      rw [Finset.sum_range_succ']
      simp only [Nat.cast_zero, zero_div, add_zero]
      refine Finset.sum_nbij' (fun i => i - 1) (fun j => j + 1) ?_ ?_ ?_ ?_ ?_
      · intro i hi; rw [Finset.mem_Ico] at hi; rw [Finset.mem_range]; omega
      · intro j hj; rw [Finset.mem_range] at hj; rw [Finset.mem_Ico]; omega
      · intro i hi; rw [Finset.mem_Ico] at hi; omega
      · intro j _; omega
      · intro i hi
        rw [Finset.mem_Ico] at hi
        have : i - 1 + 1 = i := by omega
        rw [this]
  rw [hico_eq]
  exact hsum_range

private lemma tendsto_mul_log_one_sub_div (p : ℝ) :
    Tendsto (fun x : ℝ => x * Real.log (1 - p / x)) atTop (nhds (-p)) := by
  by_cases hp : p = 0
  · subst hp
    simp
  · have hderiv : HasDerivAt (fun u : ℝ => Real.log (1 + u)) 1 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_add (1 : ℝ)).log (by norm_num)
    have hslope : Tendsto (fun u : ℝ => Real.log (1 + u) / u) (𝓝[≠] 0) (nhds 1) := by
      have h := hderiv.tendsto_slope_zero
      simpa [smul_eq_mul, inv_mul_eq_div] using h
    have hcomp : Tendsto (fun x : ℝ => -p / x) atTop (𝓝[≠] 0) := by
      rw [tendsto_nhdsWithin_iff]
      constructor
      · simpa using (tendsto_const_nhds (x := -p)).div_atTop tendsto_id
      · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
        exact div_ne_zero (neg_ne_zero.mpr hp) (ne_of_gt hx)
    have hlim : Tendsto (fun x : ℝ => (-p) * (Real.log (1 + (-p / x)) / (-p / x)))
        atTop (nhds (-p * 1)) :=
      (hslope.comp hcomp).const_mul (-p)
    rw [mul_one] at hlim
    refine hlim.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    have hpx : -p / x ≠ 0 := div_ne_zero (neg_ne_zero.mpr hp) (ne_of_gt hx)
    have h1 : 1 + -p / x = 1 - p / x := by ring
    rw [h1]
    field_simp [ne_of_gt hx, hp]

private lemma tendsto_finset_prod_nat {α : Type*} {s : Finset α} {f : α → ℕ → ℝ} {a : α → ℝ}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (nhds (a i))) :
    Tendsto (fun m => ∏ i ∈ s, f i m) atTop (nhds (∏ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).mul
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

/-- Poisson limit of the binomial PMF: for fixed `μ : ℝ` and `k : ℕ`,
`C(m, k) * (μ / m)^k * (1 - μ / m)^(m - k) → Poi(μ, k)` as `m → ∞`. -/
theorem tendsto_binomial_pmf_poi (μ : ℝ) (k : ℕ) :
    Tendsto
      (fun m : ℕ => ((m.choose k : ℝ) * (μ / m) ^ k * (1 - μ / m) ^ (m - k)))
      atTop (nhds (poi μ k)) := by
  have hprod_lim :
      Tendsto (fun m : ℕ => ∏ i ∈ Finset.range k, (1 - (i : ℝ) / (m : ℝ)))
        atTop (nhds (∏ _i ∈ Finset.range k, (1 : ℝ))) := by
    refine tendsto_finset_prod_nat fun i _ => ?_
    have h0 : Tendsto (fun m : ℕ => (i : ℝ) / (m : ℝ)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h0
  rw [Finset.prod_const_one] at hprod_lim
  have hexp_lim :
      Tendsto (fun m : ℕ => (1 - μ / (m : ℝ)) ^ m) atTop (nhds (Real.exp (-μ))) := by
    have hlog : Tendsto (fun m : ℕ => (m : ℝ) * Real.log (1 - μ / (m : ℝ)))
        atTop (nhds (-μ)) :=
      (tendsto_mul_log_one_sub_div μ).comp tendsto_natCast_atTop_atTop
    have h := (Real.continuous_exp.tendsto (-μ)).comp hlog
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop (Nat.ceil |μ| + 1)] with m hm
    have hm_pos : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
    have hμm : |μ| < m := lt_of_le_of_lt (Nat.le_ceil |μ|) (by exact_mod_cast (show Nat.ceil |μ| < m by omega))
    have hbase : 0 < 1 - μ / (m : ℝ) := by
      rw [sub_pos, div_lt_one hm_pos]
      exact lt_of_le_of_lt (le_abs_self μ) hμm
    simp only [Function.comp_apply]
    rw [← Real.log_pow, Real.exp_log (pow_pos hbase m)]
  have hinv_lim :
      Tendsto (fun m : ℕ => ((1 - μ / (m : ℝ)) ^ k)⁻¹) atTop (nhds 1) := by
    have h0 : Tendsto (fun m : ℕ => μ / (m : ℝ)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have h1 : Tendsto (fun m : ℕ => (1 - μ / (m : ℝ)) ^ k) atTop (nhds 1) := by
      simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub h0).pow k
    simpa using h1.inv₀ one_ne_zero
  have hall :
      Tendsto
        (fun m : ℕ =>
          (∏ i ∈ Finset.range k, (1 - (i : ℝ) / (m : ℝ))) *
            (μ ^ k / (k.factorial : ℝ)) *
            (1 - μ / (m : ℝ)) ^ m *
            ((1 - μ / (m : ℝ)) ^ k)⁻¹)
        atTop (nhds (1 * (μ ^ k / (k.factorial : ℝ)) * Real.exp (-μ) * 1)) :=
    ((hprod_lim.mul tendsto_const_nhds).mul hexp_lim).mul hinv_lim
  have htarget : 1 * (μ ^ k / (k.factorial : ℝ)) * Real.exp (-μ) * 1 = poi μ k := by
    unfold poi; ring
  rw [htarget] at hall
  refine hall.congr' ?_
  filter_upwards [eventually_gt_atTop (max k (Nat.ceil |μ| + 1))] with m hm
  have hkm : k ≤ m := le_of_lt (lt_of_le_of_lt (le_max_left _ _) hm)
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hμm : |μ| < m := by
    have : Nat.ceil |μ| + 1 < m := lt_of_le_of_lt (le_max_right _ _) hm
    exact lt_of_le_of_lt (Nat.le_ceil |μ|) (by exact_mod_cast (show Nat.ceil |μ| < m by omega))
  have hbase_ne : (1 - μ / (m : ℝ)) ≠ 0 := by
    refine ne_of_gt ?_
    rw [sub_pos, div_lt_one hm_pos]
    exact lt_of_le_of_lt (le_abs_self μ) hμm
  have hchoose :
      (m.choose k : ℝ) / (m : ℝ) ^ k =
        (∏ i ∈ Finset.range k, (1 - (i : ℝ) / (m : ℝ))) / (k.factorial : ℝ) := by
    have hdesc : (m.choose k : ℝ) * (k.factorial : ℝ) = (m.descFactorial k : ℝ) := by
      have h : m.descFactorial k = k.factorial * m.choose k :=
        Nat.descFactorial_eq_factorial_mul_choose m k
      have h' : (m.descFactorial k : ℝ) = (k.factorial : ℝ) * (m.choose k : ℝ) := by
        exact_mod_cast h
      linarith
    have hdesc_prod : (m.descFactorial k : ℝ) = ∏ i ∈ Finset.range k, ((m : ℝ) - (i : ℝ)) := by
      rw [Nat.descFactorial_eq_prod_range, Nat.cast_prod]
      refine Finset.prod_congr rfl fun i hi => ?_
      have hik : i < m := lt_of_lt_of_le (Finset.mem_range.mp hi) hkm
      rw [Nat.cast_sub (le_of_lt hik)]
    have hprod_div :
        (∏ i ∈ Finset.range k, ((m : ℝ) - (i : ℝ))) / (m : ℝ) ^ k =
          ∏ i ∈ Finset.range k, (1 - (i : ℝ) / (m : ℝ)) := by
      have hpow : (m : ℝ) ^ k = ∏ _i ∈ Finset.range k, (m : ℝ) := by simp
      rw [hpow, ← Finset.prod_div_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      field_simp [ne_of_gt hm_pos]
    have hkfact : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    rw [← hprod_div, ← hdesc_prod, ← hdesc]
    field_simp [hkfact, ne_of_gt hm_pos]
  have hpow_sub : (1 - μ / (m : ℝ)) ^ m * ((1 - μ / (m : ℝ)) ^ k)⁻¹ =
      (1 - μ / (m : ℝ)) ^ (m - k) := by
    have hpow : (1 - μ / (m : ℝ)) ^ m =
        (1 - μ / (m : ℝ)) ^ (m - k) * (1 - μ / (m : ℝ)) ^ k := by
      rw [← pow_add, Nat.sub_add_cancel hkm]
    rw [hpow, mul_inv_cancel_right₀ (pow_ne_zero k hbase_ne)]
  calc
    (∏ i ∈ Finset.range k, (1 - (i : ℝ) / (m : ℝ))) * (μ ^ k / (k.factorial : ℝ)) *
        (1 - μ / (m : ℝ)) ^ m * ((1 - μ / (m : ℝ)) ^ k)⁻¹
        = ((∏ i ∈ Finset.range k, (1 - (i : ℝ) / (m : ℝ))) / (k.factorial : ℝ)) * μ ^ k *
            ((1 - μ / (m : ℝ)) ^ m * ((1 - μ / (m : ℝ)) ^ k)⁻¹) := by ring
    _ = ((m.choose k : ℝ) / (m : ℝ) ^ k) * μ ^ k * (1 - μ / (m : ℝ)) ^ (m - k) := by
          rw [hchoose, hpow_sub]
    _ = (m.choose k : ℝ) * (μ / (m : ℝ)) ^ k * (1 - μ / (m : ℝ)) ^ (m - k) := by
          rw [div_pow]; ring

/-! ### Fact 2.20 and analytic bounds for Lemma 2.21 -/

private lemma hasDerivAt_const_div {c x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (fun y : ℝ => c / y) (-c / x ^ 2) x := by
  have h := (hasDerivAt_inv hx).const_mul c
  convert h using 1
  · ext y; rw [div_eq_mul_inv]
  · ring

private lemma tendsto_finset_sum_real {α : Type*} {s : Finset α} {f : α → ℝ → ℝ} {a : α → ℝ}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (nhds (a i))) :
    Tendsto (fun x => ∑ i ∈ s, f i x) atTop (nhds (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

/-- **Fact 2.20** (`fact:1-pm^m`, `preliminaries.tex:458–486`).

For integers `1 ≤ k < t` and `k - 1 ≤ p ≤ k`,
`∏_{i=1}^{k-1} (1 - i / t) * (1 - p / t)^{t - k} ≥ e^{-p}`.

Departure from the paper: the printed statement omits `1 ≤ k`, without which the inequality fails
at `k = 0`, `p = -1`, `t = 1` (the left-hand side is `2 < e`). Writing the last term of the
derivative sum as `(k - 1) / (t * (t - (k - 1)))` instead of `1 / (t^2 (1/(k-1) - 1/t))` also
handles `k = 1` uniformly without division by zero. See `corrections/paper.md`, "Fact 2.20, the
lower bound on `k`". -/
theorem fact_2_20 {k t : ℕ} {p : ℝ} (hk : 1 ≤ k) (hkt : k < t)
    (hlo : (k : ℝ) - 1 ≤ p) (hhi : p ≤ k) :
    Real.exp (-p) ≤
      (∏ i ∈ Finset.Ico 1 k, (1 - (i : ℝ) / t)) * (1 - p / t) ^ (t - k) := by
  let g : ℝ → ℝ := fun x =>
    (∑ i ∈ Finset.Ico 1 k, Real.log (1 - (i : ℝ) / x)) + (x - k) * Real.log (1 - p / x)
  have hg_deriv : ∀ x : ℝ, (k : ℝ) + 1 ≤ x →
      HasDerivAt g
        ((∑ i ∈ Finset.Ico 1 k, (i : ℝ) / (x * (x - i))) +
          Real.log (1 - p / x) + (x - k) * p / (x * (x - p))) x := by
    intro x hx
    have hx_pos : 0 < x := by
      have : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      linarith
    have hterm : ∀ i ∈ Finset.Ico 1 k,
        HasDerivAt (fun y : ℝ => Real.log (1 - (i : ℝ) / y)) ((i : ℝ) / (x * (x - i))) x := by
      intro i hi
      have hik : (i : ℝ) < (k : ℝ) := by exact_mod_cast (Finset.mem_Ico.mp hi).2
      have hix : (i : ℝ) < x := by linarith
      have hsub : 0 < 1 - (i : ℝ) / x := by rw [sub_pos, div_lt_one hx_pos]; exact hix
      have hinner : HasDerivAt (fun y : ℝ => 1 - (i : ℝ) / y) ((i : ℝ) / x ^ 2) x := by
        convert (hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_const_div (c := (i : ℝ)) (ne_of_gt hx_pos)) using 1
        ring
      convert hinner.log (ne_of_gt hsub) using 1
      have hxi : x - (i : ℝ) ≠ 0 := ne_of_gt (sub_pos.mpr hix)
      field_simp [ne_of_gt hx_pos, hxi]
    have hsum := HasDerivAt.fun_sum hterm
    have hpx : p < x := by linarith
    have hsubp : 0 < 1 - p / x := by rw [sub_pos, div_lt_one hx_pos]; exact hpx
    have hlogp : HasDerivAt (fun y : ℝ => Real.log (1 - p / y)) (p / (x * (x - p))) x := by
      have hinner : HasDerivAt (fun y : ℝ => 1 - p / y) (p / x ^ 2) x := by
        convert (hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_const_div (c := p) (ne_of_gt hx_pos)) using 1
        ring
      convert hinner.log (ne_of_gt hsubp) using 1
      have hxp : x - p ≠ 0 := ne_of_gt (sub_pos.mpr hpx)
      field_simp [ne_of_gt hx_pos, hxp]
    have hlin : HasDerivAt (fun y : ℝ => y - (k : ℝ)) 1 x :=
      (hasDerivAt_id x).sub_const (k : ℝ)
    have hmul := hlin.mul hlogp
    convert hsum.add hmul using 1
    ring
  have hg_deriv_nonpos : ∀ x : ℝ, (k : ℝ) + 1 ≤ x →
      (∑ i ∈ Finset.Ico 1 k, (i : ℝ) / (x * (x - i))) +
        Real.log (1 - p / x) + (x - k) * p / (x * (x - p)) ≤ 0 := by
    intro x hx
    have hx_pos : 0 < x := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have hxp : 0 < x - p := by linarith
    have hxk1 : 0 < x - ((k : ℝ) - 1) := by linarith
    have hsum_split :
        ∑ i ∈ Finset.Ico 1 k, (i : ℝ) / (x * (x - i)) ≤
          -(((k - 1 : ℕ) : ℝ) / x) - Real.log (1 - ((k - 1 : ℕ) : ℝ) / x) +
            ((k - 1 : ℕ) : ℝ) / (x * (x - ((k - 1 : ℕ) : ℝ))) := by
      cases k with
      | zero => omega
      | succ m =>
        cases m with
        | zero => simp
        | succ r =>
          have hdisj : Disjoint (Finset.Ico 1 (r + 1)) ({r + 1} : Finset ℕ) := by
            simp [Finset.disjoint_singleton_right]
          have hunion : Finset.Ico 1 (r + 2) = Finset.Ico 1 (r + 1) ∪ {r + 1} := by
            ext i; simp only [Finset.mem_Ico, Finset.mem_union, Finset.mem_singleton]; omega
          rw [hunion, Finset.sum_union hdisj, Finset.sum_singleton]
          simp only [Nat.add_sub_cancel]
          have hmt : ((r + 1 : ℕ) : ℝ) < x := by
            have : ((r + 2 : ℕ) : ℝ) + 1 ≤ x := hx
            push_cast at this ⊢; linarith
          have hbound := sum_div_mul_sub_le hmt
          rw [neg_div] at hbound
          linarith
    have hcast_km1 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
      rw [Nat.cast_sub hk, Nat.cast_one]
    rw [hcast_km1] at hsum_split
    -- Combine the two logarithms and simplify the rational part
    have h1p : 0 < 1 - p / x := by rw [sub_pos, div_lt_one hx_pos]; linarith
    have h1k : 0 < 1 - ((k : ℝ) - 1) / x := by rw [sub_pos, div_lt_one hx_pos]; linarith
    have hlog_eq : Real.log (1 - p / x) - Real.log (1 - ((k : ℝ) - 1) / x) =
        -Real.log (1 + (p - ((k : ℝ) - 1)) / (x - p)) := by
      rw [← Real.log_div (ne_of_gt h1p) (ne_of_gt h1k)]
      have harg : (1 - p / x) / (1 - ((k : ℝ) - 1) / x) =
          (1 + (p - ((k : ℝ) - 1)) / (x - p))⁻¹ := by
        field_simp [ne_of_gt hx_pos, ne_of_gt hxp, ne_of_gt hxk1]
        ring
      rw [harg, Real.log_inv]
    have hrat_eq :
        -(((k : ℝ) - 1) / x) + (x - (k : ℝ)) * p / (x * (x - p)) +
          ((k : ℝ) - 1) / (x * (x - ((k : ℝ) - 1))) =
        (p - (k : ℝ)) / (x - p) + 1 / (x - ((k : ℝ) - 1)) := by
      field_simp [ne_of_gt hx_pos, ne_of_gt hxp, ne_of_gt hxk1]
      ring
    set u := (p - ((k : ℝ) - 1)) / (x - p) with hu_def
    have hu_nonneg : 0 ≤ u := div_nonneg (by linarith) (le_of_lt hxp)
    have hlog_bound : u - u ^ 2 / 2 ≤ Real.log (1 + u) := log_one_add_ge_sub_sq_div_two hu_nonneg
    have hpoly : (p - (k : ℝ)) / (x - p) + 1 / (x - ((k : ℝ) - 1)) ≤ u - u ^ 2 / 2 := by
      rw [hu_def]
      have hdiff :
          (p - ((k : ℝ) - 1)) / (x - p) - ((p - ((k : ℝ) - 1)) / (x - p)) ^ 2 / 2 -
            ((p - (k : ℝ)) / (x - p) + 1 / (x - ((k : ℝ) - 1))) =
          (p - ((k : ℝ) - 1)) * (2 * (x - p) - (p - ((k : ℝ) - 1)) * (x - ((k : ℝ) - 1))) /
            (2 * (x - p) ^ 2 * (x - ((k : ℝ) - 1))) := by
        field_simp [ne_of_gt hxp, ne_of_gt hxk1]
        ring
      suffices hnonneg_diff :
          0 ≤ (p - ((k : ℝ) - 1)) / (x - p) - ((p - ((k : ℝ) - 1)) / (x - p)) ^ 2 / 2 -
            ((p - (k : ℝ)) / (x - p) + 1 / (x - ((k : ℝ) - 1))) by
        linarith
      rw [hdiff]
      refine div_nonneg (mul_nonneg (by linarith) ?_) (by positivity)
      have hp1 : p - ((k : ℝ) - 1) ≤ 1 := by linarith
      have hprod_le : (p - ((k : ℝ) - 1)) * (x - ((k : ℝ) - 1)) ≤ x - ((k : ℝ) - 1) := by
        nlinarith
      linarith
    linarith
  have hanti : AntitoneOn g (Set.Ici ((k : ℝ) + 1)) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici ((k : ℝ) + 1))
    · exact fun x hx => (hg_deriv x hx).continuousAt.continuousWithinAt
    · intro x hx
      exact (hg_deriv x (interior_subset hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      have hx' : (k : ℝ) + 1 ≤ x := interior_subset hx
      rw [(hg_deriv x hx').deriv]
      exact hg_deriv_nonpos x hx'
  have hg_lim : Tendsto g atTop (nhds (-p)) := by
    have hsum_lim : Tendsto (fun x : ℝ => ∑ i ∈ Finset.Ico 1 k, Real.log (1 - (i : ℝ) / x))
        atTop (nhds (∑ _i ∈ Finset.Ico 1 k, (0 : ℝ))) := by
      refine tendsto_finset_sum_real fun i _ => ?_
      have h0 : Tendsto (fun x : ℝ => (i : ℝ) / x) atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop tendsto_id
      have h1 : Tendsto (fun x : ℝ => 1 - (i : ℝ) / x) atTop (nhds 1) := by
        simpa using tendsto_const_nhds.sub h0
      simpa [Function.comp_def] using (Real.continuousAt_log one_ne_zero).tendsto.comp h1
    simp only [Finset.sum_const_zero] at hsum_lim
    have h2_lim : Tendsto (fun x : ℝ => (x - (k : ℝ)) * Real.log (1 - p / x)) atTop (nhds (-p)) := by
      have ha := tendsto_mul_log_one_sub_div p
      have hb : Tendsto (fun x : ℝ => (k : ℝ) * Real.log (1 - p / x)) atTop (nhds 0) := by
        have h0 : Tendsto (fun x : ℝ => p / x) atTop (nhds 0) :=
          tendsto_const_nhds.div_atTop tendsto_id
        have h1 : Tendsto (fun x : ℝ => 1 - p / x) atTop (nhds 1) := by
          simpa using tendsto_const_nhds.sub h0
        simpa using ((Real.continuousAt_log one_ne_zero).tendsto.comp h1).const_mul (k : ℝ)
      have hsub := ha.sub hb
      rw [sub_zero] at hsub
      refine hsub.congr fun x => by ring
    simpa using hsum_lim.add h2_lim
  have ht_ge : (k : ℝ) + 1 ≤ (t : ℝ) := by exact_mod_cast hkt
  have hg_ge : -p ≤ g (t : ℝ) := by
    refine le_of_tendsto hg_lim ?_
    filter_upwards [eventually_ge_atTop (t : ℝ)] with x hx
    exact hanti ht_ge (le_trans ht_ge hx) hx
  have hexp_g : Real.exp (g (t : ℝ)) =
      (∏ i ∈ Finset.Ico 1 k, (1 - (i : ℝ) / t)) * (1 - p / t) ^ (t - k) := by
    have ht_pos : (0 : ℝ) < t := by exact_mod_cast (show 0 < t by omega)
    simp only [g, Real.exp_add, Real.exp_sum]
    congr 1
    · refine Finset.prod_congr rfl fun i hi => ?_
      have hit : (i : ℝ) < (t : ℝ) := by
        have := (Finset.mem_Ico.mp hi).2
        exact_mod_cast (show i < t by omega)
      have hpos : 0 < 1 - (i : ℝ) / t := by rw [sub_pos, div_lt_one ht_pos]; exact hit
      exact Real.exp_log hpos
    · have hpt : p < (t : ℝ) := lt_of_le_of_lt hhi (by exact_mod_cast hkt)
      have hpos : 0 < 1 - p / t := by rw [sub_pos, div_lt_one ht_pos]; exact hpt
      have hsub_cast : (t : ℝ) - (k : ℝ) = ((t - k : ℕ) : ℝ) :=
        (Nat.cast_sub (le_of_lt hkt)).symm
      rw [hsub_cast, ← Real.log_pow, Real.exp_log (pow_pos hpos _)]
  rw [← hexp_g]
  exact Real.exp_le_exp.mpr hg_ge

/-- Companion bound to Fact 2.20 for the `k < p < k + 1` case of Lemma 2.21
(see `corrections/paper.md`, "Lemma 2.21, the case `k < p < k + 1`"): for `k : ℕ`, `p : ℝ`, `t : ℕ`
with `k ≤ p < t`, `∏_{i=1}^{k-1} (1 - i / t) * (1 - p / t)^{t - p} ≥ e^{-p}`. -/
theorem prod_one_sub_div_mul_rpow_ge_exp {k t : ℕ} {p : ℝ}
    (hkp : (k : ℝ) ≤ p) (hpt : p < t) :
    Real.exp (-p) ≤
      (∏ i ∈ Finset.Ico 1 k, (1 - (i : ℝ) / t)) * (1 - p / t) ^ ((t : ℝ) - p) := by
  let f : ℝ → ℝ := fun x =>
    (∑ i ∈ Finset.Ico 1 k, Real.log (1 - (i : ℝ) / x)) + (x - p) * Real.log (1 - p / x)
  have hf_deriv : ∀ x : ℝ, p < x →
      HasDerivAt f
        ((∑ i ∈ Finset.Ico 1 k, (i : ℝ) / (x * (x - i))) +
          Real.log (1 - p / x) + p / x) x := by
    intro x hx
    have hx_pos : 0 < x := lt_of_le_of_lt (le_trans (Nat.cast_nonneg k) hkp) hx
    have hterm : ∀ i ∈ Finset.Ico 1 k,
        HasDerivAt (fun y : ℝ => Real.log (1 - (i : ℝ) / y)) ((i : ℝ) / (x * (x - i))) x := by
      intro i hi
      have hik : (i : ℝ) < (k : ℝ) := by exact_mod_cast (Finset.mem_Ico.mp hi).2
      have hix : (i : ℝ) < x := lt_trans hik (lt_of_le_of_lt hkp hx)
      have hsub : 0 < 1 - (i : ℝ) / x := by rw [sub_pos, div_lt_one hx_pos]; exact hix
      have hinner : HasDerivAt (fun y : ℝ => 1 - (i : ℝ) / y) ((i : ℝ) / x ^ 2) x := by
        convert (hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_const_div (c := (i : ℝ)) (ne_of_gt hx_pos)) using 1
        ring
      convert hinner.log (ne_of_gt hsub) using 1
      have hxi : x - (i : ℝ) ≠ 0 := ne_of_gt (sub_pos.mpr hix)
      field_simp [ne_of_gt hx_pos, hxi]
    have hsum := HasDerivAt.fun_sum hterm
    have hsubp : 0 < 1 - p / x := by rw [sub_pos, div_lt_one hx_pos]; exact hx
    have hlogp : HasDerivAt (fun y : ℝ => Real.log (1 - p / y)) (p / (x * (x - p))) x := by
      have hinner : HasDerivAt (fun y : ℝ => 1 - p / y) (p / x ^ 2) x := by
        convert (hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_const_div (c := p) (ne_of_gt hx_pos)) using 1
        ring
      convert hinner.log (ne_of_gt hsubp) using 1
      have hxp : x - p ≠ 0 := ne_of_gt (sub_pos.mpr hx)
      field_simp [ne_of_gt hx_pos, hxp]
    have hlin : HasDerivAt (fun y : ℝ => y - p) 1 x := (hasDerivAt_id x).sub_const p
    have hmul := hlin.mul hlogp
    convert hsum.add hmul using 1
    have hxp : x - p ≠ 0 := ne_of_gt (sub_pos.mpr hx)
    field_simp [ne_of_gt hx_pos, hxp]
    ring
  have hf_deriv_nonpos : ∀ x : ℝ, p < x →
      (∑ i ∈ Finset.Ico 1 k, (i : ℝ) / (x * (x - i))) + Real.log (1 - p / x) + p / x ≤ 0 := by
    intro x hx
    have hx_pos : 0 < x := lt_of_le_of_lt (le_trans (Nat.cast_nonneg k) hkp) hx
    have hkx : (k : ℝ) < x := lt_of_le_of_lt hkp hx
    have hsum_le : ∑ i ∈ Finset.Ico 1 k, (i : ℝ) / (x * (x - i)) ≤
        -(k : ℝ) / x - Real.log (1 - (k : ℝ) / x) := sum_div_mul_sub_le hkx
    have h1p : 0 < 1 - p / x := by rw [sub_pos, div_lt_one hx_pos]; exact hx
    have h1k : 0 < 1 - (k : ℝ) / x := by rw [sub_pos, div_lt_one hx_pos]; exact hkx
    have hxk : 0 < x - (k : ℝ) := sub_pos.mpr hkx
    have hlog_sub : Real.log (1 - p / x) - Real.log (1 - (k : ℝ) / x) =
        Real.log (1 - (p - (k : ℝ)) / (x - (k : ℝ))) := by
      rw [← Real.log_div (ne_of_gt h1p) (ne_of_gt h1k)]
      congr 1
      field_simp [ne_of_gt hx_pos, ne_of_gt hxk]
      ring
    have harg_pos : 0 < 1 - (p - (k : ℝ)) / (x - (k : ℝ)) := by
      rw [sub_pos, div_lt_one hxk]; linarith
    have hlog_le : Real.log (1 - (p - (k : ℝ)) / (x - (k : ℝ))) ≤
        -((p - (k : ℝ)) / (x - (k : ℝ))) := by
      have := Real.log_le_sub_one_of_pos harg_pos
      linarith
    have hfrac_le : (p - (k : ℝ)) / x ≤ (p - (k : ℝ)) / (x - (k : ℝ)) := by
      have hpk : 0 ≤ p - (k : ℝ) := sub_nonneg.mpr hkp
      have hxk_le : x - (k : ℝ) ≤ x := by linarith [Nat.cast_nonneg (α := ℝ) k]
      exact div_le_div_of_nonneg_left hpk hxk hxk_le
    have hlin_comb : -(k : ℝ) / x + p / x = (p - (k : ℝ)) / x := by ring
    linarith
  have hanti : AntitoneOn f (Set.Ici (t : ℝ)) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici (t : ℝ))
    · exact fun x hx => (hf_deriv x (lt_of_lt_of_le hpt hx)).continuousAt.continuousWithinAt
    · intro x hx
      exact (hf_deriv x (lt_of_lt_of_le hpt (interior_subset hx))).differentiableAt.differentiableWithinAt
    · intro x hx
      have hpx : p < x := lt_of_lt_of_le hpt (interior_subset hx)
      rw [(hf_deriv x hpx).deriv]
      exact hf_deriv_nonpos x hpx
  have hf_lim : Tendsto f atTop (nhds (-p)) := by
    have hsum_lim : Tendsto (fun x : ℝ => ∑ i ∈ Finset.Ico 1 k, Real.log (1 - (i : ℝ) / x))
        atTop (nhds (∑ _i ∈ Finset.Ico 1 k, (0 : ℝ))) := by
      refine tendsto_finset_sum_real fun i _ => ?_
      have h0 : Tendsto (fun x : ℝ => (i : ℝ) / x) atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop tendsto_id
      have h1 : Tendsto (fun x : ℝ => 1 - (i : ℝ) / x) atTop (nhds 1) := by
        simpa using tendsto_const_nhds.sub h0
      simpa [Function.comp_def] using (Real.continuousAt_log one_ne_zero).tendsto.comp h1
    simp only [Finset.sum_const_zero] at hsum_lim
    have h2_lim : Tendsto (fun x : ℝ => (x - p) * Real.log (1 - p / x)) atTop (nhds (-p)) := by
      have ha := tendsto_mul_log_one_sub_div p
      have hb : Tendsto (fun x : ℝ => p * Real.log (1 - p / x)) atTop (nhds 0) := by
        have h0 : Tendsto (fun x : ℝ => p / x) atTop (nhds 0) :=
          tendsto_const_nhds.div_atTop tendsto_id
        have h1 : Tendsto (fun x : ℝ => 1 - p / x) atTop (nhds 1) := by
          simpa using tendsto_const_nhds.sub h0
        simpa using ((Real.continuousAt_log one_ne_zero).tendsto.comp h1).const_mul p
      have hsub := ha.sub hb
      rw [sub_zero] at hsub
      refine hsub.congr fun x => by ring
    simpa using hsum_lim.add h2_lim
  have hf_ge : -p ≤ f (t : ℝ) := by
    refine le_of_tendsto hf_lim ?_
    filter_upwards [eventually_ge_atTop (t : ℝ)] with x hx
    exact hanti (show (t : ℝ) ∈ Set.Ici (t : ℝ) from le_rfl) hx hx
  have hexp_f : Real.exp (f (t : ℝ)) =
      (∏ i ∈ Finset.Ico 1 k, (1 - (i : ℝ) / t)) * (1 - p / t) ^ ((t : ℝ) - p) := by
    have ht_pos : (0 : ℝ) < t := lt_of_le_of_lt (le_trans (Nat.cast_nonneg k) hkp) hpt
    simp only [f, Real.exp_add, Real.exp_sum]
    congr 1
    · refine Finset.prod_congr rfl fun i hi => ?_
      have hit : (i : ℝ) < (t : ℝ) :=
        lt_trans (by exact_mod_cast (Finset.mem_Ico.mp hi).2) (lt_of_le_of_lt hkp hpt)
      have hpos : 0 < 1 - (i : ℝ) / t := by rw [sub_pos, div_lt_one ht_pos]; exact hit
      exact Real.exp_log hpos
    · have hpos : 0 < 1 - p / t := by rw [sub_pos, div_lt_one ht_pos]; exact hpt
      rw [Real.rpow_def_of_pos hpos, mul_comm]
  rw [← hexp_f]
  exact Real.exp_le_exp.mpr hf_ge

/-- Elementary factorial lower bound `m^m ≤ e^{m-1} * m!` for every integer `m ≥ 1`, used for the
`n = k` boundary case in Lemma 2.21 (`preliminaries.tex:500`). -/
theorem pow_le_exp_mul_factorial {m : ℕ} (hm : 1 ≤ m) :
    (m : ℝ) ^ m ≤ Real.exp ((m : ℝ) - 1) * (m.factorial : ℝ) := by
  induction m with
  | zero => omega
  | succ r ih =>
    cases r with
    | zero => simp
    | succ s =>
      have hih : ((s + 1 : ℕ) : ℝ) ^ (s + 1) ≤
          Real.exp (((s + 1 : ℕ) : ℝ) - 1) * ((s + 1).factorial : ℝ) := ih (by omega)
      have hs_pos : (0 : ℝ) < (s + 1 : ℕ) := by positivity
      have h1 : (1 + 1 / ((s + 1 : ℕ) : ℝ)) ^ (s + 1) ≤ Real.exp 1 := by
        have hstep : 1 + 1 / ((s + 1 : ℕ) : ℝ) ≤ Real.exp (1 / ((s + 1 : ℕ) : ℝ)) := by
          linarith [Real.add_one_le_exp (1 / ((s + 1 : ℕ) : ℝ))]
        calc
          (1 + 1 / ((s + 1 : ℕ) : ℝ)) ^ (s + 1)
              ≤ (Real.exp (1 / ((s + 1 : ℕ) : ℝ))) ^ (s + 1) :=
                pow_le_pow_left₀ (by positivity) hstep _
          _ = Real.exp (((s + 1 : ℕ) : ℝ) * (1 / ((s + 1 : ℕ) : ℝ))) := by
                rw [← Real.exp_nat_mul]
          _ = Real.exp 1 := by
                congr 1; field_simp [ne_of_gt hs_pos]
      have hpow_split : ((s + 2 : ℕ) : ℝ) ^ (s + 2) =
          ((s + 2 : ℕ) : ℝ) * (1 + 1 / ((s + 1 : ℕ) : ℝ)) ^ (s + 1) *
            ((s + 1 : ℕ) : ℝ) ^ (s + 1) := by
        rw [pow_succ', mul_assoc, ← mul_pow]
        congr 2
        push_cast
        field_simp [ne_of_gt hs_pos]
        ring
      have hfact : ((s + 2).factorial : ℝ) = ((s + 2 : ℕ) : ℝ) * ((s + 1).factorial : ℝ) := by
        rw [Nat.factorial_succ, Nat.cast_mul]
      have hexp_split : Real.exp (((s + 2 : ℕ) : ℝ) - 1) =
          Real.exp 1 * Real.exp (((s + 1 : ℕ) : ℝ) - 1) := by
        rw [← Real.exp_add]
        congr 1; push_cast; ring
      rw [hpow_split, hfact, hexp_split]
      calc
        ((s + 2 : ℕ) : ℝ) * (1 + 1 / ((s + 1 : ℕ) : ℝ)) ^ (s + 1) * ((s + 1 : ℕ) : ℝ) ^ (s + 1)
            ≤ ((s + 2 : ℕ) : ℝ) * Real.exp 1 *
                (Real.exp (((s + 1 : ℕ) : ℝ) - 1) * ((s + 1).factorial : ℝ)) := by
              refine mul_le_mul (mul_le_mul_of_nonneg_left h1 (by positivity)) hih
                (by positivity) (by positivity)
        _ = Real.exp 1 * Real.exp (((s + 1 : ℕ) : ℝ) - 1) *
              (((s + 2 : ℕ) : ℝ) * ((s + 1).factorial : ℝ)) := by ring

end

end MetricTSP
