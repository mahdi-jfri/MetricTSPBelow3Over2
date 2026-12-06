module

public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.Analysis.Complex.Basic

import TSPGap.StableLimit
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.MetricSpace.Basic

/-!
# Gårding's hyperbolicity cone theorem

Proves `garding_hyperbolic`: if a homogeneous real polynomial `P : MvPolynomial σ ℝ` of degree
`d` is hyperbolic in direction `e` (i.e., `P(e) ≠ 0` and `t ↦ P(a + t e)` has no root in the open
upper half-plane for all `a : σ → ℝ`) and `c : σ → ℝ` lies in the hyperbolicity cone
(`∀ s ≥ 0, P(c + s e) ≠ 0`), then `P` is hyperbolic in direction `c`.

The proof follows Gårding's homotopy argument on `[0, 1]` using `TSPGap.zeroFree_of_approx_monic`,
Cauchy's root bound, and connectedness of `[0, 1]`.
-/

@[expose] public section

namespace MetricTSP

open Finset Filter Topology

/-- The univariate complex polynomial `t ↦ P(a + t b)` for `P : MvPolynomial σ ℝ`. -/
noncomputable def linePolyMv {σ : Type*} (P : MvPolynomial σ ℝ) (a b : σ → ℂ) : Polynomial ℂ :=
  MvPolynomial.eval₂Hom (Polynomial.C.comp (algebraMap ℝ ℂ))
    (fun i => Polynomial.C (a i) + Polynomial.X * Polynomial.C (b i)) P

theorem eval_linePolyMv {σ : Type*} (P : MvPolynomial σ ℝ) (a b : σ → ℂ) (t : ℂ) :
    (linePolyMv P a b).eval t =
      MvPolynomial.eval (fun i => a i + t * b i) (P.map (algebraMap ℝ ℂ)) := by
  unfold linePolyMv
  have hhom : (Polynomial.evalRingHom t).comp
      (MvPolynomial.eval₂Hom (Polynomial.C.comp (algebraMap ℝ ℂ))
        (fun i => Polynomial.C (a i) + Polynomial.X * Polynomial.C (b i))) =
      MvPolynomial.eval₂Hom (algebraMap ℝ ℂ) (fun i => a i + t * b i) := by
    apply MvPolynomial.ringHom_ext
    · intro r; simp
    · intro i; simp; ring
  have happ := RingHom.congr_fun hhom P
  rw [MvPolynomial.eval_map]
  exact happ

theorem eval_map_ofReal {σ : Type*} (P : MvPolynomial σ ℝ) (x : σ → ℝ) :
    MvPolynomial.eval (fun i => (x i : ℂ)) (P.map (algebraMap ℝ ℂ)) =
      ((MvPolynomial.eval x P : ℝ) : ℂ) := by
  rw [MvPolynomial.eval_map]
  have hhom : (algebraMap ℝ ℂ).comp (MvPolynomial.eval x) =
      MvPolynomial.eval₂Hom (algebraMap ℝ ℂ) (fun i => (x i : ℂ)) := by
    apply MvPolynomial.ringHom_ext
    · intro r; simp
    · intro i; simp
  exact (RingHom.congr_fun hhom P).symm

private theorem coeff_mul_add_of_natDegree_le {p q : Polynomial ℂ} {m n : ℕ}
    (hp : p.natDegree ≤ m) (hq : q.natDegree ≤ n) :
    (p * q).coeff (m + n) = p.coeff m * q.coeff n := by
  rw [Polynomial.coeff_mul, Finset.sum_eq_single (m, n)]
  · intro x hx hne
    rw [Finset.mem_antidiagonal] at hx
    have hcases : m < x.1 ∨ n < x.2 := by
      by_contra h
      push Not at h
      exact hne (Prod.ext (by omega) (by omega))
    rcases hcases with h1 | h2
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hp h1), zero_mul]
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hq h2), mul_zero]
  · intro h
    exact absurd (Finset.mem_antidiagonal.mpr (rfl : m + n = m + n)) h

theorem linePolyMv_natDegree_le_and_coeff {σ : Type*} {P : MvPolynomial σ ℝ} {d : ℕ}
    (hP : P.IsHomogeneous d) (a b : σ → ℂ) :
    (linePolyMv P a b).natDegree ≤ d ∧
      (linePolyMv P a b).coeff d = MvPolynomial.eval b (P.map (algebraMap ℝ ℂ)) := by
  classical
  have hsum : P = ∑ m ∈ P.support, MvPolynomial.monomial m (P.coeff m) :=
    (MvPolynomial.support_sum_monomial_coeff P).symm
  have hmon : ∀ m ∈ P.support,
      (linePolyMv (MvPolynomial.monomial m (P.coeff m)) a b).natDegree ≤ d ∧
      (linePolyMv (MvPolynomial.monomial m (P.coeff m)) a b).coeff d =
        ((P.coeff m : ℝ) : ℂ) * m.prod fun i k => b i ^ k := by
    intro m hm
    have hdegm : (∑ i ∈ m.support, m i) = d := by
      have h := hP (MvPolynomial.mem_support_iff.mp hm)
      simpa [Finsupp.weight_apply, Finsupp.sum] using h
    have heval : linePolyMv (MvPolynomial.monomial m (P.coeff m)) a b =
        Polynomial.C ((P.coeff m : ℝ) : ℂ) *
          ∏ i ∈ m.support, (Polynomial.C (a i) + Polynomial.X * Polynomial.C (b i)) ^ m i := by
      unfold linePolyMv
      rw [MvPolynomial.eval₂Hom_monomial, Finsupp.prod]
      rfl
    have hlin_deg : ∀ i : σ, (Polynomial.C (a i) + Polynomial.X * Polynomial.C (b i)).natDegree ≤ 1 := by
      intro i
      refine le_trans (Polynomial.natDegree_add_le _ _) ?_
      rw [Polynomial.natDegree_C, max_eq_right (Nat.zero_le _)]
      refine le_trans Polynomial.natDegree_mul_le ?_
      simp
    have hlin_c1 : ∀ i : σ, (Polynomial.C (a i) + Polynomial.X * Polynomial.C (b i)).coeff 1 = b i := by
      intro i
      simp
    have hpow : ∀ (i : σ) (k : ℕ),
        ((Polynomial.C (a i) + Polynomial.X * Polynomial.C (b i)) ^ k).natDegree ≤ k ∧
        ((Polynomial.C (a i) + Polynomial.X * Polynomial.C (b i)) ^ k).coeff k = b i ^ k := by
      intro i k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ, pow_succ]
        refine ⟨le_trans Polynomial.natDegree_mul_le (add_le_add ih.1 (hlin_deg i)), ?_⟩
        rw [coeff_mul_add_of_natDegree_le ih.1 (hlin_deg i), ih.2, hlin_c1 i]
    have hprod : ∀ s : Finset σ,
        (∏ i ∈ s, (Polynomial.C (a i) + Polynomial.X * Polynomial.C (b i)) ^ m i).natDegree ≤
          ∑ i ∈ s, m i ∧
        (∏ i ∈ s, (Polynomial.C (a i) + Polynomial.X * Polynomial.C (b i)) ^ m i).coeff
          (∑ i ∈ s, m i) = ∏ i ∈ s, b i ^ m i := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert i s hi ih =>
        rw [prod_insert hi, sum_insert hi, prod_insert hi]
        refine ⟨le_trans Polynomial.natDegree_mul_le (add_le_add (hpow i (m i)).1 ih.1), ?_⟩
        rw [coeff_mul_add_of_natDegree_le (hpow i (m i)).1 ih.1, (hpow i (m i)).2, ih.2]
    obtain ⟨hpd, hpc⟩ := hprod m.support
    rw [heval]
    refine ⟨le_trans (Polynomial.natDegree_C_mul_le _ _) (hdegm ▸ hpd), ?_⟩
    rw [Polynomial.coeff_C_mul, ← hdegm, hpc, Finsupp.prod]
  have hline_sum : linePolyMv P a b =
      ∑ m ∈ P.support, linePolyMv (MvPolynomial.monomial m (P.coeff m)) a b := by
    conv_lhs => rw [hsum]
    exact map_sum _ _ _
  constructor
  · rw [hline_sum]
    exact Polynomial.natDegree_sum_le_of_forall_le _ _ fun m hm => (hmon m hm).1
  · rw [hline_sum, Polynomial.finsetSum_coeff, sum_congr rfl fun m hm => (hmon m hm).2]
    conv_rhs => rw [hsum, map_sum, map_sum]
    refine sum_congr rfl fun m _ => ?_
    simp [MvPolynomial.map_monomial, MvPolynomial.eval_monomial]

theorem continuous_coeff_linePolyMv {σ : Type*} (P : MvPolynomial σ ℝ)
    (x y b : σ → ℂ) (j : ℕ) :
    Continuous (fun r : ℝ => (linePolyMv P (fun i => (r : ℂ) * x i + y i) b).coeff j) := by
  classical
  have hsum : P = ∑ m ∈ P.support, MvPolynomial.monomial m (P.coeff m) :=
    (MvPolynomial.support_sum_monomial_coeff P).symm
  have hline : ∀ r : ℝ, (linePolyMv P (fun i => (r : ℂ) * x i + y i) b).coeff j =
      ∑ m ∈ P.support,
        (linePolyMv (MvPolynomial.monomial m (P.coeff m))
          (fun i => (r : ℂ) * x i + y i) b).coeff j := by
    intro r
    conv_lhs => rw [hsum]
    unfold linePolyMv
    rw [map_sum, Polynomial.finsetSum_coeff]
  simp_rw [hline]
  refine continuous_finsetSum _ fun m _ => ?_
  have hmon : ∀ r : ℝ,
      (linePolyMv (MvPolynomial.monomial m (P.coeff m))
        (fun i => (r : ℂ) * x i + y i) b).coeff j =
      ((P.coeff m : ℝ) : ℂ) *
        (∏ i ∈ m.support,
          (Polynomial.C ((r : ℂ) * x i + y i) + Polynomial.X * Polynomial.C (b i)) ^ m i).coeff j := by
    intro r
    unfold linePolyMv
    rw [MvPolynomial.eval₂Hom_monomial, RingHom.comp_apply, Finsupp.prod, Polynomial.coeff_C_mul]
    rfl
  simp_rw [hmon]
  refine continuous_const.mul ?_
  have hprod_cont : ∀ (s : Finset σ) (k : ℕ),
      Continuous (fun r : ℝ =>
        (∏ i ∈ s,
          (Polynomial.C ((r : ℂ) * x i + y i) + Polynomial.X * Polynomial.C (b i)) ^ m i).coeff k) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro k; simp only [prod_empty]; exact continuous_const
    | insert a s ha ih =>
      intro k
      have hmul_eq : ∀ r : ℝ,
          (∏ i ∈ insert a s,
            (Polynomial.C ((r : ℂ) * x i + y i) + Polynomial.X * Polynomial.C (b i)) ^ m i).coeff k =
          ∑ p ∈ Finset.antidiagonal k,
            ((Polynomial.C ((r : ℂ) * x a + y a) + Polynomial.X * Polynomial.C (b a)) ^ m a).coeff p.1 *
            (∏ i ∈ s,
              (Polynomial.C ((r : ℂ) * x i + y i) + Polynomial.X * Polynomial.C (b i)) ^ m i).coeff p.2 := by
        intro r
        rw [prod_insert ha, Polynomial.coeff_mul]
      simp_rw [hmul_eq]
      refine continuous_finsetSum _ fun p _ => ?_
      refine Continuous.mul ?_ (ih p.2)
      have hpow_cont : ∀ (n k' : ℕ),
          Continuous (fun r : ℝ =>
            ((Polynomial.C ((r : ℂ) * x a + y a) + Polynomial.X * Polynomial.C (b a)) ^ n).coeff k') := by
        intro n
        induction n with
        | zero => intro k'; simp only [pow_zero]; exact continuous_const
        | succ n ihn =>
          intro k'
          have hp_eq : ∀ r : ℝ,
              ((Polynomial.C ((r : ℂ) * x a + y a) + Polynomial.X * Polynomial.C (b a)) ^ (n + 1)).coeff k' =
              ∑ q ∈ Finset.antidiagonal k',
                ((Polynomial.C ((r : ℂ) * x a + y a) + Polynomial.X * Polynomial.C (b a)) ^ n).coeff q.1 *
                (Polynomial.C ((r : ℂ) * x a + y a) + Polynomial.X * Polynomial.C (b a)).coeff q.2 := by
            intro r
            rw [pow_succ, Polynomial.coeff_mul]
          simp_rw [hp_eq]
          refine continuous_finsetSum _ fun q _ => (ihn q.1).mul ?_
          cases q.2 with
          | zero =>
            simp only [Polynomial.coeff_add, Polynomial.coeff_C_zero, Polynomial.coeff_X_mul_zero,
              add_zero]
            exact (Complex.continuous_ofReal.mul continuous_const).add continuous_const
          | succ t =>
            cases t with
            | zero =>
              simp only [Polynomial.coeff_add, Polynomial.coeff_C_succ, zero_add,
                Polynomial.coeff_X_mul, Polynomial.coeff_C_zero]
              exact continuous_const
            | succ t' =>
              simp only [Polynomial.coeff_add, Polynomial.coeff_C_succ, zero_add,
                Polynomial.coeff_X_mul]
              exact continuous_const
      exact hpow_cont (m a) p.1
  exact hprod_cont m.support j

/-- Cauchy's root bound for a monic complex polynomial: every root `z` satisfies
`‖z‖ ≤ 1 + ∑ j ∈ range d, ‖p.coeff j‖`. -/
private theorem norm_le_cauchy_bound {p : Polynomial ℂ} {d : ℕ}
    (hm : p.Monic) (hdeg : p.natDegree = d) {z : ℂ} (hz : p.eval z = 0) :
    ‖z‖ ≤ 1 + ∑ j ∈ range d, ‖p.coeff j‖ := by
  by_cases h1 : ‖z‖ ≤ 1
  · have hnn : 0 ≤ ∑ j ∈ range d, ‖p.coeff j‖ := sum_nonneg fun _ _ => norm_nonneg _
    linarith
  · push Not at h1
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · rw [hm.natDegree_eq_zero.mp hdeg] at hz
      simp at hz
    have hsplit : z ^ d = -∑ j ∈ range d, p.coeff j * z ^ j := by
      have hev := Polynomial.eval_eq_sum_range (p := p) z
      rw [hz, hdeg, sum_range_succ] at hev
      have hlc : p.coeff d = 1 := hdeg ▸ hm.coeff_natDegree
      rw [hlc, one_mul] at hev
      linear_combination -hev
    have hpow : ‖z‖ ^ d ≤ (∑ j ∈ range d, ‖p.coeff j‖) * ‖z‖ ^ (d - 1) := by
      rw [← norm_pow, hsplit, norm_neg]
      calc ‖∑ j ∈ range d, p.coeff j * z ^ j‖
          ≤ ∑ j ∈ range d, ‖p.coeff j * z ^ j‖ := norm_sum_le _ _
        _ = ∑ j ∈ range d, ‖p.coeff j‖ * ‖z‖ ^ j :=
              sum_congr rfl fun j _ => by rw [norm_mul, norm_pow]
        _ ≤ ∑ j ∈ range d, ‖p.coeff j‖ * ‖z‖ ^ (d - 1) := by
              refine sum_le_sum fun j hj => ?_
              have hjlt : j ≤ d - 1 := by have := mem_range.mp hj; omega
              exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1.le hjlt) (norm_nonneg _)
        _ = (∑ j ∈ range d, ‖p.coeff j‖) * ‖z‖ ^ (d - 1) := (sum_mul _ _ _).symm
    have hpow_eq : ‖z‖ ^ d = ‖z‖ * ‖z‖ ^ (d - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel hd]
    rw [hpow_eq] at hpow
    have hpos : 0 < ‖z‖ ^ (d - 1) := pow_pos (by linarith) _
    have hle := le_of_mul_le_mul_right hpow hpos
    linarith

/-- **Gårding's hyperbolicity cone theorem**: if a homogeneous real polynomial `P` of degree `d`
is hyperbolic in direction `e` and `P(c + s e) ≠ 0` for all `s ≥ 0`, then `P` is hyperbolic in
direction `c`. -/
theorem garding_hyperbolic {σ : Type*} {P : MvPolynomial σ ℝ} {d : ℕ}
    (hP : P.IsHomogeneous d) {e c : σ → ℝ}
    (he : MvPolynomial.eval e P ≠ 0)
    (hHyp : ∀ (a : σ → ℝ) (t : ℂ), 0 < t.im →
      MvPolynomial.eval (fun i => (a i : ℂ) + t * (e i : ℂ)) (P.map (algebraMap ℝ ℂ)) ≠ 0)
    (hCone : ∀ s : ℝ, 0 ≤ s → MvPolynomial.eval (fun i => c i + s * e i) P ≠ 0) :
    ∀ (a : σ → ℝ) (t : ℂ), 0 < t.im →
      MvPolynomial.eval (fun i => (a i : ℂ) + t * (c i : ℂ)) (P.map (algebraMap ℝ ℂ)) ≠ 0 := by
  have hHyp_ne : ∀ (a : σ → ℝ) (t : ℂ), t.im ≠ 0 →
      MvPolynomial.eval (fun i => (a i : ℂ) + t * (e i : ℂ)) (P.map (algebraMap ℝ ℂ)) ≠ 0 := by
    intro a t ht
    rcases lt_or_gt_of_ne ht with hlt | hgt
    · intro h0
      have hconj : MvPolynomial.eval (fun i => (a i : ℂ) + starRingEnd ℂ t * (e i : ℂ))
          (P.map (algebraMap ℝ ℂ)) = 0 := by
        have hcomp : starRingEnd ℂ (MvPolynomial.eval (fun i => (a i : ℂ) + t * (e i : ℂ))
            (P.map (algebraMap ℝ ℂ))) =
            MvPolynomial.eval (fun i => (a i : ℂ) + starRingEnd ℂ t * (e i : ℂ))
              (P.map (algebraMap ℝ ℂ)) := by
          rw [MvPolynomial.eval_map, MvPolynomial.eval_map]
          have hhom : (starRingEnd ℂ).comp
              (MvPolynomial.eval₂Hom (algebraMap ℝ ℂ) fun i => (a i : ℂ) + t * (e i : ℂ)) =
              MvPolynomial.eval₂Hom (algebraMap ℝ ℂ)
                fun i => (a i : ℂ) + starRingEnd ℂ t * (e i : ℂ) := by
            apply MvPolynomial.ringHom_ext
            · intro r; simp
            · intro i; simp
          exact RingHom.congr_fun hhom P
        rw [← hcomp, h0, map_zero]
      exact hHyp a (starRingEnd ℂ t) (by simpa using neg_pos.mpr hlt) hconj
    · exact hHyp a t hgt
  have hscale : ∀ (lam : ℂ) (z : σ → ℂ),
      MvPolynomial.eval (fun i => lam * z i) (P.map (algebraMap ℝ ℂ)) =
        lam ^ d * MvPolynomial.eval z (P.map (algebraMap ℝ ℂ)) := by
    intro lam z
    have hPc : (P.map (algebraMap ℝ ℂ)).IsHomogeneous d := hP.map (algebraMap ℝ ℂ)
    have h := hPc.eval_smul lam z
    simpa [Pi.smul_def, smul_eq_mul] using h
  have hc_ne : MvPolynomial.eval c P ≠ 0 := by
    have := hCone 0 le_rfl
    simpa using this
  have hcC_ne : MvPolynomial.eval (fun i => (c i : ℂ)) (P.map (algebraMap ℝ ℂ)) ≠ 0 := by
    rw [eval_map_ofReal]
    exact Complex.ofReal_ne_zero.mpr hc_ne
  -- Core step: for every `x : σ → ℝ`, `f_1(z) = P(x + I*e + z*c)` has all roots in `{Im z < 0}`.
  have hshift : ∀ (x : σ → ℝ) (z : ℂ), 0 ≤ z.im →
      MvPolynomial.eval (fun i => (x i : ℂ) + Complex.I * (e i : ℂ) + z * (c i : ℂ))
        (P.map (algebraMap ℝ ℂ)) ≠ 0 := by
    intro x
    let f : ℝ → Polynomial ℂ := fun r =>
      linePolyMv P (fun i => (r : ℂ) * (x i : ℂ) + Complex.I * (e i : ℂ)) (fun i => (c i : ℂ))
    let g : ℝ → Polynomial ℂ := fun r =>
      Polynomial.C ((MvPolynomial.eval (fun i => (c i : ℂ)) (P.map (algebraMap ℝ ℂ)))⁻¹) * f r
    have hf_deg : ∀ r, (f r).natDegree ≤ d ∧
        (f r).coeff d = MvPolynomial.eval (fun i => (c i : ℂ)) (P.map (algebraMap ℝ ℂ)) :=
      fun r => linePolyMv_natDegree_le_and_coeff hP _ _
    have hg_monic : ∀ r, (g r).Monic := fun r => by
      refine Polynomial.monic_of_natDegree_le_of_coeff_eq_one d
        (le_trans (Polynomial.natDegree_C_mul_le _ _) (hf_deg r).1) ?_
      rw [Polynomial.coeff_C_mul, (hf_deg r).2, inv_mul_cancel₀ hcC_ne]
    have hg_deg : ∀ r, (g r).natDegree = d := fun r =>
      le_antisymm (le_trans (Polynomial.natDegree_C_mul_le _ _) (hf_deg r).1)
        (Polynomial.le_natDegree_of_ne_zero (by
          rw [Polynomial.coeff_C_mul, (hf_deg r).2, inv_mul_cancel₀ hcC_ne]
          exact one_ne_zero))
    have hg_zero_iff : ∀ r z, (g r).eval z = 0 ↔ (f r).eval z = 0 := by
      intro r z
      simp only [g, Polynomial.eval_mul, Polynomial.eval_C, mul_eq_zero, inv_eq_zero,
        hcC_ne, false_or]
    -- No real root for any `r : ℝ`.
    have hno_real : ∀ r : ℝ, ∀ z : ℂ, z.im = 0 → (f r).eval z ≠ 0 := by
      intro r z hzim
      rw [eval_linePolyMv]
      have hz_real : (z.re : ℂ) = z := Complex.ext rfl (by simp [hzim])
      have harg : (fun i => (r : ℂ) * (x i : ℂ) + Complex.I * (e i : ℂ) + z * (c i : ℂ)) =
          (fun i => ((r * x i + z.re * c i : ℝ) : ℂ) + Complex.I * (e i : ℂ)) := by
        funext i
        push_cast
        rw [hz_real]
        ring
      rw [harg]
      exact hHyp (fun i => r * x i + z.re * c i) Complex.I (by simp)
    -- At `r = 0`, every root has strictly negative imaginary part.
    have hr0 : ∀ z : ℂ, (f 0).eval z = 0 → z.im < 0 := by
      intro z hz
      rw [eval_linePolyMv] at hz
      have hz0 : z ≠ 0 := by
        intro h0
        subst h0
        have hI : (fun i => ((0 : ℝ) : ℂ) * (x i : ℂ) + Complex.I * (e i : ℂ) + 0 * (c i : ℂ)) =
            fun i => Complex.I * (e i : ℂ) := by funext i; simp
        rw [hI, hscale] at hz
        have heC : MvPolynomial.eval (fun i => (e i : ℂ)) (P.map (algebraMap ℝ ℂ)) ≠ 0 := by
          rw [eval_map_ofReal]
          exact Complex.ofReal_ne_zero.mpr he
        exact mul_ne_zero (pow_ne_zero d Complex.I_ne_zero) heC hz
      have harg : (fun i => ((0 : ℝ) : ℂ) * (x i : ℂ) + Complex.I * (e i : ℂ) + z * (c i : ℂ)) =
          fun i => z * ((c i : ℂ) + (Complex.I / z) * (e i : ℂ)) := by
        funext i
        simp only [Complex.ofReal_zero, zero_mul, zero_add]
        field_simp [hz0]
        ring
      rw [harg, hscale] at hz
      have hev0 : MvPolynomial.eval (fun i => (c i : ℂ) + (Complex.I / z) * (e i : ℂ))
          (P.map (algebraMap ℝ ℂ)) = 0 :=
        (mul_eq_zero.mp hz).resolve_left (pow_ne_zero d hz0)
      have him0 : (Complex.I / z).im = 0 := by
        by_contra hne
        exact hHyp_ne c (Complex.I / z) hne hev0
      set μ : ℝ := (Complex.I / z).re with hμ_def
      have hμC : (μ : ℂ) = Complex.I / z := Complex.ext rfl (by simp [him0])
      have hPμ : MvPolynomial.eval (fun i => c i + μ * e i) P = 0 := by
        apply Complex.ofReal_eq_zero.mp
        rw [← eval_map_ofReal]
        have heq_arg : (fun i => ((c i + μ * e i : ℝ) : ℂ)) =
            fun i => (c i : ℂ) + (Complex.I / z) * (e i : ℂ) := by
          funext i; rw [← hμC]; push_cast; rfl
        rw [heq_arg]
        exact hev0
      have hμ_neg : μ < 0 := by
        by_contra hge
        push Not at hge
        exact hCone μ hge hPμ
      have hz_eq : z = Complex.I / (μ : ℂ) := by
        have hμ_ne : (μ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hμ_neg.ne
        rw [eq_div_iff hμ_ne, hμC, mul_div_cancel₀ _ hz0]
      rw [hz_eq, Complex.div_ofReal_im, Complex.I_im]
      exact div_neg_of_pos_of_neg one_pos hμ_neg
    -- Continuity of coefficients of `g r`.
    have hg_cont : ∀ j, Continuous (fun r : ℝ => (g r).coeff j) := fun j => by
      simp_rw [g, Polynomial.coeff_C_mul]
      exact continuous_const.mul (continuous_coeff_linePolyMv P (fun i => (x i : ℂ))
        (fun i => Complex.I * (e i : ℂ)) (fun i => (c i : ℂ)) j)
    -- Split `Icc 0 1` into two closed disjoint sets `A` and `B`.
    let A : Set ℝ := { r : ℝ | ∀ z : ℂ, (f r).eval z = 0 → z.im < 0 }
    let B : Set ℝ := { r : ℝ | ∃ z : ℂ, (f r).eval z = 0 ∧ 0 < z.im }
    have hAB_disj : Disjoint A B := by
      rw [Set.disjoint_left]
      intro r hrA hrB
      obtain ⟨z, hz, hzim⟩ := hrB
      linarith [hrA z hz]
    have hAB_cov : Set.Icc (0 : ℝ) 1 ⊆ A ∪ B := by
      intro r _
      by_cases h : ∀ z : ℂ, (f r).eval z = 0 → z.im < 0
      · exact Or.inl h
      · push Not at h
        obtain ⟨z, hz, hge⟩ := h
        refine Or.inr ⟨z, hz, lt_of_le_of_ne hge fun h0 => hno_real r z h0.symm hz⟩
    have hA_closed : IsClosed A := by
      rw [← isSeqClosed_iff_isClosed]
      intro u r hu hlim z hz
      by_contra hge
      push Not at hge
      have hpos : 0 < z.im := lt_of_le_of_ne hge fun h0 => hno_real r z h0.symm hz
      have hne := TSPGap.zeroFree_of_approx_monic (hg_monic r) (hg_deg r) (fun ε hε => ?_) hpos
      · exact hne ((hg_zero_iff r z).mpr hz)
      · have hev : ∀ᶠ n in atTop, ∀ j ∈ range (d + 1), ‖(g (u n)).coeff j - (g r).coeff j‖ < ε := by
          rw [eventually_all_finset]
          intro j _
          have htj := ((hg_cont j).tendsto r).comp hlim
          have hmt := Metric.tendsto_nhds.mp htj ε hε
          simpa [dist_eq_norm] using hmt
        obtain ⟨n, hn⟩ := hev.exists
        refine ⟨g (u n), hg_monic (u n), hg_deg (u n), fun j => ?_, fun t ht => ?_⟩
        · by_cases hj : j ≤ d
          · exact hn j (mem_range.mpr (Nat.lt_succ_of_le hj))
          · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hg_deg]; omega),
              Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hg_deg]; omega),
              sub_self, norm_zero]
            exact hε
        · intro hgt
          linarith [hu n t ((hg_zero_iff (u n) t).mp hgt)]
    have hB_closed : IsClosed B := by
      rw [← isSeqClosed_iff_isClosed]
      intro u r hu hlim
      choose z hz hzim using hu
      have hbdd : ∀ j ∈ range d, ∃ M : ℝ, ∀ n, ‖(g (u n)).coeff j‖ ≤ M := by
        intro j _
        have htj := ((continuous_norm.comp (hg_cont j)).tendsto r).comp hlim
        obtain ⟨N, hN⟩ := (Metric.tendsto_nhds.mp htj 1 one_pos).exists_forall_of_atTop
        let M0 : ℝ := ∑ k ∈ range N, ‖(g (u k)).coeff j‖
        refine ⟨max M0 (‖(g r).coeff j‖ + 1), fun n => ?_⟩
        by_cases hn : n < N
        · refine le_trans ?_ (le_max_left _ _)
          dsimp only [M0]
          exact single_le_sum (f := fun k => ‖(g (u k)).coeff j‖)
            (fun k _ => norm_nonneg _) (mem_range.mpr hn)
        · refine le_trans ?_ (le_max_right _ _)
          have hdist := hN n (Nat.le_of_not_lt hn)
          rw [Real.dist_eq] at hdist
          have hlt := (abs_lt.mp hdist).2
          dsimp only [Function.comp_apply] at hlt
          linarith
      choose M hM using hbdd
      let R : ℝ := 1 + ∑ j ∈ range d, if hj : j ∈ range d then M j hj else 0
      have hz_mem : ∀ n, z n ∈ Metric.closedBall (0 : ℂ) R := by
        intro n
        rw [Metric.mem_closedBall, dist_zero_right]
        have hcb := norm_le_cauchy_bound (hg_monic (u n)) (hg_deg (u n))
          ((hg_zero_iff (u n) (z n)).mpr (hz n))
        refine le_trans hcb ?_
        dsimp only [R]
        gcongr with j hj
        simp only [hj, ↓reduceDIte]
        exact hM j hj n
      obtain ⟨z₀, _, φ, hφ, hz_lim⟩ :=
        (isCompact_closedBall (0 : ℂ) R).tendsto_subseq hz_mem
      have hge0 : 0 ≤ z₀.im :=
        ge_of_tendsto' ((Complex.continuous_im.tendsto z₀).comp hz_lim) fun k => (hzim (φ k)).le
      have hev_lim : Tendsto (fun k => (g (u (φ k))).eval (z (φ k))) atTop
          (nhds ((g r).eval z₀)) := by
        have heq_k : ∀ k, (g (u (φ k))).eval (z (φ k)) =
            ∑ j ∈ range (d + 1), (g (u (φ k))).coeff j * (z (φ k)) ^ j := fun k =>
          Polynomial.eval_eq_sum_range' (by rw [hg_deg]; exact Nat.lt_succ_self d) (z (φ k))
        have heq_r : (g r).eval z₀ = ∑ j ∈ range (d + 1), (g r).coeff j * z₀ ^ j :=
          Polynomial.eval_eq_sum_range' (by rw [hg_deg]; exact Nat.lt_succ_self d) z₀
        simp_rw [heq_k, heq_r]
        refine tendsto_finsetSum _ fun j _ => ?_
        exact (((hg_cont j).tendsto r).comp (hlim.comp hφ.tendsto_atTop)).mul (hz_lim.pow j)
      have hev0_seq : (fun k => (g (u (φ k))).eval (z (φ k))) = fun _ => 0 :=
        funext fun k => (hg_zero_iff (u (φ k)) (z (φ k))).mpr (hz (φ k))
      rw [hev0_seq] at hev_lim
      have hz₀_root : (f r).eval z₀ = 0 :=
        (hg_zero_iff r z₀).mp (tendsto_nhds_unique hev_lim tendsto_const_nhds)
      exact ⟨z₀, hz₀_root, lt_of_le_of_ne hge0 fun h0 => hno_real r z₀ h0.symm hz₀_root⟩
    -- Connectedness of `[0, 1]` puts `1 ∈ A`.
    have h1A : (1 : ℝ) ∈ A := by
      have hcov_or := (isPreconnected_iff_subset_of_fully_disjoint_closed isClosed_Icc).mp
        isPreconnected_Icc A B hA_closed hB_closed hAB_cov hAB_disj
      rcases hcov_or with hsubA | hsubB
      · exact hsubA (Set.right_mem_Icc.mpr zero_le_one)
      · exact absurd (hsubB (Set.left_mem_Icc.mpr zero_le_one))
          (Set.disjoint_left.mp hAB_disj hr0)
    intro z hzim hz0
    have h1f : (f 1).eval z = 0 := by
      rw [eval_linePolyMv]
      simpa using hz0
    linarith [h1A z h1f]
  -- Let `ε → 0⁺` via `TSPGap.zeroFree_of_approx_monic`.
  intro a t ht
  let p0 : Polynomial ℂ :=
    Polynomial.C ((MvPolynomial.eval (fun i => (c i : ℂ)) (P.map (algebraMap ℝ ℂ)))⁻¹) *
      linePolyMv P (fun i => (a i : ℂ)) (fun i => (c i : ℂ))
  let pε : ℝ → Polynomial ℂ := fun ε =>
    Polynomial.C ((MvPolynomial.eval (fun i => (c i : ℂ)) (P.map (algebraMap ℝ ℂ)))⁻¹) *
      linePolyMv P (fun i => (a i : ℂ) + ((ε : ℂ) * Complex.I) * (e i : ℂ)) (fun i => (c i : ℂ))
  have hp0_deg_le := linePolyMv_natDegree_le_and_coeff hP (fun i => (a i : ℂ)) (fun i => (c i : ℂ))
  have hp0_monic : p0.Monic :=
    Polynomial.monic_of_natDegree_le_of_coeff_eq_one d
      (le_trans (Polynomial.natDegree_C_mul_le _ _) hp0_deg_le.1)
      (by rw [Polynomial.coeff_C_mul, hp0_deg_le.2, inv_mul_cancel₀ hcC_ne])
  have hp0_deg : p0.natDegree = d :=
    le_antisymm (le_trans (Polynomial.natDegree_C_mul_le _ _) hp0_deg_le.1)
      (Polynomial.le_natDegree_of_ne_zero (by
        rw [Polynomial.coeff_C_mul, hp0_deg_le.2, inv_mul_cancel₀ hcC_ne]; exact one_ne_zero))
  have hpε_cont : ∀ j, Continuous (fun ε : ℝ => (pε ε).coeff j) := fun j => by
    simp_rw [pε, Polynomial.coeff_C_mul]
    have hcont := continuous_coeff_linePolyMv P
      (fun i => Complex.I * (e i : ℂ)) (fun i => (a i : ℂ)) (fun i => (c i : ℂ)) j
    refine continuous_const.mul (hcont.congr fun ε => ?_)
    congr 1
    have harg : (fun i => (ε : ℂ) * (Complex.I * (e i : ℂ)) + (a i : ℂ)) =
        fun i => (a i : ℂ) + ((ε : ℂ) * Complex.I) * (e i : ℂ) := by
      funext i; ring
    rw [harg]
  have hpε_zero : pε 0 = p0 := by
    simp [pε, p0]
  have hp0_ne : p0.eval t ≠ 0 := by
    refine TSPGap.zeroFree_of_approx_monic hp0_monic hp0_deg (fun δ hδ => ?_) ht
    have hev : ∀ᶠ n : ℕ in atTop,
        ∀ j ∈ range (d + 1), ‖(pε (((n + 1 : ℕ) : ℝ)⁻¹)).coeff j - p0.coeff j‖ < δ := by
      rw [eventually_all_finset]
      intro j _
      have hinv : Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ)⁻¹) atTop (nhds 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
      have hlim := ((hpε_cont j).tendsto 0).comp hinv
      rw [hpε_zero] at hlim
      have hmt := Metric.tendsto_nhds.mp hlim δ hδ
      simpa [dist_eq_norm] using hmt
    obtain ⟨n, hn⟩ := hev.exists
    set ε : ℝ := ((n + 1 : ℕ) : ℝ)⁻¹ with hε_def
    have hε_pos : 0 < ε := by positivity
    have hpε_deg_le := linePolyMv_natDegree_le_and_coeff hP
      (fun i => (a i : ℂ) + ((ε : ℂ) * Complex.I) * (e i : ℂ)) (fun i => (c i : ℂ))
    have hpε_monic : (pε ε).Monic :=
      Polynomial.monic_of_natDegree_le_of_coeff_eq_one d
        (le_trans (Polynomial.natDegree_C_mul_le _ _) hpε_deg_le.1)
        (by rw [Polynomial.coeff_C_mul, hpε_deg_le.2, inv_mul_cancel₀ hcC_ne])
    have hpε_deg : (pε ε).natDegree = d :=
      le_antisymm (le_trans (Polynomial.natDegree_C_mul_le _ _) hpε_deg_le.1)
        (Polynomial.le_natDegree_of_ne_zero (by
          rw [Polynomial.coeff_C_mul, hpε_deg_le.2, inv_mul_cancel₀ hcC_ne]; exact one_ne_zero))
    refine ⟨pε ε, hpε_monic, hpε_deg, fun j => ?_, fun w hw => ?_⟩
    · by_cases hj : j ≤ d
      · exact hn j (mem_range.mpr (Nat.lt_succ_of_le hj))
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hpε_deg]; omega),
          Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hp0_deg]; omega),
          sub_self, norm_zero]
        exact hδ
    · simp only [pε, Polynomial.eval_mul, Polynomial.eval_C, eval_linePolyMv]
      refine mul_ne_zero (inv_ne_zero hcC_ne) ?_
      have harg : (fun i => (a i : ℂ) + ((ε : ℂ) * Complex.I) * (e i : ℂ) + w * (c i : ℂ)) =
          fun i => (ε : ℂ) * (((a i / ε : ℝ) : ℂ) + Complex.I * (e i : ℂ) +
            (w / (ε : ℂ)) * (c i : ℂ)) := by
        funext i
        have hεC : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hε_pos.ne'
        push_cast
        field_simp [hεC]
      rw [harg, hscale]
      refine mul_ne_zero (pow_ne_zero d (Complex.ofReal_ne_zero.mpr hε_pos.ne')) ?_
      refine hshift (fun i => a i / ε) (w / (ε : ℂ)) ?_
      rw [Complex.div_ofReal_im]
      exact (div_pos hw hε_pos).le
  intro h0
  exact hp0_ne (by simp [p0, eval_linePolyMv, h0])

end MetricTSP
