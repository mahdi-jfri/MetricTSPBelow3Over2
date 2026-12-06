module

public import MetricTSP.Cited.MaxEntropy
public import MetricTSP.Cited.StronglyRayleigh

import MetricTSP.Cited.Proofs.BridgeSR
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# General multivariate Hurwitz theorem and elementary SR closures

Proves:
* `srLimitClosed : SRLimitClosed` (pointwise limits of strongly Rayleigh probability measures are
  strongly Rayleigh, without any homogeneity assumption);
* `srClosedProjection : SRClosedProjection`;
* `srClosedMaxCard : SRClosedMaxCard`;
* `srClosedCondIn : SRClosedCondIn`;
* `srClosedCondOut : SRClosedCondOut`.

All five follow from a single univariate Hurwitz lemma (`eval_zero_ne_zero_of_tendsto_poly`)
proved via Mathlib's maximum modulus principle (`Complex.norm_le_of_forall_mem_frontier_norm_le`)
applied to `(q_n)⁻¹` on a small disk around `0`.
-/

public section

namespace MetricTSP

open Finset Filter Topology

/-! ### Univariate Hurwitz theorem for polynomials -/

/-- **Univariate Hurwitz theorem for polynomials**: if `q : Polynomial ℂ` is nonzero, `qn` is a
sequence of polynomials of degree at most `N` whose coefficients converge to those of `q`, and
each `qn n` has no zero on `Metric.closedBall 0 R` (`0 < R`), then `q.eval 0 ≠ 0`. -/
private theorem eval_zero_ne_zero_of_tendsto_poly {N : ℕ} {q : Polynomial ℂ} {qn : ℕ → Polynomial ℂ}
    {R : ℝ} (hR : 0 < R) (hq_ne : q ≠ 0)
    (hdeg : ∀ n, (qn n).natDegree ≤ N) (hq_deg : q.natDegree ≤ N)
    (hlim : ∀ j, Tendsto (fun n => (qn n).coeff j) atTop (nhds (q.coeff j)))
    (hzeroFree : ∀ n, ∀ t ∈ Metric.closedBall (0 : ℂ) R, (qn n).eval t ≠ 0) :
    q.eval 0 ≠ 0 := by
  classical
  intro hq0
  -- Choose `r ∈ (0, R)` avoiding the finitely many norms of roots of `q`.
  let rootNorms : Set ℝ := ((q.roots.toFinset.image fun z => ‖z‖ : Finset ℝ) : Set ℝ)
  have hfin : rootNorms.Finite := Finset.finite_toSet _
  have hdiff_ne : (Set.Ioo (0 : ℝ) R \ rootNorms).Nonempty :=
    ((Set.Ioo_infinite hR).sdiff hfin).nonempty
  obtain ⟨r, ⟨hr0, hrR⟩, hr_not⟩ := hdiff_ne
  have hq_sphere_ne : ∀ t ∈ Metric.sphere (0 : ℂ) r, q.eval t ≠ 0 := by
    intro t ht hev
    have hmem : t ∈ q.roots := (Polynomial.mem_roots hq_ne).mpr hev
    have hnorm : ‖t‖ = r := by simpa [Metric.mem_sphere] using ht
    apply hr_not
    simp only [rootNorms, Finset.mem_coe, Finset.mem_image, Multiset.mem_toFinset]
    exact ⟨t, hmem, hnorm⟩
  -- `‖q.eval t‖` achieves a positive minimum `m` on the compact sphere `sphere 0 r`.
  have hsphere_ne : (Metric.sphere (0 : ℂ) r).Nonempty :=
    ⟨(r : ℂ), by simp [abs_of_pos hr0]⟩
  have hcont_norm : Continuous (fun t : ℂ => ‖q.eval t‖) :=
    continuous_norm.comp q.continuous
  obtain ⟨t₀, ht₀_mem, ht₀_min⟩ :=
    (isCompact_sphere (0 : ℂ) r).exists_isMinOn hsphere_ne hcont_norm.continuousOn
  set m : ℝ := ‖q.eval t₀‖ with hm_def
  have hm_pos : 0 < m := norm_pos_iff.mpr (hq_sphere_ne t₀ ht₀_mem)
  -- Uniform error bound on `closedBall 0 r`.
  let E : ℕ → ℝ := fun n => ∑ j ∈ range (N + 1), ‖(qn n).coeff j - q.coeff j‖ * r ^ j
  have hE_le : ∀ n, ∀ t ∈ Metric.closedBall (0 : ℂ) r, ‖(qn n).eval t - q.eval t‖ ≤ E n := by
    intro n t ht
    have ht_norm : ‖t‖ ≤ r := by simpa [Metric.mem_closedBall] using ht
    have hsub : (qn n).eval t - q.eval t =
        ∑ j ∈ range (N + 1), ((qn n).coeff j - q.coeff j) * t ^ j := by
      rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (hdeg n)),
        Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hq_deg), ← sum_sub_distrib]
      refine sum_congr rfl fun j _ => by ring
    rw [hsub]
    calc ‖∑ j ∈ range (N + 1), ((qn n).coeff j - q.coeff j) * t ^ j‖
        ≤ ∑ j ∈ range (N + 1), ‖((qn n).coeff j - q.coeff j) * t ^ j‖ := norm_sum_le _ _
      _ = ∑ j ∈ range (N + 1), ‖(qn n).coeff j - q.coeff j‖ * ‖t‖ ^ j := by
            refine sum_congr rfl fun j _ => by rw [norm_mul, norm_pow]
      _ ≤ ∑ j ∈ range (N + 1), ‖(qn n).coeff j - q.coeff j‖ * r ^ j :=
            sum_le_sum fun j _ =>
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg t) ht_norm j) (norm_nonneg _)
  have hE_lim : Tendsto E atTop (nhds 0) := by
    have h0 : (0 : ℝ) = ∑ _j ∈ range (N + 1), (0 : ℝ) := by simp
    rw [h0]
    refine tendsto_finsetSum _ fun j _ => ?_
    have hsub : Tendsto (fun n => ‖(qn n).coeff j - q.coeff j‖) atTop (nhds 0) := by
      have := (hlim j).sub (tendsto_const_nhds (x := q.coeff j))
      rw [sub_self] at this
      simpa using this.norm
    simpa using hsub.mul_const (r ^ j)
  have h0_lim : Tendsto (fun n => ‖(qn n).eval 0‖) atTop (nhds 0) := by
    have h := hlim 0
    simp only [Polynomial.coeff_zero_eq_eval_zero, hq0] at h
    simpa using h.norm
  have hev1 : ∀ᶠ n in atTop, E n < m / 2 :=
    hE_lim.eventually (gt_mem_nhds (by linarith))
  have hev2 : ∀ᶠ n in atTop, ‖(qn n).eval 0‖ < m / 2 :=
    h0_lim.eventually (gt_mem_nhds (by linarith))
  obtain ⟨n, hEn, h0n⟩ := (hev1.and hev2).exists
  -- Apply the maximum modulus principle to `f(t) = ((qn n).eval t)⁻¹` on `ball 0 r`.
  let f : ℂ → ℂ := fun t => ((qn n).eval t)⁻¹
  have hsub_R : closure (Metric.ball (0 : ℂ) r) ⊆ Metric.closedBall (0 : ℂ) R :=
    Set.Subset.trans Metric.closure_ball_subset_closedBall (Metric.closedBall_subset_closedBall hrR.le)
  have hdiff : DiffContOnCl ℂ f (Metric.ball (0 : ℂ) r) := by
    have hdon : DifferentiableOn ℂ f (closure (Metric.ball (0 : ℂ) r)) := fun t ht =>
      ((Polynomial.differentiable (qn n) t).inv (hzeroFree n t (hsub_R ht))).differentiableWithinAt
    exact ⟨hdon.mono subset_closure, hdon.continuousOn⟩
  have hfront : ∀ t ∈ frontier (Metric.ball (0 : ℂ) r), ‖f t‖ ≤ (m / 2)⁻¹ := by
    intro t ht
    have ht_cb : t ∈ Metric.closedBall (0 : ℂ) r := Metric.closure_ball_subset_closedBall ht.1
    have ht_not : t ∉ Metric.ball (0 : ℂ) r := by
      have := ht.2
      rwa [Metric.isOpen_ball.interior_eq] at this
    have ht_sph : t ∈ Metric.sphere (0 : ℂ) r := by
      rw [Metric.mem_sphere, dist_zero_right]
      rw [Metric.mem_closedBall, dist_zero_right] at ht_cb
      rw [Metric.mem_ball, dist_zero_right, not_lt] at ht_not
      exact le_antisymm ht_cb ht_not
    have hq_ge : m ≤ ‖q.eval t‖ := isMinOn_iff.mp ht₀_min t ht_sph
    have hdiff_le : ‖(qn n).eval t - q.eval t‖ ≤ E n := hE_le n t ht_cb
    have htri : ‖q.eval t‖ - ‖(qn n).eval t‖ ≤ ‖(qn n).eval t - q.eval t‖ := by
      have := norm_sub_norm_le (q.eval t) ((qn n).eval t)
      rwa [norm_sub_rev] at this
    have hqn_ge : m / 2 < ‖(qn n).eval t‖ := by linarith
    dsimp only [f]
    rw [norm_inv]
    exact (inv_le_inv₀ (by linarith) (by linarith)).mpr hqn_ge.le
  have hmax := Complex.norm_le_of_forall_mem_frontier_norm_le Metric.isBounded_ball hdiff hfront
    (subset_closure (Metric.mem_ball_self hr0))
  dsimp only [f] at hmax
  rw [norm_inv] at hmax
  have hpos0 : 0 < ‖(qn n).eval 0‖ :=
    norm_pos_iff.mpr (hzeroFree n 0 (Metric.mem_closedBall_self hR.le))
  have hge0 : m / 2 ≤ ‖(qn n).eval 0‖ := (inv_le_inv₀ hpos0 (by linarith)).mp hmax
  linarith

/-! ### Line polynomial of a measure -/

/-- The univariate polynomial `∑ S, w S * ∏ e ∈ S, (c e * X + z e)`. -/
private noncomputable def linePoly {ι : Type*} [Fintype ι] (w : Finset ι → ℝ)
    (c z : ι → ℂ) : Polynomial ℂ :=
  ∑ S : Finset ι,
    Polynomial.C (w S : ℂ) * ∏ e ∈ S, (Polynomial.C (c e) * Polynomial.X + Polynomial.C (z e))

private theorem eval_linePoly {ι : Type*} [Fintype ι] (w : Finset ι → ℝ)
    (c z : ι → ℂ) (t : ℂ) :
    (linePoly w c z).eval t = genPoly w (fun e => c e * t + z e) := by
  unfold linePoly genPoly
  rw [Polynomial.eval_finsetSum]
  refine sum_congr rfl fun S _ => ?_
  rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod]
  congr 1
  exact prod_congr rfl fun e _ => by simp

private theorem natDegree_prod_linear_le {ι : Type*} (S : Finset ι) (c z : ι → ℂ) :
    (∏ e ∈ S, (Polynomial.C (c e) * Polynomial.X + Polynomial.C (z e))).natDegree ≤ S.card := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [prod_insert ha, card_insert_of_notMem ha]
    refine le_trans (Polynomial.natDegree_mul_le) ?_
    have h1 : (Polynomial.C (c a) * Polynomial.X + Polynomial.C (z a)).natDegree ≤ 1 := by
      refine le_trans (Polynomial.natDegree_add_le _ _) ?_
      rw [Polynomial.natDegree_C, max_eq_left (Nat.zero_le _)]
      refine le_trans (Polynomial.natDegree_C_mul_le _ _) ?_
      simp
    omega

private theorem natDegree_linePoly_le {ι : Type*} [Fintype ι] (w : Finset ι → ℝ)
    (c z : ι → ℂ) : (linePoly w c z).natDegree ≤ Fintype.card ι := by
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun S _ => ?_
  refine le_trans (Polynomial.natDegree_C_mul_le _ _) ?_
  exact le_trans (natDegree_prod_linear_le S c z) (card_le_univ S)

/-- For any probability measure `μ` supported on `F`, the line polynomial with
`c e = if e ∈ F then 1 else 0` is nonzero: its top cardinality coefficient is strictly positive. -/
private theorem linePoly_ne_zero_of_isProbMeasure {ι : Type*} [Fintype ι] [DecidableEq ι]
    {μ : Finset ι → ℝ} {F : Finset ι} (hprob : IsProbMeasure μ)
    (hsupp : ∀ S, μ S ≠ 0 → S ⊆ F) (z : ι → ℂ) :
    linePoly μ (fun e => if e ∈ F then 1 else 0) z ≠ 0 := by
  classical
  let supp : Finset (Finset ι) := univ.filter fun S => μ S ≠ 0
  have hsupp_ne : supp.Nonempty := by
    by_contra hemp
    rw [not_nonempty_iff_eq_empty] at hemp
    have h0 : ∑ S : Finset ι, μ S = 0 := sum_eq_zero fun S _ => by
      by_contra hne
      have : S ∈ supp := mem_filter.mpr ⟨mem_univ S, hne⟩
      rw [hemp] at this
      exact notMem_empty S this
    linarith [hprob.2]
  obtain ⟨S₀, hS₀_mem, hS₀_max⟩ := exists_max_image supp Finset.card hsupp_ne
  set d := S₀.card with hd_def
  intro hzero
  have hcoeff := congrArg (fun p : Polynomial ℂ => p.coeff d) hzero
  rw [Polynomial.coeff_zero, linePoly, Polynomial.finsetSum_coeff] at hcoeff
  have hterm : ∀ S : Finset ι,
      (Polynomial.C (μ S : ℂ) *
        ∏ e ∈ S, (Polynomial.C (if e ∈ F then (1 : ℂ) else 0) * Polynomial.X +
          Polynomial.C (z e))).coeff d =
      if S.card = d then (μ S : ℂ) else 0 := by
    intro S
    by_cases hμ0 : μ S = 0
    · simp [hμ0]
    · have hSF : S ⊆ F := hsupp S hμ0
      have hprod_eq :
          ∏ e ∈ S, (Polynomial.C (if e ∈ F then (1 : ℂ) else 0) * Polynomial.X +
            Polynomial.C (z e)) =
          ∏ e ∈ S, (Polynomial.X + Polynomial.C (z e)) := by
        refine prod_congr rfl fun e he => ?_
        simp [hSF he]
      rw [hprod_eq, Polynomial.coeff_C_mul]
      have hmonic : (∏ e ∈ S, (Polynomial.X + Polynomial.C (z e))).Monic :=
        Polynomial.monic_prod_of_monic _ _ fun e _ => Polynomial.monic_X_add_C (z e)
      have hdeg : (∏ e ∈ S, (Polynomial.X + Polynomial.C (z e))).natDegree = S.card := by
        rw [Polynomial.natDegree_prod_of_monic _ _ fun e _ => Polynomial.monic_X_add_C (z e)]
        simp
      have hSle : S.card ≤ d := hS₀_max S (mem_filter.mpr ⟨mem_univ S, hμ0⟩)
      by_cases hcard : S.card = d
      · simp only [hcard, ↓reduceIte]
        have hlc := hmonic.coeff_natDegree
        rw [hdeg, hcard] at hlc
        rw [hlc, mul_one]
      · simp only [hcard, ↓reduceIte]
        have hlt : (∏ e ∈ S, (Polynomial.X + Polynomial.C (z e))).natDegree < d := by
          rw [hdeg]; omega
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt hlt, mul_zero]
  rw [sum_congr rfl fun S _ => hterm S] at hcoeff
  have hcast : ((∑ S : Finset ι, if S.card = d then μ S else 0 : ℝ) : ℂ) = 0 := by
    rw [Complex.ofReal_sum]
    have hceq : ∑ S : Finset ι, ((if S.card = d then μ S else 0 : ℝ) : ℂ) =
        ∑ S : Finset ι, if S.card = d then (μ S : ℂ) else 0 :=
      sum_congr rfl fun S _ => by split_ifs <;> simp
    rw [hceq, hcoeff]
  have hreal : (∑ S : Finset ι, if S.card = d then μ S else 0) = 0 :=
    Complex.ofReal_eq_zero.mp hcast
  have hS₀_pos : 0 < μ S₀ :=
    lt_of_le_of_ne (hprob.1 S₀) (Ne.symm (mem_filter.mp hS₀_mem).2)
  have hsum_pos : 0 < ∑ S : Finset ι, if S.card = d then μ S else 0 := by
    refine lt_of_lt_of_le hS₀_pos ?_
    have hle := single_le_sum (f := fun S : Finset ι => if S.card = d then μ S else 0)
      (fun S _ => by split_ifs <;> [exact hprob.1 S; exact le_rfl]) (mem_univ S₀)
    simpa [hd_def] using hle
  linarith

/-! ### `SRLimitClosed` -/

/-- Universe-polymorphic form of `SRLimitClosed`. -/
private theorem srLimitClosed_univ {ι : Type*} [Fintype ι] [DecidableEq ι]
    {seq : ℕ → Finset ι → ℝ} {μ : Finset ι → ℝ}
    (hprob : IsProbMeasure μ) (hseq_SR : ∀ n, IsStronglyRayleigh (seq n))
    (hlim : ∀ S, Tendsto (fun n => seq n S) atTop (nhds (μ S))) :
    IsStronglyRayleigh μ := by
  intro z hz
  rcases isEmpty_or_nonempty ι with hι | hι
  · have hgen : genPoly μ z = (1 : ℂ) := by
      unfold genPoly
      have huniv : (univ : Finset (Finset ι)) = {∅} := by
        ext S
        simp only [mem_univ, mem_singleton, true_iff]
        exact Finset.eq_empty_of_isEmpty S
      have hμ0 : μ ∅ = 1 := by
        have := hprob.2
        rw [huniv, sum_singleton] at this
        exact this
      rw [huniv, sum_singleton, hμ0]
      simp
    rw [hgen]
    exact one_ne_zero
  · obtain ⟨e₀, -, hmin⟩ := exists_min_image (univ : Finset ι) (fun e => (z e).im) univ_nonempty
    set R : ℝ := (z e₀).im / 2 with hR_def
    have hR_pos : 0 < R := half_pos (hz e₀)
    let c : ι → ℂ := fun _ => 1
    have hq_ne : linePoly μ c z ≠ 0 := by
      have hc : c = fun e => if e ∈ (univ : Finset ι) then (1 : ℂ) else 0 := by
        funext e; simp [c]
      rw [hc]
      exact linePoly_ne_zero_of_isProbMeasure hprob (fun S _ => subset_univ S) z
    have hcoeff_lim : ∀ j,
        Tendsto (fun n => (linePoly (seq n) c z).coeff j) atTop
          (nhds ((linePoly μ c z).coeff j)) := by
      intro j
      simp only [linePoly, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul]
      refine tendsto_finsetSum _ fun S _ => ?_
      exact ((Complex.continuous_ofReal.tendsto (μ S)).comp (hlim S)).mul_const _
    have hzf : ∀ n, ∀ t ∈ Metric.closedBall (0 : ℂ) R, (linePoly (seq n) c z).eval t ≠ 0 := by
      intro n t ht
      rw [eval_linePoly]
      refine hseq_SR n (fun e => c e * t + z e) fun e => ?_
      have ht_le : ‖t‖ ≤ R := by simpa [Metric.mem_closedBall] using ht
      have htim : |t.im| ≤ R := le_trans (Complex.abs_im_le_norm t) ht_le
      have hge : (z e₀).im ≤ (z e).im := hmin e (mem_univ e)
      have ht_neg : -R ≤ t.im := (abs_le.mp htim).1
      simp only [c, one_mul, Complex.add_im]
      linarith
    have h0 := eval_zero_ne_zero_of_tendsto_poly hR_pos hq_ne
      (fun n => natDegree_linePoly_le (seq n) c z) (natDegree_linePoly_le μ c z)
      hcoeff_lim hzf
    rw [eval_linePoly] at h0
    simpa [c] using h0

/-- Proof of `SRLimitClosed`: pointwise limits of strongly Rayleigh probability measures are
strongly Rayleigh. -/
theorem srLimitClosed : SRLimitClosed :=
  fun _ _ _ _ _ hprob _ hseq_SR hlim => srLimitClosed_univ hprob hseq_SR hlim

/-! ### `SRClosedProjection` -/

/-- Proof of `SRClosedProjection` (`[BBL09]`): strongly Rayleigh probability measures are closed
under projection onto any subset `F`. -/
theorem srClosedProjection : SRClosedProjection := by
  classical
  intro ι _ _ μ F hprob hSR z hz
  rcases isEmpty_or_nonempty ι with hι | hι
  · have hproj_prob := isProbMeasure_projection hprob F
    have hgen : genPoly (projection μ F) z = (1 : ℂ) := by
      unfold genPoly
      have huniv : (univ : Finset (Finset ι)) = {∅} := by
        ext S
        simp only [mem_univ, mem_singleton, true_iff]
        exact Finset.eq_empty_of_isEmpty S
      have h1 : projection μ F ∅ = 1 := by
        have := hproj_prob.2
        rw [huniv, sum_singleton] at this
        exact this
      rw [huniv, sum_singleton, h1]
      simp
    rw [hgen]
    exact one_ne_zero
  · obtain ⟨e₀, -, hmin⟩ := exists_min_image (univ : Finset ι) (fun e => (z e).im) univ_nonempty
    set R : ℝ := (z e₀).im / 2 with hR_def
    have hR_pos : 0 < R := half_pos (hz e₀)
    let c : ι → ℂ := fun e => if e ∈ F then 1 else 0
    let z0 : ι → ℂ := fun e => if e ∈ F then z e else 1
    let zn : ℕ → ι → ℂ := fun n e =>
      if e ∈ F then z e else 1 + Complex.I * Complex.ofReal (((n + 1 : ℕ) : ℝ)⁻¹)
    have hq_eq : linePoly μ c z0 = linePoly (projection μ F) c z := by
      apply Polynomial.funext
      intro t
      rw [eval_linePoly, eval_linePoly, genPoly_projection]
      unfold genPoly
      refine sum_congr rfl fun S _ => ?_
      congr 1
      refine prod_congr rfl fun e _ => ?_
      by_cases he : e ∈ F <;> simp [c, z0, he]
    have hproj_prob := isProbMeasure_projection hprob F
    have hproj_supp : ∀ A, projection μ F A ≠ 0 → A ⊆ F := by
      intro A hne
      by_contra hnot
      exact hne (by simp [projection, hnot])
    have hq_ne : linePoly μ c z0 ≠ 0 := by
      rw [hq_eq]
      exact linePoly_ne_zero_of_isProbMeasure hproj_prob hproj_supp z
    have hzn_lim : ∀ e, Tendsto (fun n => zn n e) atTop (nhds (z0 e)) := by
      intro e
      by_cases he : e ∈ F
      · simp only [zn, z0, he, ↓reduceIte]
        exact tendsto_const_nhds
      · simp only [zn, z0, he, ↓reduceIte]
        have hinv : Tendsto (fun n : ℕ => Complex.ofReal (((n + 1 : ℕ) : ℝ)⁻¹)) atTop (nhds 0) := by
          have hr : Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ)⁻¹) atTop (nhds 0) :=
            tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
          have hc := (Complex.continuous_ofReal.tendsto 0).comp hr
          simpa [Function.comp_def] using hc
        have hmul := (tendsto_const_nhds (x := (1 : ℂ))).add (hinv.const_mul Complex.I)
        simpa using hmul
    -- Coefficient convergence: each factor `C (c e) * X + C (zn n e)` has convergent coefficients.
    have hcoeff_prod_lim : ∀ (S : Finset ι) (j : ℕ),
        Tendsto (fun n => (∏ e ∈ S, (Polynomial.C (c e) * Polynomial.X +
            Polynomial.C (zn n e))).coeff j) atTop
          (nhds ((∏ e ∈ S, (Polynomial.C (c e) * Polynomial.X +
            Polynomial.C (z0 e))).coeff j)) := by
      intro S
      induction S using Finset.induction_on with
      | empty =>
        intro j
        simp only [prod_empty]
        exact tendsto_const_nhds
      | insert a s ha ih =>
        intro j
        simp only [prod_insert ha, Polynomial.coeff_mul]
        refine tendsto_finsetSum _ fun p _ => ?_
        have hfac : Tendsto (fun n => (Polynomial.C (c a) * Polynomial.X +
            Polynomial.C (zn n a)).coeff p.1) atTop
            (nhds ((Polynomial.C (c a) * Polynomial.X +
              Polynomial.C (z0 a)).coeff p.1)) := by
          cases p.1 with
          | zero => simpa using hzn_lim a
          | succ k =>
            cases k with
            | zero => simp
            | succ m => simp
        exact hfac.mul (ih p.2)
    have hcoeff_lim : ∀ j,
        Tendsto (fun n => (linePoly μ c (zn n)).coeff j) atTop
          (nhds ((linePoly μ c z0).coeff j)) := by
      intro j
      simp only [linePoly, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul]
      refine tendsto_finsetSum _ fun S _ => ?_
      exact (hcoeff_prod_lim S j).const_mul (μ S : ℂ)
    have hzf : ∀ n, ∀ t ∈ Metric.closedBall (0 : ℂ) R, (linePoly μ c (zn n)).eval t ≠ 0 := by
      intro n t ht
      rw [eval_linePoly]
      refine hSR (fun e => c e * t + zn n e) fun e => ?_
      by_cases he : e ∈ F
      · have ht_le : ‖t‖ ≤ R := by simpa [Metric.mem_closedBall] using ht
        have htim : |t.im| ≤ R := le_trans (Complex.abs_im_le_norm t) ht_le
        have hge : (z e₀).im ≤ (z e).im := hmin e (mem_univ e)
        have ht_neg : -R ≤ t.im := (abs_le.mp htim).1
        simp only [c, zn, he, ↓reduceIte, one_mul, Complex.add_im]
        linarith
      · simp only [c, zn, he, ↓reduceIte, zero_mul, zero_add, Complex.add_im, Complex.one_im,
          Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
          one_mul]
        positivity
    have h0 := eval_zero_ne_zero_of_tendsto_poly hR_pos hq_ne
      (fun n => natDegree_linePoly_le μ c (zn n)) (natDegree_linePoly_le μ c z0)
      hcoeff_lim hzf
    rw [hq_eq, eval_linePoly] at h0
    simpa [c] using h0

/-! ### Tilting closures: `SRClosedMaxCard`, `SRClosedCondIn`, `SRClosedCondOut` -/

/-- General exponential tilting along a nonnegative integer weight `w : ι → ℕ` isolates the
maximum-cost face `w(S) = k` as a limit of positive coordinate scalings, hence preserves
`IsStronglyRayleigh`. -/
private theorem isStronglyRayleigh_cond_maxCost {ι : Type*} [Fintype ι] [DecidableEq ι]
    {μ : Finset ι → ℝ} (hprob : IsProbMeasure μ) (hSR : IsStronglyRayleigh μ)
    (w : ι → ℕ) (k : ℕ)
    (hmax : ∀ S, μ S ≠ 0 → (∑ e ∈ S, w e) ≤ k)
    (hpos : 0 < prob μ fun S => (∑ e ∈ S, w e) = k) :
    IsStronglyRayleigh (cond μ fun S => (∑ e ∈ S, w e) = k) := by
  classical
  let cost : Finset ι → ℕ := fun S => ∑ e ∈ S, w e
  let P : Finset ι → Prop := fun S => cost S = k
  let unnorm : ℕ → Finset ι → ℝ := fun n S =>
    μ S * (((n + 1 : ℕ) : ℝ) ^ (cost S)) / (((n + 1 : ℕ) : ℝ) ^ k)
  let Z : ℕ → ℝ := fun n => ∑ S : Finset ι, unnorm n S
  have htn_pos : ∀ n : ℕ, (0 : ℝ) < (n + 1 : ℕ) := fun n => by positivity
  have hunnorm_nn : ∀ n S, 0 ≤ unnorm n S := fun n S =>
    div_nonneg (mul_nonneg (hprob.1 S) (pow_nonneg (htn_pos n).le _))
      (pow_nonneg (htn_pos n).le _)
  have hunnorm_lim : ∀ S, Tendsto (fun n => unnorm n S) atTop
      (nhds (if P S then μ S else 0)) := by
    intro S
    by_cases hμ0 : μ S = 0
    · simp only [unnorm, hμ0, zero_mul, zero_div, ite_self]
      exact tendsto_const_nhds
    · have hle : cost S ≤ k := hmax S hμ0
      by_cases hPS : P S
      · simp only [unnorm, hPS, ↓reduceIte]
        have hconst : (fun n : ℕ => μ S * ((n + 1 : ℕ) : ℝ) ^ cost S / ((n + 1 : ℕ) : ℝ) ^ k) =
            fun _ => μ S := by
          funext n
          rw [show cost S = k from hPS, mul_div_cancel_right₀ _ (pow_ne_zero k (htn_pos n).ne')]
        rw [hconst]
        exact tendsto_const_nhds
      · simp only [hPS, ↓reduceIte]
        have hlt : cost S < k := lt_of_le_of_ne hle hPS
        have heq : (fun n : ℕ => unnorm n S) =
            fun n : ℕ => μ S * (((n + 1 : ℕ) : ℝ)⁻¹) ^ (k - cost S) := by
          funext n
          dsimp only [unnorm]
          have hpow : ((n + 1 : ℕ) : ℝ) ^ k =
              ((n + 1 : ℕ) : ℝ) ^ cost S * ((n + 1 : ℕ) : ℝ) ^ (k - cost S) := by
            rw [← pow_add, Nat.add_sub_cancel' hle]
          rw [hpow, inv_pow]
          have hne1 : ((n + 1 : ℕ) : ℝ) ^ cost S ≠ 0 := pow_ne_zero _ (htn_pos n).ne'
          have hne2 : ((n + 1 : ℕ) : ℝ) ^ (k - cost S) ≠ 0 := pow_ne_zero _ (htn_pos n).ne'
          field_simp [hne1, hne2]
        rw [heq]
        have hinv : Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ)⁻¹) atTop (nhds 0) :=
          tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
        have hpow_lim : Tendsto (fun n : ℕ => (((n + 1 : ℕ) : ℝ)⁻¹) ^ (k - cost S)) atTop
            (nhds 0) := by
          have := hinv.pow (k - cost S)
          rwa [zero_pow (by omega)] at this
        simpa using hpow_lim.const_mul (μ S)
  have hprob_eq : prob μ P = ∑ S : Finset ι, if P S then μ S else 0 := by
    unfold prob
    refine sum_congr rfl fun S _ => by by_cases h : P S <;> simp [h]
  have hZ_lim : Tendsto Z atTop (nhds (prob μ P)) := by
    rw [hprob_eq]
    exact tendsto_finsetSum _ fun S _ => hunnorm_lim S
  have hZ_pos : ∀ n, 0 < Z n := by
    intro n
    have hle : prob μ P ≤ Z n := by
      rw [hprob_eq]
      refine sum_le_sum fun S _ => ?_
      by_cases hPS : P S
      · simp only [hPS, ↓reduceIte, unnorm]
        rw [show cost S = k from hPS, mul_div_cancel_right₀ _ (pow_ne_zero k (htn_pos n).ne')]
      · simp only [hPS, ↓reduceIte]
        exact hunnorm_nn n S
    linarith
  let seq : ℕ → Finset ι → ℝ := fun n S => unnorm n S / Z n
  have hseq_SR : ∀ n, IsStronglyRayleigh (seq n) := by
    intro n
    have hscale : seq n = fun S =>
        (Z n * ((n + 1 : ℕ) : ℝ) ^ k)⁻¹ * (μ S * ∏ e ∈ S, ((n + 1 : ℕ) : ℝ) ^ (w e)) := by
      funext S
      dsimp only [seq, unnorm, cost]
      rw [Finset.prod_pow_eq_pow_sum]
      ring
    rw [hscale]
    exact isStronglyRayleigh_scale_mul hSR (fun e => pow_pos (htn_pos n) _)
      (inv_ne_zero (mul_ne_zero (hZ_pos n).ne' (pow_ne_zero k (htn_pos n).ne')))
  have hseq_lim : ∀ S, Tendsto (fun n => seq n S) atTop (nhds (cond μ P S)) := by
    intro S
    have hcond : cond μ P S = (if P S then μ S else 0) / prob μ P := by
      unfold cond
      by_cases h : P S <;> simp [h]
    rw [hcond]
    exact (hunnorm_lim S).div hZ_lim hpos.ne'
  exact srLimitClosed_univ (isProbMeasure_cond hprob hpos) hseq_SR hseq_lim

/-- Proof of `SRClosedMaxCard` (`[BBL09]`, remark at `preliminaries.tex:241`). -/
theorem srClosedMaxCard : SRClosedMaxCard := by
  classical
  intro ι _ _ μ F k hprob hSR hmax hpos
  let w : ι → ℕ := fun e => if e ∈ F then 1 else 0
  have hcost : ∀ S : Finset ι, (∑ e ∈ S, w e) = (S ∩ F).card := by
    intro S
    simp only [w, sum_boole, Nat.cast_id, filter_mem_eq_inter]
  have hcond_eq : cond μ (fun S => (S ∩ F).card = k) = cond μ (fun S => (∑ e ∈ S, w e) = k) := by
    simp_rw [hcost]
  rw [hcond_eq]
  exact isStronglyRayleigh_cond_maxCost hprob hSR w k
    (fun S hS => by rw [hcost]; exact hmax S hS)
    (by simpa [hcost] using hpos)

/-- Proof of `SRClosedCondIn` (`[BBL09]`): special case `F = {e}, k = 1` of `srClosedMaxCard`. -/
theorem srClosedCondIn : SRClosedCondIn := by
  classical
  intro ι _ _ μ e hprob hSR hpos
  have heqv : ∀ S : Finset ι, (e ∈ S) ↔ (S ∩ {e}).card = 1 := by
    intro S
    by_cases he : e ∈ S
    · simp [he]
    · simp [he, Finset.inter_singleton_of_notMem he]
  have hcond_eq : cond μ (fun S => e ∈ S) = cond μ (fun S => (S ∩ {e}).card = 1) := by
    simp_rw [heqv]
  rw [hcond_eq]
  refine srClosedMaxCard ι μ {e} 1 hprob hSR (fun S _ => ?_) ?_
  · exact le_trans (card_le_card inter_subset_right) (by simp)
  · simpa [marginal, heqv] using hpos

/-- Proof of `SRClosedCondOut` (`[BBL09]`): conditioning on `e ∉ S` via tilting `e` by `1/(n+1)`
and `srLimitClosed`. -/
theorem srClosedCondOut : SRClosedCondOut := by
  classical
  intro ι _ _ μ e hprob hSR hpos
  let P : Finset ι → Prop := fun S => e ∉ S
  let unnorm : ℕ → Finset ι → ℝ := fun n S =>
    if e ∈ S then μ S / ((n + 1 : ℕ) : ℝ) else μ S
  let Z : ℕ → ℝ := fun n => ∑ S : Finset ι, unnorm n S
  have htn_pos : ∀ n : ℕ, (0 : ℝ) < (n + 1 : ℕ) := fun n => by positivity
  have hunnorm_nn : ∀ n S, 0 ≤ unnorm n S := fun n S => by
    dsimp only [unnorm]
    split_ifs
    · exact div_nonneg (hprob.1 S) (htn_pos n).le
    · exact hprob.1 S
  have hunnorm_lim : ∀ S, Tendsto (fun n => unnorm n S) atTop
      (nhds (if P S then μ S else 0)) := by
    intro S
    by_cases he : e ∈ S
    · simp only [unnorm, P, he, not_true_eq_false, ↓reduceIte]
      have hinv : Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ)⁻¹) atTop (nhds 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
      simpa [div_eq_mul_inv] using hinv.const_mul (μ S)
    · simp only [unnorm, P, he, not_false_eq_true, ↓reduceIte]
      exact tendsto_const_nhds
  have hprob_eq : prob μ P = ∑ S : Finset ι, if P S then μ S else 0 := by
    unfold prob
    refine sum_congr rfl fun S _ => by by_cases h : P S <;> simp [h]
  have hZ_lim : Tendsto Z atTop (nhds (prob μ P)) := by
    rw [hprob_eq]
    exact tendsto_finsetSum _ fun S _ => hunnorm_lim S
  have hZ_pos : ∀ n, 0 < Z n := by
    intro n
    have hle : prob μ P ≤ Z n := by
      rw [hprob_eq]
      refine sum_le_sum fun S _ => ?_
      by_cases he : e ∈ S
      · simp only [P, he, not_true_eq_false, ↓reduceIte]
        exact hunnorm_nn n S
      · simp only [P, unnorm, he, not_false_eq_true, ↓reduceIte, le_rfl]
    linarith
  let seq : ℕ → Finset ι → ℝ := fun n S => unnorm n S / Z n
  have hseq_SR : ∀ n, IsStronglyRayleigh (seq n) := by
    intro n
    let c : ι → ℝ := fun i => if i = e then ((n + 1 : ℕ) : ℝ)⁻¹ else 1
    have hprod : ∀ S : Finset ι, (∏ i ∈ S, c i) =
        if e ∈ S then ((n + 1 : ℕ) : ℝ)⁻¹ else 1 := by
      intro S
      by_cases he : e ∈ S
      · rw [← mul_prod_erase S c he]
        simp only [he, ↓reduceIte]
        have h1 : c e = ((n + 1 : ℕ) : ℝ)⁻¹ := by simp [c]
        have h2 : ∏ i ∈ S.erase e, c i = 1 := prod_eq_one fun i hi => by
          simp [c, (mem_erase.mp hi).1]
        rw [h1, h2, mul_one]
      · simp only [he, ↓reduceIte]
        exact prod_eq_one fun i hi => by
          have hne : i ≠ e := fun h => he (h ▸ hi)
          simp [c, hne]
    have hscale : seq n = fun S => (Z n)⁻¹ * (μ S * ∏ i ∈ S, c i) := by
      funext S
      rw [hprod S]
      dsimp only [seq, unnorm]
      by_cases he : e ∈ S <;> simp [he, div_eq_mul_inv] <;> ring
    rw [hscale]
    exact isStronglyRayleigh_scale_mul hSR
      (fun i => by dsimp only [c]; split_ifs <;> [exact inv_pos.mpr (htn_pos n); exact one_pos])
      (inv_ne_zero (hZ_pos n).ne')
  have hseq_lim : ∀ S, Tendsto (fun n => seq n S) atTop (nhds (cond μ P S)) := by
    intro S
    have hcond : cond μ P S = (if P S then μ S else 0) / prob μ P := by
      unfold cond
      by_cases h : P S <;> simp [h]
    rw [hcond]
    exact (hunnorm_lim S).div hZ_lim hpos.ne'
  exact srLimitClosed_univ (isProbMeasure_cond hprob hpos) hseq_SR hseq_lim

end MetricTSP
