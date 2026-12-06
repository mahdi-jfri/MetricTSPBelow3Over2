module

public import MetricTSP.Cited.Proofs.BridgeSR
public import MetricTSP.Cited.Proofs.Garding
public import MetricTSP.Cited.Proofs.Polarize

import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Topology.Algebra.Polynomial

/-!
# Symmetric homogenization of strongly Rayleigh probability measures

Proves `exists_symHomog` ([BBL09, Theorem 4.2]): every strongly Rayleigh probability measure `μ` on
`2^ι` can be lifted to a fixed-rank-`d` strongly Rayleigh probability measure `symHomog μ d` on
`2^(ι ⊕ Fin d)` whose projection onto `ι` is `μ`.

This bridges arbitrary (non-homogeneous) strongly Rayleigh measures in `MetricTSP` to the
homogeneous (`FixedRankWeight`) theorems in `TSPGap`.
-/

@[expose] public section

namespace MetricTSP

open Finset Filter Topology

/-- The left component of a subset `T ⊆ ι ⊕ Fin d`. -/
noncomputable def leftPart {ι : Type*} [DecidableEq ι] {d : ℕ} (T : Finset (ι ⊕ Fin d)) :
    Finset ι :=
  T.preimage Sum.inl (fun _ _ _ _ h => Sum.inl.inj h)

/-- The right component of a subset `T ⊆ ι ⊕ Fin d`. -/
noncomputable def rightPart {ι : Type*} {d : ℕ} (T : Finset (ι ⊕ Fin d)) : Finset (Fin d) :=
  T.preimage Sum.inr (fun _ _ _ _ h => Sum.inr.inj h)

/-- The symmetric homogenization `μ^{sh}` of a measure `μ` at degree `d` on `ι ⊕ Fin d`:
each set `T = A ⊕ B` of total size `d` gets weight `μ A / C(d, |B|)`. -/
noncomputable def symHomog {ι : Type*} [DecidableEq ι] (μ : Finset ι → ℝ) (d : ℕ)
    (T : Finset (ι ⊕ Fin d)) : ℝ :=
  if T.card = d then μ (leftPart T) / (d.choose (rightPart T).card : ℝ) else 0

theorem disjSum_leftPart_rightPart {ι : Type*} [DecidableEq ι] {d : ℕ}
    (T : Finset (ι ⊕ Fin d)) : (leftPart T).disjSum (rightPart T) = T := by
  ext x
  cases x <;> simp [leftPart, rightPart]

theorem leftPart_disjSum {ι : Type*} [DecidableEq ι] {d : ℕ}
    (A : Finset ι) (B : Finset (Fin d)) : leftPart (A.disjSum B) = A := by
  ext x; simp [leftPart]

theorem rightPart_disjSum {ι : Type*} [DecidableEq ι] {d : ℕ}
    (A : Finset ι) (B : Finset (Fin d)) : rightPart (A.disjSum B) = B := by
  ext x; simp [rightPart]

theorem inter_univ_map_inl_eq_leftPart_map {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ℕ}
    (T : Finset (ι ⊕ Fin d)) :
    T ∩ (univ : Finset ι).map ⟨Sum.inl, Sum.inl_injective⟩ =
      (leftPart T).map ⟨Sum.inl, Sum.inl_injective⟩ := by
  ext x
  cases x with
  | inl e => simp [leftPart]
  | inr j => simp

private theorem sum_symHomog_fiber {ι : Type*} [Fintype ι] [DecidableEq ι]
    {μ : Finset ι → ℝ} {d : ℕ} (hcard : ∀ S, μ S ≠ 0 → S.card ≤ d)
    (f : Finset ι → ℝ) :
    ∑ T : Finset (ι ⊕ Fin d), symHomog μ d T * f (leftPart T) = ∑ A : Finset ι, μ A * f A := by
  classical
  have hbij : ∑ T : Finset (ι ⊕ Fin d), symHomog μ d T * f (leftPart T) =
      ∑ A : Finset ι, ∑ B : Finset (Fin d), symHomog μ d (A.disjSum B) * f A := by
    rw [← sum_product']
    refine sum_bij (fun T _ => (leftPart T, rightPart T))
      (fun _ _ => mem_univ _)
      (fun T₁ _ T₂ _ h => by
        rw [Prod.mk.injEq] at h
        rw [← disjSum_leftPart_rightPart T₁, ← disjSum_leftPart_rightPart T₂, h.1, h.2])
      (fun p _ => ⟨p.1.disjSum p.2, mem_univ _,
        Prod.ext (leftPart_disjSum p.1 p.2) (rightPart_disjSum p.1 p.2)⟩)
      (fun T _ => by simp only [disjSum_leftPart_rightPart])
  rw [hbij]
  refine sum_congr rfl fun A _ => ?_
  by_cases hμ0 : μ A = 0
  · simp [symHomog, leftPart_disjSum, hμ0]
  · have hAd : A.card ≤ d := hcard A hμ0
    have hinner : ∑ B : Finset (Fin d), symHomog μ d (A.disjSum B) * f A =
        ∑ B ∈ (univ : Finset (Fin d)).powersetCard (d - A.card),
          (μ A / (d.choose (d - A.card) : ℝ)) * f A := by
      rw [← sum_filter_add_sum_filter_not (univ : Finset (Finset (Fin d)))
        (fun B => B.card = d - A.card)]
      have hzero : ∑ B ∈ univ.filter (fun B : Finset (Fin d) => ¬ B.card = d - A.card),
          symHomog μ d (A.disjSum B) * f A = 0 :=
        sum_eq_zero fun B hB => by
          have hne : B.card ≠ d - A.card := (mem_filter.mp hB).2
          have hc : (A.disjSum B).card ≠ d := by rw [card_disjSum]; omega
          simp only [symHomog, hc, ↓reduceIte, zero_mul]
      rw [hzero, add_zero]
      have hset : univ.filter (fun B : Finset (Fin d) => B.card = d - A.card) =
          (univ : Finset (Fin d)).powersetCard (d - A.card) := by
        ext B; simp [mem_powersetCard]
      rw [hset]
      refine sum_congr rfl fun B hB => ?_
      have hBc : B.card = d - A.card := (mem_powersetCard.mp hB).2
      have hc : (A.disjSum B).card = d := by rw [card_disjSum]; omega
      simp [symHomog, hc, leftPart_disjSum, rightPart_disjSum, hBc]
    rw [hinner, sum_const, card_powersetCard, card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hch_ne : (d.choose (d - A.card) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.choose_pos (Nat.sub_le d A.card)).ne'
    field_simp [hch_ne]

/-- **Borcea–Brändén–Liggett Theorem 4.2 (Symmetric Homogenization)**: every strongly Rayleigh
probability measure `μ` on `2^ι` admits a degree `d` and a fixed-rank-`d` strongly Rayleigh
probability measure `symHomog μ d` on `2^(ι ⊕ Fin d)` whose projection onto `ι` is `μ`. -/
theorem exists_symHomog {ι : Type*} [Fintype ι] [DecidableEq ι]
    {μ : Finset ι → ℝ} (hprob : IsProbMeasure μ) (hSR : IsStronglyRayleigh μ) :
    ∃ d : ℕ, (∀ S, μ S ≠ 0 → S.card ≤ d) ∧
      TSPGap.WeightNonneg (symHomog μ d) ∧
      TSPGap.FixedRankWeight d (symHomog μ d) ∧
      TSPGap.totalMass (symHomog μ d) = 1 ∧
      TSPGap.IsRealStable (TSPGap.genPoly (symHomog μ d)) ∧
      (∀ f : Finset ι → ℝ,
        ∑ T : Finset (ι ⊕ Fin d), symHomog μ d T * f (leftPart T) = ∑ A : Finset ι, μ A * f A) := by
  classical
  -- Choose `d` as the maximum cardinality in the support of `μ`.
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
  have hcard : ∀ S, μ S ≠ 0 → S.card ≤ d := fun S hS =>
    hS₀_max S (mem_filter.mpr ⟨mem_univ S, hS⟩)
  have hnn : TSPGap.WeightNonneg (symHomog μ d) := by
    intro T
    unfold symHomog
    split_ifs
    · exact div_nonneg (hprob.1 _) (Nat.cast_nonneg _)
    · exact le_rfl
  have hrank : TSPGap.FixedRankWeight d (symHomog μ d) := by
    intro T hT
    unfold symHomog at hT
    by_contra hc
    simp only [hc, ↓reduceIte] at hT
    exact hT rfl
  have hfib := sum_symHomog_fiber hcard
  have htot : TSPGap.totalMass (symHomog μ d) = 1 := by
    have h1 := hfib (fun _ => 1)
    simp only [mul_one] at h1
    exact h1.trans hprob.2
  refine ⟨d, hcard, hnn, hrank, htot, ?_, hfib⟩
  rw [← isStronglyRayleigh_iff_isRealStable]
  -- Define the homogenized polynomial `H : MvPolynomial (Option ι) ℝ` of degree `d`.
  let H : MvPolynomial (Option ι) ℝ :=
    ∑ S : Finset ι,
      MvPolynomial.C (μ S) *
        (∏ e ∈ S, MvPolynomial.X (some e)) *
        MvPolynomial.X none ^ (d - S.card)
  have hH_homog : H.IsHomogeneous d := by
    refine MvPolynomial.IsHomogeneous.sum _ _ _ fun S _ => ?_
    by_cases hμ0 : μ S = 0
    · simp [hμ0, MvPolynomial.isHomogeneous_zero]
    · have hSd : S.card ≤ d := hcard S hμ0
      have h1 : (MvPolynomial.C (μ S) : MvPolynomial (Option ι) ℝ).IsHomogeneous 0 :=
        MvPolynomial.isHomogeneous_C _ _
      have h2 : (∏ e ∈ S,
          (MvPolynomial.X (some e) : MvPolynomial (Option ι) ℝ)).IsHomogeneous S.card := by
        have := MvPolynomial.IsHomogeneous.prod S
          (fun e => (MvPolynomial.X (some e) : MvPolynomial (Option ι) ℝ))
          (fun _ => 1) (fun _ _ => MvPolynomial.isHomogeneous_X _ _)
        simpa using this
      have h3 : ((MvPolynomial.X none : MvPolynomial (Option ι) ℝ) ^
          (d - S.card)).IsHomogeneous (d - S.card) := by
        simpa using (MvPolynomial.isHomogeneous_X ℝ (none : Option ι)).pow (d - S.card)
      have hmul := (h1.mul h2).mul h3
      rwa [zero_add, Nat.add_sub_cancel' hSd] at hmul
  have hH_eval_real : ∀ x : Option ι → ℝ,
      MvPolynomial.eval x H =
        ∑ S : Finset ι, μ S * (∏ e ∈ S, x (some e)) * x none ^ (d - S.card) := by
    intro x
    simp [H, map_sum, map_mul, map_prod]
  have hH_eval_complex : ∀ z : Option ι → ℂ,
      MvPolynomial.eval z (H.map (algebraMap ℝ ℂ)) =
        ∑ S : Finset ι, (μ S : ℂ) * (∏ e ∈ S, z (some e)) * z none ^ (d - S.card) := by
    intro z
    simp [H, map_sum, map_mul, map_prod]
  -- `e₀ = (1, ..., 1, 0)` has `H(e₀) = ∑_{|S|=d} μ S > 0`.
  let e0 : Option ι → ℝ := fun o => o.elim 0 (fun _ => 1)
  have he0_pos : 0 < MvPolynomial.eval e0 H := by
    rw [hH_eval_real]
    have hS₀_pos : 0 < μ S₀ := lt_of_le_of_ne (hprob.1 S₀) (Ne.symm (mem_filter.mp hS₀_mem).2)
    have hterm_nn : ∀ S : Finset ι, 0 ≤ μ S * (∏ e ∈ S, e0 (some e)) * e0 none ^ (d - S.card) := by
      intro S
      have hprod : ∏ e ∈ S, e0 (some e) = 1 := prod_eq_one fun _ _ => rfl
      rw [hprod, mul_one]
      exact mul_nonneg (hprob.1 S) (pow_nonneg (by simp [e0]) _)
    refine lt_of_lt_of_le ?_ (single_le_sum (fun S _ => hterm_nn S) (mem_univ S₀))
    have hprod : ∏ e ∈ S₀, e0 (some e) = 1 := prod_eq_one fun _ _ => rfl
    rw [hprod, mul_one, ← hd_def, Nat.sub_self, pow_zero, mul_one]
    exact hS₀_pos
  -- `H` is hyperbolic in direction `e0`.
  have hH_hyp : ∀ (a : Option ι → ℝ) (t : ℂ), 0 < t.im →
      MvPolynomial.eval (fun i => (a i : ℂ) + t * (e0 i : ℂ)) (H.map (algebraMap ℝ ℂ)) ≠ 0 := by
    intro a t ht
    by_cases ha0 : a none = 0
    · -- Limit `a none = ε → 0⁺` via `zeroFree_of_approx_monic`.
      let p0 : Polynomial ℂ :=
        Polynomial.C ((MvPolynomial.eval (fun i => (e0 i : ℂ)) (H.map (algebraMap ℝ ℂ)))⁻¹) *
          linePolyMv H (fun i => (a i : ℂ)) (fun i => (e0 i : ℂ))
      let pε : ℝ → Polynomial ℂ := fun ε =>
        Polynomial.C ((MvPolynomial.eval (fun i => (e0 i : ℂ)) (H.map (algebraMap ℝ ℂ)))⁻¹) *
          linePolyMv H (fun i => (a i : ℂ) + (ε : ℂ) * (if i = none then 1 else 0))
            (fun i => (e0 i : ℂ))
      have he0C_ne : MvPolynomial.eval (fun i => (e0 i : ℂ)) (H.map (algebraMap ℝ ℂ)) ≠ 0 := by
        rw [eval_map_ofReal]
        exact Complex.ofReal_ne_zero.mpr he0_pos.ne'
      have hp0_dl := linePolyMv_natDegree_le_and_coeff hH_homog
        (fun i => (a i : ℂ)) (fun i => (e0 i : ℂ))
      have hp0_monic : p0.Monic :=
        Polynomial.monic_of_natDegree_le_of_coeff_eq_one d
          (le_trans (Polynomial.natDegree_C_mul_le _ _) hp0_dl.1)
          (by rw [Polynomial.coeff_C_mul, hp0_dl.2, inv_mul_cancel₀ he0C_ne])
      have hp0_deg : p0.natDegree = d :=
        le_antisymm (le_trans (Polynomial.natDegree_C_mul_le _ _) hp0_dl.1)
          (Polynomial.le_natDegree_of_ne_zero (by
            rw [Polynomial.coeff_C_mul, hp0_dl.2, inv_mul_cancel₀ he0C_ne]; exact one_ne_zero))
      have hpε_cont : ∀ j, Continuous (fun ε : ℝ => (pε ε).coeff j) := fun j => by
        simp_rw [pε, Polynomial.coeff_C_mul]
        have hcont := continuous_coeff_linePolyMv H
          (fun i => if i = none then (1 : ℂ) else 0) (fun i => (a i : ℂ)) (fun i => (e0 i : ℂ)) j
        refine continuous_const.mul (hcont.congr fun ε => ?_)
        congr 1
        have harg : (fun i => (ε : ℂ) * (if i = none then (1 : ℂ) else 0) + (a i : ℂ)) =
            fun i => (a i : ℂ) + (ε : ℂ) * (if i = none then 1 else 0) := by
          funext i; ring
        rw [harg]
      have hpε0 : pε 0 = p0 := by simp [pε, p0]
      have hp0_ne : p0.eval t ≠ 0 := by
        refine TSPGap.zeroFree_of_approx_monic hp0_monic hp0_deg (fun δ hδ => ?_) ht
        have hev : ∀ᶠ n : ℕ in atTop,
            ∀ j ∈ range (d + 1), ‖(pε (((n + 1 : ℕ) : ℝ)⁻¹)).coeff j - p0.coeff j‖ < δ := by
          rw [eventually_all_finset]
          intro j _
          have hinv : Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ)⁻¹) atTop (nhds 0) :=
            tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
          have hlim := ((hpε_cont j).tendsto 0).comp hinv
          rw [hpε0] at hlim
          simpa [dist_eq_norm] using Metric.tendsto_nhds.mp hlim δ hδ
        obtain ⟨n, hn⟩ := hev.exists
        set ε : ℝ := ((n + 1 : ℕ) : ℝ)⁻¹ with hε_def
        have hε_pos : 0 < ε := by positivity
        have hpε_dl := linePolyMv_natDegree_le_and_coeff hH_homog
          (fun i => (a i : ℂ) + (ε : ℂ) * (if i = none then 1 else 0)) (fun i => (e0 i : ℂ))
        have hpε_monic : (pε ε).Monic :=
          Polynomial.monic_of_natDegree_le_of_coeff_eq_one d
            (le_trans (Polynomial.natDegree_C_mul_le _ _) hpε_dl.1)
            (by rw [Polynomial.coeff_C_mul, hpε_dl.2, inv_mul_cancel₀ he0C_ne])
        have hpε_deg : (pε ε).natDegree = d :=
          le_antisymm (le_trans (Polynomial.natDegree_C_mul_le _ _) hpε_dl.1)
            (Polynomial.le_natDegree_of_ne_zero (by
              rw [Polynomial.coeff_C_mul, hpε_dl.2, inv_mul_cancel₀ he0C_ne]; exact one_ne_zero))
        refine ⟨pε ε, hpε_monic, hpε_deg, fun j => ?_, fun w hw => ?_⟩
        · by_cases hj : j ≤ d
          · exact hn j (mem_range.mpr (Nat.lt_succ_of_le hj))
          · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hpε_deg]; omega),
              Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hp0_deg]; omega),
              sub_self, norm_zero]
            exact hδ
        · simp only [pε, Polynomial.eval_mul, Polynomial.eval_C, eval_linePolyMv]
          refine mul_ne_zero (inv_ne_zero he0C_ne) ?_
          rw [hH_eval_complex]
          have hfac : ∑ S : Finset ι, (μ S : ℂ) *
              (∏ e ∈ S, ((a (some e) : ℂ) + (ε : ℂ) * 0 + w * (1 : ℂ))) *
              ((a none : ℂ) + (ε : ℂ) * 1 + w * 0) ^ (d - S.card) =
              (ε : ℂ) ^ d * genPoly μ (fun e => ((a (some e) : ℂ) + w) / (ε : ℂ)) := by
            unfold genPoly
            rw [mul_sum]
            refine sum_congr rfl fun S _ => ?_
            by_cases hμ0 : μ S = 0
            · simp [hμ0]
            · have hSd : S.card ≤ d := hcard S hμ0
              have hεC : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hε_pos.ne'
              have hdiv : ∏ e ∈ S, (((a (some e) : ℂ) + w) / (ε : ℂ)) =
                  (∏ e ∈ S, ((a (some e) : ℂ) + w)) / (ε : ℂ) ^ S.card := by
                rw [prod_div_distrib, prod_const]
              rw [hdiv, ha0]
              simp only [mul_zero, add_zero, mul_one, Complex.ofReal_zero, zero_add]
              have hpow : (ε : ℂ) ^ d = (ε : ℂ) ^ S.card * (ε : ℂ) ^ (d - S.card) := by
                rw [← pow_add, Nat.add_sub_cancel' hSd]
              rw [hpow]
              field_simp [pow_ne_zero S.card hεC]
          have heq_sum : ∑ S : Finset ι, (μ S : ℂ) *
              (∏ e ∈ S, ((a (some e) : ℂ) + (ε : ℂ) * (if (some e : Option ι) = none then 1 else 0) +
                w * (e0 (some e) : ℂ))) *
              ((a none : ℂ) + (ε : ℂ) * (if (none : Option ι) = none then 1 else 0) +
                w * (e0 none : ℂ)) ^ (d - S.card) =
              (ε : ℂ) ^ d * genPoly μ (fun e => ((a (some e) : ℂ) + w) / (ε : ℂ)) := by
            simpa [e0] using hfac
          rw [heq_sum]
          refine mul_ne_zero (pow_ne_zero d (Complex.ofReal_ne_zero.mpr hε_pos.ne')) ?_
          refine hSR _ fun e => ?_
          rw [Complex.div_ofReal_im, Complex.add_im, Complex.ofReal_im, zero_add]
          exact div_pos hw hε_pos
      intro h0
      exact hp0_ne (by simp [p0, eval_linePolyMv, h0])
    · -- `a none ≠ 0`: direct reduction to `hSR` (upper or lower half-plane).
      rw [hH_eval_complex]
      have haC : (a none : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha0
      have hfac : ∑ S : Finset ι, (μ S : ℂ) *
          (∏ e ∈ S, ((a (some e) : ℂ) + t * (e0 (some e) : ℂ))) *
          ((a none : ℂ) + t * (e0 none : ℂ)) ^ (d - S.card) =
          (a none : ℂ) ^ d * genPoly μ (fun e => ((a (some e) : ℂ) + t) / (a none : ℂ)) := by
        unfold genPoly
        rw [mul_sum]
        refine sum_congr rfl fun S _ => ?_
        by_cases hμ0 : μ S = 0
        · simp [hμ0]
        · have hSd : S.card ≤ d := hcard S hμ0
          have hdiv : ∏ e ∈ S, (((a (some e) : ℂ) + t) / (a none : ℂ)) =
              (∏ e ∈ S, ((a (some e) : ℂ) + t)) / (a none : ℂ) ^ S.card := by
            rw [prod_div_distrib, prod_const]
          rw [hdiv]
          simp only [e0, Option.elim_some, Option.elim_none, Complex.ofReal_one,
            Complex.ofReal_zero, mul_one, mul_zero, add_zero]
          have hpow : (a none : ℂ) ^ d = (a none : ℂ) ^ S.card * (a none : ℂ) ^ (d - S.card) := by
            rw [← pow_add, Nat.add_sub_cancel' hSd]
          rw [hpow]
          field_simp [pow_ne_zero S.card haC]
      rw [hfac]
      refine mul_ne_zero (pow_ne_zero d haC) ?_
      rcases lt_or_gt_of_ne ha0 with hneg | hpos
      · intro h0
        have hconj :
            genPoly μ (fun e => starRingEnd ℂ (((a (some e) : ℂ) + t) / (a none : ℂ))) = 0 := by
          have hc : starRingEnd ℂ (genPoly μ (fun e => ((a (some e) : ℂ) + t) / (a none : ℂ))) =
              genPoly μ (fun e => starRingEnd ℂ (((a (some e) : ℂ) + t) / (a none : ℂ))) := by
            unfold genPoly
            rw [map_sum]
            refine sum_congr rfl fun S _ => ?_
            rw [map_mul, map_prod, Complex.conj_ofReal]
          rw [← hc, h0, map_zero]
        refine hSR _ (fun e => ?_) hconj
        rw [Complex.conj_im, Complex.div_ofReal_im, Complex.add_im, Complex.ofReal_im, zero_add]
        exact neg_pos.mpr (div_neg_of_pos_of_neg ht hneg)
      · refine hSR _ fun e => ?_
        rw [Complex.div_ofReal_im, Complex.add_im, Complex.ofReal_im, zero_add]
        exact div_pos ht hpos
  -- Every strictly positive vector lies in the hyperbolicity cone of `H` at `e0`.
  have hH_stable : ∀ (z : ι → ℂ) (y : ℂ), (∀ e, 0 < (z e).im) → 0 < y.im →
      MvPolynomial.eval (Option.elim' y z) (H.map (algebraMap ℝ ℂ)) ≠ 0 := by
    intro z y hz hy
    let a : Option ι → ℝ := fun o => (Option.elim' y z o).re
    let c : Option ι → ℝ := fun o => (Option.elim' y z o).im
    have hc_pos : ∀ o, 0 < c o := fun o => by
      cases o with
      | none => exact hy
      | some e => exact hz e
    have hcone : ∀ s : ℝ, 0 ≤ s → MvPolynomial.eval (fun o => c o + s * e0 o) H ≠ 0 := by
      intro s hs
      have hpos_val : 0 < MvPolynomial.eval (fun o => c o + s * e0 o) H := by
        rw [hH_eval_real]
        have hS₀_pos : 0 < μ S₀ := lt_of_le_of_ne (hprob.1 S₀) (Ne.symm (mem_filter.mp hS₀_mem).2)
        have hc_ge : ∀ o, 0 < c o + s * e0 o := fun o => by
          cases o with
          | none => simp [e0]; exact hc_pos none
          | some e => simp [e0]; linarith [hc_pos (some e)]
        refine sum_pos' (fun S _ => ?_) ⟨S₀, mem_univ S₀, ?_⟩
        · exact mul_nonneg (mul_nonneg (hprob.1 S) (prod_nonneg fun e _ => (hc_ge (some e)).le))
            (pow_nonneg (hc_ge none).le _)
        · exact mul_pos (mul_pos hS₀_pos (prod_pos fun e _ => hc_ge (some e)))
            (pow_pos (hc_ge none) _)
      exact hpos_val.ne'
    have harg : Option.elim' y z = fun o => (a o : ℂ) + Complex.I * (c o : ℂ) := by
      funext o
      dsimp only [a, c]
      rw [mul_comm, Complex.re_add_im]
    rw [harg]
    exact garding_hyperbolic hH_homog he0_pos.ne' hH_hyp hcone a Complex.I (by simp)
  -- Finally, for fixed `z ∈ ℍ^ι` and `w ∈ ℍ^d`, apply Grace–Walsh–Szegő to `y ↦ H(z, y)`.
  intro zw hzw
  let z : ι → ℂ := fun e => zw (Sum.inl e)
  let w : Fin d → ℂ := fun j => zw (Sum.inr j)
  let Pz : Polynomial ℂ :=
    ∑ S : Finset ι, Polynomial.C ((μ S : ℂ) * ∏ e ∈ S, z e) * Polynomial.X ^ (d - S.card)
  have hPz_deg : Pz.natDegree ≤ d := by
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun S _ => ?_
    refine le_trans (Polynomial.natDegree_C_mul_le _ _) ?_
    exact le_trans (Polynomial.natDegree_X_pow_le _) (Nat.sub_le d S.card)
  have hPz_eval : ∀ y : ℂ, Pz.eval y =
      MvPolynomial.eval (Option.elim' y z) (H.map (algebraMap ℝ ℂ)) := by
    intro y
    rw [hH_eval_complex]
    simp [Pz, Polynomial.eval_finsetSum, Polynomial.eval_prod, mul_assoc]
  have hPz_zf : ∀ y : ℂ, 0 < y.im → Pz.eval y ≠ 0 := fun y hy => by
    rw [hPz_eval]
    exact hH_stable z y (fun e => hzw (Sum.inl e)) hy
  have hgen_eq : genPoly (symHomog μ d) zw = polarize d Pz w := by
    unfold genPoly polarize
    have hbij : ∑ T : Finset (ι ⊕ Fin d), (symHomog μ d T : ℂ) * ∏ o ∈ T, zw o =
        ∑ B : Finset (Fin d), ∑ A : Finset ι,
          (symHomog μ d (A.disjSum B) : ℂ) * (∏ e ∈ A, z e) * (∏ j ∈ B, w j) := by
      rw [sum_comm, ← sum_product']
      refine sum_bij (fun T _ => (leftPart T, rightPart T))
        (fun _ _ => mem_univ _)
        (fun T₁ _ T₂ _ h => by
          rw [Prod.mk.injEq] at h
          rw [← disjSum_leftPart_rightPart T₁, ← disjSum_leftPart_rightPart T₂, h.1, h.2])
        (fun p _ => ⟨p.1.disjSum p.2, mem_univ _,
          Prod.ext (leftPart_disjSum p.1 p.2) (rightPart_disjSum p.1 p.2)⟩)
        (fun T _ => ?_)
      dsimp only
      conv_lhs => rw [← disjSum_leftPart_rightPart T]
      rw [prod_disjSum]
      simp only [z, w]
      ring
    rw [hbij]
    refine sum_congr rfl fun B _ => ?_
    rw [Polynomial.finsetSum_coeff, sum_div, sum_mul]
    refine sum_congr rfl fun A _ => ?_
    simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    by_cases hμ0 : μ A = 0
    · simp [symHomog, leftPart_disjSum, hμ0]
    · have hAd : A.card ≤ d := hcard A hμ0
      by_cases hAB : A.card + B.card = d
      · have hB_eq : B.card = d - A.card := by omega
        have hT_card : (A.disjSum B).card = d := by rw [card_disjSum]; exact hAB
        simp only [symHomog, hT_card, ↓reduceIte, leftPart_disjSum, rightPart_disjSum,
          hB_eq.symm, mul_one, Complex.ofReal_div, Complex.ofReal_natCast]
        ring
      · have hB_ne : B.card ≠ d - A.card := by omega
        have hT_card : (A.disjSum B).card ≠ d := by rw [card_disjSum]; exact hAB
        simp only [symHomog, hT_card, ↓reduceIte, hB_ne, mul_zero, zero_div, zero_mul,
          Complex.ofReal_zero]
  rw [hgen_eq]
  exact polarize_ne_zero_of_zeroFree_upper d Pz hPz_deg hPz_zf w (fun j => hzw (Sum.inr j))

end MetricTSP
