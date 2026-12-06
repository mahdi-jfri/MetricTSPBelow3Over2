module

public import MetricTSP.Hierarchy.Defs
public import MetricTSP.Basic.Polytopes
public import MetricTSP.Basic.SpanningTrees
public import MetricTSP.GoodEdges.Defs

import MetricTSP.Hierarchy.Basic
import MetricTSP.Cuts.Basic
import MetricTSP.Cited.Proofs.Fact211
import MetricTSP.Cited.Proofs.Hoeffding
import MetricTSP.Cited.Proofs.MaxEntropy
import MetricTSP.Prelim.RandomSpanningTrees
import MetricTSP.Prelim.BernoulliBounds
import MetricTSP.Prelim.LogConcave
import MetricTSP.Prelim.Poisson
import MetricTSP.Prelim.StronglyRayleigh
import MetricTSP.Gurvits.UpDownTruncation
import MetricTSP.GoodEdges.ProbHelpers
import MetricTSP.GoodEdges.BernoulliHelpers
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Lemma 5.15 (`lem:2/2goodEvenSum`, Section 5.3)

This file formalizes **Lemma 5.15** (`lem:2/2goodEvenSum`, `probabilistic.tex:53–96`):
for a (2-2) good half edge bundle `e = (u, v)` in a degree cut `S ∈ ℋ`, with `A = δ(u) \ e`,
`B = δ(v) \ e`, `ε_{1/2} ≤ 0.001`, and `ε_η < ε_{1/2} / 100`,
`P[A_T + B_T ≤ 2 | u, v trees] ≥ 0.4 ε_{1/2}` and `P[A_T + B_T ≥ 4 | u, v trees] ≥ 0.4 ε_{1/2}`.

Note on minor arithmetic slips in the paper's proof (`probabilistic.tex:75, 87, 94`):
- At `probabilistic.tex:75`, `E[A_T + B_T] ≤ x(A) + x(B) ≤ 3 + 2 ε_{1/2} + 2 ε_η` (the paper
  omits the `+2 ε_η` term); with `ε_η < ε_{1/2} / 100`, this still yields `p_{≤ 2} ≥ 0.4 ε_{1/2}`.
- At `probabilistic.tex:94`, `(4 + 3 ε_{1/2}) / (1 - 2 ε_{1/2}) - 3 = (1 + 9 ε_{1/2}) / (1 - 2 ε_{1/2})`
  equals `1.01102… > 1.01` at `ε_{1/2} = 0.001`; replacing `1.01` by `1.02` gives
  `2.02 p_{≥ 4} ≥ 0.98 ε_{1/2}`, hence `p_{≥ 4} ≥ 0.4 ε_{1/2}` as claimed.
- `probabilistic.tex:87` has a typographical `/2` in `0.4 ε_{1/2}/2`.
None of these slips changes the statement or proof structure.
-/

public section

namespace MetricTSP

open Finset

/-- Helper: for any cut `u ∈ H.cuts` under a max-entropy distribution `μ` on `H.E` with
`ε_η < 2`, `E_μ[E(u)_T] ≥ |u| - 1 - ε_η / 2`. -/
theorem expect_edgesIn_ge_of_hierarchy {V : Type} [Fintype V] [DecidableEq V]
    {x₀ : Sym2 V → ℝ} {u₀ v₀ : V} {ε_η : ℝ}
    {H : Hierarchy x₀ u₀ v₀ ε_η} {μ : Finset (Sym2 V) → ℝ}
    (hx₀ : IsHeldKarpFeasible x₀) (hmax : IsMaxEntropyDist H.E x₀ μ)
    {u : Finset V} (hu : u ∈ H.cuts) (hεη : ε_η < 2) :
    ((u.card - 1 : ℕ) : ℝ) - ε_η / 2 ≤
      expect μ (fun T => ((edgesIn H.E u ∩ T).card : ℝ)) := by
  let G := weightedGraphOfHeldKarp x₀ u₀ v₀ hx₀
  have h23 := lemma_2_23_maxEntropy maxEntropyIsSR fact_2_11 (G := G) hmax
    (H.nonempty u hu) (H.u₀_not_mem u hu) (H.v₀_not_mem u hu) (H.nearMinCut u hu) hεη
  have h23_1 : 1 - ε_η / 2 ≤ prob μ (IsTreeOn H.E u) := h23.1
  have hpos : 0 < prob μ (IsTreeOn H.E u) := by linarith
  have hbound := (h23.2 (edgesIn H.E u) ∅ subset_rfl (disjoint_empty_left _)).1.2
  have hLHS : expect (cond μ (IsTreeOn H.E u)) (fun T => ((edgesIn H.E u ∩ T).card : ℝ)) =
      ((u.card - 1 : ℕ) : ℝ) := by
    have hprob := isProbMeasure_cond hmax.1.1 hpos
    have h1 : expect (cond μ (IsTreeOn H.E u)) (fun T => ((edgesIn H.E u ∩ T).card : ℝ)) =
        expect (cond μ (IsTreeOn H.E u)) (fun _ => ((u.card - 1 : ℕ) : ℝ)) := by
      simp only [expect]
      refine sum_congr rfl fun T _ => ?_
      by_cases hT : cond μ (IsTreeOn H.E u) T = 0
      · simp [hT]
      · have hTon : IsTreeOn H.E u T := by
          by_contra h; exact hT (by simp [cond, h])
        rw [hTon]
    rw [h1]
    simp only [expect, ← sum_mul, hprob.2, one_mul]
  change expect (cond μ (IsTreeOn H.E u)) (fun T => ((edgesIn H.E u ∩ T).card : ℝ)) ≤
    expect μ (fun T => ((edgesIn H.E u ∩ T).card : ℝ)) + ε_η / 2 at hbound
  rw [hLHS] at hbound
  linarith

/-- Helper: `1/4 ≤ X 3` for any `X ~ BS(q)` with `X ≥ 1` a.s. and `2.997 ≤ q ≤ 3.003`
(Lemma 2.21 at `probabilistic.tex:67`). -/
private theorem bs_prob_three_ge_quarter {X : ℕ → ℝ} {q : ℝ}
    (hX : IsBernoulliSum X q) (hge1 : lawProb X (1 ≤ ·) = 1)
    (hq_lo : 2997 / 1000 ≤ q) (hq_hi : q ≤ 3003 / 1000) :
    (1 / 4 : ℝ) ≤ X 3 := by
  obtain ⟨ℓ, hℓ1, hℓq, hℓ3, hbound⟩ :=
    lemma_2_21_of_ge theorem_2_15 hX hge1 (k := 3) (a := 1) (by push_cast; linarith)
      (by push_cast; linarith)
  refine le_trans ?_ hbound
  have hℓ_cases : ℓ = 1 ∨ ℓ = 2 ∨ ℓ = 3 := by omega
  have hmax_le : max (q - (3 : ℕ)) 0 ≤ 3 / 1000 := by
    push_cast; exact max_le (by linarith) (by norm_num)
  have hmax_nn : 0 ≤ max (q - (3 : ℕ)) 0 := le_max_right _ _
  rcases hℓ_cases with rfl | rfl | rfl
  · -- `ℓ = 1`: `poi (q - 1) 2 * (1 - (q - 1) / 3) ^ max (q - 3) 0 ≥ 1/4`.
    have hpoi : (26 / 100 : ℝ) ≤ poi (q - (1 : ℕ)) (3 - 1) := by
      unfold poi
      norm_num [Nat.factorial]
      have hexp : (134 / 1000 : ℝ) ≤ Real.exp (1 - q) :=
        le_trans exp_neg_2003_ge (Real.exp_le_exp.mpr (by linarith))
      nlinarith
    have hrpow : (99 / 100 : ℝ) ≤ (1 - (q - (1 : ℕ)) / ((3 - 1 + 1 : ℕ) : ℝ)) ^ max (q - (3 : ℕ)) 0 := by
      have ha_lo : (33 / 100 : ℝ) ≤ 1 - (q - (1 : ℕ)) / ((3 - 1 + 1 : ℕ) : ℝ) := by
        push_cast; linarith
      have hexp_le : Real.exp (-(2 : ℝ)) ≤ 1 - (q - (1 : ℕ)) / ((3 - 1 + 1 : ℕ) : ℝ) := by
        have h1 : Real.exp (-2 : ℝ) ≤ 1 / 5 := by
          have := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 2 by norm_num) 4
          simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at this
          norm_num at this
          rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
          linarith
        linarith
      have h := rpow_ge_of_exp_le (by linarith) hmax_nn hexp_le
      nlinarith
    nlinarith
  · -- `ℓ = 2`: `poi (q - 2) 1 * (1 - (q - 2) / 2) ^ max (q - 3) 0 ≥ 1/4`.
    have hpoi : (29 / 100 : ℝ) ≤ poi (q - (2 : ℕ)) (3 - 2) := by
      unfold poi
      norm_num [Nat.factorial]
      have hexp : (3 / 10 : ℝ) ≤ Real.exp (2 - q) :=
        le_trans exp_neg_12_ge (Real.exp_le_exp.mpr (by linarith))
      nlinarith
    have hrpow : (99 / 100 : ℝ) ≤ (1 - (q - (2 : ℕ)) / ((3 - 2 + 1 : ℕ) : ℝ)) ^ max (q - (3 : ℕ)) 0 := by
      have ha_lo : (49 / 100 : ℝ) ≤ 1 - (q - (2 : ℕ)) / ((3 - 2 + 1 : ℕ) : ℝ) := by
        push_cast; linarith
      have hexp_le : Real.exp (-(2 : ℝ)) ≤ 1 - (q - (2 : ℕ)) / ((3 - 2 + 1 : ℕ) : ℝ) := by
        have h1 : Real.exp (-2 : ℝ) ≤ 1 / 5 := by
          have := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 2 by norm_num) 4
          simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at this
          norm_num at this
          rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
          linarith
        linarith
      have h := rpow_ge_of_exp_le (by linarith) hmax_nn hexp_le
      nlinarith
    nlinarith
  · -- `ℓ = 3`: `q ≥ 3`, `poi (q - 3) 0 * (1 - (q - 3) / 1) ^ (q - 3) ≥ 1/4`.
    have hpoi : (99 / 100 : ℝ) ≤ poi (q - (3 : ℕ)) (3 - 3) := by
      unfold poi
      norm_num [Nat.factorial]
      have := Real.add_one_le_exp (3 - q)
      linarith
    have hrpow : (99 / 100 : ℝ) ≤ (1 - (q - (3 : ℕ)) / ((3 - 3 + 1 : ℕ) : ℝ)) ^ max (q - (3 : ℕ)) 0 := by
      have ha_lo : (99 / 100 : ℝ) ≤ 1 - (q - (3 : ℕ)) / ((3 - 3 + 1 : ℕ) : ℝ) := by
        push_cast; linarith
      have hexp_le : Real.exp (-(1 : ℝ)) ≤ 1 - (q - (3 : ℕ)) / ((3 - 3 + 1 : ℕ) : ℝ) := by
        have h1 : Real.exp (-1 : ℝ) ≤ 1 / 2 := by
          have := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 1 by norm_num) 2
          simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at this
          norm_num at this
          rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
          linarith
        linarith
      have h := rpow_ge_of_exp_le (by linarith) hmax_nn hexp_le
      nlinarith
    nlinarith

/-- Pure log-concavity + expectation algebra of Lemma 5.15 (`probabilistic.tex:72–95`). -/
private theorem lemma_5_15_algebra {X : ℕ → ℝ} {N : ℕ} {q ε₁₂ ε_η p_le2 p_ge4 : ℝ}
    (hN : 4 ≤ N) (hε₁₂_pos : 0 < ε₁₂) (hε₁₂_hi : ε₁₂ ≤ 1 / 1000)
    (hεη_hi : ε_η < ε₁₂ / 100)
    (hX_nn : ∀ k, 0 ≤ X k) (hLC : IsLogConcave X N) (hNIZ : HasNoInternalZeros X N)
    (hq_lo : 3 - 2 * ε₁₂ - 2 * ε_η ≤ q) (hq_hi : q ≤ 3 + 2 * ε₁₂ + 2 * ε_η)
    (hsum_3eps : 3 * ε₁₂ ≤ p_le2 + p_ge4) (hX3_ge : 1 / 4 ≤ X 3)
    (hp_le2_eq : p_le2 = X 1 + X 2) (hp_ge4_eq : p_ge4 = ∑ k ∈ Icc 4 N, X k)
    (hX3_eq : X 3 = 1 - p_le2 - p_ge4)
    (hq_eq_sum : q = X 1 + 2 * X 2 + 3 * X 3 + ∑ k ∈ Icc 4 N, X k * (k : ℝ)) :
    (4 / 10 : ℝ) * ε₁₂ ≤ p_le2 ∧ (4 / 10 : ℝ) * ε₁₂ ≤ p_ge4 := by
  have hp_le2_nn : 0 ≤ p_le2 := by linarith only [hp_le2_eq, hX_nn 1, hX_nn 2]
  have hp_ge4_nn : 0 ≤ p_ge4 := hp_ge4_eq ▸ sum_nonneg fun k _ => hX_nn k
  -- Part 1: `p_le2 ≥ 0.4 ε₁₂`.
  have hp_le2_ge : (4 / 10 : ℝ) * ε₁₂ ≤ p_le2 := by
    have htail_ge : 4 * p_ge4 ≤ ∑ k ∈ Icc 4 N, X k * (k : ℝ) := by
      rw [hp_ge4_eq, mul_sum]
      refine sum_le_sum fun k hk => ?_
      have hk4 : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (mem_Icc.mp hk).1
      nlinarith only [hX_nn k, hk4]
    have hlc2 : X 1 * X 3 ≤ X 2 ^ 2 := hLC 2 (by omega) (by omega)
    have hX1_le : X 1 ≤ 4 * p_le2 ^ 2 := by
      have h1 : X 1 ≤ 4 * X 2 ^ 2 := by nlinarith only [hlc2, hX3_ge, hX_nn 1]
      have h2 : X 2 ≤ p_le2 := by linarith only [hp_le2_eq, hX_nn 1]
      nlinarith only [h1, h2, hX_nn 2, hp_le2_nn]
    have hmain : p_ge4 - 2 * ε₁₂ - 2 * ε_η ≤ p_le2 * (1 + 8 * p_le2) := by
      nlinarith only [hq_hi, hq_eq_sum, htail_ge, hX3_eq, hp_le2_eq, hX1_le, hX_nn 1, hX_nn 2]
    by_contra hlt
    push Not at hlt
    nlinarith only [hlt, hmain, hsum_3eps, hε₁₂_pos, hε₁₂_hi, hεη_hi, hp_le2_nn]
  -- Part 2: `p_ge4 ≥ 0.4 ε₁₂`.
  have hp_ge4_ge : (4 / 10 : ℝ) * ε₁₂ ≤ p_ge4 := by
    by_cases hbig : ε₁₂ / 2 ≤ p_ge4
    · linarith only [hbig, hε₁₂_pos]
    · push Not at hbig
      have hX4_le : X 4 ≤ p_ge4 := by
        rw [hp_ge4_eq]
        exact single_le_sum (fun k _ => hX_nn k) (mem_Icc.mpr ⟨le_rfl, hN⟩)
      have hγ_cond : X (3 + 1) ≤ (2 * ε₁₂) * X 3 := by
        nlinarith only [hX4_le, hbig, hX3_ge, hε₁₂_pos]
      have h218 := (lemma_2_18 (p := X) (n := N) (i := 3) (γ := 2 * ε₁₂)
        (fun j _ => hX_nn j) hLC hNIZ (by omega) (by linarith only [hX3_ge])
        (by linarith only [hε₁₂_hi]) hγ_cond).2
      have hden_pos : 0 < 1 - 2 * ε₁₂ := by linarith only [hε₁₂_hi]
      have hfrac_le : 2 * ε₁₂ / (1 - 2 * ε₁₂) ≤ 3 * ε₁₂ := by
        rw [div_le_iff₀ hden_pos]; nlinarith only [hε₁₂_pos, hε₁₂_hi]
      have htail_le : ∑ k ∈ Icc 4 N, X k * (k : ℝ) ≤
          p_ge4 / (1 - 2 * ε₁₂) * (4 + 3 * ε₁₂) := by
        have h1 : X 4 / (1 - 2 * ε₁₂) ≤ p_ge4 / (1 - 2 * ε₁₂) :=
          div_le_div_of_nonneg_right hX4_le hden_pos.le
        have h2 : 0 ≤ p_ge4 / (1 - 2 * ε₁₂) := div_nonneg hp_ge4_nn hden_pos.le
        have h3 : 0 ≤ X 4 / (1 - 2 * ε₁₂) := div_nonneg (hX_nn 4) hden_pos.le
        have hstep1 : X 4 / (1 - 2 * ε₁₂) * ((3 + 1 : ℝ) + 2 * ε₁₂ / (1 - 2 * ε₁₂)) ≤
            p_ge4 / (1 - 2 * ε₁₂) * (4 + 3 * ε₁₂) := by
          nlinarith only [h1, h2, h3, hfrac_le, hε₁₂_pos]
        exact le_trans h218 hstep1
      have hcoef : (4 + 3 * ε₁₂) / (1 - 2 * ε₁₂) - 3 ≤ 102 / 100 := by
        rw [sub_le_iff_le_add, div_le_iff₀ hden_pos]; nlinarith only [hε₁₂_pos, hε₁₂_hi]
      have htail_le' : ∑ k ∈ Icc 4 N, X k * (k : ℝ) ≤ (402 / 100 : ℝ) * p_ge4 := by
        have heq : p_ge4 / (1 - 2 * ε₁₂) * (4 + 3 * ε₁₂) =
            p_ge4 * ((4 + 3 * ε₁₂) / (1 - 2 * ε₁₂)) := by ring
        rw [heq] at htail_le
        nlinarith only [htail_le, hcoef, hp_ge4_nn]
      nlinarith only [hq_lo, hq_eq_sum, htail_le', hX3_eq, hp_le2_eq, hsum_3eps,
        hX_nn 1, hX_nn 2, hε₁₂_pos, hεη_hi]
  exact ⟨hp_le2_ge, hp_ge4_ge⟩

/-- **Lemma 5.15** (`lem:2/2goodEvenSum`, `probabilistic.tex:53–96`):
Let `e = (u, v)` be a (2-2) good half edge bundle in a degree cut `S ∈ ℋ`, and let
`A = δ(u) \ e`, `B = δ(v) \ e`. If `ε_{1/2} ≤ 0.001` and `ε_η < ε_{1/2} / 100`, then
`P[A_T + B_T ≤ 2 | u, v trees] ≥ 0.4 ε_{1/2}` and `P[A_T + B_T ≥ 4 | u, v trees] ≥ 0.4 ε_{1/2}`. -/
theorem lemma_5_15 {V : Type} [Fintype V] [DecidableEq V]
    {x₀ : Sym2 V → ℝ} {u₀ v₀ : V} {ε_η ε₁₂ : ℝ}
    {H : Hierarchy x₀ u₀ v₀ ε_η} {μ : Finset (Sym2 V) → ℝ}
    {S u v : Finset V}
    (hx₀ : IsHeldKarpFeasible x₀)
    (hmax : IsMaxEntropyDist H.E x₀ μ)
    (_hS : H.IsDegreeCut S)
    (hu : u ∈ H.children S) (hv : v ∈ H.children S) (huv : u ≠ v)
    (hhalf : IsHalfEdge H ε₁₂ u v)
    (hgood : IsGoodTopBundle H μ ε₁₂ u v)
    (hε₁₂ : ε₁₂ ≤ 1 / 1000)
    (hεη : ε_η < ε₁₂ / 100) :
    let e := H.topBundle u v
    let A := cut H.E u \ e
    let B := cut H.E v \ e
    let ν := cond μ fun T => IsTreeOn H.E u T ∧ IsTreeOn H.E v T
    (4 / 10 : ℝ) * ε₁₂ ≤ prob ν (fun T => (A ∩ T).card + (B ∩ T).card ≤ 2) ∧
    (4 / 10 : ℝ) * ε₁₂ ≤ prob ν (fun T => 4 ≤ (A ∩ T).card + (B ∩ T).card) := by
  classical
  intro e A B ν
  have huC : u ∈ H.cuts := H.children_subset_cuts S hu
  have hvC : v ∈ H.cuts := H.children_subset_cuts S hv
  have hdisj_uv : Disjoint u v := H.children_pairwiseDisjoint S hu hv huv
  have hu_ne : u.Nonempty := H.nonempty u huC
  have hv_ne : v.Nonempty := H.nonempty v hvC
  have hcut_u_lo : 2 ≤ ∑ f ∈ cut H.E u, x₀ f := H.two_le_cut_of_isHeldKarpFeasible hx₀ huC
  have hcut_v_lo : 2 ≤ ∑ f ∈ cut H.E v, x₀ f := H.two_le_cut_of_isHeldKarpFeasible hx₀ hvC
  have hcut_u_hi : ∑ f ∈ cut H.E u, x₀ f ≤ 2 + ε_η := H.nearMinCut u huC
  have hcut_v_hi : ∑ f ∈ cut H.E v, x₀ f ≤ 2 + ε_η := H.nearMinCut v hvC
  have hεη_nn : 0 ≤ ε_η := by linarith
  have hε₁₂_pos : 0 < ε₁₂ := by linarith
  have hxe_lo : 1 / 2 - ε₁₂ ≤ H.bundleWeight e := by
    have := (abs_le.mp hhalf).1; dsimp only [e]; linarith
  have hxe_hi : H.bundleWeight e ≤ 1 / 2 + ε₁₂ := by
    have := (abs_le.mp hhalf).2; dsimp only [e]; linarith
  -- Structural identities for `e, A, B`.
  have he_sub_u : e ⊆ cut H.E u := by
    intro f hf
    induction f using Sym2.ind with
    | _ a b =>
      rcases mem_edgesBetween.mp hf with ⟨hE, ⟨ha, hb⟩ | ⟨hb, ha⟩⟩
      · exact mem_cut.mpr ⟨hE, Or.inl ⟨ha, disjoint_right.mp hdisj_uv hb⟩⟩
      · exact mem_cut.mpr ⟨hE, Or.inr ⟨hb, disjoint_right.mp hdisj_uv ha⟩⟩
  have he_sub_v : e ⊆ cut H.E v := by
    intro f hf
    induction f using Sym2.ind with
    | _ a b =>
      rcases mem_edgesBetween.mp hf with ⟨hE, ⟨ha, hb⟩ | ⟨hb, ha⟩⟩
      · exact mem_cut.mpr ⟨hE, Or.inr ⟨hb, disjoint_left.mp hdisj_uv ha⟩⟩
      · exact mem_cut.mpr ⟨hE, Or.inl ⟨ha, disjoint_left.mp hdisj_uv hb⟩⟩
  have hdisj_AB : Disjoint A B := by
    rw [disjoint_left]
    intro f hfA hfB
    have hfu := (mem_sdiff.mp hfA).1
    have hfne := (mem_sdiff.mp hfA).2
    have hfv := (mem_sdiff.mp hfB).1
    apply hfne
    induction f using Sym2.ind with
    | _ a b =>
      rcases mem_cut.mp hfu with ⟨hE, ⟨ha, hbn⟩ | ⟨hb, han⟩⟩ <;>
      rcases mem_cut.mp hfv with ⟨_, ⟨hav, hbv⟩ | ⟨hbv, hav⟩⟩
      · exact absurd hav (disjoint_left.mp hdisj_uv ha)
      · exact mem_edgesBetween.mpr ⟨hE, Or.inl ⟨ha, hbv⟩⟩
      · exact mem_edgesBetween.mpr ⟨hE, Or.inr ⟨hb, hav⟩⟩
      · exact absurd hbv (disjoint_left.mp hdisj_uv hb)
  have hAB_eq_cut : A ∪ B = cut H.E (u ∪ v) := by
    ext f
    induction f using Sym2.ind with
    | _ a b =>
      simp only [A, B, e, Hierarchy.topBundle, mem_union, mem_sdiff, mem_cut, mem_edgesBetween]
      constructor
      · rintro (⟨⟨hE, ⟨ha, hbu⟩ | ⟨hb, hau⟩⟩, hne⟩ | ⟨⟨hE, ⟨ha, hbv⟩ | ⟨hb, hav⟩⟩, hne⟩)
        · exact ⟨hE, Or.inl ⟨Or.inl ha, fun h => h.elim hbu fun hbv => hne ⟨hE, Or.inl ⟨ha, hbv⟩⟩⟩⟩
        · exact ⟨hE, Or.inr ⟨Or.inl hb, fun h => h.elim hau fun hav => hne ⟨hE, Or.inr ⟨hb, hav⟩⟩⟩⟩
        · exact ⟨hE, Or.inl ⟨Or.inr ha, fun h => h.elim (fun hbu => hne ⟨hE, Or.inr ⟨hbu, ha⟩⟩) hbv⟩⟩
        · exact ⟨hE, Or.inr ⟨Or.inr hb, fun h => h.elim (fun hau => hne ⟨hE, Or.inl ⟨hau, hb⟩⟩) hav⟩⟩
      · rintro ⟨hE, ⟨ha | ha, hbn⟩ | ⟨hb | hb, han⟩⟩
        · refine Or.inl ⟨⟨hE, Or.inl ⟨ha, fun h => hbn (Or.inl h)⟩⟩, ?_⟩
          rintro ⟨_, ⟨_, hbv⟩ | ⟨hbu, _⟩⟩
          · exact hbn (Or.inr hbv)
          · exact hbn (Or.inl hbu)
        · refine Or.inr ⟨⟨hE, Or.inl ⟨ha, fun h => hbn (Or.inr h)⟩⟩, ?_⟩
          rintro ⟨_, ⟨hau, _⟩ | ⟨hbu, _⟩⟩
          · exact disjoint_left.mp hdisj_uv hau ha
          · exact hbn (Or.inl hbu)
        · refine Or.inl ⟨⟨hE, Or.inr ⟨hb, fun h => han (Or.inl h)⟩⟩, ?_⟩
          rintro ⟨_, ⟨hau, _⟩ | ⟨_, hav⟩⟩
          · exact han (Or.inl hau)
          · exact han (Or.inr hav)
        · refine Or.inr ⟨⟨hE, Or.inr ⟨hb, fun h => han (Or.inr h)⟩⟩, ?_⟩
          rintro ⟨_, ⟨hau, _⟩ | ⟨hbu, _⟩⟩
          · exact han (Or.inl hau)
          · exact disjoint_left.mp hdisj_uv hbu hb
  have hcard_add : ∀ T, (A ∩ T).card + (B ∩ T).card = ((A ∪ B) ∩ T).card := fun T => by
    rw [union_inter_distrib_right,
      card_union_of_disjoint (hdisj_AB.mono inter_subset_left inter_subset_left)]
  -- Conditioning on `u, v` trees preserves SR and shifts `E[(A ∪ B)_T]` by `[-ε_η, 0]`.
  let G := weightedGraphOfHeldKarp x₀ u₀ v₀ hx₀
  have hSR_μ : IsStronglyRayleigh μ := maxEntropyIsSR V H.E x₀ μ G.not_isDiag hmax
  have hhom_μ : IsHomogeneous μ (Fintype.card V - 1) :=
    isSpanningTreeDist_isHomogeneous G.not_isDiag hmax.1
  have hprob_u : 1 - ε_η / 2 ≤ prob μ (IsTreeOn H.E u) :=
    lemma_2_23_prob (G := G) hmax.1 hmax.2.1 hu_ne
      (H.u₀_not_mem u huC) (H.v₀_not_mem u huC) (H.nearMinCut u huC)
  have hprob_v : 1 - ε_η / 2 ≤ prob μ (IsTreeOn H.E v) :=
    lemma_2_23_prob (G := G) hmax.1 hmax.2.1 hv_ne
      (H.u₀_not_mem v hvC) (H.v₀_not_mem v hvC) (H.nearMinCut v hvC)
  have hpos_uv : 0 < prob μ (fun T => IsTreeOn H.E u T ∧ IsTreeOn H.E v T) := by
    have hu_union := prob_and_ge_union hmax.1.1 (IsTreeOn H.E u) (IsTreeOn H.E v)
    linarith
  let F_uv := edgesIn H.E u ∪ edgesIn H.E v
  let k_uv := (u.card - 1) + (v.card - 1)
  have hF_le : ∀ T, μ T ≠ 0 → (F_uv ∩ T).card ≤ k_uv := fun T hT =>
    (isTreeOn_two_iff_union G.not_isDiag (hmax.1.2 T hT) hu_ne hv_ne hdisj_uv).1
  have hF_iff : ∀ T, μ T ≠ 0 → ((F_uv ∩ T).card = k_uv ↔ IsTreeOn H.E u T ∧ IsTreeOn H.E v T) :=
    fun T hT => (isTreeOn_two_iff_union G.not_isDiag (hmax.1.2 T hT) hu_ne hv_ne hdisj_uv).2
  have hpos_F : 0 < prob μ (fun T => (F_uv ∩ T).card = k_uv) := by
    rwa [prob_congr fun T hT => hF_iff T hT]
  have hν_eq : ν = cond μ (fun T => (F_uv ∩ T).card = k_uv) :=
    cond_congr_support fun T hT => (hF_iff T hT).symm
  have h12 := fact_2_12_maxCard hmax.1.1 hSR_μ hhom_μ hF_le hpos_F
  have hν_prob : IsProbMeasure ν := isProbMeasure_cond hmax.1.1 hpos_uv
  have hν_SR : IsStronglyRayleigh ν := hν_eq ▸ h12.1
  have hdisj_AB_F : Disjoint (A ∪ B) F_uv := by
    rw [disjoint_left]
    intro f hfAB hfF
    rw [hAB_eq_cut] at hfAB
    induction f using Sym2.ind with
    | _ a b =>
      rcases mem_cut.mp hfAB with ⟨_, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ <;>
      rcases mem_union.mp hfF with h | h
      · exact h2 (mem_union_left v (mem_edgesIn.mp h).2.2)
      · exact h2 (mem_union_right u (mem_edgesIn.mp h).2.2)
      · exact h2 (mem_union_left v (mem_edgesIn.mp h).2.1)
      · exact h2 (mem_union_right u (mem_edgesIn.mp h).2.1)
  -- Bound `q_uv = k_uv - E_μ[(F_uv)_T] ≤ ε_η` and `E_ν[(A ∪ B)_T]`.
  have hEu := expect_edgesIn_ge_of_hierarchy hx₀ hmax huC (by linarith)
  have hEv := expect_edgesIn_ge_of_hierarchy hx₀ hmax hvC (by linarith)
  have hq_uv_le : (k_uv : ℝ) - expect μ (fun T => ((F_uv ∩ T).card : ℝ)) ≤ ε_η := by
    rw [expect_card_union_of_disjoint μ (disjoint_edgesIn_of_disjoint H.E hdisj_uv)]
    push_cast [k_uv]
    linarith
  have hEμ_AB : expect μ (fun T => (((A ∪ B) ∩ T).card : ℝ)) =
      (∑ f ∈ cut H.E u, x₀ f) + (∑ f ∈ cut H.E v, x₀ f) - 2 * H.bundleWeight e := by
    rw [goodEdges_expect_card_inter_eq_sum hmax.2.1 (union_subset (sdiff_subset.trans (cut_subset _ _))
      (sdiff_subset.trans (cut_subset _ _))), sum_union hdisj_AB,
      sum_sdiff_eq_sub he_sub_u, sum_sdiff_eq_sub he_sub_v]
    dsimp only [Hierarchy.bundleWeight]; ring
  have hEν_bounds := h12.2.1 (A ∪ B) hdisj_AB_F
  rw [← hν_eq] at hEν_bounds
  let q := expect ν (fun T => (((A ∪ B) ∩ T).card : ℝ))
  have hq_lo : 3 - 2 * ε₁₂ - 2 * ε_η ≤ q := by dsimp only [q]; linarith
  have hq_hi : q ≤ 3 + 2 * ε₁₂ + 2 * ε_η := by dsimp only [q]; linarith
  -- Count law `X` of `A_T + B_T` under `ν`: `BS(q)`, log-concave, `X 0 = 0`.
  obtain ⟨hBS, hLC, hlaw⟩ := sr_count_law_props hν_prob hν_SR (A ∪ B)
  let X : ℕ → ℝ := fun k => prob ν (fun T => ((A ∪ B) ∩ T).card = k)
  have hge1_supp : ∀ T, ν T ≠ 0 → 1 ≤ ((A ∪ B) ∩ T).card := by
    intro T hT
    have hμT : μ T ≠ 0 := fun h0 => hT (by simp [ν, cond, h0])
    rw [hAB_eq_cut]
    have hne_uv : (u ∪ v).Nonempty := hu_ne.mono subset_union_left
    have hne_univ : u ∪ v ≠ univ := fun h => by
      have : u₀ ∈ u ∪ v := h.symm ▸ mem_univ u₀
      rcases mem_union.mp this with h1 | h1
      · exact H.u₀_not_mem u huC h1
      · exact H.u₀_not_mem v hvC h1
    exact isSpanningTree_cut_pos (hmax.1.2 T hμT) hne_uv hne_univ
  have hX0 : X 0 = 0 := by
    dsimp only [X]
    rw [prob_congr (Q := fun _ => False) fun T hT => by
      have := hge1_supp T hT; simp only [iff_false]; omega]
    exact prob_false
  have hlaw_ge1 : lawProb X (1 ≤ ·) = 1 := by
    rw [hlaw, prob_congr (Q := fun _ => True) fun T hT => by simp [hge1_supp T hT]]
    exact prob_true hν_prob
  -- Step 1: `p_le2 + p_ge4 ≥ 3 ε₁₂` (Eq. (22)).
  let p_le2 := prob ν (fun T => ((A ∪ B) ∩ T).card ≤ 2)
  let p_ge4 := prob ν (fun T => 4 ≤ ((A ∪ B) ∩ T).card)
  have hgood_prob : 3 * ε₁₂ ≤ probTwoTwoCond H μ u v := by
    rcases (isGoodTopBundle_iff H μ ε₁₂ u v).mp hgood with hnot | hge
    · exact absurd hhalf hnot
    · exact hge
  have hsum_3eps : 3 * ε₁₂ ≤ p_le2 + p_ge4 := by
    have hdisj_ev : ∀ T : Finset (Sym2 V),
        ¬ (((A ∪ B) ∩ T).card ≤ 2 ∧ 4 ≤ ((A ∪ B) ∩ T).card) := fun _ h => by omega
    have hunion_ev : p_le2 + p_ge4 =
        prob ν (fun T => ((A ∪ B) ∩ T).card ≤ 2 ∨ 4 ≤ ((A ∪ B) ∩ T).card) :=
      (prob_or_of_disjoint hdisj_ev).symm
    rw [hunion_ev]
    refine le_trans hgood_prob (prob_mono hν_prob fun T hT => ?_)
    have hcu : (cut H.E u ∩ T).card = (A ∩ T).card + (e ∩ T).card := by
      have hu_eq : cut H.E u = A ∪ e := (sdiff_union_of_subset he_sub_u).symm
      conv_lhs => rw [hu_eq, union_inter_distrib_right]
      exact card_union_of_disjoint (disjoint_sdiff_self_left.mono inter_subset_left inter_subset_left)
    have hcv : (cut H.E v ∩ T).card = (B ∩ T).card + (e ∩ T).card := by
      have hv_eq : cut H.E v = B ∪ e := (sdiff_union_of_subset he_sub_v).symm
      conv_lhs => rw [hv_eq, union_inter_distrib_right]
      exact card_union_of_disjoint (disjoint_sdiff_self_left.mono inter_subset_left inter_subset_left)
    have hadd := hcard_add T
    omega
  -- Step 2: `1/4 ≤ X 3` by Lemma 2.21 (`bs_prob_three_ge_quarter`).
  have hX3_ge : (1 / 4 : ℝ) ≤ X 3 :=
    bs_prob_three_ge_quarter hBS hlaw_ge1 (by linarith) (by linarith)
  -- Express `p_le2`, `p_ge4`, `q` as finite sums over `Icc 0 N` with `N = (A ∪ B).card + 4`.
  let N := (A ∪ B).card + 4
  have hleN : ∀ T : Finset (Sym2 V), ((A ∪ B) ∩ T).card ≤ N := fun T =>
    le_trans (card_le_card inter_subset_left) (Nat.le_add_right _ _)
  have hsum_prob : ∀ (I : Finset ℕ),
      ∑ k ∈ I, X k = prob ν (fun T => ((A ∪ B) ∩ T).card ∈ I) := by
    intro I
    simp only [X, prob]
    rw [sum_comm]
    refine sum_congr rfl fun T _ => ?_
    by_cases hmem : ((A ∪ B) ∩ T).card ∈ I
    · simp only [hmem, ↓reduceIte]
      rw [sum_eq_single ((A ∪ B) ∩ T).card]
      · simp
      · intro k _ hne; simp [Ne.symm hne]
      · intro hnot; exact absurd hmem hnot
    · simp only [hmem, ↓reduceIte]
      refine sum_eq_zero fun k hk => ?_
      have hne : ((A ∪ B) ∩ T).card ≠ k := fun h => hmem (h ▸ hk)
      simp [hne]
  have hp_le2_eq : p_le2 = X 1 + X 2 := by
    have h1 : ∑ k ∈ ({1, 2} : Finset ℕ), X k = X 1 + X 2 := by simp
    rw [← h1, hsum_prob]
    exact prob_congr fun T hT => by
      have h1' := hge1_supp T hT
      simp only [mem_insert, mem_singleton]; omega
  have hp_ge4_eq : p_ge4 = ∑ k ∈ Icc 4 N, X k := by
    rw [hsum_prob]
    exact prob_congr fun T _ => by
      have := hleN T; simp only [mem_Icc]; omega
  have hX3_eq : X 3 = 1 - p_le2 - p_ge4 := by
    have htot : ∑ k ∈ Icc 0 N, X k = 1 := by
      rw [hsum_prob, prob_congr (Q := fun _ => True) fun T _ => by simp [hleN T]]
      exact prob_true hν_prob
    have hsplit : Icc 0 N = {0, 1, 2, 3} ∪ Icc 4 N := by
      ext k; simp only [mem_Icc, mem_union, mem_insert, mem_singleton]; omega
    have hdisjI : Disjoint ({0, 1, 2, 3} : Finset ℕ) (Icc 4 N) := by
      rw [disjoint_left]; intro k hk; simp only [mem_insert, mem_singleton] at hk
      simp only [mem_Icc]; omega
    rw [hsplit, sum_union hdisjI] at htot
    simp only [sum_insert (by decide : (0 : ℕ) ∉ ({1, 2, 3} : Finset ℕ)),
      sum_insert (by decide : (1 : ℕ) ∉ ({2, 3} : Finset ℕ)),
      sum_insert (by decide : (2 : ℕ) ∉ ({3} : Finset ℕ)), sum_singleton] at htot
    linarith
  have hq_eq_sum : q = X 1 + 2 * X 2 + 3 * X 3 + ∑ k ∈ Icc 4 N, X k * (k : ℝ) := by
    have htot : q = ∑ k ∈ Icc 0 N, X k * (k : ℝ) := by
      have h1 : ∑ k ∈ Icc 0 N, X k * (k : ℝ) =
          ∑ k ∈ Icc 0 N, ∑ T : Finset (Sym2 V), if ((A ∪ B) ∩ T).card = k then ν T * (k : ℝ) else 0 := by
        refine sum_congr rfl fun k _ => ?_
        dsimp only [X, prob]
        rw [sum_mul]
        exact sum_congr rfl fun T _ => by by_cases h : ((A ∪ B) ∩ T).card = k <;> simp [h]
      rw [h1, sum_comm]
      dsimp only [q, expect]
      refine sum_congr rfl fun T _ => ?_
      rw [sum_eq_single ((A ∪ B) ∩ T).card]
      · simp
      · intro k _ hne; simp [Ne.symm hne]
      · intro hnot; exact absurd (mem_Icc.mpr ⟨Nat.zero_le _, hleN T⟩) hnot
    have hsplit : Icc 0 N = {0, 1, 2, 3} ∪ Icc 4 N := by
      ext k; simp only [mem_Icc, mem_union, mem_insert, mem_singleton]; omega
    have hdisjI : Disjoint ({0, 1, 2, 3} : Finset ℕ) (Icc 4 N) := by
      rw [disjoint_left]; intro k hk; simp only [mem_insert, mem_singleton] at hk
      simp only [mem_Icc]; omega
    rw [htot, hsplit, sum_union hdisjI]
    simp only [sum_insert (by decide : (0 : ℕ) ∉ ({1, 2, 3} : Finset ℕ)),
      sum_insert (by decide : (1 : ℕ) ∉ ({2, 3} : Finset ℕ)),
      sum_insert (by decide : (2 : ℕ) ∉ ({3} : Finset ℕ)), sum_singleton]
    push_cast; linarith only [hX0]
  have ⟨hp_le2_ge, hp_ge4_ge⟩ := lemma_5_15_algebra (X := X) (N := N) (by omega)
    hε₁₂_pos hε₁₂ hεη (fun k => prob_nonneg hν_prob _) (hLC N).1 (hLC N).2
    hq_lo hq_hi hsum_3eps hX3_ge hp_le2_eq hp_ge4_eq hX3_eq hq_eq_sum
  -- Rewrite `(A ∩ T).card + (B ∩ T).card` back via `hcard_add`.
  refine ⟨?_, ?_⟩
  · rw [prob_congr (Q := fun T => ((A ∪ B) ∩ T).card ≤ 2) fun T _ => by rw [hcard_add T]]
    exact hp_le2_ge
  · rw [prob_congr (Q := fun T => 4 ≤ ((A ∪ B) ∩ T).card) fun T _ => by rw [hcard_add T]]
    exact hp_ge4_ge

end MetricTSP
