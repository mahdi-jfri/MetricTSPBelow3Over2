module

public import MetricTSP.Basic.Measures
public import MetricTSP.Cited.StronglyRayleigh
public import MetricTSP.Cited.Hoeffding
public import MetricTSP.MaxFlow.RandEvent

import MetricTSP.MaxFlow.Lemma57
import MetricTSP.MaxFlow.MaxFlowMinCut
import MetricTSP.Prelim.StronglyRayleigh
import MetricTSP.Gurvits.UpDownTruncation
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Conditioning while preserving marginals (Proposition 5.6)

This file formalizes **Proposition 5.6** (`lem:maxflow`, `maxflow.tex:3–13, 64–119`):
for a homogeneous SR probability distribution `μ` and disjoint sets `A, B` with
`E[A_T], E[B_T] ∈ [1 - ε, 1 + ε]` and `330 ε < ζ < 0.002`, there exists a randomized event
`a : Finset ι → ℝ` (`IsRandEvent a`, depending only on `A ∪ B`) of probability at least
`0.0246 ζ² (1 - ζ / 2.1 - ε)` such that:
1. `P[A_T = B_T = 1 | ℰ] = 1` (equivalently, every `T` with `μ T ≠ 0` and `a T ≠ 0` has
   `A_T = B_T = 1`),
2. `∑ e ∈ A, |P[e] - P[e | ℰ]| ≤ ζ`,
3. `∑ e ∈ B, |P[e] - P[e | ℰ]| ≤ ζ`.

The proof builds the 4-layer bipartite network on `BipFlowVert A B` (representing `{s, t} ∪ A ∪ B`,
defined in `MetricTSP/MaxFlow/MaxFlowMinCut.lean`), computes its cut capacity (`cutCap_bipCap`),
lower-bounds every `s`–`t` cut using `lemma_5_7_ext` and `lemma_5_7_large`, extracts a maximum flow
via `exists_feasibleFlow_ge_of_cutCap_ge`, and defines the randomized acceptance function `a` from
the flow values `z_{e,f} / y_{e,f}`.
-/

public section

namespace MetricTSP

open Finset MetricTSP.MaxFlow

/-! ### Corrected `ℓ₁` marginal-preservation bound -/

/-- Corrected `ℓ₁` bound for parts (ii) and (iii) of Proposition 5.6 (`maxflow.tex:75–82`).

Uses `|x_e - q_e| = 2 max(q_e - x_e, 0) - (q_e - x_e)` to account for `∑_{e ∈ F} x_e ∈ [1 - ε, 1 + ε]`
(rather than `1`), adding `∑_{e ∈ F} x_e - 1 ≤ ε` to the upper bound, which remains `≤ ζ` for
`330 ε < ζ < 0.002`. -/
private lemma l1_bound_of_upper {ι : Type*} {F : Finset ι} {x q : ι → ℝ} {ε ζ : ℝ}
    (hε : 0 ≤ ε) (hζ_lo : 330 * ε < ζ) (hζ_hi : ζ < 2 / 1000)
    (hx_nn : ∀ e ∈ F, 0 ≤ x e) (hx_sum : ∑ e ∈ F, x e ≤ 1 + ε)
    (hq_sum : ∑ e ∈ F, q e = 1)
    (hq_le : ∀ e ∈ F, q e ≤ x e / (1 - ζ / (21 / 10) - ε)) :
    ∑ e ∈ F, |x e - q e| ≤ ζ := by
  set d : ℝ := 1 - ζ / (21 / 10) - ε
  have hd_pos : 0 < d := by dsimp only [d]; linarith only [hε, hζ_lo, hζ_hi]
  have hnum_nn : 0 ≤ ζ / (21 / 10) + ε := by linarith only [hε, hζ_lo]
  have hpt : ∀ e ∈ F, |x e - q e| = 2 * max (q e - x e) 0 - (q e - x e) := by
    intro e _
    rw [abs_sub_comm]
    rcases le_total (q e - x e) 0 with h | h
    · rw [abs_of_nonpos h, max_eq_right h]; ring
    · rw [abs_of_nonneg h, max_eq_left h]; ring
  have hmax_le : ∀ e ∈ F, max (q e - x e) 0 ≤ x e * ((ζ / (21 / 10) + ε) / d) := by
    intro e he
    refine max_le ?_ (mul_nonneg (hx_nn e he) (div_nonneg hnum_nn hd_pos.le))
    have h1 := hq_le e he
    have heq : x e / d - x e = x e * ((ζ / (21 / 10) + ε) / d) := by
      have hd_ne : d ≠ 0 := hd_pos.ne'
      field_simp [hd_ne]
      dsimp only [d]
      ring
    linarith only [h1, heq]
  have hsum_abs : ∑ e ∈ F, |x e - q e| =
      2 * (∑ e ∈ F, max (q e - x e) 0) + ((∑ e ∈ F, x e) - 1) := by
    rw [sum_congr rfl hpt, sum_sub_distrib, ← mul_sum, sum_sub_distrib, hq_sum]
    ring
  have hsum_max : ∑ e ∈ F, max (q e - x e) 0 ≤ (1 + ε) * ((ζ / (21 / 10) + ε) / d) := by
    calc
      ∑ e ∈ F, max (q e - x e) 0
          ≤ ∑ e ∈ F, x e * ((ζ / (21 / 10) + ε) / d) := sum_le_sum hmax_le
      _ = (∑ e ∈ F, x e) * ((ζ / (21 / 10) + ε) / d) := (sum_mul ..).symm
      _ ≤ (1 + ε) * ((ζ / (21 / 10) + ε) / d) :=
          mul_le_mul_of_nonneg_right hx_sum (div_nonneg hnum_nn hd_pos.le)
  have hfinal : 2 * ((1 + ε) * ((ζ / (21 / 10) + ε) / d)) + ε ≤ ζ := by
    have hmul_eq : 2 * ((1 + ε) * ((ζ / (21 / 10) + ε) / d)) =
        (2 * (1 + ε) * (ζ / (21 / 10) + ε)) / d := by ring
    rw [hmul_eq, ← le_sub_iff_add_le, div_le_iff₀ hd_pos]
    dsimp only [d]
    nlinarith only [hε, hζ_lo, hζ_hi]
  linarith only [hsum_abs, hsum_max, hx_sum, hfinal]

/-! ### Modular steps for Proposition 5.6 -/

/-- Sum of pair probabilities `y e f` over `S_A ⊆ A` and `oS_B ⊆ B` equals
`P[(S_A)_T = (oS_B)_T = A_T = B_T = 1] / p₁₁`. -/
private lemma sum_pair_prob_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ : Finset ι → ℝ) {A B S_A oS_B : Finset ι} (hSA : S_A ⊆ A) (hoSB : oS_B ⊆ B) (p₁₁ : ℝ) :
    ∑ e ∈ S_A, ∑ f ∈ oS_B,
      (prob μ (fun T => e ∈ T ∧ f ∈ T ∧ (A ∩ T).card = 1 ∧ (B ∩ T).card = 1) / p₁₁) =
    prob μ (fun T => (S_A ∩ T).card = 1 ∧ (oS_B ∩ T).card = 1 ∧
      (A ∩ T).card = 1 ∧ (B ∩ T).card = 1) / p₁₁ := by
  classical
  simp only [← sum_div]
  congr 1
  simp only [prob]
  trans (∑ T : Finset ι, ∑ e ∈ S_A, ∑ f ∈ oS_B,
      if e ∈ T ∧ f ∈ T ∧ (A ∩ T).card = 1 ∧ (B ∩ T).card = 1 then μ T else 0)
  · calc
      _ = ∑ e ∈ S_A, ∑ T : Finset ι, ∑ f ∈ oS_B,
            if e ∈ T ∧ f ∈ T ∧ (A ∩ T).card = 1 ∧ (B ∩ T).card = 1 then μ T else 0 := by
          refine sum_congr rfl fun e _ => ?_
          rw [sum_comm]
          refine sum_congr rfl fun T _ => sum_congr rfl fun f _ => by
            by_cases h : e ∈ T ∧ f ∈ T ∧ (A ∩ T).card = 1 ∧ (B ∩ T).card = 1 <;> simp [h]
      _ = _ := sum_comm
  refine sum_congr rfl fun T _ => ?_
  by_cases hAB : (A ∩ T).card = 1 ∧ (B ∩ T).card = 1
  · obtain ⟨e₀, he₀⟩ := Finset.card_eq_one.mp hAB.1
    obtain ⟨f₀, hf₀⟩ := Finset.card_eq_one.mp hAB.2
    have hA_iff : ∀ e ∈ A, e ∈ T ↔ e = e₀ := fun e heA => by
      have : e ∈ A ∩ T ↔ e ∈ ({e₀} : Finset ι) := by rw [he₀]
      simpa [heA] using this
    have hB_iff : ∀ f ∈ B, f ∈ T ↔ f = f₀ := fun f hfB => by
      have : f ∈ B ∩ T ↔ f ∈ ({f₀} : Finset ι) := by rw [hf₀]
      simpa [hfB] using this
    have he₀_mem : e₀ ∈ A ∩ T := by rw [he₀]; exact mem_singleton_self e₀
    have hf₀_mem : f₀ ∈ B ∩ T := by rw [hf₀]; exact mem_singleton_self f₀
    have hSA_eq : S_A ∩ T = if e₀ ∈ S_A then {e₀} else ∅ := by
      ext e
      by_cases he : e₀ ∈ S_A
      · simp only [he, ↓reduceIte, mem_inter, mem_singleton]
        exact ⟨fun ⟨h1, h2⟩ => (hA_iff e (hSA h1)).mp h2,
          fun h => h ▸ ⟨he, (mem_inter.mp he₀_mem).2⟩⟩
      · simp only [he, ↓reduceIte, mem_inter, notMem_empty, iff_false, not_and]
        intro h1 h2
        exact he ((hA_iff e (hSA h1)).mp h2 ▸ h1)
    have hoSB_eq : oS_B ∩ T = if f₀ ∈ oS_B then {f₀} else ∅ := by
      ext f
      by_cases hf : f₀ ∈ oS_B
      · simp only [hf, ↓reduceIte, mem_inter, mem_singleton]
        exact ⟨fun ⟨h1, h2⟩ => (hB_iff f (hoSB h1)).mp h2,
          fun h => h ▸ ⟨hf, (mem_inter.mp hf₀_mem).2⟩⟩
      · simp only [hf, ↓reduceIte, mem_inter, notMem_empty, iff_false, not_and]
        intro h1 h2
        exact hf ((hB_iff f (hoSB h1)).mp h2 ▸ h1)
    by_cases he : e₀ ∈ S_A <;> by_cases hf : f₀ ∈ oS_B
    · simp only [hSA_eq, hoSB_eq, he, hf, ↓reduceIte, card_singleton, hAB, and_self]
      rw [sum_eq_single e₀]
      · rw [sum_eq_single f₀]
        · simp [(mem_inter.mp he₀_mem).2, (mem_inter.mp hf₀_mem).2]
        · intro f hfB hne
          have : f ∉ T := fun h => hne ((hB_iff f (hoSB hfB)).mp h)
          simp [this]
        · intro h; exact absurd hf h
      · intro e heA hne
        refine sum_eq_zero fun f _ => ?_
        have : e ∉ T := fun h => hne ((hA_iff e (hSA heA)).mp h)
        simp [this]
      · intro h; exact absurd he h
    · simp only [hSA_eq, hoSB_eq, he, hf, ↓reduceIte, card_singleton, card_empty,
        Nat.zero_ne_one, false_and, and_false]
      refine sum_eq_zero fun e _ => sum_eq_zero fun f hfB => ?_
      have : f ∉ T := fun h => hf ((hB_iff f (hoSB hfB)).mp h ▸ hfB)
      simp [this]
    · simp only [hSA_eq, hoSB_eq, he, hf, ↓reduceIte, card_singleton, card_empty,
        Nat.zero_ne_one, false_and]
      refine sum_eq_zero fun e heA => sum_eq_zero fun f _ => ?_
      have : e ∉ T := fun h => he ((hA_iff e (hSA heA)).mp h ▸ heA)
      simp [this]
    · simp only [hSA_eq, hoSB_eq, he, hf, ↓reduceIte, card_empty,
        Nat.zero_ne_one, false_and]
      refine sum_eq_zero fun e heA => sum_eq_zero fun f _ => ?_
      have : e ∉ T := fun h => he ((hA_iff e (hSA heA)).mp h ▸ heA)
      simp [this]
  · have hnot : ¬ ((S_A ∩ T).card = 1 ∧ (oS_B ∩ T).card = 1 ∧
        (A ∩ T).card = 1 ∧ (B ∩ T).card = 1) := fun h => hAB ⟨h.2.2.1, h.2.2.2⟩
    simp only [hnot, ↓reduceIte]
    refine sum_eq_zero fun e _ => sum_eq_zero fun f _ => ?_
    have hnot' : ¬ (e ∈ T ∧ f ∈ T ∧ (A ∩ T).card = 1 ∧ (B ∩ T).card = 1) :=
      fun h => hAB ⟨h.2.2.1, h.2.2.2⟩
    simp [hnot']

/-- Every `s`–`t` cut in the bipartite network of Proposition 5.6 has capacity at least
`β * (1 - ε - ζ / 2.1)`. Uses `lemma_5_7_ext` for `γ - ε < 0.005` and `lemma_5_7_large` for
`0.005 ≤ γ - ε ≤ 1` (see `corrections/paper.md`, "Proposition 5.6, the lower bound on cuts"). -/
private lemma cutCap_bipCap_lower_bound
    (hCondOut : SRClosedCondOut) (hNA : SRNegativelyAssociated)
    (hProj : SRClosedProjection) (hTrunc : SRClosedTruncation)
    (hSD : Theorem_2_10_Statement) (hLC : SRRankSeqLogConcave)
    (hBS : SRRankSeqBernoulliSum) (hHoeff : Theorem_2_15_Statement)
    (hHoeff4 : Hoeffding_Theorem_4_Statement)
    {ι : Type} [Fintype ι] [DecidableEq ι]
    {μ : Finset ι → ℝ} {d : ℕ} (hprob : IsProbMeasure μ) (hSR : IsStronglyRayleigh μ)
    (hhom : IsHomogeneous μ d)
    {A B : Finset ι} (hdisj : Disjoint A B)
    {ε ζ : ℝ} (hζ_lo : 330 * ε < ζ) (hζ_hi : ζ < 2 / 1000)
    (hA_lo : 1 - ε ≤ expect μ (fun T => ((A ∩ T).card : ℝ)))
    (hA_hi : expect μ (fun T => ((A ∩ T).card : ℝ)) ≤ 1 + ε)
    (hB_lo : 1 - ε ≤ expect μ (fun T => ((B ∩ T).card : ℝ)))
    (hB_hi : expect μ (fun T => ((B ∩ T).card : ℝ)) ≤ 1 + ε)
    (hp₁₁_pos : 0 < prob μ (fun T => (A ∩ T).card = 1 ∧ (B ∩ T).card = 1))
    {X : Finset (BipFlowVert A B)} (hs : bipSource ∈ X) (ht : bipSink ∉ X) :
    let p₁₁ := prob μ (fun T => (A ∩ T).card = 1 ∧ (B ∩ T).card = 1)
    let x := marginal μ
    let y : ι → ι → ℝ := fun e f =>
      prob μ (fun T => e ∈ T ∧ f ∈ T ∧ (A ∩ T).card = 1 ∧ (B ∩ T).card = 1) / p₁₁
    let β := (11 / 100 : ℝ) * ((473 / 1000 : ℝ) * ζ) ^ 2 / p₁₁
    β * (1 - ε - ζ / (21 / 10)) ≤ cutCap (bipCap x y β) X := by
  classical
  intro p₁₁ x y β
  have hε_nn : 0 ≤ ε := by linarith only [hA_lo, hA_hi]
  have hζ_pos : 0 < ζ := by linarith only [hε_nn, hζ_lo]
  have hβ_pos : 0 < β :=
    div_pos (mul_pos (by norm_num) (sq_pos_of_pos (by linarith only [hζ_pos]))) hp₁₁_pos
  have hx_nn : ∀ e, 0 ≤ x e := fun e => prob_nonneg hprob _
  have hy_nn : ∀ e f, 0 ≤ y e f := fun e f => div_nonneg (prob_nonneg hprob _) hp₁₁_pos.le
  have hxA_sum : ∑ e ∈ A, x e = expect μ (fun T => ((A ∩ T).card : ℝ)) :=
    (expect_card_inter μ A).symm
  have hxB_sum : ∑ f ∈ B, x f = expect μ (fun T => ((B ∩ T).card : ℝ)) :=
    (expect_card_inter μ B).symm
  rw [cutCap_bipCap x y β hs ht]
  let S_A := A.filter (fun e => ∃ h : e ∈ A, bipLeft (B := B) ⟨e, h⟩ ∈ X)
  let S_B := B.filter (fun f => ∃ h : f ∈ B, bipRight (A := A) ⟨f, h⟩ ∈ X)
  have hSA_sub : S_A ⊆ A := filter_subset _ A
  have hSB_sub : S_B ⊆ B := filter_subset _ B
  have hA_part : ∑ e ∈ A \ S_A, x e + ∑ e ∈ S_A, x e = ∑ e ∈ A, x e := sum_sdiff hSA_sub
  have hB_part : ∑ f ∈ B \ S_B, x f + ∑ f ∈ S_B, x f = ∑ f ∈ B, x f := sum_sdiff hSB_sub
  by_cases hcase : ∑ e ∈ S_A, x e - ζ / (21 / 10) ≤ ∑ f ∈ S_B, x f
  · have hy_sum_nn : 0 ≤ ∑ e ∈ S_A, ∑ f ∈ B \ S_B, y e f :=
      sum_nonneg fun e _ => sum_nonneg fun f _ => hy_nn e f
    have hstep : 1 - ε - ζ / (21 / 10) ≤ (∑ e ∈ A \ S_A, x e) + (∑ f ∈ S_B, x f) := by
      linarith only [hcase, hA_part, hxA_sum, hA_lo]
    have hmul := mul_le_mul_of_nonneg_left hstep hβ_pos.le
    linarith only [hmul, hy_sum_nn]
  · push Not at hcase
    let γ : ℝ := (∑ e ∈ S_A, x e) - (∑ f ∈ S_B, x f)
    have hγ_gt : ζ / (21 / 10) < γ := by dsimp only [γ]; linarith only [hcase]
    have hγ_le : γ ≤ 1 + ε := by
      have hSA_le : ∑ e ∈ S_A, x e ≤ ∑ e ∈ A, x e :=
        sum_le_sum_of_subset_of_nonneg hSA_sub fun e _ _ => hx_nn e
      have hSB_nn : 0 ≤ ∑ f ∈ S_B, x f := sum_nonneg fun f _ => hx_nn f
      dsimp only [γ]; linarith only [hSA_le, hxA_sum, hA_hi, hSB_nn]
    let α : ℝ := γ - ε
    have hα_ge : (473 / 1000 : ℝ) * ζ < α := by
      dsimp only [α]; linarith only [hγ_gt, hζ_lo, hζ_pos]
    have hα_100ε : 100 * ε < α := by linarith only [hα_ge, hζ_lo, hε_nn]
    have hα_le1 : α ≤ 1 := by dsimp only [α]; linarith only [hγ_le]
    have hAB'_exp : 1 + α ≤ expect μ (fun T => (((S_A ∪ (B \ S_B)) ∩ T).card : ℝ)) := by
      have hdisj' : Disjoint S_A (B \ S_B) := hdisj.mono hSA_sub sdiff_subset
      rw [expect_card_inter, sum_union hdisj']
      change 1 + α ≤ (∑ e ∈ S_A, x e) + ∑ f ∈ B \ S_B, x f
      dsimp only [α, γ]
      linarith only [hB_part, hxB_sum, hB_lo]
    have hprob_ge : β * p₁₁ * (γ - ζ / (21 / 10)) ≤
        prob μ (fun T => (S_A ∩ T).card = 1 ∧ ((B \ S_B) ∩ T).card = 1 ∧
          (A ∩ T).card = 1 ∧ (B ∩ T).card = 1) := by
      have hβp : β * p₁₁ = (11 / 100 : ℝ) * ((473 / 1000 : ℝ) * ζ) ^ 2 := by
        have hp11_ne : p₁₁ ≠ 0 := hp₁₁_pos.ne'
        dsimp only [β]; field_simp [hp11_ne]
      rw [hβp]
      by_cases hα_small : α < 5 / 1000
      · have h57 := lemma_5_7_ext hCondOut hNA hProj hTrunc hSD hLC hBS hHoeff hHoeff4
          hprob hSR hhom hdisj hSA_sub sdiff_subset hA_lo hA_hi hB_lo hB_hi
          hAB'_exp hα_100ε hα_small
        refine le_trans ?_ h57
        have h1 : ((473 / 1000 : ℝ) * ζ) ^ 2 ≤ α ^ 2 := by nlinarith only [hα_ge, hζ_pos]
        have h2 : γ - ζ / (21 / 10) ≤ α := by dsimp only [α]; linarith only [hζ_lo, hζ_pos]
        have h3 : ((473 / 1000 : ℝ) * ζ) ^ 2 * (γ - ζ / (21 / 10)) ≤ α ^ 2 * α :=
          mul_le_mul h1 h2 (by linarith only [hγ_gt]) (sq_nonneg α)
        have hα3 : α ^ 2 * α = α ^ 3 := by ring
        linarith only [h3, hα3]
      · push Not at hα_small
        have h57 := lemma_5_7_large hCondOut hNA hProj hTrunc hSD hLC hBS hHoeff hHoeff4
          hprob hSR hhom hdisj hSA_sub sdiff_subset hA_lo hA_hi hB_lo hB_hi
          hAB'_exp hα_100ε hα_le1 (by linarith only [hζ_lo, hζ_hi])
        refine le_trans ?_ h57
        have h1 : (11 / 100 : ℝ) * ((473 / 1000 : ℝ) * ζ) ^ 2 ≤ (2 / 100 : ℝ) * α ^ 2 := by
          have hζsq : ζ ^ 2 ≤ (2 / 1000 : ℝ) ^ 2 := by nlinarith only [hζ_pos, hζ_hi]
          have hαsq : (5 / 1000 : ℝ) ^ 2 ≤ α ^ 2 := by nlinarith only [hα_small]
          linarith only [hζsq, hαsq]
        have h2 : γ - ζ / (21 / 10) ≤ α := by dsimp only [α]; linarith only [hζ_lo, hζ_pos]
        have h3 : ((11 / 100 : ℝ) * ((473 / 1000 : ℝ) * ζ) ^ 2) * (γ - ζ / (21 / 10)) ≤
            ((2 / 100 : ℝ) * α ^ 2) * α :=
          mul_le_mul h1 h2 (by linarith only [hγ_gt]) (mul_nonneg (by norm_num) (sq_nonneg α))
        have hα3 : ((2 / 100 : ℝ) * α ^ 2) * α = (2 / 100 : ℝ) * α ^ 3 := by ring
        linarith only [h3, hα3]
    have hy_ge : β * (γ - ζ / (21 / 10)) ≤ ∑ e ∈ S_A, ∑ f ∈ B \ S_B, y e f := by
      rw [sum_pair_prob_eq μ hSA_sub sdiff_subset p₁₁, le_div_iff₀ hp₁₁_pos]
      linarith only [hprob_ge]
    have hfirst : β * (1 - ε - γ) ≤ β * (∑ e ∈ A \ S_A, x e) + β * (∑ f ∈ S_B, x f) := by
      have hstep : 1 - ε - γ ≤ (∑ e ∈ A \ S_A, x e) + ∑ f ∈ S_B, x f := by
        dsimp only [γ]; linarith only [hA_part, hxA_sum, hA_lo]
      have hmul := mul_le_mul_of_nonneg_left hstep hβ_pos.le
      linarith only [hmul]
    linarith only [hfirst, hy_ge]

/-- Constructing the randomized event `a` and verifying all properties of Proposition 5.6 from a
feasible bipartite flow `z` of total value `≥ β * (1 - ζ / 2.1 - ε)`. -/
private lemma randEvent_of_bipFlow {ι : Type*} [Fintype ι] [DecidableEq ι]
    {μ : Finset ι → ℝ} (hprob : IsProbMeasure μ) {A B : Finset ι}
    {ε ζ : ℝ} (hε_nn : 0 ≤ ε) (hζ_lo : 330 * ε < ζ) (hζ_hi : ζ < 2 / 1000)
    (hA_hi : expect μ (fun T => ((A ∩ T).card : ℝ)) ≤ 1 + ε)
    (hB_hi : expect μ (fun T => ((B ∩ T).card : ℝ)) ≤ 1 + ε)
    (hp₁₁_pos : 0 < prob μ (fun T => (A ∩ T).card = 1 ∧ (B ∩ T).card = 1))
    {z : ι → ι → ℝ}
    (hz_bounds : ∀ e ∈ A, ∀ f ∈ B, 0 ≤ z e f ∧ z e f ≤
      prob μ (fun T => e ∈ T ∧ f ∈ T ∧ (A ∩ T).card = 1 ∧ (B ∩ T).card = 1) /
        prob μ (fun T => (A ∩ T).card = 1 ∧ (B ∩ T).card = 1))
    (hz_row : ∀ e ∈ A, ∑ f ∈ B, z e f ≤
      ((11 / 100 : ℝ) * ((473 / 1000 : ℝ) * ζ) ^ 2 /
        prob μ (fun T => (A ∩ T).card = 1 ∧ (B ∩ T).card = 1)) * marginal μ e)
    (hz_col : ∀ f ∈ B, ∑ e ∈ A, z e f ≤
      ((11 / 100 : ℝ) * ((473 / 1000 : ℝ) * ζ) ^ 2 /
        prob μ (fun T => (A ∩ T).card = 1 ∧ (B ∩ T).card = 1)) * marginal μ f)
    (hztot_ge :
      ((11 / 100 : ℝ) * ((473 / 1000 : ℝ) * ζ) ^ 2 /
        prob μ (fun T => (A ∩ T).card = 1 ∧ (B ∩ T).card = 1)) * (1 - ζ / (21 / 10) - ε) ≤
      ∑ e ∈ A, ∑ f ∈ B, z e f) :
    ∃ a : Finset ι → ℝ,
      IsRandEvent a ∧
      DependsOn a (A ∪ B) ∧
      (246 / 10000 : ℝ) * ζ ^ 2 * (1 - ζ / (21 / 10) - ε) ≤ randProb μ a ∧
      prob (condRand μ a) (fun T => (A ∩ T).card = 1 ∧ (B ∩ T).card = 1) = 1 ∧
      (∀ T, μ T ≠ 0 → a T ≠ 0 → (A ∩ T).card = 1 ∧ (B ∩ T).card = 1) ∧
      ∑ e ∈ A, |marginal μ e - marginal (condRand μ a) e| ≤ ζ ∧
      ∑ e ∈ B, |marginal μ e - marginal (condRand μ a) e| ≤ ζ := by
  classical
  set p₁₁ : ℝ := prob μ (fun T => (A ∩ T).card = 1 ∧ (B ∩ T).card = 1)
  set x : ι → ℝ := marginal μ
  set y : ι → ι → ℝ := fun e f =>
    prob μ (fun T => e ∈ T ∧ f ∈ T ∧ (A ∩ T).card = 1 ∧ (B ∩ T).card = 1) / p₁₁
  set β : ℝ := (11 / 100 : ℝ) * ((473 / 1000 : ℝ) * ζ) ^ 2 / p₁₁
  set ztot : ℝ := ∑ e ∈ A, ∑ f ∈ B, z e f
  have hζ_pos : 0 < ζ := by linarith only [hε_nn, hζ_lo]
  have hdenom_pos : 0 < 1 - ζ / (21 / 10) - ε := by linarith only [hε_nn, hζ_lo, hζ_hi]
  have hβ_pos : 0 < β :=
    div_pos (mul_pos (by norm_num) (sq_pos_of_pos (by linarith only [hζ_pos]))) hp₁₁_pos
  have hx_nn : ∀ e, 0 ≤ x e := fun e => prob_nonneg hprob _
  have hy_nn : ∀ e f, 0 ≤ y e f := fun e f => div_nonneg (prob_nonneg hprob _) hp₁₁_pos.le
  have hztot_pos : 0 < ztot := lt_of_lt_of_le (mul_pos hβ_pos hdenom_pos) hztot_ge
  let a : Finset ι → ℝ := fun T =>
    if (A ∩ T).card = 1 ∧ (B ∩ T).card = 1 then
      ∑ e ∈ A ∩ T, ∑ f ∈ B ∩ T, if y e f = 0 then 0 else z e f / y e f
    else 0
  have ha_rand : IsRandEvent a := by
    intro T
    dsimp only [a]
    split_ifs with hAB
    · obtain ⟨e₀, he₀⟩ := Finset.card_eq_one.mp hAB.1
      obtain ⟨f₀, hf₀⟩ := Finset.card_eq_one.mp hAB.2
      rw [he₀, hf₀, sum_singleton, sum_singleton]
      have he₀A : e₀ ∈ A := (mem_inter.mp (by rw [he₀]; exact mem_singleton_self e₀)).1
      have hf₀B : f₀ ∈ B := (mem_inter.mp (by rw [hf₀]; exact mem_singleton_self f₀)).1
      obtain ⟨hz0, hzy⟩ := hz_bounds e₀ he₀A f₀ hf₀B
      split_ifs with hy0
      · exact ⟨le_rfl, zero_le_one⟩
      · have hy_pos : 0 < y e₀ f₀ := lt_of_le_of_ne (hy_nn e₀ f₀) (Ne.symm hy0)
        exact ⟨div_nonneg hz0 hy_pos.le, (div_le_one hy_pos).mpr hzy⟩
    · exact ⟨le_rfl, zero_le_one⟩
  have ha_dep : DependsOn a (A ∪ B) := by
    intro T₁ T₂ hEq
    have hA_eq : A ∩ T₁ = A ∩ T₂ := by
      ext e
      have h := Finset.ext_iff.mp hEq e
      simp only [mem_inter, mem_union] at h ⊢
      tauto
    have hB_eq : B ∩ T₁ = B ∩ T₂ := by
      ext f
      have h := Finset.ext_iff.mp hEq f
      simp only [mem_inter, mem_union] at h ⊢
      tauto
    simp only [a, hA_eq, hB_eq]
  have hpair_mass : ∀ e ∈ A, ∀ f ∈ B,
      (∑ T : Finset ι,
        if e ∈ T ∧ f ∈ T ∧ (A ∩ T).card = 1 ∧ (B ∩ T).card = 1 then μ T * a T else 0) =
      z e f * p₁₁ := by
    intro e heA f hfB
    have ha_val : ∀ T : Finset ι, e ∈ T → f ∈ T → (A ∩ T).card = 1 → (B ∩ T).card = 1 →
        a T = if y e f = 0 then 0 else z e f / y e f := by
      intro T heT hfT hA1 hB1
      have hAT : A ∩ T = {e} := by
        obtain ⟨e₀, he₀⟩ := Finset.card_eq_one.mp hA1
        have : e = e₀ := mem_singleton.mp (he₀ ▸ mem_inter.mpr ⟨heA, heT⟩)
        rwa [this]
      have hBT : B ∩ T = {f} := by
        obtain ⟨f₀, hf₀⟩ := Finset.card_eq_one.mp hB1
        have : f = f₀ := mem_singleton.mp (hf₀ ▸ mem_inter.mpr ⟨hfB, hfT⟩)
        rwa [this]
      simp [a, hAT, hBT]
    by_cases hy0 : y e f = 0
    · have hz0 : z e f = 0 :=
        le_antisymm (hy0 ▸ (hz_bounds e heA f hfB).2) (hz_bounds e heA f hfB).1
      rw [hz0, zero_mul]
      refine sum_eq_zero fun T _ => ?_
      split_ifs with h
      · rw [ha_val T h.1 h.2.1 h.2.2.1 h.2.2.2]
        simp [hy0]
      · rfl
    · have hsum : (∑ T : Finset ι,
          if e ∈ T ∧ f ∈ T ∧ (A ∩ T).card = 1 ∧ (B ∩ T).card = 1 then μ T * a T else 0) =
        prob μ (fun T => e ∈ T ∧ f ∈ T ∧ (A ∩ T).card = 1 ∧ (B ∩ T).card = 1) *
          (z e f / y e f) := by
        rw [prob, sum_mul]
        refine sum_congr rfl fun T _ => ?_
        split_ifs with h
        · rw [ha_val T h.1 h.2.1 h.2.2.1 h.2.2.2]
          simp [hy0]
        · rw [zero_mul]
      rw [hsum]
      have hy_def : prob μ (fun T => e ∈ T ∧ f ∈ T ∧ (A ∩ T).card = 1 ∧ (B ∩ T).card = 1) =
          y e f * p₁₁ := by
        dsimp only [y]; field_simp [hp₁₁_pos.ne']
      rw [hy_def]
      field_simp [hy0]
  have hmass_decomp : ∀ (Q : Finset ι → Prop),
      (∑ T : Finset ι, if Q T then μ T * a T else 0) =
      ∑ e ∈ A, ∑ f ∈ B, ∑ T : Finset ι,
        if Q T ∧ e ∈ T ∧ f ∈ T ∧ (A ∩ T).card = 1 ∧ (B ∩ T).card = 1 then μ T * a T else 0 := by
    intro Q
    have hswap : (∑ e ∈ A, ∑ f ∈ B, ∑ T : Finset ι,
        if Q T ∧ e ∈ T ∧ f ∈ T ∧ (A ∩ T).card = 1 ∧ (B ∩ T).card = 1 then μ T * a T else 0) =
      ∑ T : Finset ι, ∑ e ∈ A, ∑ f ∈ B,
        if Q T ∧ e ∈ T ∧ f ∈ T ∧ (A ∩ T).card = 1 ∧ (B ∩ T).card = 1 then μ T * a T else 0 := by
      calc
        _ = ∑ e ∈ A, ∑ T : Finset ι, ∑ f ∈ B,
              if Q T ∧ e ∈ T ∧ f ∈ T ∧ (A ∩ T).card = 1 ∧ (B ∩ T).card = 1 then μ T * a T else 0 :=
            sum_congr rfl fun _ _ => sum_comm
        _ = _ := sum_comm
    rw [hswap]
    refine sum_congr rfl fun T _ => ?_
    by_cases hQ : Q T
    · by_cases hAB : (A ∩ T).card = 1 ∧ (B ∩ T).card = 1
      · obtain ⟨e₀, he₀⟩ := Finset.card_eq_one.mp hAB.1
        obtain ⟨f₀, hf₀⟩ := Finset.card_eq_one.mp hAB.2
        have he₀_mem : e₀ ∈ A ∩ T := by rw [he₀]; exact mem_singleton_self e₀
        have hf₀_mem : f₀ ∈ B ∩ T := by rw [hf₀]; exact mem_singleton_self f₀
        simp only [hQ, ↓reduceIte, true_and]
        symm
        rw [sum_eq_single e₀]
        · rw [sum_eq_single f₀]
          · simp [(mem_inter.mp he₀_mem).2, (mem_inter.mp hf₀_mem).2, hAB]
          · intro f hfB hne
            have : f ∉ T := fun h => hne (mem_singleton.mp (hf₀ ▸ mem_inter.mpr ⟨hfB, h⟩))
            simp [this]
          · intro h; exact absurd (mem_inter.mp hf₀_mem).1 h
        · intro e heA hne
          refine sum_eq_zero fun f _ => ?_
          have : e ∉ T := fun h => hne (mem_singleton.mp (he₀ ▸ mem_inter.mpr ⟨heA, h⟩))
          simp [this]
        · intro h; exact absurd (mem_inter.mp he₀_mem).1 h
      · have ha0 : a T = 0 := by simp [a, hAB]
        simp only [hQ, ↓reduceIte, ha0, mul_zero]
        symm
        exact sum_eq_zero fun _ _ => sum_eq_zero fun _ _ => by simp
    · simp only [hQ, ↓reduceIte, false_and, sum_const_zero]
  have hrandProb_eq : randProb μ a = ztot * p₁₁ := by
    have h1 := hmass_decomp (fun _ => True)
    simp only [↓reduceIte, true_and] at h1
    change (∑ T : Finset ι, μ T * a T) = _
    rw [h1]
    simp only [ztot, sum_mul]
    refine sum_congr rfl fun e heA => sum_congr rfl fun f hfB => hpair_mass e heA f hfB
  have hrandProb_ge : (246 / 10000 : ℝ) * ζ ^ 2 * (1 - ζ / (21 / 10) - ε) ≤ randProb μ a := by
    rw [hrandProb_eq]
    have h1 : β * (1 - ζ / (21 / 10) - ε) * p₁₁ ≤ ztot * p₁₁ :=
      mul_le_mul_of_nonneg_right hztot_ge hp₁₁_pos.le
    have h2 : β * (1 - ζ / (21 / 10) - ε) * p₁₁ =
        (11 / 100 : ℝ) * ((473 / 1000 : ℝ) * ζ) ^ 2 * (1 - ζ / (21 / 10) - ε) := by
      dsimp only [β]; field_simp [hp₁₁_pos.ne']
    rw [h2] at h1
    have hcoeff : (246 / 10000 : ℝ) * ζ ^ 2 ≤ (11 / 100 : ℝ) * ((473 / 1000 : ℝ) * ζ) ^ 2 := by
      have heq : (11 / 100 : ℝ) * ((473 / 1000 : ℝ) * ζ) ^ 2 = (2461019 / 100000000 : ℝ) * ζ ^ 2 := by
        ring
      rw [heq]; linarith only [sq_nonneg ζ]
    have h3 := mul_le_mul_of_nonneg_right hcoeff hdenom_pos.le
    linarith only [h1, h3]
  have hrandProb_pos : 0 < randProb μ a := by
    rw [hrandProb_eq]; exact mul_pos hztot_pos hp₁₁_pos
  have hprop1_pt : ∀ T, μ T ≠ 0 → a T ≠ 0 → (A ∩ T).card = 1 ∧ (B ∩ T).card = 1 := by
    intro T _ haT
    by_contra hnot
    exact haT (by simp [a, hnot])
  have hprop1 : prob (condRand μ a) (fun T => (A ∩ T).card = 1 ∧ (B ∩ T).card = 1) = 1 :=
    (prob_condRand_eq_one_iff hprob ha_rand hrandProb_pos _).mpr hprop1_pt
  have hmargA : ∀ e ∈ A, marginal (condRand μ a) e = (∑ f ∈ B, z e f) / ztot := by
    intro e heA
    rw [marginal, prob_condRand, hmass_decomp (fun T => e ∈ T), hrandProb_eq]
    trans ((∑ f ∈ B, z e f) * p₁₁) / (ztot * p₁₁)
    · congr 1
      rw [sum_eq_single e]
      · rw [sum_mul]
        refine sum_congr rfl fun f hfB => ?_
        rw [← hpair_mass e heA f hfB]
        refine sum_congr rfl fun T _ => by by_cases h1 : e ∈ T <;> simp [h1]
      · intro e' he'A hne
        refine sum_eq_zero fun f _ => sum_eq_zero fun T _ => ?_
        split_ifs with h
        · exfalso
          obtain ⟨e₀, he₀⟩ := Finset.card_eq_one.mp h.2.2.2.1
          have h1 : e = e₀ := mem_singleton.mp (he₀ ▸ mem_inter.mpr ⟨heA, h.1⟩)
          have h2 : e' = e₀ := mem_singleton.mp (he₀ ▸ mem_inter.mpr ⟨he'A, h.2.1⟩)
          exact hne (h2.trans h1.symm)
        · rfl
      · intro h; exact absurd heA h
    · field_simp [hp₁₁_pos.ne', hztot_pos.ne']
  have hmargB : ∀ f ∈ B, marginal (condRand μ a) f = (∑ e ∈ A, z e f) / ztot := by
    intro f hfB
    rw [marginal, prob_condRand, hmass_decomp (fun T => f ∈ T), hrandProb_eq]
    trans ((∑ e ∈ A, z e f) * p₁₁) / (ztot * p₁₁)
    · congr 1
      rw [sum_mul]
      refine sum_congr rfl fun e heA => ?_
      rw [sum_eq_single f]
      · rw [← hpair_mass e heA f hfB]
        refine sum_congr rfl fun T _ => by
          by_cases h1 : e ∈ T <;> by_cases h2 : f ∈ T <;> simp [h1, h2]
      · intro f' hf'B hne
        refine sum_eq_zero fun T _ => ?_
        split_ifs with h
        · exfalso
          obtain ⟨f₀, hf₀⟩ := Finset.card_eq_one.mp h.2.2.2.2
          have h1 : f = f₀ := mem_singleton.mp (hf₀ ▸ mem_inter.mpr ⟨hfB, h.1⟩)
          have h2 : f' = f₀ := mem_singleton.mp (hf₀ ▸ mem_inter.mpr ⟨hf'B, h.2.2.1⟩)
          exact hne (h2.trans h1.symm)
        · rfl
      · intro h; exact absurd hfB h
    · field_simp [hp₁₁_pos.ne', hztot_pos.ne']
  have hprop2 : ∑ e ∈ A, |marginal μ e - marginal (condRand μ a) e| ≤ ζ := by
    refine l1_bound_of_upper hε_nn hζ_lo hζ_hi (fun e _ => hx_nn e)
      (by rw [← expect_card_inter]; exact hA_hi) ?_ ?_
    · rw [sum_congr rfl hmargA, ← sum_div, div_self hztot_pos.ne']
    · intro e heA
      rw [hmargA e heA]
      have h1 : (∑ f ∈ B, z e f) / ztot ≤ (β * x e) / (β * (1 - ζ / (21 / 10) - ε)) := by
        calc
          (∑ f ∈ B, z e f) / ztot ≤ (β * x e) / ztot :=
            div_le_div_of_nonneg_right (hz_row e heA) hztot_pos.le
          _ ≤ (β * x e) / (β * (1 - ζ / (21 / 10) - ε)) :=
            div_le_div_of_nonneg_left (mul_nonneg hβ_pos.le (hx_nn e))
              (mul_pos hβ_pos hdenom_pos) hztot_ge
      have h2 : (β * x e) / (β * (1 - ζ / (21 / 10) - ε)) = x e / (1 - ζ / (21 / 10) - ε) := by
        field_simp [hβ_pos.ne', hdenom_pos.ne']
      exact h2 ▸ h1
  have hprop3 : ∑ f ∈ B, |marginal μ f - marginal (condRand μ a) f| ≤ ζ := by
    refine l1_bound_of_upper hε_nn hζ_lo hζ_hi (fun f _ => hx_nn f)
      (by rw [← expect_card_inter]; exact hB_hi) ?_ ?_
    · rw [sum_congr rfl hmargB, ← sum_div, sum_comm, div_self hztot_pos.ne']
    · intro f hfB
      rw [hmargB f hfB]
      have h1 : (∑ e ∈ A, z e f) / ztot ≤ (β * x f) / (β * (1 - ζ / (21 / 10) - ε)) := by
        calc
          (∑ e ∈ A, z e f) / ztot ≤ (β * x f) / ztot :=
            div_le_div_of_nonneg_right (hz_col f hfB) hztot_pos.le
          _ ≤ (β * x f) / (β * (1 - ζ / (21 / 10) - ε)) :=
            div_le_div_of_nonneg_left (mul_nonneg hβ_pos.le (hx_nn f))
              (mul_pos hβ_pos hdenom_pos) hztot_ge
      have h2 : (β * x f) / (β * (1 - ζ / (21 / 10) - ε)) = x f / (1 - ζ / (21 / 10) - ε) := by
        field_simp [hβ_pos.ne', hdenom_pos.ne']
      exact h2 ▸ h1
  exact ⟨a, ha_rand, ha_dep, hrandProb_ge, hprop1, hprop1_pt, hprop2, hprop3⟩

/-! ### Proposition 5.6 (`lem:maxflow`) -/

/-- **Proposition 5.6** (`lem:maxflow`, `maxflow.tex:3–13, 64–119`).

Let `μ` be a `d`-homogeneous SR probability measure on `2^ι`. For any `330 ε < ζ < 0.002` and
disjoint sets `A, B ⊆ ι` with `E[A_T], E[B_T] ∈ [1 - ε, 1 + ε]`, there exists a randomized event
`a : Finset ι → ℝ` (`IsRandEvent a`, depending only on `A ∪ B`) such that
`P[ℰ] ≥ 0.0246 ζ² (1 - ζ / 2.1 - ε)` and:
- (i) `P[A_T = B_T = 1 | ℰ] = 1` (every `T` with `μ T ≠ 0` and `a T ≠ 0` satisfies `A_T = B_T = 1`),
- (ii) `∑ e ∈ A, |P[e] - P[e | ℰ]| ≤ ζ`,
- (iii) `∑ e ∈ B, |P[e] - P[e | ℰ]| ≤ ζ`.

Departure from the paper:
1. In the cut lower bound (`maxflow.tex:97–101`), the paper invokes Lemma 5.7 with `α = γ - ε`,
   which can exceed Lemma 5.7's upper bound `0.001` (up to `1`). We handle `α < 0.005` via
   `lemma_5_7_ext` (same `0.11 α³` bound) and `0.005 ≤ α ≤ 1` via `lemma_5_7_large` (`0.02 α³`),
   both of which exceed `0.11 (0.473 ζ)² (γ - ζ / 2.1)`.
2. In the `ℓ₁` bound (`maxflow.tex:75–79`), the paper treats `x|_A` as a probability distribution
   summing to `1` rather than `[1 - ε, 1 + ε]`. We retain the missing `∑_{e ∈ A} x_e - 1 ≤ ε` term
   in `l1_bound_of_upper`, which still gives `≤ ζ` for `330 ε < ζ < 0.002` (note also the minor
   typo `ζ < 0.003` at `maxflow.tex:81` for the statement's `ζ < 0.002`).
See `corrections/paper.md`, "Proposition 5.6, the lower bound on cuts" and "Proposition 5.6, the
bound on the marginals". Also, `P[A_T = B_T = 1] > 0` (used before dividing by it in
`maxflow.tex:65, 110`) follows directly from `lemma_5_7` with `A' = A, B' = B, α = 0.0009`. -/
theorem proposition_5_6
    (hCondOut : SRClosedCondOut) (hNA : SRNegativelyAssociated)
    (hProj : SRClosedProjection) (hTrunc : SRClosedTruncation)
    (hSD : Theorem_2_10_Statement) (hLC : SRRankSeqLogConcave)
    (hBS : SRRankSeqBernoulliSum) (hHoeff : Theorem_2_15_Statement)
    (hHoeff4 : Hoeffding_Theorem_4_Statement)
    {ι : Type} [Fintype ι] [DecidableEq ι]
    {μ : Finset ι → ℝ} {d : ℕ} (hprob : IsProbMeasure μ) (hSR : IsStronglyRayleigh μ)
    (hhom : IsHomogeneous μ d)
    {A B : Finset ι} (hdisj : Disjoint A B)
    {ε ζ : ℝ} (hζ_lo : 330 * ε < ζ) (hζ_hi : ζ < 2 / 1000)
    (hA_lo : 1 - ε ≤ expect μ (fun T => ((A ∩ T).card : ℝ)))
    (hA_hi : expect μ (fun T => ((A ∩ T).card : ℝ)) ≤ 1 + ε)
    (hB_lo : 1 - ε ≤ expect μ (fun T => ((B ∩ T).card : ℝ)))
    (hB_hi : expect μ (fun T => ((B ∩ T).card : ℝ)) ≤ 1 + ε) :
    ∃ a : Finset ι → ℝ,
      IsRandEvent a ∧
      DependsOn a (A ∪ B) ∧
      (246 / 10000 : ℝ) * ζ ^ 2 * (1 - ζ / (21 / 10) - ε) ≤ randProb μ a ∧
      prob (condRand μ a) (fun T => (A ∩ T).card = 1 ∧ (B ∩ T).card = 1) = 1 ∧
      (∀ T, μ T ≠ 0 → a T ≠ 0 → (A ∩ T).card = 1 ∧ (B ∩ T).card = 1) ∧
      ∑ e ∈ A, |marginal μ e - marginal (condRand μ a) e| ≤ ζ ∧
      ∑ e ∈ B, |marginal μ e - marginal (condRand μ a) e| ≤ ζ := by
  have hε_nn : 0 ≤ ε := by linarith only [hA_lo, hA_hi]
  have hζ_pos : 0 < ζ := by linarith only [hε_nn, hζ_lo]
  let p₁₁ : ℝ := prob μ (fun T => (A ∩ T).card = 1 ∧ (B ∩ T).card = 1)
  have hp₁₁_pos : 0 < p₁₁ := by
    have hAB_exp : 1 + (9 / 10000 : ℝ) ≤ expect μ (fun T => (((A ∪ B) ∩ T).card : ℝ)) := by
      rw [expect_card_inter, sum_union hdisj, ← expect_card_inter, ← expect_card_inter]
      linarith only [hA_lo, hB_lo, hζ_lo, hζ_hi]
    have h57 := lemma_5_7 hCondOut hNA hProj hTrunc hSD hLC hBS hHoeff hHoeff4
      hprob hSR hhom hdisj Subset.rfl Subset.rfl hA_lo hA_hi hB_lo hB_hi
      hAB_exp (by linarith only [hζ_lo, hζ_hi]) (by norm_num)
    have heq : prob μ (fun T => (A ∩ T).card = 1 ∧ (B ∩ T).card = 1 ∧
        (A ∩ T).card = 1 ∧ (B ∩ T).card = 1) = p₁₁ :=
      prob_congr fun T _ => by tauto
    rw [heq] at h57
    linarith only [h57, show (0 : ℝ) < (11 / 100 : ℝ) * (9 / 10000 : ℝ) ^ 3 by norm_num]
  let x : ι → ℝ := marginal μ
  let y : ι → ι → ℝ := fun e f =>
    prob μ (fun T => e ∈ T ∧ f ∈ T ∧ (A ∩ T).card = 1 ∧ (B ∩ T).card = 1) / p₁₁
  let β : ℝ := (11 / 100 : ℝ) * ((473 / 1000 : ℝ) * ζ) ^ 2 / p₁₁
  have hβ_pos : 0 < β :=
    div_pos (mul_pos (by norm_num) (sq_pos_of_pos (by linarith only [hζ_pos]))) hp₁₁_pos
  have hcut_ge : ∀ X : Finset (BipFlowVert A B), bipSource ∈ X → bipSink ∉ X →
      β * (1 - ε - ζ / (21 / 10)) ≤ cutCap (bipCap x y β) X :=
    fun X hs ht => cutCap_bipCap_lower_bound hCondOut hNA hProj hTrunc hSD hLC hBS hHoeff hHoeff4
      hprob hSR hhom hdisj hζ_lo hζ_hi hA_lo hA_hi hB_lo hB_hi hp₁₁_pos hs ht
  obtain ⟨fl, hfl, hval_ge⟩ :=
    exists_feasibleFlow_ge_of_cutCap_ge
      (bipCap_nonneg hβ_pos.le (fun e => prob_nonneg hprob _)
        (fun e f => div_nonneg (prob_nonneg hprob _) hp₁₁_pos.le))
      (s := bipSource) (t := bipSink) (by simp) hcut_ge
  obtain ⟨hz_bounds, hz_row, hz_col, hval_eq⟩ := feasible_bipCap_props hfl
  exact randEvent_of_bipFlow hprob hε_nn hζ_lo hζ_hi hA_hi hB_hi hp₁₁_pos
    hz_bounds hz_row hz_col
    (by
      have heq : β * (1 - ε - ζ / (21 / 10)) = β * (1 - ζ / (21 / 10) - ε) := by ring
      linarith only [hval_ge, hval_eq, heq])

end MetricTSP
