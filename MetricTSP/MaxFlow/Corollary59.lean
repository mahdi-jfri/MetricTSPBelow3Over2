module

public import MetricTSP.MaxFlow.Event
import MetricTSP.Cited.Proofs.Fact211
import MetricTSP.Cited.Proofs.Hurwitz
import MetricTSP.Cited.Proofs.RankSeq
import MetricTSP.Prelim.BernoulliSumLaw
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Corollary 5.9 (`cor:poly-reduction`): Properties of the Max-Flow Event `ℰ_S`

This file proves Corollary 5.9 (`cor:poly-reduction`, `maxflow.tex:127–163`) for the max-flow event
`maxFlowEvent H μ S` defined in `MetricTSP/MaxFlow/Event.lean`:

- **(i)** `0.0245 * epsM ^ 2 ≤ randProb μ (maxFlowEvent H μ S)`.
- **(ii)** Marginal preservation on `F ⊆ δ(S)` in `ℓ₁` (total variation) distance.
  **Departure from the paper:** the printed statement (`maxflow.tex:131`) states
  `∑_{e ∈ F} |x_e - P[e | ℰ_S]| ≤ ε_M + ε_η` for arbitrary `F ⊆ δ(S)`. This fails as stated for
  two reasons:
  1. Proposition 5.6 preserves marginals up to `ε_M` on `A` and up to `ε_M` on `B` separately, so
     if `F` intersects both `A` and `B` the error from `ℰ_{A,B}` can be up to `2 ε_M`.
  2. Passing from `μ` to `ν = {μ | S is a tree, C_T = 0}` decreases marginals on `A ∪ B` by up to
     `ε_η / 2` (Lemma 2.23) and then increases them by up to `ε_η` (Fact 2.12), giving an `ℓ₁`
     deviation up to `(3 / 2) ε_η` on `F ∩ (A ∪ B)`, while edges in `F ∩ C` drop from `x_e` to `0`,
     contributing `x(F ∩ C) ≤ ε_η`.
  Accordingly, `corollary_5_9` part (ii) assumes `Disjoint F (H.polyA S) ∨ Disjoint F (H.polyB S)`
  and proves the sharp bound
  `∑ e ∈ F, |x₀ e - marginal (condRand μ (maxFlowEvent H μ S)) e| ≤ epsM + (3 / 2) * ε_η + ∑ e ∈ F ∩ H.polyC S, x₀ e`
  (which is `≤ epsM + (5 / 2) * ε_η` in general, and `≤ epsM + (3 / 2) * ε_η ≤ epsM + 2 * ε_η` when
  `Disjoint F (H.polyC S)`, covering `payment.tex:890` where `F = Â ⊆ A` with `ε'_M = ε_M + 2 ε_η`).
  We also record `corollary_5_9_ii_general` (`≤ 2 * epsM + (5 / 2) * ε_η` for arbitrary `F ⊆ δ(S)`).
  See `corrections/paper.md`, "Corollary 5.9 (ii), the sets `F` and the error".
- **(iii)** For any `F ⊆ edgesIn H.E S ∪ cut H.E S` with `Disjoint F (H.polyA S) ∨ Disjoint F (H.polyB S)`,
  there is `q ∈ [∑ e ∈ F, x₀ e - (epsM + 2 * ε_η), ∑ e ∈ F, x₀ e + (epsM + 2 * ε_η)]` such that the
  law of `(F ∩ T).card` under `condRand μ (maxFlowEvent H μ S)` is `IsBernoulliSum · q`.
-/

public section

namespace MetricTSP

open Finset

section ProductHelpers

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Product-measure factorization of the probability of a product event `P₁ (T ∩ E₁) ∧ P₂ (T ∩ E₂)`. -/
theorem prob_product_and {μ₁ μ₂ : Finset ι → ℝ} {E₁ E₂ : Finset ι}
    (hdisj : Disjoint E₁ E₂)
    (hsupp₁ : IsSupportedOn μ₁ E₁) (hsupp₂ : IsSupportedOn μ₂ E₂)
    (P₁ P₂ : Finset ι → Prop) :
    prob (product μ₁ μ₂ E₁ E₂) (fun T => P₁ (T ∩ E₁) ∧ P₂ (T ∩ E₂)) =
      prob μ₁ P₁ * prob μ₂ P₂ := by
  classical
  have h1 : prob μ₁ P₁ = ∑ A ∈ E₁.powerset, if P₁ A then μ₁ A else 0 := by
    simp only [prob]
    symm
    refine sum_subset (subset_univ _) fun A _ hA => ?_
    have h0 : μ₁ A = 0 := by by_contra hne; exact hA (mem_powerset.mpr (hsupp₁ A hne))
    simp [h0]
  have h2 : prob μ₂ P₂ = ∑ B ∈ E₂.powerset, if P₂ B then μ₂ B else 0 := by
    simp only [prob]
    symm
    refine sum_subset (subset_univ _) fun B _ hB => ?_
    have h0 : μ₂ B = 0 := by by_contra hne; exact hB (mem_powerset.mpr (hsupp₂ B hne))
    simp [h0]
  have hL : prob (product μ₁ μ₂ E₁ E₂) (fun T => P₁ (T ∩ E₁) ∧ P₂ (T ∩ E₂)) =
      ∑ T ∈ (E₁ ∪ E₂).powerset,
        (if P₁ (T ∩ E₁) then μ₁ (T ∩ E₁) else 0) * (if P₂ (T ∩ E₂) then μ₂ (T ∩ E₂) else 0) := by
    simp only [prob, product]
    rw [← sum_subset (subset_univ (E₁ ∪ E₂).powerset)]
    · refine sum_congr rfl fun T hT => ?_
      simp only [mem_powerset.mp hT, ↓reduceIte]
      by_cases hp1 : P₁ (T ∩ E₁) <;> by_cases hp2 : P₂ (T ∩ E₂) <;> simp [hp1, hp2]
    · intro T _ hT
      simp [mem_powerset.not.mp hT]
  rw [hL, h1, h2, sum_mul_sum, ← sum_product']
  refine sum_bij (fun T _ => (T ∩ E₁, T ∩ E₂)) ?_ ?_ ?_ ?_
  · intro T _
    exact mem_product.mpr ⟨mem_powerset.mpr inter_subset_right, mem_powerset.mpr inter_subset_right⟩
  · intro T₁ hT₁ T₂ hT₂ heq
    rw [Prod.mk.injEq] at heq
    rw [mem_powerset] at hT₁ hT₂
    have hs1 : T₁ = (T₁ ∩ E₁) ∪ (T₁ ∩ E₂) := by
      rw [← inter_union_distrib_left, inter_eq_left.mpr hT₁]
    have hs2 : T₂ = (T₂ ∩ E₁) ∪ (T₂ ∩ E₂) := by
      rw [← inter_union_distrib_left, inter_eq_left.mpr hT₂]
    rw [hs1, hs2, heq.1, heq.2]
  · intro p hp
    rcases mem_product.mp hp with ⟨hA, hB⟩
    rw [mem_powerset] at hA hB
    refine ⟨p.1 ∪ p.2, mem_powerset.mpr (union_subset_union hA hB), ?_⟩
    rw [Prod.mk.injEq]
    constructor
    · rw [union_inter_distrib_right, inter_eq_left.mpr hA,
        disjoint_iff_inter_eq_empty.mp (hdisj.symm.mono_left hB), union_empty]
    · rw [union_inter_distrib_right, inter_eq_left.mpr hB,
        disjoint_iff_inter_eq_empty.mp (hdisj.mono_left hA), empty_union]
  · intro T _
    rfl

/-- Marginal of `product μ₁ μ₂ E₁ E₂` at `e ∈ E₂` equals `marginal μ₂ e`. -/
theorem marginal_product_right {μ₁ μ₂ : Finset ι → ℝ} {E₁ E₂ : Finset ι}
    (hdisj : Disjoint E₁ E₂) (hprob₁ : IsProbMeasure μ₁)
    (hsupp₁ : IsSupportedOn μ₁ E₁) (hsupp₂ : IsSupportedOn μ₂ E₂)
    {e : ι} (he : e ∈ E₂) :
    marginal (product μ₁ μ₂ E₁ E₂) e = marginal μ₂ e := by
  classical
  have h1 : marginal (product μ₁ μ₂ E₁ E₂) e =
      prob (product μ₁ μ₂ E₁ E₂) (fun T => True ∧ e ∈ T ∩ E₂) := by
    simp only [marginal, prob]
    refine sum_congr rfl fun T _ => ?_
    by_cases h : e ∈ T <;> simp [h, he]
  rw [h1, prob_product_and hdisj hsupp₁ hsupp₂ (fun _ => True) (fun B => e ∈ B)]
  have htrue : prob μ₁ (fun _ => True) = 1 := by simp [prob, hprob₁.2]
  rw [htrue, one_mul]
  rfl

/-- Adding an independent `{0, 1}`-valued count on `F₂ ⊆ E₂` to a Bernoulli-sum count on `F₁ ⊆ E₁`
under `product μ₁ μ₂ E₁ E₂` yields a Bernoulli sum with mean `q₁ + q₂`. -/
theorem isBernoulliSum_product_add_bernoulli
    {μ₁ μ₂ : Finset ι → ℝ} {E₁ E₂ F₁ F₂ : Finset ι} {q₁ : ℝ}
    (hdisj : Disjoint E₁ E₂) (hprob₂ : IsProbMeasure μ₂)
    (hsupp₁ : IsSupportedOn μ₁ E₁) (hsupp₂ : IsSupportedOn μ₂ E₂)
    (hF₁ : F₁ ⊆ E₁) (hF₂ : F₂ ⊆ E₂)
    (hBS₁ : IsBernoulliSum (fun k => prob μ₁ (fun T => (F₁ ∩ T).card = k)) q₁)
    (h01 : ∀ T₂, μ₂ T₂ ≠ 0 → (F₂ ∩ T₂).card ≤ 1) :
    IsBernoulliSum
      (fun k => prob (product μ₁ μ₂ E₁ E₂) (fun T => ((F₁ ∪ F₂) ∩ T).card = k))
      (q₁ + expect μ₂ (fun T => ((F₂ ∩ T).card : ℝ))) := by
  classical
  let t : ℝ := prob μ₂ (fun T => (F₂ ∩ T).card = 1)
  have ht_eq_exp : t = expect μ₂ (fun T => ((F₂ ∩ T).card : ℝ)) := by
    simp only [t, prob, expect]
    refine sum_congr rfl fun T _ => ?_
    by_cases hT : μ₂ T = 0
    · simp [hT]
    · have hle : (F₂ ∩ T).card ≤ 1 := h01 T hT
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle with h0 | h1
      · simp [h0]
      · simp [h1]
  have ht0 : 0 ≤ t := sum_nonneg fun T _ => by split_ifs; exact hprob₂.1 T; exact le_rfl
  have ht1 : t ≤ 1 := by
    rw [← hprob₂.2]
    exact sum_le_sum fun T _ => by split_ifs; exact le_rfl; exact hprob₂.1 T
  have hcompl : prob μ₂ (fun T => (F₂ ∩ T).card = 0) = 1 - t := by
    have hadd : prob μ₂ (fun T => (F₂ ∩ T).card = 0) + t = 1 := by
      rw [← hprob₂.2]
      simp only [t, prob, ← sum_add_distrib]
      refine sum_congr rfl fun T _ => ?_
      by_cases hT : μ₂ T = 0
      · simp [hT]
      · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (h01 T hT) with h0 | h1
        · simp [h0]
        · simp [h1]
    linarith only [hadd]
  have hcard_split : ∀ T : Finset ι,
      ((F₁ ∪ F₂) ∩ T).card = (F₁ ∩ (T ∩ E₁)).card + (F₂ ∩ (T ∩ E₂)).card := by
    intro T
    have h1 : F₁ ∩ (T ∩ E₁) = F₁ ∩ T := by
      rw [inter_comm T, ← inter_assoc, inter_eq_left.mpr hF₁]
    have h2 : F₂ ∩ (T ∩ E₂) = F₂ ∩ T := by
      rw [inter_comm T, ← inter_assoc, inter_eq_left.mpr hF₂]
    rw [h1, h2, union_inter_distrib_right,
      card_union_of_disjoint ((hdisj.mono hF₁ hF₂).mono inter_subset_left inter_subset_left)]
  have hsupport_le1 : ∀ T : Finset ι,
      product μ₁ μ₂ E₁ E₂ T ≠ 0 → (F₂ ∩ (T ∩ E₂)).card ≤ 1 := by
    intro T hT
    simp only [product] at hT
    split_ifs at hT with hsub
    · exact h01 _ (right_ne_zero_of_mul hT)
    · exact absurd rfl hT
  rcases hBS₁ with ⟨n, hn, p, hp, hsum_p, hlaw⟩
  refine ⟨n + 1, by omega, Fin.cons t p, ?_, ?_, ?_⟩
  · intro i
    refine Fin.cases ?_ ?_ i
    · simp [ht0, ht1]
    · intro j; simpa using hp j
  · rw [Fin.sum_univ_succ, Fin.cons_zero]
    simp only [Fin.cons_succ, hsum_p, ht_eq_exp]
    ring
  · ext k
    cases k with
    | zero =>
      rw [bernoulliSumLaw_cons_zero]
      have hiff : ∀ T, product μ₁ μ₂ E₁ E₂ T ≠ 0 →
          (((F₁ ∪ F₂) ∩ T).card = 0 ↔
            (F₁ ∩ (T ∩ E₁)).card = 0 ∧ (F₂ ∩ (T ∩ E₂)).card = 0) := by
        intro T _
        rw [hcard_split T, Nat.add_eq_zero_iff]
      have hprob_eq : prob (product μ₁ μ₂ E₁ E₂) (fun T => ((F₁ ∪ F₂) ∩ T).card = 0) =
          prob (product μ₁ μ₂ E₁ E₂)
            (fun T => (F₁ ∩ (T ∩ E₁)).card = 0 ∧ (F₂ ∩ (T ∩ E₂)).card = 0) := by
        simp only [prob]
        refine sum_congr rfl fun T _ => ?_
        by_cases hT : product μ₁ μ₂ E₁ E₂ T = 0
        · simp [hT]
        · by_cases h : ((F₁ ∪ F₂) ∩ T).card = 0
          · simp [h, (hiff T hT).mp h]
          · have h' : ¬ ((F₁ ∩ (T ∩ E₁)).card = 0 ∧ (F₂ ∩ (T ∩ E₂)).card = 0) :=
              fun hc => h ((hiff T hT).mpr hc)
            simp only [h, h', ↓reduceIte]
      rw [hprob_eq,
        prob_product_and hdisj hsupp₁ hsupp₂ (fun A => (F₁ ∩ A).card = 0) (fun B => (F₂ ∩ B).card = 0),
        hcompl, ← hlaw]
      ring
    | succ k =>
      rw [bernoulliSumLaw_cons_succ]
      have hprob_eq : prob (product μ₁ μ₂ E₁ E₂) (fun T => ((F₁ ∪ F₂) ∩ T).card = k + 1) =
          prob (product μ₁ μ₂ E₁ E₂)
            (fun T => (F₁ ∩ (T ∩ E₁)).card = k + 1 ∧ (F₂ ∩ (T ∩ E₂)).card = 0) +
          prob (product μ₁ μ₂ E₁ E₂)
            (fun T => (F₁ ∩ (T ∩ E₁)).card = k ∧ (F₂ ∩ (T ∩ E₂)).card = 1) := by
        simp only [prob, ← sum_add_distrib]
        refine sum_congr rfl fun T _ => ?_
        by_cases hT : product μ₁ μ₂ E₁ E₂ T = 0
        · simp [hT]
        · have hle := hsupport_le1 T hT
          have hcs := hcard_split T
          rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle with h0 | h1
          · by_cases hk : (F₁ ∩ (T ∩ E₁)).card = k + 1
            · have hL : ((F₁ ∪ F₂) ∩ T).card = k + 1 := by omega
              simp only [hL, hk, h0, and_self, ↓reduceIte, Nat.zero_ne_one, and_false, add_zero]
            · have hL : ¬ ((F₁ ∪ F₂) ∩ T).card = k + 1 := by omega
              simp only [hL, hk, h0, false_and, ↓reduceIte, Nat.zero_ne_one, and_false, add_zero]
          · by_cases hk : (F₁ ∩ (T ∩ E₁)).card = k
            · have hL : ((F₁ ∪ F₂) ∩ T).card = k + 1 := by omega
              simp only [hL, hk, h1, and_self, ↓reduceIte, Nat.one_ne_zero, and_false, zero_add]
            · have hL : ¬ ((F₁ ∪ F₂) ∩ T).card = k + 1 := by omega
              simp only [hL, hk, h1, false_and, ↓reduceIte, Nat.one_ne_zero, and_false, add_zero]
      rw [hprob_eq,
        prob_product_and hdisj hsupp₁ hsupp₂ (fun A => (F₁ ∩ A).card = k + 1) (fun B => (F₂ ∩ B).card = 0),
        prob_product_and hdisj hsupp₁ hsupp₂ (fun A => (F₁ ∩ A).card = k) (fun B => (F₂ ∩ B).card = 1),
        hcompl, ← hlaw]
      ring

end ProductHelpers

section Corollary59

variable {V : Type} [Fintype V] [DecidableEq V]
variable {x₀ : Sym2 V → ℝ} {u₀ v₀ : V} {ε_η : ℝ}
variable {H : Hierarchy x₀ u₀ v₀ ε_η} {μ : Finset (Sym2 V) → ℝ} {S : Finset V}

/-- For `e ∈ H.E \ E(S)`, conditioning `μ` on `S` is a tree does not increase the marginal of `e`. -/
private theorem marginal_condTreeOutside_le (hx₀ : IsHeldKarpFeasible x₀)
    (hmax : IsMaxEntropyDist H.E x₀ μ) (hS : S ∈ H.cuts) (hε : ε_η < 2)
    {e : Sym2 V} (he : e ∈ H.E \ edgesIn H.E S) :
    marginal (condTreeOutside H μ S) e ≤ x₀ e := by
  have he_disj : Disjoint ({e} : Finset (Sym2 V)) (edgesIn H.E S) := by
    rw [disjoint_singleton_left]
    exact (mem_sdiff.mp he).2
  have h223 := (lemma_2_23_hierarchy hx₀ hmax hS hε).2 ∅ {e} (empty_subset _) he_disj
  have hL : expect (condTree H μ S) (fun T => (({e} ∩ T).card : ℝ)) =
      marginal (condTreeOutside H μ S) e := by
    rw [expect_card_inter, sum_singleton]
    exact (marginal_projection_of_mem he).symm
  have hR : expect μ (fun T => (({e} ∩ T).card : ℝ)) = x₀ e := by
    rw [expect_card_inter, sum_singleton, hmax.2.1 e (mem_sdiff.mp he).1]
  linarith only [h223.2.2, hL, hR]

/-- For `e ∈ H.E \ E(S)` not in `C`, conditioning `condTreeOutside` on `C_T = 0` does not decrease
the marginal of `e`. -/
private theorem marginal_condTreeOutside_le_condTreeOutsideC0 (hx₀ : IsHeldKarpFeasible x₀)
    (hmax : IsMaxEntropyDist H.E x₀ μ) (hS : S ∈ H.polygonCuts) (hε : ε_η < 1)
    {e : Sym2 V} (heC : e ∉ H.polyC S) :
    marginal (condTreeOutside H μ S) e ≤ marginal (condTreeOutsideC0 H μ S) e := by
  have hScuts : S ∈ H.cuts := H.polygonCuts_subset hS
  have hε2 : ε_η < 2 := by linarith only [hε]
  have hpos_tree := prob_isTreeOn_pos hx₀ hmax hScuts hε2
  have hprob_out : IsProbMeasure (condTreeOutside H μ S) :=
    projection_isProbMeasure (cond_isProbMeasure hmax.1.1 hpos_tree) _
  have hpos_C := prob_polyC_zero_condTreeOutside_pos hx₀ hmax hS hε
  have hdisj : Disjoint (H.polyC S) ({e} : Finset (Sym2 V)) := disjoint_singleton_right.mpr heC
  have h12 := fact_2_12_zero fact_2_11 hprob_out
    (isStronglyRayleigh_condTreeOutside hx₀ hmax hScuts hε2)
    (isHomogeneous_condTreeOutside hmax hScuts)
    hdisj hpos_C
  have hL : expect (condTreeOutside H μ S) (fun T => (({e} ∩ T).card : ℝ)) =
      marginal (condTreeOutside H μ S) e := by
    rw [expect_card_inter, sum_singleton]
  have hR : expect (condTreeOutsideC0 H μ S) (fun T => (({e} ∩ T).card : ℝ)) =
      marginal (condTreeOutsideC0 H μ S) e := by
    rw [expect_card_inter, sum_singleton]
  change expect (condTreeOutside H μ S) (fun T => (({e} ∩ T).card : ℝ)) ≤
      expect (condTreeOutsideC0 H μ S) (fun T => (({e} ∩ T).card : ℝ)) ∧ _ at h12
  linarith only [h12.1, hL, hR]

/-- `ℓ₁` bound between `x₀` and `marginal (condTreeOutsideC0 H μ S)` on any `D ⊆ A ∪ B`:
`∑ e ∈ D, |x₀ e - marginal ν_{G/S} e| ≤ (3 / 2) * ε_η`. -/
private theorem l1_condTreeOutsideC0_sub_x0 (hx₀ : IsHeldKarpFeasible x₀)
    (hmax : IsMaxEntropyDist H.E x₀ μ) (hS : S ∈ H.polygonCuts) (hε : ε_η < 1)
    {D : Finset (Sym2 V)} (hD : D ⊆ H.polyA S ∪ H.polyB S) :
    ∑ e ∈ D, |x₀ e - marginal (condTreeOutsideC0 H μ S) e| ≤ (3 / 2 : ℝ) * ε_η := by
  have hScuts : S ∈ H.cuts := H.polygonCuts_subset hS
  have hε2 : ε_η < 2 := by linarith only [hε]
  have hABsub_cut : H.polyA S ∪ H.polyB S ⊆ cut H.E S :=
    union_subset (H.polyA_subset_cut hS) (H.polyB_subset_cut hS)
  have hDsub_out : D ⊆ H.E \ edgesIn H.E S :=
    hD.trans (hABsub_cut.trans (cut_subset_sdiff_edgesIn H.E S))
  have hDdisj_in : Disjoint D (edgesIn H.E S) :=
    (disjoint_cut_edgesIn H.E S).mono_left (hD.trans hABsub_cut)
  have hDdisj_C : Disjoint (H.polyC S) D :=
    (disjoint_union_left.mpr ⟨H.disjoint_polyA_polyC S, H.disjoint_polyB_polyC S⟩).symm.mono_right hD
  -- Triangle inequality term-by-term via `marginal (condTreeOutside H μ S) e`.
  have htri : ∑ e ∈ D, |x₀ e - marginal (condTreeOutsideC0 H μ S) e| ≤
      (∑ e ∈ D, (x₀ e - marginal (condTreeOutside H μ S) e)) +
      ∑ e ∈ D, (marginal (condTreeOutsideC0 H μ S) e - marginal (condTreeOutside H μ S) e) := by
    rw [← sum_add_distrib]
    refine sum_le_sum fun e he => ?_
    have h1 : marginal (condTreeOutside H μ S) e ≤ x₀ e :=
      marginal_condTreeOutside_le hx₀ hmax hScuts hε2 (hDsub_out he)
    have h2 : marginal (condTreeOutside H μ S) e ≤ marginal (condTreeOutsideC0 H μ S) e :=
      marginal_condTreeOutside_le_condTreeOutsideC0 hx₀ hmax hS hε
        (disjoint_right.mp hDdisj_C he)
    have habs : |x₀ e - marginal (condTreeOutsideC0 H μ S) e| ≤
        |x₀ e - marginal (condTreeOutside H μ S) e| +
        |marginal (condTreeOutside H μ S) e - marginal (condTreeOutsideC0 H μ S) e| :=
      abs_sub_le _ _ _
    have ha1 : |x₀ e - marginal (condTreeOutside H μ S) e| =
        x₀ e - marginal (condTreeOutside H μ S) e := abs_of_nonneg (sub_nonneg.mpr h1)
    have ha2 : |marginal (condTreeOutside H μ S) e - marginal (condTreeOutsideC0 H μ S) e| =
        marginal (condTreeOutsideC0 H μ S) e - marginal (condTreeOutside H μ S) e := by
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h2)]
    linarith only [habs, ha1, ha2]
  -- First sum ≤ ε_η / 2 by Lemma 2.23.
  have hsum1 : ∑ e ∈ D, (x₀ e - marginal (condTreeOutside H μ S) e) ≤ ε_η / 2 := by
    rw [sum_sub_distrib, ← expect_card_inter]
    change (∑ x ∈ D, x₀ x) - expect (projection (condTree H μ S) (H.E \ edgesIn H.E S))
      (fun T => ((D ∩ T).card : ℝ)) ≤ ε_η / 2
    rw [expect_card_inter_projection hDsub_out]
    have h223 := (lemma_2_23_hierarchy hx₀ hmax hScuts hε2).2 ∅ D (empty_subset _) hDdisj_in
    have hExp := expect_card_inter_maxEntropy hmax (hDsub_out.trans sdiff_subset)
    linarith only [h223.2.1, hExp]
  -- Second sum ≤ ε_η by Fact 2.12.
  have hsum2 : ∑ e ∈ D, (marginal (condTreeOutsideC0 H μ S) e -
      marginal (condTreeOutside H μ S) e) ≤ ε_η := by
    have hpos_tree := prob_isTreeOn_pos hx₀ hmax hScuts hε2
    have hprob_out : IsProbMeasure (condTreeOutside H μ S) :=
      projection_isProbMeasure (cond_isProbMeasure hmax.1.1 hpos_tree) _
    have hpos_C := prob_polyC_zero_condTreeOutside_pos hx₀ hmax hS hε
    have h12 := fact_2_12_zero fact_2_11 hprob_out
      (isStronglyRayleigh_condTreeOutside hx₀ hmax hScuts hε2)
      (isHomogeneous_condTreeOutside hmax hScuts)
      hDdisj_C hpos_C
    rw [sum_sub_distrib, ← expect_card_inter, ← expect_card_inter]
    have hCsub_out : H.polyC S ⊆ H.E \ edgesIn H.E S :=
      (H.polyC_subset_cut S).trans (cut_subset_sdiff_edgesIn H.E S)
    have hCdisj_in : Disjoint (H.polyC S) (edgesIn H.E S) :=
      (disjoint_cut_edgesIn H.E S).mono_left (H.polyC_subset_cut S)
    have hCeq := expect_card_inter_projection (μ := condTree H μ S) hCsub_out
    have h223C := (lemma_2_23_hierarchy hx₀ hmax hScuts hε2).2 ∅ (H.polyC S)
      (empty_subset _) hCdisj_in
    have hExpC := expect_card_inter_maxEntropy hmax ((H.polyC_subset_cut S).trans (cut_subset H.E S))
    have hC_le := H.polyC_weight_le hS
    change _ ∧ expect (condTreeOutsideC0 H μ S) (fun T => ((D ∩ T).card : ℝ)) ≤
        expect (condTreeOutside H μ S) (fun T => ((D ∩ T).card : ℝ)) +
          expect (condTreeOutside H μ S) (fun T => ((H.polyC S ∩ T).card : ℝ)) at h12
    change expect (condTreeOutside H μ S) (fun T => ((H.polyC S ∩ T).card : ℝ)) =
        expect (condTree H μ S) (fun T => ((H.polyC S ∩ T).card : ℝ)) at hCeq
    linarith only [h12.2, hCeq, h223C.2.2, hExpC, hC_le]
  linarith only [htri, hsum1, hsum2]

/-- Marginal of `condRand μ (maxFlowEvent H μ S)` at `e ∈ H.E \ E(S)` equals the marginal of
`condRand (condTreeOutsideC0 H μ S) (maxFlowEventInner H μ S)`. -/
theorem marginal_condRand_maxFlowEvent_outside (hx₀ : IsHeldKarpFeasible x₀)
    (hmax : IsMaxEntropyDist H.E x₀ μ) (hS : S ∈ H.polygonCuts) (hε : 660 * ε_η < epsM)
    {e : Sym2 V} (he : e ∈ H.E \ edgesIn H.E S) :
    marginal (condRand μ (maxFlowEvent H μ S)) e =
      marginal (condRand (condTreeOutsideC0 H μ S) (maxFlowEventInner H μ S)) e := by
  have hScuts : S ∈ H.cuts := H.polygonCuts_subset hS
  have hε2 : ε_η < 2 := by unfold epsM at hε; linarith only [hε]
  have hpos_tree := prob_isTreeOn_pos hx₀ hmax hScuts hε2
  have hprob_in : IsProbMeasure (condTreeInside H μ S) :=
    projection_isProbMeasure (cond_isProbMeasure hmax.1.1 hpos_tree) _
  have hsupp_in : IsSupportedOn (condTreeInside H μ S) (edgesIn H.E S) :=
    isSupportedOn_projection _ _
  have hsupp_c : IsSupportedOn (condTreeOutsideC0 H μ S) (H.E \ edgesIn H.E S) :=
    isSupportedOn_cond (isSupportedOn_projection _ _)
  have hsupp_out : IsSupportedOn
      (condRand (condTreeOutsideC0 H μ S) (maxFlowEventInner H μ S)) (H.E \ edgesIn H.E S) := by
    intro T hT
    apply hsupp_c T
    intro h0
    apply hT
    simp [condRand, h0]
  rw [condRand_maxFlowEvent_eq_product hx₀ hmax hS hε]
  exact marginal_product_right disjoint_sdiff hprob_in hsupp_in hsupp_out he

/-- For `e ∈ H.polyC S`, `marginal (condRand μ (maxFlowEvent H μ S)) e = 0`. -/
theorem marginal_condRand_maxFlowEvent_polyC_eq_zero (hx₀ : IsHeldKarpFeasible x₀)
    (hmax : IsMaxEntropyDist H.E x₀ μ) (hS : S ∈ H.polygonCuts) (hε : 660 * ε_η < epsM)
    {e : Sym2 V} (he : e ∈ H.polyC S) :
    marginal (condRand μ (maxFlowEvent H μ S)) e = 0 := by
  classical
  simp only [marginal, prob]
  refine sum_eq_zero fun T _ => ?_
  split_ifs with heT
  · by_contra hne
    have hC0 := (support_condRand_maxFlowEvent hx₀ hmax hS hε hne).2.2.2.2
    have hmem : e ∈ H.polyC S ∩ T := mem_inter.mpr ⟨he, heT⟩
    have hpos : 0 < (H.polyC S ∩ T).card := card_pos.mpr ⟨e, hmem⟩
    omega
  · rfl

/-- **Corollary 5.9 (i)** (`cor:poly-reduction`, `maxflow.tex:130`):
`0.0245 * epsM ^ 2 ≤ randProb μ (maxFlowEvent H μ S)`. -/
theorem corollary_5_9_i (hx₀ : IsHeldKarpFeasible x₀)
    (hmax : IsMaxEntropyDist H.E x₀ μ) (hS : S ∈ H.polygonCuts) (hε : 660 * ε_η < epsM) :
    (245 / 10000 : ℝ) * epsM ^ 2 ≤ randProb μ (maxFlowEvent H μ S) := by
  have hε1 : ε_η < 1 := by unfold epsM at hε; linarith only [hε]
  rw [randProb_maxFlowEvent_eq hx₀ hmax hS hε]
  have h1 : 1 - (3 / 2 : ℝ) * ε_η ≤
      prob μ (fun T => IsTreeOn H.E S T ∧ (H.polyC S ∩ T).card = 0) :=
    prob_tree_and_polyC_zero_ge hx₀ hmax hS hε1
  have h2 : (246 / 10000 : ℝ) * epsM ^ 2 * (1 - epsM / (21 / 10) - 2 * ε_η) ≤
      randProb (condTreeOutsideC0 H μ S) (maxFlowEventInner H μ S) :=
    (maxFlowEventInner_spec hx₀ hmax hS hε).2.2.1
  have hfac1_nn : 0 ≤ 1 - (3 / 2 : ℝ) * ε_η := by unfold epsM at hε; linarith only [hε]
  have hfac2_nn : 0 ≤ (246 / 10000 : ℝ) * epsM ^ 2 * (1 - epsM / (21 / 10) - 2 * ε_η) := by
    have ha : (0 : ℝ) ≤ (246 / 10000 : ℝ) * epsM ^ 2 := by unfold epsM; norm_num
    have hb : (0 : ℝ) ≤ 1 - epsM / (21 / 10) - 2 * ε_η := by unfold epsM at hε ⊢; linarith only [hε]
    exact mul_nonneg ha hb
  have hprob1_nn : 0 ≤ prob μ (fun T => IsTreeOn H.E S T ∧ (H.polyC S ∩ T).card = 0) :=
    le_trans hfac1_nn h1
  have hmul := mul_le_mul h1 h2 hfac2_nn hprob1_nn
  -- Compare `(1 - 3/2 ε_η) * (1 - epsM / 2.1 - 2 ε_η) * 0.0246 ≥ 0.0245`.
  have h1_lo : (999 / 1000 : ℝ) ≤ 1 - (3 / 2 : ℝ) * ε_η := by unfold epsM at hε; linarith only [hε]
  have h2_lo : (999 / 1000 : ℝ) ≤ 1 - epsM / (21 / 10) - 2 * ε_η := by
    unfold epsM at hε ⊢; linarith only [hε]
  have hprod_lo : (999 / 1000 : ℝ) * (999 / 1000 : ℝ) ≤
      (1 - (3 / 2 : ℝ) * ε_η) * (1 - epsM / (21 / 10) - 2 * ε_η) :=
    mul_le_mul h1_lo h2_lo (by norm_num) (by linarith only [h1_lo])
  have hcoeff : (245 / 10000 : ℝ) ≤
      (246 / 10000 : ℝ) * ((999 / 1000 : ℝ) * (999 / 1000 : ℝ)) := by norm_num
  have hepsM_sq : (0 : ℝ) ≤ epsM ^ 2 := by unfold epsM; norm_num
  have hstep : (245 / 10000 : ℝ) * epsM ^ 2 ≤
      (1 - (3 / 2 : ℝ) * ε_η) * ((246 / 10000 : ℝ) * epsM ^ 2 * (1 - epsM / (21 / 10) - 2 * ε_η)) := by
    have hmul' : (245 / 10000 : ℝ) * epsM ^ 2 ≤
        (246 / 10000 : ℝ) * ((1 - (3 / 2 : ℝ) * ε_η) * (1 - epsM / (21 / 10) - 2 * ε_η)) *
          epsM ^ 2 :=
      mul_le_mul_of_nonneg_right (le_trans hcoeff (mul_le_mul_of_nonneg_left hprod_lo (by norm_num)))
        hepsM_sq
    linarith only [hmul']
  exact le_trans hstep hmul

/-- **Corollary 5.9 (ii)** (`cor:poly-reduction`, `maxflow.tex:131`; see `corrections/paper.md`,
"Corollary 5.9 (ii), the sets `F` and the error"):
For any `F ⊆ δ(S)` missing `H.polyA S` or missing `H.polyB S`,
`∑ e ∈ F, |x₀ e - marginal (condRand μ (maxFlowEvent H μ S)) e| ≤ epsM + (3 / 2) * ε_η + ∑ e ∈ F ∩ H.polyC S, x₀ e`.

In particular:
- For any `F ⊆ δ(S)` missing `A` or `B`, this is `≤ epsM + (5 / 2) * ε_η`.
- For `F ⊆ H.polyA S` or `F ⊆ H.polyB S` (e.g. `payment.tex:890`), `F ∩ H.polyC S = ∅`, giving
  `≤ epsM + (3 / 2) * ε_η ≤ epsM + 2 * ε_η`. -/
theorem corollary_5_9_ii (hx₀ : IsHeldKarpFeasible x₀)
    (hmax : IsMaxEntropyDist H.E x₀ μ) (hS : S ∈ H.polygonCuts) (hε : 660 * ε_η < epsM)
    {F : Finset (Sym2 V)} (hF : F ⊆ cut H.E S)
    (hdisjAB : Disjoint F (H.polyA S) ∨ Disjoint F (H.polyB S)) :
    ∑ e ∈ F, |x₀ e - marginal (condRand μ (maxFlowEvent H μ S)) e| ≤
      epsM + (3 / 2 : ℝ) * ε_η + ∑ e ∈ F ∩ H.polyC S, x₀ e := by
  have hε1 : ε_η < 1 := by unfold epsM at hε; linarith only [hε]
  let D := F ∩ (H.polyA S ∪ H.polyB S)
  let FC := F ∩ H.polyC S
  have hF_split : F = D ∪ FC := by
    ext e
    simp only [D, FC, mem_union, mem_inter]
    constructor
    · intro heF
      have hcut : e ∈ H.polyA S ∪ H.polyB S ∪ H.polyC S := by
        rw [← H.cut_eq_polyA_union_polyB_union_polyC hS]; exact hF heF
      rcases mem_union.mp hcut with hAB | hC
      · exact Or.inl ⟨heF, mem_union.mp hAB⟩
      · exact Or.inr ⟨heF, hC⟩
    · rintro (⟨heF, _⟩ | ⟨heF, _⟩) <;> exact heF
  have hdisj_DFC : Disjoint D FC :=
    (disjoint_union_left.mpr ⟨H.disjoint_polyA_polyC S, H.disjoint_polyB_polyC S⟩).mono
      inter_subset_right inter_subset_right
  conv_lhs => rw [hF_split, sum_union hdisj_DFC]
  -- On `FC`: marginal is `0` and `x₀ e ≥ 0`.
  have hFC_eq : ∑ e ∈ FC, |x₀ e - marginal (condRand μ (maxFlowEvent H μ S)) e| =
      ∑ e ∈ FC, x₀ e := by
    refine sum_congr rfl fun e he => ?_
    rw [marginal_condRand_maxFlowEvent_polyC_eq_zero hx₀ hmax hS hε (mem_inter.mp he).2,
      sub_zero, abs_of_nonneg (hx₀.2.2.1 e)]
  rw [hFC_eq]
  -- On `D`: split via `marginal (condTreeOutsideC0 H μ S) e`.
  have hD_tri : ∑ e ∈ D, |x₀ e - marginal (condRand μ (maxFlowEvent H μ S)) e| ≤
      (∑ e ∈ D, |x₀ e - marginal (condTreeOutsideC0 H μ S) e|) +
      ∑ e ∈ D, |marginal (condTreeOutsideC0 H μ S) e -
        marginal (condRand (condTreeOutsideC0 H μ S) (maxFlowEventInner H μ S)) e| := by
    rw [← sum_add_distrib]
    refine sum_le_sum fun e he => ?_
    have he_out : e ∈ H.E \ edgesIn H.E S :=
      cut_subset_sdiff_edgesIn H.E S (hF (mem_inter.mp he).1)
    rw [marginal_condRand_maxFlowEvent_outside hx₀ hmax hS hε he_out]
    exact abs_sub_le _ _ _
  have hD_l1 : ∑ e ∈ D, |x₀ e - marginal (condTreeOutsideC0 H μ S) e| ≤ (3 / 2 : ℝ) * ε_η :=
    l1_condTreeOutsideC0_sub_x0 hx₀ hmax hS hε1 inter_subset_right
  have hspec := maxFlowEventInner_spec hx₀ hmax hS hε
  have hD_mf : ∑ e ∈ D, |marginal (condTreeOutsideC0 H μ S) e -
      marginal (condRand (condTreeOutsideC0 H μ S) (maxFlowEventInner H μ S)) e| ≤ epsM := by
    rcases hdisjAB with hdisjA | hdisjB
    · have hD_subB : D ⊆ H.polyB S := by
        intro e he
        rcases mem_inter.mp he with ⟨heF, heAB⟩
        rcases mem_union.mp heAB with heA | heB
        · exact absurd heA (disjoint_left.mp hdisjA heF)
        · exact heB
      exact le_trans (sum_le_sum_of_subset_of_nonneg hD_subB fun _ _ _ => abs_nonneg _)
        hspec.2.2.2.2.2.2
    · have hD_subA : D ⊆ H.polyA S := by
        intro e he
        rcases mem_inter.mp he with ⟨heF, heAB⟩
        rcases mem_union.mp heAB with heA | heB
        · exact heA
        · exact absurd heB (disjoint_left.mp hdisjB heF)
      exact le_trans (sum_le_sum_of_subset_of_nonneg hD_subA fun _ _ _ => abs_nonneg _)
        hspec.2.2.2.2.2.1
  linarith only [hD_tri, hD_l1, hD_mf]

/-- Companion to `corollary_5_9_ii`: for arbitrary `F ⊆ δ(S)` (without assuming `F ∩ A = ∅` or
`F ∩ B = ∅`), the `ℓ₁` marginal error is at most `2 * epsM + (5 / 2) * ε_η`. -/
theorem corollary_5_9_ii_general (hx₀ : IsHeldKarpFeasible x₀)
    (hmax : IsMaxEntropyDist H.E x₀ μ) (hS : S ∈ H.polygonCuts) (hε : 660 * ε_η < epsM)
    {F : Finset (Sym2 V)} (hF : F ⊆ cut H.E S) :
    ∑ e ∈ F, |x₀ e - marginal (condRand μ (maxFlowEvent H μ S)) e| ≤
      2 * epsM + (5 / 2 : ℝ) * ε_η := by
  have hε1 : ε_η < 1 := by unfold epsM at hε; linarith only [hε]
  let FA := F ∩ H.polyA S
  let FB := F ∩ H.polyB S
  let FC := F ∩ H.polyC S
  have hF_split : F = (FA ∪ FB) ∪ FC := by
    ext e
    simp only [FA, FB, FC, mem_union, mem_inter]
    constructor
    · intro heF
      have hcut : e ∈ H.polyA S ∪ H.polyB S ∪ H.polyC S := by
        rw [← H.cut_eq_polyA_union_polyB_union_polyC hS]; exact hF heF
      rcases mem_union.mp hcut with hAB | hC
      · rcases mem_union.mp hAB with hA | hB
        · exact Or.inl (Or.inl ⟨heF, hA⟩)
        · exact Or.inl (Or.inr ⟨heF, hB⟩)
      · exact Or.inr ⟨heF, hC⟩
    · rintro ((⟨heF, _⟩ | ⟨heF, _⟩) | ⟨heF, _⟩) <;> exact heF
  have hdAB : Disjoint FA FB := (H.disjoint_polyA_polyB hS).mono inter_subset_right inter_subset_right
  have hdABC : Disjoint (FA ∪ FB) FC :=
    (disjoint_union_left.mpr ⟨H.disjoint_polyA_polyC S, H.disjoint_polyB_polyC S⟩).mono
      (union_subset (inter_subset_right.trans subset_union_left)
        (inter_subset_right.trans subset_union_right))
      inter_subset_right
  rw [hF_split, sum_union hdABC]
  have hFC_eq : ∑ e ∈ FC, |x₀ e - marginal (condRand μ (maxFlowEvent H μ S)) e| =
      ∑ e ∈ FC, x₀ e := by
    refine sum_congr rfl fun e he => ?_
    rw [marginal_condRand_maxFlowEvent_polyC_eq_zero hx₀ hmax hS hε (mem_inter.mp he).2,
      sub_zero, abs_of_nonneg (hx₀.2.2.1 e)]
  have hFC_le : ∑ e ∈ FC, x₀ e ≤ ε_η :=
    le_trans (sum_le_sum_of_subset_of_nonneg inter_subset_right fun e _ _ => hx₀.2.2.1 e)
      (H.polyC_weight_le hS)
  have hAB_sub : FA ∪ FB ⊆ H.polyA S ∪ H.polyB S :=
    union_subset (inter_subset_right.trans subset_union_left)
      (inter_subset_right.trans subset_union_right)
  have hAB_tri : ∑ e ∈ FA ∪ FB, |x₀ e - marginal (condRand μ (maxFlowEvent H μ S)) e| ≤
      (∑ e ∈ FA ∪ FB, |x₀ e - marginal (condTreeOutsideC0 H μ S) e|) +
      ∑ e ∈ FA ∪ FB, |marginal (condTreeOutsideC0 H μ S) e -
        marginal (condRand (condTreeOutsideC0 H μ S) (maxFlowEventInner H μ S)) e| := by
    rw [← sum_add_distrib]
    refine sum_le_sum fun e he => ?_
    have heF : e ∈ F := by
      rcases mem_union.mp he with h | h <;> exact (mem_inter.mp h).1
    have he_out : e ∈ H.E \ edgesIn H.E S := cut_subset_sdiff_edgesIn H.E S (hF heF)
    rw [marginal_condRand_maxFlowEvent_outside hx₀ hmax hS hε he_out]
    exact abs_sub_le _ _ _
  have hAB_l1 : ∑ e ∈ FA ∪ FB, |x₀ e - marginal (condTreeOutsideC0 H μ S) e| ≤ (3 / 2 : ℝ) * ε_η :=
    l1_condTreeOutsideC0_sub_x0 hx₀ hmax hS hε1 hAB_sub
  have hspec := maxFlowEventInner_spec hx₀ hmax hS hε
  have hAB_mf : ∑ e ∈ FA ∪ FB, |marginal (condTreeOutsideC0 H μ S) e -
      marginal (condRand (condTreeOutsideC0 H μ S) (maxFlowEventInner H μ S)) e| ≤ 2 * epsM := by
    rw [sum_union hdAB]
    have hA : ∑ e ∈ FA, |marginal (condTreeOutsideC0 H μ S) e -
        marginal (condRand (condTreeOutsideC0 H μ S) (maxFlowEventInner H μ S)) e| ≤ epsM :=
      le_trans (sum_le_sum_of_subset_of_nonneg inter_subset_right fun _ _ _ => abs_nonneg _)
        hspec.2.2.2.2.2.1
    have hB : ∑ e ∈ FB, |marginal (condTreeOutsideC0 H μ S) e -
        marginal (condRand (condTreeOutsideC0 H μ S) (maxFlowEventInner H μ S)) e| ≤ epsM :=
      le_trans (sum_le_sum_of_subset_of_nonneg inter_subset_right fun _ _ _ => abs_nonneg _)
        hspec.2.2.2.2.2.2
    linarith only [hA, hB]
  linarith only [hFC_eq, hFC_le, hAB_tri, hAB_l1, hAB_mf]

/-- Expectation bound for `F₂ ⊆ δ(S)` missing `A` or `B` under `condRand ν_{G/S} ℰ_{A,B}`:
`x₀(F₂) - epsM - (3 / 2) ε_η ≤ E[(F₂ ∩ T).card] ≤ x₀(F₂) + epsM + ε_η`. -/
private theorem expect_cut_subset_condRand_outside_bounds (hx₀ : IsHeldKarpFeasible x₀)
    (hmax : IsMaxEntropyDist H.E x₀ μ) (hS : S ∈ H.polygonCuts) (hε : 660 * ε_η < epsM)
    {F₂ : Finset (Sym2 V)} (hF₂ : F₂ ⊆ cut H.E S)
    (hdisjAB : Disjoint F₂ (H.polyA S) ∨ Disjoint F₂ (H.polyB S)) :
    (∑ e ∈ F₂, x₀ e) - epsM - (3 / 2 : ℝ) * ε_η ≤
      expect (condRand (condTreeOutsideC0 H μ S) (maxFlowEventInner H μ S))
        (fun T => ((F₂ ∩ T).card : ℝ)) ∧
    expect (condRand (condTreeOutsideC0 H μ S) (maxFlowEventInner H μ S))
        (fun T => ((F₂ ∩ T).card : ℝ)) ≤
      (∑ e ∈ F₂, x₀ e) + epsM + ε_η := by
  have hScuts : S ∈ H.cuts := H.polygonCuts_subset hS
  have hε1 : ε_η < 1 := by unfold epsM at hε; linarith only [hε]
  have hε2 : ε_η < 2 := by linarith only [hε1]
  let D := F₂ ∩ (H.polyA S ∪ H.polyB S)
  let FC := F₂ ∩ H.polyC S
  have hF₂_split : F₂ = D ∪ FC := by
    ext e
    simp only [D, FC, mem_union, mem_inter]
    constructor
    · intro heF
      have hcut : e ∈ H.polyA S ∪ H.polyB S ∪ H.polyC S := by
        rw [← H.cut_eq_polyA_union_polyB_union_polyC hS]; exact hF₂ heF
      rcases mem_union.mp hcut with hAB | hC
      · exact Or.inl ⟨heF, mem_union.mp hAB⟩
      · exact Or.inr ⟨heF, hC⟩
    · rintro (⟨heF, _⟩ | ⟨heF, _⟩) <;> exact heF
  have hdisj_DFC : Disjoint D FC :=
    (disjoint_union_left.mpr ⟨H.disjoint_polyA_polyC S, H.disjoint_polyB_polyC S⟩).mono
      inter_subset_right inter_subset_right
  have hF₂_x : ∑ e ∈ F₂, x₀ e = (∑ e ∈ D, x₀ e) + ∑ e ∈ FC, x₀ e := by
    rw [hF₂_split, sum_union hdisj_DFC]
  have hFC_nn : 0 ≤ ∑ e ∈ FC, x₀ e := sum_nonneg fun e _ => hx₀.2.2.1 e
  have hFC_le : ∑ e ∈ FC, x₀ e ≤ ε_η :=
    le_trans (sum_le_sum_of_subset_of_nonneg inter_subset_right fun e _ _ => hx₀.2.2.1 e)
      (H.polyC_weight_le hS)
  have hExp_eq : expect (condRand (condTreeOutsideC0 H μ S) (maxFlowEventInner H μ S))
      (fun T => ((F₂ ∩ T).card : ℝ)) =
      ∑ e ∈ D, marginal (condRand (condTreeOutsideC0 H μ S) (maxFlowEventInner H μ S)) e := by
    rw [expect_card_inter, hF₂_split, sum_union hdisj_DFC]
    have hFC0 : ∑ e ∈ FC,
        marginal (condRand (condTreeOutsideC0 H μ S) (maxFlowEventInner H μ S)) e = 0 := by
      refine sum_eq_zero fun e he => ?_
      have he_out : e ∈ H.E \ edgesIn H.E S :=
        cut_subset_sdiff_edgesIn H.E S (hF₂ (mem_inter.mp he).1)
      rw [← marginal_condRand_maxFlowEvent_outside hx₀ hmax hS hε he_out]
      exact marginal_condRand_maxFlowEvent_polyC_eq_zero hx₀ hmax hS hε (mem_inter.mp he).2
    rw [hFC0, add_zero]
  -- Bounds on `E_{ν_{G/S}}[D_T]` from Lemma 2.23 and Fact 2.12.
  have hDsub_cut : D ⊆ cut H.E S := inter_subset_left.trans hF₂
  have hDsub_out : D ⊆ H.E \ edgesIn H.E S := hDsub_cut.trans (cut_subset_sdiff_edgesIn H.E S)
  have hDdisj_in : Disjoint D (edgesIn H.E S) := (disjoint_cut_edgesIn H.E S).mono_left hDsub_cut
  have hDdisj_C : Disjoint (H.polyC S) D :=
    (disjoint_union_left.mpr ⟨H.disjoint_polyA_polyC S, H.disjoint_polyB_polyC S⟩).symm.mono_right
      inter_subset_right
  have hpos_tree := prob_isTreeOn_pos hx₀ hmax hScuts hε2
  have hprob_out : IsProbMeasure (condTreeOutside H μ S) :=
    projection_isProbMeasure (cond_isProbMeasure hmax.1.1 hpos_tree) _
  have hpos_C := prob_polyC_zero_condTreeOutside_pos hx₀ hmax hS hε1
  have h12 := fact_2_12_zero fact_2_11 hprob_out
    (isStronglyRayleigh_condTreeOutside hx₀ hmax hScuts hε2)
    (isHomogeneous_condTreeOutside hmax hScuts)
    hDdisj_C hpos_C
  change expect (condTreeOutside H μ S) (fun T => ((D ∩ T).card : ℝ)) ≤
      expect (condTreeOutsideC0 H μ S) (fun T => ((D ∩ T).card : ℝ)) ∧
    expect (condTreeOutsideC0 H μ S) (fun T => ((D ∩ T).card : ℝ)) ≤
      expect (condTreeOutside H μ S) (fun T => ((D ∩ T).card : ℝ)) +
        expect (condTreeOutside H μ S) (fun T => ((H.polyC S ∩ T).card : ℝ)) at h12
  have hDeq : expect (condTreeOutside H μ S) (fun T => ((D ∩ T).card : ℝ)) =
      expect (condTree H μ S) (fun T => ((D ∩ T).card : ℝ)) :=
    expect_card_inter_projection hDsub_out
  have hCsub_out : H.polyC S ⊆ H.E \ edgesIn H.E S :=
    (H.polyC_subset_cut S).trans (cut_subset_sdiff_edgesIn H.E S)
  have hCeq : expect (condTreeOutside H μ S) (fun T => ((H.polyC S ∩ T).card : ℝ)) =
      expect (condTree H μ S) (fun T => ((H.polyC S ∩ T).card : ℝ)) :=
    expect_card_inter_projection hCsub_out
  have h223D := (lemma_2_23_hierarchy hx₀ hmax hScuts hε2).2 ∅ D (empty_subset _) hDdisj_in
  have h223C := (lemma_2_23_hierarchy hx₀ hmax hScuts hε2).2 ∅ (H.polyC S) (empty_subset _)
    ((disjoint_cut_edgesIn H.E S).mono_left (H.polyC_subset_cut S))
  have hExpD := expect_card_inter_maxEntropy hmax (hDsub_out.trans sdiff_subset)
  have hExpC := expect_card_inter_maxEntropy hmax ((H.polyC_subset_cut S).trans (cut_subset H.E S))
  have hC_le := H.polyC_weight_le hS
  -- Step from `ν_{G/S}` to `condRand ν_{G/S} ℰ_{A,B}` via Proposition 5.6.
  have hspec := maxFlowEventInner_spec hx₀ hmax hS hε
  have hD_diff : |expect (condTreeOutsideC0 H μ S) (fun T => ((D ∩ T).card : ℝ)) -
      ∑ e ∈ D, marginal (condRand (condTreeOutsideC0 H μ S) (maxFlowEventInner H μ S)) e| ≤
      epsM := by
    rw [expect_card_inter, ← sum_sub_distrib]
    refine le_trans (abs_sum_le_sum_abs _ _) ?_
    rcases hdisjAB with hdisjA | hdisjB
    · have hD_subB : D ⊆ H.polyB S := by
        intro e he
        rcases mem_inter.mp he with ⟨heF, heAB⟩
        rcases mem_union.mp heAB with heA | heB
        · exact absurd heA (disjoint_left.mp hdisjA heF)
        · exact heB
      exact le_trans (sum_le_sum_of_subset_of_nonneg hD_subB fun _ _ _ => abs_nonneg _)
        hspec.2.2.2.2.2.2
    · have hD_subA : D ⊆ H.polyA S := by
        intro e he
        rcases mem_inter.mp he with ⟨heF, heAB⟩
        rcases mem_union.mp heAB with heA | heB
        · exact heA
        · exact absurd heB (disjoint_left.mp hdisjB heF)
      exact le_trans (sum_le_sum_of_subset_of_nonneg hD_subA fun _ _ _ => abs_nonneg _)
        hspec.2.2.2.2.2.1
  have ⟨hD_diff_lo, hD_diff_hi⟩ := abs_le.mp hD_diff
  rw [hExp_eq, hF₂_x]
  constructor
  · linarith only [h12.1, hDeq, h223D.2.1, hExpD, hFC_le, hD_diff_hi]
  · linarith only [h12.2, hDeq, hCeq, h223D.2.2, h223C.2.2, hExpD, hExpC, hC_le, hFC_nn, hD_diff_lo]

/-- **Corollary 5.9 (iii)** (`cor:poly-reduction`, `maxflow.tex:132`):
For any `F ⊆ edgesIn H.E S ∪ cut H.E S` with `Disjoint F (H.polyA S) ∨ Disjoint F (H.polyB S)`,
there exists `q ∈ [∑ e ∈ F, x₀ e - (epsM + 2 * ε_η), ∑ e ∈ F, x₀ e + (epsM + 2 * ε_η)]` such
that the law of `(F ∩ T).card` under `condRand μ (maxFlowEvent H μ S)` is `IsBernoulliSum · q`. -/
theorem corollary_5_9_iii (hx₀ : IsHeldKarpFeasible x₀)
    (hmax : IsMaxEntropyDist H.E x₀ μ) (hS : S ∈ H.polygonCuts) (hε : 660 * ε_η < epsM)
    {F : Finset (Sym2 V)} (hF : F ⊆ edgesIn H.E S ∪ cut H.E S)
    (hdisjAB : Disjoint F (H.polyA S) ∨ Disjoint F (H.polyB S)) :
    ∃ q : ℝ,
      (∑ e ∈ F, x₀ e) - (epsM + 2 * ε_η) ≤ q ∧
      q ≤ (∑ e ∈ F, x₀ e) + (epsM + 2 * ε_η) ∧
      IsBernoulliSum
        (fun k => prob (condRand μ (maxFlowEvent H μ S)) (fun T => (F ∩ T).card = k)) q := by
  have hScuts : S ∈ H.cuts := H.polygonCuts_subset hS
  have hε_nn : 0 ≤ ε_η := eps_eta_nonneg_of_mem_cuts H hx₀ hScuts
  have hε1 : ε_η < 1 := by unfold epsM at hε; linarith only [hε]
  have hε2 : ε_η < 2 := by linarith only [hε1]
  let F₁ := F ∩ edgesIn H.E S
  let F₂ := F ∩ cut H.E S
  have hF_split : F = F₁ ∪ F₂ := by
    ext e
    simp only [F₁, F₂, mem_union, mem_inter]
    constructor
    · intro heF
      rcases mem_union.mp (hF heF) with h1 | h2
      · exact Or.inl ⟨heF, h1⟩
      · exact Or.inr ⟨heF, h2⟩
    · rintro (⟨heF, _⟩ | ⟨heF, _⟩) <;> exact heF
  have hdisj_F₁F₂ : Disjoint F₁ F₂ :=
    (disjoint_cut_edgesIn H.E S).symm.mono inter_subset_right inter_subset_right
  have hF_x : ∑ e ∈ F, x₀ e = (∑ e ∈ F₁, x₀ e) + ∑ e ∈ F₂, x₀ e := by
    rw [hF_split, sum_union hdisj_F₁F₂]
  let ν₁ := condTreeInside H μ S
  let ν₂ := condRand (condTreeOutsideC0 H μ S) (maxFlowEventInner H μ S)
  have hpos_tree := prob_isTreeOn_pos hx₀ hmax hScuts hε2
  have hprob₁ : IsProbMeasure ν₁ :=
    projection_isProbMeasure (cond_isProbMeasure hmax.1.1 hpos_tree) _
  have hSR₁ : IsStronglyRayleigh ν₁ := isStronglyRayleigh_condTreeInside hx₀ hmax hScuts hε2
  -- Law of `(F₁ ∩ T₁).card` under `ν₁` is `IsBernoulliSum · q₁`.
  have hBS₁_ex := srRankSeqBernoulliSum (Sym2 V) (projection ν₁ F₁) (max F₁.card 1)
    (projection_isProbMeasure hprob₁ F₁) (srClosedProjection (Sym2 V) ν₁ F₁ hprob₁ hSR₁)
    (le_max_right _ _) (fun T hT => le_trans (card_le_card (isSupportedOn_projection _ _ T hT))
      (le_max_left _ _))
  have hBS₁_raw : IsBernoulliSum (rankSeq (projection ν₁ F₁))
      (expect (projection ν₁ F₁) (fun T => (T.card : ℝ))) :=
    ⟨max F₁.card 1, le_max_right _ _, hBS₁_ex⟩
  have hrank_eq : rankSeq (projection ν₁ F₁) = fun k => prob ν₁ (fun T => (F₁ ∩ T).card = k) := by
    ext k
    simp only [rankSeq, prob_projection, inter_comm F₁]
  have hq₁_eq : expect (projection ν₁ F₁) (fun T => (T.card : ℝ)) =
      expect (condTree H μ S) (fun T => ((F₁ ∩ T).card : ℝ)) := by
    have h1 : expect (projection ν₁ F₁) (fun T => (T.card : ℝ)) =
        expect ν₁ (fun T => ((F₁ ∩ T).card : ℝ)) := by
      rw [expect_card, expect_card_inter]
      have hsub : ∑ e : Sym2 V, marginal (projection ν₁ F₁) e =
          ∑ e ∈ F₁, marginal (projection ν₁ F₁) e := by
        symm
        refine sum_subset (subset_univ F₁) fun e _ he => ?_
        rw [marginal, prob_projection]
        simp only [prob]
        refine sum_eq_zero fun T _ => ?_
        have hnot : e ∉ T ∩ F₁ := fun h => he (mem_inter.mp h).2
        simp [hnot]
      rw [hsub]
      exact sum_congr rfl fun e he => marginal_projection_of_mem he
    rw [h1]
    exact expect_card_inter_projection inter_subset_right
  rw [hrank_eq, hq₁_eq] at hBS₁_raw
  -- Bounds on `q₁` via Lemma 2.23.
  have h223₁ := (lemma_2_23_hierarchy hx₀ hmax hScuts hε2).2 F₁ ∅ inter_subset_right
    (disjoint_empty_left _)
  have hExp₁ := expect_card_inter_maxEntropy hmax (F := F₁)
    (inter_subset_right.trans (edgesIn_subset H.E S))
  -- Properties of `ν₂`: probability measure, supported on `H.E \ E(S)`, and `(F₂ ∩ T₂).card ≤ 1` on support.
  have hspec := maxFlowEventInner_spec hx₀ hmax hS hε
  have hpos_r : 0 < randProb (condTreeOutsideC0 H μ S) (maxFlowEventInner H μ S) := by
    have hge := hspec.2.2.1
    have ha : (0 : ℝ) < (246 / 10000 : ℝ) * epsM ^ 2 := by unfold epsM; norm_num
    have hb : (0 : ℝ) < 1 - epsM / (21 / 10) - 2 * ε_η := by unfold epsM at hε ⊢; linarith only [hε]
    linarith only [hge, mul_pos ha hb]
  have hprob₂ : IsProbMeasure ν₂ :=
    isProbMeasure_condRand (isProbMeasure_condTreeOutsideC0 hx₀ hmax hS hε1) hspec.1 hpos_r
  have hsupp₁ : IsSupportedOn ν₁ (edgesIn H.E S) := isSupportedOn_projection _ _
  have hsupp_c : IsSupportedOn (condTreeOutsideC0 H μ S) (H.E \ edgesIn H.E S) :=
    isSupportedOn_cond (isSupportedOn_projection _ _)
  have hsupp₂ : IsSupportedOn ν₂ (H.E \ edgesIn H.E S) := by
    intro T hT
    apply hsupp_c T
    intro h0
    apply hT
    simp [ν₂, condRand, h0]
  have h01 : ∀ T₂, ν₂ T₂ ≠ 0 → (F₂ ∩ T₂).card ≤ 1 := by
    intro T₂ hT₂
    have ⟨hνGS_ne, haGS_ne⟩ := (condRand_ne_zero_iff hpos_r T₂).mp hT₂
    have ⟨hA1, hB1⟩ := hspec.2.2.2.2.1 T₂ hνGS_ne haGS_ne
    have hC0 : (H.polyC S ∩ T₂).card = 0 := by
      by_contra hnot
      exact hνGS_ne (by simp [condTreeOutsideC0, cond, hnot])
    have hC_empty : H.polyC S ∩ T₂ = ∅ := card_eq_zero.mp hC0
    rcases hdisjAB with hdisjA | hdisjB
    · have hsub : F₂ ∩ T₂ ⊆ H.polyB S ∩ T₂ := by
        intro e he
        rcases mem_inter.mp he with ⟨heF₂, heT₂⟩
        have hcut : e ∈ H.polyA S ∪ H.polyB S ∪ H.polyC S := by
          rw [← H.cut_eq_polyA_union_polyB_union_polyC hS]; exact (mem_inter.mp heF₂).2
        rcases mem_union.mp hcut with hAB | hC
        · rcases mem_union.mp hAB with hA | hB
          · exact absurd hA (disjoint_left.mp hdisjA (mem_inter.mp heF₂).1)
          · exact mem_inter.mpr ⟨hB, heT₂⟩
        · exfalso
          have hmem : e ∈ H.polyC S ∩ T₂ := mem_inter.mpr ⟨hC, heT₂⟩
          rw [hC_empty] at hmem
          exact notMem_empty e hmem
      exact le_trans (card_le_card hsub) (le_of_eq hB1)
    · have hsub : F₂ ∩ T₂ ⊆ H.polyA S ∩ T₂ := by
        intro e he
        rcases mem_inter.mp he with ⟨heF₂, heT₂⟩
        have hcut : e ∈ H.polyA S ∪ H.polyB S ∪ H.polyC S := by
          rw [← H.cut_eq_polyA_union_polyB_union_polyC hS]; exact (mem_inter.mp heF₂).2
        rcases mem_union.mp hcut with hAB | hC
        · rcases mem_union.mp hAB with hA | hB
          · exact mem_inter.mpr ⟨hA, heT₂⟩
          · exact absurd hB (disjoint_left.mp hdisjB (mem_inter.mp heF₂).1)
        · exfalso
          have hmem : e ∈ H.polyC S ∩ T₂ := mem_inter.mpr ⟨hC, heT₂⟩
          rw [hC_empty] at hmem
          exact notMem_empty e hmem
      exact le_trans (card_le_card hsub) (le_of_eq hA1)
  -- Bounds on `q₂` via `expect_cut_subset_condRand_outside_bounds`.
  have hdisjAB₂ : Disjoint F₂ (H.polyA S) ∨ Disjoint F₂ (H.polyB S) :=
    hdisjAB.imp (fun h => h.mono_left inter_subset_left) (fun h => h.mono_left inter_subset_left)
  have hq₂ := expect_cut_subset_condRand_outside_bounds hx₀ hmax hS hε inter_subset_right hdisjAB₂
  -- Combine via `isBernoulliSum_product_add_bernoulli`.
  have hBS := isBernoulliSum_product_add_bernoulli disjoint_sdiff hprob₂ hsupp₁ hsupp₂
    inter_subset_right (inter_subset_right.trans (cut_subset_sdiff_edgesIn H.E S)) hBS₁_raw h01
  refine ⟨expect (condTree H μ S) (fun T => ((F₁ ∩ T).card : ℝ)) +
      expect ν₂ (fun T => ((F₂ ∩ T).card : ℝ)), ?_, ?_, ?_⟩
  · linarith only [hF_x, h223₁.1.1, hExp₁, hq₂.1, hε_nn]
  · linarith only [hF_x, h223₁.1.2, hExp₁, hq₂.2, hε_nn]
  · rw [condRand_maxFlowEvent_eq_product hx₀ hmax hS hε, hF_split]
    exact hBS

/-- **Corollary 5.9** (`cor:poly-reduction`, `maxflow.tex:127–134`), bundling parts (i), (ii),
and (iii). See the module docstring and `corrections/paper.md`, "Corollary 5.9 (ii), the sets `F`
and the error", for part (ii). -/
theorem corollary_5_9 (hx₀ : IsHeldKarpFeasible x₀)
    (hmax : IsMaxEntropyDist H.E x₀ μ) (hS : S ∈ H.polygonCuts) (hε : 660 * ε_η < epsM) :
    (245 / 10000 : ℝ) * epsM ^ 2 ≤ randProb μ (maxFlowEvent H μ S) ∧
    (∀ F ⊆ cut H.E S, (Disjoint F (H.polyA S) ∨ Disjoint F (H.polyB S)) →
      ∑ e ∈ F, |x₀ e - marginal (condRand μ (maxFlowEvent H μ S)) e| ≤
        epsM + (3 / 2 : ℝ) * ε_η + ∑ e ∈ F ∩ H.polyC S, x₀ e) ∧
    (∀ F ⊆ edgesIn H.E S ∪ cut H.E S, (Disjoint F (H.polyA S) ∨ Disjoint F (H.polyB S)) →
      ∃ q : ℝ,
        (∑ e ∈ F, x₀ e) - (epsM + 2 * ε_η) ≤ q ∧
        q ≤ (∑ e ∈ F, x₀ e) + (epsM + 2 * ε_η) ∧
        IsBernoulliSum
          (fun k => prob (condRand μ (maxFlowEvent H μ S)) (fun T => (F ∩ T).card = k)) q) :=
  ⟨corollary_5_9_i hx₀ hmax hS hε,
   fun _ hF hd => corollary_5_9_ii hx₀ hmax hS hε hF hd,
   fun _ hF hd => corollary_5_9_iii hx₀ hmax hS hε hF hd⟩

end Corollary59

end MetricTSP

end
