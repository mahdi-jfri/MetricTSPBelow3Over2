module

public import MetricTSP.Cited.Hoeffding

import MetricTSP.Cited.Proofs.BridgeBernoulli
import TSPGap.BinomialPoisson

/-!
# Proofs of the cited Hoeffding (1956) interfaces

Proves `Theorem_2_15_Statement` (`[Hoe56, Corollary 2.1]`) and `Hoeffding_Theorem_4_Statement`
(`[Hoe56, Theorem 4, (25)]`) from `TSPGap.Hoeffding` and `TSPGap.BinomialPoisson`.
-/

public section

namespace MetricTSP

open Finset

/-- Proof of `Theorem_2_15_Statement` (`[Hoe56, Corollary 2.1]`) via
`TSPGap.Bernoulli.exists_min_three_valued` and `TSPGap.Bernoulli.exists_max_three_valued`. See
`corrections/paper.md`, "Theorem 2.15, the form of the extremal distributions". -/
theorem theorem_2_15 : Theorem_2_15_Statement := by
  intro n q hq0 hqn g
  have hqn' : q ≤ (Fintype.card (Fin n) : ℝ) := by simpa using hqn
  constructor
  · obtain ⟨pStar, _, hsum, ⟨x, hx0, hx1, h3v⟩, hmin⟩ :=
      TSPGap.Bernoulli.exists_min_three_valued (ι := Fin n) g q hq0 hqn'
    refine ⟨pStar, x, hx0, hx1, h3v, hsum, fun p hp hpq => ?_⟩
    rw [sum_bernoulliSumLaw_mul_eq_expect, sum_bernoulliSumLaw_mul_eq_expect]
    exact hmin p (fun i => ⟨(hp i).1, (hp i).2⟩) hpq
  · obtain ⟨pStar, _, hsum, ⟨x, hx0, hx1, h3v⟩, hmax⟩ :=
      TSPGap.Bernoulli.exists_max_three_valued (ι := Fin n) g q hq0 hqn'
    refine ⟨pStar, x, hx0, hx1, h3v, hsum, fun p hp hpq => ?_⟩
    rw [sum_bernoulliSumLaw_mul_eq_expect, sum_bernoulliSumLaw_mul_eq_expect]
    exact hmax p (fun i => ⟨(hp i).1, (hp i).2⟩) hpq

/-- Proof of `Hoeffding_Theorem_4_Statement` (`[Hoe56, Theorem 4, (25)]`) via
`TSPGap.Bernoulli.exists_max_three_valued` and the split perturbation
`TSPGap.Bernoulli.probLE_split`. -/
theorem hoeffding_theorem_4 : Hoeffding_Theorem_4_Statement := by
  classical
  intro n p k hp hk1 hk2
  set μ : ℝ := ∑ i, p i with hμ_def
  have hμ0 : 0 ≤ μ := sum_nonneg fun i _ => (hp i).1
  have hk_pos : 1 ≤ k := by
    by_contra hc
    have hk0 : k = 0 := by omega
    subst hk0
    simp only [Nat.cast_zero] at hk2
    linarith
  have hμn : μ ≤ (Fintype.card (Fin n) : ℝ) := by
    rw [Fintype.card_fin]
    calc μ = ∑ i : Fin n, p i := rfl
      _ ≤ ∑ _i : Fin n, (1 : ℝ) := sum_le_sum fun i _ => (hp i).2
      _ = n := by simp
  set c : ℕ := k - 1 with hc_def
  have hc_lt_μ : (c : ℝ) < μ := by
    rw [hc_def, Nat.cast_sub hk_pos]
    simpa using hk1
  have hμ_lt_c1 : μ < (c : ℝ) + 1 := by
    rw [hc_def, Nat.cast_sub hk_pos]
    simpa using hk2
  -- Show `0 < probLE p c`: the set `S₁ = {i | p i = 1}` has size `≤ c` and positive atom mass.
  set S₁ : Finset (Fin n) := univ.filter fun i => p i = 1 with hS₁_def
  have hS₁_card_le : S₁.card ≤ c := by
    have hle : (S₁.card : ℝ) ≤ μ := by
      calc (S₁.card : ℝ) = ∑ i ∈ S₁, p i := by
            rw [sum_congr rfl fun i hi => (mem_filter.mp hi).2, sum_const, nsmul_eq_mul, mul_one]
        _ ≤ ∑ i : Fin n, p i :=
            sum_le_sum_of_subset_of_nonneg (subset_univ S₁) fun i _ _ => (hp i).1
    have hlt : (S₁.card : ℝ) < k := lt_of_le_of_lt hle hk2
    have hlt_nat : S₁.card < k := by exact_mod_cast hlt
    omega
  have hpos_p : 0 < TSPGap.Bernoulli.probLE p c := by
    have hatom : 0 < TSPGap.Bernoulli.atomProb p S₁ := by
      unfold TSPGap.Bernoulli.atomProb
      refine mul_pos (prod_pos fun i hi => ?_) (prod_pos fun i hi => ?_)
      · rw [(mem_filter.mp hi).2]; exact zero_lt_one
      · have hnot : i ∉ S₁ := (mem_sdiff.mp hi).2
        have hne : p i ≠ 1 := fun h => hnot (mem_filter.mpr ⟨mem_univ i, h⟩)
        linarith [lt_of_le_of_ne (hp i).2 hne]
    have hcnt : TSPGap.Bernoulli.atomProb p S₁ ≤ TSPGap.Bernoulli.probCount p S₁.card := by
      rw [TSPGap.Bernoulli.probCount_def]
      exact single_le_sum
        (fun t _ => TSPGap.Bernoulli.atomProb_nonneg p (fun i => ⟨(hp i).1, (hp i).2⟩) t)
        (mem_powersetCard.mpr ⟨subset_univ S₁, rfl⟩)
    have hle_tail : TSPGap.Bernoulli.probCount p S₁.card ≤ TSPGap.Bernoulli.probLE p c := by
      rw [TSPGap.Bernoulli.probLE]
      exact single_le_sum
        (f := fun j => TSPGap.Bernoulli.probCount p j)
        (fun j _ => sum_nonneg fun t _ =>
          TSPGap.Bernoulli.atomProb_nonneg p (fun i => ⟨(hp i).1, (hp i).2⟩) t)
        (mem_range.mpr (Nat.lt_succ_of_le hS₁_card_le))
    linarith
  -- Apply Hoeffding's three-valued maximizer to the indicator of `{≤ c}`.
  obtain ⟨q, hqIcc, hqsum, ⟨a, ha0, ha1, h3v⟩, hmax⟩ :=
    TSPGap.Bernoulli.exists_max_three_valued (ι := Fin n)
      (fun m => if m ≤ c then (1 : ℝ) else 0) μ hμ0 hμn
  set O := univ.filter fun i : Fin n => q i = 1 with hO_def
  set Z := univ.filter fun i : Fin n => q i = 0 with hZ_def
  have htv : TSPGap.Bernoulli.IsThreeValued q O Z a := by
    refine ⟨fun i hi => (mem_filter.mp hi).2, fun i hi => (mem_filter.mp hi).2,
      fun i hiO hiZ => ?_, ?_⟩
    · rcases h3v i with h1 | h1 | h1
      · exact absurd (mem_filter.mpr ⟨mem_univ i, h1⟩) hiZ
      · exact h1
      · exact absurd (mem_filter.mpr ⟨mem_univ i, h1⟩) hiO
    · rw [disjoint_left]
      intro i hi hi'
      have h1 := (mem_filter.mp hi).2
      have h2 := (mem_filter.mp hi').2
      linarith
  set t := (univ \ (O ∪ Z)).card with ht_def
  have hle : TSPGap.Bernoulli.probLE p c ≤ TSPGap.Bernoulli.probLE q c := by
    have h := hmax p (fun i => ⟨(hp i).1, (hp i).2⟩) rfl
    rwa [TSPGap.Bernoulli.expect_indicator_le, TSPGap.Bernoulli.expect_indicator_le] at h
  have hq_tail : TSPGap.Bernoulli.probLE q c = TSPGap.Bernoulli.binomTail t a (c + 1 - O.card) :=
    htv.probLE c
  have hmean : (O.card : ℝ) + (t : ℝ) * a = μ := by
    rw [ht_def, ← htv.sum, hqsum]
  -- `O.card ≤ c` because `0 < probLE q c`.
  have hℓ : O.card ≤ c := by
    by_contra hcon
    have h0 : TSPGap.Bernoulli.binomTail t a (c + 1 - O.card) = 0 := by
      rw [Nat.sub_eq_zero_of_le (by omega)]
      simp [TSPGap.Bernoulli.binomTail]
    rw [hq_tail, h0] at hle
    linarith
  -- `1 ≤ t` because `O.card ≤ c < μ`.
  have ht1 : 1 ≤ t := by
    by_contra hcon
    have ht0 : t = 0 := by omega
    rw [ht0] at hmean
    push_cast at hmean
    have : (O.card : ℝ) ≤ c := by exact_mod_cast hℓ
    linarith
  -- Eliminate zeros by `probLE_split`.
  have hZ0 : Z = ∅ := by
    by_contra hne
    obtain ⟨i, hi⟩ := nonempty_iff_ne_empty.mpr hne
    obtain ⟨j', hj'⟩ : (univ \ (O ∪ Z)).Nonempty := card_pos.mp (by omega)
    have hj'' : j' ∉ O ∪ Z := (mem_sdiff.mp hj').2
    have hsplit := TSPGap.Bernoulli.probLE_split htv hi hj'' hℓ
    rw [← ht_def] at hsplit
    set q' := Function.update (Function.update q i (a / 2)) j' (a / 2) with hq'_def
    have hq'Icc : ∀ m, q' m ∈ Set.Icc (0 : ℝ) 1 := by
      intro m
      simp only [hq'_def, Function.update_apply]
      split_ifs
      · constructor <;> linarith
      · constructor <;> linarith
      · exact hqIcc m
    have hij' : i ≠ j' := fun h' => hj'' (mem_union.mpr (Or.inr (h' ▸ hi)))
    have hq'sum : ∑ m, q' m = μ := by
      rw [hq'_def, TSPGap.Bernoulli.sum_update_pair q hij', hqsum,
        htv.2.1 i hi,
        htv.2.2.1 j' (fun h' => hj'' (mem_union.mpr (Or.inl h')))
          (fun h' => hj'' (mem_union.mpr (Or.inr h')))]
      ring
    have hmax' := hmax q' hq'Icc hq'sum
    rw [TSPGap.Bernoulli.expect_indicator_le, TSPGap.Bernoulli.expect_indicator_le, hsplit] at hmax'
    set K := c - O.card with hK_def
    have hKt : (K : ℝ) < t * a := by
      have : (K : ℝ) = c - O.card := by rw [hK_def, Nat.cast_sub hℓ]
      linarith
    have hKt' : K < t := by
      have ht_pos : (0 : ℝ) < t := by exact_mod_cast ht1
      have : (t : ℝ) * a < t := by nlinarith
      exact_mod_cast lt_trans hKt this
    have hcoef : 0 < TSPGap.Bernoulli.binom (t - 1) a K -
        if 1 ≤ K then TSPGap.Bernoulli.binom (t - 1) a (K - 1) else 0 := by
      by_cases hK1 : 1 ≤ K
      · simp only [hK1, ↓reduceIte]
        have hid := TSPGap.Bernoulli.binom_succ_mul hK1 hKt'.le a
        have hb : 0 < TSPGap.Bernoulli.binom (t - 1) a (K - 1) :=
          TSPGap.Bernoulli.binom_pos ha0 ha1 (by omega)
        have hK0 : (0 : ℝ) < K := by exact_mod_cast hK1
        have h1a : 0 < 1 - a := by linarith
        have hlin : (K : ℝ) * (1 - a) < ((t : ℝ) - K) * a := by
          have : ((t : ℝ) - K) * a - K * (1 - a) = t * a - K := by ring
          linarith
        have h3 : (K : ℝ) * (1 - a) * TSPGap.Bernoulli.binom (t - 1) a (K - 1) <
            K * (1 - a) * TSPGap.Bernoulli.binom (t - 1) a K := by
          rw [hid]
          exact mul_lt_mul_of_pos_right hlin hb
        exact sub_pos.mpr (lt_of_mul_lt_mul_left h3 (mul_pos hK0 h1a).le)
      · simp only [hK1, ↓reduceIte, sub_zero]
        exact TSPGap.Bernoulli.binom_pos ha0 ha1 (by omega)
    have hpos_inc : 0 < a ^ 2 / 4 * (TSPGap.Bernoulli.binom (t - 1) a K -
        if 1 ≤ K then TSPGap.Bernoulli.binom (t - 1) a (K - 1) else 0) :=
      mul_pos (by positivity) hcoef
    linarith
  -- Conclude with `ℓ = O.card`, `t = n - O.card`, `a = (μ - O.card) / (n - O.card)`.
  have htcard : t = n - O.card := by
    rw [ht_def, hZ0, union_empty, card_sdiff_of_subset (subset_univ O), card_univ, Fintype.card_fin]
  have hO_le_n : O.card ≤ n := by
    simpa [Fintype.card_fin] using card_le_univ O
  have ht_pos_R : (0 : ℝ) < (n : ℝ) - (O.card : ℝ) := by
    have : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht1
    rw [htcard, Nat.cast_sub hO_le_n] at this
    exact this
  have ha_eq : a = (μ - (O.card : ℝ)) / ((n : ℝ) - (O.card : ℝ)) := by
    rw [eq_div_iff ht_pos_R.ne']
    rw [htcard, Nat.cast_sub hO_le_n] at hmean
    linarith
  have hO_lt_μ : (O.card : ℝ) < μ := lt_of_le_of_lt (by exact_mod_cast hℓ) hc_lt_μ
  refine ⟨O.card, hO_lt_μ, ?_⟩
  rw [lawProb_bernoulliSumLaw_le_eq_probLE]
  have hrange : c + 1 - O.card = k - O.card := by omega
  rw [hq_tail, htcard, hrange, ha_eq] at hle
  simpa [TSPGap.Bernoulli.binomTail, TSPGap.Bernoulli.binom] using hle

end MetricTSP
