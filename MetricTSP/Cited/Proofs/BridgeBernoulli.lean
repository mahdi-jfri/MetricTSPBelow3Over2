module

public import MetricTSP.Basic.BernoulliSum
public import TSPGap.BinomialPoisson

/-!
# Bridge between `MetricTSP` and `TSPGap` Bernoulli-sum definitions

Relates `MetricTSP.bernoulliSumLaw` and `MetricTSP.lawProb` to `TSPGap.Bernoulli.probCount`,
`TSPGap.Bernoulli.expect`, and `TSPGap.Bernoulli.probLE`.
-/

@[expose] public section

namespace MetricTSP

open Finset

/-- `MetricTSP.bernoulliSumLaw p k` equals `TSPGap.Bernoulli.probCount p k`. -/
theorem bernoulliSumLaw_eq_probCount {n : ℕ} (p : Fin n → ℝ) (k : ℕ) :
    bernoulliSumLaw p k = TSPGap.Bernoulli.probCount p k := by
  unfold bernoulliSumLaw TSPGap.Bernoulli.probCount TSPGap.Bernoulli.atomProb
  have hset : (univ : Finset (Finset (Fin n))).filter (fun S => S.card = k) =
      (univ : Finset (Fin n)).powersetCard k := by
    ext S
    simp [mem_powersetCard]
  rw [hset]
  refine sum_congr rfl fun S _ => ?_
  rw [Finset.compl_eq_univ_sdiff]

/-- Expectation of `g` under `bernoulliSumLaw p` equals `TSPGap.Bernoulli.expect g p`. -/
theorem sum_bernoulliSumLaw_mul_eq_expect {n : ℕ} (p : Fin n → ℝ) (g : ℕ → ℝ) :
    ∑ k ∈ range (n + 1), bernoulliSumLaw p k * g k = TSPGap.Bernoulli.expect g p := by
  rw [TSPGap.Bernoulli.expect_def]
  have hfib :
      ∑ t : Finset (Fin n), g t.card * TSPGap.Bernoulli.atomProb p t =
      ∑ k ∈ range (n + 1),
        ∑ t ∈ (univ : Finset (Finset (Fin n))).filter (fun t => t.card = k),
          g t.card * TSPGap.Bernoulli.atomProb p t := by
    rw [← sum_fiberwise_of_maps_to
      (g := fun t : Finset (Fin n) => t.card)
      (t := range (n + 1))
      (fun t _ => mem_range.mpr (Nat.lt_succ_of_le (by simpa using card_le_univ t)))]
  rw [hfib]
  refine sum_congr rfl fun k _ => ?_
  rw [bernoulliSumLaw_eq_probCount, TSPGap.Bernoulli.probCount_def, mul_comm]
  have hset : (univ : Finset (Fin n)).powersetCard k =
      (univ : Finset (Finset (Fin n))).filter (fun t => t.card = k) := by
    ext t; simp [mem_powersetCard]
  rw [hset, mul_sum]
  refine sum_congr rfl fun t ht => ?_
  rw [(mem_filter.mp ht).2]

/-- The lower tail `lawProb (bernoulliSumLaw p) (· ≤ c)` equals `TSPGap.Bernoulli.probLE p c`. -/
theorem lawProb_bernoulliSumLaw_le_eq_probLE {n : ℕ} (p : Fin n → ℝ) (c : ℕ) :
    lawProb (bernoulliSumLaw p) (· ≤ c) = TSPGap.Bernoulli.probLE p c := by
  classical
  unfold lawProb TSPGap.Bernoulli.probLE
  rw [tsum_eq_sum (s := range (c + 1))]
  · refine sum_congr rfl fun k hk => ?_
    have hle : k ≤ c := Nat.lt_succ_iff.mp (mem_range.mp hk)
    simp only [hle, ↓reduceIte, bernoulliSumLaw_eq_probCount]
  · intro k hk
    have hgt : ¬ k ≤ c := by
      simp only [mem_range, not_lt] at hk
      omega
    simp only [hgt, ↓reduceIte]

end MetricTSP
