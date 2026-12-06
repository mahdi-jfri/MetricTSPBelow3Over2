module

public import MetricTSP.Basic.BernoulliSum

/-!
# Cited results of Hoeffding (1956)

This file states the two results of W. Hoeffding, *On the distribution of the number of successes
in independent trials*, Ann. Math. Statist. 27 (1956), 713–721 (`[Hoe56]`), that Section 2.5 of
the paper uses:

* `Theorem_2_15_Statement`: Theorem 2.15 (`thm:hoeffding`, `[Hoe56, Corollary 2.1]`), characterizing
  extreme-point Bernoulli-sum distributions that minimize or maximize `E[g(B_1 + ⋯ + B_n)]` over
  all vectors `p ∈ [0, 1]^n` with fixed sum `q`.
* `Hoeffding_Theorem_4_Statement`: `[Hoe56, Theorem 4, (25)]`, used in the proof of Lemma 2.22
  (`lem:SR>=`, equation `eq:Hoeff2`) to upper-bound `P[X ≤ k - 1]` when `k - 1 < E[X] < k`.

These are interfaces (`Prop`s) for cited results; their proofs are supplied separately.
-/

@[expose] public section

namespace MetricTSP

open Finset

/-- **Theorem 2.15** (`thm:hoeffding`, `[Hoe56, Corollary 2.1]`), interface statement.

For any `n : ℕ`, any `q` with `0 ≤ q ≤ n`, and any function `g : ℕ → ℝ`, both the minimum and the
maximum of `E[g(B_1 + ⋯ + B_n)]` over all independent Bernoulli random variables `B_1, …, B_n`
with success probabilities `p_1, …, p_n ∈ [0, 1]` satisfying `∑ p_i = q` are attained at a vector
`p*` whose entries lie in `{0, x, 1}` for some `0 < x < 1`. (When all entries of `p*` are `0` or
`1`, any `x ∈ (0, 1)` witnesses the condition.)

Departure from the paper: the printed statement (`preliminaries.tex:374–378`) prints `∑ p_n = q`
instead of `∑ p_i = q` and claims that every minimizer or maximizer has entries in `{0, x, 1}`,
which is false when the optimum is not unique (for example when `g` is constant). Following
`[Hoe56, Corollary 2.1]`, we state the existence of a minimizer and a maximizer of this form. See
`corrections/paper.md`, "Theorem 2.15, the form of the extremal distributions". -/
def Theorem_2_15_Statement : Prop :=
  ∀ (n : ℕ) (q : ℝ), 0 ≤ q → q ≤ n → ∀ g : ℕ → ℝ,
    (∃ (pStar : Fin n → ℝ) (x : ℝ), 0 < x ∧ x < 1 ∧
      (∀ i, pStar i = 0 ∨ pStar i = x ∨ pStar i = 1) ∧
      ∑ i, pStar i = q ∧
      ∀ p : Fin n → ℝ, (∀ i, 0 ≤ p i ∧ p i ≤ 1) → ∑ i, p i = q →
        ∑ k ∈ Finset.range (n + 1), bernoulliSumLaw pStar k * g k ≤
          ∑ k ∈ Finset.range (n + 1), bernoulliSumLaw p k * g k) ∧
    (∃ (pStar : Fin n → ℝ) (x : ℝ), 0 < x ∧ x < 1 ∧
      (∀ i, pStar i = 0 ∨ pStar i = x ∨ pStar i = 1) ∧
      ∑ i, pStar i = q ∧
      ∀ p : Fin n → ℝ, (∀ i, 0 ≤ p i ∧ p i ≤ 1) → ∑ i, p i = q →
        ∑ k ∈ Finset.range (n + 1), bernoulliSumLaw p k * g k ≤
          ∑ k ∈ Finset.range (n + 1), bernoulliSumLaw pStar k * g k)

/-- **`[Hoe56, Theorem 4, (25)]`** (`eq:Hoeff2`, `preliminaries.tex:525–530`), interface statement.

Let `X = B_1 + ⋯ + B_n` be a sum of `n` independent Bernoulli random variables with success
probabilities `p_1, …, p_n ∈ [0, 1]` and mean `μ = ∑ p_i`. If `k` is an integer satisfying
`μ - 1 < k - 1 < μ` (equivalently `k - 1 < μ < k`), then there exists a nonnegative integer
`ℓ < μ` such that
`P[X ≤ k - 1] ≤ ∑_{i=0}^{k-1-ℓ} C(n - ℓ, i) q^i (1 - q)^{n - ℓ - i}`,
where `q = (μ - ℓ) / (n - ℓ)`. -/
def Hoeffding_Theorem_4_Statement : Prop :=
  ∀ (n : ℕ) (p : Fin n → ℝ) (k : ℕ),
    (∀ i, 0 ≤ p i ∧ p i ≤ 1) →
    (k : ℝ) - 1 < ∑ i, p i → ∑ i, p i < k →
    ∃ ℓ : ℕ, (ℓ : ℝ) < ∑ i, p i ∧
      lawProb (bernoulliSumLaw p) (· ≤ k - 1) ≤
        ∑ i ∈ Finset.range (k - ℓ),
          ((n - ℓ).choose i : ℝ) *
            (((∑ j, p j) - ℓ) / (n - ℓ)) ^ i *
            (1 - ((∑ j, p j) - ℓ) / (n - ℓ)) ^ (n - ℓ - i)

end MetricTSP
