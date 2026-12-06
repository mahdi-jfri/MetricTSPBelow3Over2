module

public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Bernoulli sums (Definition 2.14)

A random variable with values in `ℕ` is given here by its law `X : ℕ → ℝ`, with
`X k = P[X = k]`, and `lawProb X P` is the probability that its value satisfies `P`.

* `bernoulliSumLaw p`: the law of `B_1 + ⋯ + B_n` for independent Bernoulli random variables with
  success probabilities `p_1, …, p_n`.
* `IsBernoulliSum X q`: Definition 2.14 (`def:BS`), `X` is a `BS(q)` random variable, that is, it
  has the law of a sum of `n ≥ 1` independent Bernoulli random variables whose expectations add up
  to `q`.
-/

@[expose] public section

namespace MetricTSP

open Finset

/-- The law of `B_1 + ⋯ + B_n` for independent Bernoulli random variables with success
probabilities `p_1, …, p_n`: `P[Σ B_i = k] = Σ_{|S| = k} Π_{i ∈ S} p_i Π_{i ∉ S} (1 - p_i)`. -/
noncomputable def bernoulliSumLaw {n : ℕ} (p : Fin n → ℝ) (k : ℕ) : ℝ :=
  ∑ S ∈ (univ : Finset (Finset (Fin n))).filter (fun S => S.card = k),
    (∏ i ∈ S, p i) * ∏ i ∈ Sᶜ, (1 - p i)

/-- Definition 2.14 (`def:BS`): `X` is a Bernoulli-Sum random variable `BS(q)`: it has the law of
a sum `B_1 + ⋯ + B_n` of independent Bernoulli random variables, for some `n ≥ 1`, with
`E[B_1 + ⋯ + B_n] = q`. -/
def IsBernoulliSum (X : ℕ → ℝ) (q : ℝ) : Prop :=
  ∃ n : ℕ, 1 ≤ n ∧ ∃ p : Fin n → ℝ, (∀ i, 0 ≤ p i ∧ p i ≤ 1) ∧ ∑ i, p i = q ∧
    X = bernoulliSumLaw p

open Classical in
/-- The probability `P[P(X)]` that a random variable with law `X : ℕ → ℝ` takes a value
satisfying `P`. -/
noncomputable def lawProb (X : ℕ → ℝ) (P : ℕ → Prop) : ℝ :=
  ∑' k, if P k then X k else 0

end MetricTSP
