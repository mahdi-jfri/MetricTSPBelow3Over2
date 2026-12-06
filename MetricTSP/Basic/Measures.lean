module

public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Complex.Basic

/-!
# Measures on `2^E` and strongly Rayleigh distributions (Section 2.4)

The paper writes `ℬ_E` for the probability measures on the subsets of a finite set `E`. Here the
ground set is a finite type `ι`, and a measure is a function `μ : Finset ι → ℝ`; it lies in
`ℬ_ι` when `IsProbMeasure μ`. A measure on the subsets of `E ⊆ ι` is a measure on `2^ι` that
vanishes outside the subsets of `E` (`IsSupportedOn μ E`). The generating polynomial of such a
measure does not involve the variables outside `E`, so it is strongly Rayleigh as a measure on
`2^E` exactly when it is as a measure on `2^ι`.

* `prob μ P`, `expect μ f`, `marginal μ e` and `cond μ P`: the probability of an event (a
  predicate on sets), the expectation of a function of the sample, `P_μ[e ∈ T]`, and `μ`
  conditioned on an event. For a set `A`, the paper's random variable `A_T` is
  `fun T => ((A ∩ T).card : ℝ)`.
* `genPoly μ z = Σ_S μ(S) Π_{e ∈ S} z_e`, evaluated at `z : ι → ℂ`.
* `IsStronglyRayleigh μ`: `g_μ(z) ≠ 0` whenever `Im z_e > 0` for all `e`.
* `IsHomogeneous μ d`: `g_μ(t z) = t^d g_μ(z)` for every real `t`.
* `projection μ F`, `truncation μ k`, `product μ ν E F`: the closure operations of Section 2.4.
* `IsUpwardEvent`, `IsIncreasing`, `DependsOn`, `IsNegativelyAssociated`: Definition 2.9
  (`def:negativeassociation`).
* `StochDominated μ ν`: `μ ⪯ ν`, by a coupling `ρ` supported on pairs `A ⊆ B` (Section 2.4).
* `rankSeq μ k = P_μ[|S| = k]`, and `IsLogConcave a m` (Definition of log-concavity in
  Section 2.4, [BBL09, Definition 2.8]).

Conditioning on an event of probability `0` gives the zero function here; every statement of the
paper that conditions has the event of positive probability.
-/

@[expose] public section

namespace MetricTSP

open Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `μ ∈ ℬ_ι`: a probability measure on the subsets of `ι`. -/
def IsProbMeasure (μ : Finset ι → ℝ) : Prop :=
  (∀ S, 0 ≤ μ S) ∧ ∑ S, μ S = 1

/-- `μ` lives on the subsets of `E`: it vanishes on every set that is not a subset of `E`. -/
def IsSupportedOn (μ : Finset ι → ℝ) (E : Finset ι) : Prop :=
  ∀ S, μ S ≠ 0 → S ⊆ E

open Classical in
/-- The probability `P_μ[P]` of the event `P`. -/
noncomputable def prob (μ : Finset ι → ℝ) (P : Finset ι → Prop) : ℝ :=
  ∑ S, if P S then μ S else 0

/-- The expectation `E_μ[f]` of `f : 2^ι → ℝ`. -/
def expect (μ : Finset ι → ℝ) (f : Finset ι → ℝ) : ℝ :=
  ∑ S, μ S * f S

/-- The marginal `P_μ[e]` of `e`, the probability that `e` is in the sample. -/
noncomputable def marginal (μ : Finset ι → ℝ) (e : ι) : ℝ :=
  prob μ fun S => e ∈ S

open Classical in
/-- `μ` conditioned on the event `P`, that is `{μ | P}`. It is the zero function if `P` has
probability `0`. -/
noncomputable def cond (μ : Finset ι → ℝ) (P : Finset ι → Prop) : Finset ι → ℝ :=
  fun S => if P S then μ S / prob μ P else 0

/-- The generating polynomial `g_μ(z) = Σ_S μ(S) Π_{e ∈ S} z_e` of `μ`, evaluated at
`z : ι → ℂ`. -/
noncomputable def genPoly (μ : Finset ι → ℝ) (z : ι → ℂ) : ℂ :=
  ∑ S, (μ S : ℂ) * ∏ e ∈ S, z e

/-- `μ` is strongly Rayleigh (Section 2.4): `g_μ(z) ≠ 0` for every `z ∈ ℂ^ι` with `Im z_e > 0`
for all `e`. -/
def IsStronglyRayleigh (μ : Finset ι → ℝ) : Prop :=
  ∀ z : ι → ℂ, (∀ e, 0 < (z e).im) → genPoly μ z ≠ 0

/-- `μ` is `d`-homogeneous (Section 2.4): `g_μ(t z) = t^d g_μ(z)` for every real `t`. -/
def IsHomogeneous (μ : Finset ι → ℝ) (d : ℕ) : Prop :=
  ∀ (t : ℝ) (z : ι → ℂ), genPoly μ (fun e => (t : ℂ) * z e) = (t : ℂ) ^ d * genPoly μ z

open Classical in
/-- The projection `μ_F` of `μ` onto `F` (Section 2.4): `μ_F(A) = Σ_{S : S ∩ F = A} μ(S)` for
`A ⊆ F`, a measure on the subsets of `F`. -/
noncomputable def projection (μ : Finset ι → ℝ) (F : Finset ι) : Finset ι → ℝ :=
  fun A => if A ⊆ F then ∑ S, if S ∩ F = A then μ S else 0 else 0

open Classical in
/-- The truncation `μ_k` of `μ` to `k` (Section 2.4): `μ_k(A) = μ(A) / Σ_{|S| = k} μ(S)` if
`|A| = k`, and `0` otherwise. -/
noncomputable def truncation (μ : Finset ι → ℝ) (k : ℕ) : Finset ι → ℝ :=
  fun A => if A.card = k then μ A / ∑ S, (if S.card = k then μ S else 0) else 0

/-- The product `μ_{E × F}` of a measure `μ` on the subsets of `E` and a measure `ν` on the
subsets of `F`, for disjoint `E` and `F` (Section 2.4): `μ_{E × F}(A ∪ B) = μ(A) ν(B)` for
`A ⊆ E` and `B ⊆ F`. -/
noncomputable def product (μ ν : Finset ι → ℝ) (E F : Finset ι) : Finset ι → ℝ :=
  fun S => if S ⊆ E ∪ F then μ (S ∩ E) * ν (S ∩ F) else 0

/-- An upward event (Section 2.4): a family of sets closed under taking supersets. -/
def IsUpwardEvent (P : Finset ι → Prop) : Prop :=
  ∀ A B, A ⊆ B → P A → P B

/-- A downward event: a family of sets closed under taking subsets. -/
def IsDownwardEvent (P : Finset ι → Prop) : Prop :=
  ∀ A B, A ⊆ B → P B → P A

/-- An increasing function `f : 2^ι → ℝ` (Section 2.4): `f(A) ≤ f(B)` whenever `A ⊆ B`. -/
def IsIncreasing (f : Finset ι → ℝ) : Prop :=
  ∀ A B, A ⊆ B → f A ≤ f B

/-- A decreasing function: `-f` is increasing. -/
def IsDecreasing (f : Finset ι → ℝ) : Prop :=
  IsIncreasing fun S => -f S

/-- `f` depends only on the elements of `F`. -/
def DependsOn (f : Finset ι → ℝ) (F : Finset ι) : Prop :=
  ∀ A B, A ∩ F = B ∩ F → f A = f B

/-- Definition 2.9 (`def:negativeassociation`): `μ` is negatively associated if
`E_μ[f] E_μ[g] ≥ E_μ[f g]` for any increasing functions `f, g : 2^ι → ℝ` that depend on
disjoint sets of elements. -/
def IsNegativelyAssociated (μ : Finset ι → ℝ) : Prop :=
  ∀ (f g : Finset ι → ℝ) (F G : Finset ι), Disjoint F G → DependsOn f F → DependsOn g G →
    IsIncreasing f → IsIncreasing g →
    expect μ (fun S => f S * g S) ≤ expect μ f * expect μ g

/-- `μ ⪯ ν` (Section 2.4, "Stochastic Dominance"): there is a coupling
`ρ : 2^ι × 2^ι → ℝ≥0` with marginals `μ` and `ν` such that `A ⊆ B` whenever `ρ(A, B) > 0`. -/
def StochDominated (μ ν : Finset ι → ℝ) : Prop :=
  ∃ ρ : Finset ι → Finset ι → ℝ, (∀ A B, 0 ≤ ρ A B) ∧ (∀ A, ∑ B, ρ A B = μ A) ∧
    (∀ B, ∑ A, ρ A B = ν B) ∧ ∀ A B, 0 < ρ A B → A ⊆ B

/-- The rank sequence of `μ` (Section 2.4): `P_μ[|S| = k]`. -/
noncomputable def rankSeq (μ : Finset ι → ℝ) (k : ℕ) : ℝ :=
  prob μ fun S => S.card = k

/-- Log-concavity ([BBL09, Definition 2.8], Section 2.4): the sequence `a_0, …, a_m` is
log-concave if `a_k² ≥ a_{k-1} a_{k+1}` for all `1 ≤ k ≤ m - 1`. -/
def IsLogConcave (a : ℕ → ℝ) (m : ℕ) : Prop :=
  ∀ k, 1 ≤ k → k + 1 ≤ m → a (k - 1) * a (k + 1) ≤ a k ^ 2

/-- The sequence `a_0, …, a_m` has no internal zeros: the indices of its nonzero terms form an
interval. -/
def HasNoInternalZeros (a : ℕ → ℝ) (m : ℕ) : Prop :=
  ∀ i j k, i ≤ j → j ≤ k → k ≤ m → a i ≠ 0 → a k ≠ 0 → a j ≠ 0

end MetricTSP
