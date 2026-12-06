module

public import MetricTSP.Basic.Measures
public import MetricTSP.Basic.SpanningTrees
public import MetricTSP.Basic.BernoulliSum

import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Interfaces for strongly Rayleigh distributions (Section 2.4)

This file states the cited results of Section 2.4 of the paper on strongly Rayleigh (SR)
distributions (`[BBL09]`, `[FM92]`, `[HLP52]`) as `Prop` interfaces, proves the elementary ones
directly (`LambdaUniformIsHomogeneous`, `SRClosedProduct`, unimodality from log-concavity, and the
cardinality-1 remark after Theorem 2.10), and provides small non-vacuity examples showing that the
hypotheses of each interface can hold. (Fact 2.11 is also derived from negative association,
Theorem 2.10, projection closure, and no internal zeros in `MetricTSP/Prelim/StronglyRayleigh.lean`.)

## Cited interfaces (`Prop`s)
* `LambdaUniformIsSR`: every `λ`-uniform spanning tree distribution on a loopless graph is SR
  (`[BBL09]`).
* `LambdaUniformIsHomogeneous`: every `λ`-uniform spanning tree distribution on a loopless graph
  on `V` is `(|V| - 1)`-homogeneous (proved unconditionally in `lambdaUniformIsHomogeneous`).
* `SRClosedProjection`, `SRClosedCondIn`, `SRClosedCondOut`, `SRClosedTruncation`,
  `SRClosedProduct` (proved unconditionally in `srClosedProduct`), `SRClosedMaxCard`: closure
  operations of SR distributions (Section 2.4, "Closure Operations" and the remark at
  `preliminaries.tex:241`, `[BBL09]`).
* `SRNegativelyAssociated`: SR probability measures are negatively associated
  (Definition 2.9 `def:negativeassociation`, `[BBL09, FM92]`).
* `Theorem_2_10_Statement`: Theorem 2.10 (`thm:stochDom`, `[BBL09]`), `μ_k ⪯ μ_{k+1}` whenever
  `μ_k` and `μ_{k+1}` are well-defined.
* `Fact_2_11_Statement`: Fact 2.11 (`fact:updown`, `[BBL09, Theorems 4.8, 4.19]`), monotonicity of
  marginals under conditioning on `F_T ≥ k` or `F_T ≤ k`.
* `SRRankSeqBernoulliSum` and `SRRankSeqLogConcave`: the rank sequence of an SR distribution has
  the law of a sum of independent Bernoullis and is log-concave with no internal zeros
  (Section 2.4, "Rank Sequence", `[HLP52, BBL09]`). Darroch's mode-mean bound (`[Dor64]`) is never
  used in any active proof of the paper and is omitted.
-/

@[expose] public section

namespace MetricTSP

open Finset

/-! ### Cited interfaces -/

/-- Section 2.4 (`preliminaries.tex:212`), `[BBL09]`:
"Strongly Rayleigh (SR) distributions were defined in `[BBL09]` where it was shown any
`λ`-uniform spanning tree distribution is strongly Rayleigh." -/
def LambdaUniformIsSR : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V]
    (E : Finset (Sym2 V)) (μ : Finset (Sym2 V) → ℝ),
    (∀ e ∈ E, ¬ e.IsDiag) → IsLambdaUniform E μ → IsStronglyRayleigh μ

/-- Section 2.4 (`preliminaries.tex:211-212`): every `λ`-uniform spanning tree distribution on a
loopless graph `(V, E)` is `(|V| - 1)`-homogeneous. Proved unconditionally below in
`lambdaUniformIsHomogeneous`. -/
def LambdaUniformIsHomogeneous : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V]
    (E : Finset (Sym2 V)) (μ : Finset (Sym2 V) → ℝ),
    (∀ e ∈ E, ¬ e.IsDiag) → IsLambdaUniform E μ → IsHomogeneous μ (Fintype.card V - 1)

/-- Section 2.4, "Closure Operations" (`preliminaries.tex:219-221`), `[BBL09]`:
SR distributions are closed under projection `μ_F(A) = Σ_{S : S ∩ F = A} μ(S)`. -/
def SRClosedProjection : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (μ : Finset ι → ℝ) (F : Finset ι),
    IsProbMeasure μ → IsStronglyRayleigh μ → IsStronglyRayleigh (projection μ F)

/-- Section 2.4, "Closure Operations" (`preliminaries.tex:222`), `[BBL09]`:
SR distributions are closed under conditioning on an element `e` being in the sample,
`{μ | e in}`, whenever `P_μ[e ∈ S] > 0`. -/
def SRClosedCondIn : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (μ : Finset ι → ℝ) (e : ι),
    IsProbMeasure μ → IsStronglyRayleigh μ → 0 < marginal μ e →
      IsStronglyRayleigh (cond μ fun S => e ∈ S)

/-- Section 2.4, "Closure Operations" (`preliminaries.tex:222`), `[BBL09]`:
SR distributions are closed under conditioning on an element `e` being out of the sample,
`{μ | e out}`, whenever `P_μ[e ∉ S] > 0`. -/
def SRClosedCondOut : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (μ : Finset ι → ℝ) (e : ι),
    IsProbMeasure μ → IsStronglyRayleigh μ → 0 < prob μ (fun S => e ∉ S) →
      IsStronglyRayleigh (cond μ fun S => e ∉ S)

/-- Section 2.4, "Closure Operations" (`preliminaries.tex:223-224`), `[BBL09]`:
SR distributions are closed under truncation `μ_k` whenever `μ_k` is well-defined, i.e.,
`Σ_{|S| = k} μ(S) > 0`. -/
def SRClosedTruncation : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (μ : Finset ι → ℝ) (k : ℕ),
    IsProbMeasure μ → IsStronglyRayleigh μ → 0 < rankSeq μ k →
      IsStronglyRayleigh (truncation μ k)

/-- Section 2.4, "Closure Operations" (`preliminaries.tex:225`), `[BBL09]`:
SR distributions are closed under taking the product `μ_{E × F}` of measures on disjoint sets
`E` and `F`. Proved unconditionally below in `srClosedProduct`. -/
def SRClosedProduct : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι]
    (μ ν : Finset ι → ℝ) (E F : Finset ι),
    Disjoint E F → IsSupportedOn μ E → IsSupportedOn ν F →
      IsStronglyRayleigh μ → IsStronglyRayleigh ν →
      IsStronglyRayleigh (product μ ν E F)

/-- Section 2.4, remark on the analogue of tree conditioning (`preliminaries.tex:241`), `[BBL09]`:
"We remark that SR measures are also closed under an analogue of tree conditioning, i.e., for a
set `F ⊆ E`, let `k = max_{S ∈ supp μ} |S ∩ F|`. Then, `{μ | |S ∩ F| = k}` is SR." -/
def SRClosedMaxCard : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι]
    (μ : Finset ι → ℝ) (F : Finset ι) (k : ℕ),
    IsProbMeasure μ → IsStronglyRayleigh μ →
      (∀ S, μ S ≠ 0 → (S ∩ F).card ≤ k) →
      0 < prob μ (fun S => (S ∩ F).card = k) →
      IsStronglyRayleigh (cond μ fun S => (S ∩ F).card = k)

/-- Section 2.4, Definition 2.9 (`def:negativeassociation`, `preliminaries.tex:277-278`),
`[BBL09, FM92]`:
"It is shown in `[BBL09, FM92]` that strongly Rayleigh measures are negatively associated." -/
def SRNegativelyAssociated : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (μ : Finset ι → ℝ),
    IsProbMeasure μ → IsStronglyRayleigh μ → IsNegativelyAssociated μ

/-- Theorem 2.10 (`thm:stochDom`, `preliminaries.tex:289-293`), `[BBL09]`:
"If `μ` is strongly Rayleigh and `μ_k, μ_{k+1}` are well-defined, then `μ_k ⪯ μ_{k+1}`."
The remark after Theorem 2.10 (that every witnessing coupling `ρ` satisfies `|B \ A| = 1`
whenever `ρ(A, B) > 0`) is proved below in `theorem_2_10_coupling_card_sdiff`. -/
def Theorem_2_10_Statement : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (μ : Finset ι → ℝ) (k : ℕ),
    IsProbMeasure μ → IsStronglyRayleigh μ →
      0 < rankSeq μ k → 0 < rankSeq μ (k + 1) →
      StochDominated (truncation μ k) (truncation μ (k + 1))

/-- Fact 2.11 (`fact:updown`, `preliminaries.tex:302-311`), `[BBL09, Theorems 4.8, 4.19]`:
"Let `μ` be any SR distribution on `E`, then for any `F ⊂ E`, and any integer `k`:
1. (Negative Association) If `e ∉ F`, then `P_μ[e | F_T ≥ k] ≤ P_μ[e]` and
   `P_μ[e | F_T ≤ k] ≥ P_μ[e]`.
2. (Stochastic Dominance) If `e ∈ F`, then `P_μ[e | F_T ≥ k] ≥ P_μ[e]` and
   `P_μ[e | F_T ≤ k] ≤ P_μ[e]`." -/
def Fact_2_11_Statement : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι]
    (μ : Finset ι → ℝ) (F : Finset ι) (e : ι) (k : ℕ),
    IsProbMeasure μ → IsStronglyRayleigh μ →
      (e ∉ F → 0 < prob μ (fun T => k ≤ (F ∩ T).card) →
        marginal (cond μ fun T => k ≤ (F ∩ T).card) e ≤ marginal μ e) ∧
      (e ∉ F → 0 < prob μ (fun T => (F ∩ T).card ≤ k) →
        marginal μ e ≤ marginal (cond μ fun T => (F ∩ T).card ≤ k) e) ∧
      (e ∈ F → 0 < prob μ (fun T => k ≤ (F ∩ T).card) →
        marginal μ e ≤ marginal (cond μ fun T => k ≤ (F ∩ T).card) e) ∧
      (e ∈ F → 0 < prob μ (fun T => (F ∩ T).card ≤ k) →
        marginal (cond μ fun T => (F ∩ T).card ≤ k) e ≤ marginal μ e)

/-- Section 2.4, "Rank Sequence" (`preliminaries.tex:358`), `[BBL09]`:
"It follows that the rank sequence of an SR distribution has the law of a sum of independent
Bernoullis." Stated with an explicit upper bound `d ≥ 1` on the cardinality of sets in the
support so that `d`-bounded SR distributions (for example `d = 2` at `probabilistic.tex:182`)
yield a sum of `d` independent Bernoullis; `srRankSeq_isBernoulliSum` derives `IsBernoulliSum`. -/
def SRRankSeqBernoulliSum : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (μ : Finset ι → ℝ) (d : ℕ),
    IsProbMeasure μ → IsStronglyRayleigh μ →
    1 ≤ d → (∀ S, μ S ≠ 0 → S.card ≤ d) →
    ∃ p : Fin d → ℝ, (∀ i, 0 ≤ p i ∧ p i ≤ 1) ∧
      ∑ i, p i = expect μ (fun S => (S.card : ℝ)) ∧
      rankSeq μ = bernoulliSumLaw p

/-- Section 2.4, "Rank Sequence" (`preliminaries.tex:359-363`), `[HLP52, BBL09]`:
"As a consequence, it follows (see `[HLP52, Dor64, BBL09]`) that the rank sequence of any strongly
Rayleigh measure is log concave, unimodal..." (with no internal zeros, Definition 2.8 of
`[BBL09]`). Unimodality is proved from this in `isUnimodal_of_logConcave`. -/
def SRRankSeqLogConcave : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (μ : Finset ι → ℝ),
    IsProbMeasure μ → IsStronglyRayleigh μ →
    IsLogConcave (rankSeq μ) (Fintype.card ι) ∧
    HasNoInternalZeros (rankSeq μ) (Fintype.card ι)

/-- Unimodality of a sequence `a_0, …, a_m` (Section 2.4, `preliminaries.tex:360`): there is a
mode `r ≤ m` such that `a` is nondecreasing on `[0, r]` and nonincreasing on `[r, m]`. -/
def IsUnimodal (a : ℕ → ℝ) (m : ℕ) : Prop :=
  ∃ r ≤ m, (∀ i j, i ≤ j → j ≤ r → a i ≤ a j) ∧ (∀ i j, r ≤ i → i ≤ j → j ≤ m → a j ≤ a i)

/-! ### Elementary theorems proved directly -/

/-- Any `IsSpanningTree E T` of a loopless edge set `E` has cardinality `|V| - 1`. -/
theorem isSpanningTree_card {V : Type*} [Fintype V] [DecidableEq V]
    {E T : Finset (Sym2 V)} (hE : ∀ e ∈ E, ¬ e.IsDiag) (hT : IsSpanningTree E T) :
    T.card = Fintype.card V - 1 := by
  classical
  have hnoDiag : ∀ e ∈ T, ¬ e.IsDiag := fun e he => hE e (hT.1 he)
  have hedge : (SimpleGraph.fromEdgeSet (T : Set (Sym2 V))).edgeFinset = T := by
    ext e
    simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.edgeSet_fromEdgeSet, Set.mem_sdiff,
      mem_coe, Sym2.diagSet, Set.mem_ofPred_eq]
    exact ⟨fun h => h.1, fun h => ⟨h, hnoDiag e h⟩⟩
  have hcard := hT.2.card_edgeFinset
  rw [hedge] at hcard
  have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr hT.2.1.nonempty
  omega

/-- Every `λ`-uniform spanning tree distribution is a spanning tree distribution. -/
theorem isLambdaUniform_isSpanningTreeDist {V : Type*} [Fintype V] [DecidableEq V]
    {E : Finset (Sym2 V)} {μ : Finset (Sym2 V) → ℝ} (hμ : IsLambdaUniform E μ) :
    IsSpanningTreeDist E μ := by
  classical
  rcases hμ with ⟨lam, hlam, hpos, rfl⟩
  have hwt_nonneg : ∀ T, IsSpanningTree E T → 0 ≤ treeWeight lam T := fun T hT =>
    prod_nonneg fun e he => hlam e (hT.1 he)
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro T
    simp only [lambdaUniform]
    split_ifs with hT
    · exact div_nonneg (hwt_nonneg T hT) hpos.le
    · exact le_rfl
  · simp only [lambdaUniform]
    have hsum :
        (∑ T : Finset (Sym2 V),
          if IsSpanningTree E T then
            treeWeight lam T / ∑ T' ∈ spanningTrees E, treeWeight lam T'
          else 0) =
        ∑ T ∈ spanningTrees E,
          treeWeight lam T / ∑ T' ∈ spanningTrees E, treeWeight lam T' := by
      rw [← sum_filter]
      congr 1
      ext T
      simp only [mem_filter, mem_univ, true_and, spanningTrees, mem_powerset]
      exact ⟨fun h => ⟨h.1, h⟩, fun h => h.2⟩
    rw [hsum, ← sum_div, div_self hpos.ne']
  · intro T hne
    simp only [lambdaUniform] at hne
    by_contra hnot
    simp only [hnot, ↓reduceIte] at hne
    exact hne rfl

/-- Any measure whose support consists solely of sets of cardinality `d` is `d`-homogeneous. -/
theorem isHomogeneous_of_support_card {ι : Type*} [Fintype ι] [DecidableEq ι]
    {μ : Finset ι → ℝ} {d : ℕ} (hcard : ∀ S, μ S ≠ 0 → S.card = d) :
    IsHomogeneous μ d := by
  intro t z
  simp only [genPoly, mul_sum]
  refine sum_congr rfl fun S _ => ?_
  by_cases hS : μ S = 0
  · simp [hS]
  · rw [prod_mul_distrib, prod_const, hcard S hS]
    ring

/-- Every spanning tree distribution on a loopless graph `(V, E)` is `(|V| - 1)`-homogeneous. -/
theorem isSpanningTreeDist_isHomogeneous {V : Type*} [Fintype V] [DecidableEq V]
    {E : Finset (Sym2 V)} {μ : Finset (Sym2 V) → ℝ}
    (hE : ∀ e ∈ E, ¬ e.IsDiag) (hμ : IsSpanningTreeDist E μ) :
    IsHomogeneous μ (Fintype.card V - 1) :=
  isHomogeneous_of_support_card fun T hT => isSpanningTree_card hE (hμ.2 T hT)

/-- Unconditional proof of `LambdaUniformIsHomogeneous`: every `λ`-uniform spanning tree
distribution on a loopless graph is `(|V| - 1)`-homogeneous. -/
theorem lambdaUniformIsHomogeneous : LambdaUniformIsHomogeneous :=
  fun _ _ _ _ _ hE hμ =>
    isSpanningTreeDist_isHomogeneous hE (isLambdaUniform_isSpanningTreeDist hμ)

/-- The generating polynomial of a product of measures supported on disjoint sets `E` and `F`
equals the product of their generating polynomials. -/
theorem genPoly_product {ι : Type*} [Fintype ι] [DecidableEq ι]
    {μ ν : Finset ι → ℝ} {E F : Finset ι}
    (hdisj : Disjoint E F) (hμ : IsSupportedOn μ E) (hν : IsSupportedOn ν F) (z : ι → ℂ) :
    genPoly (product μ ν E F) z = genPoly μ z * genPoly ν z := by
  have hμ' : genPoly μ z = ∑ A ∈ E.powerset, (μ A : ℂ) * ∏ e ∈ A, z e := by
    simp only [genPoly]
    symm
    refine sum_subset (subset_univ _) fun A _ hA => ?_
    have h0 : μ A = 0 := by
      by_contra hne
      exact hA (mem_powerset.mpr (hμ A hne))
    simp [h0]
  have hν' : genPoly ν z = ∑ B ∈ F.powerset, (ν B : ℂ) * ∏ e ∈ B, z e := by
    simp only [genPoly]
    symm
    refine sum_subset (subset_univ _) fun B _ hB => ?_
    have h0 : ν B = 0 := by
      by_contra hne
      exact hB (mem_powerset.mpr (hν B hne))
    simp [h0]
  have hp' : genPoly (product μ ν E F) z =
      ∑ S ∈ (E ∪ F).powerset, (μ (S ∩ E) * ν (S ∩ F) : ℂ) * ∏ e ∈ S, z e := by
    simp only [genPoly, product]
    rw [← sum_subset (subset_univ (E ∪ F).powerset)]
    · refine sum_congr rfl fun S hS => ?_
      rw [mem_powerset] at hS
      simp [hS]
    · intro S _ hS
      rw [mem_powerset] at hS
      simp [hS]
  rw [hp', hμ', hν', sum_mul_sum, ← sum_product']
  refine sum_bij (fun S _ => (S ∩ E, S ∩ F)) ?_ ?_ ?_ ?_
  · intro S _
    exact mem_product.mpr ⟨mem_powerset.mpr inter_subset_right, mem_powerset.mpr inter_subset_right⟩
  · intro S₁ hS₁ S₂ hS₂ heq
    rw [Prod.mk.injEq] at heq
    rw [mem_powerset] at hS₁ hS₂
    have h1 : S₁ = (S₁ ∩ E) ∪ (S₁ ∩ F) := by
      rw [← inter_union_distrib_left, inter_eq_left.mpr hS₁]
    have h2 : S₂ = (S₂ ∩ E) ∪ (S₂ ∩ F) := by
      rw [← inter_union_distrib_left, inter_eq_left.mpr hS₂]
    rw [h1, h2, heq.1, heq.2]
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
  · intro S hS
    rw [mem_powerset] at hS
    have hsplit : S = (S ∩ E) ∪ (S ∩ F) := by
      rw [← inter_union_distrib_left, inter_eq_left.mpr hS]
    have hdisjS : Disjoint (S ∩ E) (S ∩ F) :=
      hdisj.mono inter_subset_right inter_subset_right
    have hprod : ∏ e ∈ S, z e = (∏ e ∈ S ∩ E, z e) * ∏ e ∈ S ∩ F, z e := by
      conv_lhs => rw [hsplit]
      exact prod_union hdisjS
    dsimp only
    rw [hprod]
    ring

/-- Unconditional proof of `SRClosedProduct`: the product of two SR measures supported on
disjoint sets `E` and `F` is SR. -/
theorem srClosedProduct : SRClosedProduct := by
  intro ι _ _ μ ν E F hdisj hμ hν hSRμ hSRν z hz
  rw [genPoly_product hdisj hμ hν z]
  exact mul_ne_zero (hSRμ z hz) (hSRν z hz)

/-- Remark after Theorem 2.10 (`preliminaries.tex:293`): every coupling `ρ` witnessing
`StochDominated (truncation μ k) (truncation μ (k + 1))` satisfies `A ⊆ B` and `|B \ A| = 1`
whenever `ρ(A, B) > 0`. -/
theorem theorem_2_10_coupling_card_sdiff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {μ : Finset ι → ℝ} {k : ℕ} {ρ : Finset ι → Finset ι → ℝ}
    (hnonneg : ∀ A B, 0 ≤ ρ A B)
    (hmargA : ∀ A, ∑ B, ρ A B = truncation μ k A)
    (hmargB : ∀ B, ∑ A, ρ A B = truncation μ (k + 1) B)
    (hsub : ∀ A B, 0 < ρ A B → A ⊆ B)
    {A B : Finset ι} (hpos : 0 < ρ A B) :
    A ⊆ B ∧ A.card = k ∧ B.card = k + 1 ∧ (B \ A).card = 1 := by
  have hAB : A ⊆ B := hsub A B hpos
  have hApos : 0 < truncation μ k A := by
    rw [← hmargA A]
    exact lt_of_lt_of_le hpos (single_le_sum (fun B' _ => hnonneg A B') (mem_univ B))
  have hBpos : 0 < truncation μ (k + 1) B := by
    rw [← hmargB B]
    exact lt_of_lt_of_le hpos (single_le_sum (fun A' _ => hnonneg A' B) (mem_univ A))
  have hAcard : A.card = k := by
    by_contra hne
    simp [truncation, hne] at hApos
  have hBcard : B.card = k + 1 := by
    by_contra hne
    simp [truncation, hne] at hBpos
  refine ⟨hAB, hAcard, hBcard, ?_⟩
  rw [card_sdiff_of_subset hAB, hAcard, hBcard]
  omega

/-- Corollary of `SRRankSeqBernoulliSum`: the rank sequence of any SR probability measure is a
`BS(q)` random variable with `q = E_μ[|S|]`. -/
theorem srRankSeq_isBernoulliSum (hBS : SRRankSeqBernoulliSum)
    {ι : Type} [Fintype ι] [DecidableEq ι] {μ : Finset ι → ℝ}
    (hprob : IsProbMeasure μ) (hSR : IsStronglyRayleigh μ) :
    IsBernoulliSum (rankSeq μ) (expect μ fun S => (S.card : ℝ)) := by
  obtain ⟨p, hp01, hsum, hlaw⟩ :=
    hBS ι μ (max 1 (Fintype.card ι)) hprob hSR (le_max_left _ _)
      (fun S _ => le_trans (card_le_univ S) (le_max_right _ _))
  exact ⟨max 1 (Fintype.card ι), le_max_left _ _, p, hp01, hsum, hlaw⟩

/-- Any nonnegative log-concave sequence on `{0, …, m}` with no internal zeros is unimodal
(Section 2.4, `preliminaries.tex:360`). -/
theorem isUnimodal_of_logConcave {a : ℕ → ℝ} {m : ℕ}
    (hnn : ∀ i, i ≤ m → 0 ≤ a i) (hlc : IsLogConcave a m) (hniz : HasNoInternalZeros a m) :
    IsUnimodal a m := by
  have hne : (range (m + 1)).Nonempty := ⟨0, mem_range.mpr (Nat.zero_lt_succ m)⟩
  obtain ⟨r, hr_mem, hr_max⟩ := exists_max_image (range (m + 1)) a hne
  have hr : r ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hr_mem)
  refine ⟨r, hr, ?_, ?_⟩
  · -- Nondecreasing on `[0, r]`
    intro i j hij hjr
    by_contra hlt
    push Not at hlt
    have hstep : ∃ k, i ≤ k ∧ k < r ∧ a (k + 1) < a k := by
      by_contra hall
      push Not at hall
      have hmono : ∀ d, i + d ≤ j → a i ≤ a (i + d) := by
        intro d
        induction d with
        | zero => intro _; exact le_rfl
        | succ d ih =>
          intro hd
          have h1 := ih (by omega)
          have h2 : a (i + d) ≤ a (i + d + 1) := hall (i + d) (by omega) (by omega)
          rw [← Nat.add_assoc]
          linarith
      have hle := hmono (j - i) (by omega)
      rw [Nat.add_sub_cancel' hij] at hle
      linarith
    obtain ⟨k₀, _, hk₀r, hdec⟩ := hstep
    have hak₀_pos : 0 < a k₀ := lt_of_le_of_lt (hnn (k₀ + 1) (by omega)) hdec
    have har_pos : 0 < a r :=
      lt_of_lt_of_le hak₀_pos (hr_max k₀ (mem_range.mpr (by omega)))
    have hpos : ∀ t, k₀ ≤ t → t ≤ r → 0 < a t := fun t ht1 ht2 =>
      lt_of_le_of_ne (hnn t (by omega))
        (Ne.symm (hniz k₀ t r ht1 ht2 hr hak₀_pos.ne' har_pos.ne'))
    have hchain : ∀ d, k₀ + 1 + d ≤ r → a (k₀ + 1 + d) < a (k₀ + d) := by
      intro d
      induction d with
      | zero => intro _; simpa using hdec
      | succ d ih =>
        intro hd
        have hprev := ih (by omega)
        have hlc_step := hlc (k₀ + 1 + d) (by omega) (by omega)
        have hsub : k₀ + 1 + d - 1 = k₀ + d := by omega
        rw [hsub] at hlc_step
        have hpos_mid : 0 < a (k₀ + 1 + d) := hpos (k₀ + 1 + d) (by omega) (by omega)
        have hmul : a (k₀ + d) * a (k₀ + 1 + (d + 1)) < a (k₀ + 1 + d) * a (k₀ + d) := by
          have h1 : a (k₀ + 1 + d) ^ 2 < a (k₀ + 1 + d) * a (k₀ + d) := by
            rw [sq]
            exact mul_lt_mul_of_pos_left hprev hpos_mid
          have heq : k₀ + 1 + d + 1 = k₀ + 1 + (d + 1) := by omega
          rw [heq] at hlc_step
          linarith
        have hpos_left : 0 < a (k₀ + d) := hpos (k₀ + d) (by omega) (by omega)
        have hidx : k₀ + (d + 1) = k₀ + 1 + d := by omega
        rw [hidx]
        nlinarith
    have hstrict : ∀ d, k₀ + d ≤ r → a (k₀ + d) ≤ a k₀ := by
      intro d
      induction d with
      | zero => intro _; exact le_rfl
      | succ d ih =>
        intro hd
        have h1 := ih (by omega)
        have h2 := hchain d (by omega)
        have heq : k₀ + (d + 1) = k₀ + 1 + d := by omega
        rw [heq]
        linarith
    have hfinal := hchain (r - (k₀ + 1)) (by omega)
    have hle_prev := hstrict (r - (k₀ + 1)) (by omega)
    have hmax_r := hr_max k₀ (mem_range.mpr (by omega))
    have heq1 : k₀ + 1 + (r - (k₀ + 1)) = r := by omega
    rw [heq1] at hfinal
    linarith
  · -- Nonincreasing on `[r, m]`
    intro i j hri hij hjm
    by_contra hlt
    push Not at hlt
    have hstep : ∃ k, r ≤ k ∧ k < j ∧ a k < a (k + 1) := by
      by_contra hall
      push Not at hall
      have hmono : ∀ d, i + d ≤ j → a (i + d) ≤ a i := by
        intro d
        induction d with
        | zero => intro _; exact le_rfl
        | succ d ih =>
          intro hd
          have h1 := ih (by omega)
          have h2 : a (i + d + 1) ≤ a (i + d) := hall (i + d) (by omega) (by omega)
          rw [← Nat.add_assoc]
          linarith
      have hle := hmono (j - i) (by omega)
      rw [Nat.add_sub_cancel' hij] at hle
      linarith
    obtain ⟨k₀, hrk₀, hk₀j, hinc⟩ := hstep
    have hak1_pos : 0 < a (k₀ + 1) := lt_of_le_of_lt (hnn k₀ (by omega)) hinc
    have har_pos : 0 < a r :=
      lt_of_lt_of_le hak1_pos (hr_max (k₀ + 1) (mem_range.mpr (by omega)))
    have hpos : ∀ t, r ≤ t → t ≤ k₀ + 1 → 0 < a t := fun t ht1 ht2 =>
      lt_of_le_of_ne (hnn t (by omega))
        (Ne.symm (hniz r t (k₀ + 1) ht1 ht2 (by omega) har_pos.ne' hak1_pos.ne'))
    have hchain : ∀ d, r + d ≤ k₀ → a (k₀ - d) < a (k₀ - d + 1) := by
      intro d
      induction d with
      | zero => intro _; simpa using hinc
      | succ d ih =>
        intro hd
        have hprev := ih (by omega)
        have hlc_step := hlc (k₀ - d) (by omega) (by omega)
        have hsub : k₀ - d - 1 = k₀ - (d + 1) := by omega
        have hadd : k₀ - (d + 1) + 1 = k₀ - d := by omega
        rw [hsub] at hlc_step
        rw [hadd]
        have hpos_mid : 0 < a (k₀ - d) := hpos (k₀ - d) (by omega) (by omega)
        have hpos_right : 0 < a (k₀ - d + 1) := hpos (k₀ - d + 1) (by omega) (by omega)
        nlinarith [sq (a (k₀ - d))]
    have hfinal := hchain (k₀ - r) (by omega)
    have hsub : k₀ - (k₀ - r) = r := by omega
    rw [hsub] at hfinal
    have hmax_r := hr_max (r + 1) (mem_range.mpr (by omega))
    linarith

/-! ### Non-vacuity examples for the cited interfaces -/

/-- Uniform distribution on `2^{Bool}` (two independent fair coin flips). Used to show that the
hypotheses of the SR interfaces can all hold simultaneously. -/
noncomputable def exampleUniformBool : Finset Bool → ℝ := fun _ => 1 / 4

theorem exampleUniformBool_isProbMeasure : IsProbMeasure exampleUniformBool := by
  constructor
  · intro _; norm_num [exampleUniformBool]
  · simp [exampleUniformBool]

theorem exampleUniformBool_isSR : IsStronglyRayleigh exampleUniformBool := by
  intro z hz
  have hgen : genPoly exampleUniformBool z =
      (1 / 4 : ℂ) * (1 + z false) * (1 + z true) := by
    have huniv : (univ : Finset (Finset Bool)) =
        {∅, {false}, {true}, {false, true}} := by decide
    simp only [genPoly, exampleUniformBool, huniv]
    rw [sum_insert (by decide), sum_insert (by decide), sum_insert (by decide), sum_singleton]
    have hft : (∏ e ∈ ({false, true} : Finset Bool), z e) = z false * z true := by
      rw [prod_pair (by decide)]
    simp only [prod_empty, prod_singleton, hft]
    push_cast
    ring
  rw [hgen]
  have hf : (1 + z false) ≠ 0 := by
    intro h
    have him := congr_arg Complex.im h
    simp only [Complex.add_im, Complex.one_im, Complex.zero_im, zero_add] at him
    linarith [hz false]
  have ht : (1 + z true) ≠ 0 := by
    intro h
    have him := congr_arg Complex.im h
    simp only [Complex.add_im, Complex.one_im, Complex.zero_im, zero_add] at him
    linarith [hz true]
  exact mul_ne_zero (mul_ne_zero (by norm_num) hf) ht

theorem exampleUniformBool_hypotheses :
    IsProbMeasure exampleUniformBool ∧
    IsStronglyRayleigh exampleUniformBool ∧
    0 < marginal exampleUniformBool false ∧
    0 < prob exampleUniformBool (fun S => false ∉ S) ∧
    0 < rankSeq exampleUniformBool 0 ∧
    0 < rankSeq exampleUniformBool 1 ∧
    0 < rankSeq exampleUniformBool 2 ∧
    (∀ S, exampleUniformBool S ≠ 0 → (S ∩ {false}).card ≤ 1) ∧
    0 < prob exampleUniformBool (fun S => (S ∩ {false}).card = 1) ∧
    0 < prob exampleUniformBool (fun T => 1 ≤ ({false} ∩ T).card) ∧
    0 < prob exampleUniformBool (fun T => ({false} ∩ T).card ≤ 1) := by
  have huniv : (univ : Finset (Finset Bool)) = {∅, {false}, {true}, {false, true}} := by decide
  refine ⟨exampleUniformBool_isProbMeasure, exampleUniformBool_isSR, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [marginal, prob, exampleUniformBool, huniv]
    rw [sum_insert (by decide), sum_insert (by decide), sum_insert (by decide), sum_singleton]
    norm_num
  · simp only [prob, exampleUniformBool, huniv]
    rw [sum_insert (by decide), sum_insert (by decide), sum_insert (by decide), sum_singleton]
    norm_num
  · simp only [rankSeq, prob, exampleUniformBool, huniv]
    rw [sum_insert (by decide), sum_insert (by decide), sum_insert (by decide), sum_singleton]
    norm_num
  · simp only [rankSeq, prob, exampleUniformBool, huniv]
    rw [sum_insert (by decide), sum_insert (by decide), sum_insert (by decide), sum_singleton]
    norm_num
  · simp only [rankSeq, prob, exampleUniformBool, huniv]
    rw [sum_insert (by decide), sum_insert (by decide), sum_insert (by decide), sum_singleton]
    norm_num
  · intro S _
    exact le_trans (card_le_card inter_subset_right) (by simp)
  · simp only [prob, exampleUniformBool, huniv]
    rw [sum_insert (by decide), sum_insert (by decide), sum_insert (by decide), sum_singleton]
    have h1 : (({false} : Finset Bool) ∩ {false}).card = 1 := by decide
    have h2 : (({false, true} : Finset Bool) ∩ {false}).card = 1 := by decide
    have h3 : ((∅ : Finset Bool) ∩ {false}).card ≠ 1 := by decide
    have h4 : (({true} : Finset Bool) ∩ {false}).card ≠ 1 := by decide
    simp only [h1, h2, h3, h4, ↓reduceIte]
    norm_num
  · simp only [prob, exampleUniformBool, huniv]
    rw [sum_insert (by decide), sum_insert (by decide), sum_insert (by decide), sum_singleton]
    have h1 : 1 ≤ (({false} : Finset Bool) ∩ {false}).card := by decide
    have h2 : 1 ≤ (({false} : Finset Bool) ∩ {false, true}).card := by decide
    have h3 : ¬ 1 ≤ (({false} : Finset Bool) ∩ ∅).card := by decide
    have h4 : ¬ 1 ≤ (({false} : Finset Bool) ∩ {true}).card := by decide
    simp only [h1, h2, h3, h4, ↓reduceIte]
    norm_num
  · simp only [prob, exampleUniformBool, huniv]
    rw [sum_insert (by decide), sum_insert (by decide), sum_insert (by decide), sum_singleton]
    have h1 : (({false} : Finset Bool) ∩ ∅).card ≤ 1 := by decide
    have h2 : (({false} : Finset Bool) ∩ {false}).card ≤ 1 := by decide
    have h3 : (({false} : Finset Bool) ∩ {true}).card ≤ 1 := by decide
    have h4 : (({false} : Finset Bool) ∩ {false, true}).card ≤ 1 := by decide
    simp only [h1, h2, h3, h4, ↓reduceIte]
    norm_num

/-- Non-vacuity example for `LambdaUniformIsSR` and `LambdaUniformIsHomogeneous`: the single-edge
graph `K₂` on `Bool` with unit weight `λ = 1`. -/
theorem exampleK2_isLambdaUniform :
    let E : Finset (Sym2 Bool) := {s(false, true)}
    (∀ e ∈ E, ¬ e.IsDiag) ∧ IsLambdaUniform E (lambdaUniform E fun _ => 1) := by
  classical
  intro E
  constructor
  · intro e he
    rw [mem_singleton.mp he]
    simp
  · refine ⟨fun _ => 1, fun _ _ => zero_le_one, ?_, rfl⟩
    have hT : IsSpanningTree E {s(false, true)} := by
      refine ⟨Subset.rfl, ?_⟩
      constructor
      · refine ⟨fun u v => ?_⟩
        cases u <;> cases v
        · exact SimpleGraph.Reachable.refl _
        · refine SimpleGraph.Adj.reachable ?_
          simp [SimpleGraph.fromEdgeSet]
        · refine SimpleGraph.Adj.reachable ?_
          simp [SimpleGraph.fromEdgeSet, Sym2.eq_swap]
        · exact SimpleGraph.Reachable.refl _
      · intro v c hc
        have hlen : 3 ≤ c.length := hc.three_le_length
        have hsup : c.support.tail.Nodup := hc.support_nodup
        have hlen2 : c.support.tail.length = c.length := by
          simp [SimpleGraph.Walk.length_support]
        have hle : c.support.tail.length ≤ Fintype.card Bool := by
          simpa using hsup.length_le_card
        have hcard : Fintype.card Bool = 2 := by decide
        omega
    have hmem : ({s(false, true)} : Finset (Sym2 Bool)) ∈ spanningTrees E := by
      simp [spanningTrees, hT, E]
    have hpos : 0 < treeWeight (fun _ => (1 : ℝ)) ({s(false, true)} : Finset (Sym2 Bool)) := by
      simp [treeWeight]
    exact lt_of_lt_of_le hpos
      (single_le_sum (fun T _ => prod_nonneg fun _ _ => zero_le_one) hmem)

/-- Non-vacuity example for `SRClosedProduct`: point masses on disjoint singletons `{false}` and
`{true}` of `Bool`. -/
theorem exampleProduct_hypotheses :
    let μ : Finset Bool → ℝ := fun S => if S = {false} then 1 else 0
    let ν : Finset Bool → ℝ := fun S => if S = {true} then 1 else 0
    Disjoint ({false} : Finset Bool) {true} ∧
    IsSupportedOn μ {false} ∧ IsSupportedOn ν {true} ∧
    IsStronglyRayleigh μ ∧ IsStronglyRayleigh ν := by
  intro μ ν
  refine ⟨by decide, ?_, ?_, ?_, ?_⟩
  · intro S hS
    by_contra hnot
    have hne : S ≠ {false} := fun h => hnot (h ▸ Subset.rfl)
    exact hS (by simp [μ, hne])
  · intro S hS
    by_contra hnot
    have hne : S ≠ {true} := fun h => hnot (h ▸ Subset.rfl)
    exact hS (by simp [ν, hne])
  · intro z hz
    have hgen : genPoly μ z = z false := by
      simp only [genPoly, μ]
      rw [sum_eq_single ({false} : Finset Bool)]
      · simp
      · intro S _ hne; simp [hne]
      · intro h; exact absurd (mem_univ _) h
    rw [hgen]
    intro h0
    have him := congr_arg Complex.im h0
    simp only [Complex.zero_im] at him
    linarith [hz false]
  · intro z hz
    have hgen : genPoly ν z = z true := by
      simp only [genPoly, ν]
      rw [sum_eq_single ({true} : Finset Bool)]
      · simp
      · intro S _ hne; simp [hne]
      · intro h; exact absurd (mem_univ _) h
    rw [hgen]
    intro h0
    have him := congr_arg Complex.im h0
    simp only [Complex.zero_im] at him
    linarith [hz true]

end MetricTSP
