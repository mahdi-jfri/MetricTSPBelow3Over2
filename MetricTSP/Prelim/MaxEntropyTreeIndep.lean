module

public import MetricTSP.Basic.Graph
public import MetricTSP.Basic.Measures
public import MetricTSP.Basic.SpanningTrees
public import MetricTSP.Prelim.TreeConditioning

import MetricTSP.Prelim.StronglyRayleigh
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Fact 2.8 (`fact:treeIndep`) for maximum entropy distributions

This file proves **Fact 2.8** (`fact:treeIndep`) directly for any maximum entropy spanning tree
distribution `μ` with marginals `x` (`IsMaxEntropyDist E x μ`), formalizing the paper's entropy
argument (`preliminaries.tex:249`):

* `fact_2_8_maxEntropy`: conditioned on a nonempty vertex set `S ⊆ V` inducing a tree
  (`P_μ[S is a tree] > 0`), the conditional distribution `ν = {μ | S is a tree}` equals the
  product of its projections `ν₁` onto `E(S)` and `ν₂` onto `E \ E(S)`. Moreover, `ν₁` maximizes
  entropy among spanning tree distributions of `G[S]` with its marginals, and `ν₂` maximizes
  entropy among spanning tree distributions of `G/S` with its marginals.

No cited interface is required: the proof uses only the spanning tree bijection
`isSpanningTree_and_isTreeOn_iff` and Gibbs' inequality (`Real.log_le_sub_one_of_pos`).
-/

public section

namespace MetricTSP

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

private theorem sum_powerset_union_bij {ι : Type*} [Fintype ι] [DecidableEq ι]
    {E₁ E₂ : Finset ι} (hdisj : Disjoint E₁ E₂) (f : Finset ι → Finset ι → ℝ) :
    (∑ S ∈ (E₁ ∪ E₂).powerset, f (S ∩ E₁) (S ∩ E₂)) =
      ∑ A ∈ E₁.powerset, ∑ B ∈ E₂.powerset, f A B := by
  rw [← sum_product']
  refine sum_bij (fun S _ => (S ∩ E₁, S ∩ E₂)) ?_ ?_ ?_ ?_
  · intro S _
    exact mem_product.mpr ⟨mem_powerset.mpr inter_subset_right, mem_powerset.mpr inter_subset_right⟩
  · intro S₁ hS₁ S₂ hS₂ heq
    rw [Prod.mk.injEq] at heq
    have a1 : S₁ = (S₁ ∩ E₁) ∪ (S₁ ∩ E₂) := by
      rw [← inter_union_distrib_left, inter_eq_left.mpr (mem_powerset.mp hS₁)]
    have a2 : S₂ = (S₂ ∩ E₁) ∪ (S₂ ∩ E₂) := by
      rw [← inter_union_distrib_left, inter_eq_left.mpr (mem_powerset.mp hS₂)]
    rw [a1, a2, heq.1, heq.2]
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
  · intro _ _; rfl

private theorem entropy_product {ι : Type*} [Fintype ι] [DecidableEq ι]
    {μ₁ μ₂ : Finset ι → ℝ} {E₁ E₂ : Finset ι}
    (hdisj : Disjoint E₁ E₂)
    (h1 : IsProbMeasure μ₁) (h2 : IsProbMeasure μ₂)
    (hs1 : IsSupportedOn μ₁ E₁) (hs2 : IsSupportedOn μ₂ E₂) :
    entropy (product μ₁ μ₂ E₁ E₂) = entropy μ₁ + entropy μ₂ := by
  have hsum_eq :
      (∑ S : Finset ι, product μ₁ μ₂ E₁ E₂ S * Real.log (product μ₁ μ₂ E₁ E₂ S)) =
      ∑ A ∈ E₁.powerset, ∑ B ∈ E₂.powerset, (μ₁ A * μ₂ B) * Real.log (μ₁ A * μ₂ B) := by
    have hpow :
        (∑ S : Finset ι, product μ₁ μ₂ E₁ E₂ S * Real.log (product μ₁ μ₂ E₁ E₂ S)) =
        ∑ S ∈ (E₁ ∪ E₂).powerset, (μ₁ (S ∩ E₁) * μ₂ (S ∩ E₂)) * Real.log (μ₁ (S ∩ E₁) * μ₂ (S ∩ E₂)) := by
      rw [← sum_subset (subset_univ (E₁ ∪ E₂).powerset)]
      · refine sum_congr rfl fun S hS => by simp [product, mem_powerset.mp hS]
      · intro S _ hS
        have hnot : ¬ S ⊆ E₁ ∪ E₂ := by rwa [mem_powerset] at hS
        simp [product, hnot]
    rw [hpow, sum_powerset_union_bij hdisj (fun A B => (μ₁ A * μ₂ B) * Real.log (μ₁ A * μ₂ B))]
  have h1_sum : ∑ A ∈ E₁.powerset, μ₁ A = 1 := by
    rw [← h1.2]
    refine sum_subset (subset_univ _) fun A _ hA => ?_
    by_contra hne
    exact hA (mem_powerset.mpr (hs1 A hne))
  have h2_sum : ∑ B ∈ E₂.powerset, μ₂ B = 1 := by
    rw [← h2.2]
    refine sum_subset (subset_univ _) fun B _ hB => ?_
    by_contra hne
    exact hB (mem_powerset.mpr (hs2 B hne))
  have h1_ent : ∑ A ∈ E₁.powerset, μ₁ A * Real.log (μ₁ A) = -entropy μ₁ := by
    simp only [entropy, neg_neg]
    refine sum_subset (subset_univ _) fun A _ hA => ?_
    have h0 : μ₁ A = 0 := by by_contra hne; exact hA (mem_powerset.mpr (hs1 A hne))
    simp [h0]
  have h2_ent : ∑ B ∈ E₂.powerset, μ₂ B * Real.log (μ₂ B) = -entropy μ₂ := by
    simp only [entropy, neg_neg]
    refine sum_subset (subset_univ _) fun B _ hB => ?_
    have h0 : μ₂ B = 0 := by by_contra hne; exact hB (mem_powerset.mpr (hs2 B hne))
    simp [h0]
  have hsplit :
      (∑ A ∈ E₁.powerset, ∑ B ∈ E₂.powerset, (μ₁ A * μ₂ B) * Real.log (μ₁ A * μ₂ B)) =
      (∑ A ∈ E₁.powerset, μ₁ A * Real.log (μ₁ A)) * (∑ B ∈ E₂.powerset, μ₂ B) +
      (∑ A ∈ E₁.powerset, μ₁ A) * (∑ B ∈ E₂.powerset, μ₂ B * Real.log (μ₂ B)) := by
    rw [sum_mul_sum, sum_mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun A _ => ?_
    rw [← sum_add_distrib]
    refine sum_congr rfl fun B _ => ?_
    by_cases hA : μ₁ A = 0
    · simp [hA]
    · by_cases hB : μ₂ B = 0
      · simp [hB]
      · rw [Real.log_mul hA hB]
        ring
  conv_lhs => rw [entropy]
  rw [hsum_eq, hsplit, h1_sum, h2_sum, h1_ent, h2_ent]
  ring

private theorem gibbs_product_entropy_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ν : Finset ι → ℝ} {E₁ E₂ : Finset ι}
    (hdisj : Disjoint E₁ E₂) (hν : IsProbMeasure ν) (hsupp : IsSupportedOn ν (E₁ ∪ E₂)) :
    let ν₁ := projection ν E₁
    let ν₂ := projection ν E₂
    entropy ν ≤ entropy (product ν₁ ν₂ E₁ E₂) ∧
    (entropy ν = entropy (product ν₁ ν₂ E₁ E₂) → ν = product ν₁ ν₂ E₁ E₂) := by
  classical
  intro ν₁ ν₂
  let π := product ν₁ ν₂ E₁ E₂
  have hν₁_prob : IsProbMeasure ν₁ := projection_isProbMeasure hν E₁
  have hν₂_prob : IsProbMeasure ν₂ := projection_isProbMeasure hν E₂
  have hν₁_supp : IsSupportedOn ν₁ E₁ := fun A hA => by
    by_contra hnot; exact hA (by simp [ν₁, projection, hnot])
  have hν₂_supp : IsSupportedOn ν₂ E₂ := fun B hB => by
    by_contra hnot; exact hB (by simp [ν₂, projection, hnot])
  have hπ_prob : IsProbMeasure π := by
    constructor
    · intro S
      simp only [π, product]
      split_ifs
      · exact mul_nonneg (hν₁_prob.1 _) (hν₂_prob.1 _)
      · exact le_rfl
    · have h1 : (∑ S : Finset ι, π S) = ∑ S ∈ (E₁ ∪ E₂).powerset, ν₁ (S ∩ E₁) * ν₂ (S ∩ E₂) := by
        rw [← sum_subset (subset_univ (E₁ ∪ E₂).powerset)]
        · refine sum_congr rfl fun S hS => by simp [π, product, mem_powerset.mp hS]
        · intro S _ hS
          have hnot : ¬ S ⊆ E₁ ∪ E₂ := by rwa [mem_powerset] at hS
          simp [π, product, hnot]
      rw [h1, sum_powerset_union_bij hdisj (fun A B => ν₁ A * ν₂ B), ← sum_mul_sum]
      have hs1 : ∑ A ∈ E₁.powerset, ν₁ A = 1 := by
        rw [← hν₁_prob.2]
        refine sum_subset (subset_univ _) fun A _ hA => ?_
        by_contra hne; exact hA (mem_powerset.mpr (hν₁_supp A hne))
      have hs2 : ∑ B ∈ E₂.powerset, ν₂ B = 1 := by
        rw [← hν₂_prob.2]
        refine sum_subset (subset_univ _) fun B _ hB => ?_
        by_contra hne; exact hB (mem_powerset.mpr (hν₂_supp B hne))
      rw [hs1, hs2, mul_one]
  have hν_le_proj : ∀ (F : Finset ι) (S : Finset ι), ν S ≤ projection ν F (S ∩ F) := fun F S => by
    simp only [projection, inter_subset_right, ↓reduceIte]
    have h := single_le_sum (f := fun T : Finset ι => if T ∩ F = S ∩ F then ν T else 0)
      (fun T _ => by split_ifs <;> [exact hν.1 T; exact le_rfl]) (mem_univ S)
    simpa using h
  have hπ_pos_of_ν_pos : ∀ S, 0 < ν S → 0 < π S := fun S hS => by
    have hsub : S ⊆ E₁ ∪ E₂ := hsupp S hS.ne'
    simp only [π, product, hsub, ↓reduceIte]
    exact mul_pos (lt_of_lt_of_le hS (hν_le_proj E₁ S)) (lt_of_lt_of_le hS (hν_le_proj E₂ S))
  have hcross_log : ∑ S : Finset ι, ν S * Real.log (π S) = -entropy π := by
    rw [entropy_product hdisj hν₁_prob hν₂_prob hν₁_supp hν₂_supp]
    have h1 : ∑ S : Finset ι, ν S * Real.log (π S) =
        ∑ S : Finset ι, ν S * Real.log (ν₁ (S ∩ E₁)) +
        ∑ S : Finset ι, ν S * Real.log (ν₂ (S ∩ E₂)) := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun S _ => ?_
      by_cases hS : ν S = 0
      · simp [hS]
      · have hSpos : 0 < ν S := lt_of_le_of_ne (hν.1 S) (Ne.symm hS)
        have hsub : S ⊆ E₁ ∪ E₂ := hsupp S hS
        have h1pos : 0 < ν₁ (S ∩ E₁) := lt_of_lt_of_le hSpos (hν_le_proj E₁ S)
        have h2pos : 0 < ν₂ (S ∩ E₂) := lt_of_lt_of_le hSpos (hν_le_proj E₂ S)
        simp only [π, product, hsub, ↓reduceIte]
        rw [Real.log_mul h1pos.ne' h2pos.ne']
        ring
    have hproj_log : ∀ (F : Finset ι),
        ∑ S : Finset ι, ν S * Real.log (projection ν F (S ∩ F)) = -entropy (projection ν F) := by
      intro F
      simp only [entropy, neg_neg]
      have hR : ∑ A : Finset ι, projection ν F A * Real.log (projection ν F A) =
          ∑ A : Finset ι, ∑ S : Finset ι, if S ∩ F = A then ν S * Real.log (projection ν F A) else 0 := by
        refine sum_congr rfl fun A _ => ?_
        by_cases hAF : A ⊆ F
        · have hAeq : projection ν F A = ∑ S : Finset ι, if S ∩ F = A then ν S else 0 := by
            simp only [projection, hAF, ↓reduceIte]
          conv_lhs => arg 1; rw [hAeq]
          rw [sum_mul]
          refine sum_congr rfl fun S _ => by split_ifs <;> simp
        · have hA0 : projection ν F A = 0 := by simp [projection, hAF]
          rw [hA0, zero_mul]
          symm
          refine sum_eq_zero fun S _ => ?_
          split_ifs with heq
          · exfalso; exact hAF (heq ▸ inter_subset_right)
          · rfl
      rw [hR, sum_comm]
      refine sum_congr rfl fun S _ => ?_
      rw [sum_eq_single (S ∩ F)]
      · simp
      · intro A _ hne; simp [Ne.symm hne]
      · intro h; exact absurd (mem_univ _) h
    rw [h1, hproj_log E₁, hproj_log E₂]
    ring
  have hterm_le : ∀ S : Finset ι, ν S * Real.log (π S) - ν S * Real.log (ν S) ≤ π S - ν S := by
    intro S
    by_cases hS : ν S = 0
    · simp [hS, hπ_prob.1 S]
    · have hSpos : 0 < ν S := lt_of_le_of_ne (hν.1 S) (Ne.symm hS)
      have hπpos : 0 < π S := hπ_pos_of_ν_pos S hSpos
      have hlog := Real.log_le_sub_one_of_pos (div_pos hπpos hSpos)
      rw [Real.log_div hπpos.ne' hSpos.ne'] at hlog
      have hmul := mul_le_mul_of_nonneg_left hlog hSpos.le
      have heq : ν S * (π S / ν S - 1) = π S - ν S := by field_simp [hSpos.ne']
      linarith
  have hterm_lt : ∀ S : Finset ι, ν S ≠ π S →
      ν S * Real.log (π S) - ν S * Real.log (ν S) < π S - ν S := by
    intro S hne
    by_cases hS : ν S = 0
    · have hπpos : 0 < π S := lt_of_le_of_ne (hπ_prob.1 S) (by rw [← hS]; exact hne)
      simp [hS, hπpos]
    · have hSpos : 0 < ν S := lt_of_le_of_ne (hν.1 S) (Ne.symm hS)
      have hπpos : 0 < π S := hπ_pos_of_ν_pos S hSpos
      have hdiv : π S / ν S ≠ 1 := fun h => hne ((div_eq_one_iff_eq hSpos.ne').mp h).symm
      have hlog := Real.log_lt_sub_one_of_pos (div_pos hπpos hSpos) hdiv
      rw [Real.log_div hπpos.ne' hSpos.ne'] at hlog
      have hmul := mul_lt_mul_of_pos_left hlog hSpos
      have heq : ν S * (π S / ν S - 1) = π S - ν S := by field_simp [hSpos.ne']
      linarith
  have hsum_diff :
      ∑ S : Finset ι, (ν S * Real.log (π S) - ν S * Real.log (ν S)) = entropy ν - entropy π := by
    rw [sum_sub_distrib, hcross_log]
    simp only [entropy]
    ring
  have hsum_rhs : ∑ S : Finset ι, (π S - ν S) = 0 := by
    rw [sum_sub_distrib, hπ_prob.2, hν.2, sub_self]
  constructor
  · have hle := sum_le_sum fun S (_ : S ∈ univ) => hterm_le S
    rw [hsum_diff, hsum_rhs] at hle
    linarith
  · intro heq
    by_contra hne
    have hex : ∃ S₀, ν S₀ ≠ π S₀ := by
      by_contra hall; push Not at hall; exact hne (funext hall)
    rcases hex with ⟨S₀, hS₀⟩
    have hlt := sum_lt_sum (fun S _ => hterm_le S) ⟨S₀, mem_univ S₀, hterm_lt S₀ hS₀⟩
    rw [hsum_diff, hsum_rhs] at hlt
    linarith

private theorem splice_tree_cond_entropy {E : Finset (Sym2 V)} {S : Finset V}
    {x : Sym2 V → ℝ} {μ ν' : Finset (Sym2 V) → ℝ}
    (hmax : IsMaxEntropyDist E x μ)
    (hpos : 0 < prob μ (IsTreeOn E S))
    (hν'_prob : IsProbMeasure ν')
    (hν'_tree : ∀ T, ν' T ≠ 0 → IsSpanningTree E T ∧ IsTreeOn E S T)
    (hν'_marg : ∀ e ∈ E, marginal ν' e = marginal (cond μ (IsTreeOn E S)) e) :
    entropy ν' ≤ entropy (cond μ (IsTreeOn E S)) := by
  classical
  let P := IsTreeOn E S
  let p := prob μ P
  let ν := cond μ P
  let μ' : Finset (Sym2 V) → ℝ := fun T => if P T then p * ν' T else μ T
  have hν_prob : IsProbMeasure ν := cond_isProbMeasure hmax.1.1 hpos
  have hν_eq : ∀ T, P T → μ T = p * ν T := fun T hT => by
    simp only [ν, cond, hT, ↓reduceIte]
    exact (mul_div_cancel₀ _ hpos.ne').symm
  have hμ'_tree : IsSpanningTreeDist E μ' := by
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro T
      simp only [μ']
      split_ifs
      · exact mul_nonneg hpos.le (hν'_prob.1 T)
      · exact hmax.1.1.1 T
    · have h1 : (∑ T, μ' T) = (∑ T, if P T then p * ν' T else 0) +
          (∑ T, if P T then 0 else μ T) := by
        rw [← sum_add_distrib]
        refine sum_congr rfl fun T _ => ?_
        simp only [μ']; split_ifs <;> ring
      have h2 : (∑ T, if P T then p * ν' T else 0) = p := by
        have hsum : (∑ T, if P T then ν' T else 0) = 1 := by
          rw [← hν'_prob.2]
          refine sum_congr rfl fun T _ => ?_
          by_cases hT : ν' T = 0
          · simp [hT]
          · have hPT : P T := (hν'_tree T hT).2
            simp [hPT]
        have hmul : (∑ T, if P T then p * ν' T else 0) = p * ∑ T, if P T then ν' T else 0 := by
          rw [mul_sum]
          refine sum_congr rfl fun T _ => by split_ifs <;> ring
        rw [hmul, hsum, mul_one]
      have h3 : p + (∑ T, if P T then 0 else μ T) = 1 := by
        rw [← hmax.1.1.2]
        simp only [p, prob, ← sum_add_distrib]
        refine sum_congr rfl fun T _ => by by_cases hPT : P T <;> simp [hPT]
      linarith
    · intro T hT
      simp only [μ'] at hT
      split_ifs at hT with hPT
      · have hν'T : ν' T ≠ 0 := fun h0 => hT (by simp [h0])
        exact (hν'_tree T hν'T).1
      · exact hmax.1.2 T hT
  have hμ'_marg : HasMarginals μ' E x := by
    intro e he
    have hsplit : ∀ (ξ : Finset (Sym2 V) → ℝ),
        marginal ξ e = (∑ T, if e ∈ T ∧ P T then ξ T else 0) +
          (∑ T, if e ∈ T ∧ ¬ P T then ξ T else 0) := fun ξ => by
      simp only [marginal, prob, ← sum_add_distrib]
      refine sum_congr rfl fun T _ => ?_
      by_cases h1 : e ∈ T <;> by_cases h2 : P T <;> simp [h1, h2]
    have hsame_notP : (∑ T, if e ∈ T ∧ ¬ P T then μ' T else 0) =
        ∑ T, if e ∈ T ∧ ¬ P T then μ T else 0 := by
      refine sum_congr rfl fun T _ => ?_
      by_cases h1 : e ∈ T <;> by_cases h2 : P T <;> simp [μ', h1, h2]
    have hsame_P : (∑ T, if e ∈ T ∧ P T then μ' T else 0) =
        ∑ T, if e ∈ T ∧ P T then μ T else 0 := by
      have hL : (∑ T, if e ∈ T ∧ P T then μ' T else 0) = p * marginal ν' e := by
        simp only [marginal, prob, mul_sum]
        refine sum_congr rfl fun T _ => ?_
        by_cases h1 : e ∈ T
        · by_cases h2 : P T
          · simp [μ', h1, h2]
          · have h0 : ν' T = 0 := by by_contra hne; exact h2 (hν'_tree T hne).2
            simp [h1, h2, h0]
        · simp [h1]
      have hR : (∑ T, if e ∈ T ∧ P T then μ T else 0) = p * marginal ν e := by
        simp only [marginal, prob, ν, cond, mul_sum]
        refine sum_congr rfl fun T _ => ?_
        by_cases h1 : e ∈ T <;> by_cases h2 : P T
        · simp only [h1, h2, and_self, ↓reduceIte]
          exact (mul_div_cancel₀ _ hpos.ne').symm
        · simp [h1, h2]
        · simp [h1, h2]
        · simp [h1, h2]
      rw [hL, hR, hν'_marg e he]
    rw [hsplit μ', hsame_P, hsame_notP, ← hsplit μ, hmax.2.1 e he]
  have hent_le : entropy μ' ≤ entropy μ := hmax.2.2 μ' hμ'_tree hμ'_marg
  have hent_split : ∀ (ξ : Finset (Sym2 V) → ℝ),
      IsProbMeasure ξ → (∀ T, ξ T ≠ 0 → P T) →
      (∑ T, if P T then (p * ξ T) * Real.log (p * ξ T) else 0) =
        p * Real.log p - p * entropy ξ := by
    intro ξ hξ_prob hξ_P
    have h1 : (∑ T, if P T then (p * ξ T) * Real.log (p * ξ T) else 0) =
        ∑ T, (p * ξ T) * Real.log (p * ξ T) := by
      refine sum_congr rfl fun T _ => ?_
      by_cases hT : ξ T = 0
      · simp [hT]
      · simp [hξ_P T hT]
    rw [h1]
    have h2 : ∑ T, (p * ξ T) * Real.log (p * ξ T) =
        (p * Real.log p) * (∑ T, ξ T) + p * (∑ T, ξ T * Real.log (ξ T)) := by
      rw [mul_sum, mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun T _ => ?_
      by_cases hT : ξ T = 0
      · simp [hT]
      · rw [Real.log_mul hpos.ne' hT]
        ring
    rw [h2, hξ_prob.2, mul_one]
    simp only [entropy]
    ring
  have hν_P : ∀ T, ν T ≠ 0 → P T := fun T hT => by
    by_contra hnot; exact hT (by simp [ν, cond, hnot])
  have hμ'_ent : entropy μ' = -(p * Real.log p - p * entropy ν') -
      ∑ T, if P T then 0 else μ T * Real.log (μ T) := by
    conv_lhs => rw [entropy]
    have h := hent_split ν' hν'_prob (fun T hT => (hν'_tree T hT).2)
    have hsum : (∑ T, μ' T * Real.log (μ' T)) =
        (∑ T, if P T then (p * ν' T) * Real.log (p * ν' T) else 0) +
        (∑ T, if P T then 0 else μ T * Real.log (μ T)) := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun T _ => by simp only [μ']; split_ifs <;> ring
    rw [hsum, h]
    ring
  have hμ_ent : entropy μ = -(p * Real.log p - p * entropy ν) -
      ∑ T, if P T then 0 else μ T * Real.log (μ T) := by
    conv_lhs => rw [entropy]
    have h := hent_split ν hν_prob hν_P
    have hsum : (∑ T, μ T * Real.log (μ T)) =
        (∑ T, if P T then (p * ν T) * Real.log (p * ν T) else 0) +
        (∑ T, if P T then 0 else μ T * Real.log (μ T)) := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun T _ => ?_
      split_ifs with hPT
      · rw [hν_eq T hPT]; ring
      · ring
    rw [hsum, h]
    ring
  rw [hμ'_ent, hμ_ent] at hent_le
  nlinarith

/-- **Fact 2.8 for maximum entropy distributions** (`fact:treeIndep`, `preliminaries.tex:242-257`):
For any maximum entropy spanning tree distribution `μ` with marginals `x` on a loopless graph
`(V, E)` and any nonempty `S ⊆ V` with `P_μ[S is a tree] > 0`, let `ν = {μ | S is a tree}`,
`ν₁ = projection ν E(S)`, and `ν₂ = projection ν (E \ E(S))`. Then:
1. `ν = product ν₁ ν₂ E(S) (E \ E(S))` (the trees inside `S` and in `G/S` are independent),
2. `ν₁` maximizes entropy among spanning tree distributions of `G[S]` with its marginals, and
3. `ν₂` maximizes entropy among spanning tree distributions of `G/S` with its marginals. -/
theorem fact_2_8_maxEntropy {E : Finset (Sym2 V)} {S : Finset V}
    {x : Sym2 V → ℝ} {μ : Finset (Sym2 V) → ℝ}
    (hE : ∀ e ∈ E, ¬ e.IsDiag) (hS : S.Nonempty)
    (hmax : IsMaxEntropyDist E x μ)
    (hpos : 0 < prob μ (IsTreeOn E S)) :
    let ν := cond μ (IsTreeOn E S)
    let ν₁ := projection ν (edgesIn E S)
    let ν₂ := projection ν (E \ edgesIn E S)
    ν = product ν₁ ν₂ (edgesIn E S) (E \ edgesIn E S) ∧
    IsMaxEntropyDistOn E S (marginal ν) ν₁ ∧
    IsMaxEntropyDistContracted E S (marginal ν) ν₂ := by
  classical
  intro ν ν₁ ν₂
  let E₁ := edgesIn E S
  let E₂ := E \ edgesIn E S
  have hdisjE : Disjoint E₁ E₂ := disjoint_sdiff
  have hunionE : E₁ ∪ E₂ = E := union_sdiff_of_subset (edgesIn_subset E S)
  have hν_prob : IsProbMeasure ν := cond_isProbMeasure hmax.1.1 hpos
  have hν_tree : ∀ T, ν T ≠ 0 → IsSpanningTree E T ∧ IsTreeOn E S T := by
    intro T hT
    have hPT : IsTreeOn E S T := by by_contra h; exact hT (by simp [ν, cond, h])
    have hμT : μ T ≠ 0 := by intro h; exact hT (by simp [ν, cond, h])
    exact ⟨hmax.1.2 T hμT, hPT⟩
  have hν_supp : IsSupportedOn ν (E₁ ∪ E₂) := fun T hT => by
    rw [hunionE]; exact (hν_tree T hT).1.1
  have hν₁_prob : IsProbMeasure ν₁ := projection_isProbMeasure hν_prob E₁
  have hν₂_prob : IsProbMeasure ν₂ := projection_isProbMeasure hν_prob E₂
  have hν₁_supp : IsSupportedOn ν₁ E₁ := fun A hA => by
    by_contra h; exact hA (by simp [ν₁, E₁, projection, h])
  have hν₂_supp : IsSupportedOn ν₂ E₂ := fun B hB => by
    by_contra h; exact hB (by simp [ν₂, E₂, projection, h])
  have hν₁_tree : IsSpanningTreeOnDist E S ν₁ := by
    refine ⟨hν₁_prob, fun T₁ hT₁ => ?_⟩
    have hsub : T₁ ⊆ E₁ := hν₁_supp T₁ hT₁
    have hex : ∃ T, T ∩ E₁ = T₁ ∧ ν T ≠ 0 := by
      by_contra hall; push Not at hall
      apply hT₁
      simp only [ν₁, E₁, projection, hsub, ↓reduceIte]
      refine sum_eq_zero fun T _ => ?_
      split_ifs with heq
      · exact hall T heq
      · rfl
    rcases hex with ⟨T, rfl, hνT⟩
    have ⟨hTsp, hTon⟩ := hν_tree T hνT
    have hs : T = (T ∩ E₁) ∪ (T ∩ E₂) := by
      rw [← inter_union_distrib_left, hunionE, inter_eq_left.mpr hTsp.1]
    rw [hs] at hTsp hTon
    exact ((isSpanningTree_and_isTreeOn_iff hE hS inter_subset_right inter_subset_right).mp
      ⟨hTsp, hTon⟩).1
  have hν₂_tree : IsContractedSpanningTreeDist E S ν₂ := by
    refine ⟨hν₂_prob, fun T₂ hT₂ => ?_⟩
    have hsub : T₂ ⊆ E₂ := hν₂_supp T₂ hT₂
    have hex : ∃ T, T ∩ E₂ = T₂ ∧ ν T ≠ 0 := by
      by_contra hall; push Not at hall
      apply hT₂
      simp only [ν₂, E₂, projection, hsub, ↓reduceIte]
      refine sum_eq_zero fun T _ => ?_
      split_ifs with heq
      · exact hall T heq
      · rfl
    rcases hex with ⟨T, rfl, hνT⟩
    have ⟨hTsp, hTon⟩ := hν_tree T hνT
    have hs : T = (T ∩ E₁) ∪ (T ∩ E₂) := by
      rw [← inter_union_distrib_left, hunionE, inter_eq_left.mpr hTsp.1]
    rw [hs] at hTsp hTon
    exact ((isSpanningTree_and_isTreeOn_iff hE hS inter_subset_right inter_subset_right).mp
      ⟨hTsp, hTon⟩).2
  have hprod_props : ∀ (μ₁ μ₂ : Finset (Sym2 V) → ℝ),
      IsSpanningTreeOnDist E S μ₁ → IsContractedSpanningTreeDist E S μ₂ →
      IsProbMeasure (product μ₁ μ₂ E₁ E₂) ∧
      (∀ T, product μ₁ μ₂ E₁ E₂ T ≠ 0 → IsSpanningTree E T ∧ IsTreeOn E S T) ∧
      (∀ e ∈ E₁, marginal (product μ₁ μ₂ E₁ E₂) e = marginal μ₁ e) ∧
      (∀ e ∈ E₂, marginal (product μ₁ μ₂ E₁ E₂) e = marginal μ₂ e) := by
    intro μ₁ μ₂ h1 h2
    have hs1 : IsSupportedOn μ₁ E₁ := fun A hA => (h1.2 A hA).1
    have hs2 : IsSupportedOn μ₂ E₂ := fun B hB => (h2.2 B hB).1
    have hsum1 : ∑ A ∈ E₁.powerset, μ₁ A = 1 := by
      rw [← h1.1.2]
      refine sum_subset (subset_univ _) fun A _ hA => ?_
      by_contra hne; exact hA (mem_powerset.mpr (hs1 A hne))
    have hsum2 : ∑ B ∈ E₂.powerset, μ₂ B = 1 := by
      rw [← h2.1.2]
      refine sum_subset (subset_univ _) fun B _ hB => ?_
      by_contra hne; exact hB (mem_powerset.mpr (hs2 B hne))
    refine ⟨?_, ?_, ?_, ?_⟩
    · constructor
      · intro T; simp only [product]; split_ifs; exact mul_nonneg (h1.1.1 _) (h2.1.1 _); exact le_rfl
      · have htot : (∑ T, product μ₁ μ₂ E₁ E₂ T) =
            ∑ T ∈ (E₁ ∪ E₂).powerset, μ₁ (T ∩ E₁) * μ₂ (T ∩ E₂) := by
          rw [← sum_subset (subset_univ (E₁ ∪ E₂).powerset)]
          · refine sum_congr rfl fun T hT => by simp [product, mem_powerset.mp hT]
          · intro T _ hT
            have hnot : ¬ T ⊆ E₁ ∪ E₂ := by rwa [mem_powerset] at hT
            simp [product, hnot]
        rw [htot, sum_powerset_union_bij hdisjE (fun A B => μ₁ A * μ₂ B), ← sum_mul_sum,
          hsum1, hsum2, mul_one]
    · intro T hT
      simp only [product] at hT
      split_ifs at hT with hsub
      · have h1T : μ₁ (T ∩ E₁) ≠ 0 := left_ne_zero_of_mul hT
        have h2T : μ₂ (T ∩ E₂) ≠ 0 := right_ne_zero_of_mul hT
        have hs : T = (T ∩ E₁) ∪ (T ∩ E₂) := by
          rw [← inter_union_distrib_left, inter_eq_left.mpr hsub]
        rw [hs]
        exact (isSpanningTree_and_isTreeOn_iff hE hS inter_subset_right inter_subset_right).mpr
          ⟨h1.2 _ h1T, h2.2 _ h2T⟩
      · exact absurd rfl hT
    · intro e he
      have hL : marginal (product μ₁ μ₂ E₁ E₂) e =
          ∑ T ∈ (E₁ ∪ E₂).powerset, (if e ∈ T ∩ E₁ then μ₁ (T ∩ E₁) else 0) * μ₂ (T ∩ E₂) := by
        simp only [marginal, prob]
        rw [← sum_subset (subset_univ (E₁ ∪ E₂).powerset)]
        · refine sum_congr rfl fun T hT => ?_
          simp only [product, mem_powerset.mp hT, ↓reduceIte, mem_inter, he, and_true]
          by_cases heT : e ∈ T <;> simp [heT]
        · intro T _ hT
          have hnot : ¬ T ⊆ E₁ ∪ E₂ := by rwa [mem_powerset] at hT
          simp [product, hnot]
      rw [hL, sum_powerset_union_bij hdisjE (fun A B => (if e ∈ A then μ₁ A else 0) * μ₂ B),
        ← sum_mul_sum, hsum2, mul_one]
      simp only [marginal, prob]
      refine (sum_subset (subset_univ E₁.powerset) fun A _ hA => ?_).trans
        (sum_congr rfl fun A _ => by by_cases h : e ∈ A <;> simp [h])
      have h0 : μ₁ A = 0 := by by_contra hne; exact hA (mem_powerset.mpr (hs1 A hne))
      simp [h0]
    · intro e he
      have hL : marginal (product μ₁ μ₂ E₁ E₂) e =
          ∑ T ∈ (E₁ ∪ E₂).powerset, μ₁ (T ∩ E₁) * (if e ∈ T ∩ E₂ then μ₂ (T ∩ E₂) else 0) := by
        simp only [marginal, prob]
        rw [← sum_subset (subset_univ (E₁ ∪ E₂).powerset)]
        · refine sum_congr rfl fun T hT => ?_
          simp only [product, mem_powerset.mp hT, ↓reduceIte, mem_inter, he, and_true]
          by_cases heT : e ∈ T <;> simp [heT]
        · intro T _ hT
          have hnot : ¬ T ⊆ E₁ ∪ E₂ := by rwa [mem_powerset] at hT
          simp [product, hnot]
      rw [hL, sum_powerset_union_bij hdisjE (fun A B => μ₁ A * if e ∈ B then μ₂ B else 0),
        ← sum_mul_sum, hsum1, one_mul]
      simp only [marginal, prob]
      refine (sum_subset (subset_univ E₂.powerset) fun B _ hB => ?_).trans
        (sum_congr rfl fun B _ => by by_cases h : e ∈ B <;> simp [h])
      have h0 : μ₂ B = 0 := by by_contra hne; exact hB (mem_powerset.mpr (hs2 B hne))
      simp [h0]
  have hmarg_ν₁ : HasMarginals ν₁ E₁ (marginal ν) := fun e he => by
    have he' : e ∈ edgesIn E S := he
    dsimp only [ν₁]
    rw [marginal, marginal, prob_projection]
    simp only [prob]
    refine sum_congr rfl fun T _ => by by_cases h : e ∈ T <;> simp [h, he']
  have hmarg_ν₂ : HasMarginals ν₂ E₂ (marginal ν) := fun e he => by
    have he' : e ∈ E \ edgesIn E S := he
    dsimp only [ν₂]
    rw [marginal, marginal, prob_projection]
    simp only [prob]
    refine sum_congr rfl fun T _ => by by_cases h : e ∈ T <;> simp [h, he']
  have ⟨hgibbs_le, hgibbs_eq⟩ := gibbs_product_entropy_le hdisjE hν_prob hν_supp
  obtain ⟨hπ_prob, hπ_tree, hπ_m1, hπ_m2⟩ := hprod_props ν₁ ν₂ hν₁_tree hν₂_tree
  have hπ_marg : ∀ e ∈ E, marginal (product ν₁ ν₂ E₁ E₂) e = marginal ν e := by
    intro e he
    rw [← hunionE, mem_union] at he
    rcases he with he1 | he2
    · rw [hπ_m1 e he1, hmarg_ν₁ e he1]
    · rw [hπ_m2 e he2, hmarg_ν₂ e he2]
  have hπ_ent_le : entropy (product ν₁ ν₂ E₁ E₂) ≤ entropy ν :=
    splice_tree_cond_entropy hmax hpos hπ_prob hπ_tree hπ_marg
  have hν_eq_prod : ν = product ν₁ ν₂ E₁ E₂ := hgibbs_eq (le_antisymm hgibbs_le hπ_ent_le)
  refine ⟨hν_eq_prod, ⟨hν₁_tree, hmarg_ν₁, ?_⟩, ⟨hν₂_tree, hmarg_ν₂, ?_⟩⟩
  · intro μ₁ hμ₁_tree hμ₁_marg
    obtain ⟨hp_prob, hp_tree, hp_m1, hp_m2⟩ := hprod_props μ₁ ν₂ hμ₁_tree hν₂_tree
    have hp_marg : ∀ e ∈ E, marginal (product μ₁ ν₂ E₁ E₂) e = marginal ν e := by
      intro e he
      rw [← hunionE, mem_union] at he
      rcases he with he1 | he2
      · rw [hp_m1 e he1, hμ₁_marg e he1]
      · rw [hp_m2 e he2, hmarg_ν₂ e he2]
    have hle : entropy (product μ₁ ν₂ E₁ E₂) ≤ entropy ν :=
      splice_tree_cond_entropy hmax hpos hp_prob hp_tree hp_marg
    have hμ₁_supp : IsSupportedOn μ₁ E₁ := fun A hA => (hμ₁_tree.2 A hA).1
    rw [entropy_product hdisjE hμ₁_tree.1 hν₂_prob hμ₁_supp hν₂_supp,
      hν_eq_prod, entropy_product hdisjE hν₁_prob hν₂_prob hν₁_supp hν₂_supp] at hle
    linarith
  · intro μ₂ hμ₂_tree hμ₂_marg
    obtain ⟨hp_prob, hp_tree, hp_m1, hp_m2⟩ := hprod_props ν₁ μ₂ hν₁_tree hμ₂_tree
    have hp_marg : ∀ e ∈ E, marginal (product ν₁ μ₂ E₁ E₂) e = marginal ν e := by
      intro e he
      rw [← hunionE, mem_union] at he
      rcases he with he1 | he2
      · rw [hp_m1 e he1, hmarg_ν₁ e he1]
      · rw [hp_m2 e he2, hμ₂_marg e he2]
    have hle : entropy (product ν₁ μ₂ E₁ E₂) ≤ entropy ν :=
      splice_tree_cond_entropy hmax hpos hp_prob hp_tree hp_marg
    have hμ₂_supp : IsSupportedOn μ₂ E₂ := fun B hB => (hμ₂_tree.2 B hB).1
    rw [entropy_product hdisjE hν₁_prob hμ₂_tree.1 hν₁_supp hμ₂_supp,
      hν_eq_prod, entropy_product hdisjE hν₁_prob hν₂_prob hν₁_supp hν₂_supp] at hle
    linarith

end MetricTSP
