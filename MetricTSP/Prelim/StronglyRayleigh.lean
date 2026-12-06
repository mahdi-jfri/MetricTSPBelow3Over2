module

public import MetricTSP.Basic.Measures
public import MetricTSP.Basic.SpanningTrees
public import MetricTSP.Cited.StronglyRayleigh

import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Set.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Strongly Rayleigh consequences (Section 2.4): Fact 2.11 derivation and Fact 2.12

This file proves helper lemmas for measures on `2^ι`, derives Fact 2.11 (`fact:updown`) from the
core `[BBL09]` interfaces (`fact_2_11_of_interfaces`), and proves **Fact 2.12** (`fact:e1`,
including equation (4) `fact:e0`) directly from Fact 2.11 and homogeneity:

* `fact_2_12_zero` (equation (4), `fact:e0`): for a homogeneous SR distribution `μ`, disjoint
  sets `A, B`, and `P_μ[A_T = 0] > 0`, `E_μ[B_T | A_T = 0] ≤ E_μ[B_T] + E_μ[A_T]`.
* `fact_2_12_tree` (Fact 2.12, second item): for an SR spanning tree distribution `μ` on a
  loopless graph `(V, E)`, nonempty `S ⊆ V` with `P_μ[S is a tree] > 0`, `q = |S| - 1 - E_μ[E(S)_T]`,
  `A ⊆ E(S)`, and `B` disjoint from `E(S)`:
  `E_μ[B_T] - q ≤ E_μ[B_T | S is a tree] ≤ E_μ[B_T]` and
  `E_μ[A_T] ≤ E_μ[A_T | S is a tree] ≤ E_μ[A_T] + q`.
-/

public section

namespace MetricTSP

open Finset

/-! ### Basic measure helpers -/

/-- `projection μ F` is a probability measure whenever `μ` is. -/
theorem projection_isProbMeasure {ι : Type*} [Fintype ι] [DecidableEq ι]
    {μ : Finset ι → ℝ} (hμ : IsProbMeasure μ) (F : Finset ι) :
    IsProbMeasure (projection μ F) := by
  classical
  constructor
  · intro A
    simp only [projection]
    split_ifs
    · exact sum_nonneg fun S _ => by split_ifs <;> [exact hμ.1 S; exact le_rfl]
    · exact le_rfl
  · simp only [projection]
    have h1 :
        (∑ A : Finset ι, if A ⊆ F then ∑ S : Finset ι, if S ∩ F = A then μ S else 0 else 0) =
        ∑ A : Finset ι, ∑ S : Finset ι, if S ∩ F = A then μ S else 0 := by
      refine sum_congr rfl fun A _ => ?_
      split_ifs with hAF
      · rfl
      · symm
        refine sum_eq_zero fun S _ => ?_
        split_ifs with heq
        · exfalso; exact hAF (heq ▸ inter_subset_right)
        · rfl
    rw [h1, sum_comm]
    have h2 : ∀ S : Finset ι, (∑ A : Finset ι, if S ∩ F = A then μ S else 0) = μ S := fun S => by
      simp
    simp_rw [h2]
    exact hμ.2

/-- `prob (projection μ F) P = prob μ (fun S => P (S ∩ F))`. -/
theorem prob_projection {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ : Finset ι → ℝ) (F : Finset ι) (P : Finset ι → Prop) :
    prob (projection μ F) P = prob μ (fun S => P (S ∩ F)) := by
  classical
  simp only [prob, projection]
  have h1 :
      (∑ A : Finset ι,
        if P A then if A ⊆ F then ∑ S : Finset ι, if S ∩ F = A then μ S else 0 else 0 else 0) =
      ∑ A : Finset ι, ∑ S : Finset ι, if P A ∧ S ∩ F = A then μ S else 0 := by
    refine sum_congr rfl fun A _ => ?_
    by_cases hPA : P A
    · by_cases hAF : A ⊆ F
      · simp [hPA, hAF]
      · simp only [hPA, hAF, ↓reduceIte, true_and]
        symm
        refine sum_eq_zero fun S _ => ?_
        split_ifs with heq
        · exfalso; exact hAF (heq ▸ inter_subset_right)
        · rfl
    · simp [hPA]
  rw [h1, sum_comm]
  refine sum_congr rfl fun S _ => ?_
  by_cases hP : P (S ∩ F)
  · simp only [hP, ↓reduceIte]
    rw [sum_eq_single (S ∩ F)]
    · simp [hP]
    · intro A _ hne
      simp [Ne.symm hne]
    · intro h; exact absurd (mem_univ _) h
  · simp only [hP, ↓reduceIte]
    refine sum_eq_zero fun A _ => ?_
    split_ifs with h
    · exfalso; exact hP (h.2 ▸ h.1)
    · rfl

/-- `cond μ P` is a probability measure whenever `μ` is and `prob μ P > 0`. -/
theorem cond_isProbMeasure {ι : Type*} [Fintype ι] [DecidableEq ι]
    {μ : Finset ι → ℝ} {P : Finset ι → Prop}
    (hμ : IsProbMeasure μ) (hP : 0 < prob μ P) :
    IsProbMeasure (cond μ P) := by
  classical
  constructor
  · intro S
    simp only [cond]
    split_ifs
    · exact div_nonneg (hμ.1 S) hP.le
    · exact le_rfl
  · simp only [cond]
    have h1 : (∑ S : Finset ι, if P S then μ S / prob μ P else 0) =
        (∑ S : Finset ι, if P S then μ S else 0) / prob μ P := by
      rw [sum_div]
      refine sum_congr rfl fun S _ => ?_
      split_ifs <;> simp
    rw [h1]
    exact div_self hP.ne'

/-- Expectation of `A_T = |A ∩ T|` equals the sum of marginals over `A`. -/
theorem expect_card_inter {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ : Finset ι → ℝ) (A : Finset ι) :
    expect μ (fun T => ((A ∩ T).card : ℝ)) = ∑ e ∈ A, marginal μ e := by
  classical
  simp only [expect, marginal, prob]
  have hcard : ∀ T : Finset ι, ((A ∩ T).card : ℝ) = ∑ e ∈ A, if e ∈ T then (1 : ℝ) else 0 := by
    intro T
    have hfilt : A ∩ T = A.filter (· ∈ T) := by ext e; simp
    rw [hfilt, ← Finset.sum_boole]
  simp_rw [hcard, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun e _ => sum_congr rfl fun T _ => ?_
  split_ifs <;> ring

/-- Expectation of `|T|` equals the sum of all marginals. -/
theorem expect_card {ι : Type*} [Fintype ι] [DecidableEq ι] (μ : Finset ι → ℝ) :
    expect μ (fun T => (T.card : ℝ)) = ∑ e : ι, marginal μ e := by
  have h := expect_card_inter μ univ
  simpa using h

/-- Conditioning on two predicates that agree on the support of `μ` gives the same measure. -/
theorem cond_congr_support {ι : Type*} [Fintype ι] [DecidableEq ι]
    {μ : Finset ι → ℝ} {P Q : Finset ι → Prop}
    (h : ∀ S, μ S ≠ 0 → (P S ↔ Q S)) :
    cond μ P = cond μ Q := by
  classical
  have hprob : prob μ P = prob μ Q := by
    simp only [prob]
    refine sum_congr rfl fun S _ => ?_
    by_cases hμS : μ S = 0
    · simp [hμS]
    · simp [h S hμS]
  ext S
  simp only [cond, hprob]
  by_cases hμS : μ S = 0
  · simp [hμS]
  · simp [h S hμS]

/-- If `μ` is a `d`-homogeneous probability measure, then every set in its support has cardinality
`d`. -/
theorem isHomogeneous_support_card {ι : Type*} [Fintype ι] [DecidableEq ι]
    {μ : Finset ι → ℝ} {d : ℕ} (hprob : IsProbMeasure μ) (hhom : IsHomogeneous μ d) :
    ∀ S, μ S ≠ 0 → S.card = d := by
  classical
  -- Evaluate `genPoly μ (fun _ => t)` for all real `t`: it equals `t^d`.
  have heval : ∀ t : ℝ, ∑ k ∈ range (Fintype.card ι + 1), rankSeq μ k * t ^ k = t ^ d := by
    intro t
    have h1 := hhom t (fun _ => (1 : ℂ))
    simp only [mul_one, genPoly, prod_const, one_pow] at h1
    have hsum1 : (∑ S : Finset ι, (μ S : ℂ)) = 1 := by
      rw [← Complex.ofReal_sum, hprob.2, Complex.ofReal_one]
    rw [hsum1, mul_one] at h1
    have hre := congr_arg Complex.re h1
    have hL : (∑ S : Finset ι, (μ S : ℂ) * (t : ℂ) ^ S.card).re =
        ∑ S : Finset ι, μ S * t ^ S.card := by
      rw [Complex.re_sum]
      refine sum_congr rfl fun S _ => ?_
      rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
    have hR : ((t : ℂ) ^ d).re = t ^ d := by
      rw [← Complex.ofReal_pow, Complex.ofReal_re]
    rw [hL, hR] at hre
    rw [← hre]
    simp only [rankSeq, prob, sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun S _ => ?_
    rw [sum_eq_single S.card]
    · simp
    · intro k _ hne; simp [Ne.symm hne]
    · intro hmem
      exfalso
      exact hmem (mem_range.mpr (Nat.lt_succ_of_le (card_le_univ S)))
  -- Compare polynomials over `ℝ`.
  let P : Polynomial ℝ := ∑ k ∈ range (Fintype.card ι + 1), Polynomial.C (rankSeq μ k) * Polynomial.X ^ k
  have hPeq : P = Polynomial.X ^ d := by
    apply Polynomial.funext
    intro t
    have hevP : Polynomial.eval t P =
        ∑ k ∈ range (Fintype.card ι + 1), rankSeq μ k * t ^ k := by
      change Polynomial.evalRingHom t P = _
      simp only [P, map_sum, map_mul, map_pow, Polynomial.coe_evalRingHom,
        Polynomial.eval_C, Polynomial.eval_X]
    rw [hevP, Polynomial.eval_pow, Polynomial.eval_X]
    exact heval t
  intro S hS
  have hSpos : 0 < μ S := lt_of_le_of_ne (hprob.1 S) (Ne.symm hS)
  have hrank_pos : 0 < rankSeq μ S.card := by
    simp only [rankSeq, prob]
    have hle : (if S.card = S.card then μ S else 0) ≤
        ∑ T : Finset ι, @ite ℝ (T.card = S.card) (Classical.propDecidable _) (μ T) 0 := by
      have h := single_le_sum (f := fun T : Finset ι => @ite ℝ (T.card = S.card) (Classical.propDecidable _) (μ T) 0)
        (fun T _ => by by_cases hc : T.card = S.card <;> simp [hc, hprob.1 T]) (mem_univ S)
      simpa using h
    simp only [↓reduceIte] at hle
    exact lt_of_lt_of_le hSpos hle
  have hcoeff := congr_arg (fun Q : Polynomial ℝ => Q.coeff S.card) hPeq
  have hcoeffL : P.coeff S.card = rankSeq μ S.card := by
    change (Polynomial.lcoeff ℝ S.card) P = _
    simp only [P, map_sum, Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    rw [sum_eq_single S.card]
    · simp
    · intro k _ hne; simp [hne.symm]
    · intro hmem
      exfalso
      exact hmem (mem_range.mpr (Nat.lt_succ_of_le (card_le_univ S)))
  rw [hcoeffL, Polynomial.coeff_X_pow] at hcoeff
  by_contra hne
  have h0 : (if S.card = d then (1 : ℝ) else 0) = 0 := by simp [hne]
  linarith

/-- In a loopless graph `(V, E)`, any spanning tree `T` has at most `|S| - 1` edges inside any
nonempty vertex set `S`. -/
theorem isSpanningTree_edgesIn_card_le {V : Type*} [Fintype V] [DecidableEq V]
    {E T : Finset (Sym2 V)} {S : Finset V}
    (hE : ∀ e ∈ E, ¬ e.IsDiag) (hT : IsSpanningTree E T) (hS : S.Nonempty) :
    (edgesIn E S ∩ T).card ≤ S.card - 1 := by
  classical
  let G : SimpleGraph V := SimpleGraph.fromEdgeSet (T : Set (Sym2 V))
  let H : SimpleGraph S := G.induce (S : Set V)
  have hH_acyc : H.IsAcyclic := by
    intro v c hc
    have hmap := hc.map (f := (SimpleGraph.Embedding.induce (G := G) (S : Set V)).toHom)
      (SimpleGraph.Embedding.induce (G := G) (S : Set V)).injective
    exact hT.2.isAcyclic _ hmap
  have : Nonempty S := ⟨⟨hS.choose, hS.choose_spec⟩⟩
  have hle := hH_acyc.ncard_edgeSet_add_one_le_card
  rw [Nat.card_eq_fintype_card, Fintype.card_coe] at hle
  -- Biject `H.edgeFinset` with `edgesIn E S ∩ T`.
  have hcard_eq : H.edgeFinset.card = (edgesIn E S ∩ T).card := by
    refine Finset.card_bij (fun e _ => Sym2.map Subtype.val e) ?_ ?_ ?_
    · intro e he
      rw [SimpleGraph.mem_edgeFinset] at he
      induction e using Sym2.ind with
      | _ a b =>
        change s(a.1, b.1) ∈ edgesIn E S ∩ T
        rw [mem_inter, mem_edgesIn]
        have hadj : G.Adj a.1 b.1 := he
        simp only [G, SimpleGraph.fromEdgeSet_adj, mem_coe] at hadj
        exact ⟨⟨hT.1 hadj.1, a.2, b.2⟩, hadj.1⟩
    · intro e₁ _ e₂ _ heq
      exact Sym2.map.injective Subtype.val_injective heq
    · intro e he
      rw [mem_inter] at he
      induction e using Sym2.ind with
      | _ u v =>
        rcases mem_edgesIn.mp he.1 with ⟨heE, hu, hv⟩
        refine ⟨s(⟨u, hu⟩, ⟨v, hv⟩), ?_, by simp⟩
        rw [SimpleGraph.mem_edgeFinset]
        have hne : u ≠ v := by
          intro h; exact hE s(u, v) heE (by simp [h])
        exact ⟨he.2, hne⟩
  have hncard : H.edgeSet.ncard = H.edgeFinset.card := by
    rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]
  rw [hncard, hcard_eq] at hle
  omega

/-! ### Stochastic dominance helpers and derivation of Fact 2.11 -/

/-- `StochDominated` is transitive. -/
theorem stochDominated_trans {ι : Type*} [Fintype ι] [DecidableEq ι]
    {μ ν ξ : Finset ι → ℝ} (h1 : StochDominated μ ν) (h2 : StochDominated ν ξ) :
    StochDominated μ ξ := by
  rcases h1 with ⟨ρ₁, hρ₁_nn, hρ₁_A, hρ₁_B, hρ₁_sub⟩
  rcases h2 with ⟨ρ₂, hρ₂_nn, hρ₂_A, hρ₂_B, hρ₂_sub⟩
  let ρ : Finset ι → Finset ι → ℝ := fun A C =>
    ∑ B, if ν B = 0 then 0 else ρ₁ A B * ρ₂ B C / ν B
  refine ⟨ρ, ?_, ?_, ?_, ?_⟩
  · intro A C
    refine sum_nonneg fun B _ => ?_
    split_ifs with hνB
    · exact le_rfl
    · have hν_nn : 0 ≤ ν B := by
        rw [← hρ₁_B B]
        exact sum_nonneg fun A' _ => hρ₁_nn A' B
      exact div_nonneg (mul_nonneg (hρ₁_nn A B) (hρ₂_nn B C)) hν_nn
  · intro A
    simp only [ρ]
    rw [sum_comm]
    have hinner : ∀ B,
        (∑ C, if ν B = 0 then 0 else ρ₁ A B * ρ₂ B C / ν B) = ρ₁ A B := by
      intro B
      by_cases hνB : ν B = 0
      · simp only [hνB, ↓reduceIte, sum_const_zero]
        have hle : ρ₁ A B ≤ 0 := by
          calc ρ₁ A B ≤ ∑ A', ρ₁ A' B :=
                single_le_sum (fun A' _ => hρ₁_nn A' B) (mem_univ A)
            _ = ν B := hρ₁_B B
            _ = 0 := hνB
        linarith [hρ₁_nn A B]
      · simp only [hνB, ↓reduceIte]
        rw [← sum_div, ← mul_sum, hρ₂_A B, mul_div_cancel_right₀ _ hνB]
    simp_rw [hinner]
    exact hρ₁_A A
  · intro C
    simp only [ρ]
    rw [sum_comm]
    have hinner : ∀ B,
        (∑ A, if ν B = 0 then 0 else ρ₁ A B * ρ₂ B C / ν B) = ρ₂ B C := by
      intro B
      by_cases hνB : ν B = 0
      · simp only [hνB, ↓reduceIte, sum_const_zero]
        have hle : ρ₂ B C ≤ 0 := by
          calc ρ₂ B C ≤ ∑ C', ρ₂ B C' :=
                single_le_sum (fun C' _ => hρ₂_nn B C') (mem_univ C)
            _ = ν B := hρ₂_A B
            _ = 0 := hνB
        linarith [hρ₂_nn B C]
      · simp only [hνB, ↓reduceIte]
        rw [← sum_div, ← sum_mul, hρ₁_B B, mul_div_cancel_left₀ _ hνB]
    simp_rw [hinner]
    exact hρ₂_B C
  · intro A C hpos
    simp only [ρ] at hpos
    have hex : ∃ B ∈ univ, 0 < (if ν B = 0 then 0 else ρ₁ A B * ρ₂ B C / ν B) := by
      by_contra hall
      push Not at hall
      have hle : (∑ B, if ν B = 0 then 0 else ρ₁ A B * ρ₂ B C / ν B) ≤ 0 :=
        sum_nonpos hall
      linarith
    rcases hex with ⟨B, _, hB⟩
    split_ifs at hB with hνB
    · linarith
    · have hν_pos : 0 < ν B := by
        have hnn : 0 ≤ ν B := by
          rw [← hρ₁_B B]
          exact sum_nonneg fun A' _ => hρ₁_nn A' B
        exact lt_of_le_of_ne hnn (Ne.symm hνB)
      have hprod : 0 < ρ₁ A B * ρ₂ B C := (div_pos_iff_of_pos_right hν_pos).mp hB
      have h1_pos : 0 < ρ₁ A B := by
        by_contra hle
        push Not at hle
        have h0 : ρ₁ A B = 0 := le_antisymm hle (hρ₁_nn A B)
        simp [h0] at hprod
      have h2_pos : 0 < ρ₂ B C := by
        by_contra hle
        push Not at hle
        have h0 : ρ₂ B C = 0 := le_antisymm hle (hρ₂_nn B C)
        simp [h0] at hprod
      exact subset_trans (hρ₁_sub A B h1_pos) (hρ₂_sub B C h2_pos)

/-- If `μ ⪯ ν`, then `marginal μ e ≤ marginal ν e` for every `e`. -/
theorem marginal_le_of_stochDominated {ι : Type*} [Fintype ι] [DecidableEq ι]
    {μ ν : Finset ι → ℝ} (hdom : StochDominated μ ν) (e : ι) :
    marginal μ e ≤ marginal ν e := by
  rcases hdom with ⟨ρ, hnn, hmargA, hmargB, hsub⟩
  have hL : marginal μ e = ∑ A, ∑ B, if e ∈ A then ρ A B else 0 := by
    simp only [marginal, prob]
    refine sum_congr rfl fun A _ => ?_
    by_cases heA : e ∈ A <;> simp [heA, hmargA A]
  have hR : marginal ν e = ∑ A, ∑ B, if e ∈ B then ρ A B else 0 := by
    simp only [marginal, prob]
    rw [sum_comm]
    refine sum_congr rfl fun B _ => ?_
    by_cases heB : e ∈ B <;> simp [heB, hmargB B]
  rw [hL, hR]
  refine sum_le_sum fun A _ => sum_le_sum fun B _ => ?_
  by_cases heA : e ∈ A
  · by_cases heB : e ∈ B
    · simp [heA, heB]
    · simp only [heA, heB, ↓reduceIte]
      by_contra hpos
      push Not at hpos
      exact heB (hsub A B hpos heA)
  · simp only [heA, ↓reduceIte]
    split_ifs
    · exact hnn A B
    · exact le_rfl

private theorem prob_filter_card {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ν : Finset ι → ℝ) (Q : Finset ι → Prop) (R : ℕ → Prop) [DecidablePred R] :
    prob ν (fun A => Q A ∧ R A.card) =
      ∑ j ∈ (range (Fintype.card ι + 1)).filter R, prob ν (fun A => Q A ∧ A.card = j) := by
  classical
  simp only [prob]
  rw [sum_comm]
  refine sum_congr rfl fun A _ => ?_
  by_cases hA : Q A ∧ R A.card
  · simp only [hA]
    rw [sum_eq_single A.card]
    · simp
    · intro j _ hne; simp [Ne.symm hne]
    · intro hmem
      exfalso
      exact hmem (mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (card_le_univ A)), hA.2⟩)
  · simp only [hA, ↓reduceIte]
    symm
    refine sum_eq_zero fun j hj => ?_
    have hRj := (mem_filter.mp hj).2
    split_ifs with hc
    · exfalso; exact hA ⟨hc.1, hc.2 ▸ hRj⟩
    · rfl

private theorem prob_inter_card_le_of_cross {ι : Type*} [Fintype ι] [DecidableEq ι]
    {μ : Finset ι → ℝ} {F : Finset ι} {e : ι} (heF : e ∈ F)
    (hcross : ∀ i j, i ≤ j →
      prob (projection μ F) (fun A => e ∈ A ∧ A.card = i) * rankSeq (projection μ F) j ≤
      prob (projection μ F) (fun A => e ∈ A ∧ A.card = j) * rankSeq (projection μ F) i)
    (R₁ R₂ : ℕ → Prop) [DecidablePred R₁] [DecidablePred R₂]
    (hord : ∀ i j, R₁ i → R₂ j → i ≤ j) :
    prob μ (fun T => e ∈ T ∧ R₁ (F ∩ T).card) * prob μ (fun T => R₂ (F ∩ T).card) ≤
    prob μ (fun T => e ∈ T ∧ R₂ (F ∩ T).card) * prob μ (fun T => R₁ (F ∩ T).card) := by
  let ν := projection μ F
  let N := Fintype.card ι + 1
  have hsum_p : ∀ (R : ℕ → Prop) [DecidablePred R],
      prob μ (fun T => R (F ∩ T).card) = ∑ j ∈ (range N).filter R, rankSeq ν j := fun R _ => by
    have h1 : prob μ (fun T => R (F ∩ T).card) = prob ν (fun A => True ∧ R A.card) := by
      rw [prob_projection]
      refine sum_congr rfl fun T _ => ?_
      dsimp only
      simp only [inter_comm F T, true_and]
    rw [h1, prob_filter_card]
    refine sum_congr rfl fun j _ => ?_
    simp [rankSeq]
  have hsum_q : ∀ (R : ℕ → Prop) [DecidablePred R],
      prob μ (fun T => e ∈ T ∧ R (F ∩ T).card) =
        ∑ j ∈ (range N).filter R, prob ν (fun A => e ∈ A ∧ A.card = j) := fun R _ => by
    have h1 : prob μ (fun T => e ∈ T ∧ R (F ∩ T).card) =
        prob ν (fun A => e ∈ A ∧ R A.card) := by
      rw [prob_projection]
      refine sum_congr rfl fun T _ => ?_
      dsimp only
      have hiff : (e ∈ T ∧ R (F ∩ T).card) ↔ (e ∈ T ∩ F ∧ R (T ∩ F).card) := by
        rw [inter_comm F T, mem_inter]
        exact ⟨fun ⟨h1, h2⟩ => ⟨⟨h1, heF⟩, h2⟩, fun ⟨⟨h1, _⟩, h2⟩ => ⟨h1, h2⟩⟩
      simp [hiff]
    rw [h1, prob_filter_card]
  rw [hsum_q R₁, hsum_p R₂, hsum_q R₂, hsum_p R₁, sum_mul_sum, sum_mul_sum, sum_comm]
  refine sum_le_sum fun j hj => sum_le_sum fun i hi => ?_
  exact hcross i j (hord i j (mem_filter.mp hi).2 (mem_filter.mp hj).2)

/-- Fact 2.11 (`fact:updown`) follows from negative association, Theorem 2.10, projection closure,
and no internal zeros of the rank sequence. -/
theorem fact_2_11_of_interfaces
    (hNA : SRNegativelyAssociated)
    (hSD : Theorem_2_10_Statement)
    (hProj : SRClosedProjection)
    (hLC : SRRankSeqLogConcave) :
    Fact_2_11_Statement := by
  classical
  intro ι _ _ μ F e k hprob hSR
  have hNAμ : IsNegativelyAssociated μ := hNA ι μ hprob hSR
  have hcond_marg : ∀ (P : Finset ι → Prop),
      marginal (cond μ P) e = prob μ (fun T => e ∈ T ∧ P T) / prob μ P := fun P => by
    simp only [marginal, prob, cond, sum_div]
    refine sum_congr rfl fun T _ => ?_
    by_cases he : e ∈ T <;> by_cases hP : P T <;> simp [he, hP]
  have hcross_of_mem : e ∈ F → ∀ i j, i ≤ j →
      prob (projection μ F) (fun A => e ∈ A ∧ A.card = i) * rankSeq (projection μ F) j ≤
      prob (projection μ F) (fun A => e ∈ A ∧ A.card = j) * rankSeq (projection μ F) i := by
    intro _ i j hij
    let ν := projection μ F
    have hν_prob : IsProbMeasure ν := projection_isProbMeasure hprob F
    have hν_SR : IsStronglyRayleigh ν := hProj ι μ F hprob hSR
    have hν_niz : HasNoInternalZeros (rankSeq ν) (Fintype.card ι) := (hLC ι ν hν_prob hν_SR).2
    let p : ℕ → ℝ := fun r => rankSeq ν r
    let q : ℕ → ℝ := fun r => prob ν (fun A => e ∈ A ∧ A.card = r)
    have hp_nn : ∀ r, 0 ≤ p r := fun r =>
      sum_nonneg fun A _ => by split_ifs <;> [exact hν_prob.1 A; exact le_rfl]
    have hq_zero : ∀ r, p r = 0 → q r = 0 := fun r hr => by
      have hle : q r ≤ p r := by
        simp only [q, p, rankSeq, prob]
        refine sum_le_sum fun A _ => ?_
        by_cases heA : e ∈ A <;> by_cases hc : A.card = r <;> simp [heA, hc, hν_prob.1 A]
      have hnn : 0 ≤ q r :=
        sum_nonneg fun A _ => by split_ifs <;> [exact hν_prob.1 A; exact le_rfl]
      linarith
    have htr_den : ∀ r (S : Finset ι), truncation ν r S = if S.card = r then ν S / p r else 0 := fun r S => by
      have hden : (∑ T : Finset ι, if T.card = r then ν T else 0) = p r := by
        simp only [p, rankSeq, prob]
        refine sum_congr rfl fun T _ => by by_cases h : T.card = r <;> simp [h]
      simp only [truncation]
      by_cases h : S.card = r
      · simp only [h, ↓reduceIte]
        rw [hden]
      · simp [h]
    have hq_eq : ∀ r, 0 < p r → q r = p r * marginal (truncation ν r) e := fun r hr => by
      simp only [q, marginal, prob, htr_den, mul_sum]
      refine sum_congr rfl fun A _ => ?_
      by_cases heA : e ∈ A <;> by_cases hc : A.card = r
      · simp only [heA, hc, and_self, ↓reduceIte]
        rw [mul_div_cancel₀ _ hr.ne']
      · simp [heA, hc]
      · simp [heA, hc]
      · simp [heA, hc]
    by_cases hpi : p i = 0
    · change q i * p j ≤ q j * p i
      rw [hq_zero i hpi, hpi]; simp
    · by_cases hpj : p j = 0
      · change q i * p j ≤ q j * p i
        rw [hq_zero j hpj, hpj]; simp
      · have hpi' : 0 < p i := lt_of_le_of_ne (hp_nn i) (Ne.symm hpi)
        have hpj' : 0 < p j := lt_of_le_of_ne (hp_nn j) (Ne.symm hpj)
        have hjm : j ≤ Fintype.card ι := by
          by_contra hgt
          push Not at hgt
          have h0 : p j = 0 := by
            simp only [p, rankSeq, prob]
            refine sum_eq_zero fun A _ => ?_
            split_ifs with hc
            · exfalso; have := card_le_univ A; omega
            · rfl
          linarith
        have hdom : ∀ d, i + d ≤ j → StochDominated (truncation ν i) (truncation ν (i + d)) := by
          intro d
          induction d with
          | zero =>
            intro _
            refine ⟨fun A B => if A = B then truncation ν i A else 0, ?_, ?_, ?_, ?_⟩
            · intro A B
              dsimp only
              split_ifs
              · rw [htr_den i A]
                split_ifs
                · exact div_nonneg (hν_prob.1 A) hpi'.le
                · exact le_rfl
              · exact le_rfl
            · intro A; simp
            · intro B; simp
            · intro A B h
              dsimp only at h
              split_ifs at h with heq
              · rw [heq]
              · linarith
          | succ d ih =>
            intro hd
            have h1 := ih (by omega)
            have hpd : 0 < p (i + d) :=
              lt_of_le_of_ne (hp_nn _)
                (Ne.symm (hν_niz i (i + d) j (by omega) (by omega) hjm hpi'.ne' hpj'.ne'))
            have hpd1 : 0 < p (i + d + 1) :=
              lt_of_le_of_ne (hp_nn _)
                (Ne.symm (hν_niz i (i + d + 1) j (by omega) (by omega) hjm hpi'.ne' hpj'.ne'))
            exact stochDominated_trans h1 (hSD ι ν (i + d) hν_prob hν_SR hpd hpd1)
        have hdom' := hdom (j - i) (by omega)
        rw [Nat.add_sub_cancel' hij] at hdom'
        have hm := marginal_le_of_stochDominated hdom' e
        change q i * p j ≤ q j * p i
        rw [hq_eq i hpi', hq_eq j hpj']
        have hpos_prod : 0 < p i * p j := mul_pos hpi' hpj'
        nlinarith
  have hsplit_of_compl : ∀ (R₁ R₂ : ℕ → Prop), (∀ n, R₁ n ↔ ¬ R₂ n) →
      (marginal μ e = prob μ (fun T => e ∈ T ∧ R₁ (F ∩ T).card) +
        prob μ (fun T => e ∈ T ∧ R₂ (F ∩ T).card)) ∧
      (prob μ (fun T => R₁ (F ∩ T).card) + prob μ (fun T => R₂ (F ∩ T).card) = 1) := by
    intro R₁ R₂ hpart
    constructor
    · simp only [marginal, prob, ← sum_add_distrib]
      refine sum_congr rfl fun T _ => ?_
      by_cases heT : e ∈ T <;> by_cases h2 : R₂ (F ∩ T).card
      · have h1 : ¬ R₁ (F ∩ T).card := by rw [hpart]; exact not_not.mpr h2
        simp [heT, h1, h2]
      · have h1 : R₁ (F ∩ T).card := (hpart _).mpr h2
        simp [heT, h1, h2]
      · simp [heT]
      · simp [heT]
    · rw [← hprob.2]
      simp only [prob, ← sum_add_distrib]
      refine sum_congr rfl fun T _ => ?_
      by_cases h2 : R₂ (F ∩ T).card
      · have h1 : ¬ R₁ (F ∩ T).card := by rw [hpart]; exact not_not.mpr h2
        simp [h1, h2]
      · have h1 : R₁ (F ∩ T).card := (hpart _).mpr h2
        simp [h1, h2]
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Part 1a: e ∉ F, F_T ≥ k
    intro heF hpos
    rw [hcond_marg, div_le_iff₀ hpos]
    let f : Finset ι → ℝ := fun T => if e ∈ T then 1 else 0
    let g : Finset ι → ℝ := fun T => if k ≤ (F ∩ T).card then 1 else 0
    have hle := hNAμ f g {e} F (disjoint_singleton_left.mpr heF)
      (fun A B hAB => by
        have hiff : e ∈ A ↔ e ∈ B := by
          have h1 : e ∈ A ∩ {e} ↔ e ∈ B ∩ {e} := by rw [hAB]
          simpa using h1
        simp [f, hiff])
      (fun A B hAB => by
        have h1 : F ∩ A = F ∩ B := by rw [inter_comm F A, inter_comm F B, hAB]
        simp [g, h1])
      (fun A B hAB => by
        simp only [f]; split_ifs with hA hB hB <;> [exact le_rfl; exact absurd (hAB hA) hB; exact zero_le_one; exact le_rfl])
      (fun A B hAB => by
        simp only [g]
        have hcard : (F ∩ A).card ≤ (F ∩ B).card := card_le_card (inter_subset_inter_left hAB)
        split_ifs with hA hB hB <;> [exact le_rfl; omega; exact zero_le_one; exact le_rfl])
    have hfg : expect μ (fun T => f T * g T) = prob μ (fun T => e ∈ T ∧ k ≤ (F ∩ T).card) := by
      simp only [expect, prob, f, g]
      refine sum_congr rfl fun T _ => ?_
      by_cases h1 : e ∈ T <;> by_cases h2 : k ≤ (F ∩ T).card <;> simp [h1, h2]
    have hfE : expect μ f = marginal μ e := by
      simp only [expect, marginal, prob, f]
      refine sum_congr rfl fun T _ => ?_
      by_cases h1 : e ∈ T <;> simp [h1]
    have hgE : expect μ g = prob μ (fun T => k ≤ (F ∩ T).card) := by
      simp only [expect, prob, g]
      refine sum_congr rfl fun T _ => ?_
      by_cases h2 : k ≤ (F ∩ T).card <;> simp [h2]
    rw [hfg, hfE, hgE] at hle
    exact hle
  · -- Part 1b: e ∉ F, F_T ≤ k
    intro heF hpos
    rw [hcond_marg, le_div_iff₀ hpos]
    let f : Finset ι → ℝ := fun T => if e ∈ T then 1 else 0
    let g : Finset ι → ℝ := fun T => if (F ∩ T).card ≤ k then -1 else 0
    have hle := hNAμ f g {e} F (disjoint_singleton_left.mpr heF)
      (fun A B hAB => by
        have hiff : e ∈ A ↔ e ∈ B := by
          have h1 : e ∈ A ∩ {e} ↔ e ∈ B ∩ {e} := by rw [hAB]
          simpa using h1
        simp [f, hiff])
      (fun A B hAB => by
        have h1 : F ∩ A = F ∩ B := by rw [inter_comm F A, inter_comm F B, hAB]
        simp [g, h1])
      (fun A B hAB => by
        simp only [f]; split_ifs with hA hB hB <;> [exact le_rfl; exact absurd (hAB hA) hB; exact zero_le_one; exact le_rfl])
      (fun A B hAB => by
        simp only [g]
        have hcard : (F ∩ A).card ≤ (F ∩ B).card := card_le_card (inter_subset_inter_left hAB)
        split_ifs with hA hB hB <;> [exact le_rfl; linarith; omega; exact le_rfl])
    have hfg : expect μ (fun T => f T * g T) = -prob μ (fun T => e ∈ T ∧ (F ∩ T).card ≤ k) := by
      simp only [expect, prob, f, g, ← sum_neg_distrib]
      refine sum_congr rfl fun T _ => ?_
      by_cases h1 : e ∈ T <;> by_cases h2 : (F ∩ T).card ≤ k <;> simp [h1, h2]
    have hfE : expect μ f = marginal μ e := by
      simp only [expect, marginal, prob, f]
      refine sum_congr rfl fun T _ => ?_
      by_cases h1 : e ∈ T <;> simp [h1]
    have hgE : expect μ g = -prob μ (fun T => (F ∩ T).card ≤ k) := by
      simp only [expect, prob, g, ← sum_neg_distrib]
      refine sum_congr rfl fun T _ => ?_
      by_cases h2 : (F ∩ T).card ≤ k <;> simp [h2]
    rw [hfg, hfE, hgE] at hle
    linarith
  · -- Part 2a: e ∈ F, F_T ≥ k
    intro heF hpos
    rw [hcond_marg, le_div_iff₀ hpos]
    have hbilin := prob_inter_card_le_of_cross heF (hcross_of_mem heF)
      (fun n => n < k) (fun n => k ≤ n) (fun _ _ hi hj => by omega)
    obtain ⟨hmarg, hpr⟩ := hsplit_of_compl (fun n => n < k) (fun n => k ≤ n) (fun _ => by omega)
    have hstep :
        (prob μ (fun T => e ∈ T ∧ (F ∩ T).card < k) + prob μ (fun T => e ∈ T ∧ k ≤ (F ∩ T).card)) *
          prob μ (fun T => k ≤ (F ∩ T).card) ≤
        prob μ (fun T => e ∈ T ∧ k ≤ (F ∩ T).card) *
          (prob μ (fun T => (F ∩ T).card < k) + prob μ (fun T => k ≤ (F ∩ T).card)) := by
      linarith
    rw [← hmarg, hpr, mul_one] at hstep
    exact hstep
  · -- Part 2b: e ∈ F, F_T ≤ k
    intro heF hpos
    rw [hcond_marg, div_le_iff₀ hpos]
    have hbilin := prob_inter_card_le_of_cross heF (hcross_of_mem heF)
      (fun n => n ≤ k) (fun n => k < n) (fun _ _ hi hj => by omega)
    obtain ⟨hmarg, hpr⟩ := hsplit_of_compl (fun n => n ≤ k) (fun n => k < n) (fun _ => by omega)
    have hstep :
        prob μ (fun T => e ∈ T ∧ (F ∩ T).card ≤ k) *
          (prob μ (fun T => (F ∩ T).card ≤ k) + prob μ (fun T => k < (F ∩ T).card)) ≤
        (prob μ (fun T => e ∈ T ∧ (F ∩ T).card ≤ k) + prob μ (fun T => e ∈ T ∧ k < (F ∩ T).card)) *
          prob μ (fun T => (F ∩ T).card ≤ k) := by
      linarith
    rw [hpr, mul_one, ← hmarg] at hstep
    exact hstep

/-! ### Fact 2.12 (`fact:e1`) -/

/-- Fact 2.12 (`fact:e1`), first item (equation (4), `fact:e0`):
For a `d`-homogeneous SR distribution `μ`, disjoint sets `A` and `B`, and `P_μ[A_T = 0] > 0`,
`E_μ[B_T] ≤ E_μ[B_T | A_T = 0] ≤ E_μ[B_T] + E_μ[A_T]`. -/
theorem fact_2_12_zero (hUpDown : Fact_2_11_Statement)
    {ι : Type} [Fintype ι] [DecidableEq ι]
    {μ : Finset ι → ℝ} {d : ℕ} {A B : Finset ι}
    (hprob : IsProbMeasure μ) (hSR : IsStronglyRayleigh μ) (hhom : IsHomogeneous μ d)
    (hdisj : Disjoint A B) (hpos : 0 < prob μ (fun T => (A ∩ T).card = 0)) :
    expect μ (fun T => ((B ∩ T).card : ℝ)) ≤
      expect (cond μ fun T => (A ∩ T).card = 0) (fun T => ((B ∩ T).card : ℝ)) ∧
    expect (cond μ fun T => (A ∩ T).card = 0) (fun T => ((B ∩ T).card : ℝ)) ≤
      expect μ (fun T => ((B ∩ T).card : ℝ)) + expect μ (fun T => ((A ∩ T).card : ℝ)) := by
  classical
  have hcard : ∀ S, μ S ≠ 0 → S.card = d := isHomogeneous_support_card hprob hhom
  let ν := cond μ (fun T => (A ∩ T).card = 0)
  have hν_eq : ν = cond μ (fun T => (A ∩ T).card ≤ 0) :=
    cond_congr_support fun S _ => by simp
  have hpos_le : 0 < prob μ (fun T => (A ∩ T).card ≤ 0) := by
    convert hpos using 2
    ext S; simp
  have hν_prob : IsProbMeasure ν := cond_isProbMeasure hprob hpos
  -- Every `e ∉ A` has its marginal nondecreasing under `A_T = 0`.
  have hincr : ∀ e, e ∉ A → marginal μ e ≤ marginal ν e := by
    intro e heA
    rw [hν_eq]
    exact (hUpDown ι μ A e 0 hprob hSR).2.1 heA hpos_le
  -- `E_ν[A_T] = 0`.
  have hνA : expect ν (fun T => ((A ∩ T).card : ℝ)) = 0 := by
    simp only [expect, ν, cond]
    refine sum_eq_zero fun T _ => ?_
    split_ifs with h0
    · simp [h0]
    · simp
  -- By homogeneity, `E_ν[|T|] = d = E_μ[|T|]`.
  have hEμ_card : expect μ (fun T => (T.card : ℝ)) = d := by
    simp only [expect]
    have h1 : (∑ T : Finset ι, μ T * (T.card : ℝ)) = ∑ T : Finset ι, μ T * (d : ℝ) := by
      refine sum_congr rfl fun T _ => ?_
      by_cases hT : μ T = 0
      · simp [hT]
      · rw [hcard T hT]
    rw [h1, ← sum_mul, hprob.2, one_mul]
  have hEν_card : expect ν (fun T => (T.card : ℝ)) = d := by
    simp only [expect]
    have h1 : (∑ T : Finset ι, ν T * (T.card : ℝ)) = ∑ T : Finset ι, ν T * (d : ℝ) := by
      refine sum_congr rfl fun T _ => ?_
      by_cases hT : ν T = 0
      · simp [hT]
      · have hμT : μ T ≠ 0 := by
          intro h0; apply hT; simp [ν, cond, h0]
        rw [hcard T hμT]
    rw [h1, ← sum_mul, hν_prob.2, one_mul]
  rw [expect_card_inter, expect_card_inter, expect_card_inter]
  constructor
  · exact sum_le_sum fun e heB => hincr e (disjoint_right.mp hdisj heB)
  · have hBsub : B ⊆ Aᶜ := fun e he => mem_compl.mpr (disjoint_right.mp hdisj he)
    have hdiff_le : ∑ e ∈ B, (marginal ν e - marginal μ e) ≤
        ∑ e ∈ Aᶜ, (marginal ν e - marginal μ e) :=
      sum_le_sum_of_subset_of_nonneg hBsub fun e he _ =>
        sub_nonneg.mpr (hincr e (mem_compl.mp he))
    have htot_μ : (∑ e ∈ A, marginal μ e) + ∑ e ∈ Aᶜ, marginal μ e = d := by
      rw [sum_add_sum_compl, ← expect_card, hEμ_card]
    have htot_ν : (∑ e ∈ A, marginal ν e) + ∑ e ∈ Aᶜ, marginal ν e = d := by
      rw [sum_add_sum_compl, ← expect_card, hEν_card]
    rw [expect_card_inter] at hνA
    rw [sum_sub_distrib, sum_sub_distrib] at hdiff_le
    linarith

/-- Fact 2.12 (`fact:e1`), second item:
For an SR spanning tree distribution `μ` on a loopless graph `(V, E)`, nonempty `S ⊆ V` with
`P_μ[S is a tree] > 0`, `q = |S| - 1 - E_μ[E(S)_T]`, `A ⊆ E(S)`, and `B` disjoint from `E(S)`:
* `E_μ[B_T] - q ≤ E_μ[B_T | S is a tree] ≤ E_μ[B_T]`
* `E_μ[A_T] ≤ E_μ[A_T | S is a tree] ≤ E_μ[A_T] + q`. -/
theorem fact_2_12_tree (hUpDown : Fact_2_11_Statement)
    {V : Type} [Fintype V] [DecidableEq V]
    {E : Finset (Sym2 V)} {μ : Finset (Sym2 V) → ℝ} {S : Finset V}
    {A B : Finset (Sym2 V)}
    (hE : ∀ e ∈ E, ¬ e.IsDiag)
    (htree : IsSpanningTreeDist E μ) (hSR : IsStronglyRayleigh μ)
    (hS : S.Nonempty) (hpos : 0 < prob μ (IsTreeOn E S))
    (hA : A ⊆ edgesIn E S) (hB : Disjoint B (edgesIn E S)) :
    let q := (S.card - 1 : ℝ) - expect μ (fun T => ((edgesIn E S ∩ T).card : ℝ))
    (expect μ (fun T => ((B ∩ T).card : ℝ)) - q ≤
        expect (cond μ (IsTreeOn E S)) (fun T => ((B ∩ T).card : ℝ)) ∧
      expect (cond μ (IsTreeOn E S)) (fun T => ((B ∩ T).card : ℝ)) ≤
        expect μ (fun T => ((B ∩ T).card : ℝ))) ∧
    (expect μ (fun T => ((A ∩ T).card : ℝ)) ≤
        expect (cond μ (IsTreeOn E S)) (fun T => ((A ∩ T).card : ℝ)) ∧
      expect (cond μ (IsTreeOn E S)) (fun T => ((A ∩ T).card : ℝ)) ≤
        expect μ (fun T => ((A ∩ T).card : ℝ)) + q) := by
  classical
  intro q
  let F := edgesIn E S
  let ν := cond μ (IsTreeOn E S)
  have hprob : IsProbMeasure μ := htree.1
  have hν_prob : IsProbMeasure ν := cond_isProbMeasure hprob hpos
  have hhom : IsHomogeneous μ (Fintype.card V - 1) := isSpanningTreeDist_isHomogeneous hE htree
  have hcard : ∀ T, μ T ≠ 0 → T.card = Fintype.card V - 1 :=
    isHomogeneous_support_card hprob hhom
  -- On the support of `μ`, `IsTreeOn E S T ↔ S.card - 1 ≤ (F ∩ T).card`.
  have hiff_ge : ∀ T, μ T ≠ 0 → (IsTreeOn E S T ↔ S.card - 1 ≤ (F ∩ T).card) := by
    intro T hT
    have hle := isSpanningTree_edgesIn_card_le hE (htree.2 T hT) hS
    simp only [IsTreeOn, F]
    omega
  have hν_eq : ν = cond μ (fun T => S.card - 1 ≤ (F ∩ T).card) :=
    cond_congr_support hiff_ge
  have hpos_ge : 0 < prob μ (fun T => S.card - 1 ≤ (F ∩ T).card) := by
    have hpeq : prob μ (IsTreeOn E S) = prob μ (fun T => S.card - 1 ≤ (F ∩ T).card) := by
      simp only [prob]
      refine sum_congr rfl fun T _ => ?_
      by_cases hμT : μ T = 0
      · simp [hμT]
      · simp [hiff_ge T hμT]
    rwa [← hpeq]
  -- Marginal monotonicity from Fact 2.11.
  have hdecr_out : ∀ e, e ∉ F → marginal ν e ≤ marginal μ e := by
    intro e heF
    rw [hν_eq]
    exact (hUpDown (Sym2 V) μ F e (S.card - 1) hprob hSR).1 heF hpos_ge
  have hincr_in : ∀ e, e ∈ F → marginal μ e ≤ marginal ν e := by
    intro e heF
    rw [hν_eq]
    exact (hUpDown (Sym2 V) μ F e (S.card - 1) hprob hSR).2.2.1 heF hpos_ge
  -- `E_ν[F_T] = |S| - 1`.
  have hSpos : 1 ≤ S.card := card_pos.mpr hS
  have hEνF : expect ν (fun T => ((F ∩ T).card : ℝ)) = (S.card - 1 : ℝ) := by
    simp only [expect]
    have h1 : (∑ T : Finset (Sym2 V), ν T * ((F ∩ T).card : ℝ)) =
        ∑ T : Finset (Sym2 V), ν T * ((S.card - 1 : ℕ) : ℝ) := by
      refine sum_congr rfl fun T _ => ?_
      by_cases hT : ν T = 0
      · simp [hT]
      · have htreeT : IsTreeOn E S T := by
          by_contra hnot; apply hT; simp [ν, cond, hnot]
        simp only [IsTreeOn] at htreeT
        rw [show F ∩ T = edgesIn E S ∩ T from rfl, htreeT]
    rw [h1, ← sum_mul, hν_prob.2, one_mul, Nat.cast_sub hSpos, Nat.cast_one]
  -- Homogeneity: `E_μ[|T|] = |V| - 1 = E_ν[|T|]`.
  have hEμ_card : expect μ (fun T => (T.card : ℝ)) = (Fintype.card V - 1 : ℕ) := by
    simp only [expect]
    have h1 : (∑ T : Finset (Sym2 V), μ T * (T.card : ℝ)) =
        ∑ T : Finset (Sym2 V), μ T * ((Fintype.card V - 1 : ℕ) : ℝ) := by
      refine sum_congr rfl fun T _ => ?_
      by_cases hT : μ T = 0
      · simp [hT]
      · rw [hcard T hT]
    rw [h1, ← sum_mul, hprob.2, one_mul]
  have hEν_card : expect ν (fun T => (T.card : ℝ)) = (Fintype.card V - 1 : ℕ) := by
    simp only [expect]
    have h1 : (∑ T : Finset (Sym2 V), ν T * (T.card : ℝ)) =
        ∑ T : Finset (Sym2 V), ν T * ((Fintype.card V - 1 : ℕ) : ℝ) := by
      refine sum_congr rfl fun T _ => ?_
      by_cases hT : ν T = 0
      · simp [hT]
      · have hμT : μ T ≠ 0 := by
          intro h0; apply hT; simp [ν, cond, h0]
        rw [hcard T hμT]
    rw [h1, ← sum_mul, hν_prob.2, one_mul]
  have hsum_F_diff : (∑ e ∈ F, marginal ν e) - ∑ e ∈ F, marginal μ e = q := by
    rw [← expect_card_inter ν F, ← expect_card_inter μ F, hEνF]
  have htot_μ : (∑ e ∈ F, marginal μ e) + ∑ e ∈ Fᶜ, marginal μ e = (Fintype.card V - 1 : ℕ) := by
    rw [sum_add_sum_compl, ← expect_card, hEμ_card]
  have htot_ν : (∑ e ∈ F, marginal ν e) + ∑ e ∈ Fᶜ, marginal ν e = (Fintype.card V - 1 : ℕ) := by
    rw [sum_add_sum_compl, ← expect_card, hEν_card]
  rw [expect_card_inter, expect_card_inter, expect_card_inter, expect_card_inter]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · have hBsub : B ⊆ Fᶜ := fun e he => mem_compl.mpr (disjoint_left.mp hB he)
    have hdiff : ∑ e ∈ B, (marginal μ e - marginal ν e) ≤
        ∑ e ∈ Fᶜ, (marginal μ e - marginal ν e) :=
      sum_le_sum_of_subset_of_nonneg hBsub fun e he _ =>
        sub_nonneg.mpr (hdecr_out e (mem_compl.mp he))
    rw [sum_sub_distrib, sum_sub_distrib] at hdiff
    linarith
  · exact sum_le_sum fun e heB => hdecr_out e (disjoint_left.mp hB heB)
  · exact sum_le_sum fun e heA => hincr_in e (hA heA)
  · have hdiff : ∑ e ∈ A, (marginal ν e - marginal μ e) ≤
        ∑ e ∈ F, (marginal ν e - marginal μ e) :=
      sum_le_sum_of_subset_of_nonneg hA fun e he _ => sub_nonneg.mpr (hincr_in e he)
    rw [sum_sub_distrib, sum_sub_distrib] at hdiff
    linarith

/-- Combined statement of **Fact 2.12** (`fact:e1`, `preliminaries.tex:314-332`). -/
theorem fact_2_12 (hUpDown : Fact_2_11_Statement)
    {V : Type} [Fintype V] [DecidableEq V]
    {E : Finset (Sym2 V)} {μ : Finset (Sym2 V) → ℝ}
    (hE : ∀ e ∈ E, ¬ e.IsDiag)
    (htree : IsSpanningTreeDist E μ) (hSR : IsStronglyRayleigh μ) :
    (∀ A B : Finset (Sym2 V), Disjoint A B → 0 < prob μ (fun T => (A ∩ T).card = 0) →
      expect (cond μ fun T => (A ∩ T).card = 0) (fun T => ((B ∩ T).card : ℝ)) ≤
        expect μ (fun T => ((B ∩ T).card : ℝ)) + expect μ (fun T => ((A ∩ T).card : ℝ))) ∧
    (∀ (S : Finset V) (A B : Finset (Sym2 V)), S.Nonempty → 0 < prob μ (IsTreeOn E S) →
      A ⊆ edgesIn E S → Disjoint B (edgesIn E S) →
      let q := (S.card - 1 : ℝ) - expect μ (fun T => ((edgesIn E S ∩ T).card : ℝ))
      (expect μ (fun T => ((B ∩ T).card : ℝ)) - q ≤
          expect (cond μ (IsTreeOn E S)) (fun T => ((B ∩ T).card : ℝ)) ∧
        expect (cond μ (IsTreeOn E S)) (fun T => ((B ∩ T).card : ℝ)) ≤
          expect μ (fun T => ((B ∩ T).card : ℝ))) ∧
      (expect μ (fun T => ((A ∩ T).card : ℝ)) ≤
          expect (cond μ (IsTreeOn E S)) (fun T => ((A ∩ T).card : ℝ)) ∧
        expect (cond μ (IsTreeOn E S)) (fun T => ((A ∩ T).card : ℝ)) ≤
          expect μ (fun T => ((A ∩ T).card : ℝ)) + q)) :=
  ⟨fun _ _ hdisj hpos =>
      (fact_2_12_zero hUpDown htree.1 hSR (isSpanningTreeDist_isHomogeneous hE htree) hdisj hpos).2,
    fun _ _ _ hS hpos hA hB => fact_2_12_tree hUpDown hE htree hSR hS hpos hA hB⟩

end MetricTSP
