module

public import MetricTSP.Cited.StronglyRayleigh

import MetricTSP.Cited.Proofs.BridgeSR
import MetricTSP.Cited.Proofs.Hurwitz
import MetricTSP.Cited.Proofs.RankSeq
import MetricTSP.Cited.Proofs.StronglyRayleigh

/-!
# Proof of Fact 2.11 (`Fact_2_11_Statement`)

Proves `fact_2_11 : Fact_2_11_Statement` (Fact 2.11, `fact:updown`, `[BBL09, Theorems 4.8, 4.19]`):
* For `e ∉ F`, conditioning on `|F ∩ T| ≥ k` lowers the marginal of `e` and conditioning on
  `|F ∩ T| ≤ k` raises it, by negative association (`srNegativelyAssociated`).
* For `e ∈ F`, conditioning on `|F ∩ T| ≥ k` raises the marginal of `e` and conditioning on
  `|F ∩ T| ≤ k` lowers it, by projection closure (`srClosedProjection`), no internal zeros
  (`srRankSeqLogConcave`), and stochastic dominance of adjacent truncations (`theorem_2_10`).
-/

@[expose] public section

namespace MetricTSP

open Finset

private theorem marginal_cond_eq_div {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ : Finset ι → ℝ) (P : Finset ι → Prop) (e : ι) :
    marginal (cond μ P) e = prob μ (fun S => e ∈ S ∧ P S) / prob μ P := by
  classical
  unfold marginal cond prob
  rw [sum_div]
  refine sum_congr rfl fun S _ => ?_
  by_cases he : e ∈ S <;> by_cases hP : P S <;> simp [he, hP]

private theorem marginal_le_of_stochDominated {ι : Type*} [Fintype ι] [DecidableEq ι]
    {μ ν : Finset ι → ℝ} (hdom : StochDominated μ ν) (e : ι) :
    marginal μ e ≤ marginal ν e := by
  classical
  obtain ⟨ρ, hρ0, hrow, hcol, hsupp⟩ := hdom
  have h1 : marginal μ e =
      ∑ A : Finset ι, ∑ B : Finset ι, if e ∈ A then ρ A B else 0 := by
    unfold marginal prob
    refine sum_congr rfl fun A _ => ?_
    by_cases h : e ∈ A
    · simp only [h, ↓reduceIte, hrow A]
    · simp [h]
  have h2 : marginal ν e =
      ∑ A : Finset ι, ∑ B : Finset ι, if e ∈ B then ρ A B else 0 := by
    unfold marginal prob
    rw [sum_comm]
    refine sum_congr rfl fun B _ => ?_
    by_cases h : e ∈ B
    · simp only [h, ↓reduceIte, hcol B]
    · simp [h]
  rw [h1, h2]
  refine sum_le_sum fun A _ => sum_le_sum fun B _ => ?_
  by_cases hA : e ∈ A
  · by_cases hB : e ∈ B
    · simp [hA, hB]
    · have hρ0' : ρ A B = 0 := by
        by_contra hne
        exact hB (hsupp A B (lt_of_le_of_ne (hρ0 A B) (Ne.symm hne)) hA)
      simp [hA, hB, hρ0']
  · by_cases hB : e ∈ B
    · simp [hA, hB, hρ0 A B]
    · simp [hA, hB]

private theorem prob_eq_prob_projection {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ : Finset ι → ℝ) (F : Finset ι) (Q : Finset ι → Prop) :
    prob μ (fun T => Q (T ∩ F)) = prob (projection μ F) Q := by
  classical
  unfold prob projection
  dsimp only
  have hsum : ∑ A : Finset ι,
      (if Q A then (if A ⊆ F then ∑ S, if S ∩ F = A then μ S else 0 else 0) else 0) =
      ∑ A : Finset ι, ∑ S : Finset ι, if S ∩ F = A then (if Q (S ∩ F) then μ S else 0) else 0 := by
    refine sum_congr rfl fun A _ => ?_
    by_cases hAF : A ⊆ F
    · by_cases hQA : Q A
      · simp only [hQA, hAF, ↓reduceIte]
        exact sum_congr rfl fun S _ => by
          by_cases hSA : S ∩ F = A <;> simp [hSA, hQA]
      · simp only [hQA, ↓reduceIte]
        symm
        exact sum_eq_zero fun S _ => by
          by_cases hSA : S ∩ F = A <;> simp [hSA, hQA]
    · simp only [hAF, ↓reduceIte, ite_self]
      symm
      exact sum_eq_zero fun S _ => by
        have hne : S ∩ F ≠ A := fun h => hAF (h ▸ inter_subset_right)
        simp [hne]
  rw [hsum, sum_comm]
  refine sum_congr rfl fun S _ => ?_
  rw [sum_eq_single (S ∩ F)]
  · simp
  · intro A _ hne; simp [hne.symm]
  · intro h; exact absurd (mem_univ _) h

/-- Fact 2.11 (`fact:updown`, `[BBL09, Theorems 4.8, 4.19]`): monotonicity of marginals under
conditioning on `|F ∩ T| ≥ k` or `|F ∩ T| ≤ k`. -/
theorem fact_2_11 : Fact_2_11_Statement := by
  intro ι _ _ μ F e k hprob hSR
  classical
  -- Helper for Parts 1 & 2 (`e ∉ F`): negative association between `1_{e ∈ T}` and `1_{m ≤ |F ∩ T|}`.
  have hna_ge : e ∉ F → ∀ m : ℕ,
      prob μ (fun T => e ∈ T ∧ m ≤ (F ∩ T).card) ≤
        marginal μ e * prob μ (fun T => m ≤ (F ∩ T).card) := by
    intro heF m
    have hdisj : Disjoint ({e} : Finset ι) F := by simp [heF]
    have h1 := srNegativelyAssociated ι μ hprob hSR
      (fun T => if e ∈ T then (1 : ℝ) else 0)
      (fun T => if m ≤ (F ∩ T).card then (1 : ℝ) else 0)
      {e} F hdisj
      (fun A B hAB => by
        have hiff : e ∈ A ↔ e ∈ B := by
          have := Finset.ext_iff.mp hAB e
          simpa using this
        dsimp only; simp [hiff])
      (fun A B hAB => by
        have : F ∩ A = F ∩ B := by rw [inter_comm F A, inter_comm F B, hAB]
        dsimp only; rw [this])
      (fun A B hAB => by
        dsimp only
        by_cases h : e ∈ A
        · simp [h, hAB h]
        · by_cases h' : e ∈ B <;> simp [h, h'])
      (fun A B hAB => by
        dsimp only
        have hc : (F ∩ A).card ≤ (F ∩ B).card := card_le_card (inter_subset_inter_left hAB)
        by_cases h : m ≤ (F ∩ A).card
        · simp [h, le_trans h hc]
        · by_cases h' : m ≤ (F ∩ B).card <;> simp [h, h'])
    have hlhs : expect μ (fun T => (if e ∈ T then (1 : ℝ) else 0) *
        (if m ≤ (F ∩ T).card then (1 : ℝ) else 0)) =
        prob μ (fun T => e ∈ T ∧ m ≤ (F ∩ T).card) := by
      unfold expect prob
      exact sum_congr rfl fun T _ => by
        by_cases h1' : e ∈ T <;> by_cases h2' : m ≤ (F ∩ T).card <;> simp [h1', h2']
    have hr1 : expect μ (fun T => if e ∈ T then (1 : ℝ) else 0) = marginal μ e := by
      unfold expect marginal prob
      exact sum_congr rfl fun T _ => by by_cases h1' : e ∈ T <;> simp [h1']
    have hr2 : expect μ (fun T => if m ≤ (F ∩ T).card then (1 : ℝ) else 0) =
        prob μ (fun T => m ≤ (F ∩ T).card) := by
      unfold expect prob
      exact sum_congr rfl fun T _ => by by_cases h2' : m ≤ (F ∩ T).card <;> simp [h2']
    rwa [hlhs, hr1, hr2] at h1
  -- Helpers for Parts 3 & 4 (`e ∈ F`): project to `ν = projection μ F` and stratify by rank.
  let ν : Finset ι → ℝ := projection μ F
  have hν_prob : IsProbMeasure ν := isProbMeasure_projection hprob F
  have hν_SR : IsStronglyRayleigh ν := srClosedProjection ι μ F hprob hSR
  have hν_niz : HasNoInternalZeros (rankSeq ν) (Fintype.card ι) :=
    (srRankSeqLogConcave ι ν hν_prob hν_SR).2
  let a : ℕ → ℝ := rankSeq ν
  let m : ℕ → ℝ := fun j => marginal (truncation ν j) e
  have ha_nn : ∀ j, 0 ≤ a j := fun j => prob_nonneg hν_prob _
  have hm_mono : ∀ i j, i ≤ j → 0 < a i → 0 < a j → m i ≤ m j := by
    intro i j hij hai haj
    have hj_le : j ≤ Fintype.card ι := by
      by_contra hgt
      push Not at hgt
      have h0 : a j = 0 := by
        unfold a rankSeq prob
        exact sum_eq_zero fun S _ => by
          have hcard : S.card ≠ j := ne_of_lt (lt_of_le_of_lt (card_le_univ S) hgt)
          simp [hcard]
      linarith
    have hall : ∀ t, i ≤ t → t ≤ j → 0 < a t := fun t hit htj =>
      lt_of_le_of_ne (ha_nn t) (Ne.symm (hν_niz i t j hit htj hj_le hai.ne' haj.ne'))
    have hstep : ∀ d, i + d ≤ j → m i ≤ m (i + d) := by
      intro d
      induction d with
      | zero => intro _; exact le_rfl
      | succ d ih =>
        intro hd
        refine le_trans (ih (by omega)) ?_
        exact marginal_le_of_stochDominated
          (theorem_2_10 ι ν (i + d) hν_prob hν_SR
            (hall (i + d) (by omega) (by omega))
            (hall (i + d + 1) (by omega) hd)) e
    have := hstep (j - i) (by omega)
    rwa [Nat.add_sub_cancel' hij] at this
  let N : ℕ := Fintype.card ι + 1
  have hstrat_prob : ∀ P : ℕ → Prop,
      prob ν (fun A => P A.card) = ∑ j ∈ range N, if P j then a j else 0 := by
    intro P
    have h1 : ∑ j ∈ range N, (if P j then a j else 0) =
        ∑ S : Finset ι, ∑ j ∈ range N, if S.card = j then (if P j then ν S else 0) else 0 := by
      have ha_unfold : ∀ j, (if P j then a j else 0) =
          ∑ S : Finset ι, if S.card = j then (if P j then ν S else 0) else 0 := by
        intro j
        unfold a rankSeq prob
        by_cases hPj : P j
        · simp only [hPj, ↓reduceIte]
          exact sum_congr rfl fun S _ => by by_cases h : S.card = j <;> simp [h]
        · simp only [hPj, ↓reduceIte]
          symm
          exact sum_eq_zero fun S _ => by by_cases h : S.card = j <;> simp [h]
      simp_rw [ha_unfold]
      rw [sum_comm]
    rw [h1]
    unfold prob
    refine sum_congr rfl fun S _ => ?_
    rw [sum_eq_single S.card]
    · simp
    · intro j _ hne; simp [hne.symm]
    · intro hnot
      exact absurd (mem_range.mpr (Nat.lt_succ_of_le (card_le_univ S))) hnot
  have hstrat_marg : ∀ P : ℕ → Prop,
      prob ν (fun A => e ∈ A ∧ P A.card) = ∑ j ∈ range N, if P j then a j * m j else 0 := by
    intro P
    have hterm : ∀ j, a j * m j = prob ν (fun S => e ∈ S ∧ S.card = j) := by
      intro j
      by_cases hj : a j = 0
      · rw [hj, zero_mul]
        symm
        unfold prob
        refine sum_eq_zero fun S _ => ?_
        by_cases hS : e ∈ S ∧ S.card = j
        · have hle : ν S ≤ a j := by
            unfold a rankSeq prob
            have hstep := single_le_sum (f := fun T : Finset ι => if T.card = j then ν T else 0)
              (fun T _ => by by_cases h : T.card = j <;> simp [h, hν_prob.1 T]) (mem_univ S)
            simp only [hS.2, ↓reduceIte] at hstep
            refine le_trans hstep (le_of_eq (sum_congr rfl fun T _ => ?_))
            by_cases h : T.card = j <;> simp [h]
          have hν0 : ν S = 0 := by linarith [hν_prob.1 S]
          simp [hν0]
        · simp [hS]
      · unfold m marginal truncation prob
        rw [mul_sum]
        have ha_eq : (∑ S : Finset ι, if S.card = j then ν S else 0) = a j := by
          unfold a rankSeq prob
          exact sum_congr rfl fun S _ => by by_cases h : S.card = j <;> simp [h]
        rw [ha_eq]
        refine sum_congr rfl fun S _ => ?_
        by_cases heS : e ∈ S <;> by_cases hSc : S.card = j
        · simp only [heS, hSc, and_self, ↓reduceIte]
          field_simp [hj]
        · simp [heS, hSc]
        · simp [heS, hSc]
        · simp [heS, hSc]
    have h1 : ∑ j ∈ range N, (if P j then a j * m j else 0) =
        ∑ S : Finset ι, ∑ j ∈ range N, if S.card = j then (if e ∈ S ∧ P j then ν S else 0) else 0 := by
      have ha_unfold : ∀ j, (if P j then a j * m j else 0) =
          ∑ S : Finset ι, if S.card = j then (if e ∈ S ∧ P j then ν S else 0) else 0 := by
        intro j
        rw [hterm j]
        unfold prob
        by_cases hPj : P j
        · simp only [hPj, ↓reduceIte]
          exact sum_congr rfl fun S _ => by
            by_cases heS : e ∈ S <;> by_cases hSc : S.card = j <;> simp [heS, hSc]
        · simp only [hPj, ↓reduceIte]
          symm
          exact sum_eq_zero fun S _ => by by_cases hSc : S.card = j <;> simp [hSc]
      simp_rw [ha_unfold]
      rw [sum_comm]
    rw [h1]
    unfold prob
    refine sum_congr rfl fun S _ => ?_
    rw [sum_eq_single S.card]
    · simp
    · intro j _ hne; simp [hne.symm]
    · intro hnot
      exact absurd (mem_range.mpr (Nat.lt_succ_of_le (card_le_univ S))) hnot
  have hsum_a : ∑ i ∈ range N, a i = 1 := by
    have h1 := hstrat_prob (fun _ => True)
    simp only [↓reduceIte] at h1
    rw [← h1]
    unfold prob
    simp only [↓reduceIte]
    exact hν_prob.2
  have hprob_card_proj : ∀ P : ℕ → Prop,
      prob μ (fun T => P (F ∩ T).card) = prob ν (fun A => P A.card) := by
    intro P
    have h1 : prob μ (fun T => P (F ∩ T).card) = prob μ (fun T => P (T ∩ F).card) := by
      unfold prob
      refine sum_congr rfl fun T _ => ?_
      have hiff : P (F ∩ T).card ↔ P (T ∩ F).card := by rw [inter_comm F T]
      by_cases h : P (T ∩ F).card <;> simp [hiff, h]
    exact h1.trans (prob_eq_prob_projection μ F (fun A => P A.card))
  have hprob_ecard_proj : e ∈ F → ∀ P : ℕ → Prop,
      prob μ (fun T => e ∈ T ∧ P (F ∩ T).card) = prob ν (fun A => e ∈ A ∧ P A.card) := by
    intro heF P
    have h1 : prob μ (fun T => e ∈ T ∧ P (F ∩ T).card) =
        prob μ (fun T => e ∈ T ∩ F ∧ P (T ∩ F).card) := by
      unfold prob
      refine sum_congr rfl fun T _ => ?_
      have hiff : (e ∈ T ∧ P (F ∩ T).card) ↔ (e ∈ T ∩ F ∧ P (T ∩ F).card) := by
        rw [inter_comm F T]
        simp [heF]
      by_cases h : e ∈ T ∩ F ∧ P (T ∩ F).card <;> simp [hiff, h]
    exact h1.trans (prob_eq_prob_projection μ F (fun A => e ∈ A ∧ P A.card))
  have hmarg_proj : e ∈ F → marginal μ e = prob ν (fun A => e ∈ A ∧ True) := by
    intro heF
    have h1 : marginal μ e = prob μ (fun T => e ∈ T ∧ True) := by
      unfold marginal prob; dsimp only
      exact sum_congr rfl fun T _ => by simp
    rw [h1, hprob_ecard_proj heF (fun _ => True)]
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Part 1: `e ∉ F`, `k ≤ |F ∩ T|`.
    intro heF hpos
    rw [marginal_cond_eq_div, div_le_iff₀ hpos]
    exact hna_ge heF k
  · -- Part 2: `e ∉ F`, `|F ∩ T| ≤ k`.
    intro heF hpos
    rw [marginal_cond_eq_div, le_div_iff₀ hpos]
    have hna := hna_ge heF (k + 1)
    have hsum_e : prob μ (fun T => e ∈ T ∧ (F ∩ T).card ≤ k) +
        prob μ (fun T => e ∈ T ∧ k + 1 ≤ (F ∩ T).card) = marginal μ e := by
      unfold marginal prob; dsimp only
      rw [← sum_add_distrib]
      refine sum_congr rfl fun T _ => ?_
      by_cases heT : e ∈ T <;> by_cases hc : (F ∩ T).card ≤ k
      · have hnot : ¬ k + 1 ≤ (F ∩ T).card := by omega
        simp [heT, hc, hnot]
      · have hge : k + 1 ≤ (F ∩ T).card := by omega
        simp [heT, hc, hge]
      · simp [heT]
      · simp [heT]
    have hsum_1 : prob μ (fun T => (F ∩ T).card ≤ k) +
        prob μ (fun T => k + 1 ≤ (F ∩ T).card) = 1 := by
      unfold prob; dsimp only
      rw [← sum_add_distrib, ← hprob.2]
      refine sum_congr rfl fun T _ => ?_
      by_cases hc : (F ∩ T).card ≤ k
      · have hnot : ¬ k + 1 ≤ (F ∩ T).card := by omega
        simp [hc, hnot]
      · have hge : k + 1 ≤ (F ∩ T).card := by omega
        simp [hc, hge]
    have hmul : marginal μ e * prob μ (fun T => (F ∩ T).card ≤ k) +
        marginal μ e * prob μ (fun T => k + 1 ≤ (F ∩ T).card) = marginal μ e := by
      linear_combination marginal μ e * hsum_1
    linarith
  · -- Part 3: `e ∈ F`, `k ≤ |F ∩ T|`.
    intro heF hpos
    rw [marginal_cond_eq_div, le_div_iff₀ hpos,
      hprob_card_proj (fun j => k ≤ j), hprob_ecard_proj heF (fun j => k ≤ j), hmarg_proj heF,
      hstrat_prob (fun j => k ≤ j), hstrat_marg (fun j => k ≤ j), hstrat_marg (fun _ => True)]
    simp only [↓reduceIte]
    have hstep1 : (∑ x ∈ range N, a x * m x) * (∑ j ∈ range N, if k ≤ j then a j else 0) ≤
        (∑ j ∈ range N, if k ≤ j then a j * m j else 0) * (∑ i ∈ range N, a i) := by
      rw [sum_mul_sum, sum_mul_sum]
      rw [sum_comm (s := range N) (t := range N)
        (f := fun j i => (if k ≤ j then a j * m j else 0) * a i)]
      have hdiff : 0 ≤ ∑ i ∈ range N, ∑ j ∈ range N,
          ((if k ≤ j then a j * m j else 0) * a i -
            (a i * m i) * (if k ≤ j then a j else 0)) := by
        rw [← sum_filter_add_sum_filter_not (range N) (fun i => k ≤ i)]
        have hsym : ∑ i ∈ (range N).filter (fun i => k ≤ i), ∑ j ∈ range N,
            ((if k ≤ j then a j * m j else 0) * a i -
              (a i * m i) * (if k ≤ j then a j else 0)) = 0 := by
          have hinner : ∀ i ∈ (range N).filter (fun i => k ≤ i),
              ∑ j ∈ range N, ((if k ≤ j then a j * m j else 0) * a i -
                (a i * m i) * (if k ≤ j then a j else 0)) =
              ∑ j ∈ (range N).filter (fun j => k ≤ j), (a j * m j * a i - a i * m i * a j) := by
            intro i _
            rw [sum_filter]
            exact sum_congr rfl fun j _ => by by_cases hj : k ≤ j <;> simp [hj]
          rw [sum_congr rfl hinner]
          simp_rw [sum_sub_distrib]
          rw [sum_comm (s := (range N).filter (fun i => k ≤ i))
            (t := (range N).filter (fun j => k ≤ j)) (f := fun i j => a j * m j * a i)]
          have heq : ∑ j ∈ (range N).filter (fun j => k ≤ j),
              ∑ i ∈ (range N).filter (fun i => k ≤ i), a j * m j * a i =
              ∑ i ∈ (range N).filter (fun i => k ≤ i),
              ∑ j ∈ (range N).filter (fun j => k ≤ j), a i * m i * a j := rfl
          rw [heq, sub_self]
        rw [hsym, zero_add]
        refine sum_nonneg fun i hi => sum_nonneg fun j _ => ?_
        have hik : i < k := by have := (mem_filter.mp hi).2; omega
        by_cases hkj : k ≤ j
        · simp only [hkj, ↓reduceIte]
          by_cases hai : a i = 0
          · simp [hai]
          · by_cases haj : a j = 0
            · simp [haj]
            · have hmij := hm_mono i j (by omega)
                (lt_of_le_of_ne (ha_nn i) (Ne.symm hai))
                (lt_of_le_of_ne (ha_nn j) (Ne.symm haj))
              have hnn_prod : 0 ≤ a i * a j := mul_nonneg (ha_nn i) (ha_nn j)
              nlinarith
        · simp [hkj]
      simp_rw [sum_sub_distrib] at hdiff
      linarith
    rw [hsum_a, mul_one] at hstep1
    refine le_trans (le_of_eq ?_) (le_trans hstep1 (le_of_eq ?_))
    · congr 1; exact sum_congr rfl fun j _ => by by_cases h : k ≤ j <;> simp [h]
    · exact sum_congr rfl fun j _ => by by_cases h : k ≤ j <;> simp [h]
  · -- Part 4: `e ∈ F`, `|F ∩ T| ≤ k`.
    intro heF hpos
    rw [marginal_cond_eq_div, div_le_iff₀ hpos,
      hprob_card_proj (fun j => j ≤ k), hprob_ecard_proj heF (fun j => j ≤ k), hmarg_proj heF,
      hstrat_prob (fun j => j ≤ k), hstrat_marg (fun j => j ≤ k), hstrat_marg (fun _ => True)]
    simp only [↓reduceIte]
    have hstep1 : (∑ i ∈ range N, if i ≤ k then a i * m i else 0) * (∑ j ∈ range N, a j) ≤
        (∑ j ∈ range N, a j * m j) * (∑ i ∈ range N, if i ≤ k then a i else 0) := by
      rw [sum_mul_sum, sum_mul_sum]
      rw [sum_comm (s := range N) (t := range N)
        (f := fun j i => (a j * m j) * (if i ≤ k then a i else 0))]
      have hdiff : 0 ≤ ∑ i ∈ range N, ∑ j ∈ range N,
          ((a j * m j) * (if i ≤ k then a i else 0) -
            (if i ≤ k then a i * m i else 0) * a j) := by
        rw [sum_comm, ← sum_filter_add_sum_filter_not (range N) (fun j => j ≤ k)]
        have hsym : ∑ j ∈ (range N).filter (fun j => j ≤ k), ∑ i ∈ range N,
            ((a j * m j) * (if i ≤ k then a i else 0) -
              (if i ≤ k then a i * m i else 0) * a j) = 0 := by
          have hinner : ∀ j ∈ (range N).filter (fun j => j ≤ k),
              ∑ i ∈ range N, ((a j * m j) * (if i ≤ k then a i else 0) -
                (if i ≤ k then a i * m i else 0) * a j) =
              ∑ i ∈ (range N).filter (fun i => i ≤ k), (a j * m j * a i - a i * m i * a j) := by
            intro j _
            rw [sum_filter]
            exact sum_congr rfl fun i _ => by by_cases hi : i ≤ k <;> simp [hi]
          rw [sum_congr rfl hinner]
          simp_rw [sum_sub_distrib]
          rw [sum_comm (s := (range N).filter (fun j => j ≤ k))
            (t := (range N).filter (fun i => i ≤ k)) (f := fun j i => a j * m j * a i)]
          have heq : ∑ i ∈ (range N).filter (fun i => i ≤ k),
              ∑ j ∈ (range N).filter (fun j => j ≤ k), a j * m j * a i =
              ∑ j ∈ (range N).filter (fun j => j ≤ k),
              ∑ i ∈ (range N).filter (fun i => i ≤ k), a i * m i * a j := rfl
          rw [heq, sub_self]
        rw [hsym, zero_add]
        refine sum_nonneg fun j hj => sum_nonneg fun i _ => ?_
        have hkj : k < j := by have := (mem_filter.mp hj).2; omega
        by_cases hik : i ≤ k
        · simp only [hik, ↓reduceIte]
          by_cases hai : a i = 0
          · simp [hai]
          · by_cases haj : a j = 0
            · simp [haj]
            · have hmij := hm_mono i j (by omega)
                (lt_of_le_of_ne (ha_nn i) (Ne.symm hai))
                (lt_of_le_of_ne (ha_nn j) (Ne.symm haj))
              have hnn_prod : 0 ≤ a i * a j := mul_nonneg (ha_nn i) (ha_nn j)
              nlinarith
        · simp [hik]
      simp_rw [sum_sub_distrib] at hdiff
      linarith
    rw [hsum_a, mul_one] at hstep1
    refine le_trans (le_of_eq ?_) (le_trans hstep1 (le_of_eq ?_))
    · exact sum_congr rfl fun j _ => by by_cases h : j ≤ k <;> simp [h]
    · congr 1; exact sum_congr rfl fun j _ => by by_cases h : j ≤ k <;> simp [h]

end MetricTSP
