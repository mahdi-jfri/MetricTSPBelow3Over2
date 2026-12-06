module

public import MetricTSP.Basic.Measures
public import MetricTSP.Cited.StronglyRayleigh

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Up-down truncation for strongly Rayleigh distributions (Lemma 5.4)

This file formalizes Lemma 5.4 (`lem:updowntruncation`, `gurvits.tex:100–127`) together with
reusable helper lemmas for probabilities, conditioning, projections, truncations, negative
association, and stochastic dominance on `2^ι`.

## Main results
* `prob_le_of_stochDominated_upward`, `prob_le_of_stochDominated_downward`: monotone events under
  stochastic dominance `μ ⪯ ν`.
* `prob_truncation_mono_upward`, `prob_truncation_antitone_downward`: monotonicity of upward and
  downward events across truncations `truncation ν k`, proved by chaining Theorem 2.10
  (`Theorem_2_10_Statement`) via `HasNoInternalZeros` (`SRRankSeqLogConcave`).
* `prob_cond_ge_le_truncation_downward`, `prob_cond_lt_le_truncation_upward`: the stochastic
  dominance comparison `P[D | |S| ≥ n] ≤ P[D | |S| = n]` (for downward `D`) and
  `P[E | |S| < n] ≤ P[E | |S| = n]` (for upward `E`).
* `lemma_5_4` (`lem:updowntruncation`): for an SR probability measure `μ`, disjoint `F_A, F_B`,
  and `P[A + B = n_A + n_B] > 0`,
  `P[A ≥ n_A | A + B = n_A + n_B] = P[B ≤ n_B | A + B = n_A + n_B] ≥ P[A ≥ n_A] * P[B ≤ n_B]` and
  `P[A ≤ n_A | A + B = n_A + n_B] = P[B ≥ n_B | A + B = n_A + n_B] ≥ P[A ≤ n_A] * P[B ≥ n_B]`.
-/

public section

namespace MetricTSP

open Finset

section BasicMeasureHelpers

variable {ι : Type*} [Fintype ι]

/-- Nonnegativity of `prob μ P` for a probability measure `μ`. -/
theorem prob_nonneg {μ : Finset ι → ℝ} (hprob : IsProbMeasure μ) (P : Finset ι → Prop) :
    0 ≤ prob μ P := by
  classical
  refine sum_nonneg fun S _ => ?_
  split_ifs
  · exact hprob.1 S
  · exact le_rfl

/-- `prob μ` is monotone with respect to pointwise implication of events. -/
theorem prob_mono {μ : Finset ι → ℝ} (hprob : IsProbMeasure μ) {P Q : Finset ι → Prop}
    (hPQ : ∀ S, P S → Q S) : prob μ P ≤ prob μ Q := by
  classical
  refine sum_le_sum fun S _ => ?_
  by_cases hP : P S
  · simp [hP, hPQ S hP]
  · simp only [hP, ↓reduceIte]
    split_ifs
    · exact hprob.1 S
    · exact le_rfl

/-- `prob μ P` depends only on the equivalence class of `P` on the support of `μ`. -/
theorem prob_congr {μ : Finset ι → ℝ} {P Q : Finset ι → Prop}
    (h : ∀ S, μ S ≠ 0 → (P S ↔ Q S)) : prob μ P = prob μ Q := by
  classical
  refine sum_congr rfl fun S _ => ?_
  by_cases h0 : μ S = 0
  · simp [h0]
  · simp [h S h0]

/-- `prob μ` of the tautological event is `1`. -/
theorem prob_true {μ : Finset ι → ℝ} (hprob : IsProbMeasure μ) :
    prob μ (fun _ => True) = 1 := by
  classical
  simpa [prob] using hprob.2

/-- `prob μ` of the empty event is `0`. -/
theorem prob_false {μ : Finset ι → ℝ} : prob μ (fun _ => False) = 0 := by
  classical
  simp [prob]

/-- Every event has probability at most `1`. -/
theorem prob_le_one {μ : Finset ι → ℝ} (hprob : IsProbMeasure μ) (P : Finset ι → Prop) :
    prob μ P ≤ 1 := by
  calc
    prob μ P ≤ prob μ (fun _ => True) := prob_mono hprob fun _ _ => trivial
    _ = 1 := prob_true hprob

/-- Complement law: `P[P] + P[¬ P] = 1`. -/
theorem prob_add_prob_not {μ : Finset ι → ℝ} (hprob : IsProbMeasure μ) (P : Finset ι → Prop) :
    prob μ P + prob μ (fun S => ¬ P S) = 1 := by
  classical
  rw [prob, prob, ← sum_add_distrib]
  refine (sum_congr rfl fun S _ => ?_).trans hprob.2
  by_cases h : P S <;> simp [h]

/-- Additivity of `prob μ` over two disjoint events. -/
theorem prob_or_of_disjoint {μ : Finset ι → ℝ} {P Q : Finset ι → Prop}
    (hdisj : ∀ S, ¬ (P S ∧ Q S)) :
    prob μ (fun S => P S ∨ Q S) = prob μ P + prob μ Q := by
  classical
  rw [prob, prob, prob, ← sum_add_distrib]
  refine sum_congr rfl fun S _ => ?_
  by_cases hP : P S
  · have hQ : ¬ Q S := fun h => hdisj S ⟨hP, h⟩
    simp [hP, hQ]
  · by_cases hQ : Q S <;> simp [hP, hQ]

/-- Probability of an event equals the expectation of its `{0, 1}` indicator. -/
theorem prob_eq_expect_indicator {μ : Finset ι → ℝ} (P : Finset ι → Prop) :
    prob μ P = expect μ (fun S => by classical exact if P S then 1 else 0) := by
  classical
  simp only [prob, expect]
  refine sum_congr rfl fun S _ => ?_
  split_ifs <;> ring

/-- Conditional probability formula: `P_{μ | Q}[P] = P_μ[P ∧ Q] / P_μ[Q]`. -/
theorem prob_cond_eq_div {μ : Finset ι → ℝ} (P Q : Finset ι → Prop) :
    prob (cond μ Q) P = prob μ (fun S => P S ∧ Q S) / prob μ Q := by
  classical
  simp only [prob, cond, sum_div]
  refine sum_congr rfl fun S _ => ?_
  by_cases hP : P S <;> by_cases hQ : Q S <;> simp [hP, hQ]

/-- Conditioning on an event of positive probability produces a probability measure. -/
theorem isProbMeasure_cond {μ : Finset ι → ℝ} {Q : Finset ι → Prop}
    (hprob : IsProbMeasure μ) (hpos : 0 < prob μ Q) :
    IsProbMeasure (cond μ Q) := by
  classical
  refine ⟨fun S => ?_, ?_⟩
  · simp only [cond]
    split_ifs
    · exact div_nonneg (hprob.1 S) hpos.le
    · exact le_rfl
  · have h := prob_cond_eq_div (μ := μ) (fun _ => True) Q
    simp only [true_and] at h
    rw [div_self hpos.ne'] at h
    simpa [prob] using h

/-- Conditioning twice on `Q` then `R` equals conditioning on `Q ∧ R` when `P[R ∧ Q] > 0`. -/
theorem cond_cond {μ : Finset ι → ℝ} {Q R : Finset ι → Prop}
    (hpos : 0 < prob μ (fun S => R S ∧ Q S)) (hprob : IsProbMeasure μ) :
    cond (cond μ Q) R = cond μ (fun S => R S ∧ Q S) := by
  classical
  have hQpos : 0 < prob μ Q :=
    lt_of_lt_of_le hpos (prob_mono hprob fun _ h => h.2)
  ext S
  simp only [cond, prob_cond_eq_div]
  by_cases hR : R S <;> by_cases hQ : Q S <;> simp [hR, hQ]
  field_simp [hQpos.ne', hpos.ne']

/-- `truncation μ k` equals `cond μ (fun S => S.card = k)`. -/
theorem truncation_eq_cond (μ : Finset ι → ℝ) (k : ℕ) :
    truncation μ k = cond μ (fun S => S.card = k) := by
  classical
  ext A
  simp only [truncation, cond, prob]
  by_cases hA : A.card = k
  · simp only [hA, ↓reduceIte]
    congr 1
    refine sum_congr rfl fun S _ => ?_
    by_cases hS : S.card = k <;> simp [hS]
  · simp [hA]

/-- `truncation μ k` is a probability measure whenever `0 < rankSeq μ k`. -/
theorem isProbMeasure_truncation {μ : Finset ι → ℝ} {k : ℕ}
    (hprob : IsProbMeasure μ) (hpos : 0 < rankSeq μ k) :
    IsProbMeasure (truncation μ k) := by
  rw [truncation_eq_cond]
  exact isProbMeasure_cond hprob hpos

/-- `rankSeq μ k = 0` whenever `k > Fintype.card ι`. -/
theorem rankSeq_eq_zero_of_gt (μ : Finset ι → ℝ) {k : ℕ} (hk : Fintype.card ι < k) :
    rankSeq μ k = 0 := by
  classical
  simp only [rankSeq, prob]
  refine sum_eq_zero fun S _ => ?_
  have hle : S.card ≤ Fintype.card ι := card_le_univ S
  have hne : S.card ≠ k := by omega
  simp [hne]

/-- `rankSeq μ k ≥ 0` for a probability measure. -/
theorem rankSeq_nonneg {μ : Finset ι → ℝ} (hprob : IsProbMeasure μ) (k : ℕ) :
    0 ≤ rankSeq μ k :=
  prob_nonneg hprob _

/-- Decomposing `prob μ (fun S => P S ∧ Q (S.card))` by cardinality `k ∈ Icc 0 (Fintype.card ι)`. -/
theorem prob_eq_sum_card (μ : Finset ι → ℝ) (P : Finset ι → Prop) (I : Finset ℕ)
    (hI : ∀ S, P S → S.card ∈ I) :
    prob μ P = ∑ k ∈ I, prob μ (fun S => P S ∧ S.card = k) := by
  classical
  simp only [prob]
  rw [sum_comm]
  refine sum_congr rfl fun S _ => ?_
  by_cases hP : P S
  · simp only [hP, ↓reduceIte, true_and]
    rw [sum_eq_single S.card]
    · simp
    · intro k _ hne; simp [Ne.symm hne]
    · intro hnot; exact absurd (hI S hP) hnot
  · simp [hP]

section ProjectionHelpers

variable [DecidableEq ι]

/-- Projection preserves `IsProbMeasure`. -/
theorem isProbMeasure_projection {μ : Finset ι → ℝ} (hprob : IsProbMeasure μ) (F : Finset ι) :
    IsProbMeasure (projection μ F) := by
  classical
  refine ⟨fun A => ?_, ?_⟩
  · simp only [projection]
    split_ifs
    · exact sum_nonneg fun S _ => by split_ifs; exact hprob.1 S; exact le_rfl
    · exact le_rfl
  · calc
      ∑ A : Finset ι, projection μ F A
          = ∑ A ∈ F.powerset, ∑ S : Finset ι, if S ∩ F = A then μ S else 0 := by
            rw [← sum_subset (subset_univ F.powerset)]
            · refine sum_congr rfl fun A hA => ?_
              simp [projection, mem_powerset.mp hA]
            · intro A _ hA
              simp [projection, mem_powerset.not.mp hA]
      _ = ∑ S : Finset ι, ∑ A ∈ F.powerset, if S ∩ F = A then μ S else 0 := sum_comm
      _ = ∑ S : Finset ι, μ S := by
            refine sum_congr rfl fun S _ => ?_
            rw [sum_eq_single (S ∩ F)]
            · simp
            · intro A _ hne
              simp [Ne.symm hne]
            · intro hnot
              exact absurd (mem_powerset.mpr inter_subset_right) hnot
      _ = 1 := hprob.2

/-- Projection is supported on `F`. -/
theorem isSupportedOn_projection (μ : Finset ι → ℝ) (F : Finset ι) :
    IsSupportedOn (projection μ F) F := by
  classical
  intro A hA
  by_contra hnot
  exact hA (by simp [projection, hnot])

/-- Probability of any event `P` under `projection μ F` equals `P_μ[fun S => P (S ∩ F)]`. -/
theorem prob_projection {μ : Finset ι → ℝ} (F : Finset ι) (P : Finset ι → Prop) :
    prob (projection μ F) P = prob μ (fun S => P (S ∩ F)) := by
  classical
  simp only [prob, projection]
  calc
    ∑ A : Finset ι, (if P A then if A ⊆ F then ∑ S : Finset ι, if S ∩ F = A then μ S else 0 else 0 else 0)
        = ∑ A ∈ F.powerset, ∑ S : Finset ι, if P A ∧ S ∩ F = A then μ S else 0 := by
          rw [← sum_subset (subset_univ F.powerset)]
          · refine sum_congr rfl fun A hA => ?_
            have hsub : A ⊆ F := mem_powerset.mp hA
            by_cases hPA : P A
            · simp [hPA, hsub]
            · simp [hPA]
          · intro A _ hA
            have hnot : ¬ A ⊆ F := mem_powerset.not.mp hA
            simp [hnot]
    _ = ∑ S : Finset ι, ∑ A ∈ F.powerset, if P A ∧ S ∩ F = A then μ S else 0 := sum_comm
    _ = ∑ S : Finset ι, if P (S ∩ F) then μ S else 0 := by
          refine sum_congr rfl fun S _ => ?_
          rw [sum_eq_single (S ∩ F)]
          · simp
          · intro A _ hne
            simp [Ne.symm hne]
          · intro hnot
            exact absurd (mem_powerset.mpr inter_subset_right) hnot

/-- `projection (projection μ G) F = projection μ F` whenever `F ⊆ G`. -/
theorem projection_projection_of_subset {μ : Finset ι → ℝ} {F G : Finset ι} (hFG : F ⊆ G) :
    projection (projection μ G) F = projection μ F := by
  classical
  ext A
  simp only [projection]
  split_ifs with hAF
  · have h1 : (∑ B : Finset ι, if B ∩ F = A then projection μ G B else 0) =
        prob (projection μ G) (fun B => B ∩ F = A) := by
      simp only [prob]
      refine sum_congr rfl fun B _ => ?_
      by_cases hB : B ∩ F = A <;> simp [hB]
    have h2 : (∑ S : Finset ι, if S ∩ F = A then μ S else 0) = prob μ (fun S => S ∩ F = A) := by
      simp only [prob]
      refine sum_congr rfl fun S _ => ?_
      by_cases hS : S ∩ F = A <;> simp [hS]
    change (∑ B : Finset ι, if B ∩ F = A then projection μ G B else 0) = _
    rw [h1, h2, prob_projection]
    refine prob_congr fun S _ => ?_
    rw [inter_assoc, inter_eq_right.mpr hFG]
  · rfl

/-- `rankSeq (projection μ F) k = prob μ (fun S => (S ∩ F).card = k)`. -/
theorem rankSeq_projection (μ : Finset ι → ℝ) (F : Finset ι) (k : ℕ) :
    rankSeq (projection μ F) k = prob μ (fun S => (S ∩ F).card = k) :=
  prob_projection F (fun S => S.card = k)

end ProjectionHelpers

end BasicMeasureHelpers

section StochasticDominanceHelpers

variable {ι : Type*} [Fintype ι]

/-- Under `μ ⪯ ν`, every upward event has at least as large probability under `ν` as under `μ`. -/
theorem prob_le_of_stochDominated_upward {μ ν : Finset ι → ℝ}
    (hdom : StochDominated μ ν) {E : Finset ι → Prop} (hup : IsUpwardEvent E) :
    prob μ E ≤ prob ν E := by
  classical
  rcases hdom with ⟨ρ, hnn, hmargA, hmargB, hsub⟩
  calc
    prob μ E = ∑ A : Finset ι, if E A then ∑ B : Finset ι, ρ A B else 0 := by
          simp only [prob, hmargA]
    _ = ∑ A : Finset ι, ∑ B : Finset ι, if E A then ρ A B else 0 := by
          refine sum_congr rfl fun A _ => ?_
          split_ifs <;> simp
    _ ≤ ∑ A : Finset ι, ∑ B : Finset ι, if E B then ρ A B else 0 := by
          refine sum_le_sum fun A _ => sum_le_sum fun B _ => ?_
          by_cases hEA : E A
          · by_cases hpos : 0 < ρ A B
            · have hEB : E B := hup A B (hsub A B hpos) hEA
              simp [hEA, hEB]
            · have hzero : ρ A B = 0 := le_antisymm (not_lt.mp hpos) (hnn A B)
              simp [hzero]
          · simp only [hEA, ↓reduceIte]
            split_ifs
            · exact hnn A B
            · exact le_rfl
    _ = ∑ B : Finset ι, ∑ A : Finset ι, if E B then ρ A B else 0 := sum_comm
    _ = prob ν E := by
          simp only [prob]
          refine sum_congr rfl fun B _ => ?_
          by_cases hEB : E B
          · simp [hEB, hmargB B]
          · simp [hEB]

/-- Under `μ ⪯ ν`, every downward event has at least as large probability under `μ` as under `ν`. -/
theorem prob_le_of_stochDominated_downward {μ ν : Finset ι → ℝ}
    (hprobμ : IsProbMeasure μ) (hprobν : IsProbMeasure ν)
    (hdom : StochDominated μ ν) {D : Finset ι → Prop} (hdown : IsDownwardEvent D) :
    prob ν D ≤ prob μ D := by
  have hup : IsUpwardEvent (fun S => ¬ D S) := fun A B hAB hA hB => hA (hdown A B hAB hB)
  have hle := prob_le_of_stochDominated_upward hdom hup
  have h1 := prob_add_prob_not hprobμ D
  have h2 := prob_add_prob_not hprobν D
  linarith

end StochasticDominanceHelpers

section SRHelpers

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Chaining Theorem 2.10 (`thm:stochDom`) via `HasNoInternalZeros`: for an SR probability measure
`ν` and `k ≤ l` with `0 < rankSeq ν k` and `0 < rankSeq ν l`, every upward event `E` satisfies
`P_{ν_k}[E] ≤ P_{ν_l}[E]`. -/
theorem prob_truncation_mono_upward (hSD : Theorem_2_10_Statement) (hLC : SRRankSeqLogConcave)
    {ν : Finset ι → ℝ} (hprob : IsProbMeasure ν) (hSR : IsStronglyRayleigh ν)
    {k l : ℕ} (hkl : k ≤ l) (hk : 0 < rankSeq ν k) (hl : 0 < rankSeq ν l)
    {E : Finset ι → Prop} (hup : IsUpwardEvent E) :
    prob (truncation ν k) E ≤ prob (truncation ν l) E := by
  have hl_le : l ≤ Fintype.card ι := by
    by_contra hgt
    have h0 := rankSeq_eq_zero_of_gt ν (Nat.lt_of_not_ge hgt)
    linarith
  have hniz : HasNoInternalZeros (rankSeq ν) (Fintype.card ι) := (hLC ι ν hprob hSR).2
  have hpos_between : ∀ j, k ≤ j → j ≤ l → 0 < rankSeq ν j := fun j hkj hjl =>
    lt_of_le_of_ne (rankSeq_nonneg hprob j)
      (Ne.symm (hniz k j l hkj hjl hl_le hk.ne' hl.ne'))
  have hstep : ∀ d, k + d ≤ l → prob (truncation ν k) E ≤ prob (truncation ν (k + d)) E := by
    intro d
    induction d with
    | zero => intro _; simp
    | succ d ih =>
      intro hd
      have hprev := ih (by omega)
      have hdom := hSD ι ν (k + d) hprob hSR
        (hpos_between (k + d) (by omega) (by omega))
        (hpos_between (k + d + 1) (by omega) (by omega))
      have hnext := prob_le_of_stochDominated_upward hdom hup
      rw [← Nat.add_assoc]
      exact le_trans hprev hnext
  have h := hstep (l - k) (by omega)
  rwa [Nat.add_sub_cancel' hkl] at h

/-- Dual of `prob_truncation_mono_upward` for downward events `D`:
`P_{ν_l}[D] ≤ P_{ν_k}[D]` whenever `k ≤ l` and `0 < rankSeq ν k, rankSeq ν l`. -/
theorem prob_truncation_antitone_downward (hSD : Theorem_2_10_Statement) (hLC : SRRankSeqLogConcave)
    {ν : Finset ι → ℝ} (hprob : IsProbMeasure ν) (hSR : IsStronglyRayleigh ν)
    {k l : ℕ} (hkl : k ≤ l) (hk : 0 < rankSeq ν k) (hl : 0 < rankSeq ν l)
    {D : Finset ι → Prop} (hdown : IsDownwardEvent D) :
    prob (truncation ν l) D ≤ prob (truncation ν k) D := by
  have hup : IsUpwardEvent (fun S => ¬ D S) := fun A B hAB hA hB => hA (hdown A B hAB hB)
  have hle := prob_truncation_mono_upward hSD hLC hprob hSR hkl hk hl hup
  have h1 := prob_add_prob_not (isProbMeasure_truncation hprob hk) D
  have h2 := prob_add_prob_not (isProbMeasure_truncation hprob hl) D
  linarith

/-- Stochastic dominance comparison for downward events conditioned on `|S| ≥ n`:
`P_ν[D | |S| ≥ n] ≤ P_ν[D | |S| = n]`, proved from Theorem 2.10 (`thm:stochDom`) and no internal
zeros (`SRRankSeqLogConcave`). -/
theorem prob_cond_ge_le_truncation_downward (hSD : Theorem_2_10_Statement)
    (hLC : SRRankSeqLogConcave)
    {ν : Finset ι → ℝ} (hprob : IsProbMeasure ν) (hSR : IsStronglyRayleigh ν)
    {n : ℕ} (hn : 0 < rankSeq ν n) {D : Finset ι → Prop} (hdown : IsDownwardEvent D) :
    prob (cond ν fun S => n ≤ S.card) D ≤ prob (truncation ν n) D := by
  have hge_pos : 0 < prob ν (fun S => n ≤ S.card) :=
    lt_of_lt_of_le hn (prob_mono hprob fun S hS => le_of_eq hS.symm)
  rw [prob_cond_eq_div, div_le_iff₀ hge_pos]
  let M := Fintype.card ι
  have hnum : prob ν (fun S => D S ∧ n ≤ S.card) =
      ∑ k ∈ Icc n M, prob ν (fun S => (D S ∧ n ≤ S.card) ∧ S.card = k) :=
    prob_eq_sum_card ν _ (Icc n M) fun S hS => mem_Icc.mpr ⟨hS.2, card_le_univ S⟩
  have hden : prob ν (fun S => n ≤ S.card) =
      ∑ k ∈ Icc n M, prob ν (fun S => n ≤ S.card ∧ S.card = k) :=
    prob_eq_sum_card ν _ (Icc n M) fun S hS => mem_Icc.mpr ⟨hS, card_le_univ S⟩
  rw [hnum, hden, mul_sum]
  refine sum_le_sum fun k hk => ?_
  have hnk : n ≤ k := (mem_Icc.mp hk).1
  have h1 : prob ν (fun S => (D S ∧ n ≤ S.card) ∧ S.card = k) =
      prob ν (fun S => D S ∧ S.card = k) :=
    prob_congr fun S _ => ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2 ▸ hnk⟩, h.2⟩⟩
  have h2 : prob ν (fun S => n ≤ S.card ∧ S.card = k) = rankSeq ν k :=
    prob_congr fun S _ => ⟨fun h => h.2, fun h => ⟨h ▸ hnk, h⟩⟩
  rw [h1, h2]
  by_cases hkz : rankSeq ν k = 0
  · have hzero : prob ν (fun S => D S ∧ S.card = k) = 0 := by
      refine le_antisymm ?_ (prob_nonneg hprob _)
      calc
        prob ν (fun S => D S ∧ S.card = k) ≤ rankSeq ν k := prob_mono hprob fun _ h => h.2
        _ = 0 := hkz
    rw [hzero, hkz, mul_zero]
  · have hkpos : 0 < rankSeq ν k := lt_of_le_of_ne (rankSeq_nonneg hprob k) (Ne.symm hkz)
    have hle := prob_truncation_antitone_downward hSD hLC hprob hSR hnk hn hkpos hdown
    have heq : prob ν (fun S => D S ∧ S.card = k) = prob (truncation ν k) D * rankSeq ν k := by
      rw [truncation_eq_cond, prob_cond_eq_div]
      exact (div_mul_cancel₀ _ hkpos.ne').symm
    rw [heq]
    exact mul_le_mul_of_nonneg_right hle hkpos.le

/-- Stochastic dominance comparison for upward events conditioned on `|S| < n`:
`P_ν[E | |S| < n] ≤ P_ν[E | |S| = n]`, proved from Theorem 2.10 (`thm:stochDom`) and no internal
zeros (`SRRankSeqLogConcave`). -/
theorem prob_cond_lt_le_truncation_upward (hSD : Theorem_2_10_Statement)
    (hLC : SRRankSeqLogConcave)
    {ν : Finset ι → ℝ} (hprob : IsProbMeasure ν) (hSR : IsStronglyRayleigh ν)
    {n : ℕ} (hn : 0 < rankSeq ν n) (hlt_pos : 0 < prob ν (fun S => S.card < n))
    {E : Finset ι → Prop} (hup : IsUpwardEvent E) :
    prob (cond ν fun S => S.card < n) E ≤ prob (truncation ν n) E := by
  rw [prob_cond_eq_div, div_le_iff₀ hlt_pos]
  have hnum : prob ν (fun S => E S ∧ S.card < n) =
      ∑ k ∈ range n, prob ν (fun S => (E S ∧ S.card < n) ∧ S.card = k) :=
    prob_eq_sum_card ν _ (range n) fun S hS => mem_range.mpr hS.2
  have hden : prob ν (fun S => S.card < n) =
      ∑ k ∈ range n, prob ν (fun S => S.card < n ∧ S.card = k) :=
    prob_eq_sum_card ν _ (range n) fun S hS => mem_range.mpr hS
  rw [hnum, hden, mul_sum]
  refine sum_le_sum fun k hk => ?_
  have hkn : k < n := mem_range.mp hk
  have h1 : prob ν (fun S => (E S ∧ S.card < n) ∧ S.card = k) =
      prob ν (fun S => E S ∧ S.card = k) :=
    prob_congr fun S _ => ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2 ▸ hkn⟩, h.2⟩⟩
  have h2 : prob ν (fun S => S.card < n ∧ S.card = k) = rankSeq ν k :=
    prob_congr fun S _ => ⟨fun h => h.2, fun h => ⟨h ▸ hkn, h⟩⟩
  rw [h1, h2]
  by_cases hkz : rankSeq ν k = 0
  · have hzero : prob ν (fun S => E S ∧ S.card = k) = 0 := by
      refine le_antisymm ?_ (prob_nonneg hprob _)
      calc
        prob ν (fun S => E S ∧ S.card = k) ≤ rankSeq ν k := prob_mono hprob fun _ h => h.2
        _ = 0 := hkz
    rw [hzero, hkz, mul_zero]
  · have hkpos : 0 < rankSeq ν k := lt_of_le_of_ne (rankSeq_nonneg hprob k) (Ne.symm hkz)
    have hle := prob_truncation_mono_upward hSD hLC hprob hSR hkn.le hkpos hn hup
    have heq : prob ν (fun S => E S ∧ S.card = k) = prob (truncation ν k) E * rankSeq ν k := by
      rw [truncation_eq_cond, prob_cond_eq_div]
      exact (div_mul_cancel₀ _ hkpos.ne').symm
    rw [heq]
    exact mul_le_mul_of_nonneg_right hle hkpos.le

/-- Negative association for one downward event `D` and one upward event `E` depending on disjoint
sets `F_A, F_B`: `P_μ[D] * P_μ[E] ≤ P_μ[D ∧ E]`. -/
theorem prob_mul_le_prob_and_of_NA {μ : Finset ι → ℝ}
    (hprob : IsProbMeasure μ) (hNA : IsNegativelyAssociated μ)
    {F_A F_B : Finset ι} (hdisj : Disjoint F_A F_B)
    {D E : Finset ι → Prop}
    (hD_dep : ∀ A B, A ∩ F_A = B ∩ F_A → (D A ↔ D B))
    (hE_dep : ∀ A B, A ∩ F_B = B ∩ F_B → (E A ↔ E B))
    (hdown : IsDownwardEvent D) (hup : IsUpwardEvent E) :
    prob μ D * prob μ E ≤ prob μ (fun S => D S ∧ E S) := by
  classical
  let f : Finset ι → ℝ := fun S => if D S then 0 else 1
  let g : Finset ι → ℝ := fun S => if E S then 1 else 0
  have hf_dep : DependsOn f F_A := by
    intro A B hAB
    simp only [f, hD_dep A B hAB]
  have hg_dep : DependsOn g F_B := by
    intro A B hAB
    simp only [g, hE_dep A B hAB]
  have hf_inc : IsIncreasing f := by
    intro A B hAB
    simp only [f]
    by_cases hDA : D A
    · by_cases hDB : D B <;> simp [hDA, hDB]
    · have hnotDB : ¬ D B := fun h => hDA (hdown A B hAB h)
      simp [hDA, hnotDB]
  have hg_inc : IsIncreasing g := by
    intro A B hAB
    simp only [g]
    by_cases hEA : E A
    · simp [hEA, hup A B hAB hEA]
    · by_cases hEB : E B <;> simp [hEA, hEB]
  have hna := hNA f g F_A F_B hdisj hf_dep hg_dep hf_inc hg_inc
  have hEf : expect μ f = 1 - prob μ D := by
    have h1 := prob_add_prob_not hprob D
    have h2 : expect μ f = prob μ (fun S => ¬ D S) := by
      simp only [expect, prob, f]
      refine sum_congr rfl fun S _ => ?_
      by_cases h : D S <;> simp [h]
    linarith
  have hEg : expect μ g = prob μ E := by
    simp only [expect, prob, g]
    refine sum_congr rfl fun S _ => ?_
    by_cases h : E S <;> simp [h]
  have hEfg : expect μ (fun S => f S * g S) = prob μ E - prob μ (fun S => D S ∧ E S) := by
    have hsplit : prob μ E = prob μ (fun S => D S ∧ E S) + prob μ (fun S => ¬ D S ∧ E S) := by
      rw [← prob_or_of_disjoint (fun S h => h.2.1 h.1.1)]
      refine prob_congr fun S _ => ?_
      tauto
    have hfg : expect μ (fun S => f S * g S) = prob μ (fun S => ¬ D S ∧ E S) := by
      simp only [expect, prob, f, g]
      refine sum_congr rfl fun S _ => ?_
      by_cases hD : D S <;> by_cases hE : E S <;> simp [hD, hE]
    linarith
  rw [hEf, hEg, hEfg] at hna
  nlinarith

/-- Core second inequality of Lemma 5.4:
`P[A ≤ n_A | A + B = n_A + n_B] = P[B ≥ n_B | A + B = n_A + n_B] ≥ P[A ≤ n_A] * P[B ≥ n_B]`. -/
private lemma lemma_5_4_le_ge
    (hNA : SRNegativelyAssociated) (hProj : SRClosedProjection)
    (hSD : Theorem_2_10_Statement) (hLC : SRRankSeqLogConcave)
    {μ : Finset ι → ℝ} (hprob : IsProbMeasure μ) (hSR : IsStronglyRayleigh μ)
    {F_A F_B : Finset ι} (hdisj : Disjoint F_A F_B) {n_A n_B : ℕ}
    (hpos : 0 < prob μ (fun S => (S ∩ F_A).card + (S ∩ F_B).card = n_A + n_B)) :
    prob (cond μ fun S => (S ∩ F_A).card + (S ∩ F_B).card = n_A + n_B)
      (fun S => (S ∩ F_A).card ≤ n_A) =
    prob (cond μ fun S => (S ∩ F_A).card + (S ∩ F_B).card = n_A + n_B)
      (fun S => n_B ≤ (S ∩ F_B).card) ∧
    prob μ (fun S => (S ∩ F_A).card ≤ n_A) * prob μ (fun S => n_B ≤ (S ∩ F_B).card) ≤
    prob (cond μ fun S => (S ∩ F_A).card + (S ∩ F_B).card = n_A + n_B)
      (fun S => (S ∩ F_A).card ≤ n_A) := by
  let n := n_A + n_B
  let P_eq : Finset ι → Prop := fun S => (S ∩ F_A).card + (S ∩ F_B).card = n
  let D : Finset ι → Prop := fun S => (S ∩ F_A).card ≤ n_A
  let E : Finset ι → Prop := fun S => n_B ≤ (S ∩ F_B).card
  -- Equality `P[A ≤ n_A | A + B = n] = P[B ≥ n_B | A + B = n]`
  have heq : prob (cond μ P_eq) D = prob (cond μ P_eq) E := by
    rw [prob_cond_eq_div, prob_cond_eq_div]
    congr 1
    refine prob_congr fun S _ => ?_
    simp only [D, E, P_eq, n]
    constructor <;> intro h <;> omega
  refine ⟨heq, ?_⟩
  -- Step 1: Negative association gives `P[D ∧ E] ≥ P[D] * P[E] =: α`
  set α := prob μ D * prob μ E
  have hD_down : IsDownwardEvent D := fun A B hAB hB =>
    le_trans (card_le_card (inter_subset_inter_right hAB)) hB
  have hE_up : IsUpwardEvent E := fun A B hAB hA =>
    le_trans hA (card_le_card (inter_subset_inter_right hAB))
  have hna : α ≤ prob μ (fun S => D S ∧ E S) :=
    prob_mul_le_prob_and_of_NA hprob (hNA ι μ hprob hSR) hdisj
      (fun A B hAB => by simp only [D, hAB])
      (fun A B hAB => by simp only [E, hAB])
      hD_down hE_up
  -- Step 2: Partition `{D ∧ E}` into `{D ∧ A + B ≥ n}` and `{E ∧ A + B < n}`
  let Ge : Finset ι → Prop := fun S => n ≤ (S ∩ F_A).card + (S ∩ F_B).card
  let Lt : Finset ι → Prop := fun S => (S ∩ F_A).card + (S ∩ F_B).card < n
  have hsum_ge : α ≤ prob μ (fun S => D S ∧ Ge S) + prob μ (fun S => E S ∧ Lt S) := by
    have hpart : prob μ (fun S => D S ∧ E S) =
        prob μ (fun S => D S ∧ Ge S) + prob μ (fun S => E S ∧ Lt S) := by
      rw [← prob_or_of_disjoint (fun S h => by simp only [Ge, Lt] at h; omega)]
      refine prob_congr fun S _ => ?_
      simp only [D, E, Ge, Lt, n]
      constructor
      · intro ⟨hA, hB⟩
        by_cases hge : n_A + n_B ≤ (S ∩ F_A).card + (S ∩ F_B).card
        · exact Or.inl ⟨hA, hge⟩
        · exact Or.inr ⟨hB, by omega⟩
      · rintro (⟨hA, hge⟩ | ⟨hB, hlt⟩)
        · exact ⟨hA, by omega⟩
        · exact ⟨by omega, hB⟩
    linarith
  -- Step 3: Project `μ` onto `F_A ∪ F_B` so `|S| = A + B` under `ν`
  let ν := projection μ (F_A ∪ F_B)
  have hν_prob : IsProbMeasure ν := isProbMeasure_projection hprob (F_A ∪ F_B)
  have hν_SR : IsStronglyRayleigh ν := hProj ι μ (F_A ∪ F_B) hprob hSR
  have hcard_inter : ∀ S : Finset ι,
      (S ∩ (F_A ∪ F_B)).card = (S ∩ F_A).card + (S ∩ F_B).card := fun S => by
    rw [inter_union_distrib_left, card_union_of_disjoint (hdisj.mono inter_subset_right inter_subset_right)]
  have hD_inter : ∀ S : Finset ι, D (S ∩ (F_A ∪ F_B)) ↔ D S := fun S => by
    simp only [D, inter_assoc, inter_eq_right.mpr subset_union_left]
  have hE_inter : ∀ S : Finset ι, E (S ∩ (F_A ∪ F_B)) ↔ E S := fun S => by
    simp only [E, inter_assoc, inter_eq_right.mpr subset_union_right]
  have hν_rank : rankSeq ν n = prob μ P_eq := by
    rw [rankSeq_projection]
    refine prob_congr fun S _ => by simp only [P_eq, hcard_inter]
  have hν_npos : 0 < rankSeq ν n := hν_rank.symm ▸ hpos
  have htrunc_D : prob (truncation ν n) D = prob (cond μ P_eq) D := by
    rw [truncation_eq_cond, prob_cond_eq_div, prob_cond_eq_div, prob_projection, prob_projection]
    congr 1
    · refine prob_congr fun S _ => by simp only [P_eq, hD_inter, hcard_inter]
    · refine prob_congr fun S _ => by simp only [P_eq, hcard_inter]
  have htrunc_E : prob (truncation ν n) E = prob (cond μ P_eq) E := by
    rw [truncation_eq_cond, prob_cond_eq_div, prob_cond_eq_div, prob_projection, prob_projection]
    congr 1
    · refine prob_congr fun S _ => by simp only [P_eq, hE_inter, hcard_inter]
    · refine prob_congr fun S _ => by simp only [P_eq, hcard_inter]
  -- Step 4: Averaging over `q = P[A + B ≥ n]` and `1 - q = P[A + B < n]`
  let q := prob μ Ge
  have hq_pos : 0 < q := lt_of_lt_of_le hpos (prob_mono hprob fun S hS => le_of_eq hS.symm)
  have hlt_eq : prob μ Lt = 1 - q := by
    have hcomp := prob_add_prob_not hprob Ge
    have hnot : prob μ (fun S => ¬ Ge S) = prob μ Lt :=
      prob_congr fun S _ => by simp only [Ge, Lt]; omega
    linarith
  -- Case split on whether `A + B < n` has positive probability
  by_cases hlt_pos : 0 < prob μ Lt
  · -- General case: `0 < q` and `0 < 1 - q`, so either `P[D ∧ Ge] ≥ α q` or `P[E ∧ Lt] ≥ α (1 - q)`
    have hcases : α * q ≤ prob μ (fun S => D S ∧ Ge S) ∨
        α * (1 - q) ≤ prob μ (fun S => E S ∧ Lt S) := by
      by_contra h
      push Not at h
      linarith
    rcases hcases with h1 | h2
    · have hcond_ge : α ≤ prob (cond ν fun S => n ≤ S.card) D := by
        rw [prob_cond_eq_div, prob_projection, prob_projection]
        have hnum : prob μ (fun S => D (S ∩ (F_A ∪ F_B)) ∧ n ≤ (S ∩ (F_A ∪ F_B)).card) =
            prob μ (fun S => D S ∧ Ge S) :=
          prob_congr fun S _ => by simp only [Ge, hD_inter, hcard_inter]
        have hden : prob μ (fun S => n ≤ (S ∩ (F_A ∪ F_B)).card) = q :=
          prob_congr fun S _ => by simp only [Ge, hcard_inter]
        rw [hnum, hden, le_div_iff₀ hq_pos]
        exact h1
      have hsd := prob_cond_ge_le_truncation_downward hSD hLC hν_prob hν_SR hν_npos hD_down
      rw [htrunc_D] at hsd
      exact le_trans hcond_ge hsd
    · have hν_lt_pos : 0 < prob ν (fun S => S.card < n) := by
        rw [prob_projection]
        have hden : prob μ (fun S => (S ∩ (F_A ∪ F_B)).card < n) = prob μ Lt :=
          prob_congr fun S _ => by simp only [Lt, hcard_inter]
        rwa [hden]
      have hcond_lt : α ≤ prob (cond ν fun S => S.card < n) E := by
        rw [prob_cond_eq_div, prob_projection, prob_projection]
        have hnum : prob μ (fun S => E (S ∩ (F_A ∪ F_B)) ∧ (S ∩ (F_A ∪ F_B)).card < n) =
            prob μ (fun S => E S ∧ Lt S) :=
          prob_congr fun S _ => by simp only [Lt, hE_inter, hcard_inter]
        have hden : prob μ (fun S => (S ∩ (F_A ∪ F_B)).card < n) = prob μ Lt :=
          prob_congr fun S _ => by simp only [Lt, hcard_inter]
        rw [hnum, hden, le_div_iff₀ hlt_pos, hlt_eq]
        exact h2
      have hsd := prob_cond_lt_le_truncation_upward hSD hLC hν_prob hν_SR hν_npos hν_lt_pos hE_up
      rw [htrunc_E, ← heq] at hsd
      exact le_trans hcond_lt hsd
  · -- Special case: `A + B < n` never happens (`prob μ Lt = 0`, hence `q = 1`)
    have hlt_zero : prob μ Lt = 0 := le_antisymm (not_lt.mp hlt_pos) (prob_nonneg hprob Lt)
    have hELt_zero : prob μ (fun S => E S ∧ Lt S) = 0 := by
      refine le_antisymm ?_ (prob_nonneg hprob _)
      calc
        prob μ (fun S => E S ∧ Lt S) ≤ prob μ Lt := prob_mono hprob fun _ h => h.2
        _ = 0 := hlt_zero
    have hq_one : q = 1 := by linarith
    have hcond_ge : α ≤ prob (cond ν fun S => n ≤ S.card) D := by
      rw [prob_cond_eq_div, prob_projection, prob_projection]
      have hnum : prob μ (fun S => D (S ∩ (F_A ∪ F_B)) ∧ n ≤ (S ∩ (F_A ∪ F_B)).card) =
          prob μ (fun S => D S ∧ Ge S) :=
        prob_congr fun S _ => by simp only [Ge, hD_inter, hcard_inter]
      have hden : prob μ (fun S => n ≤ (S ∩ (F_A ∪ F_B)).card) = q :=
        prob_congr fun S _ => by simp only [Ge, hcard_inter]
      rw [hnum, hden, hq_one, div_one]
      linarith
    have hsd := prob_cond_ge_le_truncation_downward hSD hLC hν_prob hν_SR hν_npos hD_down
    rw [htrunc_D] at hsd
    exact le_trans hcond_ge hsd

/-- **Lemma 5.4** (`lem:updowntruncation`, `gurvits.tex:100–127`).

Let `μ` be a strongly Rayleigh probability measure on `2^ι`, let `F_A, F_B` be disjoint subsets
of `ι` with `A = |S ∩ F_A|`, `B = |S ∩ F_B|`, and let `n_A, n_B : ℕ` satisfy
`P[A + B = n_A + n_B] > 0`. Then:
1. `P[A ≥ n_A | A + B = n_A + n_B] = P[B ≤ n_B | A + B = n_A + n_B] ≥ P[A ≥ n_A] * P[B ≤ n_B]`,
2. `P[A ≤ n_A | A + B = n_A + n_B] = P[B ≥ n_B | A + B = n_A + n_B] ≥ P[A ≤ n_A] * P[B ≥ n_B]`.

The proof follows `gurvits.tex:107–127`: negative association (`SRNegativelyAssociated`) on the
disjoint sets `F_A, F_B` lower-bounds `P[A ≤ n_A, A + B ≥ n] + P[B ≥ n_B, A + B < n]`, averaging
over `q = P[A + B ≥ n]` yields one conditional lower bound, and stochastic dominance of truncations
(Theorem 2.10 `Theorem_2_10_Statement` applied to `projection μ (F_A ∪ F_B)` via
`SRClosedProjection`, chained using `HasNoInternalZeros` from `SRRankSeqLogConcave`) compares
conditioning on `A + B ≥ n` or `A + B < n` with conditioning on `A + B = n`. The first pair of
relations follows symmetrically by swapping `(F_A, n_A)` and `(F_B, n_B)`. -/
theorem lemma_5_4
    (hNA : SRNegativelyAssociated) (hProj : SRClosedProjection)
    (hSD : Theorem_2_10_Statement) (hLC : SRRankSeqLogConcave)
    {μ : Finset ι → ℝ} (hprob : IsProbMeasure μ) (hSR : IsStronglyRayleigh μ)
    {F_A F_B : Finset ι} (hdisj : Disjoint F_A F_B) {n_A n_B : ℕ}
    (hpos : 0 < prob μ (fun S => (S ∩ F_A).card + (S ∩ F_B).card = n_A + n_B)) :
    (prob (cond μ fun S => (S ∩ F_A).card + (S ∩ F_B).card = n_A + n_B)
        (fun S => n_A ≤ (S ∩ F_A).card) =
      prob (cond μ fun S => (S ∩ F_A).card + (S ∩ F_B).card = n_A + n_B)
        (fun S => (S ∩ F_B).card ≤ n_B) ∧
      prob μ (fun S => n_A ≤ (S ∩ F_A).card) * prob μ (fun S => (S ∩ F_B).card ≤ n_B) ≤
      prob (cond μ fun S => (S ∩ F_A).card + (S ∩ F_B).card = n_A + n_B)
        (fun S => n_A ≤ (S ∩ F_A).card)) ∧
    (prob (cond μ fun S => (S ∩ F_A).card + (S ∩ F_B).card = n_A + n_B)
        (fun S => (S ∩ F_A).card ≤ n_A) =
      prob (cond μ fun S => (S ∩ F_A).card + (S ∩ F_B).card = n_A + n_B)
        (fun S => n_B ≤ (S ∩ F_B).card) ∧
      prob μ (fun S => (S ∩ F_A).card ≤ n_A) * prob μ (fun S => n_B ≤ (S ∩ F_B).card) ≤
      prob (cond μ fun S => (S ∩ F_A).card + (S ∩ F_B).card = n_A + n_B)
        (fun S => (S ∩ F_A).card ≤ n_A)) := by
  have h2 := lemma_5_4_le_ge hNA hProj hSD hLC hprob hSR hdisj hpos
  have hpos' : 0 < prob μ (fun S => (S ∩ F_B).card + (S ∩ F_A).card = n_B + n_A) := by
    convert hpos using 1
    exact prob_congr fun S _ => by omega
  have h1 := lemma_5_4_le_ge hNA hProj hSD hLC hprob hSR hdisj.symm hpos'
  have hcond_eq :
      cond μ (fun S => (S ∩ F_B).card + (S ∩ F_A).card = n_B + n_A) =
      cond μ (fun S => (S ∩ F_A).card + (S ∩ F_B).card = n_A + n_B) := by
    have hpred : (fun S : Finset ι => (S ∩ F_B).card + (S ∩ F_A).card = n_B + n_A) =
        (fun S : Finset ι => (S ∩ F_A).card + (S ∩ F_B).card = n_A + n_B) := by
      funext S; exact propext (by omega)
    rw [hpred]
  rw [hcond_eq] at h1
  exact ⟨⟨h1.1.symm, by rw [mul_comm, ← h1.1]; exact h1.2⟩, h2⟩

end SRHelpers

end MetricTSP
