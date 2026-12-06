module

public import MetricTSP.TwoOneOne.Defs
public import MetricTSP.GoodEdges.Defs

import MetricTSP.TwoOneOne.LemmaA1Core
import MetricTSP.TwoOneOne.SRCond
import MetricTSP.TwoOneOne.Lemma521
import MetricTSP.GoodEdges.Lemma515
import MetricTSP.Hierarchy.Basic
import MetricTSP.Prelim.StronglyRayleigh
import MetricTSP.Gurvits.UpDownTruncation
import MetricTSP.MaxFlow.SRBounds
import MetricTSP.Cited.Proofs.StronglyRayleigh
import MetricTSP.Cited.Proofs.MaxEntropy
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Lemma A.1 (`lem:<=1211good`)

Formalization of **Lemma A.1** (`lem:<=1211good`, `probabilistic-app.tex:134–176`):
for a (2-2) good half top edge bundle `e = (u, v)` in a degree cut `S ∈ ℋ`, with degree
partitioning `(A, B, C)` of `δ(u)` and `V = δ(v) \ e`, if `0 < ε_{1/2} ≤ 0.001`,
`12 ε_{1/1} ≤ ε_{1/2}`, `ε_η ≤ ε_{1/2}^2`, `x(e ∩ B) ≤ ε_{1/2}`, and
`P_μ[(A \ e)_T + V_T ≤ 1] ≥ 5 ε_{1/2}`, then `e` is 2-1-1 happy with respect to `u` with
probability at least `0.005 ε_{1/2}^2`.

Departure from the paper:
1. At `probabilistic-app.tex:144–158`, both displayed inequalities misprint `- P[C_T = 0]` for
   `- P[C_T ≥ 1]` (while substituting the upper bound `2 ε_{1/1} + ε_η` on `P[C_T ≥ 1]`). We
   condition in order `u, v trees → C_T = 0 → u ∪ v tree`, using union bounds with `P[C_T ≥ 1]`
   for the first two steps and negative association (`prob_card_le_cond_isTreeOn_union_ge`) for
   the third. See `corrections/paper.md`, "Lemma A.1, the term `P[C_T ≥ 1]`".
2. Final conditional-count bound (`probabilistic-app.tex:171`): the paper asserts the impossible
   probability bound `P_ν[A_T ≥ 1 | A_T + B_T + V_T = 3] ≥ 3.02`. We derive the valid asymmetric
   bounds under `τ = truncation (projection ν (A ∪ B ∪ V)) 3` using `P_ν[A_T ≥ 1] ≥ P_ν[(e ∩ A)_T = 1] ≥ 0.997`
   and Hoeffding's Theorem 2.15 (`bs_prob_le_one_of_mean_le`, giving `P_ν[A_T ≤ 1] ≥ 0.434`), then
   apply `lemma_5_4` and `logConcave_mid_of_asymm_bounds` to obtain
   `P_τ[A_T = 1 | A_T + B_T = 2] ≥ 0.47 ε_{1/2}`, giving `0.498 * 0.2 * 0.12 * 0.47 = 0.00561 > 0.005`.
   See `corrections/paper.md`, "Lemma A.1, the conditional bound on `A_T`".
-/

public section

namespace MetricTSP

open Finset TwoOneOne

/-! ### Private helpers to keep `lemma_A_1_of_balanced` modular and fast -/

private lemma cut_union_sub_U'_C {V : Type} [DecidableEq V]
    {E : Finset (Sym2 V)} {u v : Finset V} {A B C eB : Finset (Sym2 V)}
    (huv : Disjoint u v) (heB_eq : eB = cut E u ∩ cut E v)
    (hunion : (A ∪ B) ∪ C = cut E u) :
    cut E (u ∪ v) ⊆ (((A \ eB) ∪ (B \ eB)) ∪ (cut E v \ eB)) ∪ C := by
  intro e he
  induction e using Sym2.ind with
  | _ a b =>
    rw [mem_cut] at he
    have hor : s(a, b) ∈ cut E u \ eB ∨ s(a, b) ∈ cut E v \ eB := by
      rcases he.2 with ⟨ha, hb⟩ | ⟨hb, ha⟩
      · rcases mem_union.mp ha with hau | hav
        · refine Or.inl (mem_sdiff.mpr ⟨mem_cut.mpr ⟨he.1, Or.inl ⟨hau, fun h => hb (mem_union_left v h)⟩⟩, ?_⟩)
          rw [heB_eq, mem_inter]; rintro ⟨_, hv_e⟩
          rcases (mem_cut.mp hv_e).2 with ⟨h1, _⟩ | ⟨h2, _⟩
          · exact Finset.disjoint_left.mp huv hau h1
          · exact hb (mem_union_right u h2)
        · refine Or.inr (mem_sdiff.mpr ⟨mem_cut.mpr ⟨he.1, Or.inl ⟨hav, fun h => hb (mem_union_right u h)⟩⟩, ?_⟩)
          rw [heB_eq, mem_inter]; rintro ⟨hu_e, _⟩
          rcases (mem_cut.mp hu_e).2 with ⟨h1, _⟩ | ⟨h2, _⟩
          · exact Finset.disjoint_right.mp huv hav h1
          · exact hb (mem_union_left v h2)
      · rcases mem_union.mp hb with hbu | hbv
        · refine Or.inl (mem_sdiff.mpr ⟨mem_cut.mpr ⟨he.1, Or.inr ⟨hbu, fun h => ha (mem_union_left v h)⟩⟩, ?_⟩)
          rw [heB_eq, mem_inter]; rintro ⟨_, hv_e⟩
          rcases (mem_cut.mp hv_e).2 with ⟨h1, _⟩ | ⟨h2, _⟩
          · exact ha (mem_union_right u h1)
          · exact Finset.disjoint_left.mp huv hbu h2
        · refine Or.inr (mem_sdiff.mpr ⟨mem_cut.mpr ⟨he.1, Or.inr ⟨hbv, fun h => ha (mem_union_right u h)⟩⟩, ?_⟩)
          rw [heB_eq, mem_inter]; rintro ⟨hu_e, _⟩
          rcases (mem_cut.mp hu_e).2 with ⟨h1, _⟩ | ⟨h2, _⟩
          · exact ha (mem_union_left v h1)
          · exact Finset.disjoint_right.mp huv hbv h2
    rcases hor with hu' | hv'
    · rcases mem_sdiff.mp hu' with ⟨heu, hne⟩
      rw [← hunion, mem_union, mem_union] at heu
      rcases heu with (hA | hB) | hC
      · exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_sdiff.mpr ⟨hA, hne⟩)))
      · exact mem_union_left _ (mem_union_left _ (mem_union_right _ (mem_sdiff.mpr ⟨hB, hne⟩)))
      · exact mem_union_right _ hC
    · exact mem_union_left _ (mem_union_right _ hv')

private lemma lemma_A_1_prob_AV_le2 {V : Type} [Fintype V] [DecidableEq V]
    {x₀ : Sym2 V → ℝ} {u₀ v₀ : V} {ε_η ε₁₁ ε₁₂ : ℝ}
    {H : Hierarchy x₀ u₀ v₀ ε_η} {μ : Finset (Sym2 V) → ℝ}
    {u v : Finset V} {A C : Finset (Sym2 V)}
    (hE : ∀ e ∈ H.E, ¬ e.IsDiag) (hprob : IsProbMeasure μ)
    (hε₁₂_pos : 0 < ε₁₂) (hε₁₁ : 12 * ε₁₁ ≤ ε₁₂) (hη_small : ε_η ≤ ε₁₂ / 1000)
    (hu : u ∈ H.cuts) (hv : v ∈ H.cuts) (huv : Disjoint u v)
    (hdisj_AV : Disjoint A (cut H.E v \ H.topBundle u v))
    (hC_le : ∑ e ∈ C, x₀ e ≤ 2 * ε₁₁ + ε_η)
    (hP1_ge : 1 - ε_η ≤ prob μ (fun T => IsTreeOn H.E u T ∧ IsTreeOn H.E v T))
    (hP1_pos : 0 < prob μ (fun T => IsTreeOn H.E u T ∧ IsTreeOn H.E v T))
    (hTree1 : IsSpanningTreeDist H.E (cond μ fun T => IsTreeOn H.E u T ∧ IsTreeOn H.E v T))
    (hP2_ge : 1 - ∑ e ∈ C, x₀ e ≤
      prob (cond μ fun T => IsTreeOn H.E u T ∧ IsTreeOn H.E v T) (fun T => (C ∩ T).card = 0))
    (hP2_pos : 0 <
      prob (cond μ fun T => IsTreeOn H.E u T ∧ IsTreeOn H.E v T) (fun T => (C ∩ T).card = 0))
    (hTree2 : IsSpanningTreeDist H.E
      (cond (cond μ fun T => IsTreeOn H.E u T ∧ IsTreeOn H.E v T) (fun T => (C ∩ T).card = 0)))
    (hSR2 : IsStronglyRayleigh
      (cond (cond μ fun T => IsTreeOn H.E u T ∧ IsTreeOn H.E v T) (fun T => (C ∩ T).card = 0)))
    (hμ₂_trees : ∀ T,
      cond (cond μ fun T => IsTreeOn H.E u T ∧ IsTreeOn H.E v T) (fun T => (C ∩ T).card = 0) T ≠ 0 →
      IsTreeOn H.E u T ∧ IsTreeOn H.E v T)
    (hP3_pos : 0 <
      prob (cond (cond μ fun T => IsTreeOn H.E u T ∧ IsTreeOn H.E v T) (fun T => (C ∩ T).card = 0))
        (IsTreeOn H.E (u ∪ v)))
    (hν_eB1 : ∀ T,
      cond (cond (cond μ fun T => IsTreeOn H.E u T ∧ IsTreeOn H.E v T) (fun T => (C ∩ T).card = 0))
        (IsTreeOn H.E (u ∪ v)) T ≠ 0 → (H.topBundle u v ∩ T).card = 1)
    (hAV_le1 : 5 * ε₁₂ ≤
      prob μ (fun T => ((A \ H.topBundle u v) ∩ T).card +
        ((cut H.E v \ H.topBundle u v) ∩ T).card ≤ 1)) :
    (48 / 10 : ℝ) * ε₁₂ ≤
      prob (cond (cond (cond μ fun T => IsTreeOn H.E u T ∧ IsTreeOn H.E v T)
        (fun T => (C ∩ T).card = 0)) (IsTreeOn H.E (u ∪ v)))
        (fun T => ((A ∪ (cut H.E v \ H.topBundle u v)) ∩ T).card ≤ 2) := by
  let eB := H.topBundle u v
  let A' := A \ eB
  let Vset := cut H.E v \ eB
  let μ₁ := cond μ fun T => IsTreeOn H.E u T ∧ IsTreeOn H.E v T
  let μ₂ := cond μ₁ fun T => (C ∩ T).card = 0
  let ν := cond μ₂ (IsTreeOn H.E (u ∪ v))
  have hTree_ν : IsSpanningTreeDist H.E ν := isSpanningTreeDist_cond hTree2 hP3_pos
  have hdisj_A'V : Disjoint A' Vset := hdisj_AV.mono_left sdiff_subset
  have hμ₁_le1 : 5 * ε₁₂ - ε_η ≤ prob μ₁ (fun T => ((A' ∪ Vset) ∩ T).card ≤ 1) := by
    have hcard_eq : ∀ T, ((A' ∪ Vset) ∩ T).card = (A' ∩ T).card + (Vset ∩ T).card := fun T => by
      rw [union_inter_distrib_right,
        card_union_of_disjoint (hdisj_A'V.mono inter_subset_left inter_subset_left)]
    have hAV_eq : prob μ (fun T => ((A' ∪ Vset) ∩ T).card ≤ 1) =
        prob μ (fun T => (A' ∩ T).card + (Vset ∩ T).card ≤ 1) :=
      prob_congr fun T _ => by rw [hcard_eq]
    have hsub := prob_card_le_sub_prob_not hprob (fun T => ((A' ∪ Vset) ∩ T).card ≤ 1)
      (fun T => IsTreeOn H.E u T ∧ IsTreeOn H.E v T)
    have hcond_ge := prob_cond_ge_prob_and hprob
      (P := fun T => ((A' ∪ Vset) ∩ T).card ≤ 1) hP1_pos
    have hnot := prob_add_prob_not hprob (fun T => IsTreeOn H.E u T ∧ IsTreeOn H.E v T)
    linarith only [hAV_le1, hAV_eq, hsub, hcond_ge, hnot, hP1_ge]
  have hμ₂_le1 : (48 / 10 : ℝ) * ε₁₂ ≤ prob μ₂ (fun T => ((A' ∪ Vset) ∩ T).card ≤ 1) := by
    have hsub := prob_card_le_sub_prob_not hTree1.1 (fun T => ((A' ∪ Vset) ∩ T).card ≤ 1)
      (fun T => (C ∩ T).card = 0)
    have hcond_ge := prob_cond_ge_prob_and hTree1.1
      (P := fun T => ((A' ∪ Vset) ∩ T).card ≤ 1) hP2_pos
    have hnot := prob_add_prob_not hTree1.1 (fun T => (C ∩ T).card = 0)
    linarith only [hμ₁_le1, hsub, hcond_ge, hnot, hP2_ge, hC_le, hε₁₁, hη_small, hε₁₂_pos]
  have hν_le1 : prob μ₂ (fun T => ((A' ∪ Vset) ∩ T).card ≤ 1) ≤
      prob ν (fun T => ((A' ∪ Vset) ∩ T).card ≤ 1) :=
    prob_card_le_cond_isTreeOn_union_ge hE hTree2 hSR2 (H.nonempty u hu) (H.nonempty v hv) huv
      hμ₂_trees hP3_pos
      (Finset.disjoint_union_left.mpr ⟨disjoint_sdiff_self_left, disjoint_sdiff_self_left⟩) 1
  have hν_imp : prob ν (fun T => ((A' ∪ Vset) ∩ T).card ≤ 1) ≤
      prob ν (fun T => ((A ∪ Vset) ∩ T).card ≤ 2) := by
    have hcongr : prob ν (fun T => ((A' ∪ Vset) ∩ T).card ≤ 1) =
        prob ν (fun T => ((A' ∪ Vset) ∩ T).card ≤ 1 ∧ (eB ∩ T).card = 1) :=
      prob_congr fun T hT => by simp [eB, hν_eB1 T hT]
    rw [hcongr]
    refine prob_mono hTree_ν.1 fun T ⟨h1, heB1⟩ => ?_
    have hcov : (A' ∪ Vset) ∪ (A ∩ eB) = A ∪ Vset := by
      calc (A \ eB ∪ Vset) ∪ (A ∩ eB) = (A \ eB ∪ A ∩ eB) ∪ Vset := by ac_rfl
        _ = A ∪ Vset := by rw [sdiff_union_inter]
    have hcard_le : ((A ∪ Vset) ∩ T).card ≤ ((A' ∪ Vset) ∩ T).card + ((A ∩ eB) ∩ T).card := by
      rw [← hcov, union_inter_distrib_right]; exact card_union_le _ _
    have heBA_le1 : ((A ∩ eB) ∩ T).card ≤ 1 :=
      le_trans (card_le_card (inter_subset_inter_right inter_subset_right)) (le_of_eq heB1)
    omega
  linarith only [hμ₂_le1, hν_le1, hν_imp]

private lemma lemma_A_1_chain_happy {V : Type} [Fintype V] [DecidableEq V]
    {x₀ : Sym2 V → ℝ} {u₀ v₀ : V} {ε_η ε₁₁ ε₁₂ : ℝ}
    {H : Hierarchy x₀ u₀ v₀ ε_η} {μ : Finset (Sym2 V) → ℝ}
    {u v : Finset V} {A B C : Finset (Sym2 V)}
    (hE : ∀ e ∈ H.E, ¬ e.IsDiag) (hTree_μ : IsSpanningTreeDist H.E μ)
    (hε₁₂_pos : 0 < ε₁₂) (hε₁₂ : ε₁₂ ≤ 1 / 1000)
    (hε₁₁ : 12 * ε₁₁ ≤ ε₁₂) (hη_small : ε_η ≤ ε₁₂ / 1000)
    (hu : u ∈ H.cuts) (hv : v ∈ H.cuts) (huv : Disjoint u v)
    (heB_sub_v : H.topBundle u v ⊆ cut H.E v)
    (hP1_ge : 1 - ε_η ≤ prob μ (fun T => IsTreeOn H.E u T ∧ IsTreeOn H.E v T))
    (hP1_pos : 0 < prob μ (fun T => IsTreeOn H.E u T ∧ IsTreeOn H.E v T))
    (hTree1 : IsSpanningTreeDist H.E (cond μ fun T => IsTreeOn H.E u T ∧ IsTreeOn H.E v T))
    (hP2_ge : 1 - (2 * ε₁₁ + ε_η) ≤
      prob (cond μ fun T => IsTreeOn H.E u T ∧ IsTreeOn H.E v T) (fun T => (C ∩ T).card = 0))
    (hP2_pos : 0 <
      prob (cond μ fun T => IsTreeOn H.E u T ∧ IsTreeOn H.E v T) (fun T => (C ∩ T).card = 0))
    (hP3_ge : 1 / 2 - ε₁₂ - 2 * ε₁₁ - 2 * ε_η ≤
      prob (cond (cond μ fun T => IsTreeOn H.E u T ∧ IsTreeOn H.E v T) (fun T => (C ∩ T).card = 0))
        (IsTreeOn H.E (u ∪ v)))
    (hν_good : (2 / 10 : ℝ) * ε₁₂ * (12 / 100) * ((47 / 100) * ε₁₂) ≤
      prob (cond (cond (cond μ fun T => IsTreeOn H.E u T ∧ IsTreeOn H.E v T)
        (fun T => (C ∩ T).card = 0)) (IsTreeOn H.E (u ∪ v)))
        (fun T => (A ∩ T).card = 1 ∧ (B ∩ T).card = 1 ∧
          ((cut H.E v \ H.topBundle u v) ∩ T).card = 1)) :
    (5 / 1000 : ℝ) * ε₁₂ ^ 2 ≤ prob211Happy H μ A B C u v := by
  let P1 : Finset (Sym2 V) → Prop := fun T => IsTreeOn H.E u T ∧ IsTreeOn H.E v T
  let P2 : Finset (Sym2 V) → Prop := fun T => (C ∩ T).card = 0
  let P3 : Finset (Sym2 V) → Prop := fun T => IsTreeOn H.E (u ∪ v) T
  let μ₁ := cond μ P1
  let μ₂ := cond μ₁ P2
  let ν := cond μ₂ P3
  have hP12_eq : prob μ (fun T => P2 T ∧ P1 T) = prob μ P1 * prob μ₁ P2 := by
    have hcomm : prob μ (fun T => P2 T ∧ P1 T) = prob μ (fun T => P1 T ∧ P2 T) :=
      prob_congr fun _ _ => and_comm
    rw [hcomm, prob_and_eq_mul_cond hP1_pos]
  have hP12_pos : 0 < prob μ (fun T => P2 T ∧ P1 T) := by
    rw [hP12_eq]; exact mul_pos hP1_pos hP2_pos
  have hμ₂_eq : μ₂ = cond μ (fun T => P2 T ∧ P1 T) := cond_cond hP12_pos hTree_μ.1
  have hP123_eq : prob μ (fun T => P3 T ∧ (P2 T ∧ P1 T)) =
      prob μ P1 * prob μ₁ P2 * prob μ₂ P3 := by
    have hcomm : prob μ (fun T => P3 T ∧ (P2 T ∧ P1 T)) =
        prob μ (fun T => (P2 T ∧ P1 T) ∧ P3 T) := prob_congr fun _ _ => and_comm
    rw [hcomm, prob_and_eq_mul_cond hP12_pos, ← hμ₂_eq, hP12_eq]
  have hP123_ge : (498 / 1000 : ℝ) ≤ prob μ (fun T => P3 T ∧ (P2 T ∧ P1 T)) := by
    rw [hP123_eq]
    have h12 := mul_le_mul hP1_ge hP2_ge (by linarith only [hε₁₁, hη_small, hε₁₂])
      (by linarith only [hP1_ge, hη_small, hε₁₂])
    have h123 := mul_le_mul h12 hP3_ge (by linarith only [hε₁₁, hη_small, hε₁₂])
      (mul_nonneg (prob_nonneg hTree_μ.1 _) (prob_nonneg hTree1.1 _))
    have ha : 9998 / 10000 ≤ (1 - ε_η) * (1 - (2 * ε₁₁ + ε_η)) := by
      nlinarith only [hε₁₁, hη_small, hε₁₂]
    have hb : 4988 / 10000 ≤ 1 / 2 - ε₁₂ - 2 * ε₁₁ - 2 * ε_η := by
      linarith only [hε₁₁, hη_small, hε₁₂]
    nlinarith only [h123, ha, hb]
  have hP123_pos : 0 < prob μ (fun T => P3 T ∧ (P2 T ∧ P1 T)) := by linarith only [hP123_ge]
  have hν_eq_all : ν = cond μ (fun T => P3 T ∧ (P2 T ∧ P1 T)) := by
    change cond μ₂ P3 = _; rw [hμ₂_eq]; exact cond_cond hP123_pos hTree_μ.1
  have hhappy_ge :
      prob μ (fun T => P3 T ∧ (P2 T ∧ P1 T)) *
        prob ν (fun T => (A ∩ T).card = 1 ∧ (B ∩ T).card = 1 ∧
          ((cut H.E v \ H.topBundle u v) ∩ T).card = 1) ≤
      prob211Happy H μ A B C u v := by
    rw [hν_eq_all, prob_cond_eq_div, mul_div_cancel₀ _ (ne_of_gt hP123_pos)]
    have hcongr : prob μ (fun T =>
        ((A ∩ T).card = 1 ∧ (B ∩ T).card = 1 ∧ ((cut H.E v \ H.topBundle u v) ∩ T).card = 1) ∧
          (P3 T ∧ P2 T ∧ P1 T)) =
        prob μ (fun T =>
          ((A ∩ T).card = 1 ∧ (B ∩ T).card = 1 ∧ ((cut H.E v \ H.topBundle u v) ∩ T).card = 1) ∧
            (P3 T ∧ P2 T ∧ P1 T) ∧ IsSpanningTree H.E T) :=
      prob_congr fun T hT => by simp [hTree_μ.2 T hT]
    rw [hcongr]
    refine prob_mono hTree_μ.1 fun T ⟨⟨hA1, hB1, hV1⟩, ⟨huvT, hC0, huT, hvT⟩, hsp⟩ => ?_
    have heB1 : (H.topBundle u v ∩ T).card = 1 :=
      (bundle_card_le_one_and_isTreeOn_union_iff hE hsp (H.nonempty u hu) (H.nonempty v hv)
        huv huT hvT).2.mp huvT
    have hV2 : (cut H.E v ∩ T).card = 2 := by
      have hcov : (cut H.E v \ H.topBundle u v) ∪ H.topBundle u v = cut H.E v :=
        sdiff_union_of_subset heB_sub_v
      rw [← hcov, union_inter_distrib_right,
        card_union_of_disjoint (disjoint_sdiff_self_left.mono inter_subset_left inter_subset_left),
        hV1, heB1]
    exact ⟨hA1, hB1, hC0, hV2, huT, hvT⟩
  have hfinal := mul_le_mul hP123_ge hν_good (by positivity) (by linarith only [hP123_ge])
  nlinarith only [hhappy_ge, hfinal, hε₁₂_pos]

/-! ### Lemma A.1 (`lem:<=1211good`) -/

/-- Symmetric balanced-partition version of Lemma A.1 (`lem:<=1211good`), taking the `≤ 2`
half of Lemma 5.15 as an explicit hypothesis so it applies to any `IsBalancedCutPartition`. See
`corrections/paper.md`, "Lemma A.1, the term `P[C_T ≥ 1]`" and "Lemma A.1, the conditional bound
on `A_T`". -/
theorem lemma_A_1_of_balanced {V : Type} [Fintype V] [DecidableEq V]
    {x₀ : Sym2 V → ℝ} {u₀ v₀ : V} {ε_η ε₁₁ ε₁₂ : ℝ}
    {H : Hierarchy x₀ u₀ v₀ ε_η} {μ : Finset (Sym2 V) → ℝ}
    {u v : Finset V} {A B C : Finset (Sym2 V)}
    (hx₀ : IsHeldKarpFeasible x₀)
    (hμ : IsMaxEntropyDist H.E x₀ μ)
    (hε₁₂_pos : 0 < ε₁₂) (hε₁₂ : ε₁₂ ≤ 1 / 1000)
    (_hε₁₁_nn : 0 ≤ ε₁₁) (hε₁₁ : 12 * ε₁₁ ≤ ε₁₂)
    (_hε_η_nn : 0 ≤ ε_η) (hε_η : ε_η ≤ ε₁₂ ^ 2)
    (hu : u ∈ H.cuts) (hv : v ∈ H.cuts) (huv : Disjoint u v)
    (hpart : IsBalancedCutPartition H ε₁₁ u A B C)
    (hhalf : IsHalfEdge H ε₁₂ u v)
    (h515 : (4 / 10 : ℝ) * ε₁₂ ≤
      prob (cond μ fun T => IsTreeOn H.E u T ∧ IsTreeOn H.E v T)
        (fun T => ((cut H.E u \ H.topBundle u v) ∩ T).card +
          ((cut H.E v \ H.topBundle u v) ∩ T).card ≤ 2))
    (heBB : ∑ e ∈ B ∩ H.topBundle u v, x₀ e ≤ ε₁₂)
    (hAV_le1 : 5 * ε₁₂ ≤
      prob μ (fun T => ((A \ H.topBundle u v) ∩ T).card +
        ((cut H.E v \ H.topBundle u v) ∩ T).card ≤ 1)) :
    (5 / 1000 : ℝ) * ε₁₂ ^ 2 ≤ prob211Happy H μ A B C u v := by
  have hE : ∀ e ∈ H.E, ¬ e.IsDiag := fun _ he => H.mem_E_not_isDiag he
  have hSR_μ : IsStronglyRayleigh μ := maxEntropyIsSR V H.E x₀ μ hE hμ
  have hη_small : ε_η ≤ ε₁₂ / 1000 := by nlinarith only [hε₁₂_pos, hε₁₂, hε_η]
  let eB : Finset (Sym2 V) := H.topBundle u v
  let A' : Finset (Sym2 V) := A \ eB
  let B' : Finset (Sym2 V) := B \ eB
  let Vset : Finset (Sym2 V) := cut H.E v \ eB
  let eBA : Finset (Sym2 V) := A ∩ eB
  let eBB : Finset (Sym2 V) := B ∩ eB
  have heB_eq : eB = cut H.E u ∩ cut H.E v :=
    (cut_inter_cut_eq_edgesBetween_of_disjoint H.E huv).symm
  have heB_sub_u : eB ⊆ cut H.E u := heB_eq ▸ inter_subset_left
  have heB_sub_v : eB ⊆ cut H.E v := heB_eq ▸ inter_subset_right
  have hA_sub_E : A ⊆ H.E := hpart.A_subset.trans (cut_subset H.E u)
  have hB_sub_E : B ⊆ H.E := hpart.B_subset.trans (cut_subset H.E u)
  have hC_sub_E : C ⊆ H.E := hpart.C_subset.trans (cut_subset H.E u)
  have hV_sub_E : Vset ⊆ H.E := sdiff_subset.trans (cut_subset H.E v)
  have heB_sub_E : eB ⊆ H.E := heB_sub_u.trans (cut_subset H.E u)
  have hdisj_AV : Disjoint A Vset := by
    rw [Finset.disjoint_left]; intro e heA heV
    exact (mem_sdiff.mp heV).2 (heB_eq ▸ mem_inter.mpr ⟨hpart.A_subset heA, (mem_sdiff.mp heV).1⟩)
  have hdisj_BV : Disjoint B Vset := by
    rw [Finset.disjoint_left]; intro e heB' heV
    exact (mem_sdiff.mp heV).2 (heB_eq ▸ mem_inter.mpr ⟨hpart.B_subset heB', (mem_sdiff.mp heV).1⟩)
  have hdisj_CV : Disjoint C Vset := by
    rw [Finset.disjoint_left]; intro e heC heV
    exact (mem_sdiff.mp heV).2 (heB_eq ▸ mem_inter.mpr ⟨hpart.C_subset heC, (mem_sdiff.mp heV).1⟩)
  have hdisj_cut_u_uv : Disjoint (cut H.E u) (edgesIn H.E u ∪ edgesIn H.E v) :=
    Finset.disjoint_union_right.mpr
      ⟨disjoint_cut_edgesIn_self H.E u, disjoint_cut_edgesIn_of_disjoint H.E huv⟩
  have hdisj_cut_v_uv : Disjoint (cut H.E v) (edgesIn H.E u ∪ edgesIn H.E v) :=
    Finset.disjoint_union_right.mpr
      ⟨disjoint_cut_edgesIn_of_disjoint H.E huv.symm, disjoint_cut_edgesIn_self H.E v⟩
  have hdisj_A'_euv : Disjoint A' (edgesIn H.E (u ∪ v)) := by
    rw [edgesIn_union_of_disjoint H.E huv]
    exact Finset.disjoint_union_right.mpr
      ⟨hdisj_cut_u_uv.mono_left (sdiff_subset.trans hpart.A_subset), disjoint_sdiff_self_left⟩
  have hdisj_B'_euv : Disjoint B' (edgesIn H.E (u ∪ v)) := by
    rw [edgesIn_union_of_disjoint H.E huv]
    exact Finset.disjoint_union_right.mpr
      ⟨hdisj_cut_u_uv.mono_left (sdiff_subset.trans hpart.B_subset), disjoint_sdiff_self_left⟩
  have hdisj_V_euv : Disjoint Vset (edgesIn H.E (u ∪ v)) := by
    rw [edgesIn_union_of_disjoint H.E huv]
    exact Finset.disjoint_union_right.mpr
      ⟨hdisj_cut_v_uv.mono_left sdiff_subset, disjoint_sdiff_self_left⟩
  -- LP weight bounds.
  have hx_nonneg : ∀ e, 0 ≤ x₀ e := fun e => hx₀.2.2.1 e
  have hcut_u_le : ∑ e ∈ cut H.E u, x₀ e ≤ 2 + ε_η := H.nearMinCut u hu
  have hcut_v_ge : 2 ≤ ∑ e ∈ cut H.E v, x₀ e := H.two_le_cut_of_isHeldKarpFeasible hx₀ hv
  have hcut_v_le : ∑ e ∈ cut H.E v, x₀ e ≤ 2 + ε_η := H.nearMinCut v hv
  have hxe_lo : 1 / 2 - ε₁₂ ≤ ∑ e ∈ eB, x₀ e := by
    have := (abs_le.mp hhalf).1; dsimp only [Hierarchy.bundleWeight] at this; linarith only [this]
  have hxe_hi : ∑ e ∈ eB, x₀ e ≤ 1 / 2 + ε₁₂ := by
    have := (abs_le.mp hhalf).2; dsimp only [Hierarchy.bundleWeight] at this; linarith only [this]
  have hA_ge : 1 - ε₁₁ ≤ ∑ e ∈ A, x₀ e := hpart.weight_A_ge
  have hB_ge : 1 - ε₁₁ ≤ ∑ e ∈ B, x₀ e := hpart.weight_B_ge
  have hAC_le : (∑ e ∈ A, x₀ e) + ∑ e ∈ C, x₀ e ≤ 1 + ε₁₁ + ε_η := hpart.weight_A_add_C_le hu
  have hBC_le : (∑ e ∈ B, x₀ e) + ∑ e ∈ C, x₀ e ≤ 1 + ε₁₁ + ε_η := hpart.weight_B_add_C_le hu
  have hC_le : ∑ e ∈ C, x₀ e ≤ 2 * ε₁₁ + ε_η := hpart.weight_C_le hu
  have hV_w : ∑ e ∈ Vset, x₀ e = (∑ e ∈ cut H.E v, x₀ e) - ∑ e ∈ eB, x₀ e := by
    have h : (∑ e ∈ cut H.E v \ eB, x₀ e) + ∑ e ∈ eB, x₀ e = ∑ e ∈ cut H.E v, x₀ e := by
      rw [← sum_union disjoint_sdiff_self_left, sdiff_union_of_subset heB_sub_v]
    linarith only [h]
  -- Step 1: Condition `μ` on `{u, v are trees}` (`μ₁`), then `C_T = 0` (`μ₂`), then `u ∪ v tree` (`ν`).
  let μ₁ := cond μ fun T => IsTreeOn H.E u T ∧ IsTreeOn H.E v T
  obtain ⟨hP1_ge, hTree1, hSR1, hExp1_raw⟩ :=
    sr_cond_two_trees H hx₀ hμ.1 hμ.2.1 hSR_μ hu hv huv (by linarith only [hη_small, hε₁₂])
  have hExp1 : ∀ F : Finset (Sym2 V), F ⊆ H.E → Disjoint F (edgesIn H.E u ∪ edgesIn H.E v) →
      (∑ e ∈ F, x₀ e) - ε_η ≤ expect μ₁ (fun T => ((F ∩ T).card : ℝ)) ∧
        expect μ₁ (fun T => ((F ∩ T).card : ℝ)) ≤ ∑ e ∈ F, x₀ e := fun F hFE hFuv => by
    have h := hExp1_raw F hFuv
    rw [expect_card_inter_of_hasMarginals hμ.2.1 hFE] at h; exact h
  have hP1_pos : 0 < prob μ (fun T => IsTreeOn H.E u T ∧ IsTreeOn H.E v T) := by
    linarith only [hP1_ge, hη_small, hε₁₂]
  let μ₂ := cond μ₁ fun T => (C ∩ T).card = 0
  have hExp1_C : expect μ₁ (fun T => ((C ∩ T).card : ℝ)) ≤ ∑ e ∈ C, x₀ e :=
    (hExp1 C hC_sub_E (hdisj_cut_u_uv.mono_left hpart.C_subset)).2
  have hP2_ge : 1 - (∑ e ∈ C, x₀ e) ≤ prob μ₁ (fun T => (C ∩ T).card = 0) := by
    linarith only [one_sub_expect_le_prob_card_zero hTree1.1 C, hExp1_C]
  have hP2_pos : 0 < prob μ₁ (fun T => (C ∩ T).card = 0) := by
    linarith only [hP2_ge, hC_le, hε₁₁, hη_small, hε₁₂]
  have hTree2 : IsSpanningTreeDist H.E μ₂ := isSpanningTreeDist_cond hTree1 hP2_pos
  have hSR2 : IsStronglyRayleigh μ₂ := (sr_cond_card_zero_spanningTree hTree1 hSR1 C hP2_pos).2
  have hμ₂_supp : ∀ T, μ₂ T ≠ 0 →
      IsSpanningTree H.E T ∧ IsTreeOn H.E u T ∧ IsTreeOn H.E v T ∧ (C ∩ T).card = 0 := by
    intro T hT
    have hC0 : (C ∩ T).card = 0 := by
      by_contra hne; apply hT; dsimp only [μ₂, cond]; rw [ite_eq_right]; exact fun h => absurd h hne
    have hμ₁_ne : μ₁ T ≠ 0 := fun hz => hT (by simp [μ₂, cond, hz])
    have hT0 : IsTreeOn H.E u T ∧ IsTreeOn H.E v T := by
      by_contra h; apply hμ₁_ne; simp [μ₁, cond, h]
    exact ⟨hTree2.2 T hT, hT0.1, hT0.2, hC0⟩
  have hExp2 : ∀ F : Finset (Sym2 V), F ⊆ H.E → Disjoint F C →
      Disjoint F (edgesIn H.E u ∪ edgesIn H.E v) →
      (∑ e ∈ F, x₀ e) - ε_η ≤ expect μ₂ (fun T => ((F ∩ T).card : ℝ)) ∧
        expect μ₂ (fun T => ((F ∩ T).card : ℝ)) ≤ (∑ e ∈ F, x₀ e) + ∑ e ∈ C, x₀ e := by
    intro F hFE hFC hFuv
    have h1 := hExp1 F hFE hFuv
    have h2 := cond_card_zero_expect_bounds hE hTree1 hSR1 hFC.symm hP2_pos
    exact ⟨by linarith only [h1.1, h2.1], by linarith only [h1.2, h2.2, hExp1_C]⟩
  have hμ₂_eB_le1 : ∀ T, μ₂ T ≠ 0 → (eB ∩ T).card ≤ 1 := fun T hT => by
    rcases hμ₂_supp T hT with ⟨hsp, huT, hvT, _⟩
    exact (bundle_card_le_one_and_isTreeOn_union_iff hE hsp (H.nonempty u hu) (H.nonempty v hv)
      huv huT hvT).1
  have hμ₂_uv_iff : ∀ T, μ₂ T ≠ 0 → (IsTreeOn H.E (u ∪ v) T ↔ (eB ∩ T).card = 1) := fun T hT => by
    rcases hμ₂_supp T hT with ⟨hsp, huT, hvT, _⟩
    exact (bundle_card_le_one_and_isTreeOn_union_iff hE hsp (H.nonempty u hu) (H.nonempty v hv)
      huv huT hvT).2
  have heB_sdiff_C_eq : eB \ C = eBA ∪ eBB := by
    ext e; simp only [eBA, eBB, mem_sdiff, mem_union, mem_inter]
    constructor
    · rintro ⟨he, hnotC⟩
      have hu_e : e ∈ cut H.E u := heB_sub_u he
      rw [← hpart.union_eq, mem_union, mem_union] at hu_e
      rcases hu_e with (hA | hB) | hC
      · exact Or.inl ⟨hA, he⟩
      · exact Or.inr ⟨hB, he⟩
      · exact absurd hC hnotC
    · rintro (⟨hA, he⟩ | ⟨hB, he⟩)
      · exact ⟨he, Finset.disjoint_left.mp hpart.disjoint_AC hA⟩
      · exact ⟨he, Finset.disjoint_left.mp hpart.disjoint_BC hB⟩
  have hExp2_eB_eq : expect μ₂ (fun T => ((eB ∩ T).card : ℝ)) =
      expect μ₂ (fun T => ((eBA ∩ T).card : ℝ)) + expect μ₂ (fun T => ((eBB ∩ T).card : ℝ)) := by
    have h1 : expect μ₂ (fun T => ((eB ∩ T).card : ℝ)) =
        expect μ₂ (fun T => (((eB \ C) ∩ T).card : ℝ)) := by
      unfold expect
      refine sum_congr rfl fun T _ => ?_
      dsimp only
      by_cases h0 : μ₂ T = 0
      · simp [h0]
      · have hC0 := (hμ₂_supp T h0).2.2.2
        have heBC0 : ((eB ∩ C) ∩ T).card = 0 :=
          Nat.eq_zero_of_le_zero (hC0 ▸ card_le_card (inter_subset_inter_right inter_subset_right))
        have hcov : (eB \ C) ∪ (eB ∩ C) = eB := sdiff_union_inter eB C
        have hcard : (eB ∩ T).card = ((eB \ C) ∩ T).card := by
          conv_lhs => rw [← hcov]
          rw [union_inter_distrib_right,
            card_union_of_disjoint ((disjoint_sdiff_inter eB C).mono inter_subset_left inter_subset_left),
            heBC0, add_zero]
        rw [hcard]
    rw [h1, heB_sdiff_C_eq,
      expect_card_inter_union_of_disjoint μ₂ (hpart.disjoint_AB.mono inter_subset_left inter_subset_left)]
  have hExp2_eB_ge : (∑ e ∈ eB, x₀ e) - (∑ e ∈ C, x₀ e) - ε_η ≤
      expect μ₂ (fun T => ((eB ∩ T).card : ℝ)) := by
    have h1 : expect μ₂ (fun T => ((eB ∩ T).card : ℝ)) =
        expect μ₂ (fun T => (((eB \ C) ∩ T).card : ℝ)) := by
      rw [hExp2_eB_eq, heB_sdiff_C_eq,
        expect_card_inter_union_of_disjoint μ₂ (hpart.disjoint_AB.mono inter_subset_left inter_subset_left)]
    have h2 := (hExp2 (eB \ C) (sdiff_subset.trans heB_sub_E) disjoint_sdiff_self_left
      (hdisj_cut_u_uv.mono_left (sdiff_subset.trans heB_sub_u))).1
    have hw : (∑ e ∈ eB, x₀ e) - ∑ e ∈ C, x₀ e ≤ ∑ e ∈ eB \ C, x₀ e := by
      have hsp : (∑ e ∈ eB \ C, x₀ e) + ∑ e ∈ eB ∩ C, x₀ e = ∑ e ∈ eB, x₀ e := by
        rw [← sum_union (disjoint_sdiff_inter eB C), sdiff_union_inter]
      have hle : ∑ e ∈ eB ∩ C, x₀ e ≤ ∑ e ∈ C, x₀ e :=
        sum_le_sum_of_subset_of_nonneg inter_subset_right fun e _ _ => hx_nonneg e
      linarith only [hsp, hle]
    linarith only [h1, h2, hw]
  have hExp2_eB_le1 : expect μ₂ (fun T => ((eB ∩ T).card : ℝ)) ≤ 1 := by
    unfold expect
    calc
      ∑ T, μ₂ T * ((eB ∩ T).card : ℝ) ≤ ∑ T, μ₂ T * 1 := by
        refine sum_le_sum fun T _ => ?_
        by_cases h0 : μ₂ T = 0
        · simp [h0]
        · have hle : ((eB ∩ T).card : ℝ) ≤ 1 := by exact_mod_cast hμ₂_eB_le1 T h0
          exact mul_le_mul_of_nonneg_left hle (hTree2.1.1 T)
      _ = 1 := by simp [hTree2.1.2]
  have hP3_eq : prob μ₂ (IsTreeOn H.E (u ∪ v)) = expect μ₂ (fun T => ((eB ∩ T).card : ℝ)) := by
    classical
    unfold prob expect
    refine sum_congr rfl fun T _ => ?_
    dsimp only
    by_cases h0 : μ₂ T = 0
    · simp [h0]
    · have hle := hμ₂_eB_le1 T h0
      rw [hμ₂_uv_iff T h0]
      by_cases h1 : (eB ∩ T).card = 1
      · simp [h1]
      · have hz : (eB ∩ T).card = 0 := by omega
        simp [hz]
  have hP3_pos : 0 < prob μ₂ (IsTreeOn H.E (u ∪ v)) := by
    linarith only [hP3_eq, hExp2_eB_ge, hxe_lo, hC_le, hε₁₁, hη_small, hε₁₂]
  let ν := cond μ₂ (IsTreeOn H.E (u ∪ v))
  have hTree_ν : IsSpanningTreeDist H.E ν := isSpanningTreeDist_cond hTree2 hP3_pos
  have hSR_ν : IsStronglyRayleigh ν :=
    (sr_cond_isTreeOn hE hTree2 hSR2 ((H.nonempty u hu).mono subset_union_left) hP3_pos).2
  have hν_eq_eB1 : ν = cond μ₂ (fun T => (eB ∩ T).card = 1) := by
    ext T
    have hp : prob μ₂ (IsTreeOn H.E (u ∪ v)) = prob μ₂ (fun T => (eB ∩ T).card = 1) :=
      prob_congr fun T' hT' => hμ₂_uv_iff T' hT'
    dsimp only [ν, cond]
    by_cases h0 : μ₂ T = 0
    · simp [h0]
    · rw [hp, hμ₂_uv_iff T h0]
  have hν_supp : ∀ T, ν T ≠ 0 →
      IsSpanningTree H.E T ∧ IsTreeOn H.E u T ∧ IsTreeOn H.E v T ∧ (C ∩ T).card = 0 ∧
        (eB ∩ T).card = 1 := by
    intro T hT
    have hμ₂_ne : μ₂ T ≠ 0 := fun hz => hT (by simp [ν, cond, hz])
    have huvT : IsTreeOn H.E (u ∪ v) T := by
      by_contra h; apply hT; simp [ν, cond, h]
    rcases hμ₂_supp T hμ₂_ne with ⟨hsp, huT, hvT, hC0⟩
    exact ⟨hsp, huT, hvT, hC0, (hμ₂_uv_iff T hμ₂_ne).mp huvT⟩
  have hν_eB_sdiff_C_1 : ∀ T, ν T ≠ 0 → ((eB \ C) ∩ T).card = 1 := fun T hT => by
    rcases hν_supp T hT with ⟨_, _, _, hC0, heB1⟩
    have heBC0 : ((eB ∩ C) ∩ T).card = 0 :=
      Nat.eq_zero_of_le_zero (hC0 ▸ card_le_card (inter_subset_inter_right inter_subset_right))
    have hcov : (eB \ C) ∪ (eB ∩ C) = eB := sdiff_union_inter eB C
    have hcard : (eB ∩ T).card = ((eB \ C) ∩ T).card := by
      conv_lhs => rw [← hcov]
      rw [union_inter_distrib_right,
        card_union_of_disjoint ((disjoint_sdiff_inter eB C).mono inter_subset_left inter_subset_left),
        heBC0, add_zero]
    omega
  have hν_AB_ge1 : ∀ T, ν T ≠ 0 → 1 ≤ ((A ∪ B) ∩ T).card := fun T hT => by
    have hsub : eB \ C ⊆ A ∪ B := by
      rw [heB_sdiff_C_eq]
      exact union_subset (inter_subset_left.trans subset_union_left)
        (inter_subset_left.trans subset_union_right)
    exact le_trans (le_of_eq (hν_eB_sdiff_C_1 T hT).symm) (card_le_card (inter_subset_inter_right hsub))
  -- Bounds on `qA, qB, qE` and `E_ν[(eBA)_T], E_ν[(eBB)_T]`.
  set qA := expect μ₂ (fun T => ((eBA ∩ T).card : ℝ)) with hqA_def
  set qB := expect μ₂ (fun T => ((eBB ∩ T).card : ℝ)) with hqB_def
  set qE := expect μ₂ (fun T => ((eB ∩ T).card : ℝ)) with hqE_def
  have hqE_eq : qE = qA + qB := hExp2_eB_eq
  have hqA_nn : 0 ≤ qA := sum_nonneg fun T _ => mul_nonneg (hTree2.1.1 T) (Nat.cast_nonneg _)
  have hqB_nn : 0 ≤ qB := sum_nonneg fun T _ => mul_nonneg (hTree2.1.1 T) (Nat.cast_nonneg _)
  have hqE_pos : 0 < qE := hP3_eq ▸ hP3_pos
  have hE_eBA_eq : expect ν (fun T => ((eBA ∩ T).card : ℝ)) = qA / qE := by
    rw [hν_eq_eB1]; exact expect_sub_bundle_cond_eq_div' inter_subset_right hμ₂_eB_le1
  have hE_eBB_eq : expect ν (fun T => ((eBB ∩ T).card : ℝ)) = qB / qE := by
    rw [hν_eq_eB1]; exact expect_sub_bundle_cond_eq_div' inter_subset_right hμ₂_eB_le1
  have hE_eBAB_sum : expect ν (fun T => ((eBA ∩ T).card : ℝ)) +
      expect ν (fun T => ((eBB ∩ T).card : ℝ)) = 1 := by
    rw [hE_eBA_eq, hE_eBB_eq, ← add_div, ← hqE_eq, div_self (ne_of_gt hqE_pos)]
  have hqE_ge : (498 / 1000 : ℝ) ≤ qE := by
    linarith only [hExp2_eB_ge, hxe_lo, hC_le, hε₁₁, hη_small, hε₁₂, hqE_def]
  have h1mqE : 1 - qE ≤ 1 / 2 + ε₁₂ + 2 * ε₁₁ + 2 * ε_η := by
    linarith only [hExp2_eB_ge, hxe_lo, hC_le, hqE_def]
  have hqB_le : qB ≤ ε₁₂ + 2 * ε₁₁ + ε_η := by
    have h := (hExp2 eBB (inter_subset_right.trans heB_sub_E)
      (hpart.disjoint_BC.mono_left inter_subset_left)
      (hdisj_cut_u_uv.mono_left (inter_subset_left.trans hpart.B_subset))).2
    linarith only [h, heBB, hC_le, hqB_def]
  have hE_eBB_le : expect ν (fun T => ((eBB ∩ T).card : ℝ)) ≤ 24 / 10000 := by
    rw [hE_eBB_eq, div_le_iff₀ hqE_pos]
    nlinarith only [hqB_le, hqE_ge, hε₁₁, hη_small, hε₁₂]
  have hE_eBA_bounds : qA ≤ expect ν (fun T => ((eBA ∩ T).card : ℝ)) ∧
      expect ν (fun T => ((eBA ∩ T).card : ℝ)) ≤ 1 := by
    rw [hE_eBA_eq]
    exact ⟨(le_div_iff₀ hqE_pos).mpr (by nlinarith only [hqA_nn, hExp2_eB_le1, hqE_def]),
      (div_le_one hqE_pos).mpr (by linarith only [hqB_nn, hqE_eq])⟩
  have hE_eBB_ge : qB ≤ expect ν (fun T => ((eBB ∩ T).card : ℝ)) := by
    rw [hE_eBB_eq, le_div_iff₀ hqE_pos]; nlinarith only [hqB_nn, hExp2_eB_le1, hqE_def]
  have hP_A_ge1 : (99 / 100 : ℝ) ≤ prob ν (fun T => 1 ≤ (A ∩ T).card) := by
    have h1 : expect ν (fun T => ((eBA ∩ T).card : ℝ)) = prob ν (fun T => 1 ≤ (eBA ∩ T).card) := by
      classical
      unfold expect prob
      refine sum_congr rfl fun T _ => ?_
      dsimp only
      by_cases h0 : ν T = 0
      · simp [h0]
      · have hle : (eBA ∩ T).card ≤ 1 :=
          le_trans (card_le_card (inter_subset_inter_right inter_subset_right))
            (le_of_eq (hν_supp T h0).2.2.2.2)
        by_cases hge : 1 ≤ (eBA ∩ T).card
        · have heq1 : (eBA ∩ T).card = 1 := by omega
          simp [heq1]
        · have hz : (eBA ∩ T).card = 0 := by omega
          simp [hz]
    have hmono : prob ν (fun T => 1 ≤ (eBA ∩ T).card) ≤ prob ν (fun T => 1 ≤ (A ∩ T).card) :=
      prob_mono hTree_ν.1 fun T h => le_trans h (card_le_card (inter_subset_inter_right inter_subset_left))
    linarith only [hE_eBAB_sum, hE_eBB_le, h1, hmono]
  -- Step 2: `P_ν[(A ∪ Vset)_T ≤ 2] ≥ 4.8 ε₁₂`.
  have hP_AV_le2 : (48 / 10 : ℝ) * ε₁₂ ≤ prob ν (fun T => ((A ∪ Vset) ∩ T).card ≤ 2) :=
    lemma_A_1_prob_AV_le2 hE hμ.1.1 hε₁₂_pos hε₁₁ hη_small hu hv huv hdisj_AV hC_le
      hP1_ge hP1_pos hTree1 hP2_ge hP2_pos hTree2 hSR2
      (fun T hT => ⟨(hμ₂_supp T hT).2.1, (hμ₂_supp T hT).2.2.1⟩)
      hP3_pos (fun T hT => (hν_supp T hT).2.2.2.2) hAV_le1
  -- Step 3: Expectation bounds under `ν`.
  have hExp_ν_out : ∀ F : Finset (Sym2 V), Disjoint F (edgesIn H.E (u ∪ v)) →
      expect μ₂ (fun T => ((F ∩ T).card : ℝ)) - (1 - qE) ≤
        expect ν (fun T => ((F ∩ T).card : ℝ)) ∧
      expect ν (fun T => ((F ∩ T).card : ℝ)) ≤ expect μ₂ (fun T => ((F ∩ T).card : ℝ)) :=
    fun F hF => cond_isTreeOn_union_expect_bounds hE hTree2 hSR2 (H.nonempty u hu) (H.nonempty v hv)
      huv (fun T hT => ⟨(hμ₂_supp T hT).2.1, (hμ₂_supp T hT).2.2.1⟩) hP3_pos hF
  have hA_split_exp : ∀ μ' : Finset (Sym2 V) → ℝ,
      expect μ' (fun T => ((A ∩ T).card : ℝ)) =
        expect μ' (fun T => ((A' ∩ T).card : ℝ)) + expect μ' (fun T => ((eBA ∩ T).card : ℝ)) := fun μ' => by
    have hcov : A' ∪ eBA = A := sdiff_union_inter A eB
    rw [← hcov, expect_card_inter_union_of_disjoint μ' (disjoint_sdiff_inter A eB)]
  have hB_split_exp : ∀ μ' : Finset (Sym2 V) → ℝ,
      expect μ' (fun T => ((B ∩ T).card : ℝ)) =
        expect μ' (fun T => ((B' ∩ T).card : ℝ)) + expect μ' (fun T => ((eBB ∩ T).card : ℝ)) := fun μ' => by
    have hcov : B' ∪ eBB = B := sdiff_union_inter B eB
    rw [← hcov, expect_card_inter_union_of_disjoint μ' (disjoint_sdiff_inter B eB)]
  have hE2_A := hExp2 A hA_sub_E hpart.disjoint_AC (hdisj_cut_u_uv.mono_left hpart.A_subset)
  have hE2_B := hExp2 B hB_sub_E hpart.disjoint_BC (hdisj_cut_u_uv.mono_left hpart.B_subset)
  have hE2_V := hExp2 Vset hV_sub_E hdisj_CV.symm (hdisj_cut_v_uv.mono_left sdiff_subset)
  have hE2_AB := hExp2 (A ∪ B) (union_subset hA_sub_E hB_sub_E)
    (Finset.disjoint_union_left.mpr ⟨hpart.disjoint_AC, hpart.disjoint_BC⟩)
    (hdisj_cut_u_uv.mono_left (union_subset hpart.A_subset hpart.B_subset))
  have hE2_BV := hExp2 (B ∪ Vset) (union_subset hB_sub_E hV_sub_E)
    (Finset.disjoint_union_left.mpr ⟨hpart.disjoint_BC, hdisj_CV.symm⟩)
    (Finset.disjoint_union_left.mpr ⟨hdisj_cut_u_uv.mono_left hpart.B_subset, hdisj_cut_v_uv.mono_left sdiff_subset⟩)
  have hE2_AV := hExp2 (A ∪ Vset) (union_subset hA_sub_E hV_sub_E)
    (Finset.disjoint_union_left.mpr ⟨hpart.disjoint_AC, hdisj_CV.symm⟩)
    (Finset.disjoint_union_left.mpr ⟨hdisj_cut_u_uv.mono_left hpart.A_subset, hdisj_cut_v_uv.mono_left sdiff_subset⟩)
  have hdisj_AB_V : Disjoint (A ∪ B) Vset := Finset.disjoint_union_left.mpr ⟨hdisj_AV, hdisj_BV⟩
  have hE2_U := hExp2 ((A ∪ B) ∪ Vset) (union_subset (union_subset hA_sub_E hB_sub_E) hV_sub_E)
    (Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨hpart.disjoint_AC, hpart.disjoint_BC⟩, hdisj_CV.symm⟩)
    (Finset.disjoint_union_left.mpr
      ⟨hdisj_cut_u_uv.mono_left (union_subset hpart.A_subset hpart.B_subset),
       hdisj_cut_v_uv.mono_left sdiff_subset⟩)
  have hν_A' := hExp_ν_out A' hdisj_A'_euv
  have hν_B' := hExp_ν_out B' hdisj_B'_euv
  have hν_V := hExp_ν_out Vset hdisj_V_euv
  have hν_A'B' := hExp_ν_out (A' ∪ B') (Finset.disjoint_union_left.mpr ⟨hdisj_A'_euv, hdisj_B'_euv⟩)
  have hν_B'V := hExp_ν_out (B' ∪ Vset) (Finset.disjoint_union_left.mpr ⟨hdisj_B'_euv, hdisj_V_euv⟩)
  have hν_A'V := hExp_ν_out (A' ∪ Vset) (Finset.disjoint_union_left.mpr ⟨hdisj_A'_euv, hdisj_V_euv⟩)
  have hν_A'B'V := hExp_ν_out ((A' ∪ B') ∪ Vset)
    (Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨hdisj_A'_euv, hdisj_B'_euv⟩, hdisj_V_euv⟩)
  have hEA_hi : expect ν (fun T => ((A ∩ T).card : ℝ)) ≤ 1504 / 1000 := by
    rw [hA_split_exp ν]; have h2 := hA_split_exp μ₂
    linarith only [hν_A'.2, hE_eBA_bounds.2, h2, hE2_A.2, hAC_le, hqE_eq, hqB_le, hqE_ge, hε₁₁, hη_small, hε₁₂, hqA_def]
  have hEB_lo : (498 / 1000 : ℝ) ≤ expect ν (fun T => ((B ∩ T).card : ℝ)) := by
    rw [hB_split_exp ν]; have h2 := hB_split_exp μ₂
    linarith only [hν_B'.1, hE_eBB_ge, h2, hE2_B.1, hB_ge, h1mqE, hε₁₁, hη_small, hε₁₂, hqB_def]
  have hEB_hi : expect ν (fun T => ((B ∩ T).card : ℝ)) ≤ 1004 / 1000 := by
    rw [hB_split_exp ν]; have h2 := hB_split_exp μ₂
    linarith only [hν_B'.2, hE_eBB_le, h2, hE2_B.2, hBC_le, hqB_nn, hε₁₁, hη_small, hε₁₂, hqB_def]
  have hEV : (995 / 1000 : ℝ) ≤ expect ν (fun T => ((Vset ∩ T).card : ℝ)) ∧
      expect ν (fun T => ((Vset ∩ T).card : ℝ)) ≤ 1502 / 1000 := by
    constructor
    · linarith only [hν_V.1, hE2_V.1, hV_w, hcut_v_ge, hExp2_eB_ge, hC_le, hε₁₁, hη_small, hε₁₂, hqE_def]
    · linarith only [hν_V.2, hE2_V.2, hV_w, hcut_v_le, hxe_lo, hC_le, hε₁₁, hη_small, hε₁₂]
  have hEAB : (1995 / 1000 : ℝ) ≤ expect ν (fun T => (((A ∪ B) ∩ T).card : ℝ)) ∧
      expect ν (fun T => (((A ∪ B) ∩ T).card : ℝ)) ≤ 2502 / 1000 := by
    have hAB_eq : ∀ μ' : Finset (Sym2 V) → ℝ,
        expect μ' (fun T => (((A ∪ B) ∩ T).card : ℝ)) =
          expect μ' (fun T => (((A' ∪ B') ∩ T).card : ℝ)) +
            expect μ' (fun T => ((eBA ∩ T).card : ℝ)) + expect μ' (fun T => ((eBB ∩ T).card : ℝ)) := fun μ' => by
      rw [expect_card_inter_union_of_disjoint μ' hpart.disjoint_AB,
        expect_card_inter_union_of_disjoint μ' (hpart.disjoint_AB.mono sdiff_subset sdiff_subset),
        hA_split_exp μ', hB_split_exp μ']; ring
    have hsumAB : ∑ e ∈ A ∪ B, x₀ e = (∑ e ∈ A, x₀ e) + ∑ e ∈ B, x₀ e := sum_union hpart.disjoint_AB
    have hsumABC : (∑ e ∈ A ∪ B, x₀ e) + ∑ e ∈ C, x₀ e = ∑ e ∈ cut H.E u, x₀ e := by
      linarith only [hpart.weight_sum_eq, hsumAB]
    rw [hAB_eq ν]; have h2 := hAB_eq μ₂
    constructor
    · linarith only [hν_A'B'.1, hE_eBAB_sum, h2, hE2_AB.1, hsumAB, hA_ge, hB_ge, hqE_eq, hqA_def, hqB_def, hε₁₁, hη_small, hε₁₂]
    · linarith only [hν_A'B'.2, hE_eBAB_sum, h2, hE2_AB.2, hsumABC, hcut_u_le, hqE_eq, hqA_def, hqB_def, h1mqE, hε₁₁, hη_small, hε₁₂]
  have hEBV : (199 / 100 : ℝ) ≤ expect ν (fun T => (((B ∪ Vset) ∩ T).card : ℝ)) ∧
      expect ν (fun T => (((B ∪ Vset) ∩ T).card : ℝ)) ≤ 251 / 100 := by
    have hBV_eq : ∀ μ' : Finset (Sym2 V) → ℝ,
        expect μ' (fun T => (((B ∪ Vset) ∩ T).card : ℝ)) =
          expect μ' (fun T => (((B' ∪ Vset) ∩ T).card : ℝ)) + expect μ' (fun T => ((eBB ∩ T).card : ℝ)) := fun μ' => by
      rw [expect_card_inter_union_of_disjoint μ' hdisj_BV,
        expect_card_inter_union_of_disjoint μ' (hdisj_BV.mono_left sdiff_subset),
        hB_split_exp μ']; ring
    have hsumBV : ∑ e ∈ B ∪ Vset, x₀ e = (∑ e ∈ B, x₀ e) + ∑ e ∈ Vset, x₀ e := sum_union hdisj_BV
    rw [hBV_eq ν]; have h2 := hBV_eq μ₂
    constructor
    · linarith only [hν_B'V.1, hE_eBB_ge, h2, hE2_BV.1, hsumBV, hB_ge, hV_w, hcut_v_ge,
        hExp2_eB_ge, hC_le, hε₁₁, hη_small, hε₁₂, hqB_def, hqE_def]
    · linarith only [hν_B'V.2, hE_eBB_le, h2, hE2_BV.2, hsumBV, hBC_le, hV_w, hcut_v_le,
        hxe_lo, hqB_nn, hε₁₁, hη_small, hε₁₂, hqB_def]
  have hEAV_lo : (199 / 100 : ℝ) ≤ expect ν (fun T => (((A ∪ Vset) ∩ T).card : ℝ)) := by
    have hAV_eq : ∀ μ' : Finset (Sym2 V) → ℝ,
        expect μ' (fun T => (((A ∪ Vset) ∩ T).card : ℝ)) =
          expect μ' (fun T => (((A' ∪ Vset) ∩ T).card : ℝ)) + expect μ' (fun T => ((eBA ∩ T).card : ℝ)) := fun μ' => by
      rw [expect_card_inter_union_of_disjoint μ' hdisj_AV,
        expect_card_inter_union_of_disjoint μ' (hdisj_AV.mono_left sdiff_subset),
        hA_split_exp μ']; ring
    have hsumAV : ∑ e ∈ A ∪ Vset, x₀ e = (∑ e ∈ A, x₀ e) + ∑ e ∈ Vset, x₀ e := sum_union hdisj_AV
    rw [hAV_eq ν]; have h2 := hAV_eq μ₂
    linarith only [hν_A'V.1, hE_eBA_bounds.1, h2, hE2_AV.1, hsumAV, hA_ge, hV_w, hcut_v_ge,
      hExp2_eB_ge, hC_le, hε₁₁, hη_small, hε₁₂, hqA_def, hqE_def]
  -- Step 4: `P_ν[((A ∪ B) ∪ Vset)_T = 3] ≥ 0.2 ε₁₂`.
  let U' : Finset (Sym2 V) := (A' ∪ B') ∪ Vset
  have hU'_ge1 : ∀ T, ν T ≠ 0 → 1 ≤ (U' ∩ T).card := fun T hT => by
    rcases hν_supp T hT with ⟨hsp, _, _, hC0, _⟩
    have huv_ne : (u ∪ v).Nonempty := (H.nonempty u hu).mono subset_union_left
    have huv_compl : (u ∪ v)ᶜ.Nonempty := ⟨u₀, mem_compl.mpr fun h =>
      (mem_union.mp h).elim (H.u₀_not_mem u hu) (H.u₀_not_mem v hv)⟩
    have hcut1 := isSpanningTree_cut_card_ge_one hsp huv_ne huv_compl
    have hcut_sub : cut H.E (u ∪ v) ⊆ U' ∪ C := cut_union_sub_U'_C huv heB_eq hpart.union_eq
    have h1 : (cut H.E (u ∪ v) ∩ T).card ≤ ((U' ∪ C) ∩ T).card :=
      card_le_card (inter_subset_inter_right hcut_sub)
    have h2 : ((U' ∪ C) ∩ T).card ≤ (U' ∩ T).card + (C ∩ T).card := by
      rw [union_inter_distrib_right]; exact card_union_le (U' ∩ T) (C ∩ T)
    omega
  have hP_U3 : (2 / 10 : ℝ) * ε₁₂ ≤ prob ν (fun T => (((A ∪ B) ∪ Vset) ∩ T).card = 3) := by
    have hμ₂_le2 : (22 / 100 : ℝ) * ε₁₂ ≤ prob μ₂ (fun T => (U' ∩ T).card ≤ 2) := by
      have hdisj_u'v' : Disjoint (cut H.E u \ eB) Vset := by
        rw [Finset.disjoint_left]; intro e h1 h2
        exact (mem_sdiff.mp h1).2 (heB_eq ▸ mem_inter.mpr ⟨(mem_sdiff.mp h1).1, (mem_sdiff.mp h2).1⟩)
      have hU'_sub_uv : U' ⊆ (cut H.E u \ eB) ∪ Vset :=
        union_subset (union_subset (sdiff_subset_sdiff hpart.A_subset subset_rfl)
          (sdiff_subset_sdiff hpart.B_subset subset_rfl) |>.trans subset_union_left) subset_union_right
      have hμ₁_le2 : (4 / 10 : ℝ) * ε₁₂ ≤ prob μ₁ (fun T => (U' ∩ T).card ≤ 2) := by
        refine le_trans h515 (prob_mono hTree1.1 fun T hT => ?_)
        have hc : (((cut H.E u \ eB) ∪ Vset) ∩ T).card =
            ((cut H.E u \ eB) ∩ T).card + (Vset ∩ T).card := by
          rw [union_inter_distrib_right,
            card_union_of_disjoint (hdisj_u'v'.mono inter_subset_left inter_subset_left)]
        exact le_trans (card_le_card (inter_subset_inter_right hU'_sub_uv)) (by rw [hc]; exact hT)
      have hsub := prob_card_le_sub_prob_not hTree1.1 (fun T => (U' ∩ T).card ≤ 2)
        (fun T => (C ∩ T).card = 0)
      have hcond_ge := prob_cond_ge_prob_and hTree1.1 (P := fun T => (U' ∩ T).card ≤ 2) hP2_pos
      have hnot := prob_add_prob_not hTree1.1 (fun T => (C ∩ T).card = 0)
      linarith only [hμ₁_le2, hsub, hcond_ge, hnot, hP2_ge, hC_le, hε₁₁, hη_small, hε₁₂_pos]
    have hν_le2 : (22 / 100 : ℝ) * ε₁₂ ≤ prob ν (fun T => (U' ∩ T).card ≤ 2) :=
      le_trans hμ₂_le2 (prob_card_le_cond_isTreeOn_union_ge hE hTree2 hSR2 (H.nonempty u hu)
        (H.nonempty v hv) huv (fun T hT => ⟨(hμ₂_supp T hT).2.1, (hμ₂_supp T hT).2.2.1⟩) hP3_pos
        (Finset.disjoint_union_left.mpr
          ⟨Finset.disjoint_union_left.mpr ⟨disjoint_sdiff_self_left, disjoint_sdiff_self_left⟩,
           disjoint_sdiff_self_left⟩) 2)
    have hEU'_bounds : (2498 / 1000 : ℝ) ≤ expect ν (fun T => ((U' ∩ T).card : ℝ)) ∧
        expect ν (fun T => ((U' ∩ T).card : ℝ)) ≤ 301 / 100 := by
      have hU_eq : expect μ₂ (fun T => ((((A ∪ B) ∪ Vset) ∩ T).card : ℝ)) =
          expect μ₂ (fun T => ((U' ∩ T).card : ℝ)) + qE := by
        rw [hqE_eq, hqA_def, hqB_def,
          expect_card_inter_union_of_disjoint μ₂ hdisj_AB_V,
          expect_card_inter_union_of_disjoint μ₂ hpart.disjoint_AB,
          expect_card_inter_union_of_disjoint μ₂
            (Finset.disjoint_union_left.mpr ⟨hdisj_AV.mono_left sdiff_subset, hdisj_BV.mono_left sdiff_subset⟩),
          expect_card_inter_union_of_disjoint μ₂ (hpart.disjoint_AB.mono sdiff_subset sdiff_subset),
          hA_split_exp μ₂, hB_split_exp μ₂]; ring
      have hsumU : ∑ e ∈ (A ∪ B) ∪ Vset, x₀ e = (∑ e ∈ A, x₀ e) + (∑ e ∈ B, x₀ e) + ∑ e ∈ Vset, x₀ e := by
        rw [sum_union hdisj_AB_V, sum_union hpart.disjoint_AB]
      constructor
      · linarith only [hν_A'B'V.1, hU_eq, hE2_U.1, hsumU, hA_ge, hB_ge, hV_w, hcut_v_ge, hxe_hi,
          hε₁₁, hη_small, hε₁₂]
      · linarith only [hν_A'B'V.2, hU_eq, hE2_U.2, hsumU, hpart.weight_sum_eq, hcut_u_le,
          hV_w, hcut_v_le, hxe_lo, h1mqE, hε₁₁, hη_small, hε₁₂]
    have hdisj_U'_e : Disjoint U' (eB \ C) :=
      Finset.disjoint_union_left.mpr
        ⟨Finset.disjoint_union_left.mpr
          ⟨disjoint_sdiff_self_left.mono_right sdiff_subset,
           disjoint_sdiff_self_left.mono_right sdiff_subset⟩,
         disjoint_sdiff_self_left.mono_right sdiff_subset⟩
    have hcov_U : U' ∪ (eB \ C) = (A ∪ B) ∪ Vset := by
      rw [heB_sdiff_C_eq]
      calc ((A \ eB ∪ B \ eB) ∪ Vset) ∪ (A ∩ eB ∪ B ∩ eB)
          = ((A \ eB ∪ A ∩ eB) ∪ (B \ eB ∪ B ∩ eB)) ∪ Vset := by ac_rfl
        _ = (A ∪ B) ∪ Vset := by rw [sdiff_union_inter, sdiff_union_inter]
    exact lemma_A_1_prob_U3 hTree_ν.1 hSR_ν hε₁₂_pos hε₁₂ hdisj_U'_e hcov_U
      hU'_ge1 hν_eB_sdiff_C_1 hν_le2 hEU'_bounds.1 hEU'_bounds.2
  -- Step 5: Apply `lemma_A_1_core` and chain conditioning probabilities.
  have hν_good := lemma_A_1_core hTree_ν.1 hSR_ν hpart.disjoint_AB hdisj_AV hdisj_BV
    hε₁₂_pos hε₁₂ hν_AB_ge1 hP_U3 hP_A_ge1 hP_AV_le2 hEA_hi hEB_lo hEB_hi hEV hEAB hEBV hEAV_lo
  exact lemma_A_1_chain_happy hE hμ.1 hε₁₂_pos hε₁₂ hε₁₁ hη_small hu hv huv heB_sub_v
    hP1_ge hP1_pos hTree1 (by linarith only [hP2_ge, hC_le]) hP2_pos
    (by linarith only [hP3_eq, hExp2_eB_ge, hxe_lo, hC_le]) hν_good

/-- **Lemma A.1** (`lem:<=1211good`, `probabilistic-app.tex:134–176`):
for a (2-2) good half top edge bundle `e = (u, v)` in a degree cut `S ∈ ℋ`, with degree
partitioning `(A, B, C)` of `δ(u)` and `V = δ(v) \ e`, if `0 < ε_{1/2} ≤ 0.001`,
`12 ε_{1/1} ≤ ε_{1/2}`, `ε_η ≤ ε_{1/2}^2`, `x(e ∩ B) ≤ ε_{1/2}`, and
`P_μ[(A \ e)_T + V_T ≤ 1] ≥ 5 ε_{1/2}`, then `e` is 2-1-1 happy with respect to `u` with
probability at least `0.005 ε_{1/2}^2`.

Departure from the paper: fixes the misprint `- P[C_T = 0]` to `- P[C_T ≥ 1]` at
`probabilistic-app.tex:144–158` and replaces the impossible `3.02` bound at
`probabilistic-app.tex:171` with asymmetric `lemma_5_4` and `logConcave_mid_of_asymm_bounds`. See
`corrections/paper.md`, "Lemma A.1, the term `P[C_T ≥ 1]`" and "Lemma A.1, the conditional bound
on `A_T`". -/
theorem lemma_A_1 {V : Type} [Fintype V] [DecidableEq V]
    {x₀ : Sym2 V → ℝ} {u₀ v₀ : V} {ε_η ε₁₁ ε₁₂ : ℝ}
    {H : Hierarchy x₀ u₀ v₀ ε_η} {μ : Finset (Sym2 V) → ℝ}
    {S u v : Finset V} {A B C : Finset (Sym2 V)}
    (hx₀ : IsHeldKarpFeasible x₀)
    (hμ : IsMaxEntropyDist H.E x₀ μ)
    (hε₁₂_pos : 0 < ε₁₂) (hε₁₂ : ε₁₂ ≤ 1 / 1000)
    (hε₁₁_nn : 0 ≤ ε₁₁) (hε₁₁ : 12 * ε₁₁ ≤ ε₁₂)
    (hε_η_nn : 0 ≤ ε_η) (hε_η : ε_η ≤ ε₁₂ ^ 2)
    (hS : H.IsDegreeCut S)
    (hu : u ∈ H.children S) (hv : v ∈ H.children S) (huv : u ≠ v)
    (hdeg : IsDegreePartition H ε₁₁ u A B C)
    (hhalf : IsHalfEdge H ε₁₂ u v)
    (hgood : IsGoodTopBundle H μ ε₁₂ u v)
    (heBB : ∑ e ∈ B ∩ H.topBundle u v, x₀ e ≤ ε₁₂)
    (hAV_le1 : 5 * ε₁₂ ≤
      prob μ (fun T => ((A \ H.topBundle u v) ∩ T).card +
        ((cut H.E v \ H.topBundle u v) ∩ T).card ≤ 1)) :
    (5 / 1000 : ℝ) * ε₁₂ ^ 2 ≤ prob211Happy H μ A B C u v := by
  have hu_cut : u ∈ H.cuts := H.children_subset_cuts S hu
  have hv_cut : v ∈ H.cuts := H.children_subset_cuts S hv
  have hdisj : Disjoint u v := H.children_pairwiseDisjoint S hu hv huv
  have hbal : IsBalancedCutPartition H (max ε₁₁ ε_η) u A B C := hdeg.toBalanced_max hx₀ hu_cut
  have hmax_nn : 0 ≤ max ε₁₁ ε_η := le_trans hε₁₁_nn (le_max_left _ _)
  have hmax_le : 12 * max ε₁₁ ε_η ≤ ε₁₂ := by
    rcases le_total ε₁₁ ε_η with h | h
    · rw [max_eq_right h]; nlinarith only [hε₁₂_pos, hε₁₂, hε_η]
    · rw [max_eq_left h]; exact hε₁₁
  have h515 := (lemma_5_15 hx₀ hμ hS hu hv huv hhalf hgood hε₁₂
    (by nlinarith only [hε₁₂_pos, hε₁₂, hε_η])).1
  exact lemma_A_1_of_balanced hx₀ hμ hε₁₂_pos hε₁₂ hmax_nn hmax_le hε_η_nn hε_η
    hu_cut hv_cut hdisj hbal hhalf h515 heBB hAV_le1

end MetricTSP

end -- public section
