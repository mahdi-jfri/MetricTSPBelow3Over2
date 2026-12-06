module

public import MetricTSP.Polygons.Statements
public import MetricTSP.Polygons.BothSidesDefs

import MetricTSP.Cuts.Basic
import MetricTSP.Cuts.NearMinCuts
import MetricTSP.Prelim.RandomSpanningTrees
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Proof of Theorem 4.2: cuts crossed on both sides (Section 4.1)

Formalization of the main results of Section 4.1 (`polygons.tex`, "Cuts Crossed on Both Sides"),
using the definitions and interval lemmas of `MetricTSP/Polygons/BothSidesDefs.lean` and
`corollary_2_24` / `fact_2_25` of `MetricTSP/Prelim/RandomSpanningTrees.lean`:

* **Lemma 4.4** (`lem:OPT-edge-increase-prob-xed-both-sides`, `lemma_4_4`):
  `P_μ[ℐ₂(e*)] ≤ 18 η`.
* **Lemma 4.5** (`lem:xed-both-sides-one-increases`, `lemma_4_5`): if `S` is crossed on both
  sides and `δ(S)_T ≠ 2`, then `ℐ₂(e*_L)` or `ℐ₂(e*_R)` occurs.
* **Theorem 4.2** (`thm:cutsbothsides`, `theorem_4_2`): proves `Theorem_4_2_Statement`.

Note on slips in the paper's Section 4.1 proofs (none affect the theorem statements):
* `polygons.tex:201` (proof of Lemma 4.4) writes `L_L ∩ L, L_L \ L`, "`L` is `2η`-near mincut",
  and `P[|T ∩ δ(L)_L| = 1]` where (`opt-increase-event`) requires `δ(L)_R = E(L ∩ L_R, L_R \ L)`
  and Corollary 2.24 uses that `L_R` (not `L`) is a `2η`-near min cut.
* `polygons.tex:202–203` writes `E(L ∩ L_R, L_R)` and `E(L ∩ L_L, L_L)` instead of
  `E(L ∩ L_R, L_R \ L)` and `E(L ∩ L_L, L_L \ L)`.
* `polygons.tex:307` (proof of Theorem 4.2) omits `η` and `*`, writing `E[s_{e*}] ≤ 18 · 2.02 β`
  instead of `E[s*_{e*}] ≤ 18 η · 2.02 β ≤ 37 η β`, and writes `ℐ_w(e*_R)` for `ℐ₂(e*_R)`.
-/

namespace MetricTSP

open Finset

public section

/-! ### Probability helpers and Lemma 4.4 (`lem:OPT-edge-increase-prob-xed-both-sides`) -/

section Lemma44

/-- Local transparent copy of `P.graphX` (since `Setting.graphX` is not exposed). -/
private noncomputable def graphXLocal {V : Type*} [Fintype V] [DecidableEq V]
    (P : PolygonSetting V) : WeightedGraph V where
  E := P.E
  x := P.x
  u₀ := P.u₀
  v₀ := P.v₀
  not_isDiag := P.E_not_isDiag
  x_nonneg := fun e _ => P.x_nonneg e
  two_le_cut := fun S hne huniv hu hv => by
    rw [P.sum_cut_E_eq_completeEdges hu hv]
    exact P.hx₀.2.1 S hne huniv

private theorem prob_not_eq_one_sub {ι : Type*} [Fintype ι] {μ : Finset ι → ℝ}
    (hμ : IsProbMeasure μ) (Q : Finset ι → Prop) :
    prob μ (fun T => ¬ Q T) = 1 - prob μ Q := by
  have hadd : prob μ (fun T => ¬ Q T) + prob μ Q = 1 := by
    unfold prob
    rw [← sum_add_distrib, ← hμ.2]
    refine sum_congr rfl fun T _ => ?_
    by_cases h : Q T <;> simp [h]
  linarith

private theorem prob_or_le {ι : Type*} [Fintype ι] {μ : Finset ι → ℝ}
    (hμ : IsProbMeasure μ) (Q₁ Q₂ : Finset ι → Prop) :
    prob μ (fun T => Q₁ T ∨ Q₂ T) ≤ prob μ Q₁ + prob μ Q₂ := by
  unfold prob
  rw [← sum_add_distrib]
  refine sum_le_sum fun T _ => ?_
  have hnn := hμ.1 T
  by_cases h1 : Q₁ T <;> by_cases h2 : Q₂ T <;> simp [h1, h2]
  linarith

private theorem prob_mono {ι : Type*} [Fintype ι] {μ : Finset ι → ℝ}
    (hμ : IsProbMeasure μ) {Q₁ Q₂ : Finset ι → Prop} (himp : ∀ T, Q₁ T → Q₂ T) :
    prob μ Q₁ ≤ prob μ Q₂ := by
  unfold prob
  refine sum_le_sum fun T _ => ?_
  have hnn := hμ.1 T
  by_cases h1 : Q₁ T
  · simp [h1, himp T h1]
  · by_cases h2 : Q₂ T <;> simp [h1, h2, hnn]

private theorem prob_false_eq_zero {ι : Type*} [Fintype ι] (μ : Finset ι → ℝ) :
    prob μ (fun _ => False) = 0 := by
  simp [prob]

/-- From Fact 2.25 (`fact_2_25`): `P_μ[(A ∩ T).Nonempty] ≤ x(A)`. -/
private theorem prob_inter_nonempty_le_sum {V : Type*} [Fintype V] [DecidableEq V]
    (P : PolygonSetting V) {μ : Finset (Sym2 V) → ℝ}
    (hdist : IsSpanningTreeDist P.E μ) (hmarg : HasMarginals μ P.E P.x)
    {A : Finset (Sym2 V)} (hAE : A ⊆ P.E) :
    prob μ (fun T => (A ∩ T).Nonempty) ≤ ∑ e ∈ A, P.x e := by
  have hf := fact_2_25 hdist hmarg hAE
  have hcompl : prob μ (fun T => (A ∩ T).Nonempty) = 1 - prob μ (fun T => T ∩ A = ∅) := by
    rw [← prob_not_eq_one_sub hdist.1]
    unfold prob
    refine sum_congr rfl fun T _ => ?_
    have hiff : (A ∩ T).Nonempty ↔ ¬ T ∩ A = ∅ := by
      rw [inter_comm, nonempty_iff_ne_empty]
    by_cases h : T ∩ A = ∅ <;> simp [hiff, h]
  linarith

private theorem prob_cutPartR_ne_one_le {V : Type*} [Fintype V] [DecidableEq V]
    (P : PolygonSetting V) {μ : Finset (Sym2 V) → ℝ} {η : ℝ}
    (hdist : IsSpanningTreeDist P.E μ) (hmarg : HasMarginals μ P.E P.x)
    {L : Finset V} (hL : P.IsZNearMinCut η L) (hLR_ex : P.CrossedOnRight η L) :
    prob μ (fun T => (P.cutPartR η L ∩ T).card ≠ 1) ≤ 5 * η := by
  obtain ⟨hLR, hLR_cross, _, _⟩ := P.cutRight_spec hLR_ex
  have hL_x : IsNearMinCut P.E P.x (2 * η) L := P.isNearMinCut_x_of_isZNearMinCut hL
  have hLR_x : IsNearMinCut P.E P.x (2 * η) (P.cutRight η L) := P.isNearMinCut_x_of_isZNearMinCut hLR
  have hdec := lemma_2_5 (graphXLocal P) hLR.2.1 hLR.2.2.1 hL.2.1 hL.2.2.1 hLR_cross.1 hLR_x hL_x
  have hA_nmc : IsNearMinCut (graphXLocal P).E (graphXLocal P).x (4 * η) (L ∩ P.cutRight η L) := by
    have h1 := hdec.1
    rw [inter_comm] at h1
    unfold IsNearMinCut at h1 ⊢
    dsimp [graphXLocal] at h1 ⊢
    linarith
  have hB_nmc : IsNearMinCut (graphXLocal P).E (graphXLocal P).x (4 * η) (P.cutRight η L \ L) := by
    have h1 := hdec.2.2.1
    unfold IsNearMinCut at h1 ⊢
    dsimp [graphXLocal] at h1 ⊢
    linarith
  have hAB_union : (L ∩ P.cutRight η L) ∪ (P.cutRight η L \ L) = P.cutRight η L := by
    ext v; simp only [mem_union, mem_inter, mem_sdiff]; tauto
  have hAB_nmc : IsNearMinCut (graphXLocal P).E (graphXLocal P).x (2 * η)
      ((L ∩ P.cutRight η L) ∪ (P.cutRight η L \ L)) := by
    rw [hAB_union]; exact hLR_x
  have hA_ne : (L ∩ P.cutRight η L).Nonempty := by
    rw [inter_comm]; exact hLR_cross.1.1
  have hB_ne : (P.cutRight η L \ L).Nonempty := hLR_cross.1.2.1
  have hdisj : Disjoint (L ∩ P.cutRight η L) (P.cutRight η L \ L) := by
    rw [Finset.disjoint_left]; intro v h1 h2; exact (mem_sdiff.mp h2).2 (mem_inter.mp h1).1
  have hcor := corollary_2_24 (G := graphXLocal P) hdist hmarg hdisj hA_ne hB_ne
    (fun h => hL.2.1 (mem_inter.mp h).1) (fun h => hL.2.2.1 (mem_inter.mp h).1)
    (fun h => hLR.2.1 (mem_sdiff.mp h).1) (fun h => hLR.2.2.1 (mem_sdiff.mp h).1)
    hA_nmc hB_nmc hAB_nmc
  rw [prob_not_eq_one_sub hdist.1]
  unfold PolygonSetting.cutPartR
  dsimp [graphXLocal] at hcor
  linarith

private theorem prob_cutPartL_ne_one_le {V : Type*} [Fintype V] [DecidableEq V]
    (P : PolygonSetting V) {μ : Finset (Sym2 V) → ℝ} {η : ℝ}
    (hdist : IsSpanningTreeDist P.E μ) (hmarg : HasMarginals μ P.E P.x)
    {R : Finset V} (hR : P.IsZNearMinCut η R) (hRL_ex : P.CrossedOnLeft η R) :
    prob μ (fun T => (P.cutPartL η R ∩ T).card ≠ 1) ≤ 5 * η := by
  obtain ⟨hRL, hRL_cross, _, _⟩ := P.cutLeft_spec hRL_ex
  have hR_x : IsNearMinCut P.E P.x (2 * η) R := P.isNearMinCut_x_of_isZNearMinCut hR
  have hRL_x : IsNearMinCut P.E P.x (2 * η) (P.cutLeft η R) := P.isNearMinCut_x_of_isZNearMinCut hRL
  have hdec := lemma_2_5 (graphXLocal P) hRL.2.1 hRL.2.2.1 hR.2.1 hR.2.2.1 hRL_cross.1 hRL_x hR_x
  have hA_nmc : IsNearMinCut (graphXLocal P).E (graphXLocal P).x (4 * η) (R ∩ P.cutLeft η R) := by
    have h1 := hdec.1
    rw [inter_comm] at h1
    unfold IsNearMinCut at h1 ⊢
    dsimp [graphXLocal] at h1 ⊢
    linarith
  have hB_nmc : IsNearMinCut (graphXLocal P).E (graphXLocal P).x (4 * η) (P.cutLeft η R \ R) := by
    have h1 := hdec.2.2.1
    unfold IsNearMinCut at h1 ⊢
    dsimp [graphXLocal] at h1 ⊢
    linarith
  have hAB_union : (R ∩ P.cutLeft η R) ∪ (P.cutLeft η R \ R) = P.cutLeft η R := by
    ext v; simp only [mem_union, mem_inter, mem_sdiff]; tauto
  have hAB_nmc : IsNearMinCut (graphXLocal P).E (graphXLocal P).x (2 * η)
      ((R ∩ P.cutLeft η R) ∪ (P.cutLeft η R \ R)) := by
    rw [hAB_union]; exact hRL_x
  have hA_ne : (R ∩ P.cutLeft η R).Nonempty := by
    rw [inter_comm]; exact hRL_cross.1.1
  have hB_ne : (P.cutLeft η R \ R).Nonempty := hRL_cross.1.2.1
  have hdisj : Disjoint (R ∩ P.cutLeft η R) (P.cutLeft η R \ R) := by
    rw [Finset.disjoint_left]; intro v h1 h2; exact (mem_sdiff.mp h2).2 (mem_inter.mp h1).1
  have hcor := corollary_2_24 (G := graphXLocal P) hdist hmarg hdisj hA_ne hB_ne
    (fun h => hR.2.1 (mem_inter.mp h).1) (fun h => hR.2.2.1 (mem_inter.mp h).1)
    (fun h => hRL.2.1 (mem_sdiff.mp h).1) (fun h => hRL.2.2.1 (mem_sdiff.mp h).1)
    hA_nmc hB_nmc hAB_nmc
  rw [prob_not_eq_one_sub hdist.1]
  unfold PolygonSetting.cutPartL
  dsimp [graphXLocal] at hcor
  linarith

private theorem prob_cutPartO_nonempty_le {V : Type*} [Fintype V] [DecidableEq V]
    (P : PolygonSetting V) {μ : Finset (Sym2 V) → ℝ} {η : ℝ} (hη : η < 1)
    (hdist : IsSpanningTreeDist P.E μ) (hmarg : HasMarginals μ P.E P.x)
    {S : Finset V} (hS : P.IsZNearMinCut η S) (hboth : P.CrossedOnBothSides η S) :
    prob μ (fun T => (P.cutPartO η S ∩ T).Nonempty) ≤ 4 * η := by
  obtain ⟨hSL, hSLL, _, _⟩ := P.cutLeft_spec hboth.1
  obtain ⟨hSR, hSRR, _, _⟩ := P.cutRight_spec hboth.2
  have hS_x : IsNearMinCut P.E P.x (2 * η) S := P.isNearMinCut_x_of_isZNearMinCut hS
  have hSL_x : IsNearMinCut P.E P.x (2 * η) (P.cutLeft η S) := P.isNearMinCut_x_of_isZNearMinCut hSL
  have hSR_x : IsNearMinCut P.E P.x (2 * η) (P.cutRight η S) := P.isNearMinCut_x_of_isZNearMinCut hSR
  have hL_ge : 1 - η ≤ ∑ e ∈ P.cutPartL η S, P.x e := by
    have h6 := (lemma_2_6 (graphXLocal P) hSL.2.1 hSL.2.2.1 hS.2.1 hS.2.2.1 hSLL.1 hSL_x hS_x).1
    unfold PolygonSetting.cutPartL
    rw [inter_comm S (P.cutLeft η S)]
    simpa [graphXLocal] using h6
  have hR_ge : 1 - η ≤ ∑ e ∈ P.cutPartR η S, P.x e := by
    have h6 := (lemma_2_6 (graphXLocal P) hSR.2.1 hSR.2.2.1 hS.2.1 hS.2.2.1 hSRR.1 hSR_x hS_x).1
    unfold PolygonSetting.cutPartR
    rw [inter_comm S (P.cutRight η S)]
    simpa [graphXLocal] using h6
  have hsplit := P.sum_cut_eq_parts hη hS hboth P.x
  unfold IsNearMinCut at hS_x
  have hO_le : ∑ e ∈ P.cutPartO η S, P.x e ≤ 4 * η := by linarith
  have hprob := prob_inter_nonempty_le_sum P hdist hmarg
    ((P.cutPartO_subset_cut η S).trans (cut_subset _ _))
  linarith

/-- **Lemma 4.4** (`lem:OPT-edge-increase-prob-xed-both-sides`, Section 4.1):
for any OPT edge `e*`, `P_μ[ℐ₂(e*)] ≤ 18 η`. -/
theorem lemma_4_4 {V : Type*} [Fintype V] [DecidableEq V] (P : PolygonSetting V)
    {μ : Finset (Sym2 V) → ℝ} {η : ℝ}
    (hdist : IsSpanningTreeDist P.E μ) (hmarg : HasMarginals μ P.E P.x)
    (hη0 : 0 ≤ η) (hη : η < 1) (e : Sym2 V) :
    prob μ (P.optIncreaseEvent η e) ≤ 18 * η := by
  let B₁ : Finset (Sym2 V) → Prop := fun T =>
    ∃ L, P.leftCutOfEdge η e = some L ∧ (P.cutPartR η L ∩ T).card ≠ 1
  let B₂ : Finset (Sym2 V) → Prop := fun T =>
    ∃ R, P.rightCutOfEdge η e = some R ∧ (P.cutPartL η R ∩ T).card ≠ 1
  let B₃ : Finset (Sym2 V) → Prop := fun T =>
    ∃ L, P.leftCutOfEdge η e = some L ∧ (P.cutPartO η L ∩ T).Nonempty
  let B₄ : Finset (Sym2 V) → Prop := fun T =>
    ∃ R, P.rightCutOfEdge η e = some R ∧ (P.cutPartO η R ∩ T).Nonempty
  have hsub : ∀ T, P.optIncreaseEvent η e T → (B₁ T ∨ B₂ T) ∨ (B₃ T ∨ B₄ T) := by
    intro T hT
    unfold PolygonSetting.optIncreaseEvent at hT
    by_contra hnot
    apply hT
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro L hL
      by_contra hne
      exact hnot (Or.inl (Or.inl ⟨L, hL, hne⟩))
    · intro R hR
      by_contra hne
      exact hnot (Or.inl (Or.inr ⟨R, hR, hne⟩))
    · intro L hL
      by_contra hne
      exact hnot (Or.inr (Or.inl ⟨L, hL, nonempty_iff_ne_empty.mpr hne⟩))
    · intro R hR
      by_contra hne
      exact hnot (Or.inr (Or.inr ⟨R, hR, nonempty_iff_ne_empty.mpr hne⟩))
  have hB₁ : prob μ B₁ ≤ 5 * η := by
    rcases Option.eq_none_or_eq_some (P.leftCutOfEdge η e) with hnone | ⟨L, hL⟩
    · have hle : prob μ B₁ ≤ prob μ (fun _ => False) :=
        prob_mono hdist.1 fun T ⟨L', hL', _⟩ => by rw [hnone] at hL'; simp at hL'
      rw [prob_false_eq_zero] at hle; linarith
    · have hspec := P.leftCutOfEdge_spec hL
      have hle : prob μ B₁ ≤ prob μ (fun T => (P.cutPartR η L ∩ T).card ≠ 1) :=
        prob_mono hdist.1 fun T ⟨L', hL', hne⟩ => by
          rw [hL] at hL'; cases hL'; exact hne
      exact hle.trans (prob_cutPartR_ne_one_le P hdist hmarg hspec.1 hspec.2.1.2)
  have hB₂ : prob μ B₂ ≤ 5 * η := by
    rcases Option.eq_none_or_eq_some (P.rightCutOfEdge η e) with hnone | ⟨R, hR⟩
    · have hle : prob μ B₂ ≤ prob μ (fun _ => False) :=
        prob_mono hdist.1 fun T ⟨R', hR', _⟩ => by rw [hnone] at hR'; simp at hR'
      rw [prob_false_eq_zero] at hle; linarith
    · have hspec := P.rightCutOfEdge_spec hR
      have hle : prob μ B₂ ≤ prob μ (fun T => (P.cutPartL η R ∩ T).card ≠ 1) :=
        prob_mono hdist.1 fun T ⟨R', hR', hne⟩ => by
          rw [hR] at hR'; cases hR'; exact hne
      exact hle.trans (prob_cutPartL_ne_one_le P hdist hmarg hspec.1 hspec.2.1.1)
  have hB₃ : prob μ B₃ ≤ 4 * η := by
    rcases Option.eq_none_or_eq_some (P.leftCutOfEdge η e) with hnone | ⟨L, hL⟩
    · have hle : prob μ B₃ ≤ prob μ (fun _ => False) :=
        prob_mono hdist.1 fun T ⟨L', hL', _⟩ => by rw [hnone] at hL'; simp at hL'
      rw [prob_false_eq_zero] at hle; linarith
    · have hspec := P.leftCutOfEdge_spec hL
      have hle : prob μ B₃ ≤ prob μ (fun T => (P.cutPartO η L ∩ T).Nonempty) :=
        prob_mono hdist.1 fun T ⟨L', hL', hne⟩ => by
          rw [hL] at hL'; cases hL'; exact hne
      exact hle.trans (prob_cutPartO_nonempty_le P hη hdist hmarg hspec.1 hspec.2.1)
  have hB₄ : prob μ B₄ ≤ 4 * η := by
    rcases Option.eq_none_or_eq_some (P.rightCutOfEdge η e) with hnone | ⟨R, hR⟩
    · have hle : prob μ B₄ ≤ prob μ (fun _ => False) :=
        prob_mono hdist.1 fun T ⟨R', hR', _⟩ => by rw [hnone] at hR'; simp at hR'
      rw [prob_false_eq_zero] at hle; linarith
    · have hspec := P.rightCutOfEdge_spec hR
      have hle : prob μ B₄ ≤ prob μ (fun T => (P.cutPartO η R ∩ T).Nonempty) :=
        prob_mono hdist.1 fun T ⟨R', hR', hne⟩ => by
          rw [hR] at hR'; cases hR'; exact hne
      exact hle.trans (prob_cutPartO_nonempty_le P hη hdist hmarg hspec.1 hspec.2.1)
  have hu1 := prob_mono hdist.1 hsub
  have hu2 := prob_or_le hdist.1 (fun T => B₁ T ∨ B₂ T) (fun T => B₃ T ∨ B₄ T)
  have hu3 := prob_or_le hdist.1 B₁ B₂
  have hu4 := prob_or_le hdist.1 B₃ B₄
  linarith

end Lemma44

/-! ### Lemma 4.5 (`lem:xed-both-sides-one-increases`) -/

section Lemma45

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- If `S ⊆ R` share the same left endpoint and `S` is crossed on the left, then `R_L = S_L` and
`δ(R)_L = δ(S)_L`. -/
private theorem cutPartL_eq_of_same_leftEnd (P : PolygonSetting V) {η : ℝ} (hη : η < 1)
    {S R : Finset V} (hS : P.IsZNearMinCut η S) (hR : P.IsZNearMinCut η R)
    (hSL_ex : P.CrossedOnLeft η S) (hRL_ex : P.CrossedOnLeft η R)
    (hlEq : P.leftEnd S = P.leftEnd R) (hrLe : P.rightEnd S ≤ P.rightEnd R) :
    P.cutLeft η R = P.cutLeft η S ∧ P.cutPartL η R = P.cutPartL η S := by
  obtain ⟨hSL, hSLL, _, _⟩ := P.cutLeft_spec hSL_ex
  obtain ⟨hRL, hRLL, hRL_inter, hRL_card⟩ := P.cutLeft_spec hRL_ex
  have hSi := P.isOptInterval_of_isZNearMinCut hη hS
  have hRi := P.isOptInterval_of_isZNearMinCut hη hR
  have hSLi := P.isOptInterval_of_isZNearMinCut hη hSL
  have hRLi := P.isOptInterval_of_isZNearMinCut hη hRL
  have hSL_cr_S := (P.crossesOnLeft_iff_ends hSLi hSi).mp hSLL
  have hSL_cr_R : P.CrossesOnLeft (P.cutLeft η S) R :=
    (P.crossesOnLeft_iff_ends hSLi hRi).mpr (by omega)
  have hSL_inter_eq : P.cutLeft η S ∩ R = P.cutLeft η S ∩ S := by
    rw [P.inter_eq_interval_of_crossesOnLeft hSLi hRi hSL_cr_R,
      P.inter_eq_interval_of_crossesOnLeft hSLi hSi hSLL, hlEq]
  have hRL_cr_R := (P.crossesOnLeft_iff_ends hRLi hRi).mp hRLL
  have hRL_inter_le := hRL_inter _ hSL hSL_cr_R
  have hRL_inter_card := P.card_inter_of_crossesOnLeft hRLi hRi hRLL
  have hSL_inter_card := P.card_inter_of_crossesOnLeft hSLi hRi hSL_cr_R
  have hRL_cr_S : P.CrossesOnLeft (P.cutLeft η R) S :=
    (P.crossesOnLeft_iff_ends hRLi hSi).mpr (by omega)
  have hRL_inter_eq : P.cutLeft η R ∩ S = P.cutLeft η R ∩ R := by
    rw [P.inter_eq_interval_of_crossesOnLeft hRLi hSi hRL_cr_S,
      P.inter_eq_interval_of_crossesOnLeft hRLi hRi hRLL, hlEq]
  have hEq_RL_SL : P.cutLeft η R = P.cutLeft η S := by
    apply P.cutLeft_unique hη hS hRL hRL_cr_S
    · intro C hC hCL
      have hCi := P.isOptInterval_of_isZNearMinCut hη hC
      have hC_cr_S := (P.crossesOnLeft_iff_ends hCi hSi).mp hCL
      have hC_cr_R : P.CrossesOnLeft C R := (P.crossesOnLeft_iff_ends hCi hRi).mpr (by omega)
      have hCR_eq : C ∩ S = C ∩ R := by
        rw [P.inter_eq_interval_of_crossesOnLeft hCi hSi hCL,
          P.inter_eq_interval_of_crossesOnLeft hCi hRi hC_cr_R, hlEq]
      rw [hRL_inter_eq, hCR_eq]
      exact hRL_inter C hC hC_cr_R
    · intro C hC hCL hCeq
      have hCi := P.isOptInterval_of_isZNearMinCut hη hC
      have hC_cr_S := (P.crossesOnLeft_iff_ends hCi hSi).mp hCL
      have hC_cr_R : P.CrossesOnLeft C R := (P.crossesOnLeft_iff_ends hCi hRi).mpr (by omega)
      have hCR_eq : C ∩ R = C ∩ S := by
        rw [P.inter_eq_interval_of_crossesOnLeft hCi hRi hC_cr_R,
          P.inter_eq_interval_of_crossesOnLeft hCi hSi hCL, hlEq]
      exact hRL_card C hC hC_cr_R (by rw [hCR_eq, hCeq, hRL_inter_eq])
  refine ⟨hEq_RL_SL, ?_⟩
  unfold PolygonSetting.cutPartL
  rw [hEq_RL_SL]
  have h1 : R ∩ P.cutLeft η S = S ∩ P.cutLeft η S := by
    rw [inter_comm R, inter_comm S, hSL_inter_eq]
  have h2 : P.cutLeft η S \ R = P.cutLeft η S \ S := by
    rw [P.sdiff_eq_interval_of_crossesOnLeft hSLi hRi hSL_cr_R,
      P.sdiff_eq_interval_of_crossesOnLeft hSLi hSi hSLL, hlEq]
  rw [h1, h2]

/-- Symmetric to `cutPartL_eq_of_same_leftEnd`: if `S ⊆ L` share the same right endpoint and `S`
is crossed on the right, then `L_R = S_R` and `δ(L)_R = δ(S)_R`. -/
private theorem cutPartR_eq_of_same_rightEnd (P : PolygonSetting V) {η : ℝ} (hη : η < 1)
    {S L : Finset V} (hS : P.IsZNearMinCut η S) (hL : P.IsZNearMinCut η L)
    (hSR_ex : P.CrossedOnRight η S) (hLR_ex : P.CrossedOnRight η L)
    (hrEq : P.rightEnd S = P.rightEnd L) (hlLe : P.leftEnd L ≤ P.leftEnd S) :
    P.cutRight η L = P.cutRight η S ∧ P.cutPartR η L = P.cutPartR η S := by
  obtain ⟨hSR, hSRR, _, _⟩ := P.cutRight_spec hSR_ex
  obtain ⟨hLR, hLRR, hLR_inter, hLR_card⟩ := P.cutRight_spec hLR_ex
  have hSi := P.isOptInterval_of_isZNearMinCut hη hS
  have hLi := P.isOptInterval_of_isZNearMinCut hη hL
  have hSRi := P.isOptInterval_of_isZNearMinCut hη hSR
  have hLRi := P.isOptInterval_of_isZNearMinCut hη hLR
  have hSR_cr_S := (P.crossesOnRight_iff_ends hSRi hSi).mp hSRR
  have hSR_cr_L : P.CrossesOnRight (P.cutRight η S) L :=
    (P.crossesOnRight_iff_ends hSRi hLi).mpr (by omega)
  have hSR_inter_eq : P.cutRight η S ∩ L = P.cutRight η S ∩ S := by
    rw [P.inter_eq_interval_of_crossesOnRight hSRi hLi hSR_cr_L,
      P.inter_eq_interval_of_crossesOnRight hSRi hSi hSRR, hrEq]
  have hLR_cr_L := (P.crossesOnRight_iff_ends hLRi hLi).mp hLRR
  have hLR_inter_le := hLR_inter _ hSR hSR_cr_L
  have hLR_inter_card := P.card_inter_of_crossesOnRight hLRi hLi hLRR
  have hSR_inter_card := P.card_inter_of_crossesOnRight hSRi hLi hSR_cr_L
  have hLR_cr_S : P.CrossesOnRight (P.cutRight η L) S :=
    (P.crossesOnRight_iff_ends hLRi hSi).mpr (by omega)
  have hLR_inter_eq : P.cutRight η L ∩ S = P.cutRight η L ∩ L := by
    rw [P.inter_eq_interval_of_crossesOnRight hLRi hSi hLR_cr_S,
      P.inter_eq_interval_of_crossesOnRight hLRi hLi hLRR, hrEq]
  have hEq_LR_SR : P.cutRight η L = P.cutRight η S := by
    apply P.cutRight_unique hη hS hLR hLR_cr_S
    · intro C hC hCR
      have hCi := P.isOptInterval_of_isZNearMinCut hη hC
      have hC_cr_S := (P.crossesOnRight_iff_ends hCi hSi).mp hCR
      have hC_cr_L : P.CrossesOnRight C L := (P.crossesOnRight_iff_ends hCi hLi).mpr (by omega)
      have hCL_eq : C ∩ S = C ∩ L := by
        rw [P.inter_eq_interval_of_crossesOnRight hCi hSi hCR,
          P.inter_eq_interval_of_crossesOnRight hCi hLi hC_cr_L, hrEq]
      rw [hLR_inter_eq, hCL_eq]
      exact hLR_inter C hC hC_cr_L
    · intro C hC hCR hCeq
      have hCi := P.isOptInterval_of_isZNearMinCut hη hC
      have hC_cr_S := (P.crossesOnRight_iff_ends hCi hSi).mp hCR
      have hC_cr_L : P.CrossesOnRight C L := (P.crossesOnRight_iff_ends hCi hLi).mpr (by omega)
      have hCL_eq : C ∩ L = C ∩ S := by
        rw [P.inter_eq_interval_of_crossesOnRight hCi hLi hC_cr_L,
          P.inter_eq_interval_of_crossesOnRight hCi hSi hCR, hrEq]
      exact hLR_card C hC hC_cr_L (by rw [hCL_eq, hCeq, hLR_inter_eq])
  refine ⟨hEq_LR_SR, ?_⟩
  unfold PolygonSetting.cutPartR
  rw [hEq_LR_SR]
  have h1 : L ∩ P.cutRight η S = S ∩ P.cutRight η S := by
    rw [inter_comm L, inter_comm S, hSR_inter_eq]
  have h2 : P.cutRight η S \ L = P.cutRight η S \ S := by
    rw [P.sdiff_eq_interval_of_crossesOnRight hSRi hLi hSR_cr_L,
      P.sdiff_eq_interval_of_crossesOnRight hSRi hSi hSRR, hrEq]
  rw [h1, h2]

/-- **Lemma 4.5** (`lem:xed-both-sides-one-increases`, Section 4.1):
let `S` be an `η`-near minimum cut of `z` crossed on both sides, with left and right OPT boundary
edges `e*_L = leftOptEdge S` and `e*_R = rightOptEdge S`. For any edge set `T`, if `δ(S)_T ≠ 2`,
then at least one of `ℐ₂(e*_L)` or `ℐ₂(e*_R)` occurs. -/
theorem lemma_4_5 (P : PolygonSetting V) {η : ℝ} (hη : η < 1) {S : Finset V}
    (hS : P.IsZNearMinCut η S) (hboth : P.CrossedOnBothSides η S) {T : Finset (Sym2 V)}
    (hne2 : (cut P.E S ∩ T).card ≠ 2) :
    P.optIncreaseEvent η (P.leftOptEdge S) T ∨ P.optIncreaseEvent η (P.rightOptEdge S) T := by
  by_contra hnot
  push Not at hnot
  obtain ⟨hnotL, hnotR⟩ := hnot
  unfold PolygonSetting.optIncreaseEvent at hnotL hnotR
  push Not at hnotL hnotR
  obtain ⟨R, hR_eq⟩ := P.rightCutOfEdge_exists hS hboth
  obtain ⟨L, hL_eq⟩ := P.leftCutOfEdge_exists hS hboth
  have hR_spec := P.rightCutOfEdge_spec hR_eq
  have hL_spec := P.leftCutOfEdge_spec hL_eq
  have hSi := P.isOptInterval_of_isZNearMinCut hη hS
  have hRi := P.isOptInterval_of_isZNearMinCut hη hR_spec.1
  have hLi := P.isOptInterval_of_isZNearMinCut hη hL_spec.1
  obtain ⟨haS, habS, hbS, hSEq⟩ := P.eq_interval_leftEnd_rightEnd hSi
  obtain ⟨haR, habR, hbR, hREq⟩ := P.eq_interval_leftEnd_rightEnd hRi
  obtain ⟨haL, habL, hbL, hLEq⟩ := P.eq_interval_leftEnd_rightEnd hLi
  have hlEq_SR : P.leftEnd S = P.leftEnd R :=
    P.leftEnd_eq_of_leftOptEdge_eq hSi hRi hR_spec.2.2.1.symm
  have hrLe_SR : P.rightEnd S ≤ P.rightEnd R := by
    have hcard := hR_spec.2.2.2 S hS hboth rfl
    rw [P.card_eq_rightEnd_sub_leftEnd hSi, P.card_eq_rightEnd_sub_leftEnd hRi] at hcard
    omega
  have hrEq_SL : P.rightEnd S = P.rightEnd L :=
    P.rightEnd_eq_of_rightOptEdge_eq hSi hLi hL_spec.2.2.1.symm
  have hlLe_LS : P.leftEnd L ≤ P.leftEnd S := by
    have hcard := hL_spec.2.2.2 S hS hboth rfl
    rw [P.card_eq_rightEnd_sub_leftEnd hSi, P.card_eq_rightEnd_sub_leftEnd hLi] at hcard
    omega
  have hS_sub_R : S ⊆ R := (P.rightCutOfEdge_subset_and_unique hη hR_eq hS hboth rfl).1
  have hS_sub_L : S ⊆ L := (P.leftCutOfEdge_subset_and_unique hη hL_eq hS hboth rfl).1
  have hpartL : P.cutPartL η R = P.cutPartL η S :=
    (cutPartL_eq_of_same_leftEnd P hη hS hR_spec.1 hboth.1 hR_spec.2.1.1 hlEq_SR hrLe_SR).2
  have hpartR : P.cutPartR η L = P.cutPartR η S :=
    (cutPartR_eq_of_same_rightEnd P hη hS hL_spec.1 hboth.2 hL_spec.2.1.2 hrEq_SL hlLe_LS).2
  have hcardL : (P.cutPartL η S ∩ T).card = 1 := by
    rw [← hpartL]; exact hnotL.2.1 R hR_eq
  have hcardR : (P.cutPartR η S ∩ T).card = 1 := by
    rw [← hpartR]; exact hnotR.1 L hL_eq
  have hO_R : P.cutPartO η R ∩ T = ∅ := hnotL.2.2.2 R hR_eq
  have hO_L : P.cutPartO η L ∩ T = ∅ := hnotR.2.2.1 L hL_eq
  -- Show `δ(S)_O ∩ T = ∅` by showing `δ(S)_O ⊆ δ(R)_O ∪ δ(L)_O`.
  have hO_S : P.cutPartO η S ∩ T = ∅ := by
    rw [eq_empty_iff_forall_notMem]
    intro e he
    obtain ⟨heO, heT⟩ := mem_inter.mp he
    have heCut : e ∈ cut P.E S := (mem_sdiff.mp heO).1
    have heNotLR : e ∉ P.cutPartL η S ∪ P.cutPartR η S := (mem_sdiff.mp heO).2
    have heNotL : e ∉ P.cutPartL η S := fun h => heNotLR (mem_union_left _ h)
    have heNotR : e ∉ P.cutPartR η S := fun h => heNotLR (mem_union_right _ h)
    have huv : ∃ u v, e = s(u, v) ∧ u ∈ S ∧ v ∉ S := by
      induction e using Sym2.ind with
      | _ a b =>
        rw [mem_cut] at heCut
        rcases heCut.2 with ⟨ha, hb⟩ | ⟨hb, ha⟩
        · exact ⟨a, b, rfl, ha, hb⟩
        · exact ⟨b, a, Sym2.eq_swap, hb, ha⟩
    obtain ⟨u, v, rfl, huS, hvS⟩ := huv
    have heE : s(u, v) ∈ P.E := cut_subset _ _ heCut
    have hvpos : (P.pos v).val < P.leftEnd S ∨ P.rightEnd S ≤ (P.pos v).val := by
      rw [hSEq, P.mem_interval] at hvS; omega
    rcases hvpos with hvleft | hvright
    · -- `v` is to the left of `S` (including `v = u₀`): `e ∈ δ(R)_O`.
      have hvR : v ∉ R := by rw [hREq, P.mem_interval]; omega
      have heCutR : s(u, v) ∈ cut P.E R :=
        mem_cut.mpr ⟨heE, Or.inl ⟨hS_sub_R huS, hvR⟩⟩
      have heNotRL : s(u, v) ∉ P.cutPartL η R := by rw [hpartL]; exact heNotL
      have heNotRR : s(u, v) ∉ P.cutPartR η R := by
        intro hmem
        rw [PolygonSetting.cutPartR, mem_edgesBetween] at hmem
        obtain ⟨hRR, hRRR, _, _⟩ := P.cutRight_spec hR_spec.2.1.2
        have hRRi := P.isOptInterval_of_isZNearMinCut hη hRR
        rcases hmem.2 with ⟨_, hvRR⟩ | ⟨hvRR, _⟩
        · rw [P.sdiff_eq_interval_of_crossesOnRight hRRi hRi hRRR, P.mem_interval] at hvRR
          omega
        · exact hvR (mem_inter.mp hvRR).1
      have heOR : s(u, v) ∈ P.cutPartO η R :=
        mem_sdiff.mpr ⟨heCutR, fun h => (mem_union.mp h).elim heNotRL heNotRR⟩
      have : s(u, v) ∈ P.cutPartO η R ∩ T := mem_inter.mpr ⟨heOR, heT⟩
      rw [hO_R] at this
      exact notMem_empty _ this
    · -- `v` is to the right of `S` (including `v = v₀`): `e ∈ δ(L)_O`.
      have hvL : v ∉ L := by rw [hLEq, P.mem_interval]; omega
      have heCutL : s(u, v) ∈ cut P.E L :=
        mem_cut.mpr ⟨heE, Or.inl ⟨hS_sub_L huS, hvL⟩⟩
      have heNotLR' : s(u, v) ∉ P.cutPartR η L := by rw [hpartR]; exact heNotR
      have heNotLL : s(u, v) ∉ P.cutPartL η L := by
        intro hmem
        rw [PolygonSetting.cutPartL, mem_edgesBetween] at hmem
        obtain ⟨hLL, hLLL, _, _⟩ := P.cutLeft_spec hL_spec.2.1.1
        have hLLi := P.isOptInterval_of_isZNearMinCut hη hLL
        rcases hmem.2 with ⟨_, hvLL⟩ | ⟨hvLL, _⟩
        · rw [P.sdiff_eq_interval_of_crossesOnLeft hLLi hLi hLLL, P.mem_interval] at hvLL
          omega
        · exact hvL (mem_inter.mp hvLL).1
      have heOL : s(u, v) ∈ P.cutPartO η L :=
        mem_sdiff.mpr ⟨heCutL, fun h => (mem_union.mp h).elim heNotLL heNotLR'⟩
      have : s(u, v) ∈ P.cutPartO η L ∩ T := mem_inter.mpr ⟨heOL, heT⟩
      rw [hO_L] at this
      exact notMem_empty _ this
  have h2 : (cut P.E S ∩ T).card = 2 := by
    rw [P.card_cut_inter_eq_parts hη hS hboth T, hcardL, hcardR, hO_S, card_empty]
  exact hne2 h2

end Lemma45

/-! ### Theorem 4.2 (`thm:cutsbothsides`) -/

/-- **Theorem 4.2** (`thm:cutsbothsides`, Section 4.1): proof of `Theorem_4_2_Statement`,
following `polygons.tex:304–311`. -/
theorem theorem_4_2 : Theorem_4_2_Statement := by
  intro V _ _ P μ η β hdist hmarg hη0 hη hβ
  have hη1 : η < 1 := by linarith
  refine ⟨P.bothSidesSlack η β, ?_, ?_, ?_⟩
  · -- Nonnegativity of `s*` on `E*`.
    intro T _ e _
    unfold PolygonSetting.bothSidesSlack
    split_ifs <;> linarith
  · -- Cuts crossed on both sides: `s(δ(S)) + s*(δ(S)) ≥ 0` when `δ(S)_T` is odd.
    intro T _ s hs S hS hboth hodd
    have hne2 : (cut P.E S ∩ T).card ≠ 2 := by
      intro h2; rw [h2] at hodd; exact (by decide : ¬ Odd 2) hodd
    have hinc := lemma_4_5 P hη1 hS hboth hne2
    have hSi := P.isOptInterval_of_isZNearMinCut hη1 hS
    obtain ⟨hpair, hne_edges⟩ := P.cut_Eopt_eq_pair_optEdges hSi
    have hs_ge : -(∑ e ∈ cut P.E S, P.x e) * β ≤ ∑ e ∈ cut P.E S, s e := by
      rw [neg_mul, sum_mul, ← sum_neg_distrib]
      exact sum_le_sum fun e he => hs e (cut_subset _ _ he)
    have hx_le : ∑ e ∈ cut P.E S, P.x e ≤ 2 + 2 * η := P.isNearMinCut_x_of_isZNearMinCut hS
    have hs_ge2 : -(2 + 2 * η) * β ≤ ∑ e ∈ cut P.E S, s e := by nlinarith
    have hsstar_ge : (202 / 100 : ℝ) * β ≤ ∑ e ∈ cut P.Eopt S, P.bothSidesSlack η β T e := by
      rw [hpair, sum_pair hne_edges]
      have hnnL : 0 ≤ P.bothSidesSlack η β T (P.leftOptEdge S) := by
        unfold PolygonSetting.bothSidesSlack; split_ifs <;> linarith
      have hnnR : 0 ≤ P.bothSidesSlack η β T (P.rightOptEdge S) := by
        unfold PolygonSetting.bothSidesSlack; split_ifs <;> linarith
      rcases hinc with hL | hR
      · have hval : P.bothSidesSlack η β T (P.leftOptEdge S) = (202 / 100 : ℝ) * β := by
          unfold PolygonSetting.bothSidesSlack; simp only [hL, ↓reduceIte]
        linarith
      · have hval : P.bothSidesSlack η β T (P.rightOptEdge S) = (202 / 100 : ℝ) * β := by
          unfold PolygonSetting.bothSidesSlack; simp only [hR, ↓reduceIte]
        linarith
    nlinarith
  · -- Expected value bound: `E[s*_{e*}] ≤ 18 η · 2.02 β ≤ 37 η β`.
    intro e _
    have hexp : expect μ (fun T => P.bothSidesSlack η β T e) =
        (202 / 100 : ℝ) * β * prob μ (P.optIncreaseEvent η e) := by
      unfold expect prob PolygonSetting.bothSidesSlack
      rw [mul_sum]
      refine sum_congr rfl fun T _ => ?_
      by_cases h : P.optIncreaseEvent η e T <;> simp [h]
      ring
    have hprob := lemma_4_4 P hdist hmarg hη0 hη1 e
    rw [hexp]
    have hstep : (202 / 100 : ℝ) * β * prob μ (P.optIncreaseEvent η e) ≤
        (202 / 100 : ℝ) * β * (18 * η) :=
      mul_le_mul_of_nonneg_left hprob (by linarith)
    nlinarith

end -- public section

end MetricTSP
