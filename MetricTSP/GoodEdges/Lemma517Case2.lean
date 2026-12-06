module

public import MetricTSP.GoodEdges.Defs
public import MetricTSP.Basic.Polytopes
public import MetricTSP.Basic.SpanningTrees
public import MetricTSP.Basic.Measures

import MetricTSP.GoodEdges.ProbHelpers
import MetricTSP.GoodEdges.BernoulliHelpers
import MetricTSP.GoodEdges.Lemma517Case1
import MetricTSP.Cuts.Basic
import MetricTSP.Prelim.StronglyRayleigh
import MetricTSP.Prelim.BernoulliSums
import MetricTSP.Gurvits.UpDownTruncation
import MetricTSP.Gurvits.CondCount
import MetricTSP.Cited.Proofs.Hurwitz
import MetricTSP.Cited.Proofs.StronglyRayleigh
import MetricTSP.Cited.Proofs.RankSeq
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Case 2 of Lemma 5.17 (`lem:one-of-two-good`)

This file provides `lemma_5_17_case2` (`probabilistic.tex:267–290`): under
`E_ν[W_T | e_T = 0] ≤ E_ν[W_T] + 0.405` and `E_ν[V_T | e_T = 0] ≤ E_ν[V_T] + 0.03`, the half edge
`f = (v, w)` is (2-2) good (`3 ε_{1/2} ≤ probTwoTwoCond H μ v w`).
-/

@[expose] public section

namespace MetricTSP

open Finset

/-- Case 2 of Lemma 5.17 (`probabilistic.tex:267–290`):
under `E_ν[W_T | e_T = 0] ≤ E_ν[W_T] + 0.405` and `E_ν[V_T | e_T = 0] ≤ E_ν[V_T] + 0.03`,
the half edge `f = (v, w)` is (2-2) good. -/
theorem lemma_5_17_case2
    {V : Type} [Fintype V] [DecidableEq V]
    {x₀ : Sym2 V → ℝ} {u₀ v₀ : V} {ε_η ε₁₂ : ℝ}
    {H : Hierarchy x₀ u₀ v₀ ε_η} {μ ν : Finset (Sym2 V) → ℝ}
    {u v w : Finset V}
    (hE : ∀ e' ∈ H.E, ¬ e'.IsDiag)
    (hμ_prob : IsProbMeasure μ)
    (hν_def : ν = cond μ (fun T => IsTreeOn H.E u T ∧ IsTreeOn H.E v T ∧ IsTreeOn H.E w T))
    (hν_tree : IsSpanningTreeDist H.E ν) (hν_SR : IsStronglyRayleigh ν)
    (hu_ne : u.Nonempty) (hv_ne : v.Nonempty)
    (hdisj_uv : Disjoint u v) (hdisj_vw : Disjoint v w) (hdisj_uw : Disjoint u w)
    (hε₁₂_pos : 0 < ε₁₂) (hε₁₂ : ε₁₂ < 5 / 10000)
    (_hεη_nn : 0 ≤ ε_η) (hεη : ε_η ≤ ε₁₂ ^ 2)
    (hprob_uvw : 1 - 3 / 2 * ε_η ≤
      prob μ (fun T => IsTreeOn H.E u T ∧ IsTreeOn H.E v T ∧ IsTreeOn H.E w T))
    (hpos_vw : 0 < prob μ (fun T => IsTreeOn H.E v T ∧ IsTreeOn H.E w T))
    (_he_lo : 1 / 2 - ε₁₂ - 3 / 2 * ε_η ≤ expect ν (fun T => ((edgesBetween H.E u v ∩ T).card : ℝ)))
    (he_hi : expect ν (fun T => ((edgesBetween H.E u v ∩ T).card : ℝ)) ≤ 1 / 2 + ε₁₂)
    (he_le1 : ∀ T, ν T ≠ 0 → (edgesBetween H.E u v ∩ T).card ≤ 1)
    (hf_lo : 1 / 2 - ε₁₂ - 3 / 2 * ε_η ≤ expect ν (fun T => ((edgesBetween H.E v w ∩ T).card : ℝ)))
    (_hf_hi : expect ν (fun T => ((edgesBetween H.E v w ∩ T).card : ℝ)) ≤ 1 / 2 + ε₁₂)
    (hf_le1 : ∀ T, ν T ≠ 0 → (edgesBetween H.E v w ∩ T).card ≤ 1)
    (hVe_lo : 3 / 2 - ε₁₂ - 3 / 2 * ε_η ≤
      expect ν (fun T => (((cut H.E v \ edgesBetween H.E v w) ∩ T).card : ℝ)))
    (hVe_hi : expect ν (fun T => (((cut H.E v \ edgesBetween H.E v w) ∩ T).card : ℝ)) ≤
      3 / 2 + ε₁₂ + ε_η)
    (hW_lo : 3 / 2 - ε₁₂ - 3 / 2 * ε_η ≤
      expect ν (fun T => (((cut H.E w \ edgesBetween H.E v w) ∩ T).card : ℝ)))
    (hW_hi : expect ν (fun T => (((cut H.E w \ edgesBetween H.E v w) ∩ T).card : ℝ)) ≤
      3 / 2 + ε₁₂ + ε_η)
    (hVb_lo : 1 - 2 * ε₁₂ - 3 / 2 * ε_η ≤
      expect ν (fun T => (((cut H.E v \ (edgesBetween H.E u v ∪ edgesBetween H.E v w)) ∩ T).card : ℝ)))
    (hVb_hi : expect ν (fun T => (((cut H.E v \ (edgesBetween H.E u v ∪ edgesBetween H.E v w)) ∩ T).card : ℝ)) ≤
      1 + 2 * ε₁₂ + ε_η)
    (hW_up : expect (cond ν fun T => (edgesBetween H.E u v ∩ T).card = 0)
        (fun T => (((cut H.E w \ edgesBetween H.E v w) ∩ T).card : ℝ)) ≤
      expect ν (fun T => (((cut H.E w \ edgesBetween H.E v w) ∩ T).card : ℝ)) + 405 / 1000)
    (hV_up : expect (cond ν fun T => (edgesBetween H.E u v ∩ T).card = 0)
        (fun T => (((cut H.E v \ (edgesBetween H.E u v ∪ edgesBetween H.E v w)) ∩ T).card : ℝ)) ≤
      expect ν (fun T => (((cut H.E v \ (edgesBetween H.E u v ∪ edgesBetween H.E v w)) ∩ T).card : ℝ)) +
        3 / 100) :
    3 * ε₁₂ ≤ probTwoTwoCond H μ v w := by
  let e := edgesBetween H.E u v
  let f := edgesBetween H.E v w
  let V_b := cut H.E v \ (e ∪ f)
  let Ve := cut H.E v \ f
  let W := cut H.E w \ f
  have hεη_small : ε_η ≤ 25 / 100000000 := by nlinarith only [hεη, hε₁₂, hε₁₂_pos]
  have hdisj_ef : Disjoint e f := by
    rw [disjoint_left]; intro x hx1 hx2
    induction x using Sym2.ind with
    | _ a b =>
      rcases (mem_edgesBetween.mp hx1).2 with ⟨hau, hbv⟩ | ⟨hbu, hav⟩ <;>
      rcases (mem_edgesBetween.mp hx2).2 with ⟨hav', hbw⟩ | ⟨hbv', haw⟩
      · exact disjoint_left.mp hdisj_uv hau hav'
      · exact disjoint_left.mp hdisj_uw hau haw
      · exact disjoint_left.mp hdisj_uw hbu hbw
      · exact disjoint_left.mp hdisj_uv hbu hbv'
  have hdisj_Ve_W : Disjoint Ve W := by
    rw [disjoint_left]; intro x hx1 hx2
    induction x using Sym2.ind with
    | _ a b =>
      rcases mem_sdiff.mp hx1 with ⟨hcv, hnf⟩
      rcases mem_sdiff.mp hx2 with ⟨hcw, _⟩
      rcases mem_cut.mp hcv with ⟨hE', ⟨hav, hbv⟩ | ⟨hbv, hav⟩⟩ <;>
      rcases mem_cut.mp hcw with ⟨_, ⟨haw, hbw⟩ | ⟨hbw, haw⟩⟩
      · exact disjoint_left.mp hdisj_vw hav haw
      · exact hnf (mem_edgesBetween.mpr ⟨hE', Or.inl ⟨hav, hbw⟩⟩)
      · exact hnf (mem_edgesBetween.mpr ⟨hE', Or.inr ⟨hbv, haw⟩⟩)
      · exact disjoint_left.mp hdisj_vw hbv hbw
  have hdisj_Vb_W : Disjoint V_b W :=
    hdisj_Ve_W.mono_left (sdiff_subset_sdiff Subset.rfl subset_union_right)
  have hdisj_e_W : Disjoint e W := by
    rw [disjoint_left]; intro x hx1 hx2
    induction x using Sym2.ind with
    | _ a b =>
      rcases (mem_edgesBetween.mp hx1).2 with ⟨hau, hbv⟩ | ⟨hbu, hav⟩ <;>
      rcases (mem_cut.mp (mem_sdiff.mp hx2).1).2 with ⟨haw, _⟩ | ⟨hbw, _⟩
      · exact disjoint_left.mp hdisj_uw hau haw
      · exact disjoint_left.mp hdisj_vw hbv hbw
      · exact disjoint_left.mp hdisj_vw hav haw
      · exact disjoint_left.mp hdisj_uw hbu hbw
  have he_sub_Ve : e ⊆ Ve := by
    intro x hx
    refine mem_sdiff.mpr ⟨?_, disjoint_left.mp hdisj_ef hx⟩
    induction x using Sym2.ind with
    | _ a b =>
      rcases mem_edgesBetween.mp hx with ⟨hE', ⟨hau, hbv⟩ | ⟨hbu, hav⟩⟩
      · exact mem_cut.mpr ⟨hE', Or.inr ⟨hbv, disjoint_left.mp hdisj_uv hau⟩⟩
      · exact mem_cut.mpr ⟨hE', Or.inl ⟨hav, disjoint_left.mp hdisj_uv hbu⟩⟩
  have hVe_split : Ve = V_b ∪ e := by
    ext x; simp only [Ve, V_b, mem_union, mem_sdiff]
    constructor
    · intro ⟨hcut, hnf⟩
      by_cases hxe : x ∈ e
      · exact Or.inr hxe
      · exact Or.inl ⟨hcut, fun h => h.elim hxe hnf⟩
    · rintro (⟨hcut, hnef⟩ | hxe)
      · exact ⟨hcut, fun hxf => hnef (Or.inr hxf)⟩
      · exact mem_sdiff.mp (he_sub_Ve hxe)
  have hdisj_Vb_e : Disjoint V_b e := by
    rw [disjoint_left]; intro x hx1 hx2
    exact (mem_sdiff.mp hx1).2 (mem_union_left f hx2)
  have hf_sub_v : f ⊆ cut H.E v := by
    intro x hx
    induction x using Sym2.ind with
    | _ a b =>
      rcases mem_edgesBetween.mp hx with ⟨hE', ⟨hav, hbw⟩ | ⟨hbv, haw⟩⟩
      · exact mem_cut.mpr ⟨hE', Or.inl ⟨hav, disjoint_right.mp hdisj_vw hbw⟩⟩
      · exact mem_cut.mpr ⟨hE', Or.inr ⟨hbv, disjoint_right.mp hdisj_vw haw⟩⟩
  have hf_sub_w : f ⊆ cut H.E w := by
    intro x hx
    induction x using Sym2.ind with
    | _ a b =>
      rcases mem_edgesBetween.mp hx with ⟨hE', ⟨hav, hbw⟩ | ⟨hbv, haw⟩⟩
      · exact mem_cut.mpr ⟨hE', Or.inr ⟨hbw, disjoint_left.mp hdisj_vw hav⟩⟩
      · exact mem_cut.mpr ⟨hE', Or.inl ⟨haw, disjoint_left.mp hdisj_vw hbv⟩⟩
  -- Step 1: Condition `ν` on `f_T = 1` -> `ν_pf`.
  have hpf1_eq : prob ν (fun T => (f ∩ T).card = 1) = expect ν (fun T => ((f ∩ T).card : ℝ)) := by
    simp only [prob, expect]
    refine sum_congr rfl fun T _ => ?_
    by_cases hT : ν T = 0
    · simp [hT]
    · have hle : (f ∩ T).card ≤ 1 := hf_le1 T hT
      have hcases : (f ∩ T).card = 0 ∨ (f ∩ T).card = 1 := by omega
      rcases hcases with h0 | h1
      · simp [h0]
      · simp [h1]
  have hpf1_ge : 1 / 2 - ε₁₂ - 3 / 2 * ε_η ≤ prob ν (fun T => (f ∩ T).card = 1) := by
    linarith only [hpf1_eq, hf_lo]
  have hpf1_pos : 0 < prob ν (fun T => (f ∩ T).card = 1) := by
    linarith only [hpf1_ge, hε₁₂, hεη_small]
  let ν_pf := cond ν (fun T => (f ∩ T).card = 1)
  have hhom_ν : IsHomogeneous ν (Fintype.card V - 1) := isSpanningTreeDist_isHomogeneous hE hν_tree
  have h12_f := fact_2_12_maxCard hν_tree.1 hν_SR hhom_ν (F := f) (k := 1) hf_le1 hpf1_pos
  have hνpf_prob : IsProbMeasure ν_pf := isProbMeasure_cond hν_tree.1 hpf1_pos
  have hνpf_SR : IsStronglyRayleigh ν_pf := h12_f.1
  have hνpf_tree : IsSpanningTreeDist H.E ν_pf := ⟨hνpf_prob, fun T hT => by
    have hνT : ν T ≠ 0 := fun h0 => hT (by simp [ν_pf, cond, h0])
    exact hν_tree.2 T hνT⟩
  have hqf_le : (1 : ℝ) - expect ν (fun T => ((f ∩ T).card : ℝ)) ≤
      1 / 2 + ε₁₂ + 3 / 2 * ε_η := by
    have h : 1 / 2 - ε₁₂ - 3 / 2 * ε_η ≤ expect ν (fun T => ((f ∩ T).card : ℝ)) := hf_lo
    linarith only [h]
  have hVe_pf : expect ν (fun T => ((Ve ∩ T).card : ℝ)) -
        ((1 : ℝ) - expect ν (fun T => ((f ∩ T).card : ℝ))) ≤
        expect ν_pf (fun T => ((Ve ∩ T).card : ℝ)) ∧
      expect ν_pf (fun T => ((Ve ∩ T).card : ℝ)) ≤ expect ν (fun T => ((Ve ∩ T).card : ℝ)) := by
    have h := h12_f.2.1 Ve disjoint_sdiff_self_left; push_cast at h; exact h
  have hW_pf : expect ν (fun T => ((W ∩ T).card : ℝ)) -
        ((1 : ℝ) - expect ν (fun T => ((f ∩ T).card : ℝ))) ≤
        expect ν_pf (fun T => ((W ∩ T).card : ℝ)) ∧
      expect ν_pf (fun T => ((W ∩ T).card : ℝ)) ≤ expect ν (fun T => ((W ∩ T).card : ℝ)) := by
    have h := h12_f.2.1 W disjoint_sdiff_self_left; push_cast at h; exact h
  have he_pf : expect ν (fun T => ((e ∩ T).card : ℝ)) -
        ((1 : ℝ) - expect ν (fun T => ((f ∩ T).card : ℝ))) ≤
        expect ν_pf (fun T => ((e ∩ T).card : ℝ)) ∧
      expect ν_pf (fun T => ((e ∩ T).card : ℝ)) ≤ expect ν (fun T => ((e ∩ T).card : ℝ)) := by
    have h := h12_f.2.1 e hdisj_ef; push_cast at h; exact h
  -- Expectations and Corollary 5.5 (`k_A = k_B = 0`) under `ν_pf`.
  have hEVe_lo : 9989 / 10000 ≤ expect ν_pf (fun T => ((Ve ∩ T).card : ℝ)) := by
    have hlo : 3 / 2 - ε₁₂ - 3 / 2 * ε_η ≤ expect ν (fun T => ((Ve ∩ T).card : ℝ)) := hVe_lo
    have h1 := hVe_pf.1
    linarith only [h1, hlo, hqf_le, hε₁₂, hεη_small]
  have hEVe_hi : expect ν_pf (fun T => ((Ve ∩ T).card : ℝ)) ≤ 15006 / 10000 := by
    have hhi : expect ν (fun T => ((Ve ∩ T).card : ℝ)) ≤ 3 / 2 + ε₁₂ + ε_η := hVe_hi
    have h2 := hVe_pf.2
    linarith only [h2, hhi, hε₁₂, hεη_small]
  have hEW_lo : 9989 / 10000 ≤ expect ν_pf (fun T => ((W ∩ T).card : ℝ)) := by
    have hlo : 3 / 2 - ε₁₂ - 3 / 2 * ε_η ≤ expect ν (fun T => ((W ∩ T).card : ℝ)) := hW_lo
    have h1 := hW_pf.1
    linarith only [h1, hlo, hqf_le, hε₁₂, hεη_small]
  have hEW_hi : expect ν_pf (fun T => ((W ∩ T).card : ℝ)) ≤ 15006 / 10000 := by
    have hhi : expect ν (fun T => ((W ∩ T).card : ℝ)) ≤ 3 / 2 + ε₁₂ + ε_η := hW_hi
    have h2 := hW_pf.2
    linarith only [h2, hhi, hε₁₂, hεη_small]
  have hVe_le1 : (249 / 1000 : ℝ) ≤ prob ν_pf (fun T => (T ∩ Ve).card ≤ 1) := by
    have h := markov_prob_le_of_ge hνpf_prob (F := Ve) (a := 0) (m := 2) (by omega)
      (fun _ _ => Nat.zero_le _)
    have heq : prob ν_pf (fun T => (Ve ∩ T).card < 0 + 2) =
        prob ν_pf (fun T => (T ∩ Ve).card ≤ 1) :=
      prob_congr fun T _ => by rw [inter_comm T Ve]; omega
    rw [heq] at h; push_cast at h
    linarith only [h, hEVe_hi]
  have hW_le1 : (249 / 1000 : ℝ) ≤ prob ν_pf (fun T => (T ∩ W).card ≤ 1) := by
    have h := markov_prob_le_of_ge hνpf_prob (F := W) (a := 0) (m := 2) (by omega)
      (fun _ _ => Nat.zero_le _)
    have heq : prob ν_pf (fun T => (W ∩ T).card < 0 + 2) =
        prob ν_pf (fun T => (T ∩ W).card ≤ 1) :=
      prob_congr fun T _ => by rw [inter_comm T W]; omega
    rw [heq] at h; push_cast at h
    linarith only [h, hEW_hi]
  obtain ⟨hBS_Ve, _, hlaw_Ve⟩ := sr_count_law_props hνpf_prob hνpf_SR Ve
  obtain ⟨hBS_W, _, hlaw_W⟩ := sr_count_law_props hνpf_prob hνpf_SR W
  have hVe_ge1 : (63 / 100 : ℝ) ≤ prob ν_pf (fun T => 1 ≤ (T ∩ Ve).card) := by
    have h := bernoulliSum_prob_ge_one hBS_Ve
    rw [hlaw_Ve] at h
    have hexp : Real.exp (-expect ν_pf (fun T => ((Ve ∩ T).card : ℝ))) ≤ 37 / 100 :=
      le_trans (Real.exp_le_exp.mpr (by linarith only [hEVe_lo])) exp_neg_09989_le
    have heq : prob ν_pf (fun T => 1 ≤ (Ve ∩ T).card) =
        prob ν_pf (fun T => 1 ≤ (T ∩ Ve).card) :=
      prob_congr fun T _ => by rw [inter_comm T Ve]
    rw [heq] at h; linarith only [h, hexp]
  have hW_ge1 : (63 / 100 : ℝ) ≤ prob ν_pf (fun T => 1 ≤ (T ∩ W).card) := by
    have h := bernoulliSum_prob_ge_one hBS_W
    rw [hlaw_W] at h
    have hexp : Real.exp (-expect ν_pf (fun T => ((W ∩ T).card : ℝ))) ≤ 37 / 100 :=
      le_trans (Real.exp_le_exp.mpr (by linarith only [hEW_lo])) exp_neg_09989_le
    have heq : prob ν_pf (fun T => 1 ≤ (W ∩ T).card) =
        prob ν_pf (fun T => 1 ≤ (T ∩ W).card) :=
      prob_congr fun T _ => by rw [inter_comm T W]
    rw [heq] at h; linarith only [h, hexp]
  -- Step 2: Lower bound `P_{ν_pf}[Ve_T + W_T = 2] ≥ 285 / 10000` via `ν_{pf, me}`.
  have hpe0_pf : prob ν_pf (fun T => (e ∩ T).card = 0) =
      1 - expect ν_pf (fun T => ((e ∩ T).card : ℝ)) := by
    have hsum : expect ν_pf (fun T => ((e ∩ T).card : ℝ)) +
        prob ν_pf (fun T => (e ∩ T).card = 0) = 1 := by
      rw [← hνpf_prob.2]
      simp only [expect, prob, ← sum_add_distrib]
      refine sum_congr rfl fun T _ => ?_
      by_cases hT : ν_pf T = 0
      · simp [hT]
      · have hνT : ν T ≠ 0 := fun h0 => hT (by simp [ν_pf, cond, h0])
        have hle : (e ∩ T).card ≤ 1 := he_le1 T hνT
        have hcases : (e ∩ T).card = 0 ∨ (e ∩ T).card = 1 := by omega
        rcases hcases with h0 | h1
        · simp [h0]
        · simp [h1]
    linarith only [hsum]
  have hpe0_pf_ge : (49 / 100 : ℝ) ≤ prob ν_pf (fun T => (e ∩ T).card = 0) := by
    linarith only [hpe0_pf, he_pf.2, he_hi, hε₁₂]
  have hpe0_pf_pos : 0 < prob ν_pf (fun T => (e ∩ T).card = 0) := by linarith only [hpe0_pf_ge]
  -- Also construct `ν_me` and identify `cond ν_pf (e_T = 0) = cond ν_me (f_T = 1)`.
  have hpe0_ν : prob ν (fun T => (e ∩ T).card = 0) =
      1 - expect ν (fun T => ((e ∩ T).card : ℝ)) := by
    have hsum : expect ν (fun T => ((e ∩ T).card : ℝ)) +
        prob ν (fun T => (e ∩ T).card = 0) = 1 := by
      rw [← hν_tree.1.2]
      simp only [expect, prob, ← sum_add_distrib]
      refine sum_congr rfl fun T _ => ?_
      by_cases hT : ν T = 0
      · simp [hT]
      · have hle : (e ∩ T).card ≤ 1 := he_le1 T hT
        have hcases : (e ∩ T).card = 0 ∨ (e ∩ T).card = 1 := by omega
        rcases hcases with h0 | h1
        · simp [h0]
        · simp [h1]
    linarith only [hsum]
  have hpe0_ν_pos : 0 < prob ν (fun T => (e ∩ T).card = 0) := by linarith only [hpe0_ν, he_hi, hε₁₂]
  let ν_me := cond ν (fun T => (e ∩ T).card = 0)
  have h12_e := fact_2_12_zero_finset hE (edgesBetween_subset H.E u v) hν_tree hν_SR hpe0_ν_pos
  obtain ⟨hνme_prob, hνme_SR, hνme_tree, hνme_inc⟩ := h12_e
  have hpos_fe : 0 < prob ν (fun T => (e ∩ T).card = 0 ∧ (f ∩ T).card = 1) := by
    rw [goodEdges_prob_and_eq_mul_cond hpf1_pos]
    exact mul_pos hpf1_pos hpe0_pf_pos
  have hpf1_me_pos : 0 < prob ν_me (fun T => (f ∩ T).card = 1) := by
    have h := goodEdges_prob_and_eq_mul_cond (μ := ν) (P := fun T => (f ∩ T).card = 1) hpe0_ν_pos
    have hcomm : prob ν (fun T => (f ∩ T).card = 1 ∧ (e ∩ T).card = 0) =
        prob ν (fun T => (e ∩ T).card = 0 ∧ (f ∩ T).card = 1) :=
      prob_congr fun _ _ => and_comm
    rw [hcomm] at h
    by_contra hle; push Not at hle
    have hmul : prob ν (fun T => (e ∩ T).card = 0) * prob ν_me (fun T => (f ∩ T).card = 1) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hpe0_ν_pos.le hle
    linarith only [h, hpos_fe, hmul]
  let ν_pf_me := cond ν_pf (fun T => (e ∩ T).card = 0)
  have hcomm_cond : ν_pf_me = cond ν_me (fun T => (f ∩ T).card = 1) := by
    have h1 := cond_cond (μ := ν) (Q := fun T => (f ∩ T).card = 1) (R := fun T => (e ∩ T).card = 0)
      hpos_fe hν_tree.1
    have h2 := cond_cond (μ := ν) (Q := fun T => (e ∩ T).card = 0) (R := fun T => (f ∩ T).card = 1)
      (by rwa [prob_congr fun _ _ => and_comm]) hν_tree.1
    dsimp only [ν_pf_me, ν_pf, ν_me]
    rw [h1, h2]
    have hpred : (fun T : Finset (Sym2 V) => (f ∩ T).card = 1 ∧ (e ∩ T).card = 0) =
        (fun T => (e ∩ T).card = 0 ∧ (f ∩ T).card = 1) := funext fun _ => propext and_comm
    rw [hpred]
  -- Apply `fact_2_12_maxCard` on `ν_me` with `F = f`, `k = 1` to bound `E_{ν_pf_me}[V_b ∪ W]`.
  have hf_le1_me : ∀ T, ν_me T ≠ 0 → (f ∩ T).card ≤ 1 := fun T hT =>
    hf_le1 T (fun h0 => hT (by simp [ν_me, cond, h0]))
  have h12_me_f := fact_2_12_maxCard hνme_prob hνme_SR
    (isSpanningTreeDist_isHomogeneous hE hνme_tree) hf_le1_me hpf1_me_pos
  rw [← hcomm_cond] at h12_me_f
  have hνpfme_prob : IsProbMeasure ν_pf_me := isProbMeasure_cond hνpf_prob hpe0_pf_pos
  have hνpfme_SR : IsStronglyRayleigh ν_pf_me := h12_me_f.1
  have hνpfme_tree : IsSpanningTreeDist H.E ν_pf_me := ⟨hνpfme_prob, fun T hT => by
    have h1 : ν_pf T ≠ 0 := fun h0 => hT (by simp [ν_pf_me, cond, h0])
    exact hνpf_tree.2 T h1⟩
  have hVb_sub : V_b ⊆ H.E \ e := fun x hx =>
    mem_sdiff.mpr ⟨cut_subset H.E v (mem_sdiff.mp hx).1,
      fun hxe => (mem_sdiff.mp hx).2 (mem_union_left f hxe)⟩
  have hW_sub : W ⊆ H.E \ e := fun x hx =>
    mem_sdiff.mpr ⟨cut_subset H.E w (mem_sdiff.mp hx).1, disjoint_right.mp hdisj_e_W hx⟩
  have hf_sub : f ⊆ H.E \ e := fun x hx =>
    mem_sdiff.mpr ⟨edgesBetween_subset H.E v w hx, disjoint_right.mp hdisj_ef hx⟩
  have hdisj_VbW_f : Disjoint (V_b ∪ W) f := by
    refine disjoint_union_left.mpr ⟨?_, disjoint_sdiff_self_left⟩
    rw [disjoint_left]; intro x hx1 hx2
    exact (mem_sdiff.mp hx1).2 (mem_union_right e hx2)
  have hVbW_pfme : expect ν_me (fun T => (((V_b ∪ W) ∩ T).card : ℝ)) -
        (((1 : ℕ) : ℝ) - expect ν_me (fun T => ((f ∩ T).card : ℝ))) ≤
        expect ν_pf_me (fun T => (((V_b ∪ W) ∩ T).card : ℝ)) ∧
      expect ν_pf_me (fun T => (((V_b ∪ W) ∩ T).card : ℝ)) ≤
        expect ν_me (fun T => (((V_b ∪ W) ∩ T).card : ℝ)) :=
    h12_me_f.2.1 (V_b ∪ W) hdisj_VbW_f
  have hVbW_me_split : expect ν_me (fun T => (((V_b ∪ W) ∩ T).card : ℝ)) =
      expect ν_me (fun T => ((V_b ∩ T).card : ℝ)) + expect ν_me (fun T => ((W ∩ T).card : ℝ)) :=
    expect_card_union_of_disjoint ν_me hdisj_Vb_W
  have hVbW_me_lo : 5 / 2 - 3 * ε₁₂ - 3 * ε_η ≤
      expect ν_me (fun T => (((V_b ∪ W) ∩ T).card : ℝ)) := by
    have h1 : expect ν (fun T => ((V_b ∩ T).card : ℝ)) ≤ expect ν_me (fun T => ((V_b ∩ T).card : ℝ)) :=
      (hνme_inc V_b hVb_sub).1
    have h2 : expect ν (fun T => ((W ∩ T).card : ℝ)) ≤ expect ν_me (fun T => ((W ∩ T).card : ℝ)) :=
      (hνme_inc W hW_sub).1
    linarith only [hVbW_me_split, h1, h2, hVb_lo, hW_lo]
  have hf_me_lo : 1 / 2 - ε₁₂ - 3 / 2 * ε_η ≤ expect ν_me (fun T => ((f ∩ T).card : ℝ)) :=
    le_trans hf_lo (hνme_inc f hf_sub).1
  have hEVbW_lo : 1997 / 1000 ≤ expect ν_pf_me (fun T => (((V_b ∪ W) ∩ T).card : ℝ)) := by
    push_cast at hVbW_pfme
    linarith only [hVbW_pfme.1, hVbW_me_lo, hf_me_lo, hε₁₂, hεη_small]
  have hEVbW_hi : expect ν_pf_me (fun T => (((V_b ∪ W) ∩ T).card : ℝ)) ≤ 294 / 100 := by
    linarith only [hVbW_pfme.2, hVbW_me_split, hV_up, hW_up, hVb_hi, hW_hi, hε₁₂, hεη_small]
  -- Support lower bound: `(V_b ∪ W)_T ≥ 1` a.s. under `ν_pf_me`, since `cut (v ∪ w) = V_b ∪ W ∪ e`.
  have hcut_vw_eq : cut H.E (v ∪ w) = (V_b ∪ W) ∪ e := by
    ext x
    induction x using Sym2.ind with
    | _ a b =>
      simp only [V_b, W, e, f, mem_cut, mem_union, mem_sdiff, mem_edgesBetween]
      constructor
      · rintro ⟨hE', ⟨ha, hb⟩ | ⟨hb, ha⟩⟩
        · rcases ha with hav | haw
          · by_cases hbu : b ∈ u
            · exact Or.inr ⟨hE', Or.inr ⟨hbu, hav⟩⟩
            · refine Or.inl (Or.inl ⟨⟨hE', Or.inl ⟨hav, fun h => hb (Or.inl h)⟩⟩, ?_⟩)
              rintro (⟨_, ⟨hau, _⟩ | ⟨hbu', _⟩⟩ | ⟨_, ⟨_, hbw⟩ | ⟨_, haw'⟩⟩)
              · exact disjoint_left.mp hdisj_uv hau hav
              · exact hbu hbu'
              · exact hb (Or.inr hbw)
              · exact disjoint_left.mp hdisj_vw hav haw'
          · refine Or.inl (Or.inr ⟨⟨hE', Or.inl ⟨haw, fun h => hb (Or.inr h)⟩⟩, ?_⟩)
            rintro ⟨_, ⟨hav, _⟩ | ⟨hbv, _⟩⟩
            · exact disjoint_left.mp hdisj_vw hav haw
            · exact hb (Or.inl hbv)
        · rcases hb with hbv | hbw
          · by_cases hau : a ∈ u
            · exact Or.inr ⟨hE', Or.inl ⟨hau, hbv⟩⟩
            · refine Or.inl (Or.inl ⟨⟨hE', Or.inr ⟨hbv, fun h => ha (Or.inl h)⟩⟩, ?_⟩)
              rintro (⟨_, ⟨hau', _⟩ | ⟨hbu, _⟩⟩ | ⟨_, ⟨_, hbw'⟩ | ⟨_, haw⟩⟩)
              · exact hau hau'
              · exact disjoint_left.mp hdisj_uv hbu hbv
              · exact disjoint_left.mp hdisj_vw hbv hbw'
              · exact ha (Or.inr haw)
          · refine Or.inl (Or.inr ⟨⟨hE', Or.inr ⟨hbw, fun h => ha (Or.inr h)⟩⟩, ?_⟩)
            rintro ⟨_, ⟨hav, _⟩ | ⟨hbv, _⟩⟩
            · exact ha (Or.inl hav)
            · exact disjoint_left.mp hdisj_vw hbv hbw
      · rintro ((⟨⟨hE', ⟨hav, hbv⟩ | ⟨hbv, hav⟩⟩, hnef⟩ |
            ⟨⟨hE', ⟨haw, hbw⟩ | ⟨hbw, haw⟩⟩, hnf⟩) | ⟨hE', ⟨hau, hbv⟩ | ⟨hbu, hav⟩⟩)
        · refine ⟨hE', Or.inl ⟨Or.inl hav, ?_⟩⟩
          rintro (hbv' | hbw); · exact hbv hbv'
          · exact hnef (Or.inr ⟨hE', Or.inl ⟨hav, hbw⟩⟩)
        · refine ⟨hE', Or.inr ⟨Or.inl hbv, ?_⟩⟩
          rintro (hav' | haw); · exact hav hav'
          · exact hnef (Or.inr ⟨hE', Or.inr ⟨hbv, haw⟩⟩)
        · refine ⟨hE', Or.inl ⟨Or.inr haw, ?_⟩⟩
          rintro (hbv | hbw'); · exact hnf ⟨hE', Or.inr ⟨hbv, haw⟩⟩
          · exact hbw hbw'
        · refine ⟨hE', Or.inr ⟨Or.inr hbw, ?_⟩⟩
          rintro (hav | haw'); · exact hnf ⟨hE', Or.inl ⟨hav, hbw⟩⟩
          · exact haw haw'
        · exact ⟨hE', Or.inr ⟨Or.inl hbv, fun h => h.elim (disjoint_left.mp hdisj_uv hau)
            (disjoint_left.mp hdisj_uw hau)⟩⟩
        · exact ⟨hE', Or.inl ⟨Or.inl hav, fun h => h.elim (disjoint_left.mp hdisj_uv hbu)
            (disjoint_left.mp hdisj_uw hbu)⟩⟩
  have hVbW_ge1 : ∀ T, ν_pf_me T ≠ 0 → 1 ≤ ((V_b ∪ W) ∩ T).card := by
    intro T hT
    have he0 : (e ∩ T).card = 0 := by
      by_contra h
      exact hT (by simp only [ν_pf_me, cond, h, ↓reduceIte])
    have hdisj_VbW_e : Disjoint (V_b ∪ W) e := disjoint_union_left.mpr ⟨hdisj_Vb_e, hdisj_e_W.symm⟩
    have hsplit : (cut H.E (v ∪ w) ∩ T).card = ((V_b ∪ W) ∩ T).card + (e ∩ T).card := by
      rw [hcut_vw_eq, union_inter_distrib_right,
        card_union_of_disjoint (hdisj_VbW_e.mono inter_subset_left inter_subset_left)]
    have hvw_ne_univ : v ∪ w ≠ univ := fun h =>
      let ⟨x, hx⟩ := hu_ne
      (mem_union.mp (h ▸ mem_univ x)).elim
        (disjoint_left.mp hdisj_uv hx) (disjoint_left.mp hdisj_uw hx)
    have hpos := isSpanningTree_cut_pos (hνpfme_tree.2 T hT)
      (hv_ne.mono subset_union_left) hvw_ne_univ
    omega
  -- Apply Hoeffding bound `bernoulliSum_prob_eq_one_ge_0582` to shifted `(V_b ∪ W)_T - 1`.
  obtain ⟨hBS_VbW, _, hlaw_VbW⟩ := sr_count_law_props hνpfme_prob hνpfme_SR (V_b ∪ W)
  have hge1_law : lawProb (fun k => prob ν_pf_me fun T => ((V_b ∪ W) ∩ T).card = k) (1 ≤ ·) = 1 := by
    rw [hlaw_VbW, ← hνpfme_prob.2]; simp only [prob]
    refine sum_congr rfl fun T _ => ?_
    split_ifs with h
    · rfl
    · by_contra hne; exact h (hVbW_ge1 T (Ne.symm hne))
  obtain ⟨_, Y_vw, hY_vw, hY_vw_shift, _⟩ := bernoulliSum_shift_of_ge hBS_VbW hge1_law
  have hprob_VbW2 : (582 / 10000 : ℝ) ≤ prob ν_pf_me (fun T => ((V_b ∪ W) ∩ T).card = 2) := by
    have h1 := bernoulliSum_prob_eq_one_ge_0582 hY_vw (by push_cast; linarith only [hEVbW_lo])
      (by push_cast; linarith only [hEVbW_hi])
    rwa [← hY_vw_shift 1] at h1
  have hprob_sum2 : (285 / 10000 : ℝ) ≤
      prob ν_pf (fun T => (Ve ∩ T).card + (W ∩ T).card = 2) := by
    have hchain := goodEdges_prob_and_eq_mul_cond (μ := ν_pf)
      (P := fun T => ((V_b ∪ W) ∩ T).card = 2) hpe0_pf_pos
    have hmono : prob ν_pf (fun T => ((V_b ∪ W) ∩ T).card = 2 ∧ (e ∩ T).card = 0) ≤
        prob ν_pf (fun T => (Ve ∩ T).card + (W ∩ T).card = 2) := by
      refine prob_mono hνpf_prob fun T ⟨h2, he0⟩ => ?_
      have hVe_c : (Ve ∩ T).card = (V_b ∩ T).card + (e ∩ T).card := by
        rw [hVe_split, union_inter_distrib_right,
          card_union_of_disjoint (hdisj_Vb_e.mono inter_subset_left inter_subset_left)]
      have hVbW_c : ((V_b ∪ W) ∩ T).card = (V_b ∩ T).card + (W ∩ T).card := by
        rw [union_inter_distrib_right,
          card_union_of_disjoint (hdisj_Vb_W.mono inter_subset_left inter_subset_left)]
      omega
    have hmul : (285 / 10000 : ℝ) ≤
        prob ν_pf (fun T => (e ∩ T).card = 0) *
          prob ν_pf_me (fun T => ((V_b ∪ W) ∩ T).card = 2) := by
      nlinarith only [hpe0_pf_ge, hprob_VbW2]
    linarith only [hmul, hchain, hmono]
  -- Step 3: Corollary 5.5 (`k_A = k_B = 0`) under `ν_pf`.
  have hpos_sum2 : 0 < prob ν_pf (fun T => (T ∩ Ve).card + (T ∩ W).card = 2) := by
    have heq : prob ν_pf (fun T => (T ∩ Ve).card + (T ∩ W).card = 2) =
        prob ν_pf (fun T => (Ve ∩ T).card + (W ∩ T).card = 2) :=
      prob_congr fun T _ => by rw [inter_comm T Ve, inter_comm T W]
    rw [heq]; linarith only [hprob_sum2]
  have h55 := (corollary_5_5_one_one srNegativelyAssociated srClosedProjection srClosedTruncation
    theorem_2_10 srRankSeqLogConcave hνpf_prob hνpf_SR hdisj_Ve_W hpos_sum2
    (ε₁ := 63 / 100) (ε₂ := 249 / 1000) (by norm_num) (by norm_num)
    hVe_ge1 hW_ge1 hVe_le1 hW_le1).2 (by norm_num)
  have hcond_ge : (11 / 100 : ℝ) ≤
      prob (cond ν_pf fun T => (T ∩ Ve).card + (T ∩ W).card = 2)
        (fun T => (T ∩ Ve).card = 1) := by
    have hnum : (11 / 100 : ℝ) ≤
        max ((63 / 100 * (249 / 1000)) / 2)
          ((63 / 100 * (249 / 1000)) *
            (1 - (63 / 100 * (249 / 1000)) / (1 - 2 * (63 / 100 * (249 / 1000))))) := by
      refine le_trans ?_ (le_max_right _ _); norm_num
    exact le_trans hnum h55
  have hjoint_pf : (285 / 10000 : ℝ) * (11 / 100) ≤
      prob ν_pf (fun T => (Ve ∩ T).card = 1 ∧ (W ∩ T).card = 1) := by
    have hprod := goodEdges_prob_and_eq_mul_cond (μ := ν_pf) (P := fun T => (T ∩ Ve).card = 1) hpos_sum2
    have hsame1 : prob ν_pf (fun T => (Ve ∩ T).card = 1 ∧ (W ∩ T).card = 1) =
        prob ν_pf (fun T => (T ∩ Ve).card = 1 ∧ (T ∩ Ve).card + (T ∩ W).card = 2) :=
      prob_congr fun T _ => by rw [inter_comm T Ve, inter_comm T W]; omega
    have hsame2 : prob ν_pf (fun T => (T ∩ Ve).card + (T ∩ W).card = 2) =
        prob ν_pf (fun T => (Ve ∩ T).card + (W ∩ T).card = 2) :=
      prob_congr fun T _ => by rw [inter_comm T Ve, inter_comm T W]
    rw [hsame1, hprod, hsame2]
    nlinarith only [hprob_sum2, hcond_ge]
  -- Lift from `ν_pf` to `probTwoTwoCond H μ v w`.
  have hpos_uvw : 0 < prob μ (fun T => IsTreeOn H.E u T ∧ IsTreeOn H.E v T ∧ IsTreeOn H.E w T) := by
    linarith only [hprob_uvw, hεη_small]
  have hprob_vw_le1 : prob μ (fun T => IsTreeOn H.E v T ∧ IsTreeOn H.E w T) ≤ 1 :=
    prob_le_one hμ_prob _
  have h22_ge : prob μ (fun T => IsTreeOn H.E u T ∧ IsTreeOn H.E v T ∧ IsTreeOn H.E w T) *
      prob ν (fun T => (f ∩ T).card = 1) *
      prob ν_pf (fun T => (Ve ∩ T).card = 1 ∧ (W ∩ T).card = 1) ≤
      probTwoTwoCond H μ v w := by
    have hchain1 := goodEdges_prob_and_eq_mul_cond (μ := ν)
      (P := fun T => (Ve ∩ T).card = 1 ∧ (W ∩ T).card = 1) hpf1_pos
    have hchain2 : prob μ (fun T =>
        (((Ve ∩ T).card = 1 ∧ (W ∩ T).card = 1) ∧ (f ∩ T).card = 1) ∧
          (IsTreeOn H.E u T ∧ IsTreeOn H.E v T ∧ IsTreeOn H.E w T)) =
        prob μ (fun T => IsTreeOn H.E u T ∧ IsTreeOn H.E v T ∧ IsTreeOn H.E w T) *
          prob ν (fun T => ((Ve ∩ T).card = 1 ∧ (W ∩ T).card = 1) ∧ (f ∩ T).card = 1) := by
      rw [hν_def]
      exact goodEdges_prob_and_eq_mul_cond hpos_uvw
    have hmono : prob μ (fun T =>
        (((Ve ∩ T).card = 1 ∧ (W ∩ T).card = 1) ∧ (f ∩ T).card = 1) ∧
          (IsTreeOn H.E u T ∧ IsTreeOn H.E v T ∧ IsTreeOn H.E w T)) ≤
        prob μ (fun T =>
          ((cut H.E v ∩ T).card = 2 ∧ (cut H.E w ∩ T).card = 2) ∧
            (IsTreeOn H.E v T ∧ IsTreeOn H.E w T)) := by
      refine prob_mono hμ_prob fun T ⟨⟨⟨hVe1, hW1⟩, hf1⟩, _, hvT, hwT⟩ => ?_
      have hcv : (cut H.E v ∩ T).card = (Ve ∩ T).card + (f ∩ T).card := by
        have h : cut H.E v = Ve ∪ f := (sdiff_union_of_subset hf_sub_v).symm
        rw [h, union_inter_distrib_right,
          card_union_of_disjoint (disjoint_sdiff_self_left.mono inter_subset_left inter_subset_left)]
      have hcw : (cut H.E w ∩ T).card = (W ∩ T).card + (f ∩ T).card := by
        have h : cut H.E w = W ∪ f := (sdiff_union_of_subset hf_sub_w).symm
        rw [h, union_inter_distrib_right,
          card_union_of_disjoint (disjoint_sdiff_self_left.mono inter_subset_left inter_subset_left)]
      exact ⟨⟨by omega, by omega⟩, hvT, hwT⟩
    have h22_eq : prob μ (fun T =>
        ((cut H.E v ∩ T).card = 2 ∧ (cut H.E w ∩ T).card = 2) ∧
          (IsTreeOn H.E v T ∧ IsTreeOn H.E w T)) =
        prob μ (fun T => IsTreeOn H.E v T ∧ IsTreeOn H.E w T) * probTwoTwoCond H μ v w :=
      goodEdges_prob_and_eq_mul_cond hpos_vw
    have h22_nn : 0 ≤ probTwoTwoCond H μ v w :=
      prob_nonneg (isProbMeasure_cond hμ_prob hpos_vw) _
    rw [mul_assoc, ← hchain1, ← hchain2]
    calc prob μ (fun T =>
          (((Ve ∩ T).card = 1 ∧ (W ∩ T).card = 1) ∧ (f ∩ T).card = 1) ∧
            (IsTreeOn H.E u T ∧ IsTreeOn H.E v T ∧ IsTreeOn H.E w T))
        ≤ prob μ (fun T => IsTreeOn H.E v T ∧ IsTreeOn H.E w T) * probTwoTwoCond H μ v w := by
          rw [← h22_eq]; exact hmono
      _ ≤ 1 * probTwoTwoCond H μ v w := mul_le_mul_of_nonneg_right hprob_vw_le1 h22_nn
      _ = probTwoTwoCond H μ v w := one_mul _
  have hpref : (49 / 100 : ℝ) ≤
      prob μ (fun T => IsTreeOn H.E u T ∧ IsTreeOn H.E v T ∧ IsTreeOn H.E w T) *
        prob ν (fun T => (f ∩ T).card = 1) := by
    have h1 : (999 / 1000 : ℝ) ≤
        prob μ (fun T => IsTreeOn H.E u T ∧ IsTreeOn H.E v T ∧ IsTreeOn H.E w T) := by
      linarith only [hprob_uvw, hεη_small]
    have h2 : (499 / 1000 : ℝ) ≤ prob ν (fun T => (f ∩ T).card = 1) := by
      linarith only [hpf1_ge, hε₁₂, hεη_small]
    nlinarith only [h1, h2]
  have hprod_ge : (49 / 100 : ℝ) * ((285 / 10000) * (11 / 100)) ≤
      prob μ (fun T => IsTreeOn H.E u T ∧ IsTreeOn H.E v T ∧ IsTreeOn H.E w T) *
        prob ν (fun T => (f ∩ T).card = 1) *
        prob ν_pf (fun T => (Ve ∩ T).card = 1 ∧ (W ∩ T).card = 1) := by
    have hnn : (0 : ℝ) ≤ (285 / 10000 : ℝ) * (11 / 100) := by norm_num
    have hpref_nn : 0 ≤ prob μ (fun T => IsTreeOn H.E u T ∧ IsTreeOn H.E v T ∧ IsTreeOn H.E w T) *
        prob ν (fun T => (f ∩ T).card = 1) := by linarith only [hpref]
    exact mul_le_mul hpref hjoint_pf hnn hpref_nn
  linarith only [h22_ge, hprod_ge, hε₁₂]

end MetricTSP
