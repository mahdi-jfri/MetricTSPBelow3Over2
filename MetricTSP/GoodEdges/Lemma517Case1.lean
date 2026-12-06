module

public import MetricTSP.GoodEdges.Defs
public import MetricTSP.Basic.Polytopes
public import MetricTSP.Basic.SpanningTrees
public import MetricTSP.Basic.Measures

import MetricTSP.GoodEdges.ProbHelpers
import MetricTSP.GoodEdges.BernoulliHelpers
import MetricTSP.Cuts.Basic
import MetricTSP.Prelim.StronglyRayleigh
import MetricTSP.Prelim.BernoulliSums
import MetricTSP.Prelim.BernoulliBounds
import MetricTSP.Gurvits.UpDownTruncation
import MetricTSP.Gurvits.CondCount
import MetricTSP.Cited.Proofs.Hurwitz
import MetricTSP.Cited.Proofs.StronglyRayleigh
import MetricTSP.Cited.Proofs.RankSeq
import MetricTSP.Cited.Proofs.Hoeffding
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Case 1 of Lemma 5.17 and conditioning-out Fact 2.12 helper

This file provides:
* `fact_2_12_zero_finset`: conditioning a strongly Rayleigh spanning tree distribution on
  `(F ∩ T).card = 0` (viewed as max-cardinality conditioning on `E \ F`), yielding SR closure
  and the `Fact 2.12` expectation bounds for every `B ⊆ E \ F`.
* `lemma_5_17_case1`: Case 1 of Lemma 5.17 (`probabilistic.tex:240–263`), showing that under
  `E_ν[V_T | e_T = 0] ≥ E_ν[V_T] + 0.03`, the half edge `e = (u, v)` is (2-2) good.
-/

@[expose] public section

namespace MetricTSP

open Finset

/-- Conditioning a strongly Rayleigh spanning tree distribution on `(F ∩ T).card = 0` is
equivalent to conditioning on `((E \ F) ∩ T).card = |V| - 1` (maximum cardinality), yielding
both SR closure and the `Fact 2.12` expectation bounds for every `B ⊆ E \ F`. -/
theorem fact_2_12_zero_finset {V : Type} [Fintype V] [DecidableEq V]
    {E F : Finset (Sym2 V)} {ν : Finset (Sym2 V) → ℝ}
    (hE : ∀ e ∈ E, ¬ e.IsDiag) (hFE : F ⊆ E)
    (htree : IsSpanningTreeDist E ν) (hSR : IsStronglyRayleigh ν)
    (hpos : 0 < prob ν (fun T => (F ∩ T).card = 0)) :
    let ν' := cond ν (fun T => (F ∩ T).card = 0)
    let q := expect ν (fun T => ((F ∩ T).card : ℝ))
    IsProbMeasure ν' ∧ IsStronglyRayleigh ν' ∧ IsSpanningTreeDist E ν' ∧
    (∀ B ⊆ E \ F,
      expect ν (fun T => ((B ∩ T).card : ℝ)) ≤ expect ν' (fun T => ((B ∩ T).card : ℝ)) ∧
      expect ν' (fun T => ((B ∩ T).card : ℝ)) ≤ expect ν (fun T => ((B ∩ T).card : ℝ)) + q) := by
  classical
  intro ν' q
  let d := Fintype.card V - 1
  let G := E \ F
  have hdisj : Disjoint G F := disjoint_sdiff_self_left
  have hunion : G ∪ F = E := sdiff_union_of_subset hFE
  have hcard_split : ∀ T, ν T ≠ 0 → (G ∩ T).card + (F ∩ T).card = d := by
    intro T hT
    have hST := htree.2 T hT
    have h1 : (G ∩ T).card + (F ∩ T).card = (E ∩ T).card := by
      rw [← card_union_of_disjoint (hdisj.mono inter_subset_left inter_subset_left),
        ← union_inter_distrib_right, hunion]
    rw [h1, inter_eq_right.mpr hST.1]
    exact isSpanningTree_card hE hST
  have hG_le : ∀ T, ν T ≠ 0 → (G ∩ T).card ≤ d := fun T hT => by
    have := hcard_split T hT; omega
  have hiff : ∀ T, ν T ≠ 0 → ((G ∩ T).card = d ↔ (F ∩ T).card = 0) := fun T hT => by
    have := hcard_split T hT; omega
  have hprob_eq : prob ν (fun T => (G ∩ T).card = d) = prob ν (fun T => (F ∩ T).card = 0) :=
    prob_congr hiff
  have hpos_G : 0 < prob ν (fun T => (G ∩ T).card = d) := by rwa [hprob_eq]
  have hcond_eq : cond ν (fun T => (G ∩ T).card = d) = ν' := by
    ext T
    simp only [ν', cond, hprob_eq]
    by_cases hT : ν T = 0
    · simp [hT]
    · simp [hiff T hT]
  have hq_eq : (d : ℝ) - expect ν (fun T => ((G ∩ T).card : ℝ)) = q := by
    have hsum : expect ν (fun T => ((G ∩ T).card : ℝ)) + expect ν (fun T => ((F ∩ T).card : ℝ)) =
        (d : ℝ) := by
      have h1 : expect ν (fun T => ((G ∩ T).card : ℝ) + ((F ∩ T).card : ℝ)) =
          expect ν (fun T => ((G ∩ T).card : ℝ)) + expect ν (fun T => ((F ∩ T).card : ℝ)) :=
        expect_add ν _ _
      rw [← h1]
      have hconst : expect ν (fun T => ((G ∩ T).card : ℝ) + ((F ∩ T).card : ℝ)) =
          expect ν (fun _ => (d : ℝ)) := by
        simp only [expect]
        refine sum_congr rfl fun T _ => ?_
        by_cases hT : ν T = 0
        · simp [hT]
        · congr 1; exact_mod_cast hcard_split T hT
      rw [hconst]
      simp only [expect, ← sum_mul, htree.1.2, one_mul]
    linarith only [hsum]
  have hhom : IsHomogeneous ν d := isSpanningTreeDist_isHomogeneous hE htree
  have h12 := fact_2_12_maxCard htree.1 hSR hhom hG_le hpos_G
  rw [hcond_eq, hq_eq] at h12
  refine ⟨isProbMeasure_cond htree.1 hpos, h12.1, ⟨isProbMeasure_cond htree.1 hpos, fun T hT => ?_⟩,
    fun B hB => h12.2.2 B hB⟩
  have hνT : ν T ≠ 0 := fun h0 => hT (by simp [ν', cond, h0])
  exact htree.2 T hνT

/-- Lemma 2.21 numerical lower bound for Case 1 of Lemma 5.17:
for a sum of independent Bernoullis `Y` with mean `q ∈ [1.028999, 1.502]`, `P[Y = 2] ≥ 0.0281`. -/
private theorem lemma_5_17_bs_two_ge_00281 {Y : ℕ → ℝ} {q : ℝ}
    (hY : IsBernoulliSum Y q) (hq_lo : 1028999 / 1000000 ≤ q) (hq_hi : q ≤ 1502 / 1000) :
    (281 / 10000 : ℝ) ≤ Y 2 := by
  obtain ⟨ℓ, hℓq, hℓ2, hbound⟩ :=
    lemma_2_21 theorem_2_15 hY (k := 2) (by push_cast; linarith only [hq_lo])
      (by push_cast; linarith only [hq_hi])
  have hmax0 : max (q - (2 : ℕ)) 0 = 0 := by
    push_cast; exact max_eq_right (by linarith only [hq_hi])
  rw [hmax0, Real.rpow_zero, mul_one] at hbound
  refine le_trans ?_ hbound
  have hℓ_lt2 : ℓ < 2 := by
    by_contra hge
    have h2 : (2 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast (show 2 ≤ ℓ by omega)
    linarith only [h2, hℓq, hq_hi]
  have hℓ_cases : ℓ = 0 ∨ ℓ = 1 := by omega
  rcases hℓ_cases with rfl | rfl
  · unfold poi; norm_num [Nat.factorial]
    have hexp : (13 / 100 : ℝ) ≤ Real.exp (-q) :=
      le_trans exp_neg_2_ge (Real.exp_le_exp.mpr (by linarith only [hq_hi]))
    nlinarith only [hexp, hq_lo]
  · unfold poi; norm_num [Nat.factorial]
    have hexp := Real.add_one_le_exp (1 - q)
    have hq1_nn : 0 ≤ q - 1 := by linarith only [hq_lo]
    have hprod : (q - 1) * (2 - q) ≤ (q - 1) * Real.exp (1 - q) :=
      mul_le_mul_of_nonneg_left (by linarith only [hexp]) hq1_nn
    have hquad : (281 / 10000 : ℝ) ≤ (q - 1) * (2 - q) := by
      nlinarith only [hq_lo, hq_hi]
    linarith only [hprod, hquad]

/-- Case 1 of Lemma 5.17 (`probabilistic.tex:240–263`):
under `E_ν[V_T | e_T = 0] ≥ E_ν[V_T] + 0.03`, the half edge `e = (u, v)` is (2-2) good. -/
theorem lemma_5_17_case1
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
    (hu_proper : (uᶜ : Finset V).Nonempty) (hv_proper : (vᶜ : Finset V).Nonempty)
    (hε₁₂_pos : 0 < ε₁₂) (hε₁₂ : ε₁₂ < 5 / 10000)
    (_hεη_nn : 0 ≤ ε_η) (hεη : ε_η ≤ ε₁₂ ^ 2)
    (hprob_uvw : 1 - 3 / 2 * ε_η ≤
      prob μ (fun T => IsTreeOn H.E u T ∧ IsTreeOn H.E v T ∧ IsTreeOn H.E w T))
    (hpos_uv : 0 < prob μ (fun T => IsTreeOn H.E u T ∧ IsTreeOn H.E v T))
    (he_lo : 1 / 2 - ε₁₂ - 3 / 2 * ε_η ≤ expect ν (fun T => ((edgesBetween H.E u v ∩ T).card : ℝ)))
    (he_hi : expect ν (fun T => ((edgesBetween H.E u v ∩ T).card : ℝ)) ≤ 1 / 2 + ε₁₂)
    (he_le1 : ∀ T, ν T ≠ 0 → (edgesBetween H.E u v ∩ T).card ≤ 1)
    (hcut_u_hi : expect ν (fun T => ((cut H.E u ∩ T).card : ℝ)) ≤ 2 + ε_η)
    (hcut_v_hi : expect ν (fun T => ((cut H.E v ∩ T).card : ℝ)) ≤ 2 + ε_η)
    (hU_lo : 3 / 2 - ε₁₂ - 3 / 2 * ε_η ≤
      expect ν (fun T => (((cut H.E u \ edgesBetween H.E u v) ∩ T).card : ℝ)))
    (hVf_lo : 3 / 2 - ε₁₂ - 3 / 2 * ε_η ≤
      expect ν (fun T => (((cut H.E v \ edgesBetween H.E u v) ∩ T).card : ℝ)))
    (hV_jump : expect ν (fun T => (((cut H.E v \ (edgesBetween H.E u v ∪ edgesBetween H.E v w)) ∩ T).card : ℝ)) +
        3 / 100 ≤
      expect (cond ν fun T => (edgesBetween H.E u v ∩ T).card = 0)
        (fun T => (((cut H.E v \ (edgesBetween H.E u v ∪ edgesBetween H.E v w)) ∩ T).card : ℝ))) :
    3 * ε₁₂ ≤ probTwoTwoCond H μ u v := by
  classical
  let e := edgesBetween H.E u v
  let f := edgesBetween H.E v w
  let U := cut H.E u \ e
  let V_b := cut H.E v \ (e ∪ f)
  let Vf := cut H.E v \ e
  have hεη_small : ε_η ≤ 25 / 10 ^ 8 := by nlinarith only [hεη, hε₁₂, hε₁₂_pos]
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
  have hf_sub_Vf : f ⊆ Vf := by
    intro x hx
    refine mem_sdiff.mpr ⟨?_, disjoint_right.mp hdisj_ef hx⟩
    induction x using Sym2.ind with
    | _ a b =>
      rcases mem_edgesBetween.mp hx with ⟨hE', ⟨hav, hbw⟩ | ⟨hbv, haw⟩⟩
      · exact mem_cut.mpr ⟨hE', Or.inl ⟨hav, disjoint_right.mp hdisj_vw hbw⟩⟩
      · exact mem_cut.mpr ⟨hE', Or.inr ⟨hbv, disjoint_right.mp hdisj_vw haw⟩⟩
  have hVf_split : Vf = V_b ∪ f := by
    ext x
    simp only [Vf, V_b, mem_union, mem_sdiff]
    constructor
    · intro ⟨hcut, hne⟩
      by_cases hxf : x ∈ f
      · exact Or.inr hxf
      · exact Or.inl ⟨hcut, fun h => h.elim hne hxf⟩
    · rintro (⟨hcut, hnef⟩ | hxf)
      · exact ⟨hcut, fun hxe => hnef (Or.inl hxe)⟩
      · exact mem_sdiff.mp (hf_sub_Vf hxf)
  have hdisj_Vb_f : Disjoint V_b f := by
    rw [disjoint_left]; intro x hx1 hx2
    exact (mem_sdiff.mp hx1).2 (mem_union_right e hx2)
  have hdisj_U_Vf : Disjoint U Vf := by
    rw [disjoint_left]; intro x hx1 hx2
    induction x using Sym2.ind with
    | _ a b =>
      rcases mem_sdiff.mp hx1 with ⟨hcu, hne⟩
      rcases mem_sdiff.mp hx2 with ⟨hcv, _⟩
      rcases mem_cut.mp hcu with ⟨hE', ⟨hau, hbu⟩ | ⟨hbu, hau⟩⟩ <;>
      rcases mem_cut.mp hcv with ⟨_, ⟨hav, hbv⟩ | ⟨hbv, hav⟩⟩
      · exact disjoint_left.mp hdisj_uv hau hav
      · exact hne (mem_edgesBetween.mpr ⟨hE', Or.inl ⟨hau, hbv⟩⟩)
      · exact hne (mem_edgesBetween.mpr ⟨hE', Or.inr ⟨hbu, hav⟩⟩)
      · exact disjoint_left.mp hdisj_uv hbu hbv
  -- Probability `P_ν[e_T = 0] = 1 - E_ν[e_T] ≥ 1/2 - ε₁₂`.
  have hpe0 : prob ν (fun T => (e ∩ T).card = 0) =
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
  have hpe0_ge : 1 / 2 - ε₁₂ ≤ prob ν (fun T => (e ∩ T).card = 0) := by linarith only [hpe0, he_hi]
  have hpe0_pos : 0 < prob ν (fun T => (e ∩ T).card = 0) := by linarith only [hpe0_ge, hε₁₂]
  -- Condition out `e`: `ν_me := cond ν (e_T = 0)`.
  let ν_me := cond ν (fun T => (e ∩ T).card = 0)
  have h12 := fact_2_12_zero_finset hE (edgesBetween_subset H.E u v) hν_tree hν_SR hpe0_pos
  obtain ⟨hνme_prob, hνme_SR, hνme_tree, hνme_inc⟩ := h12
  have hU_sub : U ⊆ H.E \ e := fun x hx =>
    mem_sdiff.mpr ⟨cut_subset H.E u (mem_sdiff.mp hx).1, (mem_sdiff.mp hx).2⟩
  have hVf_sub : Vf ⊆ H.E \ e := fun x hx =>
    mem_sdiff.mpr ⟨cut_subset H.E v (mem_sdiff.mp hx).1, (mem_sdiff.mp hx).2⟩
  have hf_sub : f ⊆ H.E \ e := hf_sub_Vf.trans hVf_sub
  have he_sub_u : e ⊆ cut H.E u := by
    intro x hx
    induction x using Sym2.ind with
    | _ a b =>
      rcases mem_edgesBetween.mp hx with ⟨hE', ⟨hau, hbv⟩ | ⟨hbu, hav⟩⟩
      · exact mem_cut.mpr ⟨hE', Or.inl ⟨hau, disjoint_right.mp hdisj_uv hbv⟩⟩
      · exact mem_cut.mpr ⟨hE', Or.inr ⟨hbu, disjoint_right.mp hdisj_uv hav⟩⟩
  have he_sub_v : e ⊆ cut H.E v := by
    intro x hx
    induction x using Sym2.ind with
    | _ a b =>
      rcases mem_edgesBetween.mp hx with ⟨hE', ⟨hau, hbv⟩ | ⟨hbu, hav⟩⟩
      · exact mem_cut.mpr ⟨hE', Or.inr ⟨hbv, disjoint_left.mp hdisj_uv hau⟩⟩
      · exact mem_cut.mpr ⟨hE', Or.inl ⟨hav, disjoint_left.mp hdisj_uv hbu⟩⟩
  have hcut_u_split : expect ν (fun T => ((cut H.E u ∩ T).card : ℝ)) =
      expect ν (fun T => ((U ∩ T).card : ℝ)) + expect ν (fun T => ((e ∩ T).card : ℝ)) := by
    have h : cut H.E u = U ∪ e := (sdiff_union_of_subset he_sub_u).symm
    conv_lhs => rw [h]
    exact expect_card_union_of_disjoint ν disjoint_sdiff_self_left
  have hcut_v_split : expect ν (fun T => ((cut H.E v ∩ T).card : ℝ)) =
      expect ν (fun T => ((Vf ∩ T).card : ℝ)) + expect ν (fun T => ((e ∩ T).card : ℝ)) := by
    have h : cut H.E v = Vf ∪ e := (sdiff_union_of_subset he_sub_v).symm
    conv_lhs => rw [h]
    exact expect_card_union_of_disjoint ν disjoint_sdiff_self_left
  have hVf_nu_split : expect ν (fun T => ((Vf ∩ T).card : ℝ)) =
      expect ν (fun T => ((V_b ∩ T).card : ℝ)) + expect ν (fun T => ((f ∩ T).card : ℝ)) := by
    conv_lhs => rw [hVf_split]
    exact expect_card_union_of_disjoint ν hdisj_Vb_f
  have hVf_nme_split : expect ν_me (fun T => ((Vf ∩ T).card : ℝ)) =
      expect ν_me (fun T => ((V_b ∩ T).card : ℝ)) + expect ν_me (fun T => ((f ∩ T).card : ℝ)) := by
    conv_lhs => rw [hVf_split]
    exact expect_card_union_of_disjoint ν_me hdisj_Vb_f
  -- Expectation bounds under `ν_me`.
  have hU_me : expect ν (fun T => ((U ∩ T).card : ℝ)) ≤ expect ν_me (fun T => ((U ∩ T).card : ℝ)) ∧
      expect ν_me (fun T => ((U ∩ T).card : ℝ)) ≤
        expect ν (fun T => ((U ∩ T).card : ℝ)) + expect ν (fun T => ((e ∩ T).card : ℝ)) :=
    hνme_inc U hU_sub
  have hVf_me : expect ν (fun T => ((Vf ∩ T).card : ℝ)) ≤ expect ν_me (fun T => ((Vf ∩ T).card : ℝ)) ∧
      expect ν_me (fun T => ((Vf ∩ T).card : ℝ)) ≤
        expect ν (fun T => ((Vf ∩ T).card : ℝ)) + expect ν (fun T => ((e ∩ T).card : ℝ)) :=
    hνme_inc Vf hVf_sub
  have hf_me : expect ν (fun T => ((f ∩ T).card : ℝ)) ≤ expect ν_me (fun T => ((f ∩ T).card : ℝ)) ∧
      expect ν_me (fun T => ((f ∩ T).card : ℝ)) ≤
        expect ν (fun T => ((f ∩ T).card : ℝ)) + expect ν (fun T => ((e ∩ T).card : ℝ)) :=
    hνme_inc f hf_sub
  have hEU_lo : 3 / 2 - ε₁₂ - 3 / 2 * ε_η ≤ expect ν_me (fun T => ((U ∩ T).card : ℝ)) :=
    le_trans hU_lo hU_me.1
  have hEU_hi : expect ν_me (fun T => ((U ∩ T).card : ℝ)) ≤ 2 + ε_η := by
    linarith only [hU_me.2, hcut_u_split, hcut_u_hi]
  have hEVf_lo : 153 / 100 - ε₁₂ - 3 / 2 * ε_η ≤ expect ν_me (fun T => ((Vf ∩ T).card : ℝ)) := by
    linarith only [hVf_lo, hVf_nu_split, hVf_nme_split, hV_jump, hf_me.1]
  have hEVf_hi : expect ν_me (fun T => ((Vf ∩ T).card : ℝ)) ≤ 2 + ε_η := by
    linarith only [hVf_me.2, hcut_v_split, hcut_v_hi]
  have hUVf_me : expect ν (fun T => (((U ∪ Vf) ∩ T).card : ℝ)) ≤
        expect ν_me (fun T => (((U ∪ Vf) ∩ T).card : ℝ)) ∧
      expect ν_me (fun T => (((U ∪ Vf) ∩ T).card : ℝ)) ≤
        expect ν (fun T => (((U ∪ Vf) ∩ T).card : ℝ)) + expect ν (fun T => ((e ∩ T).card : ℝ)) :=
    hνme_inc (U ∪ Vf) (union_subset hU_sub hVf_sub)
  have hEsum_eq : expect ν_me (fun T => (((U ∪ Vf) ∩ T).card : ℝ)) =
      expect ν_me (fun T => ((U ∩ T).card : ℝ)) + expect ν_me (fun T => ((Vf ∩ T).card : ℝ)) :=
    expect_card_union_of_disjoint ν_me hdisj_U_Vf
  have hEsum_nu : expect ν (fun T => (((U ∪ Vf) ∩ T).card : ℝ)) =
      expect ν (fun T => ((U ∩ T).card : ℝ)) + expect ν (fun T => ((Vf ∩ T).card : ℝ)) :=
    expect_card_union_of_disjoint ν hdisj_U_Vf
  have hEsum_lo : 3028999 / 1000000 ≤ expect ν_me (fun T => (((U ∪ Vf) ∩ T).card : ℝ)) := by
    linarith only [hEsum_eq, hEU_lo, hEVf_lo, hε₁₂, hεη_small]
  have hEsum_hi : expect ν_me (fun T => (((U ∪ Vf) ∩ T).card : ℝ)) ≤ 3502 / 1000 := by
    linarith only [hUVf_me.2, hEsum_nu, hcut_u_split, hcut_v_split, hcut_u_hi, hcut_v_hi,
      he_lo, hε₁₂, hεη_small]
  -- Support lower bounds: `U_T ≥ 1` and `Vf_T ≥ 1` a.s. under `ν_me`.
  have hU_ge1 : ∀ T, ν_me T ≠ 0 → 1 ≤ (U ∩ T).card := by
    intro T hT
    have he0 : (e ∩ T).card = 0 := by
      by_contra h
      exact hT (by simp only [ν_me, cond, h, ↓reduceIte])
    have hsplit : (cut H.E u ∩ T).card = (U ∩ T).card + (e ∩ T).card := by
      have h : cut H.E u = U ∪ e := (sdiff_union_of_subset he_sub_u).symm
      rw [h, union_inter_distrib_right,
        card_union_of_disjoint (disjoint_sdiff_self_left.mono inter_subset_left inter_subset_left)]
    have hu_ne_univ : u ≠ univ := fun h =>
      let ⟨x, hx⟩ := hu_proper; mem_compl.mp hx (h ▸ mem_univ x)
    have hpos := isSpanningTree_cut_pos (hνme_tree.2 T hT) hu_ne hu_ne_univ
    omega
  have hVf_ge1 : ∀ T, ν_me T ≠ 0 → 1 ≤ (Vf ∩ T).card := by
    intro T hT
    have he0 : (e ∩ T).card = 0 := by
      by_contra h
      exact hT (by simp only [ν_me, cond, h, ↓reduceIte])
    have hsplit : (cut H.E v ∩ T).card = (Vf ∩ T).card + (e ∩ T).card := by
      have h : cut H.E v = Vf ∪ e := (sdiff_union_of_subset he_sub_v).symm
      rw [h, union_inter_distrib_right,
        card_union_of_disjoint (disjoint_sdiff_self_left.mono inter_subset_left inter_subset_left)]
    have hv_ne_univ : v ≠ univ := fun h =>
      let ⟨x, hx⟩ := hv_proper; mem_compl.mp hx (h ▸ mem_univ x)
    have hpos := isSpanningTree_cut_pos (hνme_tree.2 T hT) hv_ne hv_ne_univ
    omega
  have hsum_ge2 : ∀ T, ν_me T ≠ 0 → 2 ≤ ((U ∪ Vf) ∩ T).card := by
    intro T hT
    rw [union_inter_distrib_right,
      card_union_of_disjoint (hdisj_U_Vf.mono inter_subset_left inter_subset_left)]
    have := hU_ge1 T hT; have := hVf_ge1 T hT; omega
  -- Step 1: `P_{ν_me}[U_T + Vf_T = 4] ≥ 281 / 10000`.
  obtain ⟨hBS_sum, _, hlaw_sum⟩ := sr_count_law_props hνme_prob hνme_SR (U ∪ Vf)
  have hge2_law : lawProb (fun k => prob ν_me fun T => ((U ∪ Vf) ∩ T).card = k) (2 ≤ ·) = 1 := by
    rw [hlaw_sum, ← hνme_prob.2]
    simp only [prob]
    refine sum_congr rfl fun T _ => ?_
    split_ifs with h
    · rfl
    · by_contra hne; exact h (hsum_ge2 T (Ne.symm hne))
  obtain ⟨_, Y_sum, hY_sum, hY_shift, _⟩ := bernoulliSum_shift_of_ge hBS_sum hge2_law
  have hprob_sum4 : (281 / 10000 : ℝ) ≤
      prob ν_me (fun T => (U ∩ T).card + (Vf ∩ T).card = 4) := by
    have h1 := lemma_5_17_bs_two_ge_00281 hY_sum (by push_cast; linarith only [hEsum_lo])
      (by push_cast; linarith only [hEsum_hi])
    have h2 : Y_sum 2 = prob ν_me (fun T => ((U ∪ Vf) ∩ T).card = 4) := (hY_shift 2).symm
    rw [h2] at h1
    refine le_trans h1 (le_of_eq (prob_congr fun T _ => ?_))
    rw [union_inter_distrib_right,
      card_union_of_disjoint (hdisj_U_Vf.mono inter_subset_left inter_subset_left)]
  -- Step 2: Markov `P[U_T ≤ 2], P[Vf_T ≤ 2] ≥ 499 / 1000` and `P[U_T ≥ 2], P[Vf_T ≥ 2] ≥ 39 / 100`.
  have hU_le2 : (499 / 1000 : ℝ) ≤ prob ν_me (fun T => (T ∩ U).card ≤ 2) := by
    have h := markov_prob_le_of_ge hνme_prob (F := U) (a := 1) (m := 2) (by omega) hU_ge1
    have hlt : prob ν_me (fun T => (U ∩ T).card < 1 + 2) =
        prob ν_me (fun T => (T ∩ U).card ≤ 2) :=
      prob_congr fun T _ => by rw [inter_comm T U]; omega
    rw [hlt] at h; push_cast at h
    linarith only [h, hEU_hi, hεη_small]
  have hVf_le2 : (499 / 1000 : ℝ) ≤ prob ν_me (fun T => (T ∩ Vf).card ≤ 2) := by
    have h := markov_prob_le_of_ge hνme_prob (F := Vf) (a := 1) (m := 2) (by omega) hVf_ge1
    have hlt : prob ν_me (fun T => (Vf ∩ T).card < 1 + 2) =
        prob ν_me (fun T => (T ∩ Vf).card ≤ 2) :=
      prob_congr fun T _ => by rw [inter_comm T Vf]; omega
    rw [hlt] at h; push_cast at h
    linarith only [h, hEVf_hi, hεη_small]
  obtain ⟨hBS_U, _, hlaw_U⟩ := sr_count_law_props hνme_prob hνme_SR U
  obtain ⟨hBS_Vf, _, hlaw_Vf⟩ := sr_count_law_props hνme_prob hνme_SR Vf
  have hU_ge2 : (39 / 100 : ℝ) ≤ prob ν_me (fun T => 2 ≤ (T ∩ U).card) := by
    have hge1_law : lawProb (fun k => prob ν_me fun T => (U ∩ T).card = k) (1 ≤ ·) = 1 := by
      rw [hlaw_U, ← hνme_prob.2]; simp only [prob]
      refine sum_congr rfl fun T _ => ?_
      split_ifs with h
      · rfl
      · by_contra hne; exact h (hU_ge1 T (Ne.symm hne))
    have h := bernoulliSum_prob_ge_of_ge hBS_U hge1_law (δ := 4994 / 10000)
      (by push_cast; linarith only [hEU_lo, hε₁₂, hεη_small])
    rw [hlaw_U] at h
    have heq : prob ν_me (fun T => 1 + 1 ≤ (U ∩ T).card) =
        prob ν_me (fun T => 2 ≤ (T ∩ U).card) :=
      prob_congr fun T _ => by rw [inter_comm T U]
    rw [heq] at h
    linarith only [h, exp_neg_04994_le]
  have hVf_ge2 : (39 / 100 : ℝ) ≤ prob ν_me (fun T => 2 ≤ (T ∩ Vf).card) := by
    have hge1_law : lawProb (fun k => prob ν_me fun T => (Vf ∩ T).card = k) (1 ≤ ·) = 1 := by
      rw [hlaw_Vf, ← hνme_prob.2]; simp only [prob]
      refine sum_congr rfl fun T _ => ?_
      split_ifs with h
      · rfl
      · by_contra hne; exact h (hVf_ge1 T (Ne.symm hne))
    have h := bernoulliSum_prob_ge_of_ge hBS_Vf hge1_law (δ := 4994 / 10000)
      (by push_cast; linarith only [hEVf_lo, hε₁₂, hεη_small])
    rw [hlaw_Vf] at h
    have heq : prob ν_me (fun T => 1 + 1 ≤ (Vf ∩ T).card) =
        prob ν_me (fun T => 2 ≤ (T ∩ Vf).card) :=
      prob_congr fun T _ => by rw [inter_comm T Vf]
    rw [heq] at h
    linarith only [h, exp_neg_04994_le]
  -- Step 3: Corollary 5.5 (`k_A = k_B = 1`).
  have hpos_sum4 : 0 < prob ν_me (fun T => (T ∩ U).card + (T ∩ Vf).card = (1 + 1) + (1 + 1)) := by
    have heq : prob ν_me (fun T => (T ∩ U).card + (T ∩ Vf).card = (1 + 1) + (1 + 1)) =
        prob ν_me (fun T => (U ∩ T).card + (Vf ∩ T).card = 4) :=
      prob_congr fun T _ => by rw [inter_comm T U, inter_comm T Vf]
    rw [heq]; linarith only [hprob_sum4]
  have h55 := (corollary_5_5_unit srNegativelyAssociated srClosedProjection srClosedTruncation
    theorem_2_10 srRankSeqLogConcave hνme_prob hνme_SR hdisj_U_Vf (k_A := 1) (k_B := 1)
    (fun T hT => by rw [inter_comm]; exact hU_ge1 T hT)
    (fun T hT => by rw [inter_comm]; exact hVf_ge1 T hT)
    hpos_sum4 (ε₁ := 39 / 100) (ε₂ := 499 / 1000) (by norm_num) (by norm_num)
    hU_ge2 hVf_ge2 hU_le2 hVf_le2).2 (by norm_num)
  have hcond_ge : (13 / 100 : ℝ) ≤
      prob (cond ν_me fun T => (T ∩ U).card + (T ∩ Vf).card = 4)
        (fun T => (T ∩ U).card = 2) := by
    have hnum : (13 / 100 : ℝ) ≤
        max ((39 / 100 * (499 / 1000)) / 2)
          ((39 / 100 * (499 / 1000)) *
            (1 - (39 / 100 * (499 / 1000)) / (1 - 2 * (39 / 100 * (499 / 1000))))) := by
      refine le_trans ?_ (le_max_right _ _); norm_num
    exact le_trans hnum h55
  -- Combine into `probTwoTwoCond H μ u v`.
  have hjoint_me : (281 / 10000 : ℝ) * (13 / 100) ≤
      prob ν_me (fun T => (U ∩ T).card = 2 ∧ (Vf ∩ T).card = 2) := by
    have hprod : prob ν_me (fun T => (T ∩ U).card = 2 ∧ (T ∩ U).card + (T ∩ Vf).card = 4) =
        prob ν_me (fun T => (T ∩ U).card + (T ∩ Vf).card = 4) *
          prob (cond ν_me fun T => (T ∩ U).card + (T ∩ Vf).card = 4)
            (fun T => (T ∩ U).card = 2) :=
      goodEdges_prob_and_eq_mul_cond hpos_sum4
    have hsame1 : prob ν_me (fun T => (U ∩ T).card = 2 ∧ (Vf ∩ T).card = 2) =
        prob ν_me (fun T => (T ∩ U).card = 2 ∧ (T ∩ U).card + (T ∩ Vf).card = 4) :=
      prob_congr fun T _ => by rw [inter_comm T U, inter_comm T Vf]; omega
    have hsame2 : prob ν_me (fun T => (T ∩ U).card + (T ∩ Vf).card = 4) =
        prob ν_me (fun T => (U ∩ T).card + (Vf ∩ T).card = 4) :=
      prob_congr fun T _ => by rw [inter_comm T U, inter_comm T Vf]
    rw [hsame1, hprod, hsame2]
    nlinarith only [hprob_sum4, hcond_ge]
  -- Lift from `ν_me` to `probTwoTwoCond H μ u v`.
  have hpos_uvw : 0 < prob μ (fun T => IsTreeOn H.E u T ∧ IsTreeOn H.E v T ∧ IsTreeOn H.E w T) := by
    linarith only [hprob_uvw, hεη_small]
  have hprob_uv_le1 : prob μ (fun T => IsTreeOn H.E u T ∧ IsTreeOn H.E v T) ≤ 1 :=
    prob_le_one hμ_prob _
  have h22_ge : prob μ (fun T => IsTreeOn H.E u T ∧ IsTreeOn H.E v T ∧ IsTreeOn H.E w T) *
      prob ν (fun T => (e ∩ T).card = 0) *
      prob ν_me (fun T => (U ∩ T).card = 2 ∧ (Vf ∩ T).card = 2) ≤
      probTwoTwoCond H μ u v := by
    have hchain1 : prob ν (fun T => ((U ∩ T).card = 2 ∧ (Vf ∩ T).card = 2) ∧ (e ∩ T).card = 0) =
        prob ν (fun T => (e ∩ T).card = 0) *
          prob ν_me (fun T => (U ∩ T).card = 2 ∧ (Vf ∩ T).card = 2) :=
      goodEdges_prob_and_eq_mul_cond hpe0_pos
    have hchain2 : prob μ (fun T =>
        (((U ∩ T).card = 2 ∧ (Vf ∩ T).card = 2) ∧ (e ∩ T).card = 0) ∧
          (IsTreeOn H.E u T ∧ IsTreeOn H.E v T ∧ IsTreeOn H.E w T)) =
        prob μ (fun T => IsTreeOn H.E u T ∧ IsTreeOn H.E v T ∧ IsTreeOn H.E w T) *
          prob ν (fun T => ((U ∩ T).card = 2 ∧ (Vf ∩ T).card = 2) ∧ (e ∩ T).card = 0) := by
      rw [hν_def]
      exact goodEdges_prob_and_eq_mul_cond hpos_uvw
    have hmono : prob μ (fun T =>
        (((U ∩ T).card = 2 ∧ (Vf ∩ T).card = 2) ∧ (e ∩ T).card = 0) ∧
          (IsTreeOn H.E u T ∧ IsTreeOn H.E v T ∧ IsTreeOn H.E w T)) ≤
        prob μ (fun T =>
          ((cut H.E u ∩ T).card = 2 ∧ (cut H.E v ∩ T).card = 2) ∧
            (IsTreeOn H.E u T ∧ IsTreeOn H.E v T)) := by
      refine prob_mono hμ_prob fun T ⟨⟨⟨hU2, hVf2⟩, he0⟩, huT, hvT, _⟩ => ?_
      have hcu : (cut H.E u ∩ T).card = (U ∩ T).card + (e ∩ T).card := by
        have h : cut H.E u = U ∪ e := (sdiff_union_of_subset he_sub_u).symm
        rw [h, union_inter_distrib_right,
          card_union_of_disjoint (disjoint_sdiff_self_left.mono inter_subset_left inter_subset_left)]
      have hcv : (cut H.E v ∩ T).card = (Vf ∩ T).card + (e ∩ T).card := by
        have h : cut H.E v = Vf ∪ e := (sdiff_union_of_subset he_sub_v).symm
        rw [h, union_inter_distrib_right,
          card_union_of_disjoint (disjoint_sdiff_self_left.mono inter_subset_left inter_subset_left)]
      exact ⟨⟨by omega, by omega⟩, huT, hvT⟩
    have h22_eq : prob μ (fun T =>
        ((cut H.E u ∩ T).card = 2 ∧ (cut H.E v ∩ T).card = 2) ∧
          (IsTreeOn H.E u T ∧ IsTreeOn H.E v T)) =
        prob μ (fun T => IsTreeOn H.E u T ∧ IsTreeOn H.E v T) * probTwoTwoCond H μ u v :=
      goodEdges_prob_and_eq_mul_cond hpos_uv
    have h22_nn : 0 ≤ probTwoTwoCond H μ u v :=
      prob_nonneg (isProbMeasure_cond hμ_prob hpos_uv) _
    rw [mul_assoc, ← hchain1, ← hchain2]
    calc prob μ (fun T =>
          (((U ∩ T).card = 2 ∧ (Vf ∩ T).card = 2) ∧ (e ∩ T).card = 0) ∧
            (IsTreeOn H.E u T ∧ IsTreeOn H.E v T ∧ IsTreeOn H.E w T))
        ≤ prob μ (fun T => IsTreeOn H.E u T ∧ IsTreeOn H.E v T) * probTwoTwoCond H μ u v := by
          rw [← h22_eq]; exact hmono
      _ ≤ 1 * probTwoTwoCond H μ u v := mul_le_mul_of_nonneg_right hprob_uv_le1 h22_nn
      _ = probTwoTwoCond H μ u v := one_mul _
  have hpref : (49 / 100 : ℝ) ≤
      prob μ (fun T => IsTreeOn H.E u T ∧ IsTreeOn H.E v T ∧ IsTreeOn H.E w T) *
        prob ν (fun T => (e ∩ T).card = 0) := by
    have h1 : (999 / 1000 : ℝ) ≤
        prob μ (fun T => IsTreeOn H.E u T ∧ IsTreeOn H.E v T ∧ IsTreeOn H.E w T) := by
      linarith only [hprob_uvw, hεη_small]
    have h2 : (499 / 1000 : ℝ) ≤ prob ν (fun T => (e ∩ T).card = 0) := by
      linarith only [hpe0_ge, hε₁₂]
    nlinarith only [h1, h2]
  have hprod_ge : (49 / 100 : ℝ) * ((281 / 10000) * (13 / 100)) ≤
      prob μ (fun T => IsTreeOn H.E u T ∧ IsTreeOn H.E v T ∧ IsTreeOn H.E w T) *
        prob ν (fun T => (e ∩ T).card = 0) *
        prob ν_me (fun T => (U ∩ T).card = 2 ∧ (Vf ∩ T).card = 2) := by
    have hnn : (0 : ℝ) ≤ (281 / 10000 : ℝ) * (13 / 100) := by norm_num
    have hpref_nn : 0 ≤ prob μ (fun T => IsTreeOn H.E u T ∧ IsTreeOn H.E v T ∧ IsTreeOn H.E w T) *
        prob ν (fun T => (e ∩ T).card = 0) := by linarith only [hpref]
    exact mul_le_mul hpref hjoint_me hnn hpref_nn
  linarith only [h22_ge, hprod_ge, hε₁₂]

end MetricTSP
