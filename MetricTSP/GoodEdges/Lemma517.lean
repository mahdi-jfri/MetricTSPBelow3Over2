module

public import MetricTSP.GoodEdges.Defs
public import MetricTSP.Basic.Polytopes
public import MetricTSP.Basic.SpanningTrees
public import MetricTSP.Basic.Measures

import MetricTSP.GoodEdges.ProbHelpers
import MetricTSP.GoodEdges.BundleCrossing
import MetricTSP.GoodEdges.Lemma515
import MetricTSP.GoodEdges.Lemma516
import MetricTSP.GoodEdges.Lemma517Case1
import MetricTSP.GoodEdges.Lemma517Case2
import MetricTSP.Hierarchy.Basic
import MetricTSP.Cuts.Basic
import MetricTSP.Prelim.StronglyRayleigh
import MetricTSP.Gurvits.UpDownTruncation
import MetricTSP.Cited.Proofs.MaxEntropy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Lemma 5.17 (`lem:one-of-two-good`) and Theorem 5.14 (`thm:badedges`)

This file proves:
* **Lemma 5.17** (`lem:one-of-two-good`, `probabilistic.tex:228–291`): if `e = (u, v)` and
  `f = (v, w)` are two incident half edge bundles in a degree cut `S ∈ ℋ` with `ε_{1/2} < 0.0005`
  and `ε_η ≤ ε_{1/2}^2`, then at least one of `e` or `f` is (2-2) good.
* **Theorem 5.14** (`thm:badedges`, `probabilistic.tex:40–48`): for `ε_{1/2} ≤ 0.0002` and
  `ε_η ≤ ε_{1/2}^2`, a top edge bundle `e = (u, v)` in a degree cut `S ∈ ℋ` is bad only if `e` is
  a half edge, `x(δ↑(u)), x(δ↑(v)) ≤ 1/2 + 9 ε_{1/2}`, and every other half edge bundle incident
  to `u` or `v` is (2-2) good.

The proof of Lemma 5.17 follows `probabilistic.tex:231–291` step by step, using:
* `lemma_2_27_bundles` (`MetricTSP/GoodEdges/BundleCrossing.lean`) to apply Lemma 2.27 to the
  parallel edge bundles `e = E(u, v)` and `f = E(v, w)` after conditioning `u, v, w` to be trees;
* in Case 1 (`MetricTSP/GoodEdges/Lemma517Case1.lean`, `probabilistic.tex:249`), `0.0281` in place
  of the paper's slightly loose `0.029` (since `0.029 e^{-0.029} ≈ 0.02817 < 0.029`), which still
  gives `0.49 * 0.0281 * 0.13 = 0.00178997 ≥ 0.0015 > 3 ε_{1/2}`;
* in Case 2 (`MetricTSP/GoodEdges/Lemma517Case2.lean`, `probabilistic.tex:284`), the explicit
  lower bound `E_{ν_{+f,-e}}[V_T + W_T] ≥ 1.997` (omitted in the paper) obtained from conditioning
  out `e` and then conditioning on `f`, together with `bernoulliSum_prob_eq_one_ge_0582`.
-/

@[expose] public section

namespace MetricTSP

open Finset

/-! ### Asymmetric core of Lemma 5.17 -/

/-- Under the WLOG assumption `E_ν[W_T | e_T = 0] ≤ E_ν[W_T] + 0.405`, either `(u, v)` or `(v, w)`
is (2-2) good. -/
private theorem lemma_5_17_asym
    {V : Type} [Fintype V] [DecidableEq V]
    {x₀ : Sym2 V → ℝ} {u₀ v₀ : V} {ε_η ε₁₂ : ℝ}
    {H : Hierarchy x₀ u₀ v₀ ε_η} {μ : Finset (Sym2 V) → ℝ}
    {S u v w : Finset V}
    (hx₀ : IsHeldKarpFeasible x₀)
    (hmax : IsMaxEntropyDist H.E x₀ μ)
    (_hS : H.IsDegreeCut S)
    (hu : u ∈ H.children S) (hv : v ∈ H.children S) (hw : w ∈ H.children S)
    (huv : u ≠ v) (hvw : v ≠ w) (huw : u ≠ w)
    (hhalf_uv : IsHalfEdge H ε₁₂ u v)
    (hhalf_vw : IsHalfEdge H ε₁₂ v w)
    (hε₁₂_pos : 0 < ε₁₂) (hε₁₂ : ε₁₂ < 5 / 10000) (hεη : ε_η ≤ ε₁₂ ^ 2)
    (hW_up : expect (cond (cond μ fun T => IsTreeOn H.E u T ∧ IsTreeOn H.E v T ∧ IsTreeOn H.E w T)
          fun T => (edgesBetween H.E u v ∩ T).card = 0)
        (fun T => (((cut H.E w \ edgesBetween H.E v w) ∩ T).card : ℝ)) ≤
      expect (cond μ fun T => IsTreeOn H.E u T ∧ IsTreeOn H.E v T ∧ IsTreeOn H.E w T)
        (fun T => (((cut H.E w \ edgesBetween H.E v w) ∩ T).card : ℝ)) + 405 / 1000) :
    IsGoodTopBundle H μ ε₁₂ u v ∨ IsGoodTopBundle H μ ε₁₂ v w := by
  have huC : u ∈ H.cuts := H.children_subset_cuts S hu
  have hvC : v ∈ H.cuts := H.children_subset_cuts S hv
  have hwC : w ∈ H.cuts := H.children_subset_cuts S hw
  have hdisj_uv : Disjoint u v := H.children_pairwiseDisjoint S hu hv huv
  have hdisj_vw : Disjoint v w := H.children_pairwiseDisjoint S hv hw hvw
  have hdisj_uw : Disjoint u w := H.children_pairwiseDisjoint S hu hw huw
  have hu_ne : u.Nonempty := H.nonempty u huC
  have hv_ne : v.Nonempty := H.nonempty v hvC
  have hw_ne : w.Nonempty := H.nonempty w hwC
  have hu_proper : (uᶜ : Finset V).Nonempty :=
    let ⟨x, hx⟩ := hv_ne; ⟨x, mem_compl.mpr (disjoint_right.mp hdisj_uv hx)⟩
  have hv_proper : (vᶜ : Finset V).Nonempty :=
    let ⟨x, hx⟩ := hu_ne; ⟨x, mem_compl.mpr (disjoint_left.mp hdisj_uv hx)⟩
  let G := weightedGraphOfHeldKarp x₀ u₀ v₀ hx₀
  have hE : ∀ x ∈ H.E, ¬ x.IsDiag := G.not_isDiag
  have hcut_u_lo : 2 ≤ ∑ x ∈ cut H.E u, x₀ x :=
    G.two_le_cut' hu_ne (H.u₀_not_mem u huC) (H.v₀_not_mem u huC)
  have hcut_u_hi : ∑ x ∈ cut H.E u, x₀ x ≤ 2 + ε_η := H.nearMinCut u huC
  have hcut_v_lo : 2 ≤ ∑ x ∈ cut H.E v, x₀ x :=
    G.two_le_cut' hv_ne (H.u₀_not_mem v hvC) (H.v₀_not_mem v hvC)
  have hcut_v_hi : ∑ x ∈ cut H.E v, x₀ x ≤ 2 + ε_η := H.nearMinCut v hvC
  have hcut_w_lo : 2 ≤ ∑ x ∈ cut H.E w, x₀ x :=
    G.two_le_cut' hw_ne (H.u₀_not_mem w hwC) (H.v₀_not_mem w hwC)
  have hcut_w_hi : ∑ x ∈ cut H.E w, x₀ x ≤ 2 + ε_η := H.nearMinCut w hwC
  have hεη_nn : 0 ≤ ε_η := by linarith only [hcut_u_lo, hcut_u_hi]
  have hεη_small : ε_η ≤ 25 / 100000000 := by nlinarith only [hεη, hε₁₂, hε₁₂_pos]
  let e := edgesBetween H.E u v
  let f := edgesBetween H.E v w
  have he_abs : |(∑ x ∈ e, x₀ x) - 1 / 2| ≤ ε₁₂ := hhalf_uv
  have hf_abs : |(∑ x ∈ f, x₀ x) - 1 / 2| ≤ ε₁₂ := hhalf_vw
  have he_bounds := abs_le.mp he_abs
  have hf_bounds := abs_le.mp hf_abs
  -- Condition `μ → ν` (`u, v, w` trees).
  have hSR_μ : IsStronglyRayleigh μ := maxEntropyIsSR V H.E x₀ μ G.not_isDiag hmax
  have hhom_μ : IsHomogeneous μ (Fintype.card V - 1) :=
    isSpanningTreeDist_isHomogeneous G.not_isDiag hmax.1
  let F_uvw := edgesIn H.E u ∪ edgesIn H.E v ∪ edgesIn H.E w
  let k_uvw := u.card - 1 + (v.card - 1) + (w.card - 1)
  have hF_le : ∀ T, μ T ≠ 0 → (F_uvw ∩ T).card ≤ k_uvw := fun T hT =>
    (isTreeOn_three_iff_union G.not_isDiag (hmax.1.2 T hT) hu_ne hv_ne hw_ne
      hdisj_uv hdisj_vw hdisj_uw).1
  have hF_iff : ∀ T, μ T ≠ 0 →
      ((F_uvw ∩ T).card = k_uvw ↔ IsTreeOn H.E u T ∧ IsTreeOn H.E v T ∧ IsTreeOn H.E w T) :=
    fun T hT => (isTreeOn_three_iff_union G.not_isDiag (hmax.1.2 T hT) hu_ne hv_ne hw_ne
      hdisj_uv hdisj_vw hdisj_uw).2
  have hEu := expect_edgesIn_ge_of_hierarchy hx₀ hmax huC (by linarith only [hεη_small])
  have hEv := expect_edgesIn_ge_of_hierarchy hx₀ hmax hvC (by linarith only [hεη_small])
  have hEw := expect_edgesIn_ge_of_hierarchy hx₀ hmax hwC (by linarith only [hεη_small])
  have hEF_eq : expect μ (fun T => ((F_uvw ∩ T).card : ℝ)) =
      expect μ (fun T => ((edgesIn H.E u ∩ T).card : ℝ)) +
      expect μ (fun T => ((edgesIn H.E v ∩ T).card : ℝ)) +
      expect μ (fun T => ((edgesIn H.E w ∩ T).card : ℝ)) := by
    have hd1 : Disjoint (edgesIn H.E u) (edgesIn H.E v) := disjoint_edgesIn_of_disjoint H.E hdisj_uv
    have hd2 : Disjoint (edgesIn H.E u ∪ edgesIn H.E v) (edgesIn H.E w) :=
      disjoint_union_left.mpr ⟨disjoint_edgesIn_of_disjoint H.E hdisj_uw,
        disjoint_edgesIn_of_disjoint H.E hdisj_vw⟩
    rw [expect_card_union_of_disjoint μ hd2, expect_card_union_of_disjoint μ hd1]
  have hq_le : (k_uvw : ℝ) - expect μ (fun T => ((F_uvw ∩ T).card : ℝ)) ≤ 3 / 2 * ε_η := by
    have hk : (k_uvw : ℝ) = ((u.card - 1 : ℕ) : ℝ) + ((v.card - 1 : ℕ) : ℝ) + ((w.card - 1 : ℕ) : ℝ) := by
      simp only [k_uvw, Nat.cast_add]
    linarith only [hk, hEF_eq, hEu, hEv, hEw]
  have hprob_uvw : 1 - 3 / 2 * ε_η ≤
      prob μ (fun T => IsTreeOn H.E u T ∧ IsTreeOn H.E v T ∧ IsTreeOn H.E w T) := by
    have h := prob_maxCard_ge hmax.1.1 hF_le
    rw [prob_congr hF_iff] at h
    linarith only [h, hq_le]
  have hpos_uvw : 0 < prob μ (fun T => IsTreeOn H.E u T ∧ IsTreeOn H.E v T ∧ IsTreeOn H.E w T) := by
    linarith only [hprob_uvw, hεη_small]
  have hpos_uv : 0 < prob μ (fun T => IsTreeOn H.E u T ∧ IsTreeOn H.E v T) :=
    lt_of_lt_of_le hpos_uvw (prob_mono hmax.1.1 fun _ ⟨h1, h2, _⟩ => ⟨h1, h2⟩)
  have hpos_vw : 0 < prob μ (fun T => IsTreeOn H.E v T ∧ IsTreeOn H.E w T) :=
    lt_of_lt_of_le hpos_uvw (prob_mono hmax.1.1 fun _ ⟨_, h2, h3⟩ => ⟨h2, h3⟩)
  let ν := cond μ (fun T => IsTreeOn H.E u T ∧ IsTreeOn H.E v T ∧ IsTreeOn H.E w T)
  have hpos_F : 0 < prob μ (fun T => (F_uvw ∩ T).card = k_uvw) := by rwa [prob_congr hF_iff]
  have hν_eq : ν = cond μ (fun T => (F_uvw ∩ T).card = k_uvw) := by
    ext T
    have hp := prob_congr hF_iff
    by_cases hT : μ T = 0
    · simp [ν, cond, hT]
    · by_cases h : IsTreeOn H.E u T ∧ IsTreeOn H.E v T ∧ IsTreeOn H.E w T
      · simp [ν, cond, hp, h, (hF_iff T hT).mpr h]
      · have h' : ¬ (F_uvw ∩ T).card = k_uvw := fun hc => h ((hF_iff T hT).mp hc)
        simp [ν, cond, h, h']
  have h12_uvw := fact_2_12_maxCard hmax.1.1 hSR_μ hhom_μ hF_le hpos_F
  rw [← hν_eq] at h12_uvw
  have hν_prob : IsProbMeasure ν := isProbMeasure_cond hmax.1.1 hpos_uvw
  have hν_SR : IsStronglyRayleigh ν := h12_uvw.1
  have hν_tree : IsSpanningTreeDist H.E ν := ⟨hν_prob, fun T hT => by
    have hμT : μ T ≠ 0 := fun h0 => hT (by simp [ν, cond, h0])
    exact hmax.1.2 T hμT⟩
  have hdisj_F_of_cut : ∀ B : Finset (Sym2 V),
      (∀ x ∈ B, x ∉ edgesIn H.E u ∧ x ∉ edgesIn H.E v ∧ x ∉ edgesIn H.E w) →
      Disjoint B F_uvw := fun B hB => by
    rw [disjoint_left]; intro x hxB hxF
    simp only [F_uvw, mem_union] at hxF
    rcases hxF with (h1 | h2) | h3
    · exact (hB x hxB).1 h1
    · exact (hB x hxB).2.1 h2
    · exact (hB x hxB).2.2 h3
  have hdisj_cut_u : Disjoint (cut H.E u) F_uvw := hdisj_F_of_cut _ fun x hx => by
    induction x using Sym2.ind with
    | _ a b =>
      rcases (mem_cut.mp hx).2 with ⟨hau, hbu⟩ | ⟨hbu, hau⟩
      · exact ⟨fun h => hbu (mem_edgesIn.mp h).2.2,
          fun h => disjoint_left.mp hdisj_uv hau (mem_edgesIn.mp h).2.1,
          fun h => disjoint_left.mp hdisj_uw hau (mem_edgesIn.mp h).2.1⟩
      · exact ⟨fun h => hau (mem_edgesIn.mp h).2.1,
          fun h => disjoint_left.mp hdisj_uv hbu (mem_edgesIn.mp h).2.2,
          fun h => disjoint_left.mp hdisj_uw hbu (mem_edgesIn.mp h).2.2⟩
  have hdisj_cut_v : Disjoint (cut H.E v) F_uvw := hdisj_F_of_cut _ fun x hx => by
    induction x using Sym2.ind with
    | _ a b =>
      rcases (mem_cut.mp hx).2 with ⟨hav, hbv⟩ | ⟨hbv, hav⟩
      · exact ⟨fun h => disjoint_right.mp hdisj_uv hav (mem_edgesIn.mp h).2.1,
          fun h => hbv (mem_edgesIn.mp h).2.2,
          fun h => disjoint_left.mp hdisj_vw hav (mem_edgesIn.mp h).2.1⟩
      · exact ⟨fun h => disjoint_right.mp hdisj_uv hbv (mem_edgesIn.mp h).2.2,
          fun h => hav (mem_edgesIn.mp h).2.1,
          fun h => disjoint_left.mp hdisj_vw hbv (mem_edgesIn.mp h).2.2⟩
  have hdisj_cut_w : Disjoint (cut H.E w) F_uvw := hdisj_F_of_cut _ fun x hx => by
    induction x using Sym2.ind with
    | _ a b =>
      rcases (mem_cut.mp hx).2 with ⟨haw, hbw⟩ | ⟨hbw, haw⟩
      · exact ⟨fun h => disjoint_right.mp hdisj_uw haw (mem_edgesIn.mp h).2.1,
          fun h => disjoint_right.mp hdisj_vw haw (mem_edgesIn.mp h).2.1,
          fun h => hbw (mem_edgesIn.mp h).2.2⟩
      · exact ⟨fun h => disjoint_right.mp hdisj_uw hbw (mem_edgesIn.mp h).2.2,
          fun h => disjoint_right.mp hdisj_vw hbw (mem_edgesIn.mp h).2.2,
          fun h => haw (mem_edgesIn.mp h).2.1⟩
  have he_sub_u : e ⊆ cut H.E u := fun x hx => by
    induction x using Sym2.ind with
    | _ a b =>
      rcases mem_edgesBetween.mp hx with ⟨hE', ⟨hau, hbv⟩ | ⟨hbu, hav⟩⟩
      · exact mem_cut.mpr ⟨hE', Or.inl ⟨hau, disjoint_right.mp hdisj_uv hbv⟩⟩
      · exact mem_cut.mpr ⟨hE', Or.inr ⟨hbu, disjoint_right.mp hdisj_uv hav⟩⟩
  have he_sub_v : e ⊆ cut H.E v := fun x hx => by
    induction x using Sym2.ind with
    | _ a b =>
      rcases mem_edgesBetween.mp hx with ⟨hE', ⟨hau, hbv⟩ | ⟨hbu, hav⟩⟩
      · exact mem_cut.mpr ⟨hE', Or.inr ⟨hbv, disjoint_left.mp hdisj_uv hau⟩⟩
      · exact mem_cut.mpr ⟨hE', Or.inl ⟨hav, disjoint_left.mp hdisj_uv hbu⟩⟩
  have hf_sub_v : f ⊆ cut H.E v := fun x hx => by
    induction x using Sym2.ind with
    | _ a b =>
      rcases mem_edgesBetween.mp hx with ⟨hE', ⟨hav, hbw⟩ | ⟨hbv, haw⟩⟩
      · exact mem_cut.mpr ⟨hE', Or.inl ⟨hav, disjoint_right.mp hdisj_vw hbw⟩⟩
      · exact mem_cut.mpr ⟨hE', Or.inr ⟨hbv, disjoint_right.mp hdisj_vw haw⟩⟩
  have hf_sub_w : f ⊆ cut H.E w := fun x hx => by
    induction x using Sym2.ind with
    | _ a b =>
      rcases mem_edgesBetween.mp hx with ⟨hE', ⟨hav, hbw⟩ | ⟨hbv, haw⟩⟩
      · exact mem_cut.mpr ⟨hE', Or.inr ⟨hbw, disjoint_left.mp hdisj_vw hav⟩⟩
      · exact mem_cut.mpr ⟨hE', Or.inl ⟨haw, disjoint_left.mp hdisj_vw hbv⟩⟩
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
  -- Transfer expectation bounds from `μ` to `ν`.
  have hEμ : ∀ B ⊆ H.E, expect μ (fun T => ((B ∩ T).card : ℝ)) = ∑ x ∈ B, x₀ x :=
    fun B hB => goodEdges_expect_card_inter_eq_sum hmax.2.1 hB
  have hbound_ν : ∀ {B : Finset (Sym2 V)}, B ⊆ H.E → Disjoint B F_uvw →
      (∑ x ∈ B, x₀ x) - 3 / 2 * ε_η ≤ expect ν (fun T => ((B ∩ T).card : ℝ)) ∧
      expect ν (fun T => ((B ∩ T).card : ℝ)) ≤ ∑ x ∈ B, x₀ x := fun {B} hB hBF => by
    have h := h12_uvw.2.1 B hBF
    rw [hEμ B hB] at h
    exact ⟨by linarith only [h.1, hq_le], h.2⟩
  have hsum_sdiff : ∀ {A B : Finset (Sym2 V)}, B ⊆ A →
      ∑ x ∈ A \ B, x₀ x = (∑ x ∈ A, x₀ x) - ∑ x ∈ B, x₀ x := fun {A B} hBA => by
    have := sum_sdiff (f := x₀) hBA; linarith only [this]
  have he_ν := hbound_ν (edgesBetween_subset H.E u v) (hdisj_cut_u.mono_left he_sub_u)
  have hf_ν := hbound_ν (edgesBetween_subset H.E v w) (hdisj_cut_w.mono_left hf_sub_w)
  have hcu_ν := hbound_ν (cut_subset H.E u) hdisj_cut_u
  have hcv_ν := hbound_ν (cut_subset H.E v) hdisj_cut_v
  have hU_ν := hbound_ν (B := cut H.E u \ e) (sdiff_subset.trans (cut_subset H.E u))
    (hdisj_cut_u.mono_left sdiff_subset)
  have hVf_ν := hbound_ν (B := cut H.E v \ e) (sdiff_subset.trans (cut_subset H.E v))
    (hdisj_cut_v.mono_left sdiff_subset)
  have hVe_ν := hbound_ν (B := cut H.E v \ f) (sdiff_subset.trans (cut_subset H.E v))
    (hdisj_cut_v.mono_left sdiff_subset)
  have hW_ν := hbound_ν (B := cut H.E w \ f) (sdiff_subset.trans (cut_subset H.E w))
    (hdisj_cut_w.mono_left sdiff_subset)
  have hVb_ν := hbound_ν (B := cut H.E v \ (e ∪ f)) (sdiff_subset.trans (cut_subset H.E v))
    (hdisj_cut_v.mono_left sdiff_subset)
  have he_le1 : ∀ T, ν T ≠ 0 → (e ∩ T).card ≤ 1 := fun T hT => by
    have htr : IsTreeOn H.E u T ∧ IsTreeOn H.E v T ∧ IsTreeOn H.E w T := by
      by_contra h; exact hT (by simp only [ν, cond, h, ↓reduceIte])
    exact (isSpanningTree_edgesBetween_card_le_one hE (hν_tree.2 T hT)
      hu_ne hv_ne hdisj_uv htr.1 htr.2.1).1
  have hf_le1 : ∀ T, ν T ≠ 0 → (f ∩ T).card ≤ 1 := fun T hT => by
    have htr : IsTreeOn H.E u T ∧ IsTreeOn H.E v T ∧ IsTreeOn H.E w T := by
      by_contra h; exact hT (by simp only [ν, cond, h, ↓reduceIte])
    exact (isSpanningTree_edgesBetween_card_le_one hE (hν_tree.2 T hT)
      hv_ne hw_ne hdisj_vw htr.2.1 htr.2.2).1
  have hsum_ef : ∑ x ∈ e ∪ f, x₀ x = (∑ x ∈ e, x₀ x) + ∑ x ∈ f, x₀ x :=
    sum_union hdisj_ef
  -- Case split on `E_ν[V_b | e_T = 0]` vs `E_ν[V_b] + 0.03`.
  by_cases hjump :
      expect ν (fun T => (((cut H.E v \ (e ∪ f)) ∩ T).card : ℝ)) + 3 / 100 ≤
        expect (cond ν fun T => (e ∩ T).card = 0)
          (fun T => (((cut H.E v \ (e ∪ f)) ∩ T).card : ℝ))
  · left
    rw [isGoodTopBundle_iff]; right
    exact lemma_5_17_case1 hE hmax.1.1 rfl hν_tree hν_SR hu_ne hv_ne
      hdisj_uv hdisj_vw hdisj_uw hu_proper hv_proper hε₁₂_pos hε₁₂ hεη_nn hεη
      hprob_uvw hpos_uv
      (by linarith only [he_ν.1, he_bounds.1]) (by linarith only [he_ν.2, he_bounds.2]) he_le1
      (by linarith only [hcu_ν.2, hcut_u_hi]) (by linarith only [hcv_ν.2, hcut_v_hi])
      (by rw [hsum_sdiff he_sub_u] at hU_ν; linarith only [hU_ν.1, hcut_u_lo, he_bounds.2])
      (by rw [hsum_sdiff he_sub_v] at hVf_ν; linarith only [hVf_ν.1, hcut_v_lo, he_bounds.2])
      hjump
  · right
    push Not at hjump
    rw [isGoodTopBundle_iff]; right
    exact lemma_5_17_case2 hE hmax.1.1 rfl hν_tree hν_SR hu_ne hv_ne
      hdisj_uv hdisj_vw hdisj_uw hε₁₂_pos hε₁₂ hεη_nn hεη
      hprob_uvw hpos_vw
      (by linarith only [he_ν.1, he_bounds.1]) (by linarith only [he_ν.2, he_bounds.2]) he_le1
      (by linarith only [hf_ν.1, hf_bounds.1]) (by linarith only [hf_ν.2, hf_bounds.2]) hf_le1
      (by rw [hsum_sdiff hf_sub_v] at hVe_ν; linarith only [hVe_ν.1, hcut_v_lo, hf_bounds.2])
      (by rw [hsum_sdiff hf_sub_v] at hVe_ν; linarith only [hVe_ν.2, hcut_v_hi, hf_bounds.1])
      (by rw [hsum_sdiff hf_sub_w] at hW_ν; linarith only [hW_ν.1, hcut_w_lo, hf_bounds.2])
      (by rw [hsum_sdiff hf_sub_w] at hW_ν; linarith only [hW_ν.2, hcut_w_hi, hf_bounds.1])
      (by rw [hsum_sdiff (union_subset he_sub_v hf_sub_v), hsum_ef] at hVb_ν
          linarith only [hVb_ν.1, hcut_v_lo, he_bounds.2, hf_bounds.2])
      (by rw [hsum_sdiff (union_subset he_sub_v hf_sub_v), hsum_ef] at hVb_ν
          linarith only [hVb_ν.2, hcut_v_hi, he_bounds.1, hf_bounds.1])
      hW_up hjump.le

/-! ### Lemma 5.17 (`lem:one-of-two-good`) -/

/-- **Lemma 5.17** (`lem:one-of-two-good`, `probabilistic.tex:228–291`):
Let `e = (u, v)` and `f = (v, w)` be two half edge bundles in a degree cut `S ∈ ℋ` (with distinct
children `u, v, w ∈ H.children S`). If `ε_{1/2} < 0.0005` and `ε_η ≤ ε_{1/2}^2`, then at least one
of `e` or `f` is (2-2) good. -/
theorem lemma_5_17 {V : Type} [Fintype V] [DecidableEq V]
    {x₀ : Sym2 V → ℝ} {u₀ v₀ : V} {ε_η ε₁₂ : ℝ}
    {H : Hierarchy x₀ u₀ v₀ ε_η} {μ : Finset (Sym2 V) → ℝ}
    {S u v w : Finset V}
    (hx₀ : IsHeldKarpFeasible x₀)
    (hmax : IsMaxEntropyDist H.E x₀ μ)
    (hS : H.IsDegreeCut S)
    (hu : u ∈ H.children S) (hv : v ∈ H.children S) (hw : w ∈ H.children S)
    (huv : u ≠ v) (hvw : v ≠ w) (huw : u ≠ w)
    (hhalf_uv : IsHalfEdge H ε₁₂ u v)
    (hhalf_vw : IsHalfEdge H ε₁₂ v w)
    (hε₁₂ : ε₁₂ < 5 / 10000)
    (hεη : ε_η ≤ ε₁₂ ^ 2) :
    IsGoodTopBundle H μ ε₁₂ u v ∨ IsGoodTopBundle H μ ε₁₂ v w := by
  have hε₁₂_nn : 0 ≤ ε₁₂ := le_trans (abs_nonneg _) hhalf_uv
  by_cases hε0 : ε₁₂ = 0
  · left
    rw [isGoodTopBundle_iff]; right; rw [hε0, mul_zero]
    unfold probTwoTwoCond
    by_cases hpos : 0 < prob μ (fun T => IsTreeOn H.E u T ∧ IsTreeOn H.E v T)
    · exact prob_nonneg (isProbMeasure_cond hmax.1.1 hpos) _
    · have h0 : prob μ (fun T => IsTreeOn H.E u T ∧ IsTreeOn H.E v T) = 0 :=
        le_antisymm (le_of_not_gt hpos) (prob_nonneg hmax.1.1 _)
      have hc0 : cond μ (fun T => IsTreeOn H.E u T ∧ IsTreeOn H.E v T) = fun _ => 0 := by
        ext T; simp [cond, h0]
      rw [hc0]; simp [prob]
  have hε₁₂_pos : 0 < ε₁₂ := lt_of_le_of_ne hε₁₂_nn (Ne.symm hε0)
  have huC : u ∈ H.cuts := H.children_subset_cuts S hu
  have hvC : v ∈ H.cuts := H.children_subset_cuts S hv
  have hwC : w ∈ H.cuts := H.children_subset_cuts S hw
  have hdisj_uv : Disjoint u v := H.children_pairwiseDisjoint S hu hv huv
  have hdisj_vw : Disjoint v w := H.children_pairwiseDisjoint S hv hw hvw
  have hdisj_uw : Disjoint u w := H.children_pairwiseDisjoint S hu hw huw
  have hu_ne : u.Nonempty := H.nonempty u huC
  have hv_ne : v.Nonempty := H.nonempty v hvC
  have hw_ne : w.Nonempty := H.nonempty w hwC
  let G := weightedGraphOfHeldKarp x₀ u₀ v₀ hx₀
  have hE : ∀ x ∈ H.E, ¬ x.IsDiag := G.not_isDiag
  have hcut_u_lo : 2 ≤ ∑ x ∈ cut H.E u, x₀ x :=
    G.two_le_cut' hu_ne (H.u₀_not_mem u huC) (H.v₀_not_mem u huC)
  have hcut_u_hi : ∑ x ∈ cut H.E u, x₀ x ≤ 2 + ε_η := H.nearMinCut u huC
  have hεη_nn : 0 ≤ ε_η := by linarith only [hcut_u_lo, hcut_u_hi]
  have hεη_small : ε_η ≤ 25 / 100000000 := by nlinarith only [hεη, hε₁₂, hε₁₂_pos]
  -- Condition `μ → ν` (`u, v, w` trees) and invoke `lemma_2_27_bundles`.
  have hSR_μ : IsStronglyRayleigh μ := maxEntropyIsSR V H.E x₀ μ hE hmax
  have hhom_μ : IsHomogeneous μ (Fintype.card V - 1) :=
    isSpanningTreeDist_isHomogeneous hE hmax.1
  let F_uvw := edgesIn H.E u ∪ edgesIn H.E v ∪ edgesIn H.E w
  let k_uvw := u.card - 1 + (v.card - 1) + (w.card - 1)
  have hF_le : ∀ T, μ T ≠ 0 → (F_uvw ∩ T).card ≤ k_uvw := fun T hT =>
    (isTreeOn_three_iff_union hE (hmax.1.2 T hT) hu_ne hv_ne hw_ne
      hdisj_uv hdisj_vw hdisj_uw).1
  have hF_iff : ∀ T, μ T ≠ 0 →
      ((F_uvw ∩ T).card = k_uvw ↔ IsTreeOn H.E u T ∧ IsTreeOn H.E v T ∧ IsTreeOn H.E w T) :=
    fun T hT => (isTreeOn_three_iff_union hE (hmax.1.2 T hT) hu_ne hv_ne hw_ne
      hdisj_uv hdisj_vw hdisj_uw).2
  have hEF_eq : expect μ (fun T => ((F_uvw ∩ T).card : ℝ)) =
      expect μ (fun T => ((edgesIn H.E u ∩ T).card : ℝ)) +
      expect μ (fun T => ((edgesIn H.E v ∩ T).card : ℝ)) +
      expect μ (fun T => ((edgesIn H.E w ∩ T).card : ℝ)) := by
    have hd1 := disjoint_edgesIn_of_disjoint H.E hdisj_uv
    have hd2 : Disjoint (edgesIn H.E u ∪ edgesIn H.E v) (edgesIn H.E w) :=
      disjoint_union_left.mpr ⟨disjoint_edgesIn_of_disjoint H.E hdisj_uw,
        disjoint_edgesIn_of_disjoint H.E hdisj_vw⟩
    rw [expect_card_union_of_disjoint μ hd2, expect_card_union_of_disjoint μ hd1]
  have hq_le : (k_uvw : ℝ) - expect μ (fun T => ((F_uvw ∩ T).card : ℝ)) ≤ 3 / 2 * ε_η := by
    have hk : (k_uvw : ℝ) = ((u.card - 1 : ℕ) : ℝ) + ((v.card - 1 : ℕ) : ℝ) + ((w.card - 1 : ℕ) : ℝ) := by
      simp only [k_uvw, Nat.cast_add]
    linarith only [hk, hEF_eq,
      expect_edgesIn_ge_of_hierarchy hx₀ hmax huC (by linarith only [hεη_small]),
      expect_edgesIn_ge_of_hierarchy hx₀ hmax hvC (by linarith only [hεη_small]),
      expect_edgesIn_ge_of_hierarchy hx₀ hmax hwC (by linarith only [hεη_small])]
  have hpos_uvw : 0 < prob μ (fun T => IsTreeOn H.E u T ∧ IsTreeOn H.E v T ∧ IsTreeOn H.E w T) := by
    have h := prob_maxCard_ge hmax.1.1 hF_le
    rw [prob_congr hF_iff] at h
    linarith only [h, hq_le, hεη_small]
  let ν := cond μ (fun T => IsTreeOn H.E u T ∧ IsTreeOn H.E v T ∧ IsTreeOn H.E w T)
  have hpos_F : 0 < prob μ (fun T => (F_uvw ∩ T).card = k_uvw) := by rwa [prob_congr hF_iff]
  have hν_eq : ν = cond μ (fun T => (F_uvw ∩ T).card = k_uvw) := by
    ext T
    have hp := prob_congr hF_iff
    by_cases hT : μ T = 0
    · simp [ν, cond, hT]
    · by_cases h : IsTreeOn H.E u T ∧ IsTreeOn H.E v T ∧ IsTreeOn H.E w T
      · simp [ν, cond, hp, h, (hF_iff T hT).mpr h]
      · have h' : ¬ (F_uvw ∩ T).card = k_uvw := fun hc => h ((hF_iff T hT).mp hc)
        simp [ν, cond, h, h']
  have h12_uvw := fact_2_12_maxCard hmax.1.1 hSR_μ hhom_μ hF_le hpos_F
  rw [← hν_eq] at h12_uvw
  have hν_tree : IsSpanningTreeDist H.E ν := ⟨isProbMeasure_cond hmax.1.1 hpos_uvw, fun T hT => by
    exact hmax.1.2 T (fun h0 => hT (by simp [ν, cond, h0]))⟩
  have hdisj_eF : Disjoint (edgesBetween H.E u v) F_uvw := by
    rw [disjoint_left]; intro x hx1 hx2
    induction x using Sym2.ind with
    | _ a b =>
      simp only [F_uvw, mem_union] at hx2
      rcases (mem_edgesBetween.mp hx1).2 with ⟨hau, hbv⟩ | ⟨hbu, hav⟩
      · rcases hx2 with (h1 | h2) | h3
        · exact disjoint_right.mp hdisj_uv hbv (mem_edgesIn.mp h1).2.2
        · exact disjoint_left.mp hdisj_uv hau (mem_edgesIn.mp h2).2.1
        · exact disjoint_left.mp hdisj_uw hau (mem_edgesIn.mp h3).2.1
      · rcases hx2 with (h1 | h2) | h3
        · exact disjoint_right.mp hdisj_uv hav (mem_edgesIn.mp h1).2.1
        · exact disjoint_left.mp hdisj_uv hbu (mem_edgesIn.mp h2).2.2
        · exact disjoint_left.mp hdisj_uw hbu (mem_edgesIn.mp h3).2.2
  have hdisj_fF : Disjoint (edgesBetween H.E v w) F_uvw := by
    rw [disjoint_left]; intro x hx1 hx2
    induction x using Sym2.ind with
    | _ a b =>
      simp only [F_uvw, mem_union] at hx2
      rcases (mem_edgesBetween.mp hx1).2 with ⟨hav, hbw⟩ | ⟨hbv, haw⟩
      · rcases hx2 with (h1 | h2) | h3
        · exact disjoint_right.mp hdisj_uv hav (mem_edgesIn.mp h1).2.1
        · exact disjoint_right.mp hdisj_vw hbw (mem_edgesIn.mp h2).2.2
        · exact disjoint_left.mp hdisj_vw hav (mem_edgesIn.mp h3).2.1
      · rcases hx2 with (h1 | h2) | h3
        · exact disjoint_right.mp hdisj_uv hbv (mem_edgesIn.mp h1).2.2
        · exact disjoint_right.mp hdisj_vw haw (mem_edgesIn.mp h2).2.1
        · exact disjoint_left.mp hdisj_vw hbv (mem_edgesIn.mp h3).2.2
  have he_marg : |expect ν (fun T => ((edgesBetween H.E u v ∩ T).card : ℝ)) - 1 / 2| < 9 / 10000 := by
    have h := h12_uvw.2.1 (edgesBetween H.E u v) hdisj_eF
    rw [goodEdges_expect_card_inter_eq_sum hmax.2.1 (edgesBetween_subset H.E u v)] at h
    have hb := abs_le.mp (hhalf_uv : |(∑ x ∈ edgesBetween H.E u v, x₀ x) - 1 / 2| ≤ ε₁₂)
    dsimp only [Hierarchy.bundleWeight, Hierarchy.topBundle] at hb
    rw [abs_lt]; constructor <;> linarith only [h.1, h.2, hb.1, hb.2, hq_le, hε₁₂, hεη_small]
  have hf_marg : |expect ν (fun T => ((edgesBetween H.E v w ∩ T).card : ℝ)) - 1 / 2| < 9 / 10000 := by
    have h := h12_uvw.2.1 (edgesBetween H.E v w) hdisj_fF
    rw [goodEdges_expect_card_inter_eq_sum hmax.2.1 (edgesBetween_subset H.E v w)] at h
    have hb := abs_le.mp (hhalf_vw : |(∑ x ∈ edgesBetween H.E v w, x₀ x) - 1 / 2| ≤ ε₁₂)
    dsimp only [Hierarchy.bundleWeight, Hierarchy.topBundle] at hb
    rw [abs_lt]; constructor <;> linarith only [h.1, h.2, hb.1, hb.2, hq_le, hε₁₂, hεη_small]
  have h227 := lemma_2_27_bundles hE hν_tree h12_uvw.1 hu_ne hv_ne hw_ne
    hdisj_uv hdisj_vw hdisj_uw
    (fun T hT => by
      by_contra h
      have hnot : ¬ (IsTreeOn H.E u T ∧ IsTreeOn H.E v T ∧ IsTreeOn H.E w T) := fun hc => h hc.1
      exact hT (by simp only [ν, cond, hnot, ↓reduceIte]))
    (fun T hT => by
      by_contra h
      have hnot : ¬ (IsTreeOn H.E u T ∧ IsTreeOn H.E v T ∧ IsTreeOn H.E w T) := fun hc => h hc.2.1
      exact hT (by simp only [ν, cond, hnot, ↓reduceIte]))
    (fun T hT => by
      by_contra h
      have hnot : ¬ (IsTreeOn H.E u T ∧ IsTreeOn H.E v T ∧ IsTreeOn H.E w T) := fun hc => h hc.2.2
      exact hT (by simp only [ν, cond, hnot, ↓reduceIte]))
    he_marg hf_marg (by norm_num)
  dsimp only at h227
  -- WLOG split on the two summands of `lemma_2_27_bundles`.
  by_cases hW :
      expect (cond ν fun T => (edgesBetween H.E u v ∩ T).card = 0)
        (fun T => (((cut H.E w \ edgesBetween H.E v w) ∩ T).card : ℝ)) ≤
      expect ν (fun T => (((cut H.E w \ edgesBetween H.E v w) ∩ T).card : ℝ)) + 405 / 1000
  · exact lemma_5_17_asym hx₀ hmax hS hu hv hw huv hvw huw hhalf_uv hhalf_vw
      hε₁₂_pos hε₁₂ hεη hW
  · have hU :
        expect (cond ν fun T => (edgesBetween H.E v w ∩ T).card = 0)
          (fun T => (((cut H.E u \ edgesBetween H.E u v) ∩ T).card : ℝ)) ≤
        expect ν (fun T => (((cut H.E u \ edgesBetween H.E u v) ∩ T).card : ℝ)) + 405 / 1000 := by
      linarith only [h227, hW]
    have hν_rev : cond μ (fun T => IsTreeOn H.E w T ∧ IsTreeOn H.E v T ∧ IsTreeOn H.E u T) = ν := by
      have hpred : (fun T => IsTreeOn H.E w T ∧ IsTreeOn H.E v T ∧ IsTreeOn H.E u T) =
          (fun T => IsTreeOn H.E u T ∧ IsTreeOn H.E v T ∧ IsTreeOn H.E w T) :=
        funext fun _ => propext (by tauto)
      rw [hpred]
    have hU_rev :
        expect (cond (cond μ fun T => IsTreeOn H.E w T ∧ IsTreeOn H.E v T ∧ IsTreeOn H.E u T)
            fun T => (edgesBetween H.E w v ∩ T).card = 0)
          (fun T => (((cut H.E u \ edgesBetween H.E v u) ∩ T).card : ℝ)) ≤
        expect (cond μ fun T => IsTreeOn H.E w T ∧ IsTreeOn H.E v T ∧ IsTreeOn H.E u T)
          (fun T => (((cut H.E u \ edgesBetween H.E v u) ∩ T).card : ℝ)) + 405 / 1000 := by
      rw [hν_rev, edgesBetween_comm H.E w v, edgesBetween_comm H.E v u]
      exact hU
    have hres := lemma_5_17_asym hx₀ hmax hS hw hv hu hvw.symm huv.symm huw.symm
      ((isHalfEdge_comm H ε₁₂ v w).mp hhalf_vw) ((isHalfEdge_comm H ε₁₂ u v).mp hhalf_uv)
      hε₁₂_pos hε₁₂ hεη hU_rev
    rcases hres with hgood_wv | hgood_vu
    · exact Or.inr ((isGoodTopBundle_comm H μ ε₁₂ v w).mpr hgood_wv)
    · exact Or.inl ((isGoodTopBundle_comm H μ ε₁₂ u v).mpr hgood_vu)

/-! ### Theorem 5.14 (`thm:badedges`) -/

/-- **Theorem 5.14** (`thm:badedges`, `probabilistic.tex:40–48`):
For `ε_{1/2} ≤ 0.0002` and `ε_η ≤ ε_{1/2}^2`, a top edge bundle `e = (u, v)` in a degree cut
`S ∈ ℋ` is bad only if the following three conditions hold simultaneously:
1. `e` is a half edge (`IsHalfEdge H ε₁₂ u v`),
2. `x(δ↑(u)) ≤ 1/2 + 9 ε_{1/2}` and `x(δ↑(v)) ≤ 1/2 + 9 ε_{1/2}`,
3. Every other half edge bundle incident to `u` or `v` in `S` is (2-2) good. -/
theorem theorem_5_14 {V : Type} [Fintype V] [DecidableEq V]
    {x₀ : Sym2 V → ℝ} {u₀ v₀ : V} {ε_η ε₁₂ : ℝ}
    {H : Hierarchy x₀ u₀ v₀ ε_η} {μ : Finset (Sym2 V) → ℝ}
    {S u v : Finset V}
    (hx₀ : IsHeldKarpFeasible x₀)
    (hmax : IsMaxEntropyDist H.E x₀ μ)
    (hS : H.IsDegreeCut S)
    (hu : u ∈ H.children S) (hv : v ∈ H.children S) (huv : u ≠ v)
    (hε₁₂ : ε₁₂ ≤ 2 / 10000)
    (hεη : ε_η ≤ ε₁₂ ^ 2)
    (hbad : IsBadTopBundle H μ ε₁₂ u v) :
    IsHalfEdge H ε₁₂ u v ∧
    H.bundleWeight (H.cutUp u) ≤ 1 / 2 + 9 * ε₁₂ ∧
    H.bundleWeight (H.cutUp v) ≤ 1 / 2 + 9 * ε₁₂ ∧
    (∀ w ∈ H.children S, w ≠ u → w ≠ v →
      IsHalfEdge H ε₁₂ u w → IsGoodTopBundle H μ ε₁₂ u w) ∧
    (∀ w ∈ H.children S, w ≠ u → w ≠ v →
      IsHalfEdge H ε₁₂ v w → IsGoodTopBundle H μ ε₁₂ v w) := by
  have hhalf_uv : IsHalfEdge H ε₁₂ u v := ((isBadTopBundle_iff H μ ε₁₂ u v).mp hbad).1
  have hnot_good_uv : ¬ IsGoodTopBundle H μ ε₁₂ u v := hbad
  have hnot_good_vu : ¬ IsGoodTopBundle H μ ε₁₂ v u :=
    fun h => hnot_good_uv ((isGoodTopBundle_comm H μ ε₁₂ u v).mpr h)
  have hε₁₂_5 : ε₁₂ < 5 / 10000 := by linarith only [hε₁₂]
  refine ⟨hhalf_uv, ?_, ?_, ?_, ?_⟩
  · by_contra h
    push Not at h
    exact hnot_good_uv (lemma_5_16 hx₀ hmax hS hu hv huv hhalf_uv h.le (k := 9) le_rfl hε₁₂ hεη)
  · by_contra h
    push Not at h
    exact hnot_good_vu (lemma_5_16 hx₀ hmax hS hv hu huv.symm
      ((isHalfEdge_comm H ε₁₂ u v).mp hhalf_uv) h.le (k := 9) le_rfl hε₁₂ hεη)
  · intro w hw hwu hwv hhalf_uw
    have h := lemma_5_17 hx₀ hmax hS hv hu hw huv.symm hwu.symm hwv.symm
      ((isHalfEdge_comm H ε₁₂ u v).mp hhalf_uv) hhalf_uw hε₁₂_5 hεη
    exact h.resolve_left hnot_good_vu
  · intro w hw hwu hwv hhalf_vw
    have h := lemma_5_17 hx₀ hmax hS hu hv hw huv hwv.symm hwu.symm
      hhalf_uv hhalf_vw hε₁₂_5 hεη
    exact h.resolve_left hnot_good_uv

end MetricTSP
