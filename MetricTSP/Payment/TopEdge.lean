module

public import MetricTSP.Payment.TopEdgeAux
public import MetricTSP.Payment.TopClaims

import MetricTSP.Payment.Basic
import MetricTSP.Payment.TopCommon
import MetricTSP.Payment.Valid
import MetricTSP.Matching.Defs
import MetricTSP.Hierarchy.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Lemma 7.3 (`lem:topedge`, Section 7.1)

This file proves **Lemma 7.3** (`lem:topedge`, `payment.tex:195–207, 259–444`), split into its
four cases:

* `lemma_7_3_case1a`: `x(δ↑(u)) ≥ 1 - ε_{1/1}` and `x(δ^j) ≥ 3 / 4` (uses Lemma 5.25 and Claim 7.4).
* `lemma_7_3_case1b`: `x(δ↑(u)) ≥ 1 - ε_{1/1}` and `x(δ^j) < 3 / 4` (uses Claim 7.5 with `ε = ε_{1/1}`).
* `lemma_7_3_case2`: `1 - ε_F < x(δ↑(u)) < 1 - ε_{1/1}` (uses Claim 7.5 with `ε = ε_{1/1}`).
* `lemma_7_3_case3`: `ε_F ≤ x(δ↑(u)) ≤ 1 - ε_F` (uses Claim 7.5 with `ε = ε_F` via
  `claim_7_5_of_ancestorTreeEvent`).
* `lemma_7_3` (`lem:topedge`): combines the four cases via `topEdgeCondTerm_le_of_payineq`.

Departure from the paper:
1. **Boundary `x(δ↑(u)) ≥ ε_F` and `x(δ↑(u)) = 1 - ε_F`:** the printed statement writes
   `x(δ↑(u)) > ε_F` (leaving `x(δ↑(u)) = ε_F` uncovered between Lemmas 7.3 and 7.6) and omits
   `x(δ↑(u)) = 1 - ε_F` between Cases 2 and 3, while Lemma 7.6 (`payment.tex:515`) invokes
   Lemma 7.3 at `x(δ↑(v)) ≥ ε_F`. We state Lemma 7.3 for `epsF ≤ x(δ↑(u))` and include both
   endpoints in Case 3 (`epsF ≤ x(δ↑(u)) ≤ 1 - epsF`), matching `IsFractional` (`matching.tex:26`)
   and `matchingZ` (`MetricTSP/Matching/Defs.lean`). See `corrections/paper.md`, "Lemmas 7.2, 7.3
   and 7.6, the case `x(δ↑(u)) = ε_F`" and "Lemma 7.3, the term `2ε_η` and the case
   `x(δ↑(u)) = 1 - ε_F`".
2. **Root cut edges `δ(u) ∩ δ({u₀, v₀})`:** edges in `δ^{≥ m}` are bad (incident to `u₀, v₀`),
   not top or bottom edges. Checking `x(δ↑_bad(u)) ≥ 0.006` first eliminates `j = m` in Case 1a,
   and setting `δ^{≥ m+1} = ∅` handles `ℓ = m` in Cases 1b and 2. See `corrections/paper.md`,
   "Lemma 7.3, edges at `u₀` and `v₀`".
3. **Retaining `max{2 ε_η, ε_{1/1}²}` in Cases 1b and 2:** `payment.tex:397` drops `2 ε_η` from
   Claim 7.5 (which can exceed `ε_{1/1}²` under `ε_η ≤ ε_{1/1}/100`); keeping
   `max{2 ε_η, ε_{1/1}²}` still closes both cases under `ε_η ≤ ε_{1/1}/100`. See
   `corrections/paper.md`, "Lemma 7.3, the term `2ε_η` and the case `x(δ↑(u)) = 1 - ε_F`".
-/

public section

namespace MetricTSP

open Finset

section TopEdgeHelpers

variable {V : Type} [Fintype V] [DecidableEq V]
variable {x₀ : Sym2 V → ℝ} {u₀ v₀ : V} {ε_η : ℝ}

/-- Unpacking a good top edge `g ∈ deltaLevel H u S i` (`i < m`): its parent `S_{i+1}` is a
degree cut, `g` belongs to a good top bundle `(S_i, v')`, and `topEdgeOddAvg` evaluates to the
average of the two conditional odd probabilities for `(S_i, v')` and `(v', S_i)`. -/
private theorem goodTop_of_mem_deltaLevel (H : Hierarchy x₀ u₀ v₀ ε_η) {μ : Finset (Sym2 V) → ℝ}
    (setup : PaymentSetup V) {S u : Finset V} {m i : ℕ}
    (hcuts : ∀ k ≤ m, ancCut H S k ∈ H.cuts) (hne : ∀ k < m, ancCut H S k ≠ H.root)
    (hi : i < m) {g : Sym2 V} (hg_lvl : g ∈ deltaLevel H u S i)
    (hg_good : g ∈ cutUpGoodTop H μ u) :
    H.IsDegreeCut (ancCut H S (i + 1)) ∧
    ∃ v' ∈ H.children (ancCut H S (i + 1)), v' ≠ ancCut H S i ∧
      g ∈ H.topBundle (ancCut H S i) v' ∧
      IsGoodTopBundle H μ epsHalf (ancCut H S i) v' ∧
      topEdgeOddAvg H μ setup u g =
        (1 / 2 : ℝ) *
          (prob (condRand μ (setup.redTop (ancCut H S i) v')) (fun T => Odd (cut H.E u ∩ T).card) +
           prob (condRand μ (setup.redTop v' (ancCut H S i))) (fun T => Odd (cut H.E u ∩ T).card)) := by
  classical
  obtain ⟨_, hpar, v', hv'C, hv'ne, hgv'⟩ := mem_topBundle_of_mem_deltaLevel H hcuts hne hi hg_lvl
  rcases (mem_filter.mp hg_good).2 with ⟨htop, hge⟩
  have hdeg : H.IsDegreeCut (ancCut H S (i + 1)) := hpar ▸ htop.2
  have hu'C : ancCut H S i ∈ H.children (ancCut H S (i + 1)) := ancCut_mem_children H hcuts hne hi
  have hgoodB : IsGoodTopBundle H μ epsHalf (ancCut H S i) v' :=
    (isGoodEdge_iff_of_mem_topBundle H μ epsHalf hdeg hu'C hv'C hv'ne.symm hgv').mp hge
  have htc : H.topCuts g = s(ancCut H S i, v') :=
    hierarchy_topCuts_eq_of_mem_topBundle H hdeg.1 hu'C hv'C hv'ne.symm hgv'
  refine ⟨hdeg, v', hv'C, hv'ne, hgv', hgoodB, ?_⟩
  unfold topEdgeOddAvg
  rw [htc, Sym2.lift_mk]

/-- Extracting the `IsTreeOn H.E u' ∧ Q₁` decomposition (with `Q₁` depending only on
`H.E \ edgesIn H.E u'`) from a symmetric `(u', v')` tree-event decomposition. -/
private theorem topRedEvent_split_of_tree {H : Hierarchy x₀ u₀ v₀ ε_η}
    {happyTop : Finset V → Finset V → Finset (Sym2 V) → Prop}
    {case3Pair : Finset V → Option (Finset V × Finset V)}
    {S' u' v' : Finset V} (hu' : u' ∈ H.children S') (hv' : v' ∈ H.children S') (hne : u' ≠ v')
    {Q : Finset (Sym2 V) → Prop}
    (hPQ : ∀ T, topRedEvent happyTop case3Pair u' v' T ↔
      IsTreeOn H.E u' T ∧ IsTreeOn H.E v' T ∧ Q T)
    (hdep : DependsOn (randEventOfPred Q) (H.E \ (edgesIn H.E u' ∪ edgesIn H.E v'))) :
    ∃ Q₁ : Finset (Sym2 V) → Prop,
      (∀ T, topRedEvent happyTop case3Pair u' v' T ↔ IsTreeOn H.E u' T ∧ Q₁ T) ∧
      DependsOn (randEventOfPred Q₁) (H.E \ edgesIn H.E u') := by
  refine ⟨fun T => IsTreeOn H.E v' T ∧ Q T, hPQ, ?_⟩
  have hdisj : Disjoint u' v' := H.children_pairwiseDisjoint S' hu' hv' hne
  refine dependsOn_randEventOfPred_and ?_ ?_
  · exact dependsOn_mono (dependsOn_randEventOfPred_card (edgesIn H.E v') (· = v'.card - 1))
      (edgesIn_subset_sdiff_edgesIn_of_disjoint hdisj)
  · exact dependsOn_mono hdep (sdiff_subset_sdiff subset_rfl subset_union_left)

private theorem topRedEvent_split_swap_of_tree {H : Hierarchy x₀ u₀ v₀ ε_η}
    {happyTop : Finset V → Finset V → Finset (Sym2 V) → Prop}
    {case3Pair : Finset V → Option (Finset V × Finset V)}
    {S' u' v' : Finset V} (hu' : u' ∈ H.children S') (hv' : v' ∈ H.children S') (hne : u' ≠ v')
    {Q : Finset (Sym2 V) → Prop}
    (hPQ : ∀ T, topRedEvent happyTop case3Pair v' u' T ↔
      IsTreeOn H.E v' T ∧ IsTreeOn H.E u' T ∧ Q T)
    (hdep : DependsOn (randEventOfPred Q) (H.E \ (edgesIn H.E v' ∪ edgesIn H.E u'))) :
    ∃ Q₂ : Finset (Sym2 V) → Prop,
      (∀ T, topRedEvent happyTop case3Pair v' u' T ↔ IsTreeOn H.E u' T ∧ Q₂ T) ∧
      DependsOn (randEventOfPred Q₂) (H.E \ edgesIn H.E u') := by
  refine ⟨fun T => IsTreeOn H.E v' T ∧ Q T, fun T => by rw [hPQ T]; tauto, ?_⟩
  have hdisj : Disjoint u' v' := H.children_pairwiseDisjoint S' hu' hv' hne
  refine dependsOn_randEventOfPred_and ?_ ?_
  · exact dependsOn_mono (dependsOn_randEventOfPred_card (edgesIn H.E v') (· = v'.card - 1))
      (edgesIn_subset_sdiff_edgesIn_of_disjoint hdisj)
  · exact dependsOn_mono hdep (sdiff_subset_sdiff subset_rfl subset_union_right)

private theorem bundleWeight_union_le {H : Hierarchy x₀ u₀ v₀ ε_η}
    (hx₀ : IsHeldKarpFeasible x₀) (A B : Finset (Sym2 V)) :
    H.bundleWeight (A ∪ B) ≤ H.bundleWeight A + H.bundleWeight B := by
  unfold Hierarchy.bundleWeight
  have h1 := sum_union_inter (s₁ := A) (s₂ := B) (f := x₀)
  have h2 : 0 ≤ ∑ e ∈ A ∩ B, x₀ e := sum_nonneg fun e _ => hx₀.2.2.1 e
  linarith

private theorem condRand_redTop_ofTop (H : Hierarchy x₀ u₀ v₀ ε_η) (μ : Finset (Sym2 V) → ℝ)
    (happyTop : Finset V → Finset V → Finset (Sym2 V) → Prop)
    (case3Pair : Finset V → Option (Finset V × Finset V))
    {u' v' : Finset V} (hpos : 0 < prob μ (topRedEvent happyTop case3Pair u' v')) :
    condRand μ ((paymentSetupOfTop H μ happyTop case3Pair).redTop u' v') =
      cond μ (topRedEvent happyTop case3Pair u' v') :=
  condRand_redTop_ofComponents μ (maxFlowEvent H μ) happyTop case3Pair
    (canonicalMatchAmt H μ) hpos

end TopEdgeHelpers

/-! ### The four cases of Lemma 7.3 (`payment.tex:374–444`) -/

section Lemma73Cases

variable {V : Type} [Fintype V] [DecidableEq V]
variable {x₀ : Sym2 V → ℝ} {u₀ v₀ : V} {ε_η β : ℝ}

open Classical in
/-- **Case 1a of Lemma 7.3** (`payment.tex:377–385`):
`x(δ↑(u)) ≥ 1 - ε_{1/1}`, `x(δ↑_bad(u)) < 0.006`, `j < m` satisfies `x(δ^{≥ j}) ≥ 1 - ε_{1/1}`,
and `x(δ^j) ≥ 3 / 4`. -/
theorem lemma_7_3_case1a (H : Hierarchy x₀ u₀ v₀ ε_η) {μ : Finset (Sym2 V) → ℝ}
    (hx₀ : IsHeldKarpFeasible x₀) (hmax : IsMaxEntropyDist H.E x₀ μ)
    (hε : ε_η ≤ epsOneOne / 100)
    (happyTop : Finset V → Finset V → Finset (Sym2 V) → Prop)
    (case3Pair : Finset V → Option (Finset V × Finset V))
    (htop_prob : ∀ S' ∈ H.cuts, H.IsDegreeCut S' →
      ∀ u' ∈ H.children S', ∀ v' ∈ H.children S', u' ≠ v' →
        IsGoodTopBundle H μ epsHalf u' v' →
        pConst ≤ prob μ (topRedEvent happyTop case3Pair u' v'))
    (htop_tree : ∀ S' ∈ H.cuts, H.IsDegreeCut S' →
      ∀ u' ∈ H.children S', ∀ v' ∈ H.children S', u' ≠ v' →
        IsGoodTopBundle H μ epsHalf u' v' →
        ∃ Q, (∀ T, topRedEvent happyTop case3Pair u' v' T ↔
            IsTreeOn H.E u' T ∧ IsTreeOn H.E v' T ∧ Q T) ∧
          DependsOn (randEventOfPred Q) (H.E \ (edgesIn H.E u' ∪ edgesIn H.E v')))
    (htop_211 : ∀ S' ∈ H.cuts, H.IsDegreeCut S' →
      ∀ u' ∈ H.children S', ∀ v' ∈ H.children S', u' ≠ v' →
        IsGoodTopBundle H μ epsHalf u' v' →
        ∀ A B C, IsDegreePartition H epsOneOne u' A B C →
          (∃ w, IsHeavyDescendant H epsOneOne u' w) →
          Is211Good H μ pConst A B C u' v' →
          ∀ T, happyTop u' v' T → Is211Happy H A B C u' v' T)
    (hlem525 : ∀ S' ∈ H.cuts, H.IsDegreeCut S' →
      ∀ w ∈ H.children S', ∀ A B C, IsDegreePartition H epsOneOne w A B C →
        ∑ e ∈ (A ∩ H.cutAcross w).filter (fun e =>
            IsGoodEdge H μ epsHalf e ∧ ¬ Is211GoodEdge H μ pConst A B C w e), x₀ e ≤
          1 / 2 + 4 * epsHalf)
    {S u : Finset V} {m j : ℕ} (hS : S ∈ H.cuts) (hu : u ∈ H.children S)
    (hcuts : ∀ k ≤ m, ancCut H S k ∈ H.cuts) (hne : ∀ k < m, ancCut H S k ≠ H.root)
    (hF1 : matchingF H epsF epsB u = 1)
    (hbad_lt : H.bundleWeight (cutUpBad H μ u) < 6 / 1000)
    (hjm : j < m)
    (hj_ge : 1 - epsOneOne ≤ H.bundleWeight (deltaGe H u S m j))
    (hdj_ge : 3 / 4 ≤ H.bundleWeight (deltaLevel H u S j)) :
    ∑ g ∈ cutUpGoodTop H μ u,
        x₀ g * topEdgeOddAvg H μ (paymentSetupOfTop H μ happyTop case3Pair) u g ≤
      (1 - epsOneOne / 5) * matchingF H epsF epsB u * H.bundleWeight (cutUpTop H μ u) +
        (14 / 10000 : ℝ) * H.bundleWeight (cutUpBot H u) := by
  classical
  have hεη_nn : 0 ≤ ε_η := hierarchy_epsEta_nonneg H hx₀
  have hε_le : ε_η ≤ epsOneOne := by linarith [epsOneOne_pos]
  have hsmall2 : 2 * epsOneOne + ε_η < 1 := by
    have : ε_η ≤ 1 / 6000000 := by rw [epsOneOne_eq] at hε; linarith
    rw [epsOneOne_eq]; linarith
  have huC : u ∈ H.cuts := H.children_subset_cuts S hu
  set Sj := ancCut H S j
  set Sj1 := ancCut H S (j + 1)
  have hSj_cut : Sj ∈ H.cuts := hcuts j (by omega)
  have hSj1_cut : Sj1 ∈ H.cuts := hcuts (j + 1) (by omega)
  have hSj_child : Sj ∈ H.children Sj1 := ancCut_mem_children H hcuts hne hjm
  have hdj_sub_up : deltaLevel H u S j ⊆ H.cutUp u := by
    rw [deltaLevel_eq_sdiff H hjm, ← deltaGe_zero H (m := m) hS hu]
    exact sdiff_subset.trans (deltaGe_antitone H hu hcuts hne (Nat.zero_le j))
  -- Split on whether `S_{j+1}` is a polygon cut or a degree cut.
  by_cases hpoly : Sj1 ∈ H.polygonCuts
  · -- All edges in `δ^j` are bottom edges, so `x(δ↑_β(u)) ≥ 3/4 ≥ 0.003`.
    have hsub_bot : deltaLevel H u S j ⊆ cutUpBot H u := by
      intro g hg
      have ⟨hint, hpar, _⟩ := mem_topBundle_of_mem_deltaLevel H hcuts hne hjm hg
      exact mem_filter.mpr ⟨hdj_sub_up hg, hint, hpar.symm ▸ hpoly⟩
    have hbot_ge : (3 / 1000 : ℝ) ≤ H.bundleWeight (cutUpBot H u) := by
      have hle : H.bundleWeight (deltaLevel H u S j) ≤ H.bundleWeight (cutUpBot H u) :=
        sum_le_sum_of_subset_of_nonneg hsub_bot fun e _ _ => hx₀.2.2.1 e
      linarith
    exact payineq_of_bottom_or_bad H hx₀ hmax hε happyTop case3Pair hS hu (Or.inl ⟨hF1, hbot_ge⟩)
  · -- `S_{j+1}` is a degree cut.
    have hSj1_deg : H.IsDegreeCut Sj1 := ⟨hSj1_cut, hpoly⟩
    have hu_ss : u ⊂ Sj := child_ssubset_ancCut H hu hcuts hne (by omega)
    have hj_ge' : 1 - epsOneOne ≤ ∑ e ∈ cut H.E u ∩ cut H.E Sj, x₀ e := by
      simpa [deltaGe, show j ≤ m by omega, Hierarchy.bundleWeight] using hj_ge
    have hHeavy : IsHeavyDescendant H epsOneOne Sj u := ⟨⟨huC, hSj_cut, hu_ss⟩, hj_ge'⟩
    obtain ⟨A, B, C, hdeg, hA_sub, hB_disj⟩ :=
      exists_degreePartition_of_isHeavyDescendant H hx₀ hSj_cut hHeavy hsmall2
    have hBal := hdeg.toBalanced hx₀ hSj_cut hε_le
    -- `δ^j ⊆ A ∪ C`, so `x(A ∩ δ^j) ≥ 3/4 - x(C) ≥ 3/4 - 2 ε_{1/1} - ε_η`.
    have hdj_sub_AC : deltaLevel H u S j ⊆ (A ∩ deltaLevel H u S j) ∪ C := by
      intro g hg
      have hgu : g ∈ cut H.E u := (mem_inter.mp hg).1
      have hgSj : g ∈ cut H.E Sj := (mem_sdiff.mp (mem_inter.mp hg).2).1
      rw [← hBal.union_eq, mem_union, mem_union] at hgSj
      rcases hgSj with (hgA | hgB) | hgC
      · exact mem_union_left C (mem_inter.mpr ⟨hgA, hg⟩)
      · exact absurd hgu (Finset.disjoint_left.mp hB_disj hgB)
      · exact mem_union_right _ hgC
    have hAd_ge : 3 / 4 - (2 * epsOneOne + ε_η) ≤ H.bundleWeight (A ∩ deltaLevel H u S j) := by
      have hC_le : H.bundleWeight C ≤ 2 * epsOneOne + ε_η := hBal.weight_C_le hSj_cut
      have h1 : H.bundleWeight (deltaLevel H u S j) ≤
          H.bundleWeight ((A ∩ deltaLevel H u S j) ∪ C) :=
        sum_le_sum_of_subset_of_nonneg hdj_sub_AC fun e _ _ => hx₀.2.2.1 e
      have h2 : H.bundleWeight ((A ∩ deltaLevel H u S j) ∪ C) ≤
          H.bundleWeight (A ∩ deltaLevel H u S j) + H.bundleWeight C :=
        bundleWeight_union_le hx₀ _ _
      linarith
    -- Partition `A ∩ δ^j` into bad edges, good-not-211 edges, and good-211 edges `D`.
    let B_bad := (A ∩ deltaLevel H u S j).filter fun g => ¬ IsGoodEdge H μ epsHalf g
    let G_not211 := (A ∩ deltaLevel H u S j).filter fun g =>
      IsGoodEdge H μ epsHalf g ∧ ¬ Is211GoodEdge H μ pConst A B C Sj g
    let D := (A ∩ deltaLevel H u S j).filter fun g =>
      IsGoodEdge H μ epsHalf g ∧ Is211GoodEdge H μ pConst A B C Sj g
    have hB_bad_sub : B_bad ⊆ cutUpBad H μ u := fun g hg => by
      rcases mem_filter.mp hg with ⟨hg1, hng⟩
      exact mem_filter.mpr ⟨hdj_sub_up (mem_inter.mp hg1).2, hng⟩
    have hG_not211_sub : G_not211 ⊆ (A ∩ H.cutAcross Sj).filter (fun g =>
        IsGoodEdge H μ epsHalf g ∧ ¬ Is211GoodEdge H μ pConst A B C Sj g) := fun g hg => by
      rcases mem_filter.mp hg with ⟨hg1, hcond⟩
      rcases mem_inter.mp hg1 with ⟨hgA, hgd⟩
      exact mem_filter.mpr ⟨mem_inter.mpr ⟨hgA, (mem_inter.mp hgd).2⟩, hcond⟩
    have hAd_sub : A ∩ deltaLevel H u S j ⊆ B_bad ∪ G_not211 ∪ D := by
      intro g hg
      by_cases hgood : IsGoodEdge H μ epsHalf g
      · by_cases h211 : Is211GoodEdge H μ pConst A B C Sj g
        · exact mem_union_right _ (mem_filter.mpr ⟨hg, hgood, h211⟩)
        · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hg, hgood, h211⟩))
      · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hg, hgood⟩))
    have hB_bad_le : H.bundleWeight B_bad ≤ H.bundleWeight (cutUpBad H μ u) :=
      sum_le_sum_of_subset_of_nonneg hB_bad_sub fun e _ _ => hx₀.2.2.1 e
    have hG_not211_le : H.bundleWeight G_not211 ≤ 1 / 2 + 4 * epsHalf :=
      (sum_le_sum_of_subset_of_nonneg hG_not211_sub fun e _ _ => hx₀.2.2.1 e).trans
        (hlem525 Sj1 hSj1_cut hSj1_deg Sj hSj_child A B C hdeg)
    have hD_mass : (24 / 100 : ℝ) ≤ H.bundleWeight D := by
      have h1 : H.bundleWeight (A ∩ deltaLevel H u S j) ≤
          H.bundleWeight (B_bad ∪ G_not211 ∪ D) :=
        sum_le_sum_of_subset_of_nonneg hAd_sub fun e _ _ => hx₀.2.2.1 e
      have h2 : H.bundleWeight (B_bad ∪ G_not211 ∪ D) ≤
          H.bundleWeight B_bad + H.bundleWeight G_not211 + H.bundleWeight D := by
        have ha := bundleWeight_union_le (H := H) hx₀ (B_bad ∪ G_not211) D
        have hb := bundleWeight_union_le (H := H) hx₀ B_bad G_not211
        linarith
      have hε_num : ε_η ≤ 1 / 6000000 := by rw [epsOneOne_eq] at hε; linarith
      have hnum : (24 / 100 : ℝ) ≤
          3 / 4 - (2 * epsOneOne + ε_η) - 6 / 1000 - (1 / 2 + 4 * epsHalf) := by
        rw [epsOneOne_eq, epsHalf_eq]; linarith
      linarith
    -- Every `g ∈ D` is a good top edge in `cutUpTop H μ u`, with `1 - h(g) ≥ 0.49` via Claim 7.4.
    have hD_sub : D ⊆ cutUpTop H μ u := fun g hg => by
      rcases mem_filter.mp hg with ⟨hg1, hgood, _⟩
      have hg_lvl : g ∈ deltaLevel H u S j := (mem_inter.mp hg1).2
      have ⟨hint, hpar, _⟩ := mem_topBundle_of_mem_deltaLevel H hcuts hne hjm hg_lvl
      have htop : H.IsTopEdge g := ⟨hint, hpar.symm ▸ hSj1_deg⟩
      exact mem_union_left _ (mem_filter.mpr ⟨hdj_sub_up hg_lvl, htop, hgood⟩)
    refine payineq_of_good_top_set H hx₀ hmax happyTop case3Pair u hD_sub
      (c := 49 / 100) (by norm_num) ?_ ?_
    · intro g hg
      rcases mem_inter.mp hg with ⟨hgD, hgGT⟩
      rcases mem_filter.mp hgD with ⟨hg1, _, hg211⟩
      have hg_lvl : g ∈ deltaLevel H u S j := (mem_inter.mp hg1).2
      obtain ⟨_, v', hv'C, hv'ne, hgv', hgoodB, havg⟩ :=
        goodTop_of_mem_deltaLevel H (paymentSetupOfTop H μ happyTop case3Pair)
          hcuts hne hjm hg_lvl hgGT
      have h211_bundle : Is211Good H μ pConst A B C Sj v' :=
        (is211GoodEdge_iff_of_mem_topBundle H μ pConst A B C hSj1_cut hSj_child hv'C hv'ne.symm
          hgv').mp hg211
      have hpos1 : 0 < prob μ (topRedEvent happyTop case3Pair Sj v') :=
        lt_of_lt_of_le pConst_pos (htop_prob Sj1 hSj1_cut hSj1_deg Sj hSj_child v' hv'C hv'ne.symm hgoodB)
      obtain ⟨Q₀, hPQ₀, hdep₀⟩ :=
        htop_tree Sj1 hSj1_cut hSj1_deg Sj hSj_child v' hv'C hv'ne.symm hgoodB
      obtain ⟨Q₁, hPQ₁, hdep₁⟩ := topRedEvent_split_of_tree hSj_child hv'C hv'ne.symm hPQ₀ hdep₀
      have h74 := claim_7_4 H hx₀ hmax happyTop case3Pair ⟨huC, hSj_cut, hu_ss.subset⟩
        hj_ge' hε_le hdeg hpos1
        (htop_211 Sj1 hSj1_cut hSj1_deg Sj hSj_child v' hv'C hv'ne.symm hgoodB A B C hdeg
          ⟨u, hHeavy⟩ h211_bundle)
        hPQ₁ hdep₁
      have hpos2 : 0 < prob μ (topRedEvent happyTop case3Pair v' Sj) :=
        lt_of_lt_of_le pConst_pos (htop_prob Sj1 hSj1_cut hSj1_deg v' hv'C Sj hSj_child hv'ne
          ((isGoodTopBundle_comm H μ epsHalf Sj v').mp hgoodB))
      have hle1 : prob (condRand μ ((paymentSetupOfTop H μ happyTop case3Pair).redTop v' Sj))
          (fun T => Odd (cut H.E u ∩ T).card) ≤ 1 := by
        rw [condRand_redTop_ofTop H μ happyTop case3Pair hpos2]
        exact prob_le_one_of_isProbMeasure (cond_isProbMeasure hmax.1.1 hpos2) _
      rw [havg]
      have hε_num : ε_η ≤ 1 / 6000000 := by rw [epsOneOne_eq] at hε; linarith
      rw [epsOneOne_eq] at h74
      linarith
    · rw [hF1, sub_self, add_zero]
      have htop_le : H.bundleWeight (cutUpTop H μ u) ≤ 1 + ε_η := by
        have hup_eq := bundleWeight_cutUp_eq_top_add_bot H μ u
        have hbot_nn : 0 ≤ H.bundleWeight (cutUpBot H u) := bundleWeight_nonneg H hx₀ _
        have hup_le : H.bundleWeight (H.cutUp u) ≤ 1 + ε_η := by
          have ⟨_, _, hpar⟩ := (H.mem_children_iff hS).mp hu
          unfold Hierarchy.bundleWeight Hierarchy.cutUp
          rw [hpar]
          exact cut_inter_cut_weight_le H hx₀ huC hS (H.child_ssubset hu)
        linarith
      have hε_num : ε_η ≤ 1 / 6000000 := by rw [epsOneOne_eq] at hε; linarith
      rw [epsOneOne_eq]
      nlinarith

/-- Shared helper for **Cases 1b and 2** of Lemma 7.3 (`payment.tex:394–415`):
given `a ≤ m` with `x(δ^{≥ a}) < 1 - ε_{1/1}`, `x(δ^{≥ a}) ≥ 1/4 - ε_{1/1}`, `F_u = 1`, and
`x(δ↑_β(u)) < 0.003`, taking `D = (δ^{≥ a} \ δ^{≥ ℓ + 1}) ∩ cutUpTop H μ u` closes (`payineq`)
via Claim 7.5 (`claim_7_5_of_treeEvent`) with `ε = ε_{1/1}` (retaining `max{2 ε_η, ε_{1/1}²}`;
see `corrections/paper.md`, "Lemma 7.3, the term `2ε_η` and the case `x(δ↑(u)) = 1 - ε_F`"). -/
theorem lemma_7_3_case1b_or_2 (H : Hierarchy x₀ u₀ v₀ ε_η) {μ : Finset (Sym2 V) → ℝ}
    (hx₀ : IsHeldKarpFeasible x₀) (hmax : IsMaxEntropyDist H.E x₀ μ)
    (hε : ε_η ≤ epsOneOne / 100)
    (happyTop : Finset V → Finset V → Finset (Sym2 V) → Prop)
    (case3Pair : Finset V → Option (Finset V × Finset V))
    (htop_prob : ∀ S' ∈ H.cuts, H.IsDegreeCut S' →
      ∀ u' ∈ H.children S', ∀ v' ∈ H.children S', u' ≠ v' →
        IsGoodTopBundle H μ epsHalf u' v' →
        pConst ≤ prob μ (topRedEvent happyTop case3Pair u' v'))
    (htop_tree : ∀ S' ∈ H.cuts, H.IsDegreeCut S' →
      ∀ u' ∈ H.children S', ∀ v' ∈ H.children S', u' ≠ v' →
        IsGoodTopBundle H μ epsHalf u' v' →
        ∃ Q, (∀ T, topRedEvent happyTop case3Pair u' v' T ↔
            IsTreeOn H.E u' T ∧ IsTreeOn H.E v' T ∧ Q T) ∧
          DependsOn (randEventOfPred Q) (H.E \ (edgesIn H.E u' ∪ edgesIn H.E v')))
    {S u : Finset V} {m a : ℕ} (hS : S ∈ H.cuts) (hu : u ∈ H.children S)
    (hroot : ancCut H S m = H.root)
    (hcuts : ∀ k ≤ m, ancCut H S k ∈ H.cuts) (hne : ∀ k < m, ancCut H S k ≠ H.root)
    (hF1 : matchingF H epsF epsB u = 1)
    (hbot_lt : H.bundleWeight (cutUpBot H u) < 3 / 1000)
    (ham : a ≤ m)
    (ha_lo : 1 / 4 - epsOneOne < H.bundleWeight (deltaGe H u S m a))
    (ha_hi : H.bundleWeight (deltaGe H u S m a) < 1 - epsOneOne) :
    ∑ g ∈ cutUpGoodTop H μ u,
        x₀ g * topEdgeOddAvg H μ (paymentSetupOfTop H μ happyTop case3Pair) u g ≤
      (1 - epsOneOne / 5) * matchingF H epsF epsB u * H.bundleWeight (cutUpTop H μ u) +
        (14 / 10000 : ℝ) * H.bundleWeight (cutUpBot H u) := by
  classical
  have hεη_nn : 0 ≤ ε_η := hierarchy_epsEta_nonneg H hx₀
  have hε_num : ε_η ≤ 1 / 6000000 := by rw [epsOneOne_eq] at hε; linarith
  have hεη2 : ε_η < 2 := by linarith
  have huC : u ∈ H.cuts := H.children_subset_cuts S hu
  -- Define `ℓ = max { i ≤ m : x(δ^{≥ i}) ≥ 2 ε_η + ε_{1/1} }`.
  let cand := (Finset.range (m + 1)).filter fun i =>
    2 * ε_η + epsOneOne ≤ H.bundleWeight (deltaGe H u S m i)
  have ha_mem : a ∈ cand := by
    refine mem_filter.mpr ⟨mem_range.mpr (by omega), ?_⟩
    have : 2 * ε_η + epsOneOne ≤ 1 / 4 - epsOneOne := by rw [epsOneOne_eq]; linarith
    linarith
  obtain ⟨ℓ, hℓ_mem, hℓ_max⟩ := cand.exists_max_image id ⟨a, ha_mem⟩
  rcases mem_filter.mp hℓ_mem with ⟨hℓ_rng, hℓ_ge⟩
  have hℓ_le : ℓ ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hℓ_rng)
  have ha_le_ℓ : a ≤ ℓ := hℓ_max a ha_mem
  have hℓ1_lt : H.bundleWeight (deltaGe H u S m (ℓ + 1)) < 2 * ε_η + epsOneOne := by
    by_cases hlt : ℓ + 1 ≤ m
    · by_contra hge
      push Not at hge
      have hmem : ℓ + 1 ∈ cand := mem_filter.mpr ⟨mem_range.mpr (by omega), hge⟩
      have hle := hℓ_max (ℓ + 1) hmem
      change ℓ + 1 ≤ ℓ at hle
      omega
    · have hempty : deltaGe H u S m (ℓ + 1) = ∅ := by simp [deltaGe, hlt]
      rw [hempty]
      change (0 : ℝ) < 2 * ε_η + epsOneOne
      linarith [epsOneOne_pos]
  -- Let `D = (δ^{≥ a} \ δ^{≥ ℓ + 1}) ∩ cutUpTop H μ u`.
  let D := (deltaGe H u S m a \ deltaGe H u S m (ℓ + 1)) ∩ cutUpTop H μ u
  have hD_sub : D ⊆ cutUpTop H μ u := inter_subset_right
  have hD_mass : (24 / 100 : ℝ) ≤ H.bundleWeight D := by
    have hsub_a : deltaGe H u S m a ⊆ D ∪ deltaGe H u S m (ℓ + 1) ∪ cutUpBot H u := by
      intro g hg
      by_cases hg1 : g ∈ deltaGe H u S m (ℓ + 1)
      · exact mem_union_left _ (mem_union_right _ hg1)
      · have hg_up : g ∈ H.cutUp u := by
          rw [← deltaGe_zero H (m := m) hS hu]
          exact deltaGe_antitone H hu hcuts hne (Nat.zero_le a) hg
        rw [cutUp_eq_cutUpTop_union_cutUpBot H μ u, mem_union] at hg_up
        rcases hg_up with hgT | hgB
        · exact mem_union_left _ (mem_union_left _ (mem_inter.mpr ⟨mem_sdiff.mpr ⟨hg, hg1⟩, hgT⟩))
        · exact mem_union_right _ hgB
    have h1 : H.bundleWeight (deltaGe H u S m a) ≤
        H.bundleWeight (D ∪ deltaGe H u S m (ℓ + 1) ∪ cutUpBot H u) :=
      sum_le_sum_of_subset_of_nonneg hsub_a fun e _ _ => hx₀.2.2.1 e
    have h2 : H.bundleWeight (D ∪ deltaGe H u S m (ℓ + 1) ∪ cutUpBot H u) ≤
        H.bundleWeight D + H.bundleWeight (deltaGe H u S m (ℓ + 1)) +
        H.bundleWeight (cutUpBot H u) := by
      have ha' := bundleWeight_union_le (H := H) hx₀ (D ∪ deltaGe H u S m (ℓ + 1)) (cutUpBot H u)
      have hb' := bundleWeight_union_le (H := H) hx₀ D (deltaGe H u S m (ℓ + 1))
      linarith
    have hnum : (24 / 100 : ℝ) ≤ 1 / 4 - epsOneOne - (2 * ε_η + epsOneOne) - 3 / 1000 := by
      rw [epsOneOne_eq]; linarith
    linarith
  -- Apply Claim 7.5 (`claim_7_5_of_treeEvent`) with `ε = epsOneOne` to every `g ∈ D ∩ cutUpGoodTop`.
  refine payineq_of_good_top_set H hx₀ hmax happyTop case3Pair u hD_sub
    (c := (98 / 100 : ℝ) * epsOneOne) (by rw [epsOneOne_eq]; norm_num) ?_ ?_
  · intro g hg
    rcases mem_inter.mp hg with ⟨hgD, hgGT⟩
    have hg_sd : g ∈ deltaGe H u S m a \ deltaGe H u S m (ℓ + 1) := (mem_inter.mp hgD).1
    rcases mem_sdiff.mp hg_sd with ⟨hg_in, hg_out⟩
    have hg_not_root : g ∉ deltaGe H u S m m := fun hg_r =>
      (mem_filter.mp (deltaGe_top_subset_cutUpBad H μ hS hu hroot hcuts hne hg_r)).2
        (mem_filter.mp hgGT).2.2
    obtain ⟨i, hai, hi_lt_ℓ1, hi_lt_m, hg_lvl⟩ :=
      exists_deltaLevel_of_mem_sdiff H hu hcuts hne hg_in hg_out hg_not_root
    have hi_le_ℓ : i ≤ ℓ := by omega
    obtain ⟨hSi1_deg, v', hv'C, hv'ne, hgv', hgoodB, havg⟩ :=
      goodTop_of_mem_deltaLevel H (paymentSetupOfTop H μ happyTop case3Pair)
        hcuts hne hi_lt_m hg_lvl hgGT
    set Si := ancCut H S i
    set Si1 := ancCut H S (i + 1)
    have hSi_cut : Si ∈ H.cuts := hcuts i (by omega)
    have hSi_child : Si ∈ H.children Si1 := ancCut_mem_children H hcuts hne hi_lt_m
    have hdesc : H.IsDescendant u Si :=
      ⟨huC, hSi_cut, (child_ssubset_ancCut H hu hcuts hne (by omega)).subset⟩
    -- Check `x(δ(u) ∩ δ(Si)) ∈ [epsOneOne, 1 - epsOneOne]`.
    have hSi_lo : epsOneOne ≤ ∑ e ∈ cut H.E u ∩ cut H.E Si, x₀ e := by
      have h1 : H.bundleWeight (deltaGe H u S m ℓ) ≤ H.bundleWeight (deltaGe H u S m i) :=
        sum_le_sum_of_subset_of_nonneg (deltaGe_antitone H hu hcuts hne hi_le_ℓ)
          fun e _ _ => hx₀.2.2.1 e
      have h2 : deltaGe H u S m i = cut H.E u ∩ cut H.E Si := by
        simp [deltaGe, show i ≤ m by omega, Si]
      rw [h2] at h1
      change H.bundleWeight (deltaGe H u S m ℓ) ≤ ∑ e ∈ cut H.E u ∩ cut H.E Si, x₀ e at h1
      linarith
    have hSi_hi : ∑ e ∈ cut H.E u ∩ cut H.E Si, x₀ e ≤ 1 - epsOneOne := by
      have h1 : H.bundleWeight (deltaGe H u S m i) ≤ H.bundleWeight (deltaGe H u S m a) :=
        sum_le_sum_of_subset_of_nonneg (deltaGe_antitone H hu hcuts hne hai)
          fun e _ _ => hx₀.2.2.1 e
      have h2 : deltaGe H u S m i = cut H.E u ∩ cut H.E Si := by
        simp [deltaGe, show i ≤ m by omega, Si]
      rw [h2] at h1
      change ∑ e ∈ cut H.E u ∩ cut H.E Si, x₀ e ≤ H.bundleWeight (deltaGe H u S m a) at h1
      linarith
    -- Bound BOTH `P[odd | ℛ_{(Si, v'), Si}]` and `P[odd | ℛ_{(Si, v'), v'}]` via Claim 7.5.
    have hpos1 : 0 < prob μ (topRedEvent happyTop case3Pair Si v') :=
      lt_of_lt_of_le pConst_pos (htop_prob Si1 hSi1_deg.1 hSi1_deg Si hSi_child v' hv'C hv'ne.symm hgoodB)
    have hpos2 : 0 < prob μ (topRedEvent happyTop case3Pair v' Si) :=
      lt_of_lt_of_le pConst_pos (htop_prob Si1 hSi1_deg.1 hSi1_deg v' hv'C Si hSi_child hv'ne
        ((isGoodTopBundle_comm H μ epsHalf Si v').mp hgoodB))
    obtain ⟨Q₀, hPQ₀, hdep₀⟩ :=
      htop_tree Si1 hSi1_deg.1 hSi1_deg Si hSi_child v' hv'C hv'ne.symm hgoodB
    obtain ⟨Q₁, hPQ₁, hdep₁⟩ := topRedEvent_split_of_tree hSi_child hv'C hv'ne.symm hPQ₀ hdep₀
    obtain ⟨Q₀', hPQ₀', hdep₀'⟩ :=
      htop_tree Si1 hSi1_deg.1 hSi1_deg v' hv'C Si hSi_child hv'ne
        ((isGoodTopBundle_comm H μ epsHalf Si v').mp hgoodB)
    obtain ⟨Q₂, hPQ₂, hdep₂⟩ := topRedEvent_split_swap_of_tree hSi_child hv'C hv'ne.symm hPQ₀' hdep₀'
    have hb1 : prob (condRand μ ((paymentSetupOfTop H μ happyTop case3Pair).redTop Si v'))
        (fun T => Odd (cut H.E u ∩ T).card) ≤ 1 - epsOneOne + max (2 * ε_η) (epsOneOne ^ 2) := by
      rw [condRand_redTop_ofTop H μ happyTop case3Pair hpos1]
      exact claim_7_5_of_treeEvent H hx₀ hmax hdesc hSi_lo hSi_hi hεη2 hPQ₁ hdep₁
    have hb2 : prob (condRand μ ((paymentSetupOfTop H μ happyTop case3Pair).redTop v' Si))
        (fun T => Odd (cut H.E u ∩ T).card) ≤ 1 - epsOneOne + max (2 * ε_η) (epsOneOne ^ 2) := by
      rw [condRand_redTop_ofTop H μ happyTop case3Pair hpos2]
      exact claim_7_5_of_treeEvent H hx₀ hmax hdesc hSi_lo hSi_hi hεη2 hPQ₂ hdep₂
    have hmax_le : max (2 * ε_η) (epsOneOne ^ 2) ≤ (2 / 100 : ℝ) * epsOneOne :=
      max_le (by linarith) (by rw [epsOneOne_eq]; norm_num)
    rw [havg]
    linarith
  · rw [hF1, sub_self, add_zero]
    have htop_le : H.bundleWeight (cutUpTop H μ u) ≤ 1 + ε_η := by
      have hup_eq := bundleWeight_cutUp_eq_top_add_bot H μ u
      have hbot_nn : 0 ≤ H.bundleWeight (cutUpBot H u) := bundleWeight_nonneg H hx₀ _
      have hup_le : H.bundleWeight (H.cutUp u) ≤ 1 + ε_η := by
        have ⟨_, _, hpar⟩ := (H.mem_children_iff hS).mp hu
        unfold Hierarchy.bundleWeight Hierarchy.cutUp
        rw [hpar]
        exact cut_inter_cut_weight_le H hx₀ huC hS (H.child_ssubset hu)
      linarith
    have h1 : (epsOneOne / 5) * H.bundleWeight (cutUpTop H μ u) ≤
        (epsOneOne / 5) * (1 + 1 / 6000000) := by
      have : 0 ≤ epsOneOne / 5 := by rw [epsOneOne_eq]; norm_num
      nlinarith
    have h2 : (epsOneOne / 5) * (1 + 1 / 6000000) ≤ (24 / 100 : ℝ) * ((98 / 100 : ℝ) * epsOneOne) := by
      rw [epsOneOne_eq]; norm_num
    have h3 : (24 / 100 : ℝ) * ((98 / 100 : ℝ) * epsOneOne) ≤
        H.bundleWeight D * ((98 / 100 : ℝ) * epsOneOne) := by
      have : 0 ≤ (98 / 100 : ℝ) * epsOneOne := by rw [epsOneOne_eq]; norm_num
      nlinarith
    linarith

/-- **Case 3 of Lemma 7.3** (`payment.tex:425–444`):
`ε_F ≤ x(δ↑(u)) ≤ 1 - ε_F` (where `F_u = 1 - ε_B`), using Claim 7.5 with `ε = ε_F` via
`claim_7_5_of_ancestorTreeEvent` (including both endpoints `ε_F` and `1 - ε_F`; see
`corrections/paper.md`, "Lemmas 7.2, 7.3 and 7.6, the case `x(δ↑(u)) = ε_F`" and "Lemma 7.3, the
term `2ε_η` and the case `x(δ↑(u)) = 1 - ε_F`"). -/
theorem lemma_7_3_case3 (H : Hierarchy x₀ u₀ v₀ ε_η) {μ : Finset (Sym2 V) → ℝ}
    (hx₀ : IsHeldKarpFeasible x₀) (hmax : IsMaxEntropyDist H.E x₀ μ)
    (hε : ε_η ≤ epsOneOne / 100)
    (happyTop : Finset V → Finset V → Finset (Sym2 V) → Prop)
    (case3Pair : Finset V → Option (Finset V × Finset V))
    (htop_prob : ∀ S' ∈ H.cuts, H.IsDegreeCut S' →
      ∀ u' ∈ H.children S', ∀ v' ∈ H.children S', u' ≠ v' →
        IsGoodTopBundle H μ epsHalf u' v' →
        pConst ≤ prob μ (topRedEvent happyTop case3Pair u' v'))
    (htop_tree : ∀ S' ∈ H.cuts, H.IsDegreeCut S' →
      ∀ u' ∈ H.children S', ∀ v' ∈ H.children S', u' ≠ v' →
        IsGoodTopBundle H μ epsHalf u' v' →
        ∃ Q, (∀ T, topRedEvent happyTop case3Pair u' v' T ↔
            IsTreeOn H.E u' T ∧ IsTreeOn H.E v' T ∧ Q T) ∧
          DependsOn (randEventOfPred Q) (H.E \ (edgesIn H.E u' ∪ edgesIn H.E v')))
    {S u : Finset V} {m : ℕ} (hS : S ∈ H.cuts) (hu : u ∈ H.children S)
    (hroot : ancCut H S m = H.root)
    (hcuts : ∀ k ≤ m, ancCut H S k ∈ H.cuts) (hne : ∀ k < m, ancCut H S k ≠ H.root)
    (hfrac : IsFractional epsF (H.bundleWeight (H.cutUp u))) :
    ∑ g ∈ cutUpGoodTop H μ u,
        x₀ g * topEdgeOddAvg H μ (paymentSetupOfTop H μ happyTop case3Pair) u g ≤
      (1 - epsOneOne / 5) * matchingF H epsF epsB u * H.bundleWeight (cutUpTop H μ u) +
        (14 / 10000 : ℝ) * H.bundleWeight (cutUpBot H u) := by
  classical
  -- Follow `payment.tex:430`: check `x(δ↑_β(u)) ≥ (4/5) x(δ↑(u))` first.
  by_cases hbot45 : (4 / 5 : ℝ) * H.bundleWeight (H.cutUp u) ≤ H.bundleWeight (cutUpBot H u)
  · exact payineq_of_bottom_or_bad H hx₀ hmax hε happyTop case3Pair hS hu (Or.inr (Or.inl hbot45))
  -- Otherwise take `D = cutUpTop H μ u` and bound `1 - h(g)` for every `g ∈ cutUpGoodTop H μ u`.
  have hεη_nn : 0 ≤ ε_η := hierarchy_epsEta_nonneg H hx₀
  have hε_num : ε_η ≤ 1 / 6000000 := by rw [epsOneOne_eq] at hε; linarith
  have hεη2 : ε_η < 2 := by linarith
  have huC : u ∈ H.cuts := H.children_subset_cuts S hu
  have hparu : H.parent u = S := ((H.mem_children_iff hS).mp hu).2.2
  have hdesc_S : H.IsDescendant u S := ⟨huC, hS, (H.child_ssubset hu).subset⟩
  have hS_lo : epsF ≤ ∑ e ∈ cut H.E u ∩ cut H.E S, x₀ e := by
    have := hfrac.1; unfold Hierarchy.bundleWeight Hierarchy.cutUp at this; rwa [hparu] at this
  have hS_hi : ∑ e ∈ cut H.E u ∩ cut H.E S, x₀ e ≤ 1 - epsF := by
    have := hfrac.2; unfold Hierarchy.bundleWeight Hierarchy.cutUp at this; rwa [hparu] at this
  refine payineq_of_good_top_set H hx₀ hmax happyTop case3Pair u (D := cutUpTop H μ u) subset_rfl
    (c := epsF - epsF ^ 2 - ε_η / 2) (by rw [epsF_eq]; linarith) ?_ ?_
  · intro g hg
    have hgGT : g ∈ cutUpGoodTop H μ u := (mem_inter.mp hg).2
    have hg_up : g ∈ H.cutUp u := (mem_filter.mp hgGT).1
    have hg_0 : g ∈ deltaGe H u S m 0 := by rwa [deltaGe_zero H hS hu]
    have hg_out : g ∉ deltaGe H u S m (m + 1) := by simp [deltaGe]
    have hg_not_root : g ∉ deltaGe H u S m m := fun hg_r =>
      (mem_filter.mp (deltaGe_top_subset_cutUpBad H μ hS hu hroot hcuts hne hg_r)).2
        (mem_filter.mp hgGT).2.2
    obtain ⟨i, _, _, hi_lt_m, hg_lvl⟩ :=
      exists_deltaLevel_of_mem_sdiff H hu hcuts hne hg_0 hg_out hg_not_root
    obtain ⟨hSi1_deg, v'', hv''C, hv''ne, _, hgoodB, havg⟩ :=
      goodTop_of_mem_deltaLevel H (paymentSetupOfTop H μ happyTop case3Pair)
        hcuts hne hi_lt_m hg_lvl hgGT
    set u'' := ancCut H S i
    set Si1 := ancCut H S (i + 1)
    have hu''_cut : u'' ∈ H.cuts := hcuts i (by omega)
    have hu''_child : u'' ∈ H.children Si1 := ancCut_mem_children H hcuts hne hi_lt_m
    have hS_sub_u'' : S ⊆ u'' := ancCut_subset_of_le H hcuts hne (Nat.zero_le i) (by omega)
    have hpos1 : 0 < prob μ (topRedEvent happyTop case3Pair u'' v'') :=
      lt_of_lt_of_le pConst_pos
        (htop_prob Si1 hSi1_deg.1 hSi1_deg u'' hu''_child v'' hv''C hv''ne.symm hgoodB)
    have hpos2 : 0 < prob μ (topRedEvent happyTop case3Pair v'' u'') :=
      lt_of_lt_of_le pConst_pos
        (htop_prob Si1 hSi1_deg.1 hSi1_deg v'' hv''C u'' hu''_child hv''ne
          ((isGoodTopBundle_comm H μ epsHalf u'' v'').mp hgoodB))
    obtain ⟨Q₀, hPQ₀, hdep₀⟩ :=
      htop_tree Si1 hSi1_deg.1 hSi1_deg u'' hu''_child v'' hv''C hv''ne.symm hgoodB
    obtain ⟨Q₁, hPQ₁, hdep₁⟩ := topRedEvent_split_of_tree hu''_child hv''C hv''ne.symm hPQ₀ hdep₀
    obtain ⟨Q₀', hPQ₀', hdep₀'⟩ :=
      htop_tree Si1 hSi1_deg.1 hSi1_deg v'' hv''C u'' hu''_child hv''ne
        ((isGoodTopBundle_comm H μ epsHalf u'' v'').mp hgoodB)
    obtain ⟨Q₂, hPQ₂, hdep₂⟩ :=
      topRedEvent_split_swap_of_tree hu''_child hv''C hv''ne.symm hPQ₀' hdep₀'
    have hb1 : prob (condRand μ ((paymentSetupOfTop H μ happyTop case3Pair).redTop u'' v''))
        (fun T => Odd (cut H.E u ∩ T).card) ≤
        1 - epsF + max (2 * ε_η) (epsF ^ 2) + ε_η / 2 := by
      rw [condRand_redTop_ofTop H μ happyTop case3Pair hpos1]
      exact claim_7_5_of_ancestorTreeEvent H hx₀ hmax hdesc_S hu''_cut hS_sub_u''
        hS_lo hS_hi hεη2 hpos1 hPQ₁ hdep₁
    have hb2 : prob (condRand μ ((paymentSetupOfTop H μ happyTop case3Pair).redTop v'' u''))
        (fun T => Odd (cut H.E u ∩ T).card) ≤
        1 - epsF + max (2 * ε_η) (epsF ^ 2) + ε_η / 2 := by
      rw [condRand_redTop_ofTop H μ happyTop case3Pair hpos2]
      exact claim_7_5_of_ancestorTreeEvent H hx₀ hmax hdesc_S hu''_cut hS_sub_u''
        hS_lo hS_hi hεη2 hpos2 hPQ₂ hdep₂
    have hmax_eq : max (2 * ε_η) (epsF ^ 2) = epsF ^ 2 :=
      max_eq_right (by rw [epsF_eq]; linarith)
    rw [havg]
    linarith
  · rw [matchingF_of_isFractional H hfrac]
    have htop_nn : 0 ≤ H.bundleWeight (cutUpTop H μ u) := bundleWeight_nonneg H hx₀ _
    have hnum : epsOneOne / 5 + (1 - (1 - epsB)) ≤ epsF - epsF ^ 2 - ε_η / 2 := by
      rw [epsOneOne_eq, epsB_eq, epsF_eq]; linarith
    nlinarith

end Lemma73Cases

/-! ### Main theorem: Lemma 7.3 (`lem:topedge`, `payment.tex:195–207`) -/

section MainLemma73

variable {V : Type} [Fintype V] [DecidableEq V]
variable {x₀ : Sym2 V → ℝ} {u₀ v₀ : V} {ε_η β : ℝ}

open Classical in
/-- **Lemma 7.3** (`lem:topedge`, Section 7.1, `payment.tex:195–207`):
Let `S ∈ ℋ` be a degree cut with an atom `u ∈ 𝒜(S)`. If `x(δ↑(u)) ≥ ε_F`, `ε_η ≤ ε_{1/1} / 100`,
and `β > 0`, then
`∑_{g ∈ δ↑(u), good top} (1/2) τ x_g (P[δ(u)_T odd | ℛ_{f, u'}] + P[δ(u)_T odd | ℛ_{f, v'}])`
`+ ∑_{g ∈ δ↑(u), bottom} β x_g P[δ(u)_T odd | ℛ_{p(g)}] ≤ τ (1 - ε_{1/1} / 5) x(δ↑(u)) F_u`.

Departure from the paper: we state `epsF ≤ H.bundleWeight (H.cutUp u)` (non-strict) rather than
strict `> ε_F`, include `x(δ↑(u)) = 1 - ε_F` in Case 3, retain `max{2 ε_η, ε_{1/1}²}` in Cases 1b
and 2, and treat root cut edges `δ(u) ∩ δ({u₀, v₀})` as bad. See `corrections/paper.md`,
"Lemmas 7.2, 7.3 and 7.6, the case `x(δ↑(u)) = ε_F`", "Lemma 7.3, edges at `u₀` and `v₀`", and
"Lemma 7.3, the term `2ε_η` and the case `x(δ↑(u)) = 1 - ε_F`". -/
theorem lemma_7_3_ofTop (H : Hierarchy x₀ u₀ v₀ ε_η) {μ : Finset (Sym2 V) → ℝ}
    (hx₀ : IsHeldKarpFeasible x₀) (hmax : IsMaxEntropyDist H.E x₀ μ)
    (hε : ε_η ≤ epsOneOne / 100) (hβ : 0 < β)
    (happyTop : Finset V → Finset V → Finset (Sym2 V) → Prop)
    (case3Pair : Finset V → Option (Finset V × Finset V))
    (htop_prob : ∀ S' ∈ H.cuts, H.IsDegreeCut S' →
      ∀ u' ∈ H.children S', ∀ v' ∈ H.children S', u' ≠ v' →
        IsGoodTopBundle H μ epsHalf u' v' →
        pConst ≤ prob μ (topRedEvent happyTop case3Pair u' v'))
    (htop_tree : ∀ S' ∈ H.cuts, H.IsDegreeCut S' →
      ∀ u' ∈ H.children S', ∀ v' ∈ H.children S', u' ≠ v' →
        IsGoodTopBundle H μ epsHalf u' v' →
        ∃ Q, (∀ T, topRedEvent happyTop case3Pair u' v' T ↔
            IsTreeOn H.E u' T ∧ IsTreeOn H.E v' T ∧ Q T) ∧
          DependsOn (randEventOfPred Q) (H.E \ (edgesIn H.E u' ∪ edgesIn H.E v')))
    (htop_211 : ∀ S' ∈ H.cuts, H.IsDegreeCut S' →
      ∀ u' ∈ H.children S', ∀ v' ∈ H.children S', u' ≠ v' →
        IsGoodTopBundle H μ epsHalf u' v' →
        ∀ A B C, IsDegreePartition H epsOneOne u' A B C →
          (∃ w, IsHeavyDescendant H epsOneOne u' w) →
          Is211Good H μ pConst A B C u' v' →
          ∀ T, happyTop u' v' T → Is211Happy H A B C u' v' T)
    (hlem525 : ∀ S' ∈ H.cuts, H.IsDegreeCut S' →
      ∀ w ∈ H.children S', ∀ A B C, IsDegreePartition H epsOneOne w A B C →
        ∑ e ∈ (A ∩ H.cutAcross w).filter (fun e =>
            IsGoodEdge H μ epsHalf e ∧ ¬ Is211GoodEdge H μ pConst A B C w e), x₀ e ≤
          1 / 2 + 4 * epsHalf)
    {S u : Finset V} (hS : H.IsDegreeCut S) (hu : u ∈ H.children S)
    (hge : epsF ≤ H.bundleWeight (H.cutUp u)) :
    ∑ g ∈ H.cutUp u, topEdgeCondTerm H μ β (paymentSetupOfTop H μ happyTop case3Pair) u g ≤
      tau β * (1 - epsOneOne / 5) * H.bundleWeight (H.cutUp u) * matchingF H epsF epsB u := by
  classical
  refine topEdgeCondTerm_le_of_payineq H hx₀ hmax hε hβ happyTop case3Pair hS.1 hu ?_
  -- Check `x(δ↑_bad(u)) ≥ 0.006` first, ensuring `x(δ^{≥ m}) < 0.006`.
  by_cases hbad : (6 / 1000 : ℝ) ≤ H.bundleWeight (cutUpBad H μ u)
  · exact payineq_of_bottom_or_bad H hx₀ hmax hε happyTop case3Pair hS.1 hu (Or.inr (Or.inr hbad))
  push Not at hbad
  obtain ⟨m, hroot, hcuts, hne⟩ := exists_ancChain H hS.1
  -- Case split on `x(δ↑(u))`:
  -- Case 1: `≥ 1 - ε_{1/1}`, Case 2: `(1 - ε_F, 1 - ε_{1/1})`, Case 3: `[ε_F, 1 - ε_F]`.
  by_cases hc1 : 1 - epsOneOne ≤ H.bundleWeight (H.cutUp u)
  · -- Case 1: `1 - ε_{1/1} ≤ x(δ↑(u))`, so `F_u = 1`.
    have hF1 : matchingF H epsF epsB u = 1 := by
      refine matchingF_of_not_isFractional H fun hf => ?_
      have : 1 - epsF < 1 - epsOneOne := by rw [epsF_eq, epsOneOne_eq]; norm_num
      linarith [hf.2]
    let candJ := (Finset.range (m + 1)).filter fun i =>
      1 - epsOneOne ≤ H.bundleWeight (deltaGe H u S m i)
    have h0_mem : 0 ∈ candJ := by
      refine mem_filter.mpr ⟨mem_range.mpr (Nat.zero_lt_succ m), ?_⟩
      rwa [deltaGe_zero H hS.1 hu]
    obtain ⟨j, hj_mem, hj_max⟩ := candJ.exists_max_image id ⟨0, h0_mem⟩
    rcases mem_filter.mp hj_mem with ⟨hj_rng, hj_ge⟩
    have hj_le : j ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hj_rng)
    -- Since `x(δ^{≥ m}) ≤ x(cutUpBad u) < 0.006 < 1 - ε_{1/1}`, we have `j < m`.
    have hj_lt_m : j < m := by
      by_contra hge_m
      have heq : j = m := by omega
      rw [heq] at hj_ge
      have hsub := deltaGe_top_subset_cutUpBad H μ hS.1 hu hroot hcuts hne
      have hle := sum_le_sum_of_subset_of_nonneg hsub fun e _ _ => hx₀.2.2.1 e
      change H.bundleWeight (deltaGe H u S m m) ≤ H.bundleWeight (cutUpBad H μ u) at hle
      have : (6 / 1000 : ℝ) < 1 - epsOneOne := by rw [epsOneOne_eq]; norm_num
      linarith
    by_cases hc1a : (3 / 4 : ℝ) ≤ H.bundleWeight (deltaLevel H u S j)
    · -- Case 1a: `x(δ^j) ≥ 3 / 4`.
      exact lemma_7_3_case1a H hx₀ hmax hε happyTop case3Pair htop_prob htop_tree htop_211
        hlem525 hS.1 hu hcuts hne hF1 hbad hj_lt_m hj_ge hc1a
    · -- Case 1b: `x(δ^j) < 3 / 4`.
      push Not at hc1a
      by_cases hbot3 : (3 / 1000 : ℝ) ≤ H.bundleWeight (cutUpBot H u)
      · exact payineq_of_bottom_or_bad H hx₀ hmax hε happyTop case3Pair hS.1 hu
          (Or.inl ⟨hF1, hbot3⟩)
      push Not at hbot3
      have hj1_hi : H.bundleWeight (deltaGe H u S m (j + 1)) < 1 - epsOneOne := by
        by_contra hge1
        push Not at hge1
        have hmem : j + 1 ∈ candJ := mem_filter.mpr ⟨mem_range.mpr (by omega), hge1⟩
        have hle := hj_max (j + 1) hmem
        change j + 1 ≤ j at hle
        omega
      have hj1_lo : 1 / 4 - epsOneOne < H.bundleWeight (deltaGe H u S m (j + 1)) := by
        have hsplit : deltaGe H u S m j = deltaLevel H u S j ∪ deltaGe H u S m (j + 1) := by
          rw [deltaLevel_eq_sdiff H hj_lt_m, sdiff_union_of_subset (deltaGe_succ_subset H hu hcuts hne)]
        have hdisj : Disjoint (deltaLevel H u S j) (deltaGe H u S m (j + 1)) := by
          rw [deltaLevel_eq_sdiff H hj_lt_m]; exact disjoint_sdiff_self_left
        have hsum : H.bundleWeight (deltaGe H u S m j) =
            H.bundleWeight (deltaLevel H u S j) + H.bundleWeight (deltaGe H u S m (j + 1)) := by
          unfold Hierarchy.bundleWeight; rw [hsplit, sum_union hdisj]
        linarith
      exact lemma_7_3_case1b_or_2 H hx₀ hmax hε happyTop case3Pair htop_prob htop_tree
        hS.1 hu hroot hcuts hne hF1 hbot3 (by omega) hj1_lo hj1_hi
  · push Not at hc1
    by_cases hc2 : 1 - epsF < H.bundleWeight (H.cutUp u)
    · -- Case 2: `1 - ε_F < x(δ↑(u)) < 1 - ε_{1/1}`, so `F_u = 1`.
      have hF1 : matchingF H epsF epsB u = 1 :=
        matchingF_of_not_isFractional H fun hf => by linarith [hf.2]
      by_cases hbot3 : (3 / 1000 : ℝ) ≤ H.bundleWeight (cutUpBot H u)
      · exact payineq_of_bottom_or_bad H hx₀ hmax hε happyTop case3Pair hS.1 hu
          (Or.inl ⟨hF1, hbot3⟩)
      push Not at hbot3
      have h0_lo : 1 / 4 - epsOneOne < H.bundleWeight (deltaGe H u S m 0) := by
        rw [deltaGe_zero H hS.1 hu]
        have : 1 / 4 - epsOneOne < 1 - epsF := by rw [epsOneOne_eq, epsF_eq]; norm_num
        linarith
      have h0_hi : H.bundleWeight (deltaGe H u S m 0) < 1 - epsOneOne := by
        rwa [deltaGe_zero H hS.1 hu]
      exact lemma_7_3_case1b_or_2 H hx₀ hmax hε happyTop case3Pair htop_prob htop_tree
        hS.1 hu hroot hcuts hne hF1 hbot3 (Nat.zero_le m) h0_lo h0_hi
    · -- Case 3: `ε_F ≤ x(δ↑(u)) ≤ 1 - ε_F`.
      push Not at hc2
      exact lemma_7_3_case3 H hx₀ hmax hε happyTop case3Pair htop_prob htop_tree
        hS.1 hu hroot hcuts hne ⟨hge, hc2⟩

open Classical in
/-- **Lemma 7.3** (`lem:topedge`, Section 7.1, `payment.tex:195–207`) instantiated for the concrete
Section 7 payment setup `paymentSetup H μ` (`MetricTSP/Payment/Concrete.lean`):
for any degree cut `S ∈ ℋ`, atom `u ∈ 𝒜(S)` with `x(δ↑(u)) ≥ ε_F`, `ε_η ≤ 10⁻¹⁰`, and `β > 0`,
`∑_{g ∈ δ↑(u)} topEdgeCondTerm H μ β (paymentSetup H μ) u g ≤ τ (1 - ε_{1/1} / 5) x(δ↑(u)) F_u`.

All concrete top-event hypotheses (`htop_prob`, `htop_tree`, `htop_211`) are discharged from
`MetricTSP/Payment/Valid.lean` and `TopEdgeAux.lean`; the only remaining hypothesis is Lemma 5.25
(`hlem525`).

Departure from the paper: we state `epsF ≤ H.bundleWeight (H.cutUp u)` (non-strict) rather than
strict `> ε_F` (see `corrections/paper.md`, "Lemmas 7.2, 7.3 and 7.6, the case
`x(δ↑(u)) = ε_F`", and "Lemma 7.3, edges at `u₀` and `v₀`"). -/
theorem lemma_7_3 (H : Hierarchy x₀ u₀ v₀ ε_η) {μ : Finset (Sym2 V) → ℝ}
    (hx₀ : IsHeldKarpFeasible x₀) (hmax : IsMaxEntropyDist H.E x₀ μ)
    (hε : ε_η ≤ 1 / 10 ^ 10) (hβ : 0 < β)
    (hlem525 : ∀ S' ∈ H.cuts, H.IsDegreeCut S' →
      ∀ w ∈ H.children S', ∀ A B C, IsDegreePartition H epsOneOne w A B C →
        ∑ e ∈ (A ∩ H.cutAcross w).filter (fun e =>
            IsGoodEdge H μ epsHalf e ∧ ¬ Is211GoodEdge H μ pConst A B C w e), x₀ e ≤
          1 / 2 + 4 * epsHalf)
    {S u : Finset V} (hS : H.IsDegreeCut S) (hu : u ∈ H.children S)
    (hge : epsF ≤ H.bundleWeight (H.cutUp u)) :
    ∑ g ∈ H.cutUp u, topEdgeCondTerm H μ β (paymentSetup H μ) u g ≤
      tau β * (1 - epsOneOne / 5) * H.bundleWeight (H.cutUp u) * matchingF H epsF epsB u := by
  have hε100 : ε_η ≤ epsOneOne / 100 := by
    rw [epsOneOne_eq]; linarith
  have hε11 : ε_η ≤ epsOneOne := by
    rw [epsOneOne_eq]; linarith
  exact lemma_7_3_ofTop H hx₀ hmax hε100 hβ (topHappy H μ) (case3Pair H μ)
    (fun S' hS' hS'd u' hu' v' hv' huv' hgood =>
      prob_topRedEvent_paymentSetup_ge H hx₀ hmax hε hS' hS'd hu' hv' huv' hgood)
    (fun S' hS' hS'd u' hu' v' hv' huv' hgood =>
      topRedEvent_paymentSetup_tree_split H hx₀ hε11 hS' hS'd hu' hv' huv' hgood)
    (fun _ _ _ u' hu' _ _ _ hgood _ _ _ hP hheavy h211 _ htop =>
      topHappy_paymentSetup_imp_is211Happy H hx₀ hε100 hu' hgood hP hheavy h211 htop)
    hlem525 hS hu hge

end MainLemma73

end MetricTSP

end -- public section
