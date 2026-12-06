module

public import MetricTSP.Payment.TopSmall

import MetricTSP.Payment.Basic
import MetricTSP.Payment.Valid
import MetricTSP.Payment.NonVacuity
import MetricTSP.Cuts.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Lemma 7.2 (`cor:topIncrease`, Top Edge Increase, Section 7.1)

This file proves **Lemma 7.2** (`cor:topIncrease`, `payment.tex:187–192, 209–243`), the main
result of Section 7.1, which establishes the top-edge bound of Theorem 7.1 (`thm:expI`):

* `lemma_7_2` (`cor:topIncrease`): for any degree cut `S ∈ ℋ`, distinct children `u, v ∈ 𝒜(S)`
  forming a good top edge bundle `e = (u, v)`, `ε_η ≤ ε_{1/2}²`, and `β > 0`,
  `E[I_{e, u} + I_{e, v}] ≤ (1 - ε_{1/1} / 6) * p * τ * x_e`.

Departure from the paper: the printed statement of Lemma 7.2 assumes
`ε_η ≤ ε_{1/1} / 100 ≈ 1.67 · 10⁻⁷`, which is too weak for Lemma 7.6 (`payment.tex:576` requires
`ε_η ≤ 7.16 · 10⁻⁸`) and for Lemma 6.2/6.4 (`ε_η ≤ ε_{1/2}² = 4 · 10⁻⁸`). Strengthening the
hypothesis to `ε_η ≤ epsHalf ^ 2` repairs Lemma 7.2 and Lemma 7.6, and holds with ten orders of
magnitude of slack for the global constants (`ε_η ≤ 10⁻¹⁰`, `epsEta_le_epsHalf_sq`). See
`corrections/paper.md`, "Lemmas 7.2 and 7.6, the bound on `ε_η`".

Theorem 5.14 (`thm:badedges`, `MetricTSP/GoodEdges/Lemma517.lean`) and the concrete Section 7
setup (`paymentSetup H μ`, `MetricTSP/Payment/Concrete.lean` and `MetricTSP/Payment/Valid.lean`)
are discharged directly. The concrete theorem `lemma_7_2` is stated directly for
`paymentSetup H μ` (under `ε_η ≤ 10⁻¹⁰`, matching `Theorem_7_1_Statement`), with only Lemma 5.25
(`hlem525`) remaining as an explicit hypothesis; the more general `lemma_7_2_ofTop` also retains
the sharper `ε_η ≤ ε_{1/2}²` bound for any `(happyTop, case3Pair)`. Meanwhile,
`exists_lemma_7_2_paymentSetup_fin4` and `exists_lemma_7_2_hypotheses_fin4` verify that all
hypotheses can hold simultaneously.
-/

public section

namespace MetricTSP

open Finset

section Lemma72

variable {V : Type} [Fintype V] [DecidableEq V]
variable {x₀ : Sym2 V → ℝ} {u₀ v₀ : V} {ε_η β : ℝ}

open Classical in
/-- **Lemma 7.2** (`cor:topIncrease`, "Top Edge Increase", Section 7.1, `payment.tex:187–192`):
Let `S ∈ ℋ` be a degree cut and `e = (u, v)` a good top edge bundle with `p(e) = S`.
Under `ε_η ≤ ε_{1/2}²` and `β > 0` (with the global constants of `eq:constants` and
`eq:matching-params`),
`E[I_{(u,v), u} + I_{(u,v), v}] ≤ (1 - ε_{1/1} / 6) * p * τ * x_{(u,v)}`.

Departure from the paper: the hypothesis `ε_η ≤ ε_{1/1} / 100` in `payment.tex:190` is
strengthened to `ε_η ≤ epsHalf ^ 2` to match Lemma 7.6 (`payment.tex:574–576`) and Lemma 6.2/6.4,
and the proof splits on `x(δ↑(u)) < ε_F` versus `≥ ε_F` (matching Lemma 7.3 and Lemma 7.6 at
`x(δ↑(u)) = ε_F`). See `corrections/paper.md`, "Lemmas 7.2 and 7.6, the bound on `ε_η`" and
"Lemmas 7.2, 7.3 and 7.6, the case `x(δ↑(u)) = ε_F`". -/
theorem lemma_7_2_ofTop (H : Hierarchy x₀ u₀ v₀ ε_η) {μ : Finset (Sym2 V) → ℝ}
    (hx₀ : IsHeldKarpFeasible x₀) (hmax : IsMaxEntropyDist H.E x₀ μ)
    (hε : ε_η ≤ epsHalf ^ 2) (hβ : 0 < β)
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
    {S u v : Finset V} (hS : H.IsDegreeCut S)
    (hu : u ∈ H.children S) (hv : v ∈ H.children S) (huv : u ≠ v)
    (_hgood : IsGoodTopBundle H μ epsHalf u v) :
    expect μ (increaseTopBundle H μ β (paymentSetupOfTop H μ happyTop case3Pair) u v) ≤
      (1 - epsOneOne / 6) * pConst * tau β * H.bundleWeight (H.topBundle u v) := by
  by_cases hlt_u : H.bundleWeight (H.cutUp u) < epsF
  · exact lemma_7_6_ofTop H hx₀ hmax hε hβ happyTop case3Pair htop_prob htop_tree htop_211 hlem525
      hS hu hv huv hlt_u
  · push Not at hlt_u
    by_cases hlt_v : H.bundleWeight (H.cutUp v) < epsF
    · have hcomm_I : expect μ (increaseTopBundle H μ β (paymentSetupOfTop H μ happyTop case3Pair) u v) =
          expect μ (increaseTopBundle H μ β (paymentSetupOfTop H μ happyTop case3Pair) v u) := by
        unfold expect
        exact sum_congr rfl fun T _ => by rw [increaseTopBundle_comm]
      have hcomm_x : H.bundleWeight (H.topBundle u v) = H.bundleWeight (H.topBundle v u) := by
        simp [Hierarchy.topBundle, edgesBetween_comm]
      rw [hcomm_I, hcomm_x]
      exact lemma_7_6_ofTop H hx₀ hmax hε hβ happyTop case3Pair htop_prob htop_tree htop_211 hlem525
        hS hv hu huv.symm hlt_v
    · -- Main case (`payment.tex:228–242`): both `x(δ↑(u)) ≥ ε_F` and `x(δ↑(v)) ≥ ε_F`.
      push Not at hlt_v
      set setup := paymentSetupOfTop H μ happyTop case3Pair
      have hsplit : expect μ (increaseTopBundle H μ β setup u v) =
          expect μ (increaseTopEnd H μ β setup u v) +
            expect μ (increaseTopEnd H μ β setup v u) := by
        unfold expect increaseTopBundle
        rw [← sum_add_distrib]
        exact sum_congr rfl fun T _ => by ring
      rw [hsplit]
      have hIu := expect_increaseTopEnd_le_of_ge_epsF H hx₀ hmax hε hβ happyTop case3Pair
        htop_prob htop_tree htop_211 hlem525 (u := v) hS hu hlt_u
      have hIv := expect_increaseTopEnd_le_of_ge_epsF H hx₀ hmax hε hβ happyTop case3Pair
        htop_prob htop_tree htop_211 hlem525 (u := u) hS hv hlt_v
      have h26 := canonicalMatchAmt_eq_26_of_epsHalf_sq H hx₀ hmax hε hS hu hv huv
      unfold alphaMatch at h26
      have hεη_nn : 0 ≤ ε_η := hierarchy_epsEta_nonneg H hx₀
      have hε_num : ε_η ≤ 1 / 25000000 := by
        have : epsHalf ^ 2 = 1 / 25000000 := by rw [epsHalf_eq]; norm_num
        linarith
      have hpt_pos : 0 < pConst * tau β := mul_pos pConst_pos (tau_pos hβ)
      have h1m5_nn : 0 ≤ 1 - epsOneOne / 5 := by rw [epsOneOne_eq]; norm_num
      have hxe_nn : 0 ≤ H.bundleWeight (H.topBundle u v) := bundleWeight_nonneg H hx₀ _
      have h26' : matchingF H epsF epsB u * canonicalMatchAmt H μ u v +
          matchingF H epsF epsB v * canonicalMatchAmt H μ v u ≤
          H.bundleWeight (H.topBundle u v) * (1 + 2 * ε_η) := by linarith only [h26]
      have hmul := mul_le_mul_of_nonneg_left h26' (mul_nonneg hpt_pos.le h1m5_nn)
      have hnum : (1 - epsOneOne / 5) * (1 + 2 * ε_η) ≤ 1 - epsOneOne / 6 := by
        rw [epsOneOne_eq]; nlinarith only [hεη_nn, hε_num]
      have hfin := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hnum hpt_pos.le) hxe_nn
      linarith only [hIu, hIv, hmul, hfin]

open Classical in
/-- **Lemma 7.2** (`cor:topIncrease`, "Top Edge Increase", Section 7.1, `payment.tex:187–192`)
instantiated for the concrete Section 7 payment setup `paymentSetup H μ`
(`MetricTSP/Payment/Concrete.lean`):
for any degree cut `S ∈ ℋ`, distinct children `u, v ∈ 𝒜(S)` forming a good top edge bundle
`e = (u, v)`, `ε_η ≤ 10⁻¹⁰` (matching `Theorem_7_1_Statement`), and `β > 0`,
`E[I_{(u,v), u} + I_{(u,v), v}] ≤ (1 - ε_{1/1} / 6) * p * τ * x_{(u,v)}`.

All concrete top-event hypotheses (`htop_prob`, `htop_tree`, `htop_211`) and Theorem 5.14 are
discharged directly; the only remaining hypothesis is Lemma 5.25 (`hlem525`).

Departure from the paper: the printed hypothesis `ε_η ≤ ε_{1/1} / 100` in `payment.tex:190` is
too weak for Lemma 7.6 (`payment.tex:574–576`); `lemma_7_2_ofTop` proves the sharp bound
`ε_η ≤ ε_{1/2}²`, and `lemma_7_2` instantiates it at the global constant `ε_η ≤ 10⁻¹⁰` of
`payment.tex:90` (`Theorem_7_1_Statement`). The proof also splits on `< ε_F` versus `≥ ε_F` at the
boundary `x(δ↑(u)) = ε_F`. See `corrections/paper.md`, "Lemmas 7.2 and 7.6, the bound on `ε_η`"
and "Lemmas 7.2, 7.3 and 7.6, the case `x(δ↑(u)) = ε_F`". -/
theorem lemma_7_2 (H : Hierarchy x₀ u₀ v₀ ε_η) {μ : Finset (Sym2 V) → ℝ}
    (hx₀ : IsHeldKarpFeasible x₀) (hmax : IsMaxEntropyDist H.E x₀ μ)
    (hε : ε_η ≤ 1 / 10 ^ 10) (hβ : 0 < β)
    (hlem525 : ∀ S' ∈ H.cuts, H.IsDegreeCut S' →
      ∀ w ∈ H.children S', ∀ A B C, IsDegreePartition H epsOneOne w A B C →
        ∑ e ∈ (A ∩ H.cutAcross w).filter (fun e =>
            IsGoodEdge H μ epsHalf e ∧ ¬ Is211GoodEdge H μ pConst A B C w e), x₀ e ≤
          1 / 2 + 4 * epsHalf)
    {S u v : Finset V} (hS : H.IsDegreeCut S)
    (hu : u ∈ H.children S) (hv : v ∈ H.children S) (huv : u ≠ v)
    (hgood : IsGoodTopBundle H μ epsHalf u v) :
    expect μ (increaseTopBundle H μ β (paymentSetup H μ) u v) ≤
      (1 - epsOneOne / 6) * pConst * tau β * H.bundleWeight (H.topBundle u v) := by
  have hε100 : ε_η ≤ epsOneOne / 100 := by
    rw [epsOneOne_eq]; linarith
  have hε11 : ε_η ≤ epsOneOne := by
    rw [epsOneOne_eq]; linarith
  exact lemma_7_2_ofTop H hx₀ hmax (epsEta_le_epsHalf_sq hε) hβ (topHappy H μ) (case3Pair H μ)
    (fun S' hS' hS'd u' hu' v' hv' huv' hgood' =>
      prob_topRedEvent_paymentSetup_ge H hx₀ hmax hε hS' hS'd hu' hv' huv' hgood')
    (fun S' hS' hS'd u' hu' v' hv' huv' hgood' =>
      topRedEvent_paymentSetup_tree_split H hx₀ hε11 hS' hS'd hu' hv' huv' hgood')
    (fun _ _ _ u' hu' _ _ _ hgood' _ _ _ hP hheavy h211 _ htop =>
      topHappy_paymentSetup_imp_is211Happy H hx₀ hε100 hu' hgood' hP hheavy h211 htop)
    hlem525 hS hu hv huv hgood

end Lemma72

/-! ### Non-vacuity witness for the Section 7.1 hypotheses -/

section NonVacuity

open Classical in
/-- Non-vacuity witness: on the 4-cycle hierarchy on `Fin 4` (`exists_paymentSetupOfTop_fin4`),
all hypotheses of `lemma_7_2`, `lemma_7_3`, and `lemma_7_6` hold simultaneously. -/
theorem exists_lemma_7_2_hypotheses_fin4 :
    ∃ (x₀ : Sym2 (Fin 4) → ℝ) (u₀ v₀ : Fin 4) (ε_η : ℝ)
      (H : Hierarchy x₀ u₀ v₀ ε_η) (μ : Finset (Sym2 (Fin 4)) → ℝ)
      (happyTop : Finset (Fin 4) → Finset (Fin 4) → Finset (Sym2 (Fin 4)) → Prop)
      (case3Pair : Finset (Fin 4) → Option (Finset (Fin 4) × Finset (Fin 4))),
      IsHeldKarpFeasible x₀ ∧ u₀ ≠ v₀ ∧ x₀ s(u₀, v₀) = 1 ∧
      ε_η ≤ epsHalf ^ 2 ∧ IsMaxEntropyDist H.E x₀ μ ∧
      (∀ S' ∈ H.cuts, H.IsDegreeCut S' →
        ∀ u' ∈ H.children S', ∀ v' ∈ H.children S', u' ≠ v' →
          IsGoodTopBundle H μ epsHalf u' v' →
          pConst ≤ prob μ (topRedEvent happyTop case3Pair u' v')) ∧
      (∀ S' ∈ H.cuts, H.IsDegreeCut S' →
        ∀ u' ∈ H.children S', ∀ v' ∈ H.children S', u' ≠ v' →
          IsGoodTopBundle H μ epsHalf u' v' →
          ∃ Q, (∀ T, topRedEvent happyTop case3Pair u' v' T ↔
              IsTreeOn H.E u' T ∧ IsTreeOn H.E v' T ∧ Q T) ∧
            DependsOn (randEventOfPred Q) (H.E \ (edgesIn H.E u' ∪ edgesIn H.E v'))) ∧
      (∀ S' ∈ H.cuts, H.IsDegreeCut S' →
        ∀ u' ∈ H.children S', ∀ v' ∈ H.children S', u' ≠ v' →
          IsGoodTopBundle H μ epsHalf u' v' →
          ∀ A B C, IsDegreePartition H epsOneOne u' A B C →
            (∃ w, IsHeavyDescendant H epsOneOne u' w) →
            Is211Good H μ pConst A B C u' v' →
            ∀ T, happyTop u' v' T → Is211Happy H A B C u' v' T) ∧
      (∀ S' ∈ H.cuts, H.IsDegreeCut S' →
        ∀ w ∈ H.children S', ∀ A B C, IsDegreePartition H epsOneOne w A B C →
          ∑ e ∈ (A ∩ H.cutAcross w).filter (fun e =>
              IsGoodEdge H μ epsHalf e ∧ ¬ Is211GoodEdge H μ pConst A B C w e), x₀ e ≤
            1 / 2 + 4 * epsHalf) := by
  obtain ⟨x₀, H, μ, happyTop, case3Pair, hx₀, hx1, hmax, _, _, _⟩ :=
    exists_paymentSetupOfTop_fin4
  have hne : (0 : Fin 4) ≠ 3 := by decide
  have hno_deg : ∀ S' ∈ H.cuts, H.IsDegreeCut S' → ∀ c ∈ H.children S', False := by
    intro S' hS' hdeg c hc
    have hcard : 2 ≤ S'.card := by
      have h1 : 1 ≤ c.card := card_pos.mpr (H.nonempty c (H.children_subset_cuts S' hc))
      have hlt := card_lt_card (H.child_ssubset hc)
      omega
    have h3 : 3 ≤ (H.children S').card := H.three_le_card_children_of_isDegreeCut hdeg hcard
    have hroot_card : H.root.card = 2 := by
      unfold Hierarchy.root
      rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, card_pair hne]
    have hS'_le : S'.card ≤ 2 := (card_le_card (H.subset_root hS')).trans_eq hroot_card
    have hchild_le : (H.children S').card ≤ S'.card := by
      have hbi := H.biUnion_children_eq hS' hcard
      calc (H.children S').card
          ≤ ∑ d ∈ H.children S', d.card := by
            have h1 : (H.children S').card = ∑ _d ∈ H.children S', 1 := by simp
            rw [h1]
            exact sum_le_sum fun d hd => card_pos.mpr (H.nonempty d (H.children_subset_cuts S' hd))
        _ = ((H.children S').biUnion id).card :=
            (card_biUnion (H.children_pairwiseDisjoint S')).symm
        _ = S'.card := by rw [hbi]
    omega
  refine ⟨x₀, 0, 3, 0, H, μ, happyTop, case3Pair,
    hx₀, hne, hx1, by unfold epsHalf; norm_num, hmax,
    fun S' hS' hdeg u' hu' => (hno_deg S' hS' hdeg u' hu').elim,
    fun S' hS' hdeg u' hu' => (hno_deg S' hS' hdeg u' hu').elim,
    fun S' hS' hdeg u' hu' => (hno_deg S' hS' hdeg u' hu').elim,
    fun S' hS' hdeg w hw => (hno_deg S' hS' hdeg w hw).elim⟩

open Classical in
/-- Non-vacuity witness for the concrete `paymentSetup H μ` theorems (`lemma_7_2`, `lemma_7_3`,
`lemma_7_6`) on the 4-cycle hierarchy on `Fin 4`. -/
theorem exists_lemma_7_2_paymentSetup_fin4 :
    ∃ (x₀ : Sym2 (Fin 4) → ℝ) (H : Hierarchy x₀ 0 3 0) (μ : Finset (Sym2 (Fin 4)) → ℝ),
      IsHeldKarpFeasible x₀ ∧ x₀ s(0, 3) = 1 ∧ (0 : ℝ) ≤ 1 / 10 ^ 10 ∧
      IsMaxEntropyDist H.E x₀ μ ∧
      IsValidPaymentSetup H μ (paymentSetup H μ) ∧
      (∀ S' ∈ H.cuts, H.IsDegreeCut S' →
        ∀ w ∈ H.children S', ∀ A B C, IsDegreePartition H epsOneOne w A B C →
          ∑ e ∈ (A ∩ H.cutAcross w).filter (fun e =>
              IsGoodEdge H μ epsHalf e ∧ ¬ Is211GoodEdge H μ pConst A B C w e), x₀ e ≤
            1 / 2 + 4 * epsHalf) := by
  obtain ⟨x₀, H, μ, hx₀, hx1, hmax, _, hvalid, _⟩ := exists_paymentSetup_fin4
  refine ⟨x₀, H, μ, hx₀, hx1, by norm_num, hmax, hvalid, ?_⟩
  intro S' hS' hdeg w hw
  have hcard : 2 ≤ S'.card := by
    have h1 : 1 ≤ w.card := card_pos.mpr (H.nonempty w (H.children_subset_cuts S' hw))
    have hlt := card_lt_card (H.child_ssubset hw)
    omega
  have h3 : 3 ≤ (H.children S').card := H.three_le_card_children_of_isDegreeCut hdeg hcard
  have hroot_card : H.root.card = 2 := by
    unfold Hierarchy.root
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, card_pair (by decide)]
  have hS'_le : S'.card ≤ 2 := (card_le_card (H.subset_root hS')).trans_eq hroot_card
  have hchild_le : (H.children S').card ≤ S'.card := by
    have hbi := H.biUnion_children_eq hS' hcard
    calc (H.children S').card
        ≤ ∑ d ∈ H.children S', d.card := by
          have h1 : (H.children S').card = ∑ _d ∈ H.children S', 1 := by simp
          rw [h1]
          exact sum_le_sum fun d hd => card_pos.mpr (H.nonempty d (H.children_subset_cuts S' hd))
      _ = ((H.children S').biUnion id).card :=
          (card_biUnion (H.children_pairwiseDisjoint S')).symm
      _ = S'.card := by rw [hbi]
  omega

end NonVacuity

end MetricTSP

end -- public section
