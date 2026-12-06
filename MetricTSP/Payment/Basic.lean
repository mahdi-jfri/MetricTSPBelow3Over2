module

public import MetricTSP.Payment.Defs

import MetricTSP.Hierarchy.Basic
import MetricTSP.Cuts.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Basic properties of the Section 7 payment definitions

This file proves the structural, nonnegativity, subadditivity, and component-construction lemmas
about the definitions in `MetricTSP/Payment/Defs.lean`:

* Hierarchy helpers: `hierarchy_epsEta_nonneg`, `hierarchy_x₀_pos_of_mem_E`,
  `hierarchy_childContaining_eq`, `hierarchy_topCuts_eq_of_mem_topBundle`,
  `hierarchy_cutAcross_eq_biUnion`, `hierarchy_topBundle_pairwiseDisjoint`.
* Rewrite and bound lemmas for `reduction`, `increaseBotOn`, `increaseBot`, `increaseTopEnd`,
  `increaseTopBundle`, and `slack` (including `increaseBotOn_union_le`,
  `increaseBot_le_up_add_across`, `reduction_le_beta_mul_x`, and `neg_reduction_le_slack`).
* Component builder lemmas for `topRedEvent` and `paymentSetupOfComponents`:
  `redTop_case3_eq_ofComponents`, `condRand_redBot_ofComponents`,
  `condRand_redTop_ofComponents`, and `isValidPaymentSetup_ofComponents`.
-/

public section

namespace MetricTSP

open Finset

/-! ### Basic hierarchy helpers for `topCuts`, `x₀`, and `ε_η` -/

section HierarchyHelpers

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {x₀ : Sym2 V → ℝ} {u₀ v₀ : V} {ε_η : ℝ}

theorem isTwoTwoHappy_comm (H : Hierarchy x₀ u₀ v₀ ε_η) (u v : Finset V) (T : Finset (Sym2 V)) :
    IsTwoTwoHappy H u v T ↔ IsTwoTwoHappy H v u T := by
  unfold IsTwoTwoHappy
  tauto

theorem hierarchy_epsEta_nonneg (H : Hierarchy x₀ u₀ v₀ ε_η) (hx₀ : IsHeldKarpFeasible x₀) :
    0 ≤ ε_η := by
  have h1 : 2 ≤ ∑ e ∈ cut H.E H.root, x₀ e := H.two_le_cut_of_isHeldKarpFeasible hx₀ H.root_mem
  have h2 : ∑ e ∈ cut H.E H.root, x₀ e ≤ 2 + ε_η := H.nearMinCut H.root H.root_mem
  linarith

theorem hierarchy_x₀_pos_of_mem_E (H : Hierarchy x₀ u₀ v₀ ε_η) (hx₀ : IsHeldKarpFeasible x₀)
    {e : Sym2 V} (he : e ∈ H.E) : 0 < x₀ e := by
  have hnn : 0 ≤ x₀ e := hx₀.2.2.1 e
  have hne : x₀ e ≠ 0 := (mem_filter.mp (mem_sdiff.mp he).1).2
  exact lt_of_le_of_ne hnn (Ne.symm hne)

theorem hierarchy_childContaining_eq (H : Hierarchy x₀ u₀ v₀ ε_η) {S u : Finset V} {w : V}
    (hu : u ∈ H.children S) (hw : w ∈ u) : H.childContaining S w = u := by
  have hne : ((H.children S).filter fun u' => w ∈ u').Nonempty :=
    ⟨u, mem_filter.mpr ⟨hu, hw⟩⟩
  unfold Hierarchy.childContaining
  simp only [hne, ↓reduceDIte]
  have hspec := mem_filter.mp hne.choose_spec
  by_contra hEq
  exact Finset.disjoint_left.mp (H.children_pairwiseDisjoint S hspec.1 hu hEq) hspec.2 hw

theorem hierarchy_topCuts_eq_of_mem_topBundle (H : Hierarchy x₀ u₀ v₀ ε_η) {S u v : Finset V}
    (hS : S ∈ H.cuts) (hu : u ∈ H.children S) (hv : v ∈ H.children S) (huv : u ≠ v)
    {e : Sym2 V} (he : e ∈ H.topBundle u v) : H.topCuts e = s(u, v) := by
  have ⟨_, hpar⟩ := H.edgeParent_eq_of_mem_topBundle hS hu hv huv he
  unfold Hierarchy.topCuts
  rw [hpar]
  induction e using Sym2.ind with
  | _ a b =>
    change s(H.childContaining S a, H.childContaining S b) = s(u, v)
    rcases mem_edgesBetween.mp he with ⟨_, ⟨ha, hb⟩ | ⟨hb, ha⟩⟩
    · rw [hierarchy_childContaining_eq H hu ha, hierarchy_childContaining_eq H hv hb]
    · rw [hierarchy_childContaining_eq H hv ha, hierarchy_childContaining_eq H hu hb, Sym2.eq_swap]

/-- For a non-root cut `u ∈ ℋ` with parent `P = H.parent u`, `δ→(u)` is the disjoint union of the
top edge bundles `H.topBundle u v` over `v ∈ H.children P \ {u}`. -/
theorem hierarchy_cutAcross_eq_biUnion (H : Hierarchy x₀ u₀ v₀ ε_η) {u : Finset V}
    (hu : u ∈ H.cuts) (hne : u ≠ H.root) :
    H.cutAcross u = (H.children (H.parent u) \ {u}).biUnion (fun v => H.topBundle u v) := by
  have hpC : H.parent u ∈ H.cuts := H.parent_mem hu hne
  have hu_child : u ∈ H.children (H.parent u) := (H.mem_children_iff hpC).mpr ⟨hu, hne, rfl⟩
  have hcard : 2 ≤ (H.parent u).card := by
    have h1 : 1 ≤ u.card := card_pos.mpr (H.nonempty u hu)
    have hlt := card_lt_card (H.ssubset_parent hu hne)
    omega
  have hsdiff : H.parent u \ u = (H.children (H.parent u) \ {u}).biUnion id := by
    ext x
    simp only [mem_sdiff, mem_biUnion, mem_singleton, id_eq]
    constructor
    · rintro ⟨hxP, hxu⟩
      rw [← H.biUnion_children_eq hpC hcard] at hxP
      rcases mem_biUnion.mp hxP with ⟨v, hv, hxv⟩
      exact ⟨v, ⟨hv, fun hEq => hxu (hEq ▸ hxv)⟩, hxv⟩
    · rintro ⟨v, ⟨hv, hvu⟩, hxv⟩
      exact ⟨(H.child_ssubset hv).subset hxv,
        fun hxu => Finset.disjoint_left.mp (H.children_pairwiseDisjoint _ hv hu_child hvu) hxv hxu⟩
  rw [H.cutAcross_eq_edgesBetween hu hne, hsdiff, edgesBetween_biUnion_right]
  rfl

/-- Top edge bundles `H.topBundle u v` for distinct `v ∈ H.children P \ {u}` are pairwise
disjoint. -/
theorem hierarchy_topBundle_pairwiseDisjoint (H : Hierarchy x₀ u₀ v₀ ε_η) {P u : Finset V}
    (hu : u ∈ H.children P) :
    ((H.children P \ {u} : Finset (Finset V)) : Set (Finset V)).PairwiseDisjoint
      (fun v => H.topBundle u v) := by
  intro v₁ hv₁ v₂ hv₂ hne
  rcases mem_sdiff.mp hv₁ with ⟨hv₁C, _⟩
  rcases mem_sdiff.mp hv₂ with ⟨hv₂C, hv₂u⟩
  have huv₂ : u ≠ v₂ := fun h => hv₂u (mem_singleton.mpr h.symm)
  exact disjoint_edgesBetween_right
    (H.children_pairwiseDisjoint P hv₁C hv₂C hne)
    (H.children_pairwiseDisjoint P hu hv₂C huv₂)

end HierarchyHelpers

/-! ### Basic rewrite and sign lemmas for `reduction`, `increaseBot`, `increaseTop*`, and `slack` -/

section BasicLemmas

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {x₀ : Sym2 V → ℝ} {u₀ v₀ : V} {ε_η : ℝ}

theorem reduction_of_isBottomEdge (H : Hierarchy x₀ u₀ v₀ ε_η) (μ : Finset (Sym2 V) → ℝ)
    (β : ℝ) (setup : PaymentSetup V) (T : Finset (Sym2 V)) {e : Sym2 V} (hb : H.IsBottomEdge e) :
    reduction H μ β setup T e = β * x₀ e * setup.redBot (H.edgeParent e) T := by
  classical
  unfold reduction
  simp only [hb, ↓reduceIte]

theorem reduction_of_mem_topBundle_good (H : Hierarchy x₀ u₀ v₀ ε_η) (μ : Finset (Sym2 V) → ℝ)
    (β : ℝ) (setup : PaymentSetup V) (T : Finset (Sym2 V))
    {S u v : Finset V} (hS : H.IsDegreeCut S)
    (hu : u ∈ H.children S) (hv : v ∈ H.children S) (huv : u ≠ v)
    (hgood : IsGoodTopBundle H μ epsHalf u v) {e : Sym2 V} (he : e ∈ H.topBundle u v) :
    reduction H μ β setup T e =
      (1 / 2) * tau β * x₀ e * (setup.redTop u v T + setup.redTop v u T) := by
  classical
  have ⟨hint, hpar⟩ := H.edgeParent_eq_of_mem_topBundle hS.1 hu hv huv he
  have htop : H.IsTopEdge e := ⟨hint, hpar.symm ▸ hS⟩
  have hnb : ¬ H.IsBottomEdge e := fun hb => hS.2 (hpar ▸ hb.2)
  have hge : IsGoodEdge H μ epsHalf e :=
    (isGoodEdge_iff_of_mem_topBundle H μ epsHalf hS hu hv huv he).mpr hgood
  have htc : H.topCuts e = s(u, v) := hierarchy_topCuts_eq_of_mem_topBundle H hS.1 hu hv huv he
  unfold reduction
  simp only [hnb, ↓reduceIte, htop, hge, and_self, htc, Sym2.lift_mk]

theorem reduction_of_not_isGoodEdge (H : Hierarchy x₀ u₀ v₀ ε_η) (μ : Finset (Sym2 V) → ℝ)
    (β : ℝ) (setup : PaymentSetup V) (T : Finset (Sym2 V)) {e : Sym2 V}
    (hng : ¬ IsGoodEdge H μ epsHalf e) :
    reduction H μ β setup T e = 0 := by
  classical
  have hnb : ¬ H.IsBottomEdge e := fun hb => hng (Or.inl hb)
  have hntg : ¬ (H.IsTopEdge e ∧ IsGoodEdge H μ epsHalf e) := fun h => hng h.2
  unfold reduction
  simp only [hnb, ↓reduceIte, hntg]

theorem reduction_nonneg (H : Hierarchy x₀ u₀ v₀ ε_η) (μ : Finset (Sym2 V) → ℝ)
    {β : ℝ} (hx₀ : IsHeldKarpFeasible x₀) (hβ : 0 ≤ β) {setup : PaymentSetup V}
    (hvalid : IsValidPaymentSetup H μ setup) (T : Finset (Sym2 V)) (e : Sym2 V) :
    0 ≤ reduction H μ β setup T e := by
  classical
  by_cases hb : H.IsBottomEdge e
  · rw [reduction_of_isBottomEdge H μ β setup T hb]
    exact mul_nonneg (mul_nonneg hβ (hx₀.2.2.1 e)) (hvalid.redBot_isRandEvent _ hb.2 T).1
  · by_cases htg : H.IsTopEdge e ∧ IsGoodEdge H μ epsHalf e
    · rcases htg.2 with hb' | ⟨_, u, hu, v, hv, huv, he, hgood⟩
      · exact absurd hb' hb
      · rw [reduction_of_mem_topBundle_good H μ β setup T htg.1.2 hu hv huv hgood he]
        have h1 := (hvalid.redTop_isRandEvent _ htg.1.2.1 htg.1.2 u hu v hv huv hgood T).1
        have h2 := (hvalid.redTop_isRandEvent _ htg.1.2.1 htg.1.2 v hv u hu huv.symm
          ((isGoodTopBundle_comm H μ epsHalf u v).mp hgood) T).1
        exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (tau_nonneg hβ)) (hx₀.2.2.1 e))
          (add_nonneg h1 h2)
    · have hng : ¬ IsGoodEdge H μ epsHalf e := by
        intro hg
        rcases hg with hb' | ⟨ht, u, hu, v, hv, huv, he, hgood⟩
        · exact hb hb'
        · exact htg ⟨ht, Or.inr ⟨ht, u, hu, v, hv, huv, he, hgood⟩⟩
      rw [reduction_of_not_isGoodEdge H μ β setup T hng]

theorem reduction_le_beta_mul_x (H : Hierarchy x₀ u₀ v₀ ε_η) (μ : Finset (Sym2 V) → ℝ)
    {β : ℝ} (hx₀ : IsHeldKarpFeasible x₀) (hβ : 0 ≤ β) {setup : PaymentSetup V}
    (hvalid : IsValidPaymentSetup H μ setup) (T : Finset (Sym2 V)) (e : Sym2 V) :
    reduction H μ β setup T e ≤ x₀ e * β := by
  classical
  have hx : 0 ≤ x₀ e := hx₀.2.2.1 e
  by_cases hb : H.IsBottomEdge e
  · rw [reduction_of_isBottomEdge H μ β setup T hb]
    have hle := (hvalid.redBot_isRandEvent _ hb.2 T).2
    calc
      β * x₀ e * setup.redBot (H.edgeParent e) T ≤ β * x₀ e * 1 :=
        mul_le_mul_of_nonneg_left hle (mul_nonneg hβ hx)
      _ = x₀ e * β := by ring
  · by_cases htg : H.IsTopEdge e ∧ IsGoodEdge H μ epsHalf e
    · rcases htg.2 with hb' | ⟨_, u, hu, v, hv, huv, he, hgood⟩
      · exact absurd hb' hb
      · rw [reduction_of_mem_topBundle_good H μ β setup T htg.1.2 hu hv huv hgood he]
        have h1 := (hvalid.redTop_isRandEvent _ htg.1.2.1 htg.1.2 u hu v hv huv hgood T).2
        have h2 := (hvalid.redTop_isRandEvent _ htg.1.2.1 htg.1.2 v hv u hu huv.symm
          ((isGoodTopBundle_comm H μ epsHalf u v).mp hgood) T).2
        have htau : tau β ≤ β := tau_le_beta hβ
        have htau_nn : 0 ≤ tau β := tau_nonneg hβ
        have hcoeff : 0 ≤ (1 / 2 : ℝ) * tau β * x₀ e :=
          mul_nonneg (mul_nonneg (by norm_num) htau_nn) hx
        calc
          (1 / 2 : ℝ) * tau β * x₀ e * (setup.redTop u v T + setup.redTop v u T)
              ≤ (1 / 2 : ℝ) * tau β * x₀ e * (1 + 1) :=
                mul_le_mul_of_nonneg_left (by linarith) hcoeff
          _ = x₀ e * tau β := by ring
          _ ≤ x₀ e * β := mul_le_mul_of_nonneg_left htau hx
    · have hng : ¬ IsGoodEdge H μ epsHalf e := by
        intro hg
        rcases hg with hb' | ⟨ht, u, hu, v, hv, huv, he, hgood⟩
        · exact hb hb'
        · exact htg ⟨ht, Or.inr ⟨ht, u, hu, v, hv, huv, he, hgood⟩⟩
      rw [reduction_of_not_isGoodEdge H μ β setup T hng]
      exact mul_nonneg hx hβ

theorem reductionSum_nonneg (H : Hierarchy x₀ u₀ v₀ ε_η) (μ : Finset (Sym2 V) → ℝ)
    {β : ℝ} (hx₀ : IsHeldKarpFeasible x₀) (hβ : 0 ≤ β) {setup : PaymentSetup V}
    (hvalid : IsValidPaymentSetup H μ setup) (T : Finset (Sym2 V)) (D : Finset (Sym2 V)) :
    0 ≤ reductionSum H μ β setup T D :=
  sum_nonneg fun e _ => reduction_nonneg H μ hx₀ hβ hvalid T e

theorem increaseBotOn_cut_eq (H : Hierarchy x₀ u₀ v₀ ε_η) (μ : Finset (Sym2 V) → ℝ)
    (β : ℝ) (setup : PaymentSetup V) {S : Finset V} (hS : S ∈ H.polygonCuts)
    (T : Finset (Sym2 V)) :
    increaseBotOn H μ β setup S (cut H.E S) T = increaseBot H μ β setup S T := by
  unfold increaseBotOn increaseBot
  rw [inter_eq_left.mpr (H.polyA_subset_cut hS),
      inter_eq_left.mpr (H.polyB_subset_cut hS),
      inter_eq_left.mpr (H.polyC_subset_cut S)]

theorem increaseBotOn_nonneg (H : Hierarchy x₀ u₀ v₀ ε_η) (μ : Finset (Sym2 V) → ℝ)
    {β : ℝ} (hx₀ : IsHeldKarpFeasible x₀) (hβ : 0 ≤ β) {setup : PaymentSetup V}
    (hvalid : IsValidPaymentSetup H μ setup) (S : Finset V) (D T : Finset (Sym2 V)) :
    0 ≤ increaseBotOn H μ β setup S D T := by
  classical
  unfold increaseBotOn
  have hε : 0 ≤ ε_η := hierarchy_epsEta_nonneg H hx₀
  have hA : 0 ≤ if ¬ H.IsLeftHappy S T then reductionSum H μ β setup T (H.polyA S ∩ D) else 0 := by
    by_cases h : H.IsLeftHappy S T
    · simp [h]
    · simp only [h, not_false_eq_true, ↓reduceIte]
      exact reductionSum_nonneg H μ hx₀ hβ hvalid T _
  have hC : 0 ≤ if ¬ H.IsHappy S T then reductionSum H μ β setup T (H.polyC S ∩ D) else 0 := by
    by_cases h : H.IsHappy S T
    · simp [h]
    · simp only [h, not_false_eq_true, ↓reduceIte]
      exact reductionSum_nonneg H μ hx₀ hβ hvalid T _
  exact mul_nonneg (by linarith) (add_nonneg (le_max_of_le_left hA) hC)

theorem increaseBot_nonneg (H : Hierarchy x₀ u₀ v₀ ε_η) (μ : Finset (Sym2 V) → ℝ)
    {β : ℝ} (hx₀ : IsHeldKarpFeasible x₀) (hβ : 0 ≤ β) {setup : PaymentSetup V}
    (hvalid : IsValidPaymentSetup H μ setup) (S : Finset V) (T : Finset (Sym2 V)) :
    0 ≤ increaseBot H μ β setup S T := by
  classical
  unfold increaseBot
  have hε : 0 ≤ ε_η := hierarchy_epsEta_nonneg H hx₀
  have hA : 0 ≤ if ¬ H.IsLeftHappy S T then reductionSum H μ β setup T (H.polyA S) else 0 := by
    by_cases h : H.IsLeftHappy S T
    · simp [h]
    · simp only [h, not_false_eq_true, ↓reduceIte]
      exact reductionSum_nonneg H μ hx₀ hβ hvalid T _
  have hC : 0 ≤ if ¬ H.IsHappy S T then reductionSum H μ β setup T (H.polyC S) else 0 := by
    by_cases h : H.IsHappy S T
    · simp [h]
    · simp only [h, not_false_eq_true, ↓reduceIte]
      exact reductionSum_nonneg H μ hx₀ hβ hvalid T _
  exact mul_nonneg (by linarith) (add_nonneg (le_max_of_le_left hA) hC)

/-- Subadditivity of `I_S(D)` on disjoint edge sets `D₁, D₂` (`payment.tex:624`). -/
theorem increaseBotOn_union_le (H : Hierarchy x₀ u₀ v₀ ε_η) (μ : Finset (Sym2 V) → ℝ)
    (β : ℝ) (setup : PaymentSetup V) (hx₀ : IsHeldKarpFeasible x₀) (S : Finset V)
    {D₁ D₂ : Finset (Sym2 V)} (hdisj : Disjoint D₁ D₂) (T : Finset (Sym2 V)) :
    increaseBotOn H μ β setup S (D₁ ∪ D₂) T ≤
      increaseBotOn H μ β setup S D₁ T + increaseBotOn H μ β setup S D₂ T := by
  classical
  have hε : 0 ≤ 1 + ε_η := by linarith [hierarchy_epsEta_nonneg H hx₀]
  have hsum : ∀ X : Finset (Sym2 V),
      reductionSum H μ β setup T (X ∩ (D₁ ∪ D₂)) =
        reductionSum H μ β setup T (X ∩ D₁) + reductionSum H μ β setup T (X ∩ D₂) := by
    intro X
    unfold reductionSum
    rw [inter_union_distrib_left, sum_union (hdisj.mono inter_subset_right inter_subset_right)]
  unfold increaseBotOn
  rw [hsum (H.polyA S), hsum (H.polyB S), hsum (H.polyC S), ← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ hε
  have hmax : ∀ a₁ a₂ b₁ b₂ : ℝ, max (a₁ + a₂) (b₁ + b₂) ≤ max a₁ b₁ + max a₂ b₂ := by
    intro a₁ a₂ b₁ b₂
    exact max_le (add_le_add (le_max_left a₁ b₁) (le_max_left a₂ b₂))
      (add_le_add (le_max_right a₁ b₁) (le_max_right a₂ b₂))
  have hite : ∀ (P : Prop) [Decidable P] (x y : ℝ),
      (if P then x + y else 0) = (if P then x else 0) + (if P then y else 0) := by
    intro P _ x y; split_ifs <;> ring
  rw [hite (¬ H.IsLeftHappy S T), hite (¬ H.IsRightHappy S T), hite (¬ H.IsHappy S T)]
  linarith [hmax
    (if ¬ H.IsLeftHappy S T then reductionSum H μ β setup T (H.polyA S ∩ D₁) else 0)
    (if ¬ H.IsLeftHappy S T then reductionSum H μ β setup T (H.polyA S ∩ D₂) else 0)
    (if ¬ H.IsRightHappy S T then reductionSum H μ β setup T (H.polyB S ∩ D₁) else 0)
    (if ¬ H.IsRightHappy S T then reductionSum H μ β setup T (H.polyB S ∩ D₂) else 0)]

/-- `I_S ≤ I_S↑ + I_S→` for every polygon cut `S ∈ ℋ` (`payment.tex:624–625`). -/
theorem increaseBot_le_up_add_across (H : Hierarchy x₀ u₀ v₀ ε_η) (μ : Finset (Sym2 V) → ℝ)
    (β : ℝ) (setup : PaymentSetup V) (hx₀ : IsHeldKarpFeasible x₀)
    {S : Finset V} (hS : S ∈ H.polygonCuts) (T : Finset (Sym2 V)) :
    increaseBot H μ β setup S T ≤
      increaseBotUp H μ β setup S T + increaseBotAcross H μ β setup S T := by
  rw [← increaseBotOn_cut_eq H μ β setup hS T, H.cut_eq_cutUp_union_cutAcross S]
  exact increaseBotOn_union_le H μ β setup hx₀ S (H.disjoint_cutUp_cutAcross S) T

theorem increaseTopEnd_eq (H : Hierarchy x₀ u₀ v₀ ε_η) (μ : Finset (Sym2 V) → ℝ)
    (β : ℝ) (setup : PaymentSetup V) (u v : Finset V) (T : Finset (Sym2 V)) :
    increaseTopEnd H μ β setup u v T =
      if Odd (cut H.E u ∩ T).card then
        reductionSum H μ β setup T (H.cutUp u) * (setup.matchAmt u v / matchDenom H setup u)
      else 0 := by
  classical
  unfold increaseTopEnd
  by_cases hodd : Odd (cut H.E u ∩ T).card
  · by_cases hd : matchDenom H setup u = 0
    · simp [hodd, hd]
    · simp [hodd, hd]
  · simp [hodd]

theorem matchDenom_nonneg (H : Hierarchy x₀ u₀ v₀ ε_η) (μ : Finset (Sym2 V) → ℝ)
    {setup : PaymentSetup V} (hvalid : IsValidPaymentSetup H μ setup)
    {S u : Finset V} (hS : H.IsDegreeCut S) (hu : u ∈ H.children S) :
    0 ≤ matchDenom H setup u := by
  have ⟨_, _, hpar⟩ := (H.mem_children_iff hS.1).mp hu
  unfold matchDenom
  rw [hpar]
  refine sum_nonneg fun w hw => ?_
  rcases mem_sdiff.mp hw with ⟨hwC, hwu⟩
  have huw : u ≠ w := fun h => hwu (mem_singleton.mpr h.symm)
  exact hvalid.matchAmt_nonneg S hS.1 hS u hu w hwC huw

theorem increaseTopEnd_nonneg (H : Hierarchy x₀ u₀ v₀ ε_η) (μ : Finset (Sym2 V) → ℝ)
    {β : ℝ} (hx₀ : IsHeldKarpFeasible x₀) (hβ : 0 ≤ β) {setup : PaymentSetup V}
    (hvalid : IsValidPaymentSetup H μ setup)
    {S u v : Finset V} (hS : H.IsDegreeCut S)
    (hu : u ∈ H.children S) (hv : v ∈ H.children S) (huv : u ≠ v) (T : Finset (Sym2 V)) :
    0 ≤ increaseTopEnd H μ β setup u v T := by
  classical
  rw [increaseTopEnd_eq]
  split_ifs
  · exact mul_nonneg (reductionSum_nonneg H μ hx₀ hβ hvalid T _)
      (div_nonneg (hvalid.matchAmt_nonneg S hS.1 hS u hu v hv huv)
        (matchDenom_nonneg H μ hvalid hS hu))
  · exact le_rfl

theorem increaseTopBundle_nonneg (H : Hierarchy x₀ u₀ v₀ ε_η) (μ : Finset (Sym2 V) → ℝ)
    {β : ℝ} (hx₀ : IsHeldKarpFeasible x₀) (hβ : 0 ≤ β) {setup : PaymentSetup V}
    (hvalid : IsValidPaymentSetup H μ setup)
    {S u v : Finset V} (hS : H.IsDegreeCut S)
    (hu : u ∈ H.children S) (hv : v ∈ H.children S) (huv : u ≠ v) (T : Finset (Sym2 V)) :
    0 ≤ increaseTopBundle H μ β setup u v T :=
  add_nonneg
    (increaseTopEnd_nonneg H μ hx₀ hβ hvalid hS hu hv huv T)
    (increaseTopEnd_nonneg H μ hx₀ hβ hvalid hS hv hu huv.symm T)

theorem slack_of_isBottomEdge (H : Hierarchy x₀ u₀ v₀ ε_η) (μ : Finset (Sym2 V) → ℝ)
    (β : ℝ) (setup : PaymentSetup V) (T : Finset (Sym2 V)) {e : Sym2 V} (hb : H.IsBottomEdge e) :
    slack H μ β setup T e =
      -reduction H μ β setup T e + increaseBot H μ β setup (H.edgeParent e) T * x₀ e := by
  classical
  unfold slack
  simp only [hb, ↓reduceIte]

theorem slack_of_mem_topBundle_good (H : Hierarchy x₀ u₀ v₀ ε_η) (μ : Finset (Sym2 V) → ℝ)
    (β : ℝ) (setup : PaymentSetup V) (T : Finset (Sym2 V))
    {S u v : Finset V} (hS : H.IsDegreeCut S)
    (hu : u ∈ H.children S) (hv : v ∈ H.children S) (huv : u ≠ v)
    (hgood : IsGoodTopBundle H μ epsHalf u v) {e : Sym2 V} (he : e ∈ H.topBundle u v) :
    slack H μ β setup T e =
      -reduction H μ β setup T e +
        increaseTopBundle H μ β setup u v T * (x₀ e / H.bundleWeight (H.topBundle u v)) := by
  classical
  have ⟨hint, hpar⟩ := H.edgeParent_eq_of_mem_topBundle hS.1 hu hv huv he
  have htop : H.IsTopEdge e := ⟨hint, hpar.symm ▸ hS⟩
  have hnb : ¬ H.IsBottomEdge e := fun hb => hS.2 (hpar ▸ hb.2)
  have hge : IsGoodEdge H μ epsHalf e :=
    (isGoodEdge_iff_of_mem_topBundle H μ epsHalf hS hu hv huv he).mpr hgood
  have htc : H.topCuts e = s(u, v) := hierarchy_topCuts_eq_of_mem_topBundle H hS.1 hu hv huv he
  unfold slack
  simp only [hnb, ↓reduceIte, htop, hge, and_self, htc, Sym2.lift_mk, Hierarchy.bundleOfPair]

theorem slack_of_not_isGoodEdge (H : Hierarchy x₀ u₀ v₀ ε_η) (μ : Finset (Sym2 V) → ℝ)
    (β : ℝ) (setup : PaymentSetup V) (T : Finset (Sym2 V)) {e : Sym2 V}
    (hng : ¬ IsGoodEdge H μ epsHalf e) :
    slack H μ β setup T e = 0 := by
  classical
  have hnb : ¬ H.IsBottomEdge e := fun hb => hng (Or.inl hb)
  have hntg : ¬ (H.IsTopEdge e ∧ IsGoodEdge H μ epsHalf e) := fun h => hng h.2
  unfold slack
  simp only [hnb, ↓reduceIte, hntg]

/-- Pointwise lower bound `s_e ≥ -r_e` for every edge `e` (since all increase terms are
nonnegative). -/
theorem neg_reduction_le_slack (H : Hierarchy x₀ u₀ v₀ ε_η) (μ : Finset (Sym2 V) → ℝ)
    {β : ℝ} (hx₀ : IsHeldKarpFeasible x₀) (hβ : 0 ≤ β) {setup : PaymentSetup V}
    (hvalid : IsValidPaymentSetup H μ setup) (T : Finset (Sym2 V)) (e : Sym2 V) :
    -reduction H μ β setup T e ≤ slack H μ β setup T e := by
  classical
  by_cases hb : H.IsBottomEdge e
  · rw [slack_of_isBottomEdge H μ β setup T hb]
    have hI := increaseBot_nonneg H μ hx₀ hβ hvalid (H.edgeParent e) T
    have hx := hx₀.2.2.1 e
    linarith [mul_nonneg hI hx]
  · by_cases htg : H.IsTopEdge e ∧ IsGoodEdge H μ epsHalf e
    · rcases htg.2 with hb' | ⟨_, u, hu, v, hv, huv, he, hgood⟩
      · exact absurd hb' hb
      · rw [slack_of_mem_topBundle_good H μ β setup T htg.1.2 hu hv huv hgood he]
        have hI := increaseTopBundle_nonneg H μ hx₀ hβ hvalid htg.1.2 hu hv huv T
        have hbw : 0 ≤ H.bundleWeight (H.topBundle u v) :=
          sum_nonneg fun f _ => hx₀.2.2.1 f
        have hfrac : 0 ≤ x₀ e / H.bundleWeight (H.topBundle u v) :=
          div_nonneg (hx₀.2.2.1 e) hbw
        linarith [mul_nonneg hI hfrac]
    · have hng : ¬ IsGoodEdge H μ epsHalf e := by
        intro hg
        rcases hg with hb' | ⟨ht, u, hu, v, hv, huv, he, hgood⟩
        · exact hb hb'
        · exact htg ⟨ht, Or.inr ⟨ht, u, hu, v, hv, huv, he, hgood⟩⟩
      rw [reduction_of_not_isGoodEdge H μ β setup T hng,
          slack_of_not_isGoodEdge H μ β setup T hng]
      simp

end BasicLemmas

/-! ### Properties of `topRedEvent` and `paymentSetupOfComponents` -/

section TopRedEvent

variable {V : Type*} [DecidableEq V]

theorem topRedEvent_none {happyTop : Finset V → Finset V → Finset (Sym2 V) → Prop}
    {case3Pair : Finset V → Option (Finset V × Finset V)} {u v : Finset V} {T : Finset (Sym2 V)}
    (h : case3Pair u = none) :
    topRedEvent happyTop case3Pair u v T ↔ happyTop u v T := by
  simp [topRedEvent, h]

theorem topRedEvent_some_fst {happyTop : Finset V → Finset V → Finset (Sym2 V) → Prop}
    {case3Pair : Finset V → Option (Finset V × Finset V)} {u v₁ v₂ : Finset V}
    {T : Finset (Sym2 V)} (h : case3Pair u = some (v₁, v₂)) :
    topRedEvent happyTop case3Pair u v₁ T ↔ happyTop u v₁ T ∧ happyTop u v₂ T := by
  simp [topRedEvent, h]

theorem topRedEvent_some_snd {happyTop : Finset V → Finset V → Finset (Sym2 V) → Prop}
    {case3Pair : Finset V → Option (Finset V × Finset V)} {u v₁ v₂ : Finset V}
    {T : Finset (Sym2 V)} (h : case3Pair u = some (v₁, v₂)) :
    topRedEvent happyTop case3Pair u v₂ T ↔ happyTop u v₁ T ∧ happyTop u v₂ T := by
  simp [topRedEvent, h]

theorem topRedEvent_some_other {happyTop : Finset V → Finset V → Finset (Sym2 V) → Prop}
    {case3Pair : Finset V → Option (Finset V × Finset V)} {u v v₁ v₂ : Finset V}
    {T : Finset (Sym2 V)} (h : case3Pair u = some (v₁, v₂)) (h1 : v ≠ v₁) (h2 : v ≠ v₂) :
    topRedEvent happyTop case3Pair u v T ↔ happyTop u v T := by
  simp [topRedEvent, h, h1, h2]

theorem topRedEvent_imp_happyTop {happyTop : Finset V → Finset V → Finset (Sym2 V) → Prop}
    {case3Pair : Finset V → Option (Finset V × Finset V)} {u v : Finset V} {T : Finset (Sym2 V)}
    (h : topRedEvent happyTop case3Pair u v T) : happyTop u v T := by
  rcases Option.eq_none_or_eq_some (case3Pair u) with hn | ⟨⟨v₁, v₂⟩, hs⟩
  · exact (topRedEvent_none hn).mp h
  · simp only [topRedEvent, hs, Option.elim_some] at h
    split_ifs at h with hmem
    · rcases hmem with rfl | rfl
      · exact h.1
      · exact h.2
    · exact h

theorem topRedEvent_case3_eq {happyTop : Finset V → Finset V → Finset (Sym2 V) → Prop}
    {case3Pair : Finset V → Option (Finset V × Finset V)} {u v₁ v₂ : Finset V}
    (h : case3Pair u = some (v₁, v₂)) :
    topRedEvent happyTop case3Pair u v₁ = topRedEvent happyTop case3Pair u v₂ := by
  ext T
  rw [topRedEvent_some_fst h, topRedEvent_some_snd h]

end TopRedEvent

section Components

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {x₀ : Sym2 V → ℝ} {u₀ v₀ : V} {ε_η : ℝ}

theorem redTop_case3_eq_ofComponents (μ : Finset (Sym2 V) → ℝ)
    (maxFlowEvt : Finset V → Finset (Sym2 V) → ℝ)
    (happyTop : Finset V → Finset V → Finset (Sym2 V) → Prop)
    (case3Pair : Finset V → Option (Finset V × Finset V))
    (matchAmt : Finset V → Finset V → ℝ) {u v₁ v₂ : Finset V}
    (h : case3Pair u = some (v₁, v₂)) :
    (paymentSetupOfComponents μ maxFlowEvt happyTop case3Pair matchAmt).redTop u v₁ =
      (paymentSetupOfComponents μ maxFlowEvt happyTop case3Pair matchAmt).redTop u v₂ := by
  simp only [paymentSetupOfComponents, topRedEvent_case3_eq h]

theorem condRand_redBot_ofComponents (μ : Finset (Sym2 V) → ℝ)
    (maxFlowEvt : Finset V → Finset (Sym2 V) → ℝ)
    (happyTop : Finset V → Finset V → Finset (Sym2 V) → Prop)
    (case3Pair : Finset V → Option (Finset V × Finset V))
    (matchAmt : Finset V → Finset V → ℝ) {S : Finset V}
    (hpos : 0 < randProb μ (maxFlowEvt S)) :
    condRand μ ((paymentSetupOfComponents μ maxFlowEvt happyTop case3Pair matchAmt).redBot S) =
      condRand μ (maxFlowEvt S) :=
  condRand_subsampleEvent pConst_pos hpos.ne'

theorem condRand_redTop_ofComponents (μ : Finset (Sym2 V) → ℝ)
    (maxFlowEvt : Finset V → Finset (Sym2 V) → ℝ)
    (happyTop : Finset V → Finset V → Finset (Sym2 V) → Prop)
    (case3Pair : Finset V → Option (Finset V × Finset V))
    (matchAmt : Finset V → Finset V → ℝ) {u v : Finset V}
    (hpos : 0 < prob μ (topRedEvent happyTop case3Pair u v)) :
    condRand μ ((paymentSetupOfComponents μ maxFlowEvt happyTop case3Pair matchAmt).redTop u v) =
      cond μ (topRedEvent happyTop case3Pair u v) := by
  have hpos' : 0 < randProb μ (randEventOfPred (topRedEvent happyTop case3Pair u v)) := by
    rwa [randProb_ofPred]
  change condRand μ (subsampleEvent μ (randEventOfPred (topRedEvent happyTop case3Pair u v))
    pConst) = cond μ (topRedEvent happyTop case3Pair u v)
  rw [condRand_subsampleEvent pConst_pos hpos'.ne', condRand_ofPred]

/-- `paymentSetupOfComponents` yields a valid `PaymentSetup` whenever its Section 5–6 components
satisfy their specifications:
- `maxFlowEvt S` is a randomized event of measure `≥ p` implying `H.IsHappy S T` (Definition 5.8
  and Corollary 5.9 (i)),
- `topRedEvent happyTop case3Pair u v` has probability `≥ p` for every good top bundle `(u, v)`,
  and `happyTop u v T` implies `δ(u)_T = δ(v)_T = 2` (Definition 5.13, Definition 5.19,
  Definition 5.26, and Theorem 5.28),
- `matchAmt` is nonnegative, vanishes on bad bundles, and satisfies Equations (26)–(27) of
  Lemma 6.2 (`lem:matching`) for some positive node factors `F, Z > 0`. -/
theorem isValidPaymentSetup_ofComponents (H : Hierarchy x₀ u₀ v₀ ε_η)
    (μ : Finset (Sym2 V) → ℝ)
    (maxFlowEvt : Finset V → Finset (Sym2 V) → ℝ)
    (happyTop : Finset V → Finset V → Finset (Sym2 V) → Prop)
    (case3Pair : Finset V → Option (Finset V × Finset V))
    (matchAmt : Finset V → Finset V → ℝ)
    (F Z : Finset V → ℝ)
    (hmf_rand : ∀ S ∈ H.polygonCuts, IsRandEvent (maxFlowEvt S))
    (hmf_prob : ∀ S ∈ H.polygonCuts, pConst ≤ randProb μ (maxFlowEvt S))
    (hmf_happy : ∀ S ∈ H.polygonCuts, ∀ T, μ T ≠ 0 → maxFlowEvt S T ≠ 0 → H.IsHappy S T)
    (htop_prob : ∀ S ∈ H.cuts, H.IsDegreeCut S →
      ∀ u ∈ H.children S, ∀ v ∈ H.children S, u ≠ v →
        IsGoodTopBundle H μ epsHalf u v →
        pConst ≤ prob μ (topRedEvent happyTop case3Pair u v))
    (htop_deg : ∀ S ∈ H.cuts, H.IsDegreeCut S →
      ∀ u ∈ H.children S, ∀ v ∈ H.children S, u ≠ v →
        IsGoodTopBundle H μ epsHalf u v →
        ∀ T, μ T ≠ 0 → happyTop u v T →
          (cut H.E u ∩ T).card = 2 ∧ (cut H.E v ∩ T).card = 2)
    (hF_pos : ∀ S ∈ H.cuts, H.IsDegreeCut S → ∀ u ∈ H.children S, 0 < F u)
    (hZ_pos : ∀ S ∈ H.cuts, H.IsDegreeCut S → ∀ u ∈ H.children S, 0 < Z u)
    (hm_nn : ∀ S ∈ H.cuts, H.IsDegreeCut S →
      ∀ u ∈ H.children S, ∀ v ∈ H.children S, u ≠ v → 0 ≤ matchAmt u v)
    (hm_bad : ∀ S ∈ H.cuts, H.IsDegreeCut S →
      ∀ u ∈ H.children S, ∀ v ∈ H.children S, u ≠ v →
        ¬ IsGoodTopBundle H μ epsHalf u v → matchAmt u v = 0)
    (hm_26 : ∀ S ∈ H.cuts, H.IsDegreeCut S →
      ∀ u ∈ H.children S, ∀ v ∈ H.children S, u ≠ v →
        matchAmt u v * F u + matchAmt v u * F v ≤
          H.bundleWeight (H.topBundle u v) * (1 + alphaMatch ε_η))
    (hm_27 : ∀ S ∈ H.cuts, H.IsDegreeCut S →
      ∀ u ∈ H.children S,
        ∑ v ∈ H.children S \ {u}, matchAmt u v = H.bundleWeight (H.cutUp u) * Z u) :
    IsValidPaymentSetup H μ
      (paymentSetupOfComponents μ maxFlowEvt happyTop case3Pair matchAmt) where
  redBot_isRandEvent S hS :=
    isRandEvent_subsampleEvent (hmf_rand S hS) pConst_pos.le (hmf_prob S hS)
  redBot_prob S hS :=
    randProb_subsampleEvent (lt_of_lt_of_le pConst_pos (hmf_prob S hS)).ne'
  redBot_happy S hS T hμT hne :=
    hmf_happy S hS T hμT (subsampleEvent_ne_zero_imp hne)
  redTop_isRandEvent S hSc hSd u hu v hv huv hgood := by
    refine isRandEvent_subsampleEvent (isRandEvent_ofPred _) pConst_pos.le ?_
    rw [randProb_ofPred]
    exact htop_prob S hSc hSd u hu v hv huv hgood
  redTop_prob S hSc hSd u hu v hv huv hgood := by
    refine randProb_subsampleEvent ?_
    rw [randProb_ofPred]
    exact (lt_of_lt_of_le pConst_pos (htop_prob S hSc hSd u hu v hv huv hgood)).ne'
  redTop_deg_two S hSc hSd u hu v hv huv hgood T hμT hne := by
    have hpred : randEventOfPred (topRedEvent happyTop case3Pair u v) T ≠ 0 :=
      subsampleEvent_ne_zero_imp hne
    have htop : topRedEvent happyTop case3Pair u v T := by
      classical
      by_contra hnot
      exact hpred (by simp [randEventOfPred, hnot])
    exact htop_deg S hSc hSd u hu v hv huv hgood T hμT (topRedEvent_imp_happyTop htop)
  matchAmt_nonneg := hm_nn
  matchAmt_bad_eq_zero := hm_bad
  matchAmt_empty_eq_zero S hSc hSd u hu v hv huv hzero := by
    have h26 := hm_26 S hSc hSd u hu v hv huv
    rw [hzero, zero_mul] at h26
    have h1 : 0 ≤ matchAmt u v * F u :=
      mul_nonneg (hm_nn S hSc hSd u hu v hv huv) (hF_pos S hSc hSd u hu).le
    have h2 : 0 ≤ matchAmt v u * F v :=
      mul_nonneg (hm_nn S hSc hSd v hv u hu huv.symm) (hF_pos S hSc hSd v hv).le
    have hmul0 : matchAmt u v * F u = 0 := by linarith
    exact (mul_eq_zero.mp hmul0).resolve_right (hF_pos S hSc hSd u hu).ne'
  matchDenom_eq_zero_imp S hSc hSd u hu hden := by
    have ⟨_, _, hpar⟩ := (H.mem_children_iff hSc).mp hu
    unfold matchDenom paymentSetupOfComponents at hden
    dsimp only at hden
    rw [hpar, hm_27 S hSc hSd u hu] at hden
    exact (mul_eq_zero.mp hden).resolve_right (hZ_pos S hSc hSd u hu).ne'

end Components

end MetricTSP

end -- public section
