module

public import MetricTSP.Payment.Theorem433
public import MetricTSP.Payment.Concrete

import MetricTSP.Payment.Basic
import MetricTSP.Hierarchy.Basic
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Non-vacuity of the Section 7 payment interfaces

Exhibits a concrete instance on `Fin 4` (the unit 4-cycle with `u₀ = 0`, `v₀ = 3`, `ε_η = 0`,
`β = 1`, where `H.E = {s(0, 1), s(1, 2), s(2, 3)}` is a spanning path and `{1, 2}` is a triangle
polygon cut) showing that all hypotheses of `isValidPaymentSetup_ofComponents`,
`isValidPaymentSetup_ofTop`, `IsValidPaymentSetup`, `Payment.BadEdgesSpecFor`, `Theorem_7_1_For`,
`theorem_4_33_of_setup`, `theorem_4_33_of_components`, and `theorem_4_33_of_top` can hold
simultaneously.
-/

public section

namespace MetricTSP

open Finset

private def payFin4Cycle : Finset (Sym2 (Fin 4)) :=
  {s(0, 1), s(1, 2), s(2, 3), s(3, 0)}

private def payFin4E : Finset (Sym2 (Fin 4)) :=
  {s(0, 1), s(1, 2), s(2, 3)}

private noncomputable def payFin4X0 : Sym2 (Fin 4) → ℝ :=
  fun e => if e ∈ payFin4Cycle then 1 else 0

private noncomputable def payFin4Mu : Finset (Sym2 (Fin 4)) → ℝ :=
  fun T => if T = payFin4E then 1 else 0

private def payFin4Cuts : Finset (Finset (Fin 4)) :=
  {{1}, {2}, {1, 2}}

private def payFin4Order : Finset (Fin 4) → List (Finset (Fin 4)) :=
  fun S => if S = {1, 2} then [{1}, {2}] else []

private theorem payFin4_isSpanningTree_iff (T : Finset (Sym2 (Fin 4))) :
    IsSpanningTree payFin4E T ↔ T = payFin4E := by
  constructor
  · rintro ⟨hTE, htree⟩
    have hconn := htree.connected
    have hmem_of_unique : ∀ (a b : Fin 4), a ≠ b →
        (∀ w : Fin 4, s(a, w) ∈ payFin4E → w = b) → s(a, b) ∈ T := by
      intro a b hab huniq
      obtain ⟨p⟩ := hconn a b
      cases p with
      | nil => exact absurd rfl hab
      | @cons _ w _ hadj _ =>
        have hw : w = b := huniq w (hTE hadj.1)
        exact hw ▸ hadj.1
    have h01 : s((0 : Fin 4), 1) ∈ T := hmem_of_unique 0 1 (by decide) (by decide)
    have h32 : s((3 : Fin 4), 2) ∈ T := hmem_of_unique 3 2 (by decide) (by decide)
    have h23 : s((2 : Fin 4), 3) ∈ T := by rwa [Sym2.eq_swap] at h32
    have h12 : s((1 : Fin 4), 2) ∈ T := by
      have h0adj : ∀ y : Fin 4, s((0 : Fin 4), y) ∈ payFin4E → y = 1 := by decide
      have h1adj : ∀ y : Fin 4, s((1 : Fin 4), y) ∈ payFin4E → y = 0 ∨ y = 2 := by decide
      by_contra hnot
      obtain ⟨p⟩ := hconn 0 3
      have hstay : ∀ {u v : Fin 4} (q : (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin 4)))).Walk u v),
          (u = 0 ∨ u = 1) → (v = 0 ∨ v = 1) := by
        intro u v q
        induction q with
        | nil => exact id
        | @cons x y z hadj _ ih =>
          intro hx
          apply ih
          have hmemT : s(x, y) ∈ T := hadj.1
          have hmemE : s(x, y) ∈ payFin4E := hTE hmemT
          rcases hx with rfl | rfl
          · exact Or.inr (h0adj y hmemE)
          · rcases h1adj y hmemE with rfl | rfl
            · exact Or.inl rfl
            · exact absurd hmemT hnot
      have h3 := hstay p (Or.inl rfl)
      omega
    refine Subset.antisymm hTE ?_
    intro e he
    simp only [payFin4E, mem_insert, mem_singleton] at he
    rcases he with rfl | rfl | rfl
    · exact h01
    · exact h12
    · exact h23
  · rintro rfl
    refine ⟨Subset.refl _, ?_⟩
    let G := SimpleGraph.fromEdgeSet (payFin4E : Set (Sym2 (Fin 4)))
    rw [SimpleGraph.isTree_iff_connected_and_card]
    have hadj01 : G.Adj 0 1 := ⟨by simp [payFin4E], by decide⟩
    have hadj12 : G.Adj 1 2 := ⟨by simp [payFin4E], by decide⟩
    have hadj23 : G.Adj 2 3 := ⟨by simp [payFin4E], by decide⟩
    have hconn : G.Connected :=
      { preconnected := fun u v => by
          have hreach : ∀ w : Fin 4, G.Reachable w 0 := by
            intro w
            fin_cases w
            · exact SimpleGraph.Reachable.refl 0
            · exact hadj01.symm.reachable
            · exact hadj12.symm.reachable.trans hadj01.symm.reachable
            · exact hadj23.symm.reachable.trans (hadj12.symm.reachable.trans hadj01.symm.reachable)
          exact (hreach u).trans (hreach v).symm
        nonempty := ⟨0⟩ }
    refine ⟨hconn, ?_⟩
    have hedge : G.edgeSet = (payFin4E : Set (Sym2 (Fin 4))) := by
      ext e
      simp only [G, SimpleGraph.edgeSet_fromEdgeSet, Set.mem_sdiff, Finset.mem_coe]
      constructor
      · exact fun h => h.1
      · intro he
        refine ⟨he, ?_⟩
        simp only [payFin4E, mem_insert, mem_singleton] at he
        rcases he with rfl | rfl | rfl <;> decide
    rw [hedge, Nat.card_coe_set_eq, Set.ncard_coe_finset]
    have hcardE : payFin4E.card = 3 := by decide
    have hcardV : Nat.card (Fin 4) = 4 := by simp
    omega

private theorem payFin4_isSpanningTreeDist : IsSpanningTreeDist payFin4E payFin4Mu := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro T
    dsimp only [payFin4Mu]
    split_ifs <;> norm_num
  · simp [payFin4Mu]
  · intro T hT
    have hEq : T = payFin4E := by
      by_contra hne
      exact hT (by simp [payFin4Mu, hne])
    exact (payFin4_isSpanningTree_iff T).mpr hEq

private theorem payFin4_isMaxEntropyDist : IsMaxEntropyDist payFin4E payFin4X0 payFin4Mu := by
  refine ⟨payFin4_isSpanningTreeDist, ?_, ?_⟩
  · intro e he
    unfold marginal prob payFin4Mu
    rw [sum_eq_single payFin4E]
    · simp only [he, ↓reduceIte]
      have hmem : e ∈ payFin4Cycle := by revert e he; decide
      simp [payFin4X0, hmem]
    · intro T _ hne
      simp [hne]
    · intro h; exact absurd (mem_univ payFin4E) h
  · intro ν hν _
    have hν_eq : ν = payFin4Mu := by
      funext T
      by_cases hT : T = payFin4E
      · subst hT
        have hsum := hν.1.2
        rw [sum_eq_single payFin4E] at hsum
        · simp [payFin4Mu, hsum]
        · intro T' _ hne
          by_contra hnz
          exact hne ((payFin4_isSpanningTree_iff T').mp (hν.2 T' hnz))
        · intro h; exact absurd (mem_univ payFin4E) h
      · simp only [payFin4Mu, hT, ↓reduceIte]
        by_contra hnz
        exact hT ((payFin4_isSpanningTree_iff T).mp (hν.2 T hnz))
    rw [hν_eq]

private theorem payFin4_isHeldKarpFeasible : IsHeldKarpFeasible payFin4X0 := by
  have hsum : ∀ S : Finset (Fin 4),
      ∑ e ∈ cut (completeEdges (Fin 4)) S, payFin4X0 e = ((cut payFin4Cycle S).card : ℝ) := by
    intro S
    have hsub : cut payFin4Cycle S ⊆ cut (completeEdges (Fin 4)) S := by
      have hc : payFin4Cycle ⊆ completeEdges (Fin 4) := by decide
      intro e he
      induction e using Sym2.ind with | _ a b =>
        rw [mem_cut] at he ⊢; exact ⟨hc he.1, he.2⟩
    rw [← sum_subset hsub]
    · trans ∑ _e ∈ cut payFin4Cycle S, (1 : ℝ)
      · refine sum_congr rfl fun e he => ?_
        simp only [payFin4X0, cut_subset _ _ he, ↓reduceIte]
      · simp
    · intro e he hnot
      induction e using Sym2.ind with | _ a b =>
        rw [mem_cut] at he hnot
        have hnot' : s(a, b) ∉ payFin4Cycle := fun hm => hnot ⟨hm, he.2⟩
        simp only [payFin4X0, hnot', ↓reduceIte]
  have hdeg : ∀ v : Fin 4, (cut payFin4Cycle {v}).card = 2 := by decide
  have hcut : ∀ S : Finset (Fin 4), S.Nonempty → S ≠ univ →
      2 ≤ (cut payFin4Cycle S).card := by decide
  have hdiag : ∀ e : Sym2 (Fin 4), e.IsDiag → e ∉ payFin4Cycle := by decide
  exact ⟨fun v => by rw [hsum, hdeg]; norm_num,
    fun S hne huniv => by rw [hsum]; exact_mod_cast hcut S hne huniv,
    fun e => by dsimp only [payFin4X0]; split_ifs <;> norm_num,
    fun e hd => by simp only [payFin4X0, hdiag e hd, ↓reduceIte]⟩

private theorem payFin4_lpEdges_eq : lpEdges payFin4X0 0 3 = payFin4E := by
  ext e
  simp only [lpEdges, mem_sdiff, supportEdges, mem_filter, mem_singleton]
  constructor
  · rintro ⟨⟨_, hne⟩, hne0⟩
    have hmem : e ∈ payFin4Cycle := by
      by_contra hnot; exact hne (by simp [payFin4X0, hnot])
    clear hne; revert e hmem hne0; decide
  · intro he
    have h1 : e ∈ completeEdges (Fin 4) := by revert e he; decide
    have h2 : e ∈ payFin4Cycle := by revert e he; decide
    have h3 : e ≠ s((0 : Fin 4), 3) := by revert e he; decide
    exact ⟨⟨h1, by simp [payFin4X0, h2]⟩, h3⟩

private theorem payFin4_sumE {F : Finset (Sym2 (Fin 4))} (hF : F ⊆ payFin4E) :
    ∑ e ∈ F, payFin4X0 e = (F.card : ℝ) := by
  have hsub4 : payFin4E ⊆ payFin4Cycle := by decide
  trans ∑ _e ∈ F, (1 : ℝ)
  · refine sum_congr rfl fun e he => ?_
    simp only [payFin4X0, hsub4 (hF he), ↓reduceIte]
  · simp

private noncomputable def payFin4H : Hierarchy payFin4X0 0 3 0 where
  cuts := payFin4Cuts
  laminar := by unfold IsLaminar payFin4Cuts; decide
  nonempty := by unfold payFin4Cuts; decide
  u₀_not_mem := by unfold payFin4Cuts; decide
  v₀_not_mem := by unfold payFin4Cuts; decide
  nearMinCut := fun S hS => by
    unfold IsNearMinCut
    rw [payFin4_lpEdges_eq, payFin4_sumE (cut_subset _ _)]
    have hle : (cut payFin4E S).card ≤ 2 := by
      revert S hS; unfold payFin4Cuts; decide
    have hleR : ((cut payFin4E S).card : ℝ) ≤ 2 := by exact_mod_cast hle
    linarith
  root_mem := by unfold payFin4Cuts; decide
  singleton_mem := by unfold payFin4Cuts; decide
  polygonCuts := {{1, 2}}
  polygonCuts_subset := by unfold payFin4Cuts; decide
  two_children_isPolygon := by unfold payFin4Cuts; decide
  polyOrder := payFin4Order
  polyOrder_nodup := by unfold payFin4Order; decide
  polyOrder_toFinset := by
    intro S hS
    have hEq : S = {1, 2} := mem_singleton.mp hS
    subst hEq
    change ([({1} : Finset (Fin 4)), {2}]).toFinset = laminarChildren payFin4Cuts {1, 2}
    unfold payFin4Cuts; decide
  polyOrder_two_le_length := by
    intro S hS
    have hEq : S = {1, 2} := mem_singleton.mp hS
    subst hEq
    unfold payFin4Order; decide
  poly_A_ge := fun S hS => by
    have hEq : S = {1, 2} := mem_singleton.mp hS
    subst hEq
    rw [payFin4_lpEdges_eq, payFin4_sumE (edgesBetween_subset _ _ _)]
    have h1 : (edgesBetween payFin4E ({1, 2} : Finset (Fin 4))ᶜ
      ((payFin4Order {1, 2})[0]'(by unfold payFin4Order; decide))).card = 1 := by
      unfold payFin4Order; decide
    rw [h1]; norm_num
  poly_B_ge := fun S hS => by
    have hEq : S = {1, 2} := mem_singleton.mp hS
    subst hEq
    rw [payFin4_lpEdges_eq, payFin4_sumE (edgesBetween_subset _ _ _)]
    have h1 : (edgesBetween payFin4E
      ((payFin4Order {1, 2})[(payFin4Order {1, 2}).length - 1]'(by unfold payFin4Order; decide))
      ({1, 2} : Finset (Fin 4))ᶜ).card = 1 := by
      unfold payFin4Order; decide
    rw [h1]; norm_num
  poly_adj_ge := fun S hS i hi => by
    have hEq : S = {1, 2} := mem_singleton.mp hS
    subst hEq
    have hi0 : i = 0 := by
      have : (payFin4Order {1, 2}).length = 2 := by unfold payFin4Order; decide
      omega
    subst hi0
    rw [payFin4_lpEdges_eq, payFin4_sumE (edgesBetween_subset _ _ _)]
    have h1 : (edgesBetween payFin4E
      ((payFin4Order {1, 2})[0]'(by unfold payFin4Order; decide))
      ((payFin4Order {1, 2})[1]'(by unfold payFin4Order; decide))).card = 1 := by
      unfold payFin4Order; decide
    rw [h1]; norm_num
  poly_C_le := fun S hS => by
    have hEq : S = {1, 2} := mem_singleton.mp hS
    subst hEq
    rw [payFin4_lpEdges_eq, payFin4_sumE (sdiff_subset.trans (cut_subset _ _))]
    have h0 : (cut payFin4E ({1, 2} : Finset (Fin 4)) \
      (edgesBetween payFin4E ({1, 2} : Finset (Fin 4))ᶜ
        ((payFin4Order {1, 2})[0]'(by unfold payFin4Order; decide)) ∪
       edgesBetween payFin4E
        ((payFin4Order {1, 2})[(payFin4Order {1, 2}).length - 1]'(by unfold payFin4Order; decide))
        ({1, 2} : Finset (Fin 4))ᶜ)).card = 0 := by
      unfold payFin4Order; decide
    rw [h0]; norm_num

private theorem payFin4H_deg_no_child :
    ∀ S ∈ payFin4H.cuts, payFin4H.IsDegreeCut S → ∀ u ∈ payFin4H.children S, False := by
  intro S hSc hSd u hu
  have hnot : S ≠ {1, 2} := fun hEq => hSd.2 (hEq ▸ mem_singleton_self _)
  have hS12 : S = {1} ∨ S = {2} := by
    have hSc' : S ∈ payFin4Cuts := hSc
    simp only [payFin4Cuts, mem_insert, mem_singleton] at hSc'
    tauto
  rcases hS12 with rfl | rfl
  · rw [payFin4H.children_singleton_eq_empty] at hu; exact notMem_empty u hu
  · rw [payFin4H.children_singleton_eq_empty] at hu; exact notMem_empty u hu

private theorem payFin4H_happy : payFin4H.IsHappy {1, 2} payFin4E := by
  have hHE : payFin4H.E = payFin4E := payFin4_lpEdges_eq
  have hOrd : payFin4H.polyOrder = payFin4Order := rfl
  unfold Hierarchy.IsHappy Hierarchy.polyC
  unfold Hierarchy.polyA Hierarchy.polyB Hierarchy.polyFirst Hierarchy.polyLast
  rw [hHE, hOrd]
  have hA : (edgesBetween payFin4E ({1, 2} : Finset (Fin 4))ᶜ
      ((payFin4Order {1, 2}).headD ∅) ∩ payFin4E).card = 1 := by
    unfold payFin4Order; decide
  have hB : (edgesBetween payFin4E ((payFin4Order {1, 2}).getLastD ∅)
      ({1, 2} : Finset (Fin 4))ᶜ ∩ payFin4E).card = 1 := by
    unfold payFin4Order; decide
  have hC : ((cut payFin4E {1, 2} \
      (edgesBetween payFin4E ({1, 2} : Finset (Fin 4))ᶜ ((payFin4Order {1, 2}).headD ∅) ∪
       edgesBetween payFin4E ((payFin4Order {1, 2}).getLastD ∅) ({1, 2} : Finset (Fin 4))ᶜ)) ∩
      payFin4E).card = 0 := by
    unfold payFin4Order; decide
  exact ⟨hA ▸ odd_one, hB ▸ odd_one, hC⟩

private theorem payFin4H_theorem_7_1 (setup : PaymentSetup (Fin 4)) :
    Theorem_7_1_For payFin4H payFin4Mu 1 setup := by
  refine ⟨fun S hSc hSd u hu => (payFin4H_deg_no_child S hSc hSd u hu).elim, fun S hS => ?_⟩
  have hEq : S = {1, 2} := mem_singleton.mp hS
  subst hEq
  have hI0 : increaseBot payFin4H payFin4Mu 1 setup {1, 2} payFin4E = 0 := by
    classical
    have hL : payFin4H.IsLeftHappy {1, 2} payFin4E := (payFin4H.isHappy_iff.mp payFin4H_happy).1
    have hR : payFin4H.IsRightHappy {1, 2} payFin4E := (payFin4H.isHappy_iff.mp payFin4H_happy).2
    unfold increaseBot
    simp [hL, hR, payFin4H_happy]
  have hexp0 : expect payFin4Mu (increaseBot payFin4H payFin4Mu 1 setup {1, 2}) = 0 := by
    unfold expect
    rw [sum_eq_single payFin4E]
    · rw [hI0, mul_zero]
    · intro T _ hne
      simp only [payFin4Mu, hne, ↓reduceIte, zero_mul]
    · intro h; exact absurd (mem_univ payFin4E) h
  rw [hexp0]
  have hp := pConst_pos
  linarith

private theorem payFin4H_bad : Payment.BadEdgesSpecFor payFin4H payFin4Mu := fun S hSd =>
  ⟨fun u hu => (payFin4H_deg_no_child S hSd.1 hSd u hu).elim,
   fun u hu => (payFin4H_deg_no_child S hSd.1 hSd u hu).elim⟩

private theorem payFin4H_maxEntropy : IsMaxEntropyDist payFin4H.E payFin4X0 payFin4Mu := by
  change IsMaxEntropyDist (lpEdges payFin4X0 0 3) payFin4X0 payFin4Mu
  rw [payFin4_lpEdges_eq]
  exact payFin4_isMaxEntropyDist

private theorem payFin4X0_e0 : payFin4X0 s(0, 3) = 1 := by
  have hmem : s((0 : Fin 4), 3) ∈ payFin4Cycle := by decide
  simp only [payFin4X0, hmem, ↓reduceIte]

/-- Non-vacuity check for `paymentSetupOfComponents`, `IsValidPaymentSetup`,
`Payment.BadEdgesSpecFor`, `Theorem_7_1_For`, and `theorem_4_33_of_setup` on the 4-cycle
hierarchy on `Fin 4`. -/
theorem exists_validPaymentSetup_fin4 :
    ∃ (x₀ : Sym2 (Fin 4) → ℝ) (H : Hierarchy x₀ 0 3 0)
      (μ : Finset (Sym2 (Fin 4)) → ℝ) (setup : PaymentSetup (Fin 4)),
      IsHeldKarpFeasible x₀ ∧
      x₀ s(0, 3) = 1 ∧
      IsMaxEntropyDist H.E x₀ μ ∧
      Payment.BadEdgesSpecFor H μ ∧
      IsValidPaymentSetup H μ setup ∧
      Theorem_7_1_For H μ 1 setup := by
  let maxFlowEvt : Finset (Fin 4) → Finset (Sym2 (Fin 4)) → ℝ :=
    fun S => randEventOfPred (payFin4H.IsHappy S)
  let happyTop : Finset (Fin 4) → Finset (Fin 4) → Finset (Sym2 (Fin 4)) → Prop :=
    fun u v => IsTwoTwoHappy payFin4H u v
  let setup := paymentSetupOfComponents payFin4Mu maxFlowEvt happyTop (fun _ => none) (fun _ _ => 0)
  have hvalid : IsValidPaymentSetup payFin4H payFin4Mu setup := by
    refine isValidPaymentSetup_ofComponents payFin4H payFin4Mu maxFlowEvt happyTop
      (fun _ => none) (fun _ _ => 0) (fun _ => 1) (fun _ => 1)
      (fun S _ => isRandEvent_ofPred _)
      (fun S hS => ?_)
      (fun S _ T _ hne => ?_)
      (fun S hSc hSd u hu => (payFin4H_deg_no_child S hSc hSd u hu).elim)
      (fun S hSc hSd u hu => (payFin4H_deg_no_child S hSc hSd u hu).elim)
      (fun _ _ _ _ _ => zero_lt_one)
      (fun _ _ _ _ _ => zero_lt_one)
      (fun _ _ _ _ _ _ _ _ => le_rfl)
      (fun _ _ _ _ _ _ _ _ _ => rfl)
      (fun S hSc hSd u hu => (payFin4H_deg_no_child S hSc hSd u hu).elim)
      (fun S hSc hSd u hu => (payFin4H_deg_no_child S hSc hSd u hu).elim)
    · have hEq : S = {1, 2} := mem_singleton.mp hS
      subst hEq
      have h1 : randProb payFin4Mu (maxFlowEvt {1, 2}) = 1 := by
        rw [randProb_ofPred]
        unfold prob payFin4Mu
        rw [sum_eq_single payFin4E]
        · simp [payFin4H_happy]
        · intro T _ hne; simp [hne]
        · intro h; exact absurd (mem_univ payFin4E) h
      rw [h1]
      unfold pConst epsHalf; norm_num
    · classical
      by_contra hnot
      exact hne (by simp [maxFlowEvt, randEventOfPred, hnot])
  exact ⟨payFin4X0, payFin4H, payFin4Mu, setup, payFin4_isHeldKarpFeasible, payFin4X0_e0,
    payFin4H_maxEntropy, payFin4H_bad, hvalid, payFin4H_theorem_7_1 setup⟩

/-- Non-vacuity check for the concrete builder `paymentSetupOfTop` (using `maxFlowEvent` from
Section 5.2 and `canonicalMatchAmt` from Section 6) and `theorem_4_33_of_top` on `Fin 4`. -/
theorem exists_paymentSetupOfTop_fin4 :
    ∃ (x₀ : Sym2 (Fin 4) → ℝ) (H : Hierarchy x₀ 0 3 0) (μ : Finset (Sym2 (Fin 4)) → ℝ)
      (happyTop : Finset (Fin 4) → Finset (Fin 4) → Finset (Sym2 (Fin 4)) → Prop)
      (case3Pair : Finset (Fin 4) → Option (Finset (Fin 4) × Finset (Fin 4))),
      IsHeldKarpFeasible x₀ ∧
      x₀ s(0, 3) = 1 ∧
      IsMaxEntropyDist H.E x₀ μ ∧
      Payment.BadEdgesSpecFor H μ ∧
      IsValidPaymentSetup H μ (paymentSetupOfTop H μ happyTop case3Pair) ∧
      Theorem_7_1_For H μ 1 (paymentSetupOfTop H μ happyTop case3Pair) := by
  let happyTop : Finset (Fin 4) → Finset (Fin 4) → Finset (Sym2 (Fin 4)) → Prop :=
    fun u v => IsTwoTwoHappy payFin4H u v
  have hvalid : IsValidPaymentSetup payFin4H payFin4Mu
      (paymentSetupOfTop payFin4H payFin4Mu happyTop (fun _ => none)) :=
    isValidPaymentSetup_ofTop payFin4H payFin4_isHeldKarpFeasible payFin4H_maxEntropy
      (by norm_num) payFin4H_bad happyTop (fun _ => none)
      (fun S hSc hSd u hu => (payFin4H_deg_no_child S hSc hSd u hu).elim)
      (fun S hSc hSd u hu => (payFin4H_deg_no_child S hSc hSd u hu).elim)
  exact ⟨payFin4X0, payFin4H, payFin4Mu, happyTop, (fun _ => none), payFin4_isHeldKarpFeasible,
    payFin4X0_e0, payFin4H_maxEntropy, payFin4H_bad, hvalid,
    payFin4H_theorem_7_1 (paymentSetupOfTop payFin4H payFin4Mu happyTop (fun _ => none))⟩

/-- Non-vacuity check for the full concrete Section 7 setup `paymentSetup` and
`isValidPaymentSetup_paymentSetup` on the 4-cycle hierarchy on `Fin 4`. -/
theorem exists_paymentSetup_fin4 :
    ∃ (x₀ : Sym2 (Fin 4) → ℝ) (H : Hierarchy x₀ 0 3 0) (μ : Finset (Sym2 (Fin 4)) → ℝ),
      IsHeldKarpFeasible x₀ ∧
      x₀ s(0, 3) = 1 ∧
      IsMaxEntropyDist H.E x₀ μ ∧
      Payment.BadEdgesSpecFor H μ ∧
      IsValidPaymentSetup H μ (paymentSetup H μ) ∧
      Theorem_7_1_For H μ 1 (paymentSetup H μ) :=
  ⟨payFin4X0, payFin4H, payFin4Mu, payFin4_isHeldKarpFeasible, payFin4X0_e0,
    payFin4H_maxEntropy, payFin4H_bad,
    isValidPaymentSetup_paymentSetup payFin4H payFin4_isHeldKarpFeasible
      payFin4H_maxEntropy (by norm_num),
    payFin4H_theorem_7_1 (paymentSetup payFin4H payFin4Mu)⟩

end MetricTSP

end -- public section
