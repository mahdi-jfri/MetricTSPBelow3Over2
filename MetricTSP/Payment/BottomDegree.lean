module

public import MetricTSP.Payment.BottomCommon

import MetricTSP.Payment.Basic
import MetricTSP.Payment.Valid
import MetricTSP.Hierarchy.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Bottom-edge increase when the parent is a degree cut (Lemma 7.8)

This file formalizes **Lemma 7.8** (`lem:BT`, `payment.tex:720–811`): for a polygon cut `S ∈ ℋ`
whose parent `P = H.parent S` is a degree cut,
`E[I_S→] ≤ (1 + ε_η) p τ (x(δ→(S)) - (1/4 - 6 ε_{1/2}))`
for the concrete Section 7 payment setup `paymentSetup H μ`, assuming Theorem 5.28
(`IsProbCase1 H μ S ∨ IsProbCase2 H μ S ∨ IsProbCase3 H μ S`).

## Main results
* `lemma_7_8` (`lem:BT`): proves the bound for `paymentSetup H μ`.
  - **Departure from the paper (`payment.tex:758–768`):** in Case 3, the printed proof
    writes `x_{e(B)}, x_{f(A)} ≤ ε_{1/2}` and `1/2 - 2 ε_{1/2} - x(C) ≤ x_{e(A)}, x_{f(B)}` for
    the *polygon* partitioning `(A, B, C)`, whereas Theorem 5.28 gives those bounds for the *degree*
    partitioning `(A', B', C')` (which satisfies `A' ⊆ A, B' ⊆ B, C ⊆ C'` up to swapping `A', B'`
    by Remark 5.20, with `x(C') ≤ 2 ε_{1/1} + ε_η`). Using `A' ⊆ A` and `B' ⊆ B` directly yields
    `x(e ∩ A), x(f ∩ B) ≥ 1/2 - 2 ε_{1/2} - 2 ε_{1/1} - ε_η`, and the linear combination
    `x(D) - (3/2) max(x(e ∩ A), x(f ∩ B)) ≥ 1/4 - (5/2) ε_{1/2} - 2 ε_{1/1} - ε_η ≥ 1/4 - 6 ε_{1/2}`
    still holds with wide margin. See `corrections/paper.md`, "Lemma 7.8, the two partitions in
    Case 3".
-/

namespace MetricTSP

open Finset Payment.Bottom

public section

section Interfaces

variable {V : Type} [Fintype V] [DecidableEq V]
variable {x₀ : Sym2 V → ℝ} {u₀ v₀ : V} {ε_η : ℝ}

/-- Case (i) of Theorem 5.28 (`thm:probabilistic`, `probabilistic.tex:446`): `δ→(S)` has at least
`1/2 - ε_{1/2}` weight of bad edges. -/
private def Thm528Case1 (H : Hierarchy x₀ u₀ v₀ ε_η) (μ : Finset (Sym2 V) → ℝ) (S : Finset V) : Prop :=
  letI := Classical.decPred (fun e => ¬ IsGoodEdge H μ epsHalf e)
  (1 / 2 : ℝ) - epsHalf ≤
    ∑ e ∈ (H.cutAcross S).filter (fun e => ¬ IsGoodEdge H μ epsHalf e), x₀ e

/-- Case (ii) of Theorem 5.28 (`thm:probabilistic`, `probabilistic.tex:447`): `δ→(S)` has at least
`1/2 - ε_{1/2} - ε_η` weight of edges that are 2-1-1 good with respect to `S` under degree
partitioning `(A', B', C')`. -/
private def Thm528Case2 (H : Hierarchy x₀ u₀ v₀ ε_η) (μ : Finset (Sym2 V) → ℝ)
    (A' B' C' : Finset (Sym2 V)) (S : Finset V) : Prop :=
  letI := Classical.decPred (fun e => Is211GoodEdge H μ pConst A' B' C' S e)
  (1 / 2 : ℝ) - epsHalf - ε_η ≤
    ∑ e ∈ (H.cutAcross S).filter (fun e => Is211GoodEdge H μ pConst A' B' C' S e), x₀ e

/-- Case (iii) pair witness of Theorem 5.28 (`thm:probabilistic`, `probabilistic.tex:448–449`),
written symmetrically in `(A', B')` so it is invariant under swapping the two heavy parts of the
degree partitioning of `δ(S)`. -/
private def IsCase3PairFor (H : Hierarchy x₀ u₀ v₀ ε_η) (μ : Finset (Sym2 V) → ℝ)
    (A' B' : Finset (Sym2 V)) (S v w : Finset V) : Prop :=
  v ∈ H.children (H.parent S) ∧ w ∈ H.children (H.parent S) ∧
  v ≠ S ∧ w ≠ S ∧ v ≠ w ∧
  IsHalfEdge H epsHalf S v ∧ IsHalfEdge H epsHalf S w ∧
  IsGoodTopBundle H μ epsHalf S v ∧ IsGoodTopBundle H μ epsHalf S w ∧
  (((∑ e ∈ H.topBundle S v ∩ B', x₀ e ≤ epsHalf) ∧
    (∑ e ∈ H.topBundle S w ∩ A', x₀ e ≤ epsHalf)) ∨
   ((∑ e ∈ H.topBundle S v ∩ A', x₀ e ≤ epsHalf) ∧
    (∑ e ∈ H.topBundle S w ∩ B', x₀ e ≤ epsHalf))) ∧
  Is222Good H μ pConst v S w

/-- Conclusion of **Theorem 5.28** (`thm:probabilistic`, `probabilistic.tex:442–451`) for a
non-root cut `S ∈ ℋ` with degree-cut parent `H.parent S` and degree partitioning `(A', B', C')`. -/
private def Theorem_5_28_For (H : Hierarchy x₀ u₀ v₀ ε_η) (μ : Finset (Sym2 V) → ℝ)
    (A' B' C' : Finset (Sym2 V)) (S : Finset V) : Prop :=
  Thm528Case1 H μ S ∨ Thm528Case2 H μ A' B' C' S ∨ ∃ v w, IsCase3PairFor H μ A' B' S v w

/-- Properties of `(happyTop, case3Pair)` at a non-root cut `S ∈ ℋ` with degree-cut parent
`H.parent S` and degree partitioning `(A', B', C')` used by Lemma 7.8
(`payment.tex:35–45, 738–767`). -/
private structure TopSetupPropsFor (H : Hierarchy x₀ u₀ v₀ ε_η) (μ : Finset (Sym2 V) → ℝ)
    (happyTop : Finset V → Finset V → Finset (Sym2 V) → Prop)
    (case3Pair : Finset V → Option (Finset V × Finset V))
    (A' B' C' : Finset (Sym2 V)) (S : Finset V) : Prop where
  /-- Every good top bundle `(S, u)` incident to `S` has top reduction probability at least `p`
  from both endpoints `S` and `u`. -/
  top_prob : ∀ u ∈ H.children (H.parent S), u ≠ S → IsGoodTopBundle H μ epsHalf S u →
    pConst ≤ prob μ (topRedEvent happyTop case3Pair S u) ∧
    pConst ≤ prob μ (topRedEvent happyTop case3Pair u S)
  /-- Whenever `(S, u)` is good and 2-1-1 good w.r.t. `S` under `(A', B', C')`, `happyTop S u T`
  implies 2-1-1 happiness w.r.t. `(A', B', C')`. -/
  happy211 : ∀ u ∈ H.children (H.parent S), u ≠ S → IsGoodTopBundle H μ epsHalf S u →
    Is211Good H μ pConst A' B' C' S u →
    ∀ T, happyTop S u T → Is211Happy H A' B' C' S u T
  /-- When `S` is in Case 3 (and neither Case 1 nor Case 2) of Theorem 5.28, `case3Pair S` selects
  a pair `(v, w)` satisfying Case 3. -/
  case3_spec : ¬ Thm528Case1 H μ S → ¬ Thm528Case2 H μ A' B' C' S →
    (∃ v w, IsCase3PairFor H μ A' B' S v w) →
    ∃ v w, case3Pair S = some (v, w) ∧ IsCase3PairFor H μ A' B' S v w

end Interfaces

section DegreeParent

variable {V : Type} [Fintype V] [DecidableEq V]
variable {x₀ : Sym2 V → ℝ} {u₀ v₀ : V} {ε_η β : ℝ}

/-- Helper: for any good top bundle `(S, u)` with `top_prob`, the two top reduction events of
`paymentSetupOfTop` are valid randomized events with exact measure `pConst`. -/
private theorem redTop_props_of_setup (H : Hierarchy x₀ u₀ v₀ ε_η) {μ : Finset (Sym2 V) → ℝ}
    {happyTop : Finset V → Finset V → Finset (Sym2 V) → Prop}
    {case3Pair : Finset V → Option (Finset V × Finset V)}
    {S u : Finset V}
    (hprob : pConst ≤ prob μ (topRedEvent happyTop case3Pair S u) ∧
             pConst ≤ prob μ (topRedEvent happyTop case3Pair u S)) :
    let setup := paymentSetupOfTop H μ happyTop case3Pair
    IsRandEvent (setup.redTop S u) ∧ IsRandEvent (setup.redTop u S) ∧
    randProb μ (setup.redTop S u) = pConst ∧ randProb μ (setup.redTop u S) = pConst := by
  intro setup
  have h1 : pConst ≤ randProb μ (randEventOfPred (topRedEvent happyTop case3Pair S u)) := by
    rw [randProb_ofPred]; exact hprob.1
  have h2 : pConst ≤ randProb μ (randEventOfPred (topRedEvent happyTop case3Pair u S)) := by
    rw [randProb_ofPred]; exact hprob.2
  refine ⟨isRandEvent_subsampleEvent (isRandEvent_ofPred _) pConst_pos.le h1,
    isRandEvent_subsampleEvent (isRandEvent_ofPred _) pConst_pos.le h2,
    randProb_subsampleEvent (lt_of_lt_of_le pConst_pos h1).ne',
    randProb_subsampleEvent (lt_of_lt_of_le pConst_pos h2).ne'⟩

/-- Helper: every edge `e ∈ H.cutAcross S` lies in `H.topBundle S u` for some child
`u ∈ H.children (H.parent S) \ {S}`, so for `P = H.parent S` a degree cut, `reduction` is
nonnegative and has expectation `pConst * tau β * x₀ e` (if good) or `0` (if bad). -/
private theorem cutAcross_reduction_props (H : Hierarchy x₀ u₀ v₀ ε_η) {μ : Finset (Sym2 V) → ℝ}
    (hx₀ : IsHeldKarpFeasible x₀) (hβ : 0 ≤ β)
    {happyTop : Finset V → Finset V → Finset (Sym2 V) → Prop}
    {case3Pair : Finset V → Option (Finset V × Finset V)}
    {A' B' C' : Finset (Sym2 V)}
    {S : Finset V} (hS : S ∈ H.cuts) (hne : S ≠ H.root) (hP : H.IsDegreeCut (H.parent S))
    (htop : TopSetupPropsFor H μ happyTop case3Pair A' B' C' S)
    {e : Sym2 V} (he : e ∈ H.cutAcross S) :
    let setup := paymentSetupOfTop H μ happyTop case3Pair
    (∀ T, 0 ≤ reduction H μ β setup T e) ∧
    expect μ (fun T => reduction H μ β setup T e) =
      if Classical.dec (IsGoodEdge H μ epsHalf e) |>.decide then
        pConst * tau β * x₀ e
      else 0 := by
  classical
  intro setup
  rw [hierarchy_cutAcross_eq_biUnion H hS hne, mem_biUnion] at he
  rcases he with ⟨u, hu_sdiff, he_bun⟩
  rcases mem_sdiff.mp hu_sdiff with ⟨hu_child, hu_neS⟩
  have hSu : S ≠ u := fun h => hu_neS (mem_singleton.mpr h.symm)
  have hS_child : S ∈ H.children (H.parent S) := (H.mem_children_iff hP.1).mpr ⟨hS, hne, rfl⟩
  by_cases hgood : IsGoodTopBundle H μ epsHalf S u
  · have hge : IsGoodEdge H μ epsHalf e :=
      (isGoodEdge_iff_of_mem_topBundle H μ epsHalf hP hS_child hu_child hSu he_bun).mpr hgood
    have ⟨hr1, hr2, hp1, hp2⟩ := redTop_props_of_setup H (htop.top_prob u hu_child hSu.symm hgood)
    have hred : ∀ T, reduction H μ β setup T e =
        (1 / 2) * tau β * x₀ e * (setup.redTop S u T + setup.redTop u S T) :=
      fun T => reduction_of_mem_topBundle_good H μ β setup T hP hS_child hu_child hSu hgood he_bun
    refine ⟨fun T => ?_, ?_⟩
    · rw [hred T]
      exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (tau_nonneg hβ)) (hx₀.2.2.1 e))
        (add_nonneg (hr1 T).1 (hr2 T).1)
    · have hdec : (Classical.dec (IsGoodEdge H μ epsHalf e)).decide = true := by
        simp [hge]
      simp only [hdec, ↓reduceIte]
      have hexp : expect μ (fun T => reduction H μ β setup T e) =
          (1 / 2) * tau β * x₀ e * (randProb μ (setup.redTop S u) + randProb μ (setup.redTop u S)) := by
        simp only [expect, randProb, hred, mul_add, sum_add_distrib, mul_sum]
        congr 1 <;> refine sum_congr rfl fun T _ => by ring
      rw [hexp, hp1, hp2]
      ring
  · have hnge : ¬ IsGoodEdge H μ epsHalf e := fun hg =>
      hgood ((isGoodEdge_iff_of_mem_topBundle H μ epsHalf hP hS_child hu_child hSu he_bun).mp hg)
    have hred : ∀ T, reduction H μ β setup T e = 0 :=
      fun T => reduction_of_not_isGoodEdge H μ β setup T hnge
    refine ⟨fun T => by rw [hred T], ?_⟩
    have hdec : (Classical.dec (IsGoodEdge H μ epsHalf e)).decide = false := by
      simp [hnge]
    simp only [hdec, Bool.false_eq_true, ↓reduceIte]
    simp [expect, hred]

/-- Trivial upper bound (`eq:trivialbottomupS`, `payment.tex:638`) on `E_μ[I_S(D)]` for any subset
`D ⊆ H.cutAcross S` when `H.parent S` is a degree cut. -/
private theorem expect_increaseBotOn_le_good_weight (H : Hierarchy x₀ u₀ v₀ ε_η)
    {μ : Finset (Sym2 V) → ℝ} (hx₀ : IsHeldKarpFeasible x₀) (hmax : IsMaxEntropyDist H.E x₀ μ)
    (hβ : 0 ≤ β)
    {happyTop : Finset V → Finset V → Finset (Sym2 V) → Prop}
    {case3Pair : Finset V → Option (Finset V × Finset V)}
    {A' B' C' : Finset (Sym2 V)}
    {S : Finset V} (hS : S ∈ H.polygonCuts) (hne : S ≠ H.root) (hP : H.IsDegreeCut (H.parent S))
    (htop : TopSetupPropsFor H μ happyTop case3Pair A' B' C' S)
    {D : Finset (Sym2 V)} (hD : D ⊆ H.cutAcross S) :
    letI := Classical.decPred (IsGoodEdge H μ epsHalf)
    expect μ (increaseBotOn H μ β (paymentSetupOfTop H μ happyTop case3Pair) S D) ≤
      (1 + ε_η) * pConst * tau β * ∑ e ∈ D.filter (IsGoodEdge H μ epsHalf), x₀ e := by
  classical
  set setup := paymentSetupOfTop H μ happyTop case3Pair
  have hScuts : S ∈ H.cuts := H.polygonCuts_subset hS
  have hε_nn : 0 ≤ ε_η := hierarchy_epsEta_nonneg H hx₀
  have hDsub : D ⊆ cut H.E S := hD.trans (by unfold Hierarchy.cutAcross; exact sdiff_subset)
  -- Pointwise: `I_S(D)(T) ≤ (1 + ε_η) * r(D)(T)`.
  have hpt : ∀ T, increaseBotOn H μ β setup S D T ≤
      (1 + ε_η) * reductionSum H μ β setup T D := by
    intro T
    have hnn : ∀ e ∈ D, 0 ≤ reduction H μ β setup T e :=
      fun e he => (cutAcross_reduction_props H hx₀ hβ hScuts hne hP htop (hD he)).1 T
    have hA_nn : 0 ≤ reductionSum H μ β setup T (H.polyA S ∩ D) :=
      sum_nonneg fun e he => hnn e (mem_inter.mp he).2
    have hB_nn : 0 ≤ reductionSum H μ β setup T (H.polyB S ∩ D) :=
      sum_nonneg fun e he => hnn e (mem_inter.mp he).2
    have hC_nn : 0 ≤ reductionSum H μ β setup T (H.polyC S ∩ D) :=
      sum_nonneg fun e he => hnn e (mem_inter.mp he).2
    have h1 : (if ¬ H.IsLeftHappy S T then reductionSum H μ β setup T (H.polyA S ∩ D) else 0) ≤
        reductionSum H μ β setup T (H.polyA S ∩ D) := by
      by_cases h : H.IsLeftHappy S T <;> simp [h, hA_nn]
    have h2 : (if ¬ H.IsRightHappy S T then reductionSum H μ β setup T (H.polyB S ∩ D) else 0) ≤
        reductionSum H μ β setup T (H.polyB S ∩ D) := by
      by_cases h : H.IsRightHappy S T <;> simp [h, hB_nn]
    have h3 : (if ¬ H.IsHappy S T then reductionSum H μ β setup T (H.polyC S ∩ D) else 0) ≤
        reductionSum H μ β setup T (H.polyC S ∩ D) := by
      by_cases h : H.IsHappy S T <;> simp [h, hC_nn]
    have hmax_le : max (if ¬ H.IsLeftHappy S T then reductionSum H μ β setup T (H.polyA S ∩ D) else 0)
        (if ¬ H.IsRightHappy S T then reductionSum H μ β setup T (H.polyB S ∩ D) else 0) ≤
        reductionSum H μ β setup T (H.polyA S ∩ D) + reductionSum H μ β setup T (H.polyB S ∩ D) :=
      max_le (by linarith only [h1, hB_nn]) (by linarith only [h2, hA_nn])
    have hsum_eq : reductionSum H μ β setup T (H.polyA S ∩ D) +
        reductionSum H μ β setup T (H.polyB S ∩ D) +
        reductionSum H μ β setup T (H.polyC S ∩ D) = reductionSum H μ β setup T D := by
      unfold reductionSum
      rw [← sum_union ((H.disjoint_polyA_polyB hS).mono inter_subset_left inter_subset_left),
        ← sum_union ((disjoint_union_left.mpr ⟨H.disjoint_polyA_polyC S, H.disjoint_polyB_polyC S⟩).mono
          (by rw [← union_inter_distrib_right]; exact inter_subset_left) inter_subset_left),
        ← union_inter_distrib_right, ← union_inter_distrib_right,
        ← H.cut_eq_polyA_union_polyB_union_polyC hS, inter_eq_right.mpr hDsub]
    unfold increaseBotOn
    exact mul_le_mul_of_nonneg_left (by linarith only [hmax_le, h3, hsum_eq])
      (by linarith only [hε_nn])
  calc
    expect μ (increaseBotOn H μ β setup S D)
        ≤ expect μ (fun T => (1 + ε_η) * reductionSum H μ β setup T D) :=
          sum_le_sum fun T _ => mul_le_mul_of_nonneg_left (hpt T) (hmax.1.1.1 T)
    _ = (1 + ε_η) * ∑ e ∈ D, expect μ (fun T => reduction H μ β setup T e) := by
          simp only [expect, reductionSum, mul_sum]
          rw [sum_comm]
          refine sum_congr rfl fun e _ => ?_
          refine sum_congr rfl fun T _ => by ring
    _ = (1 + ε_η) * ∑ e ∈ D, if IsGoodEdge H μ epsHalf e then pConst * tau β * x₀ e else 0 := by
          congr 1
          refine sum_congr rfl fun e he => ?_
          have h := (cutAcross_reduction_props H hx₀ hβ hScuts hne hP htop (hD he)).2
          by_cases hg : IsGoodEdge H μ epsHalf e <;> simpa [hg] using h
    _ = (1 + ε_η) * pConst * tau β * ∑ e ∈ D.filter (IsGoodEdge H μ epsHalf), x₀ e := by
          rw [← sum_filter, ← mul_sum, ← mul_assoc, ← mul_assoc]

/-- Corollary of `expect_increaseBotOn_le_good_weight`:
`E_μ[I_S(D)] ≤ (1 + ε_η) * pConst * tau β * x(D)` for any `D ⊆ H.cutAcross S`. -/
private theorem expect_increaseBotOn_le_weight (H : Hierarchy x₀ u₀ v₀ ε_η)
    {μ : Finset (Sym2 V) → ℝ} (hx₀ : IsHeldKarpFeasible x₀) (hmax : IsMaxEntropyDist H.E x₀ μ)
    (hβ : 0 ≤ β)
    {happyTop : Finset V → Finset V → Finset (Sym2 V) → Prop}
    {case3Pair : Finset V → Option (Finset V × Finset V)}
    {A' B' C' : Finset (Sym2 V)}
    {S : Finset V} (hS : S ∈ H.polygonCuts) (hne : S ≠ H.root) (hP : H.IsDegreeCut (H.parent S))
    (htop : TopSetupPropsFor H μ happyTop case3Pair A' B' C' S)
    {D : Finset (Sym2 V)} (hD : D ⊆ H.cutAcross S) :
    expect μ (increaseBotOn H μ β (paymentSetupOfTop H μ happyTop case3Pair) S D) ≤
      (1 + ε_η) * pConst * tau β * ∑ e ∈ D, x₀ e := by
  classical
  have h1 := expect_increaseBotOn_le_good_weight H hx₀ hmax hβ hS hne hP htop hD
  have hε_nn : 0 ≤ ε_η := hierarchy_epsEta_nonneg H hx₀
  have hcoeff : 0 ≤ (1 + ε_η) * pConst * tau β :=
    mul_nonneg (mul_nonneg (by linarith only [hε_nn]) pConst_pos.le) (tau_nonneg hβ)
  have hsub : ∑ e ∈ D.filter (IsGoodEdge H μ epsHalf), x₀ e ≤ ∑ e ∈ D, x₀ e :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun e _ _ => hx₀.2.2.1 e
  exact h1.trans (mul_le_mul_of_nonneg_left hsub hcoeff)

/-- Generic form of Lemma 7.8 for `paymentSetupOfTop H μ happyTop case3Pair`. -/
private theorem lemma_7_8_ofTop (H : Hierarchy x₀ u₀ v₀ ε_η) {μ : Finset (Sym2 V) → ℝ}
    (hx₀ : IsHeldKarpFeasible x₀) (hmax : IsMaxEntropyDist H.E x₀ μ)
    (hε : ε_η ≤ epsHalf ^ 2) (hβ : 0 ≤ β)
    (happyTop : Finset V → Finset V → Finset (Sym2 V) → Prop)
    (case3Pair : Finset V → Option (Finset V × Finset V))
    {S : Finset V} (hS : S ∈ H.polygonCuts) (hne : S ≠ H.root)
    (hP : H.IsDegreeCut (H.parent S))
    {A' B' C' : Finset (Sym2 V)} (hDP : IsDegreePartition H epsOneOne S A' B' C')
    (h528 : Theorem_5_28_For H μ A' B' C' S)
    (htop : TopSetupPropsFor H μ happyTop case3Pair A' B' C' S) :
    expect μ (increaseBotAcross H μ β (paymentSetupOfTop H μ happyTop case3Pair) S) ≤
      (1 + ε_η) * pConst * tau β *
        ((∑ e ∈ H.cutAcross S, x₀ e) - (1 / 4 - 6 * epsHalf)) := by
  classical
  set P := H.parent S
  set setup := paymentSetupOfTop H μ happyTop case3Pair
  have hScuts : S ∈ H.cuts := H.polygonCuts_subset hS
  have hS_child : S ∈ H.children P := (H.mem_children_iff hP.1).mpr ⟨hScuts, hne, rfl⟩
  have hε_nn : 0 ≤ ε_η := hierarchy_epsEta_nonneg H hx₀
  have hη_le : ε_η ≤ epsOneOne := by
    have h1 := epsOneOne_eq; have h2 := epsHalf_eq; nlinarith only [hε, h1, h2]
  have hsmall : 3 * epsOneOne + ε_η < 1 := by
    have h1 := epsOneOne_eq; have h2 := epsHalf_eq; nlinarith only [hε, h1, h2]
  have hcoeff_nn : 0 ≤ (1 + ε_η) * pConst * tau β :=
    mul_nonneg (mul_nonneg (by linarith only [hε_nn]) pConst_pos.le) (tau_nonneg hβ)
  have hrem := remark_5_20 H hx₀ hS hη_le hsmall hDP
  have hBal := hDP.toBalanced hx₀ hScuts hη_le
  -- Dispatch on the three cases of Theorem 5.28 (`thm:probabilistic`).
  by_cases hC1 : Thm528Case1 H μ S
  · -- **Case 1:** `δ→(S)` has at least `1/2 - ε_{1/2}` weight of bad edges.
    have htriv := expect_increaseBotOn_le_good_weight H hx₀ hmax hβ hS hne hP htop
      (subset_refl (H.cutAcross S))
    have hpart : (∑ e ∈ (H.cutAcross S).filter (IsGoodEdge H μ epsHalf), x₀ e) +
        (∑ e ∈ (H.cutAcross S).filter (fun e => ¬ IsGoodEdge H μ epsHalf e), x₀ e) =
        ∑ e ∈ H.cutAcross S, x₀ e :=
      sum_filter_add_sum_filter_not (H.cutAcross S) (IsGoodEdge H μ epsHalf) x₀
    have hbad_ge : (1 / 2 : ℝ) - epsHalf ≤
        ∑ e ∈ (H.cutAcross S).filter (fun e => ¬ IsGoodEdge H μ epsHalf e), x₀ e := by
      unfold Thm528Case1 at hC1
      exact hC1.trans_eq (sum_congr (filter_congr_decidable _ _ _) fun _ _ => rfl)
    have hgood_le : ∑ e ∈ (H.cutAcross S).filter (IsGoodEdge H μ epsHalf), x₀ e ≤
        (∑ e ∈ H.cutAcross S, x₀ e) - (1 / 4 - 6 * epsHalf) := by
      have heps := epsHalf_eq
      linarith only [hpart, hbad_ge, heps]
    exact htriv.trans (mul_le_mul_of_nonneg_left hgood_le hcoeff_nn)
  · by_cases hC2 : Thm528Case2 H μ A' B' C' S
    · -- **Case 2:** `δ→(S)` has a subset `D` of 2-1-1 good edges of weight `≥ 1/2 - ε_{1/2} - ε_η`.
      let D := (H.cutAcross S).filter (fun e => Is211GoodEdge H μ pConst A' B' C' S e)
      have hD_sub : D ⊆ H.cutAcross S := filter_subset _ _
      have hD_w : (1 / 2 : ℝ) - epsHalf - ε_η ≤ ∑ e ∈ D, x₀ e := by
        unfold Thm528Case2 at hC2
        exact hC2.trans_eq (sum_congr (filter_congr_decidable _ _ _) fun _ _ => rfl)
      -- Split `I_S→ ≤ I_S(D) + I_S(δ→(S) \ D)`.
      have hsplit : expect μ (increaseBotAcross H μ β setup S) ≤
          expect μ (increaseBotOn H μ β setup S D) +
          expect μ (increaseBotOn H μ β setup S (H.cutAcross S \ D)) := by
        have hpt : ∀ T, increaseBotAcross H μ β setup S T ≤
            increaseBotOn H μ β setup S D T +
            increaseBotOn H μ β setup S (H.cutAcross S \ D) T := fun T => by
          unfold increaseBotAcross
          conv_lhs => rw [← union_sdiff_of_subset hD_sub]
          exact increaseBotOn_union_le H μ β setup hx₀ S disjoint_sdiff_self_right T
        have h := sum_le_sum fun T (_ : T ∈ univ) => mul_le_mul_of_nonneg_left (hpt T) (hmax.1.1.1 T)
        simpa only [expect, mul_add, sum_add_distrib] using h
      -- Bound `E[I_S(D)] ≤ (1 + ε_η) * (1 / 2) * pConst * tau β * x(D)`.
      have hD_bound : expect μ (increaseBotOn H μ β setup S D) ≤
          (1 + ε_η) * pConst * tau β * ((∑ e ∈ D, x₀ e) / 2) := by
        have hD_cut : D ⊆ cut H.E S := hD_sub.trans (by unfold Hierarchy.cutAcross; exact sdiff_subset)
        have hpt_D : ∀ T, increaseBotOn H μ β setup S D T ≤
            (1 + ε_η) * ∑ e ∈ D, (if ¬ H.IsHappy S T then reduction H μ β setup T e else 0) := by
          intro T
          by_cases hH : H.IsHappy S T
          · have hLH := (H.isHappy_iff.mp hH).1
            have hRH := (H.isHappy_iff.mp hH).2
            unfold increaseBotOn
            simp [hH, hLH, hRH]
          · simp only [hH, not_false_eq_true, ↓reduceIte]
            have hnn : ∀ e ∈ D, 0 ≤ reduction H μ β setup T e :=
              fun e he => (cutAcross_reduction_props H hx₀ hβ hScuts hne hP htop (hD_sub he)).1 T
            have hA_nn : 0 ≤ reductionSum H μ β setup T (H.polyA S ∩ D) :=
              sum_nonneg fun e he => hnn e (mem_inter.mp he).2
            have hB_nn : 0 ≤ reductionSum H μ β setup T (H.polyB S ∩ D) :=
              sum_nonneg fun e he => hnn e (mem_inter.mp he).2
            have h1 : (if ¬ H.IsLeftHappy S T then reductionSum H μ β setup T (H.polyA S ∩ D) else 0) ≤
                reductionSum H μ β setup T (H.polyA S ∩ D) := by
              by_cases h : H.IsLeftHappy S T <;> simp [h, hA_nn]
            have h2 : (if ¬ H.IsRightHappy S T then reductionSum H μ β setup T (H.polyB S ∩ D) else 0) ≤
                reductionSum H μ β setup T (H.polyB S ∩ D) := by
              by_cases h : H.IsRightHappy S T <;> simp [h, hB_nn]
            have hmax_le :
                max (if ¬ H.IsLeftHappy S T then reductionSum H μ β setup T (H.polyA S ∩ D) else 0)
                    (if ¬ H.IsRightHappy S T then reductionSum H μ β setup T (H.polyB S ∩ D) else 0) ≤
                reductionSum H μ β setup T (H.polyA S ∩ D) +
                reductionSum H μ β setup T (H.polyB S ∩ D) :=
              max_le (by linarith only [h1, hB_nn]) (by linarith only [h2, hA_nn])
            have hsum_eq : reductionSum H μ β setup T (H.polyA S ∩ D) +
                reductionSum H μ β setup T (H.polyB S ∩ D) +
                reductionSum H μ β setup T (H.polyC S ∩ D) = reductionSum H μ β setup T D := by
              unfold reductionSum
              rw [← sum_union ((H.disjoint_polyA_polyB hS).mono inter_subset_left inter_subset_left),
                ← sum_union ((disjoint_union_left.mpr ⟨H.disjoint_polyA_polyC S, H.disjoint_polyB_polyC S⟩).mono
                  (by rw [← union_inter_distrib_right]; exact inter_subset_left) inter_subset_left),
                ← union_inter_distrib_right, ← union_inter_distrib_right,
                ← H.cut_eq_polyA_union_polyB_union_polyC hS, inter_eq_right.mpr hD_cut]
            unfold increaseBotOn
            simp only [hH, not_false_eq_true, ↓reduceIte]
            change _ ≤ (1 + ε_η) * reductionSum H μ β setup T D
            exact mul_le_mul_of_nonneg_left (by linarith only [hmax_le, hsum_eq])
              (by linarith only [hε_nn])
        -- For each `e ∈ D`, `E_μ[1_{¬ happy} * r_e] ≤ (1 / 2) * pConst * tau β * x₀ e`.
        have hedge_bound : ∀ e ∈ D,
            expect μ (fun T => if ¬ H.IsHappy S T then reduction H μ β setup T e else 0) ≤
              (1 / 2 : ℝ) * pConst * tau β * x₀ e := by
          intro e he
          have ⟨heAc, he211⟩ := mem_filter.mp he
          rw [hierarchy_cutAcross_eq_biUnion H hScuts hne, mem_biUnion] at heAc
          rcases heAc with ⟨u, hu_sdiff, he_bun⟩
          rcases mem_sdiff.mp hu_sdiff with ⟨hu_child, hu_neS⟩
          have hSu : S ≠ u := fun h => hu_neS (mem_singleton.mpr h.symm)
          by_cases hgood : IsGoodTopBundle H μ epsHalf S u
          · have h211_u : Is211Good H μ pConst A' B' C' S u :=
              (is211GoodEdge_iff_of_mem_topBundle H μ pConst A' B' C' hP.1 hS_child hu_child hSu
                he_bun).mp he211
            have ⟨_, hr2, _, hp2⟩ :=
              redTop_props_of_setup H (htop.top_prob u hu_child hSu.symm hgood)
            have hpt_e : ∀ T,
                (if ¬ H.IsHappy S T then reduction H μ β setup T e else 0) ≤
                  (1 / 2) * tau β * x₀ e * setup.redTop u S T := by
              intro T
              by_cases hH : H.IsHappy S T
              · simp only [hH, not_true_eq_false, ↓reduceIte]
                exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (tau_nonneg hβ))
                  (hx₀.2.2.1 e)) (hr2 T).1
              · simp only [hH, not_false_eq_true, ↓reduceIte]
                rw [reduction_of_mem_topBundle_good H μ β setup T hP hS_child hu_child hSu hgood he_bun]
                have hred0 : setup.redTop S u T = 0 := by
                  by_contra hne0
                  have hpred : randEventOfPred (topRedEvent happyTop case3Pair S u) T ≠ 0 :=
                    subsampleEvent_ne_zero_imp hne0
                  have htred : topRedEvent happyTop case3Pair S u T := by
                    by_contra hnot
                    exact hpred (by simp [randEventOfPred, hnot])
                  have h211T := htop.happy211 u hu_child hSu.symm hgood h211_u T
                    (topRedEvent_imp_happyTop htred)
                  exact hH (hrem.2.2 u T h211T)
                rw [hred0, zero_add]
            calc
              expect μ (fun T => if ¬ H.IsHappy S T then reduction H μ β setup T e else 0)
                  ≤ expect μ (fun T => (1 / 2) * tau β * x₀ e * setup.redTop u S T) :=
                    sum_le_sum fun T _ => mul_le_mul_of_nonneg_left (hpt_e T) (hmax.1.1.1 T)
              _ = (1 / 2) * tau β * x₀ e * randProb μ (setup.redTop u S) := by
                    simp only [expect, randProb, mul_sum]
                    refine sum_congr rfl fun T _ => by ring
              _ = (1 / 2 : ℝ) * pConst * tau β * x₀ e := by rw [hp2]; ring
          · have hnge : ¬ IsGoodEdge H μ epsHalf e := fun hg =>
              hgood ((isGoodEdge_iff_of_mem_topBundle H μ epsHalf hP hS_child hu_child hSu he_bun).mp hg)
            have h0 : expect μ (fun T => if ¬ H.IsHappy S T then reduction H μ β setup T e else 0) = 0 := by
              simp [expect, reduction_of_not_isGoodEdge H μ β setup _ hnge]
            rw [h0]
            exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) pConst_pos.le) (tau_nonneg hβ))
              (hx₀.2.2.1 e)
        calc
          expect μ (increaseBotOn H μ β setup S D)
              ≤ expect μ (fun T => (1 + ε_η) * ∑ e ∈ D,
                  if ¬ H.IsHappy S T then reduction H μ β setup T e else 0) :=
                sum_le_sum fun T _ => mul_le_mul_of_nonneg_left (hpt_D T) (hmax.1.1.1 T)
          _ = (1 + ε_η) * ∑ e ∈ D,
                expect μ (fun T => if ¬ H.IsHappy S T then reduction H μ β setup T e else 0) := by
                simp only [expect, mul_sum]
                rw [sum_comm]
                refine sum_congr rfl fun e _ => ?_
                refine sum_congr rfl fun T _ => by
                  by_cases hH : H.IsHappy S T
                  · simp [hH]
                  · simp only [hH, not_false_eq_true, ↓reduceIte]; ring
          _ ≤ (1 + ε_η) * ∑ e ∈ D, (1 / 2 : ℝ) * pConst * tau β * x₀ e :=
                mul_le_mul_of_nonneg_left (sum_le_sum fun e he => hedge_bound e he)
                  (by linarith only [hε_nn])
          _ = (1 + ε_η) * pConst * tau β * ((∑ e ∈ D, x₀ e) / 2) := by
                rw [← mul_sum]; ring
      have hrest := expect_increaseBotOn_le_weight H hx₀ hmax hβ hS hne hP htop
        (sdiff_subset : H.cutAcross S \ D ⊆ H.cutAcross S)
      have hsum_split : (∑ e ∈ D, x₀ e) + ∑ e ∈ H.cutAcross S \ D, x₀ e = ∑ e ∈ H.cutAcross S, x₀ e := by
        rw [← sum_union disjoint_sdiff_self_right, union_sdiff_of_subset hD_sub]
      have hfinal_w : (∑ e ∈ D, x₀ e) / 2 + ∑ e ∈ H.cutAcross S \ D, x₀ e ≤
          (∑ e ∈ H.cutAcross S, x₀ e) - (1 / 4 - 6 * epsHalf) := by
        have heps := epsHalf_eq
        nlinarith only [hsum_split, hD_w, hε, heps]
      have hcomb := add_le_add hD_bound hrest
      have hrhs_eq :
          (1 + ε_η) * pConst * tau β * ((∑ e ∈ D, x₀ e) / 2) +
          (1 + ε_η) * pConst * tau β * ∑ e ∈ H.cutAcross S \ D, x₀ e =
          (1 + ε_η) * pConst * tau β * ((∑ e ∈ D, x₀ e) / 2 + ∑ e ∈ H.cutAcross S \ D, x₀ e) := by
        ring
      exact hsplit.trans (hcomb.trans (hrhs_eq ▸ mul_le_mul_of_nonneg_left hfinal_w hcoeff_nn))
    · -- **Case 3:** Neither Case 1 nor Case 2 holds; Theorem 5.28 gives a Case-3 pair `(v, w)`
      -- with shared reduction event `setup.redTop S v = setup.redTop S w`.
      have hex3 : ∃ v w, IsCase3PairFor H μ A' B' S v w := by
        rcases h528 with h1 | h2 | h3
        · exact absurd h1 hC1
        · exact absurd h2 hC2
        · exact h3
      obtain ⟨v, w, hpair_eq, hpair_spec⟩ := htop.case3_spec hC1 hC2 hex3
      rcases hpair_spec with ⟨hv_child, hw_child, hvS, hwS, hvw, hv_half, hw_half,
        hv_good, hw_good, hcross, _⟩
      -- Orient `(u₁, u₂)` from `{v, w}` and `(A'', B'')` from `{A', B'}` so `A'' ⊆ A`, `B'' ⊆ B`,
      -- `x(topBundle S u₁ ∩ B'') ≤ epsHalf`, `x(topBundle S u₂ ∩ A'') ≤ epsHalf`.
      have horient : ∃ u₁ u₂ A'' B'',
          u₁ ∈ H.children P ∧ u₂ ∈ H.children P ∧ u₁ ≠ S ∧ u₂ ≠ S ∧
          IsHalfEdge H epsHalf S u₁ ∧ IsHalfEdge H epsHalf S u₂ ∧
          IsGoodTopBundle H μ epsHalf S u₁ ∧ IsGoodTopBundle H μ epsHalf S u₂ ∧
          setup.redTop S u₁ = setup.redTop S u₂ ∧
          IsBalancedCutPartition H epsOneOne S A'' B'' C' ∧
          A'' ⊆ H.polyA S ∧ B'' ⊆ H.polyB S ∧
          ∑ e ∈ H.topBundle S u₁ ∩ B'', x₀ e ≤ epsHalf ∧
          ∑ e ∈ H.topBundle S u₂ ∩ A'', x₀ e ≤ epsHalf := by
        have hshared : setup.redTop S v = setup.redTop S w :=
          redTop_case3_eq_ofComponents μ (maxFlowEvent H μ) happyTop case3Pair
            (canonicalMatchAmt H μ) hpair_eq
        rcases hrem.1 with ⟨hA'_sub, hB'_sub⟩ | ⟨hA'_sub, hB'_sub⟩
        · rcases hcross with ⟨hvB, hwA⟩ | ⟨hvA, hwB⟩
          · exact ⟨v, w, A', B', hv_child, hw_child, hvS, hwS, hv_half, hw_half, hv_good, hw_good,
              hshared, hBal, hA'_sub, hB'_sub, hvB, hwA⟩
          · exact ⟨w, v, A', B', hw_child, hv_child, hwS, hvS, hw_half, hv_half, hw_good, hv_good,
              hshared.symm, hBal, hA'_sub, hB'_sub, hwB, hvA⟩
        · have hBal_swap : IsBalancedCutPartition H epsOneOne S B' A' C' :=
            ⟨hBal.B_subset, hBal.A_subset, hBal.C_subset, hBal.disjoint_AB.symm,
             hBal.disjoint_BC, hBal.disjoint_AC, by rw [union_comm B' A', hBal.union_eq],
             hBal.weight_B_ge, hBal.weight_A_ge⟩
          rcases hcross with ⟨hvB, hwA⟩ | ⟨hvA, hwB⟩
          · exact ⟨w, v, B', A', hw_child, hv_child, hwS, hvS, hw_half, hv_half, hw_good, hv_good,
              hshared.symm, hBal_swap, hB'_sub, hA'_sub, hwA, hvB⟩
          · exact ⟨v, w, B', A', hv_child, hw_child, hvS, hwS, hv_half, hw_half, hv_good, hw_good,
              hshared, hBal_swap, hB'_sub, hA'_sub, hvA, hwB⟩
      obtain ⟨u₁, u₂, A'', B'', hu₁_c, hu₂_c, hu₁S, hu₂S, hu₁_half, hu₂_half,
        hu₁_good, hu₂_good, hred_eq, hBal'', hA''_sub, hB''_sub, hu₁_B'', hu₂_A''⟩ := horient
      let e₁ := H.topBundle S u₁
      let e₂ := H.topBundle S u₂
      let DA := e₁ ∩ H.polyA S
      let DB := e₂ ∩ H.polyB S
      let D := DA ∪ DB
      have he₁_ac : e₁ ⊆ H.cutAcross S := by
        rw [hierarchy_cutAcross_eq_biUnion H hScuts hne]
        exact subset_biUnion_of_mem (u := fun u => H.topBundle S u)
          (mem_sdiff.mpr ⟨hu₁_c, fun h => hu₁S (mem_singleton.mp h)⟩)
      have he₂_ac : e₂ ⊆ H.cutAcross S := by
        rw [hierarchy_cutAcross_eq_biUnion H hScuts hne]
        exact subset_biUnion_of_mem (u := fun u => H.topBundle S u)
          (mem_sdiff.mpr ⟨hu₂_c, fun h => hu₂S (mem_singleton.mp h)⟩)
      have hD_sub : D ⊆ H.cutAcross S :=
        union_subset (inter_subset_left.trans he₁_ac) (inter_subset_left.trans he₂_ac)
      have hdisj_DADB : Disjoint DA DB :=
        (H.disjoint_polyA_polyB hS).mono inter_subset_right inter_subset_right
      have hAD_eq : H.polyA S ∩ D = DA := by
        ext e; simp only [D, DA, DB, mem_inter, mem_union]
        constructor
        · rintro ⟨heA, ⟨he1, _⟩ | ⟨_, heB⟩⟩
          · exact ⟨he1, heA⟩
          · exact absurd heB (disjoint_left.mp (H.disjoint_polyA_polyB hS) heA)
        · rintro ⟨he1, heA⟩; exact ⟨heA, Or.inl ⟨he1, heA⟩⟩
      have hBD_eq : H.polyB S ∩ D = DB := by
        ext e; simp only [D, DA, DB, mem_inter, mem_union]
        constructor
        · rintro ⟨heB, ⟨_, heA⟩ | ⟨he2, _⟩⟩
          · exact absurd heB (disjoint_left.mp (H.disjoint_polyA_polyB hS) heA)
          · exact ⟨he2, heB⟩
        · rintro ⟨he2, heB⟩; exact ⟨heB, Or.inr ⟨he2, heB⟩⟩
      have hCD_eq : H.polyC S ∩ D = ∅ := by
        rw [eq_empty_iff_forall_notMem]
        intro e he
        rcases mem_inter.mp he with ⟨heC, heD⟩
        rcases mem_union.mp heD with he1 | he2
        · exact disjoint_left.mp (H.disjoint_polyA_polyC S) (mem_inter.mp he1).2 heC
        · exact disjoint_left.mp (H.disjoint_polyB_polyC S) (mem_inter.mp he2).2 heC
      -- Weight bounds on `DA` and `DB` (using `A'' ⊆ A, B'' ⊆ B` and `x(C') ≤ 2 ε_{1/1} + ε_η`).
      have hC'_w : ∑ e ∈ C', x₀ e ≤ 2 * epsOneOne + ε_η := hBal''.weight_C_le hScuts
      have he₁_cut : e₁ ⊆ cut H.E S :=
        he₁_ac.trans (by unfold Hierarchy.cutAcross; exact sdiff_subset)
      have he₂_cut : e₂ ⊆ cut H.E S :=
        he₂_ac.trans (by unfold Hierarchy.cutAcross; exact sdiff_subset)
      have he₁_split : ∑ e ∈ e₁, x₀ e =
          (∑ e ∈ e₁ ∩ A'', x₀ e) + (∑ e ∈ e₁ ∩ B'', x₀ e) + ∑ e ∈ e₁ ∩ C', x₀ e := by
        rw [← sum_union (hBal''.disjoint_AB.mono inter_subset_right inter_subset_right),
          ← sum_union ((disjoint_union_left.mpr ⟨hBal''.disjoint_AC, hBal''.disjoint_BC⟩).mono
            (by rw [← inter_union_distrib_left]; exact inter_subset_right) inter_subset_right),
          ← inter_union_distrib_left, ← inter_union_distrib_left, hBal''.union_eq,
          inter_eq_left.mpr he₁_cut]
      have he₂_split : ∑ e ∈ e₂, x₀ e =
          (∑ e ∈ e₂ ∩ A'', x₀ e) + (∑ e ∈ e₂ ∩ B'', x₀ e) + ∑ e ∈ e₂ ∩ C', x₀ e := by
        rw [← sum_union (hBal''.disjoint_AB.mono inter_subset_right inter_subset_right),
          ← sum_union ((disjoint_union_left.mpr ⟨hBal''.disjoint_AC, hBal''.disjoint_BC⟩).mono
            (by rw [← inter_union_distrib_left]; exact inter_subset_right) inter_subset_right),
          ← inter_union_distrib_left, ← inter_union_distrib_left, hBal''.union_eq,
          inter_eq_left.mpr he₂_cut]
      have hDA_lo : 1 / 2 - 2 * epsHalf - 2 * epsOneOne - ε_η ≤ ∑ e ∈ DA, x₀ e := by
        have h1 : ∑ e ∈ e₁ ∩ A'', x₀ e ≤ ∑ e ∈ DA, x₀ e :=
          sum_le_sum_of_subset_of_nonneg (inter_subset_inter_left hA''_sub) fun e _ _ => hx₀.2.2.1 e
        have h2 : ∑ e ∈ e₁ ∩ C', x₀ e ≤ 2 * epsOneOne + ε_η :=
          (sum_le_sum_of_subset_of_nonneg inter_subset_right fun e _ _ => hx₀.2.2.1 e).trans hC'_w
        have hhalf := (abs_le.mp hu₁_half).1
        unfold Hierarchy.bundleWeight at hhalf
        linarith only [he₁_split, h1, h2, hu₁_B'', hhalf]
      have hDB_lo : 1 / 2 - 2 * epsHalf - 2 * epsOneOne - ε_η ≤ ∑ e ∈ DB, x₀ e := by
        have h1 : ∑ e ∈ e₂ ∩ B'', x₀ e ≤ ∑ e ∈ DB, x₀ e :=
          sum_le_sum_of_subset_of_nonneg (inter_subset_inter_left hB''_sub) fun e _ _ => hx₀.2.2.1 e
        have h2 : ∑ e ∈ e₂ ∩ C', x₀ e ≤ 2 * epsOneOne + ε_η :=
          (sum_le_sum_of_subset_of_nonneg inter_subset_right fun e _ _ => hx₀.2.2.1 e).trans hC'_w
        have hhalf := (abs_le.mp hu₂_half).1
        unfold Hierarchy.bundleWeight at hhalf
        linarith only [he₂_split, h1, h2, hu₂_A'', hhalf]
      have hDA_hi : ∑ e ∈ DA, x₀ e ≤ 1 / 2 + epsHalf := by
        have h1 : ∑ e ∈ DA, x₀ e ≤ ∑ e ∈ e₁, x₀ e :=
          sum_le_sum_of_subset_of_nonneg inter_subset_left fun e _ _ => hx₀.2.2.1 e
        have hhalf := (abs_le.mp hu₁_half).2
        unfold Hierarchy.bundleWeight at hhalf
        linarith only [h1, hhalf]
      have hDB_hi : ∑ e ∈ DB, x₀ e ≤ 1 / 2 + epsHalf := by
        have h1 : ∑ e ∈ DB, x₀ e ≤ ∑ e ∈ e₂, x₀ e :=
          sum_le_sum_of_subset_of_nonneg inter_subset_left fun e _ _ => hx₀.2.2.1 e
        have hhalf := (abs_le.mp hu₂_half).2
        unfold Hierarchy.bundleWeight at hhalf
        linarith only [h1, hhalf]
      -- Bound `E[I_S(D)] ≤ (1 + ε_η) * (3 / 2) * pConst * tau β * max(x(DA), x(DB))`.
      let M := max (∑ e ∈ DA, x₀ e) (∑ e ∈ DB, x₀ e)
      have ⟨hr0, hr1, hp0, hp1⟩ :=
        redTop_props_of_setup H (htop.top_prob u₁ hu₁_c hu₁S hu₁_good)
      have ⟨_, hr2, _, hp2⟩ :=
        redTop_props_of_setup H (htop.top_prob u₂ hu₂_c hu₂S hu₂_good)
      have hD_bound : expect μ (increaseBotOn H μ β setup S D) ≤
          (1 + ε_η) * pConst * tau β * ((3 / 2 : ℝ) * M) := by
        have hpt_D : ∀ T, increaseBotOn H μ β setup S D T ≤
            (1 + ε_η) * ((1 / 2) * tau β * M *
              (setup.redTop S u₁ T + setup.redTop u₁ S T + setup.redTop u₂ S T)) := by
          intro T
          have hrA_eq : reductionSum H μ β setup T (H.polyA S ∩ D) =
              (1 / 2) * tau β * (∑ e ∈ DA, x₀ e) * (setup.redTop S u₁ T + setup.redTop u₁ S T) := by
            rw [hAD_eq]
            unfold reductionSum
            have hcongr : ∑ e ∈ DA, reduction H μ β setup T e =
                ∑ e ∈ DA, (1 / 2) * tau β * x₀ e * (setup.redTop S u₁ T + setup.redTop u₁ S T) :=
              sum_congr rfl fun e he =>
                reduction_of_mem_topBundle_good H μ β setup T hP hS_child hu₁_c hu₁S.symm hu₁_good
                  (mem_inter.mp he).1
            rw [hcongr, ← sum_mul, ← mul_sum]
          have hrB_eq : reductionSum H μ β setup T (H.polyB S ∩ D) =
              (1 / 2) * tau β * (∑ e ∈ DB, x₀ e) * (setup.redTop S u₁ T + setup.redTop u₂ S T) := by
            rw [hBD_eq]
            unfold reductionSum
            have hcongr : ∑ e ∈ DB, reduction H μ β setup T e =
                ∑ e ∈ DB, (1 / 2) * tau β * x₀ e * (setup.redTop S u₁ T + setup.redTop u₂ S T) :=
              sum_congr rfl fun e he => by
                rw [reduction_of_mem_topBundle_good H μ β setup T hP hS_child hu₂_c hu₂S.symm hu₂_good
                  (mem_inter.mp he).1, hred_eq]
            rw [hcongr, ← sum_mul, ← mul_sum]
          have hrC_eq : reductionSum H μ β setup T (H.polyC S ∩ D) = 0 := by
            rw [hCD_eq]; simp [reductionSum]
          have hM_nn : 0 ≤ M := le_max_of_le_left (sum_nonneg fun e _ => hx₀.2.2.1 e)
          have hR_nn : 0 ≤ setup.redTop S u₁ T + setup.redTop u₁ S T + setup.redTop u₂ S T :=
            add_nonneg (add_nonneg (hr0 T).1 (hr1 T).1) (hr2 T).1
          have hRHS_nn : 0 ≤ (1 / 2) * tau β * M *
              (setup.redTop S u₁ T + setup.redTop u₁ S T + setup.redTop u₂ S T) :=
            mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (tau_nonneg hβ)) hM_nn) hR_nn
          have hA_le : (if ¬ H.IsLeftHappy S T then reductionSum H μ β setup T (H.polyA S ∩ D) else 0) ≤
              (1 / 2) * tau β * M * (setup.redTop S u₁ T + setup.redTop u₁ S T + setup.redTop u₂ S T) := by
            by_cases h : H.IsLeftHappy S T
            · simp only [h, not_true_eq_false, ↓reduceIte]; exact hRHS_nn
            · simp only [h, not_false_eq_true, ↓reduceIte, hrA_eq]
              have h1 : (1 / 2) * tau β * (∑ e ∈ DA, x₀ e) ≤ (1 / 2) * tau β * M :=
                mul_le_mul_of_nonneg_left (le_max_left _ _) (mul_nonneg (by norm_num) (tau_nonneg hβ))
              have h2 : setup.redTop S u₁ T + setup.redTop u₁ S T ≤
                  setup.redTop S u₁ T + setup.redTop u₁ S T + setup.redTop u₂ S T :=
                le_add_of_nonneg_right (hr2 T).1
              exact mul_le_mul h1 h2 (add_nonneg (hr0 T).1 (hr1 T).1)
                (mul_nonneg (mul_nonneg (by norm_num) (tau_nonneg hβ)) hM_nn)
          have hB_le : (if ¬ H.IsRightHappy S T then reductionSum H μ β setup T (H.polyB S ∩ D) else 0) ≤
              (1 / 2) * tau β * M * (setup.redTop S u₁ T + setup.redTop u₁ S T + setup.redTop u₂ S T) := by
            by_cases h : H.IsRightHappy S T
            · simp only [h, not_true_eq_false, ↓reduceIte]; exact hRHS_nn
            · simp only [h, not_false_eq_true, ↓reduceIte, hrB_eq]
              have h1 : (1 / 2) * tau β * (∑ e ∈ DB, x₀ e) ≤ (1 / 2) * tau β * M :=
                mul_le_mul_of_nonneg_left (le_max_right _ _) (mul_nonneg (by norm_num) (tau_nonneg hβ))
              have h2 : setup.redTop S u₁ T + setup.redTop u₂ S T ≤
                  setup.redTop S u₁ T + setup.redTop u₁ S T + setup.redTop u₂ S T := by
                linarith only [(hr1 T).1]
              exact mul_le_mul h1 h2 (add_nonneg (hr0 T).1 (hr2 T).1)
                (mul_nonneg (mul_nonneg (by norm_num) (tau_nonneg hβ)) hM_nn)
          unfold increaseBotOn
          rw [hrC_eq, ite_self, add_zero]
          exact mul_le_mul_of_nonneg_left (max_le hA_le hB_le) (by linarith only [hε_nn])
        calc
          expect μ (increaseBotOn H μ β setup S D)
              ≤ expect μ (fun T => (1 + ε_η) * ((1 / 2) * tau β * M *
                  (setup.redTop S u₁ T + setup.redTop u₁ S T + setup.redTop u₂ S T))) :=
                sum_le_sum fun T _ => mul_le_mul_of_nonneg_left (hpt_D T) (hmax.1.1.1 T)
          _ = (1 + ε_η) * (1 / 2) * tau β * M *
                (randProb μ (setup.redTop S u₁) + randProb μ (setup.redTop u₁ S) +
                  randProb μ (setup.redTop u₂ S)) := by
                simp only [expect, randProb, mul_add, sum_add_distrib, mul_sum]
                congr 1
                · congr 1 <;> refine sum_congr rfl fun T _ => by ring
                · refine sum_congr rfl fun T _ => by ring
          _ = (1 + ε_η) * pConst * tau β * ((3 / 2 : ℝ) * M) := by
                rw [hp0, hp1, hp2]; ring
      -- Combine with `H.cutAcross S \ D`.
      have hsplit : expect μ (increaseBotAcross H μ β setup S) ≤
          expect μ (increaseBotOn H μ β setup S D) +
          expect μ (increaseBotOn H μ β setup S (H.cutAcross S \ D)) := by
        have hpt : ∀ T, increaseBotAcross H μ β setup S T ≤
            increaseBotOn H μ β setup S D T +
            increaseBotOn H μ β setup S (H.cutAcross S \ D) T := fun T => by
          unfold increaseBotAcross
          conv_lhs => rw [← union_sdiff_of_subset hD_sub]
          exact increaseBotOn_union_le H μ β setup hx₀ S disjoint_sdiff_self_right T
        have h := sum_le_sum fun T (_ : T ∈ univ) => mul_le_mul_of_nonneg_left (hpt T) (hmax.1.1.1 T)
        simpa only [expect, mul_add, sum_add_distrib] using h
      have hrest := expect_increaseBotOn_le_weight H hx₀ hmax hβ hS hne hP htop
        (sdiff_subset : H.cutAcross S \ D ⊆ H.cutAcross S)
      have hsum_split : (∑ e ∈ D, x₀ e) + ∑ e ∈ H.cutAcross S \ D, x₀ e = ∑ e ∈ H.cutAcross S, x₀ e := by
        rw [← sum_union disjoint_sdiff_self_right, union_sdiff_of_subset hD_sub]
      have hD_w_eq : ∑ e ∈ D, x₀ e = (∑ e ∈ DA, x₀ e) + ∑ e ∈ DB, x₀ e := sum_union hdisj_DADB
      have hM_le : M ≤ 1 / 2 + epsHalf := max_le hDA_hi hDB_hi
      have hM_add_min : M + (1 / 2 - 2 * epsHalf - 2 * epsOneOne - ε_η) ≤ ∑ e ∈ D, x₀ e := by
        rw [hD_w_eq]
        by_cases hAB : ∑ e ∈ DB, x₀ e ≤ ∑ e ∈ DA, x₀ e
        · have hMeq : M = ∑ e ∈ DA, x₀ e := max_eq_left hAB
          linarith only [hMeq, hDB_lo]
        · have hMeq : M = ∑ e ∈ DB, x₀ e := max_eq_right (le_of_not_ge hAB)
          linarith only [hMeq, hDA_lo]
      have hfinal_w : (3 / 2 : ℝ) * M + ∑ e ∈ H.cutAcross S \ D, x₀ e ≤
          (∑ e ∈ H.cutAcross S, x₀ e) - (1 / 4 - 6 * epsHalf) := by
        have h1 := epsOneOne_eq; have h2 := epsHalf_eq
        nlinarith only [hsum_split, hM_le, hM_add_min, hε, h1, h2]
      have hcomb := add_le_add hD_bound hrest
      have hrhs_eq :
          (1 + ε_η) * pConst * tau β * ((3 / 2 : ℝ) * M) +
          (1 + ε_η) * pConst * tau β * ∑ e ∈ H.cutAcross S \ D, x₀ e =
          (1 + ε_η) * pConst * tau β * ((3 / 2 : ℝ) * M + ∑ e ∈ H.cutAcross S \ D, x₀ e) := by
        ring
      exact hsplit.trans (hcomb.trans (hrhs_eq ▸ mul_le_mul_of_nonneg_left hfinal_w hcoeff_nn))

/-- **Lemma 7.8** (`lem:BT`, `payment.tex:720–811`):
Let `S ∈ ℋ` be a polygon cut with degree-cut parent `P = H.parent S`, and suppose `ε_η ≤ 10⁻¹⁰`
and `0 ≤ β`. Assuming the conclusion of Theorem 5.28 (`thm:probabilistic`) for `S`,
`IsProbCase1 H μ S ∨ IsProbCase2 H μ S ∨ IsProbCase3 H μ S`,
we have for the concrete Section 7 payment setup `paymentSetup H μ`:
`E[I_S→] ≤ (1 + ε_η) p τ (x(δ→(S)) - (1 / 4 - 6 ε_{1/2}))`.

Departure from the paper: in Case 3 (`payment.tex:758–768`), we distinguish the degree
partitioning `(A', B', C')` (from Theorem 5.28) from the polygon partitioning `(A, B, C)` using
Remark 5.20 (`remark_5_20`), losing `-2 ε_{1/1}` from `x(C') ≤ 2 ε_{1/1} + ε_η`; the bound still
holds with margin. See `corrections/paper.md`, "Lemma 7.8, the two partitions in Case 3". -/
theorem lemma_7_8 (H : Hierarchy x₀ u₀ v₀ ε_η) {μ : Finset (Sym2 V) → ℝ}
    (hx₀ : IsHeldKarpFeasible x₀) (hmax : IsMaxEntropyDist H.E x₀ μ)
    (hε : ε_η ≤ 1 / 10 ^ 10) (hβ : 0 ≤ β)
    {S : Finset V} (hS : S ∈ H.polygonCuts) (hne : S ≠ H.root)
    (hP : H.IsDegreeCut (H.parent S))
    (h528 : IsProbCase1 H μ S ∨ IsProbCase2 H μ S ∨ IsProbCase3 H μ S) :
    expect μ (increaseBotAcross H μ β (paymentSetup H μ) S) ≤
      (1 + ε_η) * pConst * tau β *
        ((∑ e ∈ H.cutAcross S, x₀ e) - (1 / 4 - 6 * epsHalf)) := by
  classical
  have hScuts : S ∈ H.cuts := H.polygonCuts_subset hS
  have hS_child : S ∈ H.children (H.parent S) := (H.mem_children_iff hP.1).mpr ⟨hScuts, hne, rfl⟩
  have hdp : HasDegreePartition H S := hasDegreePartition_of_isPolygonCut H hε hS
  set A' := (degPartition H S).1
  set B' := (degPartition H S).2.1
  set C' := (degPartition H S).2.2
  have hDP : IsDegreePartition H epsOneOne S A' B' C' := degPartition_spec hdp
  have hC1_iff : IsProbCase1 H μ S ↔ Thm528Case1 H μ S := by
    unfold IsProbCase1 ProbCase1For Thm528Case1
    rw [cutAcross_sdiff_goodEdges_eq_filter_isBadEdge]
    have hfilt : (H.cutAcross S).filter (IsBadEdge H μ epsHalf) =
        @Finset.filter _ (fun e => ¬ IsGoodEdge H μ epsHalf e)
          (Classical.decPred _) (H.cutAcross S) := by
      ext e
      simp only [mem_filter, IsBadEdge]
      constructor
      · rintro ⟨he, _, hng⟩; exact ⟨he, hng⟩
      · rintro ⟨he, hng⟩
        have heE : e ∈ H.E := Finset.filter_subset _ _ (mem_sdiff.mp he).1
        exact ⟨he, heE, hng⟩
    rw [hfilt]
  have hC2_iff : IsProbCase2 H μ S ↔ Thm528Case2 H μ A' B' C' S := by
    unfold IsProbCase2 ProbCase2For Thm528Case2
    have hsum : ∑ e ∈ (H.cutAcross S).filter (Is211GoodEdge H μ pConst A' B' C' S), x₀ e =
        ∑ e ∈ @Finset.filter _ (fun e => Is211GoodEdge H μ pConst A' B' C' S e)
          (Classical.decPred _) (H.cutAcross S), x₀ e :=
      sum_congr (filter_congr_decidable _ _ _) fun _ _ => rfl
    constructor
    · rintro ⟨_, h⟩; exact h.trans_eq hsum
    · intro h; exact ⟨hdp, h.trans_eq hsum.symm⟩
  have h3_of_pair : ¬ IsProbCase1 H μ S → ∀ v w,
      ProbCase3PairFor H μ epsHalf pConst A' B' S v w → IsCase3PairFor H μ A' B' S v w := by
    intro hnc1 v w ⟨hv, hvS, hw, hwS, hvw, hhv, hhw, hB, hA, h222⟩
    have hgv := isGoodTopBundle_of_not_probCase1For H μ hx₀ hP hS_child hv hvS.symm hnc1
    have hgw := isGoodTopBundle_of_not_probCase1For H μ hx₀ hP hS_child hw hwS.symm hnc1
    exact ⟨hv, hw, hvS, hwS, hvw, hhv, hhw, hgv, hgw, Or.inl ⟨hB, hA⟩, h222⟩
  have h528' : Theorem_5_28_For H μ A' B' C' S := by
    by_cases h1 : IsProbCase1 H μ S
    · exact Or.inl (hC1_iff.mp h1)
    · rcases h528 with h1' | h2 | ⟨v, w, _, hpair⟩
      · exact absurd h1' h1
      · exact Or.inr (Or.inl (hC2_iff.mp h2))
      · exact Or.inr (Or.inr ⟨v, w, h3_of_pair h1 v w hpair⟩)
  have htop : TopSetupPropsFor H μ (topHappy H μ) (case3Pair H μ) A' B' C' S := by
    refine ⟨?_, ?_, ?_⟩
    · intro u hu huS hgood
      exact ⟨prob_topRedEvent_paymentSetup_ge H hx₀ hmax hε hP.1 hP hS_child hu huS.symm hgood,
        prob_topRedEvent_paymentSetup_ge H hx₀ hmax hε hP.1 hP hu hS_child huS
          ((isGoodTopBundle_comm H μ epsHalf S u).mp hgood)⟩
    · intro u _ _ hgood h211 T hT
      exact (topHappy_iff_is211Happy H μ hgood hdp h211).mp hT
    · intro hnc1 hnc2 _
      have hnc1' : ¬ IsProbCase1 H μ S := mt hC1_iff.mp hnc1
      have hnc2' : ¬ IsProbCase2 H μ S := mt hC2_iff.mp hnc2
      have hc3 : IsProbCase3 H μ S := by
        rcases h528 with h1 | h2 | h3
        · exact absurd h1 hnc1'
        · exact absurd h2 hnc2'
        · exact h3
      have hsome : (case3Pair H μ S).isSome :=
        (case3Pair_isSome_iff H μ S).mpr ⟨hnc1', hnc2', hc3⟩
      obtain ⟨⟨v, w⟩, hcp⟩ := Option.isSome_iff_exists.mp hsome
      have hsp := (case3Pair_spec H μ hcp).2.2
      exact ⟨v, w, hcp, h3_of_pair hnc1' v w hsp.2⟩
  exact lemma_7_8_ofTop H hx₀ hmax (epsEta_le_epsHalf_sq hε) hβ (topHappy H μ) (case3Pair H μ)
    hS hne hP hDP h528' htop

end DegreeParent

end -- public section

end MetricTSP
