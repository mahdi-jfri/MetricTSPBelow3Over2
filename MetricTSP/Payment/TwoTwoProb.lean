module

public import MetricTSP.Payment.Defs
public import MetricTSP.MaxFlow.Event

import MetricTSP.Payment.Basic
import MetricTSP.Hierarchy.Basic
import MetricTSP.Cuts.Basic
import MetricTSP.Prelim.RandomSpanningTrees
import MetricTSP.Prelim.StronglyRayleigh
import MetricTSP.Prelim.BernoulliBounds
import MetricTSP.Gurvits.UpDownTruncation
import MetricTSP.Gurvits.CondCount
import MetricTSP.MaxFlow.SRBounds
import MetricTSP.MaxFlow.Corollaries510_511
import MetricTSP.Cited.Proofs.Fact211
import MetricTSP.Cited.Proofs.Hoeffding
import MetricTSP.Cited.Proofs.Hurwitz
import MetricTSP.Cited.Proofs.MaxEntropy
import MetricTSP.Cited.Proofs.RankSeq
import MetricTSP.Cited.Proofs.StronglyRayleigh
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Two-cut tree conditioning and 2-2 happiness probability bounds (Part 1)

This file provides the shared tree-conditioning infrastructure and the first two cases of the
2-2 happiness probability lower bound (`pConst ≤ prob μ (IsTwoTwoHappy H u v)`):

* `prob_both_trees_ge`: `1 - ε_η ≤ P_μ[u and v are trees]` (union bound from Lemma 2.23).
* `prob_isTwoTwoHappy_of_isGood_halfEdge`: for any good half edge bundle `(u, v)`,
  `pConst ≤ P_μ[IsTwoTwoHappy H u v]` (Definition 5.13 + Lemma 2.23).
* `twoTree_cond_props`: SR, spanning-tree, homogeneity, and expectation-shift bounds for
  `μ₂ = cond μ (u, v trees)`.
* `prob_isTwoTwoHappy_of_lt_half`: for any top edge bundle with `x_e < 1/2 - ε_{1/2}`,
  `pConst ≤ P_μ[IsTwoTwoHappy H u v]` (conditioning on `e_T = 0` under `μ₂`).

The companion case `x_e > 1/2 + ε_{1/2}`, the combined `prob_isTwoTwoHappy_of_isGoodTopBundle`,
and `isValidPaymentSetup_paymentSetup` live in `MetricTSP/Payment/Valid.lean`.
-/

namespace MetricTSP

open Finset

public section

/-! ### Elementary graph and probability helpers -/

section Helpers

namespace Payment

variable {V : Type} [Fintype V] [DecidableEq V]

theorem prob_mono_support {ι : Type*} [Fintype ι] {μ : Finset ι → ℝ}
    (hprob : IsProbMeasure μ) {P Q : Finset ι → Prop}
    (hPQ : ∀ S, μ S ≠ 0 → P S → Q S) :
    prob μ P ≤ prob μ Q := by
  classical
  simp only [prob]
  refine sum_le_sum fun S _ => ?_
  by_cases hS : μ S = 0
  · simp [hS]
  · by_cases hP : P S
    · simp [hP, hPQ S hS hP]
    · simp only [hP, ↓reduceIte]
      split_ifs
      · exact hprob.1 S
      · exact le_rfl

omit [Fintype V] in
theorem disjoint_edgesIn_of_disjoint {E : Finset (Sym2 V)} {u v : Finset V}
    (hdisj : Disjoint u v) : Disjoint (edgesIn E u) (edgesIn E v) := by
  rw [Finset.disjoint_left]
  intro e heu hev
  induction e using Sym2.ind with
  | _ a b =>
    exact Finset.disjoint_left.mp hdisj (mem_edgesIn.mp heu).2.1 (mem_edgesIn.mp hev).2.1

omit [Fintype V] in
theorem edgesIn_union_eq (E : Finset (Sym2 V)) {u v : Finset V} :
    edgesIn E (u ∪ v) = edgesIn E u ∪ edgesIn E v ∪ edgesBetween E u v := by
  ext e
  induction e using Sym2.ind with
  | _ a b =>
    simp only [mem_edgesIn, mem_union, mem_edgesBetween]
    tauto

omit [Fintype V] in
theorem edgesBetween_subset_cut_left (E : Finset (Sym2 V)) {u v : Finset V}
    (hdisj : Disjoint u v) : edgesBetween E u v ⊆ cut E u := by
  intro e he
  induction e using Sym2.ind with
  | _ a b =>
    rcases mem_edgesBetween.mp he with ⟨heE, ⟨hau, hbv⟩ | ⟨hbu, hav⟩⟩
    · exact mem_cut.mpr ⟨heE, Or.inl ⟨hau, Finset.disjoint_right.mp hdisj hbv⟩⟩
    · exact mem_cut.mpr ⟨heE, Or.inr ⟨hbu, Finset.disjoint_right.mp hdisj hav⟩⟩

omit [Fintype V] in
theorem edgesBetween_subset_cut_right (E : Finset (Sym2 V)) {u v : Finset V}
    (hdisj : Disjoint u v) : edgesBetween E u v ⊆ cut E v := by
  rw [edgesBetween_comm]
  exact edgesBetween_subset_cut_left E hdisj.symm

omit [Fintype V] in
theorem disjoint_edgesIn_cut (E : Finset (Sym2 V)) (u : Finset V) :
    Disjoint (edgesIn E u) (cut E u) := by
  rw [Finset.disjoint_left]
  intro e hein hcut
  induction e using Sym2.ind with
  | _ a b =>
    rcases mem_edgesIn.mp hein with ⟨_, hau, hbu⟩
    rcases mem_cut.mp hcut with ⟨_, ⟨_, hbn⟩ | ⟨_, han⟩⟩
    · exact hbn hbu
    · exact han hau

/-- Conditioning a spanning tree distribution preserves `IsSpanningTreeDist`. -/
theorem isSpanningTreeDist_cond {E : Finset (Sym2 V)} {μ : Finset (Sym2 V) → ℝ}
    {P : Finset (Sym2 V) → Prop} (htree : IsSpanningTreeDist E μ)
    (hpos : 0 < prob μ P) :
    IsSpanningTreeDist E (cond μ P) := by
  classical
  refine ⟨cond_isProbMeasure htree.1 hpos, fun T hT => ?_⟩
  apply htree.2 T
  intro h0
  exact hT (by simp [cond, h0])

theorem prob_eq_two_gt_two {X : ℕ → ℝ} {p α : ℝ}
    (hX : IsBernoulliSum X p) (hα0 : 0 < α)
    (hlo : 2 < p) (hhi : p ≤ 3 - α) :
    (3 / 100 : ℝ) * α ≤ X 2 := by
  obtain ⟨ℓ, hℓp, hℓ2, hbound⟩ := lemma_2_21 theorem_2_15 hX (k := 2)
    (by norm_num; linarith) (by norm_num; linarith)
  have hmax : max (p - ((2 : ℕ) : ℝ)) 0 = p - 2 := by
    push_cast; exact max_eq_left (by linarith)
  rw [hmax] at hbound
  refine le_trans ?_ hbound
  have hpow_ge : ∀ {b : ℝ}, 0 < b → b ≤ 1 → b ≤ b ^ (p - 2) := by
    intro b hb0 hb1
    calc b = b ^ (1 : ℝ) := (Real.rpow_one b).symm
      _ ≤ b ^ (p - 2) := Real.rpow_le_rpow_of_exponent_ge hb0 hb1 (by linarith)
  have he1 : Real.exp 1 < 272 / 100 := exp_one_lt
  have he1_pos : 0 < Real.exp 1 := Real.exp_pos 1
  have hcases : ℓ = 0 ∨ ℓ = 1 ∨ ℓ = 2 := by omega
  rcases hcases with rfl | rfl | rfl
  · simp only [Nat.cast_zero, sub_zero, Nat.sub_zero, Nat.reduceAdd, Nat.cast_ofNat]
    have hpoi : poi p 2 = Real.exp (-p) * p ^ 2 / 2 := by simp [poi]
    rw [hpoi]
    have hb_ge : α / 3 ≤ 1 - p / 3 := by linarith
    have hb_pos : 0 < 1 - p / 3 := by linarith
    have hb_le1 : 1 - p / 3 ≤ 1 := by linarith
    have hrpow : α / 3 ≤ (1 - p / 3) ^ (p - 2) := hb_ge.trans (hpow_ge hb_pos hb_le1)
    have he3 : Real.exp 3 < (272 / 100 : ℝ) ^ 3 := by
      have h3 : Real.exp 3 = Real.exp 1 * Real.exp 1 * Real.exp 1 := by
        rw [← Real.exp_add, ← Real.exp_add]; norm_num
      rw [h3]
      have h2 : Real.exp 1 * Real.exp 1 < (272 / 100 : ℝ) * (272 / 100) :=
        mul_lt_mul he1 he1.le he1_pos (by norm_num)
      have h3' := mul_lt_mul h2 he1.le he1_pos (by norm_num)
      linarith
    have hexp_ge : (49 / 1000 : ℝ) ≤ Real.exp (-p) := by
      have hmono : Real.exp (-3 : ℝ) ≤ Real.exp (-p) := Real.exp_le_exp.mpr (by linarith)
      have hneg3 : (49 / 1000 : ℝ) < Real.exp (-3 : ℝ) := by
        rw [Real.exp_neg, lt_inv_comm₀ (by norm_num) (Real.exp_pos _)]
        have : (272 / 100 : ℝ) ^ 3 < (49 / 1000 : ℝ)⁻¹ := by norm_num
        linarith
      linarith
    have hsq : (2 : ℝ) ≤ p ^ 2 / 2 := by nlinarith
    have h1 : (98 / 1000 : ℝ) ≤ Real.exp (-p) * p ^ 2 / 2 := by
      have : Real.exp (-p) * p ^ 2 / 2 = Real.exp (-p) * (p ^ 2 / 2) := by ring
      rw [this]; nlinarith
    nlinarith
  · simp only [Nat.cast_one, Nat.reduceSub, Nat.reduceAdd, Nat.cast_ofNat]
    have hpoi : poi (p - 1) 1 = (p - 1) * Real.exp (-(p - 1)) := by simp [poi]; ring
    rw [hpoi]
    have hb_ge : α / 2 ≤ 1 - (p - 1) / 2 := by linarith
    have hb_pos : 0 < 1 - (p - 1) / 2 := by linarith
    have hb_le1 : 1 - (p - 1) / 2 ≤ 1 := by linarith
    have hrpow : α / 2 ≤ (1 - (p - 1) / 2) ^ (p - 2) := hb_ge.trans (hpow_ge hb_pos hb_le1)
    have he2 : Real.exp 2 < (272 / 100 : ℝ) ^ 2 := by
      have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      rw [h2]; nlinarith
    have hexp_ge : (13 / 100 : ℝ) ≤ Real.exp (-(p - 1)) := by
      have hmono : Real.exp (-2 : ℝ) ≤ Real.exp (-(p - 1)) := Real.exp_le_exp.mpr (by linarith)
      have hneg2 : (13 / 100 : ℝ) < Real.exp (-2 : ℝ) := by
        rw [Real.exp_neg, lt_inv_comm₀ (by norm_num) (Real.exp_pos _)]
        have : (272 / 100 : ℝ) ^ 2 < (13 / 100 : ℝ)⁻¹ := by norm_num
        linarith
      linarith
    have h1 : (13 / 100 : ℝ) ≤ (p - 1) * Real.exp (-(p - 1)) := by nlinarith
    nlinarith
  · simp only [Nat.cast_ofNat, Nat.sub_self, zero_add, Nat.cast_one, div_one]
    have hpoi : poi (p - 2) 0 = Real.exp (-(p - 2)) := by simp [poi]
    rw [hpoi]
    have hb_ge : α ≤ 1 - (p - 2) := by linarith
    have hb_pos : 0 < 1 - (p - 2) := by linarith
    have hb_le1 : 1 - (p - 2) ≤ 1 := by linarith
    have hrpow : α ≤ (1 - (p - 2)) ^ (p - 2) := hb_ge.trans (hpow_ge hb_pos hb_le1)
    have hexp_ge : (36 / 100 : ℝ) ≤ Real.exp (-(p - 2)) := by
      have hmono : Real.exp (-1 : ℝ) ≤ Real.exp (-(p - 2)) := Real.exp_le_exp.mpr (by linarith)
      have hneg1 : (36 / 100 : ℝ) < Real.exp (-1 : ℝ) := by
        rw [Real.exp_neg, lt_inv_comm₀ (by norm_num) he1_pos]
        have : (272 / 100 : ℝ) < (36 / 100 : ℝ)⁻¹ := by norm_num
        linarith
      linarith
    nlinarith

end Payment

end Helpers

/-- For an SR probability measure `ν` supported on `1 ≤ (F ∩ T).card` with `E_ν[F_T] ≥ 3/2`,
`P_ν[F_T ≥ 2] ≥ 3/10`. -/
private theorem prob_card_ge_two_of_sr_ge_one
    {ι : Type} [Fintype ι] [DecidableEq ι]
    {ν : Finset ι → ℝ} (hprob : IsProbMeasure ν) (hSR : IsStronglyRayleigh ν)
    (F : Finset ι) (hge1 : ∀ T, ν T ≠ 0 → 1 ≤ (F ∩ T).card)
    (hmean : (3 / 2 : ℝ) ≤ expect ν (fun T => ((F ∩ T).card : ℝ))) :
    (3 / 10 : ℝ) ≤ prob ν (fun T => 2 ≤ (F ∩ T).card) := by
  let νF := projection ν F
  have hνF_prob : IsProbMeasure νF := isProbMeasure_projection hprob F
  have hνF_SR : IsStronglyRayleigh νF := srClosedProjection ι ν F hprob hSR
  have hX : IsBernoulliSum (rankSeq νF) (expect ν (fun T => ((F ∩ T).card : ℝ))) := by
    rw [← expect_projection_card ν F]
    exact srRankSeq_isBernoulliSum srRankSeqBernoulliSum hνF_prob hνF_SR
  have hXge1 : lawProb (rankSeq νF) (1 ≤ ·) = 1 := by
    rw [lawProb_rankSeq_projection, ← prob_true hprob]
    exact prob_congr fun T hT => by simp [hge1 T hT]
  obtain ⟨Y, hY, hYge1, hYle⟩ :=
    bernoulliSum_prob_ge_mono hX hXge1 (by norm_num) hmean
  have hceil : (2 : ℕ) = Nat.ceil (3 / 2 : ℝ) := by
    apply le_antisymm
    · have h := Nat.le_ceil (3 / 2 : ℝ)
      have hlt : (1 : ℝ) < ((Nat.ceil (3 / 2 : ℝ) : ℕ) : ℝ) := by linarith
      have hlt' : 1 < Nat.ceil (3 / 2 : ℝ) := by exact_mod_cast hlt
      omega
    · exact Nat.ceil_le.mpr (by norm_num)
  obtain ⟨ℓ, hℓ1, hℓp, hbound⟩ := lemma_2_22_of_ge hoeffding_theorem_4 hY hYge1 hceil
  have hℓeq : ℓ = 1 := by
    have : (ℓ : ℝ) < (2 : ℕ) := by push_cast; linarith
    have : ℓ < 2 := by exact_mod_cast this
    omega
  subst hℓeq
  have hpoi : poiGe ((3 / 2 : ℝ) - ((1 : ℕ) : ℝ)) (2 - 1) = 1 - Real.exp (-(1 / 2 : ℝ)) := by
    simp [poiGe, poiLe, poi]
    norm_num
  rw [hpoi] at hbound
  have hexp_le : Real.exp (-(1 / 2 : ℝ)) ≤ 2 / 3 := by
    rw [Real.exp_neg]
    have h1 : (3 / 2 : ℝ) ≤ Real.exp (1 / 2 : ℝ) := by linarith [Real.add_one_le_exp (1 / 2 : ℝ)]
    rw [inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
    linarith
  have hprob_eq : lawProb (rankSeq νF) (2 ≤ ·) = prob ν (fun T => 2 ≤ (F ∩ T).card) :=
    lawProb_rankSeq_projection ν F (2 ≤ ·)
  linarith [hYle 2]

/-- Shifted Markov bound: if `1 ≤ (F ∩ T).card` on the support of `ν` and `E_ν[F_T] ≤ 21 / 10`,
then `4 / 10 ≤ P_ν[F_T ≤ 2]`. -/
private theorem markov_card_le_two_of_ge_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ν : Finset ι → ℝ} (hprob : IsProbMeasure ν) (F : Finset ι)
    (hge1 : ∀ T, ν T ≠ 0 → 1 ≤ (F ∩ T).card)
    (hmean : expect ν (fun T => ((F ∩ T).card : ℝ)) ≤ 21 / 10) :
    (4 / 10 : ℝ) ≤ prob ν (fun T => (F ∩ T).card ≤ 2) := by
  classical
  have hpt : ∀ T : Finset ι,
      ν T * (1 + 2 * (if 2 < (F ∩ T).card then (1 : ℝ) else 0)) ≤
        ν T * ((F ∩ T).card : ℝ) := by
    intro T
    by_cases hT : ν T = 0
    · simp [hT]
    · apply mul_le_mul_of_nonneg_left _ (hprob.1 T)
      have h1 := hge1 T hT
      split_ifs with hgt
      · have h3 : (3 : ℝ) ≤ ((F ∩ T).card : ℝ) := by exact_mod_cast hgt
        linarith
      · have h1r : (1 : ℝ) ≤ ((F ∩ T).card : ℝ) := by exact_mod_cast h1
        linarith
  have hsum : 1 + 2 * prob ν (fun T => 2 < (F ∩ T).card) ≤
      expect ν (fun T => ((F ∩ T).card : ℝ)) := by
    calc 1 + 2 * prob ν (fun T => 2 < (F ∩ T).card)
        = (∑ T : Finset ι, ν T) + 2 * ∑ T : Finset ι, if 2 < (F ∩ T).card then ν T else 0 := by
            rw [hprob.2, prob]
            congr 2
            refine sum_congr rfl fun T _ => ?_
            by_cases h : 2 < (F ∩ T).card <;> simp [h]
      _ = ∑ T : Finset ι, ν T * (1 + 2 * (if 2 < (F ∩ T).card then (1 : ℝ) else 0)) := by
            rw [mul_sum, ← sum_add_distrib]
            refine sum_congr rfl fun T _ => ?_
            split_ifs <;> ring
      _ ≤ ∑ T : Finset ι, ν T * ((F ∩ T).card : ℝ) := sum_le_sum fun T _ => hpt T
  have hcompl := prob_add_prob_not hprob (fun T => (F ∩ T).card ≤ 2)
  have hgt_eq : prob ν (fun T => 2 < (F ∩ T).card) = prob ν (fun T => ¬ (F ∩ T).card ≤ 2) :=
    prob_congr fun T _ => by omega
  linarith

/-! ### Two-cut tree conditioning (`u, v` trees) and good half edges -/

section TwoTwoBounds

variable {V : Type} [Fintype V] [DecidableEq V]
variable {x₀ : Sym2 V → ℝ} {u₀ v₀ : V} {ε_η : ℝ}

/-- Union bound from Lemma 2.23 (`prob_isTreeOn_ge`): for any `u, v ∈ H.cuts`,
`1 - ε_η ≤ P_μ[u and v are trees]`. -/
theorem prob_both_trees_ge (H : Hierarchy x₀ u₀ v₀ ε_η) {μ : Finset (Sym2 V) → ℝ}
    (hx₀ : IsHeldKarpFeasible x₀) (hmax : IsMaxEntropyDist H.E x₀ μ)
    (hε : ε_η ≤ 1 / 10 ^ 10) {u v : Finset V} (hu : u ∈ H.cuts) (hv : v ∈ H.cuts) :
    1 - ε_η ≤ prob μ (fun T => IsTreeOn H.E u T ∧ IsTreeOn H.E v T) := by
  classical
  have hε2 : ε_η < 2 := by linarith
  have hpu := prob_isTreeOn_ge hx₀ hmax hu hε2
  have hpv := prob_isTreeOn_ge hx₀ hmax hv hε2
  have hunion : prob μ (IsTreeOn H.E u) + prob μ (IsTreeOn H.E v) ≤
      1 + prob μ (fun T => IsTreeOn H.E u T ∧ IsTreeOn H.E v T) := by
    rw [← hmax.1.1.2]
    simp only [prob]
    rw [← sum_add_distrib, ← sum_add_distrib]
    refine sum_le_sum fun T _ => ?_
    have hnn := hmax.1.1.1 T
    by_cases h1 : IsTreeOn H.E u T <;> by_cases h2 : IsTreeOn H.E v T
    · simp [h1, h2]
    · simp [h1, h2]
    · simp [h1, h2]
    · simp [h1, h2]; linarith
  linarith

/-- For a good half edge bundle `(u, v)` (`IsHalfEdge H epsHalf u v` and
`IsGoodTopBundle H μ epsHalf u v`), `pConst ≤ prob μ (IsTwoTwoHappy H u v)` (Definition 5.13 +
Lemma 2.23). -/
theorem prob_isTwoTwoHappy_of_isGood_halfEdge (H : Hierarchy x₀ u₀ v₀ ε_η)
    {μ : Finset (Sym2 V) → ℝ} (hx₀ : IsHeldKarpFeasible x₀)
    (hmax : IsMaxEntropyDist H.E x₀ μ) (hε : ε_η ≤ 1 / 10 ^ 10)
    {u v : Finset V} (hu : u ∈ H.cuts) (hv : v ∈ H.cuts)
    (hhalf : IsHalfEdge H epsHalf u v) (hgood : IsGoodTopBundle H μ epsHalf u v) :
    pConst ≤ prob μ (IsTwoTwoHappy H u v) := by
  have hcond_ge : 3 * epsHalf ≤ probTwoTwoCond H μ u v := by
    rcases hgood with hnh | ⟨_, h⟩
    · exact absurd hhalf hnh
    · exact h
  have htrees_ge : 1 - ε_η ≤ prob μ (fun T => IsTreeOn H.E u T ∧ IsTreeOn H.E v T) :=
    prob_both_trees_ge H hx₀ hmax hε hu hv
  have htrees_pos : 0 < prob μ (fun T => IsTreeOn H.E u T ∧ IsTreeOn H.E v T) := by linarith
  have hprod : prob μ (IsTwoTwoHappy H u v) =
      prob μ (fun T => IsTreeOn H.E u T ∧ IsTreeOn H.E v T) * probTwoTwoCond H μ u v := by
    have hcongr : prob μ (IsTwoTwoHappy H u v) =
        prob μ (fun T => (IsTreeOn H.E u T ∧ IsTreeOn H.E v T) ∧
          ((cut H.E u ∩ T).card = 2 ∧ (cut H.E v ∩ T).card = 2)) :=
      prob_congr fun T _ => by unfold IsTwoTwoHappy; tauto
    rw [hcongr, prob_and_eq_mul_cond htrees_pos]
    rfl
  rw [hprod]
  have h1 : pConst ≤ (1 - ε_η) * (3 * epsHalf) := pConst_le_goodHalfProb hε
  have h2 : (1 - ε_η) * (3 * epsHalf) ≤
      prob μ (fun T => IsTreeOn H.E u T ∧ IsTreeOn H.E v T) * probTwoTwoCond H μ u v :=
    mul_le_mul htrees_ge hcond_ge (by linarith [epsHalf_pos]) htrees_pos.le
  exact h1.trans h2

/-! ### Expectation bounds under two-cut tree conditioning -/

/-- Under `μ`, `E_μ[B_T] = ∑ e ∈ B, x₀ e` for any `B ⊆ H.E`. -/
private theorem expect_card_inter_eq_sum (H : Hierarchy x₀ u₀ v₀ ε_η) {μ : Finset (Sym2 V) → ℝ}
    (hmax : IsMaxEntropyDist H.E x₀ μ) {B : Finset (Sym2 V)} (hB : B ⊆ H.E) :
    expect μ (fun T => ((B ∩ T).card : ℝ)) = ∑ e ∈ B, x₀ e := by
  rw [expect_card_inter]
  exact sum_congr rfl fun e he => hmax.2.1 e (hB he)

/-- Lower bound `|v| - 1 - ε_η / 2 ≤ E_μ[E(v)_T]` for `v ∈ H.cuts`. -/
private theorem expect_edgesIn_ge_hierarchy (H : Hierarchy x₀ u₀ v₀ ε_η) {μ : Finset (Sym2 V) → ℝ}
    (hx₀ : IsHeldKarpFeasible x₀) (hmax : IsMaxEntropyDist H.E x₀ μ)
    {v : Finset V} (hv : v ∈ H.cuts) :
    (v.card : ℝ) - 1 - ε_η / 2 ≤ expect μ (fun T => ((edgesIn H.E v ∩ T).card : ℝ)) := by
  have hhand := sum_cut_singleton_eq H.E x₀ (fun _ he => H.mem_E_not_isDiag he) v
  have hdeg : (2 : ℝ) * v.card ≤ ∑ w ∈ v, ∑ e ∈ cut H.E {w}, x₀ e := by
    calc (2 : ℝ) * v.card = ∑ _w ∈ v, (2 : ℝ) := by simp [mul_comm]
      _ ≤ ∑ w ∈ v, ∑ e ∈ cut H.E {w}, x₀ e := by
        refine sum_le_sum fun w hw => ?_
        have hwu : w ≠ u₀ := fun h => H.u₀_not_mem v hv (h ▸ hw)
        have hwv : w ≠ v₀ := fun h => H.v₀_not_mem v hv (h ▸ hw)
        exact H.two_le_cut_of_isHeldKarpFeasible hx₀ (H.singleton_mem w hwu hwv)
  have hExp : expect μ (fun T => ((edgesIn H.E v ∩ T).card : ℝ)) = ∑ e ∈ edgesIn H.E v, x₀ e :=
    expect_card_inter_eq_sum H hmax (edgesIn_subset H.E v)
  have hcut : ∑ e ∈ cut H.E v, x₀ e ≤ 2 + ε_η := H.nearMinCut v hv
  linarith

/-- Properties of `μ₂ = cond μ (u, v trees)` for distinct children `u, v` of `S`. -/
theorem twoTree_cond_props (H : Hierarchy x₀ u₀ v₀ ε_η) {μ : Finset (Sym2 V) → ℝ}
    (hx₀ : IsHeldKarpFeasible x₀) (hmax : IsMaxEntropyDist H.E x₀ μ)
    (hε : ε_η ≤ 1 / 10 ^ 10) {S u v : Finset V}
    (hu : u ∈ H.children S) (hv : v ∈ H.children S) (huv : u ≠ v) :
    let μ₂ := cond μ (fun T => IsTreeOn H.E u T ∧ IsTreeOn H.E v T)
    IsSpanningTreeDist H.E μ₂ ∧
    IsStronglyRayleigh μ₂ ∧
    IsHomogeneous μ₂ (Fintype.card V - 1) ∧
    (∀ B ⊆ H.E, Disjoint B (edgesIn H.E u) → Disjoint B (edgesIn H.E v) →
      (∑ e ∈ B, x₀ e) - (3 / 2) * ε_η ≤ expect μ₂ (fun T => ((B ∩ T).card : ℝ)) ∧
      expect μ₂ (fun T => ((B ∩ T).card : ℝ)) ≤ ∑ e ∈ B, x₀ e) := by
  intro μ₂
  have huC : u ∈ H.cuts := H.children_subset_cuts S hu
  have hvC : v ∈ H.cuts := H.children_subset_cuts S hv
  have hdisj_uv : Disjoint u v := H.children_pairwiseDisjoint S hu hv huv
  have hε2 : ε_η < 2 := by linarith
  have hpu_pos : 0 < prob μ (IsTreeOn H.E u) := prob_isTreeOn_pos hx₀ hmax huC hε2
  have hpuv_ge : 1 - ε_η ≤ prob μ (fun T => IsTreeOn H.E u T ∧ IsTreeOn H.E v T) :=
    prob_both_trees_ge H hx₀ hmax hε huC hvC
  have hpuv_pos : 0 < prob μ (fun T => IsTreeOn H.E u T ∧ IsTreeOn H.E v T) := by linarith
  let μ₁ := condTree H μ u
  have hμ₁_tree : IsSpanningTreeDist H.E μ₁ := Payment.isSpanningTreeDist_cond hmax.1 hpu_pos
  have hμ₁_SR : IsStronglyRayleigh μ₁ := isStronglyRayleigh_condTree hx₀ hmax huC hε2
  have hpv1_pos : 0 < prob μ₁ (IsTreeOn H.E v) := by
    have hprod := prob_and_eq_mul_cond (μ := μ) (P := IsTreeOn H.E u) (Q := IsTreeOn H.E v) hpu_pos
    change prob μ (fun T => IsTreeOn H.E u T ∧ IsTreeOn H.E v T) =
      prob μ (IsTreeOn H.E u) * prob μ₁ (IsTreeOn H.E v) at hprod
    nlinarith
  have hμ₂_eq : μ₂ = cond μ₁ (IsTreeOn H.E v) :=
    (cond_cond_eq_and (μ := μ) (P := IsTreeOn H.E u) (Q := IsTreeOn H.E v) hpu_pos).symm
  have hμ₂_tree : IsSpanningTreeDist H.E μ₂ := Payment.isSpanningTreeDist_cond hmax.1 hpuv_pos
  have hμ₂_SR : IsStronglyRayleigh μ₂ := by
    rw [hμ₂_eq]
    have hcond_eq : cond μ₁ (IsTreeOn H.E v) =
        cond μ₁ (fun T => (T ∩ edgesIn H.E v).card = v.card - 1) :=
      cond_congr_support fun T _ => by simp only [IsTreeOn, inter_comm]
    rw [hcond_eq]
    refine srClosedMaxCard (Sym2 V) μ₁ (edgesIn H.E v) (v.card - 1) hμ₁_tree.1 hμ₁_SR ?_ ?_
    · intro T hT
      rw [inter_comm]
      exact isSpanningTree_edgesIn_card_le (fun _ he => H.mem_E_not_isDiag he)
        (hμ₁_tree.2 T hT) (H.nonempty v hvC)
    · convert hpv1_pos using 2
      ext T; simp only [IsTreeOn, inter_comm]
  have hμ₂_hom : IsHomogeneous μ₂ (Fintype.card V - 1) :=
    isSpanningTreeDist_isHomogeneous (fun _ he => H.mem_E_not_isDiag he) hμ₂_tree
  refine ⟨hμ₂_tree, hμ₂_SR, hμ₂_hom, fun B hB hBu hBv => ?_⟩
  have h1 := ((lemma_2_23_hierarchy hx₀ hmax huC hε2).2 ∅ B (empty_subset _) hBu).2
  have h1_ev := ((lemma_2_23_hierarchy hx₀ hmax huC hε2).2 ∅ (edgesIn H.E v) (empty_subset _)
    (Payment.disjoint_edgesIn_of_disjoint hdisj_uv.symm)).2
  have hev_ge := expect_edgesIn_ge_hierarchy H hx₀ hmax hvC
  have h2 := (fact_2_12_tree fact_2_11 (fun _ he => H.mem_E_not_isDiag he)
    hμ₁_tree hμ₁_SR (H.nonempty v hvC) hpv1_pos (empty_subset _) hBv).1
  rw [← hμ₂_eq] at h2
  have hExpB : expect μ (fun T => ((B ∩ T).card : ℝ)) = ∑ e ∈ B, x₀ e :=
    expect_card_inter_eq_sum H hmax hB
  constructor <;> linarith

/-! ### Non-half case 1: `x_e < 1 / 2 - epsHalf` -/

/-- Case 1 of non-half 2-2 happiness (`x_e < 1 / 2 - ε_{1/2}`): conditioning on `u, v` trees and
`e_T = 0` yields `pConst ≤ P_μ[IsTwoTwoHappy H u v]`. -/
theorem prob_isTwoTwoHappy_of_lt_half (H : Hierarchy x₀ u₀ v₀ ε_η)
    {μ : Finset (Sym2 V) → ℝ} (hx₀ : IsHeldKarpFeasible x₀)
    (hmax : IsMaxEntropyDist H.E x₀ μ) (hε : ε_η ≤ 1 / 10 ^ 10)
    {S u v : Finset V} (hu : u ∈ H.children S) (hv : v ∈ H.children S) (huv : u ≠ v)
    (hxe_lt : H.bundleWeight (H.topBundle u v) < 1 / 2 - epsHalf) :
    pConst ≤ prob μ (IsTwoTwoHappy H u v) := by
  have huC : u ∈ H.cuts := H.children_subset_cuts S hu
  have hvC : v ∈ H.cuts := H.children_subset_cuts S hv
  have hdisj_uv : Disjoint u v := H.children_pairwiseDisjoint S hu hv huv
  let eB : Finset (Sym2 V) := H.topBundle u v
  let U : Finset (Sym2 V) := cut H.E u \ eB
  let W : Finset (Sym2 V) := cut H.E v \ eB
  have heB_sub_u : eB ⊆ cut H.E u := Payment.edgesBetween_subset_cut_left H.E hdisj_uv
  have heB_sub_v : eB ⊆ cut H.E v := Payment.edgesBetween_subset_cut_right H.E hdisj_uv
  have heB_sub_E : eB ⊆ H.E := heB_sub_u.trans (Finset.filter_subset _ _)
  have hU_sub_E : U ⊆ H.E := sdiff_subset.trans (Finset.filter_subset _ _)
  have hW_sub_E : W ⊆ H.E := sdiff_subset.trans (Finset.filter_subset _ _)
  have hdisj_Ue : Disjoint U eB := disjoint_sdiff_self_left
  have hdisj_We : Disjoint W eB := disjoint_sdiff_self_left
  have hdisj_UW : Disjoint U W := by
    rw [Finset.disjoint_left]
    intro e heU heW
    rcases mem_sdiff.mp heU with ⟨heu, hneB⟩
    rcases mem_sdiff.mp heW with ⟨hev, _⟩
    exact hneB (by
      induction e using Sym2.ind with
      | _ a b =>
        rcases mem_cut.mp heu with ⟨heE, ⟨hau, hbu⟩ | ⟨hbu, hau⟩⟩ <;>
        rcases mem_cut.mp hev with ⟨_, ⟨hav, hbv⟩ | ⟨hbv, hav⟩⟩
        · exact absurd hav (Finset.disjoint_left.mp hdisj_uv hau)
        · exact mem_edgesBetween.mpr ⟨heE, Or.inl ⟨hau, hbv⟩⟩
        · exact mem_edgesBetween.mpr ⟨heE, Or.inr ⟨hbu, hav⟩⟩
        · exact absurd hbv (Finset.disjoint_left.mp hdisj_uv hbu))
  have hdisj_U_eu : Disjoint U (edgesIn H.E u) :=
    (Payment.disjoint_edgesIn_cut H.E u).symm.mono_left sdiff_subset
  have hdisj_W_ev : Disjoint W (edgesIn H.E v) :=
    (Payment.disjoint_edgesIn_cut H.E v).symm.mono_left sdiff_subset
  have hdisj_U_ev : Disjoint U (edgesIn H.E v) := by
    rw [Finset.disjoint_left]
    intro e heU hev
    rcases mem_sdiff.mp heU with ⟨heu, _⟩
    induction e using Sym2.ind with
    | _ a b =>
      rcases mem_edgesIn.mp hev with ⟨_, hav, hbv⟩
      rcases mem_cut.mp heu with ⟨_, ⟨hau, _⟩ | ⟨hbu, _⟩⟩
      · exact Finset.disjoint_left.mp hdisj_uv hau hav
      · exact Finset.disjoint_left.mp hdisj_uv hbu hbv
  have hdisj_W_eu : Disjoint W (edgesIn H.E u) := by
    rw [Finset.disjoint_left]
    intro e heW heu
    rcases mem_sdiff.mp heW with ⟨hev, _⟩
    induction e using Sym2.ind with
    | _ a b =>
      rcases mem_edgesIn.mp heu with ⟨_, hau, hbu⟩
      rcases mem_cut.mp hev with ⟨_, ⟨hav, _⟩ | ⟨hbv, _⟩⟩
      · exact Finset.disjoint_left.mp hdisj_uv hau hav
      · exact Finset.disjoint_left.mp hdisj_uv hbu hbv
  have hdisj_eB_eu : Disjoint eB (edgesIn H.E u) :=
    (Payment.disjoint_edgesIn_cut H.E u).symm.mono_left heB_sub_u
  have hdisj_eB_ev : Disjoint eB (edgesIn H.E v) :=
    (Payment.disjoint_edgesIn_cut H.E v).symm.mono_left heB_sub_v
  have hsum_u : (∑ e ∈ U, x₀ e) + ∑ e ∈ eB, x₀ e = ∑ e ∈ cut H.E u, x₀ e := by
    rw [← sum_union hdisj_Ue, sdiff_union_of_subset heB_sub_u]
  have hsum_v : (∑ e ∈ W, x₀ e) + ∑ e ∈ eB, x₀ e = ∑ e ∈ cut H.E v, x₀ e := by
    rw [← sum_union hdisj_We, sdiff_union_of_subset heB_sub_v]
  have hu_ge : 2 ≤ ∑ e ∈ cut H.E u, x₀ e := H.two_le_cut_of_isHeldKarpFeasible hx₀ huC
  have hv_ge : 2 ≤ ∑ e ∈ cut H.E v, x₀ e := H.two_le_cut_of_isHeldKarpFeasible hx₀ hvC
  have hu_le : ∑ e ∈ cut H.E u, x₀ e ≤ 2 + ε_η := H.nearMinCut u huC
  have hv_le : ∑ e ∈ cut H.E v, x₀ e ≤ 2 + ε_η := H.nearMinCut v hvC
  let μ₂ := cond μ (fun T => IsTreeOn H.E u T ∧ IsTreeOn H.E v T)
  have hpuv_ge : 1 - ε_η ≤ prob μ (fun T => IsTreeOn H.E u T ∧ IsTreeOn H.E v T) :=
    prob_both_trees_ge H hx₀ hmax hε huC hvC
  have hpuv_pos : 0 < prob μ (fun T => IsTreeOn H.E u T ∧ IsTreeOn H.E v T) := by linarith
  obtain ⟨hμ₂_tree, hμ₂_SR, hμ₂_hom, hμ₂_exp⟩ :=
    twoTree_cond_props H hx₀ hmax hε hu hv huv
  have hμ₂_U := hμ₂_exp U hU_sub_E hdisj_U_eu hdisj_U_ev
  have hμ₂_W := hμ₂_exp W hW_sub_E hdisj_W_eu hdisj_W_ev
  have hμ₂_e := hμ₂_exp eB heB_sub_E hdisj_eB_eu hdisj_eB_ev
  have he0_ge : 1 / 2 + epsHalf ≤ prob μ₂ (fun T => (eB ∩ T).card = 0) := by
    have h1 := one_sub_expect_le_prob_card_zero hμ₂_tree.1 eB
    have hxe_eq : H.bundleWeight eB = ∑ e ∈ eB, x₀ e := rfl
    linarith [hμ₂_e.2]
  have he0_pos : 0 < prob μ₂ (fun T => (eB ∩ T).card = 0) := by linarith [epsHalf_pos]
  let ν := cond μ₂ (fun T => (eB ∩ T).card = 0)
  have hν_tree : IsSpanningTreeDist H.E ν := Payment.isSpanningTreeDist_cond hμ₂_tree he0_pos
  have hν_SR : IsStronglyRayleigh ν :=
    sr_cond_card_zero srClosedCondOut hμ₂_tree.1 hμ₂_SR eB he0_pos
  have h12_U := fact_2_12_zero fact_2_11 hμ₂_tree.1 hμ₂_SR hμ₂_hom hdisj_Ue.symm he0_pos
  have h12_W := fact_2_12_zero fact_2_11 hμ₂_tree.1 hμ₂_SR hμ₂_hom hdisj_We.symm he0_pos
  have hν_supp : ∀ T, ν T ≠ 0 →
      IsTreeOn H.E u T ∧ IsTreeOn H.E v T ∧ (eB ∩ T).card = 0 ∧
      cut H.E u ∩ T = U ∩ T ∧ cut H.E v ∩ T = W ∩ T ∧
      1 ≤ (U ∩ T).card ∧ 1 ≤ (W ∩ T).card := by
    intro T hT
    have hμ₂T : μ₂ T ≠ 0 := fun h0 => hT (by classical simp [ν, cond, h0])
    have he0T : (eB ∩ T).card = 0 := by
      by_contra hne
      exact hT (by classical dsimp only [ν]; simp [cond, hne])
    have htreesT : IsTreeOn H.E u T ∧ IsTreeOn H.E v T := by
      by_contra hne
      exact hμ₂T (by classical dsimp only [μ₂]; simp [cond, hne])
    have heB_emp : eB ∩ T = ∅ := card_eq_zero.mp he0T
    have hu_eq : cut H.E u ∩ T = U ∩ T := by
      have hsp : cut H.E u = U ∪ eB := (sdiff_union_of_subset heB_sub_u).symm
      rw [hsp, union_inter_distrib_right, heB_emp, union_empty]
    have hv_eq : cut H.E v ∩ T = W ∩ T := by
      have hsp : cut H.E v = W ∪ eB := (sdiff_union_of_subset heB_sub_v).symm
      rw [hsp, union_inter_distrib_right, heB_emp, union_empty]
    have hU1 : 1 ≤ (U ∩ T).card := by
      rw [← hu_eq]
      exact one_le_cut_card_of_isSpanningTree (hν_tree.2 T hT) (H.nonempty u huC)
        (H.u₀_not_mem u huC)
    have hW1 : 1 ≤ (W ∩ T).card := by
      rw [← hv_eq]
      exact one_le_cut_card_of_isSpanningTree (hν_tree.2 T hT) (H.nonempty v hvC)
        (H.u₀_not_mem v hvC)
    exact ⟨htreesT.1, htreesT.2, he0T, hu_eq, hv_eq, hU1, hW1⟩
  have hEU_lo : 3 / 2 + epsHalf - (3 / 2) * ε_η ≤ expect ν (fun T => ((U ∩ T).card : ℝ)) := by
    have : H.bundleWeight eB = ∑ e ∈ eB, x₀ e := rfl
    linarith [h12_U.1, hμ₂_U.1]
  have hEU_hi : expect ν (fun T => ((U ∩ T).card : ℝ)) ≤ 2 + ε_η := by
    linarith [h12_U.2, hμ₂_U.2, hμ₂_e.2]
  have hEW_lo : 3 / 2 + epsHalf - (3 / 2) * ε_η ≤ expect ν (fun T => ((W ∩ T).card : ℝ)) := by
    have : H.bundleWeight eB = ∑ e ∈ eB, x₀ e := rfl
    linarith [h12_W.1, hμ₂_W.1]
  have hEW_hi : expect ν (fun T => ((W ∩ T).card : ℝ)) ≤ 2 + ε_η := by
    linarith [h12_W.2, hμ₂_W.2, hμ₂_e.2]
  have hEUW_eq : expect ν (fun T => (((U ∪ W) ∩ T).card : ℝ)) =
      expect ν (fun T => ((U ∩ T).card : ℝ)) + expect ν (fun T => ((W ∩ T).card : ℝ)) := by
    simp only [expect]
    rw [← sum_add_distrib]
    refine sum_congr rfl fun T _ => ?_
    have hcard : ((U ∪ W) ∩ T).card = (U ∩ T).card + (W ∩ T).card := by
      rw [union_inter_distrib_right,
        card_union_of_disjoint (hdisj_UW.mono inter_subset_left inter_subset_left)]
    rw [hcard]; push_cast; ring
  have hp4_ge : epsHalf ≤ prob ν (fun T => (U ∩ T).card + (W ∩ T).card = 4) := by
    let νUW := projection ν (U ∪ W)
    have hνUW_prob : IsProbMeasure νUW := isProbMeasure_projection hν_tree.1 (U ∪ W)
    have hνUW_SR : IsStronglyRayleigh νUW := srClosedProjection (Sym2 V) ν (U ∪ W) hν_tree.1 hν_SR
    have hX : IsBernoulliSum (rankSeq νUW) (expect ν (fun T => (((U ∪ W) ∩ T).card : ℝ))) := by
      rw [← expect_projection_card ν (U ∪ W)]
      exact srRankSeq_isBernoulliSum srRankSeqBernoulliSum hνUW_prob hνUW_SR
    have hXge2 : lawProb (rankSeq νUW) (2 ≤ ·) = 1 := by
      rw [lawProb_rankSeq_projection, ← prob_true hν_tree.1]
      refine prob_congr fun T hT => ?_
      have ⟨_, _, _, _, _, hU1, hW1⟩ := hν_supp T hT
      have hcard : ((U ∪ W) ∩ T).card = (U ∩ T).card + (W ∩ T).card := by
        rw [union_inter_distrib_right,
          card_union_of_disjoint (hdisj_UW.mono inter_subset_left inter_subset_left)]
      simp only [hcard, iff_true]; omega
    obtain ⟨_, Y, hY, hshift, _⟩ := bernoulliSum_shift_of_ge hX hXge2
    have hY2_eq : Y 2 = prob ν (fun T => (U ∩ T).card + (W ∩ T).card = 4) := by
      rw [← hshift 2, rankSeq_projection]
      refine prob_congr fun T _ => ?_
      rw [inter_comm, union_inter_distrib_right,
        card_union_of_disjoint (hdisj_UW.mono inter_subset_left inter_subset_left)]
    rw [← hY2_eq]
    let q : ℝ := expect ν (fun T => (((U ∪ W) ∩ T).card : ℝ)) - ((2 : ℕ) : ℝ)
    have hq_lo : 1 + (3 / 2) * epsHalf ≤ q := by
      have hq_def : q = expect ν (fun T => (((U ∪ W) ∩ T).card : ℝ)) - 2 := by
        dsimp only [q]; push_cast; rfl
      rw [hq_def, hEUW_eq, epsHalf_eq] at *
      linarith
    have hq_hi : q ≤ 2002 / 1000 := by
      have hq_def : q = expect ν (fun T => (((U ∪ W) ∩ T).card : ℝ)) - 2 := by
        dsimp only [q]; push_cast; rfl
      rw [hq_def, hEUW_eq]
      linarith
    by_cases hq32 : q ≤ 3 / 2
    · have hcase2 := prob_eq_two_case2 theorem_2_15 hY (α := (3 / 2) * epsHalf)
        (by linarith [epsHalf_pos]) hq_lo hq32
      refine le_trans ?_ hcase2
      refine le_min ?_ ?_
      · have he1 : (36 / 100 : ℝ) ≤ Real.exp (-1 : ℝ) := by
          rw [Real.exp_neg]
          have : (36 / 100 : ℝ) < (Real.exp 1)⁻¹ := by
            rw [lt_inv_comm₀ (by norm_num) (Real.exp_pos _)]
            have : (272 / 100 : ℝ) < (36 / 100 : ℝ)⁻¹ := by norm_num
            linarith [exp_one_lt]
          linarith
        rw [epsHalf_eq]; linarith
      · have hexp_ge : 1 - (3 / 2) * epsHalf ≤ Real.exp (-((3 / 2) * epsHalf)) := by
          linarith [Real.add_one_le_exp (-((3 / 2) * epsHalf))]
        have hmul : (3 / 2) * epsHalf * (1 - (3 / 2) * epsHalf) ≤
            (3 / 2) * epsHalf * Real.exp (-((3 / 2) * epsHalf)) :=
          mul_le_mul_of_nonneg_left hexp_ge (by linarith [epsHalf_pos])
        have hnum : epsHalf ≤ (3 / 2) * epsHalf * (1 - (3 / 2) * epsHalf) := by
          rw [epsHalf_eq]; norm_num
        linarith
    · have hqtr := prob_eq_two_ge_quarter theorem_2_15 hY
        (by dsimp only [q] at hq32; linarith) hq_hi
      rw [epsHalf_eq] at *
      linarith
  have hp4_pos : 0 < prob ν (fun T => (U ∩ T).card + (W ∩ T).card = 4) :=
    lt_of_lt_of_le epsHalf_pos hp4_ge
  have hUge2 : (3 / 10 : ℝ) ≤ prob ν (fun T => 2 ≤ (U ∩ T).card) :=
    prob_card_ge_two_of_sr_ge_one hν_tree.1 hν_SR U (fun T hT => (hν_supp T hT).2.2.2.2.2.1)
      (by rw [epsHalf_eq] at hEU_lo; linarith)
  have hWge2 : (3 / 10 : ℝ) ≤ prob ν (fun T => 2 ≤ (W ∩ T).card) :=
    prob_card_ge_two_of_sr_ge_one hν_tree.1 hν_SR W (fun T hT => (hν_supp T hT).2.2.2.2.2.2)
      (by rw [epsHalf_eq] at hEW_lo; linarith)
  have hUle2 : (4 / 10 : ℝ) ≤ prob ν (fun T => (U ∩ T).card ≤ 2) :=
    markov_card_le_two_of_ge_one hν_tree.1 U (fun T hT => (hν_supp T hT).2.2.2.2.2.1)
      (by linarith)
  have hWle2 : (4 / 10 : ℝ) ≤ prob ν (fun T => (W ∩ T).card ≤ 2) :=
    markov_card_le_two_of_ge_one hν_tree.1 W (fun T hT => (hν_supp T hT).2.2.2.2.2.2)
      (by linarith)
  have h55 := (corollary_5_5_unit srNegativelyAssociated srClosedProjection srClosedTruncation
    theorem_2_10 srRankSeqLogConcave hν_tree.1 hν_SR hdisj_UW (k_A := 1) (k_B := 1)
    (fun T hT => by rw [inter_comm]; exact (hν_supp T hT).2.2.2.2.2.1)
    (fun T hT => by rw [inter_comm]; exact (hν_supp T hT).2.2.2.2.2.2)
    (by convert hp4_pos using 2; ext T; simp only [inter_comm])
    (ε₁ := 3 / 10) (ε₂ := 4 / 10) (by norm_num) (by norm_num)
    (by convert hUge2 using 2; ext T; simp only [inter_comm])
    (by convert hWge2 using 2; ext T; simp only [inter_comm])
    (by convert hUle2 using 2; ext T; simp only [inter_comm])
    (by convert hWle2 using 2; ext T; simp only [inter_comm])).2 (by norm_num)
  have hcond_ge : (6 / 100 : ℝ) ≤
      prob (cond ν (fun T => (U ∩ T).card + (W ∩ T).card = 4)) (fun T => (U ∩ T).card = 2) := by
    have h1 : (6 / 100 : ℝ) ≤ (3 / 10 : ℝ) * (4 / 10) / 2 := by norm_num
    have h2 := h1.trans ((le_max_left _ _).trans h55)
    have hpred1 : (fun S : Finset (Sym2 V) => (S ∩ U).card + (S ∩ W).card = 4) =
        (fun S : Finset (Sym2 V) => (U ∩ S).card + (W ∩ S).card = 4) := by
      funext S; simp only [inter_comm]
    have hpred2 : (fun S : Finset (Sym2 V) => (S ∩ U).card = 2) =
        (fun S : Finset (Sym2 V) => (U ∩ S).card = 2) := by
      funext S; simp only [inter_comm]
    simpa only [hpred1, hpred2] using h2
  have hν_22 : (6 / 100 : ℝ) * epsHalf ≤ prob ν (IsTwoTwoHappy H u v) := by
    have hsub : prob ν (fun T => (U ∩ T).card + (W ∩ T).card = 4 ∧ (U ∩ T).card = 2) ≤
        prob ν (IsTwoTwoHappy H u v) := by
      refine Payment.prob_mono_support hν_tree.1 fun T hT ⟨hsum4, hU2⟩ => ?_
      have ⟨htu, htv, _, hu_eq, hv_eq, _, _⟩ := hν_supp T hT
      exact ⟨by rw [hu_eq, hU2], by rw [hv_eq]; omega, htu, htv⟩
    rw [prob_and_eq_mul_cond hp4_pos] at hsub
    have hmul : epsHalf * (6 / 100 : ℝ) ≤
        prob ν (fun T => (U ∩ T).card + (W ∩ T).card = 4) *
          prob (cond ν (fun T => (U ∩ T).card + (W ∩ T).card = 4)) (fun T => (U ∩ T).card = 2) :=
      mul_le_mul hp4_ge hcond_ge (by norm_num) hp4_pos.le
    linarith
  have hμ₂_22 : (1 / 2 : ℝ) * ((6 / 100 : ℝ) * epsHalf) ≤ prob μ₂ (IsTwoTwoHappy H u v) := by
    have hsub : prob μ₂ (fun T => (eB ∩ T).card = 0 ∧ IsTwoTwoHappy H u v T) ≤
        prob μ₂ (IsTwoTwoHappy H u v) :=
      prob_mono hμ₂_tree.1 fun _ h => h.2
    rw [prob_and_eq_mul_cond he0_pos] at hsub
    have hmul : (1 / 2 : ℝ) * ((6 / 100 : ℝ) * epsHalf) ≤
        prob μ₂ (fun T => (eB ∩ T).card = 0) * prob ν (IsTwoTwoHappy H u v) :=
      mul_le_mul (by linarith [epsHalf_pos]) hν_22 (by linarith [epsHalf_pos]) he0_pos.le
    linarith
  have hμ_22 : (1 - ε_η) * ((1 / 2 : ℝ) * ((6 / 100 : ℝ) * epsHalf)) ≤
      prob μ (IsTwoTwoHappy H u v) := by
    have hsub : prob μ (fun T => (IsTreeOn H.E u T ∧ IsTreeOn H.E v T) ∧ IsTwoTwoHappy H u v T) ≤
        prob μ (IsTwoTwoHappy H u v) :=
      prob_mono hmax.1.1 fun _ h => h.2
    rw [prob_and_eq_mul_cond hpuv_pos] at hsub
    have hmul : (1 - ε_η) * ((1 / 2 : ℝ) * ((6 / 100 : ℝ) * epsHalf)) ≤
        prob μ (fun T => IsTreeOn H.E u T ∧ IsTreeOn H.E v T) * prob μ₂ (IsTwoTwoHappy H u v) :=
      mul_le_mul hpuv_ge hμ₂_22 (by linarith [epsHalf_pos]) hpuv_pos.le
    linarith
  have hfinal : pConst ≤ (1 - ε_η) * ((1 / 2 : ℝ) * ((6 / 100 : ℝ) * epsHalf)) := by
    rw [pConst_eq, epsHalf_eq]; linarith
  exact hfinal.trans hμ_22

end TwoTwoBounds

end -- public section

end MetricTSP
