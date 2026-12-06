module

public import MetricTSP.Payment.BottomCommon

import MetricTSP.Payment.Basic
import MetricTSP.Hierarchy.Basic
import MetricTSP.MaxFlow.Corollary59
import MetricTSP.MaxFlow.SRBounds
import MetricTSP.Gurvits.CondCount
import MetricTSP.Gurvits.UpDownTruncation
import MetricTSP.Cited.Proofs.StronglyRayleigh
import MetricTSP.Cited.Proofs.Hurwitz
import MetricTSP.Cited.Proofs.RankSeq
import MetricTSP.Cited.Proofs.Hoeffding
import MetricTSP.Cuts.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Bottom-edge increase for middle polygon children (Lemma 7.11)

This file formalizes **Lemma 7.11** (`lem:middleISright`, `payment.tex:998–1068`):

* `lemma_7_11` (`lem:middleISright`): for a polygon cut `S ∈ ℋ` with polygon parent `P = H.parent S`
  such that `S` is neither the leftmost nor the rightmost child of `P` (and `660 * ε_η < epsM`),
  `E[I_S→] ≤ 0.85 β p`.
  - **Departure from the paper (`payment.tex:1029, 1045–1050`):**
    1. Line 1029 cites Lemma 2.22 (`lem:SR>=`) directly on `A→_T`, which fails when `E_ν[A→_T] > 1`
       (where `⌈E_ν[A→_T]⌉ = 2 ≠ 1`). We apply `prob_card_ge_one_of_sr` at `p₀ = 1 - 2 ε_η ≤ 1`,
       which reduces the mean via stochastic dominance (`bernoulliSum_prob_ge_mono`) before calling
       Lemma 2.22.
    2. Line 1045 cites Corollary 2.24 (`lem:treeoneedge`) under the conditioned measure
       `ν = (condTreeInside H μ P | C→_T = 0)`, where Held–Karp marginals no longer hold; we prove
       `P_ν[E(u_{i-1}, S)_T = 1] ≥ 1 - 4 ε_η` directly from Lemma 2.23 and Fact 2.12 (`fact:e0`).
       See `corrections/paper.md`, "Lemma 7.11, the uses of Lemma 2.22 and Corollary 2.24".
    3. Line 1050 writes `P_ν[R_T = 0] ≥ 1 - 4 ε_η` for the remaining across edges `R`, omitting
       the `+ ε_η / 2` shift from conditioning `P` to be a tree; we use `1 - 4.5 ε_η`, yielding
       `P_ν[δ→(S)_T = 2] ≥ 1 - 12.5 ε_η` instead of `1 - 12 ε_η`. Since
       `0.155 (1 - 12.5 ε_η) ≥ 0.153` holds for `660 ε_η < ε_M`, the final `0.85 β p` bound stands.
-/

public section

namespace MetricTSP

open Finset Payment.Bottom

section MiddleHelpers

variable {V : Type} [Fintype V] [DecidableEq V]
variable {x₀ : Sym2 V → ℝ} {u₀ v₀ : V} {ε_η β : ℝ}

/-- Three-event union bound on the support of a probability measure `ν`. -/
private theorem prob_le_add_three {ι : Type*} [Fintype ι] {ν : Finset ι → ℝ}
    (hprob : IsProbMeasure ν) {P Q₁ Q₂ Q₃ : Finset ι → Prop}
    (himp : ∀ T, ν T ≠ 0 → P T → Q₁ T ∨ Q₂ T ∨ Q₃ T) :
    prob ν P ≤ prob ν Q₁ + prob ν Q₂ + prob ν Q₃ := by
  classical
  simp only [prob, ← sum_add_distrib]
  refine sum_le_sum fun T _ => ?_
  by_cases hT : ν T = 0
  · simp [hT]
  · have hnn := hprob.1 T
    by_cases hP : P T
    · simp only [hP, ↓reduceIte]
      rcases himp T hT hP with h1 | h2 | h3
      · have h2nn : 0 ≤ if Q₂ T then ν T else 0 := by split_ifs <;> [exact hnn; exact le_rfl]
        have h3nn : 0 ≤ if Q₃ T then ν T else 0 := by split_ifs <;> [exact hnn; exact le_rfl]
        simp only [h1, ↓reduceIte]; linarith only [h2nn, h3nn]
      · have h1nn : 0 ≤ if Q₁ T then ν T else 0 := by split_ifs <;> [exact hnn; exact le_rfl]
        have h3nn : 0 ≤ if Q₃ T then ν T else 0 := by split_ifs <;> [exact hnn; exact le_rfl]
        simp only [h2, ↓reduceIte]; linarith only [h1nn, h3nn]
      · have h1nn : 0 ≤ if Q₁ T then ν T else 0 := by split_ifs <;> [exact hnn; exact le_rfl]
        have h2nn : 0 ≤ if Q₂ T then ν T else 0 := by split_ifs <;> [exact hnn; exact le_rfl]
        simp only [h3, ↓reduceIte]; linarith only [h1nn, h2nn]
    · simp only [hP, ↓reduceIte]
      have h1nn : 0 ≤ if Q₁ T then ν T else 0 := by split_ifs <;> [exact hnn; exact le_rfl]
      have h2nn : 0 ≤ if Q₂ T then ν T else 0 := by split_ifs <;> [exact hnn; exact le_rfl]
      have h3nn : 0 ≤ if Q₃ T then ν T else 0 := by split_ifs <;> [exact hnn; exact le_rfl]
      linarith only [h1nn, h2nn, h3nn]

/-- A middle child `S` of a polygon cut `P = H.parent S` has two distinct sibling neighbors
`uL, uR ∈ H.children P` (distinct from `S` and from each other) with `x(E(uL, S)) ≥ 1 - ε_η`
and `x(E(S, uR)) ≥ 1 - ε_η`. -/
private theorem exists_polyOrder_neighbors (H : Hierarchy x₀ u₀ v₀ ε_η)
    {S : Finset V} (hS : S ∈ H.cuts) (hne : S ≠ H.root)
    (hP : H.parent S ∈ H.polygonCuts)
    (hnotFirst : S ≠ H.polyFirst (H.parent S))
    (hnotLast : S ≠ H.polyLast (H.parent S)) :
    ∃ uL ∈ H.children (H.parent S), ∃ uR ∈ H.children (H.parent S),
      uL ≠ S ∧ uR ≠ S ∧ uL ≠ uR ∧
      (1 : ℝ) - ε_η ≤ ∑ e ∈ edgesBetween H.E uL S, x₀ e ∧
      (1 : ℝ) - ε_η ≤ ∑ e ∈ edgesBetween H.E S uR, x₀ e := by
  set P := H.parent S
  have hPC : P ∈ H.cuts := H.polygonCuts_subset hP
  have hS_child : S ∈ H.children P := (H.mem_children_iff hPC).mpr ⟨hS, hne, rfl⟩
  have hS_mem : S ∈ H.polyOrder P := by
    rw [← List.mem_toFinset, H.polyOrder_toFinset P hP]; exact hS_child
  obtain ⟨i, hi, hiS⟩ := List.mem_iff_getElem.mp hS_mem
  have hlen := H.polyOrder_two_le_length P hP
  have hi_ne0 : i ≠ 0 := by
    intro h0; subst h0
    exact hnotFirst (hiS.symm.trans (H.polyFirst_eq_getElem hP).symm)
  have hi_ne_last : i ≠ (H.polyOrder P).length - 1 := by
    intro hl; subst hl
    exact hnotLast (hiS.symm.trans (H.polyLast_eq_getElem hP).symm)
  have hi_gt0 : 0 < i := Nat.pos_of_ne_zero hi_ne0
  have hi_lt : i + 1 < (H.polyOrder P).length := by omega
  let uL := (H.polyOrder P)[i - 1]'(by omega)
  let uR := (H.polyOrder P)[i + 1]'hi_lt
  have hnodup := H.polyOrder_nodup P hP
  have huL_child : uL ∈ H.children P := by
    rw [Hierarchy.children, ← H.polyOrder_toFinset P hP, List.mem_toFinset]
    exact List.getElem_mem _
  have huR_child : uR ∈ H.children P := by
    rw [Hierarchy.children, ← H.polyOrder_toFinset P hP, List.mem_toFinset]
    exact List.getElem_mem _
  have huL_ne : uL ≠ S := by
    rw [← hiS]
    intro hEq
    have := (List.Nodup.getElem_inj_iff hnodup).mp hEq
    omega
  have huR_ne : uR ≠ S := by
    rw [← hiS]
    intro hEq
    have := (List.Nodup.getElem_inj_iff hnodup).mp hEq
    omega
  have huLR_ne : uL ≠ uR := by
    intro hEq
    have := (List.Nodup.getElem_inj_iff hnodup).mp hEq
    omega
  have hL_ge : (1 : ℝ) - ε_η ≤ ∑ e ∈ edgesBetween H.E uL S, x₀ e := by
    have hadj := H.poly_adj_ge P hP (i - 1) (by omega)
    have hidx : i - 1 + 1 = i := by omega
    have hEq : (H.polyOrder P)[i - 1 + 1]'(by omega) = S := by
      simpa [hidx] using hiS
    rw [hEq] at hadj
    exact hadj
  have hR_ge : (1 : ℝ) - ε_η ≤ ∑ e ∈ edgesBetween H.E S uR, x₀ e := by
    have hadj := H.poly_adj_ge P hP i hi_lt
    rw [hiS] at hadj
    exact hadj
  exact ⟨uL, huL_child, uR, huR_child, huL_ne, huR_ne, huLR_ne, hL_ge, hR_ge⟩

/-- For any `T₁` in the support of `condTreeInside H μ P` and any nonempty `W ⊆ P`,
`|(edgesIn H.E W ∩ T₁)| ≤ W.card - 1`. -/
private theorem card_edgesIn_le_of_condTreeInside (H : Hierarchy x₀ u₀ v₀ ε_η)
    {μ : Finset (Sym2 V) → ℝ} (hmax : IsMaxEntropyDist H.E x₀ μ)
    {P W : Finset V} (hWP : W ⊆ P) (hWne : W.Nonempty)
    {T₁ : Finset (Sym2 V)} (hT₁ : condTreeInside H μ P T₁ ≠ 0) :
    (edgesIn H.E W ∩ T₁).card ≤ W.card - 1 := by
  classical
  have hsub : T₁ ⊆ edgesIn H.E P := isSupportedOn_projection _ _ T₁ hT₁
  have hex : ∃ T, T ∩ edgesIn H.E P = T₁ ∧ condTree H μ P T ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hT₁
    simp only [condTreeInside, projection, hsub, ↓reduceIte]
    refine sum_eq_zero fun T _ => ?_
    split_ifs with heq
    · exact hall T heq
    · rfl
  rcases hex with ⟨T, rfl, hνT⟩
  have hμT : μ T ≠ 0 := fun h0 => hνT (by simp [condTree, cond, h0])
  have hEW_sub : edgesIn H.E W ⊆ edgesIn H.E P := fun e he => by
    induction e using Sym2.ind with
    | _ a b =>
      rcases mem_edgesIn.mp he with ⟨heE, ha, hb⟩
      exact mem_edgesIn.mpr ⟨heE, hWP ha, hWP hb⟩
  have heq : edgesIn H.E W ∩ (T ∩ edgesIn H.E P) = edgesIn H.E W ∩ T := by
    rw [inter_comm T, ← inter_assoc, inter_eq_left.mpr hEW_sub]
  rw [heq]
  exact isSpanningTree_edgesIn_card_le (fun _ he => H.mem_E_not_isDiag he) (hmax.1.2 T hμT) hWne

/-- For any nonempty `W ⊆ P` avoiding `u₀, v₀`, `x(E(W)) ≥ W.card - x(δ(W)) / 2`. -/
private theorem edgesIn_weight_ge_of_cut_le (H : Hierarchy x₀ u₀ v₀ ε_η)
    (hx₀ : IsHeldKarpFeasible x₀) {W : Finset V}
    (hu₀ : u₀ ∉ W) (hv₀ : v₀ ∉ W) {ε : ℝ}
    (hcut : ∑ e ∈ cut H.E W, x₀ e ≤ 2 + ε) :
    (W.card : ℝ) - 1 - ε / 2 ≤ ∑ e ∈ edgesIn H.E W, x₀ e := by
  have hhand := sum_cut_singleton_eq H.E x₀ (fun _ he => H.mem_E_not_isDiag he) W
  have hdeg : (2 : ℝ) * W.card ≤ ∑ v ∈ W, ∑ e ∈ cut H.E {v}, x₀ e := by
    calc
      (2 : ℝ) * W.card = ∑ _v ∈ W, (2 : ℝ) := by simp [mul_comm]
      _ ≤ ∑ v ∈ W, ∑ e ∈ cut H.E {v}, x₀ e := by
        refine sum_le_sum fun v hv => ?_
        exact H.two_le_cut_of_isHeldKarpFeasible hx₀
          (H.singleton_mem v (fun h => hu₀ (h ▸ hv)) (fun h => hv₀ (h ▸ hv)))
  linarith only [hhand, hdeg, hcut]

/-- Probability of `¬ IsTreeOn H.E W` under any probability measure `ν` supported on `condTreeInside H μ P`:
`prob ν (fun T => ¬ IsTreeOn H.E W T) ≤ (W.card - 1) - expect ν (E(W)_T)`. -/
private theorem prob_not_isTreeOn_le_of_support (H : Hierarchy x₀ u₀ v₀ ε_η)
    {μ ν : Finset (Sym2 V) → ℝ} (hmax : IsMaxEntropyDist H.E x₀ μ)
    (hprobν : IsProbMeasure ν) {P W : Finset V} (hWP : W ⊆ P) (hWne : W.Nonempty)
    (hsupp : ∀ T, ν T ≠ 0 → condTreeInside H μ P T ≠ 0) :
    prob ν (fun T => ¬ IsTreeOn H.E W T) ≤
      ((W.card : ℝ) - 1) - expect ν (fun T => ((edgesIn H.E W ∩ T).card : ℝ)) := by
  classical
  have hWpos : 1 ≤ W.card := card_pos.mpr hWne
  have hWcast : ((W.card - 1 : ℕ) : ℝ) = (W.card : ℝ) - 1 := by
    rw [Nat.cast_sub hWpos, Nat.cast_one]
  have hpt : ∀ T, (if ¬ IsTreeOn H.E W T then ν T else 0) ≤
      ν T * (((W.card : ℝ) - 1) - ((edgesIn H.E W ∩ T).card : ℝ)) := by
    intro T
    by_cases hT : ν T = 0
    · simp [hT]
    · have hnn := hprobν.1 T
      have hle := card_edgesIn_le_of_condTreeInside H hmax hWP hWne (hsupp T hT)
      by_cases hTr : IsTreeOn H.E W T
      · simp only [hTr, not_true_eq_false, ↓reduceIte]
        have heq : ((edgesIn H.E W ∩ T).card : ℝ) = (W.card : ℝ) - 1 := by
          rw [← hWcast]; exact_mod_cast hTr
        rw [heq, sub_self, mul_zero]
      · simp only [hTr, not_false_eq_true, ↓reduceIte]
        have hlt : (edgesIn H.E W ∩ T).card + 1 ≤ W.card - 1 := by
          have hne : (edgesIn H.E W ∩ T).card ≠ W.card - 1 := hTr
          omega
        have hltR : ((edgesIn H.E W ∩ T).card : ℝ) + 1 ≤ (W.card : ℝ) - 1 := by
          have h1 : (((edgesIn H.E W ∩ T).card + 1 : ℕ) : ℝ) ≤ ((W.card - 1 : ℕ) : ℝ) :=
            Nat.cast_le.mpr hlt
          rw [Nat.cast_add, Nat.cast_one, hWcast] at h1
          exact h1
        nlinarith only [hnn, hltR]
  have hsum := sum_le_sum fun T (_ : T ∈ univ) => hpt T
  have hrhs : (∑ T : Finset (Sym2 V), ν T * (((W.card : ℝ) - 1) - ((edgesIn H.E W ∩ T).card : ℝ))) =
      ((W.card : ℝ) - 1) - expect ν (fun T => ((edgesIn H.E W ∩ T).card : ℝ)) := by
    simp only [expect, mul_sub, sum_sub_distrib, ← sum_mul, hprobν.2, one_mul]
  rw [hrhs] at hsum
  have hlhs : prob ν (fun T => ¬ IsTreeOn H.E W T) =
      ∑ T : Finset (Sym2 V), if ¬ IsTreeOn H.E W T then ν T else 0 := by
    simp only [prob]
    refine sum_congr rfl fun T _ => by by_cases h : IsTreeOn H.E W T <;> simp [h]
  rw [hlhs]
  exact hsum

/-- Direct proof under `ν = cond (condTreeInside H μ P) (Cac_T = 0)` that
`1 - 4 * ε_η ≤ P_ν[E(u, S)_T = 1]` for any sibling `u ∈ H.children P \ {S}` with
`x(E(u, S)) ≥ 1 - ε_η` (replacing the invalid invocation of `lem:treeoneedge` at
`payment.tex:1045`; see `corrections/paper.md`, "Lemma 7.11, the uses of Lemma 2.22 and
Corollary 2.24"). -/
private theorem prob_edgesBetween_eq_one_under_nu (H : Hierarchy x₀ u₀ v₀ ε_η)
    {μ : Finset (Sym2 V) → ℝ} (hx₀ : IsHeldKarpFeasible x₀) (hmax : IsMaxEntropyDist H.E x₀ μ)
    {S u : Finset V} (hS : S ∈ H.polygonCuts) (hne : S ≠ H.root)
    (hu : u ∈ H.children (H.parent S)) (huS : u ≠ S)
    (hε : ε_η < 2)
    (hpos : 0 < prob (condTreeInside H μ (H.parent S))
      (fun T => (H.restrictAcross S (H.polyC S) ∩ T).card = 0))
    (hweight : 1 - ε_η ≤ ∑ e ∈ edgesBetween H.E u S, x₀ e) :
    1 - 4 * ε_η ≤
      prob (cond (condTreeInside H μ (H.parent S))
        (fun T => (H.restrictAcross S (H.polyC S) ∩ T).card = 0))
        (fun T => (edgesBetween H.E u S ∩ T).card = 1) := by
  classical
  set P := H.parent S
  set Cac := H.restrictAcross S (H.polyC S)
  set ν₁ := condTreeInside H μ P
  set ν := cond ν₁ (fun T => (Cac ∩ T).card = 0)
  have hScuts : S ∈ H.cuts := H.polygonCuts_subset hS
  have hPC : P ∈ H.cuts := H.parent_mem hScuts hne
  have hS_child : S ∈ H.children P := (H.mem_children_iff hPC).mpr ⟨hScuts, hne, rfl⟩
  have huC : u ∈ H.cuts := H.children_subset_cuts P hu
  have hdisj_uS : Disjoint u S := H.children_pairwiseDisjoint P hu hS_child huS
  have hprob₁ : IsProbMeasure ν₁ :=
    projection_isProbMeasure (cond_isProbMeasure hmax.1.1 (prob_isTreeOn_pos hx₀ hmax hPC hε)) _
  have hprobν : IsProbMeasure ν := cond_isProbMeasure hprob₁ hpos
  have hsupp_ν : ∀ T, ν T ≠ 0 → ν₁ T ≠ 0 := fun T hT h0 => hT (by simp [ν, cond, h0])
  have hCac_sub : Cac ⊆ edgesIn H.E P :=
    inter_subset_right.trans (cutAcross_subset_edgesIn_parent H hScuts hne)
  have hCac_le : ∑ e ∈ Cac, x₀ e ≤ ε_η :=
    (sum_le_sum_of_subset_of_nonneg inter_subset_left fun e _ _ => hx₀.2.2.1 e).trans
      (H.polyC_weight_le hS)
  have huP : u ⊆ P := (H.child_ssubset hu).subset
  have hSP : S ⊆ P := (H.child_ssubset hS_child).subset
  have huSP : u ∪ S ⊆ P := union_subset huP hSP
  have hEu_sub : edgesIn H.E u ⊆ edgesIn H.E P := fun e he => by
    induction e using Sym2.ind with | _ a b =>
      rcases mem_edgesIn.mp he with ⟨heE, ha, hb⟩
      exact mem_edgesIn.mpr ⟨heE, huP ha, huP hb⟩
  have hES_sub : edgesIn H.E S ⊆ edgesIn H.E P := fun e he => by
    induction e using Sym2.ind with | _ a b =>
      rcases mem_edgesIn.mp he with ⟨heE, ha, hb⟩
      exact mem_edgesIn.mpr ⟨heE, hSP ha, hSP hb⟩
  have hEuS_sub : edgesIn H.E (u ∪ S) ⊆ edgesIn H.E P := fun e he => by
    induction e using Sym2.ind with | _ a b =>
      rcases mem_edgesIn.mp he with ⟨heE, ha, hb⟩
      exact mem_edgesIn.mpr ⟨heE, huSP ha, huSP hb⟩
  -- Disjointness of `Cac ⊆ cut H.E S` from `edgesIn H.E u` and `edgesIn H.E S`.
  have hdisj_Cac_u : Disjoint Cac (edgesIn H.E u) := by
    rw [disjoint_left]
    intro e heC heu
    have heS : e ∈ cut H.E S := H.polyC_subset_cut S (mem_inter.mp heC).1
    induction e using Sym2.ind with | _ a b =>
      rcases mem_edgesIn.mp heu with ⟨_, ha, hb⟩
      rcases (mem_cut.mp heS).2 with ⟨haS, _⟩ | ⟨hbS, _⟩
      · exact disjoint_left.mp hdisj_uS ha haS
      · exact disjoint_left.mp hdisj_uS hb hbS
  have hdisj_Cac_S : Disjoint Cac (edgesIn H.E S) :=
    (disjoint_cut_edgesIn H.E S).mono_left (inter_subset_left.trans (H.polyC_subset_cut S))
  -- 1. `P_ν[¬ IsTreeOn H.E u] ≤ ε_η / 2`.
  have hfail_u : prob ν (fun T => ¬ IsTreeOn H.E u T) ≤ ε_η / 2 := by
    have hp := prob_not_isTreeOn_le_of_support H hmax hprobν huP (H.nonempty u huC) hsupp_ν
    have he := expect_cond_card_zero_edgesIn H hx₀ hmax hPC hε hCac_sub hEu_sub hdisj_Cac_u hpos
    have hw := edgesIn_weight_ge_of_cut_le H hx₀ (H.u₀_not_mem u huC) (H.v₀_not_mem u huC)
      (H.nearMinCut u huC)
    linarith only [hp, he.1, he.2.2.1, hw]
  -- 2. `P_ν[¬ IsTreeOn H.E S] ≤ ε_η / 2`.
  have hfail_S : prob ν (fun T => ¬ IsTreeOn H.E S T) ≤ ε_η / 2 := by
    have hp := prob_not_isTreeOn_le_of_support H hmax hprobν hSP (H.nonempty S hScuts) hsupp_ν
    have he := expect_cond_card_zero_edgesIn H hx₀ hmax hPC hε hCac_sub hES_sub hdisj_Cac_S hpos
    have hw := edgesIn_weight_ge_of_cut_le H hx₀ (H.u₀_not_mem S hScuts) (H.v₀_not_mem S hScuts)
      (H.nearMinCut S hScuts)
    linarith only [hp, he.1, he.2.2.1, hw]
  -- 3. `P_ν[¬ IsTreeOn H.E (u ∪ S)] ≤ 3 * ε_η`.
  have hfail_uS : prob ν (fun T => ¬ IsTreeOn H.E (u ∪ S) T) ≤ 3 * ε_η := by
    have huS_ne : (u ∪ S).Nonempty := (H.nonempty u huC).mono subset_union_left
    have hp := prob_not_isTreeOn_le_of_support H hmax hprobν huSP huS_ne hsupp_ν
    have hcut_uS : ∑ e ∈ cut H.E (u ∪ S), x₀ e ≤ 2 + 4 * ε_η := by
      have hadd := sum_cut_add_of_disjoint H.E x₀ hdisj_uS
      have h1 : ∑ e ∈ cut H.E u, x₀ e ≤ 2 + ε_η := H.nearMinCut u huC
      have h2 : ∑ e ∈ cut H.E S, x₀ e ≤ 2 + ε_η := H.nearMinCut S hScuts
      linarith only [hadd, h1, h2, hweight]
    have hw := edgesIn_weight_ge_of_cut_le H hx₀
      (by simp [H.u₀_not_mem u huC, H.u₀_not_mem S hScuts])
      (by simp [H.v₀_not_mem u huC, H.v₀_not_mem S hScuts]) hcut_uS
    -- `E_ν[E(u ∪ S)_T] = E_ν[(E(u ∪ S) \ Cac)_T] ≥ x(E(u ∪ S) \ Cac) ≥ x(E(u ∪ S)) - x(Cac)`.
    have heq_exp : expect ν (fun T => ((edgesIn H.E (u ∪ S) ∩ T).card : ℝ)) =
        expect ν (fun T => (((edgesIn H.E (u ∪ S) \ Cac) ∩ T).card : ℝ)) := by
      simp only [expect]
      refine sum_congr rfl fun T _ => ?_
      by_cases hT : ν T = 0
      · simp [hT]
      · have hC0 : (Cac ∩ T).card = 0 := by
          by_contra hnot; exact hT (by simp only [ν, cond, hnot, ↓reduceIte])
        have hCempty : Cac ∩ T = ∅ := card_eq_zero.mp hC0
        have hinter_eq : (edgesIn H.E (u ∪ S) \ Cac) ∩ T = edgesIn H.E (u ∪ S) ∩ T := by
          ext e
          simp only [mem_inter, mem_sdiff]
          constructor
          · exact fun ⟨⟨h1, _⟩, h2⟩ => ⟨h1, h2⟩
          · intro ⟨h1, h2⟩
            refine ⟨⟨h1, fun heC => ?_⟩, h2⟩
            have hmem : e ∈ Cac ∩ T := mem_inter.mpr ⟨heC, h2⟩
            rw [hCempty] at hmem
            exact notMem_empty e hmem
        rw [hinter_eq]
    have he := expect_cond_card_zero_edgesIn H hx₀ hmax hPC hε hCac_sub
      (sdiff_subset.trans hEuS_sub) disjoint_sdiff_self_right hpos
    have hdiff_w : (∑ e ∈ edgesIn H.E (u ∪ S), x₀ e) - ∑ e ∈ Cac, x₀ e ≤
        ∑ e ∈ edgesIn H.E (u ∪ S) \ Cac, x₀ e := by
      have h1 : ∑ e ∈ edgesIn H.E (u ∪ S), x₀ e =
          (∑ e ∈ edgesIn H.E (u ∪ S) \ Cac, x₀ e) + ∑ e ∈ edgesIn H.E (u ∪ S) ∩ Cac, x₀ e := by
        rw [← sum_union (disjoint_sdiff_inter _ _), sdiff_union_inter]
      have h2 : ∑ e ∈ edgesIn H.E (u ∪ S) ∩ Cac, x₀ e ≤ ∑ e ∈ Cac, x₀ e :=
        sum_le_sum_of_subset_of_nonneg inter_subset_right fun e _ _ => hx₀.2.2.1 e
      linarith only [h1, h2]
    linarith only [hp, heq_exp, he.1, he.2.2.1, hdiff_w, hCac_le, hw]
  -- 4. Partition `E(u ∪ S) = E(u) ⊔ E(S) ⊔ E(u, S)` so three `IsTreeOn`s imply `E(u, S)_T = 1`.
  have hpart : edgesIn H.E (u ∪ S) = edgesIn H.E u ∪ edgesIn H.E S ∪ edgesBetween H.E u S := by
    ext e
    induction e using Sym2.ind with | _ a b =>
      simp only [mem_union, mem_edgesIn, mem_edgesBetween]
      tauto
  have hd_uS : Disjoint (edgesIn H.E u) (edgesIn H.E S) := by
    rw [disjoint_left]
    intro e heu heS
    induction e using Sym2.ind with | _ a b =>
      exact disjoint_left.mp hdisj_uS (mem_edgesIn.mp heu).2.1 (mem_edgesIn.mp heS).2.1
  have hd_bet : Disjoint (edgesIn H.E u ∪ edgesIn H.E S) (edgesBetween H.E u S) := by
    rw [disjoint_left]
    intro e he1 he2
    induction e using Sym2.ind with | _ a b =>
      rcases mem_edgesBetween.mp he2 with ⟨_, ⟨ha, hb⟩ | ⟨hb, ha⟩⟩ <;>
      rcases mem_union.mp he1 with h1 | h1
      · exact disjoint_left.mp hdisj_uS (mem_edgesIn.mp h1).2.2 hb
      · exact disjoint_left.mp hdisj_uS ha (mem_edgesIn.mp h1).2.1
      · exact disjoint_left.mp hdisj_uS (mem_edgesIn.mp h1).2.1 ha
      · exact disjoint_left.mp hdisj_uS hb (mem_edgesIn.mp h1).2.2
  have himp : ∀ T, IsTreeOn H.E u T → IsTreeOn H.E S T → IsTreeOn H.E (u ∪ S) T →
      (edgesBetween H.E u S ∩ T).card = 1 := by
    intro T htu htS htuS
    have hcard_part : (edgesIn H.E (u ∪ S) ∩ T).card =
        (edgesIn H.E u ∩ T).card + (edgesIn H.E S ∩ T).card + (edgesBetween H.E u S ∩ T).card := by
      rw [hpart, union_inter_distrib_right, union_inter_distrib_right,
        card_union_of_disjoint (hd_bet.mono (by rw [← union_inter_distrib_right]; exact inter_subset_left) inter_subset_left),
        card_union_of_disjoint (hd_uS.mono inter_subset_left inter_subset_left)]
    have hcu : 1 ≤ u.card := card_pos.mpr (H.nonempty u huC)
    have hcS : 1 ≤ S.card := card_pos.mpr (H.nonempty S hScuts)
    have hcuS : (u ∪ S).card = u.card + S.card := card_union_of_disjoint hdisj_uS
    unfold IsTreeOn at htu htS htuS
    omega
  have hunion : prob ν (fun T => (edgesBetween H.E u S ∩ T).card ≠ 1) ≤
      prob ν (fun T => ¬ IsTreeOn H.E u T) +
      prob ν (fun T => ¬ IsTreeOn H.E S T) +
      prob ν (fun T => ¬ IsTreeOn H.E (u ∪ S) T) :=
    prob_le_add_three hprobν fun T _ hne1 => by
      by_contra hall
      push Not at hall
      exact hne1 (himp T hall.1 hall.2.1 hall.2.2)
  have hcomp := prob_add_prob_not hprobν (fun T => (edgesBetween H.E u S ∩ T).card = 1)
  linarith only [hcomp, hunion, hfail_u, hfail_S, hfail_uS]

/-- Numeric exponential inequality for Lemma 7.11 (`payment.tex:1040`):
for `0 ≤ ε_η` and `660 * ε_η < epsM`, `0.495 * (1 - exp (-(1 - 2 * ε_η))) ≥ 0.31`. -/
private theorem numeric_exp_middle {ε_η : ℝ} (hε : 660 * ε_η < epsM) :
    (31 / 100 : ℝ) ≤ (495 / 1000 : ℝ) * (1 - Real.exp (-(1 - 2 * ε_η))) := by
  have h2ε_lt : 2 * ε_η ≤ 1 / 1000 := by unfold epsM at hε; linarith only [hε]
  have hsplit : Real.exp (-(1 - 2 * ε_η)) = Real.exp (2 * ε_η) / Real.exp 1 := by
    rw [← Real.exp_sub]; congr 1; ring
  have hexp_pos : (0 : ℝ) < Real.exp (2 * ε_η) := Real.exp_pos _
  have hsub_le : 1 - 2 * ε_η ≤ (Real.exp (2 * ε_η))⁻¹ := by
    rw [← Real.exp_neg]
    have h := Real.add_one_le_exp (-(2 * ε_η))
    linarith only [h]
  have hexp_ub : Real.exp (2 * ε_η) ≤ (1 - 2 * ε_η)⁻¹ :=
    (le_inv_comm₀ hexp_pos (by linarith only [h2ε_lt] : (0 : ℝ) < 1 - 2 * ε_η)).mpr hsub_le
  have hinv_le : (1 - 2 * ε_η)⁻¹ ≤ (1 - (1 / 1000 : ℝ))⁻¹ :=
    inv_anti₀ (by norm_num) (by linarith only [h2ε_lt])
  have he1 : (27182818283 / 10000000000 : ℝ) < Real.exp 1 := by
    have h := Real.exp_one_gt_d9; linarith only [h]
  have hdiv : Real.exp (2 * ε_η) / Real.exp 1 ≤
      (1 - (1 / 1000 : ℝ))⁻¹ / (27182818283 / 10000000000 : ℝ) := by
    have h1 := div_le_div_of_nonneg_right (hexp_ub.trans hinv_le) (Real.exp_pos 1).le
    have h2 := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ (1 - (1 / 1000 : ℝ))⁻¹)
      (by norm_num : (0 : ℝ) < (27182818283 / 10000000000 : ℝ)) he1.le
    exact h1.trans h2
  have hnum : (31 / 100 : ℝ) ≤
      (495 / 1000 : ℝ) * (1 - (1 - (1 / 1000 : ℝ))⁻¹ / (27182818283 / 10000000000 : ℝ)) := by
    norm_num
  linarith only [hsplit, hdiv, hnum]

end MiddleHelpers

section Lemma711

variable {V : Type} [Fintype V] [DecidableEq V]
variable {x₀ : Sym2 V → ℝ} {u₀ v₀ : V} {ε_η β : ℝ}

/-- **Lemma 7.11** (`lem:middleISright`, `payment.tex:998–1068`):
Let `S ∈ ℋ` be a polygon cut with polygon parent `P = H.parent S`. If `S` is neither the leftmost
nor the rightmost child of `P` (and `660 * ε_η < epsM`, which holds whenever `ε_η ≤ 10⁻¹⁰`),
then for `paymentSetup H μ`,
`E[I_S→] ≤ 0.85 β p`.

Departure from the paper: see the module docstring for the repairs at
`payment.tex:1029, 1045` (reducing the mean in Lemma 2.22 and proving the `1 - 4 ε_η` bound
directly under `ν`; see `corrections/paper.md`, "Lemma 7.11, the uses of Lemma 2.22 and
Corollary 2.24") and the use of `4.5 ε_η` in place of `4 ε_η` at `payment.tex:1050`. -/
theorem lemma_7_11 (H : Hierarchy x₀ u₀ v₀ ε_η) {μ : Finset (Sym2 V) → ℝ}
    (hx₀ : IsHeldKarpFeasible x₀) (hmax : IsMaxEntropyDist H.E x₀ μ)
    (hε : 660 * ε_η < epsM) (hβ : 0 ≤ β)
    {S : Finset V} (hS : S ∈ H.polygonCuts) (hne : S ≠ H.root)
    (hP : H.parent S ∈ H.polygonCuts)
    (hnotFirst : S ≠ H.polyFirst (H.parent S))
    (hnotLast : S ≠ H.polyLast (H.parent S)) :
    expect μ (increaseBotAcross H μ β (paymentSetup H μ) S) ≤
      (85 / 100 : ℝ) * β * pConst := by
  classical
  set P := H.parent S
  have hScuts : S ∈ H.cuts := H.polygonCuts_subset hS
  have hPC : P ∈ H.cuts := H.polygonCuts_subset hP
  have hε_nn : 0 ≤ ε_η := hierarchy_epsEta_nonneg H hx₀
  have hε1 : ε_η < 1 := by unfold epsM at hε; linarith only [hε]
  have hε2 : ε_η < 2 := by linarith only [hε1]
  -- Setup `Aac, Bac, Cac ⊆ edgesIn H.E P` and `H.cutUp S ⊆ H.polyC P`.
  set Aac := H.restrictAcross S (H.polyA S)
  set Bac := H.restrictAcross S (H.polyB S)
  set Cac := H.restrictAcross S (H.polyC S)
  set E₁ := edgesIn H.E P
  set E₂ := H.E \ edgesIn H.E P
  have hcutUp_sub_CP : H.cutUp S ⊆ H.polyC P :=
    cutUp_subset_polyC_of_middle H hScuts hne hP hnotFirst hnotLast
  have hcutAc_sub_E₁ : H.cutAcross S ⊆ E₁ := cutAcross_subset_edgesIn_parent H hScuts hne
  have hAac_sub_E₁ : Aac ⊆ E₁ := inter_subset_right.trans hcutAc_sub_E₁
  have hBac_sub_E₁ : Bac ⊆ E₁ := inter_subset_right.trans hcutAc_sub_E₁
  have hCac_sub_E₁ : Cac ⊆ E₁ := inter_subset_right.trans hcutAc_sub_E₁
  have hdisj_AB : Disjoint Aac Bac :=
    (H.disjoint_polyA_polyB hS).mono inter_subset_left inter_subset_left
  have hdisj_AC : Disjoint Aac Cac :=
    (H.disjoint_polyA_polyC S).mono inter_subset_left inter_subset_left
  have hdisj_BC : Disjoint Bac Cac :=
    (H.disjoint_polyB_polyC S).mono inter_subset_left inter_subset_left
  -- Under `μE := condRand μ (maxFlowEvent H μ P)`, `H.cutUp S` has 0 edges in `T`.
  let μE := condRand μ (maxFlowEvent H μ P)
  let ν₁ := condTreeInside H μ P
  let ν₂ := condRand (condTreeOutsideC0 H μ P) (maxFlowEventInner H μ P)
  have hpos_tree : 0 < prob μ (IsTreeOn H.E P) := prob_isTreeOn_pos hx₀ hmax hPC hε2
  have hprob₁ : IsProbMeasure ν₁ :=
    projection_isProbMeasure (cond_isProbMeasure hmax.1.1 hpos_tree) _
  have hSR₁ : IsStronglyRayleigh ν₁ := isStronglyRayleigh_condTreeInside hx₀ hmax hPC hε2
  have hspec := maxFlowEventInner_spec hx₀ hmax hP hε
  have hpos_r : 0 < randProb (condTreeOutsideC0 H μ P) (maxFlowEventInner H μ P) := by
    have hge := hspec.2.2.1
    have ha : (0 : ℝ) < (246 / 10000 : ℝ) * epsM ^ 2 := by unfold epsM; norm_num
    have hb : (0 : ℝ) < 1 - epsM / (21 / 10) - 2 * ε_η := by unfold epsM at hε ⊢; linarith only [hε]
    linarith only [hge, mul_pos ha hb]
  have hprob₂ : IsProbMeasure ν₂ :=
    isProbMeasure_condRand (isProbMeasure_condTreeOutsideC0 hx₀ hmax hP hε1) hspec.1 hpos_r
  have hsupp₁ : IsSupportedOn ν₁ E₁ := isSupportedOn_projection _ _
  have hsupp_c : IsSupportedOn (condTreeOutsideC0 H μ P) E₂ :=
    isSupportedOn_cond (isSupportedOn_projection _ _)
  have hsupp₂ : IsSupportedOn ν₂ E₂ := fun T hT =>
    hsupp_c T fun h0 => hT (by simp [ν₂, condRand, h0])
  have hprod : μE = product ν₁ ν₂ E₁ E₂ := condRand_maxFlowEvent_eq_product hx₀ hmax hP hε
  have hprobE : IsProbMeasure μE := isProbMeasure_condRand_maxFlowEvent hx₀ hmax hP hε
  -- Step 1: Reduce `P_{μE}[H.IsHappy S]` to `P_{ν₁}[Aac_T = 1 ∧ Bac_T = 1 ∧ Cac_T = 0]`.
  have hhappy_ge_ν₁ :
      prob ν₁ (fun T => (Cac ∩ T).card = 0 ∧ (Aac ∩ T).card = 1 ∧ (Bac ∩ T).card = 1) ≤
        prob μE (H.IsHappy S) := by
    have hprod_ev : prob ν₁ (fun T => (Cac ∩ T).card = 0 ∧ (Aac ∩ T).card = 1 ∧ (Bac ∩ T).card = 1) =
        prob μE (fun T => (Cac ∩ T).card = 0 ∧ (Aac ∩ T).card = 1 ∧ (Bac ∩ T).card = 1) := by
      rw [hprod, ← prob_product_left disjoint_sdiff hprob₂ hsupp₁ hsupp₂]
      refine prob_congr fun T _ => ?_
      have hC : Cac ∩ (T ∩ E₁) = Cac ∩ T := by
        rw [inter_comm T, ← inter_assoc, inter_eq_left.mpr hCac_sub_E₁]
      have hA : Aac ∩ (T ∩ E₁) = Aac ∩ T := by
        rw [inter_comm T, ← inter_assoc, inter_eq_left.mpr hAac_sub_E₁]
      have hB : Bac ∩ (T ∩ E₁) = Bac ∩ T := by
        rw [inter_comm T, ← inter_assoc, inter_eq_left.mpr hBac_sub_E₁]
      rw [hC, hA, hB]
    rw [hprod_ev]
    simp only [prob]
    refine sum_le_sum fun T _ => ?_
    by_cases hT : μE T = 0
    · simp [hT]
    · have hnn := hprobE.1 T
      have hCP0 := (support_condRand_maxFlowEvent hx₀ hmax hP hε hT).2.2.2.2
      have hcutUp0 : (H.cutUp S ∩ T).card = 0 :=
        Nat.eq_zero_of_le_zero ((card_le_card (inter_subset_inter_right hcutUp_sub_CP)).trans_eq hCP0)
      have hup0 : ∀ F, (H.restrictUp S F ∩ T).card = 0 := fun F =>
        Nat.eq_zero_of_le_zero ((card_le_card (inter_subset_inter_right inter_subset_right)).trans_eq hcutUp0)
      by_cases hcond : (Cac ∩ T).card = 0 ∧ (Aac ∩ T).card = 1 ∧ (Bac ∩ T).card = 1
      · have hAeq : (H.polyA S ∩ T).card = 1 := by
          rw [eq_restrictUp_union_restrictAcross H (H.polyA_subset_cut hS), union_inter_distrib_right,
            card_union_of_disjoint ((disjoint_restrictUp_restrictAcross H S _ _).mono inter_subset_left inter_subset_left),
            hup0, zero_add]
          exact hcond.2.1
        have hBeq : (H.polyB S ∩ T).card = 1 := by
          rw [eq_restrictUp_union_restrictAcross H (H.polyB_subset_cut hS), union_inter_distrib_right,
            card_union_of_disjoint ((disjoint_restrictUp_restrictAcross H S _ _).mono inter_subset_left inter_subset_left),
            hup0, zero_add]
          exact hcond.2.2
        have hCeq : (H.polyC S ∩ T).card = 0 := by
          rw [eq_restrictUp_union_restrictAcross H (H.polyC_subset_cut S), union_inter_distrib_right,
            card_union_of_disjoint ((disjoint_restrictUp_restrictAcross H S _ _).mono inter_subset_left inter_subset_left),
            hup0, zero_add]
          exact hcond.1
        have hH : H.IsHappy S T := ⟨hAeq ▸ odd_one, hBeq ▸ odd_one, hCeq⟩
        simp [hcond, hH]
      · simp only [hcond, ↓reduceIte]
        by_cases hH : H.IsHappy S T <;> simp [hH, hnn]
  -- Step 2: Condition `ν₁` on `Cac_T = 0` (`ν := cond ν₁ (Cac_T = 0)`), SR & prob measure.
  have hCac_le : ∑ e ∈ Cac, x₀ e ≤ ε_η :=
    (sum_le_sum_of_subset_of_nonneg inter_subset_left fun e _ _ => hx₀.2.2.1 e).trans
      (H.polyC_weight_le hS)
  have hExp_Cac_ν₁ : expect ν₁ (fun T => ((Cac ∩ T).card : ℝ)) ≤ (3 / 2 : ℝ) * ε_η := by
    have h223 := (lemma_2_23_hierarchy hx₀ hmax hPC hε2).2 Cac ∅ hCac_sub_E₁ (disjoint_empty_left _)
    have hExp := expect_card_inter_maxEntropy hmax (hCac_sub_E₁.trans (edgesIn_subset H.E P))
    have hproj : expect ν₁ (fun T => ((Cac ∩ T).card : ℝ)) =
        expect (condTree H μ P) (fun T => ((Cac ∩ T).card : ℝ)) :=
      expect_card_inter_projection (μ := condTree H μ P) hCac_sub_E₁
    linarith only [h223.1.2, hExp, hproj, hCac_le]
  have hP_Cac0 : 1 - 2 * ε_η ≤ prob ν₁ (fun T => (Cac ∩ T).card = 0) := by
    have hm := one_sub_expect_le_prob_card_zero hprob₁ Cac
    linarith only [hm, hExp_Cac_ν₁, hε_nn]
  have hpos_Cac : 0 < prob ν₁ (fun T => (Cac ∩ T).card = 0) := by
    unfold epsM at hε; linarith only [hP_Cac0, hε]
  let ν := cond ν₁ (fun T => (Cac ∩ T).card = 0)
  have hprobν : IsProbMeasure ν := cond_isProbMeasure hprob₁ hpos_Cac
  have hSRν : IsStronglyRayleigh ν := sr_cond_card_zero srClosedCondOut hprob₁ hSR₁ Cac hpos_Cac
  -- Step 3: Expectation bounds `E_ν[Aac_T], E_ν[Bac_T] ∈ [1 - 2 ε_η, 1 + 3 ε_η]`.
  have hcutUp_le : ∑ e ∈ H.cutUp S, x₀ e ≤ ε_η :=
    (sum_le_sum_of_subset_of_nonneg hcutUp_sub_CP fun e _ _ => hx₀.2.2.1 e).trans
      (H.polyC_weight_le hP)
  have hAac_w : 1 - 2 * ε_η ≤ ∑ e ∈ Aac, x₀ e ∧ ∑ e ∈ Aac, x₀ e ≤ 1 + ε_η := by
    have hsplit : ∑ e ∈ H.polyA S, x₀ e =
        (∑ e ∈ H.restrictUp S (H.polyA S), x₀ e) + ∑ e ∈ Aac, x₀ e := by
      conv_lhs => rw [eq_restrictUp_union_restrictAcross H (H.polyA_subset_cut hS)]
      exact sum_union (disjoint_restrictUp_restrictAcross H S _ _)
    have hup_le : ∑ e ∈ H.restrictUp S (H.polyA S), x₀ e ≤ ε_η :=
      (sum_le_sum_of_subset_of_nonneg inter_subset_right fun e _ _ => hx₀.2.2.1 e).trans hcutUp_le
    have hup_nn : 0 ≤ ∑ e ∈ H.restrictUp S (H.polyA S), x₀ e := sum_nonneg fun e _ => hx₀.2.2.1 e
    have hAge := H.polyA_weight_ge hS
    have hAle := polyA_weight_le H hx₀ hS
    exact ⟨by linarith only [hsplit, hup_le, hAge], by linarith only [hsplit, hup_nn, hAle]⟩
  have hBac_w : 1 - 2 * ε_η ≤ ∑ e ∈ Bac, x₀ e ∧ ∑ e ∈ Bac, x₀ e ≤ 1 + ε_η := by
    have hsplit : ∑ e ∈ H.polyB S, x₀ e =
        (∑ e ∈ H.restrictUp S (H.polyB S), x₀ e) + ∑ e ∈ Bac, x₀ e := by
      conv_lhs => rw [eq_restrictUp_union_restrictAcross H (H.polyB_subset_cut hS)]
      exact sum_union (disjoint_restrictUp_restrictAcross H S _ _)
    have hup_le : ∑ e ∈ H.restrictUp S (H.polyB S), x₀ e ≤ ε_η :=
      (sum_le_sum_of_subset_of_nonneg inter_subset_right fun e _ _ => hx₀.2.2.1 e).trans hcutUp_le
    have hup_nn : 0 ≤ ∑ e ∈ H.restrictUp S (H.polyB S), x₀ e := sum_nonneg fun e _ => hx₀.2.2.1 e
    have hBge := H.polyB_weight_ge hS
    have hBle := polyB_weight_le H hx₀ hS
    exact ⟨by linarith only [hsplit, hup_le, hBge], by linarith only [hsplit, hup_nn, hBle]⟩
  have hExp_Aac : 1 - 2 * ε_η ≤ expect ν (fun T => ((Aac ∩ T).card : ℝ)) ∧
      expect ν (fun T => ((Aac ∩ T).card : ℝ)) ≤ 1 + 3 * ε_η := by
    have h := expect_cond_card_zero_edgesIn H hx₀ hmax hPC hε2 hCac_sub_E₁ hAac_sub_E₁
      hdisj_AC.symm hpos_Cac
    exact ⟨by linarith only [hAac_w.1, h.1, h.2.2.1],
      by linarith only [hAac_w.2, h.2.1, h.2.2.2, hExp_Cac_ν₁]⟩
  have hExp_Bac : 1 - 2 * ε_η ≤ expect ν (fun T => ((Bac ∩ T).card : ℝ)) ∧
      expect ν (fun T => ((Bac ∩ T).card : ℝ)) ≤ 1 + 3 * ε_η := by
    have h := expect_cond_card_zero_edgesIn H hx₀ hmax hPC hε2 hCac_sub_E₁ hBac_sub_E₁
      hdisj_BC.symm hpos_Cac
    exact ⟨by linarith only [hBac_w.1, h.1, h.2.2.1],
      by linarith only [hBac_w.2, h.2.1, h.2.2.2, hExp_Cac_ν₁]⟩
  -- Step 4: Lower bound `P_ν[Aac_T + Bac_T = 2] ≥ 1 - 12.5 * ε_η` via neighbors `uL, uR`.
  obtain ⟨uL, huL, uR, huR, huLS, huRS, huLR, hL_w, hR_w⟩ :=
    exists_polyOrder_neighbors H hScuts hne hP hnotFirst hnotLast
  have hEL_eq1 : 1 - 4 * ε_η ≤ prob ν (fun T => (edgesBetween H.E uL S ∩ T).card = 1) :=
    prob_edgesBetween_eq_one_under_nu H hx₀ hmax hS hne huL huLS hε2 hpos_Cac hL_w
  have hER_eq1 : 1 - 4 * ε_η ≤ prob ν (fun T => (edgesBetween H.E S uR ∩ T).card = 1) := by
    have hcomm : edgesBetween H.E S uR = edgesBetween H.E uR S := edgesBetween_comm H.E S uR
    rw [hcomm] at hR_w ⊢
    exact prob_edgesBetween_eq_one_under_nu H hx₀ hmax hS hne huR huRS hε2 hpos_Cac hR_w
  let EL := edgesBetween H.E uL S
  let ER := edgesBetween H.E S uR
  let R := H.cutAcross S \ (EL ∪ ER)
  have hS_child : S ∈ H.children P := (H.mem_children_iff hPC).mpr ⟨hScuts, hne, rfl⟩
  have hEL_sub : EL ⊆ H.cutAcross S := by
    dsimp only [EL]
    rw [H.cutAcross_eq_edgesBetween hScuts hne, edgesBetween_comm H.E uL S]
    refine edgesBetween_mono subset_rfl fun v hv => mem_sdiff.mpr ⟨(H.child_ssubset huL).subset hv, ?_⟩
    exact fun hvS => disjoint_left.mp (H.children_pairwiseDisjoint P huL hS_child huLS) hv hvS
  have hER_sub : ER ⊆ H.cutAcross S := by
    rw [H.cutAcross_eq_edgesBetween hScuts hne]
    refine edgesBetween_mono subset_rfl fun v hv => mem_sdiff.mpr ⟨(H.child_ssubset huR).subset hv, ?_⟩
    exact fun hvS => disjoint_left.mp (H.children_pairwiseDisjoint P huR hS_child huRS) hv hvS
  have hdisj_LR : Disjoint EL ER := by
    dsimp only [EL, ER]
    rw [edgesBetween_comm H.E uL S]
    exact disjoint_edgesBetween_right
      (H.children_pairwiseDisjoint P huL huR huLR)
      (H.children_pairwiseDisjoint P hS_child huR huRS.symm)
  have hR_w : ∑ e ∈ R, x₀ e ≤ 3 * ε_η := by
    have hsplit : ∑ e ∈ H.cutAcross S, x₀ e =
        (∑ e ∈ R, x₀ e) + (∑ e ∈ EL, x₀ e) + ∑ e ∈ ER, x₀ e := by
      rw [add_assoc, ← sum_union hdisj_LR, ← sum_union disjoint_sdiff_self_left,
        sdiff_union_of_subset (union_subset hEL_sub hER_sub)]
    have hcutAc_le : ∑ e ∈ H.cutAcross S, x₀ e ≤ 2 + ε_η :=
      (sum_le_sum_of_subset_of_nonneg (by unfold Hierarchy.cutAcross; exact sdiff_subset)
        fun e _ _ => hx₀.2.2.1 e).trans (H.nearMinCut S hScuts)
    linarith only [hsplit, hcutAc_le, hL_w, hR_w]
  -- `P_ν[R_T = 0] ≥ 1 - 4.5 * ε_η`.
  have hR_eq0 : 1 - (9 / 2 : ℝ) * ε_η ≤ prob ν (fun T => (R ∩ T).card = 0) := by
    have hm := one_sub_expect_le_prob_card_zero hprobν R
    have hR_exp_eq : expect ν (fun T => ((R ∩ T).card : ℝ)) =
        expect ν (fun T => (((R \ Cac) ∩ T).card : ℝ)) := by
      simp only [expect]
      refine sum_congr rfl fun T _ => ?_
      by_cases hT : ν T = 0
      · simp [hT]
      · have hC0 : (Cac ∩ T).card = 0 := by
          by_contra hnot; exact hT (by simp only [ν, cond, hnot, ↓reduceIte])
        have hCempty : Cac ∩ T = ∅ := card_eq_zero.mp hC0
        have hinter : (R \ Cac) ∩ T = R ∩ T := by
          ext e; simp only [mem_inter, mem_sdiff]
          refine ⟨fun ⟨⟨h1, _⟩, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨⟨h1, fun heC => ?_⟩, h2⟩⟩
          have hm' : e ∈ Cac ∩ T := mem_inter.mpr ⟨heC, h2⟩
          rw [hCempty] at hm'; exact notMem_empty e hm'
        rw [hinter]
    have hRsub_E₁ : R \ Cac ⊆ E₁ := sdiff_subset.trans (sdiff_subset.trans hcutAc_sub_E₁)
    have h12 := expect_cond_card_zero_edgesIn H hx₀ hmax hPC hε2 hCac_sub_E₁ hRsub_E₁
      disjoint_sdiff_self_right hpos_Cac
    have hRw_le : ∑ e ∈ R \ Cac, x₀ e ≤ 3 * ε_η :=
      (sum_le_sum_of_subset_of_nonneg sdiff_subset fun e _ _ => hx₀.2.2.1 e).trans hR_w
    -- `E_ν[R_T] ≤ E_{ν₁}[(R \ Cac)_T] + E_{ν₁}[Cac_T] = E_{ν₁}[(R ∪ Cac)_T] ≤ x(R ∪ Cac) + ε_η/2 ≤ 4.5 ε_η`.
    have hRuC_eq : expect ν₁ (fun T => (((R \ Cac) ∩ T).card : ℝ)) +
        expect ν₁ (fun T => ((Cac ∩ T).card : ℝ)) =
        expect ν₁ (fun T => (((R ∪ Cac) ∩ T).card : ℝ)) := by
      rw [expect_card_inter, expect_card_inter, expect_card_inter,
        ← sum_union disjoint_sdiff_self_left, sdiff_union_self_eq_union]
    have hRuC_sub : R ∪ Cac ⊆ E₁ := union_subset (sdiff_subset.trans hcutAc_sub_E₁) hCac_sub_E₁
    have h223 := (lemma_2_23_hierarchy hx₀ hmax hPC hε2).2 (R ∪ Cac) ∅ hRuC_sub (disjoint_empty_left _)
    have hExp := expect_card_inter_maxEntropy hmax (hRuC_sub.trans (edgesIn_subset H.E P))
    have hproj : expect ν₁ (fun T => (((R ∪ Cac) ∩ T).card : ℝ)) =
        expect (condTree H μ P) (fun T => (((R ∪ Cac) ∩ T).card : ℝ)) :=
      expect_card_inter_projection (μ := condTree H μ P) hRuC_sub
    have hRuC_w : ∑ e ∈ R ∪ Cac, x₀ e ≤ (∑ e ∈ R, x₀ e) + ∑ e ∈ Cac, x₀ e := by
      have h := sum_union_inter (s₁ := R) (s₂ := Cac) (f := x₀)
      have hnn : 0 ≤ ∑ e ∈ R ∩ Cac, x₀ e := sum_nonneg fun e _ => hx₀.2.2.1 e
      linarith only [h, hnn]
    linarith only [hm, hR_exp_eq, h12.2.2.2, hRuC_eq, h223.1.2, hExp, hproj, hRuC_w, hR_w, hCac_le]
  -- Combine `EL = 1`, `ER = 1`, `R = 0` into `P_ν[Aac_T + Bac_T = 2] ≥ 1 - 12.5 * ε_η`.
  have hsum2_ge : 1 - (25 / 2 : ℝ) * ε_η ≤
      prob ν (fun T => (T ∩ Aac).card + (T ∩ Bac).card = 2) := by
    have hcutAc_part := cutAcross_eq_restrictAcross_union H hS
    have hcutAc_LR : H.cutAcross S = R ∪ EL ∪ ER := by
      rw [union_assoc, sdiff_union_of_subset (union_subset hEL_sub hER_sub)]
    have hdisj_R_LR : Disjoint R (EL ∪ ER) := disjoint_sdiff_self_left
    have hdisj_AB_C : Disjoint (Aac ∪ Bac) Cac := disjoint_union_left.mpr ⟨hdisj_AC, hdisj_BC⟩
    have hunion : prob ν (fun T => (T ∩ Aac).card + (T ∩ Bac).card ≠ 2) ≤
        prob ν (fun T => (EL ∩ T).card ≠ 1) +
        prob ν (fun T => (ER ∩ T).card ≠ 1) +
        prob ν (fun T => (R ∩ T).card ≠ 0) :=
      prob_le_add_three hprobν fun T hT hne2 => by
        have hC0 : (Cac ∩ T).card = 0 := by
          by_contra hnot; exact hT (by simp only [ν, cond, hnot, ↓reduceIte])
        have hcard1 : (H.cutAcross S ∩ T).card = (Aac ∩ T).card + (Bac ∩ T).card := by
          rw [hcutAc_part, union_inter_distrib_right, union_inter_distrib_right,
            card_union_of_disjoint (hdisj_AB_C.mono (by rw [← union_inter_distrib_right]; exact inter_subset_left) inter_subset_left),
            card_union_of_disjoint (hdisj_AB.mono inter_subset_left inter_subset_left), hC0, add_zero]
        have hcard2 : (H.cutAcross S ∩ T).card = (R ∩ T).card + (EL ∩ T).card + (ER ∩ T).card := by
          rw [hcutAc_LR, union_assoc, union_inter_distrib_right, union_inter_distrib_right,
            card_union_of_disjoint (hdisj_R_LR.mono inter_subset_left (by rw [← union_inter_distrib_right]; exact inter_subset_left)),
            card_union_of_disjoint (hdisj_LR.mono inter_subset_left inter_subset_left), add_assoc]
        have hcomm_AB : (T ∩ Aac).card + (T ∩ Bac).card = (Aac ∩ T).card + (Bac ∩ T).card := by
          rw [inter_comm T Aac, inter_comm T Bac]
        by_contra hall
        push Not at hall
        omega
    have hc0 := prob_add_prob_not hprobν (fun T => (T ∩ Aac).card + (T ∩ Bac).card = 2)
    have hc1 := prob_add_prob_not hprobν (fun T => (EL ∩ T).card = 1)
    have hc2 := prob_add_prob_not hprobν (fun T => (ER ∩ T).card = 1)
    have hc3 := prob_add_prob_not hprobν (fun T => (R ∩ T).card = 0)
    linarith only [hunion, hc0, hc1, hc2, hc3, hEL_eq1, hER_eq1, hR_eq0]
  have hsum2_pos : 0 < prob ν (fun T => (T ∩ Aac).card + (T ∩ Bac).card = 2) := by
    unfold epsM at hε; linarith only [hsum2_ge, hε]
  -- Step 5: Apply Corollary 5.5 (`corollary_5_5`) to get `P_ν[Aac_T = 1 | Aac_T + Bac_T = 2] ≥ 0.155`.
  have hp0_pos : 0 < 1 - 2 * ε_η := by unfold epsM at hε; linarith only [hε]
  have hp0_le1 : 1 - 2 * ε_η ≤ 1 := by linarith only [hε_nn]
  have hAge1 : 1 - Real.exp (-(1 - 2 * ε_η)) ≤ prob ν (fun T => 1 ≤ (T ∩ Aac).card) := by
    have h := prob_card_ge_one_of_sr srClosedProjection srRankSeqBernoulliSum hoeffding_theorem_4
      hprobν hSRν Aac hp0_pos hp0_le1 hExp_Aac.1
    rwa [prob_congr fun T _ => by rw [inter_comm Aac T]] at h
  have hBge1 : 1 - Real.exp (-(1 - 2 * ε_η)) ≤ prob ν (fun T => 1 ≤ (T ∩ Bac).card) := by
    have h := prob_card_ge_one_of_sr srClosedProjection srRankSeqBernoulliSum hoeffding_theorem_4
      hprobν hSRν Bac hp0_pos hp0_le1 hExp_Bac.1
    rwa [prob_congr fun T _ => by rw [inter_comm Bac T]] at h
  have hAle1 : (495 / 1000 : ℝ) ≤ prob ν (fun T => (T ∩ Aac).card ≤ 1) := by
    have h := markov_card_le_one hprobν Aac
    rw [prob_congr fun T _ => by rw [inter_comm Aac T]] at h
    unfold epsM at hε; linarith only [h, hExp_Aac.2, hε]
  have hBle1 : (495 / 1000 : ℝ) ≤ prob ν (fun T => (T ∩ Bac).card ≤ 1) := by
    have h := markov_card_le_one hprobν Bac
    rw [prob_congr fun T _ => by rw [inter_comm Bac T]] at h
    unfold epsM at hε; linarith only [h, hExp_Bac.2, hε]
  have hε1_nn : 0 ≤ 1 - Real.exp (-(1 - 2 * ε_η)) := by
    have h1 := numeric_exp_middle hε
    linarith only [h1]
  have h55 := (corollary_5_5 srNegativelyAssociated srClosedProjection srClosedTruncation
    theorem_2_10 srRankSeqLogConcave hprobν hSRν hdisj_AB
    (k_A := 0) (k_B := 0) (n_A := 1) (n_B := 1)
    (fun _ _ => Nat.zero_le _) (fun _ _ => Nat.zero_le _)
    (Nat.zero_le 1) (Nat.zero_le 1) hsum2_pos
    hε1_nn (by norm_num) hAge1 hBge1 hAle1 hBle1
    (p_m := 0) ⟨0, le_rfl, by omega, prob_nonneg (cond_isProbMeasure hprobν hsum2_pos) _⟩).1
  have hcond_ge : (155 / 1000 : ℝ) ≤
      prob (cond ν fun T => (T ∩ Aac).card + (T ∩ Bac).card = 2) (fun T => (T ∩ Aac).card = 1) := by
    have hnum := numeric_exp_middle hε
    have hmin : min ((1 : ℝ) / (((1 - 0 : ℕ) : ℝ) + 1)) ((1 : ℝ) / (((1 - 0 : ℕ) : ℝ) + 1)) =
        (1 / 2 : ℝ) := by norm_num
    rw [hmin] at h55
    linarith only [h55, hnum]
  -- Step 6: Chain all probability lower bounds to `P_{μE}[H.IsHappy S] ≥ 0.152`.
  have hPν_11_ge : (153 / 1000 : ℝ) ≤
      prob ν (fun T => (Aac ∩ T).card = 1 ∧ (Bac ∩ T).card = 1) := by
    have hmul_eq : prob ν (fun T => (T ∩ Aac).card + (T ∩ Bac).card = 2) *
        prob (cond ν fun T => (T ∩ Aac).card + (T ∩ Bac).card = 2) (fun T => (T ∩ Aac).card = 1) =
        prob ν (fun T => (Aac ∩ T).card = 1 ∧ (Bac ∩ T).card = 1) := by
      rw [← prob_and_eq_mul_cond hsum2_pos]
      refine prob_congr fun T _ => ?_
      rw [inter_comm T Aac, inter_comm T Bac]
      omega
    have hmul_le : (1 - (25 / 2 : ℝ) * ε_η) * (155 / 1000 : ℝ) ≤
        prob ν (fun T => (Aac ∩ T).card = 1 ∧ (Bac ∩ T).card = 1) := by
      rw [← hmul_eq]
      exact mul_le_mul hsum2_ge hcond_ge (by norm_num) hsum2_pos.le
    unfold epsM at hε
    linarith only [hmul_le, hε, hε_nn]
  have hhappy_ge : (152 / 1000 : ℝ) ≤ prob μE (H.IsHappy S) := by
    have hchain : prob ν₁ (fun T => (Cac ∩ T).card = 0) *
        prob ν (fun T => (Aac ∩ T).card = 1 ∧ (Bac ∩ T).card = 1) =
        prob ν₁ (fun T => (Cac ∩ T).card = 0 ∧ (Aac ∩ T).card = 1 ∧ (Bac ∩ T).card = 1) :=
      (prob_and_eq_mul_cond hpos_Cac).symm
    have hmul := mul_le_mul hP_Cac0 hPν_11_ge (by norm_num) hpos_Cac.le
    unfold epsM at hε
    linarith only [hhappy_ge_ν₁, hchain, hmul, hε, hε_nn]
  -- Step 7: Plug into `expect_increaseBotAcross_le_of_polyParent_all`.
  have hnotHappy_le : prob μE (fun T => ¬ H.IsHappy S T) ≤ 1 - (152 / 1000 : ℝ) := by
    have hcomp := prob_add_prob_not hprobE (H.IsHappy S)
    linarith only [hcomp, hhappy_ge]
  have hA_le : ∑ e ∈ Aac, x₀ e ≤ 1 + ε_η :=
    (sum_le_sum_of_subset_of_nonneg inter_subset_left fun e _ _ => hx₀.2.2.1 e).trans
      (polyA_weight_le H hx₀ hS)
  have hB_le : ∑ e ∈ Bac, x₀ e ≤ 1 + ε_η :=
    (sum_le_sum_of_subset_of_nonneg inter_subset_left fun e _ _ => hx₀.2.2.1 e).trans
      (polyB_weight_le H hx₀ hS)
  have hM_le : max (∑ e ∈ Aac, x₀ e) (∑ e ∈ Bac, x₀ e) + ∑ e ∈ Cac, x₀ e ≤ 1 + 2 * ε_η := by
    have hmax_le := max_le hA_le hB_le
    linarith only [hmax_le, hCac_le]
  have hM_nn : 0 ≤ max (∑ e ∈ Aac, x₀ e) (∑ e ∈ Bac, x₀ e) + ∑ e ∈ Cac, x₀ e :=
    add_nonneg (le_max_of_le_left (sum_nonneg fun e _ => hx₀.2.2.1 e))
      (sum_nonneg fun e _ => hx₀.2.2.1 e)
  have hmain := expect_increaseBotAcross_le_of_polyParent_all H hx₀ hmax hε hβ
    (setup := paymentSetup H μ) rfl hS hne hP
  have hcoeff_nn : 0 ≤ (1 + ε_η) * β * pConst :=
    mul_nonneg (mul_nonneg (by linarith only [hε_nn]) hβ) pConst_pos.le
  have hprod_le :
      (max (∑ e ∈ Aac, x₀ e) (∑ e ∈ Bac, x₀ e) + ∑ e ∈ Cac, x₀ e) *
        prob μE (fun T => ¬ H.IsHappy S T) ≤
      (1 + 2 * ε_η) * (1 - 152 / 1000) :=
    mul_le_mul hM_le hnotHappy_le (prob_nonneg hprobE _) (by linarith only [hε_nn])
  have hnum : (1 + ε_η) * ((1 + 2 * ε_η) * (1 - 152 / 1000 : ℝ)) ≤ 85 / 100 := by
    unfold epsM at hε
    nlinarith only [hε, hε_nn]
  have hstep1 :
      (1 + ε_η) * β * pConst * (max (∑ e ∈ Aac, x₀ e) (∑ e ∈ Bac, x₀ e) + ∑ e ∈ Cac, x₀ e) *
        prob μE (fun T => ¬ H.IsHappy S T) ≤
      (1 + ε_η) * β * pConst * ((1 + 2 * ε_η) * (1 - 152 / 1000)) := by
    have heq :
        (1 + ε_η) * β * pConst * (max (∑ e ∈ Aac, x₀ e) (∑ e ∈ Bac, x₀ e) + ∑ e ∈ Cac, x₀ e) *
          prob μE (fun T => ¬ H.IsHappy S T) =
        ((1 + ε_η) * β * pConst) *
          ((max (∑ e ∈ Aac, x₀ e) (∑ e ∈ Bac, x₀ e) + ∑ e ∈ Cac, x₀ e) *
            prob μE (fun T => ¬ H.IsHappy S T)) := by ring
    rw [heq]
    exact mul_le_mul_of_nonneg_left hprod_le hcoeff_nn
  have hstep2 :
      (1 + ε_η) * β * pConst * ((1 + 2 * ε_η) * (1 - 152 / 1000)) ≤
      (85 / 100 : ℝ) * β * pConst := by
    have hβp_nn : 0 ≤ β * pConst := mul_nonneg hβ pConst_pos.le
    have h := mul_le_mul_of_nonneg_right hnum hβp_nn
    linarith only [h]
  exact hmain.trans (hstep1.trans hstep2)

end Lemma711

end MetricTSP

end -- public section
