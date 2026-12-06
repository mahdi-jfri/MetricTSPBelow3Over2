module

public import MetricTSP.TwoOneOne.Defs
public import MetricTSP.GoodEdges.Defs
public import MetricTSP.Payment.Concrete
public import MetricTSP.Payment.Constants
public import MetricTSP.Payment.Theorem71

import MetricTSP.TwoOneOne.Lemma521
import MetricTSP.TwoOneOne.Lemma522
import MetricTSP.TwoOneOne.Lemma523
import MetricTSP.TwoOneOne.Lemma525
import MetricTSP.GoodEdges.Lemma515
import MetricTSP.Hierarchy.Basic
import MetricTSP.Payment.Basic
import MetricTSP.Gurvits.UpDownTruncation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Theorem 5.28 (`thm:probabilistic`)

Formalization of **Theorem 5.28** (`thm:probabilistic`, `probabilistic.tex:442–464`):
for a degree cut `S ∈ ℋ` and a child `v ∈ 𝒜(S)` with degree partitioning `(A, B, C)` of `δ(v)`,
when `0 < ε_{1/2} ≤ 0.0002`, `12 ε_{1/1} ≤ ε_{1/2}`, `ε_η ≤ ε_{1/2}^2`, and
`p ≤ 0.005 ε_{1/2}^2`, at least one of the three cases holds:
1. `ProbCase1For`: `δ→(v)` has at least `1/2 - ε_{1/2}` weight of bad edges.
2. `ProbCase2For`: `δ→(v)` has at least `1/2 - ε_{1/2} - ε_η` weight of 2-1-1 good edges with respect to `v`.
3. `ProbCase3For`: there are two distinct top half edge bundles `(v, v₁), (v, v₂)` in `δ→(v)`
   with `x((v, v₁) ∩ B) ≤ ε_{1/2}`, `x((v, v₂) ∩ A) ≤ ε_{1/2}`, and `(v₁, v, v₂)` 2-2-2 good.

Also provides:
* `theorem_5_28_concrete`: the `MetricTSP/Payment/Concrete.lean` form (`IsProbCase1 H μ u ∨
  IsProbCase2 H μ u ∨ IsProbCase3 H μ u`) for any child `u` of a degree cut with
  `HasDegreePartition H u`.
* `theorem_5_28_payment`: the Lemma 7.8 / Lemma 7.7 form for polygon cuts
  `S ∈ H.polygonCuts` with `S ≠ H.root` and `H.IsDegreeCut (H.parent S)`.
* `theorem_5_28_paymentStatement`: matches `Theorem_5_28_PaymentStatement` in
  `MetricTSP/Payment/Theorem71.lean` (for `theorem_7_1_of`).

The theorem `theorem_5_28` takes Lemma 5.24 (`lem:eABpositive211`) and Lemma 5.27 (`lem:222`) as
explicit hypotheses `hlem524` and `hlem527`.

Departure from the paper:
1. The printed statement writes `p ≥ 0.005 ε_{1/2}^2`, reversing the required inequality and
   falsifying the theorem for large `p`. Because Lemmas 5.21–5.24 and 5.27 give lower bounds
   `≥ 0.005 ε_{1/2}^2` (and `≥ 0.01`), establishing 2-1-1 and 2-2-2 goodness (`≥ p`) requires
   `p ≤ 0.005 ε_{1/2}^2` (satisfied with equality in Section 7 where
   `p = pConst = 0.005 * epsHalf ^ 2`).
2. The printed statement says `v, S ∈ ℋ` with `p(v) = S` without requiring `S` to be a degree cut,
   which fails on 2-child triangle polygon cuts. We require `S` to be a degree cut so that `δ→(v)`
   consists of top edge bundles.
See `corrections/paper.md`, "Theorem 5.28, the hypotheses on `p` and on `S`".
-/

public section

namespace MetricTSP

open Finset TwoOneOne

private lemma prob211Happy_swap_AB {V : Type} [Fintype V] [DecidableEq V]
    {x₀ : Sym2 V → ℝ} {u₀ v₀ : V} {ε_η : ℝ}
    (H : Hierarchy x₀ u₀ v₀ ε_η) (μ : Finset (Sym2 V) → ℝ)
    (A B C : Finset (Sym2 V)) (u v : Finset V) :
    prob211Happy H μ B A C u v = prob211Happy H μ A B C u v := by
  unfold prob211Happy Is211Happy
  exact prob_congr fun T _ => by tauto

private lemma one_sub_epsEta_le_cutAcross {V : Type} [Fintype V] [DecidableEq V]
    {x₀ : Sym2 V → ℝ} {u₀ v₀ : V} {ε_η : ℝ}
    (H : Hierarchy x₀ u₀ v₀ ε_η) (hx₀ : IsHeldKarpFeasible x₀)
    {S v : Finset V} (hS : S ∈ H.cuts) (hv : v ∈ H.children S) :
    1 - ε_η ≤ ∑ e ∈ H.cutAcross v, x₀ e := by
  have ⟨hv_cut, hv_ne, hpar⟩ := (H.mem_children_iff hS).mp hv
  have hcut_ge : 2 ≤ ∑ e ∈ cut H.E v, x₀ e := H.two_le_cut_of_isHeldKarpFeasible hx₀ hv_cut
  have hup_le : ∑ e ∈ H.cutUp v, x₀ e ≤ 1 + ε_η :=
    cut_inter_cut_weight_le H hx₀ hv_cut (hpar.symm ▸ hS) (H.ssubset_parent hv_cut hv_ne)
  have hsplit : ∑ e ∈ cut H.E v, x₀ e =
      (∑ e ∈ H.cutUp v, x₀ e) + ∑ e ∈ H.cutAcross v, x₀ e := by
    rw [← sum_union (H.disjoint_cutUp_cutAcross v), ← H.cut_eq_cutUp_union_cutAcross v]
  linarith only [hcut_ge, hup_le, hsplit]

/-! ### Theorem 5.28 (`thm:probabilistic`) -/

open Classical in
/-- **Theorem 5.28** (`thm:probabilistic`, `probabilistic.tex:442–464`):
for a degree cut `S ∈ ℋ` and `v ∈ 𝒜(S)` with degree partitioning `(A, B, C)` of `δ(v)`,
under `0 < ε_{1/2} ≤ 0.0002`, `12 ε_{1/1} ≤ ε_{1/2}`, `ε_η ≤ ε_{1/2}^2`, and
`p ≤ 0.005 ε_{1/2}^2`, at least one of Case (i) (`ProbCase1For`), Case (ii) (`ProbCase2For`),
or Case (iii) (`ProbCase3For`) holds.

Takes Lemma 5.24 (`lem:eABpositive211`) and Lemma 5.27 (`lem:222`) as explicit hypotheses
`hlem524` and `hlem527`.

Departure from the paper: fixes the reversed inequality `p ≥ 0.005 ε_{1/2}^2` to
`p ≤ 0.005 ε_{1/2}^2` and requires `S = p(v)` to be a degree cut (excluding polygon cuts). See
`corrections/paper.md`, "Theorem 5.28, the hypotheses on `p` and on `S`". -/
theorem theorem_5_28 {V : Type} [Fintype V] [DecidableEq V]
    {x₀ : Sym2 V → ℝ} {u₀ v₀ : V} {ε_η ε₁₁ ε₁₂ p : ℝ}
    {H : Hierarchy x₀ u₀ v₀ ε_η} {μ : Finset (Sym2 V) → ℝ}
    {S v : Finset V} {A B C : Finset (Sym2 V)}
    (hx₀ : IsHeldKarpFeasible x₀) (hμ : IsMaxEntropyDist H.E x₀ μ)
    (hε₁₂_pos : 0 < ε₁₂) (hε₁₂ : ε₁₂ ≤ 2 / 10000)
    (hε₁₁_nn : 0 ≤ ε₁₁) (hε₁₁ : 12 * ε₁₁ ≤ ε₁₂)
    (hε_η_nn : 0 ≤ ε_η) (hε_η : ε_η ≤ ε₁₂ ^ 2)
    (hp : p ≤ (5 / 1000 : ℝ) * ε₁₂ ^ 2)
    (hS : H.IsDegreeCut S) (hv : v ∈ H.children S)
    (hdeg : IsDegreePartition H ε₁₁ v A B C)
    (hlem524 : ∀ w ∈ H.children S, v ≠ w →
      IsHalfEdge H ε₁₂ v w → IsGoodTopBundle H μ ε₁₂ v w →
      ε₁₂ ≤ ∑ e ∈ A ∩ H.topBundle v w, x₀ e →
      ε₁₂ ≤ ∑ e ∈ B ∩ H.topBundle v w, x₀ e →
      (2 / 100 : ℝ) * ε₁₂ ^ 2 ≤ prob211Happy H μ A B C v w)
    (hlem527 : ∀ u ∈ H.children S, ∀ w ∈ H.children S,
      v ≠ u → v ≠ w → u ≠ w →
      IsHalfEdge H ε₁₂ v u → IsHalfEdge H ε₁₂ v w →
      IsGoodTopBundle H μ ε₁₂ v u → IsGoodTopBundle H μ ε₁₂ v w →
      ∑ e ∈ B ∩ H.topBundle v u, x₀ e ≤ ε₁₂ →
      ∑ e ∈ A ∩ H.topBundle v w, x₀ e ≤ ε₁₂ →
      ¬ ((5 / 1000 : ℝ) * ε₁₂ ^ 2 ≤ prob211Happy H μ A B C v u) →
      ¬ ((5 / 1000 : ℝ) * ε₁₂ ^ 2 ≤ prob211Happy H μ A B C v w) →
      (1 / 100 : ℝ) ≤ prob222Happy H μ u v w) :
    ProbCase1For H μ ε₁₂ v ∨ ProbCase2For H μ ε₁₂ p A B C v ∨ ProbCase3For H μ ε₁₂ p A B v := by
  by_cases hcase1 : ProbCase1For H μ ε₁₂ v
  · exact Or.inl hcase1
  right
  have hx_nn : ∀ e, 0 ≤ x₀ e := fun e => hx₀.2.2.1 e
  have ⟨hv_cut, _, hpar⟩ := (H.mem_children_iff hS.1).mp hv
  have hε₁₂_2000 : ε₁₂ ≤ 1 / 2000 := by linarith only [hε₁₂]
  have hε₁₂_1000 : ε₁₂ ≤ 1 / 1000 := by linarith only [hε₁₂]
  have hdisj_all := pairwiseDisjoint_topBundle H hv
  have hacross_bi := cutAcross_eq_biUnion_topBundle H hS.1 hv
  -- Step 1: Under `¬ ProbCase1For`, every sibling top bundle `(v, w)` is (2-2) good.
  have hall_good : ∀ w ∈ (H.children S).erase v, IsGoodTopBundle H μ ε₁₂ v w := by
    intro w hw_er
    have ⟨hwv, hw⟩ := mem_erase.mp hw_er
    by_contra hbad
    have hhalf_w : IsHalfEdge H ε₁₂ v w := ((isBadTopBundle_iff H μ ε₁₂ v w).mp hbad).1
    have hsub : H.topBundle v w ⊆ H.cutAcross v \ goodEdges H μ ε₁₂ := by
      intro e he
      refine mem_sdiff.mpr ⟨?_, ?_⟩
      · rw [hacross_bi]; exact mem_biUnion.mpr ⟨w, hw_er, he⟩
      · intro hg
        exact hbad ((isGoodEdge_iff_of_mem_topBundle H μ ε₁₂ hS hv hw hwv.symm he).mp
          ((mem_goodEdges H μ ε₁₂).mp hg).2)
    have hlo : 1 / 2 - ε₁₂ ≤ ∑ e ∈ H.topBundle v w, x₀ e := by
      have h := (abs_le.mp hhalf_w).1; dsimp only [Hierarchy.bundleWeight] at h; linarith only [h]
    have hle := sum_le_sum_of_subset_of_nonneg hsub fun e _ _ => hx_nn e
    exact hcase1 (le_trans hlo hle)
  -- Step 2: Every non-2-1-1-good sibling bundle is a half edge (by Lemmas 5.21 and 5.22).
  set Bad211 : Finset (Finset V) :=
    ((H.children S).erase v).filter (fun w => ¬ Is211Good H μ p A B C v w)
  have hBad_half : ∀ w ∈ Bad211, IsHalfEdge H ε₁₂ v w := by
    intro w hwB
    have ⟨hw_er, hnot211⟩ := mem_filter.mp hwB
    have ⟨hwv, hw⟩ := mem_erase.mp hw_er
    by_contra hnot_half
    unfold IsHalfEdge at hnot_half
    rw [abs_le] at hnot_half
    push Not at hnot_half
    by_cases hlo : H.bundleWeight (H.topBundle v w) ≤ 1 / 2 - ε₁₂
    · have h521 := lemma_5_21 hx₀ hμ hε₁₂_pos hε₁₂_1000 hε₁₁_nn hε₁₁ hε_η_nn hε_η
        hv hw hwv.symm hdeg hlo
      exact hnot211 (le_trans hp h521)
    · have hhi : 1 / 2 + ε₁₂ ≤ H.bundleWeight (H.topBundle v w) := by
        have hlt := hnot_half (by linarith only [hlo]); linarith only [hlt]
      have h522 := lemma_5_22 hx₀ hμ hε₁₂_pos hε₁₂_1000 hε₁₁_nn hε₁₁ hε_η_nn hε_η
        hv hw hwv.symm hdeg hhi
      exact hnot211 (show p ≤ prob211Happy H μ A B C v w by nlinarith only [hp, h522, hε₁₂_pos])
  -- Step 3: Split on `Bad211.card ≤ 1` (Case (ii)) vs `2 ≤ Bad211.card` (Case (iii)).
  by_cases hcard : Bad211.card ≤ 1
  · -- **Case (ii)**: at most one non-2-1-1-good half edge in `δ→(v)`.
    left
    unfold ProbCase2For
    have hacross_ge : 1 - ε_η ≤ ∑ e ∈ H.cutAcross v, x₀ e :=
      one_sub_epsEta_le_cutAcross H hx₀ hS.1 hv
    have hsplit : ∑ e ∈ H.cutAcross v, x₀ e =
        (∑ e ∈ (H.cutAcross v).filter (Is211GoodEdge H μ p A B C v), x₀ e) +
        ∑ e ∈ (H.cutAcross v).filter (fun e => ¬ Is211GoodEdge H μ p A B C v e), x₀ e :=
      (sum_filter_add_sum_filter_not (H.cutAcross v) (Is211GoodEdge H μ p A B C v) x₀).symm
    have hbad_eq : (H.cutAcross v).filter (fun e => ¬ Is211GoodEdge H μ p A B C v e) =
        Bad211.biUnion (fun w => H.topBundle v w) := by
      ext e
      simp only [mem_filter, mem_biUnion]
      constructor
      · rintro ⟨he_ac, hnot⟩
        rw [hacross_bi, mem_biUnion] at he_ac
        rcases he_ac with ⟨w, hw_er, he_bun⟩
        have ⟨hwv, hw⟩ := mem_erase.mp hw_er
        have hnot_w : ¬ Is211Good H μ p A B C v w :=
          mt (is211GoodEdge_iff_of_mem_topBundle H μ p A B C hS.1 hv hw hwv.symm he_bun).mpr hnot
        exact ⟨w, mem_filter.mpr ⟨hw_er, hnot_w⟩, he_bun⟩
      · rintro ⟨w, hwB, he_bun⟩
        have ⟨hw_er, hnot_w⟩ := mem_filter.mp hwB
        have ⟨hwv, hw⟩ := mem_erase.mp hw_er
        refine ⟨hacross_bi ▸ mem_biUnion.mpr ⟨w, hw_er, he_bun⟩, ?_⟩
        exact mt (is211GoodEdge_iff_of_mem_topBundle H μ p A B C hS.1 hv hw hwv.symm he_bun).mp hnot_w
    have hbad_sum : ∑ e ∈ (H.cutAcross v).filter (fun e => ¬ Is211GoodEdge H μ p A B C v e), x₀ e ≤
        1 / 2 + ε₁₂ := by
      rw [hbad_eq, sum_biUnion fun w₁ hw₁ w₂ hw₂ hne =>
        hdisj_all (mem_filter.mp hw₁).1 (mem_filter.mp hw₂).1 hne]
      have h1 : ∑ w ∈ Bad211, ∑ e ∈ H.topBundle v w, x₀ e ≤ (Bad211.card : ℝ) * (1 / 2 + ε₁₂) := by
        rw [← nsmul_eq_mul, ← sum_const]
        refine sum_le_sum fun w hwB => ?_
        have h := (abs_le.mp (hBad_half w hwB)).2
        dsimp only [Hierarchy.bundleWeight] at h; linarith only [h]
      have hcardR : (Bad211.card : ℝ) ≤ 1 := by exact_mod_cast hcard
      nlinarith only [h1, hcardR, hε₁₂_pos]
    linarith only [hacross_ge, hsplit, hbad_sum]
  · -- **Case (iii)**: pick two distinct `u, w ∈ Bad211` and classify via Lemmas 5.23, 5.24, 5.27.
    right
    have htwo : 1 < Bad211.card := by omega
    obtain ⟨u, huB, w, hwB, huw⟩ := one_lt_card.mp htwo
    have ⟨hu_er, hu_not211⟩ := mem_filter.mp huB
    have ⟨hw_er, hw_not211⟩ := mem_filter.mp hwB
    have ⟨huv, hu_ch⟩ := mem_erase.mp hu_er
    have ⟨hwv, hw_ch⟩ := mem_erase.mp hw_er
    have hu_good := hall_good u hu_er
    have hw_good := hall_good w hw_er
    have hu_half := hBad_half u huB
    have hw_half := hBad_half w hwB
    have hu_not5 : ¬ ((5 / 1000 : ℝ) * ε₁₂ ^ 2 ≤ prob211Happy H μ A B C v u) :=
      fun h => hu_not211 (le_trans hp h)
    have hw_not5 : ¬ ((5 / 1000 : ℝ) * ε₁₂ ^ 2 ≤ prob211Happy H μ A B C v w) :=
      fun h => hw_not211 (le_trans hp h)
    -- By `hlem524`, neither `u` nor `w` can have both `x(A ∩ ·) ≥ ε₁₂` and `x(B ∩ ·) ≥ ε₁₂`.
    have hu_AB : ∑ e ∈ B ∩ H.topBundle v u, x₀ e ≤ ε₁₂ ∨
        ∑ e ∈ A ∩ H.topBundle v u, x₀ e ≤ ε₁₂ := by
      by_contra h; push Not at h
      have h524 := hlem524 u hu_ch huv.symm hu_half hu_good (le_of_lt h.2) (le_of_lt h.1)
      exact hu_not211 (show p ≤ prob211Happy H μ A B C v u by nlinarith only [hp, h524, hε₁₂_pos])
    have hw_AB : ∑ e ∈ B ∩ H.topBundle v w, x₀ e ≤ ε₁₂ ∨
        ∑ e ∈ A ∩ H.topBundle v w, x₀ e ≤ ε₁₂ := by
      by_contra h; push Not at h
      have h524 := hlem524 w hw_ch hwv.symm hw_half hw_good (le_of_lt h.2) (le_of_lt h.1)
      exact hw_not211 (show p ≤ prob211Happy H μ A B C v w by nlinarith only [hp, h524, hε₁₂_pos])
    -- Helper: both having small `A`-intersection is impossible by `lemma_5_23_of_balanced` on `(B, A, C)`.
    have hnot_both_A : ¬ (∑ e ∈ A ∩ H.topBundle v u, x₀ e ≤ ε₁₂ ∧
        ∑ e ∈ A ∩ H.topBundle v w, x₀ e ≤ ε₁₂) := by
      rintro ⟨huA, hwA⟩
      have hbal : IsBalancedCutPartition H (max ε₁₁ ε_η) v B A C :=
        (hdeg.toBalanced_max hx₀ hv_cut).symm
      have hmax_nn : 0 ≤ max ε₁₁ ε_η := le_trans hε₁₁_nn (le_max_left _ _)
      have hmax_le : 12 * max ε₁₁ ε_η ≤ ε₁₂ := by
        rcases le_total ε₁₁ ε_η with h | h
        · rw [max_eq_right h]; nlinarith only [hε₁₂_pos, hε₁₂_2000, hε_η]
        · rw [max_eq_left h]; exact hε₁₁
      have hη' : ε_η < ε₁₂ / 100 := by nlinarith only [hε₁₂_pos, hε₁₂_2000, hε_η]
      have h515_u := (lemma_5_15 hx₀ hμ hS hv hu_ch huv.symm hu_half hu_good hε₁₂_1000 hη').1
      have h515_w := (lemma_5_15 hx₀ hμ hS hv hw_ch hwv.symm hw_half hw_good hε₁₂_1000 hη').1
      have h523 := lemma_5_23_of_balanced hx₀ hμ hε₁₂_pos hε₁₂_2000 hmax_nn hmax_le hε_η_nn hε_η
        hv_cut (H.children_subset_cuts S hu_ch) (H.children_subset_cuts S hw_ch)
        (H.children_pairwiseDisjoint S hv hu_ch huv.symm)
        (H.children_pairwiseDisjoint S hv hw_ch hwv.symm)
        (H.children_pairwiseDisjoint S hu_ch hw_ch huw)
        hbal hu_half hw_half h515_u h515_w huA hwA
      rcases h523 with h1 | h2
      · rw [prob211Happy_swap_AB] at h1; exact hu_not5 h1
      · rw [prob211Happy_swap_AB] at h2; exact hw_not5 h2
    have hp_le_001 : p ≤ (1 / 100 : ℝ) := by nlinarith only [hp, hε₁₂_pos, hε₁₂]
    rcases hu_AB with huB_le | huA_le <;> rcases hw_AB with hwB_le | hwA_le
    · -- Both have small `B`-intersection: impossible by `lemma_5_23`.
      have h523 := lemma_5_23 hx₀ hμ hε₁₂_pos hε₁₂_2000 hε₁₁_nn hε₁₁ hε_η_nn hε_η
        hS hv hu_ch hw_ch huv.symm hwv.symm huw hdeg hu_half hw_half hu_good hw_good huB_le hwB_le
      rcases h523 with h1 | h2
      · exact (hu_not5 h1).elim
      · exact (hw_not5 h2).elim
    · -- `x(B ∩ (v, u)) ≤ ε₁₂` and `x(A ∩ (v, w)) ≤ ε₁₂`: apply `hlem527` to `(u, w)`.
      have h222 := hlem527 u hu_ch w hw_ch huv.symm hwv.symm huw hu_half hw_half
        hu_good hw_good huB_le hwA_le hu_not5 hw_not5
      refine ⟨u, w, hpar.symm ▸ hu_ch, huv, hpar.symm ▸ hw_ch, hwv, huw, hu_half, hw_half,
        ?_, ?_, le_trans hp_le_001 h222⟩
      · rwa [inter_comm]
      · rwa [inter_comm]
    · -- `x(A ∩ (v, u)) ≤ ε₁₂` and `x(B ∩ (v, w)) ≤ ε₁₂`: apply `hlem527` to `(w, u)`.
      have h222 := hlem527 w hw_ch u hu_ch hwv.symm huv.symm huw.symm hw_half hu_half
        hw_good hu_good hwB_le huA_le hw_not5 hu_not5
      refine ⟨w, u, hpar.symm ▸ hw_ch, hwv, hpar.symm ▸ hu_ch, huv, huw.symm, hw_half, hu_half,
        ?_, ?_, le_trans hp_le_001 h222⟩
      · rwa [inter_comm]
      · rwa [inter_comm]
    · exact (hnot_both_A ⟨huA_le, hwA_le⟩).elim

/-! ### Section 7 instantiations -/

/-- Concrete `IsProbCase1 ∨ IsProbCase2 ∨ IsProbCase3` form of **Theorem 5.28**
(`MetricTSP/Payment/Concrete.lean`) for any child `u ∈ H.children S` of a degree cut `S` that
admits a degree partitioning (`HasDegreePartition H u`), at the Section 7 constants `epsHalf`,
`epsOneOne`, `pConst` and `ε_η ≤ 1 / 10^10`. -/
theorem theorem_5_28_concrete {V : Type} [Fintype V] [DecidableEq V]
    {x₀ : Sym2 V → ℝ} {u₀ v₀ : V} {ε_η : ℝ}
    (H : Hierarchy x₀ u₀ v₀ ε_η) {μ : Finset (Sym2 V) → ℝ}
    (hx₀ : IsHeldKarpFeasible x₀) (hmax : IsMaxEntropyDist H.E x₀ μ)
    (hε : ε_η ≤ 1 / 10 ^ 10)
    {S u : Finset V} (hS : H.IsDegreeCut S) (hu : u ∈ H.children S)
    (hdp : HasDegreePartition H u)
    (hlem524 : ∀ A B C, IsDegreePartition H epsOneOne u A B C →
      ∀ w ∈ H.children S, u ≠ w →
        IsHalfEdge H epsHalf u w → IsGoodTopBundle H μ epsHalf u w →
        epsHalf ≤ ∑ e ∈ A ∩ H.topBundle u w, x₀ e →
        epsHalf ≤ ∑ e ∈ B ∩ H.topBundle u w, x₀ e →
        (2 / 100 : ℝ) * epsHalf ^ 2 ≤ prob211Happy H μ A B C u w)
    (hlem527 : ∀ A B C, IsDegreePartition H epsOneOne u A B C →
      ∀ v₁ ∈ H.children S, ∀ v₂ ∈ H.children S,
        u ≠ v₁ → u ≠ v₂ → v₁ ≠ v₂ →
        IsHalfEdge H epsHalf u v₁ → IsHalfEdge H epsHalf u v₂ →
        IsGoodTopBundle H μ epsHalf u v₁ → IsGoodTopBundle H μ epsHalf u v₂ →
        ∑ e ∈ B ∩ H.topBundle u v₁, x₀ e ≤ epsHalf →
        ∑ e ∈ A ∩ H.topBundle u v₂, x₀ e ≤ epsHalf →
        ¬ ((5 / 1000 : ℝ) * epsHalf ^ 2 ≤ prob211Happy H μ A B C u v₁) →
        ¬ ((5 / 1000 : ℝ) * epsHalf ^ 2 ≤ prob211Happy H μ A B C u v₂) →
        (1 / 100 : ℝ) ≤ prob222Happy H μ v₁ u v₂) :
    IsProbCase1 H μ u ∨ IsProbCase2 H μ u ∨ IsProbCase3 H μ u := by
  have hεη_nn : 0 ≤ ε_η := hierarchy_epsEta_nonneg H hx₀
  have hdeg := degPartition_spec hdp
  have h528 := theorem_5_28 (p := pConst) hx₀ hmax epsHalf_pos (by rw [epsHalf_eq]; norm_num)
    epsOneOne_pos.le (by rw [epsOneOne_eq, epsHalf_eq]; norm_num)
    hεη_nn (epsEta_le_epsHalf_sq hε) (by unfold pConst; rfl) hS hu hdeg
    (hlem524 _ _ _ hdeg) (hlem527 _ _ _ hdeg)
  rcases h528 with h1 | h2 | ⟨v₁, v₂, h3⟩
  · exact Or.inl h1
  · exact Or.inr (Or.inl ⟨hdp, h2⟩)
  · exact Or.inr (Or.inr ⟨v₁, v₂, hdp, h3⟩)

/-- Polygon-cut Section 7 form of **Theorem 5.28**, matching the `h528` hypothesis of `lemma_7_8`
(`MetricTSP/Payment/BottomDegree.lean`) and `lemma_7_7` (`MetricTSP/Payment/BottomIncrease.lean`). -/
theorem theorem_5_28_payment {V : Type} [Fintype V] [DecidableEq V]
    {x₀ : Sym2 V → ℝ} {u₀ v₀ : V} {ε_η : ℝ}
    (H : Hierarchy x₀ u₀ v₀ ε_η) {μ : Finset (Sym2 V) → ℝ}
    (hx₀ : IsHeldKarpFeasible x₀) (hmax : IsMaxEntropyDist H.E x₀ μ)
    (hε : ε_η ≤ 1 / 10 ^ 10)
    {S : Finset V} (hS : S ∈ H.polygonCuts) (hne : S ≠ H.root)
    (hP : H.IsDegreeCut (H.parent S))
    (hlem524 : ∀ A B C, IsDegreePartition H epsOneOne S A B C →
      ∀ w ∈ H.children (H.parent S), S ≠ w →
        IsHalfEdge H epsHalf S w → IsGoodTopBundle H μ epsHalf S w →
        epsHalf ≤ ∑ e ∈ A ∩ H.topBundle S w, x₀ e →
        epsHalf ≤ ∑ e ∈ B ∩ H.topBundle S w, x₀ e →
        (2 / 100 : ℝ) * epsHalf ^ 2 ≤ prob211Happy H μ A B C S w)
    (hlem527 : ∀ A B C, IsDegreePartition H epsOneOne S A B C →
      ∀ v₁ ∈ H.children (H.parent S), ∀ v₂ ∈ H.children (H.parent S),
        S ≠ v₁ → S ≠ v₂ → v₁ ≠ v₂ →
        IsHalfEdge H epsHalf S v₁ → IsHalfEdge H epsHalf S v₂ →
        IsGoodTopBundle H μ epsHalf S v₁ → IsGoodTopBundle H μ epsHalf S v₂ →
        ∑ e ∈ B ∩ H.topBundle S v₁, x₀ e ≤ epsHalf →
        ∑ e ∈ A ∩ H.topBundle S v₂, x₀ e ≤ epsHalf →
        ¬ ((5 / 1000 : ℝ) * epsHalf ^ 2 ≤ prob211Happy H μ A B C S v₁) →
        ¬ ((5 / 1000 : ℝ) * epsHalf ^ 2 ≤ prob211Happy H μ A B C S v₂) →
        (1 / 100 : ℝ) ≤ prob222Happy H μ v₁ S v₂) :
    IsProbCase1 H μ S ∨ IsProbCase2 H μ S ∨ IsProbCase3 H μ S := by
  have hS_ch : S ∈ H.children (H.parent S) :=
    (H.mem_children_iff hP.1).mpr ⟨H.polygonCuts_subset hS, hne, rfl⟩
  have hdp : HasDegreePartition H S := hasDegreePartition_of_isPolygonCut H hε hS
  exact theorem_5_28_concrete H hx₀ hmax hε hP hS_ch hdp hlem524 hlem527

/-- Global Section 7 instantiation matching `Theorem_5_28_PaymentStatement`
(`MetricTSP/Payment/Theorem71.lean`), given Lemma 5.24 (`lem:eABpositive211`) and
Lemma 5.27 (`lem:222`). -/
theorem theorem_5_28_paymentStatement
    (hlem524 : ∀ (V : Type) [Fintype V] [DecidableEq V] (x₀ : Sym2 V → ℝ) (u₀ v₀ : V)
      (ε_η : ℝ) (H : Hierarchy x₀ u₀ v₀ ε_η) (μ : Finset (Sym2 V) → ℝ),
      IsHeldKarpFeasible x₀ → ε_η ≤ 1 / 10 ^ 10 → IsMaxEntropyDist H.E x₀ μ →
      ∀ S' ∈ H.cuts, H.IsDegreeCut S' →
        ∀ u ∈ H.children S', ∀ w ∈ H.children S', u ≠ w →
          ∀ A B C, IsDegreePartition H epsOneOne u A B C →
            IsHalfEdge H epsHalf u w → IsGoodTopBundle H μ epsHalf u w →
            epsHalf ≤ ∑ e ∈ A ∩ H.topBundle u w, x₀ e →
            epsHalf ≤ ∑ e ∈ B ∩ H.topBundle u w, x₀ e →
            (2 / 100 : ℝ) * epsHalf ^ 2 ≤ prob211Happy H μ A B C u w)
    (hlem527 : ∀ (V : Type) [Fintype V] [DecidableEq V] (x₀ : Sym2 V → ℝ) (u₀ v₀ : V)
      (ε_η : ℝ) (H : Hierarchy x₀ u₀ v₀ ε_η) (μ : Finset (Sym2 V) → ℝ),
      IsHeldKarpFeasible x₀ → ε_η ≤ 1 / 10 ^ 10 → IsMaxEntropyDist H.E x₀ μ →
      ∀ S' ∈ H.cuts, H.IsDegreeCut S' →
        ∀ u ∈ H.children S', ∀ v₁ ∈ H.children S', ∀ v₂ ∈ H.children S',
          u ≠ v₁ → u ≠ v₂ → v₁ ≠ v₂ →
          ∀ A B C, IsDegreePartition H epsOneOne u A B C →
            IsHalfEdge H epsHalf u v₁ → IsHalfEdge H epsHalf u v₂ →
            IsGoodTopBundle H μ epsHalf u v₁ → IsGoodTopBundle H μ epsHalf u v₂ →
            ∑ e ∈ B ∩ H.topBundle u v₁, x₀ e ≤ epsHalf →
            ∑ e ∈ A ∩ H.topBundle u v₂, x₀ e ≤ epsHalf →
            ¬ ((5 / 1000 : ℝ) * epsHalf ^ 2 ≤ prob211Happy H μ A B C u v₁) →
            ¬ ((5 / 1000 : ℝ) * epsHalf ^ 2 ≤ prob211Happy H μ A B C u v₂) →
            (1 / 100 : ℝ) ≤ prob222Happy H μ v₁ u v₂) :
    Theorem_5_28_PaymentStatement := by
  intro V _ _ x₀ u₀ v₀ ε_η H μ hx₀ _ _ hε hmax S hS hne hP
  have hS_ch : S ∈ H.children (H.parent S) :=
    (H.mem_children_iff hP.1).mpr ⟨H.polygonCuts_subset hS, hne, rfl⟩
  exact theorem_5_28_payment H hx₀ hmax hε hS hne hP
    (fun A B C hdeg w hw hSw hhalf hgood hA hB =>
      hlem524 V x₀ u₀ v₀ ε_η H μ hx₀ hε hmax (H.parent S) hP.1 hP S hS_ch w hw hSw
        A B C hdeg hhalf hgood hA hB)
    (fun A B C hdeg v₁ hv₁ v₂ hv₂ hSv₁ hSv₂ hv₁₂ hh₁ hh₂ hg₁ hg₂ hB₁ hA₂ hn₁ hn₂ =>
      hlem527 V x₀ u₀ v₀ ε_η H μ hx₀ hε hmax (H.parent S) hP.1 hP S hS_ch v₁ hv₁ v₂ hv₂
        hSv₁ hSv₂ hv₁₂ A B C hdeg hh₁ hh₂ hg₁ hg₂ hB₁ hA₂ hn₁ hn₂)

end MetricTSP

end -- public section
