module

public import MetricTSP.MaxFlow.Corollary59
import MetricTSP.Cited.Proofs.Hoeffding
import MetricTSP.Prelim.BernoulliSums
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Corollaries 5.10 and 5.11 (`lem:bottompaymentprob`, `lem:bottompayment-polyprob`)

This file formalizes Corollaries 5.10 and 5.11 (`maxflow.tex:191–219`) of Karlin, Klein, and
Oveis Gharan (2023):

- **Observation 4.32 (`H.observation_4_32`, `obs:childofSD`)**: imported from
  `MetricTSP/Hierarchy/Basic.lean` and used to prove `properDescendant_cut_disjoint_polyA_or_polyB`.
- **Corollary 5.10 (`corollary_5_10`, `lem:bottompaymentprob`)**: for any cut `u ∈ H.cuts` and
  polygon cut `S ∈ H.polygonCuts` with `H.IsDescendant u S` (`u ⊆ S`, which covers both the
  proper-descendant case `u ⊂ S` and the trivial `u = S` case where `δ(S)_T = 2` a.s. under `ℰ_S`),
  `prob (condRand μ (maxFlowEvent H μ S)) (fun T => Odd (cut H.E u ∩ T).card) ≤ 0.5678`.
  **Departure from the paper:** the printed proof (`maxflow.tex:198–200`) rounds
  `q ∈ 2 ± (ε_M + 3 ε_η)` to `q ∈ 2 ± 0.001` and writes `2(q - 1) ≥ 1.999`, whereas `q ≥ 1.999`
  gives only `2(q - 1) ≥ 1.998` and `(1 + e^{-1.998}) / 2 ≈ 0.567803 > 0.5678`. We keep the
  sharper bound `q ≥ 2 - epsM - 2 * ε_η`, giving `2(q - 1) ≥ 1.99948` and
  `(1 + e^{-2(q - 1)}) / 2 ≤ 0.56771 ≤ 0.5678`. See `corrections/paper.md`, "Corollary 5.10, the
  bound `2(q - 1) ≥ 1.999`".
- **Corollary 5.11 (`corollary_5_11`, `lem:bottompayment-polyprob`)**: for polygon cuts
  `u, S ∈ H.polygonCuts` with `H.IsDescendant u S` (`u ⊆ S`),
  `prob (condRand μ (maxFlowEvent H μ S)) (fun T => ¬ H.IsLeftHappy u T) ≤ 0.56797` and
  `prob (condRand μ (maxFlowEvent H μ S)) (fun T => ¬ H.IsRightHappy u T) ≤ 0.56797`.
  **Note on `ε_η`:** the printed proof (`maxflow.tex:212`) cites `ε_η ≤ ε_M / 300`, whereas
  Definition 5.8 already requires `330 * (2 * ε_η) < ε_M`, i.e., `660 * ε_η < epsM` (satisfied
  with huge margin by Theorem 4.33's global `ε_η ≤ 10⁻¹⁰`). All theorems here assume
  `660 * ε_η < epsM`.
-/

public section

namespace MetricTSP

open Finset

section Helpers

variable {V : Type} [Fintype V] [DecidableEq V]

/-- Numeric exponential upper bound shared by Corollaries 5.10 and 5.11:
for `x ≥ 1.99948`, `(1 / 2) * (1 + exp (-x)) ≤ 0.56771`. See `corrections/paper.md`,
"Corollary 5.10, the bound `2(q - 1) ≥ 1.999`". -/
theorem half_one_add_exp_neg_le_56771 {x : ℝ} (hx : (199948 / 100000 : ℝ) ≤ x) :
    (1 / 2 : ℝ) * (1 + Real.exp (-x)) ≤ 56771 / 100000 := by
  have hmon : Real.exp (-x) ≤ Real.exp (-(199948 / 100000 : ℝ)) :=
    Real.exp_le_exp.mpr (by linarith only [hx])
  have hsplit : Real.exp (-(199948 / 100000 : ℝ)) =
      Real.exp (52 / 100000 : ℝ) / (Real.exp 1) ^ 2 := by
    rw [sq, ← Real.exp_add, ← Real.exp_sub]
    congr 1
    norm_num
  -- `Real.exp (52 / 100000) ≤ (1 - 52 / 100000)⁻¹` via `1 - δ ≤ exp (-δ)`.
  have hexp_pos : (0 : ℝ) < Real.exp (52 / 100000 : ℝ) := Real.exp_pos _
  have hsub_le : (1 - 52 / 100000 : ℝ) ≤ (Real.exp (52 / 100000 : ℝ))⁻¹ := by
    rw [← Real.exp_neg]
    have h := Real.add_one_le_exp (-(52 / 100000 : ℝ))
    linarith only [h]
  have hexp_δ : Real.exp (52 / 100000 : ℝ) ≤ (1 - 52 / 100000 : ℝ)⁻¹ := by
    have h1 : (0 : ℝ) < 1 - 52 / 100000 := by norm_num
    rwa [le_inv_comm₀ hexp_pos h1]
  -- `(2.7182818283) ^ 2 < (Real.exp 1) ^ 2` via `Real.exp_one_gt_d9`.
  have he1 : (27182818283 / 10000000000 : ℝ) < Real.exp 1 := by
    have h := Real.exp_one_gt_d9
    linarith only [h]
  have he2 : (27182818283 / 10000000000 : ℝ) ^ 2 ≤ (Real.exp 1) ^ 2 := by
    have ha : (0 : ℝ) ≤ 27182818283 / 10000000000 := by norm_num
    nlinarith only [he1, ha]
  have hdiv : Real.exp (52 / 100000 : ℝ) / (Real.exp 1) ^ 2 ≤
      (1 - 52 / 100000 : ℝ)⁻¹ / (27182818283 / 10000000000 : ℝ) ^ 2 := by
    have h1 := div_le_div_of_nonneg_right hexp_δ (sq_nonneg (Real.exp 1))
    have h2 := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ (1 - 52 / 100000 : ℝ)⁻¹)
      (by norm_num : (0 : ℝ) < (27182818283 / 10000000000 : ℝ) ^ 2) he2
    exact le_trans h1 h2
  have hnum : (1 / 2 : ℝ) * (1 + (1 - 52 / 100000 : ℝ)⁻¹ /
      (27182818283 / 10000000000 : ℝ) ^ 2) ≤ 56771 / 100000 := by norm_num
  linarith only [hmon, hsplit, hdiv, hnum]

omit [Fintype V] in
/-- For a proper descendant `u` of a polygon cut `S`, `cut H.E u` lies in `E(S) ∪ δ(S)`. -/
theorem cut_subset_edgesIn_union_cut_of_subset {E : Finset (Sym2 V)} {u S : Finset V}
    (huS : u ⊆ S) : cut E u ⊆ edgesIn E S ∪ cut E S := by
  intro e he
  induction e using Sym2.ind with
  | _ a b =>
    rw [mem_cut] at he
    rw [mem_union, mem_edgesIn, mem_cut]
    rcases he.2 with ⟨ha, _⟩ | ⟨hb, _⟩
    · by_cases hbS : b ∈ S
      · exact Or.inl ⟨he.1, huS ha, hbS⟩
      · exact Or.inr ⟨he.1, Or.inl ⟨huS ha, hbS⟩⟩
    · by_cases haS : a ∈ S
      · exact Or.inl ⟨he.1, haS, huS hb⟩
      · exact Or.inr ⟨he.1, Or.inr ⟨huS hb, haS⟩⟩

/-- For a proper descendant `u` of a polygon cut `S`, `cut H.E u` is disjoint from `H.polyA S`
or disjoint from `H.polyB S` (directly from Observation 4.32, `Hierarchy.observation_4_32`). -/
theorem properDescendant_cut_disjoint_polyA_or_polyB
    {x₀ : Sym2 V → ℝ} {u₀ v₀ : V} {ε_η : ℝ}
    (H : Hierarchy x₀ u₀ v₀ ε_η) {u S : Finset V}
    (hS : S ∈ H.polygonCuts) (huS : H.IsProperDescendant u S) :
    Disjoint (cut H.E u) (H.polyA S) ∨ Disjoint (cut H.E u) (H.polyB S) := by
  by_cases hne : (cut H.E u ∩ cut H.E S).Nonempty
  · rcases H.observation_4_32 hS huS hne with ⟨hA, _, _⟩ | ⟨_, hB, _⟩ | ⟨_, _, hC⟩
    · right
      rw [disjoint_left]
      intro e heu heB
      have heA : e ∈ H.polyA S := hA (mem_inter.mpr ⟨heu, H.polyB_subset_cut hS heB⟩)
      exact disjoint_left.mp (H.disjoint_polyA_polyB hS) heA heB
    · left
      rw [disjoint_left]
      intro e heu heA
      have heB : e ∈ H.polyB S := hB (mem_inter.mpr ⟨heu, H.polyA_subset_cut hS heA⟩)
      exact disjoint_left.mp (H.disjoint_polyA_polyB hS) heA heB
    · left
      rw [disjoint_left]
      intro e heu heA
      have heC : e ∈ H.polyC S := hC (mem_inter.mpr ⟨heu, H.polyA_subset_cut hS heA⟩)
      exact disjoint_left.mp (H.disjoint_polyA_polyC S) heA heC
  · left
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    rw [disjoint_left]
    intro e heu heA
    have hmem : e ∈ cut H.E u ∩ cut H.E S := mem_inter.mpr ⟨heu, H.polyA_subset_cut hS heA⟩
    rw [hne] at hmem
    exact notMem_empty e hmem

/-- Bridge between `lawProb` of the cardinality distribution and `prob μ`. -/
theorem lawProb_card_inter_eq_prob {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ : Finset ι → ℝ) (F : Finset ι) (P : ℕ → Prop) :
    lawProb (fun k => prob μ (fun T => (F ∩ T).card = k)) P =
      prob μ (fun T => P (F ∩ T).card) := by
  classical
  unfold lawProb
  rw [tsum_eq_sum (s := range (F.card + 1))]
  · have hfib : prob μ (fun T => P (F ∩ T).card) =
        ∑ k ∈ range (F.card + 1),
          ∑ T ∈ univ.filter (fun T : Finset ι => (F ∩ T).card = k),
            if P (F ∩ T).card then μ T else 0 := by
      rw [prob, ← sum_fiberwise_of_maps_to
        (g := fun T : Finset ι => (F ∩ T).card)
        (t := range (F.card + 1))
        (fun T _ => mem_range.mpr (Nat.lt_succ_of_le (card_le_card inter_subset_left)))]
    rw [hfib]
    refine sum_congr rfl fun k _ => ?_
    by_cases hPk : P k
    · simp only [hPk, ↓reduceIte, prob]
      rw [sum_filter]
      refine sum_congr rfl fun T _ => ?_
      by_cases hk : (F ∩ T).card = k <;> simp [hk, hPk]
    · simp only [hPk, ↓reduceIte]
      symm
      refine sum_eq_zero fun T hT => ?_
      rw [(mem_filter.mp hT).2]
      simp [hPk]
  · intro k hk
    have hgt : F.card < k := by
      simp only [mem_range, not_lt] at hk; omega
    split_ifs
    · simp only [prob]
      refine sum_eq_zero fun T _ => ?_
      have hle : (F ∩ T).card ≤ F.card := card_le_card inter_subset_left
      have hne : (F ∩ T).card ≠ k := by omega
      simp [hne]
    · rfl

/-- Markov bound for a `BS(q)` law: `lawProb X (· ≠ 0) ≤ q`. -/
theorem lawProb_ne_zero_le_of_isBernoulliSum {X : ℕ → ℝ} {q : ℝ} (hX : IsBernoulliSum X q) :
    lawProb X (fun k => k ≠ 0) ≤ q := by
  classical
  obtain ⟨n, _, p, hp, hsum_p, rfl⟩ := hX
  rw [lawProb_bernoulliSumLaw_eq_sum, ← hsum_p, ← sum_mul_bernoulliSumLaw p]
  refine sum_le_sum fun k _ => ?_
  have hnn : 0 ≤ bernoulliSumLaw p k := bernoulliSumLaw_nonneg hp k
  by_cases hk : k = 0
  · simp [hk]
  · simp only [hk, ne_eq, not_false_eq_true, ↓reduceIte]
    have h1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hk
    nlinarith only [hnn, h1]

omit [Fintype V] in
/-- Every spanning tree `T` of `(V, E)` crosses every proper nonempty cut `u ⊂ V`. -/
theorem one_le_cut_card_of_isSpanningTree {E T : Finset (Sym2 V)} {u : Finset V} {v₀ : V}
    (hsp : IsSpanningTree E T) (hu : u.Nonempty) (hv₀ : v₀ ∉ u) :
    1 ≤ (cut E u ∩ T).card := by
  obtain ⟨a, ha⟩ := hu
  obtain ⟨w⟩ := hsp.2.1 a v₀
  suffices h : ∃ e, e ∈ cut E u ∩ T from card_pos.mpr h
  have hwalk : ∀ {x y : V} (p : (SimpleGraph.fromEdgeSet (T : Set (Sym2 V))).Walk x y),
      x ∈ u → y ∉ u → ∃ e, e ∈ cut E u ∩ T := by
    intro x y p
    induction p with
    | nil => intro hx hnx; exact absurd hx hnx
    | @cons x b y hadj p' ih =>
      intro hx hny
      by_cases hb : b ∈ u
      · exact ih hb hny
      · refine ⟨s(x, b), mem_inter.mpr ⟨?_, hadj.1⟩⟩
        rw [mem_cut]
        exact ⟨hsp.1 hadj.1, Or.inl ⟨hx, hb⟩⟩
  exact hwalk w ha hv₀

/-- Shifting a `BS` law supported on `k ≥ 1` turns `Odd` into `Even`. -/
theorem lawProb_odd_eq_shift_even {X Y : ℕ → ℝ} {q : ℝ}
    (hY : IsBernoulliSum Y q) (hshift : ∀ j, X (j + 1) = Y j) :
    lawProb X Odd = lawProb Y Even := by
  classical
  obtain ⟨n, _, p, _, _, rfl⟩ := hY
  unfold lawProb
  rw [tsum_eq_sum (s := range (n + 2)), tsum_eq_sum (s := range (n + 1)), sum_range_succ']
  · simp only [Nat.not_odd_zero, ↓reduceIte, add_zero]
    refine sum_congr rfl fun j _ => ?_
    have heqv : Odd (j + 1) ↔ Even j := Nat.odd_add_one.trans Nat.not_odd_iff_even
    by_cases h : Even j
    · simp [h, heqv.mpr h, hshift j]
    · have h' : ¬ Odd (j + 1) := fun ho => h (heqv.mp ho)
      simp [h, h']
  · intro j hj
    have hgt : n < j := by simp only [mem_range, not_lt] at hj; omega
    simp [bernoulliSumLaw_eq_zero_of_gt p hgt]
  · intro k hk
    have hgt : n + 1 < k := by simp only [mem_range, not_lt] at hk; omega
    cases k with
    | zero => omega
    | succ j =>
      rw [hshift j]
      simp [bernoulliSumLaw_eq_zero_of_gt p (by omega : n < j)]

end Helpers

section Corollaries

variable {V : Type} [Fintype V] [DecidableEq V]
variable {x₀ : Sym2 V → ℝ} {u₀ v₀ : V} {ε_η : ℝ}
variable {H : Hierarchy x₀ u₀ v₀ ε_η} {μ : Finset (Sym2 V) → ℝ}

/-- **Corollary 5.10** (`lem:bottompaymentprob`, `maxflow.tex:191–202`):
For any cut `u ∈ H.cuts` and any polygon cut `S ∈ H.polygonCuts` with `H.IsDescendant u S`
(`u ⊆ S`, covering both strict proper descendants `u ⊂ S` and `u = S`),
`prob (condRand μ (maxFlowEvent H μ S)) (fun T => Odd (cut H.E u ∩ T).card) ≤ 0.5678`.

Departure from the paper: instead of rounding `q ∈ 2 ± (ε_M + 3 ε_η)` to `2 ± 0.001`
(which yields `2(q - 1) ≥ 1.998` and `(1 + e^{-1.998})/2 > 0.5678`), we retain the sharp lower
bound `q - 1 ≥ 1 - epsM - 2 * ε_η`, giving `2(q - 1) ≥ 1.99948` and
`(1 + e^{-2(q - 1)}) / 2 ≤ 0.56771 ≤ 0.5678`. See `corrections/paper.md`, "Corollary 5.10, the
bound `2(q - 1) ≥ 1.999`". -/
theorem corollary_5_10 (hx₀ : IsHeldKarpFeasible x₀)
    (hmax : IsMaxEntropyDist H.E x₀ μ) {u S : Finset V}
    (hS : S ∈ H.polygonCuts) (huS : H.IsDescendant u S) (hε : 660 * ε_η < epsM) :
    prob (condRand μ (maxFlowEvent H μ S)) (fun T => Odd (cut H.E u ∩ T).card) ≤
      5678 / 10000 := by
  classical
  let μE := condRand μ (maxFlowEvent H μ S)
  by_cases heq : u = S
  · subst heq
    have hzero : prob μE (fun T => Odd (cut H.E u ∩ T).card) = 0 := by
      simp only [prob]
      refine sum_eq_zero fun T _ => ?_
      by_cases hT : μE T = 0
      · simp [hT]
      · have ⟨_, _, hA1, hB1, hC0⟩ := support_condRand_maxFlowEvent hx₀ hmax hS hε hT
        have hcard2 : (cut H.E u ∩ T).card = 2 := by
          rw [H.cut_eq_polyA_union_polyB_union_polyC hS,
            union_inter_distrib_right, union_inter_distrib_right,
            card_union_of_disjoint
              ((disjoint_union_left.mpr ⟨H.disjoint_polyA_polyC u, H.disjoint_polyB_polyC u⟩).mono
                (by rw [← union_inter_distrib_right]; exact inter_subset_left) inter_subset_left),
            card_union_of_disjoint
              ((H.disjoint_polyA_polyB hS).mono inter_subset_left inter_subset_left),
            hA1, hB1, hC0]
        have hnot : ¬ Odd (cut H.E u ∩ T).card := by rw [hcard2]; decide
        simp [hnot]
    rw [hzero]
    norm_num
  · have hproper : H.IsProperDescendant u S :=
      ⟨huS.1, huS.2.1, Finset.ssubset_iff_subset_ne.mpr ⟨huS.2.2, heq⟩⟩
    have hFsub : cut H.E u ⊆ edgesIn H.E S ∪ cut H.E S :=
      cut_subset_edgesIn_union_cut_of_subset huS.2.2
    have hdisjAB := properDescendant_cut_disjoint_polyA_or_polyB H hS hproper
    obtain ⟨q, hq_lo, hq_hi, hBS⟩ :=
      corollary_5_9_iii hx₀ hmax hS hε hFsub hdisjAB
    have hcut_lo : (2 : ℝ) ≤ ∑ e ∈ cut H.E u, x₀ e :=
      H.two_le_cut_of_isHeldKarpFeasible hx₀ huS.1
    have hcut_hi : ∑ e ∈ cut H.E u, x₀ e ≤ 2 + ε_η := H.nearMinCut u huS.1
    -- `δ(u)_T ≥ 1` a.s. under `μE` since `μE` is supported on spanning trees.
    have hX0 : prob μE (fun T => (cut H.E u ∩ T).card = 0) = 0 := by
      simp only [prob]
      refine sum_eq_zero fun T _ => ?_
      by_cases hT : μE T = 0
      · simp [hT]
      · have hsp := (support_condRand_maxFlowEvent hx₀ hmax hS hε hT).1
        have hge1 := one_le_cut_card_of_isSpanningTree hsp (H.nonempty u huS.1)
          (H.u₀_not_mem u huS.1)
        have hne0 : (cut H.E u ∩ T).card ≠ 0 := by omega
        simp [hne0]
    have hge1_prob : lawProb (fun k => prob μE (fun T => (cut H.E u ∩ T).card = k)) (1 ≤ ·) = 1 :=
      (isBernoulliSum_lawProb_ge_eq_one_iff hBS 1).mpr fun k hk => by
        have hk0 : k = 0 := by omega
        subst hk0; exact hX0
    obtain ⟨_, Y, hBS_Y, hshift, _⟩ := bernoulliSum_shift_of_ge hBS hge1_prob
    rw [Nat.cast_one] at hBS_Y
    have hqY_pos : 0 < q - 1 := by unfold epsM at hε hq_lo; linarith only [hq_lo, hcut_lo, hε]
    have hqY_le : q - 1 ≤ 6 / 5 := by unfold epsM at hε hq_hi; linarith only [hq_hi, hcut_hi, hε]
    have h217 := corollary_2_17 theorem_2_15 hBS_Y hqY_pos hqY_le
    have h2qY : (199948 / 100000 : ℝ) ≤ 2 * (q - 1) := by
      unfold epsM at hε hq_lo
      linarith only [hq_lo, hcut_lo, hε]
    have hnum := half_one_add_exp_neg_le_56771 h2qY
    have hprob_eq : prob μE (fun T => Odd (cut H.E u ∩ T).card) = lawProb Y Even := by
      rw [← lawProb_card_inter_eq_prob μE (cut H.E u) Odd]
      exact lawProb_odd_eq_shift_even hBS_Y hshift
    rw [hprob_eq]
    have hneg : -2 * (q - 1) = -(2 * (q - 1)) := by ring
    rw [hneg] at h217
    linarith only [h217, hnum]

/-- Shared helper for Corollary 5.11: for a proper descendant polygon cut `u ⊂ S` and either
side `F_side ∈ {H.polyA u, H.polyB u}`, the probability under `ℰ_S` that `F_side` is even or
`C_u ≠ 0` is at most `0.56797`. -/
private theorem prob_not_side_happy_of_properDescendant (hx₀ : IsHeldKarpFeasible x₀)
    (hmax : IsMaxEntropyDist H.E x₀ μ) {u S : Finset V}
    (hu : u ∈ H.polygonCuts) (hS : S ∈ H.polygonCuts) (hproper : H.IsProperDescendant u S)
    (hε : 660 * ε_η < epsM)
    {F_side : Finset (Sym2 V)} (hFsub_cut : F_side ⊆ cut H.E u)
    (hF_lo : 1 - ε_η ≤ ∑ e ∈ F_side, x₀ e) (hF_hi : ∑ e ∈ F_side, x₀ e ≤ 1 + 2 * ε_η) :
    prob (condRand μ (maxFlowEvent H μ S))
      (fun T => ¬ (Odd (F_side ∩ T).card ∧ (H.polyC u ∩ T).card = 0)) ≤
      56797 / 100000 := by
  classical
  let μE := condRand μ (maxFlowEvent H μ S)
  have hprobE : IsProbMeasure μE := isProbMeasure_condRand_maxFlowEvent hx₀ hmax hS hε
  have hcut_sub : cut H.E u ⊆ edgesIn H.E S ∪ cut H.E S :=
    cut_subset_edgesIn_union_cut_of_subset hproper.2.2.subset
  have hdisjAB := properDescendant_cut_disjoint_polyA_or_polyB H hS hproper
  -- Bound 1: `P[Even (F_side_T) | ℰ_S] ≤ 0.56771`.
  have hF_disjAB : Disjoint F_side (H.polyA S) ∨ Disjoint F_side (H.polyB S) :=
    hdisjAB.imp (fun h => h.mono_left hFsub_cut) (fun h => h.mono_left hFsub_cut)
  obtain ⟨qA, hqA_lo, hqA_hi, hBS_A⟩ :=
    corollary_5_9_iii hx₀ hmax hS hε (hFsub_cut.trans hcut_sub) hF_disjAB
  have hqA_pos : 0 < qA := by unfold epsM at hε hqA_lo; linarith only [hqA_lo, hF_lo, hε]
  have hqA_le : qA ≤ 6 / 5 := by unfold epsM at hε hqA_hi; linarith only [hqA_hi, hF_hi, hε]
  have h217 := corollary_2_17 theorem_2_15 hBS_A hqA_pos hqA_le
  have h2qA : (199948 / 100000 : ℝ) ≤ 2 * qA := by
    unfold epsM at hε hqA_lo
    linarith only [hqA_lo, hF_lo, hε]
  have hA_bound : prob μE (fun T => Even (F_side ∩ T).card) ≤ 56771 / 100000 := by
    rw [← lawProb_card_inter_eq_prob μE F_side Even]
    have hnum := half_one_add_exp_neg_le_56771 h2qA
    have hneg : -2 * qA = -(2 * qA) := by ring
    rw [hneg] at h217
    linarith only [h217, hnum]
  -- Bound 2: `P[C(u)_T ≠ 0 | ℰ_S] ≤ 0.00026`.
  have hCsub_cut : H.polyC u ⊆ cut H.E u := H.polyC_subset_cut u
  have hC_disjAB : Disjoint (H.polyC u) (H.polyA S) ∨ Disjoint (H.polyC u) (H.polyB S) :=
    hdisjAB.imp (fun h => h.mono_left hCsub_cut) (fun h => h.mono_left hCsub_cut)
  obtain ⟨qC, _, hqC_hi, hBS_C⟩ :=
    corollary_5_9_iii hx₀ hmax hS hε (hCsub_cut.trans hcut_sub) hC_disjAB
  have hC_bound : prob μE (fun T => (H.polyC u ∩ T).card ≠ 0) ≤ 26 / 100000 := by
    rw [← lawProb_card_inter_eq_prob μE (H.polyC u) (fun k => k ≠ 0)]
    have hmarkov := lawProb_ne_zero_le_of_isBernoulliSum hBS_C
    have hC_x : ∑ e ∈ H.polyC u, x₀ e ≤ ε_η := H.polyC_weight_le hu
    unfold epsM at hε hqC_hi
    linarith only [hmarkov, hqC_hi, hC_x, hε]
  -- Union bound.
  have hunion : prob μE (fun T => ¬ (Odd (F_side ∩ T).card ∧ (H.polyC u ∩ T).card = 0)) ≤
      prob μE (fun T => Even (F_side ∩ T).card) +
      prob μE (fun T => (H.polyC u ∩ T).card ≠ 0) := by
    simp only [prob, ← sum_add_distrib]
    refine sum_le_sum fun T _ => ?_
    have hnn : 0 ≤ μE T := hprobE.1 T
    by_cases hodd : Odd (F_side ∩ T).card
    · have hnot_even : ¬ Even (F_side ∩ T).card := Nat.not_even_iff_odd.mpr hodd
      by_cases hC0 : (H.polyC u ∩ T).card = 0
      · simp [hodd, hnot_even, hC0]
      · simp [hodd, hnot_even, hC0]
    · have heven : Even (F_side ∩ T).card := Nat.not_odd_iff_even.mp hodd
      by_cases hC0 : (H.polyC u ∩ T).card = 0
      · simp [hodd, heven, hC0]
      · simp only [hodd, heven, hC0, false_and, not_false_eq_true, ↓reduceIte, ne_eq]
        linarith only [hnn]
  linarith only [hunion, hA_bound, hC_bound]

/-- **Corollary 5.11** (`lem:bottompayment-polyprob`, `maxflow.tex:204–219`):
For polygon cuts `u, S ∈ H.polygonCuts` with `H.IsDescendant u S` (`u ⊆ S`, covering both strict
proper descendants `u ⊂ S` and `u = S`),
`prob (condRand μ (maxFlowEvent H μ S)) (fun T => ¬ H.IsLeftHappy u T) ≤ 0.56797` and
`prob (condRand μ (maxFlowEvent H μ S)) (fun T => ¬ H.IsRightHappy u T) ≤ 0.56797`. -/
theorem corollary_5_11 (hx₀ : IsHeldKarpFeasible x₀)
    (hmax : IsMaxEntropyDist H.E x₀ μ) {u S : Finset V}
    (hu : u ∈ H.polygonCuts) (hS : S ∈ H.polygonCuts)
    (huS : H.IsDescendant u S) (hε : 660 * ε_η < epsM) :
    prob (condRand μ (maxFlowEvent H μ S)) (fun T => ¬ H.IsLeftHappy u T) ≤ 56797 / 100000 ∧
    prob (condRand μ (maxFlowEvent H μ S)) (fun T => ¬ H.IsRightHappy u T) ≤ 56797 / 100000 := by
  classical
  let μE := condRand μ (maxFlowEvent H μ S)
  by_cases heq : u = S
  · subst heq
    constructor
    · have hzero : prob μE (fun T => ¬ H.IsLeftHappy u T) = 0 := by
        simp only [prob]
        refine sum_eq_zero fun T _ => ?_
        by_cases hT : μE T = 0
        · simp [hT]
        · have ⟨_, _, hA1, _, hC0⟩ := support_condRand_maxFlowEvent hx₀ hmax hS hε hT
          have hLH : H.IsLeftHappy u T := ⟨by rw [hA1]; exact odd_one, hC0⟩
          simp [hLH]
      rw [hzero]; norm_num
    · have hzero : prob μE (fun T => ¬ H.IsRightHappy u T) = 0 := by
        simp only [prob]
        refine sum_eq_zero fun T _ => ?_
        by_cases hT : μE T = 0
        · simp [hT]
        · have ⟨_, _, _, hB1, hC0⟩ := support_condRand_maxFlowEvent hx₀ hmax hS hε hT
          have hRH : H.IsRightHappy u T := ⟨by rw [hB1]; exact odd_one, hC0⟩
          simp [hRH]
      rw [hzero]; norm_num
  · have hproper : H.IsProperDescendant u S :=
      ⟨huS.1, huS.2.1, Finset.ssubset_iff_subset_ne.mpr ⟨huS.2.2, heq⟩⟩
    have hsum_cut : ∑ e ∈ cut H.E u, x₀ e =
        (∑ e ∈ H.polyA u, x₀ e) + (∑ e ∈ H.polyB u, x₀ e) + ∑ e ∈ H.polyC u, x₀ e := by
      rw [H.cut_eq_polyA_union_polyB_union_polyC hu,
        sum_union (disjoint_union_left.mpr ⟨H.disjoint_polyA_polyC u, H.disjoint_polyB_polyC u⟩),
        sum_union (H.disjoint_polyA_polyB hu)]
    have hA_lo : 1 - ε_η ≤ ∑ e ∈ H.polyA u, x₀ e := H.polyA_weight_ge hu
    have hB_lo : 1 - ε_η ≤ ∑ e ∈ H.polyB u, x₀ e := H.polyB_weight_ge hu
    have hC_nn : 0 ≤ ∑ e ∈ H.polyC u, x₀ e := sum_nonneg fun e _ => hx₀.2.2.1 e
    have hcut_hi : ∑ e ∈ cut H.E u, x₀ e ≤ 2 + ε_η := H.nearMinCut u huS.1
    have hA_hi : ∑ e ∈ H.polyA u, x₀ e ≤ 1 + 2 * ε_η := by
      linarith only [hsum_cut, hB_lo, hC_nn, hcut_hi]
    have hB_hi : ∑ e ∈ H.polyB u, x₀ e ≤ 1 + 2 * ε_η := by
      linarith only [hsum_cut, hA_lo, hC_nn, hcut_hi]
    exact ⟨prob_not_side_happy_of_properDescendant hx₀ hmax hu hS hproper hε
        (H.polyA_subset_cut hu) hA_lo hA_hi,
      prob_not_side_happy_of_properDescendant hx₀ hmax hu hS hproper hε
        (H.polyB_subset_cut hu) hB_lo hB_hi⟩

end Corollaries

end MetricTSP

end
