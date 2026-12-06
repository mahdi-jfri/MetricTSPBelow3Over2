module

public import MetricTSP.TwoOneOne.Defs
public import MetricTSP.GoodEdges.Defs
public import MetricTSP.Payment.Constants
public import MetricTSP.Payment.Theorem71

import MetricTSP.TwoOneOne.Lemma521
import MetricTSP.TwoOneOne.Lemma522
import MetricTSP.TwoOneOne.Lemma523
import MetricTSP.Hierarchy.Basic
import MetricTSP.Payment.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Lemma 5.25 (`lem:Ais211good`)

Formalization of **Lemma 5.25** (`lem:Ais211good`, `probabilistic.tex:363–374`):
for a degree cut `S ∈ ℋ` and a child `u ∈ 𝒜(S)` with degree partitioning `(A, B, C)` of `δ(u)`,
the subset `A→ := A ∩ δ→(u)` contains weight at most `1/2 + 4 ε_{1/2}` of good edges that are not
2-1-1 good with respect to `u`.

Also provides `lemma_5_25_payment` (matching the `hlem525` hypothesis of `lemma_7_2` in
`MetricTSP/Payment/TopIncrease.lean`) and `lemma_5_25_paymentStatement` (matching
`Lemma_5_25_PaymentStatement` in `MetricTSP/Payment/Theorem71.lean`) at the Section 7 constants
`epsHalf`, `epsOneOne`, `pConst`.

The theorem `lemma_5_25` takes Lemma 5.24 (`lem:eABpositive211`) as an explicit hypothesis
`hlem524`.

Departure from the paper: inherits the `ε_{1/2} ≤ 1/2000` hypothesis from Lemma 5.23 (satisfied by
`epsHalf = 1/5000` in Section 7; see `corrections/paper.md`, "Lemma 5.23, the bound on `ε_{1/2}`")
and the `p ≤ 0.005 ε_{1/2}^2` bound required by Lemmas 5.21–5.24 (satisfied with equality by
`pConst = 0.005 * epsHalf ^ 2`).
-/

public section

namespace MetricTSP.TwoOneOne

open Finset

/-! ### Decomposition of `δ→(u)` into pairwise disjoint top edge bundles -/

lemma pairwiseDisjoint_topBundle {V : Type} [Fintype V] [DecidableEq V]
    {x₀ : Sym2 V → ℝ} {u₀ v₀ : V} {ε_η : ℝ}
    (H : Hierarchy x₀ u₀ v₀ ε_η) {S u : Finset V} (hu : u ∈ H.children S) :
    ((H.children S).erase u : Set (Finset V)).PairwiseDisjoint (fun v => H.topBundle u v) := by
  intro v₁ hv₁ v₂ hv₂ hne
  have hv₁' : v₁ ∈ H.children S ∧ v₁ ≠ u := by
    simpa [mem_coe, mem_erase] using hv₁
  have hv₂' : v₂ ∈ H.children S ∧ v₂ ≠ u := by
    simpa [mem_coe, mem_erase] using hv₂
  have huv₁ : Disjoint u v₁ := H.children_pairwiseDisjoint S hu hv₁'.1 hv₁'.2.symm
  have huv₂ : Disjoint u v₂ := H.children_pairwiseDisjoint S hu hv₂'.1 hv₂'.2.symm
  have hv₁₂ : Disjoint v₁ v₂ := H.children_pairwiseDisjoint S hv₁'.1 hv₂'.1 hne
  change Disjoint (H.topBundle u v₁) (H.topBundle u v₂)
  rw [Finset.disjoint_left]
  intro e he₁ he₂
  induction e using Sym2.ind with
  | _ a b =>
    rw [Hierarchy.topBundle, mem_edgesBetween] at he₁ he₂
    rcases he₁.2 with ⟨hau, hbv₁⟩ | ⟨hbu, hav₁⟩ <;> rcases he₂.2 with ⟨hau', hbv₂⟩ | ⟨hbu', hav₂⟩
    · exact Finset.disjoint_left.mp hv₁₂ hbv₁ hbv₂
    · exact Finset.disjoint_left.mp huv₁ hbu' hbv₁
    · exact Finset.disjoint_left.mp huv₂ hbu hbv₂
    · exact Finset.disjoint_left.mp hv₁₂ hav₁ hav₂

lemma cutAcross_eq_biUnion_topBundle {V : Type} [Fintype V] [DecidableEq V]
    {x₀ : Sym2 V → ℝ} {u₀ v₀ : V} {ε_η : ℝ}
    (H : Hierarchy x₀ u₀ v₀ ε_η) {S u : Finset V} (hS : S ∈ H.cuts) (hu : u ∈ H.children S) :
    H.cutAcross u = ((H.children S).erase u).biUnion (fun v => H.topBundle u v) := by
  have ⟨hu_cut, hu_ne, hpar⟩ := (H.mem_children_iff hS).mp hu
  have hcard : 2 ≤ S.card := by
    have h1 : 1 ≤ u.card := card_pos.mpr (H.nonempty u hu_cut)
    have hlt := card_lt_card (H.child_ssubset hu)
    omega
  rw [H.cutAcross_eq_edgesBetween hu_cut hu_ne, hpar]
  ext e
  induction e using Sym2.ind with
  | _ a b =>
    simp only [mem_edgesBetween, mem_biUnion, mem_erase, Hierarchy.topBundle, mem_sdiff]
    constructor
    · rintro ⟨heE, ⟨ha, hbS, hbu⟩ | ⟨hb, haS, hau⟩⟩
      · rw [← H.biUnion_children_eq hS hcard] at hbS
        rcases mem_biUnion.mp hbS with ⟨v, hv, hbv⟩
        have hvu : v ≠ u := fun hEq => hbu (hEq ▸ hbv)
        exact ⟨v, ⟨hvu, hv⟩, heE, Or.inl ⟨ha, hbv⟩⟩
      · rw [← H.biUnion_children_eq hS hcard] at haS
        rcases mem_biUnion.mp haS with ⟨v, hv, hav⟩
        have hvu : v ≠ u := fun hEq => hau (hEq ▸ hav)
        exact ⟨v, ⟨hvu, hv⟩, heE, Or.inr ⟨hb, hav⟩⟩
    · rintro ⟨v, ⟨hvu, hv⟩, heE, ⟨ha, hbv⟩ | ⟨hb, hav⟩⟩
      · have hdisj : Disjoint u v := H.children_pairwiseDisjoint S hu hv hvu.symm
        exact ⟨heE, Or.inl ⟨ha, (H.child_ssubset hv).subset hbv,
          fun h => Finset.disjoint_left.mp hdisj h hbv⟩⟩
      · have hdisj : Disjoint u v := H.children_pairwiseDisjoint S hu hv hvu.symm
        exact ⟨heE, Or.inr ⟨hb, (H.child_ssubset hv).subset hav,
          fun h => Finset.disjoint_left.mp hdisj h hav⟩⟩

lemma topBundle_subset_cut {V : Type} [Fintype V] [DecidableEq V]
    {x₀ : Sym2 V → ℝ} {u₀ v₀ : V} {ε_η : ℝ}
    (H : Hierarchy x₀ u₀ v₀ ε_η) {S u v : Finset V}
    (hu : u ∈ H.children S) (hv : v ∈ H.children S) (huv : u ≠ v) :
    H.topBundle u v ⊆ cut H.E u := by
  have hdisj : Disjoint u v := H.children_pairwiseDisjoint S hu hv huv
  change edgesBetween H.E u v ⊆ cut H.E u
  rw [← cut_inter_cut_eq_edgesBetween_of_disjoint H.E hdisj]
  exact inter_subset_left

end MetricTSP.TwoOneOne

namespace MetricTSP

open Finset TwoOneOne

/-! ### Lemma 5.25 (`lem:Ais211good`) -/

open Classical in
/-- **Lemma 5.25** (`lem:Ais211good`, `probabilistic.tex:363–374`):
for a degree cut `S ∈ ℋ` and a child `u ∈ 𝒜(S)` with degree partitioning `(A, B, C)` of `δ(u)`,
if `0 < ε_{1/2} ≤ 1/2000`, `12 ε_{1/1} ≤ ε_{1/2}`, `ε_η ≤ ε_{1/2}^2`, and `p ≤ 0.005 ε_{1/2}^2`,
then the good edges in `A ∩ δ→(u)` that are not 2-1-1 good with respect to `u` have total LP
weight at most `1/2 + 4 ε_{1/2}`.

Takes Lemma 5.24 (`lem:eABpositive211`) as an explicit hypothesis `hlem524`. Inherits
`ε_{1/2} ≤ 1/2000` from Lemma 5.23 (see `corrections/paper.md`, "Lemma 5.23, the bound on
`ε_{1/2}`"). -/
theorem lemma_5_25 {V : Type} [Fintype V] [DecidableEq V]
    {x₀ : Sym2 V → ℝ} {u₀ v₀ : V} {ε_η ε₁₁ ε₁₂ p : ℝ}
    {H : Hierarchy x₀ u₀ v₀ ε_η} {μ : Finset (Sym2 V) → ℝ}
    {S u : Finset V} {A B C : Finset (Sym2 V)}
    (hx₀ : IsHeldKarpFeasible x₀) (hμ : IsMaxEntropyDist H.E x₀ μ)
    (hε₁₂_pos : 0 < ε₁₂) (hε₁₂ : ε₁₂ ≤ 1 / 2000)
    (hε₁₁_nn : 0 ≤ ε₁₁) (hε₁₁ : 12 * ε₁₁ ≤ ε₁₂)
    (hε_η_nn : 0 ≤ ε_η) (hε_η : ε_η ≤ ε₁₂ ^ 2)
    (hp : p ≤ (5 / 1000 : ℝ) * ε₁₂ ^ 2)
    (hS : H.IsDegreeCut S) (hu : u ∈ H.children S)
    (hdeg : IsDegreePartition H ε₁₁ u A B C)
    (hlem524 : ∀ v ∈ H.children S, u ≠ v →
      IsHalfEdge H ε₁₂ u v → IsGoodTopBundle H μ ε₁₂ u v →
      ε₁₂ ≤ ∑ e ∈ A ∩ H.topBundle u v, x₀ e →
      ε₁₂ ≤ ∑ e ∈ B ∩ H.topBundle u v, x₀ e →
      (2 / 100 : ℝ) * ε₁₂ ^ 2 ≤ prob211Happy H μ A B C u v) :
    ∑ e ∈ (A ∩ H.cutAcross u).filter (fun e =>
        IsGoodEdge H μ ε₁₂ e ∧ ¬ Is211GoodEdge H μ p A B C u e), x₀ e ≤
      1 / 2 + 4 * ε₁₂ := by
  have hx_nn : ∀ e, 0 ≤ x₀ e := fun e => hx₀.2.2.1 e
  have hu_cut : u ∈ H.cuts := H.children_subset_cuts S hu
  have hε₁₂' : ε₁₂ ≤ 1 / 1000 := by linarith only [hε₁₂]
  have hη_small : ε_η ≤ ε₁₂ / 2000 := by nlinarith only [hε₁₂_pos, hε₁₂, hε_η]
  set D : Finset (Sym2 V) := (A ∩ H.cutAcross u).filter (fun e =>
    IsGoodEdge H μ ε₁₂ e ∧ ¬ Is211GoodEdge H μ p A B C u e) with hD_def
  set K : Finset (Finset V) := ((H.children S).erase u).filter (fun v =>
    IsGoodTopBundle H μ ε₁₂ u v ∧ ¬ Is211Good H μ p A B C u v) with hK_def
  -- Step 1: Decompose `D` across the bundles `H.topBundle u v` for `v ∈ K`.
  have hdisj_all := pairwiseDisjoint_topBundle H hu
  have hD_eq : D = K.biUnion (fun v => D ∩ H.topBundle u v) := by
    ext e
    simp only [mem_biUnion, mem_inter]
    constructor
    · intro heD
      have he_across : e ∈ H.cutAcross u := (mem_inter.mp (mem_filter.mp heD).1).2
      rw [cutAcross_eq_biUnion_topBundle H hS.1 hu, mem_biUnion] at he_across
      rcases he_across with ⟨v, hv_er, he_bun⟩
      have ⟨hvu, hv⟩ := mem_erase.mp hv_er
      have ⟨hgood_e, hnot211_e⟩ := (mem_filter.mp heD).2
      have hgood_v : IsGoodTopBundle H μ ε₁₂ u v :=
        (isGoodEdge_iff_of_mem_topBundle H μ ε₁₂ hS hu hv hvu.symm he_bun).mp hgood_e
      have hnot211_v : ¬ Is211Good H μ p A B C u v :=
        mt (is211GoodEdge_iff_of_mem_topBundle H μ p A B C hS.1 hu hv hvu.symm he_bun).mpr hnot211_e
      exact ⟨v, mem_filter.mpr ⟨hv_er, hgood_v, hnot211_v⟩, heD, he_bun⟩
    · rintro ⟨_, _, heD, _⟩
      exact heD
  have hD_sum : ∑ e ∈ D, x₀ e = ∑ v ∈ K, ∑ e ∈ D ∩ H.topBundle u v, x₀ e := by
    conv_lhs => rw [hD_eq]
    refine sum_biUnion fun v₁ hv₁ v₂ hv₂ hne => ?_
    have h1 := (mem_filter.mp hv₁).1
    have h2 := (mem_filter.mp hv₂).1
    exact (hdisj_all h1 h2 hne).mono inter_subset_right inter_subset_right
  -- Step 2: Every `v ∈ K` is a half edge (by Lemmas 5.21 and 5.22).
  have hK_half : ∀ v ∈ K, IsHalfEdge H ε₁₂ u v := by
    intro v hvK
    have ⟨hv_er, _, hnot211⟩ := mem_filter.mp hvK
    have ⟨hvu, hv⟩ := mem_erase.mp hv_er
    by_contra hnot_half
    unfold IsHalfEdge at hnot_half
    rw [abs_le] at hnot_half
    push Not at hnot_half
    by_cases hlo : H.bundleWeight (H.topBundle u v) ≤ 1 / 2 - ε₁₂
    · have h521 := lemma_5_21 hx₀ hμ hε₁₂_pos hε₁₂' hε₁₁_nn hε₁₁ hε_η_nn hε_η
        hu hv hvu.symm hdeg hlo
      exact hnot211 (le_trans hp h521)
    · have hhi : 1 / 2 + ε₁₂ ≤ H.bundleWeight (H.topBundle u v) := by
        have hlt := hnot_half (by linarith only [hlo])
        linarith only [hlt]
      have h522 := lemma_5_22 hx₀ hμ hε₁₂_pos hε₁₂' hε₁₁_nn hε₁₁ hε_η_nn hε_η
        hu hv hvu.symm hdeg hhi
      exact hnot211 (show p ≤ prob211Happy H μ A B C u v by nlinarith only [hp, h522, hε₁₂_pos])
  -- Step 3: `K.card ≤ 4` because each `v ∈ K` has `x(topBundle u v) ≥ 1/2 - ε₁₂` and `x(δ(u)) ≤ 2 + ε_η`.
  have hK_card : K.card ≤ 4 := by
    have hsum_ge : (K.card : ℝ) * (1 / 2 - ε₁₂) ≤ ∑ v ∈ K, ∑ e ∈ H.topBundle u v, x₀ e := by
      rw [← nsmul_eq_mul, ← sum_const]
      refine sum_le_sum fun v hvK => ?_
      have h := (abs_le.mp (hK_half v hvK)).1
      dsimp only [Hierarchy.bundleWeight] at h
      linarith only [h]
    have hsum_le : ∑ v ∈ K, ∑ e ∈ H.topBundle u v, x₀ e ≤ 2 + ε_η := by
      have hbi : ∑ v ∈ K, ∑ e ∈ H.topBundle u v, x₀ e =
          ∑ e ∈ K.biUnion (fun v => H.topBundle u v), x₀ e := by
        symm
        exact sum_biUnion fun v₁ hv₁ v₂ hv₂ hne =>
          hdisj_all (mem_filter.mp hv₁).1 (mem_filter.mp hv₂).1 hne
      rw [hbi]
      have hsub : K.biUnion (fun v => H.topBundle u v) ⊆ cut H.E u := by
        refine biUnion_subset.mpr fun v hvK => ?_
        have ⟨hvu, hv⟩ := mem_erase.mp (mem_filter.mp hvK).1
        exact topBundle_subset_cut H hu hv hvu.symm
      exact le_trans (sum_le_sum_of_subset_of_nonneg hsub fun e _ _ => hx_nn e)
        (H.nearMinCut u hu_cut)
    by_contra hgt
    have h5 : (5 : ℝ) ≤ (K.card : ℝ) := by exact_mod_cast (show 5 ≤ K.card by omega)
    nlinarith only [h5, hsum_ge, hsum_le, hε₁₂, hη_small]
  -- Step 4: At most one `v ∈ K` has `x(D ∩ topBundle u v) ≥ ε₁₂` (by `hlem524` + Lemma 5.23).
  set K_hi := K.filter (fun v => ε₁₂ ≤ ∑ e ∈ D ∩ H.topBundle u v, x₀ e)
  set K_lo := K.filter (fun v => ¬ (ε₁₂ ≤ ∑ e ∈ D ∩ H.topBundle u v, x₀ e))
  have hK_hi_card : K_hi.card ≤ 1 := by
    refine card_le_one.mpr fun v₁ hv₁ v₂ hv₂ => ?_
    by_contra hne
    have ⟨hv₁K, hD₁⟩ := mem_filter.mp hv₁
    have ⟨hv₂K, hD₂⟩ := mem_filter.mp hv₂
    have ⟨hv₁_er, hgood₁, hnot211₁⟩ := mem_filter.mp hv₁K
    have ⟨hv₂_er, hgood₂, hnot211₂⟩ := mem_filter.mp hv₂K
    have ⟨hv₁u, hv₁_ch⟩ := mem_erase.mp hv₁_er
    have ⟨hv₂u, hv₂_ch⟩ := mem_erase.mp hv₂_er
    have hD_sub_A : D ⊆ A := fun e he => (mem_inter.mp (mem_filter.mp he).1).1
    have hA₁ : ε₁₂ ≤ ∑ e ∈ A ∩ H.topBundle u v₁, x₀ e :=
      le_trans hD₁ (sum_le_sum_of_subset_of_nonneg (inter_subset_inter_right hD_sub_A)
        fun e _ _ => hx_nn e)
    have hA₂ : ε₁₂ ≤ ∑ e ∈ A ∩ H.topBundle u v₂, x₀ e :=
      le_trans hD₂ (sum_le_sum_of_subset_of_nonneg (inter_subset_inter_right hD_sub_A)
        fun e _ _ => hx_nn e)
    have hB₁ : ∑ e ∈ B ∩ H.topBundle u v₁, x₀ e ≤ ε₁₂ := by
      by_contra hgt; push Not at hgt
      have h524 := hlem524 v₁ hv₁_ch hv₁u.symm (hK_half v₁ hv₁K) hgood₁ hA₁ (le_of_lt hgt)
      exact hnot211₁ (show p ≤ prob211Happy H μ A B C u v₁ by nlinarith only [hp, h524, hε₁₂_pos])
    have hB₂ : ∑ e ∈ B ∩ H.topBundle u v₂, x₀ e ≤ ε₁₂ := by
      by_contra hgt; push Not at hgt
      have h524 := hlem524 v₂ hv₂_ch hv₂u.symm (hK_half v₂ hv₂K) hgood₂ hA₂ (le_of_lt hgt)
      exact hnot211₂ (show p ≤ prob211Happy H μ A B C u v₂ by nlinarith only [hp, h524, hε₁₂_pos])
    have h523 := lemma_5_23 hx₀ hμ hε₁₂_pos hε₁₂ hε₁₁_nn hε₁₁ hε_η_nn hε_η
      hS hu hv₁_ch hv₂_ch hv₁u.symm hv₂u.symm hne hdeg
      (hK_half v₁ hv₁K) (hK_half v₂ hv₂K) hgood₁ hgood₂ hB₁ hB₂
    rcases h523 with h1 | h2
    · exact hnot211₁ (le_trans hp h1)
    · exact hnot211₂ (le_trans hp h2)
  -- Step 5: Split the sum over `K` into `K_hi` (`≤ 1` term, each `≤ 1/2 + ε₁₂`) and `K_lo` (each `≤ ε₁₂`).
  have hsplit : ∑ v ∈ K, ∑ e ∈ D ∩ H.topBundle u v, x₀ e =
      (∑ v ∈ K_hi, ∑ e ∈ D ∩ H.topBundle u v, x₀ e) +
      ∑ v ∈ K_lo, ∑ e ∈ D ∩ H.topBundle u v, x₀ e := by
    rw [← sum_filter_add_sum_filter_not K (fun v => ε₁₂ ≤ ∑ e ∈ D ∩ H.topBundle u v, x₀ e)]
  have hcard_sum : K_hi.card + K_lo.card = K.card := by
    rw [← card_union_of_disjoint (disjoint_filter_filter_not K K _), filter_union_filter_not_eq]
  have hsum_hi : ∑ v ∈ K_hi, ∑ e ∈ D ∩ H.topBundle u v, x₀ e ≤ (K_hi.card : ℝ) * (1 / 2 + ε₁₂) := by
    rw [← nsmul_eq_mul, ← sum_const]
    refine sum_le_sum fun v hv => ?_
    have hvK := (mem_filter.mp hv).1
    have hsub := sum_le_sum_of_subset_of_nonneg (s := D ∩ H.topBundle u v)
      (t := H.topBundle u v) inter_subset_right fun e _ _ => hx_nn e
    have hhi := (abs_le.mp (hK_half v hvK)).2
    dsimp only [Hierarchy.bundleWeight] at hhi
    linarith only [hsub, hhi]
  have hsum_lo : ∑ v ∈ K_lo, ∑ e ∈ D ∩ H.topBundle u v, x₀ e ≤ (K_lo.card : ℝ) * ε₁₂ := by
    rw [← nsmul_eq_mul, ← sum_const]
    refine sum_le_sum fun v hv => ?_
    have hlt := (mem_filter.mp hv).2
    push Not at hlt
    exact le_of_lt hlt
  rw [hD_sum, hsplit]
  have hK_hi_nat : K_hi.card = 0 ∨ K_hi.card = 1 := by omega
  rcases hK_hi_nat with h0 | h1
  · have hlo4 : (K_lo.card : ℝ) ≤ 4 := by exact_mod_cast (show K_lo.card ≤ 4 by omega)
    rw [h0] at hsum_hi; simp only [Nat.cast_zero, zero_mul] at hsum_hi
    nlinarith only [hsum_hi, hsum_lo, hlo4, hε₁₂_pos]
  · have hlo3 : (K_lo.card : ℝ) ≤ 3 := by exact_mod_cast (show K_lo.card ≤ 3 by omega)
    rw [h1] at hsum_hi; simp only [Nat.cast_one, one_mul] at hsum_hi
    nlinarith only [hsum_hi, hsum_lo, hlo3, hε₁₂_pos]

/-! ### Section 7 instantiation (`lemma_5_25_payment` and `lemma_5_25_paymentStatement`) -/

open Classical in
/-- Section 7 instantiation of **Lemma 5.25** (`lem:Ais211good`), matching the `hlem525`
hypothesis of `lemma_7_2` (`MetricTSP/Payment/TopIncrease.lean`) at constants `epsHalf`,
`epsOneOne`, `pConst`, and `ε_η ≤ 1 / 10^10`.

Takes Lemma 5.24 (`lem:eABpositive211`) at the Section 7 constants as an explicit hypothesis
`hlem524`. -/
theorem lemma_5_25_payment {V : Type} [Fintype V] [DecidableEq V]
    {x₀ : Sym2 V → ℝ} {u₀ v₀ : V} {ε_η : ℝ}
    (H : Hierarchy x₀ u₀ v₀ ε_η) {μ : Finset (Sym2 V) → ℝ}
    (hx₀ : IsHeldKarpFeasible x₀) (hmax : IsMaxEntropyDist H.E x₀ μ)
    (hε : ε_η ≤ 1 / 10 ^ 10)
    (hlem524 : ∀ S' ∈ H.cuts, H.IsDegreeCut S' →
      ∀ w ∈ H.children S', ∀ v ∈ H.children S', w ≠ v →
        ∀ A B C, IsDegreePartition H epsOneOne w A B C →
          IsHalfEdge H epsHalf w v → IsGoodTopBundle H μ epsHalf w v →
          epsHalf ≤ ∑ e ∈ A ∩ H.topBundle w v, x₀ e →
          epsHalf ≤ ∑ e ∈ B ∩ H.topBundle w v, x₀ e →
          (2 / 100 : ℝ) * epsHalf ^ 2 ≤ prob211Happy H μ A B C w v) :
    ∀ S' ∈ H.cuts, H.IsDegreeCut S' →
      ∀ w ∈ H.children S', ∀ A B C, IsDegreePartition H epsOneOne w A B C →
        ∑ e ∈ (A ∩ H.cutAcross w).filter (fun e =>
            IsGoodEdge H μ epsHalf e ∧ ¬ Is211GoodEdge H μ pConst A B C w e), x₀ e ≤
          1 / 2 + 4 * epsHalf := by
  intro S' hS' hS'deg w hw A B C hdeg
  have hεη_nn : 0 ≤ ε_η := hierarchy_epsEta_nonneg H hx₀
  exact lemma_5_25 hx₀ hmax epsHalf_pos (by rw [epsHalf_eq]; norm_num)
    epsOneOne_pos.le (by rw [epsOneOne_eq, epsHalf_eq]; norm_num)
    hεη_nn (epsEta_le_epsHalf_sq hε) (by unfold pConst; rfl)
    hS'deg hw hdeg (fun v hv hwv hhalf hgood hA hB =>
      hlem524 S' hS' hS'deg w hw v hv hwv A B C hdeg hhalf hgood hA hB)

/-- Global Section 7 instantiation matching `Lemma_5_25_PaymentStatement`
(`MetricTSP/Payment/Theorem71.lean`), given Lemma 5.24 (`lem:eABpositive211`). -/
theorem lemma_5_25_paymentStatement
    (hlem524 : ∀ (V : Type) [Fintype V] [DecidableEq V] (x₀ : Sym2 V → ℝ) (u₀ v₀ : V)
      (ε_η : ℝ) (H : Hierarchy x₀ u₀ v₀ ε_η) (μ : Finset (Sym2 V) → ℝ),
      IsHeldKarpFeasible x₀ → ε_η ≤ 1 / 10 ^ 10 → IsMaxEntropyDist H.E x₀ μ →
      ∀ S' ∈ H.cuts, H.IsDegreeCut S' →
        ∀ w ∈ H.children S', ∀ v ∈ H.children S', w ≠ v →
          ∀ A B C, IsDegreePartition H epsOneOne w A B C →
            IsHalfEdge H epsHalf w v → IsGoodTopBundle H μ epsHalf w v →
            epsHalf ≤ ∑ e ∈ A ∩ H.topBundle w v, x₀ e →
            epsHalf ≤ ∑ e ∈ B ∩ H.topBundle w v, x₀ e →
            (2 / 100 : ℝ) * epsHalf ^ 2 ≤ prob211Happy H μ A B C w v) :
    Lemma_5_25_PaymentStatement :=
  fun V _ _ x₀ u₀ v₀ ε_η H μ hx₀ _ _ hε hmax =>
    lemma_5_25_payment H hx₀ hmax hε (hlem524 V x₀ u₀ v₀ ε_η H μ hx₀ hε hmax)

end MetricTSP

end -- public section
