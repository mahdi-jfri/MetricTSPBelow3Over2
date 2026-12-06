module

public import MetricTSP.Hierarchy.Defs
public import MetricTSP.Basic.Measures
public import MetricTSP.Basic.SpanningTrees

import MetricTSP.Hierarchy.Basic
import MetricTSP.Cuts.Basic
import MetricTSP.Prelim.StronglyRayleigh
import MetricTSP.Prelim.RandomSpanningTrees
import MetricTSP.Prelim.MaxEntropyTreeIndep
import MetricTSP.Gurvits.UpDownTruncation
import MetricTSP.MaxFlow.SRBounds
import MetricTSP.Cited.Proofs.Hurwitz
import MetricTSP.Cited.Proofs.StronglyRayleigh
import MetricTSP.Cited.Proofs.MaxEntropy
import MetricTSP.Cited.Proofs.Fact211
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Strongly Rayleigh conditioning helpers for Section 5.4 and Appendix A

Reusable probability, SR-closure, marginal-shift, connectivity, and tree-independence helpers for
maximum entropy and strongly Rayleigh spanning tree distributions:

* `isSpanningTreeDist_cond`, `sr_cond_isTreeOn`, `sr_cond_card_zero_spanningTree`: conditioning on
  `IsTreeOn E S` or `(C ∩ T).card = 0` preserves `IsSpanningTreeDist` and `IsStronglyRayleigh`.
* `isSpanningTree_cut_card_ge_one`: every nonempty proper cut has at least one tree edge.
* `bundle_card_le_one_of_trees`, `isTreeOn_union_iff_bundle_eq_one`: when disjoint `u, v` are
  trees, `E(u, v)_T ≤ 1` and `u ∪ v` is a tree iff `E(u, v)_T = 1`.
* `sr_cond_two_trees`, `sr_cond_three_trees`: simultaneous tree conditioning on 2 or 3 pairwise
  disjoint cuts in a hierarchy, giving probability bounds `≥ 1 - ε_η` (resp. `≥ 1 - 3 ε_η / 2`)
  and downward marginal shifts at most `ε_η` (resp. `3 ε_η / 2`) outside the internal edges.
* `cond_card_zero_expect_bounds`, `cond_isTreeOn_union_expect_bounds`,
  `prob_downward_cond_tree_ge`: marginal shifts and negative association under `C_T = 0` and
  `u ∪ v` tree conditioning.
* `cond_isTreeOn_union_indep`: tree independence of `E(u ∪ v)` from `E \ E(u ∪ v)` under
  `cond μ (u, v trees ∧ C_T = 0 ∧ u ∪ v tree)` via `fact_2_8_maxEntropy`.
-/

public section

namespace MetricTSP.TwoOneOne

open Finset

variable {V : Type} [Fintype V] [DecidableEq V]

/-! ### Basic probability, expectation, and conditioning identities -/

theorem isSpanningTreeDist_cond {E : Finset (Sym2 V)} {μ : Finset (Sym2 V) → ℝ}
    {P : Finset (Sym2 V) → Prop}
    (htree : IsSpanningTreeDist E μ) (hpos : 0 < prob μ P) :
    IsSpanningTreeDist E (cond μ P) := by
  refine ⟨cond_isProbMeasure htree.1 hpos, fun T hT => ?_⟩
  have hμT : μ T ≠ 0 := by
    intro h0; apply hT; simp [cond, h0]
  exact htree.2 T hμT

theorem prob_and_eq_mul_cond {ι : Type*} [Fintype ι] [DecidableEq ι]
    {μ : Finset ι → ℝ} {P Q : Finset ι → Prop} (hpos : 0 < prob μ P) :
    prob μ (fun T => P T ∧ Q T) = prob μ P * prob (cond μ P) Q := by
  rw [prob_cond_eq_div]
  have hne : prob μ P ≠ 0 := ne_of_gt hpos
  have hcomm : prob μ (fun T => Q T ∧ P T) = prob μ (fun T => P T ∧ Q T) :=
    prob_congr fun _ _ => and_comm
  rw [hcomm, mul_div_cancel₀ _ hne]

theorem expect_card_inter_of_hasMarginals
    {μ : Finset (Sym2 V) → ℝ} {E F : Finset (Sym2 V)} {x : Sym2 V → ℝ}
    (hmarg : HasMarginals μ E x) (hFE : F ⊆ E) :
    expect μ (fun T => ((F ∩ T).card : ℝ)) = ∑ e ∈ F, x e := by
  rw [expect_card_inter]
  exact sum_congr rfl fun e he => hmarg e (hFE he)

theorem expect_card_inter_union_of_disjoint {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ : Finset ι → ℝ) {A B : Finset ι} (hdisj : Disjoint A B) :
    expect μ (fun T => (((A ∪ B) ∩ T).card : ℝ)) =
      expect μ (fun T => ((A ∩ T).card : ℝ)) + expect μ (fun T => ((B ∩ T).card : ℝ)) := by
  rw [expect_card_inter, expect_card_inter, expect_card_inter, sum_union hdisj]

theorem expect_card_inter_sdiff_of_subset {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ : Finset ι → ℝ) {A B : Finset ι} (hBA : B ⊆ A) :
    expect μ (fun T => (((A \ B) ∩ T).card : ℝ)) =
      expect μ (fun T => ((A ∩ T).card : ℝ)) - expect μ (fun T => ((B ∩ T).card : ℝ)) := by
  have h := expect_card_inter_union_of_disjoint μ (A := A \ B) (B := B) disjoint_sdiff_self_left
  rw [sdiff_union_of_subset hBA] at h
  linarith

theorem expect_card_inter_le_of_subset {ι : Type*} [Fintype ι] [DecidableEq ι]
    {μ : Finset ι → ℝ} (hprob : IsProbMeasure μ) {A B : Finset ι} (hAB : A ⊆ B) :
    expect μ (fun T => ((A ∩ T).card : ℝ)) ≤ expect μ (fun T => ((B ∩ T).card : ℝ)) := by
  simp only [expect]
  refine sum_le_sum fun T _ => ?_
  have hle : ((A ∩ T).card : ℝ) ≤ ((B ∩ T).card : ℝ) :=
    Nat.cast_le.mpr (card_le_card (inter_subset_inter_right hAB))
  exact mul_le_mul_of_nonneg_left hle (hprob.1 T)

theorem prob_card_le_sub_prob_not {ι : Type*} [Fintype ι] [DecidableEq ι]
    {μ : Finset ι → ℝ} (hprob : IsProbMeasure μ) (P Q : Finset ι → Prop) :
    prob μ P - prob μ (fun T => ¬ Q T) ≤ prob μ (fun T => P T ∧ Q T) := by
  have h1 : prob μ P = prob μ (fun T => P T ∧ Q T) + prob μ (fun T => P T ∧ ¬ Q T) := by
    rw [← prob_or_of_disjoint (fun T ⟨h1, h2⟩ => h2.2 h1.2)]
    exact prob_congr fun T _ => by tauto
  have h2 : prob μ (fun T => P T ∧ ¬ Q T) ≤ prob μ (fun T => ¬ Q T) :=
    prob_mono hprob fun _ h => h.2
  linarith

/-! ### Connectivity and union-tree characterization for spanning trees -/

/-- Every spanning tree `T` of `(V, E)` crosses every nonempty proper subset `S ⊂ V` at least once. -/
theorem isSpanningTree_cut_card_ge_one {E T : Finset (Sym2 V)} {S : Finset V}
    (hT : IsSpanningTree E T) (hne : S.Nonempty) (hcompl : Sᶜ.Nonempty) :
    1 ≤ (cut E S ∩ T).card := by
  classical
  obtain ⟨u, hu⟩ := hne
  obtain ⟨v, hv⟩ := hcompl
  have hv' : v ∉ S := mem_compl.mp hv
  obtain ⟨w⟩ := hT.2.1 u v
  suffices h : ∃ e ∈ cut E S, e ∈ T by
    obtain ⟨e, he1, he2⟩ := h
    exact card_pos.mpr ⟨e, mem_inter.mpr ⟨he1, he2⟩⟩
  induction w with
  | nil => exact absurd hu hv'
  | @cons a b c hadj w' ih =>
    by_cases hb : b ∈ S
    · exact ih hb hv hv'
    · refine ⟨s(a, b), mem_cut.mpr ⟨hT.1 hadj.1, Or.inl ⟨hu, hb⟩⟩, hadj.1⟩

omit [Fintype V] in
/-- For disjoint vertex sets `u, v`, `E(u ∪ v) = E(u) ⊔ E(v) ⊔ E(u, v)`. -/
theorem edgesIn_union_of_disjoint (E : Finset (Sym2 V)) {u v : Finset V} (_huv : Disjoint u v) :
    edgesIn E (u ∪ v) = edgesIn E u ∪ edgesIn E v ∪ edgesBetween E u v := by
  ext e
  induction e using Sym2.ind with
  | _ a b =>
    simp only [mem_edgesIn, mem_union, mem_edgesBetween]
    constructor
    · rintro ⟨heE, ha | ha, hb | hb⟩
      · exact Or.inl (Or.inl ⟨heE, ha, hb⟩)
      · exact Or.inr ⟨heE, Or.inl ⟨ha, hb⟩⟩
      · exact Or.inr ⟨heE, Or.inr ⟨hb, ha⟩⟩
      · exact Or.inl (Or.inr ⟨heE, ha, hb⟩)
    · rintro ((⟨heE, ha, hb⟩ | ⟨heE, ha, hb⟩) | ⟨heE, ⟨ha, hb⟩ | ⟨hb, ha⟩⟩)
      · exact ⟨heE, Or.inl ha, Or.inl hb⟩
      · exact ⟨heE, Or.inr ha, Or.inr hb⟩
      · exact ⟨heE, Or.inl ha, Or.inr hb⟩
      · exact ⟨heE, Or.inr ha, Or.inl hb⟩

omit [Fintype V] in
theorem disjoint_edgesIn_of_disjoint (E : Finset (Sym2 V)) {u v : Finset V} (huv : Disjoint u v) :
    Disjoint (edgesIn E u) (edgesIn E v) := by
  rw [Finset.disjoint_left]
  intro e he1 he2
  induction e using Sym2.ind with
  | _ a b =>
    exact Finset.disjoint_left.mp huv (mem_edgesIn.mp he1).2.1 (mem_edgesIn.mp he2).2.1

omit [Fintype V] in
theorem disjoint_edgesIn_edgesBetween_left (E : Finset (Sym2 V)) {u v : Finset V}
    (huv : Disjoint u v) : Disjoint (edgesIn E u) (edgesBetween E u v) := by
  rw [Finset.disjoint_left]
  intro e he1 he2
  induction e using Sym2.ind with
  | _ a b =>
    rcases mem_edgesIn.mp he1 with ⟨_, ha, hb⟩
    rcases mem_edgesBetween.mp he2 with ⟨_, ⟨_, hbv⟩ | ⟨_, hav⟩⟩
    · exact Finset.disjoint_left.mp huv hb hbv
    · exact Finset.disjoint_left.mp huv ha hav

omit [Fintype V] in
theorem disjoint_edgesIn_edgesBetween_right (E : Finset (Sym2 V)) {u v : Finset V}
    (huv : Disjoint u v) : Disjoint (edgesIn E v) (edgesBetween E u v) := by
  rw [edgesBetween_comm]
  exact disjoint_edgesIn_edgesBetween_left E huv.symm

/-- When disjoint nonempty sets `u, v` are trees in a spanning tree `T`, there is at most one edge
in `T` between `u` and `v`, and `u ∪ v` is a tree in `T` iff there is exactly one such edge. -/
theorem bundle_card_le_one_and_isTreeOn_union_iff {E T : Finset (Sym2 V)} {u v : Finset V}
    (hE : ∀ e ∈ E, ¬ e.IsDiag) (hT : IsSpanningTree E T)
    (hu : u.Nonempty) (hv : v.Nonempty) (huv : Disjoint u v)
    (hTu : IsTreeOn E u T) (hTv : IsTreeOn E v T) :
    (edgesBetween E u v ∩ T).card ≤ 1 ∧
      (IsTreeOn E (u ∪ v) T ↔ (edgesBetween E u v ∩ T).card = 1) := by
  have hdisj1 : Disjoint (edgesIn E u) (edgesIn E v) := disjoint_edgesIn_of_disjoint E huv
  have hdisj2 : Disjoint (edgesIn E u ∪ edgesIn E v) (edgesBetween E u v) :=
    Finset.disjoint_union_left.mpr
      ⟨disjoint_edgesIn_edgesBetween_left E huv, disjoint_edgesIn_edgesBetween_right E huv⟩
  have hcard_eq : (edgesIn E (u ∪ v) ∩ T).card =
      (edgesIn E u ∩ T).card + (edgesIn E v ∩ T).card + (edgesBetween E u v ∩ T).card := by
    rw [edgesIn_union_of_disjoint E huv, union_inter_distrib_right,
      card_union_of_disjoint (hdisj2.mono inter_subset_left inter_subset_left),
      union_inter_distrib_right,
      card_union_of_disjoint (hdisj1.mono inter_subset_left inter_subset_left)]
  have hle_uv : (edgesIn E (u ∪ v) ∩ T).card ≤ (u ∪ v).card - 1 :=
    isSpanningTree_edgesIn_card_le hE hT (hu.mono subset_union_left)
  have hu1 : 1 ≤ u.card := card_pos.mpr hu
  have hv1 : 1 ≤ v.card := card_pos.mpr hv
  have hcard_uv : (u ∪ v).card = u.card + v.card := card_union_of_disjoint huv
  unfold IsTreeOn at hTu hTv ⊢
  omega

/-! ### SR closure under `IsTreeOn` and `C_T = 0` -/

/-- Conditioning an SR spanning tree distribution on `IsTreeOn E S` preserves `IsStronglyRayleigh`
and `IsSpanningTreeDist` (via `srClosedMaxCard`). -/
theorem sr_cond_isTreeOn {E : Finset (Sym2 V)} {μ : Finset (Sym2 V) → ℝ} {S : Finset V}
    (hE : ∀ e ∈ E, ¬ e.IsDiag) (htree : IsSpanningTreeDist E μ) (hSR : IsStronglyRayleigh μ)
    (hS : S.Nonempty) (hpos : 0 < prob μ (IsTreeOn E S)) :
    IsSpanningTreeDist E (cond μ (IsTreeOn E S)) ∧
      IsStronglyRayleigh (cond μ (IsTreeOn E S)) := by
  refine ⟨isSpanningTreeDist_cond htree hpos, ?_⟩
  have hle : ∀ T, μ T ≠ 0 → (T ∩ edgesIn E S).card ≤ S.card - 1 := fun T hT => by
    rw [inter_comm]
    exact isSpanningTree_edgesIn_card_le hE (htree.2 T hT) hS
  have hiff : ∀ T, μ T ≠ 0 → (IsTreeOn E S T ↔ (T ∩ edgesIn E S).card = S.card - 1) := fun T _ => by
    simp only [IsTreeOn, inter_comm]
  have hpos' : 0 < prob μ (fun T => (T ∩ edgesIn E S).card = S.card - 1) := by
    rwa [prob_congr fun T hT => (hiff T hT).symm]
  have hSR' := srClosedMaxCard (Sym2 V) μ (edgesIn E S) (S.card - 1) htree.1 hSR hle hpos'
  rwa [cond_congr_support hiff]

/-- Conditioning an SR spanning tree distribution on `(C ∩ T).card = 0` preserves
`IsSpanningTreeDist` and `IsStronglyRayleigh`. -/
theorem sr_cond_card_zero_spanningTree {E : Finset (Sym2 V)} {μ : Finset (Sym2 V) → ℝ}
    (htree : IsSpanningTreeDist E μ) (hSR : IsStronglyRayleigh μ) (C : Finset (Sym2 V))
    (hpos : 0 < prob μ (fun T => (C ∩ T).card = 0)) :
    IsSpanningTreeDist E (cond μ fun T => (C ∩ T).card = 0) ∧
      IsStronglyRayleigh (cond μ fun T => (C ∩ T).card = 0) :=
  ⟨isSpanningTreeDist_cond htree hpos, sr_cond_card_zero srClosedCondOut htree.1 hSR C hpos⟩

/-! ### Simultaneous conditioning on 2 or 3 disjoint hierarchy cuts being trees -/

/-- For any `S ∈ H.cuts` and Held–Karp feasible `x₀` with `HasMarginals μ H.E x₀`,
`(|S| - 1) - E_μ[E(S)_T] ≤ ε_η / 2`. -/
theorem edgesIn_deficit_le {x₀ : Sym2 V → ℝ} {u₀ v₀ : V} {ε_η : ℝ}
    (H : Hierarchy x₀ u₀ v₀ ε_η) (hx₀ : IsHeldKarpFeasible x₀)
    {μ : Finset (Sym2 V) → ℝ} (htree : IsSpanningTreeDist H.E μ)
    (hmarg : HasMarginals μ H.E x₀) {S : Finset V} (hS : S ∈ H.cuts) :
    ((S.card : ℝ) - 1) - expect μ (fun T => ((edgesIn H.E S ∩ T).card : ℝ)) ≤ ε_η / 2 := by
  let G := weightedGraphOfHeldKarp x₀ u₀ v₀ hx₀
  have hdeg : ∀ v ∈ S, ∑ e ∈ cut H.E {v}, x₀ e = 2 := by
    intro v hv
    have hvu0 : v ≠ u₀ := fun h => H.u₀_not_mem S hS (h ▸ hv)
    have hvv0 : v ≠ v₀ := fun h => H.v₀_not_mem S hS (h ▸ hv)
    have hsub : cut H.E {v} ⊆ cut (completeEdges V) {v} := by
      intro e he
      induction e using Sym2.ind with | _ a b =>
        rw [mem_cut] at he ⊢
        exact ⟨(mem_filter.mp (mem_sdiff.mp he.1).1).1, he.2⟩
    have heq : ∑ e ∈ cut H.E {v}, x₀ e = ∑ e ∈ cut (completeEdges V) {v}, x₀ e := by
      rw [← sum_subset hsub]
      intro e he hnot
      induction e using Sym2.ind with | _ a b =>
        rw [mem_cut] at he hnot
        have hne_e0 : s(a, b) ≠ s(u₀, v₀) := by
          intro h
          rw [Sym2.eq_iff] at h
          rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases he.2 with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact hvu0 (mem_singleton.mp h1).symm
          · exact hvv0 (mem_singleton.mp h1).symm
          · exact hvv0 (mem_singleton.mp h1).symm
          · exact hvu0 (mem_singleton.mp h1).symm
        by_contra h0
        exact hnot ⟨mem_sdiff.mpr ⟨mem_filter.mpr ⟨he.1, h0⟩, by simp [hne_e0]⟩, he.2⟩
    rw [heq]
    exact hx₀.1 v
  have hhand := sum_cut_singleton_eq H.E x₀ (fun e he => H.mem_E_not_isDiag he) S
  have hsum_deg : ∑ v ∈ S, ∑ e ∈ cut H.E {v}, x₀ e = 2 * (S.card : ℝ) := by
    rw [sum_congr rfl hdeg, sum_const, nsmul_eq_mul]; ring
  have hcut_le : ∑ e ∈ cut H.E S, x₀ e ≤ 2 + ε_η := H.nearMinCut S hS
  have hexp : expect μ (fun T => ((edgesIn H.E S ∩ T).card : ℝ)) = ∑ e ∈ edgesIn H.E S, x₀ e :=
    expect_card_inter_of_hasMarginals hmarg (edgesIn_subset H.E S)
  linarith

/-- Simultaneous marginal-shift bound when conditioning a homogeneous SR measure on `|F ∩ T| = M`
where `|F ∩ T| ≤ M` on the support of `μ`. -/
theorem expect_cond_maxCard_bounds {ι : Type} [Fintype ι] [DecidableEq ι]
    {μ : Finset ι → ℝ} {d M : ℕ} {F B : Finset ι}
    (hprob : IsProbMeasure μ) (hSR : IsStronglyRayleigh μ) (hhom : IsHomogeneous μ d)
    (hle : ∀ T, μ T ≠ 0 → (F ∩ T).card ≤ M)
    (hpos : 0 < prob μ (fun T => (F ∩ T).card = M))
    (hB : Disjoint B F) :
    let q := (M : ℝ) - expect μ (fun T => ((F ∩ T).card : ℝ))
    expect μ (fun T => ((B ∩ T).card : ℝ)) - q ≤
        expect (cond μ fun T => (F ∩ T).card = M) (fun T => ((B ∩ T).card : ℝ)) ∧
      expect (cond μ fun T => (F ∩ T).card = M) (fun T => ((B ∩ T).card : ℝ)) ≤
        expect μ (fun T => ((B ∩ T).card : ℝ)) := by
  classical
  intro q
  let ν := cond μ (fun T => (F ∩ T).card = M)
  have hcard : ∀ S, μ S ≠ 0 → S.card = d := isHomogeneous_support_card hprob hhom
  have hν_prob : IsProbMeasure ν := cond_isProbMeasure hprob hpos
  have hiff_ge : ∀ T, μ T ≠ 0 → ((F ∩ T).card = M ↔ M ≤ (F ∩ T).card) := fun T hT => by
    have := hle T hT; omega
  have hν_eq : ν = cond μ (fun T => M ≤ (F ∩ T).card) := cond_congr_support hiff_ge
  have hpos_ge : 0 < prob μ (fun T => M ≤ (F ∩ T).card) := by
    rwa [prob_congr fun T hT => (hiff_ge T hT).symm]
  have hdecr : ∀ e, e ∉ F → marginal ν e ≤ marginal μ e := by
    intro e heF
    rw [hν_eq]
    exact (fact_2_11 ι μ F e M hprob hSR).1 heF hpos_ge
  have hEμ_card : expect μ (fun T => (T.card : ℝ)) = d := by
    simp only [expect]
    have h1 : (∑ T : Finset ι, μ T * (T.card : ℝ)) = ∑ T : Finset ι, μ T * (d : ℝ) := by
      refine sum_congr rfl fun T _ => ?_
      by_cases hT : μ T = 0
      · simp [hT]
      · rw [hcard T hT]
    rw [h1, ← sum_mul, hprob.2, one_mul]
  have hEν_card : expect ν (fun T => (T.card : ℝ)) = d := by
    simp only [expect]
    have h1 : (∑ T : Finset ι, ν T * (T.card : ℝ)) = ∑ T : Finset ι, ν T * (d : ℝ) := by
      refine sum_congr rfl fun T _ => ?_
      by_cases hT : ν T = 0
      · simp [hT]
      · have hμT : μ T ≠ 0 := by intro h0; apply hT; simp [ν, cond, h0]
        rw [hcard T hμT]
    rw [h1, ← sum_mul, hν_prob.2, one_mul]
  have hEνF : expect ν (fun T => ((F ∩ T).card : ℝ)) = M := by
    simp only [expect, ν]
    have h1 : (∑ T : Finset ι, cond μ (fun T => (F ∩ T).card = M) T * ((F ∩ T).card : ℝ)) =
        ∑ T : Finset ι, cond μ (fun T => (F ∩ T).card = M) T * (M : ℝ) := by
      refine sum_congr rfl fun T _ => ?_
      by_cases hT : (F ∩ T).card = M
      · rw [hT]
      · simp [cond, hT]
    rw [h1, ← sum_mul, hν_prob.2, one_mul]
  rw [expect_card_inter, expect_card_inter]
  constructor
  · have hBsub : B ⊆ Fᶜ := fun e he => mem_compl.mpr (Finset.disjoint_left.mp hB he)
    have hdiff : ∑ e ∈ B, (marginal μ e - marginal ν e) ≤
        ∑ e ∈ Fᶜ, (marginal μ e - marginal ν e) :=
      sum_le_sum_of_subset_of_nonneg hBsub fun e he _ =>
        sub_nonneg.mpr (hdecr e (mem_compl.mp he))
    have htot_μ : (∑ e ∈ F, marginal μ e) + ∑ e ∈ Fᶜ, marginal μ e = d := by
      rw [sum_add_sum_compl, ← expect_card, hEμ_card]
    have htot_ν : (∑ e ∈ F, marginal ν e) + ∑ e ∈ Fᶜ, marginal ν e = d := by
      rw [sum_add_sum_compl, ← expect_card, hEν_card]
    rw [expect_card_inter] at hEνF
    have hq_def : q = (M : ℝ) - ∑ e ∈ F, marginal μ e := by
      change (M : ℝ) - expect μ (fun T => ((F ∩ T).card : ℝ)) = _
      rw [expect_card_inter]
    rw [sum_sub_distrib, sum_sub_distrib] at hdiff
    linarith
  · exact sum_le_sum fun e heB => hdecr e (Finset.disjoint_left.mp hB heB)

/-- Simultaneous conditioning of a max-entropy (or SR spanning tree) distribution on two disjoint
cuts `u, v ∈ ℋ` being trees: probability `≥ 1 - ε_η`, SR preservation, and downward marginal shift
at most `ε_η` outside `E(u) ∪ E(v)`. -/
theorem sr_cond_two_trees {x₀ : Sym2 V → ℝ} {u₀ v₀ : V} {ε_η : ℝ}
    (H : Hierarchy x₀ u₀ v₀ ε_η) (hx₀ : IsHeldKarpFeasible x₀)
    {μ : Finset (Sym2 V) → ℝ}
    (htree : IsSpanningTreeDist H.E μ) (hmarg : HasMarginals μ H.E x₀)
    (hSR : IsStronglyRayleigh μ)
    {u v : Finset V} (hu : u ∈ H.cuts) (hv : v ∈ H.cuts) (huv : Disjoint u v)
    (hη : ε_η < 1) :
    let P := fun T => IsTreeOn H.E u T ∧ IsTreeOn H.E v T
    let ν := cond μ P
    1 - ε_η ≤ prob μ P ∧
    IsSpanningTreeDist H.E ν ∧
    IsStronglyRayleigh ν ∧
    ∀ B : Finset (Sym2 V), Disjoint B (edgesIn H.E u ∪ edgesIn H.E v) →
      expect μ (fun T => ((B ∩ T).card : ℝ)) - ε_η ≤
          expect ν (fun T => ((B ∩ T).card : ℝ)) ∧
        expect ν (fun T => ((B ∩ T).card : ℝ)) ≤
          expect μ (fun T => ((B ∩ T).card : ℝ)) := by
  intro P ν
  let G := weightedGraphOfHeldKarp x₀ u₀ v₀ hx₀
  have hpu : 1 - ε_η / 2 ≤ prob μ (IsTreeOn H.E u) :=
    lemma_2_23_prob (G := G) htree hmarg (H.nonempty u hu)
      (H.u₀_not_mem u hu) (H.v₀_not_mem u hu) (H.nearMinCut u hu)
  have hpv : 1 - ε_η / 2 ≤ prob μ (IsTreeOn H.E v) :=
    lemma_2_23_prob (G := G) htree hmarg (H.nonempty v hv)
      (H.u₀_not_mem v hv) (H.v₀_not_mem v hv) (H.nearMinCut v hv)
  have hP_ge : 1 - ε_η ≤ prob μ P := by
    have hnotv : prob μ (fun T => ¬ IsTreeOn H.E v T) ≤ ε_η / 2 := by
      have := prob_add_prob_not htree.1 (IsTreeOn H.E v)
      linarith
    linarith [prob_card_le_sub_prob_not htree.1 (IsTreeOn H.E u) (IsTreeOn H.E v)]
  have hpos : 0 < prob μ P := by linarith
  -- Express `P` as max-cardinality on `F = E(u) ∪ E(v)` with `M = (u.card - 1) + (v.card - 1)`.
  let F := edgesIn H.E u ∪ edgesIn H.E v
  let M := (u.card - 1) + (v.card - 1)
  have hdisjE : Disjoint (edgesIn H.E u) (edgesIn H.E v) := disjoint_edgesIn_of_disjoint H.E huv
  have hcardF : ∀ T, (F ∩ T).card = (edgesIn H.E u ∩ T).card + (edgesIn H.E v ∩ T).card := fun T => by
    rw [union_inter_distrib_right,
      card_union_of_disjoint (hdisjE.mono inter_subset_left inter_subset_left)]
  have hleF : ∀ T, μ T ≠ 0 → (F ∩ T).card ≤ M := fun T hT => by
    rw [hcardF T]
    exact Nat.add_le_add
      (isSpanningTree_edgesIn_card_le (fun _ he => H.mem_E_not_isDiag he) (htree.2 T hT) (H.nonempty u hu))
      (isSpanningTree_edgesIn_card_le (fun _ he => H.mem_E_not_isDiag he) (htree.2 T hT) (H.nonempty v hv))
  have hiffF : ∀ T, μ T ≠ 0 → (P T ↔ (F ∩ T).card = M) := fun T hT => by
    have h1 := isSpanningTree_edgesIn_card_le (fun _ he => H.mem_E_not_isDiag he) (htree.2 T hT) (H.nonempty u hu)
    have h2 := isSpanningTree_edgesIn_card_le (fun _ he => H.mem_E_not_isDiag he) (htree.2 T hT) (H.nonempty v hv)
    simp only [P, IsTreeOn, hcardF T, M]
    omega
  have hposF : 0 < prob μ (fun T => (F ∩ T).card = M) := by
    rwa [prob_congr fun T hT => (hiffF T hT).symm]
  have hν_eq : ν = cond μ (fun T => (F ∩ T).card = M) := cond_congr_support hiffF
  have hSR_ν : IsStronglyRayleigh ν := by
    rw [hν_eq]
    have hiff' : ∀ T, μ T ≠ 0 → ((F ∩ T).card = M ↔ (T ∩ F).card = M) := fun T _ => by rw [inter_comm]
    have hposF' : 0 < prob μ (fun T => (T ∩ F).card = M) := by rwa [prob_congr fun T hT => (hiff' T hT).symm]
    rw [cond_congr_support hiff']
    exact srClosedMaxCard (Sym2 V) μ F M htree.1 hSR (fun T hT => by rw [inter_comm]; exact hleF T hT) hposF'
  have hhom : IsHomogeneous μ (Fintype.card V - 1) :=
    isSpanningTreeDist_isHomogeneous (fun _ he => H.mem_E_not_isDiag he) htree
  have hq_le : (M : ℝ) - expect μ (fun T => ((F ∩ T).card : ℝ)) ≤ ε_η := by
    have hdu := edgesIn_deficit_le H hx₀ htree hmarg hu
    have hdv := edgesIn_deficit_le H hx₀ htree hmarg hv
    have hu1 : 1 ≤ u.card := card_pos.mpr (H.nonempty u hu)
    have hv1 : 1 ≤ v.card := card_pos.mpr (H.nonempty v hv)
    have hMcast : (M : ℝ) = ((u.card : ℝ) - 1) + ((v.card : ℝ) - 1) := by
      simp only [M, Nat.cast_add, Nat.cast_sub hu1, Nat.cast_sub hv1, Nat.cast_one]
    have hExpF : expect μ (fun T => ((F ∩ T).card : ℝ)) =
        expect μ (fun T => ((edgesIn H.E u ∩ T).card : ℝ)) +
          expect μ (fun T => ((edgesIn H.E v ∩ T).card : ℝ)) :=
      expect_card_inter_union_of_disjoint μ hdisjE
    linarith
  refine ⟨hP_ge, isSpanningTreeDist_cond htree hpos, hSR_ν, fun B hB => ?_⟩
  rw [hν_eq]
  have hb := expect_cond_maxCard_bounds htree.1 hSR hhom hleF hposF hB
  exact ⟨by linarith [hb.1], hb.2⟩

/-- Simultaneous conditioning on three pairwise disjoint cuts `u, v, w ∈ ℋ` being trees:
probability `≥ 1 - 3 ε_η / 2`, SR preservation, and downward marginal shift at most `3 ε_η / 2`
outside `E(u) ∪ E(v) ∪ E(w)`. -/
theorem sr_cond_three_trees {x₀ : Sym2 V → ℝ} {u₀ v₀ : V} {ε_η : ℝ}
    (H : Hierarchy x₀ u₀ v₀ ε_η) (hx₀ : IsHeldKarpFeasible x₀)
    {μ : Finset (Sym2 V) → ℝ}
    (htree : IsSpanningTreeDist H.E μ) (hmarg : HasMarginals μ H.E x₀)
    (hSR : IsStronglyRayleigh μ)
    {u v w : Finset V} (hu : u ∈ H.cuts) (hv : v ∈ H.cuts) (hw : w ∈ H.cuts)
    (huv : Disjoint u v) (hvw : Disjoint v w) (huw : Disjoint u w)
    (hη : 3 * ε_η < 2) :
    let P := fun T => IsTreeOn H.E u T ∧ IsTreeOn H.E v T ∧ IsTreeOn H.E w T
    let ν := cond μ P
    1 - 3 * ε_η / 2 ≤ prob μ P ∧
    IsSpanningTreeDist H.E ν ∧
    IsStronglyRayleigh ν ∧
    ∀ B : Finset (Sym2 V), Disjoint B (edgesIn H.E u ∪ edgesIn H.E v ∪ edgesIn H.E w) →
      expect μ (fun T => ((B ∩ T).card : ℝ)) - 3 * ε_η / 2 ≤
          expect ν (fun T => ((B ∩ T).card : ℝ)) ∧
        expect ν (fun T => ((B ∩ T).card : ℝ)) ≤
          expect μ (fun T => ((B ∩ T).card : ℝ)) := by
  intro P ν
  let G := weightedGraphOfHeldKarp x₀ u₀ v₀ hx₀
  have hpu : 1 - ε_η / 2 ≤ prob μ (IsTreeOn H.E u) :=
    lemma_2_23_prob (G := G) htree hmarg (H.nonempty u hu)
      (H.u₀_not_mem u hu) (H.v₀_not_mem u hu) (H.nearMinCut u hu)
  have hpv : 1 - ε_η / 2 ≤ prob μ (IsTreeOn H.E v) :=
    lemma_2_23_prob (G := G) htree hmarg (H.nonempty v hv)
      (H.u₀_not_mem v hv) (H.v₀_not_mem v hv) (H.nearMinCut v hv)
  have hpw : 1 - ε_η / 2 ≤ prob μ (IsTreeOn H.E w) :=
    lemma_2_23_prob (G := G) htree hmarg (H.nonempty w hw)
      (H.u₀_not_mem w hw) (H.v₀_not_mem w hw) (H.nearMinCut w hw)
  have hP_ge : 1 - 3 * ε_η / 2 ≤ prob μ P := by
    have hnotv : prob μ (fun T => ¬ IsTreeOn H.E v T) ≤ ε_η / 2 := by
      have := prob_add_prob_not htree.1 (IsTreeOn H.E v); linarith
    have hnotw : prob μ (fun T => ¬ IsTreeOn H.E w T) ≤ ε_η / 2 := by
      have := prob_add_prob_not htree.1 (IsTreeOn H.E w); linarith
    have huv_ge : 1 - ε_η ≤ prob μ (fun T => IsTreeOn H.E u T ∧ IsTreeOn H.E v T) := by
      linarith [prob_card_le_sub_prob_not htree.1 (IsTreeOn H.E u) (IsTreeOn H.E v)]
    have h3 := prob_card_le_sub_prob_not htree.1
      (fun T => IsTreeOn H.E u T ∧ IsTreeOn H.E v T) (IsTreeOn H.E w)
    have hcongr : prob μ (fun T => (IsTreeOn H.E u T ∧ IsTreeOn H.E v T) ∧ IsTreeOn H.E w T) =
        prob μ P := prob_congr fun _ _ => and_assoc
    linarith
  have hpos : 0 < prob μ P := by linarith
  let F := edgesIn H.E u ∪ edgesIn H.E v ∪ edgesIn H.E w
  let M := (u.card - 1) + (v.card - 1) + (w.card - 1)
  have hdisj_uv : Disjoint (edgesIn H.E u) (edgesIn H.E v) := disjoint_edgesIn_of_disjoint H.E huv
  have hdisj_uw : Disjoint (edgesIn H.E u) (edgesIn H.E w) := disjoint_edgesIn_of_disjoint H.E huw
  have hdisj_vw : Disjoint (edgesIn H.E v) (edgesIn H.E w) := disjoint_edgesIn_of_disjoint H.E hvw
  have hdisj_uvw : Disjoint (edgesIn H.E u ∪ edgesIn H.E v) (edgesIn H.E w) :=
    Finset.disjoint_union_left.mpr ⟨hdisj_uw, hdisj_vw⟩
  have hcardF : ∀ T, (F ∩ T).card =
      (edgesIn H.E u ∩ T).card + (edgesIn H.E v ∩ T).card + (edgesIn H.E w ∩ T).card := fun T => by
    rw [union_inter_distrib_right,
      card_union_of_disjoint (hdisj_uvw.mono inter_subset_left inter_subset_left),
      union_inter_distrib_right,
      card_union_of_disjoint (hdisj_uv.mono inter_subset_left inter_subset_left)]
  have hleF : ∀ T, μ T ≠ 0 → (F ∩ T).card ≤ M := fun T hT => by
    rw [hcardF T]
    have h1 := isSpanningTree_edgesIn_card_le (fun _ he => H.mem_E_not_isDiag he) (htree.2 T hT) (H.nonempty u hu)
    have h2 := isSpanningTree_edgesIn_card_le (fun _ he => H.mem_E_not_isDiag he) (htree.2 T hT) (H.nonempty v hv)
    have h3 := isSpanningTree_edgesIn_card_le (fun _ he => H.mem_E_not_isDiag he) (htree.2 T hT) (H.nonempty w hw)
    omega
  have hiffF : ∀ T, μ T ≠ 0 → (P T ↔ (F ∩ T).card = M) := fun T hT => by
    have h1 := isSpanningTree_edgesIn_card_le (fun _ he => H.mem_E_not_isDiag he) (htree.2 T hT) (H.nonempty u hu)
    have h2 := isSpanningTree_edgesIn_card_le (fun _ he => H.mem_E_not_isDiag he) (htree.2 T hT) (H.nonempty v hv)
    have h3 := isSpanningTree_edgesIn_card_le (fun _ he => H.mem_E_not_isDiag he) (htree.2 T hT) (H.nonempty w hw)
    simp only [P, IsTreeOn, hcardF T, M]
    omega
  have hposF : 0 < prob μ (fun T => (F ∩ T).card = M) := by
    rwa [prob_congr fun T hT => (hiffF T hT).symm]
  have hν_eq : ν = cond μ (fun T => (F ∩ T).card = M) := cond_congr_support hiffF
  have hSR_ν : IsStronglyRayleigh ν := by
    rw [hν_eq]
    have hiff' : ∀ T, μ T ≠ 0 → ((F ∩ T).card = M ↔ (T ∩ F).card = M) := fun T _ => by rw [inter_comm]
    have hposF' : 0 < prob μ (fun T => (T ∩ F).card = M) := by rwa [prob_congr fun T hT => (hiff' T hT).symm]
    rw [cond_congr_support hiff']
    exact srClosedMaxCard (Sym2 V) μ F M htree.1 hSR (fun T hT => by rw [inter_comm]; exact hleF T hT) hposF'
  have hhom : IsHomogeneous μ (Fintype.card V - 1) :=
    isSpanningTreeDist_isHomogeneous (fun _ he => H.mem_E_not_isDiag he) htree
  have hq_le : (M : ℝ) - expect μ (fun T => ((F ∩ T).card : ℝ)) ≤ 3 * ε_η / 2 := by
    have hdu := edgesIn_deficit_le H hx₀ htree hmarg hu
    have hdv := edgesIn_deficit_le H hx₀ htree hmarg hv
    have hdw := edgesIn_deficit_le H hx₀ htree hmarg hw
    have hu1 : 1 ≤ u.card := card_pos.mpr (H.nonempty u hu)
    have hv1 : 1 ≤ v.card := card_pos.mpr (H.nonempty v hv)
    have hw1 : 1 ≤ w.card := card_pos.mpr (H.nonempty w hw)
    have hMcast : (M : ℝ) = ((u.card : ℝ) - 1) + ((v.card : ℝ) - 1) + ((w.card : ℝ) - 1) := by
      simp only [M, Nat.cast_add, Nat.cast_sub hu1, Nat.cast_sub hv1, Nat.cast_sub hw1, Nat.cast_one]
    have hExpF : expect μ (fun T => ((F ∩ T).card : ℝ)) =
        expect μ (fun T => ((edgesIn H.E u ∩ T).card : ℝ)) +
          expect μ (fun T => ((edgesIn H.E v ∩ T).card : ℝ)) +
          expect μ (fun T => ((edgesIn H.E w ∩ T).card : ℝ)) := by
      rw [expect_card_inter_union_of_disjoint μ hdisj_uvw,
        expect_card_inter_union_of_disjoint μ hdisj_uv]
    linarith
  refine ⟨hP_ge, isSpanningTreeDist_cond htree hpos, hSR_ν, fun B hB => ?_⟩
  rw [hν_eq]
  have hb := expect_cond_maxCard_bounds htree.1 hSR hhom hleF hposF hB
  exact ⟨by linarith [hb.1], hb.2⟩

/-! ### Marginal shifts under `C_T = 0` and `u ∪ v` tree conditioning -/

/-- Wrapper around `fact_2_12_zero`: for an SR spanning tree distribution `μ` and disjoint `C, B`,
conditioning on `C_T = 0` increases `E[B_T]` by at most `E[C_T]` and never decreases it. -/
theorem cond_card_zero_expect_bounds {E : Finset (Sym2 V)} {μ : Finset (Sym2 V) → ℝ}
    (hE : ∀ e ∈ E, ¬ e.IsDiag) (htree : IsSpanningTreeDist E μ) (hSR : IsStronglyRayleigh μ)
    {C B : Finset (Sym2 V)} (hdisj : Disjoint C B)
    (hpos : 0 < prob μ (fun T => (C ∩ T).card = 0)) :
    expect μ (fun T => ((B ∩ T).card : ℝ)) ≤
        expect (cond μ fun T => (C ∩ T).card = 0) (fun T => ((B ∩ T).card : ℝ)) ∧
      expect (cond μ fun T => (C ∩ T).card = 0) (fun T => ((B ∩ T).card : ℝ)) ≤
        expect μ (fun T => ((B ∩ T).card : ℝ)) + expect μ (fun T => ((C ∩ T).card : ℝ)) :=
  fact_2_12_zero fact_2_11 htree.1 hSR (isSpanningTreeDist_isHomogeneous hE htree) hdisj hpos

/-- For an SR spanning tree distribution `μ` supported on `{u, v trees}` (disjoint nonempty `u, v`),
conditioning on `IsTreeOn E (u ∪ v)` decreases `E[B_T]` for `B` disjoint from `E(u ∪ v)` by at
most `1 - E_μ[E(u, v)_T]` and never increases it. -/
theorem cond_isTreeOn_union_expect_bounds {E : Finset (Sym2 V)} {μ : Finset (Sym2 V) → ℝ}
    {u v : Finset V} (hE : ∀ e ∈ E, ¬ e.IsDiag)
    (htree : IsSpanningTreeDist E μ) (hSR : IsStronglyRayleigh μ)
    (hu : u.Nonempty) (hv : v.Nonempty) (huv : Disjoint u v)
    (hsupp : ∀ T, μ T ≠ 0 → IsTreeOn E u T ∧ IsTreeOn E v T)
    (hpos : 0 < prob μ (IsTreeOn E (u ∪ v)))
    {B : Finset (Sym2 V)} (hB : Disjoint B (edgesIn E (u ∪ v))) :
    expect μ (fun T => ((B ∩ T).card : ℝ)) -
        (1 - expect μ (fun T => ((edgesBetween E u v ∩ T).card : ℝ))) ≤
      expect (cond μ (IsTreeOn E (u ∪ v))) (fun T => ((B ∩ T).card : ℝ)) ∧
    expect (cond μ (IsTreeOn E (u ∪ v))) (fun T => ((B ∩ T).card : ℝ)) ≤
      expect μ (fun T => ((B ∩ T).card : ℝ)) := by
  have h12 := fact_2_12_tree fact_2_11 hE htree hSR (hu.mono subset_union_left) hpos
    (empty_subset _) hB
  -- Compute `q = (|u ∪ v| - 1) - E_μ[E(u ∪ v)_T] = 1 - E_μ[E(u, v)_T]`.
  have hdisj1 : Disjoint (edgesIn E u) (edgesIn E v) := disjoint_edgesIn_of_disjoint E huv
  have hdisj2 : Disjoint (edgesIn E u ∪ edgesIn E v) (edgesBetween E u v) :=
    Finset.disjoint_union_left.mpr
      ⟨disjoint_edgesIn_edgesBetween_left E huv, disjoint_edgesIn_edgesBetween_right E huv⟩
  have hExp_uv : expect μ (fun T => ((edgesIn E (u ∪ v) ∩ T).card : ℝ)) =
      expect μ (fun T => ((edgesIn E u ∩ T).card : ℝ)) +
        expect μ (fun T => ((edgesIn E v ∩ T).card : ℝ)) +
        expect μ (fun T => ((edgesBetween E u v ∩ T).card : ℝ)) := by
    rw [edgesIn_union_of_disjoint E huv, expect_card_inter_union_of_disjoint μ hdisj2,
      expect_card_inter_union_of_disjoint μ hdisj1]
  have hExp_u : expect μ (fun T => ((edgesIn E u ∩ T).card : ℝ)) = (u.card : ℝ) - 1 := by
    have hu1 : 1 ≤ u.card := card_pos.mpr hu
    simp only [expect]
    have h1 : (∑ T, μ T * ((edgesIn E u ∩ T).card : ℝ)) = ∑ T, μ T * ((u.card : ℝ) - 1) := by
      refine sum_congr rfl fun T _ => ?_
      by_cases hT : μ T = 0
      · simp [hT]
      · have htu : (edgesIn E u ∩ T).card = u.card - 1 := (hsupp T hT).1
        rw [htu, Nat.cast_sub hu1, Nat.cast_one]
    rw [h1, ← sum_mul, htree.1.2, one_mul]
  have hExp_v : expect μ (fun T => ((edgesIn E v ∩ T).card : ℝ)) = (v.card : ℝ) - 1 := by
    have hv1 : 1 ≤ v.card := card_pos.mpr hv
    simp only [expect]
    have h1 : (∑ T, μ T * ((edgesIn E v ∩ T).card : ℝ)) = ∑ T, μ T * ((v.card : ℝ) - 1) := by
      refine sum_congr rfl fun T _ => ?_
      by_cases hT : μ T = 0
      · simp [hT]
      · have htv : (edgesIn E v ∩ T).card = v.card - 1 := (hsupp T hT).2
        rw [htv, Nat.cast_sub hv1, Nat.cast_one]
    rw [h1, ← sum_mul, htree.1.2, one_mul]
  have hcard_uv : ((u ∪ v).card : ℝ) = (u.card : ℝ) + (v.card : ℝ) := by
    exact_mod_cast card_union_of_disjoint huv
  have hq : ((u ∪ v).card - 1 : ℝ) - expect μ (fun T => ((edgesIn E (u ∪ v) ∩ T).card : ℝ)) =
      1 - expect μ (fun T => ((edgesBetween E u v ∩ T).card : ℝ)) := by
    linarith
  exact ⟨by linarith [h12.1.1], h12.1.2⟩

/-- Negative association for conditioning on `u ∪ v` being a tree (upward event on `E(u, v)`) vs a
downward event `F_T ≤ k` on a disjoint edge set `F`: conditioning on `IsTreeOn E (u ∪ v)` only
*increases* `P[F_T ≤ k]`. -/
theorem prob_card_le_cond_isTreeOn_union_ge {E : Finset (Sym2 V)} {μ : Finset (Sym2 V) → ℝ}
    {u v : Finset V} (hE : ∀ e ∈ E, ¬ e.IsDiag)
    (htree : IsSpanningTreeDist E μ) (hSR : IsStronglyRayleigh μ)
    (hu : u.Nonempty) (hv : v.Nonempty) (huv : Disjoint u v)
    (hsupp : ∀ T, μ T ≠ 0 → IsTreeOn E u T ∧ IsTreeOn E v T)
    (hpos : 0 < prob μ (IsTreeOn E (u ∪ v)))
    {F : Finset (Sym2 V)} (hF : Disjoint F (edgesBetween E u v)) (k : ℕ) :
    prob μ (fun T => (F ∩ T).card ≤ k) ≤
      prob (cond μ (IsTreeOn E (u ∪ v))) (fun T => (F ∩ T).card ≤ k) := by
  classical
  have hNA : IsNegativelyAssociated μ := srNegativelyAssociated (Sym2 V) μ htree.1 hSR
  -- `f(T) = 1_{F_T > k}` (increasing on `F`) and `g(T) = 1_{E(u,v)_T ≥ 1}` (increasing on `E(u,v)`).
  let f : Finset (Sym2 V) → ℝ := fun T => if k < (F ∩ T).card then 1 else 0
  let g : Finset (Sym2 V) → ℝ := fun T => if 1 ≤ (edgesBetween E u v ∩ T).card then 1 else 0
  have hf_inc : IsIncreasing f := by
    intro S₁ S₂ h12
    dsimp only [f]
    split_ifs with h1 h2 h2
    · exact le_rfl
    · exfalso; exact h2 (lt_of_lt_of_le h1 (card_le_card (inter_subset_inter_left h12)))
    · norm_num
    · exact le_rfl
  have hg_inc : IsIncreasing g := by
    intro S₁ S₂ h12
    dsimp only [g]
    split_ifs with h1 h2 h2
    · exact le_rfl
    · exfalso; exact h2 (le_trans h1 (card_le_card (inter_subset_inter_left h12)))
    · norm_num
    · exact le_rfl
  have hf_dep : DependsOn f F := fun S₁ S₂ h => by
    dsimp only [f]; rw [inter_comm F S₁, inter_comm F S₂, h]
  have hg_dep : DependsOn g (edgesBetween E u v) := fun S₁ S₂ h => by
    dsimp only [g]; rw [inter_comm (edgesBetween E u v) S₁, inter_comm (edgesBetween E u v) S₂, h]
  have hna_fg : expect μ (fun T => f T * g T) ≤ expect μ f * expect μ g :=
    hNA f g F (edgesBetween E u v) hF hf_dep hg_dep hf_inc hg_inc
  -- Relate `g` to `IsTreeOn E (u ∪ v)` on the support of `μ`.
  have hg_iff : ∀ T, μ T ≠ 0 → (IsTreeOn E (u ∪ v) T ↔ 1 ≤ (edgesBetween E u v ∩ T).card) := by
    intro T hT
    have ⟨hle, hiff⟩ := bundle_card_le_one_and_isTreeOn_union_iff hE (htree.2 T hT) hu hv huv
      (hsupp T hT).1 (hsupp T hT).2
    rw [hiff]
    omega
  have hEf : expect μ f = prob μ (fun T => k < (F ∩ T).card) := by
    rw [prob_eq_expect_indicator]
    simp only [expect, f]
    refine sum_congr rfl fun T _ => by by_cases h : k < (F ∩ T).card <;> simp [h]
  have hEg : expect μ g = prob μ (IsTreeOn E (u ∪ v)) := by
    rw [prob_eq_expect_indicator]
    simp only [expect, g]
    refine sum_congr rfl fun T _ => ?_
    by_cases hT : μ T = 0
    · simp [hT]
    · simp [hg_iff T hT]
  have hEfg : expect μ (fun T => f T * g T) =
      prob μ (fun T => k < (F ∩ T).card ∧ IsTreeOn E (u ∪ v) T) := by
    rw [prob_eq_expect_indicator]
    simp only [expect, f, g]
    refine sum_congr rfl fun T _ => ?_
    by_cases hT : μ T = 0
    · simp [hT]
    · rw [hg_iff T hT]
      by_cases h1 : k < (F ∩ T).card <;> by_cases h2 : 1 ≤ (edgesBetween E u v ∩ T).card <;>
        simp [h1, h2]
  rw [hEfg, hEf, hEg] at hna_fg
  -- Convert `P[F_T > k ∧ uv tree] ≤ P[F_T > k] * P[uv tree]` to `P[F_T ≤ k | uv tree] ≥ P[F_T ≤ k]`.
  have hgt_le : prob (cond μ (IsTreeOn E (u ∪ v))) (fun T => k < (F ∩ T).card) ≤
      prob μ (fun T => k < (F ∩ T).card) := by
    rw [prob_cond_eq_div]
    exact (div_le_iff₀ hpos).mpr (by linarith)
  have hcomp_μ : prob μ (fun T => (F ∩ T).card ≤ k) + prob μ (fun T => k < (F ∩ T).card) = 1 := by
    have heq : prob μ (fun T => k < (F ∩ T).card) = prob μ (fun T => ¬ (F ∩ T).card ≤ k) :=
      prob_congr fun T _ => by omega
    rw [heq]; exact prob_add_prob_not htree.1 _
  have hcomp_ν : prob (cond μ (IsTreeOn E (u ∪ v))) (fun T => (F ∩ T).card ≤ k) +
      prob (cond μ (IsTreeOn E (u ∪ v))) (fun T => k < (F ∩ T).card) = 1 := by
    have heq : prob (cond μ (IsTreeOn E (u ∪ v))) (fun T => k < (F ∩ T).card) =
        prob (cond μ (IsTreeOn E (u ∪ v))) (fun T => ¬ (F ∩ T).card ≤ k) :=
      prob_congr fun T _ => by omega
    rw [heq]; exact prob_add_prob_not (cond_isProbMeasure htree.1 hpos) _
  linarith

end MetricTSP.TwoOneOne

end -- public section
