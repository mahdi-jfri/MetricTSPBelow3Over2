module

public import MetricTSP.Basic.Measures
public import MetricTSP.Cited.StronglyRayleigh

import MetricTSP.Gurvits.UpDownTruncation
import MetricTSP.Gurvits.LogConcavity
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Inductive conditional count bounds (Claim 5.2)

This file formalizes Claim 5.2 (`claim:eps-to-the-2^m`, `gurvits.tex:36–73`) and the inductive
projection-truncation machinery used in Proposition 5.1 (`lem:427gen`, `gurvits.tex:7–75`).

## SR preservation via iterated projection and full-set truncation
In `gurvits.tex:53–73`, Lemmas 5.3 and 5.4 are applied under the conditioning event
`E_k := {A_{k+1} = n_{k+1}, …, A_m = n_m, ℰ}` without justifying why the conditioned measure is
SR. Conditioning an SR measure on a subset count `|S ∩ F| = c` does *not* preserve SR in general
(as `preliminaries.tex:228` notes; e.g., `g(x,y,z,w) = (1/4)(x+z)(y+w)` conditioned on
`|S ∩ {1,2}| = 1` gives `(1/2)(xw + yz)`, which vanishes in the upper half-plane).

Every event inspected at stage `k` depends only on `U_k = ⋃_{i < k} F_i`, and the projection
`ν_k := projection (cond μ E_k) U_k` is constructed inductively by **projection** onto `U_k`
followed by **full-set truncation** to `N_k = ∑_{i < k} n_i` (because under `ν_{k+1}` every set in
the support lies in `U_{k+1}` and has size `N_{k+1}`, so `|S ∩ U_k| = N_k` is equivalent to
`A_{k+1} = n_{k+1}`). This uses only `SRClosedProjection` and `SRClosedTruncation` from
`MetricTSP/Cited/StronglyRayleigh.lean`.
-/

@[expose] public section

namespace MetricTSP

open Finset

/-- The first `k` indices `{i : Fin m | i.1 < k}`, corresponding to `[k] = {1, …, k}`. -/
def gurvitsPrefixIdx (m k : ℕ) : Finset (Fin m) :=
  univ.filter fun i : Fin m => i.1 < k

/-- The conditioning event `A_{k+1} = n_{k+1}, …, A_m = n_m, ∑ A_i = ∑ n_i` (0-indexed). -/
def gurvitsCondEvent {ι : Type*} [DecidableEq ι] {m : ℕ}
    (F : Fin m → Finset ι) (n : Fin m → ℕ) (k : ℕ) (T : Finset ι) : Prop :=
  (∀ i : Fin m, k ≤ i.1 → (T ∩ F i).card = n i) ∧
  (∑ i : Fin m, (T ∩ F i).card = ∑ i : Fin m, n i)

section SetHelpers

variable {ι : Type*} [DecidableEq ι]

theorem card_inter_biUnion_pairwise {m : ℕ} {F : Fin m → Finset ι}
    (hdisj : Pairwise fun i j => Disjoint (F i) (F j)) (S : Finset (Fin m)) (T : Finset ι) :
    (T ∩ S.biUnion F).card = ∑ i ∈ S, (T ∩ F i).card := by
  have heq : T ∩ S.biUnion F = S.biUnion (fun i => T ∩ F i) := by
    ext x
    simp only [mem_inter, mem_biUnion]
    constructor
    · rintro ⟨hxT, i, hiS, hxi⟩; exact ⟨i, hiS, hxT, hxi⟩
    · rintro ⟨i, hiS, hxT, hxi⟩; exact ⟨hxT, i, hiS, hxi⟩
  rw [heq, card_biUnion]
  intro i _ j _ hij
  exact (hdisj hij).mono inter_subset_right inter_subset_right

theorem disjoint_biUnion_of_disjoint {m : ℕ} {F : Fin m → Finset ι}
    (hdisj : Pairwise fun i j => Disjoint (F i) (F j)) {S₁ S₂ : Finset (Fin m)}
    (hS : Disjoint S₁ S₂) : Disjoint (S₁.biUnion F) (S₂.biUnion F) := by
  rw [disjoint_biUnion_left]
  intro i hi
  rw [disjoint_biUnion_right]
  intro j hj
  exact hdisj (fun heq => disjoint_left.mp hS hi (heq ▸ hj))

theorem sum_eq_prefix_of_gurvitsCondEvent {m : ℕ} {F : Fin m → Finset ι} {n : Fin m → ℕ}
    {k : ℕ} {T : Finset ι} (h : gurvitsCondEvent F n k T) :
    ∑ i ∈ gurvitsPrefixIdx m k, (T ∩ F i).card = ∑ i ∈ gurvitsPrefixIdx m k, n i := by
  have hsplitA : ∑ i : Fin m, (T ∩ F i).card =
      (∑ i ∈ gurvitsPrefixIdx m k, (T ∩ F i).card) +
      (∑ i ∈ univ.filter (fun i : Fin m => ¬ i.1 < k), (T ∩ F i).card) :=
    (sum_filter_add_sum_filter_not univ (fun i : Fin m => i.1 < k) _).symm
  have hsplitN : ∑ i : Fin m, n i =
      (∑ i ∈ gurvitsPrefixIdx m k, n i) +
      (∑ i ∈ univ.filter (fun i : Fin m => ¬ i.1 < k), n i) :=
    (sum_filter_add_sum_filter_not univ (fun i : Fin m => i.1 < k) _).symm
  have htail : ∑ i ∈ univ.filter (fun i : Fin m => ¬ i.1 < k), (T ∩ F i).card =
      ∑ i ∈ univ.filter (fun i : Fin m => ¬ i.1 < k), n i := by
    refine sum_congr rfl fun i hi => ?_
    rw [mem_filter] at hi
    exact h.1 i (by omega)
  have htot := h.2
  rw [hsplitA, hsplitN, htail] at htot
  omega

theorem gurvitsPrefixIdx_succ {m k : ℕ} (hk : k < m) :
    gurvitsPrefixIdx m (k + 1) = insert ⟨k, hk⟩ (gurvitsPrefixIdx m k) := by
  ext i
  simp only [gurvitsPrefixIdx, mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]
  omega

theorem not_mem_gurvitsPrefixIdx_self {m k : ℕ} (hk : k < m) :
    (⟨k, hk⟩ : Fin m) ∉ gurvitsPrefixIdx m k := by
  simp [gurvitsPrefixIdx]

theorem gurvitsCondEvent_iff_succ_and_eq {m : ℕ} {F : Fin m → Finset ι} {n : Fin m → ℕ}
    {k : ℕ} (hk : k < m) (T : Finset ι) :
    gurvitsCondEvent F n k T ↔
      gurvitsCondEvent F n (k + 1) T ∧ (T ∩ F ⟨k, hk⟩).card = n ⟨k, hk⟩ := by
  constructor
  · intro h
    exact ⟨⟨fun i hi => h.1 i (by omega), h.2⟩, h.1 ⟨k, hk⟩ le_rfl⟩
  · rintro ⟨h1, heq⟩
    refine ⟨fun i hi => ?_, h1.2⟩
    by_cases hki : i.1 = k
    · have : i = ⟨k, hk⟩ := Fin.ext hki
      rwa [this]
    · exact h1.1 i (by omega)

theorem gurvitsCondEvent_iff_succ_and_prefix_sum {m : ℕ} {F : Fin m → Finset ι} {n : Fin m → ℕ}
    {k : ℕ} (hk : k < m) (T : Finset ι) :
    gurvitsCondEvent F n k T ↔
      gurvitsCondEvent F n (k + 1) T ∧
      ∑ i ∈ gurvitsPrefixIdx m k, (T ∩ F i).card = ∑ i ∈ gurvitsPrefixIdx m k, n i := by
  rw [gurvitsCondEvent_iff_succ_and_eq hk T]
  constructor
  · rintro ⟨h1, heq⟩
    refine ⟨h1, ?_⟩
    have hsum := sum_eq_prefix_of_gurvitsCondEvent h1
    rw [gurvitsPrefixIdx_succ hk, sum_insert (not_mem_gurvitsPrefixIdx_self hk),
      sum_insert (not_mem_gurvitsPrefixIdx_self hk)] at hsum
    omega
  · rintro ⟨h1, hsumk⟩
    refine ⟨h1, ?_⟩
    have hsum := sum_eq_prefix_of_gurvitsCondEvent h1
    rw [gurvitsPrefixIdx_succ hk, sum_insert (not_mem_gurvitsPrefixIdx_self hk),
      sum_insert (not_mem_gurvitsPrefixIdx_self hk)] at hsum
    omega

end SetHelpers

section Claim52Section

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Every set in the support of `projection (cond μ (gurvitsCondEvent F n k)) U_k` has cardinality
`∑_{i < k} n_i`, and projecting further onto any `G ⊆ U_k` yields support of cardinality at most
`∑_{i < k} n_i`. -/
theorem support_card_projection_gurvitsCondEvent {m : ℕ} {μ : Finset ι → ℝ}
    {F : Fin m → Finset ι} (hdisj : Pairwise fun i j => Disjoint (F i) (F j))
    {n : Fin m → ℕ} {k : ℕ} (G : Finset ι) :
    let Uk := (gurvitsPrefixIdx m k).biUnion F
    let Nk := ∑ i ∈ gurvitsPrefixIdx m k, n i
    let νk := projection (cond μ (gurvitsCondEvent F n k)) Uk
    (∀ T, νk T ≠ 0 → T.card = Nk) ∧
    (∀ T, projection νk G T ≠ 0 → T.card ≤ Nk) := by
  intro Uk Nk νk
  have hν_card : ∀ T, νk T ≠ 0 → T.card = Nk := by
    intro T hT
    have hsub : T ⊆ Uk := isSupportedOn_projection _ Uk T hT
    have hnonzero : ∃ W : Finset ι, W ∩ Uk = T ∧ cond μ (gurvitsCondEvent F n k) W ≠ 0 := by
      by_contra hall
      push Not at hall
      have hzero : νk T = 0 := by
        classical
        simp only [νk, projection, hsub, ↓reduceIte]
        refine sum_eq_zero fun W _ => ?_
        by_cases hW : W ∩ Uk = T
        · simp [hW, hall W hW]
        · simp [hW]
      exact hT hzero
    obtain ⟨W, hWT, hWne⟩ := hnonzero
    have hWce : gurvitsCondEvent F n k W := by
      by_contra hnot
      exact hWne (by simp [cond, hnot])
    rw [← hWT, card_inter_biUnion_pairwise hdisj]
    exact sum_eq_prefix_of_gurvitsCondEvent hWce
  refine ⟨hν_card, ?_⟩
  intro T hT
  have hsub : T ⊆ G := isSupportedOn_projection _ G T hT
  have hnonzero : ∃ W : Finset ι, W ∩ G = T ∧ νk W ≠ 0 := by
    by_contra hall
    push Not at hall
    have hzero : projection νk G T = 0 := by
      classical
      simp only [projection, hsub, ↓reduceIte]
      refine sum_eq_zero fun W _ => ?_
      by_cases hW : W ∩ G = T
      · simp [hW, hall W hW]
      · simp [hW]
    exact hT hzero
  obtain ⟨W, hWT, hWne⟩ := hnonzero
  calc
    T.card = (W ∩ G).card := by rw [hWT]
    _ ≤ W.card := card_le_card inter_subset_left
    _ = Nk := hν_card W hWne

/-- Base stage (`k = m`): projecting `cond μ (gurvitsCondEvent F n m)` onto `U_m` equals
truncating `projection μ U_m` to `N_m`. -/
private lemma projection_condEvent_base {m : ℕ} {μ : Finset ι → ℝ}
    {F : Fin m → Finset ι} (hdisj : Pairwise fun i j => Disjoint (F i) (F j))
    {n : Fin m → ℕ} :
    let U := (gurvitsPrefixIdx m m).biUnion F
    let N := ∑ i : Fin m, n i
    projection (cond μ (gurvitsCondEvent F n m)) U = truncation (projection μ U) N := by
  classical
  intro U N
  have hpref : gurvitsPrefixIdx m m = univ := by
    ext i; simp [gurvitsPrefixIdx]
  have hcard : ∀ T : Finset ι, (T ∩ U).card = ∑ i : Fin m, (T ∩ F i).card := fun T => by
    simp only [U, hpref]
    exact card_inter_biUnion_pairwise hdisj univ T
  have hev : ∀ T : Finset ι, gurvitsCondEvent F n m T ↔ (T ∩ U).card = N := fun T => by
    simp only [gurvitsCondEvent, hcard, N]
    exact ⟨fun h => h.2, fun h => ⟨fun i hi => absurd hi (not_le.mpr i.2), h⟩⟩
  have hden : prob μ (gurvitsCondEvent F n m) = rankSeq (projection μ U) N := by
    rw [rankSeq_projection]
    exact prob_congr fun T _ => hev T
  ext A
  simp only [projection, truncation, cond]
  by_cases hAU : A ⊆ U
  · by_cases hAN : A.card = N
    · simp only [hAU, hAN, ↓reduceIte]
      have hnum : (∑ S : Finset ι, if S ∩ U = A then
            if gurvitsCondEvent F n m S then μ S / prob μ (gurvitsCondEvent F n m) else 0 else 0) =
          (∑ S : Finset ι, if S ∩ U = A then μ S else 0) / prob μ (gurvitsCondEvent F n m) := by
        rw [sum_div]
        refine sum_congr rfl fun S _ => ?_
        by_cases hSA : S ∩ U = A
        · have hce : gurvitsCondEvent F n m S := (hev S).mpr (hSA ▸ hAN)
          simp [hSA, hce]
        · simp [hSA]
      have hden' : (∑ S : Finset ι, if S.card = N then
            if S ⊆ U then ∑ T : Finset ι, if T ∩ U = S then μ T else 0 else 0 else 0) =
          rankSeq (projection μ U) N := by
        simp only [rankSeq, prob, projection]
        refine sum_congr rfl fun S _ => ?_
        by_cases hSN : S.card = N <;> simp [hSN]
      rw [hnum, hden', hden]
    · simp only [hAU, hAN, ↓reduceIte]
      refine sum_eq_zero fun S _ => ?_
      by_cases hSA : S ∩ U = A
      · have hnot : ¬ gurvitsCondEvent F n m S := by rw [hev S, hSA]; exact hAN
        simp [hSA, hnot]
      · simp [hSA]
  · simp [hAU]

/-- Inductive stage (`k + 1 → k`): projecting `cond μ (gurvitsCondEvent F n k)` onto `U_k` equals
truncating `projection ν_{k+1} U_k` to `N_k`, where
`ν_{k+1} = projection (cond μ (gurvitsCondEvent F n (k + 1))) U_{k+1}`. -/
private lemma projection_condEvent_step {m : ℕ} {μ : Finset ι → ℝ}
    (hprob : IsProbMeasure μ)
    {F : Fin m → Finset ι} (hdisj : Pairwise fun i j => Disjoint (F i) (F j))
    {n : Fin m → ℕ} {k : ℕ} (hk : k < m)
    (hpos : 0 < prob μ (gurvitsCondEvent F n k)) :
    let Uk := (gurvitsPrefixIdx m k).biUnion F
    let Uk1 := (gurvitsPrefixIdx m (k + 1)).biUnion F
    let Nk := ∑ i ∈ gurvitsPrefixIdx m k, n i
    let νk1 := projection (cond μ (gurvitsCondEvent F n (k + 1))) Uk1
    projection (cond μ (gurvitsCondEvent F n k)) Uk = truncation (projection νk1 Uk) Nk := by
  classical
  intro Uk Uk1 Nk νk1
  have hUk_sub : Uk ⊆ Uk1 := biUnion_subset_biUnion_of_subset_left F (by
    intro i hi; simp only [gurvitsPrefixIdx, mem_filter, mem_univ, true_and] at hi ⊢; omega)
  have hproj_eq : projection νk1 Uk = projection (cond μ (gurvitsCondEvent F n (k + 1))) Uk :=
    projection_projection_of_subset hUk_sub
  have hcard : ∀ T : Finset ι, (T ∩ Uk).card = ∑ i ∈ gurvitsPrefixIdx m k, (T ∩ F i).card :=
    fun T => card_inter_biUnion_pairwise hdisj (gurvitsPrefixIdx m k) T
  have hpos1 : 0 < prob μ (gurvitsCondEvent F n (k + 1)) :=
    lt_of_lt_of_le hpos
      (prob_mono hprob fun T hT => ((gurvitsCondEvent_iff_succ_and_eq hk T).mp hT).1)
  have hrank : rankSeq (projection νk1 Uk) Nk =
      prob μ (gurvitsCondEvent F n k) / prob μ (gurvitsCondEvent F n (k + 1)) := by
    rw [hproj_eq, rankSeq_projection, prob_cond_eq_div]
    congr 1
    refine prob_congr fun T _ => ?_
    rw [hcard, gurvitsCondEvent_iff_succ_and_prefix_sum hk T]
    tauto
  rw [hproj_eq]
  ext A
  simp only [projection, truncation, cond]
  by_cases hAU : A ⊆ Uk
  · by_cases hAN : A.card = Nk
    · simp only [hAU, hAN, ↓reduceIte]
      have hden' : (∑ S : Finset ι, if S.card = Nk then
            if S ⊆ Uk then ∑ T : Finset ι, if T ∩ Uk = S then
              (if gurvitsCondEvent F n (k + 1) T then
                μ T / prob μ (gurvitsCondEvent F n (k + 1)) else 0)
              else 0 else 0 else 0) =
          prob μ (gurvitsCondEvent F n k) / prob μ (gurvitsCondEvent F n (k + 1)) := by
        rw [← hrank, hproj_eq]
        simp only [rankSeq, prob, projection, cond]
        refine sum_congr rfl fun S _ => ?_
        by_cases hSN : S.card = Nk <;> simp [hSN]
      rw [hden']
      have hnum_lhs : (∑ S : Finset ι, if S ∩ Uk = A then
            if gurvitsCondEvent F n k S then
              μ S / prob μ (gurvitsCondEvent F n k) else 0 else 0) =
          (∑ S : Finset ι, if S ∩ Uk = A ∧ gurvitsCondEvent F n k S then μ S else 0) /
            prob μ (gurvitsCondEvent F n k) := by
        rw [sum_div]
        refine sum_congr rfl fun S _ => ?_
        by_cases h1 : S ∩ Uk = A <;> by_cases h2 : gurvitsCondEvent F n k S <;> simp [h1, h2]
      have hnum_rhs : (∑ S : Finset ι, if S ∩ Uk = A then
            if gurvitsCondEvent F n (k + 1) S then
              μ S / prob μ (gurvitsCondEvent F n (k + 1)) else 0 else 0) =
          (∑ S : Finset ι, if S ∩ Uk = A ∧ gurvitsCondEvent F n k S then μ S else 0) /
            prob μ (gurvitsCondEvent F n (k + 1)) := by
        rw [sum_div]
        refine sum_congr rfl fun S _ => ?_
        by_cases h1 : S ∩ Uk = A
        · have hiff : gurvitsCondEvent F n (k + 1) S ↔ gurvitsCondEvent F n k S := by
            rw [gurvitsCondEvent_iff_succ_and_prefix_sum hk S, ← hcard S, h1, hAN]
            simp [Nk]
          by_cases h2 : gurvitsCondEvent F n k S
          · simp [h1, h2, hiff.mpr h2]
          · have h2' : ¬ gurvitsCondEvent F n (k + 1) S := fun h => h2 (hiff.mp h)
            simp [h1, h2, h2']
        · simp [h1]
      rw [hnum_lhs, hnum_rhs]
      field_simp [hpos.ne', hpos1.ne']
    · simp only [hAU, hAN, ↓reduceIte]
      refine sum_eq_zero fun S _ => ?_
      by_cases hSA : S ∩ Uk = A
      · have hnot : ¬ gurvitsCondEvent F n k S := fun h => by
          have hsum := sum_eq_prefix_of_gurvitsCondEvent h
          rw [← hcard S, hSA] at hsum
          exact hAN hsum
        simp [hSA, hnot]
      · simp [hSA]
  · simp [hAU]

private lemma prob_projection_sum_eq {m : ℕ} {μ : Finset ι → ℝ}
    {F : Fin m → Finset ι} {k : ℕ} {S : Finset (Fin m)} (hS : S ⊆ gurvitsPrefixIdx m k)
    (P : ℕ → Prop) :
    prob (projection μ ((gurvitsPrefixIdx m k).biUnion F))
      (fun T => P (∑ i ∈ S, (T ∩ F i).card)) =
    prob μ (fun T => P (∑ i ∈ S, (T ∩ F i).card)) := by
  rw [prob_projection]
  refine prob_congr fun T _ => ?_
  have hsum : ∑ i ∈ S, ((T ∩ (gurvitsPrefixIdx m k).biUnion F) ∩ F i).card =
      ∑ i ∈ S, (T ∩ F i).card := by
    refine sum_congr rfl fun i hi => ?_
    have hFi : F i ⊆ (gurvitsPrefixIdx m k).biUnion F := subset_biUnion_of_mem F (hS hi)
    rw [inter_assoc, inter_eq_right.mpr hFi]
  rw [hsum]

/-- Joint downward induction proving Claim 5.2 along with positivity of `gurvitsCondEvent F n k`
and the SR property of `projection (cond μ (gurvitsCondEvent F n k)) U_k` for all `2 ≤ k ≤ m`
when `0 < ε`. -/
theorem claim_5_2_ind
    (hNA : SRNegativelyAssociated) (hProj : SRClosedProjection)
    (hTrunc : SRClosedTruncation) (hSD : Theorem_2_10_Statement) (hLC : SRRankSeqLogConcave)
    {μ : Finset ι → ℝ} (hprob : IsProbMeasure μ) (hSR : IsStronglyRayleigh μ)
    {m : ℕ} {F : Fin m → Finset ι} (hdisj : Pairwise fun i j => Disjoint (F i) (F j))
    {n : Fin m → ℕ} {ε : ℝ} (hε : 0 < ε)
    (hge : ∀ S : Finset (Fin m), ε ≤ prob μ (fun T => ∑ i ∈ S, n i ≤ ∑ i ∈ S, (T ∩ F i).card))
    (hle : ∀ S : Finset (Fin m), ε ≤ prob μ (fun T => ∑ i ∈ S, (T ∩ F i).card ≤ ∑ i ∈ S, n i)) :
    ∀ d, 2 ≤ m - d →
      let k := m - d
      0 < prob μ (gurvitsCondEvent F n k) ∧
      IsProbMeasure
        (projection (cond μ (gurvitsCondEvent F n k)) ((gurvitsPrefixIdx m k).biUnion F)) ∧
      IsStronglyRayleigh
        (projection (cond μ (gurvitsCondEvent F n k)) ((gurvitsPrefixIdx m k).biUnion F)) ∧
      ∀ S : Finset (Fin m), S ⊂ gurvitsPrefixIdx m k →
        ε ^ (2 ^ (m - k + 1)) ≤
          prob (cond μ (gurvitsCondEvent F n k))
            (fun T => ∑ i ∈ S, n i ≤ ∑ i ∈ S, (T ∩ F i).card) ∧
        ε ^ (2 ^ (m - k + 1)) ≤
          prob (cond μ (gurvitsCondEvent F n k))
            (fun T => ∑ i ∈ S, (T ∩ F i).card ≤ ∑ i ∈ S, n i) := by
  intro d
  induction d with
  | zero =>
    intro hm2
    simp only [Nat.sub_zero]
    let Um := (gurvitsPrefixIdx m m).biUnion F
    let Nm := ∑ i : Fin m, n i
    have hprefm : gurvitsPrefixIdx m m = univ := by ext i; simp [gurvitsPrefixIdx]
    have hcard_Um : ∀ T : Finset ι, (T ∩ Um).card = ∑ i : Fin m, (T ∩ F i).card := fun T => by
      simp only [Um, hprefm]
      exact card_inter_biUnion_pairwise hdisj univ T
    let σ := projection μ Um
    have hσ_prob : IsProbMeasure σ := isProbMeasure_projection hprob Um
    have hσ_SR : IsStronglyRayleigh σ := hProj ι μ Um hprob hSR
    have hσ_supp : ∀ T, σ T ≠ 0 → T.card ≤ Um.card := fun T hT =>
      card_le_card (isSupportedOn_projection μ Um T hT)
    have hσ_ge : ε ≤ prob σ (fun T => Nm ≤ T.card) := by
      rw [prob_projection]
      have heq : prob μ (fun T => Nm ≤ (T ∩ Um).card) =
          prob μ (fun T => ∑ i ∈ (univ : Finset (Fin m)), n i ≤ ∑ i ∈ univ, (T ∩ F i).card) :=
        prob_congr fun T _ => by simp only [hcard_Um, Nm]
      rw [heq]; exact hge univ
    have hσ_le : ε ≤ prob σ (fun T => T.card ≤ Nm) := by
      rw [prob_projection]
      have heq : prob μ (fun T => (T ∩ Um).card ≤ Nm) =
          prob μ (fun T => ∑ i ∈ (univ : Finset (Fin m)), (T ∩ F i).card ≤ ∑ i ∈ univ, n i) :=
        prob_congr fun T _ => by simp only [hcard_Um, Nm]
      rw [heq]; exact hle univ
    have hNm_le : Nm ≤ Um.card := by
      by_contra hgt
      have h0 : prob σ (fun T => Nm ≤ T.card) = 0 := by
        calc
          prob σ (fun T => Nm ≤ T.card) = prob σ (fun _ => False) :=
            prob_congr fun T hT => by
              have := hσ_supp T hT
              simp only [iff_false]; omega
          _ = 0 := prob_false
      linarith
    have hrank_eq : rankSeq σ Nm = prob μ (gurvitsCondEvent F n m) := by
      rw [rankSeq_projection]
      refine prob_congr fun T _ => ?_
      simp only [gurvitsCondEvent, hcard_Um, Nm]
      exact ⟨fun h => ⟨fun i hi => absurd hi (not_le.mpr i.2), h⟩, fun h => h.2⟩
    have hpos_m : 0 < prob μ (gurvitsCondEvent F n m) := by
      have h53 := (lemma_5_3_of_card_le hLC hσ_prob hσ_SR hσ_supp hNm_le hε.le hσ_ge hσ_le
        ⟨0, Nat.zero_le _, rankSeq_nonneg hσ_prob 0⟩).1
      have hmin_pos : 0 < min (ε / ((Nm : ℝ) + 1)) (ε / (((Um.card - Nm : ℕ) : ℝ) + 1)) :=
        lt_min (div_pos hε (by positivity)) (div_pos hε (by positivity))
      linarith
    have hνm_eq : projection (cond μ (gurvitsCondEvent F n m)) Um = truncation σ Nm :=
      projection_condEvent_base hdisj
    have hσ_rank_pos : 0 < rankSeq σ Nm := hrank_eq.symm ▸ hpos_m
    have hνm_prob : IsProbMeasure (projection (cond μ (gurvitsCondEvent F n m)) Um) := by
      rw [hνm_eq]; exact isProbMeasure_truncation hσ_prob hσ_rank_pos
    have hνm_SR : IsStronglyRayleigh (projection (cond μ (gurvitsCondEvent F n m)) Um) := by
      rw [hνm_eq]; exact hTrunc ι σ Nm hσ_prob hσ_SR hσ_rank_pos
    refine ⟨hpos_m, hνm_prob, hνm_SR, ?_⟩
    intro S _
    let Sc := univ \ S
    let F_A := S.biUnion F
    let F_B := Sc.biUnion F
    let n_A := ∑ i ∈ S, n i
    let n_B := ∑ i ∈ Sc, n i
    have hdisjAB : Disjoint F_A F_B :=
      disjoint_biUnion_of_disjoint hdisj disjoint_sdiff_self_right
    have hcardA : ∀ T : Finset ι, (T ∩ F_A).card = ∑ i ∈ S, (T ∩ F i).card :=
      card_inter_biUnion_pairwise hdisj S
    have hcardB : ∀ T : Finset ι, (T ∩ F_B).card = ∑ i ∈ Sc, (T ∩ F i).card :=
      card_inter_biUnion_pairwise hdisj Sc
    have hsumAB : ∀ T : Finset ι,
        (T ∩ F_A).card + (T ∩ F_B).card = ∑ i : Fin m, (T ∩ F i).card := by
      intro T
      rw [hcardA, hcardB, ← sum_union disjoint_sdiff_self_right,
        union_sdiff_of_subset (subset_univ S)]
    have hnAB : n_A + n_B = Nm := by
      dsimp only [n_A, n_B, Nm]
      rw [← sum_union disjoint_sdiff_self_right, union_sdiff_of_subset (subset_univ S)]
    have hpred : (fun T : Finset ι => (T ∩ F_A).card + (T ∩ F_B).card = n_A + n_B) =
        gurvitsCondEvent F n m := by
      funext T
      apply propext
      simp only [hsumAB, hnAB, gurvitsCondEvent, Nm]
      exact ⟨fun h => ⟨fun i hi => absurd hi (not_le.mpr i.2), h⟩, fun h => h.2⟩
    have hposAB : 0 < prob μ (fun T => (T ∩ F_A).card + (T ∩ F_B).card = n_A + n_B) := by
      rwa [hpred]
    have h54 := lemma_5_4 hNA hProj hSD hLC hprob hSR hdisjAB hposAB
    rw [hpred] at h54
    have hexp : 2 ^ (m - m + 1) = 2 := by simp
    rw [hexp, sq]
    constructor
    · have hA : ε ≤ prob μ (fun T => n_A ≤ (T ∩ F_A).card) := by
        convert hge S using 1; exact prob_congr fun T _ => by simp only [hcardA, n_A]
      have hB : ε ≤ prob μ (fun T => (T ∩ F_B).card ≤ n_B) := by
        convert hle Sc using 1; exact prob_congr fun T _ => by simp only [hcardB, n_B]
      have hmul : ε * ε ≤ prob μ (fun T => n_A ≤ (T ∩ F_A).card) *
          prob μ (fun T => (T ∩ F_B).card ≤ n_B) :=
        mul_le_mul hA hB hε.le (prob_nonneg hprob _)
      have htarget : prob (cond μ (gurvitsCondEvent F n m)) (fun T => n_A ≤ (T ∩ F_A).card) =
          prob (cond μ (gurvitsCondEvent F n m))
            (fun T => ∑ i ∈ S, n i ≤ ∑ i ∈ S, (T ∩ F i).card) :=
        prob_congr fun T _ => by simp only [hcardA, n_A]
      linarith [h54.1.2]
    · have hA : ε ≤ prob μ (fun T => (T ∩ F_A).card ≤ n_A) := by
        convert hle S using 1; exact prob_congr fun T _ => by simp only [hcardA, n_A]
      have hB : ε ≤ prob μ (fun T => n_B ≤ (T ∩ F_B).card) := by
        convert hge Sc using 1; exact prob_congr fun T _ => by simp only [hcardB, n_B]
      have hmul : ε * ε ≤ prob μ (fun T => (T ∩ F_A).card ≤ n_A) *
          prob μ (fun T => n_B ≤ (T ∩ F_B).card) :=
        mul_le_mul hA hB hε.le (prob_nonneg hprob _)
      have htarget : prob (cond μ (gurvitsCondEvent F n m)) (fun T => (T ∩ F_A).card ≤ n_A) =
          prob (cond μ (gurvitsCondEvent F n m))
            (fun T => ∑ i ∈ S, (T ∩ F i).card ≤ ∑ i ∈ S, n i) :=
        prob_congr fun T _ => by simp only [hcardA, n_A]
      linarith [h54.2.2]
  | succ d ih =>
    intro hkd
    set k := m - (d + 1)
    have hk_lt_m : k < m := by omega
    have hk1_eq : m - d = k + 1 := by omega
    have hih := ih (by omega)
    rw [hk1_eq] at hih
    obtain ⟨hpos1, hν1_prob, hν1_SR, hclaim1⟩ := hih
    let Uk := (gurvitsPrefixIdx m k).biUnion F
    let Uk1 := (gurvitsPrefixIdx m (k + 1)).biUnion F
    let Nk := ∑ i ∈ gurvitsPrefixIdx m k, n i
    let Nk1 := ∑ i ∈ gurvitsPrefixIdx m (k + 1), n i
    let νk1 := projection (cond μ (gurvitsCondEvent F n (k + 1))) Uk1
    have hUk_sub : Uk ⊆ Uk1 := biUnion_subset_biUnion_of_subset_left F (by
      intro i hi; simp only [gurvitsPrefixIdx, mem_filter, mem_univ, true_and] at hi ⊢; omega)
    have hpref_ssub : gurvitsPrefixIdx m k ⊂ gurvitsPrefixIdx m (k + 1) := by
      rw [gurvitsPrefixIdx_succ hk_lt_m]
      exact ssubset_insert (not_mem_gurvitsPrefixIdx_self hk_lt_m)
    let σ := projection νk1 Uk
    have hσ_prob : IsProbMeasure σ := isProbMeasure_projection hν1_prob Uk
    have hσ_SR : IsStronglyRayleigh σ := hProj ι νk1 Uk hν1_prob hν1_SR
    have hσ_supp : ∀ T, σ T ≠ 0 → T.card ≤ Nk1 :=
      (support_card_projection_gurvitsCondEvent hdisj Uk).2
    have hNk_le : Nk ≤ Nk1 := by
      dsimp only [Nk, Nk1]
      rw [gurvitsPrefixIdx_succ hk_lt_m, sum_insert (not_mem_gurvitsPrefixIdx_self hk_lt_m)]
      omega
    have hih_pref := hclaim1 (gurvitsPrefixIdx m k) hpref_ssub
    have hexp1 : m - (k + 1) + 1 = m - k := by omega
    rw [hexp1] at hih_pref
    set ε₁ := ε ^ (2 ^ (m - k))
    have hε₁_pos : 0 < ε₁ := pow_pos hε _
    have hσ_ge : ε₁ ≤ prob σ (fun T => Nk ≤ T.card) := by
      dsimp only [σ]
      rw [projection_projection_of_subset hUk_sub, prob_projection]
      have heq : prob (cond μ (gurvitsCondEvent F n (k + 1))) (fun T => Nk ≤ (T ∩ Uk).card) =
          prob (cond μ (gurvitsCondEvent F n (k + 1)))
            (fun T => ∑ i ∈ gurvitsPrefixIdx m k, n i ≤
              ∑ i ∈ gurvitsPrefixIdx m k, (T ∩ F i).card) :=
        prob_congr fun T _ => by simp only [Nk, Uk, card_inter_biUnion_pairwise hdisj]
      rw [heq]; exact hih_pref.1
    have hσ_le : ε₁ ≤ prob σ (fun T => T.card ≤ Nk) := by
      dsimp only [σ]
      rw [projection_projection_of_subset hUk_sub, prob_projection]
      have heq : prob (cond μ (gurvitsCondEvent F n (k + 1))) (fun T => (T ∩ Uk).card ≤ Nk) =
          prob (cond μ (gurvitsCondEvent F n (k + 1)))
            (fun T => ∑ i ∈ gurvitsPrefixIdx m k, (T ∩ F i).card ≤
              ∑ i ∈ gurvitsPrefixIdx m k, n i) :=
        prob_congr fun T _ => by simp only [Nk, Uk, card_inter_biUnion_pairwise hdisj]
      rw [heq]; exact hih_pref.2
    have hσ_rank_pos : 0 < rankSeq σ Nk := by
      have h53 := (lemma_5_3_of_card_le hLC hσ_prob hσ_SR hσ_supp hNk_le hε₁_pos.le hσ_ge hσ_le
        ⟨0, Nat.zero_le _, rankSeq_nonneg hσ_prob 0⟩).1
      have hmin_pos : 0 < min (ε₁ / ((Nk : ℝ) + 1)) (ε₁ / (((Nk1 - Nk : ℕ) : ℝ) + 1)) :=
        lt_min (div_pos hε₁_pos (by positivity)) (div_pos hε₁_pos (by positivity))
      linarith
    have hrank_div : rankSeq σ Nk =
        prob μ (gurvitsCondEvent F n k) / prob μ (gurvitsCondEvent F n (k + 1)) := by
      dsimp only [σ]
      rw [projection_projection_of_subset hUk_sub, rankSeq_projection, prob_cond_eq_div]
      congr 1
      refine prob_congr fun T _ => ?_
      rw [card_inter_biUnion_pairwise hdisj, gurvitsCondEvent_iff_succ_and_prefix_sum hk_lt_m T]
      tauto
    have hpos_k : 0 < prob μ (gurvitsCondEvent F n k) := by
      rw [hrank_div] at hσ_rank_pos
      exact (div_pos_iff_of_pos_right hpos1).mp hσ_rank_pos
    have hνk_eq := projection_condEvent_step hprob hdisj hk_lt_m hpos_k
    have hνk_prob : IsProbMeasure (projection (cond μ (gurvitsCondEvent F n k)) Uk) := by
      rw [hνk_eq]; exact isProbMeasure_truncation hσ_prob hσ_rank_pos
    have hνk_SR : IsStronglyRayleigh (projection (cond μ (gurvitsCondEvent F n k)) Uk) := by
      rw [hνk_eq]; exact hTrunc ι σ Nk hσ_prob hσ_SR hσ_rank_pos
    refine ⟨hpos_k, hνk_prob, hνk_SR, ?_⟩
    intro S hS
    let Sc := gurvitsPrefixIdx m k \ S
    let F_A := S.biUnion F
    let F_B := Sc.biUnion F
    let n_A := ∑ i ∈ S, n i
    let n_B := ∑ i ∈ Sc, n i
    have hS_sub : S ⊆ gurvitsPrefixIdx m k := hS.subset
    have hS_ssub1 : S ⊂ gurvitsPrefixIdx m (k + 1) :=
      Finset.ssubset_of_subset_of_ssubset hS_sub hpref_ssub
    have hSc_sub : Sc ⊆ gurvitsPrefixIdx m k := sdiff_subset
    have hSc_ssub1 : Sc ⊂ gurvitsPrefixIdx m (k + 1) :=
      Finset.ssubset_of_subset_of_ssubset hSc_sub hpref_ssub
    have hdisjAB : Disjoint F_A F_B :=
      disjoint_biUnion_of_disjoint hdisj disjoint_sdiff_self_right
    have hcardA : ∀ T : Finset ι, (T ∩ F_A).card = ∑ i ∈ S, (T ∩ F i).card :=
      card_inter_biUnion_pairwise hdisj S
    have hcardB : ∀ T : Finset ι, (T ∩ F_B).card = ∑ i ∈ Sc, (T ∩ F i).card :=
      card_inter_biUnion_pairwise hdisj Sc
    have hsumAB : ∀ T : Finset ι,
        (T ∩ F_A).card + (T ∩ F_B).card = ∑ i ∈ gurvitsPrefixIdx m k, (T ∩ F i).card := by
      intro T
      rw [hcardA, hcardB, ← sum_union disjoint_sdiff_self_right, union_sdiff_of_subset hS_sub]
    have hnAB : n_A + n_B = Nk := by
      dsimp only [n_A, n_B, Nk]
      rw [← sum_union disjoint_sdiff_self_right, union_sdiff_of_subset hS_sub]
    have hposAB : 0 < prob νk1 (fun T => (T ∩ F_A).card + (T ∩ F_B).card = n_A + n_B) := by
      have heq : prob νk1 (fun T => (T ∩ F_A).card + (T ∩ F_B).card = n_A + n_B) =
          rankSeq σ Nk := by
        dsimp only [σ]
        rw [rankSeq_projection]
        refine prob_congr fun T _ => ?_
        rw [hsumAB, hnAB, card_inter_biUnion_pairwise hdisj]
      rwa [heq]
    have h54 := lemma_5_4 hNA hProj hSD hLC hν1_prob hν1_SR hdisjAB hposAB
    have hcond_rel : ∀ P : ℕ → Prop,
        prob (cond νk1 (fun T => (T ∩ F_A).card + (T ∩ F_B).card = n_A + n_B))
          (fun T => P (T ∩ F_A).card) =
        prob (cond μ (gurvitsCondEvent F n k)) (fun T => P (∑ i ∈ S, (T ∩ F i).card)) := by
      intro P
      rw [prob_cond_eq_div, prob_cond_eq_div]
      have hden_eq : prob νk1 (fun T => (T ∩ F_A).card + (T ∩ F_B).card = n_A + n_B) =
          prob μ (gurvitsCondEvent F n k) / prob μ (gurvitsCondEvent F n (k + 1)) := by
        rw [← hrank_div]
        dsimp only [σ]
        rw [rankSeq_projection]
        refine prob_congr fun T _ => ?_
        rw [hsumAB, hnAB, card_inter_biUnion_pairwise hdisj]
      have hnum_eq : prob νk1 (fun T => P (T ∩ F_A).card ∧
            (T ∩ F_A).card + (T ∩ F_B).card = n_A + n_B) =
          prob μ (fun T => P (∑ i ∈ S, (T ∩ F i).card) ∧ gurvitsCondEvent F n k T) /
            prob μ (gurvitsCondEvent F n (k + 1)) := by
        dsimp only [νk1]
        rw [prob_projection, prob_cond_eq_div]
        congr 1
        refine prob_congr fun T _ => ?_
        have hFA_sub : F_A ⊆ Uk1 := biUnion_subset_biUnion_of_subset_left F hS_ssub1.subset
        have hFB_sub : F_B ⊆ Uk1 := biUnion_subset_biUnion_of_subset_left F hSc_ssub1.subset
        rw [inter_assoc, inter_eq_right.mpr hFA_sub, inter_assoc, inter_eq_right.mpr hFB_sub,
          hcardA, hcardB, ← sum_union disjoint_sdiff_self_right, union_sdiff_of_subset hS_sub,
          hnAB, gurvitsCondEvent_iff_succ_and_prefix_sum hk_lt_m T]
        tauto
      rw [hnum_eq, hden_eq]
      field_simp [hpos1.ne', hpos_k.ne']
    have hpow_eq : ε ^ (2 ^ (m - k + 1)) = ε₁ * ε₁ := by
      dsimp only [ε₁]
      rw [pow_succ, mul_two, pow_add]
    rw [hpow_eq]
    have hS_ih := hclaim1 S hS_ssub1
    have hSc_ih := hclaim1 Sc hSc_ssub1
    rw [hexp1] at hS_ih hSc_ih
    have hν1_Age : ε₁ ≤ prob νk1 (fun T => n_A ≤ (T ∩ F_A).card) := by
      have h1 := prob_projection_sum_eq (μ := cond μ (gurvitsCondEvent F n (k + 1))) (F := F)
        hS_ssub1.subset (fun x => n_A ≤ x)
      have h2 : prob νk1 (fun T => n_A ≤ (T ∩ F_A).card) =
          prob (cond μ (gurvitsCondEvent F n (k + 1))) (fun T => n_A ≤ ∑ i ∈ S, (T ∩ F i).card) := by
        rw [← h1]; exact prob_congr fun T _ => by simp only [hcardA]
      rw [h2]; exact hS_ih.1
    have hν1_Ale : ε₁ ≤ prob νk1 (fun T => (T ∩ F_A).card ≤ n_A) := by
      have h1 := prob_projection_sum_eq (μ := cond μ (gurvitsCondEvent F n (k + 1))) (F := F)
        hS_ssub1.subset (fun x => x ≤ n_A)
      have h2 : prob νk1 (fun T => (T ∩ F_A).card ≤ n_A) =
          prob (cond μ (gurvitsCondEvent F n (k + 1))) (fun T => ∑ i ∈ S, (T ∩ F i).card ≤ n_A) := by
        rw [← h1]; exact prob_congr fun T _ => by simp only [hcardA]
      rw [h2]; exact hS_ih.2
    have hν1_Bge : ε₁ ≤ prob νk1 (fun T => n_B ≤ (T ∩ F_B).card) := by
      have h1 := prob_projection_sum_eq (μ := cond μ (gurvitsCondEvent F n (k + 1))) (F := F)
        hSc_ssub1.subset (fun x => n_B ≤ x)
      have h2 : prob νk1 (fun T => n_B ≤ (T ∩ F_B).card) =
          prob (cond μ (gurvitsCondEvent F n (k + 1))) (fun T => n_B ≤ ∑ i ∈ Sc, (T ∩ F i).card) := by
        rw [← h1]; exact prob_congr fun T _ => by simp only [hcardB]
      rw [h2]; exact hSc_ih.1
    have hν1_Ble : ε₁ ≤ prob νk1 (fun T => (T ∩ F_B).card ≤ n_B) := by
      have h1 := prob_projection_sum_eq (μ := cond μ (gurvitsCondEvent F n (k + 1))) (F := F)
        hSc_ssub1.subset (fun x => x ≤ n_B)
      have h2 : prob νk1 (fun T => (T ∩ F_B).card ≤ n_B) =
          prob (cond μ (gurvitsCondEvent F n (k + 1))) (fun T => ∑ i ∈ Sc, (T ∩ F i).card ≤ n_B) := by
        rw [← h1]; exact prob_congr fun T _ => by simp only [hcardB]
      rw [h2]; exact hSc_ih.2
    constructor
    · rw [← hcond_rel (fun x => n_A ≤ x)]
      exact le_trans (mul_le_mul hν1_Age hν1_Ble hε₁_pos.le (prob_nonneg hν1_prob _)) h54.1.2
    · rw [← hcond_rel (fun x => x ≤ n_A)]
      exact le_trans (mul_le_mul hν1_Ale hν1_Bge hε₁_pos.le (prob_nonneg hν1_prob _)) h54.2.2

/-- **Claim 5.2** (`claim:eps-to-the-2^m`, `gurvits.tex:36–73`).

Under the hypotheses of Proposition 5.1 (`0 ≤ ε`, pairwise disjoint `F : Fin m → Finset ι`,
and `P[∑_{i ∈ S} A_i ≥ ∑_{i ∈ S} n_i] ≥ ε`, `P[∑_{i ∈ S} A_i ≤ ∑_{i ∈ S} n_i] ≥ ε` for all
`S ⊆ Fin m`), for every `2 ≤ k ≤ m` and every proper subset `S ⊂ {i : Fin m | i.1 < k}`:
`P[∑_{i ∈ S} A_i ≥ ∑_{i ∈ S} n_i | A_{k+1} = n_{k+1}, …, A_m = n_m, ℰ] ≥ ε^(2^(m - k + 1))` and
`P[∑_{i ∈ S} A_i ≤ ∑_{i ∈ S} n_i | A_{k+1} = n_{k+1}, …, A_m = n_m, ℰ] ≥ ε^(2^(m - k + 1))`.

Departure from the paper: the paper's proof (`gurvits.tex:53–73`) applies Lemmas 5.3 and 5.4
directly to `{μ | A_{k+2} = n_{k+2}, …, A_m = n_m, ℰ}` without justifying why the conditioned
measure is SR (in fact, conditioning an SR measure on a subset count `|S ∩ F| = c` does not
preserve SR in general, see `preliminaries.tex:228`). Here we track the projection onto
`⋃_{i < k} F_i`, which is obtained by iterated projection and full-set truncation and therefore
remains SR by `SRClosedProjection` and `SRClosedTruncation`. See `corrections/paper.md`,
"Claim 5.2, conditioning on the counts". -/
theorem claim_5_2
    (hNA : SRNegativelyAssociated) (hProj : SRClosedProjection)
    (hTrunc : SRClosedTruncation) (hSD : Theorem_2_10_Statement) (hLC : SRRankSeqLogConcave)
    {μ : Finset ι → ℝ} (hprob : IsProbMeasure μ) (hSR : IsStronglyRayleigh μ)
    {m : ℕ} {F : Fin m → Finset ι} (hdisj : Pairwise fun i j => Disjoint (F i) (F j))
    {n : Fin m → ℕ} {ε : ℝ} (hε : 0 ≤ ε)
    (hge : ∀ S : Finset (Fin m), ε ≤ prob μ (fun T => ∑ i ∈ S, n i ≤ ∑ i ∈ S, (T ∩ F i).card))
    (hle : ∀ S : Finset (Fin m), ε ≤ prob μ (fun T => ∑ i ∈ S, (T ∩ F i).card ≤ ∑ i ∈ S, n i))
    {k : ℕ} (hk2 : 2 ≤ k) (hkm : k ≤ m)
    {S : Finset (Fin m)} (hS : S ⊂ univ.filter (fun i : Fin m => i.1 < k)) :
    let E_k : Finset ι → Prop := fun T =>
      (∀ i : Fin m, k ≤ i.1 → (T ∩ F i).card = n i) ∧
      (∑ i : Fin m, (T ∩ F i).card = ∑ i : Fin m, n i)
    ε ^ (2 ^ (m - k + 1)) ≤
      prob (cond μ E_k) (fun T => ∑ i ∈ S, n i ≤ ∑ i ∈ S, (T ∩ F i).card) ∧
    ε ^ (2 ^ (m - k + 1)) ≤
      prob (cond μ E_k) (fun T => ∑ i ∈ S, (T ∩ F i).card ≤ ∑ i ∈ S, n i) := by
  intro E_k
  by_cases hε0 : ε = 0
  · subst hε0
    have hpow0 : (0 : ℝ) ^ (2 ^ (m - k + 1)) = 0 := zero_pow (pow_ne_zero _ (by norm_num))
    rw [hpow0]
    have hnn_cond : ∀ Q : Finset ι → Prop, 0 ≤ prob (cond μ E_k) Q := by
      intro Q
      rw [prob_cond_eq_div]
      exact div_nonneg (prob_nonneg hprob _) (prob_nonneg hprob _)
    exact ⟨hnn_cond _, hnn_cond _⟩
  · have hε_pos : 0 < ε := lt_of_le_of_ne hε (Ne.symm hε0)
    have hres := claim_5_2_ind hNA hProj hTrunc hSD hLC hprob hSR hdisj hε_pos hge hle
      (m - k) (by omega)
    have hk_eq : m - (m - k) = k := by omega
    rw [hk_eq] at hres
    exact hres.2.2.2 S hS

end Claim52Section

end MetricTSP
