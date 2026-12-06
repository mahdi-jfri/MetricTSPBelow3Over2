module

public import Mathlib.Data.Sym.Sym2
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic

import MetricTSP.MaxFlow.MaxFlowMinCut
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Bipartite flow network for the Matching Lemma (Section 6)

Constructs the 4-layer directed flow network on `{s} ∪ X ∪ Y ∪ {t}` of Lemma 6.2
(`matching.tex:206–227, 299–318`), where `X` is a set of unordered non-diagonal pairs in `Y`,
source arcs `(s, p)` have capacity `cS p`, middle arcs `(p, u)` have large finite capacity
`M = (∑ u ∈ Y, cT u) + 1` whenever `u ∈ p` (and `0` otherwise), and sink arcs `(u, t)` have
capacity `cT u`.

Using `MetricTSP.MaxFlow.exists_feasibleFlow_ge_of_cutCap_ge`, this file proves
`exists_matching_flow`: if the source-side capacity `∑ p ∈ X, cS p` is at least `∑ u ∈ Y, cT u`
(Claim 6.5) and every proper nonempty subset `W ⊊ Y` satisfies
`∑ u ∈ W, cT u ≤ ∑ p ∈ X.filter (∃ u ∈ W, u ∈ p), cS p` (Equation (30)), then every `s`–`t` cut
has capacity at least `∑ u ∈ Y, cT u`, yielding a sink-saturating flow `f : Sym2 α → α → ℝ`.
-/

namespace MetricTSP.Matching

open Finset MetricTSP.MaxFlow

section Network

variable {α : Type*} [DecidableEq α]

/-- Vertices of the 4-layer matching flow network: `inl false = s`, `inl true = t`,
`inr (inl p)` for `p ∈ X`, and `inr (inr u)` for `u ∈ Y`. -/
private abbrev MatchVert (X : Finset (Sym2 α)) (Y : Finset α) := Bool ⊕ (↥X ⊕ ↥Y)

private abbrev mSource {X : Finset (Sym2 α)} {Y : Finset α} : MatchVert X Y := Sum.inl false
private abbrev mSink {X : Finset (Sym2 α)} {Y : Finset α} : MatchVert X Y := Sum.inl true
private abbrev mLeft {X : Finset (Sym2 α)} {Y : Finset α} (p : ↥X) : MatchVert X Y :=
  Sum.inr (Sum.inl p)
private abbrev mRight {X : Finset (Sym2 α)} {Y : Finset α} (u : ↥Y) : MatchVert X Y :=
  Sum.inr (Sum.inr u)

/-- Edge capacities of the matching flow network (`matching.tex:209–216`), with finite capacity `M`
standing in for `∞` on middle arcs `(p, u)` with `u ∈ p`. -/
private def matchCap {X : Finset (Sym2 α)} {Y : Finset α}
    (cS : Sym2 α → ℝ) (cT : α → ℝ) (M : ℝ) : MatchVert X Y → MatchVert X Y → ℝ
  | Sum.inl false, Sum.inr (Sum.inl p) => cS p.1
  | Sum.inr (Sum.inl p), Sum.inr (Sum.inr u) => if u.1 ∈ p.1 then M else 0
  | Sum.inr (Sum.inr u), Sum.inl true => cT u.1
  | _, _ => 0

private theorem matchCap_nonneg {X : Finset (Sym2 α)} {Y : Finset α}
    {cS : Sym2 α → ℝ} {cT : α → ℝ} {M : ℝ}
    (hcS : ∀ p ∈ X, 0 ≤ cS p) (hcT : ∀ u ∈ Y, 0 ≤ cT u) (hM : 0 ≤ M) :
    ∀ a b : MatchVert X Y, 0 ≤ matchCap cS cT M a b := by
  rintro (b₁ | (p₁ | u₁)) (b₂ | (p₂ | u₂))
  · cases b₁ <;> cases b₂ <;> simp [matchCap]
  · cases b₁
    · exact hcS p₂.1 p₂.2
    · simp [matchCap]
  · cases b₁ <;> simp [matchCap]
  · cases b₂ <;> simp [matchCap]
  · simp [matchCap]
  · simp only [matchCap]; split_ifs <;> linarith
  · cases b₂
    · simp [matchCap]
    · exact hcT u₁.1 u₁.2
  · simp [matchCap]
  · simp [matchCap]

/-- Exact capacity of any `s`–`t` cut `A` in the matching flow network. -/
private theorem cutCap_matchCap {X : Finset (Sym2 α)} {Y : Finset α}
    (cS : Sym2 α → ℝ) (cT : α → ℝ) (M : ℝ)
    {A : Finset (MatchVert X Y)} (hs : mSource ∈ A) (ht : mSink ∉ A) :
    let A_X := X.filter (fun p => ∃ h : p ∈ X, mLeft (Y := Y) ⟨p, h⟩ ∈ A)
    let A_Y := Y.filter (fun u => ∃ h : u ∈ Y, mRight (X := X) ⟨u, h⟩ ∈ A)
    cutCap (matchCap cS cT M) A =
      (∑ p ∈ X \ A_X, cS p) + (∑ u ∈ A_Y, cT u) +
        ∑ p ∈ A_X, ∑ u ∈ Y \ A_Y, if u ∈ p then M else 0 := by
  classical
  intro A_X A_Y
  have hcut_full : cutCap (matchCap cS cT M) A =
      ∑ a : MatchVert X Y, ∑ b : MatchVert X Y,
        if a ∈ A ∧ b ∉ A then matchCap cS cT M a b else 0 := by
    simp only [cutCap]
    symm
    rw [← sum_filter_add_sum_filter_not univ (· ∈ A)]
    have hnot : (∑ a ∈ univ.filter (fun a => ¬ a ∈ A), ∑ b : MatchVert X Y,
        if a ∈ A ∧ b ∉ A then matchCap cS cT M a b else 0) = 0 :=
      sum_eq_zero fun a ha => sum_eq_zero fun _ _ => by simp [(mem_filter.mp ha).2]
    rw [hnot, add_zero]
    have hfiltA : univ.filter (· ∈ A) = A := by ext a; simp
    rw [hfiltA]
    refine sum_congr rfl fun a ha => ?_
    simp only [ha, true_and]
    rw [← sum_filter]
    refine sum_congr ?_ fun _ _ => rfl
    ext b; simp
  rw [hcut_full]
  conv_lhs =>
    rw [Fintype.sum_sum_type, Fintype.sum_bool]
    arg 2
    rw [Fintype.sum_sum_type]
  have hT_zero : (∑ b : MatchVert X Y,
      if (mSink : MatchVert X Y) ∈ A ∧ b ∉ A then matchCap cS cT M mSink b else 0) = 0 :=
    sum_eq_zero fun _ _ => by simp [ht]
  have hS_sum : (∑ b : MatchVert X Y,
      if (mSource : MatchVert X Y) ∈ A ∧ b ∉ A then matchCap cS cT M mSource b else 0) =
      ∑ p ∈ X \ A_X, cS p := by
    rw [Fintype.sum_sum_type, Fintype.sum_bool, Fintype.sum_sum_type]
    have h1 : (if mSource ∈ A ∧ (mSink : MatchVert X Y) ∉ A then
        matchCap cS cT M (X := X) (Y := Y) mSource mSink else 0) = 0 := by simp [matchCap]
    have h2 : (if mSource ∈ A ∧ (mSource : MatchVert X Y) ∉ A then
        matchCap cS cT M (X := X) (Y := Y) mSource mSource else 0) = 0 := by simp
    have h3 : (∑ u : ↥Y, if mSource ∈ A ∧ mRight (X := X) u ∉ A then
        matchCap cS cT M (X := X) (Y := Y) mSource (mRight u) else 0) = 0 :=
      sum_eq_zero fun _ _ => by simp [matchCap]
    rw [h1, h2, h3, add_zero, zero_add, add_zero]
    simp only [hs, true_and, matchCap]
    have hcoe : (∑ p : ↥X, if mLeft (Y := Y) p ∉ A then cS p.1 else 0) =
        ∑ p ∈ X.attach, if mLeft (Y := Y) p ∉ A then cS p.1 else 0 := rfl
    rw [hcoe, ← sum_filter]
    refine sum_bij (fun p _ => p.1) ?_ ?_ ?_ ?_
    · intro p hp
      rw [mem_filter] at hp
      rw [mem_sdiff, mem_filter]
      exact ⟨p.2, fun h => hp.2 (by rcases h.2 with ⟨_, hmem⟩; exact hmem)⟩
    · intro p₁ _ p₂ _ h; exact Subtype.ext h
    · intro p hp
      rw [mem_sdiff, mem_filter] at hp
      refine ⟨⟨p, hp.1⟩, mem_filter.mpr ⟨mem_attach _ _, ?_⟩, rfl⟩
      intro hmem; exact hp.2 ⟨hp.1, ⟨hp.1, hmem⟩⟩
    · intro _ _; rfl
  have hY_sum : (∑ u : ↥Y, ∑ b : MatchVert X Y,
      if mRight (X := X) u ∈ A ∧ b ∉ A then matchCap cS cT M (mRight u) b else 0) =
      ∑ u ∈ A_Y, cT u := by
    have hinner : ∀ u : ↥Y, (∑ b : MatchVert X Y,
        if mRight (X := X) u ∈ A ∧ b ∉ A then matchCap cS cT M (mRight u) b else 0) =
        if mRight (X := X) u ∈ A then cT u.1 else 0 := by
      intro u
      rw [Fintype.sum_sum_type, Fintype.sum_bool, Fintype.sum_sum_type]
      simp [matchCap, ht]
    simp_rw [hinner]
    have hcoe : (∑ u : ↥Y, if mRight (X := X) u ∈ A then cT u.1 else 0) =
        ∑ u ∈ Y.attach, if mRight (X := X) u ∈ A then cT u.1 else 0 := rfl
    rw [hcoe, ← sum_filter]
    refine sum_bij (fun u _ => u.1) ?_ ?_ ?_ ?_
    · intro u hu
      rw [mem_filter] at hu
      exact mem_filter.mpr ⟨u.2, u.2, hu.2⟩
    · intro u₁ _ u₂ _ h; exact Subtype.ext h
    · intro u hu
      rw [mem_filter] at hu
      rcases hu.2 with ⟨huY, hmem⟩
      exact ⟨⟨u, huY⟩, mem_filter.mpr ⟨mem_attach _ _, hmem⟩, rfl⟩
    · intro _ _; rfl
  have hX_sum : (∑ p : ↥X, ∑ b : MatchVert X Y,
      if mLeft (Y := Y) p ∈ A ∧ b ∉ A then matchCap cS cT M (mLeft p) b else 0) =
      ∑ p ∈ A_X, ∑ u ∈ Y \ A_Y, if u ∈ p then M else 0 := by
    have hinner : ∀ p : ↥X, (∑ b : MatchVert X Y,
        if mLeft (Y := Y) p ∈ A ∧ b ∉ A then matchCap cS cT M (mLeft p) b else 0) =
        if mLeft (Y := Y) p ∈ A then ∑ u ∈ Y \ A_Y, if u ∈ p.1 then M else 0 else 0 := by
      intro p
      rw [Fintype.sum_sum_type, Fintype.sum_bool, Fintype.sum_sum_type]
      have h0 : (if mLeft (Y := Y) p ∈ A ∧ (mSink : MatchVert X Y) ∉ A then
          matchCap cS cT M (X := X) (Y := Y) (mLeft p) mSink else 0) = 0 := by simp [matchCap]
      have h1 : (if mLeft (Y := Y) p ∈ A ∧ (mSource : MatchVert X Y) ∉ A then
          matchCap cS cT M (X := X) (Y := Y) (mLeft p) mSource else 0) = 0 := by simp [matchCap]
      have h2 : (∑ p' : ↥X, if mLeft (Y := Y) p ∈ A ∧ mLeft (Y := Y) p' ∉ A then
          matchCap cS cT M (X := X) (Y := Y) (mLeft p) (mLeft p') else 0) = 0 :=
        sum_eq_zero fun _ _ => by simp [matchCap]
      rw [h0, h1, h2, add_zero, zero_add, zero_add]
      by_cases hpA : mLeft (Y := Y) p ∈ A
      · simp only [hpA, true_and, ↓reduceIte, matchCap]
        have hcoe : (∑ u : ↥Y, if mRight (X := X) u ∉ A then if u.1 ∈ p.1 then M else 0 else 0) =
            ∑ u ∈ Y.attach, if mRight (X := X) u ∉ A then if u.1 ∈ p.1 then M else 0 else 0 := rfl
        rw [hcoe, ← sum_filter]
        refine sum_bij (fun u _ => u.1) ?_ ?_ ?_ ?_
        · intro u hu
          rw [mem_filter] at hu
          rw [mem_sdiff, mem_filter]
          exact ⟨u.2, fun h => hu.2 (by rcases h.2 with ⟨_, hmem⟩; exact hmem)⟩
        · intro u₁ _ u₂ _ h; exact Subtype.ext h
        · intro u hu
          rw [mem_sdiff, mem_filter] at hu
          refine ⟨⟨u, hu.1⟩, mem_filter.mpr ⟨mem_attach _ _, ?_⟩, rfl⟩
          intro hmem; exact hu.2 ⟨hu.1, ⟨hu.1, hmem⟩⟩
        · intro _ _; rfl
      · simp only [hpA, false_and, ↓reduceIte, sum_const_zero]
    simp_rw [hinner]
    have hcoe : (∑ p : ↥X, if mLeft (Y := Y) p ∈ A then
        ∑ u ∈ Y \ A_Y, if u ∈ p.1 then M else 0 else 0) =
        ∑ p ∈ X.attach, if mLeft (Y := Y) p ∈ A then
        ∑ u ∈ Y \ A_Y, if u ∈ p.1 then M else 0 else 0 := rfl
    rw [hcoe, ← sum_filter]
    refine sum_bij (fun p _ => p.1) ?_ ?_ ?_ ?_
    · intro p hp
      rw [mem_filter] at hp
      exact mem_filter.mpr ⟨p.2, p.2, hp.2⟩
    · intro p₁ _ p₂ _ h; exact Subtype.ext h
    · intro p hp
      rw [mem_filter] at hp
      rcases hp.2 with ⟨hpX, hmem⟩
      exact ⟨⟨p, hpX⟩, mem_filter.mpr ⟨mem_attach _ _, hmem⟩, rfl⟩
    · intro _ _; rfl
  rw [hT_zero, hS_sum, hX_sum, hY_sum]
  ring

public section

/-- **Bipartite flow-network reduction for Lemma 6.2** (`matching.tex:206–227, 299–318`).

Given finite sets `X ⊆ Sym2 α` (of non-diagonal pairs with endpoints in `Y`) and `Y : Finset α`,
nonnegative source capacities `cS` on `X` and sink capacities `cT` on `Y`, suppose:
1. `∑ u ∈ Y, cT u ≤ ∑ p ∈ X, cS p` (the cut `A = {s}`, Claim 6.5), and
2. for every nonempty proper subset `W ⊊ Y`,
   `∑ u ∈ W, cT u ≤ ∑ p ∈ X.filter (∃ u ∈ W, u ∈ p), cS p` (Equation (30)).

Then every `s`–`t` cut in the 4-layer network has capacity at least `∑ u ∈ Y, cT u`, and there
exists a nonnegative sink-saturating flow `f : Sym2 α → α → ℝ` supported on `{(p, u) : p ∈ X,
u ∈ p}` with `f s(u, v) u + f s(u, v) v ≤ cS s(u, v)` for all `s(u, v) ∈ X` and
`∑ p ∈ X.filter (u ∈ ·), f p u = cT u` for all `u ∈ Y`. -/
theorem exists_matching_flow {X : Finset (Sym2 α)} {Y : Finset α}
    {cS : Sym2 α → ℝ} {cT : α → ℝ}
    (hX_sub : ∀ p ∈ X, ¬ p.IsDiag ∧ ∀ u ∈ p, u ∈ Y)
    (hcS : ∀ p ∈ X, 0 ≤ cS p) (hcT : ∀ u ∈ Y, 0 ≤ cT u)
    (hclaim : ∑ u ∈ Y, cT u ≤ ∑ p ∈ X, cS p)
    (hsub : ∀ W : Finset α, W ⊂ Y → W.Nonempty →
      ∑ u ∈ W, cT u ≤ ∑ p ∈ X.filter (fun p => ∃ u ∈ W, u ∈ p), cS p) :
    ∃ f : Sym2 α → α → ℝ,
      (∀ p u, 0 ≤ f p u) ∧
      (∀ p u, ¬ (p ∈ X ∧ u ∈ p) → f p u = 0) ∧
      (∀ u v, s(u, v) ∈ X → f s(u, v) u + f s(u, v) v ≤ cS s(u, v)) ∧
      (∀ u ∈ Y, ∑ p ∈ X.filter (u ∈ ·), f p u = cT u) := by
  classical
  let totalT : ℝ := ∑ u ∈ Y, cT u
  have htotalT_nn : 0 ≤ totalT := sum_nonneg hcT
  let M : ℝ := totalT + 1
  have hM_nn : 0 ≤ M := by linarith
  have hW_nn : ∀ a b : MatchVert X Y, 0 ≤ matchCap cS cT M a b :=
    matchCap_nonneg hcS hcT hM_nn
  -- Step 1: every s–t cut A has capacity at least totalT
  have hcut : ∀ A : Finset (MatchVert X Y),
      (mSource : MatchVert X Y) ∈ A → (mSink : MatchVert X Y) ∉ A →
      totalT ≤ cutCap (matchCap cS cT M) A := by
    intro A hs ht
    rw [cutCap_matchCap cS cT M hs ht]
    set A_X := X.filter (fun p => ∃ h : p ∈ X, mLeft (Y := Y) ⟨p, h⟩ ∈ A)
    set A_Y := Y.filter (fun u => ∃ h : u ∈ Y, mRight (X := X) ⟨u, h⟩ ∈ A)
    have hAX_sub : A_X ⊆ X := filter_subset _ _
    have hAY_sub : A_Y ⊆ Y := filter_subset _ _
    have hterm1_nn : 0 ≤ ∑ p ∈ X \ A_X, cS p :=
      sum_nonneg fun p hp => hcS p (mem_sdiff.mp hp).1
    have hterm2_nn : 0 ≤ ∑ u ∈ A_Y, cT u :=
      sum_nonneg fun u hu => hcT u (hAY_sub hu)
    have hterm3_nn : 0 ≤ ∑ p ∈ A_X, ∑ u ∈ Y \ A_Y, if u ∈ p then M else 0 :=
      sum_nonneg fun _ _ => sum_nonneg fun _ _ => by split_ifs <;> linarith
    -- Case 0: some middle arc (p, u) with u ∈ p crosses the cut
    by_cases hcross : ∃ p ∈ A_X, ∃ u ∈ Y \ A_Y, u ∈ p
    · rcases hcross with ⟨p₀, hp₀, u₀, hu₀, hu₀p₀⟩
      have hsingle : M ≤ ∑ u ∈ Y \ A_Y, if u ∈ p₀ then M else 0 := by
        have hle := Finset.single_le_sum (s := Y \ A_Y)
          (f := fun u => if u ∈ p₀ then M else 0)
          (fun _ _ => by split_ifs <;> linarith) hu₀
        simpa [hu₀p₀] using hle
      have hmid : M ≤ ∑ p ∈ A_X, ∑ u ∈ Y \ A_Y, if u ∈ p then M else 0 :=
        le_trans hsingle (Finset.single_le_sum (s := A_X)
          (f := fun p => ∑ u ∈ Y \ A_Y, if u ∈ p then M else 0)
          (fun _ _ => sum_nonneg fun _ _ => by split_ifs <;> linarith) hp₀)
      linarith
    · -- Case 1: no middle arc crosses, so all endpoints of A_X lie in A_Y
      push Not at hcross
      -- Subcase 1a: A_X = ∅ (handles both A = {s} and A_X = ∅, A_Y ≠ ∅)
      by_cases hAX_empty : A_X = ∅
      · rw [hAX_empty, sdiff_empty, sum_empty, add_zero]
        linarith
      · -- Subcase 1b: A_X is nonempty
        have hAX_ne : A_X.Nonempty := nonempty_iff_ne_empty.mpr hAX_empty
        let Q := Y.filter (fun u => ∃ p ∈ A_X, u ∈ p)
        have hQ_sub_AY : Q ⊆ A_Y := by
          intro u hu
          rcases mem_filter.mp hu with ⟨huY, p, hpAX, hup⟩
          by_contra huAY
          exact hcross p hpAX u (mem_sdiff.mpr ⟨huY, huAY⟩) hup
        have hQ_sub_Y : Q ⊆ Y := filter_subset _ _
        have hQ_ne : Q.Nonempty := by
          obtain ⟨p₀, hp₀⟩ := hAX_ne
          induction p₀ using Sym2.ind with
          | _ a b =>
            have haY : a ∈ Y := (hX_sub s(a, b) (hAX_sub hp₀)).2 a (Sym2.mem_mk_left a b)
            exact ⟨a, mem_filter.mpr ⟨haY, s(a, b), hp₀, Sym2.mem_mk_left a b⟩⟩
        let W := Y \ Q
        have hW_ssub : W ⊂ Y := sdiff_ssubset hQ_sub_Y hQ_ne
        have hQ_sum : ∑ u ∈ Q, cT u ≤ ∑ u ∈ A_Y, cT u :=
          sum_le_sum_of_subset_of_nonneg hQ_sub_AY fun u hu _ => hcT u (hAY_sub hu)
        have hsplit_Y : ∑ u ∈ Q, cT u + ∑ u ∈ W, cT u = totalT := by
          rw [add_comm]
          exact sum_sdiff hQ_sub_Y
        by_cases hW_empty : W = ∅
        · rw [hW_empty, sum_empty, add_zero] at hsplit_Y
          linarith
        · have hW_ne : W.Nonempty := nonempty_iff_ne_empty.mpr hW_empty
          have hW_sub_sdiff : X.filter (fun p => ∃ u ∈ W, u ∈ p) ⊆ X \ A_X := by
            intro p hp
            rcases mem_filter.mp hp with ⟨hpX, u, huW, hup⟩
            refine mem_sdiff.mpr ⟨hpX, fun hpAX => ?_⟩
            have huQ : u ∈ Q := mem_filter.mpr ⟨(mem_sdiff.mp huW).1, p, hpAX, hup⟩
            exact (mem_sdiff.mp huW).2 huQ
          have hS_le : ∑ u ∈ W, cT u ≤ ∑ p ∈ X \ A_X, cS p :=
            le_trans (hsub W hW_ssub hW_ne)
              (sum_le_sum_of_subset_of_nonneg hW_sub_sdiff fun p hp _ =>
                hcS p (mem_sdiff.mp hp).1)
          linarith
  -- Step 2: obtain a feasible flow fl of value ≥ totalT via Max-Flow Min-Cut
  have hst : (mSource : MatchVert X Y) ≠ mSink := by simp
  obtain ⟨fl, hfl, hval⟩ := exists_feasibleFlow_ge_of_cutCap_ge hW_nn hst hcut
  have hzero : ∀ a b : MatchVert X Y, matchCap cS cT M a b = 0 → fl (a, b) = 0 := fun a b h0 =>
    le_antisymm (h0 ▸ hfl.2.1 a b) (hfl.1 a b)
  -- Step 3: show fl saturates every sink arc (mRight u, mSink)
  have hval_eq_sink : netOut fl mSource = ∑ u : ↥Y, fl (mRight u, mSink) := by
    have hAt := hfl.netOut_eq_sub (X := univ.erase mSink) (by simp) (by simp)
    rw [hAt]
    have hsdiff : (univ : Finset (MatchVert X Y)) \ univ.erase mSink = {mSink} := by
      ext v; simp
    rw [hsdiff]
    simp only [sum_singleton]
    have hback : ∑ a ∈ univ.erase mSink, fl (mSink, a) = 0 :=
      sum_eq_zero fun a _ => hzero mSink a (by
        rcases a with b | (p | u)
        · cases b <;> rfl
        · rfl
        · rfl)
    rw [hback, sub_zero]
    have hadd := sum_erase_add univ (fun a => fl (a, mSink)) (mem_univ mSink)
    have hself : fl (mSink, mSink) = 0 := hzero mSink mSink rfl
    rw [hself, add_zero] at hadd
    rw [hadd]
    change ∑ a : MatchVert X Y, fl (a, mSink) = ∑ u : ↥Y, fl (mRight u, mSink)
    rw [Fintype.sum_sum_type, Fintype.sum_bool, Fintype.sum_sum_type]
    have h2 : fl (mSource, mSink) = 0 := hzero mSource mSink rfl
    have h3 : ∑ p : ↥X, fl (mLeft p, mSink) = 0 := sum_eq_zero fun _ _ => hzero _ _ rfl
    linarith
  have hsum_cT_coe : (∑ u : ↥Y, cT u.1) = totalT := sum_attach Y cT
  have hsat : ∀ u : ↥Y, fl (mRight u, mSink) = cT u.1 := by
    have hsum_le : ∑ u : ↥Y, fl (mRight u, mSink) ≤ ∑ u : ↥Y, cT u.1 :=
      sum_le_sum fun u _ => hfl.2.1 (mRight u) mSink
    have hsum_eq : ∑ u : ↥Y, fl (mRight u, mSink) = ∑ u : ↥Y, cT u.1 :=
      le_antisymm hsum_le (by linarith)
    intro u
    exact (sum_eq_sum_iff_of_le (fun v _ => hfl.2.1 (mRight v) mSink)).mp hsum_eq u (mem_univ u)
  -- Step 4: flow conservation at left (X) and right (Y) nodes
  have hX_cons : ∀ p : ↥X, fl (mSource, mLeft p) = ∑ u : ↥Y, fl (mLeft p, mRight u) := by
    intro p
    have hcons := hfl.2.2 (mLeft p) (by simp) (by simp)
    rw [Fintype.sum_sum_type, Fintype.sum_bool, Fintype.sum_sum_type,
      Fintype.sum_sum_type, Fintype.sum_bool, Fintype.sum_sum_type] at hcons
    have hL1 : fl (mSink, mLeft p) = 0 := hzero _ _ rfl
    have hL2 : ∑ p' : ↥X, fl (mLeft p', mLeft p) = 0 := sum_eq_zero fun _ _ => hzero _ _ rfl
    have hL3 : ∑ u : ↥Y, fl (mRight u, mLeft p) = 0 := sum_eq_zero fun _ _ => hzero _ _ rfl
    have hR1 : fl (mLeft p, mSink) = 0 := hzero _ _ rfl
    have hR2 : fl (mLeft p, mSource) = 0 := hzero _ _ rfl
    have hR3 : ∑ p' : ↥X, fl (mLeft p, mLeft p') = 0 := sum_eq_zero fun _ _ => hzero _ _ rfl
    linarith
  have hY_cons : ∀ u : ↥Y, ∑ p : ↥X, fl (mLeft p, mRight u) = fl (mRight u, mSink) := by
    intro u
    have hcons := hfl.2.2 (mRight u) (by simp) (by simp)
    rw [Fintype.sum_sum_type, Fintype.sum_bool, Fintype.sum_sum_type,
      Fintype.sum_sum_type, Fintype.sum_bool, Fintype.sum_sum_type] at hcons
    have hL1 : fl (mSink, mRight u) = 0 := hzero _ _ rfl
    have hL2 : fl (mSource, mRight u) = 0 := hzero _ _ rfl
    have hL3 : ∑ u' : ↥Y, fl (mRight u', mRight u) = 0 := sum_eq_zero fun _ _ => hzero _ _ rfl
    have hR1 : fl (mRight u, mSource) = 0 := hzero _ _ rfl
    have hR2 : ∑ p : ↥X, fl (mRight u, mLeft p) = 0 := sum_eq_zero fun _ _ => hzero _ _ rfl
    have hR3 : ∑ u' : ↥Y, fl (mRight u, mRight u') = 0 := sum_eq_zero fun _ _ => hzero _ _ rfl
    linarith
  -- Step 5: extract f : Sym2 α → α → ℝ
  let f : Sym2 α → α → ℝ := fun p u =>
    if hp : p ∈ X then if hu : u ∈ Y then fl (mLeft ⟨p, hp⟩, mRight ⟨u, hu⟩) else 0 else 0
  refine ⟨f, ?_, ?_, ?_, ?_⟩
  · intro p u
    dsimp only [f]
    split_ifs
    · exact hfl.1 _ _
    · exact le_rfl
    · exact le_rfl
  · intro p u hnot
    dsimp only [f]
    split_ifs with hp hu
    · have hup : u ∉ p := fun h => hnot ⟨hp, h⟩
      exact hzero (mLeft ⟨p, hp⟩) (mRight ⟨u, hu⟩) (by simp [matchCap, hup])
    · rfl
    · rfl
  · intro u v huvX
    obtain ⟨hnd, hend⟩ := hX_sub s(u, v) huvX
    have huv : u ≠ v := Sym2.mk_isDiag_iff.not.mp hnd
    have huY : u ∈ Y := hend u (Sym2.mem_mk_left u v)
    have hvY : v ∈ Y := hend v (Sym2.mem_mk_right u v)
    have hsum_uv : f s(u, v) u + f s(u, v) v =
        ∑ w : ↥Y, fl (mLeft ⟨s(u, v), huvX⟩, mRight w) := by
      have hu_sub : (⟨u, huY⟩ : ↥Y) ≠ ⟨v, hvY⟩ := fun h => huv (congrArg Subtype.val h)
      have hsub_pair : ({⟨u, huY⟩, ⟨v, hvY⟩} : Finset ↥Y) ⊆ univ := subset_univ _
      rw [← sum_subset hsub_pair]
      · rw [sum_pair hu_sub]
        simp [f, huvX, huY, hvY]
      · intro w _ hw_not
        simp only [mem_insert, mem_singleton, not_or] at hw_not
        have hw_nmem : w.1 ∉ s(u, v) := by
          rw [Sym2.mem_iff]; push Not
          exact ⟨fun h => hw_not.1 (Subtype.ext h), fun h => hw_not.2 (Subtype.ext h)⟩
        exact hzero (mLeft ⟨s(u, v), huvX⟩) (mRight w) (by simp [matchCap, hw_nmem])
    rw [hsum_uv, ← hX_cons ⟨s(u, v), huvX⟩]
    exact hfl.2.1 mSource (mLeft ⟨s(u, v), huvX⟩)
  · intro u huY
    have hsum_eq : ∑ p ∈ X.filter (u ∈ ·), f p u =
        ∑ p : ↥X, fl (mLeft p, mRight ⟨u, huY⟩) := by
      rw [sum_filter, ← sum_attach X (fun p => if u ∈ p then f p u else 0)]
      change ∑ p : ↥X, (if u ∈ p.1 then f p.1 u else 0) = _
      refine sum_congr rfl fun p _ => ?_
      by_cases hup : u ∈ p.1
      · simp [f, p.2, huY, hup]
      · simp only [hup, ↓reduceIte]
        symm
        exact hzero (mLeft p) (mRight ⟨u, huY⟩) (by simp [matchCap, hup])
    rw [hsum_eq, hY_cons ⟨u, huY⟩, hsat ⟨u, huY⟩]

end -- public section

end Network

end MetricTSP.Matching
