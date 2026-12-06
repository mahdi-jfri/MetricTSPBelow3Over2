module

public import MetricTSP.Polygons.Setting
public import MetricTSP.Polygons.Structure
public import MetricTSP.Basic.SpanningTrees

import MetricTSP.Cuts.Basic
import MetricTSP.Prelim.RandomSpanningTrees
import Mathlib.Tactic.Linarith

/-!
# Triangles as degenerate polygons (Section 4.4, Lemma 4.25)

Formalization of **Lemma 4.25** (`lem:trianglereduction`, `polygons.tex:816–827`):
given a triangle cut `S = X ∪ Y` (where `X, Y, S` are disjoint nonempty contiguous `OPT`-intervals
avoiding `u₀, v₀` with `P.rightEnd X = P.leftEnd Y`, all `epsEta η`-near min cuts of `(V, P.E, P.x)`),
and any spanning tree distribution `μ` on `(V, P.E)` with marginals `P.x`, there is a nonnegative
slack vector `s*` supported on the unique `OPT` edge `e*` between `X` and `Y` such that:

1. `E[s*_{e*}] ≤ 87 η β` (in fact `≤ 43.05 η β`) and `s*_e = 0` for `e ≠ e*`;
2. Against any `s : E → ℝ` with `s_e ≥ -x_e β`, if `S` is left-happy (`A_T` odd, where
   `A = E(Sᶜ, X)`) and `δ(X)_T` is odd, then `s(δ(X)) + s*(δ(X)) ≥ 0`;
3. Symmetrically, if `S` is right-happy (`B_T` odd, where `B = E(Y, Sᶜ)`) and `δ(Y)_T` is odd,
   then `s(δ(Y)) + s*(δ(Y)) ≥ 0`.

Departure from the paper: the proof in `polygons.tex:823` writes `s(δ(X)) ≥ -(2 + 2η)β` under
`η < 1/100`, whereas the lemma statement assumes only that `X, Y, S` are `ε_η`-near min cuts
(`ε_η = 14η`), which gives `s(δ(X)) ≥ -(2 + 14η)β` (so `2.05β` fails to cover it for
`η ∈ (1/280, 1/100)`). Requiring `14 η ≤ 5 / 100` (which holds with wide margin for `η ≤ 10⁻¹²` in
Theorem 4.6) gives `-(2 + 14η)β + 2.05β ≥ 0` directly from the stated near-min-cut hypothesis. See
`corrections/paper.md`, "Lemma 4.25, the range of `η`". -/

public section

namespace MetricTSP

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The unique `OPT` edge joining two adjacent `OPT`-intervals `X` and `Y` (`P.rightEnd X = P.leftEnd Y`)
belongs to `edgesBetween P.Eopt X Y` and to both `cut P.Eopt X` and `cut P.Eopt Y`. -/
theorem triangle_optEdge_mem {P : PolygonSetting V} {X Y : Finset V}
    (hIX : P.IsOptInterval X) (hIY : P.IsOptInterval Y)
    (hadj : P.rightEnd X = P.leftEnd Y) :
    ∃ eStar : Sym2 V,
      eStar ∈ P.Eopt ∧
      eStar ∈ edgesBetween P.Eopt X Y ∧
      eStar ∈ cut P.Eopt X ∧
      eStar ∈ cut P.Eopt Y ∧
      edgesBetween P.Eopt X Y = {eStar} := by
  have hX := P.eq_interval_leftEnd_rightEnd hIX
  have hY := P.eq_interval_leftEnd_rightEnd hIY
  have h3 := P.three_le_card
  have hlt_rX : P.rightEnd X - 1 < Fintype.card V := by omega
  let eStar := P.optEdge ⟨P.rightEnd X - 1, hlt_rX⟩
  have hmod : (P.rightEnd X - 1 + 1) % Fintype.card V = P.rightEnd X := by
    rw [Nat.sub_add_cancel (by omega), Nat.mod_eq_of_lt (by omega)]
  have heO : eStar ∈ P.Eopt := mem_image_of_mem _ (mem_univ _)
  have h1X : P.pos.symm ⟨P.rightEnd X - 1, hlt_rX⟩ ∈ X := by
    have hmemX : ∀ v, v ∈ X ↔ v ∈ P.interval (P.leftEnd X) (P.rightEnd X) := fun v => by
      rw [← hX.2.2.2]
    rw [hmemX, P.mem_interval, Equiv.apply_symm_apply]; dsimp; omega
  have h2Y : P.pos.symm ⟨(P.rightEnd X - 1 + 1) % Fintype.card V,
      Nat.mod_lt _ (Fintype.card_pos_iff.mpr ⟨P.u₀⟩)⟩ ∈ Y := by
    rw [hY.2.2.2, P.mem_interval, Equiv.apply_symm_apply]; dsimp; rw [hmod]; omega
  have hdisj : Disjoint X Y := by
    rw [hX.2.2.2, hY.2.2.2, P.interval_disjoint_iff (by omega)]
    omega
  have hEB : eStar ∈ edgesBetween P.Eopt X Y :=
    mem_edgesBetween.mpr ⟨heO, Or.inl ⟨h1X, h2Y⟩⟩
  have hcutX : eStar ∈ cut P.Eopt X :=
    mem_cut.mpr ⟨heO, Or.inl ⟨h1X, Finset.disjoint_left.mp hdisj.symm h2Y⟩⟩
  have hcutY : eStar ∈ cut P.Eopt Y :=
    mem_cut.mpr ⟨heO, Or.inr ⟨h2Y, Finset.disjoint_left.mp hdisj h1X⟩⟩
  have huniq : edgesBetween P.Eopt X Y = {eStar} := by
    ext e
    rw [mem_singleton]
    constructor
    · intro he
      have he_cut : e ∈ cut P.Eopt X := by
        induction e using Sym2.ind with | _ a b =>
          rcases mem_edgesBetween.mp he with ⟨he', ⟨ha, hb⟩ | ⟨hb, ha⟩⟩
          · exact mem_cut.mpr ⟨he', Or.inl ⟨ha, Finset.disjoint_left.mp hdisj.symm hb⟩⟩
          · exact mem_cut.mpr ⟨he', Or.inr ⟨hb, Finset.disjoint_left.mp hdisj.symm ha⟩⟩
      rw [hX.2.2.2, P.cut_Eopt_interval hX.1 hX.2.1 hX.2.2.1, mem_insert, mem_singleton] at he_cut
      rcases he_cut with rfl | rfl
      · exfalso
        have hmodL : (P.leftEnd X - 1 + 1) % Fintype.card V = P.leftEnd X := by
          rw [Nat.sub_add_cancel hX.1, Nat.mod_eq_of_lt (by omega)]
        unfold PolygonSetting.optEdge at he
        rw [mem_edgesBetween, hY.2.2.2] at he
        rcases he.2 with ⟨_, h⟩ | ⟨_, h⟩
        · rw [P.mem_interval, Equiv.apply_symm_apply] at h; dsimp at h; rw [hmodL] at h; omega
        · rw [P.mem_interval, Equiv.apply_symm_apply] at h; dsimp at h; omega
      · rfl
    · rintro rfl; exact hEB
  exact ⟨eStar, heO, hEB, hcutX, hcutY, huniq⟩

/-- **Lemma 4.25** (`lem:trianglereduction`, "Triangles as Degenerate Polygons", Section 4.4,
`polygons.tex:816–827`):
for disjoint nonempty contiguous `OPT`-intervals `X, Y` with `P.rightEnd X = P.leftEnd Y` such
that `X, Y, X ∪ Y` are `epsEta η`-near min cuts of `(V, P.E, P.x)`, any spanning tree
distribution `μ` with marginals `P.x`, `0 ≤ η` with `14 η ≤ 5 / 100`, and `0 < β`, there is a
nonnegative slack vector `s*` supported on the unique `OPT` edge `e* ∈ E*(X, Y)` rescuing odd
`X` when `S = X ∪ Y` is left-happy, rescuing odd `Y` when `S` is right-happy, and satisfying
`E[s*_{e*}] ≤ 87 η β` (and `E[s*_e] = 0` for `e ≠ e*`).

Departure from the paper: assumes `14 * η ≤ 5 / 100` so that `s(δ(X)) ≥ -(2 + 14η)β` is covered by
`2.05β` (the proof in `polygons.tex:823` writes `-(2 + 2η)β` under `η < 1/100`, which fails on
`(1/280, 1/100)`). See `corrections/paper.md`, "Lemma 4.25, the range of `η`". -/
theorem lemma_4_25 (P : PolygonSetting V) {μ : Finset (Sym2 V) → ℝ} {η β : ℝ}
    (hdist : IsSpanningTreeDist P.E μ) (hmarg : HasMarginals μ P.E P.x)
    (hη0 : 0 ≤ η) (hη : 14 * η ≤ 5 / 100) (hβ : 0 < β)
    {X Y : Finset V} (hIX : P.IsOptInterval X) (hIY : P.IsOptInterval Y)
    (hadj : P.rightEnd X = P.leftEnd Y)
    (hXnmc : IsNearMinCut P.E P.x (epsEta η) X)
    (hYnmc : IsNearMinCut P.E P.x (epsEta η) Y)
    (hSnmc : IsNearMinCut P.E P.x (epsEta η) (X ∪ Y)) :
    ∃ sstar : Finset (Sym2 V) → Sym2 V → ℝ,
      (∀ T, μ T ≠ 0 → ∀ e ∈ P.Eopt, 0 ≤ sstar T e) ∧
      (∀ T, μ T ≠ 0 → ∀ s : Sym2 V → ℝ, (∀ e ∈ P.E, -(P.x e * β) ≤ s e) →
        (Odd (edgesBetween P.E (X ∪ Y)ᶜ X ∩ T).card → Odd (cut P.E X ∩ T).card →
          0 ≤ ∑ e ∈ cut P.E X, s e + ∑ e ∈ cut P.Eopt X, sstar T e) ∧
        (Odd (edgesBetween P.E Y (X ∪ Y)ᶜ ∩ T).card → Odd (cut P.E Y ∩ T).card →
          0 ≤ ∑ e ∈ cut P.E Y, s e + ∑ e ∈ cut P.Eopt Y, sstar T e)) ∧
      (∀ e ∈ edgesBetween P.Eopt X Y, expect μ (fun T => sstar T e) ≤ 87 * η * β) ∧
      (∀ e ∈ P.Eopt \ edgesBetween P.Eopt X Y, expect μ (fun T => sstar T e) = 0) := by
  classical
  have hX := P.eq_interval_leftEnd_rightEnd hIX
  have hY := P.eq_interval_leftEnd_rightEnd hIY
  have h3 := P.three_le_card
  have hdisj : Disjoint X Y := by
    rw [hX.2.2.2, hY.2.2.2, P.interval_disjoint_iff (by omega)]
    omega
  have hXne : X.Nonempty := by
    rw [hX.2.2.2]; exact P.interval_nonempty hX.2.1 (by omega)
  have hYne : Y.Nonempty := by
    rw [hY.2.2.2]; exact P.interval_nonempty hY.2.1 (by omega)
  have huX : P.u₀ ∉ X := by rw [hX.2.2.2]; exact P.u₀_not_mem_interval hX.1
  have hvX : P.v₀ ∉ X := by rw [hX.2.2.2]; exact P.v₀_not_mem_interval hX.2.2.1
  have huY : P.u₀ ∉ Y := by rw [hY.2.2.2]; exact P.u₀_not_mem_interval hY.1
  have hvY : P.v₀ ∉ Y := by rw [hY.2.2.2]; exact P.v₀_not_mem_interval hY.2.2.1
  obtain ⟨eStar, _, _, hcutX, hcutY, huniq⟩ := triangle_optEdge_mem hIX hIY hadj
  let ev : Finset (Sym2 V) → Prop := fun T => (edgesBetween P.E X Y ∩ T).card ≠ 1
  let sstar : Finset (Sym2 V) → Sym2 V → ℝ := fun T e =>
    if e = eStar ∧ ev T then (205 / 100 : ℝ) * β else 0
  have hsstar_nn : ∀ T e, 0 ≤ sstar T e := by
    intro T e; dsimp only [sstar]; split_ifs <;> linarith
  refine ⟨sstar, fun T _ e _ => hsstar_nn T e, ?_, ?_, ?_⟩
  · -- Rescue odd `X` under left-happy and odd `Y` under right-happy.
    intro T _ s hs
    have hsplitX : cut P.E X = edgesBetween P.E X Y ∪ edgesBetween P.E X (X ∪ Y)ᶜ := by
      have := cut_eq_edgesBetween_of_subset P.E (subset_union_left : X ⊆ X ∪ Y)
      rwa [union_sdiff_cancel_left hdisj] at this
    have hdisjX : Disjoint (edgesBetween P.E X Y) (edgesBetween P.E X (X ∪ Y)ᶜ) :=
      disjoint_edgesBetween_right (disjoint_compl_right.mono_left subset_union_right)
        (disjoint_compl_right.mono_left subset_union_left)
    have hsplitY : cut P.E Y = edgesBetween P.E Y X ∪ edgesBetween P.E Y (X ∪ Y)ᶜ := by
      have := cut_eq_edgesBetween_of_subset P.E (subset_union_right : Y ⊆ X ∪ Y)
      rwa [union_sdiff_cancel_right hdisj] at this
    have hdisjY : Disjoint (edgesBetween P.E Y X) (edgesBetween P.E Y (X ∪ Y)ᶜ) :=
      disjoint_edgesBetween_right (disjoint_compl_right.mono_left subset_union_left)
        (disjoint_compl_right.mono_left subset_union_right)
    constructor
    · intro hAodd hXodd
      have hevT : ev T := by
        intro h1
        have hcard : (cut P.E X ∩ T).card =
            (edgesBetween P.E X Y ∩ T).card + (edgesBetween P.E X (X ∪ Y)ᶜ ∩ T).card := by
          rw [hsplitX, union_inter_distrib_right,
            card_union_of_disjoint (hdisjX.mono inter_subset_left inter_subset_left)]
        rw [h1, edgesBetween_comm P.E X (X ∪ Y)ᶜ] at hcard
        rcases hAodd with ⟨k, hk⟩
        rw [hk] at hcard
        rcases hXodd with ⟨j, hj⟩
        omega
      have hs_ge : -(∑ e ∈ cut P.E X, P.x e) * β ≤ ∑ e ∈ cut P.E X, s e := by
        rw [neg_mul, sum_mul, ← sum_neg_distrib]
        exact sum_le_sum fun e he => hs e (cut_subset _ _ he)
      have hsstar_ge : (205 / 100 : ℝ) * β ≤ ∑ e ∈ cut P.Eopt X, sstar T e := by
        have hle := Finset.single_le_sum (fun e _ => hsstar_nn T e) hcutX
        have hval : sstar T eStar = (205 / 100 : ℝ) * β := by
          dsimp only [sstar]; simp only [hevT, and_self, ↓reduceIte]
        linarith
      unfold IsNearMinCut epsEta at hXnmc
      nlinarith
    · intro hBodd hYodd
      have hevT : ev T := by
        intro h1
        have hcard : (cut P.E Y ∩ T).card =
            (edgesBetween P.E Y X ∩ T).card + (edgesBetween P.E Y (X ∪ Y)ᶜ ∩ T).card := by
          rw [hsplitY, union_inter_distrib_right,
            card_union_of_disjoint (hdisjY.mono inter_subset_left inter_subset_left)]
        rw [edgesBetween_comm P.E Y X, h1] at hcard
        rcases hBodd with ⟨k, hk⟩
        rw [hk] at hcard
        rcases hYodd with ⟨j, hj⟩
        omega
      have hs_ge : -(∑ e ∈ cut P.E Y, P.x e) * β ≤ ∑ e ∈ cut P.E Y, s e := by
        rw [neg_mul, sum_mul, ← sum_neg_distrib]
        exact sum_le_sum fun e he => hs e (cut_subset _ _ he)
      have hsstar_ge : (205 / 100 : ℝ) * β ≤ ∑ e ∈ cut P.Eopt Y, sstar T e := by
        have hle := Finset.single_le_sum (fun e _ => hsstar_nn T e) hcutY
        have hval : sstar T eStar = (205 / 100 : ℝ) * β := by
          dsimp only [sstar]; simp only [hevT, and_self, ↓reduceIte]
        linarith
      unfold IsNearMinCut epsEta at hYnmc
      nlinarith
  · -- Expectation bound on `e* ∈ E*(X, Y)`: `E[s*_{e*}] ≤ 2.05 β * (3 * 14 η / 2) ≤ 87 η β`.
    intro e he
    rw [huniq, mem_singleton] at he
    rw [he]
    have h224 := corollary_2_24 (G := P.graphX) hdist hmarg hdisj hXne hYne huX hvX huY hvY
      hXnmc hYnmc hSnmc
    have hcompl_prob : prob μ ev = 1 - prob μ (fun T => (edgesBetween P.E X Y ∩ T).card = 1) := by
      have hadd : prob μ ev + prob μ (fun T => (edgesBetween P.E X Y ∩ T).card = 1) = 1 := by
        unfold prob ev
        rw [← sum_add_distrib]
        trans ∑ T, μ T
        · refine sum_congr rfl fun T _ => ?_
          by_cases h : (edgesBetween P.E X Y ∩ T).card = 1 <;> simp [h]
        · exact hdist.1.2
      linarith
    have hexp : expect μ (fun T => sstar T eStar) = (205 / 100 : ℝ) * β * prob μ ev := by
      unfold expect prob sstar
      rw [mul_sum]
      refine sum_congr rfl fun T _ => ?_
      by_cases h : ev T <;> simp [h]
      ring
    have hprob_le : prob μ ev ≤ 3 * epsEta η / 2 := by
      change 1 - (epsEta η + epsEta η + epsEta η) / 2 ≤
        prob μ (fun T => (edgesBetween P.E X Y ∩ T).card = 1) at h224
      linarith
    rw [hexp]
    have hstep : (205 / 100 : ℝ) * β * prob μ ev ≤ (205 / 100 : ℝ) * β * (3 * epsEta η / 2) :=
      mul_le_mul_of_nonneg_left hprob_le (by linarith)
    unfold epsEta at hstep
    nlinarith
  · -- Zero expectation on all other OPT edges.
    intro e he
    rw [mem_sdiff, huniq, mem_singleton] at he
    have hne : e ≠ eStar := he.2
    unfold expect sstar
    refine sum_eq_zero fun T _ => ?_
    simp [hne]

end MetricTSP
