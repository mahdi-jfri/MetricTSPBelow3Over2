module

public import MetricTSP.Matching.Defs

import MetricTSP.Matching.CutInequalities
import MetricTSP.Matching.Lemma62
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Non-vacuity of the Matching Lemma hypotheses (Section 6)

Exhibits a concrete feasible Held–Karp solution `x₀` on the 5-cycle `Fin 5` (`u₀ = 0`, `v₀ = 4`)
and a hierarchy `H : Hierarchy x₀ 0 4 0` whose root `S = {1, 2, 3}` is a non-leaf degree cut with
three children `{1}`, `{2}`, `{3}` satisfying `BadEdgeProps H μ (1 / 5000) S` for every `μ`
(because every top bundle weight is `0` or `1`, so there are no half edges and hence no bad
bundles). This witnesses that all hypotheses of `lemma_6_3`, `lemma_6_4`, `claim_6_5`,
`eq_30_cut_bound`, and `lemma_6_2` can hold simultaneously.
-/

public section

namespace MetricTSP

open Finset

private def cycle5Edges : Finset (Sym2 (Fin 5)) :=
  {s(0, 1), s(1, 2), s(2, 3), s(3, 4), s(4, 0)}

/-- Non-vacuity witness for Section 6 (`lemma_6_4`, `claim_6_5`, `eq_30_cut_bound`, `lemma_6_2`):
on the 5-cycle `Fin 5` with `u₀ = 0`, `v₀ = 4`, `ε_η = 0`, `ε₁₂ = 1 / 5000`, `ε_F = 1 / 10`,
`ε_B = 21 / 5000`, `α = 0`, there exist `x₀`, `H : Hierarchy x₀ 0 4 0`, and `S = {1, 2, 3}`
such that `x₀` is Held–Karp feasible with `x₀ s(0, 4) = 1`, `S` is a degree cut with
`(H.children S).card = 3`, and `BadEdgeProps H μ (1 / 5000) S` holds for every `μ`. -/
theorem exists_degreeCut_badEdgeProps_fin5 (μ : Finset (Sym2 (Fin 5)) → ℝ) :
    ∃ (x₀ : Sym2 (Fin 5) → ℝ) (H : Hierarchy x₀ 0 4 0) (S : Finset (Fin 5)),
      IsHeldKarpFeasible x₀ ∧
      x₀ s(0, 4) = 1 ∧
      H.IsDegreeCut S ∧
      2 ≤ S.card ∧
      (H.children S).card = 3 ∧
      BadEdgeProps H μ (1 / 5000) S := by
  let x₀ : Sym2 (Fin 5) → ℝ := fun e => if e ∈ cycle5Edges then 1 else 0
  have hsum : ∀ S : Finset (Fin 5),
      ∑ e ∈ cut (completeEdges (Fin 5)) S, x₀ e = ((cut cycle5Edges S).card : ℝ) := by
    intro S
    have hsub : cut cycle5Edges S ⊆ cut (completeEdges (Fin 5)) S := by
      have : cycle5Edges ⊆ completeEdges (Fin 5) := by decide
      intro e he
      induction e using Sym2.ind with | _ a b =>
        rw [mem_cut] at he ⊢; exact ⟨this he.1, he.2⟩
    rw [← sum_subset hsub]
    · trans ∑ _e ∈ cut cycle5Edges S, (1 : ℝ)
      · refine sum_congr rfl fun e he => ?_
        simp only [x₀, cut_subset _ _ he, ↓reduceIte]
      · simp
    · intro e he hnot
      induction e using Sym2.ind with | _ a b =>
        rw [mem_cut] at he hnot
        have hnot' : s(a, b) ∉ cycle5Edges := fun hm => hnot ⟨hm, he.2⟩
        simp only [x₀, hnot', ↓reduceIte]
  have hdeg : ∀ v : Fin 5, (cut cycle5Edges {v}).card = 2 := by decide
  have hcut : ∀ S : Finset (Fin 5), S.Nonempty → S ≠ univ →
      2 ≤ (cut cycle5Edges S).card := by decide
  have hdiag : ∀ e : Sym2 (Fin 5), e.IsDiag → e ∉ cycle5Edges := by decide
  have he0 : s((0 : Fin 5), 4) ∈ cycle5Edges := by decide
  have hx₀ : IsHeldKarpFeasible x₀ :=
    ⟨fun v => by rw [hsum, hdeg]; norm_num,
     fun S hne huniv => by rw [hsum]; exact_mod_cast hcut S hne huniv,
     fun e => by dsimp only [x₀]; split_ifs <;> norm_num,
     fun e hd => by simp only [x₀, hdiag e hd, ↓reduceIte]⟩
  let E₅ : Finset (Sym2 (Fin 5)) := {s(0, 1), s(1, 2), s(2, 3), s(3, 4)}
  have hE_eq : lpEdges x₀ 0 4 = E₅ := by
    ext e
    simp only [lpEdges, mem_sdiff, supportEdges, mem_filter, mem_singleton]
    constructor
    · rintro ⟨⟨_, hne⟩, hne0⟩
      have hmem : e ∈ cycle5Edges := by
        by_contra hnot; exact hne (by simp [x₀, hnot])
      clear hne x₀ hsum hx₀
      revert e hmem hne0
      decide
    · intro he
      have h1 : e ∈ completeEdges (Fin 5) := by clear x₀ hsum hx₀; revert e he; decide
      have h2 : e ∈ cycle5Edges := by clear x₀ hsum hx₀; revert e he; decide
      have h3 : e ≠ s(0, 4) := by clear x₀ hsum hx₀; revert e he; decide
      exact ⟨⟨h1, by simp [x₀, h2]⟩, h3⟩
  have hsub5 : E₅ ⊆ cycle5Edges := by decide
  have hsumE : ∀ F : Finset (Sym2 (Fin 5)), F ⊆ E₅ → ∑ e ∈ F, x₀ e = (F.card : ℝ) := by
    intro F hF
    trans ∑ _e ∈ F, (1 : ℝ)
    · refine sum_congr rfl fun e he => ?_
      simp only [x₀, hsub5 (hF he), ↓reduceIte]
    · simp
  let ℋ : Finset (Finset (Fin 5)) := {{1}, {2}, {3}, {1, 2, 3}}
  let H : Hierarchy x₀ 0 4 0 := {
    cuts := ℋ
    laminar := by unfold IsLaminar; decide
    nonempty := by decide
    u₀_not_mem := by decide
    v₀_not_mem := by decide
    nearMinCut := fun S hS => by
      unfold IsNearMinCut
      rw [hE_eq, hsumE _ (cut_subset _ _)]
      have hle : (cut E₅ S).card ≤ 2 := by
        clear x₀ hsum hx₀ hE_eq hsumE; revert S hS; decide
      have hleR : ((cut E₅ S).card : ℝ) ≤ 2 := by exact_mod_cast hle
      linarith
    root_mem := by decide
    singleton_mem := by decide
    polygonCuts := ∅
    polygonCuts_subset := empty_subset _
    two_children_isPolygon := by decide
    polyOrder := fun _ => []
    polyOrder_nodup := fun _ h => absurd h (notMem_empty _)
    polyOrder_toFinset := fun _ h => absurd h (notMem_empty _)
    polyOrder_two_le_length := fun _ h => absurd h (notMem_empty _)
    poly_A_ge := fun _ h => absurd h (notMem_empty _)
    poly_B_ge := fun _ h => absurd h (notMem_empty _)
    poly_adj_ge := fun _ h => absurd h (notMem_empty _)
    poly_C_le := fun _ h => absurd h (notMem_empty _)
  }
  refine ⟨x₀, H, {1, 2, 3}, hx₀, by simp only [x₀, he0, ↓reduceIte],
    ⟨by change ({1, 2, 3} : Finset (Fin 5)) ∈ ℋ; decide, notMem_empty _⟩,
    by decide, by change (laminarChildren ℋ {1, 2, 3}).card = 3; decide, ?_⟩
  -- No top bundle in {1, 2, 3} is a half edge (every bundle weight is a natural number 0 or 1)
  have hnotbad : ∀ u ∈ H.children {1, 2, 3}, ∀ v ∈ H.children {1, 2, 3}, u ≠ v →
      ¬ IsBadTopBundle H μ (1 / 5000) u v := by
    intro u hu v hv huv hbad
    have hhalf : IsHalfEdge H (1 / 5000) u v := (isBadTopBundle_iff H μ (1 / 5000) u v).mp hbad |>.1
    unfold IsHalfEdge Hierarchy.bundleWeight Hierarchy.topBundle Hierarchy.E at hhalf
    rw [hE_eq, hsumE _ (edgesBetween_subset _ _ _)] at hhalf
    have habs := abs_le.mp hhalf
    have hcard_int : ∀ n : ℕ, ¬ (1 / 2 - 1 / 5000 ≤ (n : ℝ) ∧ (n : ℝ) ≤ 1 / 2 + 1 / 5000) := by
      intro n ⟨hlo, hhi⟩
      rcases n with _ | n
      · norm_num at hlo
      · have h1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
        linarith
    exact hcard_int (edgesBetween E₅ u v).card ⟨by linarith, by linarith⟩
  exact ⟨fun u hu v hv huv hbad => absurd hbad (hnotbad u hu v hv huv),
    fun u hu v₁ hv₁ _ _ huv₁ _ hbad₁ _ => absurd hbad₁ (hnotbad u hu v₁ hv₁ huv₁)⟩

end MetricTSP

end -- public section
