module

public import MetricTSP.Cited.StronglyRayleigh

import MetricTSP.Cited.Proofs.BridgeSR
import MetricTSP.Cited.Proofs.BridgeTrees
import MetricTSP.Cited.Proofs.Hurwitz
import TSPGap.TreeStability

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Proof of `LambdaUniformIsSR`

Proves `lambdaUniformIsSR : LambdaUniformIsSR` (Section 2.4, `preliminaries.tex:212`, `[BBL09]`):
every `λ`-uniform spanning tree distribution on a loopless graph `(V, E)` is strongly Rayleigh.

Given `λ : Sym2 V → ℝ` with `λ ≥ 0` on `E` and positive partition function `Z > 0`, we perturb
`λ_n(a) = λ(a) + (n + 1)⁻¹` for `a ∈ E` and `(n + 1)⁻¹` for `a ∉ E`. Each perturbed `λ_n`-uniform
distribution on the complete graph `K_V` is strongly Rayleigh by
`TSPGap.isRealStable_weightedSpanningTree`, and converges pointwise to `lambdaUniform E λ` as
`n → ∞`, so `srLimitClosed` yields `IsStronglyRayleigh (lambdaUniform E λ)`.
-/

@[expose] public section

namespace MetricTSP

open Finset Filter Topology

/-- Section 2.4 (`preliminaries.tex:212`), `[BBL09]`: every `λ`-uniform spanning tree distribution
on a loopless graph `(V, E)` is strongly Rayleigh. -/
theorem lambdaUniformIsSR : LambdaUniformIsSR := by
  intro V _ _ E μ hE hlam_u
  classical
  have hμ_prob : IsProbMeasure μ := (isLambdaUniform_isSpanningTreeDist hlam_u).1
  rcases hlam_u with ⟨lam, hlam_nn, hZ_pos, rfl⟩
  -- Since `Z > 0`, there is at least one spanning tree in `E`, so `V` is nonempty.
  have htrees_ne : (spanningTrees E).Nonempty := by
    by_contra hemp
    rw [not_nonempty_iff_eq_empty] at hemp
    rw [hemp, sum_empty] at hZ_pos
    exact lt_irrefl 0 hZ_pos
  obtain ⟨T₀, hT₀_mem⟩ := htrees_ne
  have hT₀ : IsSpanningTree E T₀ := (mem_filter.mp hT₀_mem).2
  have hV_ne : Nonempty V := hT₀.2.1.nonempty
  have hV_pos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr hV_ne
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hV_pos.ne'
  let eqV : V ≃ Fin (k + 1) := Fintype.equivFinOfCardEq hk
  -- Perturbed strictly positive weights on all of `Sym2 V`.
  let lamN : ℕ → Sym2 V → ℝ := fun n a =>
    if a ∈ E then lam a + ((n + 1 : ℕ) : ℝ)⁻¹ else ((n + 1 : ℕ) : ℝ)⁻¹
  have hlamN_pos : ∀ n a, 0 < lamN n a := by
    intro n a
    dsimp only [lamN]
    have hinv : (0 : ℝ) < ((n + 1 : ℕ) : ℝ)⁻¹ := by positivity
    split_ifs with ha
    · linarith [hlam_nn a ha]
    · exact hinv
  have hE_sub : E ⊆ completeEdges V := fun a ha => mem_filter.mpr ⟨mem_univ a, hE a ha⟩
  have hT₀_comp : T₀ ∈ spanningTrees (completeEdges V) := by
    rw [spanningTrees, mem_filter, mem_powerset]
    exact ⟨hT₀.1.trans hE_sub, hT₀.1.trans hE_sub, hT₀.2⟩
  have hZN_pos : ∀ n, 0 < ∑ T ∈ spanningTrees (completeEdges V), treeWeight (lamN n) T := by
    intro n
    refine sum_pos' (fun T _ => prod_nonneg fun a _ => (hlamN_pos n a).le) ?_
    exact ⟨T₀, hT₀_comp, prod_pos fun a _ => hlamN_pos n a⟩
  let seq : ℕ → Finset (Sym2 V) → ℝ := fun n => lambdaUniform (completeEdges V) (lamN n)
  have hseq_prob : ∀ n, IsProbMeasure (seq n) := fun n =>
    (isLambdaUniform_isSpanningTreeDist
      ⟨lamN n, fun a _ => (hlamN_pos n a).le, hZN_pos n, rfl⟩).1
  have hseq_SR : ∀ n, IsStronglyRayleigh (seq n) := by
    intro n
    let lam' : Sym2 (Fin (k + 1)) → ℝ := fun a => lamN n ((sym2Equiv eqV).symm a)
    have hlam'_pos : ∀ a, 0 < lam' a := fun a => hlamN_pos n _
    have hst' := TSPGap.isRealStable_weightedSpanningTree k hlam'_pos
    rw [← isStronglyRayleigh_iff_isRealStable] at hst'
    -- Pull back along `eqV` to `w T = if IsSpanningTree (completeEdges V) T then treeWeight (lamN n) T else 0`.
    let w : Finset (Sym2 V) → ℝ :=
      fun T => if IsSpanningTree (completeEdges V) T then treeWeight (lamN n) T else 0
    have hw_SR : IsStronglyRayleigh w := by
      intro z hz
      let z' : Sym2 (Fin (k + 1)) → ℂ := fun a => z ((sym2Equiv eqV).symm a)
      have hz' : ∀ a, 0 < (z' a).im := fun a => hz _
      have hne := hst' z' hz'
      have hgen_eq : genPoly w z =
          genPoly (fun T' => if TSPGap.IsSpanningTree (k + 1) T' then ∏ a ∈ T', lam' a else 0) z' := by
        unfold genPoly
        refine sum_bij (fun T _ => edgeSetEquiv eqV T)
          (fun _ _ => mem_univ _)
          (fun _ _ _ _ h => (edgeSetEquiv eqV).injective h)
          (fun T' _ => ⟨(edgeSetEquiv eqV).symm T', mem_univ _, by simp⟩)
          (fun T _ => ?_)
        dsimp only [w]
        have hst_iff := isSpanningTree_complete_iff_tspGap eqV T
        have hprod_z : ∏ a ∈ edgeSetEquiv eqV T, z' a = ∏ a ∈ T, z a := by
          unfold edgeSetEquiv
          simp only [Equiv.coe_fn_mk, Finset.prod_map, Equiv.coe_toEmbedding]
          refine prod_congr rfl fun a _ => by simp [z']
        have hprod_lam : ∏ a ∈ edgeSetEquiv eqV T, lam' a = treeWeight (lamN n) T := by
          unfold edgeSetEquiv treeWeight
          simp only [Equiv.coe_fn_mk, Finset.prod_map, Equiv.coe_toEmbedding]
          refine prod_congr rfl fun a _ => by simp [lam']
        rw [hprod_z, hprod_lam]
        by_cases hT : IsSpanningTree (completeEdges V) T
        · simp [hT, hst_iff.mp hT]
        · simp [hT, mt hst_iff.mpr hT]
      rw [hgen_eq]
      exact hne
    have hseq_eq : seq n = fun T =>
        (∑ T' ∈ spanningTrees (completeEdges V), treeWeight (lamN n) T')⁻¹ * w T := by
      funext T
      simp only [seq, lambdaUniform, w]
      split_ifs <;> ring
    rw [hseq_eq]
    intro z hz
    have hmul : genPoly (fun T =>
        (∑ T' ∈ spanningTrees (completeEdges V), treeWeight (lamN n) T')⁻¹ * w T) z =
        (((∑ T' ∈ spanningTrees (completeEdges V), treeWeight (lamN n) T')⁻¹ : ℝ) : ℂ) *
          genPoly w z := by
      unfold genPoly
      rw [mul_sum]
      exact sum_congr rfl fun T _ => by rw [Complex.ofReal_mul, mul_assoc]
    rw [hmul]
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (inv_ne_zero (hZN_pos n).ne')) (hw_SR z hz)
  -- Pointwise convergence `seq n T → lambdaUniform E lam T`.
  have hlamN_lim : ∀ a, Tendsto (fun n => lamN n a) atTop (nhds (if a ∈ E then lam a else 0)) := by
    intro a
    have hinv : Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ)⁻¹) atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
    dsimp only [lamN]
    by_cases ha : a ∈ E
    · simp only [ha, ↓reduceIte]
      simpa [add_zero] using tendsto_const_nhds.add hinv
    · simp only [ha, ↓reduceIte]
      exact hinv
  have hwt_lim : ∀ T : Finset (Sym2 V),
      Tendsto (fun n => treeWeight (lamN n) T) atTop
        (nhds (if T ⊆ E then treeWeight lam T else 0)) := by
    intro T
    have hprod : Tendsto (fun n => ∏ a ∈ T, lamN n a) atTop
        (nhds (∏ a ∈ T, if a ∈ E then lam a else 0)) :=
      tendsto_finsetProd T fun a _ => hlamN_lim a
    have hval : ∏ a ∈ T, (if a ∈ E then lam a else 0) = if T ⊆ E then treeWeight lam T else 0 := by
      by_cases hTE : T ⊆ E
      · simp only [hTE, ↓reduceIte, treeWeight]
        exact prod_congr rfl fun a ha => by simp [hTE ha]
      · simp only [hTE, ↓reduceIte]
        rw [Finset.not_subset] at hTE
        obtain ⟨a, haT, haE⟩ := hTE
        exact prod_eq_zero haT (by simp [haE])
    rwa [hval] at hprod
  have hZN_lim : Tendsto (fun n => ∑ T ∈ spanningTrees (completeEdges V), treeWeight (lamN n) T)
      atTop (nhds (∑ T ∈ spanningTrees E, treeWeight lam T)) := by
    have hsum := tendsto_finsetSum (spanningTrees (completeEdges V)) fun T _ => hwt_lim T
    have hval : ∑ T ∈ spanningTrees (completeEdges V), (if T ⊆ E then treeWeight lam T else 0) =
        ∑ T ∈ spanningTrees E, treeWeight lam T := by
      rw [← sum_filter]
      congr 1
      ext T
      simp only [mem_filter, spanningTrees, mem_powerset, IsSpanningTree]
      constructor
      · rintro ⟨⟨_, _, htree⟩, hTE⟩
        exact ⟨hTE, hTE, htree⟩
      · rintro ⟨hTE, _, htree⟩
        exact ⟨⟨hTE.trans hE_sub, hTE.trans hE_sub, htree⟩, hTE⟩
    rwa [hval] at hsum
  have hseq_lim : ∀ T, Tendsto (fun n => seq n T) atTop (nhds (lambdaUniform E lam T)) := by
    intro T
    dsimp only [seq, lambdaUniform]
    by_cases hTE : IsSpanningTree E T
    · have hTc : IsSpanningTree (completeEdges V) T := ⟨hTE.1.trans hE_sub, hTE.2⟩
      simp only [hTc, hTE, ↓reduceIte]
      have hwt := hwt_lim T
      simp only [hTE.1, ↓reduceIte] at hwt
      exact hwt.div hZN_lim hZ_pos.ne'
    · simp only [hTE, ↓reduceIte]
      by_cases hTc : IsSpanningTree (completeEdges V) T
      · simp only [hTc, ↓reduceIte]
        have hnotE : ¬ T ⊆ E := fun hsub => hTE ⟨hsub, hTc.2⟩
        have hwt := hwt_lim T
        simp only [hnotE, ↓reduceIte] at hwt
        have hdiv := hwt.div hZN_lim hZ_pos.ne'
        rw [zero_div] at hdiv
        exact hdiv
      · simp only [hTc, ↓reduceIte]
        exact tendsto_const_nhds
  exact srLimitClosed (Sym2 V) seq (lambdaUniform E lam) hμ_prob hseq_prob hseq_SR hseq_lim

end MetricTSP
