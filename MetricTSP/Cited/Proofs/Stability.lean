module

public import MetricTSP.Cited.MaxEntropyAlgorithm

import MetricTSP.Cited.Proofs.MaxEntropy
import MetricTSP.Cited.Proofs.StabilityKL
import MetricTSP.Cited.Proofs.StabilityDual
import MetricTSP.Cited.StronglyRayleigh
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Sym.Sym2
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Proof of `[SV19, Theorem 10]` (`SV19_Theorem_10_Statement`)

Proves `sv19_theorem_10 : SV19_Theorem_10_Statement`, establishing stability of maximum-entropy
spanning tree distributions with respect to `ℓ₁` perturbations of edge marginals:
if `μ` is the maximum-entropy spanning tree distribution with marginals `x`, `λ > 0` on `E`, and
`∑_{e ∈ E} |P_{μ_λ}[e ∈ T] - x_e| ≤ ε`, then
`∑_T |μ_λ(T) - μ(T)| ≤ √(2 (δ₀ + 4 R ε)) + √(2 δ₀)`
for `δ₀ = ε² / (8 (n - 1))` and `R = m √m ((n - 2) log n + log (2 m / δ₀))`.

The proof combines:
1. `exists_near_optimal_dual` (from `maxEntropyIsLimitOfLambdaUniform` and `kl_eq_h_sub_entropy`),
2. `exists_bounded_near_optimal_dual` (greedy truncation of dual variables),
3. `log_card_spanningTrees_le` (elementary bound on `log |spanningTrees E|`),
4. `kl_eq_h_sub_entropy`, `entropy_le_dualObj`, and `pinsker_finite`.
-/

@[expose] public section

namespace MetricTSP

open Finset Filter Topology

/-! ### Near-optimal duals for maximum-entropy distributions -/

/-- For any maximum-entropy spanning tree distribution `μ` with marginals `x` on a loopless graph
`(V, E)` and any `η > 0`, there exists a dual vector `y : Sym2 V → ℝ` with
`dualObj E x y ≤ entropy μ + η`. -/
private theorem exists_near_optimal_dual {V : Type} [Fintype V] [DecidableEq V]
    {E : Finset (Sym2 V)} {x : Sym2 V → ℝ} {μ : Finset (Sym2 V) → ℝ}
    (hE : ∀ e ∈ E, ¬ e.IsDiag) (hmax : IsMaxEntropyDist E x μ) {η : ℝ} (hη : 0 < η) :
    ∃ y : Sym2 V → ℝ, dualObj E x y ≤ entropy μ + η := by
  classical
  obtain ⟨seq, hseq_lam, hseq_lim⟩ := maxEntropyIsLimitOfLambdaUniform V E x μ hE hmax
  -- Perturb each `λ_k ≥ 0` to `λ_k + t_k > 0` so `expTreeDist E y_k` stays within `1/(k+1)` of `seq k`.
  have hpert : ∀ k : ℕ, ∃ y : Sym2 V → ℝ,
      ∀ T : Finset (Sym2 V), |expTreeDist E y T - seq k T| < 1 / ((k + 1 : ℕ) : ℝ) := by
    intro k
    obtain ⟨lam_k, hlam_nn, hZ_pos, hseq_eq⟩ := hseq_lam k
    let f : ℝ → Finset (Sym2 V) → ℝ := fun t => lambdaUniform E (fun e => lam_k e + t)
    have hcont_wt : ∀ T : Finset (Sym2 V),
        Continuous (fun t : ℝ => treeWeight (fun e => lam_k e + t) T) := fun T => by
      unfold treeWeight
      exact continuous_finsetProd T fun e _ => continuous_const.add continuous_id
    have hcont_Z : Continuous (fun t : ℝ => ∑ T' ∈ spanningTrees E, treeWeight (fun e => lam_k e + t) T') :=
      continuous_finsetSum _ fun T' _ => hcont_wt T'
    have hZ0 : (∑ T' ∈ spanningTrees E, treeWeight (fun e => lam_k e + (0 : ℝ)) T') ≠ 0 := by
      simpa using hZ_pos.ne'
    have hcont_f : ∀ T : Finset (Sym2 V), Tendsto (fun t : ℝ => f t T) (nhds 0) (nhds (seq k T)) := by
      intro T
      rw [hseq_eq]
      unfold f lambdaUniform
      by_cases hT : IsSpanningTree E T
      · simp only [hT, ↓reduceIte]
        have h1 : Tendsto
            (fun t : ℝ => treeWeight (fun e => lam_k e + t) T /
              ∑ T' ∈ spanningTrees E, treeWeight (fun e => lam_k e + t) T')
            (nhds 0)
            (nhds (treeWeight (fun e => lam_k e + (0 : ℝ)) T /
              ∑ T' ∈ spanningTrees E, treeWeight (fun e => lam_k e + (0 : ℝ)) T')) :=
          ((hcont_wt T).tendsto 0).div (hcont_Z.tendsto 0) hZ0
        simpa only [add_zero] using h1
      · simp only [hT, ↓reduceIte]
        exact tendsto_const_nhds
    have hpos_eps : (0 : ℝ) < 1 / ((k + 1 : ℕ) : ℝ) := by positivity
    have hev_all : ∀ᶠ t : ℝ in nhds 0,
        ∀ T : Finset (Sym2 V), |f t T - seq k T| < 1 / ((k + 1 : ℕ) : ℝ) := by
      rw [Filter.eventually_all]
      intro T
      have h := (Metric.tendsto_nhds.mp (hcont_f T)) (1 / ((k + 1 : ℕ) : ℝ)) hpos_eps
      simpa [Real.dist_eq] using h
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp hev_all
    let t : ℝ := δ / 2
    have ht_pos : 0 < t := half_pos hδ_pos
    have ht_dist : Dist.dist t 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos ht_pos]
      dsimp only [t]
      linarith
    let y : Sym2 V → ℝ := fun e => if e ∈ E then Real.log (lam_k e + t) else 0
    have hy_eq : expTreeDist E y = f t := by
      funext T
      have hwt_eq : ∀ T' ∈ spanningTrees E,
          treeWeight (fun e => Real.exp (y e)) T' = treeWeight (fun e => lam_k e + t) T' := by
        intro T' hT'
        have hTE : T' ⊆ E := (mem_filter.mp hT').2.1
        unfold treeWeight
        refine prod_congr rfl fun e he => ?_
        have heE : e ∈ E := hTE he
        have hpos_e : 0 < lam_k e + t := by linarith [hlam_nn e heE]
        simp only [y, heE, ↓reduceIte, Real.exp_log hpos_e]
      unfold expTreeDist f lambdaUniform
      by_cases hT : IsSpanningTree E T
      · have hT_mem : T ∈ spanningTrees E := mem_filter.mpr ⟨mem_powerset.mpr hT.1, hT⟩
        simp only [hT, ↓reduceIte, hwt_eq T hT_mem, sum_congr rfl hwt_eq]
      · simp [hT]
    refine ⟨y, fun T => ?_⟩
    rw [hy_eq]
    exact hδ ht_dist T
  choose ySeq hySeq using hpert
  -- Show `expTreeDist E (ySeq k) T → μ T` pointwise for every `T`.
  have hq_lim : ∀ T : Finset (Sym2 V),
      Tendsto (fun k => expTreeDist E (ySeq k) T) atTop (nhds (μ T)) := by
    intro T
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp (hseq_lim T) (ε / 2) (half_pos hε)
    obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)) (ε / 2) (half_pos hε)
    refine ⟨max N₁ N₂, fun k hk => ?_⟩
    have h1 := hN₁ k (le_trans (le_max_left _ _) hk)
    have h2 := hN₂ k (le_trans (le_max_right _ _) hk)
    have h3 := hySeq k T
    rw [Real.dist_eq] at h1 ⊢
    rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)] at h2
    have htri : |expTreeDist E (ySeq k) T - μ T| ≤
        |expTreeDist E (ySeq k) T - seq k T| + |seq k T - μ T| := by
      have := abs_add_le (expTreeDist E (ySeq k) T - seq k T) (seq k T - μ T)
      simpa using this
    have hcast : (1 : ℝ) / ((k + 1 : ℕ) : ℝ) = 1 / ((k : ℝ) + 1) := by push_cast; rfl
    linarith
  -- Hence `klDiv μ (expTreeDist E (ySeq k)) → 0`.
  have hkl_lim : Tendsto (fun k => klDiv μ (expTreeDist E (ySeq k))) atTop (nhds 0) := by
    unfold klDiv
    have hzero : (0 : ℝ) = ∑ _T : Finset (Sym2 V), (0 : ℝ) := by simp
    rw [hzero]
    refine tendsto_finsetSum _ fun T _ => ?_
    by_cases hμ0 : μ T = 0
    · simp only [hμ0, zero_mul]
      exact tendsto_const_nhds
    · have hμ_pos : 0 < μ T := lt_of_le_of_ne (hmax.1.1.1 T) (Ne.symm hμ0)
      have hdiv : Tendsto (fun k => μ T / expTreeDist E (ySeq k) T) atTop (nhds 1) := by
        have h : Tendsto (fun k => μ T / expTreeDist E (ySeq k) T) atTop (nhds (μ T / μ T)) :=
          tendsto_const_nhds.div (hq_lim T) hμ_pos.ne'
        rwa [div_self hμ_pos.ne'] at h
      have hlog : Tendsto (fun k => Real.log (μ T / expTreeDist E (ySeq k) T)) atTop (nhds 0) := by
        have h := (Real.continuousAt_log one_ne_zero).tendsto.comp hdiv
        simpa [Function.comp_def, Real.log_one] using h
      have hmul : Tendsto (fun k => μ T * Real.log (μ T / expTreeDist E (ySeq k) T)) atTop
          (nhds (μ T * 0)) :=
        tendsto_const_nhds.mul hlog
      simpa only [mul_zero] using hmul
  have hev : ∀ᶠ k in atTop, klDiv μ (expTreeDist E (ySeq k)) < η :=
    (tendsto_order.mp hkl_lim).2 η hη
  obtain ⟨k, hk⟩ := hev.exists
  refine ⟨ySeq k, ?_⟩
  have hkl_eq := kl_eq_h_sub_entropy (y := ySeq k) hmax.1 hmax.2.1
  linarith

/-! ### Spanning tree count bound -/

private theorem card_completeEdges_le {V : Type*} [Fintype V] [DecidableEq V] :
    2 * (completeEdges V).card = Fintype.card V * (Fintype.card V - 1) := by
  classical
  have hsym2 : Fintype.card (Sym2 V) = Fintype.card V * (Fintype.card V + 1) / 2 := by
    rw [Sym2.card, Nat.choose_two_right, Nat.add_sub_cancel]
    ring_nf
  have hdiag : (univ.filter (fun e : Sym2 V => e.IsDiag)).card = Fintype.card V := by
    have hEq : univ.filter (fun e : Sym2 V => e.IsDiag) = univ.image Sym2.diag := by
      ext e
      induction e using Sym2.ind with
      | _ u v =>
        simp only [mem_filter, mem_univ, true_and, mem_image, Sym2.mk_isDiag_iff]
        exact ⟨fun h => ⟨u, by subst h; rfl⟩, by
          rintro ⟨w, hw⟩
          rcases Sym2.eq_iff.mp hw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl⟩
    rw [hEq, card_image_of_injective _ Sym2.diag_injective, card_univ]
  have hsum : (completeEdges V).card + (univ.filter (fun e : Sym2 V => e.IsDiag)).card =
      Fintype.card (Sym2 V) := by
    unfold completeEdges
    rw [add_comm, card_filter_add_card_filter_not, card_univ]
  have heven : 2 ∣ Fintype.card V * (Fintype.card V + 1) := by
    rcases Nat.even_or_odd (Fintype.card V) with ⟨r, hr⟩ | ⟨r, hr⟩
    · exact ⟨r * (Fintype.card V + 1), by rw [hr]; ring⟩
    · exact ⟨Fintype.card V * (r + 1), by rw [hr]; ring⟩
  have h2 : 2 * Fintype.card (Sym2 V) = Fintype.card V * (Fintype.card V + 1) := by
    rw [hsym2, Nat.mul_div_cancel' heven]
  cases hc : Fintype.card V with
  | zero =>
    rw [hc] at hdiag h2
    omega
  | succ k =>
    rw [hc] at hdiag h2
    have hmul : (k + 1) * (k + 1 + 1) = (k + 1) * k + 2 * (k + 1) := by ring
    simp only [Nat.add_sub_cancel]
    omega

private theorem nat_choose_le_pow (a b : ℕ) : a.choose b ≤ a ^ b := by
  have h1 : a.descFactorial b = b.factorial * a.choose b := Nat.descFactorial_eq_factorial_mul_choose a b
  have h2 : a.descFactorial b ≤ a ^ b := Nat.descFactorial_le_pow a b
  have h3 : 1 ≤ b.factorial := Nat.factorial_pos b
  nlinarith

private theorem log_card_spanningTrees_le {V : Type*} [Fintype V] [DecidableEq V]
    {E : Finset (Sym2 V)} (hn : 3 ≤ Fintype.card V) (hE : ∀ e ∈ E, ¬ e.IsDiag)
    (hΩ : (spanningTrees E).Nonempty) :
    let n : ℝ := (Fintype.card V : ℝ)
    let m : ℝ := (E.card : ℝ)
    Real.log ((spanningTrees E).card : ℝ) ≤ 2 * Real.sqrt m * (n - 2) * Real.log n := by
  classical
  intro n m
  have hsub_comp : E ⊆ completeEdges V := fun e he =>
    mem_filter.mpr ⟨mem_univ e, hE e he⟩
  have hcomp_card := card_completeEdges_le (V := V)
  have hm_ub_nat : 2 * E.card ≤ Fintype.card V * (Fintype.card V - 1) := by
    have := card_le_card hsub_comp
    omega
  obtain ⟨T₀, hT₀⟩ := hΩ
  have hT₀_tree : IsSpanningTree E T₀ := (mem_filter.mp hT₀).2
  have hm_lb_nat : Fintype.card V - 1 ≤ E.card := by
    have h1 := isSpanningTree_card hE hT₀_tree
    have h2 := card_le_card hT₀_tree.1
    omega
  have hΩ_sub : spanningTrees E ⊆ E.powersetCard (Fintype.card V - 1) := by
    intro T hT
    have htree : IsSpanningTree E T := (mem_filter.mp hT).2
    exact mem_powersetCard.mpr ⟨htree.1, isSpanningTree_card hE htree⟩
  have hΩ_choose : (spanningTrees E).card ≤ E.card.choose (Fintype.card V - 1) := by
    have := card_le_card hΩ_sub
    rwa [card_powersetCard] at this
  have hΩ_pos : 0 < ((spanningTrees E).card : ℝ) := by
    exact_mod_cast card_pos.mpr ⟨T₀, hT₀⟩
  have hm_ge2 : (2 : ℝ) ≤ m := by
    dsimp only [m]
    have : 2 ≤ E.card := by omega
    exact_mod_cast this
  have hsqrt_ge1 : 1 ≤ Real.sqrt m := by
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ Real.sqrt m := Real.sqrt_le_sqrt (by linarith)
  have hn_ge3 : (3 : ℝ) ≤ n := by dsimp only [n]; exact_mod_cast hn
  have hlogn_nn : 0 ≤ Real.log n := Real.log_nonneg (by linarith)
  by_cases hn3 : Fintype.card V = 3
  · have hm_le3 : E.card ≤ 3 := by rw [hn3] at hm_ub_nat; omega
    have hΩ_le3 : (spanningTrees E).card ≤ 3 := by
      calc (spanningTrees E).card ≤ E.card.choose 2 := by simpa [hn3] using hΩ_choose
        _ ≤ (3 : ℕ).choose 2 := Nat.choose_le_choose 2 hm_le3
        _ = 3 := by decide
    have hn_eq : n = 3 := by simp [n, hn3]
    have hlog_le : Real.log ((spanningTrees E).card : ℝ) ≤ Real.log 3 :=
      Real.log_le_log hΩ_pos (by exact_mod_cast hΩ_le3)
    rw [hn_eq]
    have hlog3_nn : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
    nlinarith
  · have hn4 : 4 ≤ Fintype.card V := by omega
    have hm_le_n2 : E.card ≤ Fintype.card V ^ 2 := by
      have : Fintype.card V * (Fintype.card V - 1) ≤ 2 * Fintype.card V ^ 2 := by
        have h1 : Fintype.card V - 1 ≤ Fintype.card V := Nat.sub_le _ _
        calc Fintype.card V * (Fintype.card V - 1)
            ≤ Fintype.card V * Fintype.card V := Nat.mul_le_mul_left _ h1
          _ = Fintype.card V ^ 2 := (sq _).symm
          _ ≤ 2 * Fintype.card V ^ 2 := Nat.le_mul_of_pos_left _ (by norm_num)
      omega
    have hΩ_pow : (spanningTrees E).card ≤ Fintype.card V ^ (2 * (Fintype.card V - 1)) := by
      calc (spanningTrees E).card
          ≤ E.card.choose (Fintype.card V - 1) := hΩ_choose
        _ ≤ E.card ^ (Fintype.card V - 1) := nat_choose_le_pow _ _
        _ ≤ (Fintype.card V ^ 2) ^ (Fintype.card V - 1) := Nat.pow_le_pow_left hm_le_n2 _
        _ = Fintype.card V ^ (2 * (Fintype.card V - 1)) := (pow_mul _ _ _).symm
    have hlog_pow : Real.log ((spanningTrees E).card : ℝ) ≤ 2 * (n - 1) * Real.log n := by
      have hcast : ((spanningTrees E).card : ℝ) ≤ n ^ (2 * (Fintype.card V - 1)) := by
        dsimp only [n]
        exact_mod_cast hΩ_pow
      calc Real.log ((spanningTrees E).card : ℝ)
          ≤ Real.log (n ^ (2 * (Fintype.card V - 1))) := Real.log_le_log hΩ_pos hcast
        _ = ((2 * (Fintype.card V - 1) : ℕ) : ℝ) * Real.log n := Real.log_pow n _
        _ = 2 * (n - 1) * Real.log n := by
            have h1 : ((Fintype.card V - 1 : ℕ) : ℝ) = n - 1 := by
              rw [Nat.cast_sub (by omega : 1 ≤ Fintype.card V)]; simp [n]
            rw [Nat.cast_mul, h1]; norm_num
    -- For `n ≥ 4` and `m ≥ n - 1 ≥ 3`, we have `n - 1 ≤ √m * (n - 2)`.
    have hn4_r : (4 : ℝ) ≤ n := by dsimp only [n]; exact_mod_cast hn4
    have hm3 : (3 : ℝ) ≤ m := by
      dsimp only [m]
      have : 3 ≤ E.card := by omega
      exact_mod_cast this
    have hsq_ineq : (n - 1) ^ 2 ≤ (Real.sqrt m * (n - 2)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by linarith)]
      have h1 : (n - 1) ^ 2 ≤ 3 * (n - 2) ^ 2 := by nlinarith
      have h2 : 3 * (n - 2) ^ 2 ≤ m * (n - 2) ^ 2 :=
        mul_le_mul_of_nonneg_right hm3 (sq_nonneg _)
      linarith
    have hlin_ineq : n - 1 ≤ Real.sqrt m * (n - 2) := by
      have hnn1 : 0 ≤ n - 1 := by linarith
      have hnn2 : 0 ≤ Real.sqrt m * (n - 2) := mul_nonneg (Real.sqrt_nonneg _) (by linarith)
      nlinarith
    calc Real.log ((spanningTrees E).card : ℝ)
        ≤ 2 * (n - 1) * Real.log n := hlog_pow
      _ ≤ 2 * (Real.sqrt m * (n - 2)) * Real.log n := by nlinarith
      _ = 2 * Real.sqrt m * (n - 2) * Real.log n := by ring

/-! ### Main stability theorem (`[SV19, Theorem 10]`) -/

/-- Proof of `[SV19, Theorem 10]` (`SV19_Theorem_10_Statement`), specialized to spanning tree
distributions of a loopless graph `(V, E)`. -/
theorem sv19_theorem_10 : SV19_Theorem_10_Statement := by
  classical
  intro V _ _ E x lam μ ε hn hE hmax hlam hε hmarg n m δ₀ R
  have hΩ : (spanningTrees E).Nonempty := spanningTrees_nonempty_of_dist hmax.1
  let y_lam : Sym2 V → ℝ := fun e => if e ∈ E then Real.log (lam e) else 0
  have hμ_lam_eq : expTreeDist E y_lam = lambdaUniform E lam := by
    funext T
    have hwt : ∀ T' ∈ spanningTrees E,
        treeWeight (fun e => Real.exp (y_lam e)) T' = treeWeight lam T' := by
      intro T' hT'
      have hTE : T' ⊆ E := (mem_filter.mp hT').2.1
      unfold treeWeight
      refine prod_congr rfl fun e he => ?_
      have heE : e ∈ E := hTE he
      simp only [y_lam, heE, ↓reduceIte, Real.exp_log (hlam e heE)]
    unfold expTreeDist lambdaUniform
    by_cases hT : IsSpanningTree E T
    · have hT_mem : T ∈ spanningTrees E := mem_filter.mpr ⟨mem_powerset.mpr hT.1, hT⟩
      simp only [hT, ↓reduceIte, hwt T hT_mem, sum_congr rfl hwt]
    · simp [hT]
  have hμ_lam_dist : IsSpanningTreeDist E (lambdaUniform E lam) :=
    hμ_lam_eq ▸ expTreeDist_isSpanningTreeDist hΩ y_lam
  -- Case 1: `2 ≤ δ₀`, where `√(2 δ₀) ≥ 2 ≥ ‖μ_λ - μ‖₁`.
  by_cases hδ_big : 2 ≤ δ₀
  · have hl1_le2 : ∑ T : Finset (Sym2 V), |lambdaUniform E lam T - μ T| ≤ 2 := by
      calc ∑ T : Finset (Sym2 V), |lambdaUniform E lam T - μ T|
          ≤ ∑ T : Finset (Sym2 V), (lambdaUniform E lam T + μ T) := by
            refine sum_le_sum fun T _ => ?_
            have h1 := abs_sub (lambdaUniform E lam T) (μ T)
            rw [abs_of_nonneg (hμ_lam_dist.1.1 T), abs_of_nonneg (hmax.1.1.1 T)] at h1
            exact h1
        _ = (∑ T : Finset (Sym2 V), lambdaUniform E lam T) + ∑ T : Finset (Sym2 V), μ T :=
            sum_add_distrib
        _ = 2 := by rw [hμ_lam_dist.1.2, hmax.1.1.2]; norm_num
    have hsqrt_ge2 : 2 ≤ Real.sqrt (2 * δ₀) := by
      calc (2 : ℝ) = Real.sqrt (2 ^ 2) := (Real.sqrt_sq (by norm_num)).symm
        _ ≤ Real.sqrt (2 * δ₀) := Real.sqrt_le_sqrt (by linarith)
    linarith [Real.sqrt_nonneg (2 * (δ₀ + 4 * R * ε))]
  -- Case 2: `0 < δ₀ < 2`.
  · push Not at hδ_big
    have ⟨T₀, hT₀⟩ := hΩ
    have hT₀_tree : IsSpanningTree E T₀ := (mem_filter.mp hT₀).2
    have hm_lb_nat : Fintype.card V - 1 ≤ E.card := by
      have h1 := isSpanningTree_card hE hT₀_tree
      have h2 := card_le_card hT₀_tree.1
      omega
    have hn_ge3 : (3 : ℝ) ≤ n := by dsimp only [n]; exact_mod_cast hn
    have hm_ge2 : (2 : ℝ) ≤ m := by
      dsimp only [m]
      have : 2 ≤ E.card := by omega
      exact_mod_cast this
    have hδ_pos : 0 < δ₀ := by
      dsimp only [δ₀]
      exact div_pos (sq_pos_of_pos hε) (by linarith)
    have hΩ_pos : (1 : ℝ) ≤ ((spanningTrees E).card : ℝ) := by
      exact_mod_cast card_pos.mpr ⟨T₀, hT₀⟩
    let θ : Sym2 V → ℝ := fun e => marginal (lambdaUniform E lam) e
    have hdual_lam : dualObj E θ y_lam = entropy (lambdaUniform E lam) := by
      have h := dualObj_expTreeDist_eq_entropy hΩ y_lam
      rwa [hμ_lam_eq] at h
    -- Truncation threshold `Δ = log(2 m |𝒯| / δ₀)`.
    set Δ : ℝ := Real.log (2 * m * ((spanningTrees E).card : ℝ) / δ₀) with hΔ_def
    have harg_gt1 : 1 < 2 * m * ((spanningTrees E).card : ℝ) / δ₀ := by
      rw [one_lt_div hδ_pos]
      nlinarith
    have hΔ_pos : 0 < Δ := Real.log_pos harg_gt1
    have htrunc_err : m * ((spanningTrees E).card : ℝ) * Real.exp (-Δ) = δ₀ / 2 := by
      rw [hΔ_def, Real.exp_neg, Real.exp_log (lt_trans zero_lt_one harg_gt1)]
      have hm_ne : m ≠ 0 := by linarith
      have hΩ_ne : ((spanningTrees E).card : ℝ) ≠ 0 := by linarith
      field_simp [hm_ne, hΩ_ne, hδ_pos.ne']
    -- Bound `m * Δ ≤ 2 * R`.
    have hmΔ_le : m * Δ ≤ 2 * R := by
      have hΔ_split : Δ = Real.log ((spanningTrees E).card : ℝ) + Real.log (2 * m / δ₀) := by
        rw [hΔ_def]
        have hrat : 2 * m * ((spanningTrees E).card : ℝ) / δ₀ =
            ((spanningTrees E).card : ℝ) * (2 * m / δ₀) := by ring
        rw [hrat, Real.log_mul (by linarith) (div_pos (by linarith) hδ_pos).ne']
      have hlog_card : Real.log ((spanningTrees E).card : ℝ) ≤
          2 * Real.sqrt m * (n - 2) * Real.log n :=
        log_card_spanningTrees_le hn hE hΩ
      have hlog_ratio_pos : 0 < Real.log (2 * m / δ₀) :=
        Real.log_pos ((one_lt_div hδ_pos).mpr (by linarith))
      have hsqrt_ge1 : 1 ≤ Real.sqrt m := by
        calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
          _ ≤ Real.sqrt m := Real.sqrt_le_sqrt (by linarith)
      have hlog_ratio_le : Real.log (2 * m / δ₀) ≤ 2 * Real.sqrt m * Real.log (2 * m / δ₀) := by
        nlinarith
      have hΔ_le : Δ ≤ 2 * Real.sqrt m * ((n - 2) * Real.log n + Real.log (2 * m / δ₀)) := by
        rw [hΔ_split]
        linarith
      have := mul_le_mul_of_nonneg_left hΔ_le (by linarith : (0 : ℝ) ≤ m)
      dsimp only [R]
      linarith
    -- For every `η > 0`, prove `‖μ_λ - μ‖₁ ≤ √(2(δ₀ + η + 4 R ε)) + √(2 δ₀)`.
    have hfor_eta : ∀ η : ℝ, 0 < η →
        ∑ T : Finset (Sym2 V), |lambdaUniform E lam T - μ T| ≤
          Real.sqrt (2 * (δ₀ + η + 4 * R * ε)) + Real.sqrt (2 * δ₀) := by
      intro η hη
      obtain ⟨y_μ, hy_μ⟩ := exists_near_optimal_dual hE hmax hη
      obtain ⟨y₁, hy₁_bd, hy₁_obj⟩ :=
        exists_bounded_near_optimal_dual hE hmax.1 hmax.2.1 y_μ hΔ_pos
      obtain ⟨y₂, hy₂_bd, hy₂_obj⟩ :=
        exists_bounded_near_optimal_dual hE hμ_lam_dist (fun _ _ => rfl) y_lam hΔ_pos
      -- Linear perturbation bounds for `y₁` and `y₂`.
      have hdiff₁ : dualObj E θ y₁ - dualObj E x y₁ ≤ m * Δ * ε := by
        have hEq : dualObj E θ y₁ - dualObj E x y₁ = ∑ e ∈ E, y₁ e * (x e - θ e) := by
          unfold dualObj
          rw [sub_sub_sub_cancel_left, ← sum_sub_distrib]
          refine sum_congr rfl fun e _ => by ring
        rw [hEq]
        calc ∑ e ∈ E, y₁ e * (x e - θ e)
            ≤ ∑ e ∈ E, |y₁ e * (x e - θ e)| := sum_le_sum fun e _ => le_abs_self _
          _ = ∑ e ∈ E, |y₁ e| * |θ e - x e| := by
              refine sum_congr rfl fun e _ => by rw [abs_mul, abs_sub_comm]
          _ ≤ ∑ e ∈ E, (m * Δ) * |θ e - x e| :=
              sum_le_sum fun e he => mul_le_mul_of_nonneg_right (hy₁_bd e he) (abs_nonneg _)
          _ = (m * Δ) * ∑ e ∈ E, |θ e - x e| := (mul_sum _ _ _).symm
          _ ≤ (m * Δ) * ε := mul_le_mul_of_nonneg_left hmarg (mul_nonneg (by linarith) hΔ_pos.le)
      have hdiff₂ : dualObj E x y₂ - dualObj E θ y₂ ≤ m * Δ * ε := by
        have hEq : dualObj E x y₂ - dualObj E θ y₂ = ∑ e ∈ E, y₂ e * (θ e - x e) := by
          unfold dualObj
          rw [sub_sub_sub_cancel_left, ← sum_sub_distrib]
          refine sum_congr rfl fun e _ => by ring
        rw [hEq]
        calc ∑ e ∈ E, y₂ e * (θ e - x e)
            ≤ ∑ e ∈ E, |y₂ e * (θ e - x e)| := sum_le_sum fun e _ => le_abs_self _
          _ = ∑ e ∈ E, |y₂ e| * |θ e - x e| :=
              sum_congr rfl fun e _ => abs_mul _ _
          _ ≤ ∑ e ∈ E, (m * Δ) * |θ e - x e| :=
              sum_le_sum fun e he => mul_le_mul_of_nonneg_right (hy₂_bd e he) (abs_nonneg _)
          _ = (m * Δ) * ∑ e ∈ E, |θ e - x e| := (mul_sum _ _ _).symm
          _ ≤ (m * Δ) * ε := mul_le_mul_of_nonneg_left hmarg (mul_nonneg (by linarith) hΔ_pos.le)
      -- Bound `klDiv μ (expTreeDist E y₂)` and `klDiv (lambdaUniform E lam) (expTreeDist E y₂)`.
      have hent_lam_le : entropy (lambdaUniform E lam) ≤ dualObj E θ y₁ :=
        entropy_le_dualObj hμ_lam_dist (fun _ _ => rfl)
      have hkl₁ : klDiv μ (expTreeDist E y₂) ≤ δ₀ + η + 4 * R * ε := by
        rw [kl_eq_h_sub_entropy hmax.1 hmax.2.1]
        have h2mΔε : 2 * (m * Δ * ε) ≤ 4 * R * ε := by
          have := mul_le_mul_of_nonneg_right hmΔ_le hε.le
          linarith
        linarith [htrunc_err, hy_μ, hy₁_obj, hy₂_obj, hdual_lam, hdiff₁, hdiff₂, hent_lam_le]
      have hkl₂ : klDiv (lambdaUniform E lam) (expTreeDist E y₂) ≤ δ₀ := by
        rw [kl_eq_h_sub_entropy hμ_lam_dist (fun _ _ => rfl)]
        linarith [htrunc_err, hy₂_obj, hdual_lam, hδ_pos]
      -- Apply Pinsker's inequality and the triangle inequality.
      have hqy₂ := expTreeDist_isSpanningTreeDist hΩ y₂
      have hpinsk₁ : ∑ T : Finset (Sym2 V), |μ T - expTreeDist E y₂ T| ≤
          Real.sqrt (2 * klDiv μ (expTreeDist E y₂)) :=
        pinsker_finite hmax.1.1.1 hmax.1.1.2 hqy₂.1.1 hqy₂.1.2 fun T hne => by
          have hT := hmax.1.2 T hne
          exact expTreeDist_pos_of_mem hΩ y₂ (mem_filter.mpr ⟨mem_powerset.mpr hT.1, hT⟩)
      have hpinsk₂ : ∑ T : Finset (Sym2 V), |lambdaUniform E lam T - expTreeDist E y₂ T| ≤
          Real.sqrt (2 * klDiv (lambdaUniform E lam) (expTreeDist E y₂)) :=
        pinsker_finite hμ_lam_dist.1.1 hμ_lam_dist.1.2 hqy₂.1.1 hqy₂.1.2 fun T hne => by
          have hT := hμ_lam_dist.2 T hne
          exact expTreeDist_pos_of_mem hΩ y₂ (mem_filter.mpr ⟨mem_powerset.mpr hT.1, hT⟩)
      have htri : ∑ T : Finset (Sym2 V), |lambdaUniform E lam T - μ T| ≤
          (∑ T : Finset (Sym2 V), |μ T - expTreeDist E y₂ T|) +
            ∑ T : Finset (Sym2 V), |lambdaUniform E lam T - expTreeDist E y₂ T| := by
        rw [← sum_add_distrib]
        refine sum_le_sum fun T _ => ?_
        have h1 := abs_sub_le (lambdaUniform E lam T) (expTreeDist E y₂ T) (μ T)
        rw [abs_sub_comm (expTreeDist E y₂ T) (μ T)] at h1
        linarith
      have hs1 : Real.sqrt (2 * klDiv μ (expTreeDist E y₂)) ≤
          Real.sqrt (2 * (δ₀ + η + 4 * R * ε)) :=
        Real.sqrt_le_sqrt (by linarith)
      have hs2 : Real.sqrt (2 * klDiv (lambdaUniform E lam) (expTreeDist E y₂)) ≤
          Real.sqrt (2 * δ₀) :=
        Real.sqrt_le_sqrt (by linarith)
      linarith
    -- Pass to the limit `η = 1 / (k + 1) → 0`.
    have hlim_rhs : Tendsto
        (fun k : ℕ => Real.sqrt (2 * (δ₀ + 1 / ((k : ℝ) + 1) + 4 * R * ε)) + Real.sqrt (2 * δ₀))
        atTop (nhds (Real.sqrt (2 * (δ₀ + 4 * R * ε)) + Real.sqrt (2 * δ₀))) := by
      have hinv : Tendsto (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 1)) atTop (nhds 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      have hinner : Tendsto (fun k : ℕ => 2 * (δ₀ + 1 / ((k : ℝ) + 1) + 4 * R * ε)) atTop
          (nhds (2 * (δ₀ + 4 * R * ε))) := by
        have h1 : Tendsto (fun k : ℕ => 2 * (δ₀ + 1 / ((k : ℝ) + 1) + 4 * R * ε)) atTop
            (nhds (2 * (δ₀ + 0 + 4 * R * ε))) :=
          ((tendsto_const_nhds.add hinv).add tendsto_const_nhds).const_mul 2
        simpa only [add_zero] using h1
      exact ((Real.continuous_sqrt.tendsto _).comp hinner).add tendsto_const_nhds
    exact ge_of_tendsto' hlim_rhs fun k => hfor_eta (1 / ((k : ℝ) + 1)) (by positivity)

end MetricTSP
