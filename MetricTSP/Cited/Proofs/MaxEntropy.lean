module

public import MetricTSP.Cited.MaxEntropy

import MetricTSP.Cited.Proofs.BridgeTrees
import MetricTSP.Cited.Proofs.Hurwitz
import MetricTSP.Cited.Proofs.LambdaUniform
import TSPGap.EdmondsTree
import TSPGap.ExpFamilyLimit

import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Topology.Compactness.Compact

/-!
# Proofs of maximum-entropy spanning tree distribution interfaces

Proves the remaining interfaces from `MetricTSP/Cited/MaxEntropy.lean`:
* `maxEntropyExists : MaxEntropyExists` — existence of a maximum-entropy spanning tree
  distribution with marginals `x ∈ P_{ST}(G)`, proved via Edmonds' theorem
  (`TSPGap.exists_treeDist_of_inTreePolytope`) and compactness of the feasible polytope.
* `maxEntropyIsLimitOfLambdaUniform : MaxEntropyIsLimitOfLambdaUniform` — every maximum-entropy
  spanning tree distribution is a pointwise limit of `λ`-uniform spanning tree distributions,
  proved via the penalized exponential family (`TSPGap.ExpFamily`), the Gibbs entropy inequality,
  and uniqueness (`isMaxEntropyDist_unique`).
* `maxEntropyIsSR : MaxEntropyIsSR` — derived via `maxEntropyIsSR_of_limit`.
-/

@[expose] public section

namespace MetricTSP

open Finset Filter Topology

private theorem continuous_entropy {ι : Type*} [Fintype ι] :
    Continuous (entropy (ι := ι)) := by
  unfold entropy
  refine Continuous.neg ?_
  exact continuous_finsetSum _ fun S _ => Real.continuous_mul_log.comp (continuous_apply S)

private theorem continuous_marginal {ι : Type*} [Fintype ι] [DecidableEq ι] (e : ι) :
    Continuous (fun ν : Finset ι → ℝ => marginal ν e) := by
  classical
  unfold marginal prob
  refine continuous_finsetSum _ fun S _ => ?_
  by_cases h : e ∈ S
  · simp only [h, ↓reduceIte]
    exact continuous_apply S
  · simp only [h, ↓reduceIte]
    exact continuous_const

/-! ### 1. Existence of maximum entropy distribution (`MaxEntropyExists`) -/

/-- Section 1.1, Theorem 3.1 (`[Edm70]` + compactness): for any nonempty loopless graph `(V, E)`
and `x` in its spanning-tree polytope, a maximum-entropy spanning tree distribution with marginals
`x` exists. -/
theorem maxEntropyExists : MaxEntropyExists := by
  intro V _ _ hVne E x hE hx
  classical
  -- Step 1: construct a feasible spanning-tree distribution `ν₀` with marginals `x`.
  have hex_feas : ∃ ν : Finset (Sym2 V) → ℝ, IsSpanningTreeDist E ν ∧ HasMarginals ν E x := by
    have hcard_pos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr hVne
    by_cases hcard1 : Fintype.card V = 1
    · have hsub : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp hcard1.le
      have hE_empty : E = ∅ := by
        ext a
        simp only [notMem_empty, iff_false]
        intro ha
        induction a using Sym2.ind with
        | _ u v =>
          exact hE s(u, v) ha (by rw [Subsingleton.elim u v]; exact Sym2.mk_isDiag_iff.mpr rfl)
      have htree_empty : IsSpanningTree E ∅ := by
        refine ⟨empty_subset E, (SimpleGraph.isTree_iff_connected_and_card).mpr ⟨?_, ?_⟩⟩
        · refine ⟨fun u v => ?_⟩
          rw [Subsingleton.elim u v]
        · have hedge : (SimpleGraph.fromEdgeSet ((∅ : Finset (Sym2 V)) : Set (Sym2 V))).edgeFinset =
              ∅ := by
            ext a; simp
          rw [Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card, hedge,
            Nat.card_eq_fintype_card, hcard1]
          simp
      let ν₀ : Finset (Sym2 V) → ℝ := fun T => if T = ∅ then 1 else 0
      refine ⟨ν₀, ⟨⟨fun T => by dsimp only [ν₀]; split_ifs <;> norm_num, ?_⟩, ?_⟩, ?_⟩
      · simp [ν₀]
      · intro T hT
        by_cases h0 : T = ∅
        · exact h0 ▸ htree_empty
        · exact absurd (by simp [ν₀, h0]) hT
      · intro e he
        rw [hE_empty] at he
        exact absurd he (notMem_empty e)
    · have hn : 2 ≤ Fintype.card V := by omega
      let n : ℕ := Fintype.card V
      let eqV : V ≃ Fin n := Fintype.equivFin V
      let y : Sym2 (Fin n) → ℝ :=
        fun a => if (sym2Equiv eqV).symm a ∈ E then x ((sym2Equiv eqV).symm a) else 0
      have hy : TSPGap.InTreePolytope n y := inTreePolytope_of_inSpanningTreePolytope eqV hE hx
      obtain ⟨td⟩ := TSPGap.exists_treeDist_of_inTreePolytope hn hy
      let ν₀ : Finset (Sym2 V) → ℝ := fun T => td.prob (edgeSetEquiv eqV T)
      have hν₀_prob : IsProbMeasure ν₀ := by
        refine ⟨fun T => td.prob_nonneg _, ?_⟩
        dsimp only [ν₀]
        have hbij : ∑ T : Finset (Sym2 V), td.prob (edgeSetEquiv eqV T) =
            ∑ T' : Finset (Sym2 (Fin n)), td.prob T' :=
          sum_bij (fun T _ => edgeSetEquiv eqV T)
            (fun _ _ => mem_univ _)
            (fun _ _ _ _ h => (edgeSetEquiv eqV).injective h)
            (fun T' _ => ⟨(edgeSetEquiv eqV).symm T', mem_univ _, by simp⟩)
            (fun _ _ => rfl)
        rw [hbij, td.total]
      have hmarg_all : ∀ a : Sym2 V, ¬ a.IsDiag → marginal ν₀ a = y (sym2Equiv eqV a) := by
        intro a ha_nd
        have ha' : sym2Equiv eqV a ∈ TSPGap.edgeFinset n := by
          rw [TSPGap.edgeFinset, mem_filter]
          exact ⟨mem_univ _, mt (sym2Equiv_isDiag_iff eqV a).mp ha_nd⟩
        rw [← td.marginals (sym2Equiv eqV a) ha', marginal, prob, sum_filter]
        refine sum_bij (fun T _ => edgeSetEquiv eqV T)
          (fun _ _ => mem_univ _)
          (fun _ _ _ _ h => (edgeSetEquiv eqV).injective h)
          (fun T' _ => ⟨(edgeSetEquiv eqV).symm T', mem_univ _, by simp⟩)
          (fun T _ => ?_)
        have hiff : sym2Equiv eqV a ∈ edgeSetEquiv eqV T ↔ a ∈ T := by
          rw [mem_edgeSetEquiv]; simp
        by_cases h : a ∈ T
        · simp [h, hiff.mpr h, ν₀]
        · simp [h, mt hiff.mp h]
      refine ⟨ν₀, ⟨hν₀_prob, ?_⟩, ?_⟩
      · intro T hT
        have hT_tsp : TSPGap.IsSpanningTree n (edgeSetEquiv eqV T) :=
          td.support_spanningTree _ hT
        have hT_comp : IsSpanningTree (completeEdges V) T :=
          (isSpanningTree_complete_iff_tspGap eqV T).mpr hT_tsp
        refine ⟨?_, hT_comp.2⟩
        intro a haT
        by_contra haE
        have ha_nd : ¬ a.IsDiag := (mem_filter.mp (hT_comp.1 haT)).2
        have hmarg0 : marginal ν₀ a = 0 := by
          rw [hmarg_all a ha_nd]
          simp [y, haE]
        have hpos : 0 < ν₀ T := lt_of_le_of_ne (hν₀_prob.1 T) (Ne.symm hT)
        have hle : ν₀ T ≤ marginal ν₀ a := by
          unfold marginal prob
          have hstep := single_le_sum (f := fun S : Finset (Sym2 V) => if a ∈ S then ν₀ S else 0)
            (fun S _ => by by_cases h : a ∈ S <;> simp [h, hν₀_prob.1 S]) (mem_univ T)
          simp only [haT, ↓reduceIte] at hstep
          refine le_trans hstep (le_of_eq (sum_congr rfl fun S _ => ?_))
          by_cases h : a ∈ S <;> simp [h]
        linarith
      · intro a haE
        rw [hmarg_all a (hE a haE)]
        simp [y, haE]
  -- Step 2: maximize continuous `entropy` on the compact nonempty feasible set `S`.
  let S : Set (Finset (Sym2 V) → ℝ) := { ν | IsSpanningTreeDist E ν ∧ HasMarginals ν E x }
  have hS_ne : S.Nonempty := hex_feas
  have hS_sub : S ⊆ Set.pi Set.univ (fun _ : Finset (Sym2 V) => Set.Icc (0 : ℝ) 1) := by
    intro ν hν T _
    refine ⟨hν.1.1.1 T, ?_⟩
    rw [← hν.1.1.2]
    exact single_le_sum (fun T' _ => hν.1.1.1 T') (mem_univ T)
  have hS_closed : IsClosed S := by
    have hEq : S =
        (⋂ T : Finset (Sym2 V), { ν : Finset (Sym2 V) → ℝ | 0 ≤ ν T }) ∩
        { ν : Finset (Sym2 V) → ℝ | ∑ T : Finset (Sym2 V), ν T = 1 } ∩
        (⋂ T : Finset (Sym2 V), ⋂ (_ : ¬ IsSpanningTree E T),
          { ν : Finset (Sym2 V) → ℝ | ν T = 0 }) ∩
        (⋂ e : Sym2 V, ⋂ (_ : e ∈ E), { ν : Finset (Sym2 V) → ℝ | marginal ν e = x e }) := by
      ext ν
      simp only [S, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter,
        IsSpanningTreeDist, IsProbMeasure, HasMarginals]
      constructor
      · rintro ⟨⟨⟨hnn, hsum⟩, hsupp⟩, hmarg⟩
        exact ⟨⟨⟨hnn, hsum⟩, fun T hnot => by by_contra hne; exact hnot (hsupp T hne)⟩, hmarg⟩
      · rintro ⟨⟨⟨hnn, hsum⟩, hzero⟩, hmarg⟩
        exact ⟨⟨⟨hnn, hsum⟩, fun T hne => by by_contra hnot; exact hne (hzero T hnot)⟩, hmarg⟩
    rw [hEq]
    refine (((isClosed_iInter fun T => isClosed_le continuous_const (continuous_apply T)).inter
      (isClosed_eq (continuous_finsetSum _ fun T _ => continuous_apply T) continuous_const)).inter
      (isClosed_iInter fun T => isClosed_iInter fun _ =>
        isClosed_eq (continuous_apply T) continuous_const)).inter
      (isClosed_iInter fun e => isClosed_iInter fun _ =>
        isClosed_eq (continuous_marginal e) continuous_const)
  have hS_compact : IsCompact S :=
    (isCompact_univ_pi fun _ : Finset (Sym2 V) => isCompact_Icc).of_isClosed_subset hS_closed hS_sub
  obtain ⟨μ, hμS, hμ_max⟩ :=
    hS_compact.exists_isMaxOn hS_ne (continuous_entropy (ι := Sym2 V)).continuousOn
  exact ⟨μ, hμS.1, hμS.2, fun ν hν1 hν2 => hμ_max ⟨hν1, hν2⟩⟩

/-! ### 2. Limit of `λ`-uniform distributions (`MaxEntropyIsLimitOfLambdaUniform`) -/

/-- Section 1.1, Theorem 3.1 (`[AGMOS10, Theorem 5.1]`): every maximum-entropy spanning tree
distribution on a loopless graph `(V, E)` is a pointwise limit of `λ`-uniform spanning tree
distributions. -/
theorem maxEntropyIsLimitOfLambdaUniform : MaxEntropyIsLimitOfLambdaUniform := by
  intro V _ _ E x μ _ hmax
  classical
  let Ω : Finset (Finset (Sym2 V)) := spanningTrees E
  have hmem_Ω : ∀ T, T ∈ Ω ↔ IsSpanningTree E T := by
    intro T
    simp only [Ω, spanningTrees, mem_filter, mem_powerset]
    exact ⟨fun h => h.2, fun h => ⟨h.1, h⟩⟩
  have hΩ : Ω.Nonempty := by
    by_contra hemp
    rw [not_nonempty_iff_eq_empty] at hemp
    have h0 : ∑ T : Finset (Sym2 V), μ T = 0 := sum_eq_zero fun T _ => by
      by_contra hne
      have hT : T ∈ Ω := (hmem_Ω T).mpr (hmax.1.2 T hne)
      rw [hemp] at hT
      exact notMem_empty T hT
    linarith [hmax.1.1.2]
  let x' : Sym2 V → ℝ := fun e => if e ∈ E then x e else 0
  have hμ_marg : TSPGap.ExpFamily.IsMarginalOf Ω μ x' := by
    refine ⟨hmax.1.1.1, fun T hT => (hmem_Ω T).mpr (hmax.1.2 T hT), ?_, ?_⟩
    · rw [← hmax.1.1.2]
      refine sum_subset (subset_univ Ω) fun T _ hT => ?_
      by_contra hne
      exact hT ((hmem_Ω T).mpr (hmax.1.2 T hne))
    · intro e
      dsimp only [x']
      by_cases he : e ∈ E
      · simp only [he, ↓reduceIte, ← hmax.2.1 e he, marginal, prob]
        rw [sum_filter]
        refine (sum_subset (subset_univ Ω) fun T _ hT => ?_).trans
          (sum_congr rfl fun T _ => by by_cases h : e ∈ T <;> simp [h])
        by_cases h : e ∈ T
        · simp only [h, ↓reduceIte]
          by_contra hne
          exact hT ((hmem_Ω T).mpr (hmax.1.2 T hne))
        · simp [h]
      · simp only [he, ↓reduceIte]
        refine sum_eq_zero fun T hT => ?_
        obtain ⟨hTΩ, heT⟩ := mem_filter.mp hT
        exact absurd (((hmem_Ω T).mp hTΩ).1 heT) he
  set L : ℝ := Real.log (Ω.card : ℝ) with hL_def
  have hL : 0 ≤ L := Real.log_nonneg (by exact_mod_cast hΩ.card_pos)
  -- For each `k : ℕ`, choose a global minimizer `θ k` of the penalized objective at penalty `1/(k+1)`.
  have hmin : ∀ k : ℕ, ∃ θ : Sym2 V → ℝ,
      (∀ e, TSPGap.ExpFamily.marginal Ω θ e = x' e - (2 / ((k + 1 : ℕ) : ℝ)) * θ e) ∧
      ∀ e, θ e ^ 2 ≤ ((k + 1 : ℕ) : ℝ) * L + 1 := by
    intro k
    obtain ⟨θ, hθ, hb⟩ :=
      TSPGap.ExpFamily.exists_isMinOn_obj hΩ hμ_marg (k := k + 1) (Nat.succ_pos k)
    exact ⟨θ, fun e => TSPGap.ExpFamily.marginal_eq_of_isMinOn hΩ x' (Nat.succ_pos k) hθ e, hb⟩
  choose θ hθm hθb using hmin
  -- Define `P k := gibbs Ω (θ k)` and extract a convergent subsequence `P (φ k) → p`.
  let P : ℕ → (Finset (Sym2 V) → ℝ) := fun k => TSPGap.ExpFamily.gibbs Ω (θ k)
  have hcube : ∀ k, P k ∈ Set.pi Set.univ (fun _ : Finset (Sym2 V) => Set.Icc (0 : ℝ) 1) :=
    fun k T _ => ⟨TSPGap.ExpFamily.gibbs_nonneg hΩ _ _, TSPGap.ExpFamily.gibbs_le_one hΩ _ _⟩
  obtain ⟨p, -, φ, hφ, hlim⟩ :=
    (isCompact_univ_pi fun _ : Finset (Sym2 V) => isCompact_Icc).tendsto_subseq hcube
  have hcoord : ∀ T, Tendsto (fun k => P (φ k) T) atTop (nhds (p T)) := fun T =>
    tendsto_pi_nhds.mp hlim T
  -- Show `(2 / (φ k + 1)) * θ (φ k) e → 0`.
  have hcorr : ∀ e, Tendsto (fun k => (2 / ((φ k + 1 : ℕ) : ℝ)) * θ (φ k) e) atTop (nhds 0) := by
    intro e
    have hφ' : Tendsto (fun k => φ k + 1) atTop atTop :=
      (tendsto_add_atTop_nat 1).comp hφ.tendsto_atTop
    have h1 : Tendsto (fun k => (L + 1) / ((φ k + 1 : ℕ) : ℝ)) atTop (nhds 0) :=
      (tendsto_const_div_atTop_nhds_zero_nat (L + 1)).comp hφ'
    have h2 : Tendsto (fun k => 2 * Real.sqrt ((L + 1) / ((φ k + 1 : ℕ) : ℝ))) atTop (nhds 0) := by
      have := ((Real.continuous_sqrt.tendsto 0).comp h1).const_mul 2
      simpa [Real.sqrt_zero] using this
    refine squeeze_zero_norm (fun k => ?_) h2
    set m : ℝ := ((φ k + 1 : ℕ) : ℝ) with hm
    have hm1 : 1 ≤ m := by rw [hm]; exact_mod_cast Nat.succ_le_succ (Nat.zero_le _)
    have hm0 : 0 < m := lt_of_lt_of_le zero_lt_one hm1
    have hb := hθb (φ k) e
    rw [Real.norm_eq_abs]
    have hsq : (2 / m * θ (φ k) e) ^ 2 ≤ 4 * ((L + 1) / m) := by
      rw [show (2 / m * θ (φ k) e) ^ 2 = 4 * (θ (φ k) e ^ 2 / m ^ 2) by ring]
      refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      rw [div_le_div_iff₀ (by positivity) hm0]
      have hmm : m ≤ m ^ 2 := by nlinarith
      have h5 : θ (φ k) e ^ 2 * m ≤ (m * L + 1) * m := mul_le_mul_of_nonneg_right hb hm0.le
      nlinarith
    calc |2 / m * θ (φ k) e| ≤ Real.sqrt (4 * ((L + 1) / m)) := Real.abs_le_sqrt hsq
      _ = 2 * Real.sqrt ((L + 1) / m) := by
          rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
            Real.sqrt_sq (by norm_num)]
  -- Show `p` is a spanning tree distribution with marginals `x`.
  have hp_nonneg : ∀ T, 0 ≤ p T := fun T =>
    ge_of_tendsto' (hcoord T) fun k => TSPGap.ExpFamily.gibbs_nonneg hΩ _ _
  have hp_supp : ∀ T, p T ≠ 0 → T ∈ Ω := by
    intro T hne
    by_contra hT
    have h0 : Tendsto (fun k => P (φ k) T) atTop (nhds 0) := by
      have : (fun k => P (φ k) T) = fun _ => 0 :=
        funext fun k => TSPGap.ExpFamily.gibbs_of_notMem _ hT
      rw [this]
      exact tendsto_const_nhds
    exact hne (tendsto_nhds_unique (hcoord T) h0)
  have hp_sum_Ω : ∑ T ∈ Ω, p T = 1 := by
    have h1 : Tendsto (fun k => ∑ T ∈ Ω, P (φ k) T) atTop (nhds (∑ T ∈ Ω, p T)) :=
      tendsto_finsetSum Ω fun T _ => hcoord T
    have h2 : (fun k => ∑ T ∈ Ω, P (φ k) T) = fun _ => 1 :=
      funext fun k => TSPGap.ExpFamily.sum_gibbs hΩ (θ (φ k))
    rw [h2] at h1
    exact tendsto_nhds_unique h1 tendsto_const_nhds
  have hp_tree : IsSpanningTreeDist E p := by
    refine ⟨⟨hp_nonneg, ?_⟩, fun T hne => (hmem_Ω T).mp (hp_supp T hne)⟩
    rw [← hp_sum_Ω]
    symm
    refine sum_subset (subset_univ Ω) fun T _ hT => ?_
    by_contra hne
    exact hT (hp_supp T hne)
  have hp_marg : HasMarginals p E x := by
    intro e he
    have h1 : Tendsto (fun k => ∑ T ∈ Ω.filter (fun T => e ∈ T), P (φ k) T) atTop
        (nhds (∑ T ∈ Ω.filter (fun T => e ∈ T), p T)) :=
      tendsto_finsetSum _ fun T _ => hcoord T
    have h2 : (fun k => ∑ T ∈ Ω.filter (fun T => e ∈ T), P (φ k) T) =
        fun k => x' e - (2 / ((φ k + 1 : ℕ) : ℝ)) * θ (φ k) e :=
      funext fun k => hθm (φ k) e
    rw [h2] at h1
    have h3 : Tendsto (fun k => x' e - (2 / ((φ k + 1 : ℕ) : ℝ)) * θ (φ k) e) atTop
        (nhds (x' e - 0)) := tendsto_const_nhds.sub (hcorr e)
    rw [sub_zero] at h3
    have hm_Ω : ∑ T ∈ Ω.filter (fun T => e ∈ T), p T = x' e := tendsto_nhds_unique h1 h3
    have hm_eq : marginal p e = ∑ T ∈ Ω.filter (fun T => e ∈ T), p T := by
      unfold marginal prob
      rw [sum_filter]
      symm
      refine (sum_subset (subset_univ Ω) fun T _ hT => ?_).trans
        (sum_congr rfl fun T _ => by by_cases h : e ∈ T <;> simp [h])
      by_cases h : e ∈ T
      · simp only [h, ↓reduceIte]
        by_contra hne
        exact hT (hp_supp T hne)
      · simp [h]
    rw [hm_eq, hm_Ω]
    simp [x', he]
  -- Gibbs entropy inequality: `entropy μ ≤ entropy (P k)` for every `k : ℕ`.
  have hent_le : ∀ k : ℕ, entropy μ ≤ entropy (P k) := by
    intro k
    let g := P k
    have hZ_pos : 0 < TSPGap.ExpFamily.partition Ω (θ k) := TSPGap.ExpFamily.partition_pos hΩ (θ k)
    have hlog_g : ∀ T ∈ Ω, Real.log (g T) =
        (∑ e ∈ T, θ k e) - TSPGap.ExpFamily.logPart Ω (θ k) := by
      intro T hT
      dsimp only [g, P]
      rw [TSPGap.ExpFamily.gibbs_of_mem _ hT,
        Real.log_div (TSPGap.ExpFamily.expWeight_pos _ _).ne' hZ_pos.ne',
        TSPGap.ExpFamily.expWeight, Real.log_exp, TSPGap.ExpFamily.logPart]
    have hg_pos : ∀ T ∈ Ω, 0 < g T := fun T hT => by
      dsimp only [g, P]
      rw [TSPGap.ExpFamily.gibbs_of_mem _ hT]
      exact div_pos (TSPGap.ExpFamily.expWeight_pos _ _) hZ_pos
    -- Exact entropy of `g = P k`.
    have hent_g : entropy g =
        TSPGap.ExpFamily.logPart Ω (θ k) -
          ∑ e, θ k e * TSPGap.ExpFamily.marginal Ω (θ k) e := by
      unfold entropy
      have hsum_Ω : ∑ T : Finset (Sym2 V), g T * Real.log (g T) =
          ∑ T ∈ Ω, g T * ((∑ e ∈ T, θ k e) - TSPGap.ExpFamily.logPart Ω (θ k)) := by
        symm
        refine (sum_congr rfl fun T hT => by rw [hlog_g T hT]).trans
          (sum_subset (subset_univ Ω) fun T _ hT => ?_)
        have hg0 : g T = 0 := TSPGap.ExpFamily.gibbs_of_notMem _ hT
        simp [hg0]
      rw [hsum_Ω]
      dsimp only [g, P]
      simp_rw [mul_sub, sum_sub_distrib, ← sum_mul,
        TSPGap.ExpFamily.sum_gibbs hΩ (θ k), one_mul]
      rw [← TSPGap.ExpFamily.inner_eq_sum (θ k) (TSPGap.ExpFamily.gibbs_isMarginalOf hΩ (θ k))]
      ring
    -- Lower bound `entropy g ≥ logPart Ω (θ k) - ⟨θ k, x'⟩`.
    have hent_g_ge : TSPGap.ExpFamily.logPart Ω (θ k) - ∑ e, θ k e * x' e ≤ entropy g := by
      rw [hent_g]
      have hsub : ∑ e, θ k e * TSPGap.ExpFamily.marginal Ω (θ k) e =
          ∑ e, θ k e * x' e - (2 / ((k + 1 : ℕ) : ℝ)) * ∑ e, θ k e ^ 2 := by
        simp_rw [hθm k, mul_sub, sum_sub_distrib, mul_sum]
        congr 1
        exact sum_congr rfl fun e _ => by ring
      rw [hsub]
      have hpen : 0 ≤ (2 / ((k + 1 : ℕ) : ℝ)) * ∑ e, θ k e ^ 2 :=
        mul_nonneg (by positivity) (sum_nonneg fun e _ => sq_nonneg _)
      linarith
    -- Upper bound `entropy μ ≤ logPart Ω (θ k) - ⟨θ k, x'⟩` via `log(g T / μ T) ≤ g T / μ T - 1`.
    have hent_μ_le : entropy μ ≤ TSPGap.ExpFamily.logPart Ω (θ k) - ∑ e, θ k e * x' e := by
      have hterm : ∀ T ∈ Ω,
          -(μ T * Real.log (μ T)) ≤ -(μ T * Real.log (g T)) + (g T - μ T) := by
        intro T hT
        by_cases hμ0 : μ T = 0
        · simp only [hμ0, zero_mul, neg_zero, sub_zero, zero_add]
          exact (hg_pos T hT).le
        · have hμpos : 0 < μ T := lt_of_le_of_ne (hmax.1.1.1 T) (Ne.symm hμ0)
          have hlog_ineq := Real.log_le_sub_one_of_pos (div_pos (hg_pos T hT) hμpos)
          rw [Real.log_div (hg_pos T hT).ne' hμpos.ne'] at hlog_ineq
          have hmul := mul_le_mul_of_nonneg_left hlog_ineq hμpos.le
          have hrhs : μ T * (g T / μ T - 1) = g T - μ T := by field_simp [hμpos.ne']
          linarith
      have hsum_ineq := sum_le_sum hterm
      have hlhs : ∑ T ∈ Ω, -(μ T * Real.log (μ T)) = entropy μ := by
        unfold entropy
        rw [sum_neg_distrib]
        congr 1
        refine sum_subset (subset_univ Ω) fun T _ hT => ?_
        have hμ0 : μ T = 0 := by
          by_contra hne
          exact hT ((hmem_Ω T).mpr (hmax.1.2 T hne))
        simp [hμ0]
      have hrhs : ∑ T ∈ Ω, (-(μ T * Real.log (g T)) + (g T - μ T)) =
          TSPGap.ExpFamily.logPart Ω (θ k) - ∑ e, θ k e * x' e := by
        rw [sum_add_distrib, sum_sub_distrib, TSPGap.ExpFamily.sum_gibbs hΩ (θ k),
          hμ_marg.total, sub_self, add_zero]
        have hsum_log : ∑ T ∈ Ω, -(μ T * Real.log (g T)) =
            -(∑ T ∈ Ω, μ T * ((∑ e ∈ T, θ k e) - TSPGap.ExpFamily.logPart Ω (θ k))) := by
          rw [sum_neg_distrib]
          congr 1
          exact sum_congr rfl fun T hT => by rw [hlog_g T hT]
        rw [hsum_log]
        simp_rw [mul_sub, sum_sub_distrib, ← sum_mul, hμ_marg.total, one_mul]
        rw [← TSPGap.ExpFamily.inner_eq_sum (θ k) hμ_marg]
        ring
      linarith
    exact le_trans hent_μ_le hent_g_ge
  -- Take `k → ∞` along `φ`: `entropy μ ≤ entropy p`, hence `p = μ` by uniqueness.
  have hent_lim : Tendsto (fun k => entropy (P (φ k))) atTop (nhds (entropy p)) :=
    ((continuous_entropy (ι := Sym2 V)).tendsto p).comp hlim
  have hent_μ_le_p : entropy μ ≤ entropy p :=
    ge_of_tendsto' hent_lim fun k => hent_le (φ k)
  have hp_max : IsMaxEntropyDist E x p :=
    ⟨hp_tree, hp_marg, fun ν hν1 hν2 => le_trans (hmax.2.2 ν hν1 hν2) hent_μ_le_p⟩
  have hp_eq : p = μ := isMaxEntropyDist_unique hp_max hmax
  -- Express each `P (φ k)` as `lambdaUniform E (fun e => Real.exp (θ (φ k) e))`.
  refine ⟨fun k => P (φ k), ?_, fun T => hp_eq ▸ hcoord T⟩
  intro k
  let lam : Sym2 V → ℝ := fun e => Real.exp (θ (φ k) e)
  have hwt_eq : ∀ T : Finset (Sym2 V), treeWeight lam T = TSPGap.ExpFamily.expWeight (θ (φ k)) T :=
    fun T => by
      unfold treeWeight TSPGap.ExpFamily.expWeight
      exact (Real.exp_sum T (θ (φ k))).symm
  have hZ_eq : ∑ T ∈ spanningTrees E, treeWeight lam T =
      TSPGap.ExpFamily.partition Ω (θ (φ k)) :=
    sum_congr rfl fun T _ => hwt_eq T
  refine ⟨lam, fun e _ => (Real.exp_pos _).le,
    hZ_eq.symm ▸ TSPGap.ExpFamily.partition_pos hΩ (θ (φ k)), ?_⟩
  funext T
  dsimp only [P, TSPGap.ExpFamily.gibbs, lambdaUniform]
  rw [hZ_eq, hwt_eq T]
  by_cases hT : IsSpanningTree E T
  · simp [hT, (hmem_Ω T).mpr hT]
  · simp [hT, mt (hmem_Ω T).mp hT]

/-- Every maximum-entropy spanning tree distribution on a loopless graph `(V, E)` is strongly
Rayleigh. -/
theorem maxEntropyIsSR : MaxEntropyIsSR :=
  maxEntropyIsSR_of_limit lambdaUniformIsSR maxEntropyIsLimitOfLambdaUniform srLimitClosed

end MetricTSP
