module

public import MetricTSP.Cited.StronglyRayleigh

import MetricTSP.Cited.Proofs.BridgeBernoulli
import MetricTSP.Cited.Proofs.BridgeSR
import TSPGap.LogConcave

/-!
# Proofs of the cited rank-sequence interfaces (`SRRankSeqBernoulliSum`, `SRRankSeqLogConcave`)

For any (not necessarily homogeneous) strongly Rayleigh probability measure `μ` on `2^ι`,
evaluating `g_μ(t, …, t)` gives the rank polynomial `∑_k P_μ[|S| = k] t^k`. Since `(t, …, t)` lies
in the open upper half-plane whenever `Im t > 0`, the rank polynomial is real-rooted with all
roots nonpositive, factoring into Bernoulli generating factors `q_j t + (1 - q_j)` with
`q_j ∈ (0, 1]`. This yields both `SRRankSeqBernoulliSum` (by padding with zeros to length `d`) and
`SRRankSeqLogConcave` (via `TSPGap.Bernoulli.probCount_logConcave` and `TSPGap.probCount_pos_iff`).
-/

public section

namespace MetricTSP

open Finset

/-- For any SR probability measure `μ` (without assuming homogeneity), `rankSeq μ` equals
`TSPGap.Bernoulli.probCount q` for some `m = (rankPoly μ univ).natDegree` strictly positive
Bernoulli probabilities `q : Fin m → ℝ` in `(0, 1]`. -/
private theorem exists_pos_bernoulli_rankSeq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {μ : Finset ι → ℝ} (hprob : IsProbMeasure μ) (hSR : IsStronglyRayleigh μ) :
    ∃ (m : ℕ) (q : Fin m → ℝ),
      m = (TSPGap.rankPoly μ Finset.univ).natDegree ∧
      (∀ j, 0 < q j ∧ q j ≤ 1) ∧
      TSPGap.rankPoly μ Finset.univ =
        ∏ j : Fin m, (Polynomial.C (q j) * Polynomial.X + Polynomial.C (1 - q j)) ∧
      ∀ k : ℕ, rankSeq μ k = TSPGap.Bernoulli.probCount q k := by
  classical
  set P : Polynomial ℝ := TSPGap.rankPoly μ Finset.univ with hP_def
  -- Every complex root of `P` is real, since `eval (fun _ => t) (genPoly μ) = aeval t P`.
  have hno_upper : ∀ t : ℂ, 0 < t.im → Polynomial.aeval t P ≠ 0 := by
    intro t ht hzero
    have hev : MvPolynomial.eval (fun _ : ι => t)
        ((TSPGap.genPoly μ).map (algebraMap ℝ ℂ)) = 0 := by
      have h := TSPGap.eval_indicator_map_genPoly μ Finset.univ t
      simp only [mem_univ, ↓reduceIte] at h
      rw [h, ← hP_def, hzero]
    exact (isStronglyRayleigh_iff_isRealStable μ).mp hSR (fun _ => t) (fun _ => ht) hev
  have hroots_real : ∀ t : ℂ, Polynomial.aeval t P = 0 → t.im = 0 := by
    intro t hroot
    by_contra him
    rcases lt_or_gt_of_ne him with hlt | hgt
    · have hconj : Polynomial.aeval ((starRingEnd ℂ) t) P = 0 := by
        rw [Polynomial.aeval_conj, hroot, map_zero]
      exact hno_upper ((starRingEnd ℂ) t) (by simpa using neg_pos.mpr hlt) hconj
    · exact hno_upper t hgt hroot
  obtain ⟨s, hfact⟩ := TSPGap.exists_factorization_of_roots_real hroots_real
  have hpos : ∀ x : ℝ, 0 < x → 0 < P.eval x := fun x hx =>
    TSPGap.rankPoly_pos_of_pos hprob.weightNonneg (by rw [hprob.totalMass]; exact one_pos)
      Finset.univ hx
  have hs_nonpos : ∀ x ∈ s, x ≤ 0 := fun x hx =>
    TSPGap.nonpos_of_mem_factorization hfact hpos hx
  have hfac_pos : ∀ x ∈ s, (0 : ℝ) < 1 - x := fun x hx => by
    linarith [hs_nonpos x hx]
  have hone : P.eval 1 = 1 := by
    rw [hP_def, TSPGap.eval_one_rankPoly, hprob.totalMass]
  have heval1 : P.eval 1 = P.leadingCoeff * ((s.map fun x => (1 : ℝ) - x)).prod := by
    conv_lhs => rw [hfact]
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_multiset_prod, Multiset.map_map]
    congr 2
    exact Multiset.map_congr rfl fun x _ => by simp
  have hprod_pos : 0 < ((s.map fun x => (1 : ℝ) - x)).prod := by
    refine Multiset.prod_pos fun y hy => ?_
    obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.mp hy
    exact hfac_pos x hx
  have hc : P.leadingCoeff * ((s.map fun x => (1 : ℝ) - x)).prod = 1 := by
    rw [← heval1, hone]
  have hlc_ne : P.leadingCoeff ≠ 0 := fun h0 => by
    rw [h0, zero_mul] at hc
    exact zero_ne_one hc
  have hm_deg : s.toList.length = P.natDegree := by
    have hdeg_prod : ((s.map fun x => Polynomial.X - Polynomial.C x).prod).natDegree = s.card := by
      rw [Polynomial.natDegree_multiset_prod_of_monic]
      · simp
      · intro r hr
        obtain ⟨x, _, rfl⟩ := Multiset.mem_map.mp hr
        exact Polynomial.monic_X_sub_C x
    have hPdeg : P.natDegree = s.card := by
      conv_lhs => rw [hfact]
      rw [Polynomial.natDegree_C_mul hlc_ne, hdeg_prod]
    rw [hPdeg, Multiset.length_toList]
  have hq : (∏ j : Fin s.toList.length, 1 / (1 - s.toList.get j)) = P.leadingCoeff := by
    have hQP : (∏ j : Fin s.toList.length, 1 / (1 - s.toList.get j)) *
        ((s.map fun x => (1 : ℝ) - x)).prod = 1 := by
      rw [← TSPGap.multiset_prod_map_eq_prod_fin s fun x => 1 / (1 - x),
        ← Multiset.prod_map_mul,
        Multiset.map_congr rfl fun x hx => div_mul_cancel₀ (1 : ℝ) (hfac_pos x hx).ne']
      simp
    exact mul_right_cancel₀ hprod_pos.ne' (hQP.trans hc.symm)
  have hpoly_eq : P = ∏ j : Fin s.toList.length,
      (Polynomial.C (1 / (1 - s.toList.get j)) * Polynomial.X +
        Polynomial.C (1 - 1 / (1 - s.toList.get j))) := by
    have hfac : ∀ j : Fin s.toList.length,
        Polynomial.C (1 / (1 - s.toList.get j)) * Polynomial.X +
          Polynomial.C (1 - 1 / (1 - s.toList.get j)) =
        Polynomial.C (1 / (1 - s.toList.get j)) *
          (Polynomial.X - Polynomial.C (s.toList.get j)) := by
      intro j
      have hne : (1 : ℝ) - s.toList.get j ≠ 0 :=
        (hfac_pos _ (Multiset.mem_toList.mp (s.toList.get_mem j))).ne'
      have hval : 1 - 1 / (1 - s.toList.get j) =
          -(1 / (1 - s.toList.get j) * s.toList.get j) := by
        field_simp; ring
      rw [hval, map_neg, ← sub_eq_add_neg, mul_sub, ← Polynomial.C_mul]
    symm
    calc ∏ j : Fin s.toList.length,
          (Polynomial.C (1 / (1 - s.toList.get j)) * Polynomial.X +
            Polynomial.C (1 - 1 / (1 - s.toList.get j)))
        = ∏ j : Fin s.toList.length,
            Polynomial.C (1 / (1 - s.toList.get j)) *
              (Polynomial.X - Polynomial.C (s.toList.get j)) :=
          prod_congr rfl fun j _ => hfac j
      _ = (∏ j : Fin s.toList.length, Polynomial.C (1 / (1 - s.toList.get j))) *
            ∏ j : Fin s.toList.length, (Polynomial.X - Polynomial.C (s.toList.get j)) :=
          prod_mul_distrib
      _ = Polynomial.C P.leadingCoeff *
            (s.map fun x => Polynomial.X - Polynomial.C x).prod := by
          rw [← map_prod, hq, ← TSPGap.multiset_prod_map_eq_prod_fin s
            fun x => Polynomial.X - Polynomial.C x]
      _ = P := hfact.symm
  refine ⟨s.toList.length, fun j => 1 / (1 - s.toList.get j), hm_deg, fun j => ?_, hpoly_eq,
    fun k => ?_⟩
  · have hmem : s.toList.get j ∈ s := Multiset.mem_toList.mp (s.toList.get_mem j)
    refine ⟨div_pos one_pos (hfac_pos _ hmem), ?_⟩
    have h2 : (1 : ℝ) ≤ 1 - s.toList.get j := by linarith [hs_nonpos _ hmem]
    exact (div_le_one (hfac_pos _ hmem)).mpr h2
  · rw [← coeff_rankPoly_univ, TSPGap.Bernoulli.probCount_eq_coeff]
    exact congrArg (fun p : Polynomial ℝ => p.coeff k) hpoly_eq

/-- Proof of `SRRankSeqBernoulliSum` (`[BBL09]`). -/
theorem srRankSeqBernoulliSum : SRRankSeqBernoulliSum := by
  classical
  intro ι _ _ μ d hprob hSR _hd hcard
  obtain ⟨m, q, hm_deg, hq, hpoly, hlaw⟩ := exists_pos_bernoulli_rankSeq hprob hSR
  -- Show `m ≤ d` from the support cardinality bound.
  have hm_le_d : m ≤ d := by
    rw [hm_deg]
    refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk => ?_
    rw [coeff_rankPoly_univ, rankSeq, prob]
    refine sum_eq_zero fun S _ => ?_
    split_ifs with hSk
    · by_contra hne
      have := hcard S hne
      omega
    · rfl
  -- Pad `q : Fin m → ℝ` with zeros to obtain `p : Fin d → ℝ`.
  let p : Fin d → ℝ := fun i => if h : i.val < m then q ⟨i.val, h⟩ else 0
  have hp01 : ∀ i, 0 ≤ p i ∧ p i ≤ 1 := by
    intro i
    dsimp only [p]
    split_ifs with h
    · exact ⟨(hq ⟨i.val, h⟩).1.le, (hq ⟨i.val, h⟩).2⟩
    · exact ⟨le_rfl, zero_le_one⟩
  have hprod_eq :
      ∏ i : Fin d, (Polynomial.C (p i) * Polynomial.X + Polynomial.C (1 - p i)) =
      ∏ j : Fin m, (Polynomial.C (q j) * Polynomial.X + Polynomial.C (1 - q j)) := by
    have hsplit := Finset.prod_filter_mul_prod_filter_not (univ : Finset (Fin d))
      (fun i : Fin d => i.val < m)
      (fun i => Polynomial.C (p i) * Polynomial.X + Polynomial.C (1 - p i))
    have hhi : ∏ i ∈ univ.filter (fun i : Fin d => ¬ i.val < m),
        (Polynomial.C (p i) * Polynomial.X + Polynomial.C (1 - p i)) = 1 := by
      refine prod_eq_one fun i hi => ?_
      have hnot : ¬ i.val < m := (mem_filter.mp hi).2
      simp [p, hnot]
    rw [hhi, mul_one] at hsplit
    rw [← hsplit]
    symm
    refine prod_bij (fun (j : Fin m) _ => (⟨j.val, lt_of_lt_of_le j.isLt hm_le_d⟩ : Fin d))
      (fun j _ => mem_filter.mpr ⟨mem_univ _, j.isLt⟩)
      (fun j₁ _ j₂ _ h => Fin.ext (by simpa using congrArg Fin.val h))
      (fun i hi => ⟨⟨i.val, (mem_filter.mp hi).2⟩, mem_univ _, Fin.ext rfl⟩)
      (fun j _ => by simp only [p, j.isLt, ↓reduceDIte])
  -- Equality of generating polynomials gives both the law and the expectation (via derivative at 1).
  have hP_eq : TSPGap.rankPoly μ Finset.univ =
      ∏ i : Fin d, (Polynomial.C (p i) * Polynomial.X + Polynomial.C (1 - p i)) :=
    hpoly.trans hprod_eq.symm
  have hlaw_p : rankSeq μ = bernoulliSumLaw p := by
    funext k
    rw [← coeff_rankPoly_univ, hP_eq, bernoulliSumLaw_eq_probCount,
      TSPGap.Bernoulli.probCount_eq_coeff]
  -- Derivative at `1` of both sides gives `∑ i, p i = expect μ (fun S => (S.card : ℝ))`.
  have hderiv_lhs : (TSPGap.rankPoly μ Finset.univ).derivative.eval 1 =
      expect μ (fun S => (S.card : ℝ)) := by
    rw [TSPGap.rankPoly, map_sum, Polynomial.eval_finsetSum, expect]
    refine sum_congr rfl fun S _ => ?_
    simp [Polynomial.derivative_X_pow]
  have hderiv_prod : ∀ s : Finset (Fin d),
      (∏ i ∈ s, (Polynomial.C (p i) * Polynomial.X + Polynomial.C (1 - p i))).derivative.eval 1 =
        ∑ i ∈ s, p i := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [prod_insert ha, Polynomial.derivative_mul, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_mul, sum_insert ha, ih]
      have ha1 : (Polynomial.C (p a) * Polynomial.X + Polynomial.C (1 - p a)).eval 1 = 1 := by
        simp
      have had1 : (Polynomial.C (p a) * Polynomial.X + Polynomial.C (1 - p a)).derivative.eval 1 =
          p a := by
        simp
      have hs1 : (∏ i ∈ s, (Polynomial.C (p i) * Polynomial.X + Polynomial.C (1 - p i))).eval 1 =
          1 := by
        rw [Polynomial.eval_prod]
        exact prod_eq_one fun i _ => by simp
      rw [ha1, had1, hs1]
      ring
  have hderiv_rhs := hderiv_prod Finset.univ
  refine ⟨p, hp01, ?_, hlaw_p⟩
  rw [← hderiv_rhs, ← hP_eq, hderiv_lhs]

/-- Proof of `SRRankSeqLogConcave` (`[HLP52, BBL09]`). -/
theorem srRankSeqLogConcave : SRRankSeqLogConcave := by
  classical
  intro ι _ _ μ hprob hSR
  obtain ⟨m, q, _, hq, _, hlaw⟩ := exists_pos_bernoulli_rankSeq hprob hSR
  have hq01 : ∀ j, 0 ≤ q j ∧ q j ≤ 1 := fun j => ⟨(hq j).1.le, (hq j).2⟩
  constructor
  · -- Log-concavity via `TSPGap.Bernoulli.probCount_logConcave`.
    intro k hk1 _
    rw [hlaw (k - 1), hlaw (k + 1), hlaw k]
    have hlc := TSPGap.Bernoulli.probCount_logConcave q hq01 (k - 1)
    have h1 : k - 1 + 1 = k := by omega
    have h2 : k - 1 + 2 = k + 1 := by omega
    rw [h1, h2] at hlc
    exact hlc
  · -- No internal zeros via `TSPGap.probCount_pos_iff`.
    intro i j k hij hjk _ hi hk
    have hnn : ∀ r, 0 ≤ rankSeq μ r := fun r => prob_nonneg hprob _
    have hi_pos : 0 < TSPGap.Bernoulli.probCount q i := by
      rw [← hlaw i]; exact lt_of_le_of_ne (hnn i) (Ne.symm hi)
    have hk_pos : 0 < TSPGap.Bernoulli.probCount q k := by
      rw [← hlaw k]; exact lt_of_le_of_ne (hnn k) (Ne.symm hk)
    have hi_int := (TSPGap.probCount_pos_iff hq i).mp hi_pos
    have hk_int := (TSPGap.probCount_pos_iff hq k).mp hk_pos
    have hj_pos : 0 < TSPGap.Bernoulli.probCount q j :=
      (TSPGap.probCount_pos_iff hq j).mpr ⟨le_trans hi_int.1 hij, le_trans hjk hk_int.2⟩
    rw [hlaw j]
    exact hj_pos.ne'

end MetricTSP
