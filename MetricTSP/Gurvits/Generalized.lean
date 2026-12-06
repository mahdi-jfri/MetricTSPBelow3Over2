module

public import MetricTSP.Basic.Measures
public import MetricTSP.Cited.StronglyRayleigh

import MetricTSP.Gurvits.UpDownTruncation
import MetricTSP.Gurvits.LogConcavity
import MetricTSP.Gurvits.Claim52
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Generalized Gurvits' Lemma (Proposition 5.1)

This file formalizes Proposition 5.1 (`lem:427gen`, `gurvits.tex:7–75`), building on Claim 5.2
(`MetricTSP/Gurvits/Claim52.lean`) and Lemma 5.3 (`MetricTSP/Gurvits/LogConcavity.lean`).

## Main result
* `proposition_5_1` (`lem:427gen`): for an SR probability measure `μ`, pairwise disjoint sets
  `F : Fin m → Finset ι`, counts `n : Fin m → ℕ`, and `ε ≥ 0` such that
  `P[∑_{i ∈ S} A_i ≥ ∑_{i ∈ S} n_i] ≥ ε` and `P[∑_{i ∈ S} A_i ≤ ∑_{i ∈ S} n_i] ≥ ε` for every
  `S ⊆ Fin m`:
  `P[∀ i, A_i = n_i] ≥ ε^(2^m) * (∏_{k > 0} 1 / (max n_k (∑_{j < k} n_j) + 1)) * P[∑ A_i = ∑ n_i]`.
-/

public section

namespace MetricTSP

open Finset

variable {ι : Type} [Fintype ι] [DecidableEq ι]

private lemma prod_le_prod_of_nonneg_real {α : Type*} [DecidableEq α] (s : Finset α)
    {f g : α → ℝ} (hf : ∀ a ∈ s, 0 ≤ f a) (hfg : ∀ a ∈ s, f a ≤ g a) :
    ∏ a ∈ s, f a ≤ ∏ a ∈ s, g a := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    rw [prod_insert hat, prod_insert hat]
    have hfa : 0 ≤ f a := hf a (mem_insert_self a t)
    have hfga : f a ≤ g a := hfg a (mem_insert_self a t)
    have hft : 0 ≤ ∏ x ∈ t, f x := prod_nonneg fun x hx => hf x (mem_insert_of_mem hx)
    have hih := ih (fun x hx => hf x (mem_insert_of_mem hx)) (fun x hx => hfg x (mem_insert_of_mem hx))
    exact mul_le_mul hfga hih hft (le_trans hfa hfga)

/-- **Proposition 5.1** (`lem:427gen`, `gurvits.tex:7–75`): Generalized Gurvits' Lemma.

Given an SR probability measure `μ` on `2^ι`, `m` pairwise disjoint sets `F : Fin m → Finset ι`
with count variables `A_i(T) = |T ∩ F_i|`, integers `n : Fin m → ℕ`, and `ε ≥ 0` such that
`P[∑_{i ∈ S} A_i ≥ ∑_{i ∈ S} n_i] ≥ ε` and `P[∑_{i ∈ S} A_i ≤ ∑_{i ∈ S} n_i] ≥ ε` for every
`S ⊆ Fin m`:
```
P[∀ i, A_i = n_i] ≥
  ε^(2^m) * (∏_{k > 0} 1 / (max n_k (∑_{j < k} n_j) + 1)) * P[∑_i A_i = ∑_i n_i].
```
Note: in the paper (`gurvits.tex:27`), "for any `2 ≤ k ≤ n`" is a typo for `2 ≤ k ≤ m`, and
`S_{A_m} = n_m` (`gurvits.tex:25`) is a typo for `A_m = n_m`. Also, Lemma 5.3 is applied to the
projections of the conditioned SR measures (supported on sets of size at most `∑_{j ≤ k} n_j`,
via `lemma_5_3_of_card_le`), and SR preservation across stages uses iterated projection and
full-set truncation (`claim_5_2_ind`). See `corrections/paper.md`, "Claim 5.2, conditioning on
the counts" and "Lemma 5.3, the homogeneity hypothesis". -/
theorem proposition_5_1
    (hNA : SRNegativelyAssociated) (hProj : SRClosedProjection)
    (hTrunc : SRClosedTruncation) (hSD : Theorem_2_10_Statement) (hLC : SRRankSeqLogConcave)
    {μ : Finset ι → ℝ} (hprob : IsProbMeasure μ) (hSR : IsStronglyRayleigh μ)
    {m : ℕ} {F : Fin m → Finset ι} (hdisj : Pairwise fun i j => Disjoint (F i) (F j))
    {n : Fin m → ℕ} {ε : ℝ} (hε : 0 ≤ ε)
    (hge : ∀ S : Finset (Fin m), ε ≤ prob μ (fun T => ∑ i ∈ S, n i ≤ ∑ i ∈ S, (T ∩ F i).card))
    (hle : ∀ S : Finset (Fin m), ε ≤ prob μ (fun T => ∑ i ∈ S, (T ∩ F i).card ≤ ∑ i ∈ S, n i)) :
    ε ^ (2 ^ m) *
      (∏ k ∈ univ.filter (fun k : Fin m => 0 < k.1),
        (1 : ℝ) /
          (((max (n k) (∑ j ∈ univ.filter (fun j : Fin m => j.1 < k.1), n j) : ℕ) : ℝ) + 1)) *
      prob μ (fun T => ∑ i : Fin m, (T ∩ F i).card = ∑ i : Fin m, n i) ≤
    prob μ (fun T => ∀ i : Fin m, (T ∩ F i).card = n i) := by
  have hε_le1 : ε ≤ 1 := by
    have h0 := hge ∅
    have htr : prob μ (fun T => ∑ i ∈ (∅ : Finset (Fin m)), n i ≤ ∑ i ∈ ∅, (T ∩ F i).card) = 1 := by
      simpa using prob_true hprob
    linarith
  by_cases hε0 : ε = 0
  · subst hε0
    have hpow0 : (0 : ℝ) ^ (2 ^ m) = 0 := zero_pow (pow_ne_zero m (by norm_num))
    rw [hpow0, zero_mul, zero_mul]
    exact prob_nonneg hprob _
  have hε_pos : 0 < ε := lt_of_le_of_ne hε (Ne.symm hε0)
  by_cases hm2 : m < 2
  · have hfilt : univ.filter (fun k : Fin m => 0 < k.1) = ∅ := by
      ext k; simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false]; omega
    rw [hfilt, prod_empty, mul_one]
    have heq_prob : prob μ (fun T => ∑ i : Fin m, (T ∩ F i).card = ∑ i : Fin m, n i) =
        prob μ (fun T => ∀ i : Fin m, (T ∩ F i).card = n i) := by
      refine prob_congr fun T _ => ?_
      cases m with
      | zero => simp
      | succ m' =>
        have hm' : m' = 0 := by omega
        subst hm'
        simp [Fin.forall_fin_one]
    rw [heq_prob]
    have hpow_le : ε ^ (2 ^ m) ≤ 1 := pow_le_one₀ hε hε_le1
    have hnn := prob_nonneg hprob (fun T => ∀ i : Fin m, (T ∩ F i).card = n i)
    nlinarith
  have hm_ge2 : 2 ≤ m := by omega
  have hind := claim_5_2_ind hNA hProj hTrunc hSD hLC hprob hSR hdisj hε_pos hge hle
  -- Equation (17) (`eq:XAkkp1Am`): lower bound on `P[A_k = n_k | E_{k+1}]` for each `k` with `0 < k.1`.
  have hstep_bound : ∀ k : Fin m, 0 < k.1 →
      ε ^ (2 ^ (m - k.1)) *
        ((1 : ℝ) / (((max (n k) (∑ j ∈ gurvitsPrefixIdx m k.1, n j) : ℕ) : ℝ) + 1)) ≤
      prob (cond μ (gurvitsCondEvent F n (k.1 + 1))) (fun T => (T ∩ F k).card = n k) := by
    intro k hk_pos
    let r := k.1 + 1
    have hr2 : 2 ≤ r := by omega
    have hrm : r ≤ m := by omega
    have hres := hind (m - r) (by omega)
    have hmr : m - (m - r) = r := by omega
    rw [hmr] at hres
    obtain ⟨_, hν_prob, hν_SR, hclaim⟩ := hres
    let Ur := (gurvitsPrefixIdx m r).biUnion F
    let Nr := ∑ i ∈ gurvitsPrefixIdx m r, n i
    let νr := projection (cond μ (gurvitsCondEvent F n r)) Ur
    have hk_mem : k ∈ gurvitsPrefixIdx m r := by simp [gurvitsPrefixIdx, r]
    have h0_mem : (⟨0, by omega⟩ : Fin m) ∈ gurvitsPrefixIdx m r := by
      simp only [gurvitsPrefixIdx, mem_filter, mem_univ, true_and, r]; omega
    have hsing_ssub : ({k} : Finset (Fin m)) ⊂ gurvitsPrefixIdx m r := by
      rw [ssubset_iff_of_subset (singleton_subset_iff.mpr hk_mem)]
      refine ⟨⟨0, by omega⟩, h0_mem, ?_⟩
      simp only [mem_singleton, Fin.ext_iff]
      omega
    have hck := hclaim {k} hsing_ssub
    have hexp_eq : m - r + 1 = m - k.1 := by omega
    rw [hexp_eq] at hck
    let σ := projection νr (F k)
    have hσ_prob : IsProbMeasure σ := isProbMeasure_projection hν_prob (F k)
    have hσ_SR : IsStronglyRayleigh σ := hProj ι νr (F k) hν_prob hν_SR
    have hFk_sub : F k ⊆ Ur := subset_biUnion_of_mem F hk_mem
    have hσ_supp : ∀ T, σ T ≠ 0 → T.card ≤ Nr :=
      (support_card_projection_gurvitsCondEvent hdisj (F k)).2
    have hNr_split : Nr = n k + ∑ j ∈ gurvitsPrefixIdx m k.1, n j := by
      dsimp only [Nr, r]
      have hfin : (⟨k.1, k.2⟩ : Fin m) = k := Fin.eta k k.2
      rw [gurvitsPrefixIdx_succ k.2, hfin, sum_insert (by simp [gurvitsPrefixIdx])]
    have hnk_le : n k ≤ Nr := by omega
    have hNr_sub : Nr - n k = ∑ j ∈ gurvitsPrefixIdx m k.1, n j := by omega
    have hσ_eq : σ = projection (cond μ (gurvitsCondEvent F n r)) (F k) :=
      projection_projection_of_subset hFk_sub
    have hσ_ge : ε ^ (2 ^ (m - k.1)) ≤ prob σ (fun T => n k ≤ T.card) := by
      rw [hσ_eq, prob_projection]; simpa using hck.1
    have hσ_le : ε ^ (2 ^ (m - k.1)) ≤ prob σ (fun T => T.card ≤ n k) := by
      rw [hσ_eq, prob_projection]; simpa using hck.2
    have h53 := (lemma_5_3_of_card_le hLC hσ_prob hσ_SR hσ_supp hnk_le (pow_nonneg hε _)
      hσ_ge hσ_le ⟨0, Nat.zero_le _, rankSeq_nonneg hσ_prob 0⟩).1
    have hrank_eq : rankSeq σ (n k) =
        prob (cond μ (gurvitsCondEvent F n r)) (fun T => (T ∩ F k).card = n k) := by
      rw [hσ_eq, rankSeq_projection]
    rw [hrank_eq, hNr_sub] at h53
    have hmin_eq :
        ε ^ (2 ^ (m - k.1)) *
          ((1 : ℝ) / (((max (n k) (∑ j ∈ gurvitsPrefixIdx m k.1, n j) : ℕ) : ℝ) + 1)) =
        min (ε ^ (2 ^ (m - k.1)) / ((n k : ℝ) + 1))
          (ε ^ (2 ^ (m - k.1)) / (((∑ j ∈ gurvitsPrefixIdx m k.1, n j : ℕ) : ℝ) + 1)) := by
      set a := n k
      set b := ∑ j ∈ gurvitsPrefixIdx m k.1, n j
      rcases le_total a b with hab | hba
      · rw [max_eq_right hab]
        have hle' : ε ^ (2 ^ (m - k.1)) / ((b : ℝ) + 1) ≤ ε ^ (2 ^ (m - k.1)) / ((a : ℝ) + 1) :=
          div_le_div_of_nonneg_left (pow_nonneg hε _) (by positivity)
            (by exact_mod_cast Nat.add_le_add_right hab 1)
        rw [min_eq_right hle', mul_one_div]
      · rw [max_eq_left hba]
        have hle' : ε ^ (2 ^ (m - k.1)) / ((a : ℝ) + 1) ≤ ε ^ (2 ^ (m - k.1)) / ((b : ℝ) + 1) :=
          div_le_div_of_nonneg_left (pow_nonneg hε _) (by positivity)
            (by exact_mod_cast Nat.add_le_add_right hba 1)
        rw [min_eq_left hle', mul_one_div]
    rwa [hmin_eq]
  -- Chain rule: `P[gurvitsCondEvent F n 1] = P[ℰ] * ∏_{k > 0} P[A_k = n_k | E_{k+1}]`.
  have hchain : ∀ d, d ≤ m - 1 →
      prob μ (gurvitsCondEvent F n (m - d)) =
      prob μ (gurvitsCondEvent F n m) *
        ∏ k ∈ univ.filter (fun k : Fin m => m - d ≤ k.1),
          prob (cond μ (gurvitsCondEvent F n (k.1 + 1))) (fun T => (T ∩ F k).card = n k) := by
    intro d
    induction d with
    | zero =>
      intro _
      have hempty : univ.filter (fun k : Fin m => m ≤ k.1) = ∅ := by
        ext k; simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false]; omega
      simp [hempty]
    | succ d ih =>
      intro hd
      have hprev := ih (by omega)
      set k := m - (d + 1)
      have hk_lt : k < m := by omega
      have hk1 : m - d = k + 1 := by omega
      rw [hk1] at hprev
      have hpos_k1 : 0 < prob μ (gurvitsCondEvent F n (k + 1)) := by
        have hres := hind d (by omega)
        rw [hk1] at hres
        exact hres.1
      have hfilt_eq : univ.filter (fun j : Fin m => k ≤ j.1) =
          insert ⟨k, hk_lt⟩ (univ.filter (fun j : Fin m => k + 1 ≤ j.1)) := by
        ext j
        simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]
        omega
      have hnot_mem : (⟨k, hk_lt⟩ : Fin m) ∉ univ.filter (fun j : Fin m => k + 1 ≤ j.1) := by
        simp
      rw [hfilt_eq, prod_insert hnot_mem]
      have hmul_step : prob μ (gurvitsCondEvent F n k) =
          prob (cond μ (gurvitsCondEvent F n (k + 1)))
            (fun T => (T ∩ F ⟨k, hk_lt⟩).card = n ⟨k, hk_lt⟩) *
            prob μ (gurvitsCondEvent F n (k + 1)) := by
        rw [prob_cond_eq_div, div_mul_cancel₀ _ hpos_k1.ne']
        refine prob_congr fun T _ => ?_
        rw [gurvitsCondEvent_iff_succ_and_eq hk_lt T]
        tauto
      rw [hmul_step, hprev]
      ring
  have hchain1 := hchain (m - 1) le_rfl
  have hm1 : m - (m - 1) = 1 := by omega
  rw [hm1] at hchain1
  have hfilt1 : univ.filter (fun k : Fin m => 1 ≤ k.1) = univ.filter (fun k : Fin m => 0 < k.1) := by
    ext k; simp only [mem_filter, mem_univ, true_and]; omega
  rw [hfilt1] at hchain1
  have hev1 : prob μ (gurvitsCondEvent F n 1) =
      prob μ (fun T => ∀ i : Fin m, (T ∩ F i).card = n i) := by
    refine prob_congr fun T _ => ?_
    constructor
    · intro h i
      by_cases hi : i.1 = 0
      · have h0 := sum_eq_prefix_of_gurvitsCondEvent h
        have hpref1 : gurvitsPrefixIdx m 1 = {⟨0, by omega⟩} := by
          ext j
          simp only [gurvitsPrefixIdx, mem_filter, mem_univ, true_and, mem_singleton, Fin.ext_iff]
          omega
        rw [hpref1, sum_singleton, sum_singleton] at h0
        have : i = ⟨0, by omega⟩ := Fin.ext hi
        rwa [this]
      · exact h.1 i (by omega)
    · intro h
      exact ⟨fun i _ => h i, sum_congr rfl fun i _ => h i⟩
  have hevm : prob μ (gurvitsCondEvent F n m) =
      prob μ (fun T => ∑ i : Fin m, (T ∩ F i).card = ∑ i : Fin m, n i) := by
    refine prob_congr fun T _ => ?_
    simp only [gurvitsCondEvent]
    exact ⟨fun h => h.2, fun h => ⟨fun i hi => absurd hi (not_le.mpr i.2), h⟩⟩
  rw [hev1, hevm] at hchain1
  let I := univ.filter (fun k : Fin m => 0 < k.1)
  have hprod_ge :
      (∏ k ∈ I, ε ^ (2 ^ (m - k.1)) *
        ((1 : ℝ) / (((max (n k) (∑ j ∈ gurvitsPrefixIdx m k.1, n j) : ℕ) : ℝ) + 1))) ≤
      ∏ k ∈ I, prob (cond μ (gurvitsCondEvent F n (k.1 + 1))) (fun T => (T ∩ F k).card = n k) :=
    prod_le_prod_of_nonneg_real I
      (fun k _ => mul_nonneg (pow_nonneg hε _) (by positivity))
      (fun k hk => hstep_bound k (mem_filter.mp hk).2)
  rw [prod_mul_distrib] at hprod_ge
  have hsum_exp_le : ∑ k ∈ I, 2 ^ (m - k.1) ≤ 2 ^ m := by
    have hbij : ∑ k ∈ I, 2 ^ (m - k.1) = ∑ j ∈ Ico 1 m, 2 ^ j := by
      refine sum_nbij' (fun k => m - k.1)
        (fun j => if h : m - j < m then ⟨m - j, h⟩ else ⟨0, by omega⟩) ?_ ?_ ?_ ?_ ?_
      · intro k hk; rw [mem_filter] at hk; rw [mem_Ico]; omega
      · intro j hj
        rw [mem_Ico] at hj
        have hlt : m - j < m := by omega
        simp only [hlt, ↓reduceDIte, I, mem_filter, mem_univ, true_and]
        omega
      · intro k hk
        rw [mem_filter] at hk
        have hlt : m - (m - k.1) < m := by omega
        simp only [hlt, ↓reduceDIte, Fin.ext_iff]
        omega
      · intro j hj
        rw [mem_Ico] at hj
        have hlt : m - j < m := by omega
        simp only [hlt, ↓reduceDIte]
        omega
      · intro _ _; rfl
    rw [hbij]
    have hgeom : ∑ j ∈ range m, 2 ^ j = 2 ^ m - 1 := by
      have := Nat.geomSum_eq (by norm_num : 2 ≤ 2) m
      simpa using this
    have hsub : Ico 1 m ⊆ range m := fun j hj => mem_range.mpr (mem_Ico.mp hj).2
    calc
      ∑ j ∈ Ico 1 m, 2 ^ j ≤ ∑ j ∈ range m, 2 ^ j := sum_le_sum_of_subset hsub
      _ = 2 ^ m - 1 := hgeom
      _ ≤ 2 ^ m := Nat.sub_le _ _
  have hpow_prod : ε ^ (2 ^ m) ≤ ∏ k ∈ I, ε ^ (2 ^ (m - k.1)) := by
    rw [prod_pow_eq_pow_sum]
    exact pow_le_pow_of_le_one hε hε_le1 hsum_exp_le
  have hfrac_nn : 0 ≤ ∏ k ∈ I,
      (1 : ℝ) / (((max (n k) (∑ j ∈ gurvitsPrefixIdx m k.1, n j) : ℕ) : ℝ) + 1) :=
    prod_nonneg fun _ _ => by positivity
  have hprobE_nn : 0 ≤ prob μ (fun T => ∑ i : Fin m, (T ∩ F i).card = ∑ i : Fin m, n i) :=
    prob_nonneg hprob _
  have hcomb : ε ^ (2 ^ m) *
      (∏ k ∈ I, (1 : ℝ) / (((max (n k) (∑ j ∈ gurvitsPrefixIdx m k.1, n j) : ℕ) : ℝ) + 1)) ≤
      ∏ k ∈ I, prob (cond μ (gurvitsCondEvent F n (k.1 + 1))) (fun T => (T ∩ F k).card = n k) :=
    le_trans (mul_le_mul_of_nonneg_right hpow_prod hfrac_nn) hprod_ge
  rw [hchain1]
  calc
    ε ^ (2 ^ m) *
        (∏ k ∈ I, (1 : ℝ) / (((max (n k) (∑ j ∈ gurvitsPrefixIdx m k.1, n j) : ℕ) : ℝ) + 1)) *
        prob μ (fun T => ∑ i : Fin m, (T ∩ F i).card = ∑ i : Fin m, n i)
        ≤ (∏ k ∈ I, prob (cond μ (gurvitsCondEvent F n (k.1 + 1))) (fun T => (T ∩ F k).card = n k)) *
          prob μ (fun T => ∑ i : Fin m, (T ∩ F i).card = ∑ i : Fin m, n i) :=
          mul_le_mul_of_nonneg_right hcomb hprobE_nn
    _ = prob μ (fun T => ∑ i : Fin m, (T ∩ F i).card = ∑ i : Fin m, n i) *
        ∏ k ∈ I, prob (cond μ (gurvitsCondEvent F n (k.1 + 1))) (fun T => (T ∩ F k).card = n k) :=
        mul_comm _ _

end MetricTSP
