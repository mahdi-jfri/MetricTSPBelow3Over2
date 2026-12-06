module

public import MetricTSP.Cited.StronglyRayleigh

import MetricTSP.Cited.Proofs.BridgeSR
import MetricTSP.Cited.Proofs.Homogenization
import TSPGap.Coupling
import TSPGap.AdjacentLayers
import TSPGap.FederMihail

/-!
# Proofs of truncation closure, Theorem 2.10, and negative association

Proves three interfaces from `MetricTSP/Cited/StronglyRayleigh.lean`:
* `srClosedTruncation : SRClosedTruncation`
* `theorem_2_10 : Theorem_2_10_Statement`
* `srNegativelyAssociated : SRNegativelyAssociated`

All three lift arbitrary (non-homogeneous) strongly Rayleigh probability measures via
symmetric homogenization (`exists_symHomog`) and apply the homogeneous results in `TSPGap`
(`TSPGap.isRealStable_projLayer_interval`, `TSPGap.exists_adjacent_covering`,
`TSPGap.negCorrelated_of_disjoint_monotone`).
-/

@[expose] public section

namespace MetricTSP

open Finset

/-! ### Helper: `projLayer` of `symHomog μ d` onto the left coordinates -/

private noncomputable def inlEmb (ι : Type*) (d : ℕ) : ι ↪ ι ⊕ Fin d :=
  ⟨Sum.inl, Sum.inl_injective⟩

private theorem projLayer_symHomog_map {ι : Type*} [Fintype ι] [DecidableEq ι]
    {μ : Finset ι → ℝ} {d : ℕ}
    (hfib : ∀ f : Finset ι → ℝ,
      ∑ T : Finset (ι ⊕ Fin d), symHomog μ d T * f (leftPart T) = ∑ A : Finset ι, μ A * f A)
    (k : ℕ) (A : Finset ι) :
    TSPGap.projLayer (symHomog μ d) ((univ : Finset ι).map (inlEmb ι d)) k (A.map (inlEmb ι d)) =
      if A.card = k then μ A else 0 := by
  classical
  unfold TSPGap.projLayer
  rw [Finset.card_map]
  split_ifs with hcard
  · have hsum : ∑ S ∈ univ.filter
        (fun S : Finset (ι ⊕ Fin d) => S ∩ univ.map (inlEmb ι d) = A.map (inlEmb ι d)),
        symHomog μ d S =
        ∑ S : Finset (ι ⊕ Fin d), symHomog μ d S * (if leftPart S = A then 1 else 0) := by
      rw [sum_filter]
      refine sum_congr rfl fun S _ => ?_
      have hiff : S ∩ univ.map (inlEmb ι d) = A.map (inlEmb ι d) ↔ leftPart S = A := by
        rw [show inlEmb ι d = ⟨Sum.inl, Sum.inl_injective⟩ from rfl,
          inter_univ_map_inl_eq_leftPart_map]
        exact ⟨fun h => map_injective ⟨Sum.inl, Sum.inl_injective⟩ h, fun h => by rw [h]⟩
      by_cases h : leftPart S = A
      · simp [hiff.mpr h, h]
      · simp [mt hiff.mp h, h]
    rw [hsum, hfib (fun B => if B = A then 1 else 0)]
    rw [sum_eq_single A]
    · simp
    · intro B _ hBA; simp [hBA]
    · intro h; exact absurd (mem_univ A) h
  · rfl

private theorem totalMass_projLayer_symHomog {ι : Type*} [Fintype ι] [DecidableEq ι]
    {μ : Finset ι → ℝ} {d : ℕ}
    (hfib : ∀ f : Finset ι → ℝ,
      ∑ T : Finset (ι ⊕ Fin d), symHomog μ d T * f (leftPart T) = ∑ A : Finset ι, μ A * f A)
    (k : ℕ) :
    TSPGap.totalMass (TSPGap.projLayer (symHomog μ d) ((univ : Finset ι).map (inlEmb ι d)) k) =
      rankSeq μ k := by
  classical
  rw [TSPGap.totalMass_projLayer, TSPGap.weightMass, rankSeq, prob]
  trans (∑ S : Finset (ι ⊕ Fin d), symHomog μ d S * (if (leftPart S).card = k then 1 else 0))
  · refine sum_congr rfl fun S _ => ?_
    have hcard_eq : (S ∩ univ.map (inlEmb ι d)).card = (leftPart S).card := by
      rw [show inlEmb ι d = ⟨Sum.inl, Sum.inl_injective⟩ from rfl,
        inter_univ_map_inl_eq_leftPart_map, Finset.card_map]
    by_cases h : (leftPart S).card = k
    · have h' : (S ∩ univ.map (inlEmb ι d)).card = k := hcard_eq.trans h
      simp [h, h']
    · have h' : (S ∩ univ.map (inlEmb ι d)).card ≠ k := fun hc => h (hcard_eq.symm.trans hc)
      simp [h, h']
  · rw [hfib (fun A => if A.card = k then 1 else 0)]
    exact sum_congr rfl fun A _ => by by_cases h : A.card = k <;> simp [h]

private theorem eq_map_inl_of_subset_univ_map {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ℕ}
    {U : Finset (ι ⊕ Fin d)} (hU : U ⊆ (univ : Finset ι).map (inlEmb ι d)) :
    U = (leftPart U).map (inlEmb ι d) := by
  have h1 := inter_univ_map_inl_eq_leftPart_map U
  dsimp only [inlEmb] at hU ⊢
  rw [inter_eq_left.mpr hU] at h1
  exact h1

private theorem sum_map_inl_eq_sum_filter {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ℕ}
    (g : Finset (ι ⊕ Fin d) → ℝ)
    (hzero : ∀ U : Finset (ι ⊕ Fin d), ¬ U ⊆ (univ : Finset ι).map (inlEmb ι d) → g U = 0) :
    ∑ A : Finset ι, g (A.map (inlEmb ι d)) = ∑ U : Finset (ι ⊕ Fin d), g U := by
  classical
  let F : Finset (ι ⊕ Fin d) := (univ : Finset ι).map (inlEmb ι d)
  rw [← sum_filter_add_sum_filter_not (univ : Finset (Finset (ι ⊕ Fin d))) (fun U => U ⊆ F)]
  have hhi : ∑ U ∈ univ.filter (fun U : Finset (ι ⊕ Fin d) => ¬ U ⊆ F), g U = 0 :=
    sum_eq_zero fun U hU => hzero U (mem_filter.mp hU).2
  rw [hhi, add_zero]
  refine sum_bij (fun A _ => A.map (inlEmb ι d)) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro A _
    refine mem_filter.mpr ⟨mem_univ _, fun x hx => ?_⟩
    obtain ⟨e, _, rfl⟩ := mem_map.mp hx
    exact mem_map.mpr ⟨e, mem_univ e, rfl⟩
  · intro A₁ _ A₂ _ h; exact map_injective (inlEmb ι d) h
  · intro U hU
    exact ⟨leftPart U, mem_univ _, (eq_map_inl_of_subset_univ_map (mem_filter.mp hU).2).symm⟩

/-! ### 1. Truncation closure (`SRClosedTruncation`) -/

/-- Section 2.4 (`preliminaries.tex:223-224`), `[BBL09]`: SR probability measures are closed under
truncation `μ_k` whenever `rankSeq μ k > 0`. -/
theorem srClosedTruncation : SRClosedTruncation := by
  intro ι _ _ μ k hprob hSR hk
  classical
  obtain ⟨d, _, hnn, hrank, htot, hst, hfib⟩ := exists_symHomog hprob hSR
  let F : Finset (ι ⊕ Fin d) := (univ : Finset ι).map (inlEmb ι d)
  obtain ⟨a, b, hab, hbd, hiff, hsupp⟩ := TSPGap.exists_layer_interval hst hrank hnn htot F
  have hmass_k : TSPGap.totalMass (TSPGap.projLayer (symHomog μ d) F k) = rankSeq μ k :=
    totalMass_projLayer_symHomog hfib k
  have hk_ab : a ≤ k ∧ k ≤ b := (hiff k).mp (hmass_k.symm ▸ hk)
  have hst_layer : TSPGap.IsRealStable (TSPGap.genPoly (TSPGap.projLayer (symHomog μ d) F k)) :=
    TSPGap.isRealStable_projLayer_interval hst hrank hnn hab hbd hiff hsupp k hk_ab.1 hk_ab.2
  rw [← isStronglyRayleigh_iff_isRealStable] at hst_layer
  intro z hz
  let zw : ι ⊕ Fin d → ℂ := Sum.elim z (fun _ => Complex.I)
  have hzw : ∀ o : ι ⊕ Fin d, 0 < (zw o).im := fun o => by
    cases o with
    | inl e => exact hz e
    | inr _ => simp [zw]
  have hne := hst_layer zw hzw
  have hgen_eq : genPoly (TSPGap.projLayer (symHomog μ d) F k) zw =
      (rankSeq μ k : ℂ) * genPoly (truncation μ k) z := by
    unfold genPoly
    rw [mul_sum]
    have hsum_sub : ∑ U : Finset (ι ⊕ Fin d),
        (TSPGap.projLayer (symHomog μ d) F k U : ℂ) * ∏ o ∈ U, zw o =
        ∑ U ∈ univ.filter (fun U : Finset (ι ⊕ Fin d) => U ⊆ F),
          (TSPGap.projLayer (symHomog μ d) F k U : ℂ) * ∏ o ∈ U, zw o := by
      rw [← sum_filter_add_sum_filter_not univ (fun U : Finset (ι ⊕ Fin d) => U ⊆ F)]
      have hzero : ∑ U ∈ univ.filter (fun U : Finset (ι ⊕ Fin d) => ¬ U ⊆ F),
          (TSPGap.projLayer (symHomog μ d) F k U : ℂ) * ∏ o ∈ U, zw o = 0 :=
        sum_eq_zero fun U hU => by
          have hnot : ¬ U ⊆ F := (mem_filter.mp hU).2
          have hw0 : TSPGap.projLayer (symHomog μ d) F k U = 0 := by
            by_contra hne0
            exact hnot (TSPGap.weightSupportedOn_projLayer (symHomog μ d) F k U hne0)
          simp [hw0]
      rw [hzero, add_zero]
    rw [hsum_sub]
    symm
    refine sum_bij (fun A _ => A.map (inlEmb ι d)) ?_ ?_ ?_ ?_
    · intro A _
      refine mem_filter.mpr ⟨mem_univ _, fun x hx => ?_⟩
      obtain ⟨e, _, rfl⟩ := mem_map.mp hx
      exact mem_map.mpr ⟨e, mem_univ e, rfl⟩
    · intro A₁ _ A₂ _ h; exact map_injective (inlEmb ι d) h
    · intro U hU
      exact ⟨leftPart U, mem_univ _, (eq_map_inl_of_subset_univ_map (mem_filter.mp hU).2).symm⟩
    · intro A _
      rw [projLayer_symHomog_map hfib k A, Finset.prod_map]
      simp only [inlEmb, Function.Embedding.coeFn_mk, zw, Sum.elim_inl, truncation]
      have hrank_eq : (∑ S : Finset ι, if S.card = k then μ S else 0) = rankSeq μ k := by
        unfold rankSeq prob
        exact sum_congr rfl fun S _ => by by_cases h : S.card = k <;> simp [h]
      rw [hrank_eq]
      by_cases hAc : A.card = k
      · simp only [hAc, ↓reduceIte, Complex.ofReal_div]
        have hkC : (rankSeq μ k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk.ne'
        field_simp [hkC]
      · simp [hAc]
  rw [hgen_eq] at hne
  exact fun h0 => hne (by rw [h0, mul_zero])

/-! ### 2. Theorem 2.10 (`Theorem_2_10_Statement`) -/

/-- Theorem 2.10 (`thm:stochDom`, `[BBL09]`): if `μ` is strongly Rayleigh and `μ_k, μ_{k+1}` are
well-defined, then `μ_k ⪯ μ_{k+1}`. -/
theorem theorem_2_10 : Theorem_2_10_Statement := by
  intro ι _ _ μ k hprob hSR hk hk1
  classical
  obtain ⟨d, _, hnn, hrank, htot, hst, hfib⟩ := exists_symHomog hprob hSR
  let F : Finset (ι ⊕ Fin d) := (univ : Finset ι).map (inlEmb ι d)
  obtain ⟨z, hz0, hzsupp, hrow, hcol⟩ := TSPGap.exists_adjacent_covering hst hrank hnn htot F k
  have hmk : TSPGap.totalMass (TSPGap.projLayer (symHomog μ d) F k) = rankSeq μ k :=
    totalMass_projLayer_symHomog hfib k
  have hmk1 : TSPGap.totalMass (TSPGap.projLayer (symHomog μ d) F (k + 1)) = rankSeq μ (k + 1) :=
    totalMass_projLayer_symHomog hfib (k + 1)
  have hprod_pos : 0 < rankSeq μ k * rankSeq μ (k + 1) := mul_pos hk hk1
  have hz_sub_F : ∀ U V, z U V ≠ 0 → U ⊆ F ∧ V ⊆ F := by
    intro U V hne
    have hpos : 0 < z U V := lt_of_le_of_ne (hz0 U V) (Ne.symm hne)
    constructor
    · have hrow_pos : 0 < ∑ V', z U V' :=
        lt_of_lt_of_le hpos (single_le_sum (fun V' _ => hz0 U V') (mem_univ V))
      rw [hrow U] at hrow_pos
      have hU_ne : TSPGap.projLayer (symHomog μ d) F k U ≠ 0 := fun h0 => by
        rw [h0, mul_zero] at hrow_pos; exact lt_irrefl 0 hrow_pos
      exact TSPGap.weightSupportedOn_projLayer (symHomog μ d) F k U hU_ne
    · have hcol_pos : 0 < ∑ U', z U' V :=
        lt_of_lt_of_le hpos (single_le_sum (fun U' _ => hz0 U' V) (mem_univ U))
      rw [hcol V] at hcol_pos
      have hV_ne : TSPGap.projLayer (symHomog μ d) F (k + 1) V ≠ 0 := fun h0 => by
        rw [h0, mul_zero] at hcol_pos; exact lt_irrefl 0 hcol_pos
      exact TSPGap.weightSupportedOn_projLayer (symHomog μ d) F (k + 1) V hV_ne
  let ρ : Finset ι → Finset ι → ℝ :=
    fun A B => z (A.map (inlEmb ι d)) (B.map (inlEmb ι d)) / (rankSeq μ k * rankSeq μ (k + 1))
  refine ⟨ρ, fun A B => div_nonneg (hz0 _ _) hprod_pos.le, ?_, ?_, ?_⟩
  · intro A
    dsimp only [ρ]
    rw [← sum_div, sum_map_inl_eq_sum_filter (fun V => z (A.map (inlEmb ι d)) V)
      (fun V hV => by by_contra hne; exact hV (hz_sub_F _ _ hne).2),
      hrow, hmk1, projLayer_symHomog_map hfib k A]
    unfold truncation
    have hrank_eq : (∑ S : Finset ι, if S.card = k then μ S else 0) = rankSeq μ k := by
      unfold rankSeq prob
      exact sum_congr rfl fun S _ => by by_cases h : S.card = k <;> simp [h]
    rw [hrank_eq]
    by_cases hAc : A.card = k
    · simp only [hAc, ↓reduceIte]; field_simp [hk.ne', hk1.ne']
    · simp [hAc]
  · intro B
    dsimp only [ρ]
    rw [← sum_div, sum_map_inl_eq_sum_filter (fun U => z U (B.map (inlEmb ι d)))
      (fun U hU => by by_contra hne; exact hU (hz_sub_F _ _ hne).1),
      hcol, hmk, projLayer_symHomog_map hfib (k + 1) B]
    unfold truncation
    have hrank_eq : (∑ S : Finset ι, if S.card = k + 1 then μ S else 0) = rankSeq μ (k + 1) := by
      unfold rankSeq prob
      exact sum_congr rfl fun S _ => by by_cases h : S.card = k + 1 <;> simp [h]
    rw [hrank_eq]
    by_cases hBc : B.card = k + 1
    · simp only [hBc, ↓reduceIte]; field_simp [hk.ne', hk1.ne']
    · simp [hBc]
  · intro A B hpos
    have hz_ne : z (A.map (inlEmb ι d)) (B.map (inlEmb ι d)) ≠ 0 := by
      intro h0
      simp only [ρ, h0, zero_div] at hpos
      exact lt_irrefl 0 hpos
    have hsub := (hzsupp _ _ hz_ne).1
    intro e he
    have he' : Sum.inl e ∈ B.map (inlEmb ι d) := hsub (mem_map.mpr ⟨e, he, rfl⟩)
    obtain ⟨e', he', heq⟩ := mem_map.mp he'
    exact Sum.inl.inj heq ▸ he'

/-! ### 3. Negative association (`SRNegativelyAssociated`) -/

/-- Event-level negative association for arbitrary SR probability measures, obtained by applying
Feder–Mihail (`TSPGap.negCorrelated_of_disjoint_monotone`) to the symmetric homogenization. -/
private theorem sr_negAssoc_events {ι : Type*} [Fintype ι] [DecidableEq ι]
    {μ : Finset ι → ℝ} (hprob : IsProbMeasure μ) (hSR : IsStronglyRayleigh μ)
    {A B : Finset ι → Prop} {F G : Finset ι}
    (hdisj : Disjoint F G)
    (hA_up : IsUpwardEvent A) (hB_up : IsUpwardEvent B)
    (hA_dep : ∀ S T, S ∩ F = T ∩ F → (A S ↔ A T))
    (hB_dep : ∀ S T, S ∩ G = T ∩ G → (B S ↔ B T)) :
    prob μ (fun S => A S ∧ B S) ≤ prob μ A * prob μ B := by
  classical
  obtain ⟨d, _, hnn, hrank, htot, hst, hfib⟩ := exists_symHomog hprob hSR
  let A' : Finset (ι ⊕ Fin d) → Prop := fun T => A (leftPart T)
  let B' : Finset (ι ⊕ Fin d) → Prop := fun T => B (leftPart T)
  have hleft_mono : ∀ T₁ T₂ : Finset (ι ⊕ Fin d), T₁ ⊆ T₂ → leftPart T₁ ⊆ leftPart T₂ := by
    intro T₁ T₂ hsub e he
    exact Finset.mem_preimage.mpr (hsub (Finset.mem_preimage.mp he))
  have hA'_mono : Monotone A' := fun T₁ T₂ hsub h => hA_up _ _ (hleft_mono T₁ T₂ hsub) h
  have hB'_mono : Monotone B' := fun T₁ T₂ hsub h => hB_up _ _ (hleft_mono T₁ T₂ hsub) h
  have hleft_inter : ∀ (K : Finset ι) (T₁ T₂ : Finset (ι ⊕ Fin d)),
      T₁ ∩ K.map (inlEmb ι d) = T₂ ∩ K.map (inlEmb ι d) →
      leftPart T₁ ∩ K = leftPart T₂ ∩ K := by
    intro K T₁ T₂ heq
    ext e
    simp only [mem_inter, leftPart]
    constructor
    · rintro ⟨heT₁, heK⟩
      have hm : (Sum.inl e : ι ⊕ Fin d) ∈ T₁ ∩ K.map (inlEmb ι d) :=
        mem_inter.mpr ⟨Finset.mem_preimage.mp heT₁, mem_map.mpr ⟨e, heK, rfl⟩⟩
      rw [heq] at hm
      exact ⟨Finset.mem_preimage.mpr (mem_inter.mp hm).1, heK⟩
    · rintro ⟨heT₂, heK⟩
      have hm : (Sum.inl e : ι ⊕ Fin d) ∈ T₂ ∩ K.map (inlEmb ι d) :=
        mem_inter.mpr ⟨Finset.mem_preimage.mp heT₂, mem_map.mpr ⟨e, heK, rfl⟩⟩
      rw [← heq] at hm
      exact ⟨Finset.mem_preimage.mpr (mem_inter.mp hm).1, heK⟩
  have hdA : TSPGap.EventDependsOn A' (F.map (inlEmb ι d)) := fun T₁ T₂ h =>
    hA_dep _ _ (hleft_inter F T₁ T₂ h)
  have hdB : TSPGap.EventDependsOn B' (G.map (inlEmb ι d)) := fun T₁ T₂ h =>
    hB_dep _ _ (hleft_inter G T₁ T₂ h)
  have hdisj' : Disjoint (F.map (inlEmb ι d)) (G.map (inlEmb ι d)) :=
    Finset.disjoint_map (inlEmb ι d) |>.mpr hdisj
  have hnc := TSPGap.negCorrelated_of_disjoint_monotone hnn hrank (fun _ _ => subset_univ _)
    (TSPGap.rayleighNonneg_genPoly hst) hA'_mono hB'_mono hdA hdB
    (subset_univ _) (subset_univ _) hdisj'
  unfold TSPGap.NegCorrelated at hnc
  rw [htot, mul_one] at hnc
  have hmass_eq : ∀ P : Finset ι → Prop,
      TSPGap.weightMass (symHomog μ d) (fun T => P (leftPart T)) = prob μ P := by
    intro P
    unfold TSPGap.weightMass prob
    dsimp only
    have h1 : ∑ T : Finset (ι ⊕ Fin d), (if P (leftPart T) then symHomog μ d T else 0) =
        ∑ T : Finset (ι ⊕ Fin d), symHomog μ d T * (if P (leftPart T) then 1 else 0) :=
      sum_congr rfl fun T _ => by by_cases h : P (leftPart T) <;> simp [h]
    rw [h1, hfib (fun S => if P S then 1 else 0)]
    exact sum_congr rfl fun S _ => by by_cases h : P S <;> simp [h]
  change TSPGap.weightMass (symHomog μ d) (fun T => (fun S => A S ∧ B S) (leftPart T)) ≤
      TSPGap.weightMass (symHomog μ d) (fun T => A (leftPart T)) *
        TSPGap.weightMass (symHomog μ d) (fun T => B (leftPart T)) at hnc
  rwa [hmass_eq (fun S => A S ∧ B S), hmass_eq A, hmass_eq B] at hnc

open Classical in
/-- Finite layer-cake decomposition: any increasing function `f : Finset ι → ℝ` depending on `F`
is a constant plus a nonnegative linear combination of indicators of upward events depending on `F`.
-/
private theorem exists_layerCake_decomp {ι : Type*} [Fintype ι] [DecidableEq ι]
    {F : Finset ι} (f : Finset ι → ℝ) (hf_dep : DependsOn f F) (hf_inc : IsIncreasing f) :
    ∃ (c : ℝ) (m : ℕ) (w : Fin m → ℝ) (P : Fin m → Finset ι → Prop),
      (∀ i, 0 ≤ w i) ∧
      (∀ i, IsUpwardEvent (P i)) ∧
      (∀ i A B, A ∩ F = B ∩ F → (P i A ↔ P i B)) ∧
      (∀ S, f S = c + ∑ i : Fin m, w i * (if P i S then 1 else 0)) := by
  have main : ∀ n : ℕ, ∀ f : Finset ι → ℝ,
      (univ.image f).card ≤ n → DependsOn f F → IsIncreasing f →
      ∃ (c : ℝ) (m : ℕ) (w : Fin m → ℝ) (P : Fin m → Finset ι → Prop),
        (∀ i, 0 ≤ w i) ∧
        (∀ i, IsUpwardEvent (P i)) ∧
        (∀ i A B, A ∩ F = B ∩ F → (P i A ↔ P i B)) ∧
        (∀ S, f S = c + ∑ i : Fin m, w i * (if P i S then 1 else 0)) := by
    intro n
    induction n with
    | zero =>
      intro f hle _ _
      have hne : (univ.image f).Nonempty := ⟨f ∅, mem_image_of_mem f (mem_univ ∅)⟩
      have hpos : 0 < (univ.image f).card := card_pos.mpr hne
      omega
    | succ n ih =>
      intro f hle hf_dep hf_inc
      let s : Finset ℝ := univ.image f
      have hs_eq : s.card = (univ.image f).card := rfl
      have hs_ne : s.Nonempty := ⟨f ∅, mem_image_of_mem f (mem_univ ∅)⟩
      let c₀ : ℝ := s.min' hs_ne
      by_cases hcard1 : s.card ≤ 1
      · refine ⟨c₀, 0, Fin.elim0, Fin.elim0, fun i => i.elim0, fun i => i.elim0,
          fun i => i.elim0, fun S => ?_⟩
        simp only [Finset.univ_eq_empty, sum_empty, add_zero]
        exact Finset.card_le_one.mp hcard1 (f S) (mem_image_of_mem f (mem_univ S))
          c₀ (min'_mem s hs_ne)
      · push Not at hcard1
        let s' : Finset ℝ := s.erase c₀
        have hc₀_mem : c₀ ∈ s := min'_mem s hs_ne
        have hs'_card : s'.card = s.card - 1 := card_erase_of_mem hc₀_mem
        have hs'_ne : s'.Nonempty := card_pos.mp (by omega)
        let c₁ : ℝ := s'.min' hs'_ne
        have hc₁_mem : c₁ ∈ s' := min'_mem s' hs'_ne
        have hc₀_lt_c₁ : c₀ < c₁ := by
          have hmem : c₁ ∈ s := mem_of_mem_erase hc₁_mem
          have hne : c₁ ≠ c₀ := ne_of_mem_erase hc₁_mem
          exact lt_of_le_of_ne (min'_le s c₁ hmem) hne.symm
        let f' : Finset ι → ℝ := fun S => max (f S) c₁
        have hf'_img : univ.image f' ⊆ s' := by
          intro y hy
          obtain ⟨S, _, rfl⟩ := mem_image.mp hy
          by_cases h : f S = c₀
          · simp only [f', h, max_eq_right hc₀_lt_c₁.le]
            exact hc₁_mem
          · have hmem : f S ∈ s' := mem_erase.mpr ⟨h, mem_image_of_mem f (mem_univ S)⟩
            have hge : c₁ ≤ f S := min'_le s' (f S) hmem
            simp only [f', max_eq_left hge]
            exact hmem
        have hf'_card : (univ.image f').card ≤ n := by
          have := card_le_card hf'_img
          omega
        have hf'_dep : DependsOn f' F := fun A B hAB => by
          dsimp only [f']
          rw [hf_dep A B hAB]
        have hf'_inc : IsIncreasing f' := fun A B hAB => max_le_max_right c₁ (hf_inc A B hAB)
        obtain ⟨c', m', w', P', hw', hP'_up, hP'_dep, hf'_eq⟩ := ih f' hf'_card hf'_dep hf'_inc
        let P0 : Finset ι → Prop := fun S => c₁ ≤ f S
        refine ⟨c' - (c₁ - c₀), m' + 1, Fin.cons (c₁ - c₀) w', Fin.cons P0 P',
          ?_, ?_, ?_, ?_⟩
        · intro i
          refine Fin.cases ?_ hw' i
          simp only [Fin.cons_zero]
          linarith
        · intro i
          refine Fin.cases (fun A B hAB hA => le_trans hA (hf_inc A B hAB)) hP'_up i
        · intro i A B hAB
          refine Fin.cases ?_ (fun j => hP'_dep j A B hAB) i
          simp only [Fin.cons_zero, P0, hf_dep A B hAB]
        · intro S
          rw [Fin.sum_univ_succ]
          simp only [Fin.cons_zero, Fin.cons_succ]
          have hrel : f S = f' S - (c₁ - c₀) + (c₁ - c₀) * (if P0 S then 1 else 0) := by
            by_cases h : P0 S
            · have hle' : c₁ ≤ f S := h
              simp only [h, ↓reduceIte, f', max_eq_left hle', mul_one]
              ring
            · have hfS_eq : f S = c₀ := by
                by_contra hne
                have hmem : f S ∈ s' := mem_erase.mpr ⟨hne, mem_image_of_mem f (mem_univ S)⟩
                exact h (min'_le s' (f S) hmem)
              simp only [h, ↓reduceIte, f', hfS_eq, max_eq_right hc₀_lt_c₁.le, mul_zero]
              ring
          linarith [hrel, hf'_eq S]
  exact main (univ.image f).card f le_rfl hf_dep hf_inc

/-- Definition 2.9 (`def:negativeassociation`, `[BBL09, FM92]`): every strongly Rayleigh probability
measure is negatively associated. -/
theorem srNegativelyAssociated : SRNegativelyAssociated := by
  intro ι _ _ μ hprob hSR f g F G hdisj hf_dep hg_dep hf_inc hg_inc
  classical
  obtain ⟨cf, mf, wf, Pf, hwf, hPf_up, hPf_dep, hf_eq⟩ := exists_layerCake_decomp f hf_dep hf_inc
  obtain ⟨cg, mg, wg, Qg, hwg, hQg_up, hQg_dep, hg_eq⟩ := exists_layerCake_decomp g hg_dep hg_inc
  have hexp_ind : ∀ P : Finset ι → Prop,
      expect μ (fun S => if P S then (1 : ℝ) else 0) = prob μ P := by
    intro P
    unfold expect prob
    exact sum_congr rfl fun S _ => by by_cases h : P S <;> simp [h]
  have hexp_f : expect μ f = cf + ∑ i : Fin mf, wf i * prob μ (Pf i) := by
    unfold expect
    simp_rw [hf_eq, mul_add, sum_add_distrib, ← sum_mul, hprob.2, one_mul, mul_sum]
    rw [sum_comm]
    congr 1
    refine sum_congr rfl fun i _ => ?_
    rw [← hexp_ind (Pf i), expect, mul_sum]
    exact sum_congr rfl fun S _ => by ring
  have hexp_g : expect μ g = cg + ∑ j : Fin mg, wg j * prob μ (Qg j) := by
    unfold expect
    simp_rw [hg_eq, mul_add, sum_add_distrib, ← sum_mul, hprob.2, one_mul, mul_sum]
    rw [sum_comm]
    congr 1
    refine sum_congr rfl fun j _ => ?_
    rw [← hexp_ind (Qg j), expect, mul_sum]
    exact sum_congr rfl fun S _ => by ring
  have hexp_fg : expect μ (fun S => f S * g S) =
      cf * cg + cf * ∑ j : Fin mg, wg j * prob μ (Qg j) +
      cg * ∑ i : Fin mf, wf i * prob μ (Pf i) +
      ∑ i : Fin mf, ∑ j : Fin mg, wf i * wg j * prob μ (fun S => Pf i S ∧ Qg j S) := by
    have hprod_S : ∀ S : Finset ι, f S * g S =
        cf * cg +
        cf * ∑ j : Fin mg, wg j * (if Qg j S then (1 : ℝ) else 0) +
        cg * ∑ i : Fin mf, wf i * (if Pf i S then (1 : ℝ) else 0) +
        ∑ i : Fin mf, ∑ j : Fin mg,
          wf i * wg j * (if Pf i S ∧ Qg j S then (1 : ℝ) else 0) := by
      intro S
      rw [hf_eq S, hg_eq S]
      have hcross : (∑ i : Fin mf, wf i * (if Pf i S then (1 : ℝ) else 0)) *
          (∑ j : Fin mg, wg j * (if Qg j S then (1 : ℝ) else 0)) =
          ∑ i : Fin mf, ∑ j : Fin mg,
            wf i * wg j * (if Pf i S ∧ Qg j S then (1 : ℝ) else 0) := by
        rw [sum_mul_sum]
        refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
        by_cases h1 : Pf i S <;> by_cases h2 : Qg j S <;> simp [h1, h2]
      linear_combination hcross
    unfold expect
    simp_rw [hprod_S, mul_add, sum_add_distrib]
    have h1 : ∑ S : Finset ι, μ S * (cf * cg) = cf * cg := by
      rw [← sum_mul, hprob.2, one_mul]
    have h2 : ∑ S : Finset ι, μ S * (cf * ∑ j : Fin mg, wg j * (if Qg j S then (1 : ℝ) else 0)) =
        cf * ∑ j : Fin mg, wg j * prob μ (Qg j) := by
      simp_rw [← mul_assoc, mul_comm (μ _) cf, mul_assoc, ← mul_sum]
      congr 1
      simp_rw [mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun j _ => ?_
      rw [← hexp_ind (Qg j), expect, mul_sum]
      exact sum_congr rfl fun S _ => by ring
    have h3 : ∑ S : Finset ι, μ S * (cg * ∑ i : Fin mf, wf i * (if Pf i S then (1 : ℝ) else 0)) =
        cg * ∑ i : Fin mf, wf i * prob μ (Pf i) := by
      simp_rw [← mul_assoc, mul_comm (μ _) cg, mul_assoc, ← mul_sum]
      congr 1
      simp_rw [mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun i _ => ?_
      rw [← hexp_ind (Pf i), expect, mul_sum]
      exact sum_congr rfl fun S _ => by ring
    have h4 : ∑ S : Finset ι, μ S *
        ∑ i : Fin mf, ∑ j : Fin mg, wf i * wg j * (if Pf i S ∧ Qg j S then (1 : ℝ) else 0) =
        ∑ i : Fin mf, ∑ j : Fin mg, wf i * wg j * prob μ (fun S => Pf i S ∧ Qg j S) := by
      simp_rw [mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun i _ => ?_
      rw [sum_comm]
      refine sum_congr rfl fun j _ => ?_
      rw [← hexp_ind (fun S => Pf i S ∧ Qg j S), expect, mul_sum]
      exact sum_congr rfl fun S _ => by
        by_cases h : Pf i S ∧ Qg j S
        · simp [h]; ring
        · simp [h]
    rw [h1, h2, h3, h4]
  rw [hexp_fg, hexp_f, hexp_g]
  have hcross_le :
      ∑ i : Fin mf, ∑ j : Fin mg, wf i * wg j * prob μ (fun S => Pf i S ∧ Qg j S) ≤
      (∑ i : Fin mf, wf i * prob μ (Pf i)) * (∑ j : Fin mg, wg j * prob μ (Qg j)) := by
    rw [sum_mul_sum]
    refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
    have hna := sr_negAssoc_events hprob hSR hdisj (hPf_up i) (hQg_up j) (hPf_dep i) (hQg_dep j)
    have hmul := mul_le_mul_of_nonneg_left hna (mul_nonneg (hwf i) (hwg j))
    linarith
  linarith

end MetricTSP
