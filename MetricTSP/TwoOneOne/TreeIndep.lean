module

public import MetricTSP.Basic.Measures
public import MetricTSP.Basic.SpanningTrees

import MetricTSP.Prelim.StronglyRayleigh
import MetricTSP.Prelim.MaxEntropyTreeIndep
import MetricTSP.Gurvits.UpDownTruncation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Tree independence under conditioning for Section 5.4 and Appendix A

* `prob_cond_product_indep`: conditioning a product measure `product ν₁ ν₂ E₁ E₂` on predicates
  depending on the two disjoint factors preserves independence of events on the two factors.
* `cond_isTreeOn_union_indep`: for a max-entropy distribution `μ` on `(V, E)` and nonempty
  `u, v`, under `cond μ (u, v trees ∧ C_T = 0 ∧ u ∪ v tree)`, events depending only on
  `E(u ∪ v)` are independent of events depending only on `E \ E(u ∪ v)` (via
  `fact_2_8_maxEntropy`).
-/

public section

namespace MetricTSP.TwoOneOne

open Finset

variable {V : Type} [Fintype V] [DecidableEq V]

/-- Conditioning a product measure on two predicates depending on the two disjoint factors produces
a product measure, so events on the two factors remain independent. -/
theorem prob_cond_product_indep {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ν₁ ν₂ : Finset ι → ℝ} {E₁ E₂ : Finset ι}
    (hdisj : Disjoint E₁ E₂)
    (hs1 : IsSupportedOn ν₁ E₁) (hs2 : IsSupportedOn ν₂ E₂)
    {P₁ P₂ Q₁ Q₂ : Finset ι → Prop}
    (hP₁ : ∀ T, P₁ T ↔ P₁ (T ∩ E₁)) (hP₂ : ∀ T, P₂ T ↔ P₂ (T ∩ E₂))
    (hQ₁ : ∀ T, Q₁ T ↔ Q₁ (T ∩ E₁)) (hQ₂ : ∀ T, Q₂ T ↔ Q₂ (T ∩ E₂))
    (hpos : 0 < prob (product ν₁ ν₂ E₁ E₂) (fun T => P₁ T ∧ P₂ T)) :
    let ν := cond (product ν₁ ν₂ E₁ E₂) (fun T => P₁ T ∧ P₂ T)
    prob ν (fun T => Q₁ T ∧ Q₂ T) = prob ν Q₁ * prob ν Q₂ := by
  classical
  intro ν
  have hprod_prob : ∀ (R₁ R₂ : Finset ι → Prop),
      (∀ T, R₁ T ↔ R₁ (T ∩ E₁)) → (∀ T, R₂ T ↔ R₂ (T ∩ E₂)) →
      prob (product ν₁ ν₂ E₁ E₂) (fun T => R₁ T ∧ R₂ T) = prob ν₁ R₁ * prob ν₂ R₂ := by
    intro R₁ R₂ hR₁ hR₂
    have hsum_pow : prob (product ν₁ ν₂ E₁ E₂) (fun T => R₁ T ∧ R₂ T) =
        ∑ T ∈ (E₁ ∪ E₂).powerset,
          if R₁ (T ∩ E₁) ∧ R₂ (T ∩ E₂) then ν₁ (T ∩ E₁) * ν₂ (T ∩ E₂) else 0 := by
      unfold prob
      rw [← sum_subset (subset_univ (E₁ ∪ E₂).powerset)]
      · refine sum_congr rfl fun T hT => ?_
        have hsub : T ⊆ E₁ ∪ E₂ := mem_powerset.mp hT
        simp only [product, hsub, ↓reduceIte, hR₁ T, hR₂ T]
      · intro T _ hT
        have hnot : ¬ T ⊆ E₁ ∪ E₂ := by rwa [mem_powerset] at hT
        simp [product, hnot]
    have hbij : (∑ T ∈ (E₁ ∪ E₂).powerset,
          if R₁ (T ∩ E₁) ∧ R₂ (T ∩ E₂) then ν₁ (T ∩ E₁) * ν₂ (T ∩ E₂) else 0) =
        ∑ A ∈ E₁.powerset, ∑ B ∈ E₂.powerset,
          if R₁ A ∧ R₂ B then ν₁ A * ν₂ B else 0 := by
      rw [← sum_product']
      refine sum_bij (fun T _ => (T ∩ E₁, T ∩ E₂)) ?_ ?_ ?_ ?_
      · intro T _
        exact mem_product.mpr ⟨mem_powerset.mpr inter_subset_right, mem_powerset.mpr inter_subset_right⟩
      · intro T₁ hT₁ T₂ hT₂ heq
        rw [Prod.mk.injEq] at heq
        have a1 : T₁ = (T₁ ∩ E₁) ∪ (T₁ ∩ E₂) := by
          rw [← inter_union_distrib_left, inter_eq_left.mpr (mem_powerset.mp hT₁)]
        have a2 : T₂ = (T₂ ∩ E₁) ∪ (T₂ ∩ E₂) := by
          rw [← inter_union_distrib_left, inter_eq_left.mpr (mem_powerset.mp hT₂)]
        rw [a1, a2, heq.1, heq.2]
      · intro p hp
        rcases mem_product.mp hp with ⟨hA, hB⟩
        rw [mem_powerset] at hA hB
        refine ⟨p.1 ∪ p.2, mem_powerset.mpr (union_subset_union hA hB), ?_⟩
        rw [Prod.mk.injEq]
        exact ⟨by rw [union_inter_distrib_right, inter_eq_left.mpr hA,
            disjoint_iff_inter_eq_empty.mp (hdisj.symm.mono_left hB), union_empty],
          by rw [union_inter_distrib_right, inter_eq_left.mpr hB,
            disjoint_iff_inter_eq_empty.mp (hdisj.mono_left hA), empty_union]⟩
      · intro _ _; rfl
    have hfact : (∑ A ∈ E₁.powerset, ∑ B ∈ E₂.powerset,
          if R₁ A ∧ R₂ B then ν₁ A * ν₂ B else 0) =
        (∑ A ∈ E₁.powerset, if R₁ A then ν₁ A else 0) *
          (∑ B ∈ E₂.powerset, if R₂ B then ν₂ B else 0) := by
      rw [sum_mul_sum]
      refine sum_congr rfl fun A _ => sum_congr rfl fun B _ => ?_
      by_cases h1 : R₁ A <;> by_cases h2 : R₂ B <;> simp [h1, h2]
    have hE1 : ∑ A ∈ E₁.powerset, (if R₁ A then ν₁ A else 0) = prob ν₁ R₁ := by
      unfold prob
      refine sum_subset (subset_univ _) fun A _ hA => ?_
      have h0 : ν₁ A = 0 := by by_contra hne; exact hA (mem_powerset.mpr (hs1 A hne))
      simp [h0]
    have hE2 : ∑ B ∈ E₂.powerset, (if R₂ B then ν₂ B else 0) = prob ν₂ R₂ := by
      unfold prob
      refine sum_subset (subset_univ _) fun B _ hB => ?_
      have h0 : ν₂ B = 0 := by by_contra hne; exact hB (mem_powerset.mpr (hs2 B hne))
      simp [h0]
    rw [hsum_pow, hbij, hfact, hE1, hE2]
  have hden := hprod_prob P₁ P₂ hP₁ hP₂
  have h1ne : prob ν₁ P₁ ≠ 0 := by intro h0; rw [h0, zero_mul] at hden; linarith
  have h2ne : prob ν₂ P₂ ≠ 0 := by intro h0; rw [h0, mul_zero] at hden; linarith
  have hnum12 : prob (product ν₁ ν₂ E₁ E₂) (fun T => (Q₁ T ∧ Q₂ T) ∧ (P₁ T ∧ P₂ T)) =
      prob ν₁ (fun T => Q₁ T ∧ P₁ T) * prob ν₂ (fun T => Q₂ T ∧ P₂ T) := by
    rw [prob_congr (Q := fun T => (Q₁ T ∧ P₁ T) ∧ (Q₂ T ∧ P₂ T)) (fun _ _ => by tauto)]
    exact hprod_prob _ _ (fun T => by rw [hQ₁ T, hP₁ T]) (fun T => by rw [hQ₂ T, hP₂ T])
  have hnum1 : prob (product ν₁ ν₂ E₁ E₂) (fun T => Q₁ T ∧ (P₁ T ∧ P₂ T)) =
      prob ν₁ (fun T => Q₁ T ∧ P₁ T) * prob ν₂ P₂ := by
    rw [prob_congr (Q := fun T => (Q₁ T ∧ P₁ T) ∧ P₂ T) (fun _ _ => by tauto)]
    exact hprod_prob _ _ (fun T => by rw [hQ₁ T, hP₁ T]) hP₂
  have hnum2 : prob (product ν₁ ν₂ E₁ E₂) (fun T => Q₂ T ∧ (P₁ T ∧ P₂ T)) =
      prob ν₁ P₁ * prob ν₂ (fun T => Q₂ T ∧ P₂ T) := by
    rw [prob_congr (Q := fun T => P₁ T ∧ (Q₂ T ∧ P₂ T)) (fun _ _ => by tauto)]
    exact hprod_prob _ _ hP₁ (fun T => by rw [hQ₂ T, hP₂ T])
  simp only [ν, prob_cond_eq_div, hnum12, hnum1, hnum2, hden]
  field_simp [h1ne, h2ne]

/-- For a max-entropy distribution `μ` on `(V, E)`, nonempty `u`, any `v, C`, and
`ν = cond μ (u, v trees ∧ C_T = 0 ∧ u ∪ v tree)`: events depending only on `E(u ∪ v)` are
independent of events depending only on `E \ E(u ∪ v)` (via `fact_2_8_maxEntropy`). -/
theorem cond_isTreeOn_union_indep {E : Finset (Sym2 V)} {x : Sym2 V → ℝ}
    {μ : Finset (Sym2 V) → ℝ} {u v : Finset V} {C : Finset (Sym2 V)}
    (hE : ∀ e ∈ E, ¬ e.IsDiag) (hmax : IsMaxEntropyDist E x μ)
    (hu : u.Nonempty)
    (hpos : 0 < prob μ (fun T => IsTreeOn E u T ∧ IsTreeOn E v T ∧
      (C ∩ T).card = 0 ∧ IsTreeOn E (u ∪ v) T))
    {Q₁ Q₂ : Finset (Sym2 V) → Prop}
    (hQ₁ : ∀ T, Q₁ T ↔ Q₁ (T ∩ edgesIn E (u ∪ v)))
    (hQ₂ : ∀ T, Q₂ T ↔ Q₂ (T ∩ (E \ edgesIn E (u ∪ v)))) :
    let ν := cond μ (fun T => IsTreeOn E u T ∧ IsTreeOn E v T ∧
      (C ∩ T).card = 0 ∧ IsTreeOn E (u ∪ v) T)
    prob ν (fun T => Q₁ T ∧ Q₂ T) = prob ν Q₁ * prob ν Q₂ := by
  intro ν
  have hpos_uv : 0 < prob μ (IsTreeOn E (u ∪ v)) :=
    lt_of_lt_of_le hpos (prob_mono hmax.1.1 fun _ h => h.2.2.2)
  have h28 := fact_2_8_maxEntropy hE (hu.mono subset_union_left) hmax hpos_uv
  let E₁ := edgesIn E (u ∪ v)
  let E₂ := E \ edgesIn E (u ∪ v)
  let μ_uv := cond μ (IsTreeOn E (u ∪ v))
  let ν₁ := projection μ_uv E₁
  let ν₂ := projection μ_uv E₂
  have hprod : μ_uv = product ν₁ ν₂ E₁ E₂ := h28.1
  have hν₁_supp : IsSupportedOn ν₁ E₁ := fun A hA => by
    by_contra h; exact hA (by simp [ν₁, projection, h])
  have hν₂_supp : IsSupportedOn ν₂ E₂ := fun B hB => by
    by_contra h; exact hB (by simp [ν₂, projection, h])
  let P₁ : Finset (Sym2 V) → Prop := fun T =>
    IsTreeOn E u T ∧ IsTreeOn E v T ∧ ((C ∩ E₁) ∩ T).card = 0
  let P₂ : Finset (Sym2 V) → Prop := fun T => ((C ∩ E₂) ∩ T).card = 0
  have hP₁ : ∀ T, P₁ T ↔ P₁ (T ∩ E₁) := by
    intro T
    have hu_sub : edgesIn E u ⊆ E₁ := by
      intro e he; induction e using Sym2.ind with | _ a b =>
        rcases mem_edgesIn.mp he with ⟨heE, ha, hb⟩
        exact mem_edgesIn.mpr ⟨heE, subset_union_left ha, subset_union_left hb⟩
    have hv_sub : edgesIn E v ⊆ E₁ := by
      intro e he; induction e using Sym2.ind with | _ a b =>
        rcases mem_edgesIn.mp he with ⟨heE, ha, hb⟩
        exact mem_edgesIn.mpr ⟨heE, subset_union_right ha, subset_union_right hb⟩
    have h1 : edgesIn E u ∩ (T ∩ E₁) = edgesIn E u ∩ T := by
      rw [← inter_assoc, inter_comm (edgesIn E u) T, inter_assoc, inter_eq_left.mpr hu_sub, inter_comm]
    have h2 : edgesIn E v ∩ (T ∩ E₁) = edgesIn E v ∩ T := by
      rw [← inter_assoc, inter_comm (edgesIn E v) T, inter_assoc, inter_eq_left.mpr hv_sub, inter_comm]
    have h3 : (C ∩ E₁) ∩ (T ∩ E₁) = (C ∩ E₁) ∩ T := by
      rw [← inter_assoc, inter_comm (C ∩ E₁) T, inter_assoc,
        inter_eq_left.mpr inter_subset_right, inter_comm]
    simp only [P₁, IsTreeOn, h1, h2, h3]
  have hP₂ : ∀ T, P₂ T ↔ P₂ (T ∩ E₂) := by
    intro T
    have h3 : (C ∩ E₂) ∩ (T ∩ E₂) = (C ∩ E₂) ∩ T := by
      rw [← inter_assoc, inter_comm (C ∩ E₂) T, inter_assoc,
        inter_eq_left.mpr inter_subset_right, inter_comm]
    simp only [P₂, h3]
  have hC_split : ∀ T, T ⊆ E → ((C ∩ T).card = 0 ↔ ((C ∩ E₁) ∩ T).card = 0 ∧ ((C ∩ E₂) ∩ T).card = 0) := by
    intro T hTE
    have hunion : E₁ ∪ E₂ = E := union_sdiff_of_subset (edgesIn_subset E (u ∪ v))
    have heq : C ∩ T = ((C ∩ E₁) ∩ T) ∪ ((C ∩ E₂) ∩ T) := by
      ext e
      simp only [mem_inter, mem_union]
      constructor
      · rintro ⟨heC, heT⟩
        have heE : e ∈ E₁ ∪ E₂ := hunion ▸ hTE heT
        rcases mem_union.mp heE with h1 | h2
        · exact Or.inl ⟨⟨heC, h1⟩, heT⟩
        · exact Or.inr ⟨⟨heC, h2⟩, heT⟩
      · rintro (⟨⟨heC, _⟩, heT⟩ | ⟨⟨heC, _⟩, heT⟩) <;> exact ⟨heC, heT⟩
    simp only [Finset.card_eq_zero, heq, union_eq_empty]
  have hcond_eq : ν = cond μ_uv (fun T => P₁ T ∧ P₂ T) := by
    have h1 : ν = cond μ (fun T => (P₁ T ∧ P₂ T) ∧ IsTreeOn E (u ∪ v) T) := by
      refine cond_congr_support fun T hT => ?_
      have hTE : T ⊆ E := (hmax.1.2 T hT).1
      simp only [P₁, P₂, hC_split T hTE]
      tauto
    have hpos' : 0 < prob μ (fun T => (P₁ T ∧ P₂ T) ∧ IsTreeOn E (u ∪ v) T) := by
      refine lt_of_lt_of_eq hpos (prob_congr fun T hT => ?_)
      have hTE : T ⊆ E := (hmax.1.2 T hT).1
      simp only [P₁, P₂, hC_split T hTE]
      tauto
    rw [h1, ← cond_cond hpos' hmax.1.1]
  have hpos_prod : 0 < prob (product ν₁ ν₂ E₁ E₂) (fun T => P₁ T ∧ P₂ T) := by
    rw [← hprod, prob_cond_eq_div]
    have hnum_pos : 0 < prob μ (fun T => (P₁ T ∧ P₂ T) ∧ IsTreeOn E (u ∪ v) T) := by
      refine lt_of_lt_of_eq hpos (prob_congr fun T hT => ?_)
      have hTE : T ⊆ E := (hmax.1.2 T hT).1
      simp only [P₁, P₂, hC_split T hTE]
      tauto
    exact div_pos hnum_pos hpos_uv
  rw [hcond_eq, hprod]
  exact prob_cond_product_indep disjoint_sdiff hν₁_supp hν₂_supp hP₁ hP₂ hQ₁ hQ₂ hpos_prod

end MetricTSP.TwoOneOne

end -- public section
