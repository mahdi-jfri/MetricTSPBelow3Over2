module

public import CslibFrontier.Foundations.Data.BitString.List.Binary
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bitstring splitting and Bernoulli threshold rounding for `sampleTree`

Elementary probability lemmas over finite uniform bit strings `Fin L → Bool` used in the output
distribution analysis of `MetricTSP.sampleTree`:

* `MetricTSP.SampleBits.bitThreshold_prob_error`: the fraction of `t`-bit strings `r` with
  `binaryValue (List.ofFn r) * Z < 2 ^ t * A` approximates `A / Z` within `1 / 2 ^ t` for
  `0 ≤ A ≤ Z` and `0 < Z`.
* `MetricTSP.SampleBits.splitBitsEquiv`, `list_ofFn_take_drop`, `prob_splitBits`: splitting
  `Fin (t + K') → Bool` into its first `t` bits and remaining `K'` bits factors probabilities.
* `MetricTSP.SampleBits.l1_step_bound`: one-step `L¹` error recursion for a mixture of two
  distributions.
-/

namespace MetricTSP.SampleBits

open Finset

/-! ### One-step Bernoulli threshold rounding error -/

private lemma card_binaryValue_filter_lt (t : ℕ) {A Z : ℤ} (hA : 0 ≤ A) (hAZ : A ≤ Z)
    (hZ : 0 < Z) :
    let K := ((Finset.univ : Finset (Fin t → Bool)).filter fun r =>
      (Cslib.BitString.binaryValue (List.ofFn r) : ℤ) * Z < ((2 ^ t : ℕ) : ℤ) * A).card
    ((2 ^ t : ℕ) : ℤ) * A ≤ (K : ℤ) * Z ∧ (K : ℤ) * Z ≤ ((2 ^ t : ℕ) : ℤ) * A + Z := by
  intro K
  let P : ℕ → Prop := fun b => (b : ℤ) * Z < ((2 ^ t : ℕ) : ℤ) * A
  let S : Finset ℕ := (Finset.range (2 ^ t)).filter P
  have hK_eq : K = S.card := by
    refine Finset.card_bij (fun r _ => Cslib.BitString.binaryValue (List.ofFn r)) ?_ ?_ ?_
    · intro r hr
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, S, Finset.mem_range, P] at hr ⊢
      refine ⟨?_, hr⟩
      have hlt := Cslib.BitString.binaryValue_lt_two_pow (List.ofFn r)
      simpa only [List.length_ofFn] using hlt
    · intro r₁ _ r₂ _ heq
      have hlen : (List.ofFn r₁).length = (List.ofFn r₂).length := by simp
      have hlist := Cslib.BitString.binaryValue_injective_of_length_eq hlen heq
      exact List.ofFn_injective hlist
    · intro b hb
      simp only [S, Finset.mem_filter, Finset.mem_range, P] at hb
      obtain ⟨r, hr⟩ := Cslib.BitString.exists_binaryValue_eq hb.1
      refine ⟨r, ?_, hr⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hr]
      exact hb.2
  have hdown : ∀ {a b : ℕ}, a ≤ b → P b → P a := fun {a b} hab hPb => by
    dsimp only [P] at hPb ⊢
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr hab) hZ.le) hPb
  have hS_eq : S = Finset.range S.card := by
    by_contra hne
    have hnot_sub : ¬ Finset.range S.card ⊆ S := by
      intro hsub
      exact hne ((Finset.eq_of_subset_of_card_le hsub (by simp)).symm)
    rw [Finset.not_subset] at hnot_sub
    rcases hnot_sub with ⟨a, ha_rng, ha_notS⟩
    have ha_lt : a < S.card := Finset.mem_range.mp ha_rng
    have hS_le : S.card ≤ (Finset.range (2 ^ t)).card := Finset.card_filter_le _ _
    simp only [Finset.card_range] at hS_le
    have ha_lt2 : a < 2 ^ t := lt_of_lt_of_le ha_lt hS_le
    have hnotPa : ¬ P a := fun hPa =>
      ha_notS (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ha_lt2, hPa⟩)
    have hS_sub : S ⊆ Finset.range a := by
      intro b hb
      rw [Finset.mem_range]
      by_contra hge
      exact hnotPa (hdown (not_lt.mp hge) (Finset.mem_filter.mp hb).2)
    have hcard_le := Finset.card_le_card hS_sub
    simp only [Finset.card_range] at hcard_le
    omega
  rw [hK_eq]
  constructor
  · by_cases hlt : S.card < 2 ^ t
    · have hnot : S.card ∉ S := by rw [hS_eq]; simp
      have hnotP : ¬ P S.card := fun hP =>
        hnot (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, hP⟩)
      exact not_lt.mp hnotP
    · have hge : 2 ^ t ≤ S.card := not_lt.mp hlt
      have hle : S.card ≤ 2 ^ t := by
        simpa using Finset.card_filter_le (Finset.range (2 ^ t)) P
      have heq : S.card = 2 ^ t := le_antisymm hle hge
      rw [heq]
      exact mul_le_mul_of_nonneg_left hAZ (Int.natCast_nonneg _)
  · cases hcard : S.card with
    | zero =>
      simp only [Nat.cast_zero, zero_mul]
      have : 0 ≤ ((2 ^ t : ℕ) : ℤ) * A := mul_nonneg (Int.natCast_nonneg _) hA
      omega
    | succ k =>
      have hk_mem : k ∈ S := by
        rw [hS_eq, hcard, Finset.mem_range]
        omega
      have hkP : P k := (Finset.mem_filter.mp hk_mem).2
      dsimp only [P] at hkP
      have hcast : ((k + 1 : ℕ) : ℤ) * Z = (k : ℤ) * Z + Z := by push_cast; ring
      rw [hcast]
      omega

@[expose] public section

/-- Rounding error of the integer threshold test `b * Z < 2 ^ t * A` over `b ∈ {0, 1}^t`. -/
lemma bitThreshold_prob_error (t : ℕ) {A Z : ℤ} (hA : 0 ≤ A) (hAZ : A ≤ Z) (hZ : 0 < Z) :
    let K := ((Finset.univ : Finset (Fin t → Bool)).filter fun r =>
      (Cslib.BitString.binaryValue (List.ofFn r) : ℤ) * Z < ((2 ^ t : ℕ) : ℤ) * A).card
    |(K : ℝ) / (2 : ℝ) ^ t - (A : ℝ) / (Z : ℝ)| ≤ 1 / (2 : ℝ) ^ t := by
  intro K
  obtain ⟨hlo, hhi⟩ := card_binaryValue_filter_lt t hA hAZ hZ
  have hloR : ((2 : ℝ) ^ t) * (A : ℝ) ≤ (K : ℝ) * (Z : ℝ) := by exact_mod_cast hlo
  have hhiR : (K : ℝ) * (Z : ℝ) ≤ ((2 : ℝ) ^ t) * (A : ℝ) + (Z : ℝ) := by exact_mod_cast hhi
  have h2t : (0 : ℝ) < (2 : ℝ) ^ t := by positivity
  have hZR : (0 : ℝ) < (Z : ℝ) := Int.cast_pos.mpr hZ
  have hprod : (0 : ℝ) < (2 : ℝ) ^ t * (Z : ℝ) := mul_pos h2t hZR
  have hdiff_ge : 0 ≤ (K : ℝ) / (2 : ℝ) ^ t - (A : ℝ) / (Z : ℝ) := by
    rw [sub_nonneg, div_le_div_iff₀ hZR h2t]
    linarith
  have hdiff_le : (K : ℝ) / (2 : ℝ) ^ t - (A : ℝ) / (Z : ℝ) ≤ 1 / (2 : ℝ) ^ t := by
    rw [div_sub_div _ _ h2t.ne' hZR.ne', div_le_div_iff₀ hprod h2t]
    nlinarith
  rw [abs_of_nonneg hdiff_ge]
  exact hdiff_le

/-- Split a bit string of length `t + K'` into its first `t` bits and remaining `K'` bits. -/
def splitBitsEquiv (t K' : ℕ) :
    (Fin (t + K') → Bool) ≃ (Fin t → Bool) × (Fin K' → Bool) where
  toFun r := (fun i => r (Fin.castAdd K' i), fun j => r (Fin.natAdd t j))
  invFun p := Fin.addCases p.1 p.2
  left_inv r := by
    funext k
    by_cases hk : k.1 < t
    · have hk_eq : k = Fin.castAdd K' ⟨k.1, hk⟩ := Fin.ext rfl
      dsimp only
      rw [hk_eq, Fin.addCases_left]
    · have hk' : k.1 - t < K' := by omega
      have hk_eq : k = Fin.natAdd t ⟨k.1 - t, hk'⟩ := Fin.ext (by dsimp [Fin.natAdd]; omega)
      dsimp only
      rw [hk_eq, Fin.addCases_right]
  right_inv p := by
    rcases p with ⟨u, v⟩
    ext i <;> simp

lemma list_ofFn_take_drop (t K' : ℕ) (r : Fin (t + K') → Bool) :
    (List.ofFn r).take t = List.ofFn (splitBitsEquiv t K' r).1 ∧
    (List.ofFn r).drop t = List.ofFn (splitBitsEquiv t K' r).2 := by
  constructor
  · refine List.ext_getElem (by simp) fun i h1 h2 => ?_
    simp [splitBitsEquiv]
  · refine List.ext_getElem (by simp) fun i h1 h2 => ?_
    simp [splitBitsEquiv, Fin.natAdd]

lemma prob_splitBits {α : Type*} [DecidableEq α] (t K' : ℕ)
    (cond : (Fin t → Bool) → Bool) (fYes fNo : (Fin K' → Bool) → α) (T : α) :
    let F : (Fin (t + K') → Bool) → α := fun r =>
      let p := splitBitsEquiv t K' r
      if cond p.1 then fYes p.2 else fNo p.2
    (((Finset.univ : Finset (Fin (t + K') → Bool)).filter fun r => F r = T).card : ℝ) /
        (2 : ℝ) ^ (t + K') =
      (((Finset.univ : Finset (Fin t → Bool)).filter fun u => cond u = true).card : ℝ) /
          (2 : ℝ) ^ t *
        ((((Finset.univ : Finset (Fin K' → Bool)).filter fun v => fYes v = T).card : ℝ) /
          (2 : ℝ) ^ K') +
      (((Finset.univ : Finset (Fin t → Bool)).filter fun u => cond u = false).card : ℝ) /
          (2 : ℝ) ^ t *
        ((((Finset.univ : Finset (Fin K' → Bool)).filter fun v => fNo v = T).card : ℝ) /
          (2 : ℝ) ^ K') := by
  intro F
  let S := (Finset.univ : Finset (Fin (t + K') → Bool)).filter fun r => F r = T
  let U1 := (Finset.univ : Finset (Fin t → Bool)).filter fun u => cond u = true
  let U0 := (Finset.univ : Finset (Fin t → Bool)).filter fun u => cond u = false
  let V1 := (Finset.univ : Finset (Fin K' → Bool)).filter fun v => fYes v = T
  let V0 := (Finset.univ : Finset (Fin K' → Bool)).filter fun v => fNo v = T
  have hcard : S.card = U1.card * V1.card + U0.card * V0.card := by
    have hdisj : Disjoint (U1 ×ˢ V1) (U0 ×ˢ V0) := by
      refine Finset.disjoint_left.mpr fun p hp1 hp0 => ?_
      have h1 : cond p.1 = true := (Finset.mem_filter.mp (Finset.mem_product.mp hp1).1).2
      have h0 : cond p.1 = false := (Finset.mem_filter.mp (Finset.mem_product.mp hp0).1).2
      rw [h1] at h0
      exact Bool.noConfusion h0
    rw [← Finset.card_product, ← Finset.card_product, ← Finset.card_union_of_disjoint hdisj]
    refine Finset.card_bij (fun r _ => splitBitsEquiv t K' r) ?_ ?_ ?_
    · intro r hr
      have hF : F r = T := (Finset.mem_filter.mp hr).2
      rw [Finset.mem_union]
      cases hc : cond (splitBitsEquiv t K' r).1
      · right
        rw [Finset.mem_product]
        refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
        simpa [F, hc] using hF
      · left
        rw [Finset.mem_product]
        refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
        simpa [F, hc] using hF
    · intro r₁ _ r₂ _ heq
      exact (splitBitsEquiv t K').injective heq
    · intro p hp
      refine ⟨(splitBitsEquiv t K').symm p, ?_, (splitBitsEquiv t K').apply_symm_apply p⟩
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      dsimp only [F]
      rw [(splitBitsEquiv t K').apply_symm_apply p]
      rcases Finset.mem_union.mp hp with hp1 | hp0
      · rcases Finset.mem_product.mp hp1 with ⟨hu, hv⟩
        simp [(Finset.mem_filter.mp hu).2, (Finset.mem_filter.mp hv).2]
      · rcases Finset.mem_product.mp hp0 with ⟨hu, hv⟩
        simp [(Finset.mem_filter.mp hu).2, (Finset.mem_filter.mp hv).2]
  change (S.card : ℝ) / (2 : ℝ) ^ (t + K') = _
  rw [hcard, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, pow_add]
  ring

lemma card_filter_false_add_true (t : ℕ) (cond : (Fin t → Bool) → Bool) :
    (((Finset.univ : Finset (Fin t → Bool)).filter fun u => cond u = false).card : ℝ) /
        (2 : ℝ) ^ t =
      1 - (((Finset.univ : Finset (Fin t → Bool)).filter fun u => cond u = true).card : ℝ) /
        (2 : ℝ) ^ t := by
  have hsum : ((Finset.univ : Finset (Fin t → Bool)).filter fun u => cond u = true).card +
      ((Finset.univ : Finset (Fin t → Bool)).filter fun u => cond u = false).card = 2 ^ t := by
    have hdisj : Disjoint
        ((Finset.univ : Finset (Fin t → Bool)).filter fun u => cond u = true)
        ((Finset.univ : Finset (Fin t → Bool)).filter fun u => cond u = false) := by
      refine Finset.disjoint_left.mpr fun u h1 h0 => ?_
      have ht := (Finset.mem_filter.mp h1).2
      have hf := (Finset.mem_filter.mp h0).2
      rw [ht] at hf
      exact Bool.noConfusion hf
    rw [← Finset.card_union_of_disjoint hdisj]
    have hunion : ((Finset.univ : Finset (Fin t → Bool)).filter fun u => cond u = true) ∪
        ((Finset.univ : Finset (Fin t → Bool)).filter fun u => cond u = false) = Finset.univ := by
      ext u
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      cases cond u <;> simp
    rw [hunion, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  have hsumR :
      (((Finset.univ : Finset (Fin t → Bool)).filter fun u => cond u = true).card : ℝ) +
      (((Finset.univ : Finset (Fin t → Bool)).filter fun u => cond u = false).card : ℝ) =
      (2 : ℝ) ^ t := by exact_mod_cast hsum
  have h2t : (0 : ℝ) < (2 : ℝ) ^ t := by positivity
  field_simp [h2t.ne']
  linarith

lemma l1_step_bound {α : Type*} [Fintype α]
    {pHat p ε1 ε0 δ : ℝ} {ν1 ν0 μ1 μ0 : α → ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hdiff : |pHat - p| ≤ δ)
    (hν1_nn : ∀ x, 0 ≤ ν1 x) (hν1_sum : ∑ x, ν1 x = 1)
    (hν0_nn : ∀ x, 0 ≤ ν0 x) (hν0_sum : ∑ x, ν0 x = 1)
    (h1 : p * ∑ x, |ν1 x - μ1 x| ≤ p * ε1)
    (h0 : (1 - p) * ∑ x, |ν0 x - μ0 x| ≤ (1 - p) * ε0) :
    ∑ x : α, |(pHat * ν1 x + (1 - pHat) * ν0 x) - (p * μ1 x + (1 - p) * μ0 x)| ≤
      2 * δ + p * ε1 + (1 - p) * ε0 := by
  have hpt : ∀ x : α,
      |(pHat * ν1 x + (1 - pHat) * ν0 x) - (p * μ1 x + (1 - p) * μ0 x)| ≤
        |pHat - p| * ν1 x + p * |ν1 x - μ1 x| +
          (|pHat - p| * ν0 x + (1 - p) * |ν0 x - μ0 x|) := by
    intro x
    have hre : (pHat * ν1 x + (1 - pHat) * ν0 x) - (p * μ1 x + (1 - p) * μ0 x) =
        ((pHat - p) * ν1 x + p * (ν1 x - μ1 x)) +
          (((1 - pHat) - (1 - p)) * ν0 x + (1 - p) * (ν0 x - μ0 x)) := by ring
    rw [hre]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul, abs_of_nonneg (hν1_nn x)]
      · rw [abs_mul, abs_of_nonneg hp0]
    · refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [show (1 - pHat) - (1 - p) = -(pHat - p) by ring, abs_mul, abs_neg,
          abs_of_nonneg (hν0_nn x)]
      · rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr hp1)]
  calc
    ∑ x : α, |(pHat * ν1 x + (1 - pHat) * ν0 x) - (p * μ1 x + (1 - p) * μ0 x)|
        ≤ ∑ x : α, (|pHat - p| * ν1 x + p * |ν1 x - μ1 x| +
            (|pHat - p| * ν0 x + (1 - p) * |ν0 x - μ0 x|)) :=
          Finset.sum_le_sum fun x _ => hpt x
    _ = |pHat - p| * (∑ x, ν1 x) + p * (∑ x, |ν1 x - μ1 x|) +
          (|pHat - p| * (∑ x, ν0 x) + (1 - p) * (∑ x, |ν0 x - μ0 x|)) := by
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
    _ = 2 * |pHat - p| + p * (∑ x, |ν1 x - μ1 x|) + (1 - p) * (∑ x, |ν0 x - μ0 x|) := by
          rw [hν1_sum, hν0_sum]; ring
    _ ≤ 2 * δ + p * ε1 + (1 - p) * ε0 := by linarith

end

end MetricTSP.SampleBits
