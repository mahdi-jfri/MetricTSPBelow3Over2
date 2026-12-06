module

public import MetricTSP.Basic.BernoulliSum
public import MetricTSP.Basic.Measures
public import MetricTSP.Prelim.LogConcave
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Basic properties of `bernoulliSumLaw`

This file proves the structural properties of `bernoulliSumLaw` (`MetricTSP/Basic/BernoulliSum.lean`)
used throughout Section 2.5 and later sections:

* Nonnegativity, finite support (`k ≤ n`), total probability `1`, mean `∑ p_i`, and permutation
  invariance.
* One-step convolution (`Fin.cons`), binomial formula for constant `p`, zero-padding, and the
  three-value `{0, x, 1}` decomposition used with Hoeffding's theorem (Theorem 2.15).
* Log-concavity and absence of internal zeros (`[HLP52]`, Section 2.4), proved directly by
  induction on the number of Bernoullis via one-step convolution.
-/

public section

namespace MetricTSP

open Finset

/-! ### Basic properties of `bernoulliSumLaw` -/

theorem bernoulliSumLaw_zero_dim (p : Fin 0 → ℝ) (k : ℕ) :
    bernoulliSumLaw p k = if k = 0 then 1 else 0 := by
  unfold bernoulliSumLaw
  cases k with
  | zero =>
    have hfilt : (univ : Finset (Finset (Fin 0))).filter (fun S => S.card = 0) = {∅} := by
      ext S
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        Finset.card_eq_zero]
    rw [hfilt]
    simp
  | succ k =>
    have hfilt : (univ : Finset (Finset (Fin 0))).filter (fun S => S.card = k + 1) = ∅ := by
      ext S
      simp [Finset.eq_empty_of_isEmpty S]
    rw [hfilt]
    simp

theorem bernoulliSumLaw_eq_zero_of_gt {n : ℕ} (p : Fin n → ℝ) {k : ℕ} (hk : n < k) :
    bernoulliSumLaw p k = 0 := by
  unfold bernoulliSumLaw
  refine Finset.sum_eq_zero fun S hS => ?_
  exfalso
  have hcard : S.card = k := (Finset.mem_filter.mp hS).2
  have hle : S.card ≤ n := by simpa using Finset.card_le_univ S
  omega

theorem bernoulliSumLaw_nonneg {n : ℕ} {p : Fin n → ℝ}
    (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) (k : ℕ) :
    0 ≤ bernoulliSumLaw p k := by
  unfold bernoulliSumLaw
  refine Finset.sum_nonneg fun S _ => mul_nonneg ?_ ?_
  · exact Finset.prod_nonneg fun i _ => (hp i).1
  · exact Finset.prod_nonneg fun i _ => sub_nonneg.mpr (hp i).2

theorem bernoulliSumLaw_equiv {n m : ℕ} (p : Fin m → ℝ) (e : Fin n ≃ Fin m) (k : ℕ) :
    bernoulliSumLaw (p ∘ e) k = bernoulliSumLaw p k := by
  unfold bernoulliSumLaw
  refine Finset.sum_nbij' (fun S => S.map e.toEmbedding) (fun T => T.map e.symm.toEmbedding)
    ?_ ?_ ?_ ?_ ?_
  · intro S hS
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS ⊢
    simpa [Finset.card_map] using hS
  · intro T hT
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hT ⊢
    simpa [Finset.card_map] using hT
  · intro S _
    ext i
    simp
  · intro T _
    ext j
    simp
  · intro S _
    congr 1
    · rw [Finset.prod_map]
      rfl
    · have hcompl : (S.map e.toEmbedding)ᶜ = Sᶜ.map e.toEmbedding := by
        ext j
        simp only [Finset.mem_compl, Finset.mem_map, Equiv.coe_toEmbedding]
        constructor
        · intro hj
          refine ⟨e.symm j, ?_, e.apply_symm_apply j⟩
          intro hmem
          exact hj ⟨e.symm j, hmem, e.apply_symm_apply j⟩
        · rintro ⟨i, hi, rfl⟩ ⟨i', hi', heq⟩
          exact hi (e.injective heq ▸ hi')
      rw [hcompl, Finset.prod_map]
      rfl

/-- One-step convolution at `k = 0`: adding a Bernoulli(`t`) multiplies `P[X = 0]` by `1 - t`. -/
theorem bernoulliSumLaw_cons_zero {n : ℕ} (t : ℝ) (p : Fin n → ℝ) :
    bernoulliSumLaw (Fin.cons t p) 0 = (1 - t) * bernoulliSumLaw p 0 := by
  unfold bernoulliSumLaw
  have h1 : (univ : Finset (Finset (Fin (n + 1)))).filter (fun S => S.card = 0) = {∅} := by
    ext S; simp [Finset.card_eq_zero]
  have h2 : (univ : Finset (Finset (Fin n))).filter (fun S => S.card = 0) = {∅} := by
    ext S; simp [Finset.card_eq_zero]
  rw [h1, h2]
  simp only [Finset.sum_singleton, Finset.prod_empty, one_mul, Finset.compl_empty]
  rw [Fin.prod_univ_succ]
  simp

/-- One-step convolution at `k + 1`:
`P[B_0 + X = k + 1] = (1 - t) P[X = k + 1] + t P[X = k]`. -/
theorem bernoulliSumLaw_cons_succ {n : ℕ} (t : ℝ) (p : Fin n → ℝ) (k : ℕ) :
    bernoulliSumLaw (Fin.cons t p) (k + 1) =
      (1 - t) * bernoulliSumLaw p (k + 1) + t * bernoulliSumLaw p k := by
  unfold bernoulliSumLaw
  let A := (univ : Finset (Finset (Fin (n + 1)))).filter (fun S => S.card = k + 1)
  have hsplit : ∑ S ∈ A, (∏ i ∈ S, Fin.cons t p i) * ∏ i ∈ Sᶜ, (1 - Fin.cons t p i) =
      (∑ S ∈ A.filter (fun S => (0 : Fin (n + 1)) ∉ S),
          (∏ i ∈ S, Fin.cons t p i) * ∏ i ∈ Sᶜ, (1 - Fin.cons t p i)) +
      (∑ S ∈ A.filter (fun S => (0 : Fin (n + 1)) ∈ S),
          (∏ i ∈ S, Fin.cons t p i) * ∏ i ∈ Sᶜ, (1 - Fin.cons t p i)) :=
    (Finset.sum_filter_add_sum_filter_not A (fun S => (0 : Fin (n + 1)) ∈ S) _).symm.trans
      (add_comm _ _)
  rw [hsplit]
  congr 1
  · -- Subsets not containing `0`
    rw [Finset.mul_sum]
    refine Finset.sum_nbij'
      (fun S => (univ : Finset (Fin n)).filter (fun j => j.succ ∈ S))
      (fun T => T.map (Fin.succEmb n)) ?_ ?_ ?_ ?_ ?_
    · intro S hS
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hS ⊢
      have hmap : ((univ : Finset (Fin n)).filter (fun j => j.succ ∈ S)).map (Fin.succEmb n) = S := by
        ext i
        refine Fin.cases ?_ ?_ i
        · simp [hS.2]
        · intro j; simp
      have hcard := congr_arg Finset.card hmap
      rw [Finset.card_map] at hcard
      omega
    · intro T hT
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hT ⊢
      refine ⟨by simpa [Finset.card_map] using hT, ?_⟩
      simp
    · intro S hS
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hS
      ext i
      refine Fin.cases ?_ ?_ i
      · simp [hS.2]
      · intro j; simp
    · intro T _
      ext j; simp
    · intro S hS
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hS
      set T := (univ : Finset (Fin n)).filter (fun j => j.succ ∈ S)
      have hS_eq : S = T.map (Fin.succEmb n) := by
        ext i
        refine Fin.cases ?_ ?_ i
        · simp [hS.2]
        · intro j; simp [T]
      have hSc_eq : Sᶜ = insert (0 : Fin (n + 1)) (Tᶜ.map (Fin.succEmb n)) := by
        ext i
        refine Fin.cases ?_ ?_ i
        · simp [hS.2]
        · intro j; simp [T]
      have h0not : (0 : Fin (n + 1)) ∉ Tᶜ.map (Fin.succEmb n) := by simp
      rw [hSc_eq, hS_eq, Finset.prod_insert h0not, Finset.prod_map, Finset.prod_map]
      simp only [Fin.coe_succEmb, Fin.cons_zero, Fin.cons_succ]
      ring
  · -- Subsets containing `0`
    rw [Finset.mul_sum]
    refine Finset.sum_nbij'
      (fun S => (univ : Finset (Fin n)).filter (fun j => j.succ ∈ S))
      (fun T => insert 0 (T.map (Fin.succEmb n))) ?_ ?_ ?_ ?_ ?_
    · intro S hS
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hS ⊢
      have hmap : insert (0 : Fin (n + 1))
          (((univ : Finset (Fin n)).filter (fun j => j.succ ∈ S)).map (Fin.succEmb n)) = S := by
        ext i
        refine Fin.cases ?_ ?_ i
        · simp [hS.2]
        · intro j; simp
      have h0not : (0 : Fin (n + 1)) ∉
          ((univ : Finset (Fin n)).filter (fun j => j.succ ∈ S)).map (Fin.succEmb n) := by
        simp
      have hcard := congr_arg Finset.card hmap
      rw [Finset.card_insert_of_notMem h0not, Finset.card_map] at hcard
      omega
    · intro T hT
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hT ⊢
      have h0not : (0 : Fin (n + 1)) ∉ T.map (Fin.succEmb n) := by simp
      refine ⟨?_, Finset.mem_insert_self _ _⟩
      rw [Finset.card_insert_of_notMem h0not, Finset.card_map, hT]
    · intro S hS
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hS
      ext i
      refine Fin.cases ?_ ?_ i
      · simp [hS.2]
      · intro j; simp
    · intro T _
      ext j; simp
    · intro S hS
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hS
      set T := (univ : Finset (Fin n)).filter (fun j => j.succ ∈ S)
      have h0not : (0 : Fin (n + 1)) ∉ T.map (Fin.succEmb n) := by simp
      have hS_eq : S = insert (0 : Fin (n + 1)) (T.map (Fin.succEmb n)) := by
        ext i
        refine Fin.cases ?_ ?_ i
        · simp [hS.2]
        · intro j; simp [T]
      have hSc_eq : Sᶜ = Tᶜ.map (Fin.succEmb n) := by
        ext i
        refine Fin.cases ?_ ?_ i
        · simp [hS.2]
        · intro j; simp [T]
      rw [hSc_eq, hS_eq, Finset.prod_insert h0not, Finset.prod_map, Finset.prod_map]
      simp only [Fin.coe_succEmb, Fin.cons_zero, Fin.cons_succ]
      ring

theorem sum_bernoulliSumLaw {n : ℕ} (p : Fin n → ℝ) :
    ∑ k ∈ Finset.range (n + 1), bernoulliSumLaw p k = 1 := by
  induction n with
  | zero => simp [bernoulliSumLaw_zero_dim]
  | succ n ih =>
    have hcons : p = Fin.cons (p 0) (fun i => p i.succ) := (Fin.cons_self_tail p).symm
    rw [hcons, Finset.sum_range_succ']
    simp_rw [bernoulliSumLaw_cons_succ, bernoulliSumLaw_cons_zero]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have htail_hi : bernoulliSumLaw (fun i : Fin n => p i.succ) (n + 1) = 0 :=
      bernoulliSumLaw_eq_zero_of_gt _ (by omega)
    have hsum1 : (∑ k ∈ Finset.range (n + 1), bernoulliSumLaw (fun i : Fin n => p i.succ) (k + 1)) +
        bernoulliSumLaw (fun i : Fin n => p i.succ) 0 =
        ∑ k ∈ Finset.range (n + 1), bernoulliSumLaw (fun i : Fin n => p i.succ) k := by
      have h := Finset.sum_range_succ' (fun k => bernoulliSumLaw (fun i : Fin n => p i.succ) k) (n + 1)
      rw [Finset.sum_range_succ, htail_hi, add_zero] at h
      exact h.symm
    have hih := ih (fun i => p i.succ)
    have hcomb :
        (1 - p 0) * (∑ k ∈ Finset.range (n + 1), bernoulliSumLaw (fun i : Fin n => p i.succ) (k + 1)) +
        p 0 * (∑ k ∈ Finset.range (n + 1), bernoulliSumLaw (fun i : Fin n => p i.succ) k) +
        (1 - p 0) * bernoulliSumLaw (fun i : Fin n => p i.succ) 0 =
        (1 - p 0) * ((∑ k ∈ Finset.range (n + 1), bernoulliSumLaw (fun i : Fin n => p i.succ) (k + 1)) +
          bernoulliSumLaw (fun i : Fin n => p i.succ) 0) +
        p 0 * (∑ k ∈ Finset.range (n + 1), bernoulliSumLaw (fun i : Fin n => p i.succ) k) := by
      ring
    rw [hcomb, hsum1, hih]
    ring

theorem tsum_bernoulliSumLaw {n : ℕ} (p : Fin n → ℝ) :
    ∑' k, bernoulliSumLaw p k = 1 := by
  rw [tsum_eq_sum (s := Finset.range (n + 1))]
  · exact sum_bernoulliSumLaw p
  · intro k hk
    exact bernoulliSumLaw_eq_zero_of_gt p (by rw [Finset.mem_range] at hk; omega)

theorem lawProb_bernoulliSumLaw_eq_sum {n : ℕ} (p : Fin n → ℝ) (P : ℕ → Prop)
    [DecidablePred P] :
    lawProb (bernoulliSumLaw p) P =
      ∑ k ∈ Finset.range (n + 1), if P k then bernoulliSumLaw p k else 0 := by
  unfold lawProb
  rw [tsum_eq_sum (s := Finset.range (n + 1))]
  · refine Finset.sum_congr rfl fun k _ => ?_
    by_cases h : P k <;> simp [h]
  · intro k hk
    have hgt : n < k := by rw [Finset.mem_range] at hk; omega
    simp [bernoulliSumLaw_eq_zero_of_gt p hgt]

theorem bernoulliSumLaw_le_one {n : ℕ} {p : Fin n → ℝ}
    (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) (k : ℕ) :
    bernoulliSumLaw p k ≤ 1 := by
  by_cases hk : k ≤ n
  · have hmem : k ∈ Finset.range (n + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hk)
    calc
      bernoulliSumLaw p k ≤ ∑ j ∈ Finset.range (n + 1), bernoulliSumLaw p j :=
        Finset.single_le_sum (fun j _ => bernoulliSumLaw_nonneg hp j) hmem
      _ = 1 := sum_bernoulliSumLaw p
  · rw [bernoulliSumLaw_eq_zero_of_gt p (by omega)]
    exact zero_le_one

theorem sum_mul_bernoulliSumLaw {n : ℕ} (p : Fin n → ℝ) :
    ∑ k ∈ Finset.range (n + 1), (k : ℝ) * bernoulliSumLaw p k = ∑ i, p i := by
  induction n with
  | zero => simp [bernoulliSumLaw_zero_dim]
  | succ n ih =>
    have hcons : p = Fin.cons (p 0) (fun i => p i.succ) := (Fin.cons_self_tail p).symm
    let q : Fin n → ℝ := fun i => p i.succ
    have hsum_q : ∑ k ∈ Finset.range (n + 1), bernoulliSumLaw q k = 1 := sum_bernoulliSumLaw q
    have hmean_q : ∑ k ∈ Finset.range (n + 1), (k : ℝ) * bernoulliSumLaw q k = ∑ i, q i := ih q
    have htail_hi : bernoulliSumLaw q (n + 1) = 0 := bernoulliSumLaw_eq_zero_of_gt q (by omega)
    rw [Fin.sum_univ_succ]
    conv_lhs => rw [hcons]
    rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, zero_mul, add_zero]
    simp_rw [bernoulliSumLaw_cons_succ]
    have hexpand :
        ∑ k ∈ Finset.range (n + 1), ((k + 1 : ℕ) : ℝ) *
            ((1 - p 0) * bernoulliSumLaw q (k + 1) + p 0 * bernoulliSumLaw q k) =
        (1 - p 0) * ∑ k ∈ Finset.range (n + 1), ((k + 1 : ℕ) : ℝ) * bernoulliSumLaw q (k + 1) +
        p 0 * ∑ k ∈ Finset.range (n + 1), ((k + 1 : ℕ) : ℝ) * bernoulliSumLaw q k := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [hexpand]
    have h1 : ∑ k ∈ Finset.range (n + 1), ((k + 1 : ℕ) : ℝ) * bernoulliSumLaw q (k + 1) =
        ∑ k ∈ Finset.range (n + 1), (k : ℝ) * bernoulliSumLaw q k := by
      have h := Finset.sum_range_succ' (fun k => (k : ℝ) * bernoulliSumLaw q k) (n + 1)
      simp only [Nat.cast_zero, zero_mul, add_zero] at h
      rw [Finset.sum_range_succ, htail_hi, mul_zero, add_zero] at h
      exact h.symm
    have h2 : ∑ k ∈ Finset.range (n + 1), ((k + 1 : ℕ) : ℝ) * bernoulliSumLaw q k =
        (∑ k ∈ Finset.range (n + 1), (k : ℝ) * bernoulliSumLaw q k) +
          ∑ k ∈ Finset.range (n + 1), bernoulliSumLaw q k := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => by push_cast; ring
    rw [h1, h2, hmean_q, hsum_q]
    ring

theorem tsum_mul_bernoulliSumLaw {n : ℕ} (p : Fin n → ℝ) :
    ∑' k : ℕ, (k : ℝ) * bernoulliSumLaw p k = ∑ i, p i := by
  rw [tsum_eq_sum (s := Finset.range (n + 1))]
  · exact sum_mul_bernoulliSumLaw p
  · intro k hk
    rw [bernoulliSumLaw_eq_zero_of_gt p (by rw [Finset.mem_range] at hk; omega), mul_zero]

/-- For i.i.d. `Ber(p)` variables, `bernoulliSumLaw` is the binomial distribution. -/
theorem bernoulliSumLaw_const (n : ℕ) (p : ℝ) (k : ℕ) :
    bernoulliSumLaw (fun _ : Fin n => p) k = (n.choose k : ℝ) * p ^ k * (1 - p) ^ (n - k) := by
  unfold bernoulliSumLaw
  have hconst : ∀ S ∈ (univ : Finset (Finset (Fin n))).filter (fun S => S.card = k),
      (∏ _i ∈ S, p) * (∏ _i ∈ Sᶜ, (1 - p)) = p ^ k * (1 - p) ^ (n - k) := by
    intro S hS
    have hcard : S.card = k := (Finset.mem_filter.mp hS).2
    have hccard : Sᶜ.card = n - k := by
      rw [Finset.card_compl, Fintype.card_fin, hcard]
    rw [Finset.prod_const, Finset.prod_const, hcard, hccard]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
  have hcard_filt : ((univ : Finset (Finset (Fin n))).filter (fun S => S.card = k)).card =
      n.choose k := by
    have hfilt : (univ : Finset (Finset (Fin n))).filter (fun S => S.card = k) =
        Finset.powersetCard k (univ : Finset (Fin n)) := by
      ext S; simp [Finset.mem_powersetCard]
    rw [hfilt, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  rw [hcard_filt]
  ring

/-- Padding a vector `p : Fin n → ℝ` with zeros to length `m ≥ n` does not change its law. -/
theorem bernoulliSumLaw_pad_zeros {n m : ℕ} (hnm : n ≤ m) (p : Fin n → ℝ) (k : ℕ) :
    bernoulliSumLaw (fun i : Fin m => if h : i.val < n then p ⟨i.val, h⟩ else 0) k =
      bernoulliSumLaw p k := by
  induction hnm with
  | refl =>
    congr 1
    ext i
    simp [i.isLt]
  | @step m hnm ih =>
    let q : Fin (m + 1) → ℝ := fun i => if h : i.val < n then p ⟨i.val, h⟩ else 0
    -- Move the last coordinate (which is 0) to index 0
    let e : Fin (m + 1) ≃ Fin (m + 1) :=
      { toFun := fun i => Fin.cases ⟨m, Nat.lt_succ_self m⟩ (fun j => j.castSucc) i
        invFun := fun i => if h : i.val < m then (⟨i.val, h⟩ : Fin m).succ else 0
        left_inv := fun i => by
          refine Fin.cases ?_ ?_ i
          · simp
          · intro j; simp [j.isLt]
        right_inv := fun i => by
          by_cases h : i.val < m
          · simp [h]
          · have hm : i.val = m := by omega
            simp only [h, ↓reduceDIte, Fin.cases_zero]
            exact Fin.ext hm.symm }
    have hperm : bernoulliSumLaw q k = bernoulliSumLaw (q ∘ e) k :=
      (bernoulliSumLaw_equiv q e k).symm
    have hnm' : n ≤ m := hnm
    have hq_comp : q ∘ e = Fin.cons 0 (fun j : Fin m => if h : j.val < n then p ⟨j.val, h⟩ else 0) := by
      ext i
      refine Fin.cases ?_ ?_ i
      · simp only [Function.comp_apply, e, Fin.cons_zero, q]
        have hnot : ¬ m < n := by omega
        simp [hnot]
      · intro j
        simp only [Function.comp_apply, e, Equiv.coe_fn_mk, Fin.cases_succ, Fin.cons_succ, q,
          Fin.val_castSucc]
        by_cases h : j.val < n <;> simp [h]
    rw [hperm, hq_comp]
    cases k with
    | zero =>
      rw [bernoulliSumLaw_cons_zero]
      simpa using ih
    | succ k =>
      rw [bernoulliSumLaw_cons_succ]
      simpa using ih

theorem sum_pad_zeros {n m : ℕ} (hnm : n ≤ m) (p : Fin n → ℝ) :
    (∑ i : Fin m, if h : i.val < n then p ⟨i.val, h⟩ else 0) = ∑ i : Fin n, p i := by
  induction hnm with
  | refl =>
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [i.isLt]
  | @step m hnm ih =>
    have hnm' : n ≤ m := hnm
    rw [Fin.sum_univ_castSucc]
    have hnot : ¬ m < n := by omega
    simp only [Fin.val_last, hnot, ↓reduceDIte, add_zero, Fin.val_castSucc]
    exact ih

/-- If every entry of `p : Fin n → ℝ` lies in `{0, x, 1}` with `x ≠ 0` and `x ≠ 1`, then the law
of `p` is the law of `ℓ + Bin(r, x)`, where `ℓ` is the number of `1`s and `r` is the number of
`x`s. -/
theorem bernoulliSumLaw_three_val {n : ℕ} {p : Fin n → ℝ} {x : ℝ}
    (hx0 : x ≠ 0) (hx1 : x ≠ 1) (hp : ∀ i, p i = 0 ∨ p i = x ∨ p i = 1) (k : ℕ) :
    bernoulliSumLaw p k =
      if k < (univ.filter (fun i => p i = 1)).card then 0
      else bernoulliSumLaw (fun _ : Fin (univ.filter (fun i => p i = x)).card => x)
        (k - (univ.filter (fun i => p i = 1)).card) := by
  induction n generalizing k with
  | zero =>
    simp only [Finset.filter_eq_empty_iff.mpr (fun i _ => Fin.elim0 i), Finset.card_empty,
      Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero, bernoulliSumLaw_zero_dim]
    rw [bernoulliSumLaw_const]
    cases k <;> simp
  | succ n ih =>
    let q : Fin n → ℝ := fun i => p i.succ
    have hcons : p = Fin.cons (p 0) q := (Fin.cons_self_tail p).symm
    have hq : ∀ i, q i = 0 ∨ q i = x ∨ q i = 1 := fun i => hp i.succ
    let ℓ := (univ.filter (fun i : Fin n => q i = 1)).card
    let r := (univ.filter (fun i : Fin n => q i = x)).card
    have hcard_split : ∀ (v : ℝ),
        (univ.filter (fun i : Fin (n + 1) => p i = v)).card =
          (if p 0 = v then 1 else 0) + (univ.filter (fun i : Fin n => q i = v)).card := by
      intro v
      have hcard_eq : (univ.filter (fun i : Fin (n + 1) => p i = v)).card =
          ∑ i : Fin (n + 1), if p i = v then 1 else 0 := Finset.card_filter _ _
      have hcard_eq' : (univ.filter (fun i : Fin n => q i = v)).card =
          ∑ i : Fin n, if q i = v then 1 else 0 := Finset.card_filter _ _
      rw [hcard_eq, hcard_eq', Fin.sum_univ_succ]
    have hℓ_eq := hcard_split 1
    have hr_eq := hcard_split x
    rcases hp 0 with h0 | h0 | h0
    · -- `p 0 = 0`
      have hℓ' : (univ.filter (fun i => p i = 1)).card = ℓ := by
        rw [hℓ_eq, h0]; simp [ℓ]
      have hr' : (univ.filter (fun i => p i = x)).card = r := by
        rw [hr_eq, h0]; simp [r, hx0.symm]
      rw [hℓ', hr']
      conv_lhs => rw [hcons, h0]
      cases k with
      | zero =>
        rw [bernoulliSumLaw_cons_zero]
        simpa [ℓ, r] using ih hq 0
      | succ k =>
        rw [bernoulliSumLaw_cons_succ]
        simpa [ℓ, r] using ih hq (k + 1)
    · -- `p 0 = x`
      have hℓ' : (univ.filter (fun i => p i = 1)).card = ℓ := by
        rw [hℓ_eq, h0]; simp [ℓ, hx1]
      have hr' : (univ.filter (fun i => p i = x)).card = r + 1 := by
        rw [hr_eq, h0]; simp [r, add_comm]
      rw [hℓ', hr']
      conv_lhs => rw [hcons, h0]
      cases k with
      | zero =>
        rw [bernoulliSumLaw_cons_zero, ih hq 0]
        change (1 - x) * (if 0 < ℓ then 0 else bernoulliSumLaw (fun _ : Fin r => x) (0 - ℓ)) =
          if 0 < ℓ then 0 else bernoulliSumLaw (fun _ : Fin (r + 1) => x) (0 - ℓ)
        split_ifs with hlt
        · simp
        · have hℓ0 : ℓ = 0 := by omega
          simp [hℓ0, bernoulliSumLaw_const, pow_succ']
      | succ k =>
        rw [bernoulliSumLaw_cons_succ, ih hq (k + 1), ih hq k]
        change (1 - x) * (if k + 1 < ℓ then 0 else bernoulliSumLaw (fun _ : Fin r => x) (k + 1 - ℓ)) +
            x * (if k < ℓ then 0 else bernoulliSumLaw (fun _ : Fin r => x) (k - ℓ)) =
          if k + 1 < ℓ then 0 else bernoulliSumLaw (fun _ : Fin (r + 1) => x) (k + 1 - ℓ)
        by_cases hlt1 : k + 1 < ℓ
        · have hlt0 : k < ℓ := by omega
          simp [hlt1, hlt0]
        · by_cases hlt0 : k < ℓ
          · have hkℓ : k + 1 = ℓ := by omega
            simp only [hkℓ, lt_self_iff_false, hlt0, ↓reduceIte, mul_zero, add_zero, Nat.sub_self]
            have hconst_cons : (fun _ : Fin (r + 1) => x) = Fin.cons x (fun _ : Fin r => x) := by
              ext i; refine Fin.cases rfl (fun _ => rfl) i
            rw [hconst_cons, bernoulliSumLaw_cons_zero]
          · simp only [hlt1, hlt0, ↓reduceIte]
            have hsub : k + 1 - ℓ = (k - ℓ) + 1 := by omega
            rw [hsub]
            have hconst_cons : (fun _ : Fin (r + 1) => x) = Fin.cons x (fun _ : Fin r => x) := by
              ext i; refine Fin.cases rfl (fun _ => rfl) i
            rw [hconst_cons, bernoulliSumLaw_cons_succ]
    · -- `p 0 = 1`
      have hℓ' : (univ.filter (fun i => p i = 1)).card = ℓ + 1 := by
        rw [hℓ_eq, h0]; simp [ℓ, add_comm]
      have hr' : (univ.filter (fun i => p i = x)).card = r := by
        rw [hr_eq, h0]; simp [r, hx1.symm]
      rw [hℓ', hr']
      conv_lhs => rw [hcons, h0]
      cases k with
      | zero =>
        rw [bernoulliSumLaw_cons_zero]
        simp
      | succ k =>
        rw [bernoulliSumLaw_cons_succ]
        simp only [sub_self, zero_mul, one_mul, zero_add]
        rw [ih hq k]
        change (if k < ℓ then 0 else bernoulliSumLaw (fun _ : Fin r => x) (k - ℓ)) =
          if k + 1 < ℓ + 1 then 0 else bernoulliSumLaw (fun _ : Fin r => x) (k + 1 - (ℓ + 1))
        by_cases hlt : k < ℓ
        · have hlt' : k + 1 < ℓ + 1 := by omega
          simp [hlt, hlt']
        · have hlt' : ¬ k + 1 < ℓ + 1 := by omega
          simp [hlt, hlt', Nat.succ_sub_succ]

theorem sum_three_val {n : ℕ} {p : Fin n → ℝ} {x : ℝ}
    (hx0 : x ≠ 0) (hx1 : x ≠ 1) (hp : ∀ i, p i = 0 ∨ p i = x ∨ p i = 1) :
    ∑ i, p i = ((univ.filter (fun i => p i = 1)).card : ℝ) +
      ((univ.filter (fun i => p i = x)).card : ℝ) * x := by
  have h1 : ((univ.filter (fun i => p i = 1)).card : ℝ) =
      ∑ i : Fin n, if p i = 1 then (1 : ℝ) else 0 := by
    simp [Finset.sum_boole]
  have hx : ((univ.filter (fun i => p i = x)).card : ℝ) * x =
      ∑ i : Fin n, if p i = x then x else 0 := by
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, nsmul_eq_mul]
  rw [h1, hx, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases hp i with h | h | h
  · simp [h, hx0.symm]
  · simp [h, hx1]
  · simp [h, hx1.symm]

/-! ### Log-concavity and no internal zeros for Bernoulli sums (`[HLP52]`, Section 2.4) -/

private lemma convolve_logConcave_and_niz {a : ℕ → ℝ} {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (ha_nonneg : ∀ k, 0 ≤ a k)
    (ha_lc : ∀ k, 1 ≤ k → a (k - 1) * a (k + 1) ≤ a k ^ 2)
    (ha_niz : ∀ i j k, i ≤ j → j ≤ k → a i ≠ 0 → a k ≠ 0 → a j ≠ 0) :
    let b : ℕ → ℝ := fun k => match k with
      | 0 => (1 - t) * a 0
      | k + 1 => (1 - t) * a (k + 1) + t * a k
    (∀ k, 0 ≤ b k) ∧
    (∀ k, 1 ≤ k → b (k - 1) * b (k + 1) ≤ b k ^ 2) ∧
    (∀ i j k, i ≤ j → j ≤ k → b i ≠ 0 → b k ≠ 0 → b j ≠ 0) := by
  intro b
  have hs0 : 0 ≤ 1 - t := sub_nonneg.mpr ht1
  have hb_nonneg : ∀ k, 0 ≤ b k := by
    intro k
    cases k with
    | zero => exact mul_nonneg hs0 (ha_nonneg 0)
    | succ k => exact add_nonneg (mul_nonneg hs0 (ha_nonneg (k + 1))) (mul_nonneg ht0 (ha_nonneg k))
  refine ⟨hb_nonneg, ?_, ?_⟩
  · intro k hk1
    cases k with
    | zero => omega
    | succ m =>
      cases m with
      | zero =>
        simp only [Nat.add_sub_cancel, b]
        have hlc1 : a 0 * a 2 ≤ a 1 ^ 2 := ha_lc 1 le_rfl
        have hdiff : ((1 - t) * a 1 + t * a 0) ^ 2 -
            ((1 - t) * a 0) * ((1 - t) * a 2 + t * a 1) =
            (1 - t) ^ 2 * (a 1 ^ 2 - a 0 * a 2) + (1 - t) * t * a 0 * a 1 + t ^ 2 * a 0 ^ 2 := by
          ring
        have hnonneg : 0 ≤ (1 - t) ^ 2 * (a 1 ^ 2 - a 0 * a 2) +
            (1 - t) * t * a 0 * a 1 + t ^ 2 * a 0 ^ 2 := by
          have h1 : 0 ≤ (1 - t) ^ 2 * (a 1 ^ 2 - a 0 * a 2) :=
            mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hlc1)
          have h2 : 0 ≤ (1 - t) * t * a 0 * a 1 := by
            have := ha_nonneg 0; have := ha_nonneg 1; positivity
          have h3 : 0 ≤ t ^ 2 * a 0 ^ 2 := by positivity
          linarith
        linarith
      | succ r =>
        simp only [Nat.add_sub_cancel, b]
        have hlc1 : a (r + 1) * a (r + 3) ≤ a (r + 2) ^ 2 := by
          simpa [Nat.add_sub_cancel] using ha_lc (r + 2) (by omega)
        have hlc2 : a r * a (r + 2) ≤ a (r + 1) ^ 2 := by
          simpa [Nat.add_sub_cancel] using ha_lc (r + 1) (by omega)
        have hstep : a r * a (r + 3) ≤ a (r + 1) * a (r + 2) := by
          have h := isLogConcave_mul_le_of_step (n := r + 3) (m := r + 1)
            (fun j _ => ha_nonneg j) (fun k hk1 _ => ha_lc k hk1)
            (fun i j k hij hjk _ hi hk => ha_niz i j k hij hjk hi hk)
            (by omega) (by omega)
          simpa [Nat.add_sub_cancel] using h
        have hdiff : ((1 - t) * a (r + 2) + t * a (r + 1)) ^ 2 -
            ((1 - t) * a (r + 1) + t * a r) * ((1 - t) * a (r + 3) + t * a (r + 2)) =
            (1 - t) ^ 2 * (a (r + 2) ^ 2 - a (r + 1) * a (r + 3)) +
            t ^ 2 * (a (r + 1) ^ 2 - a r * a (r + 2)) +
            (1 - t) * t * (a (r + 1) * a (r + 2) - a r * a (r + 3)) := by
          ring
        have hnonneg : 0 ≤ (1 - t) ^ 2 * (a (r + 2) ^ 2 - a (r + 1) * a (r + 3)) +
            t ^ 2 * (a (r + 1) ^ 2 - a r * a (r + 2)) +
            (1 - t) * t * (a (r + 1) * a (r + 2) - a r * a (r + 3)) := by
          have h1 : 0 ≤ (1 - t) ^ 2 * (a (r + 2) ^ 2 - a (r + 1) * a (r + 3)) :=
            mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hlc1)
          have h2 : 0 ≤ t ^ 2 * (a (r + 1) ^ 2 - a r * a (r + 2)) :=
            mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hlc2)
          have h3 : 0 ≤ (1 - t) * t * (a (r + 1) * a (r + 2) - a r * a (r + 3)) :=
            mul_nonneg (mul_nonneg hs0 ht0) (sub_nonneg.mpr hstep)
          linarith
        linarith
  · intro i j k hij hjk hbi hbk
    by_cases ht_zero : t = 0
    · have hb_eq : ∀ u, b u = a u := by
        intro u; cases u <;> simp [b, ht_zero]
      rw [hb_eq] at hbi hbk ⊢
      exact ha_niz i j k hij hjk hbi hbk
    · by_cases ht_one : t = 1
      · have hb0 : b 0 = 0 := by simp [b, ht_one]
        have hbs : ∀ u, b (u + 1) = a u := by intro u; simp [b, ht_one]
        cases i with
        | zero => exact absurd hb0 hbi
        | succ i' =>
          cases j with
          | zero => omega
          | succ j' =>
            cases k with
            | zero => omega
            | succ k' =>
              rw [hbs] at hbi hbk ⊢
              exact ha_niz i' j' k' (by omega) (by omega) hbi hbk
      · have ht_pos : 0 < t := lt_of_le_of_ne ht0 (Ne.symm ht_zero)
        have hs_pos : 0 < 1 - t := sub_pos.mpr (lt_of_le_of_ne ht1 ht_one)
        -- For `0 < t < 1`, `b u ≠ 0 ↔ a u ≠ 0 ∨ (u ≥ 1 ∧ a (u - 1) ≠ 0)`.
        have hnz_iff : ∀ u, b u ≠ 0 ↔ a u ≠ 0 ∨ (1 ≤ u ∧ a (u - 1) ≠ 0) := by
          intro u
          cases u with
          | zero =>
            simp [b, ne_of_gt hs_pos]
          | succ u =>
            simp only [b, Nat.le_add_left, Nat.add_sub_cancel, true_and]
            constructor
            · intro h
              by_contra hboth
              push Not at hboth
              exact h (by simp [hboth.1, hboth.2])
            · intro h
              have hpos : 0 < (1 - t) * a (u + 1) + t * a u := by
                rcases h with h1 | h2
                · have : 0 < a (u + 1) := lt_of_le_of_ne (ha_nonneg _) (Ne.symm h1)
                  have : 0 ≤ t * a u := mul_nonneg ht0 (ha_nonneg _)
                  nlinarith
                · have : 0 < a u := lt_of_le_of_ne (ha_nonneg _) (Ne.symm h2)
                  have : 0 ≤ (1 - t) * a (u + 1) := mul_nonneg hs0 (ha_nonneg _)
                  nlinarith
              exact ne_of_gt hpos
        rw [hnz_iff] at hbi hbk ⊢
        rcases hbi with hai | ⟨hi1, hai'⟩
        · rcases hbk with hak | ⟨hk1, hak'⟩
          · exact Or.inl (ha_niz i j k hij hjk hai hak)
          · by_cases hjk' : j ≤ k - 1
            · exact Or.inl (ha_niz i j (k - 1) hij hjk' hai hak')
            · have hjk_eq : j = k := by omega
              subst hjk_eq
              exact Or.inr ⟨hk1, hak'⟩
        · rcases hbk with hak | ⟨hk1, hak'⟩
          · by_cases hij' : j = 0
            · omega
            · exact Or.inl (ha_niz (i - 1) j k (by omega) hjk hai' hak)
          · exact Or.inr ⟨by omega, ha_niz (i - 1) (j - 1) (k - 1) (by omega) (by omega) hai' hak'⟩

/-- A Bernoulli-sum law is globally log-concave and has no internal zeros
(`[HLP52]`, Section 2.4; proved directly by induction on the number of Bernoullis). -/
theorem bernoulliSumLaw_logConcave_and_niz {n : ℕ} {p : Fin n → ℝ}
    (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) :
    (∀ k, 1 ≤ k → bernoulliSumLaw p (k - 1) * bernoulliSumLaw p (k + 1) ≤
      bernoulliSumLaw p k ^ 2) ∧
    (∀ i j k, i ≤ j → j ≤ k → bernoulliSumLaw p i ≠ 0 → bernoulliSumLaw p k ≠ 0 →
      bernoulliSumLaw p j ≠ 0) := by
  induction n with
  | zero =>
    constructor
    · intro k hk1
      have hk0 : k ≠ 0 := by omega
      simp [bernoulliSumLaw_zero_dim, hk0]
    · intro i j k hij hjk hi hk
      simp only [bernoulliSumLaw_zero_dim] at hi hk ⊢
      have hi0 : i = 0 := by by_contra h; simp [h] at hi
      have hk0 : k = 0 := by by_contra h; simp [h] at hk
      have hj0 : j = 0 := by omega
      simp [hj0]
  | succ n ih =>
    let q : Fin n → ℝ := fun i => p i.succ
    have hq : ∀ i, 0 ≤ q i ∧ q i ≤ 1 := fun i => hp i.succ
    obtain ⟨hqlc, hqniz⟩ := ih hq
    have hconv := convolve_logConcave_and_niz (hp 0).1 (hp 0).2
      (bernoulliSumLaw_nonneg hq) hqlc hqniz
    have hcons : p = Fin.cons (p 0) q := (Fin.cons_self_tail p).symm
    have heq : ∀ k, bernoulliSumLaw p k =
        match k with
        | 0 => (1 - p 0) * bernoulliSumLaw q 0
        | k + 1 => (1 - p 0) * bernoulliSumLaw q (k + 1) + p 0 * bernoulliSumLaw q k := by
      intro k
      conv_lhs => rw [hcons]
      cases k with
      | zero => exact bernoulliSumLaw_cons_zero (p 0) q
      | succ k => exact bernoulliSumLaw_cons_succ (p 0) q k
    constructor
    · intro k hk1
      simpa only [heq] using hconv.2.1 k hk1
    · intro i j k hij hjk hi hk
      simpa only [heq] using hconv.2.2 i j k hij hjk (by simpa only [heq] using hi)
        (by simpa only [heq] using hk)

theorem bernoulliSumLaw_isLogConcave {n : ℕ} {p : Fin n → ℝ}
    (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) (m : ℕ) :
    IsLogConcave (bernoulliSumLaw p) m :=
  fun k hk1 _ => (bernoulliSumLaw_logConcave_and_niz hp).1 k hk1

theorem bernoulliSumLaw_hasNoInternalZeros {n : ℕ} {p : Fin n → ℝ}
    (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) (m : ℕ) :
    HasNoInternalZeros (bernoulliSumLaw p) m :=
  fun i j k hij hjk _ hi hk => (bernoulliSumLaw_logConcave_and_niz hp).2 i j k hij hjk hi hk


end MetricTSP
