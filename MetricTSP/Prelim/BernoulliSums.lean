module

public import MetricTSP.Basic.BernoulliSum
public import MetricTSP.Basic.Measures
public import MetricTSP.Cited.Hoeffding
public import MetricTSP.Prelim.BernoulliSumLaw
public import MetricTSP.Prelim.LogConcave
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bernoulli-sum random variables, Fact 2.16, Corollary 2.17, and Corollary 2.19

This file proves properties of `IsBernoulliSum` laws (Definition 2.14 / `def:BS`) — including
upper-tail monotonicity in success probabilities, unimodality, and shifting when `P[X ≥ a] = 1` —
together with Fact 2.16, Corollary 2.17, and Corollary 2.19:

* `fact_2_16` (`fact:evensum`, `preliminaries.tex:380–392`):
  `P[∑ B_i even] = (1 + (1 - 2p)^n) / 2` for i.i.d. `Ber(p)`.
* `corollary_2_17` (`cor:bernoullisumeven`, `preliminaries.tex:394–413`):
  `P[BS(q) even] ≤ (1 + e^{-2q}) / 2` for `0 < q ≤ 6/5`.
* `corollary_2_19` (`cor:logconcaveexpecation`, `preliminaries.tex:443–455`):
  if `P[X = k] ≥ 1 - ε` with `k ≥ 1`, `ε < 1/10`, then `k(1 - ε) ≤ q ≤ k(1 + ε) + 3ε`.
-/

public section

namespace MetricTSP

open Finset

/-! ### Monotonicity of upper tails in success probabilities -/

theorem lawProb_ge_bernoulliSumLaw_cons {n : ℕ} (t : ℝ) (p : Fin n → ℝ) (k : ℕ) :
    lawProb (bernoulliSumLaw (Fin.cons t p)) (k ≤ ·) =
      match k with
      | 0 => 1
      | m + 1 => lawProb (bernoulliSumLaw p) (m + 1 ≤ ·) + t * bernoulliSumLaw p m := by
  cases k with
  | zero =>
    rw [lawProb_bernoulliSumLaw_eq_sum]
    simp [sum_bernoulliSumLaw]
  | succ m =>
    dsimp only
    rw [lawProb_bernoulliSumLaw_eq_sum, lawProb_bernoulliSumLaw_eq_sum]
    rw [Finset.sum_range_succ']
    have h0not : ¬ m + 1 ≤ 0 := by omega
    simp only [h0not, ↓reduceIte, add_zero]
    simp_rw [bernoulliSumLaw_cons_succ]
    have hsplit :
        ∑ k ∈ Finset.range (n + 1),
          (if m + 1 ≤ k + 1 then (1 - t) * bernoulliSumLaw p (k + 1) + t * bernoulliSumLaw p k else 0) =
        (1 - t) * (∑ k ∈ Finset.range (n + 1), if m + 1 ≤ k + 1 then bernoulliSumLaw p (k + 1) else 0) +
        t * (∑ k ∈ Finset.range (n + 1), if m ≤ k then bernoulliSumLaw p k else 0) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hiff : m + 1 ≤ k + 1 ↔ m ≤ k := Nat.succ_le_succ_iff
      by_cases h : m ≤ k
      · simp [h, hiff.mpr h]
      · simp [h, mt hiff.mp h]
    rw [hsplit]
    have hshift :
        (∑ k ∈ Finset.range (n + 1), if m + 1 ≤ k + 1 then bernoulliSumLaw p (k + 1) else 0) =
        ∑ k ∈ Finset.range (n + 1), if m + 1 ≤ k then bernoulliSumLaw p k else 0 := by
      have h := Finset.sum_range_succ'
        (fun k => if m + 1 ≤ k then bernoulliSumLaw p k else 0) (n + 1)
      simp only [h0not, ↓reduceIte, add_zero] at h
      rw [Finset.sum_range_succ] at h
      have hhi : (if m + 1 ≤ n + 1 then bernoulliSumLaw p (n + 1) else 0) = 0 := by
        split_ifs
        · exact bernoulliSumLaw_eq_zero_of_gt p (by omega)
        · rfl
      rw [hhi, add_zero] at h
      exact h.symm
    have hm_split :
        (∑ k ∈ Finset.range (n + 1), if m ≤ k then bernoulliSumLaw p k else 0) =
        (∑ k ∈ Finset.range (n + 1), if m + 1 ≤ k then bernoulliSumLaw p k else 0) +
          bernoulliSumLaw p m := by
      by_cases hm : m ≤ n
      · have hmem : m ∈ Finset.range (n + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hm)
        rw [← Finset.add_sum_erase _ _ hmem, ← Finset.add_sum_erase _ _ hmem]
        have hnot : ¬ m + 1 ≤ m := by omega
        simp only [le_refl, ↓reduceIte, hnot, zero_add]
        have heq : ∑ x ∈ (Finset.range (n + 1)).erase m,
              (if m ≤ x then bernoulliSumLaw p x else 0) =
            ∑ x ∈ (Finset.range (n + 1)).erase m,
              (if m + 1 ≤ x then bernoulliSumLaw p x else 0) := by
          refine Finset.sum_congr rfl fun x hx => ?_
          have hne : x ≠ m := (Finset.mem_erase.mp hx).1
          by_cases h : m ≤ x
          · have h' : m + 1 ≤ x := by omega
            simp [h, h']
          · have h' : ¬ m + 1 ≤ x := by omega
            simp [h, h']
        rw [heq]; ring
      · have hgt : n < m := by omega
        rw [bernoulliSumLaw_eq_zero_of_gt p hgt, add_zero]
        refine Finset.sum_congr rfl fun x hx => ?_
        have hxn : x ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hx)
        have h1 : ¬ m ≤ x := by omega
        have h2 : ¬ m + 1 ≤ x := by omega
        simp [h1, h2]
    rw [hshift, hm_split]
    ring

theorem lawProb_ge_bernoulliSumLaw_update_mono {n : ℕ} {p : Fin n → ℝ}
    (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) (i₀ : Fin n) {a b : ℝ} (hab : a ≤ b) (k : ℕ) :
    lawProb (bernoulliSumLaw (Function.update p i₀ a)) (k ≤ ·) ≤
      lawProb (bernoulliSumLaw (Function.update p i₀ b)) (k ≤ ·) := by
  cases n with
  | zero => exact Fin.elim0 i₀
  | succ n =>
    let e : Fin (n + 1) ≃ Fin (n + 1) := Equiv.swap 0 i₀
    have hperm_a : bernoulliSumLaw (Function.update p i₀ a) =
        bernoulliSumLaw (Function.update p i₀ a ∘ e) :=
      funext fun j => (bernoulliSumLaw_equiv _ e j).symm
    have hperm_b : bernoulliSumLaw (Function.update p i₀ b) =
        bernoulliSumLaw (Function.update p i₀ b ∘ e) :=
      funext fun j => (bernoulliSumLaw_equiv _ e j).symm
    let q : Fin n → ℝ := fun j => p (e j.succ)
    have hq : ∀ j, 0 ≤ q j ∧ q j ≤ 1 := fun j => hp (e j.succ)
    have hcons_a : Function.update p i₀ a ∘ e = Fin.cons a q := by
      ext j
      refine Fin.cases ?_ ?_ j
      · simp [e]
      · intro r
        have hne : e r.succ ≠ i₀ := by
          intro h
          have : r.succ = 0 := by
            have := congr_arg e.symm h
            simp [e] at this
          exact Fin.succ_ne_zero r this
        simp [Function.update_of_ne hne, q]
    have hcons_b : Function.update p i₀ b ∘ e = Fin.cons b q := by
      ext j
      refine Fin.cases ?_ ?_ j
      · simp [e]
      · intro r
        have hne : e r.succ ≠ i₀ := by
          intro h
          have := congr_arg e.symm h
          simp [e] at this
        simp [Function.update_of_ne hne, q]
    rw [hperm_a, hperm_b, hcons_a, hcons_b,
      lawProb_ge_bernoulliSumLaw_cons, lawProb_ge_bernoulliSumLaw_cons]
    cases k with
    | zero => exact le_rfl
    | succ m =>
      have hnn : 0 ≤ bernoulliSumLaw q m := bernoulliSumLaw_nonneg hq m
      linarith [mul_le_mul_of_nonneg_right hab hnn]

/-! ### Properties of `IsBernoulliSum` laws -/

theorem isBernoulliSum_nonneg {X : ℕ → ℝ} {q : ℝ} (hX : IsBernoulliSum X q) (k : ℕ) :
    0 ≤ X k := by
  obtain ⟨_, _, p, hp, _, rfl⟩ := hX
  exact bernoulliSumLaw_nonneg hp k

theorem isBernoulliSum_mean_nonneg {X : ℕ → ℝ} {q : ℝ} (hX : IsBernoulliSum X q) :
    0 ≤ q := by
  obtain ⟨_, _, p, hp, rfl, _⟩ := hX
  exact Finset.sum_nonneg fun i _ => (hp i).1

theorem isBernoulliSum_tsum {X : ℕ → ℝ} {q : ℝ} (hX : IsBernoulliSum X q) :
    ∑' k, X k = 1 := by
  obtain ⟨_, _, p, _, _, rfl⟩ := hX
  exact tsum_bernoulliSumLaw p

theorem isBernoulliSum_le_one {X : ℕ → ℝ} {q : ℝ} (hX : IsBernoulliSum X q) (k : ℕ) :
    X k ≤ 1 := by
  obtain ⟨_, _, p, hp, _, rfl⟩ := hX
  exact bernoulliSumLaw_le_one hp k

theorem isBernoulliSum_mean {X : ℕ → ℝ} {q : ℝ} (hX : IsBernoulliSum X q) :
    ∑' k : ℕ, (k : ℝ) * X k = q := by
  obtain ⟨_, _, p, _, rfl, rfl⟩ := hX
  exact tsum_mul_bernoulliSumLaw p

/-- Log-concavity of any `BS(q)` law (`[HLP52]`, Section 2.4). -/
theorem isBernoulliSum_isLogConcave {X : ℕ → ℝ} {q : ℝ} (hX : IsBernoulliSum X q) (m : ℕ) :
    IsLogConcave X m := by
  obtain ⟨_, _, p, hp, _, rfl⟩ := hX
  exact bernoulliSumLaw_isLogConcave hp m

/-- A `BS(q)` law has no internal zeros (Section 2.4). -/
theorem isBernoulliSum_hasNoInternalZeros {X : ℕ → ℝ} {q : ℝ} (hX : IsBernoulliSum X q) (m : ℕ) :
    HasNoInternalZeros X m := by
  obtain ⟨_, _, p, hp, _, rfl⟩ := hX
  exact bernoulliSumLaw_hasNoInternalZeros hp m

/-- Unimodality of any `BS(q)` law (`[HLP52]`, Section 2.4). -/
theorem isBernoulliSum_unimodal {X : ℕ → ℝ} {q : ℝ} (hX : IsBernoulliSum X q) (m : ℕ) :
    ∃ k ≤ m,
      (∀ a b, a ≤ b → b ≤ k → X a ≤ X b) ∧
      (∀ a b, k ≤ a → a ≤ b → b ≤ m → X b ≤ X a) ∧
      (∀ j ≤ m, X j ≤ X k) :=
  isLogConcave_unimodal (fun j _ => isBernoulliSum_nonneg hX j)
    (isBernoulliSum_isLogConcave hX m) (isBernoulliSum_hasNoInternalZeros hX m)

theorem isBernoulliSum_lawProb_add_compl {X : ℕ → ℝ} {q : ℝ} (hX : IsBernoulliSum X q)
    (P : ℕ → Prop) :
    lawProb X P + lawProb X (fun k => ¬ P k) = 1 := by
  obtain ⟨n, _, p, _, _, rfl⟩ := hX
  classical
  rw [lawProb_bernoulliSumLaw_eq_sum, lawProb_bernoulliSumLaw_eq_sum, ← Finset.sum_add_distrib]
  have hsum : ∑ k ∈ Finset.range (n + 1),
      ((if P k then bernoulliSumLaw p k else 0) + (if ¬ P k then bernoulliSumLaw p k else 0)) =
      ∑ k ∈ Finset.range (n + 1), bernoulliSumLaw p k := by
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases h : P k <;> simp [h]
  rw [hsum, sum_bernoulliSumLaw]

/-- For a `BS(q)` law `X`, "`X ≥ a` with probability 1" (`lawProb X (a ≤ ·) = 1`) is equivalent
to `X k = 0` for all `k < a`. -/
theorem isBernoulliSum_lawProb_ge_eq_one_iff {X : ℕ → ℝ} {q : ℝ}
    (hX : IsBernoulliSum X q) (a : ℕ) :
    lawProb X (a ≤ ·) = 1 ↔ ∀ k < a, X k = 0 := by
  obtain ⟨n, _, p, hp, _, rfl⟩ := hX
  have hcompl := isBernoulliSum_lawProb_add_compl ⟨n, by omega, p, hp, rfl, rfl⟩ (a ≤ ·)
  constructor
  · intro h1 k hka
    have hlt0 : lawProb (bernoulliSumLaw p) (fun j => ¬ a ≤ j) = 0 := by linarith
    rw [lawProb_bernoulliSumLaw_eq_sum] at hlt0
    by_cases hkn : k ≤ n
    · have hmem : k ∈ Finset.range (n + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hkn)
      have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => by
        by_cases h : ¬ a ≤ j
        · simp [h, bernoulliSumLaw_nonneg hp j]
        · simp [h]).mp hlt0 k hmem
      have hnot : ¬ a ≤ k := by omega
      simpa [hnot] using hterm
    · exact bernoulliSumLaw_eq_zero_of_gt p (by omega)
  · intro hzero
    have hlt0 : lawProb (bernoulliSumLaw p) (fun j => ¬ a ≤ j) = 0 := by
      rw [lawProb_bernoulliSumLaw_eq_sum]
      refine Finset.sum_eq_zero fun j _ => ?_
      by_cases h : a ≤ j
      · simp [h]
      · simp [h, hzero j (by omega)]
    linarith

/-- If `X` is a `BS(q)` law with `P[X ≥ a] = 1`, then `a ≤ q` and there is a `BS(q - a)` law `Y`
such that `X (j + a) = Y j` for all `j` (and `X m = 0` for all `m < a`). -/
theorem bernoulliSum_shift_of_ge {X : ℕ → ℝ} {q : ℝ} {a : ℕ}
    (hX : IsBernoulliSum X q) (hge : lawProb X (a ≤ ·) = 1) :
    (a : ℝ) ≤ q ∧ ∃ Y : ℕ → ℝ, IsBernoulliSum Y (q - a) ∧
      (∀ j, X (j + a) = Y j) ∧ (∀ m < a, X m = 0) := by
  have hzero : ∀ m < a, X m = 0 := (isBernoulliSum_lawProb_ge_eq_one_iff hX a).mp hge
  obtain ⟨n, hn, p, hp, rfl, rfl⟩ := hX
  let S₁ : Finset (Fin n) := univ.filter (fun i => p i = 1)
  have hS₁_pos : 0 < bernoulliSumLaw p S₁.card := by
    unfold bernoulliSumLaw
    have hmem : S₁ ∈ (univ : Finset (Finset (Fin n))).filter (fun S => S.card = S₁.card) := by
      simp
    have hterm_pos : 0 < (∏ i ∈ S₁, p i) * ∏ i ∈ S₁ᶜ, (1 - p i) := by
      refine mul_pos ?_ ?_
      · refine Finset.prod_pos fun i hi => ?_
        have h1 : p i = 1 := (Finset.mem_filter.mp hi).2
        linarith
      · refine Finset.prod_pos fun i hi => ?_
        have hne : p i ≠ 1 := by
          simp only [S₁, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and] at hi
          exact hi
        exact sub_pos.mpr (lt_of_le_of_ne (hp i).2 hne)
    exact lt_of_lt_of_le hterm_pos (Finset.single_le_sum
      (f := fun S : Finset (Fin n) => (∏ i ∈ S, p i) * ∏ i ∈ Sᶜ, (1 - p i))
      (fun S _ => mul_nonneg (Finset.prod_nonneg fun i _ => (hp i).1)
        (Finset.prod_nonneg fun i _ => sub_nonneg.mpr (hp i).2)) hmem)
  have ha_le_S₁ : a ≤ S₁.card := by
    by_contra hlt
    have := hzero S₁.card (by omega)
    linarith
  have ha_le_sum : (a : ℝ) ≤ ∑ i, p i := by
    have h1 : (S₁.card : ℝ) = ∑ i ∈ S₁, p i := by
      have : ∀ i ∈ S₁, p i = 1 := fun i hi => (Finset.mem_filter.mp hi).2
      rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul, mul_one]
    have h2 : ∑ i ∈ S₁, p i ≤ ∑ i, p i :=
      Finset.sum_le_univ_sum_of_nonneg fun i => (hp i).1
    exact le_trans (by exact_mod_cast ha_le_S₁) (h1 ▸ h2)
  have ha_le_n : a ≤ n := le_trans ha_le_S₁ (by simpa using Finset.card_le_univ S₁)
  obtain ⟨A, hA_sub, hA_card⟩ := Finset.exists_subset_card_eq ha_le_S₁
  have hA_one : ∀ i ∈ A, p i = 1 := fun i hi => (Finset.mem_filter.mp (hA_sub hi)).2
  -- Build a bijection `Fin a ⊕ Fin (n - a) ≃ Fin n` placing `A` first, then peel off `a` ones.
  have hAc_card : Aᶜ.card = n - a := by
    rw [Finset.card_compl, Fintype.card_fin, hA_card]
  have eA : Fin a ≃ {i : Fin n // i ∈ A} :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hA_card])).symm
  have eAc : Fin (n - a) ≃ {i : Fin n // i ∈ Aᶜ} :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hAc_card])).symm
  let e : Fin (a + (n - a)) ≃ Fin n :=
    finSumFinEquiv.symm.trans ((Equiv.sumCongr eA eAc).trans
      { toFun := Sum.elim Subtype.val Subtype.val
        invFun := fun i => if h : i ∈ A then Sum.inl ⟨i, h⟩
          else Sum.inr ⟨i, Finset.mem_compl.mpr h⟩
        left_inv := fun s => by
          rcases s with ⟨i, hi⟩ | ⟨i, hi⟩
          · simp [hi]
          · have hni : i ∉ A := Finset.mem_compl.mp hi
            simp [hni]
        right_inv := fun i => by
          by_cases h : i ∈ A <;> simp [h] })
  let q_rem : Fin (n - a) → ℝ := fun j => p (eAc j).1
  have hq_rem_bounds : ∀ j, 0 ≤ q_rem j ∧ q_rem j ≤ 1 := fun j => hp (eAc j).1
  have hq_rem_sum : ∑ j, q_rem j = (∑ i, p i) - (a : ℝ) := by
    have hsum_A : ∑ i ∈ A, p i = (a : ℝ) := by
      rw [Finset.sum_congr rfl hA_one, Finset.sum_const, hA_card, nsmul_eq_mul, mul_one]
    have hsum_Ac : ∑ j, q_rem j = ∑ i ∈ Aᶜ, p i := by
      rw [← Finset.sum_attach Aᶜ]
      exact Equiv.sum_comp eAc (fun x : {i : Fin n // i ∈ Aᶜ} => p x.1)
    have hadd := Finset.sum_add_sum_compl A p
    linarith
  -- Show `bernoulliSumLaw p (j + a) = bernoulliSumLaw q_rem j` by induction on `a` ones.
  have hlaw_shift : ∀ j, bernoulliSumLaw p (j + a) = bernoulliSumLaw q_rem j := by
    intro j
    have hperm : bernoulliSumLaw p (j + a) = bernoulliSumLaw (p ∘ e) (j + a) :=
      (bernoulliSumLaw_equiv p e (j + a)).symm
    rw [hperm]
    have hpe : ∀ m : ℕ, ∀ (r : Fin (m + (n - a)) → ℝ),
        (∀ i : Fin m, r (Fin.castAdd (n - a) i) = 1) →
        (∀ i : Fin (n - a), r (Fin.natAdd m i) = q_rem i) →
        bernoulliSumLaw r (j + m) = bernoulliSumLaw q_rem j := by
      intro m
      induction m with
      | zero =>
        intro r _ hr2
        have hre : r = q_rem ∘ (finCongr (Nat.zero_add (n - a))) := by
          ext i
          have := hr2 (finCongr (Nat.zero_add (n - a)) i)
          simpa using this
        rw [hre, bernoulliSumLaw_equiv]
        simp
      | succ m ihm =>
        intro r hr1 hr2
        let r' : Fin (m + (n - a)) → ℝ := fun i =>
          r (finCongr (Nat.succ_add m (n - a)).symm i.succ)
        let e0 : Fin ((m + (n - a)) + 1) ≃ Fin ((m + 1) + (n - a)) :=
          finCongr (by omega)
        have hcomp : r ∘ e0 = Fin.cons 1 r' := by
          ext i
          refine Fin.cases ?_ ?_ i
          · have h0 := hr1 0
            rw [← h0]
            simp only [Function.comp_apply, Fin.cons_zero]
            congr 1
          · intro u
            simp only [Function.comp_apply, Fin.cons_succ, r', e0]
        have heq1 : bernoulliSumLaw r (j + (m + 1)) = bernoulliSumLaw (r ∘ e0) (j + (m + 1)) :=
          (bernoulliSumLaw_equiv r e0 (j + (m + 1))).symm
        rw [heq1, hcomp, show j + (m + 1) = (j + m) + 1 by omega, bernoulliSumLaw_cons_succ]
        simp only [sub_self, zero_mul, one_mul, zero_add]
        refine ihm r' ?_ ?_
        · intro i
          have := hr1 i.succ
          convert this using 2
          ext; simp
        · intro i
          have := hr2 i
          convert this using 2
          ext; simp; omega
    refine hpe a (p ∘ e) ?_ ?_
    · intro i
      have hmem : (eA i).1 ∈ A := (eA i).2
      have heval : e (Fin.castAdd (n - a) i) = (eA i).1 := by
        simp [e, finSumFinEquiv_symm_apply_castAdd]
      simp [heval, hA_one _ hmem]
    · intro i
      have heval : e (Fin.natAdd a i) = (eAc i).1 := by
        simp [e, finSumFinEquiv_symm_apply_natAdd]
      simp [heval, q_rem]
  refine ⟨ha_le_sum, bernoulliSumLaw q_rem, ?_, hlaw_shift, hzero⟩
  by_cases hrem : 1 ≤ n - a
  · exact ⟨n - a, hrem, q_rem, hq_rem_bounds, hq_rem_sum, rfl⟩
  · have hrem0 : n - a = 0 := by omega
    refine ⟨1, le_rfl, fun _ => 0, fun _ => ⟨le_rfl, zero_le_one⟩, ?_, ?_⟩
    · have hq0 : ∑ j, q_rem j = 0 := by
        have : IsEmpty (Fin (n - a)) := hrem0 ▸ inferInstance
        simp
      simp; linarith
    · ext k
      have hpad := bernoulliSumLaw_pad_zeros (show n - a ≤ 1 by omega) q_rem k
      have hfun : (fun i : Fin 1 => if h : i.val < n - a then q_rem ⟨i.val, h⟩ else 0) =
          fun _ : Fin 1 => (0 : ℝ) := by
        ext i; simp [hrem0]
      rw [hfun] at hpad
      exact hpad.symm

/-! ### Fact 2.16 (`fact:evensum`) and Corollary 2.17 (`cor:bernoullisumeven`) -/

/-- **Fact 2.16** (`fact:evensum`, `preliminaries.tex:380–392`).

For `n` independent Bernoulli random variables each with success probability `0 ≤ p ≤ 1`,
`P[∑ B_i even] = (1 / 2) * (1 + (1 - 2p)^n)`. -/
theorem fact_2_16 (n : ℕ) (p : ℝ) (_hp0 : 0 ≤ p) (_hp1 : p ≤ 1) :
    lawProb (bernoulliSumLaw (fun _ : Fin n => p)) Even = (1 / 2 : ℝ) * (1 + (1 - 2 * p) ^ n) := by
  rw [lawProb_bernoulliSumLaw_eq_sum]
  simp_rw [bernoulliSumLaw_const]
  have h1 : (1 : ℝ) = ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * p ^ k * (1 - p) ^ (n - k) := by
    have h := add_pow p (1 - p) n
    rw [add_sub_cancel, one_pow] at h
    exact h.trans (Finset.sum_congr rfl fun k _ => by ring)
  have h2 : (1 - 2 * p) ^ n =
      ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * (-p) ^ k * (1 - p) ^ (n - k) := by
    have h := add_pow (-p) (1 - p) n
    have hsub : -p + (1 - p) = 1 - 2 * p := by ring
    rw [hsub] at h
    exact h.trans (Finset.sum_congr rfl fun k _ => by ring)
  have hsum : 1 + (1 - 2 * p) ^ n =
      ∑ k ∈ Finset.range (n + 1),
        if Even k then 2 * ((n.choose k : ℝ) * p ^ k * (1 - p) ^ (n - k)) else 0 := by
    have hadd : (∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * p ^ k * (1 - p) ^ (n - k)) +
        (∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * (-p) ^ k * (1 - p) ^ (n - k)) =
        ∑ k ∈ Finset.range (n + 1),
          if Even k then 2 * ((n.choose k : ℝ) * p ^ k * (1 - p) ^ (n - k)) else 0 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases hk : Even k
      · simp only [hk, ↓reduceIte, hk.neg_pow]
        ring
      · have hodd : Odd k := Nat.not_even_iff_odd.mp hk
        simp only [hk, ↓reduceIte, hodd.neg_pow]
        ring
    rw [h1, h2] at *
    linarith
  have h2sum : 2 * (∑ k ∈ Finset.range (n + 1),
      if Even k then (n.choose k : ℝ) * p ^ k * (1 - p) ^ (n - k) else 0) =
      1 + (1 - 2 * p) ^ n := by
    rw [hsum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    split_ifs <;> ring
  linarith

/-- **Corollary 2.17** (`cor:bernoullisumeven`, `preliminaries.tex:394–413`).

For any `BS(q)` random variable with `0 < q ≤ 6/5` (`1.2`),
`P[BS(q) even] ≤ (1 / 2) * (1 + e^{-2q})`. -/
theorem corollary_2_17 (hHoeff : Theorem_2_15_Statement) {X : ℕ → ℝ} {q : ℝ}
    (hX : IsBernoulliSum X q) (hq0 : 0 < q) (hq1 : q ≤ 6 / 5) :
    lawProb X Even ≤ (1 / 2 : ℝ) * (1 + Real.exp (-2 * q)) := by
  obtain ⟨n, hn, p, hp, hsum_p, rfl⟩ := hX
  have hqn : q ≤ (n : ℝ) := by
    rw [← hsum_p]
    calc
      ∑ i : Fin n, p i ≤ ∑ _i : Fin n, (1 : ℝ) := Finset.sum_le_sum fun i _ => (hp i).2
      _ = (n : ℝ) := by simp
  let g : ℕ → ℝ := fun k => if Even k then 1 else 0
  obtain ⟨pStar, x, hx0, hx1, hpStar_vals, hsum_pStar, hmax⟩ :=
    (hHoeff n q (le_of_lt hq0) hqn g).2
  have hle_star : lawProb (bernoulliSumLaw p) Even ≤ lawProb (bernoulliSumLaw pStar) Even := by
    rw [lawProb_bernoulliSumLaw_eq_sum, lawProb_bernoulliSumLaw_eq_sum]
    have h1 := hmax p hp hsum_p
    simpa [g, mul_ite] using h1
  refine le_trans hle_star ?_
  set ℓ := (univ.filter (fun i : Fin n => pStar i = 1)).card
  set r := (univ.filter (fun i : Fin n => pStar i = x)).card
  have hq_decomp : q = (ℓ : ℝ) + (r : ℝ) * x := by
    rw [← hsum_pStar]
    exact sum_three_val (ne_of_gt hx0) (ne_of_lt hx1) hpStar_vals
  have hℓ_le1 : ℓ ≤ 1 := by
    have hrx : 0 ≤ (r : ℝ) * x := mul_nonneg (Nat.cast_nonneg r) (le_of_lt hx0)
    have hℓ_lt2 : (ℓ : ℝ) < 2 := by linarith
    have : ℓ < 2 := by exact_mod_cast hℓ_lt2
    omega
  have hlaw_star : ∀ k, bernoulliSumLaw pStar k =
      if k < ℓ then 0 else bernoulliSumLaw (fun _ : Fin r => x) (k - ℓ) :=
    fun k => bernoulliSumLaw_three_val (ne_of_gt hx0) (ne_of_lt hx1) hpStar_vals k
  have hle_exp : 1 / 25 ≤ Real.exp (-12 / 5) := by
    have hbase : (3 / 5 : ℝ) ≤ Real.exp (-2 / 5) := by
      linarith [Real.add_one_le_exp (-2 / 5 : ℝ)]
    calc
      (1 / 25 : ℝ) ≤ (3 / 5 : ℝ) ^ 6 := by norm_num
      _ ≤ (Real.exp (-2 / 5 : ℝ)) ^ 6 := pow_le_pow_left₀ (by norm_num) hbase 6
      _ = Real.exp ((6 : ℕ) * (-2 / 5 : ℝ)) := (Real.exp_nat_mul _ 6).symm
      _ = Real.exp (-12 / 5 : ℝ) := by norm_num
  -- Split on `ℓ = 0` vs `ℓ = 1`
  have hℓ_cases : ℓ = 0 ∨ ℓ = 1 := by omega
  rcases hℓ_cases with hℓ0 | hℓ1
  · -- `ℓ = 0`: `pStar` has `r` entries equal to `x` and mean `r * x = q`.
    have hlaw_eq : bernoulliSumLaw pStar = bernoulliSumLaw (fun _ : Fin r => x) := by
      ext k; simp [hlaw_star k, hℓ0]
    rw [hlaw_eq, fact_2_16 r x (le_of_lt hx0) (le_of_lt hx1)]
    have hrx : (r : ℝ) * x = q := by rw [hℓ0] at hq_decomp; simp at hq_decomp; linarith
    have hr_pos : 1 ≤ r := by
      by_contra h
      have hr0 : r = 0 := by omega
      rw [hr0] at hrx; simp at hrx; linarith
    suffices hpow : (1 - 2 * x) ^ r ≤ Real.exp (-2 * q) by linarith
    by_cases hx_half : x ≤ 1 / 2
    · have h12 : 0 ≤ 1 - 2 * x := by linarith
      have hexp1 : 1 - 2 * x ≤ Real.exp (-2 * x) := by linarith [Real.add_one_le_exp (-2 * x)]
      calc
        (1 - 2 * x) ^ r ≤ (Real.exp (-2 * x)) ^ r := pow_le_pow_left₀ h12 hexp1 r
        _ = Real.exp ((r : ℝ) * (-2 * x)) := (Real.exp_nat_mul _ r).symm
        _ = Real.exp (-2 * q) := by congr 1; linarith
    · -- `x > 1/2`, so `r ≤ 2` since `r * x = q ≤ 6/5 < 3/2`.
      push Not at hx_half
      have hr_le2 : r ≤ 2 := by
        by_contra h
        have hr3 : (3 : ℝ) ≤ r := by exact_mod_cast (show 3 ≤ r by omega)
        nlinarith
      have hr_cases : r = 1 ∨ r = 2 := by omega
      rcases hr_cases with hr1 | hr2
      · rw [hr1] at hrx ⊢
        simp only [Nat.cast_one, one_mul] at hrx
        rw [pow_one, hrx]
        linarith [Real.add_one_le_exp (-2 * q)]
      · rw [hr2] at hrx ⊢
        have h12 : (1 - 2 * x) ^ 2 = (1 - q) ^ 2 := by
          have : 2 * x = q := by push_cast at hrx; linarith
          rw [this]
        rw [h12]
        have hq_gt1 : 1 < q := by push_cast at hrx; linarith
        have hsq_le : (1 - q) ^ 2 ≤ 1 / 25 := by nlinarith
        have hexp_ge : Real.exp (-12 / 5) ≤ Real.exp (-2 * q) :=
          Real.exp_le_exp.mpr (by linarith)
        linarith
  · -- `ℓ = 1`: `X^* = 1 + Y` where `Y ~ Bin(r, x)` has mean `r * x = q - 1 ≤ 1/5`.
    have hrx : (r : ℝ) * x = q - 1 := by rw [hℓ1] at hq_decomp; push_cast at hq_decomp; linarith
    have heven_eq : lawProb (bernoulliSumLaw pStar) Even =
        lawProb (bernoulliSumLaw (fun _ : Fin r => x)) (fun j => ¬ Even j) := by
      have hlhs : lawProb (bernoulliSumLaw pStar) Even =
          ∑' k : ℕ, if Even k then bernoulliSumLaw pStar k else 0 := by
        unfold lawProb; congr 1; ext k; by_cases h : Even k <;> simp [h]
      have hrhs : lawProb (bernoulliSumLaw (fun _ : Fin r => x)) (fun j => ¬ Even j) =
          ∑' j : ℕ, if ¬ Even j then bernoulliSumLaw (fun _ : Fin r => x) j else 0 := by
        unfold lawProb; congr 1; ext j; by_cases h : Even j <;> simp [h]
      rw [hlhs, hrhs]
      have hsumm : Summable (fun k : ℕ => if Even k then bernoulliSumLaw pStar k else 0) := by
        refine summable_of_ne_finset_zero (s := Finset.range (n + 1)) fun k hk => ?_
        rw [bernoulliSumLaw_eq_zero_of_gt pStar (by rw [Finset.mem_range] at hk; omega)]
        simp
      rw [hsumm.tsum_eq_zero_add, hlaw_star 0, hℓ1]
      simp only [Nat.zero_lt_one, ↓reduceIte, ite_self, zero_add]
      congr 1
      ext j
      rw [hlaw_star (j + 1), hℓ1]
      have hnot : ¬ j + 1 < 1 := by omega
      simp only [hnot, ↓reduceIte, Nat.add_sub_cancel, Nat.even_add_one]
    have hcompl := isBernoulliSum_lawProb_add_compl
      (X := bernoulliSumLaw (fun _ : Fin r => x)) (q := (r : ℝ) * x)
      (by
        by_cases hr0 : r = 0
        · refine ⟨1, le_rfl, fun _ => 0, fun _ => ⟨le_rfl, zero_le_one⟩, ?_, ?_⟩
          · simp [hr0]
          · ext k
            have hpad := bernoulliSumLaw_pad_zeros (show r ≤ 1 by omega) (fun _ : Fin r => x) k
            have hfun : (fun i : Fin 1 => if h : i.val < r then x else 0) = fun _ => 0 := by
              ext i; simp [hr0]
            rw [hfun] at hpad; exact hpad.symm
        · exact ⟨r, by omega, fun _ => x, fun _ => ⟨le_of_lt hx0, le_of_lt hx1⟩, by simp, rfl⟩)
      Even
    rw [fact_2_16 r x (le_of_lt hx0) (le_of_lt hx1)] at hcompl
    have hodd_eq : lawProb (bernoulliSumLaw pStar) Even = (1 / 2 : ℝ) * (1 - (1 - 2 * x) ^ r) := by
      linarith
    rw [hodd_eq]
    have hpow_nonneg : 0 ≤ (1 - 2 * x) ^ r := by
      by_cases hr0 : r = 0
      · simp [hr0]
      · have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (show 1 ≤ r by omega)
        have hx_le : x ≤ 1 / 5 := by nlinarith
        exact pow_nonneg (by linarith) _
    have hexp_pos : 0 < Real.exp (-2 * q) := Real.exp_pos _
    linarith

/-! ### Corollary 2.19 (`cor:logconcaveexpecation`) -/

/-- **Corollary 2.19** (`cor:logconcaveexpecation`, `preliminaries.tex:443–455`).

Let `X` be a `BS(q)` random variable such that `P[X = k] ≥ 1 - ε` for some integer `k ≥ 1` and
`ε < 1/10`. Then `k * (1 - ε) ≤ q ≤ k * (1 + ε) + 3 * ε`. -/
theorem corollary_2_19 {X : ℕ → ℝ} {q ε : ℝ} {k : ℕ}
    (hX : IsBernoulliSum X q) (hk : 1 ≤ k) (hε : ε < 1 / 10) (hprob : 1 - ε ≤ X k) :
    (k : ℝ) * (1 - ε) ≤ q ∧ q ≤ (k : ℝ) * (1 + ε) + 3 * ε := by
  have hε0 : 0 ≤ ε := by linarith [isBernoulliSum_le_one hX k]
  obtain ⟨n, hn, p, hp, hsum_p, rfl⟩ := hX
  have hX_nonneg : ∀ j, 0 ≤ bernoulliSumLaw p j := bernoulliSumLaw_nonneg hp
  have hX_sum : ∑ j ∈ Finset.range (n + 1), bernoulliSumLaw p j = 1 := sum_bernoulliSumLaw p
  have hX_mean : ∑ j ∈ Finset.range (n + 1), (j : ℝ) * bernoulliSumLaw p j = q := by
    rw [sum_mul_bernoulliSumLaw, hsum_p]
  have hXk_pos : 0 < bernoulliSumLaw p k := by linarith
  have hkn : k ≤ n := by
    by_contra hgt
    have := bernoulliSumLaw_eq_zero_of_gt p (k := k) (by omega)
    linarith
  constructor
  · -- Left inequality: `k * (1 - ε) ≤ q`
    have hmem : k ∈ Finset.range (n + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hkn)
    calc
      (k : ℝ) * (1 - ε) ≤ (k : ℝ) * bernoulliSumLaw p k :=
        mul_le_mul_of_nonneg_left hprob (Nat.cast_nonneg k)
      _ ≤ ∑ j ∈ Finset.range (n + 1), (j : ℝ) * bernoulliSumLaw p j :=
        Finset.single_le_sum (fun j _ => mul_nonneg (Nat.cast_nonneg j) (hX_nonneg j)) hmem
      _ = q := hX_mean
  · -- Right inequality: `q ≤ k * (1 + ε) + 3 * ε`
    by_cases hkn_eq : k = n
    · have hle_k : q ≤ (k : ℝ) := by
        rw [← hX_mean, hkn_eq]
        calc
          ∑ j ∈ Finset.range (n + 1), (j : ℝ) * bernoulliSumLaw p j
              ≤ ∑ j ∈ Finset.range (n + 1), (n : ℝ) * bernoulliSumLaw p j := by
                refine Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_right ?_ (hX_nonneg j)
                exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          _ = (n : ℝ) * ∑ j ∈ Finset.range (n + 1), bernoulliSumLaw p j :=
                (Finset.mul_sum _ _ _).symm
          _ = (n : ℝ) := by rw [hX_sum, mul_one]
      have hk_nonneg : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      nlinarith
    · have hk1n : k + 1 ≤ n := by omega
      have hsplit_range : Finset.range (n + 1) = Finset.range (k + 1) ∪ Finset.Icc (k + 1) n := by
        ext j; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Icc]; omega
      have hdisj : Disjoint (Finset.range (k + 1)) (Finset.Icc (k + 1) n) := by
        rw [Finset.disjoint_left]
        intro j hj1 hj2
        rw [Finset.mem_range] at hj1; rw [Finset.mem_Icc] at hj2; omega
      have hhead_prob :
          (∑ j ∈ Finset.range (k + 1), bernoulliSumLaw p j) + bernoulliSumLaw p (k + 1) ≤ 1 := by
        rw [← hX_sum, hsplit_range, Finset.sum_union hdisj]
        have hmem1 : k + 1 ∈ Finset.Icc (k + 1) n := Finset.mem_Icc.mpr ⟨le_rfl, hk1n⟩
        linarith [Finset.single_le_sum (fun j _ => hX_nonneg j) hmem1]
      have hXk1_le : bernoulliSumLaw p (k + 1) ≤ ε := by
        have hmemk : k ∈ Finset.range (k + 1) := Finset.mem_range.mpr (Nat.lt_succ_self k)
        have hle_head : bernoulliSumLaw p k ≤ ∑ j ∈ Finset.range (k + 1), bernoulliSumLaw p j :=
          Finset.single_le_sum (fun j _ => hX_nonneg j) hmemk
        linarith
      -- Apply Lemma 2.18 with `γ = ε / (1 - ε)`
      let γ := ε / (1 - ε)
      have h1mε : 0 < 1 - ε := by linarith
      have h1m2ε : 0 < 1 - 2 * ε := by linarith
      have hγ1 : γ < 1 := by rw [div_lt_one h1mε]; linarith
      have hγ_cond : bernoulliSumLaw p (k + 1) ≤ γ * bernoulliSumLaw p k := by
        calc
          bernoulliSumLaw p (k + 1) ≤ ε := hXk1_le
          _ = γ * (1 - ε) := by simp [γ]; field_simp [ne_of_gt h1mε]
          _ ≤ γ * bernoulliSumLaw p k :=
            mul_le_mul_of_nonneg_left hprob (div_nonneg hε0 (le_of_lt h1mε))
      have h218 := (lemma_2_18 (fun j _ => hX_nonneg j)
        (bernoulliSumLaw_isLogConcave hp n) (bernoulliSumLaw_hasNoInternalZeros hp n)
        hk1n hXk_pos hγ1 hγ_cond).2
      have h1mγ : 1 - γ = (1 - 2 * ε) / (1 - ε) := by
        simp [γ]; field_simp [ne_of_gt h1mε]; ring
      have hγ_div : γ / (1 - γ) = ε / (1 - 2 * ε) := by
        rw [h1mγ]; simp [γ]; field_simp [ne_of_gt h1mε, ne_of_gt h1m2ε]
      have htail : ∑ j ∈ Finset.Icc (k + 1) n, (j : ℝ) * bernoulliSumLaw p j ≤
          bernoulliSumLaw p (k + 1) * ((1 - ε) / (1 - 2 * ε)) *
            ((k : ℝ) + 1 + ε / (1 - 2 * ε)) := by
        have hcomm : ∑ j ∈ Finset.Icc (k + 1) n, (j : ℝ) * bernoulliSumLaw p j =
            ∑ j ∈ Finset.Icc (k + 1) n, bernoulliSumLaw p j * (j : ℝ) :=
          Finset.sum_congr rfl fun j _ => mul_comm _ _
        rw [hcomm]
        calc
          ∑ j ∈ Finset.Icc (k + 1) n, bernoulliSumLaw p j * (j : ℝ)
              ≤ bernoulliSumLaw p (k + 1) / (1 - γ) * ((k + 1 : ℝ) + γ / (1 - γ)) := h218
          _ = bernoulliSumLaw p (k + 1) * ((1 - ε) / (1 - 2 * ε)) *
                ((k : ℝ) + 1 + ε / (1 - 2 * ε)) := by
              rw [hγ_div, h1mγ]; field_simp [ne_of_gt h1mε, ne_of_gt h1m2ε]
      have hhead : ∑ j ∈ Finset.range (k + 1), (j : ℝ) * bernoulliSumLaw p j ≤
          (k : ℝ) * (1 - bernoulliSumLaw p (k + 1)) := by
        calc
          ∑ j ∈ Finset.range (k + 1), (j : ℝ) * bernoulliSumLaw p j
              ≤ ∑ j ∈ Finset.range (k + 1), (k : ℝ) * bernoulliSumLaw p j := by
                refine Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_right ?_ (hX_nonneg j)
                exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          _ = (k : ℝ) * ∑ j ∈ Finset.range (k + 1), bernoulliSumLaw p j :=
                (Finset.mul_sum _ _ _).symm
          _ ≤ (k : ℝ) * (1 - bernoulliSumLaw p (k + 1)) :=
                mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg k)
      have hq_le1 : q ≤ (k : ℝ) * (1 - bernoulliSumLaw p (k + 1)) +
          bernoulliSumLaw p (k + 1) * ((1 - ε) / (1 - 2 * ε)) *
            ((k : ℝ) + 1 + ε / (1 - 2 * ε)) := by
        rw [← hX_mean, hsplit_range, Finset.sum_union hdisj]
        linarith
      -- Since `((1 - ε)/(1 - 2ε)) * (k + 1 + ε/(1 - 2ε)) - k ≥ 0`, replace `p_{k+1}` by `ε`.
      have hcoeff_ge : (k : ℝ) ≤ ((1 - ε) / (1 - 2 * ε)) * ((k : ℝ) + 1 + ε / (1 - 2 * ε)) := by
        have hge1 : (1 : ℝ) ≤ (1 - ε) / (1 - 2 * ε) := by rw [le_div_iff₀ h1m2ε]; linarith
        have hge2 : (k : ℝ) ≤ (k : ℝ) + 1 + ε / (1 - 2 * ε) := by
          have : 0 ≤ ε / (1 - 2 * ε) := div_nonneg hε0 (le_of_lt h1m2ε)
          linarith
        nlinarith [Nat.cast_nonneg (α := ℝ) k]
      have hq_le2 : q ≤ (k : ℝ) * (1 - ε) +
          ε * ((1 - ε) / (1 - 2 * ε)) * ((k : ℝ) + 1 + ε / (1 - 2 * ε)) := by
        have hmono : (bernoulliSumLaw p (k + 1)) *
            (((1 - ε) / (1 - 2 * ε)) * ((k : ℝ) + 1 + ε / (1 - 2 * ε)) - (k : ℝ)) ≤
            ε * (((1 - ε) / (1 - 2 * ε)) * ((k : ℝ) + 1 + ε / (1 - 2 * ε)) - (k : ℝ)) :=
          mul_le_mul_of_nonneg_right hXk1_le (sub_nonneg.mpr hcoeff_ge)
        linarith
      -- Final algebraic bound for `0 ≤ ε < 1/10`:
      -- `((1 - ε)/(1 - 2ε)) * (k + 1 + ε/(1 - 2ε)) ≤ 2*k + 3`.
      have hbound_coeff :
          ((1 - ε) / (1 - 2 * ε)) * ((k : ℝ) + 1 + ε / (1 - 2 * ε)) ≤ 2 * (k : ℝ) + 3 := by
        have hident :
            (2 * (k : ℝ) + 3) - ((1 - ε) / (1 - 2 * ε)) * ((k : ℝ) + 1 + ε / (1 - 2 * ε)) =
            ((k : ℝ) * (1 - 2 * ε) * (1 - 3 * ε) + (2 - 10 * ε + 11 * ε ^ 2)) /
              (1 - 2 * ε) ^ 2 := by
          field_simp [ne_of_gt h1m2ε]
          ring
        suffices h : 0 ≤ (2 * (k : ℝ) + 3) -
            ((1 - ε) / (1 - 2 * ε)) * ((k : ℝ) + 1 + ε / (1 - 2 * ε)) by linarith
        rw [hident]
        refine div_nonneg ?_ (sq_nonneg _)
        have hterm1 : 0 ≤ (k : ℝ) * (1 - 2 * ε) * (1 - 3 * ε) := by
          have : 0 ≤ (k : ℝ) := Nat.cast_nonneg k
          have : 0 < 1 - 3 * ε := by linarith
          positivity
        have hterm2 : 0 ≤ 2 - 10 * ε + 11 * ε ^ 2 := by nlinarith
        linarith
      have hmul := mul_le_mul_of_nonneg_left hbound_coeff hε0
      linarith

end MetricTSP
