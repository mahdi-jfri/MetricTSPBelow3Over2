module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Splits
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.BigOperators.Fin

/-!
# Grace–Walsh–Szegő coincidence theorem on the upper half-plane

Proves `polarize_ne_zero_of_zeroFree_upper`: if `P : Polynomial ℂ` has degree `≤ d` and no root in
the open upper half-plane `ℍ = {z : ℂ | 0 < z.im}`, then its `d`-polarization
`polarize d P w = ∑ S : Finset (Fin d), (P.coeff S.card / C(d, S.card)) * ∏ i ∈ S, w i`
is nonzero whenever every `w i ∈ ℍ`.

The proof proceeds by induction on `d` using Laguerre's polar derivative
`Q = (d + 1) P + (u - X) P'` and Cauchy–Schwarz for `Complex.normSq`.
-/

@[expose] public section

namespace MetricTSP

open Finset

/-- The `d`-polarization of a univariate complex polynomial `P` of degree `≤ d`. -/
noncomputable def polarize (d : ℕ) (P : Polynomial ℂ) (w : Fin d → ℂ) : ℂ :=
  ∑ S : Finset (Fin d), (P.coeff S.card / (d.choose S.card : ℂ)) * ∏ i ∈ S, w i

/-- Cauchy–Schwarz for `Complex.normSq` over a finite index set:
`Complex.normSq (∑ i, z i) ≤ (Fintype.card κ) * ∑ i, Complex.normSq (z i)`. -/
private theorem normSq_sum_le_card_mul_sum_normSq {κ : Type*} [Fintype κ] (z : κ → ℂ) :
    Complex.normSq (∑ i : κ, z i) ≤ (Fintype.card κ : ℝ) * ∑ i : κ, Complex.normSq (z i) := by
  have hnn : 0 ≤ ∑ i : κ, ∑ j : κ, Complex.normSq (z i - z j) :=
    sum_nonneg fun i _ => sum_nonneg fun j _ => Complex.normSq_nonneg _
  have hid : ∑ i : κ, ∑ j : κ, Complex.normSq (z i - z j) =
      2 * ((Fintype.card κ : ℝ) * ∑ i : κ, Complex.normSq (z i) -
        Complex.normSq (∑ i : κ, z i)) := by
    have hre_sq : (∑ i : κ, (z i).re) ^ 2 = ∑ i : κ, ∑ j : κ, (z i).re * (z j).re := by
      rw [sq, sum_mul_sum]
    have him_sq : (∑ i : κ, (z i).im) ^ 2 = ∑ i : κ, ∑ j : κ, (z i).im * (z j).im := by
      rw [sq, sum_mul_sum]
    have hns : ∀ a b : ℂ, Complex.normSq (a - b) =
        Complex.normSq a + Complex.normSq b - 2 * (a.re * b.re + a.im * b.im) := by
      intro a b
      simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
      ring
    simp_rw [hns, sum_sub_distrib, sum_add_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul]
    rw [Complex.normSq_apply, Complex.re_sum, Complex.im_sum]
    have hsum_add : (∑ i : κ, ∑ j : κ, ((z i).re * (z j).re + (z i).im * (z j).im)) =
        (∑ i : κ, (z i).re) * (∑ i : κ, (z i).re) + (∑ i : κ, (z i).im) * (∑ i : κ, (z i).im) := by
      simp_rw [sum_add_distrib, ← sq, hre_sq, him_sq]
    rw [hsum_add, ← mul_sum]
    ring
  linarith

/-- Logarithmic derivative of a factored complex polynomial:
`P.derivative.eval y / P.eval y = (P.roots.map fun r => (y - r)⁻¹).sum` whenever `P.eval y ≠ 0`. -/
private theorem eval_derivative_div_eval_eq_sum_roots {P : Polynomial ℂ} {y : ℂ}
    (hy : P.eval y ≠ 0) :
    P.derivative.eval y / P.eval y = (P.roots.map fun r => (y - r)⁻¹).sum := by
  have hsp : P.Splits := IsAlgClosed.splits P
  have hfact := hsp.eq_prod_roots
  have hlc : P.leadingCoeff ≠ 0 := fun h0 => hy (by rw [Polynomial.leadingCoeff_eq_zero.mp h0]; simp)
  have hms : ∀ s : Multiset ℂ, (∀ r ∈ s, y - r ≠ 0) →
      ((s.map fun r => Polynomial.X - Polynomial.C r).prod).derivative.eval y /
        ((s.map fun r => Polynomial.X - Polynomial.C r).prod).eval y =
      (s.map fun r => (y - r)⁻¹).sum := by
    intro s
    induction s using Multiset.induction_on with
    | empty => intro _; simp
    | cons a s ih =>
      intro hne
      have ha : y - a ≠ 0 := hne a (Multiset.mem_cons_self a s)
      have hs : ∀ r ∈ s, y - r ≠ 0 := fun r hr => hne r (Multiset.mem_cons_of_mem hr)
      have hprod_ne : ((s.map fun r => Polynomial.X - Polynomial.C r).prod).eval y ≠ 0 := by
        rw [Polynomial.eval_multiset_prod]
        refine Multiset.prod_ne_zero fun h0 => ?_
        obtain ⟨q, hq, hqy⟩ := Multiset.mem_map.mp h0
        obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.mp hq
        exact hs r hr (by simpa using hqy)
      rw [Multiset.map_cons, Multiset.prod_cons, Multiset.map_cons, Multiset.sum_cons,
        Polynomial.derivative_mul, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_mul,
        Polynomial.eval_mul]
      have hlin_eval : (Polynomial.X - Polynomial.C a).eval y = y - a := by simp
      have hlin_deriv : (Polynomial.X - Polynomial.C a).derivative.eval y = 1 := by simp
      rw [hlin_eval, hlin_deriv, one_mul, ← ih hs]
      field_simp [ha, hprod_ne]
  have hroots_ne : ∀ r ∈ P.roots, y - r ≠ 0 := by
    intro r hr h0
    have hyr : y = r := sub_eq_zero.mp h0
    exact hy (hyr ▸ Polynomial.isRoot_of_mem_roots hr)
  conv_lhs => rw [hfact]
  rw [Polynomial.derivative_C_mul, Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_C,
    mul_div_mul_left _ _ hlc]
  exact hms P.roots hroots_ne

/-- **Laguerre's polar derivative theorem on `ℍ`**: if `P` has degree `≤ d + 1` and no root in `ℍ`,
and `u ∈ ℍ`, then `Q = (d + 1) P + (u - X) P'` has degree `≤ d` and no root in `ℍ`. -/
private theorem polarDeriv_zeroFree_upper {d : ℕ} {P : Polynomial ℂ} {u : ℂ}
    (hdeg : P.natDegree ≤ d + 1)
    (hP : ∀ y : ℂ, 0 < y.im → P.eval y ≠ 0) (hu : 0 < u.im) :
    let Q := Polynomial.C ((d + 1 : ℕ) : ℂ) * P + (Polynomial.C u - Polynomial.X) * P.derivative
    Q.natDegree ≤ d ∧ ∀ y : ℂ, 0 < y.im → Q.eval y ≠ 0 := by
  intro Q
  have hQ_coeff : ∀ k : ℕ, Q.coeff k =
      ((d + 1 - k : ℤ) : ℂ) * P.coeff k + u * ((k + 1 : ℕ) : ℂ) * P.coeff (k + 1) := by
    intro k
    dsimp only [Q]
    rw [Polynomial.coeff_add, Polynomial.coeff_C_mul, sub_mul, Polynomial.coeff_sub,
      Polynomial.coeff_C_mul]
    cases k with
    | zero =>
      simp [Polynomial.coeff_derivative]
    | succ k =>
      rw [Polynomial.coeff_X_mul]
      simp only [Polynomial.coeff_derivative, Nat.cast_add, Nat.cast_one]
      push_cast
      ring
  constructor
  · refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk => ?_
    rw [hQ_coeff k]
    have hk1 : d + 1 < k + 1 := by omega
    have hP1 : P.coeff (k + 1) = 0 :=
      Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdeg hk1)
    by_cases hkeq : k = d + 1
    · subst hkeq
      simp [hP1]
    · have hk2 : d + 1 < k := by omega
      have hP0 : P.coeff k = 0 :=
        Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdeg hk2)
      simp [hP0, hP1]
  · intro y hy hQy
    have hPy : P.eval y ≠ 0 := hP y hy
    have hlog := eval_derivative_div_eval_eq_sum_roots hPy
    set S : ℂ := (P.roots.map fun r => (y - r)⁻¹).sum with hS_def
    have hQeq : ((d + 1 : ℕ) : ℂ) * P.eval y + (u - y) * P.derivative.eval y = 0 := by
      simpa [Q] using hQy
    have hdiv : ((d + 1 : ℕ) : ℂ) + (u - y) * S = 0 := by
      have h1 : (((d + 1 : ℕ) : ℂ) * P.eval y + (u - y) * P.derivative.eval y) / P.eval y = 0 := by
        rw [hQeq, zero_div]
      rw [add_div, mul_div_cancel_right₀ _ hPy, mul_div_assoc, hlog] at h1
      exact h1
    have hd1_ne : ((d + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero d)
    have hS_ne : S ≠ 0 := fun h0 => by rw [h0, mul_zero, add_zero] at hdiv; exact hd1_ne hdiv
    set zbar : ℂ := S / ((d + 1 : ℕ) : ℂ) with hzbar_def
    have hzbar_ne : zbar ≠ 0 := div_ne_zero hS_ne hd1_ne
    have hu_eq : u = y - zbar⁻¹ := by
      have h1 : (u - y) * zbar = -1 := by
        rw [hzbar_def, mul_div_assoc', div_eq_iff hd1_ne]
        linear_combination hdiv
      have h2 : u - y = -zbar⁻¹ := by
        rw [eq_neg_iff_add_eq_zero]
        have h3 := congrArg (· * zbar⁻¹) h1
        rw [mul_assoc, mul_inv_cancel₀ hzbar_ne, mul_one, neg_one_mul] at h3
        linear_combination h3
      linear_combination h2
    -- Pad `P.roots` with zeros to a tuple `z : Fin (d + 1) → ℂ` and apply Cauchy–Schwarz.
    have hm_le : P.roots.toList.length ≤ d + 1 := by
      rw [Multiset.length_toList]
      exact le_trans P.card_roots' hdeg
    let z : Fin (d + 1) → ℂ := fun i =>
      if h : i.val < P.roots.toList.length then (y - P.roots.toList.get ⟨i.val, h⟩)⁻¹ else 0
    have hsum_z : ∑ i : Fin (d + 1), z i = S := by
      rw [← Finset.sum_filter_add_sum_filter_not univ
        (fun i : Fin (d + 1) => i.val < P.roots.toList.length)]
      have hhi : ∑ i ∈ univ.filter (fun i : Fin (d + 1) => ¬ i.val < P.roots.toList.length),
          z i = 0 :=
        sum_eq_zero fun i hi => by
          have hnot := (mem_filter.mp hi).2
          simp only [z, hnot, ↓reduceDIte]
      rw [hhi, add_zero]
      have hbij : ∑ i ∈ univ.filter (fun i : Fin (d + 1) => i.val < P.roots.toList.length), z i =
          ∑ j : Fin P.roots.toList.length, (y - P.roots.toList.get j)⁻¹ := by
        symm
        refine sum_bij (fun (j : Fin P.roots.toList.length) _ =>
            (⟨j.val, lt_of_lt_of_le j.isLt hm_le⟩ : Fin (d + 1)))
          (fun j _ => mem_filter.mpr ⟨mem_univ _, j.isLt⟩)
          (fun j₁ _ j₂ _ h => Fin.ext (by simpa using congrArg Fin.val h))
          (fun i hi => ⟨⟨i.val, (mem_filter.mp hi).2⟩, mem_univ _, Fin.ext rfl⟩)
          (fun j _ => by simp only [z, j.isLt, ↓reduceDIte])
      rw [hbij, hS_def]
      conv_rhs => rw [← Multiset.coe_toList P.roots]
      rw [Multiset.map_coe, Multiset.sum_coe]
      have hofFn : List.ofFn (fun j : Fin P.roots.toList.length => (y - P.roots.toList.get j)⁻¹) =
          P.roots.toList.map (fun r => (y - r)⁻¹) := by
        refine List.ext_getElem (by simp) fun i hi1 hi2 => by simp
      rw [← hofFn, List.sum_ofFn]
    -- Every `z i` satisfies the disk inequality `y.im * normSq (z i) + (z i).im ≤ 0`.
    have hdisk : ∀ i : Fin (d + 1), y.im * Complex.normSq (z i) + (z i).im ≤ 0 := by
      intro i
      dsimp only [z]
      split_ifs with hi
      · set r := P.roots.toList.get ⟨i.val, hi⟩
        have hr_mem : r ∈ P.roots := Multiset.mem_toList.mp (P.roots.toList.get_mem ⟨i.val, hi⟩)
        have hr_im : r.im ≤ 0 := by
          by_contra hpos
          push Not at hpos
          exact hP r hpos (Polynomial.isRoot_of_mem_roots hr_mem)
        have hyr_ne : y - r ≠ 0 := fun h0 =>
          hPy (sub_eq_zero.mp h0 ▸ Polynomial.isRoot_of_mem_roots hr_mem)
        have hns_pos : 0 < Complex.normSq (y - r) := Complex.normSq_pos.mpr hyr_ne
        rw [map_inv₀, Complex.inv_im, Complex.sub_im]
        have heq : y.im * (Complex.normSq (y - r))⁻¹ + -(y.im - r.im) / Complex.normSq (y - r) =
            r.im / Complex.normSq (y - r) := by
          rw [← div_eq_mul_inv]
          ring
        rw [heq]
        exact div_nonpos_of_nonpos_of_nonneg hr_im hns_pos.le
      · simp
    -- Combine via Cauchy–Schwarz.
    have hcs := normSq_sum_le_card_mul_sum_normSq z
    rw [hsum_z, Fintype.card_fin] at hcs
    have hsum_disk : y.im * ∑ i : Fin (d + 1), Complex.normSq (z i) + S.im ≤ 0 := by
      have h1 : S.im = ∑ i : Fin (d + 1), (z i).im := by rw [← hsum_z, Complex.im_sum]
      rw [h1, mul_sum, ← sum_add_distrib]
      exact sum_nonpos fun i _ => hdisk i
    have hS_disk : y.im * Complex.normSq S + ((d + 1 : ℕ) : ℝ) * S.im ≤ 0 := by
      have h1 : y.im * Complex.normSq S ≤
          y.im * (((d + 1 : ℕ) : ℝ) * ∑ i : Fin (d + 1), Complex.normSq (z i)) :=
        mul_le_mul_of_nonneg_left hcs hy.le
      have hd1_pos : (0 : ℝ) < (d + 1 : ℕ) := by positivity
      have h2 := mul_le_mul_of_nonneg_left hsum_disk hd1_pos.le
      nlinarith
    have hzbar_disk : y.im * Complex.normSq zbar + zbar.im ≤ 0 := by
      have hd1_pos : (0 : ℝ) < (d + 1 : ℕ) := by positivity
      have hns_z : Complex.normSq zbar = Complex.normSq S / ((d + 1 : ℕ) : ℝ) ^ 2 := by
        rw [hzbar_def, map_div₀]
        have hcast : Complex.normSq ((d + 1 : ℕ) : ℂ) = ((d + 1 : ℕ) : ℝ) ^ 2 := by
          rw [← Complex.ofReal_natCast, Complex.normSq_ofReal, sq]
        rw [hcast]
      have him_z : zbar.im = S.im / ((d + 1 : ℕ) : ℝ) := by
        rw [hzbar_def, ← Complex.ofReal_natCast, Complex.div_ofReal_im]
      rw [hns_z, him_z]
      have h3 : y.im * (Complex.normSq S / ((d + 1 : ℕ) : ℝ) ^ 2) + S.im / ((d + 1 : ℕ) : ℝ) =
          (y.im * Complex.normSq S + ((d + 1 : ℕ) : ℝ) * S.im) / ((d + 1 : ℕ) : ℝ) ^ 2 := by
        field_simp [hd1_pos.ne']
      rw [h3]
      exact div_nonpos_of_nonpos_of_nonneg hS_disk (sq_nonneg _)
    have hns_pos : 0 < Complex.normSq zbar := Complex.normSq_pos.mpr hzbar_ne
    have hu_im : u.im ≤ 0 := by
      rw [hu_eq, Complex.sub_im, Complex.inv_im]
      have h4 : y.im - -zbar.im / Complex.normSq zbar =
          (y.im * Complex.normSq zbar + zbar.im) / Complex.normSq zbar := by
        field_simp [hns_pos.ne']
        ring
      rw [h4]
      exact div_nonpos_of_nonpos_of_nonneg hzbar_disk hns_pos.le
    linarith

/-- Polarization recurrence in the last variable (`Fin.last d`). -/
private theorem polarize_succ (d : ℕ) (P : Polynomial ℂ) (w : Fin (d + 1) → ℂ) :
    let u := w (Fin.last d)
    let w' : Fin d → ℂ := fun i => w i.castSucc
    let Q := Polynomial.C ((d + 1 : ℕ) : ℂ) * P + (Polynomial.C u - Polynomial.X) * P.derivative
    polarize (d + 1) P w = (((d + 1 : ℕ) : ℂ)⁻¹) * polarize d Q w' := by
  classical
  intro u w' Q
  unfold polarize
  rw [← sum_filter_add_sum_filter_not (univ : Finset (Finset (Fin (d + 1))))
    (fun S => Fin.last d ∈ S)]
  let emb : Fin d ↪ Fin (d + 1) := ⟨Fin.castSucc, Fin.castSucc_injective d⟩
  have hlast_notMem : ∀ S' : Finset (Fin d), Fin.last d ∉ S'.map emb := by
    intro S' h
    obtain ⟨i, _, hi⟩ := mem_map.mp h
    exact Fin.castSucc_ne_last i hi
  have h1 : ∑ S ∈ univ.filter (fun S : Finset (Fin (d + 1)) => Fin.last d ∈ S),
      (P.coeff S.card / ((d + 1).choose S.card : ℂ)) * ∏ i ∈ S, w i =
      ∑ S' : Finset (Fin d),
        (P.coeff (S'.card + 1) / ((d + 1).choose (S'.card + 1) : ℂ)) * (u * ∏ i ∈ S', w' i) := by
    symm
    refine sum_bij (fun S' _ => insert (Fin.last d) (S'.map emb)) ?_ ?_ ?_ ?_
    · intro S' _
      exact mem_filter.mpr ⟨mem_univ _, mem_insert_self _ _⟩
    · intro S₁ _ S₂ _ h
      have h1' : (insert (Fin.last d) (S₁.map emb)).erase (Fin.last d) =
          (insert (Fin.last d) (S₂.map emb)).erase (Fin.last d) :=
        congrArg (fun T : Finset (Fin (d + 1)) => T.erase (Fin.last d)) h
      rw [erase_insert (hlast_notMem S₁), erase_insert (hlast_notMem S₂)] at h1'
      exact map_injective emb h1'
    · intro S hS
      have hmem : Fin.last d ∈ S := (mem_filter.mp hS).2
      refine ⟨(S.erase (Fin.last d)).preimage emb (emb.injective.injOn), mem_univ _, ?_⟩
      ext x
      simp only [mem_insert, mem_map, mem_preimage, mem_erase]
      refine Fin.lastCases ?_ (fun i => ?_) x
      · simp [hmem]
      · simp [emb, Fin.castSucc_ne_last]
    · intro S' _
      rw [card_insert_of_notMem (hlast_notMem S'), Finset.card_map,
        prod_insert (hlast_notMem S'), Finset.prod_map]
      rfl
  have h2 : ∑ S ∈ univ.filter (fun S : Finset (Fin (d + 1)) => Fin.last d ∉ S),
      (P.coeff S.card / ((d + 1).choose S.card : ℂ)) * ∏ i ∈ S, w i =
      ∑ S' : Finset (Fin d),
        (P.coeff S'.card / ((d + 1).choose S'.card : ℂ)) * ∏ i ∈ S', w' i := by
    symm
    refine sum_bij (fun S' _ => S'.map emb) ?_ ?_ ?_ ?_
    · intro S' _
      exact mem_filter.mpr ⟨mem_univ _, hlast_notMem S'⟩
    · intro S₁ _ S₂ _ h
      exact map_injective emb h
    · intro S hS
      have hnot : Fin.last d ∉ S := (mem_filter.mp hS).2
      refine ⟨S.preimage emb (emb.injective.injOn), mem_univ _, ?_⟩
      ext x
      simp only [mem_map, mem_preimage]
      refine Fin.lastCases ?_ (fun i => ?_) x
      · simp [emb, hnot, Fin.castSucc_ne_last]
      · simp [emb]
    · intro S' _
      rw [Finset.card_map, Finset.prod_map]
      rfl
  rw [h1, h2, ← sum_add_distrib, mul_sum]
  refine sum_congr rfl fun S' _ => ?_
  have hk_le : S'.card ≤ d := by simpa [Fintype.card_fin] using card_le_univ S'
  have hQ_c : Q.coeff S'.card =
      ((d + 1 - S'.card : ℕ) : ℂ) * P.coeff S'.card +
        u * ((S'.card + 1 : ℕ) : ℂ) * P.coeff (S'.card + 1) := by
    dsimp only [Q]
    rw [Polynomial.coeff_add, Polynomial.coeff_C_mul, sub_mul, Polynomial.coeff_sub,
      Polynomial.coeff_C_mul]
    cases hcard : S'.card with
    | zero =>
      simp [Polynomial.coeff_derivative]
    | succ k =>
      have hk1 : k + 1 ≤ d + 1 := by omega
      rw [Polynomial.coeff_X_mul, Nat.cast_sub hk1]
      simp only [Polynomial.coeff_derivative, Nat.cast_add, Nat.cast_one]
      ring
  have hd1_ne : ((d + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero d)
  have hch0_ne : ((d.choose S'.card : ℕ) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos hk_le).ne'
  have hch1_ne : (((d + 1).choose S'.card : ℕ) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
  have hch2_ne : (((d + 1).choose (S'.card + 1) : ℕ) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
  have hid1 : ((d + 1 : ℕ) : ℂ) * (d.choose S'.card : ℂ) =
      ((d + 1 - S'.card : ℕ) : ℂ) * ((d + 1).choose S'.card : ℂ) := by
    have hnat : (d + 1) * d.choose S'.card = (d + 1 - S'.card) * (d + 1).choose S'.card := by
      have hsym2 : (d + 1).choose (d - S'.card + 1) = (d + 1).choose S'.card := by
        rw [← Nat.choose_symm (by omega : d - S'.card + 1 ≤ d + 1)]
        congr 1; omega
      have h3 := Nat.add_one_mul_choose_eq d (d - S'.card)
      rw [Nat.choose_symm hk_le] at h3
      have heq : (d + 1).choose (d - S'.card + 1) * (d - S'.card + 1) =
          (d + 1 - S'.card) * (d + 1).choose S'.card := by
        rw [hsym2, show d - S'.card + 1 = d + 1 - S'.card by omega, mul_comm]
      linarith
    exact_mod_cast hnat
  have hid2 : ((d + 1 : ℕ) : ℂ) * (d.choose S'.card : ℂ) =
      ((S'.card + 1 : ℕ) : ℂ) * ((d + 1).choose (S'.card + 1) : ℂ) := by
    have hnat : (d + 1) * d.choose S'.card = (S'.card + 1) * (d + 1).choose (S'.card + 1) := by
      have h := Nat.add_one_mul_choose_eq d S'.card
      linarith
    exact_mod_cast hnat
  rw [hQ_c]
  have hf1 : ((d + 1 : ℕ) : ℂ)⁻¹ * (((d + 1 - S'.card : ℕ) : ℂ) / (d.choose S'.card : ℂ)) =
      1 / ((d + 1).choose S'.card : ℂ) := by
    field_simp [hd1_ne, hch0_ne, hch1_ne]
    linear_combination -hid1
  have hf2 : ((d + 1 : ℕ) : ℂ)⁻¹ * (((S'.card + 1 : ℕ) : ℂ) / (d.choose S'.card : ℂ)) =
      1 / ((d + 1).choose (S'.card + 1) : ℂ) := by
    field_simp [hd1_ne, hch0_ne, hch2_ne]
    linear_combination -hid2
  calc (P.coeff (S'.card + 1) / ↑((d + 1).choose (S'.card + 1))) * (u * ∏ i ∈ S', w' i) +
        (P.coeff S'.card / ↑((d + 1).choose S'.card)) * ∏ i ∈ S', w' i
      = (P.coeff (S'.card + 1) * u * (1 / ↑((d + 1).choose (S'.card + 1))) +
          P.coeff S'.card * (1 / ↑((d + 1).choose S'.card))) * ∏ i ∈ S', w' i := by ring
    _ = (P.coeff (S'.card + 1) * u *
          (((d + 1 : ℕ) : ℂ)⁻¹ * (((S'.card + 1 : ℕ) : ℂ) / (d.choose S'.card : ℂ))) +
        P.coeff S'.card *
          (((d + 1 : ℕ) : ℂ)⁻¹ * (((d + 1 - S'.card : ℕ) : ℂ) / (d.choose S'.card : ℂ)))) *
        ∏ i ∈ S', w' i := by rw [← hf1, ← hf2]
    _ = ((d + 1 : ℕ) : ℂ)⁻¹ *
        ((((d + 1 - S'.card : ℕ) : ℂ) * P.coeff S'.card +
          u * ((S'.card + 1 : ℕ) : ℂ) * P.coeff (S'.card + 1)) / ↑(d.choose S'.card) *
        ∏ i ∈ S', w' i) := by ring

/-- **Grace–Walsh–Szegő coincidence theorem on `ℍ`**: if `P : Polynomial ℂ` has degree `≤ d` and
no root in the open upper half-plane `ℍ`, then `polarize d P w ≠ 0` whenever every `w i ∈ ℍ`. -/
theorem polarize_ne_zero_of_zeroFree_upper (d : ℕ) :
    ∀ (P : Polynomial ℂ), P.natDegree ≤ d →
      (∀ y : ℂ, 0 < y.im → P.eval y ≠ 0) →
      ∀ (w : Fin d → ℂ), (∀ i, 0 < (w i).im) → polarize d P w ≠ 0 := by
  induction d with
  | zero =>
    intro P hdeg hP w _
    have hPc : P = Polynomial.C (P.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero (by omega)
    have h0 : P.coeff 0 ≠ 0 := by
      have := hP Complex.I (by simp)
      rwa [hPc, Polynomial.eval_C] at this
    unfold polarize
    have huniv : (univ : Finset (Finset (Fin 0))) = {∅} := by
      ext S; simp only [mem_univ, mem_singleton, true_iff]; exact Finset.eq_empty_of_isEmpty S
    rw [huniv, sum_singleton]
    simpa using h0
  | succ d ih =>
    intro P hdeg hP w hw
    rw [polarize_succ]
    refine mul_ne_zero (inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero d))) ?_
    obtain ⟨hQdeg, hQzf⟩ := polarDeriv_zeroFree_upper hdeg hP (hw (Fin.last d))
    exact ih _ hQdeg hQzf (fun i => w i.castSucc) (fun i => hw i.castSucc)

end MetricTSP
