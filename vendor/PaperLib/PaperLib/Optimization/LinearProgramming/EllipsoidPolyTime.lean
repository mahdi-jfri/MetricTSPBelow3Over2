module

public import PaperLib.Optimization.LinearProgramming.RationalEllipsoidRun

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Iteration
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Polynomial-Time Certificates for the Finite-Precision Rational Ellipsoid Method

This module proves unconditional `ComputableInPolyTime` certificates for every operation of the
finite-precision rational ellipsoid runner in
`PaperLib.Optimization.LinearProgramming.RationalEllipsoid` and
`PaperLib.Optimization.LinearProgramming.RationalEllipsoidRun`:

* List-level rational arithmetic (`qSum`, `qDot`, `qMulVec`, `qRound`, `qCeilSqrt`,
  `qNormalizeCut`, `qSymRoundAddDiag`, `rationalCutUpdate`).
* Parameter and initial-state builders (`mkParams`, `initState`, `withinBound`).
* Main bounded-iteration theorem `computableInPolyTime_run` via `ComputableInPolyTime.iterateWith`.

## Main results

* `PaperLib.Optimization.RationalEllipsoid.computableInPolyTime_qSum`,
  `PaperLib.Optimization.RationalEllipsoid.computableInPolyTime_qDot`,
  `PaperLib.Optimization.RationalEllipsoid.computableInPolyTime_qMulVec`,
  `PaperLib.Optimization.RationalEllipsoid.computableInPolyTime_qRound`,
  `PaperLib.Optimization.RationalEllipsoid.computableInPolyTime_qCeilSqrt`,
  `PaperLib.Optimization.RationalEllipsoid.computableInPolyTime_qNormalizeCut`,
  `PaperLib.Optimization.RationalEllipsoid.computableInPolyTime_qSymRoundAddDiag`,
  `PaperLib.Optimization.RationalEllipsoid.computableInPolyTime_rationalCutUpdate`:
  polynomial-time certificates for the finite-precision central-cut step.
* `PaperLib.Optimization.RationalEllipsoid.computableInPolyTime_mkParams`,
  `PaperLib.Optimization.RationalEllipsoid.computableInPolyTime_initState`,
  `PaperLib.Optimization.RationalEllipsoid.computableInPolyTime_withinBound`,
  `PaperLib.Optimization.RationalEllipsoid.computableInPolyTime_run`: polynomial-time certificates
  for the bounded rational ellipsoid runner.

## References

* M. Grötschel, L. Lovász, and A. Schrijver, *Geometric Algorithms and Combinatorial
  Optimization*, Springer, 1988, Section 3.2.
-/

public section

namespace PaperLib

namespace Optimization

namespace RationalEllipsoid

open Turing.MultiTapeTM ComputableInPolyTime

private theorem rat_add_den_le (a b : ℚ) : (a + b).den ≤ a.den * b.den := by
  have hdvd : (a + b).den ∣ a.den * b.den :=
    Int.natCast_dvd_natCast.mp (by simpa [Rat.add_def', Rat.mkRat_eq_divInt] using Rat.den_dvd _ _)
  exact Nat.le_of_dvd (Nat.mul_pos a.den_pos b.den_pos) hdvd

private theorem rat_abs_eq_div (q : ℚ) : |q| = (q.num.natAbs : ℚ) / (q.den : ℚ) := by
  nth_rw 1 [← Rat.num_div_den q]
  rw [abs_div, Nat.abs_cast, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]

private theorem length_encRat_foldl_add_le (l : List ℚ) :
    (encRat (l.foldl (· + ·) 0)).length ≤ 7 * (encList encRat l).length + 6 := by
  have hbounds : ∀ (xs : List ℚ),
      (xs.foldl (· + ·) 0).den ≤ 2 ^ (encList encRat xs).length ∧
      (xs.foldl (· + ·) 0).num.natAbs ≤
        (xs.foldl (· + ·) 0).den * (xs.map fun q => q.num.natAbs).sum := by
    intro xs
    have hsum_eq :
        ∀ (ys : List ℚ) (acc : ℚ), ys.foldl (· + ·) acc = acc + ys.foldl (· + ·) 0 := by
      intro ys
      induction ys with
      | nil => intro acc; simp
      | cons y ys ih =>
          intro acc
          simp only [List.foldl_cons, zero_add]
          rw [ih (acc + y), ih y, add_assoc]
    induction xs with
    | nil => simp
    | cons x xs ih =>
        obtain ⟨hden_xs, hnum_xs⟩ := ih
        have hstep : (x :: xs).foldl (· + ·) 0 = x + xs.foldl (· + ·) 0 := by
          rw [List.foldl_cons, zero_add, hsum_eq]
        rw [hstep]
        set S := xs.foldl (· + ·) 0
        constructor
        · have h1 := rat_add_den_le x S
          have h2 : x.den < 2 ^ (encRat x).length := den_lt_two_pow_length_encRat x
          have h3 : x.den * S.den ≤ 2 ^ (encRat x).length * 2 ^ (encList encRat xs).length :=
            Nat.mul_le_mul h2.le hden_xs
          have h4 : (encRat x).length + (encList encRat xs).length ≤
              (encList encRat (x :: xs)).length := by
            simp only [encList_cons, List.length_append, length_frame]; omega
          calc (x + S).den ≤ x.den * S.den := h1
            _ ≤ 2 ^ ((encRat x).length + (encList encRat xs).length) := by rw [pow_add]; exact h3
            _ ≤ 2 ^ (encList encRat (x :: xs)).length := Nat.pow_le_pow_right (by omega) h4
        · have hrat_le : (|(x + S : ℚ)| : ℚ) ≤ |x| + |S| := abs_add_le x S
          have hx_le : |x| ≤ (x.num.natAbs : ℚ) := by
            rw [rat_abs_eq_div]
            exact div_le_self (Nat.cast_nonneg _) (by exact_mod_cast x.den_pos)
          have hS_le : |S| ≤ (((xs.map fun q => q.num.natAbs).sum : ℕ) : ℚ) := by
            rw [rat_abs_eq_div, div_le_iff₀ (by exact_mod_cast S.den_pos)]
            have hmul : (S.num.natAbs : ℚ) ≤
                ((S.den * (xs.map fun q => q.num.natAbs).sum : ℕ) : ℚ) := by
              exact_mod_cast hnum_xs
            rw [Nat.cast_mul] at hmul
            linarith
          have htot :
              |(x + S : ℚ)| ≤ ((x.num.natAbs + (xs.map fun q => q.num.natAbs).sum : ℕ) : ℚ) := by
            rw [Nat.cast_add]; linarith
          rw [rat_abs_eq_div, div_le_iff₀ (by exact_mod_cast (x + S).den_pos)] at htot
          have : ((x + S).num.natAbs : ℚ) ≤
              ((x + S).den * (x.num.natAbs + (xs.map fun q => q.num.natAbs).sum) : ℕ) := by
            rw [Nat.cast_mul, mul_comm]; exact htot
          exact_mod_cast this
  obtain ⟨hden, hnum⟩ := hbounds l
  set L := (encList encRat l).length
  have hsum_num : (l.map fun q => q.num.natAbs).sum ≤ 2 ^ (2 * L) := by
    have heach : ∀ q ∈ l, q.num.natAbs ≤ 2 ^ L := fun q hq => by
      have h1 := natAbs_num_lt_two_pow_length_encRat q
      have h2 := SizedListEncoding.length_elem_le (encA := encRat) (encL := encList encRat) l q hq
      exact h1.le.trans (Nat.pow_le_pow_right (by omega) h2)
    have hlen : l.length ≤ L :=
      SizedListEncoding.length_le (encA := encRat) (encL := encList encRat) l
    calc (l.map fun q => q.num.natAbs).sum
        ≤ l.length * 2 ^ L := by
          simpa [smul_eq_mul] using List.sum_le_length_nsmul (l.map fun q => q.num.natAbs) (2 ^ L)
            (fun n hn => by obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hn; exact heach q hq)
      _ ≤ 2 ^ L * 2 ^ L := Nat.mul_le_mul_right _ (hlen.trans (Nat.lt_two_pow_self.le))
      _ = 2 ^ (2 * L) := by rw [← pow_add, two_mul]
  have hnum_pow : (l.foldl (· + ·) 0).num.natAbs ≤ 2 ^ (3 * L) := by
    calc (l.foldl (· + ·) 0).num.natAbs
        ≤ (l.foldl (· + ·) 0).den * (l.map fun q => q.num.natAbs).sum := hnum
      _ ≤ 2 ^ L * 2 ^ (2 * L) := Nat.mul_le_mul hden hsum_num
      _ = 2 ^ (3 * L) := by rw [← pow_add]; congr 1; omega
  have hsz_den : (l.foldl (· + ·) 0).den.size ≤ L + 1 :=
    Nat.size_le.mpr (hden.trans_lt (Nat.pow_lt_pow_right (by omega) (by omega)))
  have hsz_num : (l.foldl (· + ·) 0).num.natAbs.size ≤ 3 * L + 1 :=
    Nat.size_le.mpr (hnum_pow.trans_lt (Nat.pow_lt_pow_right (by omega) (by omega)))
  rw [length_encRat]
  omega

/-- Summation of a list of rationals is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_qSum : ComputableInPolyTime qSum (encList encRat) encRat := by
  refine foldl' (encA := encRat) (encB := encRat) (encL := encList encRat)
    id' (const 0) rat_add (B := fun l => 7 * (encList encRat l).length + 6)
    (by
      have h : Cslib.PolynomiallyBounded (fun n => 7 * n + 6) := by fun_prop
      exact PolyBounded.of_polynomiallyBounded (fun l => (encList encRat l).length) h)
    fun l i _ => ?_
  exact (length_encRat_foldl_add_le (l.take i)).trans
    (by
      have hsub := length_encList_sublist encRat (List.take_sublist i l)
      omega)

@[fun_prop]
theorem computableInPolyTime_qSum' {α : Type} {encIn : α ↪ List Bool} {f : α → List ℚ}
    (hf : ComputableInPolyTime f encIn (encList encRat)) :
    ComputableInPolyTime (fun x => qSum (f x)) encIn encRat :=
  computableInPolyTime_qSum.comp hf

/-- Dot product of list-encoded rational vectors of unary length `d` is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_qDot {α : Type} {encIn : α ↪ List Bool}
    {d : α → ℕ} {u v : α → List ℚ}
    (hd : ComputableInPolyTime d encIn encUnary)
    (hu : ComputableInPolyTime u encIn (encList encRat))
    (hv : ComputableInPolyTime v encIn (encList encRat)) :
    ComputableInPolyTime (fun x => qDot (d x) (u x) (v x)) encIn encRat := by
  have hmap : ComputableInPolyTime
      (fun x => (List.range (d x)).map fun i => (u x).getD i 0 * (v x).getD i 0)
      encIn (encList encRat) := by
    refine mapWithInput (encA := encUnary) (encB := encRat)
      (f := fun x i => (u x).getD i 0 * (v x).getD i 0) (range.comp hd) ?_
    fun_prop
  exact computableInPolyTime_qSum' hmap

/-- Matrix-vector product `qMulVec` is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_qMulVec {α : Type} {encIn : α ↪ List Bool}
    {d : α → ℕ} {A : α → List (List ℚ)} {v : α → List ℚ}
    (hd : ComputableInPolyTime d encIn encUnary)
    (hA : ComputableInPolyTime A encIn (encList (encList encRat)))
    (hv : ComputableInPolyTime v encIn (encList encRat)) :
    ComputableInPolyTime (fun x => qMulVec (d x) (A x) (v x)) encIn (encList encRat) := by
  refine mapWithInput (encA := encUnary) (encB := encRat)
    (f := fun x i => qDot (d x) ((A x).getD i []) (v x)) (range.comp hd) ?_
  exact computableInPolyTime_qDot (hd.comp (fst _ _))
    (listGetDWithInput (hA.comp (fst _ _)) (snd _ _) [])
    (hv.comp (fst _ _))

/-- Dyadic rounding `qRound` (unary precision `p`) is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_qRound {α : Type} {encIn : α ↪ List Bool}
    {p : α → ℕ} {q : α → ℚ}
    (hp : ComputableInPolyTime p encIn encUnary)
    (hq : ComputableInPolyTime q encIn encRat) :
    ComputableInPolyTime (fun x => qRound (p x) (q x)) encIn encRat := by
  have h2p : ComputableInPolyTime (fun x => (2 ^ (p x) : ℕ)) encIn encNat :=
    binary_two_pow.comp hp
  have h2pq : ComputableInPolyTime (fun x => ((2 ^ (p x) : ℕ) : ℚ)) encIn encRat :=
    rat_natCast.comp h2p
  simp only [qRound_eq_div]
  fun_prop

/-- Rational ceiling square root `qCeilSqrt` (unary precision `s`) is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_qCeilSqrt {α : Type} {encIn : α ↪ List Bool}
    {s : α → ℕ} {τ : α → ℚ}
    (hs : ComputableInPolyTime s encIn encUnary)
    (hτ : ComputableInPolyTime τ encIn encRat) :
    ComputableInPolyTime (fun x => qCeilSqrt (s x) (τ x)) encIn encRat := by
  have h2s : ComputableInPolyTime (fun x => 2 * s x) encIn encUnary :=
    unary_mul' (const 2) hs
  have hP : ComputableInPolyTime (fun x => (2 ^ (2 * s x) : ℕ)) encIn encNat :=
    binary_two_pow.comp h2s
  have hPq : ComputableInPolyTime (fun x => ((2 ^ (2 * s x) : ℕ) : ℚ)) encIn encRat :=
    rat_natCast.comp hP
  have hm : ComputableInPolyTime
      (fun x => Int.toNat (Rat.floor (τ x * ((2 ^ (2 * s x) : ℕ) : ℚ))) + 1)
      encIn encNat :=
    binary_add' (intBin_toNat.comp (rat_floor' (rat_mul' hτ hPq))) (const 1)
  have hk : ComputableInPolyTime
      (fun x =>
        let m := Int.toNat (Rat.floor (τ x * ((2 ^ (2 * s x) : ℕ) : ℚ))) + 1
        if m = 0 then 0 else (m - 1).sqrt + 1) encIn encNat :=
    binary_ceilSqrt' hm
  have h2s_bin : ComputableInPolyTime (fun x => ((2 ^ (s x) : ℕ) : ℚ)) encIn encRat :=
    rat_natCast.comp (binary_two_pow.comp hs)
  exact rat_div' (rat_natCast.comp hk) h2s_bin

/-- Cut normalization `qNormalizeCut` is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_qNormalizeCut {α : Type} {encIn : α ↪ List Bool}
    {d : α → ℕ} {a : α → List ℚ}
    (hd : ComputableInPolyTime d encIn encUnary)
    (ha : ComputableInPolyTime a encIn (encList encRat)) :
    ComputableInPolyTime (fun x => qNormalizeCut (d x) (a x)) encIn (encList encRat) := by
  let stepMax : List ℚ → ℚ → ℕ → ℚ := fun al acc i =>
    let v := al.getD i 0
    let av := if v < 0 then -v else v
    if acc < av then av else acc
  have hm_poly : ComputableInPolyTime
      (fun x => (List.range (d x)).foldl (stepMax (a x)) 0) encIn encRat := by
    refine foldlWith (encA := encUnary) (encB := encRat) (encL := encList encUnary)
      (encP := encList encRat) ha (range.comp hd) (const 0) ?_
      (B := fun x => (encList encRat (a x)).length + 4)
      (by
        obtain ⟨c, k, hck⟩ := ha.polyBounded_length.exists_le
        refine PolyBounded.of_forall_le (c + 4) k fun x => ?_
        have h1 := hck x
        have h2 : (1 : ℕ) ≤ ((encIn x).length + 1) ^ k := Nat.one_le_pow _ _ (Nat.succ_pos _)
        nlinarith)
      (fun x i _ => ?_)
    · dsimp [stepMax]
      have hget : ComputableInPolyTime (fun p : (List ℚ × ℚ) × ℕ => p.1.1.getD p.2 0)
          (encPair (encPair (encList encRat) encRat) encUnary) encRat :=
        listGetDWithInput ((fst _ _).fst') (snd _ _) 0
      have hav : ComputableInPolyTime
          (fun p : (List ℚ × ℚ) × ℕ =>
            let v := p.1.1.getD p.2 0; if v < 0 then -v else v)
          (encPair (encPair (encList encRat) encRat) encUnary) encRat := by
        have hlt := rat_lt' hget (const 0)
        exact hlt.ite' (rat_neg' hget) hget
      have hcmp := rat_lt' ((fst _ _).snd') hav
      exact hcmp.ite' hav ((fst _ _).snd')
    · have hinv : ∀ (l : List ℕ),
          let r := l.foldl (stepMax (a x)) 0
          r = 0 ∨ ∃ q ∈ a x, r = q ∨ r = -q := by
        intro l
        induction l using List.reverseRecOn with
        | nil => left; rfl
        | append_singleton l j ih =>
            rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
            set prev := l.foldl (stepMax (a x)) 0
            set v := (a x).getD j 0
            have hstepM : stepMax (a x) prev j =
                if prev < (if v < 0 then -v else v) then (if v < 0 then -v else v) else prev := rfl
            rw [hstepM]
            by_cases hcmp : prev < (if v < 0 then -v else v)
            · simp only [hcmp, ↓reduceIte]
              by_cases hv : v < 0
              · simp only [hv, ↓reduceIte]
                by_cases hj : j < (a x).length
                · right
                  exact ⟨v, by
                    dsimp only [v]
                    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
                    exact List.getElem_mem hj, Or.inr rfl⟩
                · left
                  dsimp only [v]
                  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (not_lt.mp hj),
                    Option.getD_none, neg_zero]
              · simp only [hv, ↓reduceIte]
                by_cases hj : j < (a x).length
                · right
                  exact ⟨v, by
                    dsimp only [v]
                    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
                    exact List.getElem_mem hj, Or.inl rfl⟩
                · left
                  dsimp only [v]
                  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (not_lt.mp hj),
                    Option.getD_none]
            · simp only [hcmp, ↓reduceIte]
              exact ih
      rcases hinv ((List.range (d x)).take i) with h0 | ⟨q, hq, hq_eq | hq_eq⟩
      · rw [h0, length_encRat]; norm_num
      · rw [hq_eq]
        exact (SizedListEncoding.length_elem_le (encA := encRat) (encL := encList encRat)
          (a x) q hq).trans (by omega)
      · rw [hq_eq, length_encRat_neg]
        exact (SizedListEncoding.length_elem_le (encA := encRat) (encL := encList encRat)
          (a x) q hq).trans (by omega)
  have hcond := rat_eq' hm_poly (const 0)
  have hzero : ComputableInPolyTime (fun x => List.replicate (d x) (0 : ℚ)) encIn (encList encRat)
    :=
    replicate hd (const 0)
  have hdiv : ComputableInPolyTime
      (fun x => (List.range (d x)).map fun i =>
        (a x).getD i 0 / (List.range (d x)).foldl (stepMax (a x)) 0)
      encIn (encList encRat) := by
    refine mapWithInput (encA := encUnary) (encB := encRat) (range.comp hd) ?_
    have hget := listGetDWithInput (ha.comp (fst _ _)) (snd _ _) 0
    exact rat_div' hget (hm_poly.comp (fst _ _))
  exact (hcond.ite' hzero hdiv).of_enc_eq fun x =>
    congrArg (encList encRat) (by simp only [stepMax, decide_eq_true_eq]; rfl)

private lemma computableInPolyTime_matEntry {α : Type} {encIn : α ↪ List Bool}
    {d : α → ℕ} {f : α → ℕ → ℕ → ℚ}
    (hd : ComputableInPolyTime d encIn encUnary)
    (hf :
      let encXIJ := encPair (encPair encIn encUnary) encUnary
      ComputableInPolyTime (fun q : (α × ℕ) × ℕ => q.1.1) encXIJ encIn →
      ComputableInPolyTime (fun q : (α × ℕ) × ℕ => q.1.2) encXIJ encUnary →
      ComputableInPolyTime (fun q : (α × ℕ) × ℕ => q.2) encXIJ encUnary →
      ComputableInPolyTime (fun q : (α × ℕ) × ℕ => f q.1.1 q.1.2 q.2) encXIJ encRat) :
    ComputableInPolyTime (fun x => (List.range (d x)).map fun i =>
      (List.range (d x)).map fun j => f x i j) encIn (encList (encList encRat)) :=
  mapWithInput (encA := encUnary) (encB := encList encRat) (range.comp hd)
    (mapWithInput (encA := encUnary) (encB := encRat) (range.comp (hd.comp (fst _ _)))
      (hf ((fst (encPair encIn encUnary) encUnary).fst')
        ((fst (encPair encIn encUnary) encUnary).snd')
        (snd (encPair encIn encUnary) encUnary)))

/-- Symmetric dyadic rounding + diagonal shift `qSymRoundAddDiag` is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_qSymRoundAddDiag {α : Type} {encIn : α ↪ List Bool}
    {d p : α → ℕ} {M : α → List (List ℚ)}
    (hd : ComputableInPolyTime d encIn encUnary)
    (hp : ComputableInPolyTime p encIn encUnary)
    (hM : ComputableInPolyTime M encIn (encList (encList encRat))) :
    ComputableInPolyTime (fun x => qSymRoundAddDiag (d x) (p x) (M x))
      encIn (encList (encList encRat)) := by
  have hpad : ComputableInPolyTime (fun x => ((d x : ℚ) / ((2 ^ (p x) : ℕ) : ℚ))) encIn encRat :=
    rat_div' (rat_natCast.comp (unary_to_binary.comp hd))
      (rat_natCast.comp (binary_two_pow.comp hp))
  refine computableInPolyTime_matEntry hd fun hX hI hJ => ?_
  have hle := unary_le' hI hJ
  have heq : ComputableInPolyTime (fun q : (α × ℕ) × ℕ => decide (q.1.2 = q.2)) _ encBool :=
    (unary_beq hI hJ).of_enc_eq fun _ => congrArg encBool (Bool.eq_iff_iff.2 (by simp))
  have hraw1 := listGetDWithInput (listGetDWithInput (hM.comp hX) hI []) hJ 0
  have hraw2 := listGetDWithInput (listGetDWithInput (hM.comp hX) hJ []) hI 0
  have hraw : ComputableInPolyTime
      (fun q : (α × ℕ) × ℕ =>
        if q.1.2 ≤ q.2 then ((M q.1.1).getD q.1.2 []).getD q.2 0
        else ((M q.1.1).getD q.2 []).getD q.1.2 0)
      (encPair (encPair encIn encUnary) encUnary) encRat :=
    (hle.ite' hraw1 hraw2).of_enc_eq fun _ => by simp
  have hrnd := computableInPolyTime_qRound (hp.comp hX) hraw
  exact (heq.ite' (rat_add' hrnd (hpad.comp hX)) hrnd).of_enc_eq fun _ => by simp

/-- `rationalCutUpdate` is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_rationalCutUpdate {α : Type} {encIn : α ↪ List Bool}
    {d p s : α → ℕ} {A : α → List (List ℚ)} {c a : α → List ℚ}
    (hd : ComputableInPolyTime d encIn encUnary)
    (hp : ComputableInPolyTime p encIn encUnary)
    (hs : ComputableInPolyTime s encIn encUnary)
    (hA : ComputableInPolyTime A encIn (encList (encList encRat)))
    (hc : ComputableInPolyTime c encIn (encList encRat))
    (ha : ComputableInPolyTime a encIn (encList encRat)) :
    ComputableInPolyTime (fun x => rationalCutUpdate (d x) (p x) (s x) (A x) (c x) (a x))
      encIn (encPair (encList (encList encRat)) (encList encRat)) := by
  have ha' := computableInPolyTime_qNormalizeCut hd ha
  have hAa := computableInPolyTime_qMulVec hd hA ha'
  have hτ := computableInPolyTime_qDot hd ha' hAa
  have huq := computableInPolyTime_qCeilSqrt hs hτ
  have hbq : ComputableInPolyTime
      (fun x => (List.range (d x)).map fun i =>
        (qMulVec (d x) (A x) (qNormalizeCut (d x) (a x))).getD i 0 /
        qCeilSqrt (s x) (qDot (d x) (qNormalizeCut (d x) (a x))
          (qMulVec (d x) (A x) (qNormalizeCut (d x) (a x)))))
      encIn (encList encRat) := by
    refine mapWithInput (encA := encUnary) (encB := encRat) (range.comp hd) ?_
    exact rat_div' (listGetDWithInput (hAa.comp (fst _ _)) (snd _ _) 0)
      (huq.comp (fst _ _))
  have hcHat : ComputableInPolyTime
      (fun x => (List.range (d x)).map fun i => (c x).getD i 0 -
        ((List.range (d x)).map fun k =>
          (qMulVec (d x) (A x) (qNormalizeCut (d x) (a x))).getD k 0 /
          qCeilSqrt (s x) (qDot (d x) (qNormalizeCut (d x) (a x))
            (qMulVec (d x) (A x) (qNormalizeCut (d x) (a x))))).getD i 0 /
          ((d x + 1 : ℕ) : ℚ))
      encIn (encList encRat) := by
    refine mapWithInput (encA := encUnary) (encB := encRat) (range.comp hd) ?_
    have hci := listGetDWithInput (hc.comp (fst _ _)) (snd _ _) 0
    have hbqi := listGetDWithInput (hbq.comp (fst _ _)) (snd _ _) 0
    have hd1q : ComputableInPolyTime (fun q : α × ℕ => ((d q.1 + 1 : ℕ) : ℚ))
        (encPair encIn encUnary) encRat :=
      rat_natCast.comp (unary_to_binary.comp (unary_add' (hd.comp (fst _ _)) (const 1)))
    exact rat_sub' hci (rat_div' hbqi hd1q)
  have hcq : ComputableInPolyTime
      (fun x => ((List.range (d x)).map fun i => (c x).getD i 0 -
        ((List.range (d x)).map fun k =>
          (qMulVec (d x) (A x) (qNormalizeCut (d x) (a x))).getD k 0 /
          qCeilSqrt (s x) (qDot (d x) (qNormalizeCut (d x) (a x))
            (qMulVec (d x) (A x) (qNormalizeCut (d x) (a x))))).getD i 0 /
          ((d x + 1 : ℕ) : ℚ)).map (qRound (p x)))
      encIn (encList encRat) := by
    refine mapWithInput (encA := encRat) (encB := encRat) hcHat ?_
    exact computableInPolyTime_qRound (hp.comp (fst _ _)) (snd _ _)
  have hσ : ComputableInPolyTime
      (fun x => (1 : ℚ) + 1 / ((8 * d x * (d x + 1) : ℕ) : ℚ)) encIn encRat := by
    have hd_bin : ComputableInPolyTime (fun x => d x) encIn encNat := unary_to_binary.comp hd
    have h8d : ComputableInPolyTime (fun x => 8 * d x * (d x + 1)) encIn encNat := by fun_prop
    exact rat_add' (const 1) (rat_div' (const 1) (rat_natCast.comp h8d))
  have hAhat : ComputableInPolyTime
      (fun x =>
        if d x = 1 then
          (List.range (d x)).map fun i =>
            (List.range (d x)).map fun j => ((A x).getD i []).getD j 0 / 4
        else
          let c1 : ℚ := ((d x * d x : ℕ) : ℚ) / ((d x * d x - 1 : ℕ) : ℚ)
          let c2 : ℚ := (2 : ℚ) / ((d x + 1 : ℕ) : ℚ)
          (List.range (d x)).map fun i => (List.range (d x)).map fun j =>
            c1 * (((A x).getD i []).getD j 0 - c2 * (
              ((List.range (d x)).map fun k =>
                (qMulVec (d x) (A x) (qNormalizeCut (d x) (a x))).getD k 0 /
                qCeilSqrt (s x) (qDot (d x) (qNormalizeCut (d x) (a x))
                  (qMulVec (d x) (A x) (qNormalizeCut (d x) (a x))))).getD i 0 *
              ((List.range (d x)).map fun k =>
                (qMulVec (d x) (A x) (qNormalizeCut (d x) (a x))).getD k 0 /
                qCeilSqrt (s x) (qDot (d x) (qNormalizeCut (d x) (a x))
                  (qMulVec (d x) (A x) (qNormalizeCut (d x) (a x))))).getD j 0)))
      encIn (encList (encList encRat)) := by
    have hd_eq1 : ComputableInPolyTime (fun x => decide (d x = 1)) encIn encBool := by
      have h1 := unary_le' hd (const 1)
      have h2 := unary_le' (const 1) hd
      exact (bool_and' h1 h2).of_enc_eq fun _ =>
        congrArg encBool (Bool.eq_iff_iff.2 (by simp [le_antisymm_iff]))
    have hbr1 : ComputableInPolyTime
        (fun x => (List.range (d x)).map fun i =>
          (List.range (d x)).map fun j => ((A x).getD i []).getD j 0 / 4)
        encIn (encList (encList encRat)) := by
      refine computableInPolyTime_matEntry hd fun hX hI hJ => ?_
      exact rat_div' (listGetDWithInput (listGetDWithInput (hA.comp hX) hI []) hJ 0) (const 4)
    have hbr2 : ComputableInPolyTime
        (fun x =>
          let c1 : ℚ := ((d x * d x : ℕ) : ℚ) / ((d x * d x - 1 : ℕ) : ℚ)
          let c2 : ℚ := (2 : ℚ) / ((d x + 1 : ℕ) : ℚ)
          (List.range (d x)).map fun i => (List.range (d x)).map fun j =>
            c1 * (((A x).getD i []).getD j 0 - c2 * (
              ((List.range (d x)).map fun k =>
                (qMulVec (d x) (A x) (qNormalizeCut (d x) (a x))).getD k 0 /
                qCeilSqrt (s x) (qDot (d x) (qNormalizeCut (d x) (a x))
                  (qMulVec (d x) (A x) (qNormalizeCut (d x) (a x))))).getD i 0 *
              ((List.range (d x)).map fun k =>
                (qMulVec (d x) (A x) (qNormalizeCut (d x) (a x))).getD k 0 /
                qCeilSqrt (s x) (qDot (d x) (qNormalizeCut (d x) (a x))
                  (qMulVec (d x) (A x) (qNormalizeCut (d x) (a x))))).getD j 0)))
        encIn (encList (encList encRat)) := by
      have hc1 : ComputableInPolyTime
          (fun x => ((d x * d x : ℕ) : ℚ) / ((d x * d x - 1 : ℕ) : ℚ)) encIn encRat := by
        have hd_bin : ComputableInPolyTime (fun x => d x) encIn encNat := unary_to_binary.comp hd
        have hdd : ComputableInPolyTime (fun x => d x * d x) encIn encNat := by fun_prop
        have hdd1 : ComputableInPolyTime (fun x => d x * d x - 1) encIn encNat := by fun_prop
        exact rat_div' (rat_natCast.comp hdd) (rat_natCast.comp hdd1)
      have hc2 : ComputableInPolyTime (fun x => (2 : ℚ) / ((d x + 1 : ℕ) : ℚ)) encIn encRat := by
        have hd_bin : ComputableInPolyTime (fun x => d x) encIn encNat := unary_to_binary.comp hd
        have hd1 : ComputableInPolyTime (fun x => d x + 1) encIn encNat := by fun_prop
        exact rat_div' (const 2) (rat_natCast.comp hd1)
      refine computableInPolyTime_matEntry hd fun hX hI hJ => ?_
      have hAij := listGetDWithInput (listGetDWithInput (hA.comp hX) hI []) hJ 0
      have hbi := listGetDWithInput (hbq.comp hX) hI 0
      have hbj := listGetDWithInput (hbq.comp hX) hJ 0
      exact rat_mul' (hc1.comp hX) (rat_sub' hAij (rat_mul' (hc2.comp hX) (rat_mul' hbi hbj)))
    exact (hd_eq1.ite' hbr1 hbr2).of_enc_eq fun x => by simp
  have hAsig : ComputableInPolyTime
      (fun x => (List.range (d x)).map fun i => (List.range (d x)).map fun j =>
        ((1 : ℚ) + 1 / ((8 * d x * (d x + 1) : ℕ) : ℚ)) * ((
          if d x = 1 then
            (List.range (d x)).map fun i' =>
              (List.range (d x)).map fun j' => ((A x).getD i' []).getD j' 0 / 4
          else
            let c1 : ℚ := ((d x * d x : ℕ) : ℚ) / ((d x * d x - 1 : ℕ) : ℚ)
            let c2 : ℚ := (2 : ℚ) / ((d x + 1 : ℕ) : ℚ)
            (List.range (d x)).map fun i' => (List.range (d x)).map fun j' =>
              c1 * (((A x).getD i' []).getD j' 0 - c2 * (
                ((List.range (d x)).map fun k =>
                  (qMulVec (d x) (A x) (qNormalizeCut (d x) (a x))).getD k 0 /
                  qCeilSqrt (s x) (qDot (d x) (qNormalizeCut (d x) (a x))
                    (qMulVec (d x) (A x) (qNormalizeCut (d x) (a x))))).getD i' 0 *
                ((List.range (d x)).map fun k =>
                  (qMulVec (d x) (A x) (qNormalizeCut (d x) (a x))).getD k 0 /
                  qCeilSqrt (s x) (qDot (d x) (qNormalizeCut (d x) (a x))
                    (qMulVec (d x) (A x)
                      (qNormalizeCut (d x) (a x))))).getD j' 0))).getD i []).getD j 0)
      encIn (encList (encList encRat)) := by
    refine computableInPolyTime_matEntry hd fun hX hI hJ => ?_
    exact rat_mul' (hσ.comp hX) (listGetDWithInput (listGetDWithInput (hAhat.comp hX) hI []) hJ 0)
  exact (computableInPolyTime_qSymRoundAddDiag hd hp hAsig).prod hcq

/-- `withinBound` is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_withinBound {α : Type} {encIn : α ↪ List Bool}
    {d M : α → ℕ} {A : α → List (List ℚ)} {c : α → List ℚ}
    (hd : ComputableInPolyTime d encIn encUnary)
    (hM : ComputableInPolyTime M encIn encNat)
    (hA : ComputableInPolyTime A encIn (encList (encList encRat)))
    (hc : ComputableInPolyTime c encIn (encList encRat)) :
    ComputableInPolyTime (fun x => withinBound (d x) (M x) (A x) (c x)) encIn encBool := by
  simp only [withinBound_eq_formula]
  have hMq : ComputableInPolyTime (fun x => (M x : ℚ)) encIn encRat := rat_natCast.comp hM
  have hnMq : ComputableInPolyTime (fun x => -(M x : ℚ)) encIn encRat := rat_neg' hMq
  have hlenA : ComputableInPolyTime (fun x => decide ((A x).length = d x)) encIn encBool := by
    have hl := (length (encList encRat)).comp hA
    have h1 := unary_le' hl hd
    have h2 := unary_le' hd hl
    exact (bool_and' h1 h2).of_enc_eq fun _ =>
      congrArg encBool (Bool.eq_iff_iff.2 (by simp [le_antisymm_iff]))
  have hlenc : ComputableInPolyTime (fun x => decide ((c x).length = d x)) encIn encBool := by
    have hl := (length encRat).comp hc
    have h1 := unary_le' hl hd
    have h2 := unary_le' hd hl
    exact (bool_and' h1 h2).of_enc_eq fun _ =>
      congrArg encBool (Bool.eq_iff_iff.2 (by simp [le_antisymm_iff]))
  have hallA : ComputableInPolyTime
      (fun x => (A x).all fun row => decide (row.length = d x) &&
        row.all fun q => decide (-(M x : ℚ) ≤ q) && decide (q ≤ (M x : ℚ))) encIn encBool := by
    refine allWithInput (encA := encList encRat) hA ?_
    have hlenR : ComputableInPolyTime (fun p : α × List ℚ => decide (p.2.length = d p.1))
        (encPair encIn (encList encRat)) encBool := by
      have hl : ComputableInPolyTime (fun p : α × List ℚ => p.2.length)
          (encPair encIn (encList encRat)) encUnary :=
        (length (enc := encRat)).comp (snd encIn (encList encRat))
      have hd1 := hd.comp (fst encIn (encList encRat))
      exact (unary_beq hl hd1).of_enc_eq fun _ => congrArg encBool (Bool.eq_iff_iff.2 (by simp))
    have hallR : ComputableInPolyTime
        (fun p : α × List ℚ =>
          p.2.all fun q => decide (-(M p.1 : ℚ) ≤ q) && decide (q ≤ (M p.1 : ℚ)))
        (encPair encIn (encList encRat)) encBool := by
      refine allWithInput (encA := encRat) (snd _ _) ?_
      exact bool_and' (rat_le' (hnMq.comp ((fst _ _).fst')) (snd _ _))
        (rat_le' (snd _ _) (hMq.comp ((fst _ _).fst')))
    exact bool_and' hlenR hallR
  have hallc : ComputableInPolyTime
      (fun x => (c x).all fun q => decide (-(M x : ℚ) ≤ q) && decide (q ≤ (M x : ℚ)))
      encIn encBool := by
    refine allWithInput (encA := encRat) hc ?_
    exact bool_and' (rat_le' (hnMq.comp (fst _ _)) (snd _ _))
      (rat_le' (snd _ _) (hMq.comp (fst _ _)))
  exact bool_and' (bool_and' (bool_and' hlenA hlenc) hallA) hallc

private theorem length_encRat_of_round_le {p M : ℕ} {q : ℚ}
    (hden : q.den ∣ 2 ^ p) (habs : -(M : ℚ) ≤ q ∧ q ≤ (M : ℚ)) :
    (encRat q).length ≤ 3 * p + 2 * M.size + 10 := by
  have hden_le : q.den ≤ 2 ^ p := Nat.le_of_dvd (by positivity) hden
  have hnum_le : q.num.natAbs ≤ M * 2 ^ p := by
    have h1 : |q| ≤ (M : ℚ) := abs_le.mpr habs
    have h2 : (q.num.natAbs : ℚ) / (q.den : ℚ) ≤ (M : ℚ) := by
      rw [← rat_abs_eq_div]; exact h1
    have h3 : (q.num.natAbs : ℚ) ≤ (M : ℚ) * (q.den : ℚ) :=
      (div_le_iff₀ (by exact_mod_cast q.den_pos)).mp h2
    have h4 : q.num.natAbs ≤ M * q.den := by exact_mod_cast h3
    exact h4.trans (Nat.mul_le_mul_left M hden_le)
  have hsz1 : (M * 2 ^ p).size ≤ M.size + p + 1 := by
    have := Nat.size_mul_le M (2 ^ p)
    have h2 : (2 ^ p).size = p + 1 := Nat.size_pow
    omega
  have hsz2 : (2 ^ p).size = p + 1 := Nat.size_pow
  have h := length_encRat_le q hnum_le hden_le
  have := Nat.size_le_size hnum_le
  omega

/-- **Main polynomial-time certificate**: for any polynomial-time parameterized separation oracle
`sep`, running `run` with computed parameters `par` and initial state `init` is computable in
polynomial time. -/
theorem computableInPolyTime_run {γ π : Type} {encIn : γ ↪ List Bool} {encPar : π ↪ List Bool}
    {par : γ → Params} {extPar : γ → π} {init : γ → State}
    {sep : π → List ℚ → Option (List ℚ)}
    (hpar : ComputableInPolyTime par encIn encParams)
    (hext : ComputableInPolyTime extPar encIn encPar)
    (hinit : ComputableInPolyTime init encIn encState)
    (hsep : ComputableInPolyTime (fun p : π × List ℚ => sep p.1 p.2)
      (encPair encPar (encList encRat)) (encOption (encList encRat))) :
    ComputableInPolyTime (fun x => run (par x) (sep (extPar x)) (init x))
      encIn (encOption (encList encRat)) := by
  have hstep : ComputableInPolyTime
      (fun p : (Params × π) × State => boundedStep p.1.1 (sep p.1.2) p.2)
      (encPair (encPair encParams encPar) encState) encState := by
    have hP : ComputableInPolyTime (fun p : (Params × π) × State => p.1.1)
        (encPair (encPair encParams encPar) encState) encParams := ((fst _ _).fst')
    have hE : ComputableInPolyTime (fun p : (Params × π) × State => p.1.2)
        (encPair (encPair encParams encPar) encState) encPar := ((fst _ _).snd')
    have hS : ComputableInPolyTime (fun p : (Params × π) × State => p.2)
        (encPair (encPair encParams encPar) encState) encState := snd _ _
    have hfound := encState_found_polyTime hS
    have hshape := encState_shape_polyTime hS
    have hcenter := encState_center_polyTime hS
    have hdim := encParams_dim_polyTime hP
    have hprecP := encParams_precP_polyTime hP
    have hprecS := encParams_precS_polyTime hP
    have hM := encParams_entryBound_polyTime hP
    have hsep_eval : ComputableInPolyTime
        (fun p : (Params × π) × State => sep p.1.2 p.2.center)
        (encPair (encPair encParams encPar) encState) (encOption (encList encRat)) :=
      hsep.comp (hE.prod hcenter)
    let encQA := encPair (encPair (encPair encParams encPar) encState) (encList encRat)
    have hQA1 : ComputableInPolyTime (fun r : ((Params × π) × State) × List ℚ => r.1)
        encQA (encPair (encPair encParams encPar) encState) :=
      fst (encPair (encPair encParams encPar) encState) (encList encRat)
    have ha : ComputableInPolyTime (fun r : ((Params × π) × State) × List ℚ => r.2)
        encQA (encList encRat) :=
      snd (encPair (encPair encParams encPar) encState) (encList encRat)
    have hnext := computableInPolyTime_rationalCutUpdate
      (hdim.comp hQA1) (hprecP.comp hQA1) (hprecS.comp hQA1)
      (hshape.comp hQA1) (hcenter.comp hQA1) ha
    have hwb := computableInPolyTime_withinBound
      (hdim.comp hQA1) (hM.comp hQA1) hnext.fst' hnext.snd'
    let innerBody : ((Params × π) × State) → List ℚ → State := fun p a =>
      let next := rationalCutUpdate p.1.1.dim p.1.1.precP p.1.1.precS p.2.shape p.2.center a
      if withinBound p.1.1.dim p.1.1.entryBound next.1 next.2 then ⟨next.1, next.2, none⟩ else p.2
    have hinnerBody : ComputableInPolyTime (fun r => innerBody r.1 r.2) encQA encState :=
      hwb.ite' (encState_mk_polyTime hnext.fst' hnext.snd' (const none)) (hS.comp hQA1)
    let outerBody : ((Params × π) × State) → List ℚ → State := fun p _ => p.2
    have houterBody : ComputableInPolyTime (fun r => outerBody r.1 r.2) encQA encState :=
      hS.comp hQA1
    have hinner := optionElimWithInput (encB := encList encRat) (encC := encState) hsep_eval
      (encState_mk_polyTime hshape hcenter ((optionSome (encList encRat)).comp hcenter))
      hinnerBody
    exact (optionElimWithInput (encB := encList encRat) (encC := encState) hfound
      hinner houterBody).of_enc_eq fun p => by
        cases hf : p.2.found with
        | some z =>
            rw [boundedStep_of_found_some hf]
            rfl
        | none =>
            rw [boundedStep_of_found_none hf]
            cases hs : sep p.1.2 p.2.center <;> rfl
  let goodState : γ → State → Prop := fun x st =>
    ((st.shape = (init x).shape ∧ st.center = (init x).center) ∨
     (st.shape.length = (par x).dim ∧
      st.center.length = (par x).dim ∧
      (∀ row ∈ st.shape, row.length = (par x).dim ∧
        ∀ q ∈ row, q.den ∣ 2 ^ (par x).precP ∧ -((par x).entryBound : ℚ) ≤ q ∧
          q ≤ ((par x).entryBound : ℚ)) ∧
      (∀ q ∈ st.center, q.den ∣ 2 ^ (par x).precP ∧ -((par x).entryBound : ℚ) ≤ q ∧
        q ≤ ((par x).entryBound : ℚ)))) ∧
    (st.found = none ∨ st.found = some st.center ∨ st.found = (init x).found)
  have hgood_pres : ∀ x st, goodState x st →
      goodState x (boundedStep (par x) (sep (extPar x)) st) := by
    intro x st ⟨hgeom, hfd⟩
    cases hf : st.found with
    | some z => rw [boundedStep_of_found_some hf]; exact ⟨hgeom, hfd⟩
    | none =>
        rw [boundedStep_of_found_none hf]
        cases hs : sep (extPar x) st.center with
        | none => exact ⟨hgeom, Or.inr (Or.inl rfl)⟩
        | some a =>
            dsimp only
            split_ifs with hwb
            · refine ⟨Or.inr ?_, Or.inl rfl⟩
              rw [withinBound_eq_true_iff] at hwb
              obtain ⟨h1, h2, h3, h4⟩ := hwb
              refine ⟨h1, h2, fun row hrow => ⟨(h3 row hrow).1, fun q hq => ?_⟩, fun q hq => ?_⟩
              · refine ⟨?_, (h3 row hrow).2 q hq⟩
                obtain ⟨_, _, hden, _⟩ := rationalCutUpdate_fst_row_spec (par x).dim (par x).precP
                  (par x).precS st.shape st.center a hrow
                exact hden q hq
              · exact ⟨rationalCutUpdate_snd_den_dvd (par x).dim (par x).precP (par x).precS
                  st.shape st.center a hq, h4 q hq⟩
            · exact ⟨hgeom, hfd⟩
  have hgood_init : ∀ x, goodState x (init x) :=
    fun x => ⟨Or.inl ⟨rfl, rfl⟩, Or.inr (Or.inr rfl)⟩
  have hgood_iter : ∀ x i,
      goodState x ((boundedStep (par x) (sep (extPar x)))^[i] (init x)) := by
    intro x i
    induction i with
    | zero => exact hgood_init x
    | succ i ih => rw [Function.iterate_succ_apply']; exact hgood_pres x _ ih
  let stateBound (x : γ) : ℕ :=
    let b := 3 * (par x).precP + 2 * (par x).entryBound.size + 10
    let cB := (par x).dim * (2 * b + 1)
    let aB := (par x).dim * (2 * cB + 1)
    5 * (encState (init x)).length + 4 * aB + 8 * cB + 32
  have hstateBound_poly : PolyBounded (fun x => (encIn x).length) stateBound := by
    obtain ⟨c1, d1, h1⟩ := hinit.polyBounded_length.exists_le
    obtain ⟨c2, d2, h2⟩ := (encParams_dim_polyTime hpar).polyBounded_length.exists_le
    obtain ⟨c3, d3, h3⟩ := (encParams_precP_polyTime hpar).polyBounded_length.exists_le
    obtain ⟨c4, d4, h4⟩ := (encParams_entryBound_polyTime hpar).polyBounded_length.exists_le
    set D : ℕ := d1 + d2 + d2 + d3 + d4 + 1
    set B0 : ℕ := 3 * c3 + 2 * c4 + 10
    set CB0 : ℕ := c2 * (2 * B0 + 1)
    set AB0 : ℕ := c2 * (2 * CB0 + 1)
    set C : ℕ := 5 * c1 + 4 * AB0 + 8 * CB0 + 32
    refine PolyBounded.of_forall_le C D fun x => ?_
    set N : ℕ := (encIn x).length + 1
    have hN1 : 1 ≤ N := Nat.succ_pos _
    have hpow : ∀ k ≤ D, N ^ k ≤ N ^ D := fun k hk => Nat.pow_le_pow_right hN1 hk
    have hinit_le : (encState (init x)).length ≤ c1 * N ^ D :=
      (h1 x).trans (Nat.mul_le_mul_left _ (hpow d1 (by omega)))
    have hd : (par x).dim ≤ c2 * N ^ d2 := by simpa [encUnary_apply] using h2 x
    have hp : (par x).precP ≤ c3 * N ^ d3 := by simpa [encUnary_apply] using h3 x
    have hmsz : (par x).entryBound.size ≤ c4 * N ^ d4 := by
      simpa [encNat_apply, Nat.size_eq_bits_len] using h4 x
    have hmax34 : 3 * (par x).precP + 2 * (par x).entryBound.size + 10 ≤
        B0 * N ^ (d3 + d4) := by
      have hp' : (par x).precP ≤ c3 * N ^ (d3 + d4) :=
        hp.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hN1 (by omega)))
      have hm' : (par x).entryBound.size ≤ c4 * N ^ (d3 + d4) :=
        hmsz.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hN1 (by omega)))
      have h10 : 10 ≤ 10 * N ^ (d3 + d4) := Nat.le_mul_of_pos_right 10 (Nat.pow_pos hN1)
      dsimp only [B0]; nlinarith only [hp', hm', h10]
    have hcB_le :
        (par x).dim * (2 * (3 * (par x).precP + 2 * (par x).entryBound.size + 10) + 1) ≤
        CB0 * N ^ (d2 + d3 + d4) := by
      have h1 : 2 * (3 * (par x).precP + 2 * (par x).entryBound.size + 10) + 1 ≤
          (2 * B0 + 1) * N ^ (d3 + d4) := by
        have h1' : 1 ≤ N ^ (d3 + d4) := Nat.one_le_pow _ _ hN1
        nlinarith only [hmax34, h1']
      calc (par x).dim * (2 * (3 * (par x).precP + 2 * (par x).entryBound.size + 10) + 1)
          ≤ (c2 * N ^ d2) * ((2 * B0 + 1) * N ^ (d3 + d4)) := Nat.mul_le_mul hd h1
        _ = CB0 * N ^ (d2 + d3 + d4) := by
            dsimp only [CB0]; rw [pow_add, pow_add]; ring
    have haB_le :
        (par x).dim *
          (2 * ((par x).dim *
            (2 * (3 * (par x).precP + 2 * (par x).entryBound.size + 10) + 1)) + 1) ≤
        AB0 * N ^ (d2 + d2 + d3 + d4) := by
      have h1 : 2 * ((par x).dim *
          (2 * (3 * (par x).precP + 2 * (par x).entryBound.size + 10) + 1)) + 1 ≤
          (2 * CB0 + 1) * N ^ (d2 + d3 + d4) := by
        have h1' : 1 ≤ N ^ (d2 + d3 + d4) := Nat.one_le_pow _ _ hN1
        nlinarith only [hcB_le, h1']
      calc (par x).dim * (2 * ((par x).dim *
            (2 * (3 * (par x).precP + 2 * (par x).entryBound.size + 10) + 1)) + 1)
          ≤ (c2 * N ^ d2) * ((2 * CB0 + 1) * N ^ (d2 + d3 + d4)) := Nat.mul_le_mul hd h1
        _ = AB0 * N ^ (d2 + d2 + d3 + d4) := by
            dsimp only [AB0]; rw [pow_add, pow_add, pow_add, pow_add]; ring
    have hcB_D :
        (par x).dim * (2 * (3 * (par x).precP + 2 * (par x).entryBound.size + 10) + 1) ≤
        CB0 * N ^ D :=
      hcB_le.trans (Nat.mul_le_mul_left _ (hpow (d2 + d3 + d4) (by omega)))
    have haB_D :
        (par x).dim *
          (2 * ((par x).dim *
            (2 * (3 * (par x).precP + 2 * (par x).entryBound.size + 10) + 1)) + 1) ≤
        AB0 * N ^ D :=
      haB_le.trans (Nat.mul_le_mul_left _ (hpow (d2 + d2 + d3 + d4) (by omega)))
    have h32 : 32 ≤ 32 * N ^ D := Nat.le_mul_of_pos_right 32 (Nat.pow_pos hN1)
    change stateBound x ≤ C * N ^ D
    dsimp only [stateBound, C]
    nlinarith only [hinit_le, hcB_D, haB_D, h32]
  have hiter : ComputableInPolyTime
      (fun x => (boundedStep (par x) (sep (extPar x)))^[(par x).numSteps] (init x))
      encIn encState := by
    refine iterateWith (encPar := encPair encParams encPar)
      (par := fun x => (par x, extPar x)) (count := fun x => (par x).numSteps)
      (init := init) (step := fun q st => boundedStep q.1 (sep q.2) st)
      (hpar.prod hext) (encParams_numSteps_polyTime hpar) hinit hstep
      hstateBound_poly fun x i _ => ?_
    obtain ⟨hgeom, hfd⟩ := hgood_iter x i
    set st := (boundedStep (par x) (sep (extPar x)))^[i] (init x)
    set b := 3 * (par x).precP + 2 * (par x).entryBound.size + 10
    set cB := (par x).dim * (2 * b + 1)
    set aB := (par x).dim * (2 * cB + 1)
    have hshape_le : (encList (encList encRat) st.shape).length ≤
        (encState (init x)).length + aB := by
      rcases hgeom with ⟨hs_eq, _⟩ | ⟨h1, _, h3, _⟩
      · rw [hs_eq]; exact (encState_shape_length_le (init x)).trans (Nat.le_add_right _ _)
      · refine (length_encList_le (encList encRat) st.shape (b := cB) fun row hrow => ?_).trans ?_
        · refine (length_encList_le encRat row (b := b) fun q hq =>
            length_encRat_of_round_le (h3 row hrow |>.2 q hq).1
              (h3 row hrow |>.2 q hq).2).trans ?_
          rw [(h3 row hrow).1]
        · rw [h1]; exact Nat.le_add_left _ _
    have hcenter_le : (encList encRat st.center).length ≤ (encState (init x)).length + cB := by
      rcases hgeom with ⟨_, hc_eq⟩ | ⟨_, h2, _, h4⟩
      · rw [hc_eq]; exact (encState_center_length_le (init x)).trans (Nat.le_add_right _ _)
      · refine (length_encList_le encRat st.center (b := b) fun q hq =>
          length_encRat_of_round_le (h4 q hq).1 (h4 q hq).2).trans ?_
        rw [h2]; exact Nat.le_add_left _ _
    have hfound_le : (encOption (encList encRat) st.found).length ≤
        (encState (init x)).length + cB + 2 := by
      rcases hfd with h | h | h
      · rw [h, encOption_none]; simp
      · rw [h, encOption_some]; simp only [List.length_cons]; omega
      · rw [h]; exact (encState_found_length_le (init x)).trans (by omega)
    have hst_len : (encState st).length =
        2 * (encList (encList encRat) st.shape).length + 1 +
        (2 * (encList encRat st.center).length + 1 +
          (encOption (encList encRat) st.found).length) := by
      simp only [encState_apply, encStateFields, length_encPair]
    rw [hst_len]
    dsimp only [aB, cB, b] at hshape_le hcenter_le hfound_le
    dsimp only [stateBound]
    omega
  exact encState_found_polyTime hiter

/-- `mkParams` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_mkParams {α : Type} {encIn : α ↪ List Bool}
    {d : α → ℕ} {r R : α → ℚ} {c₀ : α → List ℚ}
    (hd : ComputableInPolyTime d encIn encUnary)
    (hr : ComputableInPolyTime r encIn encRat)
    (hR : ComputableInPolyTime R encIn encRat)
    (hc₀ : ComputableInPolyTime c₀ encIn (encList encRat)) :
    ComputableInPolyTime (fun x => mkParams (d x) (r x) (R x) (c₀ x)) encIn encParams := by
  have hd_bin : ComputableInPolyTime d encIn encNat := unary_to_binary.comp hd
  have hrInv : ComputableInPolyTime (fun x => Int.toNat (Rat.floor (r x)⁻¹) + 1) encIn encNat :=
    binary_add' (intBin_toNat.comp (rat_floor' (rat_inv' hr))) (const 1)
  have hRceil : ComputableInPolyTime (fun x => Int.toNat (Rat.floor (R x)) + 1) encIn encNat :=
    binary_add' (intBin_toNat.comp (rat_floor' hR)) (const 1)
  have hL : ComputableInPolyTime (fun x => (Int.toNat (Rat.floor (R x / r x)) + 1).size + 1)
      encIn encUnary :=
    unary_add' (binary_size.comp
      (binary_add' (intBin_toNat.comp (rat_floor' (rat_div' hR hr))) (const 1))) (const 1)
  have hc0Max : ComputableInPolyTime
      (fun x => (List.range (d x)).foldl
        (fun acc i =>
          let q := (c₀ x).getD i 0
          let b := Int.toNat (Rat.floor (if q < 0 then -q else q)) + 1
          if acc < b then b else acc) 0) encIn encNat := by
    let stepC : List ℚ → ℕ → ℕ → ℕ := fun cl acc i =>
      let q := cl.getD i 0
      let b := Int.toNat (Rat.floor (if q < 0 then -q else q)) + 1
      if acc < b then b else acc
    refine (foldlWith (encA := encUnary) (encB := encNat) (encL := encList encUnary)
      (encP := encList encRat) (step := stepC) hc₀ (range.comp hd) (const 0) ?_
      (B := fun x => (encList encRat (c₀ x)).length + 4)
      (by
        obtain ⟨c, k, hck⟩ := hc₀.polyBounded_length.exists_le
        refine PolyBounded.of_forall_le (c + 4) k fun x => ?_
        have h1 := hck x
        have h2 : (1 : ℕ) ≤ ((encIn x).length + 1) ^ k := Nat.one_le_pow _ _ (Nat.succ_pos _)
        nlinarith)
      (fun x i _ => ?_)).of_enc_eq fun _ => rfl
    · have hget : ComputableInPolyTime (fun p : (List ℚ × ℕ) × ℕ => p.1.1.getD p.2 0)
          (encPair (encPair (encList encRat) encNat) encUnary) encRat :=
        listGetDWithInput ((fst _ _).fst') (snd _ _) 0
      have habs := (rat_lt' hget (const 0)).ite' (rat_neg' hget) hget
      have hb : ComputableInPolyTime
          (fun p : (List ℚ × ℕ) × ℕ =>
            Int.toNat (Rat.floor
              (if p.1.1.getD p.2 0 < 0 then -(p.1.1.getD p.2 0) else p.1.1.getD p.2 0)) + 1)
          (encPair (encPair (encList encRat) encNat) encUnary) encNat :=
        binary_add' (intBin_toNat.comp (rat_floor' habs)) (const 1)
      exact ((binary_lt' ((fst _ _).snd') hb).ite' hb ((fst _ _).snd')).of_enc_eq fun _ => by
        simp [stepC]
    · have hinv : ∀ (l : List ℕ),
          let r := l.foldl (stepC (c₀ x)) 0
          r = 0 ∨ r = 1 ∨ ∃ q ∈ c₀ x, r ≤ q.num.natAbs + 1 := by
        intro l
        induction l using List.reverseRecOn with
        | nil => left; rfl
        | append_singleton l j ih =>
            rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
            set prev := l.foldl (stepC (c₀ x)) 0
            set q := (c₀ x).getD j 0
            set bm := Int.toNat (Rat.floor (if q < 0 then -q else q)) + 1
            have hstepC : stepC (c₀ x) prev j = if prev < bm then bm else prev := rfl
            rw [hstepC]
            by_cases hlt : prev < bm
            · simp only [hlt, ↓reduceIte]
              by_cases hj : j < (c₀ x).length
              · right; right
                refine ⟨q, by
                  dsimp only [q]
                  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
                  exact List.getElem_mem hj, ?_⟩
                have hfl : (Rat.floor (if q < 0 then -q else q) : ℚ) ≤ |q| := by
                  have habs : (if q < 0 then -q else q) = |q| := by
                    split_ifs with hq
                    · exact (abs_of_neg hq).symm
                    · exact (abs_of_nonneg (not_lt.mp hq)).symm
                  rw [habs]
                  exact Int.floor_le |q|
                have hqle : |q| ≤ (q.num.natAbs : ℚ) := by
                  rw [rat_abs_eq_div]
                  exact div_le_self (Nat.cast_nonneg _) (by exact_mod_cast q.den_pos)
                have hle : Rat.floor (if q < 0 then -q else q) ≤ (q.num.natAbs : ℤ) := by
                  have h1 : (Rat.floor (if q < 0 then -q else q) : ℚ) ≤
                      ((q.num.natAbs : ℤ) : ℚ) := by
                    simpa using hfl.trans hqle
                  exact_mod_cast h1
                dsimp only [bm]
                omega
              · right; left
                have hq0 : q = 0 := by
                  dsimp only [q]
                  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (not_lt.mp hj),
                    Option.getD_none]
                have hfl0 : Rat.floor (0 : ℚ) = 0 := rfl
                dsimp only [bm]
                simp [hq0, hfl0]
            · simp only [hlt, ↓reduceIte]
              exact ih
      dsimp only [Function.comp_apply]
      rcases hinv ((List.range (d x)).take i) with h0 | h1 | ⟨q, hq, hle⟩
      · rw [h0]; simp [encNat_apply]
      · rw [h1]; simp [encNat_apply]
      · have hqsz : q.num.natAbs < 2 ^ (encRat q).length := natAbs_num_lt_two_pow_length_encRat q
        have hqlen : (encRat q).length ≤ (encList encRat (c₀ x)).length :=
          SizedListEncoding.length_elem_le (encA := encRat) (encL := encList encRat) (c₀ x) q hq
        have hsz : (q.num.natAbs + 1).size ≤ (encList encRat (c₀ x)).length + 1 := by
          refine Nat.size_le.mpr ?_
          have h1 : q.num.natAbs + 1 ≤ 2 ^ (encRat q).length := hqsz
          have h2 : 2 ^ (encRat q).length < 2 ^ ((encList encRat (c₀ x)).length + 1) :=
            Nat.pow_lt_pow_right (by omega) (by omega)
          exact h1.trans_lt h2
        have hsz' := (Nat.size_le_size hle).trans hsz
        rw [encNat_apply, Nat.size_eq_bits_len]; omega
  have hs : ComputableInPolyTime
      (fun x => (64 * d x * (d x + 1) * (Int.toNat (Rat.floor (r x)⁻¹) + 1)).size + 1)
      encIn encUnary := by
    have hd1 : ComputableInPolyTime (fun x => d x + 1) encIn encNat :=
      binary_add' hd_bin (const 1)
    have hprod : ComputableInPolyTime
        (fun x => 64 * d x * (d x + 1) * (Int.toNat (Rat.floor (r x)⁻¹) + 1))
        encIn encNat :=
      binary_mul' (binary_mul' (binary_mul' (const 64) hd_bin) hd1) hrInv
    exact unary_add' (binary_size.comp hprod) (const 1)
  have hp : ComputableInPolyTime
      (fun x => (4096 * d x * d x * d x * (d x + 1) * (d x + 1) *
        (Int.toNat (Rat.floor (r x)⁻¹) + 1) * (Int.toNat (Rat.floor (r x)⁻¹) + 1) +
        4096 * d x * d x * d x * (d x + 1) * (d x + 1)).size + 2) encIn encUnary := by
    have hd1 : ComputableInPolyTime (fun x => d x + 1) encIn encNat :=
      binary_add' hd_bin (const 1)
    have hbase : ComputableInPolyTime
        (fun x => 4096 * d x * d x * d x * (d x + 1) * (d x + 1)) encIn encNat :=
      binary_mul' (binary_mul' (binary_mul' (binary_mul' (binary_mul' (const 4096) hd_bin)
        hd_bin) hd_bin) hd1) hd1
    have hprod : ComputableInPolyTime
        (fun x => 4096 * d x * d x * d x * (d x + 1) * (d x + 1) *
          (Int.toNat (Rat.floor (r x)⁻¹) + 1) * (Int.toNat (Rat.floor (r x)⁻¹) + 1) +
          4096 * d x * d x * d x * (d x + 1) * (d x + 1)) encIn encNat :=
      binary_add' (binary_mul' (binary_mul' hbase hrInv) hrInv) hbase
    exact unary_add' (binary_size.comp hprod) (const 2)
  have hN : ComputableInPolyTime
      (fun x => 4 * d x * (d x + 1) * ((Int.toNat (Rat.floor (R x / r x)) + 1).size + 1) + 1)
      encIn encUnary :=
    unary_add' (unary_mul' (unary_mul' (unary_mul' (const 4) hd) (unary_add' hd (const 1))) hL)
      (const 1)
  have hM : ComputableInPolyTime
      (fun x =>
        (List.range (d x)).foldl
          (fun acc i =>
            let q := (c₀ x).getD i 0
            let b := Int.toNat (Rat.floor (if q < 0 then -q else q)) + 1
            if acc < b then b else acc) 0 +
        (Int.toNat (Rat.floor (R x)) + 1) * (Int.toNat (Rat.floor (R x)) + 1) *
          2 ^ (24 * ((Int.toNat (Rat.floor (R x / r x)) + 1).size + 1) + 4) + 1)
      encIn encNat := by
    have hexp : ComputableInPolyTime
        (fun x => 24 * ((Int.toNat (Rat.floor (R x / r x)) + 1).size + 1) + 4) encIn encUnary :=
      unary_add' (unary_mul' (const 24) hL) (const 4)
    have hpow2 : ComputableInPolyTime
        (fun x => 2 ^ (24 * ((Int.toNat (Rat.floor (R x / r x)) + 1).size + 1) + 4))
        encIn encNat :=
      binary_two_pow.comp hexp
    exact binary_add' (binary_add' hc0Max (binary_mul' (binary_mul' hRceil hRceil) hpow2))
      (const 1)
  exact encParams_mk_polyTime hd hp hs hN hM

/-- `initState` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_initState {α : Type} {encIn : α ↪ List Bool}
    {d : α → ℕ} {R : α → ℚ} {c₀ : α → List ℚ}
    (hd : ComputableInPolyTime d encIn encUnary)
    (hR : ComputableInPolyTime R encIn encRat)
    (hc₀ : ComputableInPolyTime c₀ encIn (encList encRat)) :
    ComputableInPolyTime (fun x => initState (d x) (R x) (c₀ x)) encIn encState := by
  have hdiag := rat_mul' hR hR
  have hA0 : ComputableInPolyTime
      (fun x => (List.range (d x)).map fun i => (List.range (d x)).map fun j =>
        if i = j then R x * R x else 0) encIn (encList (encList encRat)) := by
    refine computableInPolyTime_matEntry hd fun hX hI hJ => ?_
    have heq : ComputableInPolyTime (fun q : (α × ℕ) × ℕ => decide (q.1.2 = q.2)) _ encBool :=
      (unary_beq hI hJ).of_enc_eq fun _ => congrArg encBool (Bool.eq_iff_iff.2 (by simp))
    exact (heq.ite' (hdiag.comp hX) (const 0)).of_enc_eq fun _ => by simp
  have hc0' : ComputableInPolyTime (fun x => (List.range (d x)).map fun i => (c₀ x).getD i 0)
      encIn (encList encRat) := by
    refine mapWithInput (encA := encUnary) (encB := encRat) (range.comp hd) ?_
    exact listGetDWithInput (hc₀.comp (fst _ _)) (snd _ _) 0
  exact encState_mk_polyTime hA0 hc0' (const none)

end RationalEllipsoid

end Optimization

end PaperLib
