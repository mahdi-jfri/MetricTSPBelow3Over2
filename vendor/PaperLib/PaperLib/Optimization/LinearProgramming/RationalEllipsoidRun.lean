module

public import PaperLib.Optimization.LinearProgramming.RationalEllipsoid

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Rat.Floor
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bounded Finite-Precision Rational Ellipsoid Runner

This module builds the bounded finite-precision rational ellipsoid runner and its correctness
proof on top of `PaperLib.Optimization.RationalEllipsoid.rationalCutUpdate_spec`:

* Explicit rational-to-natural parameter calculation (`Params`, `mkParams`) computing unary step
  count `N`, dyadic precisions `p, s`, and entrywise safety bound `M_bound` from `(d, r, R, c₀)`.
* Bounded iteration (`boundedStep`, `run`) that preserves entrywise bounds and dyadic denominators
  on all inputs while never triggering the safety guard whenever `B(z, r) ⊆ P ⊆ B(c₀, R)`.
* Generalized separation oracle correctness (`finds_point_of_ball_subset`): if `P` contains a ball
  of radius `r` and lies in the ball of radius `R` around `c₀`, the runner finds a rational center
  accepted by the separation oracle (`sep z = none`) within `N` steps.

Polynomial-time computability certificates for `run`, `mkParams`, and `initState` live in
`PaperLib.Optimization.LinearProgramming.EllipsoidPolyTime`.

## Main definitions

* `PaperLib.Optimization.RationalEllipsoid.IsGeneralizedSepOracle`: generalized separation oracle
  contract permitting approximate-value acceptance.
* `PaperLib.Optimization.RationalEllipsoid.Params`,
  `PaperLib.Optimization.RationalEllipsoid.mkParams`: explicit parameters for the rational
  ellipsoid method.
* `PaperLib.Optimization.RationalEllipsoid.State`,
  `PaperLib.Optimization.RationalEllipsoid.initState`,
  `PaperLib.Optimization.RationalEllipsoid.boundedStep`,
  `PaperLib.Optimization.RationalEllipsoid.run`: bounded rational ellipsoid state and runner.

## Main results

* `PaperLib.Optimization.RationalEllipsoid.run_eq_some_spec`: every returned point is accepted by
  the oracle.
* `PaperLib.Optimization.RationalEllipsoid.finds_point_of_ball_subset`: the runner finds an
  accepted rational point whenever `B(z, r) ⊆ P ⊆ B(c₀, R)`.

## References

* M. Grötschel, L. Lovász, and A. Schrijver, *Geometric Algorithms and Combinatorial
  Optimization*, Springer, 1988, Section 3.2.
-/

public section

namespace PaperLib

namespace Optimization

namespace RationalEllipsoid

open Finset Matrix MeasureTheory
open Turing.MultiTapeTM

/-! ### 1. Generalized separation oracle and bounded runner -/

/-- A generalized separation oracle for `P ⊆ (Fin d → ℝ)`: whenever `sep z = some a`, either
`toVec d a = 0` (which implies `P = ∅`) or `a` strictly separates `P` from `z`. Acceptance
(`sep z = none`) is unconstrained so approximate-oracle acceptance conditions fit directly. -/
def IsGeneralizedSepOracle (d : ℕ) (P : Set (Fin d → ℝ)) (sep : List ℚ → Option (List ℚ)) : Prop :=
  ∀ z a : List ℚ, sep z = some a →
    (toVec d a = 0 → P = ∅) ∧
    (toVec d a ≠ 0 → ∀ x ∈ P, toVec d a ⬝ᵥ x < toVec d a ⬝ᵥ toVec d z)

theorem isGeneralizedSepOracle_iff {d : ℕ} {P : Set (Fin d → ℝ)}
    {sep : List ℚ → Option (List ℚ)} :
    IsGeneralizedSepOracle d P sep ↔
      ∀ z a : List ℚ, sep z = some a →
        (toVec d a = 0 → P = ∅) ∧
        (toVec d a ≠ 0 → ∀ x ∈ P, toVec d a ⬝ᵥ x < toVec d a ⬝ᵥ toVec d z) :=
  Iff.rfl

/-- Explicit integer parameters for the finite-precision rational ellipsoid method. -/
@[ext]
structure Params where
  /-- Dimension `d ≥ 1`. -/
  dim : ℕ
  /-- Dyadic grid precision `p` (`2 ^ (-p) ℤ`). -/
  precP : ℕ
  /-- Square-root dyadic precision `s` (`2 ^ (-s)`). -/
  precS : ℕ
  /-- Number of central-cut iterations `N`. -/
  numSteps : ℕ
  /-- Entrywise absolute value cap on intermediate matrices and centers. -/
  entryBound : ℕ
  deriving DecidableEq

/-- Binary Turing-machine encoding of rational ellipsoid `Params`. -/
enc_structure encParams : Params where
  dim : encUnary,
  precP : encUnary,
  precS : encUnary,
  numSteps : encUnary,
  entryBound : encNat

/-- State of the bounded rational ellipsoid runner: shape matrix, center, and optional accepted
center. -/
@[ext]
structure State where
  /-- Current rational shape matrix (`d × d`). -/
  shape : List (List ℚ)
  /-- Current rational center (`d` entries). -/
  center : List ℚ
  /-- Accepted center once `sep` returns `none`. -/
  found : Option (List ℚ)
  deriving DecidableEq

/-- Binary Turing-machine encoding of rational ellipsoid `State`. -/
enc_structure encState : State where
  shape : (encList (encList encRat)),
  center : (encList encRat),
  found : (encOption (encList encRat))

/-- Compute explicit parameters `(p, s, N, entryBound)` from `(d, r, R, c₀)`. -/
@[expose] def mkParams (d : ℕ) (r R : ℚ) (c₀ : List ℚ) : Params :=
  let rInv : ℕ := Int.toNat (Rat.floor r⁻¹) + 1
  let Rceil : ℕ := Int.toNat (Rat.floor R) + 1
  let L : ℕ := (Int.toNat (Rat.floor (R / r)) + 1).size + 1
  let c0Max : ℕ := (List.range d).foldl
    (fun acc i =>
      let q := c₀.getD i 0
      let b := Int.toNat (Rat.floor (if q < 0 then -q else q)) + 1
      if acc < b then b else acc) 0
  let s : ℕ := (64 * d * (d + 1) * rInv).size + 1
  let p : ℕ :=
    (4096 * d * d * d * (d + 1) * (d + 1) * rInv * rInv +
      4096 * d * d * d * (d + 1) * (d + 1)).size + 2
  let N : ℕ := 4 * d * (d + 1) * L + 1
  let M : ℕ := c0Max + Rceil * Rceil * 2 ^ (24 * L + 4) + 1
  ⟨d, p, s, N, M⟩

/-- Check that every entry of `A` and `c` has dimension `d` and absolute value at most `M`. -/
def withinBound (d M : ℕ) (A : List (List ℚ)) (c : List ℚ) : Bool :=
  decide (A.length = d) &&
  decide (c.length = d) &&
  (A.all fun row => decide (row.length = d) &&
    row.all fun q => decide (-(M : ℚ) ≤ q) && decide (q ≤ (M : ℚ))) &&
  c.all fun q => decide (-(M : ℚ) ≤ q) && decide (q ≤ (M : ℚ))

theorem withinBound_eq_formula (d M : ℕ) (A : List (List ℚ)) (c : List ℚ) :
    withinBound d M A c =
      (decide (A.length = d) &&
      decide (c.length = d) &&
      (A.all fun row => decide (row.length = d) &&
        row.all fun q => decide (-(M : ℚ) ≤ q) && decide (q ≤ (M : ℚ))) &&
      c.all fun q => decide (-(M : ℚ) ≤ q) && decide (q ≤ (M : ℚ))) := by rfl

theorem withinBound_eq_true_iff (d M : ℕ) (A : List (List ℚ)) (c : List ℚ) :
    withinBound d M A c = true ↔
      A.length = d ∧ c.length = d ∧
      (∀ row ∈ A, row.length = d ∧ ∀ q ∈ row, -(M : ℚ) ≤ q ∧ q ≤ (M : ℚ)) ∧
      (∀ q ∈ c, -(M : ℚ) ≤ q ∧ q ≤ (M : ℚ)) := by
  simp only [withinBound, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  tauto

/-- Initial state `E(R² • I, c₀)` truncated/padded to length `d`. -/
@[expose] def initState (d : ℕ) (R : ℚ) (c₀ : List ℚ) : State :=
  let diag : ℚ := R * R
  let A₀ : List (List ℚ) := (List.range d).map fun i =>
    (List.range d).map fun j => if i = j then diag else 0
  let c₀' : List ℚ := (List.range d).map fun i => c₀.getD i 0
  ⟨A₀, c₀', none⟩

/-- One guarded step of the finite-precision rational ellipsoid runner. -/
@[expose] def boundedStep (par : Params) (sep : List ℚ → Option (List ℚ)) (st : State) : State :=
  match st.found with
  | some _ => st
  | none =>
      match sep st.center with
      | none => ⟨st.shape, st.center, some st.center⟩
      | some a =>
          let next := rationalCutUpdate par.dim par.precP par.precS st.shape st.center a
          if withinBound par.dim par.entryBound next.1 next.2 then
            ⟨next.1, next.2, none⟩
          else
            st

@[simp]
theorem boundedStep_of_found_some {par : Params} {sep : List ℚ → Option (List ℚ)}
    {st : State} {z : List ℚ} (hf : st.found = some z) :
    boundedStep par sep st = st := by
  simp [boundedStep, hf]

theorem boundedStep_of_found_none {par : Params} {sep : List ℚ → Option (List ℚ)}
    {st : State} (hf : st.found = none) :
    boundedStep par sep st =
      match sep st.center with
      | none => ⟨st.shape, st.center, some st.center⟩
      | some a =>
          let next := rationalCutUpdate par.dim par.precP par.precS st.shape st.center a
          if withinBound par.dim par.entryBound next.1 next.2 then
            ⟨next.1, next.2, none⟩
          else
            st := by
  simp [boundedStep, hf]

/-- Run `par.numSteps` iterations of the bounded rational ellipsoid method, returning the accepted
rational center if found. -/
@[expose] def run (par : Params) (sep : List ℚ → Option (List ℚ)) (init : State) :
    Option (List ℚ) :=
  ((boundedStep par sep)^[par.numSteps] init).found

/-! ### 2. Correctness under a generalized separation oracle -/

private theorem init_found_or_spec {par : Params} {sep : List ℚ → Option (List ℚ)}
    (st : State) (h : ∀ z, st.found = some z → sep z = none) (k : ℕ) :
    ∀ z, ((boundedStep par sep)^[k] st).found = some z → sep z = none := by
  induction k with
  | zero => exact h
  | succ k ih =>
      rw [Function.iterate_succ_apply']
      intro z hz
      set cur := (boundedStep par sep)^[k] st
      cases hcur : cur.found with
      | some w =>
          have hstep : boundedStep par sep cur = cur := by simp [boundedStep, hcur]
          rw [hstep, hcur] at hz
          cases hz
          exact ih z hcur
      | none =>
          simp only [boundedStep, hcur] at hz
          cases hsep : sep cur.center with
          | none =>
              simp only [hsep] at hz
              cases hz
              exact hsep
          | some a =>
              simp only [hsep] at hz
              split_ifs at hz
              simp [hcur] at hz

/-- Every point returned by `run` is accepted by the separation oracle (`sep z = none`). -/
theorem run_eq_some_spec (par : Params) (sep : List ℚ → Option (List ℚ)) (init : State)
    (hinit : init.found = none) {z : List ℚ} (hz : run par sep init = some z) :
    sep z = none :=
  init_found_or_spec init (by simp [hinit]) par.numSteps z hz

private theorem exp_sixteen_add_two_lt (L : ℕ) :
    Real.exp (16 * (L : ℝ) + 2) < (2 : ℝ) ^ (24 * L + 4) := by
  have he : Real.exp 1 < 2 ^ (3 / 2 : ℝ) := by
    have h1 : Real.exp 1 < (2.72 : ℝ) := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have h2 : (2.72 : ℝ) ^ 2 < (2 : ℝ) ^ 3 := by norm_num
    have h3 : Real.exp 1 ^ 2 < (2 : ℝ) ^ 3 := by
      calc Real.exp 1 ^ 2 < (2.72 : ℝ) ^ 2 :=
            pow_lt_pow_left₀ h1 (Real.exp_pos _).le (by norm_num)
        _ < (2 : ℝ) ^ 3 := h2
    have h4 : (2 : ℝ) ^ (3 / 2 : ℝ) * (2 : ℝ) ^ (3 / 2 : ℝ) = (2 : ℝ) ^ 3 := by
      rw [← Real.rpow_add zero_lt_two]; norm_num
    have hpos : (0 : ℝ) < (2 : ℝ) ^ (3 / 2 : ℝ) := by positivity
    nlinarith [sq_nonneg (Real.exp 1 - (2 : ℝ) ^ (3 / 2 : ℝ))]
  have hpow : Real.exp (16 * (L : ℝ) + 2) = (Real.exp 1) ^ (16 * L + 2) := by
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  rw [hpow]
  have hlt1 : (Real.exp 1) ^ (16 * L + 2) < ((2 : ℝ) ^ (3 / 2 : ℝ)) ^ (16 * L + 2) :=
    pow_lt_pow_left₀ he (Real.exp_pos _).le (by omega)
  have hpow2 : ((2 : ℝ) ^ (3 / 2 : ℝ)) ^ (16 * L + 2) = (2 : ℝ) ^ (24 * L + 3) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two]
    have hcast : (3 / 2 : ℝ) * ((16 * L + 2 : ℕ) : ℝ) = ((24 * L + 3 : ℕ) : ℝ) := by
      push_cast; ring
    rw [hcast, Real.rpow_natCast]
  have hlt2 : (2 : ℝ) ^ (24 * L + 3) < (2 : ℝ) ^ (24 * L + 4) :=
    pow_lt_pow_right₀ one_lt_two (by omega)
  linarith

private theorem c0Max_le (d : ℕ) (c₀ : List ℚ) (i : Fin d) :
    |toVec d c₀ i| ≤ (((List.range d).foldl
      (fun acc j =>
        let q := c₀.getD j 0
        let b := Int.toNat (Rat.floor (if q < 0 then -q else q)) + 1
        if acc < b then b else acc) 0 : ℕ) : ℝ) := by
  let stepF : ℕ → ℕ → ℕ := fun acc t =>
    let q := c₀.getD t 0
    let b := Int.toNat (Rat.floor (if q < 0 then -q else q)) + 1
    if acc < b then b else acc
  have hfold : ∀ (m : ℕ), ∀ j < m,
      |(c₀.getD j 0 : ℝ)| ≤ (((List.range m).foldl stepF 0 : ℕ) : ℝ) := by
    intro m
    induction m with
    | zero => intro _ hj; omega
    | succ m ihm =>
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
        have hqb : |(c₀.getD m 0 : ℝ)| ≤
            ((Int.toNat (Rat.floor (if c₀.getD m 0 < 0 then -c₀.getD m 0 else c₀.getD m 0)) + 1 :
              ℕ) : ℝ) := by
          set q := c₀.getD m 0
          have habs : (if q < 0 then -q else q) = |q| := by
            split_ifs with hq
            · exact (abs_of_neg hq).symm
            · exact (abs_of_nonneg (not_lt.mp hq)).symm
          rw [habs]
          have hfl : (0 : ℤ) ≤ Rat.floor |q| := Int.floor_nonneg.mpr (abs_nonneg q)
          have hlt : |q| < (Rat.floor |q| : ℚ) + 1 := Int.lt_floor_add_one |q|
          have hcast : ((Int.toNat (Rat.floor |q|) + 1 : ℕ) : ℝ) =
              ((Rat.floor |q| : ℤ) : ℝ) + 1 := by
            rw [Nat.cast_add, Nat.cast_one]
            exact_mod_cast congrArg (· + (1 : ℤ)) (Int.toNat_of_nonneg hfl)
          rw [hcast]
          exact_mod_cast hlt.le
        intro j hj
        have hstepF : stepF ((List.range m).foldl stepF 0) m =
            if (List.range m).foldl stepF 0 <
              Int.toNat (Rat.floor (if c₀.getD m 0 < 0 then -c₀.getD m 0 else c₀.getD m 0)) + 1
            then Int.toNat (Rat.floor (if c₀.getD m 0 < 0 then -c₀.getD m 0 else c₀.getD m 0)) + 1
            else (List.range m).foldl stepF 0 := rfl
        rw [hstepF]
        by_cases hlt : (List.range m).foldl stepF 0 <
            Int.toNat (Rat.floor (if c₀.getD m 0 < 0 then -c₀.getD m 0 else c₀.getD m 0)) + 1
        · simp only [hlt, ↓reduceIte]
          rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj' | rfl
          · exact (ihm j hj').trans (by exact_mod_cast hlt.le)
          · exact hqb
        · simp only [hlt, ↓reduceIte]
          rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj' | rfl
          · exact ihm j hj'
          · exact hqb.trans (by exact_mod_cast (not_lt.mp hlt))
  rw [toVec_apply]
  exact hfold d i.1 i.2

private theorem withinBound_rationalCutUpdate {d p s M c0Max Rceil L : ℕ}
    {A_list : List (List ℚ)} {c_list a_list : List ℚ} {R : ℚ} {c₀ : List ℚ}
    {zStar : Fin d → ℝ}
    (hR_pos : (0 : ℝ) < (R : ℝ)) (hRceil_gt : (R : ℝ) < (Rceil : ℝ))
    (hR1 : (1 : ℝ) ≤ (Rceil : ℝ))
    (hM_def : M = c0Max + Rceil * Rceil * 2 ^ (24 * L + 4) + 1)
    (hc0_le : ∀ i : Fin d, |toVec d c₀ i| ≤ (c0Max : ℝ))
    (hpd : (toMat d (rationalCutUpdate d p s A_list c_list a_list).1).PosDef)
    (hgrow : ∀ v : Fin d → ℝ,
      v ⬝ᵥ (toMat d (rationalCutUpdate d p s A_list c_list a_list).1 *ᵥ v) ≤
        (Rceil : ℝ) ^ 2 * (2 : ℝ) ^ (24 * L + 4) * (v ⬝ᵥ v))
    (hz_mem : zStar ∈ ellipsoid (toMat d (rationalCutUpdate d p s A_list c_list a_list).1)
      (toVec d (rationalCutUpdate d p s A_list c_list a_list).2))
    (hz_c0_dist : (zStar - toVec d c₀) ⬝ᵥ (zStar - toVec d c₀) ≤ (R : ℝ) ^ 2) :
    withinBound d M (rationalCutUpdate d p s A_list c_list a_list).1
      (rationalCutUpdate d p s A_list c_list a_list).2 = true := by
  set next := rationalCutUpdate d p s A_list c_list a_list
  have hM_ge : (Rceil : ℝ) ^ 2 * (2 : ℝ) ^ (24 * L + 4) ≤ (M : ℝ) := by
    have hle : Rceil * Rceil * 2 ^ (24 * L + 4) ≤ M := by omega
    have hcast : ((Rceil * Rceil * 2 ^ (24 * L + 4) : ℕ) : ℝ) =
        (Rceil : ℝ) ^ 2 * (2 : ℝ) ^ (24 * L + 4) := by push_cast; ring
    rw [← hcast]; exact_mod_cast hle
  have hAq_entries : ∀ i j : Fin d, |toMat d next.1 i j| ≤ (M : ℝ) := by
    intro i j
    have hdiag (t : Fin d) : toMat d next.1 t t ≤ (M : ℝ) := by
      let et : Fin d → ℝ := fun u => if u = t then 1 else 0
      have h1 := hgrow et
      have he1 : et ⬝ᵥ et = 1 := by simp [et, dotProduct]
      have he2 : et ⬝ᵥ (toMat d next.1 *ᵥ et) = toMat d next.1 t t := by
        simp [et, dotProduct, mulVec]
      rw [he1, he2, mul_one] at h1
      exact h1.trans hM_ge
    have hcs := hpd.star_dotProduct_mulVec_mul_le
      (fun u => if u = i then (1 : ℝ) else 0) (fun u => if u = j then (1 : ℝ) else 0)
    simp only [star_trivial, dotProduct, mulVec, ite_mul, mul_ite, one_mul, mul_one,
      zero_mul, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hcs
    have hdi := hdiag i; have hdj := hdiag j
    have hnn_i : 0 ≤ toMat d next.1 i i := by
      have := hpd.posSemidef.dotProduct_mulVec_nonneg (fun u => if u = i then 1 else 0)
      simpa [dotProduct, mulVec] using this
    have hnn_j : 0 ≤ toMat d next.1 j j := by
      have := hpd.posSemidef.dotProduct_mulVec_nonneg (fun u => if u = j then 1 else 0)
      simpa [dotProduct, mulVec] using this
    have hM_nn : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg _
    rw [abs_le]
    constructor <;> nlinarith only [hcs, hdi, hdj, hnn_i, hnn_j, hM_nn]
  have hcq_entries : ∀ i : Fin d, |toVec d next.2 i| ≤ (M : ℝ) := by
    intro i
    rw [mem_ellipsoid] at hz_mem
    set B : ℝ := (Rceil : ℝ) * (2 : ℝ) ^ (12 * L + 2)
    have hB_pos : 0 < B := by positivity
    have hB_sq : B ^ 2 = (Rceil : ℝ) ^ 2 * (2 : ℝ) ^ (24 * L + 4) := by
      dsimp [B]; rw [mul_pow, ← pow_mul]; congr 2; omega
    have hinv_lb := loewner_inv_le hpd (PosDef.sq_smul_one hB_pos.ne')
      (fun v => by
        simp only [smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul]
        rw [hB_sq]; exact hgrow v) (zStar - toVec d next.2)
    have hdiag_inv : ((B ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ))⁻¹ =
        ((B ^ 2)⁻¹) • (1 : Matrix (Fin d) (Fin d) ℝ) := by
      refine inv_eq_left_inv ?_
      rw [smul_mul_smul_comm, Matrix.one_mul, inv_mul_cancel₀ (by positivity), one_smul]
    rw [hdiag_inv, smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul] at hinv_lb
    have hdist_z : (zStar - toVec d next.2) ⬝ᵥ (zStar - toVec d next.2) ≤ B ^ 2 := by
      have := (inv_mul_le_iff₀ (by positivity)).mp (hinv_lb.trans hz_mem)
      linarith
    have hcomp_z : |zStar i - toVec d next.2 i| ≤ B := by
      have hle : (zStar i - toVec d next.2 i) ^ 2 ≤
          (zStar - toVec d next.2) ⬝ᵥ (zStar - toVec d next.2) := by
        simpa [dotProduct, sq] using Finset.single_le_sum
          (fun j _ => mul_self_nonneg (zStar j - toVec d next.2 j)) (Finset.mem_univ i)
      have hsq : (zStar i - toVec d next.2 i) ^ 2 ≤ B ^ 2 := hle.trans hdist_z
      rw [← sq_abs] at hsq
      nlinarith only [hsq, abs_nonneg (zStar i - toVec d next.2 i), hB_pos]
    have hz_c0 : |zStar i - toVec d c₀ i| ≤ (R : ℝ) := by
      have hle : (zStar i - toVec d c₀ i) ^ 2 ≤ (zStar - toVec d c₀) ⬝ᵥ (zStar - toVec d c₀) := by
        simpa [dotProduct, sq] using Finset.single_le_sum
          (fun j _ => mul_self_nonneg (zStar j - toVec d c₀ j)) (Finset.mem_univ i)
      have hsq : (zStar i - toVec d c₀ i) ^ 2 ≤ (R : ℝ) ^ 2 := hle.trans hz_c0_dist
      rw [← sq_abs] at hsq
      nlinarith only [hsq, abs_nonneg (zStar i - toVec d c₀ i), hR_pos]
    have htri : |toVec d next.2 i| ≤
        |toVec d c₀ i| + |zStar i - toVec d c₀ i| + |zStar i - toVec d next.2 i| := by
      calc |toVec d next.2 i|
          = |(toVec d next.2 i - zStar i) + (zStar i - toVec d c₀ i) + toVec d c₀ i| := by
              ring_nf
        _ ≤ |(toVec d next.2 i - zStar i) + (zStar i - toVec d c₀ i)| + |toVec d c₀ i| :=
              abs_add_le _ _
        _ ≤ |toVec d next.2 i - zStar i| + |zStar i - toVec d c₀ i| + |toVec d c₀ i| := by
              linarith [abs_add_le (toVec d next.2 i - zStar i) (zStar i - toVec d c₀ i)]
        _ = |toVec d c₀ i| + |zStar i - toVec d c₀ i| + |zStar i - toVec d next.2 i| := by
              rw [abs_sub_comm (toVec d next.2 i) (zStar i)]; ring
    have h2pow : (4 : ℝ) ≤ (2 : ℝ) ^ (12 * L + 2) := by
      have h1 : (2 : ℝ) ^ 2 ≤ (2 : ℝ) ^ (12 * L + 2) :=
        pow_le_pow_right₀ one_le_two (by omega)
      norm_num at h1; exact h1
    have hsq_ge : B + (Rceil : ℝ) ≤ B ^ 2 := by
      have hR_le_B : (Rceil : ℝ) ≤ B := by
        dsimp [B]; nlinarith only [hR1, h2pow]
      have hB2 : (2 : ℝ) ≤ B := by dsimp [B]; nlinarith only [hR1, h2pow]
      nlinarith only [hR_le_B, hB2]
    have hM_eq : (M : ℝ) = (c0Max : ℝ) + B ^ 2 + 1 := by
      rw [hM_def, hB_sq]; push_cast; ring
    linarith only [htri, hc0_le i, hz_c0, hcomp_z, hRceil_gt, hsq_ge, hM_eq]
  rw [withinBound_eq_true_iff]
  refine ⟨rationalCutUpdate_fst_length _ _ _ _ _ _,
    rationalCutUpdate_snd_length _ _ _ _ _ _, ?_, ?_⟩
  · intro row hrow
    obtain ⟨i, hlen, -, hent_eq⟩ := rationalCutUpdate_fst_row_spec _ _ _ _ _ _ hrow
    refine ⟨hlen, fun q hq => ?_⟩
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hq
    have hj' : j < d := hlen ▸ hj
    have hent := hAq_entries i ⟨j, hj'⟩
    rw [← hent_eq ⟨j, hj'⟩ hj, abs_le] at hent
    exact ⟨by exact_mod_cast hent.1, by exact_mod_cast hent.2⟩
  · intro q hq
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hq
    have hlen : next.2.length = d := rationalCutUpdate_snd_length _ _ _ _ _ _
    have hi' : i < d := hlen ▸ hi
    have hent := hcq_entries ⟨i, hi'⟩
    have hval : toVec d next.2 ⟨i, hi'⟩ = (next.2[i] : ℝ) := by
      rw [toVec_apply, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
    rw [hval, abs_le] at hent
    exact ⟨by exact_mod_cast hent.1, by exact_mod_cast hent.2⟩

/-- **Main correctness theorem**: if `P ⊆ Fin d → ℝ` contains a ball of radius `r > 0` around `z*`
and lies inside the ball of radius `R > 0` around `c₀`, then `run` with `mkParams d r R c₀`
finds a rational point accepted by any generalized separation oracle `sep`. -/
theorem finds_point_of_ball_subset {d : ℕ} (hd : 1 ≤ d) {r R : ℚ} (hr : 0 < r) (hR : r ≤ R)
    {c₀ : List ℚ} {P : Set (Fin d → ℝ)} {sep : List ℚ → Option (List ℚ)}
    (hsep : IsGeneralizedSepOracle d P sep)
    {zStar : Fin d → ℝ}
    (hzP : {x | (x - zStar) ⬝ᵥ (x - zStar) ≤ (r : ℝ) ^ 2} ⊆ P)
    (hPc : P ⊆ {x | (x - toVec d c₀) ⬝ᵥ (x - toVec d c₀) ≤ (R : ℝ) ^ 2}) :
    ∃ z : List ℚ, run (mkParams d r R c₀) sep (initState d R c₀) = some z ∧ sep z = none := by
  set par := mkParams d r R c₀
  set init := initState d R c₀
  have hR_pos : (0 : ℚ) < R := lt_of_lt_of_le hr hR
  have hr_r : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  have hR_r : (0 : ℝ) < (R : ℝ) := by exact_mod_cast hR_pos
  have hPne : P.Nonempty :=
    ⟨zStar, hzP (by rw [Set.mem_ofPred_eq, sub_self, zero_dotProduct]; positivity)⟩
  set rInv : ℕ := Int.toNat (Rat.floor r⁻¹) + 1
  set Rceil : ℕ := Int.toNat (Rat.floor R) + 1
  set L : ℕ := (Int.toNat (Rat.floor (R / r)) + 1).size + 1
  have hrInv_gt : (r : ℝ)⁻¹ < (rInv : ℝ) := by
    have hfl : (0 : ℤ) ≤ Rat.floor r⁻¹ := Int.floor_nonneg.mpr (inv_nonneg.mpr hr.le)
    have hlt : r⁻¹ < (Rat.floor r⁻¹ : ℚ) + 1 := Int.lt_floor_add_one r⁻¹
    have hcast : ((rInv : ℕ) : ℝ) = ((Rat.floor r⁻¹ : ℤ) : ℝ) + 1 := by
      dsimp [rInv]; rw [Nat.cast_add, Nat.cast_one]
      have := Int.toNat_of_nonneg hfl
      exact_mod_cast congrArg (· + (1 : ℤ)) this
    rw [hcast]; exact_mod_cast hlt
  have hRceil_gt : (R : ℝ) < (Rceil : ℝ) := by
    have hfl : (0 : ℤ) ≤ Rat.floor R := Int.floor_nonneg.mpr hR_pos.le
    have hlt : R < (Rat.floor R : ℚ) + 1 := Int.lt_floor_add_one R
    have hcast : ((Rceil : ℕ) : ℝ) = ((Rat.floor R : ℤ) : ℝ) + 1 := by
      dsimp [Rceil]; rw [Nat.cast_add, Nat.cast_one]
      have := Int.toNat_of_nonneg hfl
      exact_mod_cast congrArg (· + (1 : ℤ)) this
    rw [hcast]; exact_mod_cast hlt
  have hL_gt : Real.log ((R : ℝ) / (r : ℝ)) < (L : ℝ) := by
    have hfl : (0 : ℤ) ≤ Rat.floor (R / r) := Int.floor_nonneg.mpr (div_nonneg hR_pos.le hr.le)
    have hlt : R / r < (Rat.floor (R / r) : ℚ) + 1 := Int.lt_floor_add_one (R / r)
    set qnat : ℕ := Int.toNat (Rat.floor (R / r)) + 1
    have hqnat_gt : (R : ℝ) / (r : ℝ) < (qnat : ℝ) := by
      have hcast : ((qnat : ℕ) : ℝ) = ((Rat.floor (R / r) : ℤ) : ℝ) + 1 := by
        dsimp [qnat]; rw [Nat.cast_add, Nat.cast_one]
        have := Int.toNat_of_nonneg hfl
        exact_mod_cast congrArg (· + (1 : ℤ)) this
      rw [hcast]; exact_mod_cast hlt
    have hpow : (qnat : ℝ) < (2 : ℝ) ^ L := by
      have h1 : qnat < 2 ^ qnat.size := Nat.lt_size_self qnat
      have h2 : 2 ^ qnat.size ≤ 2 ^ L := Nat.pow_le_pow_right (by omega) (by dsimp [L, qnat]; omega)
      exact_mod_cast (h1.trans_le h2)
    calc Real.log ((R : ℝ) / (r : ℝ))
        < Real.log ((2 : ℝ) ^ L) := Real.log_lt_log (div_pos hR_r hr_r) (hqnat_gt.trans hpow)
      _ = (L : ℝ) * Real.log 2 := Real.log_pow 2 L
      _ < (L : ℝ) * 1 := by
          have hlog2 : Real.log 2 < 1 :=
            Real.log_lt_iff_lt_exp zero_lt_two |>.mpr
              (lt_trans (by norm_num : (2 : ℝ) < 2.7182818283) Real.exp_one_gt_d9)
          have hLpos : (0 : ℝ) < (L : ℝ) := by dsimp [L]; positivity
          exact mul_lt_mul_of_pos_left hlog2 hLpos
      _ = (L : ℝ) := mul_one _
  have hs_ge : (64 * (d : ℝ) * ((d : ℝ) + 1)) / (r : ℝ) ≤ (2 : ℝ) ^ par.precS := by
    have h1 : 64 * d * (d + 1) * rInv < 2 ^ par.precS := by
      dsimp [par, mkParams, rInv]
      exact (Nat.lt_size_self _).trans_le (Nat.pow_le_pow_right (by omega) (by omega))
    have h2 : (64 * (d : ℝ) * ((d : ℝ) + 1)) * (rInv : ℝ) ≤ (2 : ℝ) ^ par.precS := by
      exact_mod_cast h1.le
    have h3 : (64 * (d : ℝ) * ((d : ℝ) + 1)) / (r : ℝ) ≤
        (64 * (d : ℝ) * ((d : ℝ) + 1)) * (rInv : ℝ) := by
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left hrInv_gt.le (by positivity)
    exact h3.trans h2
  have hp_ge : (4096 * (d : ℝ) ^ 2 * ((d : ℝ) + 1) ^ 2) / (r : ℝ) ^ 2 ≤ (2 : ℝ) ^ par.precP := by
    have h1 : 4096 * d * d * d * (d + 1) * (d + 1) * rInv * rInv +
        4096 * d * d * d * (d + 1) * (d + 1) < 2 ^ par.precP := by
      dsimp [par, mkParams, rInv]
      exact (Nat.lt_size_self _).trans_le (Nat.pow_le_pow_right (by omega) (by omega))
    have h2 :
        (4096 * (d : ℝ) ^ 3 * ((d : ℝ) + 1) ^ 2) * ((rInv : ℝ) ^ 2) ≤ (2 : ℝ) ^ par.precP := by
      have : (4096 * d * d * d * (d + 1) * (d + 1) * rInv * rInv : ℕ) ≤ 2 ^ par.precP := by
        omega
      have hcast : ((4096 * d * d * d * (d + 1) * (d + 1) * rInv * rInv : ℕ) : ℝ) =
          (4096 * (d : ℝ) ^ 3 * ((d : ℝ) + 1) ^ 2) * ((rInv : ℝ) ^ 2) := by push_cast; ring
      rw [← hcast]; exact_mod_cast this
    have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    have h3 : (4096 * (d : ℝ) ^ 2 * ((d : ℝ) + 1) ^ 2) / (r : ℝ) ^ 2 ≤
        (4096 * (d : ℝ) ^ 3 * ((d : ℝ) + 1) ^ 2) * ((rInv : ℝ) ^ 2) := by
      rw [div_eq_mul_inv, ← inv_pow]
      have ha : (4096 * (d : ℝ) ^ 2 * ((d : ℝ) + 1) ^ 2) ≤
          (4096 * (d : ℝ) ^ 3 * ((d : ℝ) + 1) ^ 2) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (by nlinarith : (d : ℝ) ^ 2 ≤ (d : ℝ) ^ 3) (by norm_num))
          (by positivity)
      have hb : ((r : ℝ)⁻¹) ^ 2 ≤ (rInv : ℝ) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hrInv_gt.le 2
      exact mul_le_mul ha hb (by positivity) (by positivity)
    exact h3.trans h2
  have hp_abs : 4096 * (d : ℝ) ^ 3 * ((d : ℝ) + 1) ^ 2 ≤ (2 : ℝ) ^ par.precP := by
    have h1 : 4096 * d * d * d * (d + 1) * (d + 1) < 2 ^ par.precP := by
      have hsum : 4096 * d * d * d * (d + 1) * (d + 1) * rInv * rInv +
          4096 * d * d * d * (d + 1) * (d + 1) < 2 ^ par.precP := by
        dsimp [par, mkParams, rInv]
        exact (Nat.lt_size_self _).trans_le (Nat.pow_le_pow_right (by omega) (by omega))
      omega
    have hcast : ((4096 * d * d * d * (d + 1) * (d + 1) : ℕ) : ℝ) =
        4096 * (d : ℝ) ^ 3 * ((d : ℝ) + 1) ^ 2 := by push_cast; ring
    rw [← hcast]; exact_mod_cast h1.le
  have hinit_mat : toMat d init.shape = ((R : ℝ) ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ) := by
    ext i j
    rw [toMat_apply, Matrix.smul_apply, smul_eq_mul]
    simp only [init, initState, List.getD_eq_getElem?_getD,
      List.getElem?_map, List.getElem?_range i.2, List.getElem?_range j.2, Option.map_some,
      Option.getD_some]
    split_ifs with h
    · rw [Fin.ext h, Matrix.one_apply_eq]; push_cast; ring
    · rw [Matrix.one_apply_ne (fun he => h (congrArg Fin.val he))]; simp
  have hinit_vec : toVec d init.center = toVec d c₀ := by
    ext i
    rw [toVec_apply, toVec_apply]
    simp [init, initState, List.getD_eq_getElem?_getD, i.2]
  have hinit_P : P ⊆ ellipsoid (toMat d init.shape) (toVec d init.center) := by
    rw [hinit_mat, hinit_vec, ellipsoid_sq_smul_one hR_r.ne']
    exact hPc
  by_contra hno
  push Not at hno
  have hnot_found : ((boundedStep par sep)^[par.numSteps] init).found = none := by
    cases hf : ((boundedStep par sep)^[par.numSteps] init).found with
    | none => rfl
    | some z => exact (hno z hf (run_eq_some_spec par sep init rfl hf)).elim
  have hinv : ∀ k ≤ par.numSteps,
      let st := (boundedStep par sep)^[k] init
      st.found = none ∧
      (toMat d st.shape).PosDef ∧
      P ⊆ ellipsoid (toMat d st.shape) (toVec d st.center) ∧
      (∀ v : Fin d → ℝ, v ⬝ᵥ (toMat d st.shape *ᵥ v) ≤
        (1 + 2 / (d : ℝ) ^ 2) ^ k * (R : ℝ) ^ 2 * (v ⬝ᵥ v)) ∧
      volume (ellipsoid (toMat d st.shape) (toVec d st.center)) ≤
        ENNReal.ofReal (Real.exp (-(k : ℝ) / (4 * ((d : ℝ) + 1)))) *
          volume (ellipsoid (toMat d init.shape) (toVec d init.center)) := by
    intro k hk
    induction k with
    | zero =>
        dsimp only [Function.iterate_zero, id_eq]
        refine ⟨rfl, ?_, hinit_P, ?_, by simp⟩
        · rw [hinit_mat]; exact PosDef.sq_smul_one hR_r.ne'
        · intro v; rw [hinit_mat, smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul]; simp
    | succ k ih =>
        obtain ⟨hf_k, hpd_k, hsub_k, hgrow_k, hvol_k⟩ := ih (Nat.le_of_succ_le hk)
        set st := (boundedStep par sep)^[k] init
        rw [Function.iterate_succ_apply']
        have hsep_some : ∃ a : List ℚ, sep st.center = some a := by
          cases hs : sep st.center with
          | some a => exact ⟨a, rfl⟩
          | none =>
              exfalso
              have hstep1 : ((boundedStep par sep)^[k + 1] init).found = some st.center := by
                rw [Function.iterate_succ_apply']
                change (boundedStep par sep st).found = some st.center
                simp [boundedStep, hf_k, hs]
              have hstay :
                  ∀ m, ((boundedStep par sep)^[k + 1 + m] init).found = some st.center := by
                intro m
                induction m with
                | zero => exact hstep1
                | succ m ihm =>
                    rw [show k + 1 + (m + 1) = (k + 1 + m) + 1 by omega,
                      Function.iterate_succ_apply']
                    simp [boundedStep, ihm]
              have hfin := hstay (par.numSteps - (k + 1))
              rw [show k + 1 + (par.numSteps - (k + 1)) = par.numSteps by omega] at hfin
              rw [hnot_found] at hfin
              simp at hfin
        obtain ⟨a, ha_sep⟩ := hsep_some
        have ha_ne : toVec d a ≠ 0 := fun hz => by
          have hPemp := (hsep st.center a ha_sep).1 hz
          obtain ⟨x, hx⟩ := hPne
          rw [hPemp] at hx; exact hx
        have hAmin_k : ∀ v : Fin d → ℝ,
            (r : ℝ) ^ 2 * (v ⬝ᵥ v) ≤ v ⬝ᵥ (toMat d st.shape *ᵥ v) :=
          ball_subset_ellipsoid_loewner_lower hpd_k hr_r (hzP.trans hsub_k)
        have hspec := rationalCutUpdate_spec (c_list := st.center) hd hpd_k ha_ne hr_r hAmin_k
          hs_ge hp_ge hp_abs
        obtain ⟨hpd_next, hcont_next, hvol_next, hgrow_next⟩ := hspec
        set next := rationalCutUpdate d par.precP par.precS st.shape st.center a
        have hlam_max : (1 + 2 / (d : ℝ) ^ 2) ^ (k + 1) * (R : ℝ) ^ 2 ≤
            (Rceil : ℝ) ^ 2 * (2 : ℝ) ^ (24 * L + 4) := by
          have h1 : (1 + 2 / (d : ℝ) ^ 2) ^ (k + 1) ≤
              Real.exp (2 * ((k + 1 : ℕ) : ℝ) / (d : ℝ) ^ 2) := by
            have hbase : 1 + 2 / (d : ℝ) ^ 2 ≤ Real.exp (2 / (d : ℝ) ^ 2) := by
              linarith [Real.add_one_le_exp (2 / (d : ℝ) ^ 2)]
            calc (1 + 2 / (d : ℝ) ^ 2) ^ (k + 1)
                ≤ (Real.exp (2 / (d : ℝ) ^ 2)) ^ (k + 1) :=
                  pow_le_pow_left₀ (by positivity) hbase _
              _ = Real.exp (((k + 1 : ℕ) : ℝ) * (2 / (d : ℝ) ^ 2)) := (Real.exp_nat_mul _ _).symm
              _ = Real.exp (2 * ((k + 1 : ℕ) : ℝ) / (d : ℝ) ^ 2) := by congr 1; ring
          have h2 : 2 * ((k + 1 : ℕ) : ℝ) / (d : ℝ) ^ 2 ≤ 16 * (L : ℝ) + 2 := by
            have hkN : ((k + 1 : ℕ) : ℝ) ≤ (par.numSteps : ℝ) := by exact_mod_cast hk
            have hN : (par.numSteps : ℝ) = 4 * (d : ℝ) * ((d : ℝ) + 1) * (L : ℝ) + 1 := by
              dsimp [par, mkParams, L]; push_cast; ring
            have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
            have h3 : 2 * ((k + 1 : ℕ) : ℝ) ≤ (16 * (L : ℝ) + 2) * (d : ℝ) ^ 2 := by
              have hL1 : (1 : ℝ) ≤ (L : ℝ) := by dsimp [L]; exact_mod_cast Nat.succ_pos _
              nlinarith
            exact (div_le_iff₀ (by positivity)).mpr h3
          have h3 : Real.exp (2 * ((k + 1 : ℕ) : ℝ) / (d : ℝ) ^ 2) ≤ (2 : ℝ) ^ (24 * L + 4) :=
            (Real.exp_le_exp.mpr h2).trans (exp_sixteen_add_two_lt L).le
          have hR2 : (R : ℝ) ^ 2 ≤ (Rceil : ℝ) ^ 2 := pow_le_pow_left₀ hR_r.le hRceil_gt.le 2
          calc (1 + 2 / (d : ℝ) ^ 2) ^ (k + 1) * (R : ℝ) ^ 2
              ≤ (2 : ℝ) ^ (24 * L + 4) * (Rceil : ℝ) ^ 2 :=
                mul_le_mul (h1.trans h3) hR2 (by positivity) (by positivity)
            _ = (Rceil : ℝ) ^ 2 * (2 : ℝ) ^ (24 * L + 4) := mul_comm _ _
        have hgrow_k1 : ∀ v : Fin d → ℝ,
            v ⬝ᵥ (toMat d next.1 *ᵥ v) ≤
              (1 + 2 / (d : ℝ) ^ 2) ^ (k + 1) * (R : ℝ) ^ 2 * (v ⬝ᵥ v) := by
          intro v
          calc v ⬝ᵥ (toMat d next.1 *ᵥ v)
              ≤ (1 + 2 / (d : ℝ) ^ 2) * (v ⬝ᵥ (toMat d st.shape *ᵥ v)) := hgrow_next v
            _ ≤ (1 + 2 / (d : ℝ) ^ 2) *
                  ((1 + 2 / (d : ℝ) ^ 2) ^ k * (R : ℝ) ^ 2 * (v ⬝ᵥ v)) :=
                mul_le_mul_of_nonneg_left (hgrow_k v) (by positivity)
            _ = (1 + 2 / (d : ℝ) ^ 2) ^ (k + 1) * (R : ℝ) ^ 2 * (v ⬝ᵥ v) := by
                rw [pow_succ']; ring
        have hsub_next : P ⊆ ellipsoid (toMat d next.1) (toVec d next.2) := fun x hx =>
          hcont_next ⟨hsub_k hx, ((hsep st.center a ha_sep).2 ha_ne x hx).le⟩
        have hwithin : withinBound par.dim par.entryBound next.1 next.2 = true := by
          change withinBound d par.entryBound next.1 next.2 = true
          have hz_in_P : zStar ∈ P :=
            hzP (by rw [Set.mem_ofPred_eq, sub_self, zero_dotProduct]; positivity)
          have hgrow_B : ∀ v : Fin d → ℝ, v ⬝ᵥ (toMat d next.1 *ᵥ v) ≤
              (Rceil : ℝ) ^ 2 * (2 : ℝ) ^ (24 * L + 4) * (v ⬝ᵥ v) := fun v =>
            (hgrow_k1 v).trans (mul_le_mul_of_nonneg_right hlam_max
              (Finset.sum_nonneg fun _ _ => mul_self_nonneg _))
          exact withinBound_rationalCutUpdate hR_r hRceil_gt
            (by dsimp [Rceil]; exact_mod_cast Nat.succ_pos _) rfl (c0Max_le d c₀)
            hpd_next hgrow_B (hsub_next hz_in_P)
            (by simpa only [Set.mem_ofPred_eq] using hPc hz_in_P)
        have hstep_eq : boundedStep par sep st = ⟨next.1, next.2, none⟩ := by
          rw [boundedStep_of_found_none hf_k, ha_sep]
          have hwithin' : withinBound par.dim par.entryBound
              (rationalCutUpdate par.dim par.precP par.precS st.shape st.center a).1
              (rationalCutUpdate par.dim par.precP par.precS st.shape st.center a).2 = true :=
            hwithin
          simp only [hwithin', ↓reduceIte]
          rfl
        change (boundedStep par sep st).found = none ∧
          (toMat d (boundedStep par sep st).shape).PosDef ∧
          P ⊆ ellipsoid (toMat d (boundedStep par sep st).shape)
            (toVec d (boundedStep par sep st).center) ∧
          (∀ v : Fin d → ℝ, v ⬝ᵥ (toMat d (boundedStep par sep st).shape *ᵥ v) ≤
            (1 + 2 / (d : ℝ) ^ 2) ^ (k + 1) * (R : ℝ) ^ 2 * (v ⬝ᵥ v)) ∧
          volume (ellipsoid (toMat d (boundedStep par sep st).shape)
            (toVec d (boundedStep par sep st).center)) ≤
            ENNReal.ofReal (Real.exp (-((k + 1 : ℕ) : ℝ) / (4 * ((d : ℝ) + 1)))) *
              volume (ellipsoid (toMat d init.shape) (toVec d init.center))
        rw [hstep_eq]
        refine ⟨rfl, hpd_next, hsub_next, hgrow_k1, ?_⟩
        refine (hvol_next.trans (mul_le_mul_right hvol_k _)).trans_eq ?_
        rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
        congr 3; push_cast; ring
  obtain ⟨_, _, hsub_N, _, hvol_N⟩ := hinv par.numSteps le_rfl
  have hball_vol : volume (ellipsoid ((r : ℝ) ^ 2 • (1 : Matrix (Fin d) (Fin d) ℝ)) zStar) ≤
      volume (ellipsoid (toMat d ((boundedStep par sep)^[par.numSteps] init).shape)
        (toVec d ((boundedStep par sep)^[par.numSteps] init).center)) := by
    rw [ellipsoid_sq_smul_one hr_r.ne']
    exact measure_mono (hzP.trans hsub_N)
  have h1 := hball_vol.trans hvol_N
  rw [hinit_mat, volume_ellipsoid_sq_smul_one hr_r, volume_ellipsoid_sq_smul_one hR_r,
    ← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le] at h1
  have h2 := Real.log_le_log (by positivity) <|
    (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp <|
    (ENNReal.mul_le_mul_iff_left volume_ellipsoid_one_zero_pos.ne'
      volume_ellipsoid_one_zero_lt_top.ne).mp h1
  rw [Real.log_mul (Real.exp_pos _).ne' (by positivity), Real.log_exp, Real.log_pow,
    Real.log_pow, Fintype.card_fin] at h2
  have hN_gt :
      4 * (d : ℝ) * ((d : ℝ) + 1) * Real.log ((R : ℝ) / (r : ℝ)) < (par.numSteps : ℝ) := by
    have hN : (par.numSteps : ℝ) = 4 * (d : ℝ) * ((d : ℝ) + 1) * (L : ℝ) + 1 := by
      dsimp [par, mkParams, L]; push_cast; ring
    rw [hN]
    have hmul : 4 * (d : ℝ) * ((d : ℝ) + 1) * Real.log ((R : ℝ) / (r : ℝ)) <
        4 * (d : ℝ) * ((d : ℝ) + 1) * (L : ℝ) :=
      mul_lt_mul_of_pos_left hL_gt (by positivity)
    linarith
  rw [Real.log_div hR_r.ne' hr_r.ne'] at hN_gt
  have hpos : (0 : ℝ) < 4 * ((d : ℝ) + 1) := by positivity
  rw [neg_div, ← sub_eq_neg_add, le_sub_iff_add_le, ← le_sub_iff_add_le',
    div_le_iff₀ hpos] at h2
  linarith

end RationalEllipsoid

end Optimization

end PaperLib
