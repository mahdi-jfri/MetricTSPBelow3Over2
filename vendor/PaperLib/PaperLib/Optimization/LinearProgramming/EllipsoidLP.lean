module

public import CslibFrontier.Algorithms.LinearAlgebra.BareissElimination
public import CslibFrontier.Computability.Complexity.Problems.LinearProgramming
public import PaperLib.Optimization.LinearProgramming.RationalEllipsoidRun

import CslibFrontier.Foundations.LinearAlgebra.Matrix.BasicSolution
import CslibFrontier.Foundations.LinearAlgebra.Matrix.LinearProgramming
import Mathlib.Data.List.GetD
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exact Rational Linear Programming via the Finite-Precision Ellipsoid Method

This module builds a completely exact rational linear programming decision, feasibility-finding,
and optimization engine on top of the finite-precision rational central-cut ellipsoid runner
(`PaperLib.Optimization.LinearProgramming.RationalEllipsoidRun`), small basic-solution and Farkas
certificate bounds (`CslibFrontier.Foundations.LinearAlgebra.Matrix.BasicSolution`), strong LP
duality (`CslibFrontier.Foundations.LinearAlgebra.Matrix.LinearProgramming`), and fraction-free
Bareiss–Jordan linear solving (`CslibFrontier.Algorithms.LinearAlgebra.BareissElimination`):

1. **Khachiyan feasibility decision (`lpFeasible`)**: perturbs an integer inequality system
   `A x ≤ b` by a dyadic tolerance `ε` strictly smaller than `1 / (2 m K₁)` (where `K₁` bounds
   any integer Farkas certificate) inside the box `[-K₀ - 1, K₀ + 1]^n` (where `K₀` bounds a
   basic solution), so the perturbed polytope is empty when `A x ≤ b` is infeasible and contains
   an explicit ball of radius `r` when feasible.
2. **Exact feasible point extraction (`lpSolveFeasible`)**: adds the bounding box `± K₀`,
   iteratively tightens every inequality that can be forced to equality while preserving
   feasibility via `lpFeasible`, and solves the resulting full-column-rank equality system via
   `Cslib.LinearAlgebra.ratSolve`.
3. **Exact linear optimization (`lpMinimize`)**: reduces minimizing `cᵀ x` subject to `A x ≤ b`
   directly to a single `lpSolveFeasible` call on the strong-duality primal–dual system.

Polynomial-time Turing-machine certificates live in
`PaperLib.Optimization.LinearProgramming.EllipsoidComplexity`.

## Main definitions

* `PaperLib.Optimization.EllipsoidLP.lpFeasible`: exact boolean feasibility decider for integer
  systems `A x ≤ b`.
* `PaperLib.Optimization.EllipsoidLP.lpSolveFeasible`: exact rational feasible-point solver.
* `PaperLib.Optimization.EllipsoidLP.lpMinimize`: exact rational LP minimizer via strong duality.

## Main results

* `PaperLib.Optimization.EllipsoidLP.lpFeasible_eq_true_iff`,
  `PaperLib.Optimization.EllipsoidLP.lpFeasible_eq_true_iff_rat`: soundness and completeness of
  Khachiyan's ellipsoid feasibility test over `ℝ` and `ℚ`.
* `PaperLib.Optimization.EllipsoidLP.lpSolveFeasible_spec`: exact feasibility of the returned
  rational vector and completeness whenever `A x ≤ b` is feasible.
* `PaperLib.Optimization.EllipsoidLP.lpMinimize_spec`: exact feasibility and global optimality of
  the rational vector returned by `lpMinimize` whenever the LP is feasible and bounded below.

## References

* L. G. Khachiyan, *A polynomial algorithm in linear programming*, Doklady Akademii Nauk SSSR 244
  (1979), 1093–1096.
* M. Grötschel, L. Lovász, and A. Schrijver, *Geometric Algorithms and Combinatorial
  Optimization*, Springer, 1988, Chapter 3 & Section 6.5.
* A. Schrijver, *Theory of Linear and Integer Programming*, Wiley, 1986, Sections 10.1 & 13.4.
-/

public section

namespace PaperLib

namespace Optimization

namespace EllipsoidLP

open Finset Matrix
open Cslib.Complexity Cslib.LinearAlgebra
open PaperLib.Optimization.RationalEllipsoid

/-! ### 1. Bit-length parameters and Khachiyan perturbation bounds -/

/-- Maximum bit-size among all entries of `C` in columns `< n` and all right-hand sides (at least
`1`), so every coefficient and bound has absolute value at most `2 ^ maxCoeffBits n C`. -/
@[expose] def maxCoeffBits (n : ℕ) (C : List LinearInequality) : ℕ :=
  C.foldl (fun acc c =>
    let b1 := max acc c.bound.natAbs.size
    (List.range n).foldl (fun a j => max a (c.coeffs.getD j 0).natAbs.size) b1) 1

/-- Unary-bounded exponent `s₀` such that `2 ^ s₀` dominates the basic-solution bound of
`Matrix.exists_int_mulVec_le`. -/
@[expose] def solExp (n m b : ℕ) : ℕ :=
  (2 * n + m) * ((2 * n + m).size + m.size + 2 * b + 3) + 1

/-- Unary-bounded exponent `s₁` such that `2 ^ s₁` dominates the Farkas-certificate bound of
`Matrix.exists_int_farkas_certificate`. -/
@[expose] def farkasExp (n m b : ℕ) : ℕ :=
  m * (m.size + (n + 1).size + 2 * b + 3) + 1

/-- Separation oracle for the Khachiyan-perturbed polytope
`P_ε = { x ∈ ℝ^n | (∀ j, |x j| ≤ K0 + 1) ∧ A x ≤ b + ε · 1 }`. -/
@[expose] def lpPerturbedSep (n K0 : ℕ) (eps : ℚ) (C : List LinearInequality) (z : List ℚ) :
    Option (List ℚ) :=
  let bound : ℚ := (K0 + 1 : ℕ)
  match (List.range n).find? fun j => decide (bound < z.getD j 0) with
  | some j => some ((List.range n).map fun k => if k = j then (1 : ℚ) else 0)
  | none =>
      match (List.range n).find? fun j => decide (z.getD j 0 < -bound) with
      | some j => some ((List.range n).map fun k => if k = j then (-1 : ℚ) else 0)
      | none =>
          match C.find? fun c =>
              decide ((c.bound : ℚ) + eps <
                qDot n ((List.range n).map fun j => (c.coeffs.getD j 0 : ℚ)) z) with
          | some c => some ((List.range n).map fun j => (c.coeffs.getD j 0 : ℚ))
          | none => none

theorem lpPerturbedSep_eq_elim (n K0 : ℕ) (eps : ℚ) (C : List LinearInequality) (z : List ℚ) :
    lpPerturbedSep n K0 eps C z =
      ((List.range n).find? fun j => decide ((K0 : ℚ) + 1 < z.getD j 0)).elim
        (((List.range n).find? fun j => decide (z.getD j 0 + (K0 : ℚ) < -1)).elim
          ((C.find? fun c =>
            decide ((c.bound : ℚ) + eps <
              qDot n ((List.range n).map fun j => (c.coeffs.getD j 0 : ℚ)) z)).elim
            none (fun c => some ((List.range n).map fun j => (c.coeffs.getD j 0 : ℚ))))
          (fun j => some ((List.range n).map fun k => if k = j then (-1 : ℚ) else 0)))
        (fun j => some ((List.range n).map fun k => if k = j then (1 : ℚ) else 0)) := by
  unfold lpPerturbedSep
  have hfn1 : (fun x : ℕ => decide (((K0 + 1 : ℕ) : ℚ) < z.getD x 0)) =
      (fun x : ℕ => decide ((K0 : ℚ) + 1 < z.getD x 0)) := by
    funext x; push_cast; rfl
  have hfn2 : (fun x : ℕ => decide (z.getD x 0 < -((K0 + 1 : ℕ) : ℚ))) =
      (fun x : ℕ => decide (z.getD x 0 + (K0 : ℚ) < -1)) := by
    funext x
    exact Bool.eq_iff_iff.2 (by
      simp only [decide_eq_true_eq]; push_cast; constructor <;> intro h <;> linarith)
  simp only [hfn1, hfn2]
  cases (List.range n).find? fun j => decide ((K0 : ℚ) + 1 < z.getD j 0) with
  | some j => rfl
  | none =>
      cases (List.range n).find? fun j => decide (z.getD j 0 + (K0 : ℚ) < -1) with
      | some j => rfl
      | none =>
          cases C.find? fun c =>
            decide ((c.bound : ℚ) + eps <
              qDot n ((List.range n).map fun j => (c.coeffs.getD j 0 : ℚ)) z) <;> rfl

/-- Exact ellipsoid-based feasibility decision procedure for an integer system `C` in `n`
variables (`matrix C n *ᵥ x ≤ rhs C`). -/
@[expose] def lpFeasible (n : ℕ) (C : List LinearInequality) : Bool :=
  if n = 0 then
    C.all fun c => decide (0 ≤ c.bound)
  else
    let b := maxCoeffBits n C
    let m := C.length
    let K0 := 2 ^ solExp n m b
    let epsExp := farkasExp n m b + m.size + 2
    let eps : ℚ := 1 / (2 ^ epsExp : ℕ)
    let rExp := epsExp + n.size + b + 2
    let r : ℚ := 1 / (2 ^ rExp : ℕ)
    let R : ℚ := (n * (K0 + 1) : ℕ)
    (run (mkParams n r R []) (lpPerturbedSep n K0 eps C) (initState n R [])).isSome

@[simp]
theorem lpFeasible_zero (C : List LinearInequality) :
    lpFeasible 0 C = C.all fun c => decide (0 ≤ c.bound) := by
  simp [lpFeasible]

theorem lpFeasible_of_ne_zero {n : ℕ} (hn : n ≠ 0) (C : List LinearInequality) :
    lpFeasible n C =
      let b := maxCoeffBits n C
      let m := C.length
      let K0 := 2 ^ solExp n m b
      let epsExp := farkasExp n m b + m.size + 2
      let eps : ℚ := 1 / (2 ^ epsExp : ℕ)
      let rExp := epsExp + n.size + b + 2
      let r : ℚ := 1 / (2 ^ rExp : ℕ)
      let R : ℚ := (n * (K0 + 1) : ℕ)
      (run (mkParams n r R []) (lpPerturbedSep n K0 eps C) (initState n R [])).isSome := by
  simp [lpFeasible, hn]

private theorem foldl_max_ge_init {α : Type*} (f : α → ℕ) (l : List α) (init : ℕ) :
    init ≤ l.foldl (fun a x => max a (f x)) init := by
  induction l generalizing init with
  | nil => exact le_rfl
  | cons x xs ih =>
      rw [List.foldl_cons]
      exact (le_max_left init (f x)).trans (ih _)

private theorem foldl_max_ge_mem {α : Type*} (f : α → ℕ) {l : List α} {x : α} (hx : x ∈ l)
    (init : ℕ) : f x ≤ l.foldl (fun a y => max a (f y)) init := by
  induction l generalizing init with
  | nil => cases hx
  | cons y ys ih =>
      rw [List.foldl_cons]
      rcases List.mem_cons.mp hx with rfl | hys
      · exact (le_max_right init (f x)).trans (foldl_max_ge_init f ys _)
      · exact ih hys _

private theorem maxCoeffBits_ge_one (n : ℕ) (C : List LinearInequality) :
    1 ≤ maxCoeffBits n C := by
  have hstep : ∀ (l : List LinearInequality) (init : ℕ),
      init ≤ l.foldl (fun acc c =>
        let b1 := max acc c.bound.natAbs.size
        (List.range n).foldl (fun a j => max a (c.coeffs.getD j 0).natAbs.size) b1) init := by
    intro l
    induction l with
    | nil => intro init; exact le_rfl
    | cons c cs ih =>
        intro init
        rw [List.foldl_cons]
        have h1 : init ≤ max init c.bound.natAbs.size := le_max_left _ _
        have h2 := foldl_max_ge_init (fun j => (c.coeffs.getD j 0).natAbs.size) (List.range n)
          (max init c.bound.natAbs.size)
        exact h1.trans (h2.trans (ih _))
  exact hstep C 1

private theorem maxCoeffBits_bound_le {n : ℕ} {C : List LinearInequality} {c : LinearInequality}
    (hc : c ∈ C) :
    c.bound.natAbs.size ≤ maxCoeffBits n C ∧
      ∀ j < n, (c.coeffs.getD j 0).natAbs.size ≤ maxCoeffBits n C := by
  have hmono : ∀ (l : List LinearInequality) (init : ℕ),
      init ≤ l.foldl (fun acc c =>
        let b1 := max acc c.bound.natAbs.size
        (List.range n).foldl (fun a j => max a (c.coeffs.getD j 0).natAbs.size) b1) init := by
    intro l
    induction l with
    | nil => intro init; exact le_rfl
    | cons x xs ih =>
        intro init
        rw [List.foldl_cons]
        exact (le_max_left init x.bound.natAbs.size).trans
          ((foldl_max_ge_init _ _ _).trans (ih _))
  have hmem : ∀ (l : List LinearInequality) (init : ℕ), c ∈ l →
      c.bound.natAbs.size ≤ l.foldl (fun acc c =>
        let b1 := max acc c.bound.natAbs.size
        (List.range n).foldl (fun a j => max a (c.coeffs.getD j 0).natAbs.size) b1) init ∧
      ∀ j < n, (c.coeffs.getD j 0).natAbs.size ≤ l.foldl (fun acc c =>
        let b1 := max acc c.bound.natAbs.size
        (List.range n).foldl (fun a j => max a (c.coeffs.getD j 0).natAbs.size) b1) init := by
    intro l
    induction l with
    | nil => intro _ h; cases h
    | cons x xs ih =>
        intro init hxc
        rw [List.foldl_cons]
        rcases List.mem_cons.mp hxc with rfl | hxs
        · constructor
          · exact (le_max_right init c.bound.natAbs.size).trans
              ((foldl_max_ge_init _ _ _).trans (hmono xs _))
          · intro j hj
            exact (foldl_max_ge_mem (fun k => (c.coeffs.getD k 0).natAbs.size)
              (List.mem_range.mpr hj) _).trans (hmono xs _)
        · exact ih _ hxs
  exact hmem C 1 hc

private theorem abs_matrix_le_two_pow (n : ℕ) (C : List LinearInequality)
    (i : Fin C.length) (j : Fin n) :
    |LPFeasibility.matrix C n i j| ≤ ((2 ^ maxCoeffBits n C : ℕ) : ℤ) := by
  have hsz := (maxCoeffBits_bound_le (n := n) (List.getElem_mem i.2)).2 j.1 j.2
  have hlt : (C[i.1].coeffs.getD j.1 0).natAbs < 2 ^ maxCoeffBits n C :=
    (Nat.lt_size_self _).trans_le (Nat.pow_le_pow_right (by omega) hsz)
  simp only [LPFeasibility.matrix, Matrix.of_apply, Int.abs_eq_natAbs]
  exact_mod_cast hlt.le

private theorem abs_rhs_le_two_pow (n : ℕ) (C : List LinearInequality) (i : Fin C.length) :
    |LPFeasibility.rhs C i| ≤ ((2 ^ maxCoeffBits n C : ℕ) : ℤ) := by
  have hsz := (maxCoeffBits_bound_le (n := n) (List.getElem_mem i.2)).1
  have hlt : C[i.1].bound.natAbs < 2 ^ maxCoeffBits n C :=
    (Nat.lt_size_self _).trans_le (Nat.pow_le_pow_right (by omega) hsz)
  simp only [LPFeasibility.rhs, Int.abs_eq_natAbs]
  exact_mod_cast hlt.le

private theorem factorial_mul_pow_le_two_pow (k l b : ℕ) :
    k.factorial * (l * (2 ^ b + 1) ^ 2 + 1) ^ k ≤ 2 ^ (k * (k.size + l.size + 2 * b + 3) + 1) := by
  have hk1 : k.factorial ≤ 2 ^ (k * k.size) := by
    calc k.factorial ≤ k ^ k := Nat.factorial_le_pow k
      _ ≤ (2 ^ k.size) ^ k := Nat.pow_le_pow_left (Nat.lt_size_self k).le k
      _ = 2 ^ (k * k.size) := by rw [← pow_mul, Nat.mul_comm]
  have hbase : l * (2 ^ b + 1) ^ 2 + 1 ≤ 2 ^ (l.size + 2 * b + 3) := by
    have h2b1 : 2 ^ b + 1 ≤ 2 ^ (b + 1) := by
      have : 1 ≤ 2 ^ b := Nat.one_le_two_pow
      rw [pow_succ]; omega
    have hsq : (2 ^ b + 1) ^ 2 ≤ 2 ^ (2 * b + 2) := by
      calc (2 ^ b + 1) ^ 2 ≤ (2 ^ (b + 1)) ^ 2 := Nat.pow_le_pow_left h2b1 2
        _ = 2 ^ (2 * b + 2) := by rw [← pow_mul]; ring_nf
    have hl : l + 1 ≤ 2 ^ (l.size + 1) := by
      have h1 : l < 2 ^ l.size := Nat.lt_size_self l
      have h2 : 1 ≤ 2 ^ l.size := Nat.one_le_two_pow
      rw [pow_succ]; omega
    have h1 : 1 ≤ (2 ^ b + 1) ^ 2 := Nat.one_le_pow _ _ (Nat.succ_pos _)
    calc l * (2 ^ b + 1) ^ 2 + 1 ≤ (l + 1) * (2 ^ b + 1) ^ 2 := by nlinarith
      _ ≤ 2 ^ (l.size + 1) * 2 ^ (2 * b + 2) := Nat.mul_le_mul hl hsq
      _ = 2 ^ (l.size + 2 * b + 3) := by rw [← pow_add]; ring_nf
  have hpow : (l * (2 ^ b + 1) ^ 2 + 1) ^ k ≤ 2 ^ (k * (l.size + 2 * b + 3)) := by
    calc (l * (2 ^ b + 1) ^ 2 + 1) ^ k ≤ (2 ^ (l.size + 2 * b + 3)) ^ k :=
          Nat.pow_le_pow_left hbase k
      _ = 2 ^ (k * (l.size + 2 * b + 3)) := by rw [← pow_mul, Nat.mul_comm]
  calc k.factorial * (l * (2 ^ b + 1) ^ 2 + 1) ^ k
      ≤ 2 ^ (k * k.size) * 2 ^ (k * (l.size + 2 * b + 3)) := Nat.mul_le_mul hk1 hpow
    _ = 2 ^ (k * (k.size + l.size + 2 * b + 3)) := by rw [← pow_add]; congr 1; ring
    _ ≤ 2 ^ (k * (k.size + l.size + 2 * b + 3) + 1) := Nat.pow_le_pow_right (by omega) (by omega)

/-- Every feasible system `C` in `n` variables admits a rational solution in
`[-2 ^ solExp n C.length (maxCoeffBits n C), 2 ^ solExp n C.length (maxCoeffBits n C)]^n`. -/
theorem exists_bounded_rat_solution (n : ℕ) (C : List LinearInequality)
    (hfeas : ∃ x : Fin n → ℝ,
      (LPFeasibility.matrix C n).map (Int.cast : ℤ → ℝ) *ᵥ x ≤
        fun i => (LPFeasibility.rhs C i : ℝ)) :
    ∃ x : Fin n → ℚ,
      ((LPFeasibility.matrix C n).map (Int.cast : ℤ → ℚ) *ᵥ x ≤
        fun i => (LPFeasibility.rhs C i : ℚ)) ∧
      ∀ j : Fin n, |x j| ≤ ((2 ^ solExp n C.length (maxCoeffBits n C) : ℕ) : ℚ) := by
  obtain ⟨xR, hxR⟩ := hfeas
  obtain ⟨d, p, hd, hAp, -, hpN⟩ :=
    Matrix.exists_int_mulVec_le (abs_matrix_le_two_pow n C) (abs_rhs_le_two_pow n C) hxR
  simp only [Fintype.card_fin] at hpN
  have hK0 := factorial_mul_pow_le_two_pow (2 * n + C.length) C.length (maxCoeffBits n C)
  have hdQ : (0 : ℚ) < (d : ℚ) := by exact_mod_cast hd
  have hd1 : (1 : ℚ) ≤ (d : ℚ) := by exact_mod_cast hd
  refine ⟨fun j => (p j : ℚ) / (d : ℚ), fun i => ?_, fun j => ?_⟩
  · have hi := hAp i
    simp only [mulVec, dotProduct, Matrix.map_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢
    have hlhs :
        (∑ j : Fin n, (LPFeasibility.matrix C n i j : ℚ) * ((p j : ℚ) / (d : ℚ))) * (d : ℚ) =
        ((∑ j : Fin n, LPFeasibility.matrix C n i j * p j : ℤ) : ℚ) := by
      rw [Finset.sum_mul]
      push_cast
      exact Finset.sum_congr rfl fun j _ => by rw [mul_assoc, div_mul_cancel₀ _ hdQ.ne']
    have hrhs : ((∑ j : Fin n, LPFeasibility.matrix C n i j * p j : ℤ) : ℚ) ≤
        (LPFeasibility.rhs C i : ℚ) * (d : ℚ) := by
      rw [mul_comm]
      exact_mod_cast hi
    exact le_of_mul_le_mul_right (hlhs.trans_le hrhs) hdQ
  · rw [abs_div, abs_of_pos hdQ]
    have hpj : |(p j : ℚ)| ≤ ((2 ^ solExp n C.length (maxCoeffBits n C) : ℕ) : ℚ) := by
      have h1 : |p j| ≤ ((2 ^ solExp n C.length (maxCoeffBits n C) : ℕ) : ℤ) :=
        (hpN j).trans (by exact_mod_cast hK0)
      exact_mod_cast h1
    exact (div_le_self (abs_nonneg _) hd1).trans hpj

private theorem qDot_intRow_cast (n : ℕ) (coeffs : List ℤ) (z : List ℚ) :
    (qDot n ((List.range n).map fun j => (coeffs.getD j 0 : ℚ)) z : ℝ) =
      toVec n ((List.range n).map fun j => (coeffs.getD j 0 : ℚ)) ⬝ᵥ toVec n z :=
  toVec_qDot n _ z

private theorem list_getD_map_range {α : Type*} (f : ℕ → α) (d : α) {n j : ℕ} (hj : j < n) :
    ((List.range n).map f).getD j d = f j := by
  rw [List.getD_eq_getElem _ _ (by simp [hj]), List.getElem_map, List.getElem_range]

private theorem toVec_intRow_apply (n : ℕ) (coeffs : List ℤ) (j : Fin n) :
    toVec n ((List.range n).map fun k => (coeffs.getD k 0 : ℚ)) j = (coeffs.getD j.1 0 : ℝ) := by
  rw [toVec_apply, list_getD_map_range _ 0 j.2]
  simp

private theorem lpPerturbedSep_spec (n K0 : ℕ) (eps : ℚ) (C : List LinearInequality) :
    let P : Set (Fin n → ℝ) :=
      {x | (∀ j : Fin n, -(K0 + 1 : ℝ) ≤ x j ∧ x j ≤ (K0 + 1 : ℝ)) ∧
        ∀ i : Fin C.length,
          ((LPFeasibility.matrix C n).map (Int.cast : ℤ → ℝ) *ᵥ x) i ≤
            (LPFeasibility.rhs C i : ℝ) + (eps : ℝ)}
    IsGeneralizedSepOracle n P (lpPerturbedSep n K0 eps C) ∧
      ∀ z : List ℚ, lpPerturbedSep n K0 eps C z = none → toVec n z ∈ P := by
  intro P
  have hunit : ∀ (j : Fin n) (s : ℚ) (x : Fin n → ℝ),
      toVec n ((List.range n).map fun k => if k = j.1 then s else 0) ⬝ᵥ x = (s : ℝ) * x j := by
    intro j s x
    simp only [dotProduct]
    rw [Finset.sum_eq_single j]
    · rw [toVec_apply, list_getD_map_range _ 0 j.2]; simp
    · intro k _ hkj
      rw [toVec_apply, list_getD_map_range _ 0 k.2]
      have hne : k.1 ≠ j.1 := fun h => hkj (Fin.ext h)
      simp [hne]
    · intro hm; exact (hm (Finset.mem_univ j)).elim
  have hunit_ne : ∀ (j : Fin n) (s : ℚ), s ≠ 0 →
      toVec n ((List.range n).map fun k => if k = j.1 then s else 0) ≠ 0 := by
    intro j s hs h0
    have := congrFun h0 j
    rw [toVec_apply, list_getD_map_range _ 0 j.2] at this
    simp [hs] at this
  constructor
  · rw [isGeneralizedSepOracle_iff]
    intro z a hsep
    dsimp only [lpPerturbedSep] at hsep
    split at hsep
    · rename_i j hj
      have hj_lt : j < n := List.mem_range.mp (List.mem_of_find?_eq_some hj)
      have hj_gt : ((K0 + 1 : ℕ) : ℚ) < z.getD j 0 := by simpa using List.find?_some hj
      obtain rfl := Option.some.inj hsep
      refine ⟨fun h0 => (hunit_ne ⟨j, hj_lt⟩ 1 one_ne_zero h0).elim, fun _ x hx => ?_⟩
      rw [hunit ⟨j, hj_lt⟩ 1 x, hunit ⟨j, hj_lt⟩ 1 (toVec n z)]
      simp only [Rat.cast_one, one_mul, toVec_apply]
      have hle := (hx.1 ⟨j, hj_lt⟩).2
      have hgt : (K0 + 1 : ℝ) < (z.getD j 0 : ℝ) := by exact_mod_cast hj_gt
      linarith
    · split at hsep
      · rename_i j hj
        have hj_lt : j < n := List.mem_range.mp (List.mem_of_find?_eq_some hj)
        have hj_lt' : z.getD j 0 < -((K0 + 1 : ℕ) : ℚ) := by simpa using List.find?_some hj
        obtain rfl := Option.some.inj hsep
        refine ⟨fun h0 => (hunit_ne ⟨j, hj_lt⟩ (-1) (by norm_num) h0).elim, fun _ x hx => ?_⟩
        rw [hunit ⟨j, hj_lt⟩ (-1) x, hunit ⟨j, hj_lt⟩ (-1) (toVec n z)]
        simp only [Rat.cast_neg, Rat.cast_one, neg_mul, one_mul, toVec_apply]
        have hge := (hx.1 ⟨j, hj_lt⟩).1
        have hlt' : (z.getD j 0 : ℝ) < -(K0 + 1 : ℝ) := by exact_mod_cast hj_lt'
        linarith
      · split at hsep
        · rename_i c hc
          have hc_mem : c ∈ C := List.mem_of_find?_eq_some hc
          have hc_gt : (c.bound : ℚ) + eps <
              qDot n ((List.range n).map fun j => (c.coeffs.getD j 0 : ℚ)) z := by
            simpa using List.find?_some hc
          obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hc_mem
          obtain rfl := Option.some.inj hsep
          have hc_gtR : (C[idx].bound : ℝ) + (eps : ℝ) <
              toVec n ((List.range n).map fun j => (C[idx].coeffs.getD j 0 : ℚ)) ⬝ᵥ toVec n z := by
            rw [← qDot_intRow_cast]
            exact_mod_cast hc_gt
          have hrow_eq : ∀ x : Fin n → ℝ,
              toVec n ((List.range n).map fun j => (C[idx].coeffs.getD j 0 : ℚ)) ⬝ᵥ x =
              ((LPFeasibility.matrix C n).map (Int.cast : ℤ → ℝ) *ᵥ x) ⟨idx, hidx⟩ := fun x => by
            simp only [mulVec, dotProduct, Matrix.map_apply, LPFeasibility.matrix, Matrix.of_apply]
            exact Finset.sum_congr rfl fun j _ => by rw [toVec_intRow_apply]
          refine ⟨fun h0 => ?_, fun _ x hx => ?_⟩
          · rw [Set.eq_empty_iff_forall_notMem]
            intro x hx
            have hle := hx.2 ⟨idx, hidx⟩
            rw [← hrow_eq x, h0, zero_dotProduct] at hle
            rw [h0, zero_dotProduct] at hc_gtR
            simp only [LPFeasibility.rhs] at hle
            linarith
          · rw [hrow_eq x]
            exact (hx.2 ⟨idx, hidx⟩).trans_lt hc_gtR
        · cases hsep
  · intro z hnone
    dsimp only [lpPerturbedSep] at hnone
    split at hnone
    · cases hnone
    · rename_i hno1
      split at hnone
      · cases hnone
      · rename_i hno2
        split at hnone
        · cases hnone
        · rename_i hno3
          refine ⟨fun j => ⟨?_, ?_⟩, fun i => ?_⟩
          · have h2 := List.find?_eq_none.mp hno2 j.1 (List.mem_range.mpr j.2)
            simp only [decide_eq_true_eq, not_lt] at h2
            rw [toVec_apply]
            exact_mod_cast h2
          · have h1 := List.find?_eq_none.mp hno1 j.1 (List.mem_range.mpr j.2)
            simp only [decide_eq_true_eq, not_lt] at h1
            rw [toVec_apply]
            exact_mod_cast h1
          · have h3 := List.find?_eq_none.mp hno3 C[i.1] (List.getElem_mem i.2)
            simp only [decide_eq_true_eq, not_lt] at h3
            have h3R : toVec n ((List.range n).map fun j => (C[i.1].coeffs.getD j 0 : ℚ)) ⬝ᵥ
                toVec n z ≤ (C[i.1].bound : ℝ) + (eps : ℝ) := by
              rw [← qDot_intRow_cast]
              exact_mod_cast h3
            refine le_trans ?_ h3R
            simp only [mulVec, dotProduct, Matrix.map_apply, LPFeasibility.matrix, Matrix.of_apply]
            exact le_of_eq (Finset.sum_congr rfl fun j _ => by rw [toVec_intRow_apply])

/-- **Soundness and completeness of Khachiyan's ellipsoid feasibility test over `ℝ`**:
`lpFeasible n C = true` iff `matrix C n *ᵥ x ≤ rhs C` has a real solution. -/
theorem lpFeasible_eq_true_iff (n : ℕ) (C : List LinearInequality) :
    lpFeasible n C = true ↔
      ∃ x : Fin n → ℝ,
        (LPFeasibility.matrix C n).map (Int.cast : ℤ → ℝ) *ᵥ x ≤
          fun i => (LPFeasibility.rhs C i : ℝ) := by
  by_cases hn0 : n = 0
  · subst hn0
    simp only [lpFeasible, ↓reduceIte, List.all_eq_true, decide_eq_true_eq]
    constructor
    · intro h
      refine ⟨Fin.elim0, fun i => ?_⟩
      simp only [mulVec, dotProduct, Fin.sum_univ_zero, LPFeasibility.rhs]
      exact_mod_cast h C[i.1] (List.getElem_mem i.2)
    · rintro ⟨_, hx⟩ c hc
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc
      have h := hx ⟨i, hi⟩
      simp only [mulVec, dotProduct, Fin.sum_univ_zero, LPFeasibility.rhs] at h
      exact_mod_cast h
  · have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn0
    simp only [lpFeasible, hn0, ↓reduceIte]
    set b := maxCoeffBits n C
    set m := C.length
    set K0 := 2 ^ solExp n m b
    set epsExp := farkasExp n m b + m.size + 2
    set eps : ℚ := 1 / (2 ^ epsExp : ℕ)
    set rExp := epsExp + n.size + b + 2
    set r : ℚ := 1 / (2 ^ rExp : ℕ)
    set R : ℚ := ((n * (K0 + 1) : ℕ) : ℚ)
    obtain ⟨hsep, hnone⟩ := lpPerturbedSep_spec n K0 eps C
    constructor
    · intro hisSome
      obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp hisSome
      have hacc := run_eq_some_spec _ _ _ rfl hz
      have hzP := hnone z hacc
      by_contra hinfeas
      obtain ⟨y, hy0, hyA, hyb, hyK⟩ :=
        Matrix.exists_int_farkas_certificate (K := ℝ) (abs_matrix_le_two_pow n C)
          (abs_rhs_le_two_pow n C) hinfeas
      simp only [Fintype.card_fin] at hyK
      have hK1 := factorial_mul_pow_le_two_pow m (n + 1) b
      have hy_le : ∀ i : Fin m, (y i : ℝ) ≤ ((2 ^ farkasExp n m b : ℕ) : ℝ) := fun i => by
        have h1 : y i ≤ ((2 ^ farkasExp n m b : ℕ) : ℤ) :=
          (hyK i).trans (by exact_mod_cast hK1)
        exact_mod_cast h1
      have hsum_y : (∑ i : Fin m, (y i : ℝ)) * (eps : ℝ) < 1 := by
        have hsum_le : ∑ i : Fin m, (y i : ℝ) ≤ (m : ℝ) * ((2 ^ farkasExp n m b : ℕ) : ℝ) := by
          calc ∑ i : Fin m, (y i : ℝ)
              ≤ ∑ _i : Fin m, ((2 ^ farkasExp n m b : ℕ) : ℝ) := Finset.sum_le_sum fun i _ =>
                hy_le i
            _ = (m : ℝ) * ((2 ^ farkasExp n m b : ℕ) : ℝ) := by simp
        have hm_lt : (m : ℝ) < ((2 ^ m.size : ℕ) : ℝ) := by exact_mod_cast Nat.lt_size_self m
        have heps_eq : (eps : ℝ) = 1 / ((2 ^ epsExp : ℕ) : ℝ) := by simp [eps]
        rw [heps_eq]
        have hden_pos : (0 : ℝ) < ((2 ^ epsExp : ℕ) : ℝ) := by positivity
        rw [mul_one_div, div_lt_one hden_pos]
        have hpow_eq : ((2 ^ epsExp : ℕ) : ℝ) =
            ((2 ^ m.size : ℕ) : ℝ) * ((2 ^ farkasExp n m b : ℕ) : ℝ) * 4 := by
          dsimp [epsExp]; rw [pow_add, pow_add]; push_cast; ring
        rw [hpow_eq]
        have h1 : (m : ℝ) * ((2 ^ farkasExp n m b : ℕ) : ℝ) <
            ((2 ^ m.size : ℕ) : ℝ) * ((2 ^ farkasExp n m b : ℕ) : ℝ) :=
          mul_lt_mul_of_pos_right hm_lt (by positivity)
        nlinarith [show (0 : ℝ) < ((2 ^ m.size : ℕ) : ℝ) * ((2 ^ farkasExp n m b : ℕ) : ℝ) by
          positivity]
      have hyb_le : ((y ⬝ᵥ LPFeasibility.rhs C : ℤ) : ℝ) ≤ -1 := by
        have : y ⬝ᵥ LPFeasibility.rhs C ≤ -1 := by omega
        exact_mod_cast this
      have h0 : (0 : ℝ) ≤
          ((y ⬝ᵥ LPFeasibility.rhs C : ℤ) : ℝ) + (∑ i : Fin m, (y i : ℝ)) * (eps : ℝ) := by
        have hzero : (fun i => (y i : ℝ)) ⬝ᵥ
            ((LPFeasibility.matrix C n).map (Int.cast : ℤ → ℝ) *ᵥ toVec n z) = 0 := by
          rw [dotProduct_mulVec]
          have hv : (fun i => (y i : ℝ)) ᵥ* (LPFeasibility.matrix C n).map (Int.cast : ℤ → ℝ) =
              0 := by
            ext j
            have hj := congrFun hyA j
            simp only [vecMul, dotProduct, Matrix.map_apply, Pi.zero_apply] at hj ⊢
            exact_mod_cast hj
          rw [hv, zero_dotProduct]
        have hle : (fun i => (y i : ℝ)) ⬝ᵥ
            ((LPFeasibility.matrix C n).map (Int.cast : ℤ → ℝ) *ᵥ toVec n z) ≤
            (fun i => (y i : ℝ)) ⬝ᵥ (fun i => (LPFeasibility.rhs C i : ℝ) + (eps : ℝ)) :=
          Finset.sum_le_sum fun i _ =>
            mul_le_mul_of_nonneg_left (hzP.2 i) (by
              dsimp only
              have h0 : (0 : ℤ) ≤ y i := hy0 i
              exact_mod_cast h0)
        rw [hzero] at hle
        refine hle.trans_eq ?_
        simp only [dotProduct, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
        congr 1
        push_cast; rfl
      linarith
    · intro hfeas
      obtain ⟨xQ, hxQ, hxb⟩ := exists_bounded_rat_solution n C hfeas
      let xR : Fin n → ℝ := fun j => (xQ j : ℝ)
      have hxR_feas : (LPFeasibility.matrix C n).map (Int.cast : ℤ → ℝ) *ᵥ xR ≤
          fun i => (LPFeasibility.rhs C i : ℝ) := fun i => by
        have hi := hxQ i
        simp only [mulVec, dotProduct, Matrix.map_apply, xR] at hi ⊢
        exact_mod_cast hi
      have hxR_bd : ∀ j : Fin n, |xR j| ≤ (K0 : ℝ) := fun j => by
        simpa [xR, K0] using (show |(xQ j : ℝ)| ≤ ((2 ^ solExp n m b : ℕ) : ℝ) by
          exact_mod_cast hxb j)
      have hr_pos : (0 : ℚ) < r := by dsimp [r]; positivity
      have hr_le_one : (r : ℝ) ≤ 1 := by
        have : (r : ℚ) ≤ 1 :=
          div_le_one_of_le₀ (by exact_mod_cast Nat.one_le_two_pow) (by positivity)
        exact_mod_cast this
      have hR_ge_one : (1 : ℚ) ≤ R := by
        have : 1 ≤ n * (K0 + 1) := Nat.mul_pos hn1 (Nat.succ_pos _)
        dsimp only [R]
        exact_mod_cast this
      have hr_le_R : r ≤ R := (by exact_mod_cast hr_le_one : r ≤ 1).trans hR_ge_one
      have hball : {x : Fin n → ℝ | (x - xR) ⬝ᵥ (x - xR) ≤ (r : ℝ) ^ 2} ⊆
          {x | (∀ j : Fin n, -(K0 + 1 : ℝ) ≤ x j ∧ x j ≤ (K0 + 1 : ℝ)) ∧
            ∀ i : Fin m,
              ((LPFeasibility.matrix C n).map (Int.cast : ℤ → ℝ) *ᵥ x) i ≤
                (LPFeasibility.rhs C i : ℝ) + (eps : ℝ)} := by
        intro x hx
        have hcomp : ∀ j : Fin n, |x j - xR j| ≤ (r : ℝ) := fun j => by
          have hsq : (x j - xR j) ^ 2 ≤ (r : ℝ) ^ 2 := by
            have h1 : (x j - xR j) ^ 2 ≤ (x - xR) ⬝ᵥ (x - xR) := by
              simpa [dotProduct, sq] using Finset.single_le_sum
                (fun k _ => mul_self_nonneg (x k - xR k)) (Finset.mem_univ j)
            exact h1.trans hx
          rw [← sq_abs] at hsq
          nlinarith [abs_nonneg (x j - xR j), show (0 : ℝ) < (r : ℝ) by exact_mod_cast hr_pos]
        refine ⟨fun j => ?_, fun i => ?_⟩
        · have h1 := abs_le.mp (hcomp j)
          have h2 := abs_le.mp (hxR_bd j)
          constructor <;> linarith
        · have hdiff :
              ((LPFeasibility.matrix C n).map (Int.cast : ℤ → ℝ) *ᵥ x) i -
              ((LPFeasibility.matrix C n).map (Int.cast : ℤ → ℝ) *ᵥ xR) i ≤ (eps : ℝ) := by
            have hlin : ((LPFeasibility.matrix C n).map (Int.cast : ℤ → ℝ) *ᵥ x) i -
                ((LPFeasibility.matrix C n).map (Int.cast : ℤ → ℝ) *ᵥ xR) i =
                ∑ j : Fin n, (LPFeasibility.matrix C n i j : ℝ) * (x j - xR j) := by
              simp only [mulVec, dotProduct, Matrix.map_apply, ← Finset.sum_sub_distrib, mul_sub]
            rw [hlin]
            calc ∑ j : Fin n, (LPFeasibility.matrix C n i j : ℝ) * (x j - xR j)
                ≤ ∑ j : Fin n, |(LPFeasibility.matrix C n i j : ℝ) * (x j - xR j)| :=
                  Finset.sum_le_sum fun _ _ => le_abs_self _
              _ ≤ ∑ _j : Fin n, ((2 ^ b : ℕ) : ℝ) * (r : ℝ) := by
                  refine Finset.sum_le_sum fun j _ => ?_
                  rw [abs_mul]
                  have hab : |(LPFeasibility.matrix C n i j : ℝ)| ≤ ((2 ^ b : ℕ) : ℝ) := by
                    exact_mod_cast abs_matrix_le_two_pow n C i j
                  exact mul_le_mul hab (hcomp j) (abs_nonneg _) (by positivity)
              _ = (n : ℝ) * ((2 ^ b : ℕ) : ℝ) * (r : ℝ) := by simp [mul_assoc]
              _ ≤ (eps : ℝ) := by
                  have hn_lt : (n : ℝ) ≤ ((2 ^ n.size : ℕ) : ℝ) := by
                    exact_mod_cast (Nat.lt_size_self n).le
                  have heps_eq : (eps : ℝ) = 1 / ((2 ^ epsExp : ℕ) : ℝ) := by simp [eps]
                  have hr_eq : (r : ℝ) = 1 / ((2 ^ rExp : ℕ) : ℝ) := by simp [r]
                  rw [heps_eq, hr_eq]
                  have hpow : ((2 ^ rExp : ℕ) : ℝ) =
                      ((2 ^ epsExp : ℕ) : ℝ) * ((2 ^ n.size : ℕ) : ℝ) * ((2 ^ b : ℕ) : ℝ) * 4 := by
                    dsimp [rExp]; rw [pow_add, pow_add, pow_add]; push_cast; ring
                  rw [hpow, mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
                  have h1 : (n : ℝ) * ((2 ^ b : ℕ) : ℝ) ≤
                      ((2 ^ n.size : ℕ) : ℝ) * ((2 ^ b : ℕ) : ℝ) :=
                    mul_le_mul_of_nonneg_right hn_lt (by positivity)
                  nlinarith [show (0 : ℝ) < ((2 ^ epsExp : ℕ) : ℝ) by positivity,
                    show (0 : ℝ) < ((2 ^ n.size : ℕ) : ℝ) * ((2 ^ b : ℕ) : ℝ) by positivity]
          linarith [hxR_feas i]
      have hcont :
          {x : Fin n → ℝ | (∀ j : Fin n, -(K0 + 1 : ℝ) ≤ x j ∧ x j ≤ (K0 + 1 : ℝ)) ∧
            ∀ i : Fin m,
              ((LPFeasibility.matrix C n).map (Int.cast : ℤ → ℝ) *ᵥ x) i ≤
                (LPFeasibility.rhs C i : ℝ) + (eps : ℝ)} ⊆
          {x | (x - toVec n []) ⬝ᵥ (x - toVec n []) ≤ (R : ℝ) ^ 2} := by
        intro x hx
        rw [Set.mem_ofPred_eq, toVec_nil, sub_zero]
        have hR_eq : (R : ℝ) = (n : ℝ) * ((K0 : ℝ) + 1) := by dsimp [R]; push_cast; ring
        rw [hR_eq]
        calc x ⬝ᵥ x = ∑ j : Fin n, (x j) ^ 2 := by simp [dotProduct, sq]
          _ ≤ ∑ _j : Fin n, ((K0 : ℝ) + 1) ^ 2 := Finset.sum_le_sum fun j _ => by
                have h1 := hx.1 j
                nlinarith [show (0 : ℝ) ≤ (K0 : ℝ) + 1 by positivity]
          _ = (n : ℝ) * ((K0 : ℝ) + 1) ^ 2 := by simp
          _ ≤ ((n : ℝ) * ((K0 : ℝ) + 1)) ^ 2 := by
                have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
                nlinarith [sq_nonneg ((K0 : ℝ) + 1)]
      obtain ⟨z, hz, _⟩ := finds_point_of_ball_subset hn1 hr_pos hr_le_R hsep hball hcont
      exact Option.isSome_iff_exists.mpr ⟨z, hz⟩

/-- Soundness and completeness of `lpFeasible` over `ℚ`. -/
theorem lpFeasible_eq_true_iff_rat (n : ℕ) (C : List LinearInequality) :
    lpFeasible n C = true ↔
      ∃ x : Fin n → ℚ,
        (LPFeasibility.matrix C n).map (Int.cast : ℤ → ℚ) *ᵥ x ≤
          fun i => (LPFeasibility.rhs C i : ℚ) := by
  rw [lpFeasible_eq_true_iff]
  constructor
  · intro h
    obtain ⟨x, hx, _⟩ := exists_bounded_rat_solution n C h
    exact ⟨x, hx⟩
  · rintro ⟨x, hx⟩
    refine ⟨fun j => (x j : ℝ), fun i => ?_⟩
    have hi := hx i
    simp only [mulVec, dotProduct, Matrix.map_apply] at hi ⊢
    exact_mod_cast hi

/-! ### 2. Exact feasible point extraction via iterative tightening and Bareiss elimination -/

/-- Unit row of length `n` with `v` at index `j` and `0` elsewhere. -/
@[expose] def unitRow (n j : ℕ) (v : ℤ) : List ℤ :=
  (List.range n).map fun k => if k = j then v else 0

@[simp]
theorem unitRow_length (n j : ℕ) (v : ℤ) : (unitRow n j v).length = n := by
  simp [unitRow]

theorem unitRow_getD_of_lt (n j : ℕ) (v : ℤ) {k : ℕ} (hk : k < n) :
    (unitRow n j v).getD k 0 = if k = j then v else 0 := by
  rw [unitRow, List.getD_eq_getElem _ _ (by simp [hk]), List.getElem_map, List.getElem_range]

/-- Box constraints `-K0 ≤ x j ≤ K0` for all `j < n`. -/
@[expose] def boxConstraints (n K0 : ℕ) : List LinearInequality :=
  (List.range n).flatMap fun j =>
    [⟨unitRow n j 1, (K0 : ℤ)⟩, ⟨unitRow n j (-1), (K0 : ℤ)⟩]

/-- Negated inequality `-aᵀ x ≤ -b` forcing `aᵀ x = b` alongside `aᵀ x ≤ b`. -/
@[expose] def negIneq (c : LinearInequality) : LinearInequality :=
  ⟨c.coeffs.map (-·), -c.bound⟩

@[simp]
theorem negIneq_coeffs (c : LinearInequality) : (negIneq c).coeffs = c.coeffs.map (-·) := by
  simp [negIneq]

@[simp]
theorem negIneq_bound (c : LinearInequality) : (negIneq c).bound = -c.bound := by
  simp [negIneq]

/-- Iteratively tighten every inequality in `boxC` to equality whenever feasibility is preserved,
returning `(finalInequalities, tightenedEqualities)`. -/
@[expose] def tightenLoop (n : ℕ) (boxC : List LinearInequality) :
    List LinearInequality × List LinearInequality :=
  boxC.foldl
    (fun st c =>
      let trial := negIneq c :: st.1
      if lpFeasible n trial then (trial, c :: st.2) else st)
    (boxC, [])

/-- Convert a list of tightened inequalities into a `LinearSystemInput` for `ratSolve`. -/
@[expose] def eqsToLinearSystem (n : ℕ) (eqs : List LinearInequality) : LinearSystemInput :=
  ⟨⟨eqs.length, n, eqs.map fun c => (List.range n).map fun j => (c.coeffs.getD j 0 : ℚ)⟩,
   eqs.map fun c => (c.bound : ℚ)⟩

/-- Exact rational feasible-point solver for an integer inequality system `C` in `n` variables. -/
@[expose] def lpSolveFeasible (n : ℕ) (C : List LinearInequality) : Option (List ℚ) :=
  if n = 0 then
    if lpFeasible 0 C then some [] else none
  else if !lpFeasible n C then
    none
  else
    let K0 := 2 ^ solExp n C.length (maxCoeffBits n C)
    let boxC := C ++ boxConstraints n K0
    let eqs := (tightenLoop n boxC).2
    (ratSolve (eqsToLinearSystem n eqs)).solution

@[simp]
theorem lpSolveFeasible_zero (C : List LinearInequality) :
    lpSolveFeasible 0 C = if lpFeasible 0 C then some [] else none := by
  simp [lpSolveFeasible]

theorem lpSolveFeasible_of_ne_zero {n : ℕ} (hn : n ≠ 0) (C : List LinearInequality) :
    lpSolveFeasible n C =
      if !lpFeasible n C then none
      else
        let K0 := 2 ^ solExp n C.length (maxCoeffBits n C)
        (ratSolve (eqsToLinearSystem n (tightenLoop n (C ++ boxConstraints n K0)).2)).solution := by
  simp [lpSolveFeasible, hn]

/-- Convenience dot product of a single `LinearInequality` with a rational vector `x : Fin n → ℚ`.
-/
private def evalIneq (n : ℕ) (c : LinearInequality) (x : Fin n → ℚ) : ℚ :=
  ∑ j : Fin n, (c.coeffs.getD j.1 0 : ℚ) * x j

private theorem evalIneq_negIneq (n : ℕ) (c : LinearInequality) (x : Fin n → ℚ) :
    evalIneq n (negIneq c) x = -evalIneq n c x := by
  simp only [evalIneq, negIneq, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hj : j.1 < c.coeffs.length
  · rw [List.getD_eq_getElem _ _ (by simp [hj]), List.getElem_map,
      List.getD_eq_getElem _ _ hj]
    push_cast; ring
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by omega)]
    simp

private theorem evalIneq_add (n : ℕ) (c : LinearInequality) (x y : Fin n → ℚ) :
    evalIneq n c (x + y) = evalIneq n c x + evalIneq n c y := by
  simp only [evalIneq, Pi.add_apply, mul_add, Finset.sum_add_distrib]

private theorem evalIneq_smul (n : ℕ) (c : LinearInequality) (t : ℚ) (x : Fin n → ℚ) :
    evalIneq n c (t • x) = t * evalIneq n c x := by
  simp only [evalIneq, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

private theorem evalIneq_unitRow (n : ℕ) (j : Fin n) (v : ℤ) (b : ℤ) (x : Fin n → ℚ) :
    evalIneq n ⟨unitRow n j.1 v, b⟩ x = (v : ℚ) * x j := by
  simp only [evalIneq, unitRow]
  rw [Finset.sum_eq_single j]
  · rw [list_getD_map_range _ 0 j.2]; simp
  · intro k _ hkj
    rw [list_getD_map_range _ 0 k.2]
    have hne : k.1 ≠ j.1 := fun h => hkj (Fin.ext h)
    simp [hne]
  · intro hm; exact (hm (Finset.mem_univ j)).elim

private theorem satSys_iff_matrix (n : ℕ) (C : List LinearInequality) (x : Fin n → ℚ) :
    (∀ c ∈ C, evalIneq n c x ≤ (c.bound : ℚ)) ↔
      (LPFeasibility.matrix C n).map (Int.cast : ℤ → ℚ) *ᵥ x ≤
        fun i => (LPFeasibility.rhs C i : ℚ) := by
  constructor
  · intro h i
    exact h C[i.1] (List.getElem_mem i.2)
  · intro h c hc
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc
    exact h ⟨i, hi⟩

private theorem eqsToLinearSystem_mulVec (n : ℕ) (eqs : List LinearInequality) (x : Fin n → ℚ)
    (i : Fin eqs.length) :
    ((eqsToLinearSystem n eqs).matrix.toMatrix *ᵥ x) i = evalIneq n eqs[i.1] x := by
  simp only [mulVec, dotProduct, evalIneq, Cslib.RowTable.toMatrix_apply, Cslib.RowTable.entry,
    eqsToLinearSystem]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hrow :
      (eqs.map fun c => (List.range n).map fun k => (c.coeffs.getD k 0 : ℚ)).getD i.1 [] =
        (List.range n).map fun k => (eqs[i.1].coeffs.getD k 0 : ℚ) := by
    rw [List.getD_eq_getElem _ _ (by simp [i.2]), List.getElem_map]
  simp only [hrow]
  rw [list_getD_map_range _ 0 j.2]

private theorem eqsToLinearSystem_rhs (n : ℕ) (eqs : List LinearInequality) (i : Fin eqs.length) :
    (eqsToLinearSystem n eqs).rhs.getD i.1 0 = (eqs[i.1].bound : ℚ) := by
  simp only [eqsToLinearSystem]
  rw [List.getD_eq_getElem _ _ (by simp [i.2]), List.getElem_map]

private theorem tightenLoop_step_mono (n : ℕ) (l : List LinearInequality)
    (s : List LinearInequality × List LinearInequality) (c : LinearInequality)
    (hc : c ∈ s.2) :
    c ∈ (l.foldl
      (fun st d =>
        let trial := negIneq d :: st.1
        if lpFeasible n trial then (trial, d :: st.2) else st) s).2 := by
  induction l generalizing s with
  | nil => exact hc
  | cons y ys ihy =>
      rw [List.foldl_cons]
      refine ihy _ ?_
      dsimp only
      split_ifs
      · exact List.mem_cons_of_mem _ hc
      · exact hc

private theorem tightenLoop_inv (n : ℕ) (boxC pref : List LinearInequality)
    (init : List LinearInequality × List LinearInequality)
    (hf : ∃ x : Fin n → ℚ, ∀ c ∈ init.1, evalIneq n c x ≤ (c.bound : ℚ))
    (hbox_init : ∀ c ∈ boxC, c ∈ init.1)
    (hsub : ∀ c ∈ init.1, c ∈ boxC ∨ ∃ c' ∈ init.2, c = negIneq c')
    (heq : ∀ c ∈ init.2, c ∈ boxC ∧ negIneq c ∈ init.1)
    (hpref : ∀ c ∈ pref, c ∈ boxC) :
    let res := pref.foldl
      (fun st c =>
        let trial := negIneq c :: st.1
        if lpFeasible n trial then (trial, c :: st.2) else st) init
    (∃ x : Fin n → ℚ, ∀ c ∈ res.1, evalIneq n c x ≤ (c.bound : ℚ)) ∧
    (∀ c ∈ init.1, c ∈ res.1) ∧
    (∀ c ∈ res.1, c ∈ boxC ∨ ∃ c' ∈ res.2, c = negIneq c') ∧
    (∀ c ∈ res.2, c ∈ boxC ∧ negIneq c ∈ res.1) ∧
    (∀ c ∈ pref, c ∉ res.2 →
      ∀ x : Fin n → ℚ, (∀ d ∈ res.1, evalIneq n d x ≤ (d.bound : ℚ)) →
        evalIneq n c x < (c.bound : ℚ)) := by
  induction pref generalizing init with
  | nil =>
      exact ⟨hf, fun _ h => h, hsub, heq, fun _ h => by cases h⟩
  | cons c cs ih =>
      dsimp only
      rw [List.foldl_cons]
      set stepInit : List LinearInequality × List LinearInequality :=
        if lpFeasible n (negIneq c :: init.1) then (negIneq c :: init.1, c :: init.2) else init
      have hcBox : c ∈ boxC := hpref c List.mem_cons_self
      have hcsBox : ∀ d ∈ cs, d ∈ boxC := fun d hd => hpref d (List.mem_cons_of_mem _ hd)
      have hstep_sub : ∀ d ∈ init.1, d ∈ stepInit.1 := by
        dsimp only [stepInit]
        split_ifs
        · intro d hd; exact List.mem_cons_of_mem _ hd
        · intro d hd; exact hd
      have hstep_feas : ∃ x : Fin n → ℚ, ∀ d ∈ stepInit.1,
          evalIneq n d x ≤ (d.bound : ℚ) := by
        dsimp only [stepInit]
        split_ifs with ht
        · obtain ⟨x, hx⟩ := (lpFeasible_eq_true_iff_rat n (negIneq c :: init.1)).mp ht
          exact ⟨x, (satSys_iff_matrix n _ x).mpr hx⟩
        · exact hf
      have hstep_in : ∀ d ∈ stepInit.1,
          d ∈ boxC ∨ ∃ c' ∈ stepInit.2, d = negIneq c' := by
        dsimp only [stepInit]
        split_ifs
        · intro d hd
          rcases List.mem_cons.mp hd with rfl | hd'
          · exact Or.inr ⟨c, List.mem_cons_self, rfl⟩
          · rcases hsub d hd' with hb | ⟨c', hc', rfl⟩
            · exact Or.inl hb
            · exact Or.inr ⟨c', List.mem_cons_of_mem _ hc', rfl⟩
        · exact hsub
      have hstep_eqs : ∀ d ∈ stepInit.2, d ∈ boxC ∧ negIneq d ∈ stepInit.1 := by
        dsimp only [stepInit]
        split_ifs
        · intro d hd
          rcases List.mem_cons.mp hd with rfl | hd'
          · exact ⟨hcBox, List.mem_cons_self⟩
          · exact ⟨(heq d hd').1, List.mem_cons_of_mem _ (heq d hd').2⟩
        · exact heq
      obtain ⟨hf', hmono', hsub', heq', hstrict'⟩ :=
        ih stepInit hstep_feas (fun d hd => hstep_sub d (hbox_init d hd))
          hstep_in hstep_eqs hcsBox
      refine ⟨hf', fun d hd => hmono' d (hstep_sub d hd), hsub', heq',
        fun d hd hdnot x hx => ?_⟩
      rcases List.mem_cons.mp hd with hdc | hds
      · rw [hdc] at hdnot ⊢
        have hnot_added : lpFeasible n (negIneq c :: init.1) = false := by
          cases ht : lpFeasible n (negIneq c :: init.1) with
          | false => rfl
          | true =>
              exfalso
              have hmem_step : c ∈ stepInit.2 := by simp [stepInit, ht]
              exact hdnot (tightenLoop_step_mono n cs stepInit c hmem_step)
        have hle_c : evalIneq n c x ≤ (c.bound : ℚ) :=
          hx c (hmono' c (hstep_sub c (hbox_init c hcBox)))
        refine lt_of_le_of_ne hle_c fun heq_c => ?_
        have hsat_trial : ∀ e ∈ negIneq c :: init.1, evalIneq n e x ≤ (e.bound : ℚ) := by
          intro e he
          rcases List.mem_cons.mp he with rfl | he'
          · rw [evalIneq_negIneq, heq_c]; simp [negIneq]
          · exact hx e (hmono' e (hstep_sub e he'))
        have ht := (lpFeasible_eq_true_iff_rat n (negIneq c :: init.1)).mpr
          ⟨x, (satSys_iff_matrix n _ x).mp hsat_trial⟩
        rw [hnot_added] at ht; cases ht
      · exact hstrict' d hds hdnot x hx

/-- **Soundness and completeness of `lpSolveFeasible`**: `lpSolveFeasible n C` returns `some x`
iff `matrix C n *ᵥ x ≤ rhs C` is feasible, in which case `x` has length `n` and satisfies every
inequality of `C` exactly over `ℚ` (and `ℝ`). -/
theorem lpSolveFeasible_spec (n : ℕ) (C : List LinearInequality) :
    (∀ x : List ℚ, lpSolveFeasible n C = some x →
      x.length = n ∧
      (LPFeasibility.matrix C n).map (Int.cast : ℤ → ℚ) *ᵥ (fun j : Fin n => x.getD j.1 0) ≤
        fun i => (LPFeasibility.rhs C i : ℚ)) ∧
    ((lpSolveFeasible n C).isSome ↔
      ∃ x : Fin n → ℚ,
        (LPFeasibility.matrix C n).map (Int.cast : ℤ → ℚ) *ᵥ x ≤
          fun i => (LPFeasibility.rhs C i : ℚ)) := by
  by_cases hn0 : n = 0
  · subst hn0
    simp only [lpSolveFeasible, ↓reduceIte]
    cases h : lpFeasible 0 C with
    | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, Option.isSome_none, false_iff, not_exists]
        refine ⟨fun _ hx => (by cases hx), fun x hx => ?_⟩
        have ht := (lpFeasible_eq_true_iff_rat 0 C).mpr ⟨x, hx⟩
        rw [h] at ht; cases ht
    | true =>
        simp only [↓reduceIte, Option.isSome_some, true_iff]
        obtain ⟨x0, hx0⟩ := (lpFeasible_eq_true_iff_rat 0 C).mp h
        refine ⟨fun x hx => ?_, ⟨x0, hx0⟩⟩
        obtain rfl := Option.some.inj hx
        exact ⟨rfl, fun i => by
          have := hx0 i
          simpa [Subsingleton.elim (fun j : Fin 0 => ([] : List ℚ).getD j.1 0) x0] using this⟩
  · have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn0
    cases hfeas : lpFeasible n C with
    | false =>
        have hnone : lpSolveFeasible n C = none := by simp [lpSolveFeasible, hn0, hfeas]
        rw [hnone]
        refine ⟨fun _ hx => (by cases hx), ?_⟩
        simp only [Option.isSome_none, Bool.false_eq_true, false_iff]
        intro hex
        have ht := (lpFeasible_eq_true_iff_rat n C).mpr hex
        rw [hfeas] at ht; cases ht
    | true =>
        have hdef : lpSolveFeasible n C =
            (ratSolve (eqsToLinearSystem n
              (tightenLoop n (C ++ boxConstraints n
                (2 ^ solExp n C.length (maxCoeffBits n C)))).2)).solution := by
          simp [lpSolveFeasible, hn0, hfeas]
        set K0 := 2 ^ solExp n C.length (maxCoeffBits n C)
        set boxC := C ++ boxConstraints n K0
        have hbox_feas : ∃ x : Fin n → ℚ, ∀ c ∈ boxC, evalIneq n c x ≤ (c.bound : ℚ) := by
          obtain ⟨x, hx, hbd⟩ :=
            exists_bounded_rat_solution n C ((lpFeasible_eq_true_iff n C).mp hfeas)
          refine ⟨x, fun c hc => ?_⟩
          rcases List.mem_append.mp hc with hcC | hcB
          · exact (satSys_iff_matrix n C x).mpr hx c hcC
          · simp only [boxConstraints, List.mem_flatMap, List.mem_range, List.mem_cons,
              List.not_mem_nil, or_false] at hcB
            obtain ⟨j, hj, rfl | rfl⟩ := hcB
            · rw [evalIneq_unitRow n ⟨j, hj⟩ 1]
              simpa [K0] using (abs_le.mp (hbd ⟨j, hj⟩)).2
            · rw [evalIneq_unitRow n ⟨j, hj⟩ (-1)]
              have := (abs_le.mp (hbd ⟨j, hj⟩)).1
              simp only [Int.cast_neg, Int.cast_one, neg_mul, one_mul, Int.cast_natCast]
              dsimp [K0] at *; linarith
        obtain ⟨⟨zStar, hzStar⟩, hbox_cur, hcur_in, heqs_spec, hstrict⟩ :=
          tightenLoop_inv n boxC boxC (boxC, []) hbox_feas (fun _ h => h) (fun _ h => Or.inl h)
            (fun _ h => by cases h) (fun _ h => h)
        set res := tightenLoop n boxC
        have hzStar_eqs : (eqsToLinearSystem n res.2).matrix.toMatrix *ᵥ zStar =
            fun i => (eqsToLinearSystem n res.2).rhs.getD i.1 0 := by
          ext i
          have hc_mem : res.2[i.1] ∈ res.2 := List.getElem_mem i.2
          have h1 := hzStar _ (hbox_cur _ (heqs_spec _ hc_mem).1)
          have h2 := hzStar _ (heqs_spec _ hc_mem).2
          rw [evalIneq_negIneq] at h2
          simp only [negIneq, Int.cast_neg] at h2
          have heval : evalIneq n res.2[i.1] zStar = (res.2[i.1].bound : ℚ) := by linarith
          exact (eqsToLinearSystem_mulVec n res.2 zStar i).trans
            (heval.trans (eqsToLinearSystem_rhs n res.2 i).symm)
        obtain ⟨hsol_sound, hsol_none⟩ := ratSolve_spec (eqsToLinearSystem n res.2)
        have hsome : ∃ x : List ℚ, (ratSolve (eqsToLinearSystem n res.2)).solution = some x := by
          cases hs : (ratSolve (eqsToLinearSystem n res.2)).solution with
          | some x => exact ⟨x, rfl⟩
          | none => exact (hsol_none.mp hs ⟨zStar, hzStar_eqs⟩).elim
        obtain ⟨xSol, hxSol⟩ := hsome
        obtain ⟨hxLen, hxEq⟩ := hsol_sound xSol hxSol
        let xVec : Fin n → ℚ := fun j => xSol.getD j.1 0
        have hxVec_eq : xVec = zStar := by
          by_contra hne
          let w : Fin n → ℚ := xVec - zStar
          have hw_ne : w ≠ 0 := sub_ne_zero.mpr hne
          obtain ⟨j0, hj0⟩ := Function.ne_iff.mp hw_ne
          let v : Fin n → ℚ := if 0 < w j0 then w else -w
          have hv_pos : 0 < v j0 := by
            dsimp only [v]
            split_ifs with hpos
            · exact hpos
            · have : w j0 < 0 := lt_of_le_of_ne (not_lt.mp hpos) hj0
              simp only [Pi.neg_apply]; linarith
          have hv_eqs : ∀ c ∈ res.2, evalIneq n c v = 0 := by
            intro c hc
            obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc
            have h1 : evalIneq n res.2[i] xVec = (res.2[i].bound : ℚ) :=
              (eqsToLinearSystem_mulVec n res.2 xVec ⟨i, hi⟩).symm.trans
                ((congrFun hxEq ⟨i, hi⟩).trans (eqsToLinearSystem_rhs n res.2 ⟨i, hi⟩))
            have h2 : evalIneq n res.2[i] zStar = (res.2[i].bound : ℚ) :=
              (eqsToLinearSystem_mulVec n res.2 zStar ⟨i, hi⟩).symm.trans
                ((congrFun hzStar_eqs ⟨i, hi⟩).trans (eqsToLinearSystem_rhs n res.2 ⟨i, hi⟩))
            have hw0 : evalIneq n res.2[i] w = 0 := by
              have : evalIneq n res.2[i] (xVec - zStar) =
                  evalIneq n res.2[i] xVec - evalIneq n res.2[i] zStar := by
                simp only [evalIneq, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
              rw [show w = xVec - zStar from rfl, this, h1, h2, sub_self]
            dsimp only [v]
            split_ifs
            · exact hw0
            · have : evalIneq n res.2[i] (-w) = -evalIneq n res.2[i] w := by
                simp only [evalIneq, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib]
              rw [this, hw0, neg_zero]
          let c0 : LinearInequality := ⟨unitRow n j0.1 1, (K0 : ℤ)⟩
          have hc0_box : c0 ∈ boxC := by
            refine List.mem_append_right C ?_
            simp only [boxConstraints, List.mem_flatMap, List.mem_range, List.mem_cons,
              List.not_mem_nil, or_false]
            exact ⟨j0.1, j0.2, Or.inl rfl⟩
          have hc0_val : evalIneq n c0 v = v j0 := by
            rw [evalIneq_unitRow n j0 1]; simp
          have hc0_not : c0 ∉ res.2 := fun hmem => by
            have := hv_eqs c0 hmem; linarith
          let S : Finset LinearInequality :=
            boxC.toFinset.filter fun c => c ∉ res.2 ∧ 0 < evalIneq n c v
          have hSne : S.Nonempty := ⟨c0, by
            simp only [S, Finset.mem_filter, List.mem_toFinset]
            exact ⟨hc0_box, hc0_not, by linarith⟩⟩
          obtain ⟨cStar, hcStarS, hcStarMin⟩ :=
            Finset.exists_min_image S
              (fun c => ((c.bound : ℚ) - evalIneq n c zStar) / evalIneq n c v) hSne
          simp only [S, Finset.mem_filter, List.mem_toFinset] at hcStarS
          obtain ⟨hcStar_box, hcStar_not, hcStar_pos⟩ := hcStarS
          set t : ℚ := ((cStar.bound : ℚ) - evalIneq n cStar zStar) / evalIneq n cStar v
          have ht_pos : 0 < t :=
            div_pos (sub_pos.mpr (hstrict cStar hcStar_box hcStar_not zStar hzStar)) hcStar_pos
          let z' : Fin n → ℚ := zStar + t • v
          have hz'_sat : ∀ d ∈ res.1, evalIneq n d z' ≤ (d.bound : ℚ) := by
            intro d hd
            rcases hcur_in d hd with hd_box | ⟨c', hc', rfl⟩
            · rw [evalIneq_add, evalIneq_smul]
              by_cases hdeq : d ∈ res.2
              · rw [hv_eqs d hdeq, mul_zero, add_zero]
                exact hzStar d hd
              · by_cases hdv : 0 < evalIneq n d v
                · have hdS : d ∈ S := by
                    simp only [S, Finset.mem_filter, List.mem_toFinset]
                    exact ⟨hd_box, hdeq, hdv⟩
                  have htle : t ≤ ((d.bound : ℚ) - evalIneq n d zStar) / evalIneq n d v :=
                    hcStarMin d hdS
                  have hmul := (le_div_iff₀ hdv).mp htle
                  linarith
                · have hdv0 : evalIneq n d v ≤ 0 := not_lt.mp hdv
                  have hmul : t * evalIneq n d v ≤ 0 :=
                    mul_nonpos_of_nonneg_of_nonpos ht_pos.le hdv0
                  linarith [hzStar d hd]
            · rw [evalIneq_negIneq, evalIneq_add, evalIneq_smul, hv_eqs c' hc', mul_zero, add_zero]
              have h1 := hzStar _ (heqs_spec c' hc').2
              rw [evalIneq_negIneq] at h1
              exact h1
          have hz'_tight : evalIneq n cStar z' = (cStar.bound : ℚ) := by
            rw [evalIneq_add, evalIneq_smul, div_mul_cancel₀ _ hcStar_pos.ne']
            ring
          exact (ne_of_lt (hstrict cStar hcStar_box hcStar_not z' hz'_sat)) hz'_tight
        have hxSol_sat : (LPFeasibility.matrix C n).map (Int.cast : ℤ → ℚ) *ᵥ xVec ≤
            fun i => (LPFeasibility.rhs C i : ℚ) := by
          rw [hxVec_eq, ← satSys_iff_matrix]
          intro c hc
          exact hzStar c (hbox_cur c (List.mem_append_left _ hc))
        rw [hdef, hxSol]
        refine ⟨fun x hx => ?_, ?_⟩
        · obtain rfl := Option.some.inj hx
          exact ⟨hxLen, hxSol_sat⟩
        · simp only [Option.isSome_some, true_iff]
          exact ⟨xVec, hxSol_sat⟩

/-! ### 3. Exact rational LP minimization via strong duality -/

/-- Build the combined primal–dual integer inequality system in `n + C.length` variables
`(x, y)` certifying global optimality of `x` for `min { objᵀ x | matrix C n *ᵥ x ≤ rhs C }`. -/
@[expose] def primalDualSystem (n : ℕ) (C : List LinearInequality) (obj : List ℤ) :
    List LinearInequality :=
  let m := C.length
  let primalRows : List LinearInequality :=
    C.map fun c => ⟨(List.range n).map fun j => c.coeffs.getD j 0, c.bound⟩
  let dualNonneg : List LinearInequality :=
    (List.range m).map fun i => ⟨unitRow (n + m) (n + i) (-1), 0⟩
  let dualEq : List LinearInequality :=
    (List.range n).flatMap fun j =>
      [⟨List.replicate n 0 ++ C.map fun c => c.coeffs.getD j 0, -(obj.getD j 0)⟩,
       ⟨List.replicate n 0 ++ C.map fun c => -(c.coeffs.getD j 0), obj.getD j 0⟩]
  let gapRow : LinearInequality :=
    ⟨((List.range n).map fun j => obj.getD j 0) ++ C.map fun c => c.bound, 0⟩
  primalRows ++ dualNonneg ++ dualEq ++ [gapRow]

/-- Exact rational linear program minimizer: returns `some x` (`x.length = n`) achieving the
global minimum of `∑ j < n, obj[j] * x[j]` subject to `matrix C n *ᵥ x ≤ rhs C` whenever the LP
is feasible and bounded below. -/
@[expose] def lpMinimize (n : ℕ) (C : List LinearInequality) (obj : List ℤ) : Option (List ℚ) :=
  (lpSolveFeasible (n + C.length) (primalDualSystem n C obj)).map (List.take n)

theorem lpMinimize_eq_map (n : ℕ) (C : List LinearInequality) (obj : List ℤ) :
    lpMinimize n C obj =
      (lpSolveFeasible (n + C.length) (primalDualSystem n C obj)).map (List.take n) := by
  rfl

/-- Split a `Fin (n + m) → K` vector into its primal prefix `Fin n → K` and dual suffix
`Fin m → K`. -/
private def splitVec {K : Type*} {n m : ℕ} (z : Fin (n + m) → K) :
    (Fin n → K) × (Fin m → K) :=
  (fun j => z ⟨j.1, by omega⟩, fun i => z ⟨n + i.1, by omega⟩)

private theorem sum_fin_add_split {K : Type*} [AddCommMonoid K] {n m : ℕ}
    (f : Fin (n + m) → K) :
    (∑ k : Fin (n + m), f k) =
      (∑ j : Fin n, f ⟨j.1, by omega⟩) + (∑ i : Fin m, f ⟨n + i.1, by omega⟩) := by
  simpa [Fin.castAdd, Fin.castLE, Fin.natAdd] using Fin.sum_univ_add f

private theorem primalDualSystem_sat_iff {K : Type*} [CommRing K] [LinearOrder K]
    [IsStrictOrderedRing K] (n : ℕ) (C : List LinearInequality) (obj : List ℤ)
    (z : Fin (n + C.length) → K) :
    ((LPFeasibility.matrix (primalDualSystem n C obj) (n + C.length)).map
        (Int.cast : ℤ → K) *ᵥ z ≤
      fun r => (LPFeasibility.rhs (primalDualSystem n C obj) r : K)) ↔
      let x := (splitVec z).1
      let y := (splitVec z).2
      let A := (LPFeasibility.matrix C n).map (Int.cast : ℤ → K)
      let b : Fin C.length → K := fun i => (LPFeasibility.rhs C i : K)
      let c : Fin n → K := fun j => (obj.getD j.1 0 : K)
      A *ᵥ x ≤ b ∧ 0 ≤ y ∧ y ᵥ* A = -c ∧ c ⬝ᵥ x + y ⬝ᵥ b ≤ 0 := by
  let x := (splitVec z).1
  let y := (splitVec z).2
  let A := (LPFeasibility.matrix C n).map (Int.cast : ℤ → K)
  let b : Fin C.length → K := fun i => (LPFeasibility.rhs C i : K)
  let cVec : Fin n → K := fun j => (obj.getD j.1 0 : K)
  have hmat_iff :
      ((LPFeasibility.matrix (primalDualSystem n C obj) (n + C.length)).map
          (Int.cast : ℤ → K) *ᵥ z ≤
        fun r => (LPFeasibility.rhs (primalDualSystem n C obj) r : K)) ↔
      ∀ ineq ∈ primalDualSystem n C obj,
        (∑ k : Fin (n + C.length), (ineq.coeffs.getD k.1 0 : K) * z k) ≤ (ineq.bound : K) := by
    constructor
    · intro h ineq hineq
      obtain ⟨r, hr, rfl⟩ := List.getElem_of_mem hineq
      exact h ⟨r, hr⟩
    · intro h r
      exact h _ (List.getElem_mem r.2)
  rw [hmat_iff]
  simp only [primalDualSystem, List.mem_append, List.mem_map, List.mem_range, List.mem_flatMap,
    List.mem_cons, List.not_mem_nil, or_false]
  have hprimal :
      (∀ ineq : LinearInequality, (∃ ci ∈ C,
        (⟨(List.range n).map fun j => ci.coeffs.getD j 0, ci.bound⟩ : LinearInequality) = ineq) →
        (∑ k : Fin (n + C.length), (ineq.coeffs.getD k.1 0 : K) * z k) ≤ (ineq.bound : K)) ↔
      A *ᵥ x ≤ b := by
    constructor
    · intro h i
      have hi := h _ ⟨C[i.1], List.getElem_mem i.2, rfl⟩
      rw [sum_fin_add_split] at hi
      have htail : (∑ r : Fin C.length,
          ((((List.range n).map fun j => C[i.1].coeffs.getD j 0).getD (n + r.1) 0 : ℤ) : K) *
            z ⟨n + r.1, by omega⟩) = 0 :=
        Finset.sum_eq_zero fun r _ => by
          rw [List.getD_eq_default _ _ (by simp), Int.cast_zero, zero_mul]
      rw [htail, add_zero] at hi
      refine le_trans (le_of_eq ?_) hi
      simp only [mulVec, dotProduct, A, Matrix.map_apply, LPFeasibility.matrix, Matrix.of_apply, x,
        splitVec]
      exact Finset.sum_congr rfl fun j _ => by rw [list_getD_map_range _ 0 j.2]
    · rintro h _ ⟨ci, hci, rfl⟩
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hci
      rw [sum_fin_add_split]
      have htail : (∑ r : Fin C.length,
          ((((List.range n).map fun j => C[i].coeffs.getD j 0).getD (n + r.1) 0 : ℤ) : K) *
            z ⟨n + r.1, by omega⟩) = 0 :=
        Finset.sum_eq_zero fun r _ => by
          rw [List.getD_eq_default _ _ (by simp), Int.cast_zero, zero_mul]
      rw [htail, add_zero]
      have hrow := h ⟨i, hi⟩
      refine le_trans (le_of_eq ?_) hrow
      simp only [mulVec, dotProduct, A, Matrix.map_apply, LPFeasibility.matrix, Matrix.of_apply, x,
        splitVec]
      exact Finset.sum_congr rfl fun j _ => by rw [list_getD_map_range _ 0 j.2]
  have hnonneg :
      (∀ ineq : LinearInequality,
        (∃ i < C.length,
          (⟨unitRow (n + C.length) (n + i) (-1), 0⟩ : LinearInequality) = ineq) →
        (∑ k : Fin (n + C.length), (ineq.coeffs.getD k.1 0 : K) * z k) ≤ (ineq.bound : K)) ↔
      0 ≤ y := by
    constructor
    · intro h i
      have hi := h _ ⟨i.1, i.2, rfl⟩
      have hsum : (∑ k : Fin (n + C.length),
          ((unitRow (n + C.length) (n + i.1) (-1)).getD k.1 0 : K) * z k) = -y i := by
        rw [Finset.sum_eq_single ⟨n + i.1, by omega⟩]
        · rw [unitRow, list_getD_map_range _ 0 (by omega)]; simp [y, splitVec]
        · intro k _ hk
          rw [unitRow, list_getD_map_range _ 0 k.2]
          have hne : k.1 ≠ n + i.1 := fun heq => hk (Fin.ext heq)
          simp [hne]
        · intro hm'; exact (hm' (Finset.mem_univ _)).elim
      rw [hsum, Int.cast_zero] at hi
      exact neg_nonpos.mp hi
    · rintro h _ ⟨i, hi, rfl⟩
      have hsum : (∑ k : Fin (n + C.length),
          ((unitRow (n + C.length) (n + i) (-1)).getD k.1 0 : K) * z k) = -y ⟨i, hi⟩ := by
        rw [Finset.sum_eq_single ⟨n + i, by omega⟩]
        · rw [unitRow, list_getD_map_range _ 0 (by omega)]; simp [y, splitVec]
        · intro k _ hk
          rw [unitRow, list_getD_map_range _ 0 k.2]
          have hne : k.1 ≠ n + i := fun heq => hk (Fin.ext heq)
          simp [hne]
        · intro hm'; exact (hm' (Finset.mem_univ _)).elim
      rw [hsum, Int.cast_zero]
      exact neg_nonpos.mpr (h ⟨i, hi⟩)
  have hdualEq :
      (∀ ineq : LinearInequality, (∃ j < n,
        ineq = ⟨List.replicate n (0 : ℤ) ++ C.map fun c => c.coeffs.getD j 0, -(obj.getD j 0)⟩ ∨
        ineq = ⟨List.replicate n (0 : ℤ) ++ C.map fun c => -(c.coeffs.getD j 0), obj.getD j 0⟩) →
        (∑ k : Fin (n + C.length), (ineq.coeffs.getD k.1 0 : K) * z k) ≤ (ineq.bound : K)) ↔
      y ᵥ* A = -cVec := by
    have hsumPos (j : Fin n) :
        (∑ k : Fin (n + C.length),
          (((List.replicate n (0 : ℤ) ++ C.map fun c => c.coeffs.getD j.1 0).getD k.1 0 : ℤ) : K) *
            z k) = (y ᵥ* A) j := by
      rw [sum_fin_add_split]
      have hhead : (∑ t : Fin n,
          (((List.replicate n (0 : ℤ) ++ C.map fun c => c.coeffs.getD j.1 0).getD t.1 0 : ℤ) : K) *
            z ⟨t.1, by omega⟩) = 0 :=
        Finset.sum_eq_zero fun t _ => by
          rw [List.getD_append _ _ _ _ (by simp [t.2]), List.getD_replicate _ t.2,
            Int.cast_zero, zero_mul]
      rw [hhead, zero_add]
      simp only [vecMul, dotProduct, A, Matrix.map_apply, LPFeasibility.matrix, Matrix.of_apply,
        y, splitVec]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [List.getD_append_right _ _ _ _ (by simp), List.length_replicate,
        Nat.add_sub_cancel_left, List.getD_eq_getElem _ _ (by simp [i.2]), List.getElem_map,
        mul_comm]
    have hsumNeg (j : Fin n) :
        (∑ k : Fin (n + C.length),
          (((List.replicate n (0 : ℤ) ++ C.map fun c => -(c.coeffs.getD j.1 0)).getD k.1 0 : ℤ) :
              K) *
            z k) = -(y ᵥ* A) j := by
      rw [sum_fin_add_split]
      have hhead : (∑ t : Fin n,
          (((List.replicate n (0 : ℤ) ++ C.map fun c => -(c.coeffs.getD j.1 0)).getD t.1 0 : ℤ) :
              K) *
            z ⟨t.1, by omega⟩) = 0 :=
        Finset.sum_eq_zero fun t _ => by
          rw [List.getD_append _ _ _ _ (by simp [t.2]), List.getD_replicate _ t.2,
            Int.cast_zero, zero_mul]
      rw [hhead, zero_add]
      simp only [vecMul, dotProduct, A, Matrix.map_apply, LPFeasibility.matrix, Matrix.of_apply,
        y, splitVec, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [List.getD_append_right _ _ _ _ (by simp), List.length_replicate,
        Nat.add_sub_cancel_left, List.getD_eq_getElem _ _ (by simp [i.2]), List.getElem_map,
        Int.cast_neg, neg_mul, mul_comm]
    constructor
    · intro h
      ext j
      have h1 := h _ ⟨j.1, j.2, Or.inl rfl⟩
      have h2 := h _ ⟨j.1, j.2, Or.inr rfl⟩
      rw [hsumPos j, Int.cast_neg] at h1
      rw [hsumNeg j] at h2
      simp only [Pi.neg_apply, cVec]
      exact le_antisymm h1 (neg_le.mp h2)
    · rintro h _ ⟨j, hj, rfl | rfl⟩
      · rw [hsumPos ⟨j, hj⟩, h, Pi.neg_apply, Int.cast_neg]
      · rw [hsumNeg ⟨j, hj⟩, h, Pi.neg_apply, neg_neg]
  have hgap :
      ((∑ k : Fin (n + C.length),
        ((((((List.range n).map fun j => obj.getD j 0) ++ C.map fun c => c.bound).getD k.1 0 : ℤ) :
          K) * z k)) ≤ ((0 : ℤ) : K)) ↔
      cVec ⬝ᵥ x + y ⬝ᵥ b ≤ 0 := by
    have hsum :
        (∑ k : Fin (n + C.length),
          (((((List.range n).map fun j => obj.getD j 0) ++ C.map fun c => c.bound).getD k.1 0 : ℤ) :
            K) * z k) = cVec ⬝ᵥ x + y ⬝ᵥ b := by
      rw [sum_fin_add_split]
      refine congrArg₂ (· + ·) ?_ ?_
      · simp only [dotProduct, cVec, x, splitVec]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [List.getD_append _ _ _ _ (by simp [j.2]), list_getD_map_range _ 0 j.2]
      · simp only [dotProduct, b, LPFeasibility.rhs, y, splitVec]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [List.getD_append_right _ _ _ _ (by simp), List.length_map, List.length_range,
          Nat.add_sub_cancel_left, List.getD_eq_getElem _ _ (by simp [i.2]), List.getElem_map,
          mul_comm]
    rw [hsum, Int.cast_zero]
  constructor
  · intro h
    refine ⟨hprimal.mp fun ineq hi => h ineq (Or.inl (Or.inl (Or.inl hi))),
      hnonneg.mp fun ineq hi => h ineq (Or.inl (Or.inl (Or.inr hi))),
      hdualEq.mp fun ineq hi => h ineq (Or.inl (Or.inr hi)),
      hgap.mp (h _ (Or.inr rfl))⟩
  · rintro ⟨hp, hnn, hde, hg⟩ ineq (((hp' | hnn') | hde') | rfl)
    · exact hprimal.mpr hp ineq hp'
    · exact hnonneg.mpr hnn ineq hnn'
    · exact hdualEq.mpr hde ineq hde'
    · exact hgap.mpr hg

/-- **Soundness and optimality of `lpMinimize`**: whenever `matrix C n *ᵥ x ≤ rhs C` is feasible
over `ℝ` and `objᵀ x` is bounded below on its feasible set, `lpMinimize n C obj` returns `some x`
of length `n` that is feasible and globally minimizes `∑ j, obj[j] * x[j]` over all real feasible
vectors. -/
theorem lpMinimize_spec (n : ℕ) (C : List LinearInequality) (obj : List ℤ)
    (hfeas : ∃ x : Fin n → ℝ,
      (LPFeasibility.matrix C n).map (Int.cast : ℤ → ℝ) *ᵥ x ≤
        fun i => (LPFeasibility.rhs C i : ℝ))
    (hbdd : BddBelow ((fun x : Fin n → ℝ => ∑ j : Fin n, (obj.getD j.1 0 : ℝ) * x j) ''
      {x : Fin n → ℝ | (LPFeasibility.matrix C n).map (Int.cast : ℤ → ℝ) *ᵥ x ≤
        fun i => (LPFeasibility.rhs C i : ℝ)})) :
    ∃ x : List ℚ,
      lpMinimize n C obj = some x ∧
      x.length = n ∧
      ((LPFeasibility.matrix C n).map (Int.cast : ℤ → ℚ) *ᵥ (fun j : Fin n => x.getD j.1 0) ≤
        fun i => (LPFeasibility.rhs C i : ℚ)) ∧
      ∀ x' : Fin n → ℝ,
        ((LPFeasibility.matrix C n).map (Int.cast : ℤ → ℝ) *ᵥ x' ≤
          fun i => (LPFeasibility.rhs C i : ℝ)) →
        (∑ j : Fin n, (obj.getD j.1 0 : ℝ) * (x.getD j.1 0 : ℝ)) ≤
          ∑ j : Fin n, (obj.getD j.1 0 : ℝ) * x' j := by
  let A := (LPFeasibility.matrix C n).map (Int.cast : ℤ → ℝ)
  let b : Fin C.length → ℝ := fun i => (LPFeasibility.rhs C i : ℝ)
  let cVec : Fin n → ℝ := fun j => (obj.getD j.1 0 : ℝ)
  have hbddAbove : BddAbove (((-cVec) ⬝ᵥ ·) '' {x : Fin n → ℝ | A *ᵥ x ≤ b}) := by
    obtain ⟨L, hL⟩ := hbdd
    refine ⟨-L, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    have h1 : L ≤ ∑ j : Fin n, cVec j * x j := hL ⟨x, hx, rfl⟩
    have h2 : (-cVec) ⬝ᵥ x = -(∑ j : Fin n, cVec j * x j) := by
      simp [dotProduct]
    linarith
  obtain ⟨xR, yR, hxR, hyR, hyA, hxy⟩ :=
    Matrix.exists_dual_eq_of_bddAbove A b (-cVec) hfeas hbddAbove
  let zR : Fin (n + C.length) → ℝ := fun k =>
    if h : k.1 < n then xR ⟨k.1, h⟩ else yR ⟨k.1 - n, by omega⟩
  have hzR_split : (splitVec zR).1 = xR ∧ (splitVec zR).2 = yR := by
    constructor
    · ext j; simp [splitVec, zR]
    · ext i; simp [splitVec, zR]
  have hpd_feas_R : ∃ z : Fin (n + C.length) → ℝ,
      (LPFeasibility.matrix (primalDualSystem n C obj) (n + C.length)).map
        (Int.cast : ℤ → ℝ) *ᵥ z ≤
      fun r => (LPFeasibility.rhs (primalDualSystem n C obj) r : ℝ) := by
    refine ⟨zR, (primalDualSystem_sat_iff n C obj zR).mpr ?_⟩
    rw [hzR_split.1, hzR_split.2]
    refine ⟨hxR, hyR, hyA, ?_⟩
    have hneg : (-cVec) ⬝ᵥ xR = -(cVec ⬝ᵥ xR) := by simp [dotProduct]
    linarith
  obtain ⟨zQ_ex, hzQ_ex, _⟩ :=
    exists_bounded_rat_solution (n + C.length) (primalDualSystem n C obj) hpd_feas_R
  obtain ⟨hsolve_sound, hsolve_some⟩ :=
    lpSolveFeasible_spec (n + C.length) (primalDualSystem n C obj)
  obtain ⟨zSol, hzSol⟩ := Option.isSome_iff_exists.mp (hsolve_some.mpr ⟨zQ_ex, hzQ_ex⟩)
  obtain ⟨hzLen, hzSat⟩ := hsolve_sound zSol hzSol
  refine ⟨zSol.take n, by simp [lpMinimize, hzSol], by simp [hzLen], ?_, ?_⟩
  · have hsatQ :=
      (primalDualSystem_sat_iff n C obj (fun k : Fin (n + C.length) => zSol.getD k.1 0)).mp hzSat
    have htake : (fun j : Fin n => (zSol.take n).getD j.1 0) =
        (splitVec (fun k : Fin (n + C.length) => zSol.getD k.1 0)).1 := by
      ext j
      simp only [splitVec]
      rw [List.getD_eq_getElem _ _ (by simp [hzLen, j.2]), List.getElem_take,
        List.getD_eq_getElem _ _ (by omega)]
    rw [htake]
    exact hsatQ.1
  · intro x' hx'
    have hzSatR : (LPFeasibility.matrix (primalDualSystem n C obj) (n + C.length)).map
        (Int.cast : ℤ → ℝ) *ᵥ (fun k : Fin (n + C.length) => (zSol.getD k.1 0 : ℝ)) ≤
        fun r => (LPFeasibility.rhs (primalDualSystem n C obj) r : ℝ) := fun r => by
      have hr := hzSat r
      simp only [mulVec, dotProduct, Matrix.map_apply] at hr ⊢
      exact_mod_cast hr
    obtain ⟨_, hyQ0, hyQA, hgapQ⟩ :=
      (primalDualSystem_sat_iff n C obj
        (fun k : Fin (n + C.length) => (zSol.getD k.1 0 : ℝ))).mp hzSatR
    have hweak := Matrix.dotProduct_le_dotProduct_of_mulVec_le hx' hyQ0 hyQA
    have hneg : (-cVec) ⬝ᵥ x' = -(cVec ⬝ᵥ x') := by simp [dotProduct]
    have htakeR : (∑ j : Fin n, (obj.getD j.1 0 : ℝ) * ((zSol.take n).getD j.1 0 : ℝ)) =
        cVec ⬝ᵥ (splitVec (fun k : Fin (n + C.length) => (zSol.getD k.1 0 : ℝ))).1 := by
      simp only [dotProduct, cVec, splitVec]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [List.getD_eq_getElem (zSol.take n) 0 (by simp [hzLen, j.2]), List.getElem_take,
        List.getD_eq_getElem zSol 0 (by omega)]
    rw [htakeR]
    change cVec ⬝ᵥ _ ≤ cVec ⬝ᵥ x'
    linarith

/-! ### 4. Private non-vacuity witnesses -/

private example : lpFeasible 1 [⟨[1], 1⟩, ⟨[-1], -1⟩] = true := by
  rw [lpFeasible_eq_true_iff]
  refine ⟨fun _ => 1, fun i => ?_⟩
  fin_cases i <;> simp [LPFeasibility.matrix, LPFeasibility.rhs, mulVec, dotProduct]

private example : lpFeasible 1 [⟨[1], 0⟩, ⟨[-1], -1⟩] = false := by
  rw [Bool.eq_false_iff]
  intro h
  obtain ⟨x, hx⟩ := (lpFeasible_eq_true_iff 1 _).mp h
  have h0 := hx 0
  have h1 := hx 1
  simp [LPFeasibility.matrix, LPFeasibility.rhs, mulVec, dotProduct] at h0 h1
  linarith

end EllipsoidLP

end Optimization

end PaperLib

