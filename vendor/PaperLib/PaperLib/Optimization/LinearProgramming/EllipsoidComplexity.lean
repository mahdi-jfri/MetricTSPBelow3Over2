module

public import CslibFrontier.Computability.Complexity.Classes.P
public import CslibFrontier.Computability.Complexity.Problems.LinearProgramming
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import PaperLib.Optimization.LinearProgramming.EllipsoidLP

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Fold
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import CslibFrontier.Computability.PolyTime.LinearAlgebra.RationalElimination
import CslibFrontier.Tactic.OptionMatch
import Mathlib.Data.List.GetD
import PaperLib.Optimization.LinearProgramming.EllipsoidPolyTime

/-!
# Polynomial-Time Certificates for Exact Rational Linear Programming

This module proves unconditional multi-tape Turing machine polynomial-time computability
(`Turing.MultiTapeTM.ComputableInPolyTime`) for the exact rational linear programming decision,
feasible-point, and optimization algorithms in
`PaperLib.Optimization.LinearProgramming.EllipsoidLP`:

* `lpFeasible` (Khachiyan's ellipsoid feasibility test) is computable in polynomial time,
  yielding `Cslib.Complexity.LPFeasibility ∈ Cslib.Complexity.P LPFeasibility.encSystem`.
* `lpSolveFeasible` (iterative tightening + Bareiss–Jordan linear solving via
  `Cslib.LinearAlgebra.ratSolve`) is computable in polynomial time.
* `lpMinimize` (exact rational LP optimization via the strong-duality primal–dual system) is
  computable in polynomial time.

## Main results

* `PaperLib.Optimization.EllipsoidLP.computableInPolyTime_lpFeasible`: polynomial-time certificate
  for `lpFeasible`.
* `PaperLib.Optimization.EllipsoidLP.lpFeasibility_mem_P`: `LPFeasibility ∈ P encSystem`.
* `PaperLib.Optimization.EllipsoidLP.computableInPolyTime_lpSolveFeasible`: polynomial-time
  certificate for `lpSolveFeasible`.
* `PaperLib.Optimization.EllipsoidLP.computableInPolyTime_lpMinimize`: polynomial-time certificate
  for `lpMinimize`.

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

open Cslib.Complexity Cslib.LinearAlgebra
open scoped RatTable LinearSystemInput LinearSolveResult
open PaperLib.Optimization.RationalEllipsoid
open Turing.MultiTapeTM ComputableInPolyTime

/-! ### 1. Encoding helpers and polynomial-time bit-length parameters -/

private theorem poly_linearInequality_mk :
    ComputableInPolyTime (fun p : List ℤ × ℤ => LinearInequality.mk p.1 p.2)
      (encPair (encList encIntBin) encIntBin) encLinearInequality := by
  fun_prop

private theorem poly_linearInequality_coeffs :
    ComputableInPolyTime LinearInequality.coeffs encLinearInequality (encList encIntBin) := by
  fun_prop

private theorem poly_linearInequality_bound :
    ComputableInPolyTime LinearInequality.bound encLinearInequality encIntBin := by
  fun_prop

private theorem length_encLinearInequality_eq (c : LinearInequality) :
    (encLinearInequality c).length =
      (encPair (encList encIntBin) encIntBin (c.coeffs, c.bound)).length := rfl

private theorem foldl_max_ge_mem {α : Type*} (f : α → ℕ) {l : List α} {x : α} (hx : x ∈ l)
    (init : ℕ) : f x ≤ l.foldl (fun a y => max a (f y)) init := by
  have hge : ∀ (l : List α) (a : ℕ), a ≤ l.foldl (fun b y => max b (f y)) a := by
    intro l
    induction l with
    | nil => intro a; exact le_rfl
    | cons y ys ih =>
        intro a; rw [List.foldl_cons]
        exact (le_max_left a (f y)).trans (ih _)
  induction l generalizing init with
  | nil => cases hx
  | cons y ys ih =>
      rw [List.foldl_cons]
      rcases List.mem_cons.mp hx with rfl | hy
      · exact (le_max_right init (f x)).trans (hge ys _)
      · exact ih hy _

private theorem unary_max_poly {α : Type} {encIn : α ↪ List Bool} {f g : α → ℕ}
    (hf : ComputableInPolyTime f encIn encUnary)
    (hg : ComputableInPolyTime g encIn encUnary) :
    ComputableInPolyTime (fun x => max (f x) (g x)) encIn encUnary :=
  ((unary_le' hf hg).ite' hg hf).of_enc_eq fun x => by
    simp only [decide_eq_true_eq]
    split_ifs with h
    · rw [max_eq_right h]
    · rw [max_eq_left (le_of_not_ge h)]

private theorem length_encIntBin_neg (z : ℤ) : (encIntBin (-z)).length = (encIntBin z).length := by
  simp

private theorem length_encLinearInequality_negIneq (c : LinearInequality) :
    (encLinearInequality (negIneq c)).length = (encLinearInequality c).length := by
  have hlist : ∀ l : List ℤ,
      (encList encIntBin (l.map (-·))).length = (encList encIntBin l).length := by
    intro l
    induction l with
    | nil => simp
    | cons z zs ih =>
        simp only [List.map_cons, encList_cons, List.length_append, length_frame,
          length_encIntBin_neg, ih]
  simp only [length_encLinearInequality_eq, negIneq_coeffs, negIneq_bound, length_encPair, hlist,
    length_encIntBin_neg]

private theorem computableInPolyTime_negIneq :
    ComputableInPolyTime negIneq encLinearInequality encLinearInequality := by
  have hmap : ComputableInPolyTime (fun c : LinearInequality => c.coeffs.map (-·))
      encLinearInequality (encList encIntBin) :=
    mapWithInput poly_linearInequality_coeffs (intBin_neg.comp (snd _ _))
  exact poly_linearInequality_mk.comp
    (hmap.prod (intBin_neg.comp poly_linearInequality_bound))

private theorem foldl_max_le_bound {α : Type*} (f : α → ℕ) (l : List α) {init B : ℕ}
    (hinit : init ≤ B) (hf : ∀ x ∈ l, f x ≤ B) :
    l.foldl (fun a x => max a (f x)) init ≤ B := by
  induction l generalizing init with
  | nil => exact hinit
  | cons x xs ih =>
      rw [List.foldl_cons]
      exact ih (max_le hinit (hf x List.mem_cons_self))
        fun y hy => hf y (List.mem_cons_of_mem _ hy)

private theorem natAbs_size_le_encIntBin (z : ℤ) : z.natAbs.size ≤ (encIntBin z).length := by
  rw [length_encIntBin]; omega

private theorem coeff_size_le_encSystem {C : List LinearInequality} {c : LinearInequality}
    (hc : c ∈ C) (j : ℕ) :
    (c.coeffs.getD j 0).natAbs.size ≤ (LPFeasibility.encSystem C).length := by
  by_cases hj : j < c.coeffs.length
  · rw [List.getD_eq_getElem _ _ hj]
    have h1 := natAbs_size_le_encIntBin c.coeffs[j]
    have h2 := length_le_encList_of_mem encIntBin (List.getElem_mem hj)
    have h3 : (encList encIntBin c.coeffs).length ≤ (encLinearInequality c).length := by
      rw [length_encLinearInequality_eq, length_encPair]; dsimp only; omega
    have h4 := length_le_encList_of_mem encLinearInequality hc
    exact h1.trans (h2.trans (h3.trans h4))
  · rw [List.getD_eq_default _ _ (not_lt.mp hj)]; simp

private theorem bound_size_le_encSystem {C : List LinearInequality} {c : LinearInequality}
    (hc : c ∈ C) :
    c.bound.natAbs.size ≤ (LPFeasibility.encSystem C).length := by
  have h1 := natAbs_size_le_encIntBin c.bound
  have h2 : (encIntBin c.bound).length ≤ (encLinearInequality c).length := by
    rw [length_encLinearInequality_eq, length_encPair]; dsimp only; omega
  have h3 := length_le_encList_of_mem encLinearInequality hc
  exact h1.trans (h2.trans h3)

private theorem computableInPolyTime_maxCoeffBits :
    ComputableInPolyTime (fun p : ℕ × List LinearInequality => maxCoeffBits p.1 p.2)
      (encPair encUnary LPFeasibility.encSystem) encUnary := by
  let innerStep : LinearInequality → ℕ → ℕ → ℕ :=
    fun c a j => max a (c.coeffs.getD j 0).natAbs.size
  let outerStep : ℕ → ℕ → LinearInequality → ℕ := fun n acc c =>
    (List.range n).foldl (innerStep c) (max acc c.bound.natAbs.size)
  have hinner : ComputableInPolyTime
      (fun q : (ℕ × ℕ) × LinearInequality =>
        (List.range q.1.1).foldl (innerStep q.2) (max q.1.2 q.2.bound.natAbs.size))
      (encPair (encPair encUnary encUnary) encLinearInequality) encUnary := by
    let encQ := encPair (encPair encUnary encUnary) encLinearInequality
    refine foldlWith (encA := encUnary) (encB := encUnary) (encL := encList encUnary)
      (encP := encLinearInequality) (step := innerStep)
      (snd _ _) (range.comp ((fst _ _).fst'))
      (unary_max_poly ((fst _ _).snd')
        (binary_size.comp (intBin_natAbs.comp (poly_linearInequality_bound.comp (snd _ _)))))
      ?_
      (B := fun q => q.1.2 + (encLinearInequality q.2).length + 2)
      (by
        refine PolyBounded.of_forall_le 4 1 fun q => ?_
        have h1 : q.1.2 ≤ (encQ q).length := by
          have ha : (encUnary q.1.2).length ≤ (encPair encUnary encUnary q.1).length :=
            length_le_encPair_right _ _ _
          have hb : (encPair encUnary encUnary q.1).length ≤ (encQ q).length :=
            length_le_encPair_left _ _ _
          simpa [encUnary_apply] using ha.trans hb
        have h2 : (encLinearInequality q.2).length ≤ (encQ q).length :=
          length_le_encPair_right _ _ _
        dsimp only [encQ] at h1 h2
        simp only [pow_one]
        omega)
      (fun q i _ => ?_)
    · have hget : ComputableInPolyTime
          (fun r : (LinearInequality × ℕ) × ℕ => (r.1.1.coeffs.getD r.2 0).natAbs.size)
          (encPair (encPair encLinearInequality encUnary) encUnary) encUnary :=
        binary_size.comp (intBin_natAbs.comp
          (listGetDWithInput (poly_linearInequality_coeffs.comp ((fst _ _).fst')) (snd _ _) 0))
      exact unary_max_poly ((fst _ _).snd') hget
    · simp only [encUnary_apply, List.length_replicate]
      refine foldl_max_le_bound _ _ ?_ fun j _ => ?_
      · have hbd : q.2.bound.natAbs.size ≤ (encLinearInequality q.2).length := by
          have h1 := natAbs_size_le_encIntBin q.2.bound
          rw [length_encLinearInequality_eq, length_encPair]; dsimp only; omega
        omega
      · by_cases hj : j < q.2.coeffs.length
        · rw [List.getD_eq_getElem _ _ hj]
          have h1 := natAbs_size_le_encIntBin q.2.coeffs[j]
          have h2 := length_le_encList_of_mem encIntBin (List.getElem_mem hj)
          have h3 : (encList encIntBin q.2.coeffs).length ≤ (encLinearInequality q.2).length := by
            rw [length_encLinearInequality_eq, length_encPair]; dsimp only; omega
          omega
        · rw [List.getD_eq_default _ _ (not_lt.mp hj)]; simp
  refine (foldlWith (encA := encLinearInequality) (encB := encUnary)
    (encL := LPFeasibility.encSystem) (encP := encUnary) (step := outerStep)
    (fst _ _) (snd _ _) (const 1) hinner
    (B := fun p => (LPFeasibility.encSystem p.2).length + 2)
    (by
      refine PolyBounded.of_forall_le 2 1 fun p => ?_
      have h1 : (LPFeasibility.encSystem p.2).length ≤
          (encPair encUnary LPFeasibility.encSystem p).length :=
        length_le_encPair_right _ _ _
      simp only [pow_one]; omega)
    (fun p i _ => ?_)).of_enc_eq fun _ => rfl
  simp only [encUnary_apply, List.length_replicate]
  have hinv : ∀ (l : List LinearInequality), (∀ c ∈ l, c ∈ p.2) →
      l.foldl (outerStep p.1) 1 ≤ (LPFeasibility.encSystem p.2).length + 1 := by
    intro l
    have hgen : ∀ (l : List LinearInequality) (init : ℕ),
        init ≤ (LPFeasibility.encSystem p.2).length + 1 →
        (∀ c ∈ l, c ∈ p.2) →
        l.foldl (outerStep p.1) init ≤ (LPFeasibility.encSystem p.2).length + 1 := by
      intro l
      induction l with
      | nil => intro init hi _; exact hi
      | cons c cs ih =>
          intro init hi hmem
          rw [List.foldl_cons]
          refine ih _ ?_ fun y hy => hmem y (List.mem_cons_of_mem _ hy)
          refine foldl_max_le_bound _ _ ?_ fun j _ => ?_
          · exact max_le hi ((bound_size_le_encSystem (hmem c List.mem_cons_self)).trans (by omega))
          · exact (coeff_size_le_encSystem (hmem c List.mem_cons_self) j).trans (by omega)
    exact fun h => hgen l 1 (by omega) h
  exact (hinv (p.2.take i) fun c hc => List.mem_of_mem_take hc).trans (by omega)

private theorem computableInPolyTime_solExp :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => solExp p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary encUnary) encUnary) encUnary := by
  have hn : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => p.1.1)
      (encPair (encPair encUnary encUnary) encUnary) encUnary := (fst _ _).fst'
  have hm : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => p.1.2)
      (encPair (encPair encUnary encUnary) encUnary) encUnary := (fst _ _).snd'
  have hb : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => p.2)
      (encPair (encPair encUnary encUnary) encUnary) encUnary := snd _ _
  have h2nm := unary_add' (unary_mul' (const 2) hn) hm
  have hs1 := binary_size.comp (unary_to_binary.comp h2nm)
  have hs2 := binary_size.comp (unary_to_binary.comp hm)
  exact (unary_add' (unary_mul' h2nm
    (unary_add' (unary_add' (unary_add' hs1 hs2) (unary_mul' (const 2) hb)) (const 3)))
    (const 1)).of_enc_eq fun _ => rfl

private theorem computableInPolyTime_farkasExp :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => farkasExp p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary encUnary) encUnary) encUnary := by
  have hn : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => p.1.1)
      (encPair (encPair encUnary encUnary) encUnary) encUnary := (fst _ _).fst'
  have hm : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => p.1.2)
      (encPair (encPair encUnary encUnary) encUnary) encUnary := (fst _ _).snd'
  have hb : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => p.2)
      (encPair (encPair encUnary encUnary) encUnary) encUnary := snd _ _
  have hs1 := binary_size.comp (unary_to_binary.comp hm)
  have hs2 := binary_size.comp (unary_to_binary.comp (unary_add' hn (const 1)))
  exact (unary_add' (unary_mul' hm
    (unary_add' (unary_add' (unary_add' hs1 hs2) (unary_mul' (const 2) hb)) (const 3)))
    (const 1)).of_enc_eq fun _ => rfl

private abbrev SepParam := (ℕ × ℕ) × (ℚ × List LinearInequality)

private abbrev encSepParam : SepParam ↪ List Bool :=
  encPair (encPair encUnary encNat) (encPair encRat LPFeasibility.encSystem)

private theorem computableInPolyTime_lpPerturbedSep :
    ComputableInPolyTime
      (fun p : SepParam × List ℚ => lpPerturbedSep p.1.1.1 p.1.1.2 p.1.2.1 p.1.2.2 p.2)
      (encPair encSepParam (encList encRat)) (encOption (encList encRat)) := by
  let encP := encPair encSepParam (encList encRat)
  have hn : ComputableInPolyTime (fun p : SepParam × List ℚ => p.1.1.1) encP encUnary :=
    ((fst _ _).fst').fst'
  have hK0 : ComputableInPolyTime (fun p : SepParam × List ℚ => p.1.1.2) encP encNat :=
    ((fst _ _).fst').snd'
  have heps : ComputableInPolyTime (fun p : SepParam × List ℚ => p.1.2.1) encP encRat :=
    ((fst _ _).snd').fst'
  have hC : ComputableInPolyTime (fun p : SepParam × List ℚ => p.1.2.2) encP
      LPFeasibility.encSystem :=
    ((fst _ _).snd').snd'
  have hz : ComputableInPolyTime (fun p : SepParam × List ℚ => p.2) encP (encList encRat) :=
    snd _ _
  have hK0q : ComputableInPolyTime (fun p : SepParam × List ℚ => (p.1.1.2 : ℚ)) encP encRat :=
    rat_natCast.comp hK0
  have hfind1 : ComputableInPolyTime
      (fun p : SepParam × List ℚ =>
        (List.range p.1.1.1).find? fun j => decide ((p.1.1.2 : ℚ) + 1 < p.2.getD j 0))
      encP (encOption encUnary) :=
    findWithInput (range.comp hn)
      (rat_lt' (rat_add' (hK0q.comp (fst _ _)) (const 1))
        (listGetDWithInput (hz.comp (fst _ _)) (snd _ _) 0))
  have hfind2 : ComputableInPolyTime
      (fun p : SepParam × List ℚ =>
        (List.range p.1.1.1).find? fun j => decide (p.2.getD j 0 + (p.1.1.2 : ℚ) < -1))
      encP (encOption encUnary) :=
    findWithInput (range.comp hn)
      (rat_lt' (rat_add' (listGetDWithInput (hz.comp (fst _ _)) (snd _ _) 0)
        (hK0q.comp (fst _ _))) (const (-1)))
  have hrowRat : ComputableInPolyTime
      (fun q : (SepParam × List ℚ) × LinearInequality =>
        (List.range q.1.1.1.1).map fun j => (q.2.coeffs.getD j 0 : ℚ))
      (encPair encP encLinearInequality) (encList encRat) := by
    refine mapWithInput (range.comp (hn.comp (fst _ _))) ?_
    exact rat_intCast.comp
      (listGetDWithInput (poly_linearInequality_coeffs.comp ((fst _ _).snd')) (snd _ _) 0)
  have hfind3 : ComputableInPolyTime
      (fun p : SepParam × List ℚ =>
        p.1.2.2.find? fun c =>
          decide ((c.bound : ℚ) + p.1.2.1 <
            qDot p.1.1.1 ((List.range p.1.1.1).map fun j => (c.coeffs.getD j 0 : ℚ)) p.2))
      encP (encOption encLinearInequality) := by
    refine findWithInput hC ?_
    have hlhs := rat_add' (rat_intCast.comp (poly_linearInequality_bound.comp (snd _ _)))
      (heps.comp (fst _ _))
    have hrhs := computableInPolyTime_qDot (hn.comp (fst _ _)) hrowRat (hz.comp (fst _ _))
    exact rat_lt' hlhs hrhs
  have hunitPos : ComputableInPolyTime
      (fun q : (SepParam × List ℚ) × ℕ =>
        some ((List.range q.1.1.1.1).map fun k => if k = q.2 then (1 : ℚ) else 0))
      (encPair encP encUnary) (encOption (encList encRat)) := by
    refine (optionSome (encList encRat)).comp (mapWithInput (range.comp (hn.comp (fst _ _))) ?_)
    have heq : ComputableInPolyTime
        (fun r : ((SepParam × List ℚ) × ℕ) × ℕ => decide (r.2 = r.1.2))
        (encPair (encPair encP encUnary) encUnary) encBool :=
      (unary_beq (snd _ _) ((fst _ _).snd')).of_enc_eq fun _ =>
        congrArg encBool (Bool.eq_iff_iff.2 (by simp))
    exact (heq.ite' (const (encOut := encRat) (1 : ℚ))
      (const (encOut := encRat) (0 : ℚ))).of_enc_eq fun _ => by simp
  have hunitNeg : ComputableInPolyTime
      (fun q : (SepParam × List ℚ) × ℕ =>
        some ((List.range q.1.1.1.1).map fun k => if k = q.2 then (-1 : ℚ) else 0))
      (encPair encP encUnary) (encOption (encList encRat)) := by
    refine (optionSome (encList encRat)).comp (mapWithInput (range.comp (hn.comp (fst _ _))) ?_)
    have heq : ComputableInPolyTime
        (fun r : ((SepParam × List ℚ) × ℕ) × ℕ => decide (r.2 = r.1.2))
        (encPair (encPair encP encUnary) encUnary) encBool :=
      (unary_beq (snd _ _) ((fst _ _).snd')).of_enc_eq fun _ =>
        congrArg encBool (Bool.eq_iff_iff.2 (by simp))
    exact (heq.ite' (const (encOut := encRat) (-1 : ℚ))
      (const (encOut := encRat) (0 : ℚ))).of_enc_eq fun _ => by simp
  have hbranch3 : ComputableInPolyTime
      (fun p : SepParam × List ℚ =>
        (p.1.2.2.find? fun c =>
          decide ((c.bound : ℚ) + p.1.2.1 <
            qDot p.1.1.1 ((List.range p.1.1.1).map fun j => (c.coeffs.getD j 0 : ℚ)) p.2)).elim
          none (fun c => some ((List.range p.1.1.1).map fun j => (c.coeffs.getD j 0 : ℚ))))
      encP (encOption (encList encRat)) :=
    optionElimWithInput
      (body := fun p c => some ((List.range p.1.1.1).map fun j => (c.coeffs.getD j 0 : ℚ)))
      hfind3 (const none) ((optionSome (encList encRat)).comp hrowRat)
  have hbranch2 := optionElimWithInput
    (body := fun p j => some ((List.range p.1.1.1).map fun k => if k = j then (-1 : ℚ) else 0))
    hfind2 hbranch3 hunitNeg
  have hbranch1 := optionElimWithInput
    (body := fun p j => some ((List.range p.1.1.1).map fun k => if k = j then (1 : ℚ) else 0))
    hfind1 hbranch2 hunitPos
  exact hbranch1.of_enc_eq fun p =>
    congrArg (encOption (encList encRat))
      (lpPerturbedSep_eq_elim p.1.1.1 p.1.1.2 p.1.2.1 p.1.2.2 p.2)

private def lpFeasPar (p : ℕ × List LinearInequality) : Params :=
  let b := maxCoeffBits p.1 p.2
  let m := p.2.length
  let K0 := 2 ^ solExp p.1 m b
  let epsExp := farkasExp p.1 m b + m.size + 2
  let rExp := epsExp + p.1.size + b + 2
  let r : ℚ := 1 / (2 ^ rExp : ℕ)
  let R : ℚ := (p.1 * (K0 + 1) : ℕ)
  mkParams p.1 r R []

private def lpFeasInit (p : ℕ × List LinearInequality) : State :=
  let b := maxCoeffBits p.1 p.2
  let m := p.2.length
  let K0 := 2 ^ solExp p.1 m b
  let R : ℚ := (p.1 * (K0 + 1) : ℕ)
  initState p.1 R []

private def lpFeasExt (p : ℕ × List LinearInequality) : SepParam :=
  let b := maxCoeffBits p.1 p.2
  let m := p.2.length
  let K0 := 2 ^ solExp p.1 m b
  let epsExp := farkasExp p.1 m b + m.size + 2
  let eps : ℚ := 1 / (2 ^ epsExp : ℕ)
  ((p.1, K0), (eps, p.2))

private def lpFeasSep (q : SepParam) (z : List ℚ) : Option (List ℚ) :=
  lpPerturbedSep q.1.1 q.1.2 q.2.1 q.2.2 z

private abbrev encLPIn : (ℕ × List LinearInequality) ↪ List Bool :=
  encPair encUnary LPFeasibility.encSystem

private theorem poly_lpFeas_n :
    ComputableInPolyTime (fun p : ℕ × List LinearInequality => p.1) encLPIn encUnary :=
  fst _ _

private theorem poly_lpFeas_C :
    ComputableInPolyTime (fun p : ℕ × List LinearInequality => p.2) encLPIn
      LPFeasibility.encSystem :=
  snd _ _

private theorem poly_lpFeas_m :
    ComputableInPolyTime (fun p : ℕ × List LinearInequality => p.2.length) encLPIn encUnary :=
  (length (enc := encLinearInequality)).comp poly_lpFeas_C

private theorem poly_lpFeas_K0 :
    ComputableInPolyTime
      (fun p : ℕ × List LinearInequality => 2 ^ solExp p.1 p.2.length (maxCoeffBits p.1 p.2))
      encLPIn encNat :=
  binary_two_pow.comp
    (computableInPolyTime_solExp.comp
      ((poly_lpFeas_n.prod poly_lpFeas_m).prod computableInPolyTime_maxCoeffBits))

private theorem poly_lpFeas_epsExp :
    ComputableInPolyTime
      (fun p : ℕ × List LinearInequality =>
        farkasExp p.1 p.2.length (maxCoeffBits p.1 p.2) + p.2.length.size + 2)
      encLPIn encUnary :=
  unary_add'
    (unary_add'
      (computableInPolyTime_farkasExp.comp
        ((poly_lpFeas_n.prod poly_lpFeas_m).prod computableInPolyTime_maxCoeffBits))
      (binary_size.comp (unary_to_binary.comp poly_lpFeas_m)))
    (const 2)

private theorem poly_lpFeas_R :
    ComputableInPolyTime
      (fun p : ℕ × List LinearInequality =>
        ((p.1 * (2 ^ solExp p.1 p.2.length (maxCoeffBits p.1 p.2) + 1) : ℕ) : ℚ))
      encLPIn encRat :=
  rat_natCast.comp
    (binary_mul' (unary_to_binary.comp poly_lpFeas_n) (binary_add' poly_lpFeas_K0 (const 1)))

private theorem computableInPolyTime_lpFeasible_params :
    ComputableInPolyTime lpFeasPar encLPIn encParams := by
  have hrExp : ComputableInPolyTime
      (fun p : ℕ × List LinearInequality =>
        farkasExp p.1 p.2.length (maxCoeffBits p.1 p.2) + p.2.length.size + 2 +
          p.1.size + maxCoeffBits p.1 p.2 + 2)
      encLPIn encUnary :=
    unary_add'
      (unary_add'
        (unary_add' poly_lpFeas_epsExp (binary_size.comp (unary_to_binary.comp poly_lpFeas_n)))
        computableInPolyTime_maxCoeffBits)
      (const 2)
  have hr : ComputableInPolyTime
      (fun p : ℕ × List LinearInequality =>
        (1 : ℚ) / (2 ^ (farkasExp p.1 p.2.length (maxCoeffBits p.1 p.2) + p.2.length.size + 2 +
          p.1.size + maxCoeffBits p.1 p.2 + 2) : ℕ))
      encLPIn encRat :=
    rat_div' (const 1) (rat_natCast.comp (binary_two_pow.comp hrExp))
  exact (computableInPolyTime_mkParams poly_lpFeas_n hr poly_lpFeas_R (const [])).of_enc_eq
    fun _ => rfl

private theorem computableInPolyTime_lpFeasible_init :
    ComputableInPolyTime lpFeasInit encLPIn encState :=
  (computableInPolyTime_initState poly_lpFeas_n poly_lpFeas_R (const [])).of_enc_eq fun _ => rfl

private theorem computableInPolyTime_lpFeasible_ext :
    ComputableInPolyTime lpFeasExt encLPIn encSepParam := by
  have heps : ComputableInPolyTime
      (fun p : ℕ × List LinearInequality =>
        (1 : ℚ) / (2 ^ (farkasExp p.1 p.2.length (maxCoeffBits p.1 p.2) + p.2.length.size + 2) : ℕ))
      encLPIn encRat :=
    rat_div' (const 1) (rat_natCast.comp (binary_two_pow.comp poly_lpFeas_epsExp))
  exact ((poly_lpFeas_n.prod poly_lpFeas_K0).prod (heps.prod poly_lpFeas_C)).of_enc_eq fun _ => rfl

private theorem lpFeasible_eq_ite (p : ℕ × List LinearInequality) :
    lpFeasible p.1 p.2 =
      if decide (p.1 = 0) = true then p.2.all fun c => decide (0 ≤ c.bound)
      else (run (lpFeasPar p) (lpFeasSep (lpFeasExt p)) (lpFeasInit p)).isSome := by
  by_cases h0 : p.1 = 0
  · rw [h0, lpFeasible_zero]; simp
  · rw [lpFeasible_of_ne_zero h0]; simp only [h0, decide_false, Bool.false_eq_true, ↓reduceIte]; rfl

/-- **Khachiyan's ellipsoid feasibility decider `lpFeasible` is computable in polynomial time**
on multi-tape Turing machines. -/
theorem computableInPolyTime_lpFeasible :
    ComputableInPolyTime (fun p : ℕ × List LinearInequality => lpFeasible p.1 p.2)
      (encPair encUnary LPFeasibility.encSystem) encBool := by
  let encP := encPair encUnary LPFeasibility.encSystem
  have hn : ComputableInPolyTime (fun p : ℕ × List LinearInequality => p.1) encP encUnary :=
    fst _ _
  have hC : ComputableInPolyTime (fun p : ℕ × List LinearInequality => p.2) encP
      LPFeasibility.encSystem := snd _ _
  have hrun : ComputableInPolyTime
      (fun p : ℕ × List LinearInequality =>
        run (lpFeasPar p) (lpFeasSep (lpFeasExt p)) (lpFeasInit p))
      encP (encOption (encList encRat)) :=
    computableInPolyTime_run
      computableInPolyTime_lpFeasible_params computableInPolyTime_lpFeasible_ext
      computableInPolyTime_lpFeasible_init computableInPolyTime_lpPerturbedSep
  have hbr0 : ComputableInPolyTime
      (fun p : ℕ × List LinearInequality => p.2.all fun c => decide (0 ≤ c.bound)) encP encBool :=
    allWithInput hC (intBin_le' (const 0) (poly_linearInequality_bound.comp (snd _ _)))
  have hcond : ComputableInPolyTime (fun p : ℕ × List LinearInequality => decide (p.1 = 0))
      encP encBool :=
    (unary_beq hn (const 0)).of_enc_eq fun _ => congrArg encBool (Bool.eq_iff_iff.2 (by simp))
  exact (hcond.ite' hbr0 (optionIsSome hrun)).of_enc_eq fun p =>
    congrArg encBool (lpFeasible_eq_ite p)

@[fun_prop]
theorem computableInPolyTime_lpFeasible' {α : Type} {encIn : α ↪ List Bool}
    {n : α → ℕ} {C : α → List LinearInequality}
    (hn : ComputableInPolyTime n encIn encUnary)
    (hC : ComputableInPolyTime C encIn LPFeasibility.encSystem) :
    ComputableInPolyTime (fun a => lpFeasible (n a) (C a)) encIn encBool :=
  computableInPolyTime_lpFeasible.comp (hn.prod hC)

/-- **Rational linear programming feasibility is in `P`** (Khachiyan 1979). -/
theorem lpFeasibility_mem_P :
    LPFeasibility ∈ P LPFeasibility.encSystem := by
  let maxCols : List LinearInequality → ℕ :=
    fun C => C.foldl (fun acc c => max acc c.coeffs.length) 0
  have hmaxCols_ge : ∀ (C : List LinearInequality) (c : LinearInequality),
      c ∈ C → c.coeffs.length ≤ maxCols C := by
    intro C c hc
    exact foldl_max_ge_mem (fun x : LinearInequality => x.coeffs.length) hc 0
  have hmaxCols_poly : ComputableInPolyTime maxCols LPFeasibility.encSystem encUnary := by
    refine foldlWith (encA := encLinearInequality) (encB := encUnary)
      (encL := LPFeasibility.encSystem) (encP := encUnary)
      (step := fun _ acc c => max acc c.coeffs.length)
      (const 0) id' (const 0)
      (unary_max_poly ((fst _ _).snd')
        ((length (enc := encIntBin)).comp (poly_linearInequality_coeffs.comp (snd _ _))))
      (B := fun C => (LPFeasibility.encSystem C).length + 1)
      (by
        refine PolyBounded.of_forall_le 2 1 fun C => ?_
        simp only [pow_one]; omega)
      (fun C i _ => ?_)
    simp only [encUnary_apply, List.length_replicate]
    refine foldl_max_le_bound (fun c : LinearInequality => c.coeffs.length) (C.take i)
      (Nat.zero_le _) fun c hc => ?_
    have hcC := List.mem_of_mem_take hc
    have h1 : c.coeffs.length ≤ (encList encIntBin c.coeffs).length :=
      length_le_length_encList _ _
    have h2 : (encList encIntBin c.coeffs).length ≤ (encLinearInequality c).length := by
      rw [length_encLinearInequality_eq, length_encPair]; dsimp only; omega
    have h3 : (encLinearInequality c).length ≤ (LPFeasibility.encSystem C).length :=
      length_le_encList_of_mem encLinearInequality hcC
    omega
  refine mem_P.mpr ⟨fun C => lpFeasible (maxCols C) C,
    computableInPolyTime_lpFeasible.comp (hmaxCols_poly.prod id'), fun C => ?_⟩
  rw [LPFeasibility.mem_iff_exists_mulVec_le (hmaxCols_ge C), lpFeasible_eq_true_iff_rat]

/-! ### 2. Polynomial-time certificates for `lpSolveFeasible` and `lpMinimize` -/

private theorem computableInPolyTime_unitRow {α : Type} {encIn : α ↪ List Bool}
    {n j : α → ℕ} {v : α → ℤ}
    (hn : ComputableInPolyTime n encIn encUnary)
    (hj : ComputableInPolyTime j encIn encUnary)
    (hv : ComputableInPolyTime v encIn encIntBin) :
    ComputableInPolyTime (fun x => unitRow (n x) (j x) (v x)) encIn (encList encIntBin) := by
  refine (mapWithInput (range.comp hn) ?_).of_enc_eq fun _ => rfl
  have heq : ComputableInPolyTime (fun p : α × ℕ => decide (p.2 = j p.1))
      (encPair encIn encUnary) encBool :=
    (unary_beq (snd _ _) (hj.comp (fst _ _))).of_enc_eq fun _ =>
      congrArg encBool (Bool.eq_iff_iff.2 (by simp))
  exact (heq.ite' (hv.comp (fst _ _)) (const 0)).of_enc_eq fun _ => by simp

attribute [local fun_prop] computableInPolyTime_unitRow computableInPolyTime_negIneq

private theorem computableInPolyTime_boxConstraints :
    ComputableInPolyTime (fun p : ℕ × ℕ => boxConstraints p.1 p.2)
      (encPair encUnary encNat) LPFeasibility.encSystem := by
  have h : (fun p : ℕ × ℕ => boxConstraints p.1 p.2) =
      fun p => (List.range p.1).flatMap fun j =>
        [LinearInequality.mk (unitRow p.1 j 1) (p.2 : ℤ),
         LinearInequality.mk (unitRow p.1 j (-1)) (p.2 : ℤ)] := rfl
  rw [h]
  fun_prop

private theorem computableInPolyTime_tightenStep :
    ComputableInPolyTime
      (fun q : (ℕ × (List LinearInequality × List LinearInequality)) × LinearInequality =>
        let trial := negIneq q.2 :: q.1.2.1
        if lpFeasible q.1.1 trial then (trial, q.2 :: q.1.2.2) else q.1.2)
      (encPair (encPair encUnary (encPair LPFeasibility.encSystem LPFeasibility.encSystem))
        encLinearInequality)
      (encPair LPFeasibility.encSystem LPFeasibility.encSystem) := by
  fun_prop

private theorem computableInPolyTime_tightenLoop :
    ComputableInPolyTime (fun p : ℕ × List LinearInequality => tightenLoop p.1 p.2)
      (encPair encUnary LPFeasibility.encSystem)
      (encPair LPFeasibility.encSystem LPFeasibility.encSystem) := by
  let encP := encPair encUnary LPFeasibility.encSystem
  let encSt := encPair LPFeasibility.encSystem LPFeasibility.encSystem
  let step : ℕ → List LinearInequality × List LinearInequality → LinearInequality →
      List LinearInequality × List LinearInequality := fun n st c =>
    let trial := negIneq c :: st.1
    if lpFeasible n trial then (trial, c :: st.2) else st
  refine (foldlWith (encA := encLinearInequality) (encB := encSt)
    (encL := LPFeasibility.encSystem) (encP := encUnary) (step := step)
    (fst _ _) (snd _ _) ((snd _ _).prod (const [])) computableInPolyTime_tightenStep
    (B := fun p => 10 * (encList encLinearInequality p.2).length + 10)
    (by
      refine PolyBounded.of_forall_le 10 1 fun p => ?_
      have h1 : (encList encLinearInequality p.2).length ≤ (encP p).length :=
        length_le_encPair_right _ _ _
      dsimp only [encP, LPFeasibility.encSystem] at h1 ⊢
      simp only [pow_one]; omega)
    (fun p i _ => ?_)).of_enc_eq fun _ => rfl
  -- Bound `(encSt st).length` along any prefix of `p.2`.
  have hinv : ∀ (l : List LinearInequality),
      let r := l.foldl (step p.1) (p.2, [])
      (encList encLinearInequality r.1).length ≤
        (encList encLinearInequality p.2).length + (encList encLinearInequality l).length ∧
      (encList encLinearInequality r.2).length ≤ (encList encLinearInequality l).length := by
    intro l
    induction l using List.reverseRecOn with
    | nil => simp
    | append_singleton l c ih =>
        rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
        have hlen_app : (encList encLinearInequality (l ++ [c])).length =
            (encList encLinearInequality l).length + (2 * (encLinearInequality c).length + 1) := by
          simp only [encList_append, List.length_append, encList_cons,
            encList_nil, List.append_nil, length_frame]
        have h1 := ih.1; have h2 := ih.2
        change
          (encList encLinearInequality (step p.1 (l.foldl (step p.1) (p.2, [])) c).1).length ≤ _ ∧
          (encList encLinearInequality (step p.1 (l.foldl (step p.1) (p.2, [])) c).2).length ≤ _
        dsimp only [step] at h1 h2 ⊢
        split_ifs
        · simp only [encList_cons, List.length_append, length_frame,
            length_encLinearInequality_negIneq]
          constructor <;> omega
        · constructor <;> omega
  have htake_le : (encList encLinearInequality (p.2.take i)).length ≤
      (encList encLinearInequality p.2).length := by
    calc (encList encLinearInequality (p.2.take i)).length
        ≤ (encList encLinearInequality (p.2.take i)).length +
            (encList encLinearInequality (p.2.drop i)).length := Nat.le_add_right _ _
      _ = (encList encLinearInequality (p.2.take i ++ p.2.drop i)).length := by
          simp only [encList_append, List.length_append]
      _ = (encList encLinearInequality p.2).length := by rw [List.take_append_drop]
  obtain ⟨h1, h2⟩ := hinv (p.2.take i)
  simp only [encSt, LPFeasibility.encSystem, length_encPair]
  omega

private theorem computableInPolyTime_eqsToLinearSystem :
    ComputableInPolyTime (fun p : ℕ × List LinearInequality => eqsToLinearSystem p.1 p.2)
      (encPair encUnary LPFeasibility.encSystem) LinearSystemInput.enc := by
  have h : (fun p : ℕ × List LinearInequality => eqsToLinearSystem p.1 p.2) =
      fun p => LinearSystemInput.mk
        (Cslib.RowTable.mk p.2.length p.1
          (p.2.map fun c => (List.range p.1).map fun j => (c.coeffs.getD j 0 : ℚ)))
        (p.2.map fun c => (c.bound : ℚ)) := rfl
  rw [h]
  fun_prop

/-- **Exact rational LP feasible-point solver `lpSolveFeasible` is computable in polynomial
time** on multi-tape Turing machines. -/
theorem computableInPolyTime_lpSolveFeasible :
    ComputableInPolyTime (fun p : ℕ × List LinearInequality => lpSolveFeasible p.1 p.2)
      (encPair encUnary LPFeasibility.encSystem) (encOption (encList encRat)) := by
  let encP := encPair encUnary LPFeasibility.encSystem
  have hn : ComputableInPolyTime (fun p : ℕ × List LinearInequality => p.1) encP encUnary :=
    fst _ _
  have hC : ComputableInPolyTime (fun p : ℕ × List LinearInequality => p.2) encP
      LPFeasibility.encSystem :=
    snd _ _
  have hm : ComputableInPolyTime (fun p : ℕ × List LinearInequality => p.2.length) encP encUnary :=
    (length (enc := encLinearInequality)).comp hC
  have hb := computableInPolyTime_maxCoeffBits
  have hK0 : ComputableInPolyTime
      (fun p : ℕ × List LinearInequality => 2 ^ solExp p.1 p.2.length (maxCoeffBits p.1 p.2))
      encP encNat :=
    binary_two_pow.comp (computableInPolyTime_solExp.comp ((hn.prod hm).prod hb))
  have hboxC : ComputableInPolyTime
      (fun p : ℕ × List LinearInequality =>
        p.2 ++ boxConstraints p.1 (2 ^ solExp p.1 p.2.length (maxCoeffBits p.1 p.2)))
      encP LPFeasibility.encSystem :=
    (listAppend encLinearInequality).comp
      (hC.prod (computableInPolyTime_boxConstraints.comp (hn.prod hK0)))
  have heqs : ComputableInPolyTime
      (fun p : ℕ × List LinearInequality =>
        (tightenLoop p.1
          (p.2 ++ boxConstraints p.1 (2 ^ solExp p.1 p.2.length (maxCoeffBits p.1 p.2)))).2)
      encP LPFeasibility.encSystem :=
    (computableInPolyTime_tightenLoop.comp (hn.prod hboxC)).snd'
  have hsolve : ComputableInPolyTime
      (fun p : ℕ × List LinearInequality =>
        (ratSolve (eqsToLinearSystem p.1
          (tightenLoop p.1 (p.2 ++ boxConstraints p.1
            (2 ^ solExp p.1 p.2.length (maxCoeffBits p.1 p.2)))).2)).solution)
      encP (encOption (encList encRat)) := by
    have hsys := computableInPolyTime_eqsToLinearSystem.comp (hn.prod heqs)
    have hres := ratSolve_computableInPolyTime.comp hsys
    have hproj : ComputableInPolyTime LinearSolveResult.solution LinearSolveResult.enc
        (encOption (encList encRat)) := by fun_prop
    exact hproj.comp hres
  have hfeas := computableInPolyTime_lpFeasible
  have hfeas0 := computableInPolyTime_lpFeasible.comp ((const 0).prod hC)
  have hbr0 := hfeas0.ite' (const (encOut := encOption (encList encRat)) (some ([] : List ℚ)))
    (const (encOut := encOption (encList encRat)) (none : Option (List ℚ)))
  have hcond0 : ComputableInPolyTime (fun p : ℕ × List LinearInequality => decide (p.1 = 0))
      encP encBool :=
    (unary_beq hn (const 0)).of_enc_eq fun _ => congrArg encBool (Bool.eq_iff_iff.2 (by simp))
  have hbrPos := (bool_not.comp hfeas).ite'
    (const (encOut := encOption (encList encRat)) (none : Option (List ℚ))) hsolve
  exact (hcond0.ite' hbr0 hbrPos).of_enc_eq fun p => by
    by_cases h0 : p.1 = 0
    · rw [h0, lpSolveFeasible_zero]; simp only [decide_true, ↓reduceIte]; rfl
    · rw [lpSolveFeasible_of_ne_zero h0]; simp only [h0, decide_false, Bool.false_eq_true,
        ↓reduceIte]; rfl

private theorem computableInPolyTime_primalDualSystem :
    ComputableInPolyTime
      (fun p : (ℕ × List LinearInequality) × List ℤ => primalDualSystem p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary LPFeasibility.encSystem) (encList encIntBin))
      LPFeasibility.encSystem := by
  have h : (fun p : (ℕ × List LinearInequality) × List ℤ => primalDualSystem p.1.1 p.1.2 p.2) =
      fun p =>
        let m := p.1.2.length
        (p.1.2.map fun c =>
          LinearInequality.mk ((List.range p.1.1).map fun j => c.coeffs.getD j 0) c.bound) ++
        ((List.range m).map fun i =>
          LinearInequality.mk (unitRow (p.1.1 + m) (p.1.1 + i) (-1)) 0) ++
        ((List.range p.1.1).flatMap fun j =>
          [LinearInequality.mk (List.replicate p.1.1 0 ++ p.1.2.map fun c => c.coeffs.getD j 0)
              (-(p.2.getD j 0)),
           LinearInequality.mk (List.replicate p.1.1 0 ++ p.1.2.map fun c => -(c.coeffs.getD j 0))
              (p.2.getD j 0)]) ++
        [LinearInequality.mk
          (((List.range p.1.1).map fun j => p.2.getD j 0) ++ p.1.2.map fun c => c.bound) 0] :=
    rfl
  rw [h]
  fun_prop

/-- **Exact rational LP minimizer `lpMinimize` is computable in polynomial time** on multi-tape
Turing machines. -/
theorem computableInPolyTime_lpMinimize :
    ComputableInPolyTime
      (fun p : (ℕ × List LinearInequality) × List ℤ => lpMinimize p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary LPFeasibility.encSystem) (encList encIntBin))
      (encOption (encList encRat)) := by
  let encP := encPair (encPair encUnary LPFeasibility.encSystem) (encList encIntBin)
  have hn : ComputableInPolyTime (fun p : (ℕ × List LinearInequality) × List ℤ => p.1.1)
      encP encUnary := (fst _ _).fst'
  have hC : ComputableInPolyTime (fun p : (ℕ × List LinearInequality) × List ℤ => p.1.2)
      encP LPFeasibility.encSystem := (fst _ _).snd'
  have hm : ComputableInPolyTime (fun p : (ℕ × List LinearInequality) × List ℤ => p.1.2.length)
      encP encUnary := (length (enc := encLinearInequality)).comp hC
  have hsolve : ComputableInPolyTime
      (fun p : (ℕ × List LinearInequality) × List ℤ =>
        lpSolveFeasible (p.1.1 + p.1.2.length) (primalDualSystem p.1.1 p.1.2 p.2))
      encP (encOption (encList encRat)) :=
    computableInPolyTime_lpSolveFeasible.comp
      ((unary_add' hn hm).prod computableInPolyTime_primalDualSystem)
  exact (optionMapWithInput (f := fun p z => z.take p.1.1) hsolve
    (listTakeWithInput (snd _ _) (hn.comp (fst _ _)))).of_enc_eq fun p => by
    rw [lpMinimize_eq_map]

end EllipsoidLP

end Optimization

end PaperLib
