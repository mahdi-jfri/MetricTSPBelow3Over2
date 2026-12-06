module

public import MetricTSP.Algorithm.HeldKarpLP
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Rat
public import Mathlib.Algebra.Polynomial.Eval.Defs
import PaperLib.Optimization.LinearProgramming.EllipsoidComplexity
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import Mathlib.Data.Rat.Cast.Order

/-!
# Polynomial-time computability and bit-size bounds for the Held–Karp LP solver

This module proves that `heldKarpSolve : List ℕ → List ℚ` is computable in polynomial time on a
multi-tape Turing machine (`heldKarpSolve_polyTime`), using the closure rules of `cslib-frontier`
and PaperLib's `computableInPolyTime_lpMinimize`.

From `ComputableInPolyTime.polyBounded_length` and the binary encoding `encRat`, it then derives
`heldKarpSolve_bitSize`: there is a polynomial `p : Polynomial ℕ` such that every rational entry
`q ∈ heldKarpSolve inst` satisfies `|q.num| < 2 ^ p.eval L`, `q.den < 2 ^ p.eval L`, and
`q ≠ 0 → 2 ^ (-p.eval L) ≤ |(q : ℝ)|` where `L = (encList encNat inst).length`. This provides the
polynomial bit-size bound used in place of extremality. See `README.md`, "Where the proof departs
from the paper".
-/

public section

namespace MetricTSP

open Cslib.Complexity PaperLib.Optimization.EllipsoidLP
open Turing.MultiTapeTM ComputableInPolyTime

/-! ## Polynomial-time certificates for the compact LP builder -/

private theorem computableInPolyTime_edgePairs :
    ComputableInPolyTime edgePairs encUnary (encList (encPair encUnary encUnary)) := by
  unfold edgePairs
  fun_prop

private theorem computableInPolyTime_hkNumVars :
    ComputableInPolyTime hkNumVars encUnary encUnary := by
  have hep := computableInPolyTime_edgePairs
  unfold hkNumVars
  have hlen : ComputableInPolyTime (fun n => (edgePairs n).length) encUnary encUnary :=
    (length (enc := encPair encUnary encUnary)).comp hep
  have hrest : ComputableInPolyTime (fun n => (n - 1) * n * n) encUnary encUnary := by
    fun_prop
  exact unary_add' hlen hrest

private theorem computableInPolyTime_hkNonneg :
    ComputableInPolyTime hkNonneg encUnary LPFeasibility.encSystem := by
  have hN := computableInPolyTime_hkNumVars
  unfold hkNonneg
  fun_prop

private theorem computableInPolyTime_hkDegree :
    ComputableInPolyTime hkDegree encUnary LPFeasibility.encSystem := by
  have hep := computableInPolyTime_edgePairs
  unfold hkDegree
  fun_prop

private theorem computableInPolyTime_hkCap :
    ComputableInPolyTime hkCap encUnary LPFeasibility.encSystem := by
  have hep := computableInPolyTime_edgePairs
  unfold hkCap
  fun_prop

private theorem computableInPolyTime_hkFlowOut :
    ComputableInPolyTime hkFlowOut encUnary LPFeasibility.encSystem := by
  have hep := computableInPolyTime_edgePairs
  have hlen : ComputableInPolyTime (fun n => (edgePairs n).length) encUnary encUnary :=
    (length (enc := encPair encUnary encUnary)).comp hep
  unfold hkFlowOut hkFlowBlock
  fun_prop

private theorem computableInPolyTime_hkFlowCons :
    ComputableInPolyTime hkFlowCons encUnary LPFeasibility.encSystem := by
  have hep := computableInPolyTime_edgePairs
  have hlen : ComputableInPolyTime (fun n => (edgePairs n).length) encUnary encUnary :=
    (length (enc := encPair encUnary encUnary)).comp hep
  unfold hkFlowCons hkFlowBlock
  fun_prop

private theorem computableInPolyTime_hkSystem :
    ComputableInPolyTime hkSystem encUnary LPFeasibility.encSystem := by
  have h1 := computableInPolyTime_hkNonneg
  have h2 := computableInPolyTime_hkDegree
  have h3 := computableInPolyTime_hkCap
  have h4 := computableInPolyTime_hkFlowOut
  have h5 := computableInPolyTime_hkFlowCons
  unfold hkSystem
  fun_prop

private theorem computableInPolyTime_hkObjective :
    ComputableInPolyTime (fun p : ℕ × List ℕ => hkObjective p.1 p.2)
      (encPair encUnary (encList encNat)) (encList encIntBin) := by
  have hep : ComputableInPolyTime (fun p : ℕ × List ℕ => edgePairs p.1)
      (encPair encUnary (encList encNat)) (encList (encPair encUnary encUnary)) :=
    computableInPolyTime_edgePairs.comp (fst encUnary (encList encNat))
  unfold hkObjective
  fun_prop

private theorem computableInPolyTime_hkNumCities_binary :
    ComputableInPolyTime hkNumCities (encList encNat) encNat := by
  have hhead : ComputableInPolyTime (fun inst : List ℕ => inst.headD 0) (encList encNat) encNat :=
    headD (encA := encNat) (encL := encList encNat) 0
  have hlen_u : ComputableInPolyTime (fun inst : List ℕ => inst.length)
      (encList encNat) encUnary :=
    length (enc := encNat)
  have hlen_b : ComputableInPolyTime (fun inst : List ℕ => inst.length)
      (encList encNat) encNat :=
    unary_to_binary.comp hlen_u
  have hsq : ComputableInPolyTime (fun inst : List ℕ => inst.headD 0 * inst.headD 0 + 1)
      (encList encNat) encNat := by
    have hmul : ComputableInPolyTime (fun inst : List ℕ => inst.headD 0 * inst.headD 0)
        (encList encNat) encNat :=
      binary_mul.comp (hhead.prod hhead)
    exact binary_add.comp (hmul.prod (const 1))
  have hcond : ComputableInPolyTime
      (fun inst : List ℕ => inst.length == inst.headD 0 * inst.headD 0 + 1)
      (encList encNat) encBool :=
    ComputableInPolyTime.beq hlen_b hsq
  unfold hkNumCities
  exact ComputableInPolyTime.ite hcond hhead (const 0)

private theorem computableInPolyTime_hkNumCities :
    ComputableInPolyTime hkNumCities (encList encNat) encUnary :=
  binary_to_unary_bounded computableInPolyTime_hkNumCities_binary
    (length (enc := encNat)) hkNumCities_le_length

/-! ## Main polynomial-time certificate and bit-size bounds -/

section Main

attribute [local irreducible] lpMinimize hkNumVars hkSystem hkObjective hkNumCities edgePairs

/-- **Polynomial-time computability of the Held–Karp LP solver**: `heldKarpSolve` is computable in
polynomial time on a multi-tape Turing machine (for all input lists, including malformed ones). -/
theorem heldKarpSolve_polyTime :
    ComputableInPolyTime heldKarpSolve (encList encNat) (encList encRat) := by
  have hn := computableInPolyTime_hkNumCities
  have hN : ComputableInPolyTime (fun inst : List ℕ => hkNumVars (hkNumCities inst))
      (encList encNat) encUnary :=
    computableInPolyTime_hkNumVars.comp hn
  have hsys : ComputableInPolyTime (fun inst : List ℕ => hkSystem (hkNumCities inst))
      (encList encNat) LPFeasibility.encSystem :=
    computableInPolyTime_hkSystem.comp hn
  have hobj : ComputableInPolyTime (fun inst : List ℕ => hkObjective (hkNumCities inst) inst)
      (encList encNat) (encList encIntBin) :=
    computableInPolyTime_hkObjective.comp (hn.prod id')
  have hlp : ComputableInPolyTime
      (fun inst : List ℕ =>
        lpMinimize (hkNumVars (hkNumCities inst)) (hkSystem (hkNumCities inst))
          (hkObjective (hkNumCities inst) inst))
      (encList encNat) (encOption (encList encRat)) :=
    computableInPolyTime_lpMinimize.comp ((hN.prod hsys).prod hobj)
  have hget : ComputableInPolyTime
      (fun inst : List ℕ =>
        (lpMinimize (hkNumVars (hkNumCities inst)) (hkSystem (hkNumCities inst))
          (hkObjective (hkNumCities inst) inst)).getD [])
      (encList encNat) (encList encRat) :=
    (optionGetD (encList encRat)).comp (hlp.prod (const []))
  have hmlen : ComputableInPolyTime (fun inst : List ℕ => (edgePairs (hkNumCities inst)).length)
      (encList encNat) encUnary :=
    ((length (enc := encPair encUnary encUnary)).comp computableInPolyTime_edgePairs).comp hn
  have htake : ComputableInPolyTime
      (fun inst : List ℕ =>
        ((lpMinimize (hkNumVars (hkNumCities inst)) (hkSystem (hkNumCities inst))
          (hkObjective (hkNumCities inst) inst)).getD []).take
          (edgePairs (hkNumCities inst)).length)
      (encList encNat) (encList encRat) :=
    listTakeWithInput hget hmlen
  have hcond : ComputableInPolyTime (fun inst : List ℕ => decide (hkNumCities inst < 3))
      (encList encNat) encBool :=
    unary_lt' hn (const 3)
  have hite : ComputableInPolyTime
      (fun inst : List ℕ =>
        if hkNumCities inst < 3 then []
        else ((lpMinimize (hkNumVars (hkNumCities inst)) (hkSystem (hkNumCities inst))
          (hkObjective (hkNumCities inst) inst)).getD []).take
          (edgePairs (hkNumCities inst)).length)
      (encList encNat) (encList encRat) :=
    ite_decide hcond (const []) htake
  exact hite.of_enc_eq fun inst => by rw [heldKarpSolve]

end Main

/-- **Polynomial bit-size bound for `heldKarpSolve`**:
there is a polynomial `p : Polynomial ℕ` such that for every input `inst : List ℕ` and every entry
`q ∈ heldKarpSolve inst`, both `|q.num|` and `q.den` are strictly less than
`2 ^ p.eval (encList encNat inst).length`, and whenever `q ≠ 0`,
`|(q : ℝ)| ≥ 2 ^ (-(p.eval (encList encNat inst).length : ℤ))`. See `README.md`, "Where the proof
departs from the paper". -/
theorem heldKarpSolve_bitSize :
    ∃ p : Polynomial ℕ, ∀ (inst : List ℕ) (q : ℚ), q ∈ heldKarpSolve inst →
      q.num.natAbs < 2 ^ p.eval (encList encNat inst).length ∧
      q.den < 2 ^ p.eval (encList encNat inst).length ∧
      (q ≠ 0 → (2 : ℝ) ^ (-((p.eval (encList encNat inst).length : ℕ) : ℤ)) ≤ |(q : ℝ)|) := by
  obtain ⟨c, d, hbound⟩ := heldKarpSolve_polyTime.polyBounded_length.exists_le
  refine ⟨Polynomial.C c * (Polynomial.X + 1) ^ d, fun inst q hq => ?_⟩
  set L := (encList encNat inst).length
  have heval : (Polynomial.C c * (Polynomial.X + 1) ^ d).eval L = c * (L + 1) ^ d := by
    simp
  rw [heval]
  have hlen_q : (encRat q).length ≤ c * (L + 1) ^ d :=
    (SizedListEncoding.length_elem_le (encA := encRat) (encL := encList encRat)
      (heldKarpSolve inst) q hq).trans (hbound inst)
  have hpow : 2 ^ (encRat q).length ≤ 2 ^ (c * (L + 1) ^ d) :=
    Nat.pow_le_pow_right (by decide) hlen_q
  have hnum : q.num.natAbs < 2 ^ (c * (L + 1) ^ d) :=
    (natAbs_num_lt_two_pow_length_encRat q).trans_le hpow
  have hden : q.den < 2 ^ (c * (L + 1) ^ d) :=
    (den_lt_two_pow_length_encRat q).trans_le hpow
  refine ⟨hnum, hden, fun hq0 => ?_⟩
  have hnum_pos : 1 ≤ q.num.natAbs :=
    Nat.pos_of_ne_zero fun h0 => hq0 (Rat.num_eq_zero.mp (Int.natAbs_eq_zero.mp h0))
  have hnum_ge : (1 : ℝ) ≤ |(q.num : ℝ)| := by
    rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    exact_mod_cast hnum_pos
  have hden_pos : (0 : ℝ) < (q.den : ℝ) := by exact_mod_cast q.pos
  have hden_le : (q.den : ℝ) ≤ (2 : ℝ) ^ (c * (L + 1) ^ d) := by
    exact_mod_cast hden.le
  have habs_q : |(q : ℝ)| = |(q.num : ℝ)| / (q.den : ℝ) := by
    rw [Rat.cast_def, abs_div, abs_of_pos hden_pos]
  rw [habs_q, zpow_neg, zpow_natCast, inv_eq_one_div]
  exact div_le_div₀ (by positivity) hnum_ge hden_pos hden_le

/-- **Lower bound on nonzero edge entries of `edgeVec n (heldKarpSolve inst)`**: there is a
polynomial `p : Polynomial ℕ` such that every nonzero edge weight `edgeVec n (heldKarpSolve inst) e`
has magnitude at least `2 ^ (-p.eval (encList encNat inst).length)`. -/
theorem heldKarpSolve_edgeVec_lowerBound :
    ∃ p : Polynomial ℕ, ∀ (n : ℕ) (inst : List ℕ) (e : Sym2 (Fin n)),
      edgeVec n (heldKarpSolve inst) e ≠ 0 →
      (2 : ℝ) ^ (-((p.eval (encList encNat inst).length : ℕ) : ℤ)) ≤
        |edgeVec n (heldKarpSolve inst) e| := by
  obtain ⟨p, hp⟩ := heldKarpSolve_bitSize
  refine ⟨p, fun n inst e he => ?_⟩
  induction e using Sym2.ind with
  | _ u v =>
    rw [edgeVec_mk] at he ⊢
    unfold edgeEntry at he ⊢
    by_cases huv : u.val = v.val
    · simp [huv] at he
    · rw [ite_eq_right_iff.mpr fun h => absurd h huv] at he ⊢
      set idx := (edgePairs n).idxOf (min u.val v.val, max u.val v.val)
      by_cases hlt : idx < (heldKarpSolve inst).length
      · rw [List.getD_eq_getElem _ _ hlt] at he ⊢
        have hq0 : (heldKarpSolve inst)[idx]'hlt ≠ 0 := by
          intro h0
          exact he (by simp [h0])
        exact (hp inst _ (List.getElem_mem hlt)).2.2 hq0
      · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hlt)] at he
        exact absurd Rat.cast_zero he

end MetricTSP
