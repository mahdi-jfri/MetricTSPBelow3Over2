module

public import MetricTSP.Machine.Encodings
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import WordRAM.Model
public import WordRAM.Space
import WordRAM.Entry
import WordRAMCslib.Statements
import CslibFrontier.Computability.WordRAM.Turing.ListOutput
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length

/-!
# From verified Word-RAM programs to Turing machines

This file proves the bridge from our deterministic, non-recursive word-RAM programs
(`WordRAM.RunsTo` at word size `WordRAM.wordSize c`) to multi-tape Turing machines
(`Turing.MultiTapeTM.ComputableInPolyTime`) and to Mathlib's `Turing.TM2ComputableInPolyTime`
for the statement's encodings (`inputEncoding`, `natsEncoding`).

## Pipeline

1. `WordRAMCslib.det_toCslib` translates a deterministic, non-recursive `WordRAM.Program` `P` into
   a `Cslib.WordRAM.Program .standard r` `Q` that halts at word size `w + 1` with the same output
   list within `K * (cost + 1)` steps.
2. `wordSize_succ_polyTime` shows that `fun input => WordRAM.wordSize c input + 1` is computable
   in unary in polynomial time from `encList encNat input`.
3. `Cslib.WordRAM.Program.ComputesListInTime.turingComputableInPolyTime_of_width` (with
   `Cslib.WordRAM.checkedOp_polyTime`) compiles `Q` into a multi-tape Turing machine computing `f`
   in polynomial time (`computableInPolyTime_of_runsTo'` and `computableInPolyTime_of_runsTo`).
4. Composing with `tm2ComputableInPolyTime_of_computableInPolyTime` gives
   `tm2ComputableInPolyTime_of_runsTo`.

## Necessity of the output-length bound

In `WordRAM.Model`, `WordRAM.run` reads the output slice `[mem 0, …, mem (ℓ - 1)]` without
charging `ℓ` to the step count `cost`. For example, the constant-time program
`⟨[.ret (.load (.const 1))]⟩` on `inputWords ([2 ^ m], []) = [1, 2 ^ m]` halts in `O(1)` steps
with an output of length `2 ^ m`, which no polynomial-time Turing machine can emit. An explicit
polynomial bound `outLen` on `(f a).length` is therefore required.

## Main results

* `MetricTSP.wordSize_succ_polyTime`: `WordRAM.wordSize c input + 1` is computable in unary in
  polynomial time.
* `MetricTSP.computableInPolyTime_of_runsTo'`: general word-RAM to multi-tape TM bridge for any
  polynomial-time input layout `g`.
* `MetricTSP.computableInPolyTime_of_runsTo`: specialized bridge for `inputWords`, `encIn`, and
  `encOut`.
* `MetricTSP.tm2ComputableInPolyTime_of_runsTo`: full bridge from a word-RAM program to Mathlib's
  `Turing.TM2ComputableInPolyTime inputEncoding.encode natsEncoding.encode f`.
-/

namespace MetricTSP

open Turing Turing.MultiTapeTM

/-! ### Polynomial-time computation of `WordRAM.wordSize c input + 1` -/

private lemma foldr_max_eq_foldl_max_aux (l : List ℕ) (a : ℕ) :
    max a (l.foldr max 0) = l.foldl max a := by
  induction l generalizing a with
  | nil => simp
  | cons x l ih =>
    simp only [List.foldr_cons, List.foldl_cons, ← ih, Nat.max_assoc]

private lemma foldr_max_eq_foldl_max (l : List ℕ) :
    l.foldr max 0 = l.foldl max 0 := by
  simpa using foldr_max_eq_foldl_max_aux l 0

private lemma foldl_max_eq_or_mem (l : List ℕ) (a : ℕ) :
    l.foldl max a = a ∨ l.foldl max a ∈ l := by
  induction l generalizing a with
  | nil => exact Or.inl rfl
  | cons x l ih =>
    simp only [List.foldl_cons, List.mem_cons]
    rcases ih (max a x) with h | h
    · rcases le_total a x with hax | hxa
      · rw [Nat.max_eq_right hax] at h ⊢
        exact Or.inr (Or.inl h)
      · rw [Nat.max_eq_left hxa] at h ⊢
        exact Or.inl h
    · exact Or.inr (Or.inr h)

private lemma nat_size_eq_log_add_one {m : ℕ} (hm : 0 < m) :
    m.size = Nat.log 2 m + 1 := by
  have hpos : 0 < m.size := Nat.size_pos.mpr hm
  have hlt : m < 2 ^ m.size := Nat.lt_size_self m
  have hge : 2 ^ (m.size - 1) ≤ m := by
    by_contra h
    push Not at h
    have hle : m.size ≤ m.size - 1 := Nat.size_le.mpr h
    omega
  have hlog_ge : m.size - 1 ≤ Nat.log 2 m :=
    Nat.le_log_of_pow_le one_lt_two hge
  have hlog_lt : Nat.log 2 m < m.size :=
    Nat.log_lt_of_lt_pow hm.ne' hlt
  omega

private lemma binary_max_polyTime :
    ComputableInPolyTime (fun p : ℕ × ℕ => max p.1 p.2) (encPair encNat encNat) encNat := by
  have h := (ComputableInPolyTime.binary_le).ite
    (ComputableInPolyTime.snd encNat encNat)
    (ComputableInPolyTime.fst encNat encNat)
  refine h.of_enc_eq fun p => congrArg encNat ?_
  by_cases hle : p.1 ≤ p.2
  · simp [hle]
  · have hgt : p.2 ≤ p.1 := by omega
    simp [hle, Nat.max_eq_left hgt]

private lemma list_max_polyTime :
    ComputableInPolyTime (fun l : List ℕ => l.foldr max 0) (encList encNat) encNat := by
  have hfold : ComputableInPolyTime (fun l : List ℕ => l.foldl max 0) (encList encNat) encNat := by
    refine ComputableInPolyTime.foldl'
      (encIn := encList encNat) (encA := encNat) (encB := encNat) (encL := encList encNat)
      ComputableInPolyTime.id' (ComputableInPolyTime.const 0) binary_max_polyTime
      (B := fun l : List ℕ => (encList encNat l).length)
      PolyBounded.self ?_
    intro l i _
    rcases foldl_max_eq_or_mem (l.take i) 0 with h0 | hmem
    · simp [h0]
    · have hmem' : (l.take i).foldl max 0 ∈ l := List.mem_of_mem_take hmem
      exact (List.le_sum_of_mem
        (List.mem_map_of_mem (f := fun x => (encNat x).length) hmem')).trans
        (sum_length_le_length_encList encNat l)
  exact hfold.of_enc_eq fun l => congrArg encNat (foldr_max_eq_foldl_max l)

/-- Computing `WordRAM.wordSize c input + 1` in unary from `encList encNat input` takes
polynomial time on a multi-tape Turing machine. -/
public theorem wordSize_succ_polyTime (c : ℕ) :
    ComputableInPolyTime (fun input : List ℕ => WordRAM.wordSize c input + 1)
      (encList encNat) encUnary := by
  have hlen : ComputableInPolyTime (fun input : List ℕ => input.length) (encList encNat) encNat :=
    ComputableInPolyTime.length_list_binary encNat
  have hsum : ComputableInPolyTime
      (fun input : List ℕ => input.length + input.foldr max 0 + 2) (encList encNat) encNat :=
    ComputableInPolyTime.binary_add'
      (ComputableInPolyTime.binary_add' hlen list_max_polyTime)
      (ComputableInPolyTime.const 2)
  have hsize : ComputableInPolyTime
      (fun input : List ℕ => (input.length + input.foldr max 0 + 2).size)
      (encList encNat) encUnary :=
    ComputableInPolyTime.binary_size.comp hsum
  have hmul : ComputableInPolyTime
      (fun input : List ℕ => c * (input.length + input.foldr max 0 + 2).size + 1)
      (encList encNat) encUnary :=
    ComputableInPolyTime.unary_add.comp
      ((ComputableInPolyTime.unary_mul.comp
        ((ComputableInPolyTime.const c).prod hsize)).prod
        (ComputableInPolyTime.const 1))
  refine hmul.of_enc_eq fun input => congrArg encUnary ?_
  simp only [WordRAM.wordSize, nat_size_eq_log_add_one (by omega : 0 < input.length + input.foldr max 0 + 2)]

/-! ### Helper for polynomial bounds -/

private lemma polyBounded_eval_polynomial {α : Type*} (size : α → ℕ) (p : Polynomial ℕ) :
    PolyBounded size (fun a => p.eval (size a)) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simpa only [Polynomial.eval_add] using hp.add hq
  | monomial d c =>
    simpa only [Polynomial.eval_monomial] using
      (PolyBounded.const c).mul (PolyBounded.self.pow d)

private lemma polynomial_eval_mono (p : Polynomial ℕ) {a b : ℕ} (h : a ≤ b) :
    p.eval a ≤ p.eval b := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [Polynomial.eval_add]
    exact Nat.add_le_add hp hq
  | monomial n c =>
    simp only [Polynomial.eval_monomial]
    exact Nat.mul_le_mul_left c (Nat.pow_le_pow_left h n)

private lemma inputFits_wordSize_succ {c : ℕ} (hc : 1 ≤ c) (input : List ℕ) :
    Cslib.WordRAM.InputFits (WordRAM.wordSize c input + 1) input := by
  have hmono : 2 ^ WordRAM.wordSize c input ≤ 2 ^ (WordRAM.wordSize c input + 1) :=
    Nat.pow_le_pow_right (by omega) (Nat.le_succ _)
  refine ⟨lt_of_lt_of_le (WordRAM.length_lt_two_pow_wordSize hc input) hmono, fun v hv => ?_⟩
  exact lt_of_lt_of_le (WordRAM.lt_two_pow_wordSize_of_mem hc hv) hmono

/-! ### Main bridges -/

public section

/-- **General Word-RAM to multi-tape Turing-machine bridge.**
A deterministic, non-recursive `WordRAM.Program` `P` that runs on `g a` at word size
`WordRAM.wordSize c (g a)` with output `f a` within `time a` steps, where `g` is polynomial-time
computable and both `time a` and `(f a).length` are polynomially bounded in `(encA a).length`,
yields `ComputableInPolyTime f encA encOut`. -/
theorem computableInPolyTime_of_runsTo' {α : Type} {encA : α ↪ List Bool}
    (P : WordRAM.Program) (hdet : P.IsDeterministic) (hrec : P.IsNonRecursive)
    {c : ℕ} (hc : 1 ≤ c) (g : α → List ℕ)
    (hg : ComputableInPolyTime g encA (encList encNat))
    (f : α → List ℕ) (time : α → ℕ)
    (htime : PolyBounded (fun a => (encA a).length) time)
    (hlen : PolyBounded (fun a => (encA a).length) (fun a => (f a).length))
    (hrun : ∀ a, ∃ cost, WordRAM.RunsTo (WordRAM.wordSize c (g a)) P (g a)
      (fun _ => false) (f a) cost ∧ cost ≤ time a) :
    ComputableInPolyTime f encA encOut := by
  obtain ⟨r, Q, K, -, -, hQ⟩ := WordRAMCslib.det_toCslib P hdet hrec
  let width : α → ℕ := fun a => WordRAM.wordSize c (g a) + 1
  have hQcomp : Q.ComputesListInTime (fun _ a => g a) (fun a _ => K * (time a + 1))
      (fun a w => w = width a) f := by
    rintro a _ rfl _
    obtain ⟨cost, hrcost, hle⟩ := hrun a
    obtain ⟨n, hexec, hn⟩ := hQ (WordRAM.wordSize c (g a)) (g a)
      (fun _ hx => WordRAM.lt_two_pow_wordSize_of_mem hc hx) (fun _ => false) (f a) cost hrcost
    exact ⟨n, hexec, hn.trans (Nat.mul_le_mul_left K (Nat.add_le_add_right hle 1))⟩
  have hwidth : ComputableInPolyTime width encA encUnary :=
    (wordSize_succ_polyTime c).comp hg
  have htime' : PolyBounded (fun a => (encA a).length) (fun a => K * (time a + 1)) :=
    (PolyBounded.const K).mul (htime.add (PolyBounded.const 1))
  exact hQcomp.turingComputableInPolyTime_of_width Cslib.WordRAM.checkedOp_polyTime
    hwidth (fun _ => rfl) (fun a => inputFits_wordSize_succ hc (g a)) hg htime' hlen

/-- **Word-RAM to multi-tape Turing-machine bridge for the statement's input layout.**
A deterministic, non-recursive program whose runs on `inputWords a` output `f a` within time
`time.eval (inputEncoding.encode a).length` and output length at most
`outLen.eval (inputEncoding.encode a).length` gives `ComputableInPolyTime f encIn encOut`. -/
theorem computableInPolyTime_of_runsTo (P : WordRAM.Program) (hdet : P.IsDeterministic)
    (hrec : P.IsNonRecursive) {c : ℕ} (hc : 1 ≤ c) (f : List ℕ × List Bool → List ℕ)
    (time outLen : Polynomial ℕ)
    (hlen : ∀ a, (f a).length ≤ outLen.eval (inputEncoding.encode a).length)
    (hrun : ∀ a, ∃ cost, WordRAM.RunsTo (WordRAM.wordSize c (inputWords a)) P (inputWords a)
      (fun _ => false) (f a) cost ∧ cost ≤ time.eval (inputEncoding.encode a).length) :
    ComputableInPolyTime f encIn encOut := by
  have htime : PolyBounded (fun a => (encIn a).length)
      (fun a => time.eval (inputEncoding.encode a).length) :=
    (polyBounded_eval_polynomial (fun a => (encIn a).length) time).mono fun a =>
      polynomial_eval_mono time (length_inputEncoding_le_encIn a)
  have hlenPB : PolyBounded (fun a => (encIn a).length) (fun a => (f a).length) :=
    (polyBounded_eval_polynomial (fun a => (encIn a).length) outLen).mono fun a =>
      (hlen a).trans (polynomial_eval_mono outLen (length_inputEncoding_le_encIn a))
  exact computableInPolyTime_of_runsTo' P hdet hrec hc inputWords inputWords_polyTime
    f (fun a => time.eval (inputEncoding.encode a).length) htime hlenPB hrun

/-- **Word-RAM to Mathlib TM2 bridge.**
A deterministic, non-recursive program whose runs on `inputWords a` output `f a` within a time
and output length polynomial in the length of `inputEncoding.encode a` gives the Mathlib
polynomial-time Turing machine of the statement (`Turing.TM2ComputableInPolyTime`). -/
theorem tm2ComputableInPolyTime_of_runsTo (P : WordRAM.Program) (hdet : P.IsDeterministic)
    (hrec : P.IsNonRecursive) {c : ℕ} (hc : 1 ≤ c) (f : List ℕ × List Bool → List ℕ)
    (time outLen : Polynomial ℕ)
    (hlen : ∀ a, (f a).length ≤ outLen.eval (inputEncoding.encode a).length)
    (hrun : ∀ a, ∃ cost, WordRAM.RunsTo (WordRAM.wordSize c (inputWords a)) P (inputWords a)
      (fun _ => false) (f a) cost ∧ cost ≤ time.eval (inputEncoding.encode a).length) :
    Nonempty (TM2ComputableInPolyTime inputEncoding.encode natsEncoding.encode f) :=
  tm2ComputableInPolyTime_of_computableInPolyTime
    (computableInPolyTime_of_runsTo P hdet hrec hc f time outLen hlen hrun)

end

end MetricTSP
