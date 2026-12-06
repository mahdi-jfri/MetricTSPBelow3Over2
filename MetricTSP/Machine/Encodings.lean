module

public import MetricTSP.Statement.Main
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat
import MetricTSP.Machine.TM2Alphabet
import CslibFrontier.Computability.Machines.Turing.MultiTape.Combinators.Transducer
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Bounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.TM2.Reverse.Transfer
import Mathlib.Data.Nat.Bitwise

/-!
# Binary encodings and transfer to Mathlib's TM2

This file fixes the binary multi-tape Turing-machine encodings `encIn` (of `List ℕ × List Bool`)
and `encOut` (of `List ℕ`), connects them to the statement's finite-alphabet encodings
`inputEncoding` and `natsEncoding`, and proves the transfer from multi-tape polynomial time to
Mathlib's `Turing.TM2ComputableInPolyTime`.

## Main definitions

* `MetricTSP.encIn`: binary encoding `encPair (encList encNat) encBits` of `List ℕ × List Bool`.
* `MetricTSP.encOut`: binary encoding `encList encNat` of `List ℕ`.
* `MetricTSP.inputWords`: word-RAM input layout `a.1.length :: (a.1 ++ a.2.map Bool.toNat)`.

## Main results

* `MetricTSP.tm2ComputableInPolyTime_of_computableInPolyTime`: any
  `Turing.MultiTapeTM.ComputableInPolyTime f encIn encOut` gives
  `Nonempty (Turing.TM2ComputableInPolyTime inputEncoding.encode natsEncoding.encode f)`.
* `MetricTSP.inputWords_polyTime`: `inputWords` is computable in polynomial time from `encIn` to
  `encOut`.
* `MetricTSP.length_inputEncoding_le_encIn`, `MetricTSP.length_encIn_le_inputEncoding`: linear
  equivalence between the lengths of `inputEncoding.encode a` and `encIn a`.
-/

namespace MetricTSP

open Computability Turing Turing.MultiTapeTM

/-! ### Public encodings and input layout -/

@[expose] public section

/-- The fixed binary encoding of `List ℕ × List Bool` for multi-tape Turing machines: a framed
list of binary natural numbers paired with a raw bit string. -/
def encIn : List ℕ × List Bool ↪ List Bool :=
  encPair (encList encNat) encBits

/-- The fixed binary encoding of `List ℕ` for multi-tape Turing machines: a framed list of binary
natural numbers. -/
def encOut : List ℕ ↪ List Bool :=
  encList encNat

/-- The input of the word RAM for an input `(l, r)` of the statement: the length of `l`, the
numbers of `l`, then the bits of `r` as `0` and `1`. -/
def inputWords (a : List ℕ × List Bool) : List ℕ :=
  a.1.length :: (a.1 ++ a.2.map Bool.toNat)

end

/-! ### Relating `Computability.encodeNat` to `Nat.bits` -/

private lemma encodePosNum_eq_bits (p : PosNum) : encodePosNum p = (p : ℕ).bits := by
  induction p with
  | one => rfl
  | bit0 p ih =>
    have hp : (p : ℕ) ≠ 0 := (PosNum.cast_pos p).ne'
    have hcast : ((p.bit0 : PosNum) : ℕ) = 2 * (p : ℕ) := by
      rw [PosNum.cast_bit0, Nat.two_mul]
    rw [hcast, Nat.bit0_bits _ hp, ← ih]; rfl
  | bit1 p ih =>
    have hcast : ((p.bit1 : PosNum) : ℕ) = 2 * (p : ℕ) + 1 := by
      rw [PosNum.cast_bit1, Nat.two_mul]
    rw [hcast, Nat.bit1_bits, ← ih]; rfl

private lemma encodeNum_eq_bits (n : Num) : encodeNum n = (n : ℕ).bits := by
  cases n with
  | zero => rfl
  | pos p => exact encodePosNum_eq_bits p

/-- Mathlib's `Computability.encodeNat` agrees with `Nat.bits` (`encNat`). -/
public lemma encodeNat_eq_bits (n : ℕ) : encodeNat n = n.bits := by
  unfold encodeNat
  rw [encodeNum_eq_bits, Num.to_of_nat]

/-! ### Length comparison between `inputEncoding` and `encIn` -/

private lemma length_encodeNats_le_encOut (l : List ℕ) :
    (encodeNats l).length ≤ (encOut l).length := by
  induction l with
  | nil => simp [encodeNats, encOut]
  | cons x l ih =>
    simp only [encodeNats, encOut, List.flatMap_cons, encList_cons, List.length_append,
      List.length_map, List.length_singleton, length_frame, encNat_apply, encodeNat_eq_bits] at ih ⊢
    omega

private lemma length_encOut_le_two_mul_encodeNats (l : List ℕ) :
    (encOut l).length ≤ 2 * (encodeNats l).length := by
  induction l with
  | nil => simp [encodeNats, encOut]
  | cons x l ih =>
    simp only [encodeNats, encOut, List.flatMap_cons, encList_cons, List.length_append,
      List.length_map, List.length_singleton, length_frame, encNat_apply, encodeNat_eq_bits] at ih ⊢
    omega

public section

/-- The encoded length under `inputEncoding` is at most the encoded length under `encIn`. -/
lemma length_inputEncoding_le_encIn (a : List ℕ × List Bool) :
    (inputEncoding.encode a).length ≤ (encIn a).length := by
  rcases a with ⟨l, r⟩
  have h := length_encodeNats_le_encOut l
  simp only [inputEncoding, encodingProd, natsEncoding, encodingList, encIn, encOut, encPair_apply,
    encBits_apply, List.length_append, List.length_map, length_frame, id_eq] at h ⊢
  omega

/-- The encoded length under `encIn` is at most `4 * (inputEncoding.encode a).length + 1`. -/
lemma length_encIn_le_inputEncoding (a : List ℕ × List Bool) :
    (encIn a).length ≤ 4 * (inputEncoding.encode a).length + 1 := by
  rcases a with ⟨l, r⟩
  have h := length_encOut_le_two_mul_encodeNats l
  simp only [inputEncoding, encodingProd, natsEncoding, encodingList, encIn, encOut, encPair_apply,
    encBits_apply, List.length_append, List.length_map, length_frame, id_eq] at h ⊢
  omega

end

/-! ### Fixed-length binary block encodings for `inputEncoding` and `natsEncoding` -/

private lemma flatMap_injective_of_const_length {Γ : Type*} (code : Γ → List Bool) {k : ℕ}
    (hk : 1 ≤ k) (hcode_len : ∀ x, (code x).length = k) (hcode_inj : Function.Injective code) :
    Function.Injective (List.flatMap code) := by
  intro l₁ l₂ h
  induction l₁ generalizing l₂ with
  | nil =>
    cases l₂ with
    | nil => rfl
    | cons y l₂ =>
      simp only [List.flatMap_nil, List.flatMap_cons] at h
      have hlen := congrArg List.length h
      simp only [List.length_nil, List.length_append, hcode_len] at hlen
      omega
  | cons x l₁ ih =>
    cases l₂ with
    | nil =>
      simp only [List.flatMap_cons, List.flatMap_nil] at h
      have hlen := congrArg List.length h
      simp only [List.length_append, List.length_nil, hcode_len] at hlen
      omega
    | cons y l₂ =>
      simp only [List.flatMap_cons] at h
      have hsplit := List.append_inj h ((hcode_len x).trans (hcode_len y).symm)
      rw [hcode_inj hsplit.1, ih hsplit.2]

/-- Three-bit block code for the input alphabet `Option Bool ⊕ Bool`. -/
private def codeIn : Option Bool ⊕ Bool → List Bool
  | .inl (some false) => [false, true, false]
  | .inl (some true) => [false, true, true]
  | .inl none => [false, false, false]
  | .inr false => [true, false, false]
  | .inr true => [true, true, false]

private lemma codeIn_length (x : Option Bool ⊕ Bool) : (codeIn x).length = 3 := by
  rcases x with (_ | b) | b
  · rfl
  · cases b <;> rfl
  · cases b <;> rfl

private def decodeIn : List Bool → Option Bool ⊕ Bool
  | [false, true, b] => .inl (some b)
  | [false, false, false] => .inl none
  | [true, b, false] => .inr b
  | _ => .inl none

private lemma decodeIn_codeIn (x : Option Bool ⊕ Bool) : decodeIn (codeIn x) = x := by
  rcases x with (_ | b) | b
  · rfl
  · cases b <;> rfl
  · cases b <;> rfl

private lemma codeIn_injective : Function.Injective codeIn :=
  Function.HasLeftInverse.injective ⟨decodeIn, decodeIn_codeIn⟩

/-- Two-bit block code for the output alphabet `Option Bool`. -/
private def codeOut : Option Bool → List Bool
  | some false => [true, false]
  | some true => [true, true]
  | none => [false, false]

private def decodeOut : List Bool → Option Bool
  | [true, b] => some b
  | _ => none

private lemma codeOut_length (y : Option Bool) : (codeOut y).length = 2 := by
  rcases y with _ | b
  · rfl
  · cases b <;> rfl

private lemma decodeOut_codeOut (y : Option Bool) : decodeOut (codeOut y) = y := by
  rcases y with _ | b
  · rfl
  · cases b <;> rfl

private lemma codeOut_injective : Function.Injective codeOut :=
  Function.HasLeftInverse.injective ⟨decodeOut, decodeOut_codeOut⟩

private def binInputEncoding : List ℕ × List Bool ↪ List Bool :=
  ⟨fun a => (inputEncoding.encode a).flatMap codeIn, fun _ _ h =>
    inputEncoding.encode_injective
      (flatMap_injective_of_const_length codeIn (by omega) codeIn_length codeIn_injective h)⟩

private def binOutputEncoding : List ℕ ↪ List Bool :=
  ⟨fun l => (natsEncoding.encode l).flatMap codeOut, fun _ _ h =>
    natsEncoding.encode_injective
      (flatMap_injective_of_const_length codeOut (by omega) codeOut_length codeOut_injective h)⟩

/-! ### Transducer from `encOut` to `binOutputEncoding` -/

/-- Two-state transducer translating `encOut l` (`frame`d binary numbers) into
`binOutputEncoding l` (two-bit blocks of `encodeNats l`). -/
private def outTransducer : Transducer Bool Bool where
  q₀ := false
  step
    | false, true => (true, [true])
    | false, false => (false, [false, false])
    | true, b => (false, [b])
  final _ := []
  length_step_le q b := by cases q <;> cases b <;> simp
  length_final_le _ := by simp

private lemma outTransducer_true_bit (b : Bool) (rest : List Bool) :
    outTransducer.run false (true :: b :: rest) =
      codeOut (some b) ++ outTransducer.run false rest := by
  cases b <;> rfl

private lemma outTransducer_false (rest : List Bool) :
    outTransducer.run false (false :: rest) =
      codeOut none ++ outTransducer.run false rest := rfl

private lemma outTransducer_frame_append (ds rest : List Bool) :
    outTransducer.run false (frame ds ++ rest) =
      (ds.map some ++ [none]).flatMap codeOut ++ outTransducer.run false rest := by
  induction ds with
  | nil =>
    simpa [frame] using outTransducer_false rest
  | cons b ds ih =>
    simp only [frame_cons, List.cons_append, List.map_cons, List.flatMap_cons, List.append_assoc]
    rw [outTransducer_true_bit, ih]

private lemma outTransducer_encOut (l : List ℕ) :
    outTransducer.run outTransducer.q₀ (encOut l) = binOutputEncoding l := by
  change outTransducer.run false (encList encNat l) = (encodeNats l).flatMap codeOut
  induction l with
  | nil => rfl
  | cons x l ih =>
    have hsplit : encodeNats (x :: l) = ((encodeNat x).map some ++ [none]) ++ encodeNats l := rfl
    rw [encList_cons, hsplit, List.flatMap_append, outTransducer_frame_append, ih, encNat_apply,
      encodeNat_eq_bits]

private lemma id_encOut_to_binOutput :
    ComputableInPolyTime (id : List ℕ → List ℕ) encOut binOutputEncoding :=
  (outTransducer.computableInTimeAndSpace fun l => (outTransducer_encOut l).symm).computableInPolyTime
    (t := fun n => 4 * n + 8) (by fun_prop)

/-! ### Transducer from `binInputEncoding` to `encIn` -/

private inductive InState
  | leftStart
  | leftTag
  | leftBit
  | leftEnd
  | rightStart
  | rightBit
  | rightPad
  deriving DecidableEq

private def inStateToFin : InState → Fin 7
  | .leftStart => 0
  | .leftTag => 1
  | .leftBit => 2
  | .leftEnd => 3
  | .rightStart => 4
  | .rightBit => 5
  | .rightPad => 6

private instance : Finite InState :=
  Finite.of_injective inStateToFin fun a b h => by cases a <;> cases b <;> simp [inStateToFin] at h ⊢

/-- Seven-state transducer translating `binInputEncoding (l, r)` into
`encIn (l, r) = frame (encList encNat l) ++ r`. -/
private def inTransducer : Transducer Bool InState where
  q₀ := .leftStart
  step
    | .leftStart, false => (.leftTag, [true])
    | .leftStart, true => (.rightBit, [false])
    | .leftTag, true => (.leftBit, [true, true])
    | .leftTag, false => (.leftEnd, [false])
    | .leftBit, b => (.leftStart, [b])
    | .leftEnd, _ => (.leftStart, [])
    | .rightStart, _ => (.rightBit, [])
    | .rightBit, b => (.rightPad, [b])
    | .rightPad, _ => (.rightStart, [])
  final
    | .leftStart => [false]
    | _ => []
  length_step_le q b := by cases q <;> cases b <;> simp
  length_final_le q := by cases q <;> simp

private lemma inTransducer_inr_rightStart (b : Bool) (rest : List Bool) :
    inTransducer.run .rightStart (codeIn (.inr b) ++ rest) =
      b :: inTransducer.run .rightStart rest := by
  cases b <;> rfl

private lemma inTransducer_inr_leftStart (b : Bool) (rest : List Bool) :
    inTransducer.run .leftStart (codeIn (.inr b) ++ rest) =
      false :: b :: inTransducer.run .rightStart rest := by
  cases b <;> rfl

private lemma inTransducer_right_from_rightStart (r : List Bool) :
    inTransducer.run .rightStart ((r.map Sum.inr).flatMap codeIn) = r := by
  induction r with
  | nil => rfl
  | cons b r ih =>
    simp only [List.map_cons, List.flatMap_cons]
    rw [inTransducer_inr_rightStart, ih]

private lemma inTransducer_right_from_leftStart (r : List Bool) :
    inTransducer.run .leftStart ((r.map Sum.inr).flatMap codeIn) = false :: r := by
  cases r with
  | nil => rfl
  | cons b r =>
    simp only [List.map_cons, List.flatMap_cons]
    rw [inTransducer_inr_leftStart, inTransducer_right_from_rightStart]

private lemma inTransducer_inl_some (b : Bool) (rest : List Bool) :
    inTransducer.run .leftStart (codeIn (.inl (some b)) ++ rest) =
      [true, true, true, b] ++ inTransducer.run .leftStart rest := by
  cases b <;> rfl

private lemma inTransducer_inl_none (rest : List Bool) :
    inTransducer.run .leftStart (codeIn (.inl none) ++ rest) =
      [true, false] ++ inTransducer.run .leftStart rest := rfl

private lemma inTransducer_natDigits (ds rest : List Bool) :
    inTransducer.run .leftStart
      ((((ds.map some ++ [none]).map Sum.inl).flatMap codeIn) ++ rest) =
      (frame ds).flatMap (fun b => [true, b]) ++ inTransducer.run .leftStart rest := by
  induction ds with
  | nil =>
    simpa [frame] using inTransducer_inl_none rest
  | cons b ds ih =>
    simp only [List.map_cons, List.cons_append, List.flatMap_cons, List.append_assoc, frame_cons]
    rw [inTransducer_inl_some, ih]
    rfl

private lemma inTransducer_encodeNats (l : List ℕ) (rest : List Bool) :
    inTransducer.run .leftStart ((((encodeNats l).map Sum.inl).flatMap codeIn) ++ rest) =
      (encList encNat l).flatMap (fun b => [true, b]) ++ inTransducer.run .leftStart rest := by
  induction l with
  | nil => simp [encodeNats]
  | cons x l ih =>
    have hsplit : encodeNats (x :: l) = ((encodeNat x).map some ++ [none]) ++ encodeNats l := rfl
    rw [hsplit, List.map_append, List.flatMap_append, List.append_assoc, inTransducer_natDigits,
      ih, encList_cons, List.flatMap_append, encNat_apply, encodeNat_eq_bits, List.append_assoc]

private lemma inTransducer_binInput (a : List ℕ × List Bool) :
    inTransducer.run inTransducer.q₀ (binInputEncoding a) = encIn a := by
  rcases a with ⟨l, r⟩
  change inTransducer.run .leftStart
      ((((encodeNats l).map Sum.inl ++ r.map Sum.inr).flatMap codeIn)) =
    frame (encList encNat l) ++ r
  rw [List.flatMap_append, inTransducer_encodeNats, inTransducer_right_from_leftStart]
  simp [frame, List.append_assoc]

private lemma id_binInput_to_encIn :
    ComputableInPolyTime (id : List ℕ × List Bool → List ℕ × List Bool) binInputEncoding encIn :=
  (inTransducer.computableInTimeAndSpace fun a => (inTransducer_binInput a).symm).computableInPolyTime
    (t := fun n => 4 * n + 8) (by fun_prop)

/-! ### Main transfer theorem and `inputWords` computability -/

public section

/-- **Transfer from multi-tape polynomial time to Mathlib's `TM2ComputableInPolyTime`.**
Any function `f : List ℕ × List Bool → List ℕ` computable in polynomial time by a binary
multi-tape Turing machine under `encIn` and `encOut` is computable in polynomial time by a Mathlib
TM2 machine under the statement's encodings `inputEncoding.encode` and `natsEncoding.encode`. -/
theorem tm2ComputableInPolyTime_of_computableInPolyTime
    {f : List ℕ × List Bool → List ℕ}
    (hf : ComputableInPolyTime f encIn encOut) :
    Nonempty (TM2ComputableInPolyTime inputEncoding.encode natsEncoding.encode f) := by
  have hbin : ComputableInPolyTime f binInputEncoding binOutputEncoding :=
    id_encOut_to_binOutput.comp (hf.comp id_binInput_to_encIn)
  obtain ⟨hTM2, -⟩ := hbin.exists_tm2ComputableInPolyTime
  exact tm2ComputableInPolyTime_of_blockCode codeIn (by omega : 1 ≤ 2) codeOut codeOut_length
    decodeOut decodeOut_codeOut hTM2

/-- Computing the word-RAM input layout `inputWords a = a.1.length :: (a.1 ++ a.2.map Bool.toNat)`
from `encIn a` takes polynomial time on a multi-tape Turing machine. -/
theorem inputWords_polyTime :
    ComputableInPolyTime inputWords encIn encOut := by
  have h1 : ComputableInPolyTime (fun a : List ℕ × List Bool => a.1) encIn (encList encNat) :=
    ComputableInPolyTime.fst (encList encNat) encBits
  have h2 : ComputableInPolyTime (fun a : List ℕ × List Bool => a.2) encIn encBits :=
    ComputableInPolyTime.snd (encList encNat) encBits
  have hlen : ComputableInPolyTime (fun a : List ℕ × List Bool => a.1.length) encIn encNat :=
    ComputableInPolyTime.length_list_binary' h1
  have hbitsList : ComputableInPolyTime (fun a : List ℕ × List Bool => a.2) encIn
      (encList encBool) :=
    (bits_encList_polyTime encBool).1.comp h2
  have hboolNat : ComputableInPolyTime Bool.toNat encBool encNat :=
    ComputableInPolyTime.of_finite Bool.toNat
  have hmap : ComputableInPolyTime (fun a : List ℕ × List Bool => a.2.map Bool.toNat) encIn
      (encList encNat) :=
    (ComputableInPolyTime.map hboolNat).comp hbitsList
  have happ : ComputableInPolyTime (fun a : List ℕ × List Bool => a.1 ++ a.2.map Bool.toNat)
      encIn (encList encNat) :=
    (ComputableInPolyTime.listAppend encNat).comp (h1.prod hmap)
  exact (ComputableInPolyTime.cons encNat).comp (hlen.prod happ)

end

end MetricTSP
