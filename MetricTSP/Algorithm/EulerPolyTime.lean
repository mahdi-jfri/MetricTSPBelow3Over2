module

public import MetricTSP.Algorithm.Euler
public import MetricTSP.Machine.Encodings
import MetricTSP.Algorithm.EulerProgram
import MetricTSP.Machine.WordRAMToTM
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List

/-!
# Polynomial-time Turing computability of `eulerShortcut`

This file moves the verified deterministic, non-recursive word-RAM program `eulerProg`
(`MetricTSP/Algorithm/EulerProgram.lean`) to a multi-tape Turing machine via
`computableInPolyTime_of_runsTo'` (`MetricTSP/Machine/WordRAMToTM.lean`):

* `eulerInputWords_polyTime`: the word-RAM input layout
  `eulerInputWords (n, edges) = [n, edges.length, u₁, v₁, …]` is computable in polynomial time
  from `encPair encNat (encList (encPair encNat encNat))` to `encList encNat`.
* `eulerShortcut_polyTime`: `fun p : ℕ × List (ℕ × ℕ) => eulerShortcut p.1 p.2` is computable in
  polynomial time from `encPair encNat (encList (encPair encNat encNat))` to `encList encNat`.
-/

namespace MetricTSP

open Turing Turing.MultiTapeTM

private lemma length_le_length_encList {α : Type} (enc : α ↪ List Bool) (l : List α) :
    l.length ≤ (encList enc l).length := by
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [encList_cons, List.length_append, length_frame, List.length_cons]
    omega

private lemma edges_length_le_encIn (p : ℕ × List (ℕ × ℕ)) :
    p.2.length ≤ (encPair encNat (encList (encPair encNat encNat)) p).length := by
  rcases p with ⟨n, edges⟩
  have h := length_le_length_encList (encPair encNat encNat) edges
  simp only [encPair_apply, List.length_append]
  omega

private lemma pairToList_polyTime :
    ComputableInPolyTime (fun e : ℕ × ℕ => [e.1, e.2]) (encPair encNat encNat) (encList encNat) := by
  have h1 : ComputableInPolyTime (fun e : ℕ × ℕ => e.1) (encPair encNat encNat) encNat :=
    ComputableInPolyTime.fst encNat encNat
  have h2 : ComputableInPolyTime (fun e : ℕ × ℕ => e.2) (encPair encNat encNat) encNat :=
    ComputableInPolyTime.snd encNat encNat
  have hnil : ComputableInPolyTime (fun _ : ℕ × ℕ => ([] : List ℕ))
      (encPair encNat encNat) (encList encNat) :=
    ComputableInPolyTime.const []
  have htail : ComputableInPolyTime (fun e : ℕ × ℕ => [e.2])
      (encPair encNat encNat) (encList encNat) :=
    (ComputableInPolyTime.cons encNat).comp (h2.prod hnil)
  exact (ComputableInPolyTime.cons encNat).comp (h1.prod htail)

private lemma edgeCells_polyTime :
    ComputableInPolyTime WordRAM.Std.edgeCells (encList (encPair encNat encNat)) (encList encNat) := by
  have hmap : ComputableInPolyTime (fun edges : List (ℕ × ℕ) => edges.map fun e => [e.1, e.2])
      (encList (encPair encNat encNat)) (encList (encList encNat)) :=
    ComputableInPolyTime.map pairToList_polyTime
  have hflat : ComputableInPolyTime
      (fun edges : List (ℕ × ℕ) => (edges.map fun e => [e.1, e.2]).flatten)
      (encList (encPair encNat encNat)) (encList encNat) :=
    (ComputableInPolyTime.flatten encNat).comp hmap
  exact hflat.of_enc_eq fun edges => congrArg (encList encNat) <| by
    induction edges with
    | nil => rfl
    | cons e es ih =>
      simp only [WordRAM.Std.edgeCells] at ih ⊢
      simp [ih]

/-- The word-RAM input layout `eulerInputWords (n, edges) = [n, edges.length, u₁, v₁, …]` is
computable in polynomial time on a multi-tape Turing machine. -/
private theorem eulerInputWords_polyTime :
    ComputableInPolyTime eulerInputWords
      (encPair encNat (encList (encPair encNat encNat))) (encList encNat) := by
  have h1 : ComputableInPolyTime (fun p : ℕ × List (ℕ × ℕ) => p.1)
      (encPair encNat (encList (encPair encNat encNat))) encNat :=
    ComputableInPolyTime.fst encNat (encList (encPair encNat encNat))
  have h2 : ComputableInPolyTime (fun p : ℕ × List (ℕ × ℕ) => p.2)
      (encPair encNat (encList (encPair encNat encNat))) (encList (encPair encNat encNat)) :=
    ComputableInPolyTime.snd encNat (encList (encPair encNat encNat))
  have hlen : ComputableInPolyTime (fun p : ℕ × List (ℕ × ℕ) => p.2.length)
      (encPair encNat (encList (encPair encNat encNat))) encNat :=
    ComputableInPolyTime.length_list_binary' h2
  have hcells : ComputableInPolyTime (fun p : ℕ × List (ℕ × ℕ) => WordRAM.Std.edgeCells p.2)
      (encPair encNat (encList (encPair encNat encNat))) (encList encNat) :=
    edgeCells_polyTime.comp h2
  have htail : ComputableInPolyTime
      (fun p : ℕ × List (ℕ × ℕ) => p.2.length :: WordRAM.Std.edgeCells p.2)
      (encPair encNat (encList (encPair encNat encNat))) (encList encNat) :=
    (ComputableInPolyTime.cons encNat).comp (hlen.prod hcells)
  exact (ComputableInPolyTime.cons encNat).comp (h1.prod htail)

/-- **Polynomial-time computability of `eulerShortcut`.**
The function `(n, edges) ↦ eulerShortcut n edges` is computable in polynomial time on a multi-tape
Turing machine under `encPair encNat (encList (encPair encNat encNat))` and `encList encNat`. -/
public theorem eulerShortcut_polyTime :
    ComputableInPolyTime (fun p : ℕ × List (ℕ × ℕ) => eulerShortcut p.1 p.2)
      (encPair encNat (encList (encPair encNat encNat))) (encList encNat) := by
  have hlen_in : PolyBounded (fun p => (encPair encNat (encList (encPair encNat encNat)) p).length)
      (fun p => (eulerInputWords p).length) := by
    have hpb : PolyBounded (fun p => (encPair encNat (encList (encPair encNat encNat)) p).length)
        (fun p => 2 * (encPair encNat (encList (encPair encNat encNat)) p).length + 2) :=
      ((PolyBounded.const 2).mul PolyBounded.self).add (PolyBounded.const 2)
    exact hpb.mono fun p => by
      have h1 := length_eulerInputWords p
      have h2 := edges_length_le_encIn p
      omega
  have htime : PolyBounded (fun p => (encPair encNat (encList (encPair encNat encNat)) p).length)
      (fun p => 200 * (eulerInputWords p).length * (eulerInputWords p).length +
        500 * (eulerInputWords p).length + 602) :=
    ((((PolyBounded.const 200).mul hlen_in).mul hlen_in).add
      ((PolyBounded.const 500).mul hlen_in)).add (PolyBounded.const 602)
  have houtLen : PolyBounded (fun p => (encPair encNat (encList (encPair encNat encNat)) p).length)
      (fun p => (eulerShortcut p.1 p.2).length) := by
    have hpb : PolyBounded (fun p => (encPair encNat (encList (encPair encNat encNat)) p).length)
        (fun p => (encPair encNat (encList (encPair encNat encNat)) p).length + 1) :=
      PolyBounded.self.add (PolyBounded.const 1)
    exact hpb.mono fun p => by
      have h1 := eulerShortcut_length_le p.1 p.2
      have h2 := edges_length_le_encIn p
      omega
  exact computableInPolyTime_of_runsTo' eulerProg eulerProg_isDeterministic
    eulerProg_isNonRecursive (c := 3) (by omega) eulerInputWords eulerInputWords_polyTime
    (fun p => eulerShortcut p.1 p.2)
    (fun p => 200 * (eulerInputWords p).length * (eulerInputWords p).length +
      500 * (eulerInputWords p).length + 602)
    htime houtLen
    (fun p => eulerProg_runsTo p (fun _ => false))

end MetricTSP
