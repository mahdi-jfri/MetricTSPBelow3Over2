module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Computability.TuringMachine.Computable
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.List.Rotate
public import Mathlib.Order.Lattice.Nat

/-!
# A (slightly) improved approximation algorithm for metric TSP: the statement to be proved

This file states the main result of A. R. Karlin, N. Klein and S. Oveis Gharan, *A (Slightly)
Improved Approximation Algorithm for Metric TSP* (arXiv:2007.01409v6), with every definition it
uses. It imports only Mathlib. For some `ε > 10⁻³⁶` and some constant `k`, a Turing machine of
Mathlib runs in polynomial time, reads an instance of metric TSP with `n` cities and a string of
random bits, and outputs a tour; on every instance, the average cost of its output over the random
strings of `n ^ k` bits is at most `3/2 - ε` times the cost of an optimum tour.

* `MetricTSP.theorem_1_1`: Theorem 1.1.

The definitions come from `MetricTSP/Statement/Main.lean`. The part below is that file without its
`module` line and imports, byte for byte, followed by `end`, which closes the section that the part
opens. The file `MetricTSP/Comparator/Solution.lean` proves the theorem about the library's
definitions, which have the same names, and comparator checks that the definitions of this file
and of the library are the same.
-/

-- The body of `MetricTSP/Statement/Main.lean`.

/-!
# The theorem: statement

This file states the main result of A. R. Karlin, N. Klein and S. Oveis Gharan, *A (Slightly)
Improved Approximation Algorithm for Metric TSP* (arXiv:2007.01409v6), Section 1
("Introduction"):

> **Theorem 1.1.** For some absolute constant `ε > 10^{-36}`, there is a randomized algorithm that
> outputs a tour with expected cost at most `3/2 - ε` times the cost of the optimum solution.

The problem is the one of the first paragraph of Section 1:

> In an instance of TSP we are given a set of `n` cities `V` along with their pairwise symmetric
> distances, `c : V × V → ℝ≥0`. The goal is to find a Hamiltonian cycle of minimum cost. [...]
> metric TSP, in which the distances satisfy the triangle inequality, i.e.
> `c(u, w) ≤ c(u, v) + c(v, w)` for all `u, v, w ∈ V`.

How the statement reads the words of the paper:

* **The instance.** The cities are `Fin n`, and the distances are a function
  `c : Fin n → Fin n → ℕ` that is symmetric and satisfies the triangle inequality (`IsMetric`).
  The paper's distances are nonnegative reals. An algorithm reads a finite input, so the distances
  here are natural numbers. Rational distances reduce to these: multiplying every distance by a
  common denominator multiplies the cost of every tour by the same factor. The distance `c v v`
  of a city to itself is part of the input, as in the paper's `c : V × V → ℝ≥0`; a tour uses it
  only when `n = 1`.
* **A tour.** A Hamiltonian cycle on the cities, written as the list of the cities in the order of
  the cycle, each city exactly once (`IsTour`). The cities are named by the numbers
  `0, …, n - 1`. Its cost is the sum of the distances between consecutive cities of the list and
  from the last city back to the first (`tourCost`). For `n ≥ 3` these are the Hamiltonian cycles
  of the complete graph on `Fin n` with their costs. For `n ≤ 2` there is only one cyclic order,
  so every tour is optimal. The algorithm of the paper (Algorithm 1) outputs the union `T ∪ M` of a
  spanning tree and a matching, a connected graph with even degrees; Section 1 notes (its first
  footnote) that a closed walk through its edges shortcuts to a Hamiltonian cycle of no larger
  cost, by the triangle inequality. The statement asks for the Hamiltonian cycle.
* **The cost of the optimum solution.** The least cost of a tour (`optCost`).
* **A randomized algorithm.** A Turing machine of Mathlib (`Turing.TM2ComputableInPolyTime`, a
  machine with finitely many states and several stacks) that reads the instance and a string of
  random bits, and computes a function `f` of the two. On an instance with `n` cities the random
  string has `n ^ k` bits, for a constant `k` fixed with the machine, and the expected cost is the
  average over the `2 ^ (n ^ k)` strings of that length. The machine runs in time polynomial in
  the length of its input (the written instance and the random string) on every input; the
  paper's algorithm runs in polynomial time, as an approximation algorithm does. On every metric
  instance and every random string, the output is a tour.
* **The input and the output.** The instance is the list of numbers `n, c 0 0, c 0 1, …,
  c (n-1) (n-1)` (`instanceList`). A list of numbers is written over the alphabet `Option Bool`,
  each number by its binary digits (`Computability.encodeNat`) followed by the end mark `none`
  (`natsEncoding`). The input of the machine is the written instance followed by the random bits
  (Mathlib's `Computability.encodingProd`). The output is the tour, a list of numbers, written the
  same way.
-/

@[expose] public section

namespace MetricTSP

open Computability

/-! ## Instances, tours and their cost -/

/-- The distances `c : Fin n → Fin n → ℕ` between `n` cities are symmetric and satisfy the triangle
inequality (Section 1: "pairwise symmetric distances", and "metric TSP, in which the distances
satisfy the triangle inequality, i.e. `c(u, w) ≤ c(u, v) + c(v, w)` for all `u, v, w ∈ V`"). -/
def IsMetric {n : ℕ} (c : Fin n → Fin n → ℕ) : Prop :=
  (∀ u v, c u v = c v u) ∧ ∀ u v w, c u w ≤ c u v + c v w

/-- The distance between the cities numbered `u` and `v`, and `0` if one of them is not a city. -/
def dist {n : ℕ} (c : Fin n → Fin n → ℕ) (u v : ℕ) : ℕ :=
  if h : u < n ∧ v < n then c ⟨u, h.1⟩ ⟨v, h.2⟩ else 0

/-- `t` is a tour of the cities `0, …, n - 1`: a Hamiltonian cycle (Section 1), written as the list
of the cities in the order of the cycle, each city exactly once. -/
def IsTour (n : ℕ) (t : List ℕ) : Prop :=
  t.Perm (List.range n)

/-- The cost of the cycle through the cities of the list `t` in their order: the sum of the
distances between consecutive cities, and from the last city back to the first. -/
def tourCost {n : ℕ} (c : Fin n → Fin n → ℕ) (t : List ℕ) : ℕ :=
  ((t.zip (t.rotate 1)).map fun p => dist c p.1 p.2).sum

/-- The cost of the optimum solution: the least cost of a tour. (There is a tour, `List.range n`,
so this is a minimum.) -/
noncomputable def optCost {n : ℕ} (c : Fin n → Fin n → ℕ) : ℕ :=
  sInf {x | ∃ t, IsTour n t ∧ tourCost c t = x}

/-! ## Inputs and outputs -/

/-- A list of natural numbers written over the alphabet `Option Bool`: each number by its binary
digits (`Computability.encodeNat`, lowest digit first, as the symbols `some b`), followed by the
end mark `none`. -/
def encodeNats (l : List ℕ) : List (Option Bool) :=
  l.flatMap fun x => (encodeNat x).map some ++ [none]

/-- Read back a list written by `encodeNats`. `acc` holds the digits of the number being read, in
reverse order. Digits after the last end mark are dropped. -/
def decodeNatsAux : List (Option Bool) → List Bool → List ℕ
  | [], _ => []
  | none :: s, acc => decodeNat acc.reverse :: decodeNatsAux s []
  | some b :: s, acc => decodeNatsAux s (b :: acc)

theorem decodeNatsAux_digits (ds acc : List Bool) (s : List (Option Bool)) :
    decodeNatsAux (ds.map some ++ none :: s) acc =
      decodeNat (acc.reverse ++ ds) :: decodeNatsAux s [] := by
  induction ds generalizing acc with
  | nil => simp [decodeNatsAux]
  | cons b ds ih => simp [decodeNatsAux, ih]

theorem decodeNatsAux_encodeNats (l : List ℕ) : decodeNatsAux (encodeNats l) [] = l := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    have h : encodeNats (x :: l) = (encodeNat x).map some ++ none :: encodeNats l := by
      simp [encodeNats]
    rw [h, decodeNatsAux_digits, ih]
    simp

/-- The encoding of lists of natural numbers by `encodeNats`. -/
def natsEncoding : Encoding (List ℕ) (Option Bool) where
  encode := encodeNats
  decode s := some (decodeNatsAux s [])
  decode_encode l := by rw [decodeNatsAux_encodeNats]

/-- The input of the machine: an instance written as a list of numbers, then the random bits. The
encoding is Mathlib's encoding of pairs: the symbols of the first part (`Sum.inl`), then those of
the second (`Sum.inr`). -/
def inputEncoding : Encoding (List ℕ × List Bool) (Option Bool ⊕ Bool) :=
  encodingProd natsEncoding (encodingList Bool)

/-- The instance with distances `c` on `n` cities, as a list of numbers: `n`, then the distances
`c u v` row by row, `c 0 0, c 0 1, …, c 0 (n-1), c 1 0, …, c (n-1) (n-1)`. -/
def instanceList {n : ℕ} (c : Fin n → Fin n → ℕ) : List ℕ :=
  n :: (List.finRange n).flatMap fun u => (List.finRange n).map fun v => c u v

/-! ## The statement -/

/-- **Theorem 1.1**, the statement. There are `ε > 10⁻³⁶`, a constant `k`, and a function `f`
computed by a Turing machine in polynomial time (`Turing.TM2ComputableInPolyTime`), which reads an
instance and a string of random bits and returns a list of cities, such that for every metric
instance `c` on `n` cities:
* for every random string of `n ^ k` bits, the output is a tour;
* the average cost of the output over the `2 ^ (n ^ k)` random strings of `n ^ k` bits is at most
  `3/2 - ε` times the cost of an optimum tour. -/
def ImprovedApproximationStatement : Prop :=
  ∃ ε : ℝ, 1 / 10 ^ 36 < ε ∧ ∃ k : ℕ, ∃ f : List ℕ × List Bool → List ℕ,
    Nonempty (Turing.TM2ComputableInPolyTime inputEncoding.encode natsEncoding.encode f) ∧
    ∀ (n : ℕ) (c : Fin n → Fin n → ℕ), IsMetric c →
      (∀ r : Fin (n ^ k) → Bool, IsTour n (f (instanceList c, List.ofFn r))) ∧
      (∑ r : Fin (n ^ k) → Bool, (tourCost c (f (instanceList c, List.ofFn r)) : ℝ)) /
          2 ^ (n ^ k) ≤ (3 / 2 - ε) * optCost c

end MetricTSP

end

public section

namespace MetricTSP

/-- **Theorem 1.1** (Karlin, Klein and Oveis Gharan). For some `ε > 10⁻³⁶` there is a randomized
algorithm, a Turing machine that runs in polynomial time and reads `n ^ k` random bits on an
instance with `n` cities, that outputs a tour with expected cost at most `3/2 - ε` times the cost
of an optimum tour. -/
theorem theorem_1_1 : ImprovedApproximationStatement :=
  sorry

end MetricTSP
