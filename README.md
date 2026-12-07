# A (slightly) improved approximation algorithm for metric TSP, in Lean

This repository contains a Lean 4 proof of Theorem 1.1 of A. R. Karlin, N. Klein and S. Oveis
Gharan, *A (Slightly) Improved Approximation Algorithm for Metric TSP*
([arXiv:2007.01409v6](https://arxiv.org/abs/2007.01409v6); Operations Research 72(6), 2024).

> **Theorem 1.1.** For some absolute constant `ε > 10^{-36}`, there is a randomized algorithm that
> outputs a tour with expected cost at most `3/2 - ε` times the cost of the optimum solution.

The algorithm is one Turing machine of Mathlib. It reads the instance and a string of random bits,
and it runs in polynomial time on every input. The proof shows that every run outputs a tour, and
that the average cost of the tour over the random strings is at most `3/2 - ε` times the optimum,
for an `ε > 10^{-36}`.

```lean
theorem MetricTSP.theorem_1_1 : ImprovedApproximationStatement
```

[`MetricTSP/Comparator/Challenge.lean`](MetricTSP/Comparator/Challenge.lean) states the theorem,
and [`MetricTSP/Comparator/Solution.lean`](MetricTSP/Comparator/Solution.lean) proves it. The
challenge imports only Mathlib: it repeats the file of the statement word for word, so it can be
checked without the library.

The formalization found places where the paper is wrong or leaves a step out. The proofs here fix
them. [`corrections/paper.md`](corrections/paper.md) describes each one. None of them changes the
theorem. [`paper/build.sh`](paper/build.sh) builds a copy of the paper with each one corrected in
place: it downloads the paper's LaTeX source from arXiv and applies the corrections in
[`paper/corrections.patch`](paper/corrections.patch).

- The theorem depends only on `propext`, `Classical.choice` and `Quot.sound`.
- The library has about 190 files and 90,000 lines of Lean, excluding dependencies. Every result of
  the paper that the proof of Theorem 1.1 uses is proved, and so is every result of another work
  that it cites, either here or in a library that this one imports (see "Cited results").

## The statement

The statement is in [`MetricTSP/Statement/Main.lean`](MetricTSP/Statement/Main.lean). It says:
there are a real number `ε > 10⁻³⁶`, a constant `k`, and a function `f` that a Turing machine of
Mathlib computes in polynomial time (`Turing.TM2ComputableInPolyTime`), with the following
property. The function reads an instance and a string of random bits and returns a list of
cities. For every metric instance `c` on `n` cities:

- for every random string of `n ^ k` bits, the output is a tour;
- the average cost of the output over the `2 ^ (n ^ k)` random strings of `n ^ k` bits is at most
  `(3/2 - ε)` times the cost of an optimum tour.

```lean
def ImprovedApproximationStatement : Prop :=
  ∃ ε : ℝ, 1 / 10 ^ 36 < ε ∧ ∃ k : ℕ, ∃ f : List ℕ × List Bool → List ℕ,
    Nonempty (Turing.TM2ComputableInPolyTime inputEncoding.encode natsEncoding.encode f) ∧
    ∀ (n : ℕ) (c : Fin n → Fin n → ℕ), IsMetric c →
      (∀ r : Fin (n ^ k) → Bool, IsTour n (f (instanceList c, List.ofFn r))) ∧
      (∑ r : Fin (n ^ k) → Bool, (tourCost c (f (instanceList c, List.ofFn r)) : ℝ)) /
          2 ^ (n ^ k) ≤ (3 / 2 - ε) * optCost c
```

[`MetricTSP/Checks/StatementExamples.lean`](MetricTSP/Checks/StatementExamples.lean) checks the
definitions on small instances: which distances are metric, which lists are tours, the cost of a
tour, the optimum, and how instances and outputs are written for the machine.

## Readings of the paper

The docstring of [`MetricTSP/Statement/Main.lean`](MetricTSP/Statement/Main.lean) explains how the
statement reads each word of Theorem 1.1. In short:

- **The instance.** The cities are `0, …, n - 1`, and the distances are natural numbers, symmetric
  and with the triangle inequality (`IsMetric`). The paper's distances are nonnegative reals. An
  algorithm reads a finite input, and rational distances reduce to natural numbers: multiplying
  every distance by a common denominator multiplies the cost of every tour by the same number.
- **A tour.** The list of the cities in the order of a Hamiltonian cycle, each city exactly once
  (`IsTour`). Its cost includes the distance from the last city back to the first (`tourCost`).
  Algorithm 1 of the paper outputs the union of a spanning tree and a matching, a connected graph
  with even degrees. The first footnote of Section 1 notes that an Euler tour of this graph can be
  shortcut to a Hamiltonian cycle of no larger cost. The statement asks for the Hamiltonian cycle.
- **The optimum.** The least cost of a tour (`optCost`).
- **A randomized algorithm.** A Turing machine that reads the instance and a string of random bits.
  On an instance with `n` cities the string has `n ^ k` bits, for a constant `k` fixed with the
  machine. The expected cost is the average over all strings of that length. The machine runs in
  time polynomial in the length of its input on every input, as an approximation algorithm does.
- **Input and output.** The instance is the list of numbers `n, c 0 0, c 0 1, …, c (n-1) (n-1)`
  (`instanceList`), each number written in binary and followed by an end mark (`natsEncoding`).
  The random bits follow it. The output, a list of cities, is written in the same way.

## The machine model

The statement uses the Turing machines of Mathlib (`Turing.TM2ComputableInPolyTime`): finitely many
states and a few stacks over a finite alphabet. The proof builds the machine from parts on three
models:

- The linear program and the matching come from libraries that state their algorithms on the
  multi-tape Turing machines of [cslib-frontier](https://github.com/cslib-community/cslib-frontier)
  (`Turing.MultiTapeTM.ComputableInPolyTime`).
- The Euler tour and the shortcut are programs for the word RAM of the package
  [WordRAM](https://github.com/mahdi-jfri/WordRam). Its library `WordRAMCslib` translates them to
  the word RAM of cslib-frontier, which compiles to multi-tape Turing machines
  ([`MetricTSP/Machine/WordRAMToTM.lean`](MetricTSP/Machine/WordRAMToTM.lean)).
- The computation of the weights `λ`, the sampling of the tree, and the steps between the parts are
  proved polynomial with the rules of cslib-frontier for composing polynomial-time functions.

The composed multi-tape machine then becomes a machine of Mathlib
(`tm2ComputableInPolyTime_of_computableInPolyTime`,
[`MetricTSP/Machine/Encodings.lean`](MetricTSP/Machine/Encodings.lean)).

## The algorithm

[`MetricTSP/Final/Algorithm.lean`](MetricTSP/Final/Algorithm.lean) writes Algorithm 1 as one
function, `algorithm1`. On an instance with at least three cities, it follows the steps of
Section 1.1:

1. Solve the Held–Karp relaxation. The relaxation has exponentially many cut constraints, so the
   program solves an equivalent linear program of polynomial size, with one flow for each city
   ([`MetricTSP/Algorithm/HeldKarpLP.lean`](MetricTSP/Algorithm/HeldKarpLP.lean)), by the
   ellipsoid method of [formal-papers](https://github.com/google-deepmind/formal-papers)
   (`lpMinimize`). The five modules of formal-papers that it uses are copied, unchanged, in
   [`vendor/PaperLib`](vendor/README.md).
2. Split city `0` into `u₀` and `v₀`, joined by the edge `e₀`, as Section 1.1 does.
3. Compute weights `λ` with the multiplicative-update algorithm of [AGMOS10, Section 7], on weights
   that are rounded after each step
   ([`MetricTSP/Algorithm/AGMOSAlgo.lean`](MetricTSP/Algorithm/AGMOSAlgo.lean)).
4. Sample a spanning tree `T` from the `λ`-uniform distribution: the edges are decided one by one,
   each with a fixed number of random bits, by counts of weighted spanning trees
   ([`MetricTSP/Algorithm/Sample.lean`](MetricTSP/Algorithm/Sample.lean)).
5. Find a minimum-cost perfect matching `M` on the odd-degree vertices of `T`, by the blossom
   algorithm of [formal-papers-2020](https://github.com/google-deepmind/formal-papers-2020)
   (`edmondsFinalState`). Its package is copied, unchanged, in
   [`vendor/arxiv-2002-10627`](vendor/README.md).
6. Walk an Euler tour of `T ∪ M`, shortcut it to a Hamiltonian cycle, and remove `v₀`.

With fewer than three cities, every tour is optimal, and the algorithm returns `0, …, n - 1`.

## Cited results

Every result of another work that the proof uses is proved. The statements that the paper uses
are in [`MetricTSP/Cited/`](MetricTSP/Cited/), and their proofs are in
[`MetricTSP/Cited/Proofs/`](MetricTSP/Cited/Proofs/) and in the files named below. Some proofs use
the library TSPGap of [tcs-formalizations](https://github.com/troyjlee/tcs-formalizations)
(Apache 2.0, by Troy Lee), as noted. That repository is written for an earlier Lean, so this one
uses its branch
[`lean-v4.36.0`](https://github.com/mahdi-jfri/tcs-formalizations/tree/lean-v4.36.0) on a
fork, which moves the whole repository to Lean v4.36.0 and Mathlib v4.36.0 without changing its
statements.

- The Held–Karp relaxation is a lower bound on the optimum: a tour is a feasible solution
  (`isHeldKarpFeasible_edgeIndicator`, [`MetricTSP/Tour/Cycle.lean`](MetricTSP/Tour/Cycle.lean)).
- The spanning tree polytope [Edm70] and the `O`-join polytope [EJ73] (Proposition 2.3,
  `proposition_2_3`), from TSPGap.
- [AGMOS10, Theorem 5.2], computing `λ` (`agmos_theorem_5_2`,
  [`MetricTSP/Algorithm/AGMOSPolyTime.lean`](MetricTSP/Algorithm/AGMOSPolyTime.lean)), by the
  algorithm of its Section 7.
- [SV19, Theorem 10], the stability of maximum entropy distributions (`sv19_theorem_10`).
- Strongly Rayleigh distributions [BBL09]: `λ`-uniform spanning tree distributions are strongly
  Rayleigh, closure under projection, conditioning, truncation and products, negative
  association, and stochastic dominance (Theorem 2.10), with Hurwitz's theorem for limits. Parts
  come from TSPGap.
- Maximum entropy distributions: their existence, and that each is a limit of `λ`-uniform
  distributions, partly from TSPGap.
- Newton's inequalities and Darroch's bound on the mode [HLP52, Dor64], partly from TSPGap.
- [Hoe56, Corollary 2.1] (Theorem 2.15) and [Hoe56, Theorem 4].
- Euler tours of connected graphs with even degrees, from TSPGap.
- Counting weighted spanning trees in polynomial time, from cslib-frontier
  (`weightedSpanningTreeCount`,
  [`MetricTSP/Algorithm/MatrixTreeBridge.lean`](MetricTSP/Algorithm/MatrixTreeBridge.lean)).
- The ellipsoid method (formal-papers) and the blossom algorithm (formal-papers-2020), as above.

## The paper's results

| Paper | Directory |
| --- | --- |
| Section 2: Facts 2.1, 2.2, 2.8, 2.11, 2.12, 2.16, 2.20, 2.25, Lemmas 2.5–2.7, 2.18, 2.21–2.23, 2.26, 2.27, Corollaries 2.17, 2.19, 2.24 | `MetricTSP/Prelim`, `MetricTSP/Cuts` |
| Theorem 3.1 | `MetricTSP/Polygons` (`theorem_3_1`) |
| Section 4: Theorems 4.2, 4.6, 4.9, 4.24, Lemmas 4.4–4.30, Observations 4.32 and 4.35, Fact 4.34 | `MetricTSP/Polygons`, `MetricTSP/Hierarchy` |
| Section 5.1: Proposition 5.1, Claim 5.2, Lemmas 5.3 and 5.4, Corollary 5.5 | `MetricTSP/Gurvits` |
| Section 5.2: Proposition 5.6, Lemma 5.7, Corollaries 5.9–5.11 | `MetricTSP/MaxFlow` |
| Section 5.3: Theorem 5.14, Lemmas 5.15–5.17 | `MetricTSP/GoodEdges` |
| Section 5.4 and Appendix A: Lemmas 5.21–5.25, 5.27, Theorem 5.28, Lemma A.1, Claim A.2 | `MetricTSP/TwoOneOne` |
| Section 6: Lemmas 6.2–6.4, Claim 6.5 | `MetricTSP/Matching` |
| Section 7: Theorem 7.1, Lemmas 7.2, 7.3, 7.6–7.11, Claims 7.4 and 7.5 | `MetricTSP/Payment` |
| Theorem 4.33 and Theorem 1.1 | `MetricTSP/Final/Main.lean` |

A result named Lemma 4.12 in the paper is `MetricTSP.lemma_4_12`, and so on. Some results are
stated for every setting in which the paper uses them, and others for the constants of the paper.

## Where the proof departs from the paper

The statement is the paper's, read as above. The proofs follow the paper. Where a statement, an
algorithm or a step of a proof is wrong as written, the proofs make the smallest change that
repairs it, and [`corrections/paper.md`](corrections/paper.md) gives each one with the Lean names
that prove it.

The list has 53 entries:

- 14 statements that are false as written or that leave out a hypothesis they need. The main
  ones are Theorem 4.24 (a cut at either end of a polygon is left-happy or right-happy, not
  happy), Lemma 5.3 (its uses need strongly Rayleigh distributions on sets of size at most `d`,
  not `d`-homogeneous ones), Corollary 5.9 (ii) (the sets `F` and the size of the error),
  Equation (25) (the upper bound on `x(B)`), and Lemma 6.2 (it holds for degree cuts, not for
  polygon cuts). The others are smaller: Theorem 2.15 says "for all" where it means "there
  exists", and others leave out hypotheses that every use in the paper satisfies, as in
  Lemma 2.18, Corollary 5.5 and Theorem 5.28. The corrected forms are enough for the proofs.
- 1 step of Algorithm 1 that fails as written: it asks for weights `λ` whose marginals are within
  a factor `1 ± 2^{-n}` of `x`, which the cited algorithm does not compute in polynomial time. The
  program asks for `P[e ∈ T] ≤ (1 + δ) x_e` with `δ` an inverse polynomial in `n`.
- 20 steps of proofs that do not follow as written, among them the running time of computing `λ`
  (Theorem 1.3) and its use in the proof of Theorem 1.1, Claim 5.2, Proposition 5.6, and
  Lemmas 5.22, 5.27, 7.8 and 7.10.
- 7 steps that fail in a corner case, such as the root of the hierarchy, and 1 case that the proof
  of Lemma 5.27 leaves out.
- 10 misprints and slips in computations, such as a wrong sign or a constant that does not follow
  from the line before it. They change no argument.

None of them changes the theorem.

Besides these corrections, the proofs make a few choices that the paper leaves open:

- **The linear program.** Algorithm 1 takes an optimal extreme point `x⁰` of the Held–Karp
  relaxation. The proof uses extremality only to bound `min_e x⁰_e ≥ 1/n!`, for the running time
  of computing `λ`. The program takes an optimal solution whose numbers have polynomially many
  bits, which bounds `-log min_e x⁰_e` by a polynomial in the same way. The analysis (Theorem 3.1)
  holds for every feasible `x⁰`.
- **Random bits.** The machine reads fair random bits and runs within a fixed time bound on every
  string. So each tree has a probability of the form `a / 2^t`, and the tree is sampled from a
  distribution close to `μ_λ` in total variation, not from `μ_λ` itself. Every tour costs at most
  `n/2` times the optimum, so this changes the expected cost by a small fraction of the optimum.
  The slack in `ε` pays for it: the proof gives `ε = 2 · 10⁻³⁶`
  ([`MetricTSP/Final/CostBound.lean`](MetricTSP/Final/CostBound.lean)).
- **The hierarchy (Definition 4.31).** "Every cut is a union of its children" cannot hold for a cut
  with no children. The definition reads it as in the construction of Section 4.5: every city other
  than `u₀` and `v₀` is a cut of the hierarchy by itself, and every other cut is the union of its
  children. A cut with exactly two children is a triangle, as in the construction, and as
  Section 6 needs.
- **Degree partitions without split edges (Definition 5.18).** Its Case 2 splits edges into
  parallel copies, which a simple graph does not have. The definition here asks for the partition
  without splitting. Every use in Section 7 is in a case where such a partition exists.

## Layout

| Path | Contents |
| --- | --- |
| `MetricTSP/Statement` | the statement of Theorem 1.1 |
| `MetricTSP/Basic` | graphs, spanning tree distributions and measures |
| `MetricTSP/Cited` | the cited results and their proofs |
| `MetricTSP/Prelim`, `MetricTSP/Cuts` | Section 2 |
| `MetricTSP/Overview` | Section 3: the cost of the tour from Theorem 3.1 |
| `MetricTSP/Polygons`, `MetricTSP/Hierarchy` | Section 4: polygons, happy cuts and the hierarchy of near minimum cuts |
| `MetricTSP/Gurvits`, `MetricTSP/MaxFlow`, `MetricTSP/GoodEdges`, `MetricTSP/TwoOneOne` | Section 5 and Appendix A |
| `MetricTSP/Matching` | Section 6 |
| `MetricTSP/Payment` | Section 7 |
| `MetricTSP/Tour` | tours, the split city, matchings, Euler tours and shortcuts |
| `MetricTSP/Algorithm` | the steps of Algorithm 1, their correctness and running time |
| `MetricTSP/Machine` | from the word RAM to Turing machines, and the encodings |
| `MetricTSP/Final` | Algorithm 1 as one function, its cost, its running time, and the theorem |
| `MetricTSP/Checks` | the axiom check, and checks of the definitions on small examples |
| `MetricTSP/Comparator/Challenge.lean` | the statement, for comparator, with only Mathlib imports |
| `MetricTSP/Comparator/Solution.lean` | the theorem |
| `corrections` | the corrections to the paper |
| `paper` | the corrections as a patch to the paper's LaTeX source, and the script that builds the corrected copy |

The docstrings cite the paper by section and result number. Some also give lines of a file of the
paper's LaTeX source, such as `payment.tex:576`. These are lines of the source of version 6 on
arXiv. The corrected copy adds text to these files, so its line numbers differ.

## Build

The build uses Lean `v4.36.0` and Mathlib `fc4f59e`. To download Mathlib's prebuilt files and
build, run from the repository root:

```sh
lake exe cache get
lake build
```

The other packages (WordRAM, cslib-frontier, cslib, TSPGap, and the copies of formal-papers and
formal-papers-2020 in `vendor/`) are built from source, which takes a few minutes on a machine
with many cores. In this library, the build prints one expected `sorry` warning, for the statement of
`MetricTSP/Comparator/Challenge.lean`. TSPGap prints many linter and deprecation warnings of
Mathlib v4.36.0, because it was written for an earlier Mathlib.

`paper/build.sh` builds the corrected copy of the paper, `paper/metric-tsp-corrected.pdf`. It
downloads the paper's LaTeX source from arXiv, applies `paper/corrections.patch` with
`paper/apply_patch.py`, and runs `pdflatex` and `bibtex`. It also needs `curl`, `tar` and
`python3`.

## Checking

The build above also builds `MetricTSP/Checks/Axioms.lean`, which fails unless every declaration
of the library uses only `propext`, `Classical.choice` and `Quot.sound`.

[`comparator.json`](comparator.json) sets up [comparator](https://github.com/leanprover/comparator)
for `MetricTSP/Comparator/Challenge.lean` and `MetricTSP/Comparator/Solution.lean`. Comparator
checks that the theorem of the solution has the statement of the challenge, that every definition
the statement uses is the same in both, and that the proof uses only the three axioms. It also
checks the proofs again with the independent kernel `nanoda`. Lean `v4.36.0` includes comparator
as `lake comparator`, which needs [bubblewrap](https://github.com/containers/bubblewrap) (`bwrap`).
`nanoda_bin` is in the `bin` directory of the Lean toolchain. After the build above, run:

```sh
PATH="$(dirname "$(elan which lean)"):$PATH" lake comparator
```

Comparator runs in a sandbox in which only `.lake` can be written, so run it after the build, in a
clone where `.lake/packages` is a directory and not a link. It writes the export of the solution
to the temporary directory. If `/tmp` is small, point `TMPDIR` to a directory with enough space.
We have run comparator with this configuration, and it accepts the solution: both nanoda and
Lean's own kernel accept it (about 9 minutes and 1.7 GB of memory).

The paper is by A. R. Karlin, N. Klein and S. Oveis Gharan, who hold its copyright. Its arXiv
license lets only arXiv distribute it, so this repository does not contain it, and
`paper/build.sh` downloads it from arXiv. `paper/corrections.patch` holds only the text that the
corrections insert. It gives the text that they delete by its length, not its words. The packages
in `vendor/` are copied from formal-papers and formal-papers-2020 and keep their licenses
([`vendor/PaperLib/LICENSE`](vendor/PaperLib/LICENSE),
[`vendor/arxiv-2002-10627/LICENSE`](vendor/arxiv-2002-10627/LICENSE)). The rest of this
repository, including the patch, is licensed under [Apache-2.0](LICENSE).
