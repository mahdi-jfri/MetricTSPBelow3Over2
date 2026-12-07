# Inducing Equilibria in Networked Public Goods Games through Network Structure Modification (`arXiv:2002.10627`)

Lean 4 (`v4.36.0`) formalization of David Kempe, Sixie Yu, and Yevgeniy Vorobeychik,
*"Inducing Equilibria in Networked Public Goods Games through Network Structure Modification"*
(`arXiv:2002.10627`).

All compiled definitions, lemmas, theorems, and all 16 entries of Table 1 are proved unconditionally
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), including a
self-contained formalization of Edmonds' weighted Blossom algorithm (`MinWeightPerfectMatching ∈ P`)
and `NP`-completeness of `GeneralFactorLang` (Theorem 2), with zero `sorry`s and zero
megatheorems.

## Source & Attribution

- **Title**: *Inducing Equilibria in Networked Public Goods Games through Network Structure Modification*
- **Author(s)**: David Kempe, Sixie Yu, Yevgeniy Vorobeychik
- **Copyright**: Copyright (c) 2020 the author(s)
- **Source**: https://arxiv.org/abs/2002.10627 (`arXiv:2002.10627v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalized Results

All declarations live in `namespace Papers.arxiv_2002_10627` and are exported from
`Papers/arxiv_2002_10627.lean`.

### Model, Definitions, and Lemmas (Section 2)

| Source Item (`main.tex`) | Lean Declaration(s) | Module |
| :--- | :--- | :--- |
| Definition 1 (`defn:PSNE`, L457) | `BNPGGame`, `BNPGGame.utility`, `BNPGGame.IsPSNE`, `BNPGGame.isPSNE_iff_inducedDegreeSet` | `Model.lean` |
| Definition 2 (`def:main-problem-functions`, L498) | `modCost`, `HasBNPGDesign`, `psneAll`, `psneExact`, `psneSuperset`, `psneAtLeast` | `Model.lean` |
| Lemma 1 (`lemma:D_i`, L537) | `lemma_degree_set_forward`, `lemma_degree_set_converse` | `Model.lean` |
| Definition 3 (`def:realize`, L583) | `IsDegreeSetEquilibrium`, `HasNDDSDesign`, `hasBNPGDesign_iff_hasNDDSDesign` | `Model.lean` |

### Main Theorems (Sections 3–4)

| Source Item (`main.tex`) | Lean Declaration(s) | Module |
| :--- | :--- | :--- |
| Section 3 (`NP` membership, L635) | `ndds_mem_NP`, `generalFactor_mem_NP`, and per-language `*_mem_NP` theorems | `NP.lean` |
| Theorem 1 (`thm:concave-supset-hardness`, L652) | `nddsConcaveSupersetFixedGraph_npComplete`, `nddsConcaveSuperset_npComplete` | `HardnessConcave.lean` |
| Theorem 2 (`thm:general-hardness-cornuejols`, L677) | `generalFactor_npHard`, `generalFactor_npComplete` | `HardnessGeneral.lean` |
| Theorem 3 (`th:general-g-hardness`, L683) | `nddsGeneralAllFreeRemovalOnly_npComplete`, `nddsGeneralAll_npComplete` | `HardnessGeneral.lean` |
| Theorem 4 (`th:convex-supS-hardness`, L700) | `nddsConvexSupersetUnitAddFreeRemove_npComplete`, `nddsConvexSuperset_npComplete` | `HardnessConvex.lean` |
| Edmonds' Weighted Blossom Algorithm (Section 4) | `decideMinWeightPM_eq_true_iff`, `computableInPolyTime_decideMinWeightPM`, `minWeightPerfectMatching_mem_P` | `Blossom/Correctness.lean` |
| Theorem 5 (`thm:polynomial-correctness`, L1070) | `thm_polynomial_correctness`, `nddsAllToMinWeightPM_mem_iff`, `polyTimeReducible_NDDSSigmoidAll_MinWeightPerfectMatching` | `TutteGadget.lean` |
| Section 4.1 (`NDDS(sigmoid/convex/concave, all) ∈ P`) | `nddsSigmoidAll_mem_P`, `nddsConvexAll_mem_P`, `nddsConcaveAll_mem_P` | `Tractable.lean` |
| Theorem 6 (`th:sigmoid-S-poly`, L1254) | `nddsExactToAll_mem_iff`, `polyTimeReducible_NDDSSigmoidExact_NDDSSigmoidAll`, `nddsSigmoidExact_mem_P`, `nddsConvexExact_mem_P`, `nddsConcaveExact_mem_P` | `TractableExact.lean`, `Tractable.lean` |

### Complete Table 1 Complexity Classification (`tab:complexity`, `main.tex:311`)

| Externalities | `all` | `= S` | `⊇ S` | `≥ r` |
| :--- | :--- | :--- | :--- | :--- |
| **general** | `nddsGeneralAll_npComplete` (`NP`-complete) | `nddsGeneralExact_npComplete` (`NP`-complete) | `nddsGeneralSuperset_npComplete` (`NP`-complete) | `nddsGeneralAtLeast_npComplete` (`NP`-complete) |
| **sigmoid** | `nddsSigmoidAll_mem_P` (`∈ P`) | `nddsSigmoidExact_mem_P` (`∈ P`) | `nddsSigmoidSuperset_npComplete` (`NP`-complete) | `nddsSigmoidAtLeast_npComplete` (`NP`-complete) |
| **convex** | `nddsConvexAll_mem_P` (`∈ P`) | `nddsConvexExact_mem_P` (`∈ P`) | `nddsConvexSuperset_npComplete` (`NP`-complete) | `nddsConvexAtLeast_npComplete` (`NP`-complete) |
| **concave** | `nddsConcaveAll_mem_P` (`∈ P`) | `nddsConcaveExact_mem_P` (`∈ P`) | `nddsConcaveSuperset_npComplete` (`NP`-complete) | `nddsConcaveAtLeast_npComplete` (`NP`-complete) |

### Intended-Domain Non-Vacuity Witnesses (`Witnesses.lean`)

- `witness_lemma21_sigmoid`: concrete `n = 4` sigmoid externality realizing the strict interior
  interval `{1, 2}` (neither downward-closed nor upward-closed).
- `witness_bnpg_psne4`: 4-player BNPG game on `P_4` with proper nontrivial PSNE `I = {0, 1}`.
- `witness_sigmoidAll_yes` / `witness_sigmoidAll_no`: 4-player `NDDSSigmoidAll` YES (`B = 1`,
  forming `C_4`, with verified `tutteGadgetInst` matching) and NO (`B = 0`) instances.
- `witness_sigmoidExact_yes` / `witness_sigmoidExact_no`: 4-player `NDDSSigmoidExact` YES (`B = 1`)
  and NO (`B = 0`) instances for `S = {0, 1}`.
- `witness_convexFixed_yes_and_no`: 4-player fixed-graph convex `≥ r` YES (`r = 2`) and NO
  (`r = 3`) witnesses.

## Module Structure

- `Papers/arxiv_2002_10627.lean`: Umbrella export module.
- `Papers/arxiv_2002_10627/Model.lean`: BNPG model, externality classes, Lemma 1, Definitions 1–3.
- `Papers/arxiv_2002_10627/Encoding.lean`: Binary encodings and all Table 1 / Theorem 2 languages.
- `Papers/arxiv_2002_10627/NP.lean`: Polynomial-time checkers and `NP` membership proofs.
- `Papers/arxiv_2002_10627/HardnessConcave.lean`: Theorem 1 and `≥ r` / `⊇ S` `NP`-completeness (concave, sigmoid, general).
- `Papers/arxiv_2002_10627/HardnessGeneral.lean`: Theorems 2 and 3 (`GeneralFactor`, `all`, `= S` for general).
- `Papers/arxiv_2002_10627/HardnessConvex.lean`: Theorem 4 and convex `⊇ S` / `≥ r` `NP`-completeness.
- `Papers/arxiv_2002_10627/Blossom/`: Self-contained unconditional Edmonds' weighted Blossom algorithm (`Defs`, `Duality`, `PolyTimeEnc`, `Invariant`, `DualStep`, `Grow`, `PolyTime`, `ExpandUpdates`, `Expand`, `RerootStep`, `RerootPos`, `Reroot`, `ShrinkCycle`, `Augment`, `Shrink`, `Correctness`).
- `Papers/arxiv_2002_10627/TutteGadgetDefs.lean`, `TutteGadgetForward.lean`, `TutteGadget.lean`: Weighted Tutte gadget and Theorem 5.
- `Papers/arxiv_2002_10627/TractableExact.lean`, `Tractable.lean`: Polynomial-time algorithms for Section 4.1, Theorem 6, and fixed-graph `NDDS(convex, ≥ r)`.
- `Papers/arxiv_2002_10627/Witnesses.lean`: Non-degenerate `n = 4` witnesses.

## Upstream Libraries Reused

- **Mathlib**: `SimpleGraph`, `SimpleGraph.Subgraph`, `SimpleGraph.Subgraph.IsPerfectMatching`,
  `SimpleGraph.IsIndepSet`, `SimpleGraph.IsNClique`, `Sym2`, `Finset`, `ENNReal`.
- **CslibFrontier**: Complexity classes `P`, `NP`, `NPHard`, `NPComplete`, polynomial-time
  reductions `PolyTimeReducible`, canonical `NP`-complete problems `IndependentSet_npHard`,
  `VertexCover_npHard`, `Clique_npHard`, and polynomial-time combinators (`ComputableInPolyTime`,
  `encList`, `encPair`, `encOption`, `encNat`, `encUnary`, `encBool`).

## Formalization Notes

1. **Fixed-graph remark for `NDDS(convex, ≥ r)` (`main.tex:639`, `arXiv:2002.10627`)**:
   Section 3 remarks that even when all edge modification costs are $\infty$ (fixed graph, no
   additions or removals permitted), deciding whether a BNPG admits a PSNE with at least $r$
   investing agents is `NP`-hard for both concave and convex externalities. For concave
   externalities this holds (`Papers.arxiv_2002_10627.nddsConcaveAtLeastFixedGraph_npComplete`).
   For convex externalities (`IsUpwardClosed`), however, the best-response operator on investing
   sets is monotone, so iterating from the full player set $V$ converges in at most $n$ steps to
   a unique maximum PSNE $I^*$ containing every other PSNE; consequently, fixed-graph
   `NDDS(convex, ≥ r)` is solvable in polynomial time
   (`Papers.arxiv_2002_10627.nddsConvexAtLeastFixedGraph_mem_P`, with concrete `n = 4` YES/NO
   witness `Papers.arxiv_2002_10627.witness_convexFixed_yes_and_no`). The Table 1 `NP`-hardness
   entry for `NDDS(convex, ≥ r)` holds unconditionally under the unit-addition and free-removal
   cost regime of Theorem 4
   (`Papers.arxiv_2002_10627.nddsConvexAtLeastUnitAddFreeRemove_npComplete`,
   `Papers.arxiv_2002_10627.nddsConvexAtLeast_npComplete`).
2. **Lemma 1 externality domain (`main.tex:537`, `arXiv:2002.10627`)**:
   Since `g_i(x_i + n_i^x)` evaluates `g_i` at `z + 1` for `z ∈ {0, …, n - 1}`, the domain of
   `g_i` is `{0, …, n}` (`IsNonNegOn n`, `IsNonDecreasingOn n`, `IsConcaveOn n`, `IsConvexOn n`,
   `IsSigmoidOn n`).
3. **Theorem 4 boundary cases (`main.tex:700–730`, `arXiv:2002.10627`)**:
   In the `k`-Clique reduction for `NDDS(convex, ⊇ S)`, the edge cases `k ∈ {0, 1}` and `k > n`
   are handled explicitly in `cliqueToConvexSuperset` and `cliqueToConvexAtLeast`, and the
   quadratic inequality $|S|(nk + k - |S|) \le nk^2$ is proved directly for all $2 \le k \le n$
   (including $k = n$, where equality holds at $|S| = k = n$).
4. **Theorem 5 converse budget bound (`main.tex:1100`, `arXiv:2002.10627`)**:
   The converse proof states that the modification cost of $E \triangle E'$ is "exactly $B$"
   when the matching has cost at most $B$; `Papers.arxiv_2002_10627.thm_polynomial_correctness`
   establishes the exact inequality $\operatorname{modCost}(G', G, \gamma) \le B$. In
   `tutteGadgetInst`, half-edge costs $\gamma_e / 2$ and budget $B$ are doubled to integral values
   $\gamma_e$ and $2B$ so all matching weights remain natural numbers.
5. **Section 4.2 outside-vertex degree and boundary cases (`main.tex:1246–1250`, `arXiv:2002.10627`)**:
   For $i \notin S$, the relevant initial degree under profile $S$ is $d_S(i) = |N_{G'}(i) \cap S|$
   (rather than total degree $d_{G'}(i)$), and boundary cases (`d_S(i) ∉ D_i`, `L_i = 0`,
   `R_i + 1 > |S|`, `S = ∅`, and infinite edge costs) are handled explicitly in `outsideMinCost`
   and `Papers.arxiv_2002_10627.nddsExactToAll_mem_iff`.
