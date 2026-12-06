# Corrections to *A (Slightly) Improved Approximation Algorithm for Metric TSP*

A. R. Karlin, N. Klein and S. Oveis Gharan, *A (Slightly) Improved Approximation Algorithm for
Metric TSP*, [arXiv:2007.01409v6](https://arxiv.org/abs/2007.01409v6).

The script `paper/build.sh` of this repository builds a corrected copy of the paper,
`paper/metric-tsp-corrected.pdf`, from the paper's source on arXiv. Each correction there has a
note marked F1, F2, …, in the order of the text, and the entries below are in the same order.

## 1. Algorithm 1, the accuracy of the weights `λ`

**Kind.** Algorithm mistake.

**Where.** Section 1.1, Algorithm 1, Step 3 (and the paragraph preceding Theorem 1.3).

**What is wrong.** Step 3 of Algorithm 1 asks for a vector `λ : E → ℝ_{≥ 0}` such that
`P_{μ_λ}[e] = x_e (1 ± 2^{-n})` for every `e ∈ E`. This fails in three ways:
- Theorem 1.3 ([AGMOS10, Theorem 5.2]) gives only the one-sided bound `P_{μ_λ}[e] ≤ (1 + δ) x_e`,
  which does not imply `(1 - δ) x_e ≤ P_{μ_λ}[e]`. On the triangle `K_3` with
  `x = (99/100, 99/100, 1/50)`, `δ = 1/100`, and `λ = (9998, 9998, 1)`, the three spanning trees
  have weights proportional to `9998`, `1`, and `1`. Thus
  `P_{μ_λ}[e_1] = P_{μ_λ}[e_2] = 9999/10000 = (1 + δ) x_1`, yet
  `P_{μ_λ}[e_3] = 2/10000 = 0.01 x_3 < 0.99 x_3 = (1 - δ) x_3`.
- Algorithm 1 has no small-`n` branch, and `2^{-n}` is too large when `n` is small. In the proof
  of Theorem 1.1, the matching gain over `1/2` is at most `ε_P β / 6 ≈ 3.025 · 10^{-36}`, while
  the tree cost `(1 + δ) OPT` adds `δ OPT`. For `n ≤ 117`, `2^{-n} ≥ 6.019 · 10^{-36}` exceeds
  the entire gain, and at `n = 118` the net gain `ε_P β / 6 - 2^{-118} ≈ 1.6 · 10^{-38}` falls
  below `10^{-36}`. Under [SV19, Theorem 10] (page 16), `δ = 2^{-n}` also fails to give
  `‖μ - μ_λ‖_1 ≤ ε_P β / 100` for all `n ≤ 290`.
- Under [AGMOS10, Theorem 5.2], setting `δ = 2^{-n}` takes exponential time `2^{Ω(n)}` because of
  the `1/δ` runtime dependence.

**Fix.** Replace Step 3 of Algorithm 1 by calling [AGMOS10, Theorem 5.2] to compute positive
weights `λ` satisfying the one-sided bound `P_{μ_λ}[e] ≤ (1 + δ) x_e` for all `e ∈ E`, with `1/δ`
polynomial in `n` and large enough that `δ ≤ ε_P β / 100` and [SV19, Theorem 10] gives
`‖μ - μ_λ‖_1 ≤ ε_P β / 100` (see "Theorem 1.1, the stability bound of [SV19]"). Taking
`δ = q_0² / (10⁴ n⁶)` with `q_0 = ε_P β / 100` suffices for all `n ≥ 3` (the Lean proof uses the
coarser polynomial `1 / δ = max(1, 107584 |V|^{12} Q⁴)` with `Q = 10^{36} (|V| - 1)`). Instances
with fewer than three cities are returned directly since every tour is optimal. This matches the
one-sided bound used in the proof of Theorem 1.1, works for every `n`, and runs in polynomial
time. Theorem 1.1 is unchanged.

**Lean.** `MetricTSP.agmosPrecision`, `MetricTSP.computeLambda_spec`, and
`MetricTSP.computeLambda_for_tourBound` in `MetricTSP/Algorithm/LambdaStep.lean`, and
`MetricTSP.lambda_step_bounds` in `MetricTSP/Final/CostBound.lean`.

## 2. Theorem 1.3, the running time in `ε`

**Kind.** Proof gap.

**Where.** Section 1.1, Theorem 1.3 (citing [AGMOS10, Theorem 5.2]).

**What is wrong.** Theorem 1.3 cites [AGMOS10, Theorem 5.2] for computing weights
`λ : E → ℝ_{≥ 0}` on a graph `G = (V, E)` with `P_{μ_λ}[e ∈ T] ≤ (1 + ε) z_e` for every `e ∈ E`,
given any point `z` in the spanning tree polytope and any `ε > 0`. It claims a running time
polynomial in `n = |V|`, `-log min_{e ∈ E} z_e`, and `log(1/ε)`. However, [AGMOS10, Theorem 5.2]
(page 11, proved via the multiplicative-update algorithm of [AGMOS10, Section 7]) runs in time
polynomial in `n`, `-log min_{e ∈ E} z_e`, and `1/ε`, not `log(1/ε)`. The `log(1/ε)` dependence
comes from [AGMOS10, Theorem 8.2] (page 20), which additionally requires `z` to lie in the
relative interior of the spanning tree polytope and requires `e^{-n²/2} < ε ≤ 1/4`. Neither
condition holds in Algorithm 1. After splitting a vertex into `u_0` and `v_0`, the vector `x`
satisfies `x(E(V \ {u_0})) = (n - 1) - 1 = |V \ {u_0}| - 1` (and likewise for `V \ {v_0}` and
every tight cut of `x^0`), so `x` always lies on the boundary of the spanning tree polytope for
`n ≥ 4`. Moreover, for the accuracy `δ = q_0² / (10⁴ n⁶)` needed by [SV19, Theorem 10] (with
`q_0 = ε_P β / 100 ≈ 1.815 · 10^{-37}`), the condition `e^{-n²/2} < δ` fails for all `n ≤ 19`.
Thus the `log(1/ε)` running time does not follow from [AGMOS10, Theorem 5.2], and running
Algorithm 1 with `ε = 2^{-n}` under [AGMOS10, Theorem 5.2] would take exponential time. The
conclusion of Theorem 1.3 can be obtained on the boundary in time polynomial in `log(1/ε)` from
[SV19, Theorem 15] (page 21), which is not cited for Theorem 1.3.

**Fix.** State Theorem 1.3 with the actual running time of [AGMOS10, Theorem 5.2]: polynomial in
`n`, `-log min_{e ∈ E} z_e`, and `1/ε`, valid for every `z` in the spanning tree polytope,
including boundary points. Together with replacing `2^{-n}` in Step 3 of Algorithm 1 by a
polynomially small `δ = 1 / poly(n)` (see "Algorithm 1, the accuracy of the weights `λ`" and
"Theorem 1.1, the stability bound of [SV19]"), [AGMOS10, Theorem 5.2] applies directly on the
boundary and still runs in polynomial time. Theorem 1.1 is unchanged.

**Lean.** `MetricTSP.AGMOS_Theorem_5_2_Statement` in `MetricTSP/Cited/MaxEntropyAlgorithm.lean` and
`MetricTSP.agmos_theorem_5_2` in `MetricTSP/Algorithm/AGMOSPolyTime.lean`.

## 3. Theorem 2.15, the form of the extremal distributions

**Kind.** Statement mistake.

**Where.** Section 2.5, Theorem 2.15 (citing [Hoe56, Corollary 2.1]).

**What is wrong.** Theorem 2.15 says: "Let `B_1, …, B_n` be `n` independent Bernoulli random
variables with success probabilities `p_1, …, p_n`, where `∑_{i=1}^n p_n = q` that minimizes (or
maximizes) `E[g(B_1 + ⋯ + B_n)]` over all such distributions. Then, `p_1, …, p_n ∈ {0, x, 1}` for
some `0 < x < 1`." First, the sum contains an index misprint `p_n` instead of `p_i`. Second,
claiming that every minimizer or maximizer takes values in `{0, x, 1}` is false whenever the
extremum is not unique. For a minimal counterexample, take `n = 2`, `q = 1`, and the constant
function `g(k) = 0` (or the linear function `g(k) = k`): the vector `p = (1/4, 3/4)` satisfies
`p_1 + p_2 = 1` and attains both the minimum and maximum, yet has two distinct entries in `(0, 1)`.
The same happens for indicator functions used in the paper: with `n = 3`, `q = 2`, and
`g(k) = 1_{k = 0}`, the vector `p = (1, 1/4, 3/4)` attains the global minimum
`P[B_1 + B_2 + B_3 = 0] = 0`. Every use in the paper (Corollary 2.17, Lemma 2.21, Lemma 5.16,
Lemma 5.17, Lemma 5.22, and Lemma 5.27) needs only that an extremizer of this form exists.

**Fix.** Change `∑_{i=1}^n p_n = q` to `∑_{i=1}^n p_i = q`, and state the theorem existentially as
in [Hoe56, Corollary 2.1]: for any `g : {0, …, n} → ℝ` and `0 ≤ q ≤ n`, both the minimum and the
maximum of `E[g(B_1 + ⋯ + B_n)]` over independent Bernoulli variables with `∑_{i=1}^n p_i = q` are
attained by some vector with `p_1, …, p_n ∈ {0, x, 1}` for some `0 < x < 1` (with `x ∈ (0, 1)`
arbitrary when all entries are `0` or `1`). All later results are unchanged.

**Lean.** `MetricTSP.Theorem_2_15_Statement` in `MetricTSP/Cited/Hoeffding.lean` and
`MetricTSP.theorem_2_15` in `MetricTSP/Cited/Proofs/Hoeffding.lean`.

## 4. Lemma 2.18, the hypotheses on the distribution

**Kind.** Statement mistake.

**Where.** Section 2.5, Lemma 2.18 and its proof.

**What is wrong.** Lemma 2.18 assumes only that `p_0, …, p_n` is a log-concave sequence and
`γ p_i ≥ p_{i+1}` for some `i` and `γ < 1`, concluding `∑_{j=k}^n p_j ≤ p_k / (1 - γ)` for all
`k ≥ i` and `∑_{j=i+1}^n j p_j ≤ (p_{i+1} / (1 - γ))(i + 1 + γ / (1 - γ))`. Section 2.4 defines
log-concavity for arbitrary real sequences and defines "no internal zeros" separately. Without
nonnegativity (`p_j ≥ 0`), no internal zeros, and `p_i > 0` (along with the index bounds
`i + 1 ≤ n` and `k ≤ n`), both inequalities fail independently:
- Without `p_i > 0`: even the nonnegative, zero-free Bernoulli-sum law `p = (0, 0, 1)` (`n = 2`,
  `i = 0`, `γ = 1/2`) satisfies `γ p_0 = 0 ≥ 0 = p_1`, yet `∑_{j=0}^2 p_j = 1 > 0 = p_0 / (1 - γ)`
  and `∑_{j=1}^2 j p_j = 2 > 0`.
- Without no internal zeros: the nonnegative distribution `p = (1/2, 0, 0, 1/2)` (`n = 3`,
  `i = 0`, `γ = 1/4`) is log-concave with `p_0 = 1/2 > 0` and `γ p_0 = 1/8 ≥ 0 = p_1`, yet
  `∑_{j=0}^3 p_j = 1 > 2/3 = p_0 / (1 - γ)` and `∑_{j=1}^3 j p_j = 3/2 > 0`.
- Without nonnegativity: the zero-free log-concave sequence `p = (1, -1, 1)` (`n = 2`, `i = 0`,
  `γ = 1/2`) has `p_0 = 1 > 0` and `γ p_0 = 1/2 ≥ -1 = p_1`, yet at `k = 1`,
  `∑_{j=1}^2 p_j = 0 > -2 = p_1 / (1 - γ)` and `∑_{j=1}^2 j p_j = 1 > -4`.
Every application in the paper (Corollary 2.19, Lemma 5.3, Lemma 5.15, Lemma 5.16, and Lemma A.1)
is to a nonnegative Bernoulli-sum or strongly Rayleigh rank sequence (hence without internal
zeros) at an index `i < n` with `p_i > 0`.

**Fix.** Require `p_0, …, p_n` to be a nonnegative log-concave sequence with no internal zeros,
`0 ≤ i < n`, `p_i > 0`, and `i ≤ k ≤ n` in the first bound (`γ ≥ 0` follows from
`0 ≤ p_{i+1} ≤ γ p_i` and `p_i > 0`). In the proof, avoid dividing by zero when some `p_{j+1} = 0`
by proving `p_{j+1} ≤ γ p_j` for all `i ≤ j < n` by induction on `j`: if `p_j = 0`, then `p_i > 0`
and no internal zeros force `p_{j+1} = 0`. Otherwise `p_{j-1} > 0` as well, and log-concavity
`p_{j-1} p_{j+1} ≤ p_j² ≤ γ p_{j-1} p_j` gives `p_{j+1} ≤ γ p_j`. Both bounds then follow from the
geometric series. All later results are unchanged.

**Lean.** `MetricTSP.lemma_2_18` in `MetricTSP/Prelim/LogConcave.lean`.

## 5. Fact 2.20, the lower bound on `k`

**Kind.** Statement mistake.

**Where.** Section 2.5, Fact 2.20 and its proof.

**What is wrong.** Fact 2.20 states: "For integers `k < t` and `k - 1 ≤ p ≤ k`,
`∏_{i=1}^{k-1} (1 - i/t) (1 - p/t)^{t - k} ≥ e^{-p}`." It omits a lower bound on `k` (or `p ≥ 0`).
At `k = 0`, `p = -1`, and `t = 1`, the empty product is `1`, so the left-hand side is
`(1 - (-1)/1)^1 = 2`, whereas the right-hand side is `e^1 ≈ 2.718 > 2`. The only use in the paper
(Lemma 2.21, Section 2.5) has `p > 0` and `1 ≤ k < t`.

**Fix.** Add the hypothesis `1 ≤ k` (or `k ≥ 0` and `p ≥ 0`, which also covers `k = 0, p = 0`,
where both sides equal `1` for every `t ≥ 1`). In the proof, write the final term of the
derivative sum directly as `(k - 1) / (t(t - k + 1))` instead of `1 / (t² (1/(k - 1) - 1/t))` so
that `k = 1` avoids division by zero. Lemma 2.21 and all later results are unchanged.

**Lean.** `MetricTSP.fact_2_20` in `MetricTSP/Prelim/Poisson.lean`.

## 6. Lemma 2.21, the case `k < p < k + 1`

**Kind.** Proof gap.

**Where.** Section 2.5, proof of Lemma 2.21, the case `k < p < k + 1`.

**What is wrong.** After applying Theorem 2.15 and removing the `ℓ` Bernoulli variables with
success probability `1`, the remaining `n` independent Bernoulli variables each have success
probability `p/n < 1`, so `n > p > k`. In the case `k < p < k + 1`, the proof writes
`P[X = k] = ∏_{i=1}^{k-1} (1 - i/n) (p^k / k!) (1 - p/n)^{n - p} (1 - p/n)^{p - k}`
`≥ ∏_{i=1}^{k-1} (1 - i/n) (p^k / k!) (1 - p/n)^{n - k} (1 - p/n)^{p - k}`
`≥ Poi(p, k) (1 - p/n)^{p - k}`,
citing Fact 2.20 for the last inequality. The first inequality holds because `0 < 1 - p/n < 1` and
`n - p < n - k`. However, the second inequality is false and invokes Fact 2.20 outside its range
`k - 1 ≤ p ≤ k`. For a counterexample with `k ≥ 1`, take `k = 1`, `p = 9/5`, and `n = 2`: the
product times `(1 - p/n)^{n - k}` is `1 - 9/10 = 1/10`, whereas `e^{-9/5} > 1/10` (since
`e^{9/5} < 3² = 9 < 10`). Lemma 2.21 itself still holds.

**Fix.** Keep `(1 - p/n)^{n - p}` (omitting the intermediate weakening to `(1 - p/n)^{n - k}`) and
prove `∏_{i=1}^{k-1} (1 - i/t) (1 - p/t)^{t - p} ≥ e^{-p}` directly for all real `t > p ≥ k`.
Define `f(t) = ∑_{i=1}^{k-1} ln(1 - i/t) + (t - p) ln(1 - p/t)` on `(p, ∞)`. Differentiating gives
`f'(t) = ∑_{i=1}^{k-1} i / (t(t - i)) + ln(1 - p/t) + p/t`.
Because `s ↦ s / (t(t - s))` is increasing on `[0, k]` (using `k ≤ p < t`),
`∑_{i=1}^{k-1} i / (t(t - i)) ≤ ∫_0^k s / (t(t - s)) ds = -k/t - ln(1 - k/t)`.
Combining this bound with `ln(1 - u) ≤ -u` for `u = (p - k)/(t - k) ∈ [0, 1)` yields
`f'(t) ≤ (p - k)/t + ln((1 - p/t) / (1 - k/t)) = (p - k)/t + ln(1 - (p - k)/(t - k)) ≤ (p - k)/t - (p - k)/(t - k) ≤ 0`.
Therefore `f` is nonincreasing on `(p, ∞)`. As `t → ∞`, each `ln(1 - i/t)` tends to `0` and
`(t - p) ln(1 - p/t)` tends to `-p`, so `f(n) ≥ -p` and
`∏_{i=1}^{k-1} (1 - i/n) (1 - p/n)^{n - p} ≥ e^{-p}`. Multiplying by `(p^k / k!) (1 - p/n)^{p - k}`
and using `n ≥ k + 1` (since `n` is an integer with `n > p > k`) gives
`P[X = k] ≥ Poi(p, k) (1 - p/(k + 1))^{p - k}`. Lemma 2.21 and all later results are unchanged.

**Lean.** `MetricTSP.prod_one_sub_div_mul_rpow_ge_exp` in `MetricTSP/Prelim/Poisson.lean` and
`MetricTSP.lemma_2_21` in `MetricTSP/Prelim/BernoulliBounds.lean`.

## 7. Theorem 1.1, the distribution `μ_{λ*}` on the boundary

**Kind.** Proof gap.

**Where.** Section 3, proof of Theorem 1.1 (and Sections 2.4 and 2.6, where strong Rayleighness,
Fact 2.8, Lemma 2.26, and Lemma 2.27 are proved only for `λ`-uniform distributions).

**What is wrong.** The proof of Theorem 1.1 writes: "For `μ = μ_{λ*}` the max entropy distribution
with marginals `x` and `β > 0` a parameter we choose below, let `s, s*` be as defined in
Theorem 3.1." However, on every Held–Karp instance with `n_0 ≥ 3` original cities, no finite
nonnegative weight vector `λ*` gives a `λ*`-uniform spanning tree distribution with exact marginals
`x` (contradicting Footnote 2 in Section 1.1, which notes that exact `λ`-uniform marginals need
not exist). After splitting a city `u` into `u_0` and `v_0`, every edge `(u_0, w) ∈ E` satisfies
`x_{(u_0, w)} = x^0_{(u, w)} / 2 ≤ 1/2` (since `2 ≤ x^0(δ({u, w})) = 4 - 2 x^0_{(u, w)}`), while
`x(δ(u_0)) = 1`. Hence `u_0` has at least two incident edges `(u_0, a), (u_0, b) ∈ E`. Because
`G = (V, E)` is connected, `{(u_0, a), (u_0, b)}` extends to a spanning tree `T_0` with
`deg_{T_0}(u_0) ≥ 2`. Since `E` is the positive support of `x`, any `λ*` matching `x` must have
`λ*_e > 0` for all `e ∈ E`, which gives `P_{μ_{λ*}}[T_0] > 0` and therefore
`E_{μ_{λ*}}[deg_T(u_0)] > 1 = x(δ(u_0))` (as every spanning tree has `deg_T(u_0) ≥ 1`). For a
minimal example, take `K_3` split into `{u_0, v_0, a, b}` with edges
`(u_0, a), (u_0, b), (v_0, a), (v_0, b), (a, b)` and `x = (1/2, 1/2, 1/2, 1/2, 1)`: all four
spanning trees omitting `(a, b)` have positive weight under any `λ* > 0`, forcing
`P_{μ_{λ*}}[(a, b) ∈ T] < 1 = x_{(a, b)}`. Because Sections 3–7 apply strong Rayleighness,
Fact 2.8, and Lemmas 2.23, 2.26, and 2.27 to `μ`, treating `μ` as `λ*`-uniform leaves a gap on the
boundary of the spanning tree polytope. Theorem 1.1 and Theorem 3.1 still hold.

**Fix.** Define `μ` as the unique maximizer of Shannon entropy
`H(q) = -∑_{T ∈ 𝒯} q(T) ln q(T)` over all spanning tree distributions on `G = (V, E)` with
marginals `x`. Existence follows from the spanning tree polytope description (Section 2.1,
Equation (2)) and compactness, and uniqueness follows from strict concavity of `H`. Let `F_x` be
the minimal face of the spanning tree polytope containing `x`, and let `𝒯_x` be the spanning trees
whose indicator vectors lie in `F_x`. Because `x` lies in the relative interior of `F_x`,
[AGMOS10, Theorem 5.1] (page 10) gives finite weights `γ* ∈ ℝ^E` with
`μ(T) ∝ exp(∑_{e ∈ T} γ*_e)` on `𝒯_x` and `μ(T) = 0` outside `𝒯_x`. Taking an outward normal
`a ∈ ℝ^E` of `F_x` (constant on `𝒯_x` and strictly smaller outside `𝒯_x`) and setting
`λ^{(t)}_e = exp(γ*_e + t a_e) > 0` yields `μ = lim_{t → ∞} μ_{λ^{(t)}}`. Each `μ_{λ^{(t)}}` is
strongly Rayleigh (Section 2.4), and Hurwitz's theorem preserves real stability under pointwise
limits (with nonzero limit since `g_μ(1, …, 1) = 1`), so `μ` is strongly Rayleigh. For Fact 2.8,
conditioning `μ` on a subset `S` inducing a tree still makes `T ∩ E(S)` and `T \ E(S)` independent
and maximum-entropy on `G[S]` and `G/S`: replacing the conditional distribution by the product of
its two projections preserves all marginals and strictly increases entropy unless the two parts
are independent (by Gibbs' inequality), contradicting maximality of `μ`. Finally, Lemmas 2.23,
2.26, and 2.27 use only spanning-tree support and strong Rayleighness, so they hold directly for
`μ`. All later results are unchanged.

**Lean.** `MetricTSP.IsMaxEntropyDist` in `MetricTSP/Basic/SpanningTrees.lean`;
`MetricTSP.isMaxEntropyDist_unique` and `MetricTSP.maxEntropyIsSR_of_limit` in
`MetricTSP/Cited/MaxEntropy.lean`; `MetricTSP.maxEntropyExists` and
`MetricTSP.maxEntropyIsLimitOfLambdaUniform` in `MetricTSP/Cited/Proofs/MaxEntropy.lean`;
`MetricTSP.srLimitClosed` in `MetricTSP/Cited/Proofs/Hurwitz.lean`;
`MetricTSP.fact_2_8_maxEntropy` in `MetricTSP/Prelim/MaxEntropyTreeIndep.lean`; and
`MetricTSP.lemma_2_23_maxEntropy` (`MetricTSP/Prelim/RandomSpanningTrees.lean`),
`MetricTSP.lemma_2_26_maxEntropy` (`MetricTSP/Prelim/WPath.lean`), and
`MetricTSP.lemma_2_27_maxEntropy` (`MetricTSP/Prelim/CrossingCorrelation.lean`).

## 8. Theorem 1.1, the sign in property (i)

**Kind.** Misprint.

**Where.** Section 3, proof of Theorem 1.1, justification of the lower bound for cuts that are not
`η`-near minimum cuts of `z`.

**What is wrong.** Justifying `y(δ(S)) + y*(δ(S)) ≥ z(δ(S)) / 2 - β x(δ(S))`, the proof writes
that property (i) of Theorem 3.1 "says that `s_e ≥ x_e β` with probability 1 for all LP edges",
omitting the minus sign. Property (i) of Theorem 3.1 states `s_e ≥ -x_e β`, and the displayed
inequality above already uses `-β x(δ(S))`.

**Fix.** Change `s_e ≥ x_e β` to `s_e ≥ -x_e β`. No argument changes.

**Lean.** `MetricTSP.Theorem_3_1_Statement` in `MetricTSP/Overview/MainTechnical.lean` and
`MetricTSP.ojoin_feasible` in `MetricTSP/Overview/OJoinBound.lean`, both of which use
`-(x_e β) ≤ s_e`.

## 9. Theorem 1.1, the stability bound of [SV19]

**Kind.** Proof gap.

**Where.** Section 3, proof of Theorem 1.1, the `ℓ_1` marginal bound and the stability bound on
`‖μ - μ_λ‖_1` (citing [SV19, Theorem 4]).

**What is wrong.** Starting from `P_{μ_λ}[e] ≤ (1 + δ) x_e` for every `e ∈ E`, two steps fail.
First, the proof writes `∑_{e ∈ E} |P_μ[e] - P_{μ_λ}[e]| ≤ n δ`, dropping a factor of `2`: because
`∑_{e ∈ E} P_{μ_λ}[e] = ∑_{e ∈ E} x_e = n - 1`, the positive and negative deviations are equal,
giving `2(n - 1) δ` rather than `n δ`. On the `4`-cycle `C_4` (`n = 4`) with
`x = (3/4, 3/4, 3/4, 3/4)`, `δ = 1/10`, and `λ = (19, 19, 19, 7)`, the four spanning trees have
weights proportional to `7, 7, 7, 19`, giving marginals `p = (33/40, 33/40, 33/40, 21/40)`. Every
edge satisfies `p_e ≤ (1 + δ) x_e = 33/40`, yet `∑ |p_e - x_e| = 18/40 = 4.5 δ > 4 δ = n δ`.
Second, the proof cites [SV19, Theorem 4] to claim `‖μ - μ_λ‖_1 ≤ O(n⁴ δ)` and concludes that some
`δ ≪ n^{-4}` gives `‖μ - μ_λ‖_1 ≤ ε_P β / 100`. However, [SV19, Theorem 4] (page 4) does not give
a linear bound in `δ`. It states that `‖θ_1 - θ_2‖_2 ≤ ε` implies `‖q^{θ_1} - q^{θ_2}‖_1 ≤ R_ε √ε`
with `R_ε = poly(m, log(1/ε))` (indeed, [SV19, page 5] leaves improving `√ε` to `ε` as an open
question). For spanning trees (`m ≤ n(n - 1)/2` and `ε = 2(n - 1) δ`), the full bound [SV19,
Theorem 10] (page 16) scales as `O(n^{5/2} √((ln n + (1/n) ln(1/δ)) δ))`. At `δ = c n^{-4}` for
any fixed `c > 0`, this grows as `Θ(√(c n ln n))`, so `δ ≪ n^{-4}` does not justify
`‖μ - μ_λ‖_1 ≤ ε_P β / 100`. Theorem 1.1 itself still holds.

**Fix.** Replace `n δ` by `2(n - 1) δ` and apply [SV19, Theorem 10] (page 16) to the spanning
tree polytope (`m = |E| ≤ n(n - 1)/2`, unary facet complexity `M = 1`, uniform prior `L_p = 0`,
`|𝒯| ≤ n^{n - 2}`, Euclidean diameter `d ≤ √(2(n - 1))`, and `ε = 2(n - 1) δ`, using that `μ_λ` is
the unique maximum-entropy distribution for its own marginals). With `δ_0 = ε² / (8(n - 1))` and
`R = m √m ((n - 2) ln n + ln(2 m / δ_0))`, [SV19, Theorem 10] gives
`‖μ - μ_λ‖_1 ≤ √(2(δ_0 + 4 R ε)) + √(2 δ_0) = O(n^{5/2} √((ln n + (1/n) ln(1/δ)) δ))`.
Because `q_0 = ε_P β / 100` is a positive absolute constant, taking a smaller polynomially small
`δ`—such as `δ = q_0² / (10⁴ n⁶)` (or the coarser `1 / δ = max(1, 107584 n^{12} Q⁴)` with
`Q = 10^{36} (n - 1)` used in Lean)—yields `‖μ - μ_λ‖_1 ≤ q_0` for all `n ≥ 3`. Because `1/δ`
remains polynomial in `n`, [AGMOS10, Theorem 5.2] still runs in polynomial time. Theorem 1.1 is
unchanged.

**Lean.** `MetricTSP.SV19_Theorem_10_Statement` in `MetricTSP/Cited/MaxEntropyAlgorithm.lean`,
`MetricTSP.sv19_theorem_10` in `MetricTSP/Cited/Proofs/Stability.lean`,
`MetricTSP.sum_abs_marginal_sub_le_of_one_sided` and `MetricTSP.computeLambda_spec` in
`MetricTSP/Algorithm/LambdaStep.lean`, and `MetricTSP.lambda_step_bounds` in
`MetricTSP/Final/CostBound.lean`.

## 10. Theorem 1.1, the final constant

**Kind.** Misprint.

**Where.** Section 3, proof of Theorem 1.1, the concluding constant calculation.

**What is wrong.** With `q ≤ ε_P β / 100`, `ε_P = 3.12 · 10^{-16}`, and
`β = η / 4.1 = ε_P / 5362.8` (from Equation (9)), the proof bounds the expected matching cost by
`(1/2 - (1/6) ε_P β + ε_P β / 100) OPT` and the expected tree cost by `(1 + δ) OPT`, and claims a
`3/2 - 3 · 10^{-36}` approximation factor. However, the leading term alone is
`(1/6) ε_P β ≈ 3.0253 · 10^{-36}`, and subtracting `ε_P β / 100 ≈ 0.1815 · 10^{-36}` yields
`2.8438 · 10^{-36} < 3 · 10^{-36}` (even keeping the `1/2` in `q (OPT / 2)` gives
`2.9345 · 10^{-36} < 3 · 10^{-36}`). The constant `ε > 10^{-36}` stated in Theorem 1.1 still
holds with almost a factor of `3` to spare.

**Fix.** Either replace `3/2 - 3 · 10^{-36}` by `3/2 - 2.8 · 10^{-36}` (or `3/2 - 2 · 10^{-36}`),
or tighten the free tolerances to `q ≤ ε_P β / 1000` and `δ ≤ 10^{-38}`, which gives
`(1/6 - 1/1000) ε_P β - δ > 3.007 · 10^{-36} - 10^{-38} > 3 · 10^{-36}` even with
`ε_P = 3.12 · 10^{-16}`. No argument changes, and Theorem 1.1 holds unchanged.

**Lean.** `MetricTSP.final_constant` and `MetricTSP.expected_tour_cost_le_final` in
`MetricTSP/Overview/TourBound.lean` (and `MetricTSP.algorithm1With_average_cost_le` in
`MetricTSP/Final/CostBound.lean`), which prove `ε_P β / 6 ≥ 3 · 10^{-36}` and obtain
`3/2 - 2 · 10^{-36} < 3/2 - 10^{-36}` for `q ≤ 10^{-36}` and `δ ≤ 5 · 10^{-37}`.

## 11. Lemma 4.18, the choice of `R` and `R'` in Case 1

**Kind.** Proof gap.

**Where.** Section 4.3, proof of Lemma 4.18, Case 1 (`A ∈ ℒ` with `ℓ(L) = i + 1`).

**What is wrong.** In Case 1, `A ∈ ℒ` has `ℓ(A) = i + 2`, `L ∈ ℒ` is the strict parent of `A` with
`ℓ(L) = i + 1`, and `L' ∈ ℒ` is the strict parent of `L` (so `ℓ(L') ≤ i`). Cut `R ∈ ℛ` crosses `A`
and `L` on the right, and `R' ∈ ℛ` crosses `L` and `L'` on the right. The proof writes: "since
both `R, R'` cross `L` (on the right) they have a non-empty intersection, so one of them say `R'`
is an ancestor of the other (`R`) and therefore `R'` must intersect `A`", and then concludes
`x(δ(A ∪ R)) ≤ 2 + 4η` and `x(δ(L' \ (A ∪ R))) ≤ 2 + 6η` with `L' \ (A ∪ R) = [ℓ(L'), i + 2)`.
This fails for two reasons. First, `R` and `R'` are not symmetric (`R` crosses `A` and `L`, while
`R'` crosses `L` and `L'`), so one cannot assume without loss of generality that `R'` is an
ancestor of `R`. Second, the next lines switch back from `R'` to `R` in `L' \ (A ∪ R)`, which
fails when `R` does not cross `L'`. Both failures occur in valid polygons (Definition 4.8) with
`m = 9` and `i = 1`, writing `[a, b)` for the atom interval `{a_a, …, a_{b-1}}`:
- Take `ℒ = {A = [3, 5), L = [2, 6), L' = [1, 7)}` and `ℛ = {R' = [5, 8), R = [4, 9)}`. Every arc
  `1, …, 9` is an endpoint, the crossing graph is connected, `R` crosses `A` and `L`, and `R'`
  crosses `L` and `L'`, yet `R' ⊂ R` and `R' ∩ A = ∅`.
- Take `ℒ = {A = [3, 5), L = [2, 6), L' = [1, 8)}` and `ℛ = {R = [4, 7), R' = [3, 9)}`. Again
  every polygon axiom holds and `R ⊂ R'`, yet `r(R) = 7 < 8 = r(L')`, so `R` does not cross `L'`
  and `L' \ (A ∪ R) = {a_1, a_2, a_7}` is disconnected rather than `[1, 3)`.
Lemma 4.18 itself still holds.

**Fix.** Because both `R` and `R'` belong to `ℛ` and cross `L` on the right, both contain
`a_{r(L) - 1}` (`ℓ(R), ℓ(R') < r(L) < r(R), r(R')`), so `R ∩ R' ≠ ∅`. By Fact 4.11 (`ℛ` is
laminar), one contains the other. Let `R* ∈ {R, R'}` be the larger cut, so `R ⊆ R*` and `R' ⊆ R*`.
This single cut `R*` inherits the needed endpoint inequalities from both `R` and `R'`:
- Because `R* ∈ {R, R'}` crosses `L` on the right, `ℓ(R*) > ℓ(L) = i + 1`, so `ℓ(R*) ≥ i + 2 = ℓ(A)`.
- Because `R ⊆ R*` and `R` crosses `A` on the right, `ℓ(R*) ≤ ℓ(R) < r(A) < r(R) ≤ r(R*)`.
- Because `R' ⊆ R*` and `R'` crosses `L'` on the right, `r(R*) ≥ r(R') > r(L')`.
Therefore either `ℓ(R*) = ℓ(A)` (so `A ⊆ R*` and `A ∪ R* = R*` satisfies `x(δ(A ∪ R*)) ≤ 2 + 2η ≤ 2 + 4η`)
or `ℓ(A) < ℓ(R*) < r(A) < r(R*)` (so `A` and `R*` cross, and Lemma 2.5 gives
`x(δ(A ∪ R*)) ≤ 2 + 4η`). In either case `A ∪ R* = [i + 2, r(R*))`. Since
`ℓ(L') ≤ i < i + 2 < r(A) ≤ r(L') < r(R*)`, the cut `A ∪ R*` crosses `L'` on the right, and
Lemma 2.5 yields `x(δ(L' \ (A ∪ R*))) ≤ 2 + 6η` with `L' \ (A ∪ R*) = [ℓ(L'), i + 2)` and
`ℓ(L') ≤ i`. Lemma 4.18 and all later results are unchanged.

**Lean.** `MetricTSP.Polygon.lemma_4_18` in `MetricTSP/Polygons/PairCuts.lean`.

## 12. Theorem 4.24, the hypothesis `η < 1/100`

**Kind.** Statement mistake.

**Where.** Section 4.4, Theorem 4.24 and its proof.

**What is wrong.** Unlike Theorem 4.2 (Section 4.1), the statement of Theorem 4.24 places no upper
bound on `η`. Its proof sets `s*_{e*_i} = 2.05 β` (or `2.05 β / 2` for a singly-mapped atom) and
writes `s(δ(S)) + s*(δ(S)) ≥ -(2 + 2η) β + 2.05 β ≥ 0` "for `η < 1/100`". Without an upper bound
on `η`, this step fails whenever `η > 1/40 = 0.025` (for example, at `η = 1/20`,
`-(2 + 2η) + 2.05 = -0.05 < 0`). The only call site of Theorem 4.24 in the paper is Theorem 4.6
(Section 4.5), which assumes `η ≤ 10^{-12} < 1/100`.

**Fix.** Add `η < 1/100` to the statement of Theorem 4.24 (matching Theorem 4.2), which makes the
proof valid as written. (Alternatively, Theorem 4.24 holds for all `η ≥ 0` by replacing `2.05 β`
with `(2 + 2η) β` and `2.05 β / 2` with `(2 + 2η) β / 2`: then
`E[s*_{e*_i}] ≤ min(1, 88η)(2 + 2η) β ≤ 181 η β` for every `η ≥ 0`, since `88(2 + 2η) ≤ 181` for
`η ≤ 5/176` and `2 + 2η ≤ 181η` for `η ≥ 2/179 < 5/176`.) Theorem 4.6 and all later results are
unchanged.

**Lean.** `MetricTSP.Theorem_4_24_Statement` in `MetricTSP/Polygons/Statements.lean` and
`MetricTSP.theorem_4_24` in `MetricTSP/Polygons/CrossedOneSide.lean`, which include `η < 1/100`.

## 13. Theorem 4.24, left-happy and right-happy cuts

**Kind.** Statement mistake.

**Where.** Section 4.4, Theorem 4.24, first bullet, and its applications in Section 4.5, proof of
Theorem 4.6 (Types 4 and 5).

**What is wrong.** The first bullet of Theorem 4.24 states: "If `u` is happy then, for any cut
`S ∈ 𝒞'` if `δ(S)_T` is odd then we have `s(δ(S)) + s*(δ(S)) ≥ 0`." By the definition of a happy
polygon in Section 4.4, `u` is happy when `A_T` is odd, `B_T` is odd, and `C_T = 0`, whereas `u`
is left-happy when `A_T` is odd and `C_T = 0` (and right-happy when `B_T` is odd and `C_T = 0`).
In the proof of Theorem 4.6, Type 4 handles a leftmost cut or leftmost atom `S ∈ 𝒞'` by splitting
on whether `u` is left-happy: if `u` is not left-happy it applies Theorem 4.33 (iii), and if `u`
is left-happy it invokes Theorem 4.24. Type 5 does the same for a triangle via Lemma 4.25, which
inherits the statement of Theorem 4.24. When a spanning tree `T` has `A_T = 1`, `B_T = 0`, and
`C_T = 0`, the polygon `u` is left-happy but not happy. If a leftmost cut or leftmost atom
`S ∈ 𝒞'` has `δ(S)_T` odd, then Theorem 4.33 (iii) does not apply (since `u` is left-happy), the
printed first bullet of Theorem 4.24 does not apply (since `u` is not happy), and the second
bullet does not apply (since `S` is leftmost). Thus the stated first bullet is too weak to justify
Types 4 and 5 of Theorem 4.6.

**Fix.** Strengthen the first bullet of Theorem 4.24 to match what its proof already proves: if
`u` is left-happy, then `s(δ(S)) + s*(δ(S)) ≥ 0` for every leftmost cut or leftmost atom `S ∈ 𝒞'`
with `δ(S)_T` odd. Symmetrically, if `u` is right-happy, the same holds for every rightmost cut or
rightmost atom `S ∈ 𝒞'` with `δ(S)_T` odd. The existing proof establishes this directly: for a
leftmost cut or atom `S ∈ 𝒞'` with `δ(S)_T` odd, if `u` is left-happy then `S` is not happy, which
triggers `ℐ_1(e*_i)` and adds `2.05 β` to `s*(δ(S))`, with the symmetric argument on the right (see
also "Theorem 4.24, the hypothesis `η < 1/100`"). With this change, Types 4 and 5 of
Theorem 4.6 and all later results hold unchanged.

**Lean.** `MetricTSP.Theorem_4_24_Statement` in `MetricTSP/Polygons/Statements.lean` and
`MetricTSP.theorem_4_24` in `MetricTSP/Polygons/CrossedOneSide.lean`.

## 14. Lemma 4.25, the range of `η`

**Kind.** Proof gap.

**Where.** Section 4.4, proof of Lemma 4.25.

**What is wrong.** Lemma 4.25 assumes only that `X`, `Y`, and `S = X ∪ Y` are `ε_η`-near minimum
cuts with respect to `x`, where `ε_η = 14 η` (Equation (16)). Setting `s*_{e*} = 2.05 β`, the
proof claims `s(δ(X)) + s*(δ(X)) ≥ 0` "as `s(δ(X)) ≥ -(2 + 2η) β` and `s*_{e*} = 2.05 β`" and
cites `η < 1/100` at the end. However, `x(δ(X)) ≤ 2 + 14 η` and `s_e ≥ -β x_e` give only
`s(δ(X)) ≥ -(2 + 14 η) β`, not `-(2 + 2η) β`. For `η ∈ (1/280, 1/100)` (for example
`η = 9/1000`), we have `-(2 + 14 η) + 2.05 = -0.076 < 0`, so `2.05 β` fails to cover `s(δ(X))`.
Raising `2.05` to `2 + 14/100 = 2.14` while keeping the proof's `P[ℐ_1(e*)] ≤ 3 ε_η = 42 η` yields
`42 · 2.14 η β = 89.88 η β > 87 η β`, exceeding the claimed bound. The only call site of
Lemma 4.25 is Type 5 of Theorem 4.6 (Section 4.5), where `η ≤ 10^{-12}` (and the rescued atom is
also an `η`-near minimum cut of `z`, hence a `2η`-near minimum cut of `x`). Lemma 4.25 itself
still holds.

**Fix.** Either add the hypothesis `14 η ≤ 5/100` (that is, `η ≤ 1/280`, satisfied with wide
margin by `η ≤ 10^{-12}` in Theorem 4.6), which gives `-(2 + 14 η) β + 2.05 β ≥ 0` directly from
`x(δ(X)) ≤ 2 + 14 η`, or replace `2.05 β` by `(2 + 14 η) β` and bound `P[ℐ_1(e*)] ≤ (3/2) ε_η = 21 η`
by Lemma 2.23 (each of `X`, `Y`, `S` fails to be a tree with probability at most `ε_η / 2`). Under
the second option, `E[s*_{e*}] ≤ min(1, 21 η)(2 + 14 η) β ≤ 87 η β` holds for all `η ≥ 0` (since
`21(2 + 14 η) ≤ 87` for `η ≤ 15/98` and `2 + 14 η ≤ 87 η` for `η ≥ 2/73 < 15/98`). Theorem 4.6 and
all later results hold unchanged.

**Lean.** `MetricTSP.lemma_4_25` in `MetricTSP/Polygons/Triangles.lean`, which assumes
`14 * η ≤ 5 / 100` and sets `s*_{e*} = 2.05 β`.

## 15. Theorem 4.6, the sum `s*` and the number of groups

**Kind.** Misprint.

**Where.** Section 4.5, proof of Theorem 4.6.

**What is wrong.** The proof defines `s*` as "the sum of the `s*` vectors from Theorem 4.2 and
Theorem 4.24", omitting that the sum runs over all non-triangle polygons (Theorem 4.24) and over
all triangles (Lemma 4.25). Both are used in the same proof, which invokes Observation 4.35 (every
OPT edge is interior to at most one polygon or triangle) and applies Lemma 4.25 in Type 5. Also,
before listing Types 1–5 for condition (ii), the text prints "We consider 4 groups of cuts"
instead of 5.

**Fix.** Define `s*` as the sum of the vector from Theorem 4.2, the vectors from Theorem 4.24 over
all non-triangle polygons in `ℋ`, and the vectors from Lemma 4.25 over all triangles in `ℋ` (since
`87 ≤ 181`, Observation 4.35 still gives `E[s*_{e*}] ≤ (37 + 181) η β = 218 η β`), and change
"4 groups" to "5 groups". No argument changes.

**Lean.** `MetricTSP.theorem_4_6` in `MetricTSP/Polygons/BeforeTechnical.lean`, which sums `s*`
over Theorem 4.2, every non-triangle polygon, and every triangle (via its private helper
`exists_poly_slack_family`).

## 16. Theorem 4.6, the root cut in Type 2

**Kind.** Degenerate case.

**Where.** Section 4.5, proof of Theorem 4.6, Type 2 (and Theorem 4.33 (iv)).

**What is wrong.** Condition (ii) of Theorem 4.6 requires `s(δ(S)) + s*(δ(S)) ≥ 0` for every
`η`-near minimum cut `S` of `z` with `δ(S)_T` odd. The proof partitions these cuts into Types 1–5
(see "Theorem 4.6, the sum `s*` and the number of groups"). Type 2 handles "Near minimum cuts
`S ∈ ℋ` where `p(S)` is not a polygon cut" by invoking Theorem 4.33 (iv). However, the root cut
`S = V \ {u_0, v_0}` belongs to `ℋ` and is always a `0`-near minimum cut of `z` (since
`z(δ({u_0, v_0})) = 2`), so it always occurs in condition (ii). By Definition 4.31, the parent
`p(S)` is defined only for non-root cuts of `ℋ`, and the proof of Theorem 4.33 (iv) in Section 7
assumes `p(S)` exists and is a degree cut. Thus `S = V \ {u_0, v_0}` falls outside Types 1–5 as
written. Theorem 4.6 itself still holds.

**Fix.** Handle the root cut `S = V \ {u_0, v_0}` separately before Type 2, and restrict Type 2
and Theorem 4.33 (iv) to non-root cuts `S ∈ ℋ`. Because `x(δ(u_0)) = x(δ(v_0)) = 1` and
`e_0 = (u_0, v_0) ∉ E`, every spanning tree `T` in the support of `μ` satisfies `δ(u_0)_T = 1` and
`δ(v_0)_T = 1`, so `δ(V \ {u_0, v_0})_T = δ(u_0)_T + δ(v_0)_T = 2` with probability `1` (as used
in the proof of Theorem 3.1 in Section 4.2). Thus `δ(V \ {u_0, v_0})_T` is never odd, and
condition (ii) holds vacuously for the root cut. Theorem 4.6 and all later results are unchanged.

**Lean.** `MetricTSP.Theorem_4_33_Statement` in `MetricTSP/Polygons/Statements.lean`,
`MetricTSP.card_cut_compl_u0v0_eq_two` in `MetricTSP/Polygons/MainTechnical.lean`, and
`MetricTSP.theorem_4_6` in `MetricTSP/Polygons/BeforeTechnical.lean`.

## 17. Claim 5.2, conditioning on the counts

**Kind.** Proof gap.

**Where.** Section 5.1, proof of Claim 5.2 (inside the proof of Proposition 5.1).

**What is wrong.** In the induction step of Claim 5.2, the proof defines
`ℰ_{k+1} = {A_{k+2} = n_{k+2}, …, A_m = n_m, ℰ}` (where `ℰ` is `A_1 + ⋯ + A_m = n_1 + ⋯ + n_m`)
and invokes Lemma 5.3 and Lemma 5.4 on `μ | ℰ_{k+1}` without proving that `μ | ℰ_{k+1}` is
strongly Rayleigh. In general, conditioning a strongly Rayleigh distribution on a subset count
`|S ∩ F| = c` does not preserve the strongly Rayleigh property (as Section 2.4 itself warns). For
a minimal counterexample, take the `2`-homogeneous strongly Rayleigh distribution `μ` on
`{1, 2, 3, 4}` uniform on `{{1, 2}, {1, 4}, {2, 3}, {3, 4}}`, with generating polynomial
`g(x, y, z, w) = (1/4)(x + z)(y + w)`. Set `m = 3`, `F_1 = {3}`, `F_2 = {4}`, `F_3 = {1, 2}`,
`n_1 + n_2 = 1`, and `n_3 = 1`. Conditioning `μ` on `ℰ_2 = {A_3 = 1, A_1 + A_2 + A_3 = 2}` (that
is, `|S ∩ {1, 2}| = 1`) puts probability `1/2` on `{1, 4}` and `1/2` on `{2, 3}`, with generating
polynomial `h(x, y, z, w) = (1/2)(xw + yz)`. At `(1 + i, -1 + i, -1 + i, 1 + i)`, every coordinate
has imaginary part `1 > 0`, yet `xw = 2i` and `yz = -2i`, so `h = 0` (and
`P[1 ∈ S, 4 ∈ S] = 1/2 > 1/4 = P[1 ∈ S] P[4 ∈ S]`, violating even negative correlation). Thus
Lemmas 5.3 and 5.4 cannot be applied directly to `μ | ℰ_{k+1}`. In addition, the base case `k = m`
invokes Lemma 5.4 without verifying `P[ℰ] > 0`. Claim 5.2 and Proposition 5.1 still hold.

**Fix.** Track the projection of `μ | ℰ_k` onto the remaining coordinates rather than keeping all
coordinates. Assume `ε > 0` (when `ε = 0`, both Claim 5.2 and Proposition 5.1 are trivial). For
`2 ≤ k ≤ m`, let `U_k = F_1 ∪ ⋯ ∪ F_k`, `N_k = n_1 + ⋯ + n_k`, and
`ℰ_k = {A_{k+1} = n_{k+1}, …, A_m = n_m, ℰ}`. Prove by downward induction from `k = m` to `k = 2`
that `P_μ[ℰ_k] > 0`, that the projection `ν_k` of `μ | ℰ_k` onto `U_k` is strongly Rayleigh and
supported on sets of size `N_k`, and that Claim 5.2 holds at `k`.
- For `k = m`, projecting `μ` onto `U_m` preserves the strongly Rayleigh property (Section 2.4).
  Applying Lemma 5.3 for cardinality-bounded distributions (see "Lemma 5.3, the homogeneity
  hypothesis") with `S = [m]` gives `P_μ[ℰ] > 0`. Full-set truncation of this projection to size
  `N_m` preserves the strongly Rayleigh property and equals `ν_m`, and Lemma 5.4 proves the base
  case.
- For the step from `k + 1` to `k`, every event at stage `k` depends only on `U_k`, and under
  `ν_{k+1}` (supported on subsets of `U_{k+1}` of size `N_{k+1}`), the event `A_{k+1} = n_{k+1}`
  is equivalent to `|T ∩ U_k| = N_k`. Project `ν_{k+1}` onto `U_k` to obtain a strongly Rayleigh
  distribution `σ_k` supported on sets of size at most `N_{k+1}`. By the induction hypothesis on
  `S = [k] ⊂ [k + 1]` and the corrected Lemma 5.3, `P_{σ_k}[|T| = N_k] > 0`, giving
  `P_μ[ℰ_k] > 0`. Lemma 5.4 applied to `σ_k` proves Claim 5.2 at stage `k`, and full-set
  truncation of `σ_k` to size `N_k` yields `ν_k`, which is strongly Rayleigh and agrees with
  `μ | ℰ_k` on all events depending only on `U_k`.
Every step uses only projection and full-set truncation, both of which preserve the strongly
Rayleigh property. Claim 5.2, Proposition 5.1, and all later results are unchanged.

**Lean.** `MetricTSP.claim_5_2_ind` and `MetricTSP.claim_5_2` in `MetricTSP/Gurvits/Claim52.lean`,
and `MetricTSP.proposition_5_1` in `MetricTSP/Gurvits/Generalized.lean`.

## 18. Lemma 5.3, the homogeneity hypothesis

**Kind.** Statement mistake.

**Where.** Section 5.1, Lemma 5.3, and its applications in the proofs of Proposition 5.1,
Claim 5.2, and Corollary 5.5.

**What is wrong.** Lemma 5.3 is stated for a "`d`-homogeneous SR distribution"
`μ : 2^{[n]} → ℝ_{≥ 0}` and an integer `0 ≤ k ≤ d` satisfying `P[|S| ≥ k] ≥ ε` and
`P[|S| ≤ k] ≥ ε`. By the definition of homogeneity in Section 2.4, a distribution `μ` is
`d`-homogeneous when `g_μ(λ z) = λ^d g_μ(z)` for all `λ ∈ ℝ`. Setting `z = (1, …, 1)` gives
`∑_{i=0}^n P[|S| = i] λ^i = λ^d`, so `P[|S| = d] = 1` and `P[|S| = i] = 0` for all `i ≠ d`. Thus
the stated lemma is vacuous whenever `k < d` and `ε > 0` (since `P[|S| ≤ k] = 0 < ε`), and
trivial when `k = d` (since `P[|S| = d] = 1`). Meanwhile, all three applications of Lemma 5.3 in
Section 5.1—to `A_k` in Proposition 5.1, to `A + B` in Claim 5.2, and to `A - k_A` conditioned on
`A + B = n_A + n_B` in Corollary 5.5—apply it to projections of truncated strongly Rayleigh
distributions onto proper subsets, which are supported on sets of size at most `d` and are not
`d`-homogeneous. For a minimal example, take `μ` uniform on `{{0, 1}, {0, 2}}` (`2`-homogeneous
strongly Rayleigh on `{0, 1, 2}`). Its projection onto `{0, 1}` puts probability `1/2` on `{0, 1}`
(size `2`) and `1/2` on `{0}` (size `1`), so it is not homogeneous. Because Corollary 5.5 is used
across Sections 5.2–5.4, Section 7.2, and Appendix A, the `d`-homogeneous hypothesis blocks those
derivations.

**Fix.** Replace "`d`-homogeneous SR distribution" in Lemma 5.3 by "SR distribution supported on
sets of size at most `d`" (or, more generally, any nonnegative log-concave sequence `s_0, …, s_d`
with no internal zeros). The existing proof of Lemma 5.3 works verbatim under this weaker
hypothesis: for any strongly Rayleigh distribution supported on sets of size at most `d`, the rank
sequence `s_i = P[|S| = i]` (`0 ≤ i ≤ d`) is the coefficient sequence of the real-rooted polynomial
`g_μ(t, …, t)` of degree at most `d`, so it is nonnegative, log-concave, and unimodal with no
internal zeros (Section 2.4). With this change, all applications in Section 5.1 and all later
results hold unchanged.

**Lean.** `MetricTSP.lemma_5_3_of_seq`, `MetricTSP.lemma_5_3_of_card_le`,
`MetricTSP.isHomogeneous_support_card_eq`, and `MetricTSP.lemma_5_3` in
`MetricTSP/Gurvits/LogConcavity.lean`, used in `MetricTSP.corollary_5_5`
(`MetricTSP/Gurvits/CondCount.lean`), `MetricTSP.claim_5_2_ind` (`MetricTSP/Gurvits/Claim52.lean`),
and `MetricTSP.proposition_5_1` (`MetricTSP/Gurvits/Generalized.lean`).

## 19. Corollary 5.5, the hypothesis `P[A + B = n_A + n_B] > 0`

**Kind.** Statement mistake.

**Where.** Section 5.1, Corollary 5.5.

**What is wrong.** Corollary 5.5 lower-bounds `P[A = n_A | A + B = n_A + n_B]` without assuming
`P[A + B = n_A + n_B] > 0` (which Lemma 5.4 directly above it states). It also omits `k_A ≤ n_A`,
`k_B ≤ n_B`, and `ε_1, ε_2 ≥ 0`. Without `P[A + B = n_A + n_B] > 0`, the conditional probability
is undefined (`0/0`). For a minimal counterexample, take the `1`-homogeneous strongly Rayleigh
distribution `μ` on `{0, 1}` with `μ({0}) = μ({1}) = 1/2` (generating polynomial `(z_0 + z_1)/2`),
`F_A = {0}`, `F_B = {1}`, `k_A = k_B = 0`, `n_A = n_B = 1`, `ε_1 = 1/2`, and `ε_2 = 1`. Every
stated hypothesis holds (`P[A ≥ 1] = P[B ≥ 1] = 1/2 = ε_1` and `P[A ≤ 1] = P[B ≤ 1] = 1 = ε_2`),
yet `A + B = 1` with probability `1`, so `P[A + B = 2] = 0`. Every use in the paper (Lemma 5.7,
Lemma 5.16, Lemma 5.17, Lemma 5.21, Lemma 5.22, Lemma 5.24, and Lemma 7.11) first proves
`P[A + B = n_A + n_B] > 0` and satisfies `k_A ≤ n_A`, `k_B ≤ n_B`, and `ε_1, ε_2 ≥ 0`.

**Fix.** Add `P[A + B = n_A + n_B] > 0`, `k_A ≤ n_A`, `k_B ≤ n_B`, and `ε_1, ε_2 ≥ 0` to the
hypotheses of Corollary 5.5 (and correct the misprint `q_μ / (x^{k_A} x^{k_B})` to
`q_μ / (x^{k_A} y^{k_B})` in the paragraph following the corollary). All later results are
unchanged.

**Lean.** `MetricTSP.corollary_5_5` in `MetricTSP/Gurvits/CondCount.lean`.

## 20. Proposition 5.6, the lower bound on cuts

**Kind.** Proof gap.

**Where.** Section 5.2, proof of Proposition 5.6, the min-cut lower bound for cuts with
`x(S_A) = x(S_B) + γ` and `γ > ζ / 2.1`.

**What is wrong.** For an `s, t`-cut `(S, S̄)` with `x(S_A) = x(S_B) + γ` and `γ > ζ / 2.1`, the
proof uses `x(S_A) + x(S̄_B) ≥ 1 + γ - ε` and invokes Lemma 5.7 with `A' = S_A`, `B' = S̄_B`, and
`α = γ - ε` to obtain `P[(S_A)_T = (S̄_B)_T = A_T = B_T = 1] ≥ 0.11 (γ - ε)³`. However, Lemma 5.7
requires `α < 0.001`, whereas `γ = x(S_A) - x(S_B)` can reach `x(A) ≤ 1 + ε` (for example,
`S = {s} ∪ A` gives `S_A = A`, `S_B = ∅`, and `γ = x(A)`), so `α = γ - ε` can reach `1`. Inside
Lemma 5.7, both Case 1 (`1 - e^{-(α - ε)} ≥ 0.98 α`) and Case 2 (`α e^{-α} ≥ 0.99 α`) fail for
large `α`: at `α = 0.1` and `ε = 0`, `1 - e^{-0.1} ≈ 0.0952 < 0.098` and
`0.1 e^{-0.1} ≈ 0.0905 < 0.099`. Simply capping `α` at `0.001` does not meet the required bound
`0.11 (0.473 ζ)² (γ - ζ / 2.1)`. At `γ = 1` and `ε = 0`, `0.11 · 0.001³ = 1.1 · 10^{-10}`, which
is `894` times too small at `ζ = 0.002` (needing `9.83 · 10^{-8}`) and `14` times too small even
at `ζ = ε_M = 1/4000` (needing `1.54 · 10^{-9}`). Proposition 5.6 itself still holds.

**Fix.** First observe that `α = γ - ε = x(S_A) - x(S_B) - ε ≤ x(A) - ε ≤ 1` always holds (and
allow `A' ⊆ A` rather than strict `A' ⊂ A` in Lemma 5.7). Keep the paper's bound `0.11 α³` for
`100 ε < α < 0.005`: the exact same proof of Lemma 5.7 remains valid up to `0.005`. For
`0.005 ≤ α ≤ 1` (with `100 ε < α` and `ε ≤ 0.001`), prove the companion bound
`P[A'_T = B'_T = A_T = B_T = 1] ≥ 0.02 α³` by the same two-case argument on
`ν = (μ | (A \ A')_T = (B \ B')_T = 0)` (which has probability at least `α - 2 ε ≥ 0.98 α`). Under
`ν`, we have `α - ε ∈ [0.99 α, 1]`, so Lemma 2.22 gives
`P_ν[A'_T ≥ 1], P_ν[B'_T ≥ 1] ≥ 1 - e^{-(α - ε)} ≥ (α - ε) / (1 + α - ε) ≥ (0.99 / 2) α > 0.49 α`.
- In Case 1 (`E_ν[A'_T + B'_T] > 1.5`), Lemma 2.21 gives `P_ν[A'_T + B'_T = 2] ≥ 0.25`, Markov's
  inequality gives `P_ν[A'_T ≤ 1], P_ν[B'_T ≤ 1] ≥ α/2 - 1.5 ε ≥ 0.485 α`, and the linear bound
  `ε'/2` of Corollary 5.5 gives `P_ν[A'_T = 1 | A'_T + B'_T = 2] ≥ (0.49 α)(0.485 α)/2 ≥ 0.11 α²`,
  yielding `(0.98 α)(0.25)(0.11 α²) > 0.026 α³ ≥ 0.02 α³`.
- In Case 2 (`E_ν[A'_T + B'_T] ≤ 1.5`, so `α ≤ 0.5`), Lemma 2.21 gives
  `P_ν[A'_T + B'_T = 2] ≥ min(e^{-1} / 2, α e^{-α}) ≥ 0.36 α` (using `e^{-1} / 2 > 0.18 ≥ 0.36 α`
  and `e^{-α} ≥ 1 - α ≥ 0.5 > 0.36`), Markov's inequality gives
  `P_ν[A'_T ≤ 1], P_ν[B'_T ≤ 1] ≥ 0.25`, and Corollary 5.5 (`ε'/2`) gives
  `P_ν[A'_T = 1 | A'_T + B'_T = 2] ≥ (0.49 α)(0.25)/2 > 0.06 α`, yielding
  `(0.98 α)(0.36 α)(0.06 α) > 0.021 α³ ≥ 0.02 α³`.
When `α < 0.005`, the paper's cut inequality holds unchanged with
`β = 0.11 (0.473 ζ)² / P[A_T = B_T = 1]`. When `0.005 ≤ α ≤ 1` and `ζ < 0.002`, we have
`0.02 α² ≥ 0.02 · 0.005² = 5 · 10^{-7} > 9.85 · 10^{-8} > 0.11 (0.473 ζ)²` and
`α = γ - ε > γ - ζ / 2.1 > 0`, so `0.02 (γ - ε)³ ≥ β P[A_T = B_T = 1] (γ - ζ / 2.1)` holds across
the entire range `γ - ε ≤ 1`. Proposition 5.6 and all later results are unchanged.

**Lean.** `MetricTSP.lemma_5_7_ext` and `MetricTSP.lemma_5_7_large` in
`MetricTSP/MaxFlow/Lemma57.lean`, and `MetricTSP.proposition_5_6` in
`MetricTSP/MaxFlow/Proposition56.lean`.

## 21. Proposition 5.6, the bound on the marginals

**Kind.** Proof gap.

**Where.** Section 5.2, proof of Proposition 5.6, verification of parts (ii) and (iii).

**What is wrong.** Setting `z = ∑_{e ∈ A, f ∈ B} z_{e,f}` and `z_e = ∑_{f ∈ B} z_{e,f}`, the proof
writes: "Note that both `x` and `z_e/z` define a probability distribution on edges in `A`; so the
RHS is just the total variation distance between these two distributions. We can write
`∑_{e ∈ A} |x_e - P[e ∈ T | ℰ]| = 2 ∑_{e ∈ A : z_e/z > x_e} (z_e/z - x_e)`." This identity is
false because Proposition 5.6 assumes only `∑_{e ∈ A} x_e = E[A_T] ∈ [1 - ε, 1 + ε]`, not
`∑_{e ∈ A} x_e = 1` (the next line itself uses `∑_{e ∈ A} x_e ≤ 1 + ε`). For a minimal
counterexample, take `A = {e_1, e_2}` with `x_{e_1} = x_{e_2} = (1 + ε)/2` (so
`∑_{e ∈ A} x_e = 1 + ε`) and `z_{e_1}/z = z_{e_2}/z = 1/2`. Then `z_e/z < x_e` for every `e ∈ A`,
so the paper's right-hand side is `0`, while the left-hand side is
`|x_{e_1} - 1/2| + |x_{e_2} - 1/2| = ε > 0`. Proposition 5.6 itself still holds.

**Fix.** Use the exact pointwise identity `|x_e - q_e| = 2 max(q_e - x_e, 0) - (q_e - x_e)` with
`q_e = z_e / z`. Because `∑_{e ∈ A} q_e = 1`, summing over `e ∈ A` gives
`∑_{e ∈ A} |x_e - z_e/z| = 2 ∑_{e ∈ A : z_e/z > x_e} (z_e/z - x_e) + (∑_{e ∈ A} x_e - 1)`.
Combining the paper's bound on the first term with `∑_{e ∈ A} x_e - 1 ≤ ε` yields
`∑_{e ∈ A} |x_e - P[e ∈ T | ℰ]| ≤ 2 (1 + ε) (ζ / 2.1 + ε) / (1 - ζ / 2.1 - ε) + ε`.
For `0 ≤ 330 ε < ζ < 0.002`, this upper bound is at most `0.9624 ζ ≤ ζ`. The same argument proves
part (iii) for `B`. Proposition 5.6 and all later results are unchanged.

**Lean.** `MetricTSP.proposition_5_6` in `MetricTSP/MaxFlow/Proposition56.lean` (via its private
helper `l1_bound_of_upper` in the same file).

## 22. Corollary 5.9 (ii), the sets `F` and the error

**Kind.** Statement mistake.

**Where.** Section 5.2, Corollary 5.9 (ii) and its proof.

**What is wrong.** Corollary 5.9 (ii) states that for a polygon cut `S ∈ ℋ` with polygon partition
`(A, B, C)` and for any `F ⊆ δ(S)`, "conditioned on `ℰ_S` marginals of edges in `F` are preserved
up to `ε_M + ε_η` in total variation distance" (meaning the `ℓ_1` sum
`∑_{e ∈ F} |x_e - P[e | ℰ_S]|`, as in Proposition 5.6). This is false for two independent reasons:
- Proposition 5.6 bounds the `ℓ_1` error by `ε_M` on `A` and by `ε_M` on `B` separately. When `F`
  meets both `A` and `B`, the error from `ℰ_{A,B}` can reach `2 ε_M > ε_M + ε_η` (whereas
  Corollary 5.9 (iii) assumes `F ∩ A = ∅` or `F ∩ B = ∅`). For a minimal example, take `ε_η = 0`,
  `C = ∅`, `S` a tree with probability `1`, `A = {e_1, e_2}`, `B = {f_1, f_2}`, and independent
  uniform choices with `x_{e_i} = x_{f_j} = 1/2`. The event `ℰ_{A,B}` accepting `(e_1, f_1)` with
  weight `(1/4)(1/2 + ε_M/2)` and `(e_2, f_2)` with weight `(1/4)(1/2 - ε_M/2)` satisfies
  Proposition 5.6 (`P[ℰ_{A,B}] = 1/4 ≥ 0.0246 ε_M²`, `ℓ_1` error `ε_M` on `A` and `ε_M` on `B`),
  yet on `F = A ∪ B` the `ℓ_1` error is `2 ε_M = 1/2000 > 1/4000 = ε_M + ε_η`.
- The proof bounds the signed difference `E_ν[(F ∩ δ(S))_T] - x(F ∩ δ(S))` instead of the `ℓ_1`
  sum `∑_{e ∈ F} |x_e - P_ν[e]|`, and ignores the drop on `F ∩ C`. Passing from `μ` to
  `ν = (μ | S is a tree, C_T = 0)` can lower marginals on `A ∪ B` by up to `ε_η / 2` (Lemma 2.23)
  and raise them by up to `ε_η` (Fact 2.12), giving an `ℓ_1` shift up to `(3/2) ε_η` on
  `F ∩ (A ∪ B)`, while edges in `F ∩ C` drop to `0`, adding `x(F ∩ C) ≤ ε_η`. This breaks
  `ε_M + ε_η` even when `F ∩ B = ∅`. Take the `6`-vertex Held–Karp graph on `{0, 1, 2, 3, 4, 5}`
  with `u_0 = 0`, `v_0 = 5`, `S = {1, 2, 3}`, `A = {(1, 0), (1, 4)}`, `B = {(3, 5), (3, 4)}`,
  `C = {(2, 0), (2, 5)}`, and weights `x_{(1, 0)} = x_{(3, 5)} = 1/2 - ε_η/2`,
  `x_{(1, 4)} = x_{(3, 4)} = x_{(0, 4)} = x_{(4, 5)} = 1/2`, `x_{(2, 0)} = x_{(2, 5)} = ε_η/2`,
  `x_{(1, 2)} = x_{(2, 3)} = 1 - ε_η/2`, and `x_{(1, 3)} = ε_η` (`0 < ε_η ≤ 10^{-10}`). Since
  `x(δ(S)) = 2`, `S` is a tree with probability `1`. In `G/S`, vertices `0` and `5` each have
  degree `1` in every tree, so `μ` on `G/S` independently picks one edge at `0`, one at `5`, and
  one of `{(1, 4), (3, 4)}`. Conditioning on `C_T = 0` drops `C` to `0` (`ℓ_1` error `ε_η`) and
  raises `P[(1, 0)]` by `(1 - ε_η) ε_η / (2(2 - ε_η)) ≈ ε_η / 4`. Pairing this with an event
  `ℰ_{A,B}` meeting Proposition 5.6 that shifts `(1, 0)` up by `ε_M / 2` and `(1, 4)` down by
  `ε_M / 2` gives `ℓ_1` error about `ε_M + 1.25 ε_η > ε_M + ε_η` on `F = A ∪ C`, which is disjoint
  from `B`.

**Fix.** Add the hypothesis `F ∩ A = ∅` or `F ∩ B = ∅` to Corollary 5.9 (ii) (matching
Corollary 5.9 (iii)), and replace the error bound `ε_M + ε_η` by `ε_M + (3/2) ε_η + x(F ∩ C)`
(at most `ε_M + (5/2) ε_η` in general, and at most `ε_M + (3/2) ε_η` when `F ∩ C = ∅`). Without
disjointness from `A` or `B`, the bound is `2 ε_M + (5/2) ε_η`. To prove the sharper bound, split
`F = (F ∩ (A ∪ B)) ∪ (F ∩ C)`. On `F ∩ C`, conditioning on `C_T = 0` sets `P[e | ℰ_S] = 0`,
contributing `x(F ∩ C)`. On `F ∩ (A ∪ B)`, let `μ_1 = (μ | S is a tree)` and `ν = (μ_1 | C_T = 0)`:
- By Lemma 2.23, `P_{μ_1}[e] ≤ x_e` for all `e ∈ δ(S)` and
  `∑_{e ∈ F ∩ (A ∪ B)} (x_e - P_{μ_1}[e]) ≤ ε_η / 2`.
- By Fact 2.12, `P_ν[e] ≥ P_{μ_1}[e]` for all `e ∈ A ∪ B` and
  `∑_{e ∈ F ∩ (A ∪ B)} (P_ν[e] - P_{μ_1}[e]) ≤ E_{μ_1}[C_T] ≤ x(C) ≤ ε_η`.
- By Proposition 5.6 on whichever of `A` or `B` intersects `F`,
  `∑_{e ∈ F ∩ (A ∪ B)} |P_ν[e] - P[e | ℰ_S]| ≤ ε_M`.
Summing these three bounds via the triangle inequality gives `ε_M + (3/2) ε_η + x(F ∩ C)` (and
`2 ε_M + (5/2) ε_η` if `F` meets both `A` and `B`). Corollary 5.9 (iii) still holds unchanged
because the signed error on `F ∩ δ(S)` lies in `[-(ε_M + (3/2) ε_η), ε_M + ε_η]` and the signed
error on `F ∩ E(S)` lies in `[0, ε_η / 2]`, summing to `x(F) ± (ε_M + 2 ε_η)`. The only
downstream caller of Corollary 5.9 (ii) is Lemma 7.10 (Section 7.2.2), where `F = Â` is disjoint
from `B̂` and `Ĉ` and the proof already uses `ε'_M = ε_M + 2 ε_η ≥ ε_M + (3/2) ε_η`. Thus
Lemma 7.10 and all later results are unchanged.

**Lean.** `MetricTSP.corollary_5_9`, `MetricTSP.corollary_5_9_ii`, and
`MetricTSP.corollary_5_9_ii_general` in `MetricTSP/MaxFlow/Corollary59.lean`.

## 23. Corollary 5.10, the bound `2(q - 1) ≥ 1.999`

**Kind.** Misprint.

**Where.** Section 5.2, proof of Corollary 5.10.

**What is wrong.** The proof writes `q ∈ 2 ± [0.001]` (rounding `ε_M + 3 ε_η` up to `0.001`) and
then bounds `(1/2)(1 + e^{-2(q - 1)}) ≤ (1/2)(1 + e^{-1.999}) ≤ 0.5678`. However, `q ≥ 1.999`
gives `2(q - 1) ≥ 1.998` rather than `1.999`, and `(1/2)(1 + e^{-1.998}) ≈ 0.567803 > 0.5678`.

**Fix.** Avoid rounding `ε_M + 2 ε_η` up to `0.001`: from `x(δ(u)) ≥ 2`, Corollary 5.9 (iii),
`ε_M = 1/4000`, and `660 ε_η < ε_M` (Definition 5.8), we have `q - 1 ≥ 1 - ε_M - 2 ε_η ≥ 0.99974`.
This gives `2(q - 1) ≥ 1.99948` and
`(1/2)(1 + e^{-2(q - 1)}) ≤ (1/2)(1 + e^{-1.99948}) ≤ 0.56771 ≤ 0.5678` (as in Corollary 5.11). No
argument changes.

**Lean.** `MetricTSP.half_one_add_exp_neg_le_56771` and `MetricTSP.corollary_5_10` in
`MetricTSP/MaxFlow/Corollaries510_511.lean`.

## 24. Lemma 5.16, large `k` and the use of Lemma 2.22

**Kind.** Proof gap.

**Where.** Section 5.3, proof of Lemma 5.16, Case 1 and Case 2.

**What is wrong.** Two steps in the proof fail as written:
- In Case 2 (`P_ν[X + Y = 2] < 48 ε_{1/2}`), the proof uses `1.2 ≥ E_ν[X + Y] ≥ 1 + (2k - 1) ε_{1/2}`
  and Lemma 2.21 to write `P_ν[X + Y = 2] ≥ (2k - 1) ε_{1/2} e^{-(2k - 1) ε_{1/2}} ≥ (2k - 2) ε_{1/2}`.
  From `1 + (2k - 1) ε_{1/2} ≤ 1.2` alone (which allows `k` up to `500` at `ε_{1/2} = 0.0002`),
  the second inequality fails for every integer `k ≥ 36`: at `k = 36` and `ε_{1/2} = 0.0002`,
  `(2k - 1) e^{-(2k - 1) ε_{1/2}} = 71 e^{-0.0142} ≈ 69.9989 < 70 = 2k - 2`. (Case 2's hypothesis
  `P_ν[X + Y = 2] < 48 ε_{1/2}` actually forces `k < 25`, where the inequality holds, because at
  `k ≥ 25` Lemma 2.21 already gives `P_ν[X + Y = 2] ≥ 49 ε_{1/2} e^{-49 · 0.0002} ≈ 48.52 ε_{1/2} > 48 ε_{1/2}`,
  but the proof omits this step.)
- In Case 1, the proof invokes Lemma 2.22 to claim `P_ν[X ≥ 1], P_ν[Y ≥ 1] ≥ 1 - e^{-0.5}`.
  Lemma 2.22 applies only to `k = ⌈p⌉`, whereas Equation (23) allows `E_ν[X] ∈ (1, 1 + ε_η]` and
  `E_ν[Y] ∈ (1, 1.5]`, where `⌈p⌉ = 2 ≠ 1`.
Lemma 5.16 itself still holds.

**Fix.** For the first issue, because `k ≥ 9` and `ε_{1/2} ≥ 0` imply
`x(δ↑(u)) ≥ 1/2 + k ε_{1/2} ≥ 1/2 + 9 ε_{1/2}`, replace `k` by `9` at the start of the proof and
run the same argument with `k = 9` (giving `17 e^{-17 · 0.0002} ≈ 16.942 ≥ 16` and
`0.395 · 16 = 6.32 ≥ 6`). Equivalently, in Case 2, deduce `k < 25` from
`P_ν[X + Y = 2] < 48 ε_{1/2}`, which gives `e^{-(2k - 1) ε_{1/2}} > e^{-0.0098} > 48/49 ≥ (2k - 2)/(2k - 1)`.
For the second issue, justify `P[BS(p) ≥ 1] ≥ 1 - e^{-0.5}` directly for any Bernoulli sum
`BS(p) = ∑ B_i` with mean `p ≥ 0.5`: using `1 - t ≤ e^{-t}`, we have
`P[BS(p) ≥ 1] = 1 - ∏ (1 - p_i) ≥ 1 - e^{-p} ≥ 1 - e^{-0.5}`. Lemma 5.16, Theorem 5.14, and all
later results are unchanged.

**Lean.** `MetricTSP.lemma_5_16` in `MetricTSP/GoodEdges/Lemma516.lean` (which sets `k = 9` at the
start), `MetricTSP.lemma_5_16_case1` in `MetricTSP/GoodEdges/Lemma516Cases.lean`, and
`MetricTSP.bernoulliSum_prob_ge_one` and `MetricTSP.bernoulliSum_prob_ge_of_ge` in
`MetricTSP/GoodEdges/BernoulliHelpers.lean`.

## 25. Equation (25), the upper bound on `x(A)` and `x(B)`

**Kind.** Statement mistake.

**Where.** Section 5.4, Equation (25), immediately after Definition 5.18 (`A, B, C`-degree partitioning).

**What is wrong.** For a cut `u ∈ ℋ` with degree partitioning `(A, B, C)` of `δ(u)`, Equation (25) claims that `x(A), x(B) ∈ [1 - ε_{1/1}, 1 + ε_η]` and `x(C) ≤ 2 ε_{1/1} + ε_η`. The upper bound `x(B) ≤ 1 + ε_η` fails in Case 3 of Definition 5.18, where `u` has a unique minimal proper descendant `a ⊂neq u` in `ℋ` with `x(δ(a) ∩ δ(u)) ≥ 1 - ε_{1/1}`. In Case 3, the sets `A = δ(a) ∩ δ(u)`, `C = (δ(a') ∩ δ(u)) \ δ(a)` (for the unique child `a'` of `u` containing `a`), and `B = (δ(u) \ A) \ C` are forced. When `a = a'`, we have `C = ∅` and `x(B) = x(δ(u)) - x(A)`. If `x(A) = 1 - ε_{1/1}`, then `x(B) = x(δ(u)) - 1 + ε_{1/1}`, which equals `1 + ε_{1/1}` when `x(δ(u)) = 2` and reaches `1 + ε_{1/1} + ε_η` when `x(δ(u)) = 2 + ε_η`. Under the paper's constants (`ε_{1/1} = 1/60000`, `ε_η ≤ 10^{-10}`), this exceeds `1 + ε_η`. (Case 2 as written also allows `x(A)` or `x(B)` up to `1 + ε_{1/1} + ε_η`.)

For a minimal Held–Karp LP counterexample, take `5` vertices `V = {u_0, v_0, a, b_1, b_2}` with `x^0(u_0, v_0) = 1`, `x(u_0, a) = x(v_0, a) = (1 - ε_{1/1}) / 2`, `x(u_0, b_i) = x(v_0, b_i) = (1 + ε_{1/1}) / 4` for `i ∈ {1, 2}`, `x(a, b_1) = x(a, b_2) = (1 + ε_{1/1}) / 2`, and `x(b_1, b_2) = 1 - ε_{1/1}`. Every vertex has degree `2` in `x^0`, and every nonempty proper cut has weight at least `2`. Inside `u = {a, b_1, b_2}`, we have `x(δ(u)) = 2`, while `x(δ({a, b_i})) = 3 - ε_{1/1} > 2 + ε_η` and `x(δ({b_1, b_2})) = 2 + 2 ε_{1/1} > 2 + ε_η`, so the hierarchy has `u` with singleton children `{a}, {b_1}, {b_2}`. The unique minimal heavy proper descendant is `{a}` (with `x(δ({a}) ∩ δ(u)) = 1 - ε_{1/1}`, whereas `{b_1}` and `{b_2}` each have `(1 + ε_{1/1}) / 2`), so `C = ∅` and `x(B) = 1 + ε_{1/1} = 60001/60000 > 1 + 10^{-10} ≥ 1 + ε_η`.

**Fix.** Replace Equation (25) with `x(A), x(B) ∈ [1 - ε_{1/1}, 1 + ε_{1/1} + ε_η]`, together with `x(A) + x(C) ≤ 1 + ε_{1/1} + ε_η`, `x(B) + x(C) ≤ 1 + ε_{1/1} + ε_η`, and `x(C) ≤ 2 ε_{1/1} + ε_η`. In all three cases of Definition 5.18, `(A, B, C)` partitions `δ(u)` with `x(A), x(B) ≥ 1 - ε_{1/1}` (in Case 3 using Lemma 2.7, `x(δ(a') ∩ δ(u)) ≤ 1 + ε_η`, and `ε_η ≤ ε_{1/1}`) and `x(δ(u)) ≤ 2 + ε_η`. Subtracting `x(B) ≥ 1 - ε_{1/1}` from `x(δ(u)) ≤ 2 + ε_η` gives `x(A) + x(C) ≤ 1 + ε_{1/1} + ε_η` (and hence `x(A) ≤ 1 + ε_{1/1} + ε_η`), and symmetrically for `B`. Subtracting both lower bounds gives `x(C) ≤ 2 ε_{1/1} + ε_η`.

Every downstream result in Section 5.4 and Appendix A still holds with this bound. In Lemma 5.22, using `x(B) + x(C) ≤ 1 + ε_{1/1} + ε_η` gives `E_ν[B_T + V_T] ≤ 3 - 1.747 ε_{1/2}`, which suffices (see "Lemma 5.22, the bound from Markov's inequality"). In Lemma 5.23, `x(A_{-e-f})` grows by at most `ε_{1/1}`, which does not affect the lemma (see "Lemma 5.23, the use of Lemma 2.21").

**Lean.** `MetricTSP.IsDegreePartition.toBalanced`, `MetricTSP.IsDegreePartition.toBalanced_max`, `MetricTSP.IsBalancedCutPartition.weight_A_le`, `MetricTSP.IsBalancedCutPartition.weight_B_le`, `MetricTSP.IsBalancedCutPartition.weight_A_add_C_le`, `MetricTSP.IsBalancedCutPartition.weight_B_add_C_le`, and `MetricTSP.IsBalancedCutPartition.weight_C_le` in `MetricTSP/TwoOneOne/Defs.lean`.

## 26. Lemma 5.23, the bound on `ε_{1/2}`

**Kind.** Statement mistake.

**Where.** Section 5.4, statement of Lemma 5.23 (and its proof in Appendix A).

**What is wrong.** Unlike Lemmas 5.21, 5.22, 5.24, A.1, and 5.27, the statement of Lemma 5.23 omits an upper bound on `ε_{1/2}`. Its proof in Appendix A assumes `ε_{1/2} ≤ 0.001` and invokes Lemma 2.27 under the conditioned measure `ν = (μ | u, v, w trees)`, which requires `|P_ν[e] - 1/2| < 1/1000` and `|P_ν[f] - 1/2| < 1/1000`. By Lemma 2.23, conditioning on `u, v, w` being trees can lower the marginals of `e` and `f` by up to `3 ε_η / 2`. At `ε_{1/2} = 0.001` and `ε_η = ε_{1/2}²`, we get `ε_{1/2} + 3 ε_η / 2 = 0.0010015 > 1/1000`, which violates Lemma 2.27's strict hypothesis `ε < 1/1000`. Every use of Lemma 5.23 in the paper (Lemma 5.25, Theorem 5.28, and Claim 7.4 in Section 7.1) has `ε_{1/2} ≤ 0.0002`, where `ε_{1/2} + 3 ε_η / 2 ≤ 0.00020006 < 1/1000`.

**Fix.** Add the hypothesis `ε_{1/2} ≤ 1/2000` to Lemma 5.23 (any bound below `0.000998` suffices, and `1/2000` matches Lemma 5.17). Under `ε_{1/2} ≤ 1/2000` and `ε_η ≤ ε_{1/2}²`, we have `ε_{1/2} + 3 ε_η / 2 ≤ 0.000500375 < 1/1000`, so Lemma 2.27 applies directly. Lemma 5.25 inherits `ε_{1/2} ≤ 1/2000`, while Theorem 5.28 and Section 7 already assume `ε_{1/2} ≤ 0.0002` and do not change.

**Lean.** `MetricTSP.lemma_5_23` and `MetricTSP.lemma_5_23_of_balanced` in `MetricTSP/TwoOneOne/Lemma523.lean`, and `MetricTSP.lemma_5_25` in `MetricTSP/TwoOneOne/Lemma525.lean`.

## 27. Lemma 5.27, the hypotheses on `p` and on `u`, `v`, `w`

**Kind.** Statement mistake.

**Where.** Section 5.4, statement of Lemma 5.27 (and its proof in Appendix A).

**What is wrong.** Lemma 5.27 assumes that `e = (u, v)` and `f = (v, w)` are "two good top half edge bundles" that are "not 2-1-1 good with respect to `v`", without stating an upper bound on the 2-1-1 goodness threshold `p` (Definition 5.19). In Appendix A, the first line of the proof applies the contrapositive of Lemma A.1 to deduce `P[U_T + (A_{-e})_T ≤ 1] < 5 ε_{1/2}`, which requires `p ≤ 0.005 ε_{1/2}²`. Without `p ≤ 0.005 ε_{1/2}²`, Lemma 5.27 fails: for `p > 1/4`, there is a `7`-vertex Held–Karp instance with a `5`-child degree cut `S` and good top half edge bundles `e = (u, v)`, `f = (v, w)` satisfying `x_{e(B)} = x_{f(A)} = 0`, where `P[e 2-1-1 happy] ≈ 0.0015 < p` and `P[f 2-1-1 happy] ≈ 0.249 < p`, yet `P[e, f 2-2-2 happy] ≈ 0.0019 < 0.01`. The statement also leaves implicit that `u, v, w` are pairwise distinct children of a common degree cut `S` (implied in prose by Definition 4.36 and `x_{e(B)}, x_{f(A)} ≤ ε_{1/2}`, and required by the proof). Every use of Lemma 5.27 in the paper (Theorem 5.28 after fixing its misprint and Section 7) has `p ≤ 0.005 ε_{1/2}²` and pairwise distinct children of a degree cut `S`.

**Fix.** Add `p ≤ 0.005 ε_{1/2}²` to Lemma 5.27 and state explicitly that `u, v, w` are pairwise distinct children of a degree cut `S ∈ ℋ`. Under `p ≤ 0.005 ε_{1/2}²`, not being 2-1-1 good implies `P[2-1-1 happy] < 0.005 ε_{1/2}²`, so the contrapositive of Lemma A.1 applies. Theorem 5.28 (see "Theorem 5.28, the hypotheses on `p` and on `S`") and Section 7 already satisfy both hypotheses and do not change.

**Lean.** `MetricTSP.lemma_5_27` in `MetricTSP/TwoOneOne/Lemma527.lean`.

## 28. Theorem 5.28, the hypotheses on `p` and on `S`

**Kind.** Statement mistake.

**Where.** Section 5.4, statement of Theorem 5.28.

**What is wrong.** Two hypotheses are wrong or missing in Theorem 5.28. First, the theorem prints `p ≥ 0.005 ε_{1/2}²` instead of `p ≤ 0.005 ε_{1/2}²`. Because 2-1-1 and 2-2-2 goodness ask for probabilities at least `p` (Definitions 5.19 and 5.26), the reversed inequality makes the statement false for large `p`. For a minimal counterexample, take `5` vertices `V = {u_0, v_0, v_1, v_2, v_3}` with `x^0(u_0, v_0) = 1`, `x(u_0, v_i) = x(v_0, v_i) = 1/3`, and `x(v_i, v_j) = 2/3` for `1 ≤ i < j ≤ 3`. The root `S = {v_1, v_2, v_3}` is a `3`-child degree cut, and the unique maximum-entropy distribution is uniform on the `27` spanning trees with `deg_T(u_0) = deg_T(v_0) = 1`. For `v = {v_1}` with degree partition `A = {(u_0, v_1), (v_1, v_2)}`, `B = {(v_0, v_1), (v_1, v_3)}`, `C = ∅`, both top bundles in `δ→(v)` have weight `2/3 > 1/2 + ε_{1/2}`, so (i) and (iii) fail, and direct counting gives `P[(v_1, v_2) 2-1-1 happy with respect to v_1] = P[(v_1, v_3) 2-1-1 happy with respect to v_1] = 4/27`. For any `p > 4/27` (for example `p = 1/2`), `p ≥ 0.005 ε_{1/2}²` holds yet all three conclusions fail.

Second, the statement says "Let `v, S ∈ ℋ` where `p(v) = S`" without requiring `S` to be a degree cut. On the `4`-cycle `V = {u_0, v_0, a, b}` with `x^0 = 1` on all four cycle edges, the root `S = {a, b}` is a `2`-child triangle polygon cut and `v = {a}` has `δ→(v) = {(a, b)}`, which is a bottom edge rather than a top edge bundle. Bottom edges are always good (Definition 5.13), so (i) fails, and (ii) and (iii) apply only to top edge bundles, so all three cases fail. Every use of Theorem 5.28 in Section 7 (the top-edge reduction setup and Lemma 7.8) has `S` a degree cut and `p = 0.005 ε_{1/2}²`.

**Fix.** Change `p ≥ 0.005 ε_{1/2}²` to `p ≤ 0.005 ε_{1/2}²` and replace "Let `v, S ∈ ℋ` where `p(v) = S`" with "Let `S ∈ ℋ` be a degree cut and `v ∈ 𝒜(S)`". Then `δ→(v)` decomposes into top edge bundles and Lemmas 5.21–5.24 and 5.27 give probabilities at least `0.005 ε_{1/2}² ≥ p`. No later result changes.

**Lean.** `MetricTSP.theorem_5_28` in `MetricTSP/TwoOneOne/Theorem528.lean`.

## 29. Lemma 6.2, polygon cuts

**Kind.** Statement mistake.

**Where.** Section 6, statement of Lemma 6.2 (Matching Lemma).

**What is wrong.** Lemma 6.2 begins "For any `S ∈ ℋ`" without restricting `S` to degree cuts. However, a hierarchy `ℋ` contains both degree cuts and polygon cuts (Definition 4.31), and Lemma 6.2 is false on `2`-child triangle polygon cuts.

For a minimal counterexample, take the `4`-cycle on `V = {0, 1, 2, 3}` with `u_0 = 0`, `v_0 = 3`, `e_0 = (0, 3)`, and `x^0_e = 1` on all four cycle edges `(0, 1), (1, 2), (2, 3), (0, 3)`. This is a feasible Held–Karp solution, and the hierarchy on `V \ {u_0, v_0}` is `ℋ = {{1}, {2}, {1, 2}}`, where `S = {1, 2}` has two children `u = {1}` and `v = {2}` and is classified by Section 4.5 as a triangle polygon cut. The unique edge inside `S` is `e = (1, 2)` with `x_e = 1`, and `x(δ↑(u)) = x(δ↑(v)) = 1`. Because `1 > 1 - ε_F = 9/10`, `1` is not `ε_F`-fractional, so `F_u = F_v = 1`. Because `|𝒜(S)| = 2 < 4`, we have `Z_u = Z_v = 1`. Equation (27) then forces `m_{e,u} = x(δ↑(u)) Z_u = 1` and `m_{e,v} = 1`, so `m_{e,u} F_u + m_{e,v} F_v = 2 > 1 + α = x_e (1 + α)` for `α = 2 ε_η` (and for any `α < 1`), violating Equation (26).

**Fix.** Restrict Lemma 6.2 to degree cuts: replace "For any `S ∈ ℋ`" by "For any degree cut `S ∈ ℋ`". By the hierarchy construction in Section 4.5 (see `README.md`, "Where the proof departs from the paper"), every cut of `ℋ` with exactly two children is a polygon cut, so every non-leaf degree cut has `|𝒜(S)| ≥ 3`, matching Case 1 of Claim 6.5. Singleton leaf degree cuts have `𝒜(S) = ∅` and satisfy Equations (26) and (27) vacuously with `m = 0`. Section 7 invokes Lemma 6.2 only on degree cuts, so no later result changes.

**Lean.** `MetricTSP.Lemma_6_2_Statement` in `MetricTSP/Matching/Defs.lean`, `MetricTSP.lemma_6_2` and `MetricTSP.lemma_6_2_of_theorem_5_14` in `MetricTSP/Matching/Lemma62.lean`, and `MetricTSP.Hierarchy.two_children_isPolygon` in `MetricTSP/Hierarchy/Defs.lean`.

## 30. Lemma 6.2, the hypotheses on the constants and on `m`

**Kind.** Statement mistake.

**Where.** Section 6, statement of Lemma 6.2 (Equations (26) and (27)).

**What is wrong.** Two sets of conditions are omitted from the statement of Lemma 6.2. First, the hypotheses state `ε_F ≤ 1/10`, `ε_B ≥ 21 ε_{1/2}`, `α ≥ 2 ε_η`, and `ε_{1/2} ≤ 0.0002`, omitting `0 ≤ ε_{1/2}` and `ε_η ≤ ε_{1/2}²`. Without `0 ≤ ε_{1/2}`, setting `ε_{1/2} = -1` and `ε_B = -21` gives `F_u = 1 - ε_B = 22` on a `3`-child degree cut with `x(δ↑(u)) = 2/3` (`ε_F`-fractional) and `x(E→(S)) = 2`, so summing Equation (27) weighted by `F_u` forces `∑_e (m_{e,u} F_u + m_{e,v} F_v) = 44 > 2 = ∑_e x_e`, violating Equation (26) at `α = 0`. Without `ε_η ≤ ε_{1/2}²`, Theorem 5.14 and the proof's final step do not apply (for example, Case 1 of Claim 6.5 fails at `ε_η = 3` and `α = 2 ε_η`, where `(1 + α)(2 - ε_η / 2) = 7/2 < 5 = 2 + ε_η`).

Second, Equations (26) and (27) do not state `m_{e,u} ≥ 0` or `m_{e,u} = 0` for bad bundles `e` (and Equation (27) sums over `e ∈ δ→(u)` without restricting to good bundles), even though Section 7 relies on both properties when defining `s_e` and bounding `E[I_{e,u}]` (for example, in Lemma 7.6 Case 1). Every use in Section 7 has `ε_{1/2} = 0.0002 > 0` and `ε_η ≤ 10^{-10} < ε_{1/2}²`, and the max-flow proof already constructs `m_{e,u} ≥ 0` supported on good top edge bundles.

**Fix.** Add `0 ≤ ε_{1/2}` and `ε_η ≤ ε_{1/2}²` to the hypotheses of Lemma 6.2, and state in the conclusion that `m_{e,u} ≥ 0` for all `e, u` and `m_{e,u} = 0` whenever `e` is not a good top edge bundle in `E→(S)` incident to `u`. No later result changes.

**Lean.** `MetricTSP.Lemma_6_2_Statement` in `MetricTSP/Matching/Defs.lean`, and `MetricTSP.lemma_6_2` and `MetricTSP.lemma_6_2_of_theorem_5_14` in `MetricTSP/Matching/Lemma62.lean`.

## 31. Lemma 6.2, the case `x(δ↑(u)) = ε_F`

**Kind.** Degenerate case.

**Where.** Section 6, statement of Lemma 6.2 (definition of `Z_u` alongside Definition 6.1) and the upper bound on `c(u, t)` in its proof.

**What is wrong.** Definition 6.1 defines `z` to be `ε_F`-fractional when `ε_F ≤ z ≤ 1 - ε_F`, so at the achievable boundary `x(δ↑(u)) = ε_F = 1/10` we have `F_u = 1 - ε_B < 1`. Meanwhile, Lemma 6.2 defines `Z_u = 1 + 1_{|𝒜(S)| ≥ 4, x(δ↑(u)) ≤ ε_F}` with a non-strict inequality. When `|𝒜(S)| ≥ 4` and `x(δ↑(u)) = ε_F`, both indicators trigger (`F_u = 1 - ε_B` and `Z_u = 2`). In addition, the proof's case split for `c(u, t)` checks `x(δ↑(u)) < ε_F` and `x(δ↑(u)) > ε_F`, leaving `x(δ↑(u)) = ε_F` out of the bad-atom branch. This overlap also breaks Section 7 at `x(δ↑(u)) = ε_F` (see "Lemmas 7.2, 7.3 and 7.6, the case `x(δ↑(u)) = ε_F`").

**Fix.** Keep Definition 6.1 closed (`ε_F ≤ z ≤ 1 - ε_F`) and change `Z_u` in Lemma 6.2 to strict `x(δ↑(u)) < ε_F`: `Z_u = 1 + 1_{|𝒜(S)| ≥ 4, x(δ↑(u)) < ε_F}`. In the proof's upper bound on `c(u, t)`, change the second branch from `x(δ↑(u)) > ε_F` to `x(δ↑(u)) ≥ ε_F`. Now `x(δ↑(u)) < ε_F` implies `F_u = 1`, while `x(δ↑(u)) = ε_F` has `Z_u = 1` and `F_u = 1 - ε_B`. Paired with the matching boundary split in Section 7 (see "Lemmas 7.2, 7.3 and 7.6, the case `x(δ↑(u)) = ε_F`"), every proof in Sections 6 and 7 works without overlap.

**Lean.** `MetricTSP.IsFractional` and `MetricTSP.matchingZ` in `MetricTSP/Matching/Defs.lean`, and `MetricTSP.lemma_6_2` in `MetricTSP/Matching/Lemma62.lean`.

## 32. Lemma 6.2, large `ε_B`

**Kind.** Proof gap.

**Where.** Section 6, proof of Lemma 6.2 (capacities `c(u, t)`, the definition `m_{e,u} = f_{e,u} / F_u`, and the upper bound on `c(δ↑(W), t)`).

**What is wrong.** Lemma 6.2 assumes only `ε_B ≥ 21 ε_{1/2}` with no upper bound on `ε_B`, yet the proof builds the flow network directly with `F_u = 1 - ε_B · 1_{x(δ↑(u)) is ε_F-fractional}`. For large `ε_B`, this fails: capacities `c(u, t) = x(δ↑(u)) F_u Z_u` become negative for `ε_B > 1`, `m_{e,u} = f_{e,u} / F_u` divides by `0` at `ε_B = 1`, and for `ε_B > 1509/2509 ≈ 0.6014` (at `ε_{1/2} = 0.0002`), the bound `c(u, t) ≤ 1/5 ≤ (1/2 + 9 ε_{1/2})(1 - ε_B)` fails for a bad-incident atom with `x(δ↑(u)) < ε_F` (for example, at `ε_B = 7/10` and `x(δ↑(u)) = 99/1000`, `c(u, t) = 0.198 > 0.15054 = (1/2 + 9 ε_{1/2})(1 - ε_B)`). Lemma 6.2 itself still holds for all `ε_B ≥ 21 ε_{1/2}`, and Section 7 only invokes it at `ε_B = 21 ε_{1/2} = 0.0042`.

**Fix.** Construct the flow network at the fixed parameter `ε_{B,0} = 21 ε_{1/2}` (where `ε_{B,0} ≤ 21/5000`, so `F_u^{(0)} > 0` and `(1/2 + 9 ε_{1/2})(1 - ε_{B,0}) ≈ 0.4997 > 1/5`). The max-flow argument yields `m_{e,u} ≥ 0` satisfying Equation (27) and `m_{e,u} F_u^{(0)} + m_{e,v} F_v^{(0)} ≤ x_e (1 + α)`. For any `ε_B ≥ ε_{B,0}`, we have `F_u ≤ F_u^{(0)}` for every atom `u`, so multiplying by `m_{e,u} ≥ 0` preserves Equation (26) while Equation (27) does not depend on `ε_B`. No later result changes.

**Lean.** `MetricTSP.lemma_6_2` in `MetricTSP/Matching/Lemma62.lean`, using `MetricTSP.matchingF_anti` in `MetricTSP/Matching/Defs.lean`.

## 33. Lemma 6.2, cuts with `A_X = ∅`

**Kind.** Degenerate case.

**Where.** Section 6, proof of Lemma 6.2, after Claim 6.5 (the max-flow min-cut argument).

**What is wrong.** After Claim 6.5 shows `c(s) ≥ c(t)`, the proof assumes the minimum `s`–`t` cut satisfies `A ≠ {s}`. Writing `A_X = A ∩ X` and `A_Y = A ∩ Y`, it lets `Q` be the endpoints in `𝒜(S)` of all edge bundles in `A_X`, sets `W = S \ Q` (writing `S` for `𝒜(S)`), and claims `W ≠ S` so that it can invoke Equation (30) (which applies Lemma 6.3 and requires `W` to be a proper subset of `𝒜(S)`).

However, `A ≠ {s}` does not imply `A_X ≠ ∅`. Any cut `A = {s} ∪ A_Y` with `A_X = ∅` and `A_Y ≠ ∅` gives `Q = ∅` and `W = 𝒜(S)`. Such a cut can even be a minimum `s`–`t` cut when `c(s) = c(t)` and some atom `u ∈ 𝒜(S)` has `x(δ↑(u)) = 0` (so `c(u, t) = 0`, making `c({s, u}, {s, u}^c) = c(s) = c(t)`). For `W = 𝒜(S)`, Lemma 6.3 does not apply and is false: on a `4`-child degree cut `S` with `x(δ(S)) = 2` and tight children (`x(δ(u)) = 2`), `x(δ→(𝒜(S))) = x(E→(S)) = (4 · 2 - 2) / 2 = 3 < 4 = |𝒜(S)|`. In addition, when `Q = 𝒜(S)` we have `W = ∅`, where the proof's later step `|W| ≥ 1` does not hold. Lemma 6.2 itself still holds.

**Fix.** Split on whether `A_X = ∅` rather than whether `A = {s}`. If `A_X = ∅`, then `X \ A_X = X`, so `c(A, Ā) = c(A_Y, t) + c(s, X) ≥ c(s, X) = c(s) ≥ c(t)` directly by Claim 6.5. If `A_X ≠ ∅`, then `A_X` contains at least one bundle, so `Q ≠ ∅` and `W = 𝒜(S) \ Q` is a proper subset of `𝒜(S)`. If `W = ∅`, then `Q = 𝒜(S) ⊆ A_Y`, so `c(A, Ā) ≥ c(A_Y, t) ≥ c(𝒜(S), t) = c(t)` immediately. Otherwise `1 ≤ |W| < |𝒜(S)|`, so Lemma 6.3 and Equation (30) apply as written and give `c(A, Ā) ≥ c(t)`. No later result changes.

**Lean.** `MetricTSP.Matching.exists_matching_flow` in `MetricTSP/Matching/FlowNetwork.lean` and `MetricTSP.lemma_6_2` in `MetricTSP/Matching/Lemma62.lean`.

## 34. Section 7, the definitions of `r` and `s`

**Kind.** Misprint.

**Where.** Section 7, definition of `r : E → ℝ_{≥ 0}` (under "Reduction Events") and definition of `s_e` in the proof of Theorem 4.33.

**What is wrong.** The two-branch formula for `r_e` covers bottom edges and top edge bundles, omitting bad top edges (whose reduction events `ℛ_{f,u}` are not defined) and edges in `δ({u_0, v_0})` (which are neither top nor bottom edges). In the proof of Theorem 4.33, the definition of `s_e` writes "For any edge `e ∈ E'`", where `E'` is never defined (a misprint for `E_g`, defined five lines earlier). The next paragraph confirms that reduction events are defined only for good edges and `s_e = 0` for bad edges.

**Fix.** Restrict the second branch of `r_e` to good top edge bundles and add `r_e = 0` otherwise. Replace `E'` by `E_g` in the definition of `s_e`, and set `s_e = 0` for `e ∈ E \ E_g`. No argument changes.

**Lean.** `MetricTSP.reduction` and `MetricTSP.slack` in `MetricTSP/Payment/Defs.lean`.

## 35. Section 7, the definition of `I_{e,u}` when `x(δ↑(u)) = 0`

**Kind.** Degenerate case.

**Where.** Section 7, Equation (33) (under "Increase Events"), the proof of property (iv) of Theorem 4.33, and Section 7.1 (Equation (37) and Equation (44)).

**What is wrong.** Equation (33) defines `I_{e,u} = ∑_{g ∈ δ↑(u)} r_g · (m_{e,u} / ∑_{f ∈ δ→(u)} m_{f,u}) · 1_{u is odd}`. An interior child `u ∈ 𝒜(S)` of a degree cut `S` can have `δ↑(u) = ∅` and `x(δ↑(u)) = 0` (for example, in a `7`-vertex Held–Karp graph with a `5`-child degree cut `S` whose central vertex `u` has edges only to the other `4` children of `S`). By Equation (27), `∑_{f ∈ δ→(u)} m_{f,u} = x(δ↑(u)) Z_u = 0`, which causes division by `0` in Equation (33), in the verification of property (iv) of Theorem 4.33, and when pulling the ratio `m_{e,u} / ∑_{f ∈ δ→(u)} m_{f,u}` outside the empty sum in Equations (37) and (44).

**Fix.** Define `I_{e,u} = 0` whenever `∑_{f ∈ δ→(u)} m_{f,u} = 0` (equivalently `x(δ↑(u)) = 0`). Because `x_g > 0` on every edge `g ∈ E`, having `x(δ↑(u)) = 0` forces `δ↑(u) = ∅`, so `∑_{g ∈ δ↑(u)} r_g = 0` and property (iv) of Theorem 4.33 (`s(δ(u)) ≥ 0` when `u` is odd) holds trivially. Equations (37) and (44) also hold trivially as `0 ≤ 0`. No later result changes.

**Lean.** `MetricTSP.matchDenom` and `MetricTSP.increaseTopEnd` in `MetricTSP/Payment/Defs.lean`, and `MetricTSP.payment_part_iv` in `MetricTSP/Payment/Theorem433.lean`.

## 36. Lemmas 7.2 and 7.6, the bound on `ε_η`

**Kind.** Proof gap.

**Where.** Section 7.1, statements of Lemma 7.2 and Lemma 7.6, and the final inequality in Case 1 of the proof of Lemma 7.6.

**What is wrong.** Lemma 7.2 assumes `ε_{1/2} ≤ 0.0002`, `ε_{1/1} ≤ ε_{1/2} / 12`, `ε_η ≤ ε_{1/1} / 100`, and `ε_F = 1/10`, and calls Lemma 7.6 when `x(δ↑(u))` or `x(δ↑(v))` is below `ε_F`. Lemma 7.6 assumes `ε_{1/2} ≤ 0.0002` and `ε_{1/1} ≤ ε_{1/2} / 10`, with no upper bound on `ε_η`. However, the proof of Lemma 7.6 invokes Lemma 7.3 (which requires `ε_{1/1} ≤ ε_{1/2} / 12`), relies on Lemmas 6.2 and 6.4 (which require `ε_η ≤ ε_{1/2}²`, see "Lemma 6.2, the hypotheses on the constants and on `m`"), explicitly assumes `ε_η < ε_{1/2}²` in Case 1, and concludes Case 1 with the inequality
`1 + 2 ε_η - (ε_{1/1} / 5)(1 - 1.2 ε_F)(1 - 21 ε_{1/2}) ≤ 1 - ε_{1/1} / 6`.

This inequality fails under Lemma 7.2's bound `ε_η ≤ ε_{1/1} / 100`. Taking `ε_{1/2} = 1/5000`, `ε_{1/1} = ε_{1/2} / 12 = 1/60000`, `ε_F = 1/10`, and `ε_η = ε_{1/1} / 100 = 1/6000000`, we compute
`(1/5)(1 - 1.2 · 1/10)(1 - 21/5000) - 1/6 = 8057 / 937500`.
Multiplying by `ε_{1/1} = 1/60000` gives `8057 / 56250000000 ≈ 1.432 · 10^{-7}`. Meanwhile `2 ε_η = 1/3000000 ≈ 3.333 · 10^{-7}`, exceeding `1.432 · 10^{-7}` by more than a factor of `2`. The inequality requires `ε_η ≤ (8057 / 1875000) ε_{1/1} ≈ ε_{1/1} / 233`. Even with `ε_η ≤ ε_{1/2}²`, leaving `ε_{1/1} ≤ ε_{1/2} / 12` as a free inequality still fails when `ε_{1/1}` is very small relative to `ε_η` (for example `ε_{1/1} = 10^{-8}` and `ε_η = 4 · 10^{-8}`).

**Fix.** In both Lemma 7.2 and Lemma 7.6, fix `ε_{1/1} = ε_{1/2} / 12` (as in Section 7's table of constants) and strengthen the hypothesis on `ε_η` to `ε_η ≤ ε_{1/2}²` (with `ε_F = 1/10` and `ε_{1/2} ≤ 0.0002`). Alternatively, if `ε_{1/1} ≤ ε_{1/2} / 12` is kept as an inequality, assume `ε_η ≤ min(ε_{1/2}², ε_{1/1} / 250)`. Under `ε_{1/1} = ε_{1/2} / 12` and `ε_η ≤ ε_{1/2}²`, we have `2 ε_η ≤ 24 ε_{1/2} ε_{1/1} ≤ 0.0048 ε_{1/1} < (8057 / 937500) ε_{1/1}`, so Case 1's concluding inequality and the invocations of Lemmas 6.2, 6.4, and 7.3 all hold. Theorem 7.1 and Theorem 4.33 set `ε_{1/2} = 0.0002`, `ε_{1/1} = ε_{1/2} / 12`, and `ε_η ≤ 10^{-10} < ε_{1/2}²`, so neither changes.

**Lean.** `MetricTSP.lemma_7_2_ofTop` and `MetricTSP.lemma_7_2` in `MetricTSP/Payment/TopIncrease.lean`, `MetricTSP.lemma_7_6_ofTop` and `MetricTSP.lemma_7_6` in `MetricTSP/Payment/TopSmall.lean`, and `MetricTSP.epsOneOne` in `MetricTSP/Payment/Constants.lean`.

## 37. Lemmas 7.2, 7.3 and 7.6, the case `x(δ↑(u)) = ε_F`

**Kind.** Degenerate case.

**Where.** Section 7.1, statement of Lemma 7.3, proof of Lemma 7.2, and statement and proof of Lemma 7.6.

**What is wrong.** Lemma 7.3 assumes strict `x(δ↑(u)) > ε_F` and the statement of Lemma 7.6 assumes strict `x(δ↑(u)) < ε_F`, leaving the achievable boundary `x(δ↑(u)) = ε_F = 1/10` uncovered by both lemmas. The proof of Lemma 7.2 sends `x(δ↑(u)) ≤ ε_F` to Lemma 7.6, whose statement excludes `x(δ↑(u)) = ε_F`. Meanwhile, the proof of Lemma 7.6 asserts `F_u = 1` from `x(δ↑(u)) ≤ ε_F`, contradicting Definition 6.1 (`F_u = 1 - ε_B < 1` at `x(δ↑(u)) = ε_F`) and falsifying Equation (44) on top edges, and then invokes Lemma 7.3 under `x(δ↑(v)) ≥ ε_F`.

**Fix.** Align all three lemmas with the strict `< ε_F` definition of `Z_u` (see "Lemma 6.2, the case `x(δ↑(u)) = ε_F`"). Change Lemma 7.3's hypothesis to `x(δ↑(u)) ≥ ε_F`, with its Case 3 covering `ε_F ≤ x(δ↑(u)) ≤ 1 - ε_F` (where `F_u = 1 - ε_B` and Claim 7.5 already applies on `[ε_F, 1 - ε_F]`). Keep Lemma 7.6 at strict `x(δ↑(u)) < ε_F`, changing `≤ ε_F` to `< ε_F` in its proof so `F_u = 1` holds. Split the proof of Lemma 7.2 on `< ε_F` versus `≥ ε_F`. Theorem 7.1 and Theorem 4.33 are unchanged.

**Lean.** `MetricTSP.lemma_7_3_ofTop` and `MetricTSP.lemma_7_3` in `MetricTSP/Payment/TopEdge.lean`, `MetricTSP.lemma_7_6_ofTop` and `MetricTSP.lemma_7_6` in `MetricTSP/Payment/TopSmall.lean`, and `MetricTSP.lemma_7_2_ofTop` in `MetricTSP/Payment/TopIncrease.lean`.

## 38. Lemma 7.3, edges at `u₀` and `v₀`

**Kind.** Degenerate case.

**Where.** Section 7.1, proof of Lemma 7.3 (the ancestor decomposition and Cases 1a, 1b, and 2).

**What is wrong.** Let `S_1 = S ⊂neq ⋯ ⊂neq S_m = V \ {u_0, v_0}` be the ancestors of `S` in `ℋ`, and define `δ^{≥ i} = δ(u) ∩ δ(S_i)` and `δ^i = δ(u) ∩ δ→(S_i)`. The proof claims that each group `δ^i` consists either entirely of top edges or entirely of bottom edges, and in Case 1a (`x(δ^j) ≥ 3/4`) splits on whether `δ^j` consists of bottom edges or top edges (applying Lemma 5.25 to `S_j` in the latter case). However, the root cut `S_m = V \ {u_0, v_0}` has no parent `p(S_m)` in `ℋ` (Definition 4.31), so `δ→(S_m)`, `δ^m`, and `δ^{≥ m+1}` are undefined. The edges in `δ^{≥ m} = δ(u) ∩ δ({u_0, v_0})` are incident to `u_0` or `v_0`, so they are neither top edges nor bottom edges, and by Definition 5.13 they are bad.

This case occurs on valid Held–Karp instances. Take `6` vertices `V = {u_0, v_0, a, b, c, d}` with `x^0(u_0, v_0) = 1`, `x(u_0, a) = x(v_0, a) = (1 - ε_{1/1}) / 2`, `x(u_0, w) = x(v_0, w) = (1 + ε_{1/1}) / 6` and `x(a, w) = (1 + ε_{1/1}) / 3` for `w ∈ {b, c, d}`, and `x(b, c) = x(c, d) = x(b, d) = (2 - ε_{1/1}) / 3`. Every vertex has degree `2` in `x^0`, every nonempty proper cut has weight at least `2`, and every `2`-vertex or `3`-vertex subset of `S = {a, b, c, d}` has cut weight at least `2 + 2 ε_{1/1} > 2 + ε_η` (at `ε_{1/1} = 1/60000`, `ε_η ≤ 10^{-10}`). Thus the root `S = {a, b, c, d}` is a `4`-child degree cut (`m = 1`). For `u = {a}`, we have `x(δ↑(u)) = x(δ^{≥ 1}) = 1 - ε_{1/1}`, forcing `j = m = 1` in Case 1 where `δ^m` is undefined. Similarly, if `2 ε_η + ε_{1/1} ≤ x(δ^{≥ m}) < 0.006`, then `ℓ = m` in Cases 1b and 2, where `δ^{≥ m+1}` is undefined. Lemma 7.3 itself still holds.

**Fix.** Include `δ(u) ∩ δ({u_0, v_0})` in `δ↑_bad(u)`. This matches Definition 5.13 (edges incident to `u_0` or `v_0` are bad and have reduction `r_g = 0`), so Equations (40) and (41) still hold. Restrict the claim that `δ^i` is all top or all bottom edges to `1 ≤ i < m`, and define `δ^{≥ m+1} = ∅`. Before choosing `j`, check whether `x(δ↑_bad(u)) ≥ 0.006`: if so, Equation (41) finishes the proof immediately. Otherwise `x(δ^{≥ m}) ≤ x(δ↑_bad(u)) < 0.006 < 1 - ε_{1/1}`, which forces `j < m` in Case 1 so `S_j` has a parent and `δ^j` is well-defined. In Cases 1b and 2, setting `δ^{≥ m+1} = ∅` handles `ℓ = m` uniformly (any edges of `δ^{≥ m}` are bad and contribute `0` to the left-hand side of Equation (40)). Lemma 7.3 and all later results hold unchanged.

**Lean.** `MetricTSP.cutUpBad` and `MetricTSP.deltaGe` in `MetricTSP/Payment/TopEdgeAux.lean`, and `MetricTSP.lemma_7_3_ofTop` and `MetricTSP.lemma_7_3` in `MetricTSP/Payment/TopEdge.lean`.

## 39. Lemma 7.3, the term `2ε_η` and the case `x(δ↑(u)) = 1 - ε_F`

**Kind.** Misprint.

**Where.** Section 7.1, proof of Lemma 7.3, Case 1b (and Case 2) and the boundary between Cases 2 and 3.

**What is wrong.** In Case 1b, the proof invokes Claim 7.5 at `ε = ε_{1/1}` and writes `1 - ε_{1/1} + ε_{1/1}²`, dropping the `2 ε_η` term inside `max{2 ε_η, ε_{1/1}²}`. Under Lemma 7.3's standalone hypothesis `ε_η ≤ ε_{1/1} / 100`, `2 ε_η` can exceed `ε_{1/1}²` (though under Theorem 4.33's global `ε_η ≤ 10^{-10}`, `2 ε_η < ε_{1/1}²` holds). In addition, Case 2 assumes `1 - ε_F < x(δ↑(u)) < 1 - ε_{1/1}` and Case 3 assumes `ε_F < x(δ↑(u)) < 1 - ε_F`, omitting the boundary `x(δ↑(u)) = 1 - ε_F` (which is `ε_F`-fractional by Definition 6.1 and covered by Claim 7.5's closed interval `[ε_F, 1 - ε_F]`).

**Fix.** Retain `max{2 ε_η, ε_{1/1}²}` in Case 1b (and Case 2): under `ε_η ≤ ε_{1/1} / 100`, we still have `x(D)(ε_{1/1} - max{2 ε_η, ε_{1/1}²}) ≥ 0.24 · 0.98 ε_{1/1} = 0.2352 ε_{1/1} > (ε_{1/1} / 5)(1 + ε_η)`, closing Equation (42). Change Case 3's heading to `ε_F ≤ x(δ↑(u)) ≤ 1 - ε_F` (matching "Lemmas 7.2, 7.3 and 7.6, the case `x(δ↑(u)) = ε_F`"). No other step changes.

**Lean.** `MetricTSP.lemma_7_3_case1b_or_2`, `MetricTSP.lemma_7_3_case3`, and `MetricTSP.lemma_7_3_ofTop` in `MetricTSP/Payment/TopEdge.lean`.

## 40. Lemma 7.6, the bound in Case 1

**Kind.** Proof gap.

**Where.** Section 7.1, proof of Lemma 7.6, Case 1 (`|𝒜(S)| = 3`).

**What is wrong.** From `x(δ↑(v)) + x(δ↑(w)) ≤ m_{e,v} + ((1 + 2 ε_η) / (1 - ε_B))(2 + 3 ε_η - x_e)` and `x(δ↑(v)) + x(δ↑(w)) ≥ 2 - ε_F`, the proof writes `m_{e,v} ≥ x_e - ε_F - 4 ε_B ≥ (1 - 1.2 ε_F) x_e`. The second inequality is false for `x_e` near the lower bound `1 - ε_F - ε_η ≈ 0.9` from Equation (46). Under the paper's constants (`ε_F = 1/10`, `ε_{1/2} = 1/5000`, `ε_B = 21/5000 = 0.0042`), `x_e - ε_F - 4 ε_B ≥ (1 - 1.2 ε_F) x_e` rearranges to `x_e ≥ 73/75 ≈ 0.9733`. At `x_e = 9/10`, the left-hand side is `0.7832 < 0.7920 = (1 - 1.2 ε_F) x_e`. On a valid `5`-vertex Held–Karp graph (`V = {u_0, v_0, u, v, w}` with `x^0(u_0, v_0) = 1`, `x(u, v) = 0.921`, `x(u, w) = 0.980`, `x(v, w) = 0.099`, `x(u, u_0) = 0.099`, `x(v, u_0) = 0.901`, `x(v, v_0) = 0.079`, `x(w, v_0) = 0.921`), `S = {u, v, w}` is a `3`-child degree cut with `x(δ↑(u)) = 0.099 < ε_F` and `x_e = 0.921`, where `0.8042 < 0.81048`. The target bound `m_{e,v} ≥ (1 - 1.2 ε_F) x_e` and Lemma 7.6 itself still hold.

**Fix.** Derive `m_{e,v} ≥ (1 - 1.2 ε_F) x_e` directly from `2 - ε_F ≤ m_{e,v} + ((1 + 2 ε_η) / (1 - ε_B))(2 + 3 ε_η - x_e)` without weakening the error term to `4 ε_B`. Rearranging yields
`m_{e,v} ≥ x_e - ε_F - ((ε_B + 2 ε_η)(2 - x_e) + 3 ε_η (1 + 2 ε_η)) / (1 - ε_B)`.
By Equation (46), `2 - x_e ≤ 1 + ε_F + ε_η`. With `ε_F = 1/10`, `ε_{1/2} ≤ 0.0002`, `ε_B = 21 ε_{1/2}`, and `ε_η ≤ ε_{1/2}²`, the subtracted fraction is at most `1.2 ε_B < 0.0051`, giving `m_{e,v} ≥ x_e - ε_F - 1.2 ε_B ≥ (1 - 1.2 ε_F) x_e` (at `x_e = 1 - ε_F - ε_{1/2}²`, `m_{e,v} ≥ 0.79536 > 0.79200 = (1 - 1.2 ε_F) x_e`). No later step or result changes.

**Lean.** `MetricTSP.lemma_7_6_ofTop` and `MetricTSP.lemma_7_6` in `MetricTSP/Payment/TopSmall.lean` (proving `m_{e,v} ≥ (1 - 1.2 ε_F) x_e` directly from the flow inequality).

## 41. Lemma 7.7, a root that is a polygon cut

**Kind.** Degenerate case.

**Where.** Section 7.2, proof of Lemma 7.7 (Bottom Edge Increase).

**What is wrong.** Lemma 7.7 states `E[I_S] ≤ 0.99994 β p` for every polygon cut `S ∈ ℋ`. Its proof defines `I_S↑ = I_S(δ↑(S))` and `I_S→ = I_S(δ→(S))`, and splits into Cases 1, 2, and 3 according to the parent `Ŝ = p(S)` of `S` in `ℋ`. However, the root cut `V \ {u_0, v_0}` has no parent in `ℋ` (Definition 4.31), and it can itself be a polygon cut.

For a minimal example, take the `4`-cycle `0 - 1 - 2 - 3 - 0` with `u_0 = 0`, `v_0 = 3`, `e_0 = (0, 3)`, and `x^0_e = 1` on all four cycle edges. The hierarchy is `ℋ = {{1}, {2}, {1, 2}}`, and the root `S = {1, 2}` has two children `{1}` and `{2}`, so Section 4.5 classifies `S` as a triangle polygon cut. (On any `n`-cycle with `n ≥ 5`, the crossing prefix and suffix cuts form a single connected component whose union is the root `V \ {u_0, v_0}`, making the root a non-triangle polygon cut.) When `S = V \ {u_0, v_0}`, the parent `p(S)`, the sets `δ↑(S)` and `δ→(S)`, and Cases 1–3 are all undefined. Lemma 7.7 itself still holds.

**Fix.** Add a base case `S = V \ {u_0, v_0}` at the start of the proof, before defining `I_S↑` and `I_S→`. Every edge `e ∈ δ(V \ {u_0, v_0}) = δ({u_0, v_0})` is incident to `u_0` or `v_0`, so by Definition 5.13 it is bad and has reduction `r_e = 0`. Therefore `r(A) = r(B) = r(C) = 0`, so `I_S = 0` identically and `E[I_S] = 0 ≤ 0.99994 β p`. For every other polygon cut `S ≠ V \ {u_0, v_0}`, the parent `p(S)` exists and Cases 1–3 apply as written. No later result changes.

**Lean.** `MetricTSP.lemma_7_7` and `MetricTSP.exists_lemma_7_7_hypotheses_fin4` (witnessing a `4`-vertex hierarchy whose root is a polygon cut) in `MetricTSP/Payment/BottomIncrease.lean`.

## 42. Lemma 7.8, the two partitions in Case 3

**Kind.** Proof gap.

**Where.** Section 7.2.1, proof of Lemma 7.8, Case 3.

**What is wrong.** At the start of the proof, `(A, B, C)` is fixed as the polygon partitioning of `S` (Definition 4.20), which satisfies `x(C) ≤ ε_η`. In Case 3, the proof invokes Theorem 5.28 to obtain two 2-2-2 good top half edge bundles `e = (S, v)` and `f = (S, w)` in `δ→(S)` and writes `x_{e(B)}, x_{f(A)} ≤ ε_{1/2}`. From this it claims `1/2 - 2 ε_{1/2} - x(C) ≤ x_{e(A)}, x_{f(B)} ≤ 1/2 + ε_{1/2}` (with `x(C) ≤ ε_η`) and `x(D) ≥ 1 - 4 ε_{1/2} - ε_η` for `D = e(A) ∪ f(B)`.

However, Theorem 5.28 gives `x_{e(B')}, x_{f(A')} ≤ ε_{1/2}` for the *degree* partitioning `(A', B', C')` of `δ(S)` (Definition 5.18), not for the *polygon* partitioning `(A, B, C)`. By Remark 5.20, after swapping `A'` and `B'` if needed, `A' ⊆ A`, `B' ⊆ B`, and `C ⊆ C'`. The leftover `C' \ C = (A \ A') ∪ (B \ B')` can have weight up to `2 ε_{1/1}` (Equation (25)), so `x(B \ B')` and `x(A \ A')` can each reach `ε_{1/1}`. Take `x(C) = 0`, `x_e = x_f = 1/2 - ε_{1/2}`, `x(e ∩ B') = x(f ∩ A') = ε_{1/2}`, and `x(e ∩ (B \ B')) = x(f ∩ (A \ A')) = ε_{1/1}` (with `ε_{1/2} = 1/5000`, `ε_{1/1} = 1/60000`, `ε_η ≤ 10^{-10}`). This satisfies Theorem 5.28 (iii), yet gives `x_{e(B)} = 13/60000 > ε_{1/2}`, `x_{e(A)} = 1199/2400 < 1/2 - 2 ε_{1/2}`, and `x(D) = 1199/1200 < 1 - 4 ε_{1/2} - ε_η`, falsifying all three inequalities. Lemma 7.8 itself still holds with the stated `1/4 - 6 ε_{1/2}` bound.

**Fix.** Keep the degree partitioning `(A', B', C')` of `δ(S)` distinct from the polygon partitioning `(A, B, C)`. By Remark 5.20, after swapping `A'` and `B'` if needed, we have `A' ⊆ A`, `B' ⊆ B`, and `C ⊆ C'`, with `x(C') ≤ 2 ε_{1/1} + ε_η` by Equation (25). From Theorem 5.28 (iii), `x(e ∩ B') ≤ ε_{1/2}` and `x(f ∩ A') ≤ ε_{1/2}`. Since `x_e, x_f ≥ 1/2 - ε_{1/2}`, we obtain
`x(e ∩ A) ≥ x(e ∩ A') = x_e - x(e ∩ B') - x(e ∩ C') ≥ 1/2 - 2 ε_{1/2} - 2 ε_{1/1} - ε_η`,
and symmetrically `x(f ∩ B) ≥ 1/2 - 2 ε_{1/2} - 2 ε_{1/1} - ε_η`, while `x(e ∩ A), x(f ∩ B) ≤ 1/2 + ε_{1/2}` because `e` and `f` are half edge bundles. For `D = (e ∩ A) ∪ (f ∩ B)`, the simultaneous-reduction bound `E[I_S(D)] ≤ (1 + ε_η) (3/2) p τ max(x(e ∩ A), x(f ∩ B))` combined with the trivial bound on `δ→(S) \ D` yields
`E[I_S→] ≤ (1 + ε_η) p τ (x(δ→(S)) - (x(D) - (3/2) max(x(e ∩ A), x(f ∩ B))))`.
Because `x(D) = x(e ∩ A) + x(f ∩ B)`, we have
`x(D) - (3/2) max(x(e ∩ A), x(f ∩ B)) = min(x(e ∩ A), x(f ∩ B)) - (1/2) max(x(e ∩ A), x(f ∩ B)) ≥ 1/4 - (5/2) ε_{1/2} - 2 ε_{1/1} - ε_η ≥ 1/4 - 6 ε_{1/2}`,
using `ε_{1/1} = ε_{1/2} / 12` and `ε_η ≤ ε_{1/2}²`. Lemma 7.8, Lemma 7.7, and all later results hold unchanged.

**Lean.** `MetricTSP.lemma_7_8` in `MetricTSP/Payment/BottomDegree.lean` and `MetricTSP.remark_5_20` in `MetricTSP/TwoOneOne/Defs.lean`.

## 43. Lemma 7.10, products of lower bounds

**Kind.** Proof gap.

**Where.** Section 7.2.2, proof of Lemma 7.10 (the inequalities lower-bounding `P_ν[A_T = B_T = 1]`).

**What is wrong.** Using the independence of `(δ↑(S))_T` and `(δ→(S))_T` under `ν`, the proof writes
`P_ν[A_T = B_T = 1] ≥ (x(A↑) - ε'_M)(E_ν[B→_T] - ε_B) + (x(B↑) - ε'_M)(E_ν[A→_T] - ε_A)`
and then replaces `E_ν[B→_T] - ε_B` by the smaller quantity `x(B→) - 5 ε_η` (and `E_ν[A→_T] - ε_A` by `x(A→) - 5 ε_η`) to conclude
`P_ν[A_T = B_T = 1] ≥ (x(A↑) - ε'_M)(x(B→) - 5 ε_η) + (x(B↑) - ε'_M)(x(A→) - 5 ε_η)`.
Multiplying `v ≥ v'` by a factor `u` reverses the inequality when `u < 0`, and here `x(A↑) - ε'_M` or `x(B↑) - ε'_M` can be negative.

For a concrete example, take a leftmost polygon child `S = u_1` with `A = A↑`, `B = B→`, and `C = ∅` (as in Figure 5 with `α = 0`), so `x(A↑) = x(B→) = 1`, `x(A→) = x(B↑) = 0`, and `E_ν[A→_T] - ε_A = 0`. Before the substitution, the second summand is `(0 - ε'_M) · 0 = 0`. After the substitution, it becomes `(0 - ε'_M)(0 - 5 ε_η) = +5 ε'_M ε_η > 0`, reversing the inequality. The same sign error recurs in the next two substitutions, where `1 - x(A→) - ε_η - ε'_M` is negative at `x(A→) = 1` and `x(A→) - 5 ε_η` is negative at `x(A→) = 0`, producing spurious positive cross-terms. Lemma 7.10 itself still holds.

**Fix.** Keep every probability lower bound nonnegative by truncating at `0`: `P_ν[A↑_T = 1, B↑_T = 0] ≥ max(x(A↑) - ε''_M, 0)` and `P_ν[A→_T = 0, B→_T = 1] ≥ max(x(B→) - 5 ε_η, 0)` (and symmetrically for the second term), where `ε''_M = ε_M + (3/2) ε_η` comes from the corrected Corollary 5.9 (ii) on `Â` (see "Corollary 5.9 (ii), the sets `F` and the error", though the paper's `ε'_M = ε_M + 2 ε_η` also works). For all `u, v, a, b ≥ 0`, we have `max(u - a, 0) · max(v - b, 0) ≥ u v - a v - b u`: if `u < a` or `v < b`, then the left-hand side is `0` while `u v - a v - b u ≤ 0`, and otherwise `(u - a)(v - b) = u v - a v - b u + a b ≥ u v - a v - b u`. Applying this inequality to both products yields
`P_ν[A_T = B_T = 1] ≥ x(A↑) x(B→) + x(B↑) x(A→) - ε''_M (x(A→) + x(B→)) - 5 ε_η (x(A↑) + x(B↑))`.

Let `a = x(A→) ∈ [0, 1 + ε_η]`. Multiplying `x(B↑) ≥ a - 3 ε_η` by `a ≥ 0` gives `x(B↑) x(A→) ≥ a² - 3 ε_η a`. For `x(A↑) x(B→)`, if `a ≤ 1`, apply the same truncation inequality to `x(A↑) ≥ max((1 - a) - ε_η, 0)` and `x(B→) ≥ max((1 - a) - 2 ε_η, 0)` to get `x(A↑) x(B→) ≥ (1 - a)² - 3 ε_η (1 - a)`. If `a > 1`, then `x(A↑) x(B→) ≥ 0` while `(1 - a)² ≤ ε_η²`. In both cases, `x(A↑) x(B→) + x(B↑) x(A→) ≥ (1 - a)² + a² - 3 ε_η - 4 ε_η²`. Together with `x(A↑) + x(B↑) ≤ 1 + ε_η` and `x(A→) + x(B→) ≤ 1 + 2 ε_η`, this gives
`P_ν[A_T = B_T = 1] ≥ (1 - a)² + a² - ε''_M - 8 ε_η - 2 ε''_M ε_η - 9 ε_η²`.
Finally, since `P_ν[A_T = B_T = 1] ≤ 1` and `P[C_T = 0 | ℛ_{Ŝ}] ≥ 1 - ε_M - 3 ε_η`, multiplying gives
`P[S happy | ℛ_{Ŝ}] ≥ P_ν[A_T = B_T = 1] - (ε_M + 3 ε_η) ≥ (1 - a)² + a² - 2 ε_M - 17 ε_η`
for all `660 ε_η < ε_M`, because `2 ε''_M ε_η + 9 ε_η² ≤ (9/2) ε_η`. Lemma 7.9, Lemma 7.7, and all later results hold unchanged.

**Lean.** `MetricTSP.lemma_7_10` and `MetricTSP.lemma_7_10_B` in `MetricTSP/Payment/BottomLeftmost.lean`, and `MetricTSP.Payment.Bottom.nonneg_trunc_mul_ge` in `MetricTSP/Payment/BottomCommon.lean`.

## 44. Lemma 7.11, the uses of Lemma 2.22 and Corollary 2.24

**Kind.** Proof gap.

**Where.** Section 7.2.2, proof of Lemma 7.11 (the lower bounds on `P_ν[A→_T ≥ 1]` and `P_ν[E(u_{i-1}, u_i)_T = 1]`).

**What is wrong.** Two citations in the proof of Lemma 7.11 do not match the hypotheses of the cited results. First, under `ν = (μ | C_T = 0, ℛ_{Ŝ})`, we have `E_ν[A→_T] ∈ [1 - 2 ε_η, 1 + 3 ε_η]`, and the proof invokes Lemma 2.22 to write `P_ν[A→_T ≥ 1] ≥ 1 - e^{-1 + 2 ε_η}` (and similarly for `B→_T`). However, Lemma 2.22 applies to `k = ⌈E[X]⌉`, which equals `2 ≠ 1` whenever `E_ν[A→_T] ∈ (1, 1 + 3 ε_η]`.

Second, the proof invokes Corollary 2.24 directly under `ν` to write `P_ν[E(u_{i-1}, u_i)_T = 1] ≥ 1 - 4 ε_η` (and similarly for `E(u_i, u_{i+1})`). However, Corollary 2.24 proves its bound via Lemma 2.23 using Held–Karp LP marginals `E[δ(v)_T] = 2` for every vertex `v`, which no longer hold under the conditioned measure `ν`. Both claimed bounds and Lemma 7.11 itself still hold.

**Fix.** For the first bound, because `A→_T` is a Bernoulli sum `∑ B_j` with mean `p = ∑ p_j ≥ 1 - 2 ε_η`, we get `P_ν[A→_T ≥ 1] = 1 - ∏ (1 - p_j) ≥ 1 - e^{-p} ≥ 1 - e^{-1 + 2 ε_η}` directly from `1 - t ≤ e^{-t}` (equivalently, reduce the mean to `p_0 = 1 - 2 ε_η ≤ 1` by stochastic dominance).

For the second bound, derive `P_ν[E(u_{i-1}, u_i)_T = 1] ≥ 1 - 4 ε_η` directly on `E(Ŝ)`. Since `E(u_{i-1}, u_i) ⊆ E(Ŝ)` and `C↑ ⊆ Ĉ` is `0` under `ℛ_{Ŝ}`, Fact 2.8 shows that `ν` restricted to `E(Ŝ)` equals `(μ | Ŝ tree, C→_T = 0)|_{E(Ŝ)}`. Conditioning on `Ŝ` being a tree (Lemma 2.23) and on `C→_T = 0` (Fact 2.11) only increases marginals of edges in `E(Ŝ) \ C→`. Because `C→ ⊆ δ→(u_i)` is disjoint from `E(u_{i-1})` and `E(u_i)`, we have `E_ν[E(u_{i-1})_T] ≥ x(E(u_{i-1})) ≥ |u_{i-1}| - 1 - ε_η / 2` and similarly for `u_i`, so `P_ν[u_{i-1} not tree] ≤ ε_η / 2` and `P_ν[u_i not tree] ≤ ε_η / 2`. For `W = u_{i-1} ∪ u_i`, we have `x(δ(W)) ≤ 2 + 4 ε_η`, and under `ν` we have `E(W)_T = (E(W) \ C→)_T`, so `E_ν[E(W)_T] ≥ x(E(W)) - x(C→) ≥ |W| - 1 - 2 ε_η - ε_η = |W| - 1 - 3 ε_η`, giving `P_ν[W not tree] ≤ 3 ε_η`. By a union bound, `u_{i-1}`, `u_i`, and `W` are all trees (forcing `E(u_{i-1}, u_i)_T = 1`) with probability at least `1 - 4 ε_η`. Lemma 7.11 and Lemma 7.7 are unchanged.

**Lean.** `MetricTSP.lemma_7_11` in `MetricTSP/Payment/BottomMiddle.lean`, using `MetricTSP.prob_card_ge_one_of_sr` in `MetricTSP/MaxFlow/SRBounds.lean`.

## 45. Lemma 5.21, the constant from Markov's inequality

**Kind.** Misprint.

**Where.** Appendix A, proof of Lemma 5.21 (the Markov bound on `P_ν[A_T + B_T ≤ 2]` and `P_ν[V_T ≤ 2]`).

**What is wrong.** From `E_ν[A_T + B_T], E_ν[V_T] ∈ [1.5, 2.01]` and `A_T + B_T ≥ 1, V_T ≥ 1` under `ν`, the proof writes `P_ν[A_T + B_T ≤ 2], P_ν[V_T ≤ 2] ≥ 0.5` by Markov's inequality. Because `E_ν[X]` can exceed `2` (up to `2 + 2 ε_{1/1} + 2 ε_η ≤ 2.01`), Markov's inequality on `X - 1 ≥ 0` gives only `(3 - E_ν[X]) / 2`, which is `0.495` at the paper's bound `2.01` (or `0.499` from the sharper bound `E_ν[X] ≤ 2.0002`), not `0.5`.

**Fix.** Replace `0.5` by `0.495` (or `0.499` using `E_ν[X] ≤ 2.0002`) and update `ε = 0.195` on the next line to `0.39 · 0.495 = 0.19305`. Corollary 5.5 still gives `0.19305 (1 - 0.19305 / (1 - 2 · 0.19305)) ≈ 0.1323 ≥ 0.13`, so no later step or constant changes.

**Lean.** `MetricTSP.lemma_5_21` and `MetricTSP.lemma_5_21_of_balanced` in `MetricTSP/TwoOneOne/Lemma521.lean`, using `MetricTSP.TwoOneOne.markov_card_le_of_ge` in the same file.

## 46. Lemma 5.22, the bound from Markov's inequality

**Kind.** Proof gap.

**Where.** Appendix A, proof of Lemma 5.22 (the Markov bound on `P_ν[B_T + V_T ≤ 2]` and the final inequality).

**What is wrong.** Two steps fail in the proof of Lemma 5.22. First, from `E_ν[B_T + V_T] ≤ 3 - 1.75 ε_{1/2}`, the proof claims `P_ν[B_T + V_T ≤ 2] ≥ 1.75 ε_{1/2}` by Markov's inequality, stating that `P[B_T + V_T < 2] = 0` is the worst case. This gets the worst case backwards. For any nonnegative integer random variable `Z` with `E[Z] ≤ 3 - δ`, letting `p_k = P[Z = k]` gives
`3 - δ ≥ E[Z] ≥ p_1 + 2 p_2 + 3(1 - p_0 - p_1 - p_2) = 3 - (3 p_0 + 2 p_1 + p_2)`,
so `3 p_0 + 2 p_1 + p_2 ≥ δ`. Because `B_T + V_T` can equal `0` or `1` under `ν`, Markov's inequality yields only `P[Z ≤ 2] ≥ δ / 3`. For a counterexample with `δ = 1.75 ε_{1/2}`, a random variable taking `0` with probability `δ / 3` and `3` with probability `1 - δ / 3` has `E[Z] = 3 - δ` and `P[Z ≤ 2] = δ / 3 < δ`. Even among Bernoulli sums with mean `3 - δ`, three independent `Bernoulli(1 - δ / 3)` variables have `P[Z ≤ 2] = 1 - (1 - δ / 3)³ = δ - δ² / 3 + δ³ / 27 < δ`. Replacing `1.75 ε_{1/2}` with Markov's true bound `(1.75 / 3) ε_{1/2}` reduces `P_ν[A_T ≥ 1 | A_T + B_T + V_T = 3]` from `0.68 ε_{1/2}` to `0.2275 ε_{1/2}`, dropping `P_ν[A_T = 1 | A_T + B_T = 2, V_T = 1]` to at most `0.034 ε_{1/2}` and the final product below `0.0036 ε_{1/2}² < 0.005 ε_{1/2}²`.

Second, even using the paper's intermediate constants, the final line of the proof multiplies `(0.09 ε_{1/2}) · 0.12 · (ε_{1/2}) · 0.5 = 0.0054 ε_{1/2}²` and concludes `≥ 0.005 ε_{1/2}²`, which falls strictly below the `0.006 ε_{1/2}²` bound stated in Lemma 5.22 (Section 5.4). Lemma 5.22 itself still holds with the stated constant `0.006 ε_{1/2}²`.

**Fix.** Replace Markov's inequality on `B_T + V_T` with Hoeffding's Theorem 2.15. Because `ν` is strongly Rayleigh, `Z = B_T + V_T` is a Bernoulli sum. Using the corrected Equation (25) joint bound `x(B) + x(C) ≤ 1 + ε_{1/1} + ε_η` (see "Equation (25), the upper bound on `x(A)` and `x(B)`"), its mean satisfies `q = E_ν[B_T + V_T] ≤ 3 - δ` with `δ = 1.745 ε_{1/2}` (for `ε_{1/2} ≤ 0.001`). By Theorem 2.15, a minimizer of `P[Z ≤ 2]` has parameters in `{0, x, 1}`, with `ℓ ∈ {0, 1, 2}` ones and `m ≥ 3 - ℓ` copies of `x = (q - ℓ) / m`. For each `ℓ`, the minimum over `m ≥ 3 - ℓ` is attained at `m = 3 - ℓ`, giving `P[Z ≤ 2] ≥ 1 - (1 - δ / 3)³ ≥ δ (1 - δ / 3) ≥ 1.74 ε_{1/2}`. Combining this with `P_ν[A_T ≥ 1] ≥ 0.39` via Lemma 5.4 gives `P_ν[A_T ≥ 1 | A_T + B_T + V_T = 3] ≥ 0.678 ε_{1/2}` (and the same for `B_T`), and Corollary 5.5 gives `P_ν[A_T = 1 | A_T + B_T = 2, V_T = 1] ≥ 0.099 ε_{1/2}`.

Next, sharpen `P_ν[A_T + B_T + V_T = 3]` with Theorem 2.15. Because `A_T + B_T ≥ 1` almost surely under `ν`, the shifted variable `Y = A_T + B_T + V_T - 1` is a Bernoulli sum with mean in `[1.99, 3 - 1.75 ε_{1/2}]`, so Theorem 2.15 yields `P_ν[A_T + B_T + V_T = 3] = P[Y = 2] ≥ 1.74 ε_{1/2}` (in place of `ε_{1/2}`). Multiplying the four factors gives
`P[e 2-1-1 happy] ≥ 0.5 · (1.74 ε_{1/2}) · 0.12 · (0.099 ε_{1/2}) = 0.0103356 ε_{1/2}² ≥ 0.006 ε_{1/2}²`.
Lemma 5.25, Theorem 5.28, and all later results are unchanged.

**Lean.** `MetricTSP.lemma_5_22` and `MetricTSP.lemma_5_22_of_balanced` in `MetricTSP/TwoOneOne/Lemma522.lean`, using `MetricTSP.TwoOneOne.bs_prob_le_two_of_mean_le` and `MetricTSP.TwoOneOne.bs_prob_eq_two_of_mean_mem` in `MetricTSP/TwoOneOne/HoeffdingBounds.lean`.

## 47. Lemma A.1, the term `P[C_T ≥ 1]`

**Kind.** Misprint.

**Where.** Appendix A, proof of Lemma A.1, the two displayed inequalities lower-bounding `P_ν[(δ(u)_{-e})_T + V_T ≤ 2]` and `P_ν[A_T + V_T ≤ 2]`.

**What is wrong.** Both displays write `- P[C_T = 0]` instead of `- P[C_T ≥ 1]`. The very next expression in each display substitutes `2 ε_{1/1} + ε_η`, which is the upper bound on `P[C_T ≥ 1]`.

**Fix.** Replace `- P[C_T = 0]` with `- P[C_T ≥ 1]` in both displays. No argument changes.

**Lean.** `MetricTSP.lemma_A_1_of_balanced` and `MetricTSP.lemma_A_1` in `MetricTSP/TwoOneOne/LemmaA1.lean`.

## 48. Lemma A.1, the conditional bound on `A_T`

**Kind.** Proof gap.

**Where.** Appendix A, proof of Lemma A.1, final paragraph.

**What is wrong.** Near the end of the proof, the paper writes "`P_ν[A_T ≥ 1 | A-T + B_T + V_T = 3] ≥ 3.02`, which implies `P_ν[A_T = 1 | A_T + B_T = 2, V_T = 1] ≥ 0.42 ε`." Aside from the misprints (`A-T` for `A_T`, `A_T` for `B_T`, and the missing `ε_{1/2}`), a probability cannot exceed `1`, and the intended bound fails even after restoring `ε_{1/2}` and changing `A_T` to `B_T`.

The number `3.02` comes from multiplying `P_ν[A_T + V_T ≤ 2] ≥ 4.8 ε_{1/2}` by `0.63` (`0.63 · 4.8 = 3.024`). However, `P_ν[B_T ≥ 1]` need not be at least `0.63`: because `x_{e(B)} ≤ ε_{1/2}`, conditioning on `u ∪ v` being a tree can lower `E_ν[B_T]` to `0.498`, where Lemma 2.22 yields only `P_ν[B_T ≥ 1] ≥ 1 - e^{-0.498} ≈ 0.392`. Lemma 5.4 then gives only `P_ν[B_T ≥ 1 | A_T + B_T + V_T = 3] ≥ 0.392 · 4.8 ε_{1/2} ≈ 1.88 ε_{1/2}`. Combining that with Lemma 5.22's Markov bound `P_ν[A_T ≤ 1] ≥ 0.25` (giving `P_ν[A_T ≤ 1 | A_T + B_T + V_T = 3] ≥ 0.25 · 0.59 = 0.1475`) yields at most `1.88 · 0.1475 ε_{1/2} ≈ 0.277 ε_{1/2}`, which reduces the final product to `0.277 · 0.12 · 0.2 · 0.498 ε_{1/2}² ≈ 0.00332 ε_{1/2}² < 0.005 ε_{1/2}²`. Lemma A.1 itself still holds.

**Fix.** Exploit the asymmetry between `A` and `B` under the strongly Rayleigh measure `τ = (ν | A_T + B_T + V_T = 3)` (obtained by projecting `ν` onto `A ∪ B ∪ V` and truncating to size `3`), and sharpen `P_ν[A_T ≤ 1]` with Hoeffding's Theorem 2.15. Because `e_T = 1` under `ν` and `P_ν[e(B)_T = 1] ≤ 2.01 ε_{1/2}`, we have `P_ν[A_T ≥ 1] ≥ P_ν[e(A)_T = 1] ≥ 0.99`. Combining this with `P_ν[B_T + V_T ≤ 2] ≥ 0.16` (by Markov's inequality from `E_ν[B_T + V_T] ≤ 2.51`) via Lemma 5.4 gives `P_τ[A_T ≥ 1] ≥ 0.99 · 0.16 > 0.15`. Likewise, `E_ν[B_T] ≤ 1.004` gives `P_ν[B_T ≤ 1] ≥ 0.49` by Markov's inequality, and `P_ν[A_T + V_T ≥ 2] ≥ 0.59` (Lemma 2.22), so Lemma 5.4 gives `P_τ[B_T ≤ 1] ≥ 0.49 · 0.59 > 0.289`.

For the opposite tail, `E_ν[A_T] ≤ 1.504` (at `ε_{1/2} ≤ 0.001`), so Theorem 2.15 on the Bernoulli sum `A_T` gives `P_ν[A_T ≤ 1] ≥ 1 - (1.504 / 2)² = 0.434496 ≥ 0.434`. Combining this with `P_ν[B_T + V_T ≥ 2] ≥ 0.59` via Lemma 5.4 gives `P_τ[A_T ≤ 1] ≥ 0.434 · 0.59 > 0.256`. Combining `P_ν[B_T ≥ 1] ≥ 0.39` with `P_ν[A_T + V_T ≤ 2] ≥ 4.8 ε_{1/2}` via Lemma 5.4 gives `P_τ[B_T ≥ 1] ≥ 0.39 · 4.8 ε_{1/2} > 1.87 ε_{1/2}`.

Now apply Lemma 5.4 under `τ` conditioned on `A_T + B_T = 2` (equivalently `V_T = 1`), and set `s_k = P_τ[A_T = k | A_T + B_T = 2]` for `k ∈ {0, 1, 2}`. This yields `s_1 + s_2 ≥ 0.15 · 0.289 > 0.043` and `s_0 + s_1 ≥ 0.256 · 1.87 ε_{1/2} > 0.478 ε_{1/2}`. Because `(s_0, s_1, s_2)` is log-concave (`s_1² ≥ s_0 s_2`), whenever `s_1 ≤ α` and `s_1 ≤ β` (with `α = 0.043` and `β = 0.478 ε_{1/2}`) we have `(α - s_1)(β - s_1) ≤ s_2 s_0 ≤ s_1²`, hence `s_1 ≥ α β / (α + β) ≥ 0.47 ε_{1/2}` (for `ε_{1/2} ≤ 0.001`), and the same bound holds if `s_1 > min(α, β)`. Multiplying the four factors gives `P[e 2-1-1 happy] ≥ 0.498 · (0.2 ε_{1/2}) · 0.12 · (0.47 ε_{1/2}) = 0.005617 ε_{1/2}² ≥ 0.005 ε_{1/2}²`. Lemmas 5.23, 5.27, 5.25, and Theorem 5.28 are unchanged.

**Lean.** `MetricTSP.lemma_A_1` in `MetricTSP/TwoOneOne/LemmaA1.lean`, `MetricTSP.TwoOneOne.lemma_A_1_core` in `MetricTSP/TwoOneOne/LemmaA1Core.lean`, `MetricTSP.TwoOneOne.bs_prob_le_one_of_mean_le` in `MetricTSP/TwoOneOne/HoeffdingBounds.lean`, and `MetricTSP.TwoOneOne.logConcave_mid_of_asymm_bounds` in `MetricTSP/TwoOneOne/ExpBounds.lean`.

## 49. Lemma 5.23, the use of Lemma 2.21

**Kind.** Misprint.

**Where.** Appendix A, proof of Lemma 5.23, penultimate line.

**What is wrong.** From `E[U_T + (A_{-e})_T | f ∉ T, u, v, w tree] ≤ 1.91`, the proof invokes Lemma 2.21 to write `P[U_T + (A_{-e})_T ≤ 1] ≥ 0.49 P[U_T + (A_{-e})_T ≤ 1 | f ∉ T, u, v, w tree] ≥ 0.01`. Lemma 2.21 applies at `k = 1` (using `P[X ≤ 1] ≥ P[X = 1]`), but at `q = 1.91` it yields only `1.91 e^{-1.91} (1 - 1.91 / 2)^{0.91} ≈ 0.01682`, and multiplying by `0.49` gives `0.00824 < 0.01` (or `0.00714` at `q = 1.92` after correcting Equation (25), see "Equation (25), the upper bound on `x(A)` and `x(B)`").

**Fix.** Either replace `0.01` with `0.007`, which still exceeds `5 ε_{1/2} ≤ 0.005` for applying Lemma A.1, or replace Lemma 2.21 with Markov's inequality (`0.49 · (1 - 1.92 / 2) = 0.0196 ≥ 0.01`) or Hoeffding's Theorem 2.15 (`0.498 · (1 - (1.92 / 2)²) > 0.038 ≥ 0.01`, as in the formalization). No other step changes.

**Lean.** `MetricTSP.lemma_5_23` and `MetricTSP.lemma_5_23_of_balanced` in `MetricTSP/TwoOneOne/Lemma523.lean`, using `MetricTSP.TwoOneOne.bs_prob_le_one_of_mean_le` in `MetricTSP/TwoOneOne/HoeffdingBounds.lean`.

## 50. Lemma 5.24, a sign and the order of conditioning

**Kind.** Misprint.

**Where.** Appendix A, proof of Lemma 5.24, opening sentence and first displayed inequality.

**What is wrong.** The first displayed inequality writes `- P[C_T = 0]` instead of `- P[C_T ≥ 1]` (immediately substituting `2 ε_{1/1} + ε_η`, the upper bound on `P[C_T ≥ 1]`), and the next line writes `ε_{1/1} < 12 ε_{1/2}` instead of `12 ε_{1/1} ≤ ε_{1/2}`. In addition, the opening sentence writes "Condition `C_T` to be zero, `u, v` and `u ∪ v` be trees" without stating the evaluation order: conditioning on `u ∪ v` being a tree before `C_T = 0` can lose up to `x(C) / (1/2 - ε_{1/2} - 2 ε_η) > 0.33 ε_{1/2}` when `C ⊆ e`, leaving less than `0.22 ε_{1/2}`.

**Fix.** Replace `- P[C_T = 0]` by `- P[C_T ≥ 1]` and `ε_{1/1} < 12 ε_{1/2}` by `12 ε_{1/1} ≤ ε_{1/2}`, and evaluate the conditioning in the order `u, v` trees, then `C_T = 0` (losing at most `x(C) ≤ 2 ε_{1/1} + ε_η`), then `u ∪ v` tree (which only increases `P[(X ∪ Y)_T ≤ 2]` by negative association). No other step changes.

**Lean.** `MetricTSP.lemma_5_24` and `MetricTSP.lemma_5_24_of_balanced` in `MetricTSP/TwoOneOne/Lemma524.lean`.

## 51. Lemma 5.27, the case of large `Z_T`

**Kind.** Missing step.

**Where.** Appendix A, proof of Lemma 5.27, immediately after the claim bounding `E[Z_T | u, v, w trees]`.

**What is wrong.** The claim inside the proof of Lemma 5.27 establishes that `z = E[Z_T | u, v, w trees]` satisfies either `z ≤ 3 ε` or `z ≥ 1 - 3 ε`, where `Z = δ(u) ∩ δ(w)` and `ε = 20 ε_{1/2}`. The proof then treats only `z < 3 ε` and omits the second case in one sentence: "A similar proof shows `e, f` are 2-2-2 good when `E[Z_T | u, v, w trees] > 1 - 3 ε`." (The strict inequalities also omit the boundary values `z = 3 ε` and `z = 1 - 3 ε`.)

The second case is not parallel to the first and cannot be obtained by the same conditioning sequence. Conditioning on `Z_T = 0` fails because `P[Z_T = 0 | u, v, w trees] ≤ 3 ε` is tiny. Instead, one must condition on the upward tree-conditioning event `Z_T = 1` (that `u ∪ w` is a tree). Once `u ∪ w` and `u ∪ v` are both trees, acyclicity forces `f_T = 0` automatically (any edge of `f` between `v` and `w` would create a cycle through `u, v, w`), so the `f ∉ T` step and its marginal shift disappear. Finally, because `Z ⊆ U ∩ W` and `Z_T = 1`, we have `U_T = 1 + (U \ Z)_T`, so Equation (56) becomes `(U \ Z)_T + (A_{-e})_T = 1` and Corollary 2.19 must be applied at `k = 1` rather than `k = 2`. Lemma 5.27 itself still holds in this case.

**Fix.** Split on `z ≤ 3 ε` versus `z ≥ 1 - 3 ε`. When `z ≥ 1 - 3 ε`, condition in order on: (1) `u, v, w` being trees (probability at least `1 - 3 ε_η / 2`), (2) `u ∪ w` being a tree, equivalently `Z_T = 1` (probability `z ≥ 1 - 3 ε`), (3) `(C ∪ e(B))_T = 0` (probability at least `1 - 0.06 ε`, since `x(C ∪ e(B)) ≤ 2 ε_{1/1} + ε_η + ε_{1/2}`), and (4) `u ∪ v` being a tree, equivalently `e(A)_T = 1` (probability at least `0.487`). Let `ℰ'` be the conjunction of these four events. Then `P[ℰ'] ≥ 0.48`, `f_T = 0` holds on `ℰ'` by acyclicity, and `μ | ℰ'` is strongly Rayleigh (see "Lemma 5.27, the strongly Rayleigh property of the conditioned measure").

Let `A'' = A \ (e ∪ f)` and `B'' = B \ (e ∪ f)`. Tree conditionings only decrease marginals of outside edges (Lemma 2.23 and Fact 2.11), and step (3) increases them by at most `0.06 ε`, so `E[A''_T | ℰ'], E[B''_T | ℰ'] ≤ 0.51`, and Markov's inequality gives `P[B''_T = 0 | ℰ'] ≥ 0.49`. Before step (4) the cumulative probability is at least `0.987`, and after step (4) it is at least `0.48`. Equation (56) therefore gives `(U \ Z)_T + (A \ e)_T = 1` with probability at least `1 - 1.02 ε` before step (4) and `(U \ Z)_T + A''_T = 1` with probability at least `1 - 2.1 ε` after step (4). Applying Corollary 2.19 at `k = 1` before and after step (4) bounds the drop in `E[A''_T]` and yields `E[A''_T | ℰ'] ≥ 0.33`.

Conditioning further on `B''_T = 0` gives `E[A''_T | ℰ', B''_T = 0] ∈ [0.33, 1.02]` (by negative association and Fact 2.12), so Lemma 2.21 gives `P[A''_T = 1 | ℰ', B''_T = 0] ≥ 0.33 e^{-0.33} ≥ 0.237`. On `{ℰ', B''_T = 0, A''_T = 1}`, if both events in Equation (56) also hold, then `U_T = 1`, `W_T = 2`, `A_T = 2`, `B_T = 0`, `C_T = 0`, and `u, v, w` are trees, making `e, f` 2-2-2 happy. By an unconditional union bound with Equation (56), `P[e, f 2-2-2 happy] ≥ 0.48 · 0.49 · 0.237 - 2 ε ≥ 0.0477 ≥ 0.01` (for `ε = 20 ε_{1/2} ≤ 0.004`). Theorem 5.28 and all later results are unchanged.

**Lean.** `MetricTSP.TwoOneOne.lemma_5_27_case_large_z` in `MetricTSP/TwoOneOne/Lemma527LargeZ.lean`, `MetricTSP.TwoOneOne.lemma_5_27_finish` in `MetricTSP/TwoOneOne/Lemma527SmallZ.lean`, and `MetricTSP.lemma_5_27` in `MetricTSP/TwoOneOne/Lemma527.lean`.

## 52. Lemma 5.27, the strongly Rayleigh property of the conditioned measure

**Kind.** Proof gap.

**Where.** Appendix A, proof of Lemma 5.27, immediately after Equation (57).

**What is wrong.** After defining the conditioning event `ℰ` (`u, v, w` trees, `Z_T = 0`, `C_T = 0`, `e(B), f ∉ T`, and `e(A) ∈ T`), the proof asserts: "Moreover, since all of these conditionings correspond to upward/downward events, `μ | ℰ` is strongly Rayleigh." This justification is false: conditioning a strongly Rayleigh distribution on an upward or downward event does not preserve the strongly Rayleigh property in general.

For a minimal counterexample, let `μ` be the uniform distribution on all `8` subsets of `{1, 2, 3}` (three independent fair coins, which is strongly Rayleigh). Conditioning on the upward event `{|S| ≥ 1}` gives the generating polynomial `g(z_1, z_2, z_3) = (1/7)((1 + z_1)(1 + z_2)(1 + z_3) - 1)`. Setting `z_1 = z_2 = z_3 = z` yields `g(z, z, z) = (1/7) z (z² + 3 z + 3)`, which vanishes at `z = (-3 + i √3) / 2` with imaginary part `√3 / 2 > 0`. Thus `μ | {|S| ≥ 1}` is not strongly Rayleigh. Likewise, conditioning on the downward event `{|S| ≤ 2}` gives diagonal polynomial `(1/7)(1 + 3 z + 3 z²)`, which vanishes at `z = (-3 + i √3) / 6` with imaginary part `√3 / 6 > 0`. The conclusion that `μ | ℰ` is strongly Rayleigh itself still holds.

**Fix.** Justify the strongly Rayleigh property of `μ | ℰ` using the two closure operations of Section 2.4 for `λ`-uniform (and limit) spanning tree distributions: tree conditioning and deleting individual edges (`g ∉ T`). In `ℰ`, conditioning on `u, v, w` being trees is iterated tree conditioning (Fact 2.8). Conditioning on `Z_T = 0`, `C_T = 0`, `e(B)_T = 0`, and `f_T = 0` is iterated edge deletion `g ∉ T` for every `g ∈ Z ∪ C ∪ e(B) ∪ f`. Once `u, v` are trees and `(e ∩ (C ∪ B))_T = 0`, the remaining condition `e(A)_T = 1` is equivalent to `u ∪ v` being a tree, which is again tree conditioning. The same justification applies to `ℰ'` in "Lemma 5.27, the case of large `Z_T`". No later step or result changes.

**Lean.** `MetricTSP.TwoOneOne.sr_cond_three_trees`, `MetricTSP.TwoOneOne.sr_cond_isTreeOn`, and `MetricTSP.TwoOneOne.sr_cond_card_zero_spanningTree` in `MetricTSP/TwoOneOne/SRCond.lean`, applied in `MetricTSP.TwoOneOne.lemma_5_27_case_small_z` (`MetricTSP/TwoOneOne/Lemma527SmallZ.lean`) and `MetricTSP.TwoOneOne.lemma_5_27_case_large_z` (`MetricTSP/TwoOneOne/Lemma527LargeZ.lean`).

## 53. Lemma 5.27, the bound on `P[(B ∖ f)_T = 0 | ℰ]`

**Kind.** Proof gap.

**Where.** Appendix A, proof of Lemma 5.27, Equation (59) and the concluding paragraph.

**What is wrong.** Two errors break the final calculation in Case 1 (`z ≤ 3 ε`). First, after Equation (59) bounds `E[(B_{-f})_T | ℰ] ≤ 0.66`, the proof cites Lemma 2.21 and writes `P[ℰ, (A_{-e})_T = 1, (B_{-f})_T = 0] ≥ (0.22)(0.39)(0.23) ≥ 0.019`, using `P[(B_{-f})_T = 0 | ℰ] ≥ 0.39`. However, no bound on a Bernoulli sum `X` with mean at most `0.66` can exceed `0.34`: a single `Bernoulli(0.66)` random variable is a valid Bernoulli sum with `P[X = 0] = 0.34 < 0.39`. Both Markov's inequality and Hoeffding's Theorem 2.15 give at most `0.34`, and Lemma 2.21 at `k = 0, p = 0.66` gives only `e^{-0.66} (0.34)^{0.66} ≈ 0.254`. Replacing `0.39` by `0.34` with the paper's `P[ℰ] ≥ 0.22` and `ε = 20 ε_{1/2} = 0.004` (at `ε_{1/2} = 0.0002`) leaves even an unconditional union bound with Equation (56) at `0.22 · 0.34 · 0.237 - 2 ε = 0.0097276 < 0.01`, failing to establish Lemma 5.27.

Second, the last three displays divide by `P[ℰ]` twice and drop a factor of `5`. Equation (58) (`P[· = 2 | ℰ] ≥ 1 - 5 ε`) already divided Equation (56)'s error `ε` by `P[ℰ] ≥ 1/5`, yet the proof divides `5 ε` a second time by the unconditional probability `P[ℰ, (A_{-e})_T = 1, (B_{-f})_T = 0] ≥ 0.019`, writing `1 - 5 ε / 0.019` (which is `-0.0526 < 0` at `ε = 0.004`). It then writes `1 - ε / 0.009` for the union bound instead of `1 - 10 ε / 0.019 ≈ -1.105`. (Equation (59) also writes `3 ε_η` for the marginal increase from `Z_T = 0`, which is actually up to `3 ε`.) Lemma 5.27 itself still holds.

**Fix.** Track the cumulative conditioning probabilities at each stage instead of using `P[ℰ] ≥ 1/5` throughout, and finish with an unconditional union bound against Equation (56). Let `A'' = A \ (e ∪ f)` and `B'' = B \ (e ∪ f)`, and condition in four stages:
1. Under `μ_1 = (μ | u, v, w trees)`, the conditioning event has probability at least `1 - 3 ε_η / 2`.
2. Under `μ_2 = (μ_1 | (Z ∪ C ∪ e(B))_T = 0)`, the cumulative probability is at least `(1 - 3 ε_η / 2)(1 - 3.06 ε) ≥ 0.987`. Equation (56) therefore gives `P_{μ_2}[(W \ Z)_T + B''_T = 2] ≥ 1 - ε / 0.987 ≥ 1 - 1.02 ε`, and Corollary 2.19 (`k = 2`) yields `E_{μ_2}[(W \ Z)_T + B''_T] ≥ 2 - 2.04 ε`.
3. Under `μ_3 = (μ_2 | f_T = 0)`, the cumulative probability is at least `0.481`. Equation (56) gives `P_{μ_3}[(W \ Z)_T + B''_T = 2] ≥ 1 - ε / 0.481 ≥ 1 - 2.1 ε`, and Corollary 2.19 (`k = 2`) yields `E_{μ_3}[(W \ Z)_T + B''_T] ≤ 2 + 10.5 ε`. Since `f_T = 0` only increases `E[(W \ Z)_T]`, it increases `E[B''_T]` by at most `(10.5 + 2.04) ε = 12.54 ε` (instead of `35 ε`).
4. Under `μ_4 = (μ_3 | u ∪ v tree) = μ | ℰ`, the cumulative probability is `P[ℰ] ≥ 0.24`, and tree conditioning only decreases `E[B''_T]`.

Combining the increases from steps (2) and (3) gives `E[B''_T | ℰ] ≤ 0.57`, so Markov's inequality yields `P[B''_T = 0 | ℰ] ≥ 1 - 0.57 = 0.43`. Applying the same staged Corollary 2.19 bounds to `(U \ Z)_T + A''_T` gives `0.33 ≤ E[A''_T | ℰ] ≤ 0.58`, so `E[A''_T | ℰ, B''_T = 0] ∈ [0.33, 1.15] ⊆ [0.33, 1.32]` and Lemma 2.21 yields `P[A''_T = 1 | ℰ, B''_T = 0] ≥ 0.237`. Hence `P[ℰ, B''_T = 0, A''_T = 1] ≥ 0.24 · 0.43 · 0.237`. An unconditional union bound with Equation (56) avoids dividing by `P[ℰ]` twice and gives
`P[e, f 2-2-2 happy] ≥ 0.24 · 0.43 · 0.237 - 2 ε = 0.0164584 ≥ 0.01`
(at `ε ≤ 0.004`). Theorem 5.28 and all later results are unchanged.

**Lean.** `MetricTSP.TwoOneOne.lemma_5_27_case_small_z`, `MetricTSP.TwoOneOne.lemma_5_27_finish`, and `MetricTSP.TwoOneOne.sr_expect_bounds_of_prob_eq` in `MetricTSP/TwoOneOne/Lemma527SmallZ.lean`, and `MetricTSP.lemma_5_27` in `MetricTSP/TwoOneOne/Lemma527.lean`.
