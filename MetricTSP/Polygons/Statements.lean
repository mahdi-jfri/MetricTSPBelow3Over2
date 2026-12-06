module

public import MetricTSP.Polygons.Setting
public import MetricTSP.Polygons.Happy
public import MetricTSP.Hierarchy.Defs
public import MetricTSP.Basic.SpanningTrees
public import MetricTSP.Overview.MainTechnical

/-!
# Statements of Theorems 4.2, 4.6, 4.24, and 4.33 (Sections 4.1, 4.2, 4.4, and 4.5)

This file states the four main theorems of Section 4 as `Prop`s:

* `Theorem_4_2_Statement` (`thm:cutsbothsides`, Section 4.1): for any spanning tree distribution
  `μ` on `(V, E)` with marginals `x`, `0 ≤ η < 1/100`, and `β > 0`, there is a nonnegative slack
  vector `s*` on `E*` (as a function of `T ∼ μ`) with `E[s*_{e*}] ≤ 37 η β` that rescues every
  odd `η`-near minimum cut of `z` crossed on both sides against any `s ≥ -x β`.
* `Theorem_4_6_Statement` (`lem:beforetechnicalthm`, Section 4.2): for the max-entropy distribution
  `μ` on `(V, E)` with marginals `x`, `0 < η ≤ 10⁻¹²`, and `β > 0`, there are a set of good edges
  `E_g ⊆ E \ δ({u₀, v₀})` and slack vectors `s`, `s*` (as functions of `T ∼ μ`) satisfying
  (i)–(iv).
* `Theorem_4_24_Statement` (`thm:crossed-one-side`, Section 4.4): for a polygon `poly : Polygon P η`
  with `η < 1/100`, any spanning tree distribution `μ` on `(V, E)` with marginals `x`, and `β > 0`,
  there is a nonnegative slack vector `s*` on `E*` supported in expectation on the interior OPT
  edges `e₂*, …, e_{m-1}*` (`E[s*_{e_i*}] ≤ 181 η β`, `E[s*_{e*}] = 0` otherwise) rescuing relevant
  cuts `S ∈ 𝒞'` (unconditionally when neither leftmost nor rightmost, under `IsLeftHappy` when
  leftmost, and under `IsRightHappy` when rightmost).
* `Theorem_4_33_Statement` (`thm:payment-main`, Section 4.5): for a feasible Held–Karp solution
  `x₀` with `x₀_{(u₀, v₀)} = 1`, a hierarchy `H : Hierarchy x₀ u₀ v₀ ε_η` with `ε_η ≤ 10⁻¹⁰`,
  `β > 0`, and the max-entropy spanning tree distribution `μ` on `(V, H.E)` with marginals `x₀`,
  there exist good edges `E_g` and slack vector `s` satisfying (i)–(v).

How these statements read the paper's words (matching `Theorem_3_1_Statement`):

* "`s : E₀ → ℝ` and `s* : E* → ℝ≥0` (as functions of `T ∼ μ`)": functions `s T e` and `s* T e` of
  the tree `T` and edge `e`. Only values on `E` and `E*` matter (the cuts considered avoid `u₀`
  and `v₀`, so `e₀ ∉ δ(S)`), and pointwise properties are asked for every `T` in the support of
  `μ` (`μ T ≠ 0`), i.e., with probability `1`.
* "`η`-near minimum cut `S` w.r.t. `z`": `P.IsZNearMinCut η S`, which requires `S.Nonempty`,
  `P.u₀ ∉ S`, `P.v₀ ∉ S`, and `IsNearMinCut P.Ez P.z η S` (Section 2.1 convention; for `S = ∅`
  cut size is `0`, which is even in (ii) and would make (iv) false).
* "`η < 1/100`" in Theorem 4.2: with `0 ≤ η` (left implicit in the paper; `s* ≥ 0` and
  `E[s*_{e*}] ≤ 37 η β` require `η ≥ 0`).
* "`η ≤ 10⁻¹²`" in Theorem 4.6: with `0 < η`, as in `Theorem_3_1_Statement`.
* "`ε_P`" in Theorem 4.6 (iii): uses `epsP = 3.12 · 10⁻¹⁶` from `MainTechnical.lean` (the lower
  bound of (`eq:epsP`), which is weaker than the exact value and suffices for Theorem 3.1).
* "crossed on (at most) one side" in Theorem 4.6 (iv): `P.CrossedOnAtMostOneSide η S`, with
  `S ≠ univ \ {P.u₀, P.v₀}` (since `E_g ⊆ E \ δ({u₀, v₀})` is disjoint from `δ(V \ {u₀, v₀})`).
-/

@[expose] public section

namespace MetricTSP

open Finset

/-- **Theorem 4.2** (`thm:cutsbothsides`, Section 4.1), the statement:

> Given OPT TSP tour with set of edges `E*`, and a feasible LP solution `x⁰` of the Held–Karp LP
> with support `E₀ = E ∪ {e₀}` and let `x` be `x⁰` restricted to `E`. For *any* distribution `μ`
> of spanning trees with marginals `x` and `β > 0`, if `η < 1/100`, then there is a random vector
> `s* : E* → ℝ≥0` (the randomness in `s*` depends exclusively on `T ∼ μ`) such that
> * For any vector `s : E → ℝ` where `s_e ≥ -x_e β` for all `e` and for any `η`-near minimum cut
>   `S` w.r.t. `z = (x + OPT)/2` crossed on both sides where `δ(S)_T` is odd, we have
>   `s(δ(S)) + s*(δ(S)) ≥ 0`;
> * For any `e* ∈ E*`, `E[s*_{e*}] ≤ 37 η β`.

Here `0 ≤ η` is added explicitly (implicit in the paper, as `s* ≥ 0` requires `η ≥ 0`). -/
def Theorem_4_2_Statement : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (P : PolygonSetting V)
    (μ : Finset (Sym2 V) → ℝ) (η β : ℝ),
    IsSpanningTreeDist P.E μ → HasMarginals μ P.E P.x →
    0 ≤ η → η < 1 / 100 → 0 < β →
    ∃ sstar : Finset (Sym2 V) → Sym2 V → ℝ,
      (∀ T, μ T ≠ 0 → ∀ e ∈ P.Eopt, 0 ≤ sstar T e) ∧
      (∀ T, μ T ≠ 0 → ∀ s : Sym2 V → ℝ, (∀ e ∈ P.E, -(P.x e * β) ≤ s e) →
        ∀ S : Finset V, P.IsZNearMinCut η S → P.CrossedOnBothSides η S →
          Odd (cut P.E S ∩ T).card →
          0 ≤ ∑ e ∈ cut P.E S, s e + ∑ e ∈ cut P.Eopt S, sstar T e) ∧
      (∀ e ∈ P.Eopt, expect μ (fun T => sstar T e) ≤ 37 * η * β)

/-- **Theorem 4.6** (`lem:beforetechnicalthm`, Section 4.2), the statement:

> Let `x⁰` be a feasible solution of the Held–Karp LP with support `E₀ = E ∪ {e₀}` and `x` be `x⁰`
> restricted to `E`. Let `μ` be the max entropy distribution with marginals `x`. For
> `η ≤ 10⁻¹²`, `β > 0`, there is a set `E_g ⊂ E \ δ({u₀, v₀})` of *good* edges and two functions
> `s : E₀ → ℝ` and `s* : E* → ℝ≥0` (as functions of `T ∼ μ`) such that
> (i) For each edge `e ∈ E_g`, `s_e ≥ -x_e β` and for any `e ∈ E \ E_g`, `s_e = 0`.
> (ii) For each `η`-near-min-cut `S` w.r.t. `z`, if `δ(S)_T` is odd, then
>     `s(δ(S)) + s*(δ(S)) ≥ 0`.
> (iii) We have `E[s_e] ≤ -ε_P β x_e` for all edges `e ∈ E_g` and `E[s*_{e*}] ≤ 218 η β` for all
>     OPT edges `e* ∈ E*`, for `ε_P` defined in (`eq:epsP`).
> (iv) For every `η`-near minimum cut `S` of `z` crossed on (at most) one side such that
>     `S ≠ V \ {u₀, v₀}`, `x(δ(S) ∩ E_g) ≥ 3/4`.

Here `0 < η` is explicit (as in `Theorem_3_1_Statement`), `epsP = 3.12 · 10⁻¹⁶` stands for the
lower bound on `ε_P` from (`eq:epsP`), and `S` ranges over `P.IsZNearMinCut η S`. -/
def Theorem_4_6_Statement : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (P : PolygonSetting V)
    (μ : Finset (Sym2 V) → ℝ) (η β : ℝ),
    IsMaxEntropyDist P.E P.x μ →
    0 < η → η ≤ 1 / 10 ^ 12 → 0 < β →
    ∃ (Eg : Finset (Sym2 V)) (s sstar : Finset (Sym2 V) → Sym2 V → ℝ),
      Eg ⊆ P.E \ cut P.E {P.u₀, P.v₀} ∧
      (∀ T, μ T ≠ 0 → ∀ e ∈ Eg, -(P.x e * β) ≤ s T e) ∧
      (∀ T, μ T ≠ 0 → ∀ e ∈ P.E \ Eg, s T e = 0) ∧
      (∀ T, μ T ≠ 0 → ∀ e ∈ P.Eopt, 0 ≤ sstar T e) ∧
      (∀ T, μ T ≠ 0 → ∀ S : Finset V, P.IsZNearMinCut η S →
        Odd (cut P.E S ∩ T).card →
        0 ≤ ∑ e ∈ cut P.E S, s T e + ∑ e ∈ cut P.Eopt S, sstar T e) ∧
      (∀ e ∈ Eg, expect μ (fun T => s T e) ≤ -(epsP * β * P.x e)) ∧
      (∀ e ∈ P.Eopt, expect μ (fun T => sstar T e) ≤ 218 * η * β) ∧
      (∀ S : Finset V, P.IsZNearMinCut η S → P.CrossedOnAtMostOneSide η S →
        S ≠ univ \ {P.u₀, P.v₀} →
        (3 / 4 : ℝ) ≤ ∑ e ∈ cut P.E S ∩ Eg, P.x e)

/-- **Theorem 4.24** (`thm:crossed-one-side`, Section 4.4, `polygons.tex:799–812`), the statement:

> Let `G = (V, E, x)` for `x` be an LP solution and `z = (x + OPT) / 2`.
> For a connected component `𝒞` of near minimum cuts of `z`, let `u` be the polygon with atoms
> `a₀, a₁, …, a_{m-1}` with polygon partition `A, B, C`.
> For `μ` an arbitrary distribution of spanning trees with marginals `x`, `β > 0`, there is a
> random vector `s* : E* → ℝ≥0` (as a function of `T ∼ μ`) such that for any vector `s : E → ℝ`
> where `s_e ≥ -β x_e` for all `e ∈ E` the following holds:
> * If `u` is happy then, for any cut `S ∈ 𝒞'` if `δ(S)_T` is odd then we have
>   `s(δ(S)) + s*(δ(S)) ≥ 0`,
> * For any `S ∈ 𝒞'` that is not a rightmost/leftmost cut or rightmost/leftmost atom, if
>   `δ(S)_T` is odd, then we have `s(δ(S)) + s*(δ(S)) ≥ 0`.
> * For all OPT edges `e₂*, …, e_{m-1}*` with respect to the above polygon,
>   `E[s*_{e_i*}] ≤ 181 η β`. `E[s*_{e*}] = 0` for all other OPT edges.

How this statement reads the paper's words:
* "with probability 1" (pointwise bounds on `s*`): asked for every `T` in the support of `μ`
  (`μ T ≠ 0`).
* "OPT edges `e₂*, …, e_{m-1}*`": `poly.interiorOptEdges`; "all other OPT edges":
  `P.Eopt \ poly.interiorOptEdges`.
* `0 ≤ η` is already implied by `poly : Polygon P η` (`poly.η_nonneg`).

Departure from the paper:
1. The printed statement omits `η < 1 / 100`, which its proof uses (`polygons.tex:962`, and without
   which the step `-(2 + 2η)β + 2.05β ≥ 0` fails when `η > 1 / 40`). See `corrections/paper.md`,
   "Theorem 4.24, the hypothesis `η < 1/100`".
2. The first bullet in `polygons.tex:806` asks only that `u` is happy, whereas the proof of
   Theorem 4.6 (`polygons.tex:1135`, Type 4) invokes Theorem 4.24 when `u` is only left-happy (for
   leftmost cuts and atoms) or right-happy (for rightmost cuts and atoms), and the proof of
   Theorem 4.24 (`polygons.tex:965–966`) already establishes this stronger left-happy /
   right-happy form. We state the two bullets uniformly via
   `(poly.IsLeftmost S → poly.IsLeftHappy T)` and `(poly.IsRightmost S → poly.IsRightHappy T)`:
   for cuts neither leftmost nor rightmost both antecedents are false, for leftmost cuts and atoms
   only `IsLeftHappy` is needed, for rightmost cuts and atoms only `IsRightHappy` is needed, and
   `IsHappy` implies both. See `corrections/paper.md`, "Theorem 4.24, left-happy and right-happy
   cuts". -/
def Theorem_4_24_Statement : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (P : PolygonSetting V)
    (η β : ℝ) (poly : Polygon P η) (μ : Finset (Sym2 V) → ℝ),
    IsSpanningTreeDist P.E μ → HasMarginals μ P.E P.x →
    η < 1 / 100 → 0 < β →
    ∃ sstar : Finset (Sym2 V) → Sym2 V → ℝ,
      (∀ T, μ T ≠ 0 → ∀ e ∈ P.Eopt, 0 ≤ sstar T e) ∧
      (∀ T, μ T ≠ 0 → ∀ s : Sym2 V → ℝ, (∀ e ∈ P.E, -(P.x e * β) ≤ s e) →
        ∀ S ∈ poly.relevantCuts, Odd (cut P.E S ∩ T).card →
          (poly.IsLeftmost S → poly.IsLeftHappy T) →
          (poly.IsRightmost S → poly.IsRightHappy T) →
          0 ≤ ∑ e ∈ cut P.E S, s e + ∑ e ∈ cut P.Eopt S, sstar T e) ∧
      (∀ e ∈ poly.interiorOptEdges, expect μ (fun T => sstar T e) ≤ 181 * η * β) ∧
      (∀ e ∈ P.Eopt \ poly.interiorOptEdges, expect μ (fun T => sstar T e) = 0)

/-- **Theorem 4.33** (`thm:payment-main`, "Main Payment Theorem", Section 4.5,
`polygons.tex:1027–1046`), the statement:

> For an LP solution `x⁰` and `x` be `x⁰` restricted to `E` and a hierarchy `ℋ` for some
> `ε_η ≤ 10⁻¹⁰` and any `β > 0`, the maximum entropy distribution `μ` with marginals `x` satisfies
> the following:
> i) There is a set of *good* edges `E_g ⊆ E \ δ({u₀, v₀})` such that any bottom edge `e` is in
>    `E_g` and for any (non-root) `S ∈ ℋ` such that `p(S)` is a degree cut, we have
>    `x(E_g ∩ δ(S)) ≥ 3/4`.
> ii) There is a random vector `s : E_g → ℝ` (as a function of `T ∼ μ`) such that for all `e`,
>    `s_e ≥ -x_e β` (with probability 1), and
> iii) If a polygon cut `u` with polygon partition `A, B, C` is not left happy, then for any set
>    `F ⊆ E` with `p(e) = u` for all `e ∈ F` and `x(F) ≥ 1 - ε_η/2`, we have
>    `s(A) + s(F) + s^-(C) ≥ 0`, where `s^-(C) = ∑_{e ∈ C} min{s_e, 0}`.
>    A similar inequality holds if `u` is not right happy.
> iv) For every cut `S ∈ ℋ` such that `p(S)` is not a polygon cut, if `δ(S)_T` is odd, then
>    `s(δ(S)) ≥ 0`.
> v) For a good edge `e ∈ E_g`, `E[s_e] ≤ -ε_P β x_e` (see (`eq:epsP`) for definition of `ε_P`).

How this statement reads the paper's words:
* "`x⁰` is an LP solution" with `e₀ = (u₀, v₀)`: `IsHeldKarpFeasible x₀`, `u₀ ≠ v₀`, and
  `x₀ s(u₀, v₀) = 1`; `H.E = supportEdges x₀ \ {s(u₀, v₀)}`, and `x₀` agrees with `x` on `H.E`.
* "random vector `s : E_g → ℝ`" (ii): a function `s : Finset (Sym2 V) → Sym2 V → ℝ` extended by `0`
  on `H.E \ Eg` (matching `payment.tex:109` and Theorem 4.6 (i)); "with probability 1" means for
  all `T` with `μ T ≠ 0`.
* "`F ⊆ E` with `p(e) = u` for all `e ∈ F`" (iii): equivalently `F ⊆ H.edgesAcross u`, since
  `u ∈ H.polygonCuts` is nonempty and avoids `u₀, v₀`.
* "For every cut `S ∈ ℋ` such that `p(S)` is not a polygon cut" (iv): for every non-root
  `S ∈ H.cuts` whose parent `H.parent S` is a degree cut (matching `payment.tex:121`; for the root
  cut `H.root`, `δ(H.root)_T = 2` on the support of `μ` and is never odd).
* "`ε_P`" (v): `epsP = 3.12 · 10⁻¹⁶` (`MetricTSP/Overview/MainTechnical.lean`, the lower bound of
  (`eq:epsP`)). -/
def Theorem_4_33_Statement : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (x₀ : Sym2 V → ℝ) (u₀ v₀ : V)
    (ε_η β : ℝ) (H : Hierarchy x₀ u₀ v₀ ε_η) (μ : Finset (Sym2 V) → ℝ),
    IsHeldKarpFeasible x₀ → u₀ ≠ v₀ → x₀ s(u₀, v₀) = 1 →
    ε_η ≤ 1 / 10 ^ 10 → 0 < β → IsMaxEntropyDist H.E x₀ μ →
    ∃ (Eg : Finset (Sym2 V)) (s : Finset (Sym2 V) → Sym2 V → ℝ),
      Eg ⊆ H.E \ cut H.E {u₀, v₀} ∧
      (∀ e, H.IsBottomEdge e → e ∈ Eg) ∧
      (∀ S ∈ H.cuts, S ≠ H.root → H.IsDegreeCut (H.parent S) →
        (3 / 4 : ℝ) ≤ ∑ e ∈ cut H.E S ∩ Eg, x₀ e) ∧
      (∀ T, μ T ≠ 0 → ∀ e ∈ Eg, -(x₀ e * β) ≤ s T e) ∧
      (∀ T, μ T ≠ 0 → ∀ e ∈ H.E \ Eg, s T e = 0) ∧
      (∀ T, μ T ≠ 0 → ∀ u ∈ H.polygonCuts, ∀ F ⊆ H.edgesAcross u,
        (1 : ℝ) - ε_η / 2 ≤ ∑ e ∈ F, x₀ e →
        (¬ H.IsLeftHappy u T →
          0 ≤ ∑ e ∈ H.polyA u, s T e + ∑ e ∈ F, s T e + ∑ e ∈ H.polyC u, min (s T e) 0) ∧
        (¬ H.IsRightHappy u T →
          0 ≤ ∑ e ∈ H.polyB u, s T e + ∑ e ∈ F, s T e + ∑ e ∈ H.polyC u, min (s T e) 0)) ∧
      (∀ T, μ T ≠ 0 → ∀ S ∈ H.cuts, S ≠ H.root → H.IsDegreeCut (H.parent S) →
        Odd (cut H.E S ∩ T).card → 0 ≤ ∑ e ∈ cut H.E S, s T e) ∧
      (∀ e ∈ Eg, expect μ (fun T => s T e) ≤ -(epsP * β * x₀ e))

end MetricTSP
