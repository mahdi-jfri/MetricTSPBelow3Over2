module

public import MetricTSP.Basic.Tours
public import MetricTSP.Basic.SpanningTrees

/-!
# The statement of the Main Technical Theorem (Theorem 3.1)

Section 3 of the paper reduces Theorem 1.1 to Theorem 3.1 (`thm:maintechnical`), which
Sections 4 to 7 prove. This file states Theorem 3.1 as a `Prop`, `Theorem_3_1_Statement`, so
that the proof of Theorem 1.1 can take it as a hypothesis while its proof is being written.

The setting (Section 1.1 and the start of Section 4): `x⁰` is a feasible solution of the
Held–Karp relaxation with an edge `e₀ = {u₀, v₀}` such that `x⁰_{e₀} = 1`; its support is
`E₀ = E ∪ {e₀}`, and `x` is `x⁰` restricted to `E`. `OPT` is a Hamiltonian cycle with edge set
`E*` that visits `u₀` and `v₀` consecutively, so `e₀ ∈ E*`, and `z = (x + OPT)/2`, where `OPT`
also denotes the indicator vector of `E*` (`zVector`). The paper takes `OPT` to be a tour of
least cost; Theorem 3.1 does not mention costs, and its statement here holds for every such
Hamiltonian cycle.

How the statement reads the paper's words:
* "`s : E₀ → ℝ` and `s* : E* → ℝ≥0` (as functions of `T ∼ μ`)": functions `s T e` and
  `s* T e` of the tree `T` and the edge `e`. Only the values on `E` and `E*` matter, and the
  properties are asked for the trees that `μ` can sample (`μ T ≠ 0`), that is, with probability
  `1`.
* "each `η`-near-min-cut `S` of `z`": a set `S` with `u₀, v₀ ∉ S` (the convention of
  Section 2.1) and `z(δ(S)) ≤ 2 + η`, where `δ(S)` is taken in the complete graph. For such `S`
  the edge `e₀` is not in `δ(S)`, so `s(δ(S))` is a sum over `δ(S) ∩ E`, and `δ(S)_T` is
  `|δ(S) ∩ T|`.
* "`η ≤ 10⁻¹²`": with `η > 0`, as in every use.
* "`ε_P = 3.12 · 10⁻¹⁶` (defined in (`eq:epsP`))": the paper defines `ε_P` in (`eq:epsP`) and
  bounds it below by `3.12 · 10⁻¹⁶`; the statement uses the bound (`epsP`), which is weaker.
-/

@[expose] public section

namespace MetricTSP

open Finset

/-- The constant `ε_P = 3.12 · 10⁻¹⁶` of Theorem 3.1 (the lower bound of (`eq:epsP`)). -/
noncomputable def epsP : ℝ := 312 / 10 ^ 18

/-- The vector `z = (x + OPT)/2` of Theorem 3.1, where `OPT` is the indicator vector of the
edge set `E*` of the tour. -/
noncomputable def zVector {V : Type*} [DecidableEq V] (x : Sym2 V → ℝ) (Estar : Finset (Sym2 V)) :
    Sym2 V → ℝ :=
  fun e => (x e + if e ∈ Estar then 1 else 0) / 2

/-- **Theorem 3.1** (`thm:maintechnical`, Main Technical Theorem), the statement:

> Let `x⁰` be a solution of the Held–Karp relaxation with support `E₀ = E ∪ {e₀}`, and `x` be
> `x⁰` restricted to `E`. Let `z := (x + OPT)/2`, `η ≤ 10⁻¹²`, `β > 0`, and let `μ` be the
> max-entropy distribution with marginals `x`. Also, let `E*` denote the support of `OPT`. There
> are two functions `s : E₀ → ℝ` and `s* : E* → ℝ≥0` (as functions of `T ∼ μ`), such that
> i) For each edge `e ∈ E`, `s_e ≥ -x_e β`.
> ii) For each `η`-near-min-cut `S` of `z`, if `δ(S)_T` is odd, then
>     `s(δ(S)) + s*(δ(S)) ≥ 0`.
> iii) For every `OPT` edge `e*`, `E[s*_{e*}] ≤ 218 η β` and for every LP edge `e ≠ e₀`,
>     `E[s_e] ≤ -(1/3) x_e ε_P β` for `ε_P = 3.12 · 10⁻¹⁶`.

Here `E = supportEdges x0 \ {e₀}`, and the vector `x` is `x0` itself, used only on `E`. In the
proof of Theorem 1.1 (`overview.tex:64`), property (i) is misprinted without the minus sign as
`s_e ≥ x_e β`; the statement here uses `-(x0 e * β) ≤ s T e`. See `corrections/paper.md`,
"Theorem 1.1, the sign in property (i)". -/
def Theorem_3_1_Statement : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (x0 : Sym2 V → ℝ) (u₀ v₀ : V)
    (Estar : Finset (Sym2 V)) (μ : Finset (Sym2 V) → ℝ) (η β : ℝ),
    IsHeldKarpFeasible x0 → u₀ ≠ v₀ → x0 s(u₀, v₀) = 1 →
    IsHamiltonianCycle Estar → s(u₀, v₀) ∈ Estar →
    IsMaxEntropyDist (supportEdges x0 \ {s(u₀, v₀)}) x0 μ →
    0 < η → η ≤ 1 / 10 ^ 12 → 0 < β →
    ∃ s sstar : Finset (Sym2 V) → Sym2 V → ℝ,
      (∀ T, μ T ≠ 0 → ∀ e ∈ supportEdges x0 \ {s(u₀, v₀)}, -(x0 e * β) ≤ s T e) ∧
      (∀ T, μ T ≠ 0 → ∀ e ∈ Estar, 0 ≤ sstar T e) ∧
      (∀ T, μ T ≠ 0 → ∀ S : Finset V, u₀ ∉ S → v₀ ∉ S →
        IsNearMinCut (completeEdges V) (zVector x0 Estar) η S →
        Odd (cut (supportEdges x0 \ {s(u₀, v₀)}) S ∩ T).card →
        0 ≤ ∑ e ∈ cut (supportEdges x0 \ {s(u₀, v₀)}) S, s T e +
          ∑ e ∈ cut Estar S, sstar T e) ∧
      (∀ e ∈ Estar, expect μ (fun T => sstar T e) ≤ 218 * η * β) ∧
      (∀ e ∈ supportEdges x0 \ {s(u₀, v₀)},
        expect μ (fun T => s T e) ≤ -(1 / 3) * x0 e * epsP * β)

end MetricTSP
