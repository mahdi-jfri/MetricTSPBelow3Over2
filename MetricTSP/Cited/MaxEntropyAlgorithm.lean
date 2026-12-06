module

public import MetricTSP.Basic.Polytopes
public import MetricTSP.Basic.SpanningTrees
public import MetricTSP.Algorithm.Edges
public import MetricTSP.Tour.Split
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Rat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import MetricTSP.Prelim.Polyhedral
import MetricTSP.Cited.StronglyRayleigh
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Cited interfaces for computing `λ` (`[AGMOS10, Theorem 5.2]` and `[SV19, Theorem 10]`)

This file states the two cited results used by the second step of Algorithm 1 (computing weights
`λ` whose `λ`-uniform spanning tree distribution `μ_λ` is close to the maximum entropy distribution
`μ` with marginals `x`, `introduction.tex:48–62` and `overview.tex:78–86`):

* `AGMOS_Theorem_5_2_Statement`: `[AGMOS10, Theorem 5.2]` (A. Asadpour, M. X. Goemans, A. Mądry,
  S. Oveis Gharan, and A. Saberi, *An `O(log n / log log n)`-approximation algorithm for the
  asymmetric traveling salesman problem*, full manuscript p. 11; SODA 2010 Theorem 4.2, p. 6;
  Section 7, pp. 15–19). Given a rational vector `z` in the spanning tree polytope of
  `E = {e : z_e > 0}` and a unary accuracy parameter `k ≥ 1` (`δ = 1 / k`), computes in polynomial
  time rational weights `λ` (positive on `E`, zero outside `E`) whose `λ`-uniform distribution
  satisfies `P_{μ_λ}[e ∈ T] ≤ (1 + 1 / k) z_e` for every `e ∈ E`.
* `SV19_Theorem_10_Statement`: `[SV19, Theorem 10]` (D. Straszak and N. K. Vishnoi, *Maximum
  entropy distributions: Bit complexity and stability*, COLT 2019, PMLR 99, pp. 2861–2891,
  Theorem 10, p. 16; simplified version Theorem 4, p. 4; arXiv:1711.02036v2 Theorem 5.1),
  specialized to the spanning tree polytope with explicit constants `δ₀` and `R` derived from its
  proof.

This file also defines `posSupportEdges` (`{e ∈ completeEdges V : z_e > 0}`), proves that the
split Held–Karp LP solution of Algorithm 1 with `e₀` removed lies in `InSpanningTreePolytope` of
its positive support (`inSpanningTreePolytope_zeroEdge`,
`inSpanningTreePolytope_splitVec_without_splitEdge`), and provides a non-vacuity example on `K₃`
showing that all hypotheses of both interfaces hold simultaneously.
-/

@[expose] public section

namespace MetricTSP

open Finset Turing.MultiTapeTM

/-! ### Positive support and spanning tree polytope membership -/

open Classical in
/-- The positive support `{e ∈ completeEdges V : 0 < z e}` of an edge vector `z`. -/
noncomputable def posSupportEdges {V : Type*} [Fintype V] [DecidableEq V]
    (z : Sym2 V → ℝ) : Finset (Sym2 V) :=
  (completeEdges V).filter fun e => 0 < z e

theorem posSupportEdges_subset_completeEdges {V : Type*} [Fintype V] [DecidableEq V]
    (z : Sym2 V → ℝ) :
    posSupportEdges z ⊆ completeEdges V :=
  filter_subset _ _

theorem mem_posSupportEdges {V : Type*} [Fintype V] [DecidableEq V]
    {z : Sym2 V → ℝ} {e : Sym2 V} :
    e ∈ posSupportEdges z ↔ ¬ e.IsDiag ∧ 0 < z e := by
  classical
  simp [posSupportEdges, completeEdges]

theorem posSupportEdges_eq_supportEdges {V : Type*} [Fintype V] [DecidableEq V]
    {z : Sym2 V → ℝ} (hnn : ∀ e, 0 ≤ z e) :
    posSupportEdges z = supportEdges z := by
  classical
  ext e
  simp only [posSupportEdges, supportEdges, mem_filter]
  exact ⟨fun ⟨hc, hpos⟩ => ⟨hc, hpos.ne'⟩,
    fun ⟨hc, hne⟩ => ⟨hc, lt_of_le_of_ne (hnn e) (Ne.symm hne)⟩⟩

/-- Zeroing out the edge `e₀ = s(u₀, v₀)` (`u₀ ≠ v₀`) of a Held–Karp feasible vector `x0` with
`x0 e₀ = 1` produces a vector `z` whose positive support is `supportEdges x0 \ {e₀}` and which lies
in `InSpanningTreePolytope (posSupportEdges z) z` (Fact 2.1, `fact:sptreepolytope`). -/
theorem inSpanningTreePolytope_zeroEdge {V : Type*} [Fintype V] [DecidableEq V]
    {x0 : Sym2 V → ℝ} {u₀ v₀ : V}
    (hx0 : IsHeldKarpFeasible x0) (hne : u₀ ≠ v₀) (he0 : x0 s(u₀, v₀) = 1) :
    let z : Sym2 V → ℝ := fun e => if e = s(u₀, v₀) then 0 else x0 e
    posSupportEdges z = supportEdges x0 \ {s(u₀, v₀)} ∧
    InSpanningTreePolytope (posSupportEdges z) z := by
  classical
  intro z
  have hE : posSupportEdges z = supportEdges x0 \ {s(u₀, v₀)} := by
    ext e
    simp only [posSupportEdges, supportEdges, mem_filter, mem_sdiff, mem_singleton, z]
    by_cases he : e = s(u₀, v₀)
    · simp [he]
    · simp only [he, ↓reduceIte, not_false_eq_true, and_true]
      exact ⟨fun ⟨hc, hpos⟩ => ⟨hc, hpos.ne'⟩,
        fun ⟨hc, hne'⟩ => ⟨hc, lt_of_le_of_ne (hx0.2.2.1 e) (Ne.symm hne')⟩⟩
  refine ⟨hE, ?_⟩
  have hpoly := fact_2_1 hx0 hne he0
  rw [hE]
  have hz_eq : ∀ e ∈ supportEdges x0 \ {s(u₀, v₀)}, z e = x0 e := by
    intro e he
    have hne' : e ≠ s(u₀, v₀) := by
      have := (mem_sdiff.mp he).2
      simpa using this
    simp [z, hne']
  refine ⟨?_, ?_, ?_⟩
  · rw [sum_congr rfl hz_eq]
    exact hpoly.1
  · intro S hS
    rw [sum_congr rfl fun e he => hz_eq e (edgesIn_subset _ S he)]
    exact hpoly.2.1 S hS
  · intro e he
    rw [hz_eq e he]
    exact hpoly.2.2 e he

/-- The split LP vector `splitVec hn x` of Algorithm 1 (Section 1.1, `introduction.tex:41-46`)
with `e₀ = splitEdge n` zeroed out has positive support `supportEdges (splitVec hn x) \ {splitEdge n}`
and lies in its spanning tree polytope. -/
theorem inSpanningTreePolytope_splitVec_without_splitEdge {n : ℕ} (hn : 2 ≤ n)
    {x : Sym2 (Fin n) → ℝ} (hx : IsHeldKarpFeasible x) :
    let x0 : Sym2 (Fin (n + 1)) → ℝ := splitVec (by omega) x
    let z : Sym2 (Fin (n + 1)) → ℝ := fun e => if e = splitEdge n then 0 else x0 e
    posSupportEdges z = supportEdges x0 \ {splitEdge n} ∧
    InSpanningTreePolytope (posSupportEdges z) z := by
  intro x0 z
  have hx0 : IsHeldKarpFeasible x0 := isHeldKarpFeasible_splitVec hn hx
  exact inSpanningTreePolytope_zeroEdge hx0 (splitU0_ne_splitV0 (by omega))
    (splitVec_splitEdge (by omega) x)

/-! ### Cited interfaces -/

/-- **Interface for `[AGMOS10, Theorem 5.2]`** (A. Asadpour, M. X. Goemans, A. Mądry,
S. Oveis Gharan, and A. Saberi, *An `O(log n / log log n)`-approximation algorithm for the
asymmetric traveling salesman problem*, full manuscript `agmos_shayan.pdf`, Theorem 5.2, p. 11,
and Section 7, pp. 15–19; SODA 2010 Theorem 4.2, p. 6; cited in the paper as Theorem 1.3,
`thm:maxentropycomp`, `introduction.tex:50–62`).

**How each word of `[AGMOS10, Theorem 5.2]` is read:**
* Input: the vertex count `n : ℕ` in unary (`encUnary`), a rational edge vector `z : List ℚ` in the
  layout `edgePairs n` (`encList encRat`), and an integer `k ≥ 1` in unary (`encUnary`) standing
  for `δ = 1 / k`.
* Graph and polytope: `E = posSupportEdges (edgeVec n z) = {e ∈ completeEdges (Fin n) : z_e > 0}`,
  and `InSpanningTreePolytope E (edgeVec n z)` means `edgeVec n z` lies in the spanning tree
  polytope of `(Fin n, E)` (boundary points allowed, as in `[AGMOS10, Theorem 5.2]` and Section 7).
* Output: rational edge weights `λ = f ((n, z), k) : List ℚ` in the same layout `edgePairs n`
  (`encList encRat`), read back as `lam := edgeVec n (f ((n, z), k))`. The weights satisfy
  `lam e > 0` for all `e ∈ E` and `lam e = 0` for all `e ∉ E` (corresponding to `λ_e = exp(γ̃_e) > 0`
  on `E`), and the `λ`-uniform spanning tree distribution `μ_λ = lambdaUniform E lam` satisfies the
  one-sided marginal bound `P_{μ_λ}[e ∈ T] ≤ (1 + 1 / k) z_e` for every `e ∈ E`.
* Running time: `[AGMOS10, Section 7]` runs in time `poly(n, -log z_min, 1 / δ)`. Here `n` and
  `k = 1 / δ` are encoded in unary (`n, k ≤ |(encIn input)|`), and every positive rational `q` in
  `z` satisfies `q ≥ 1 / q.den > 2 ^ (-(encRat q).length) ≥ 2 ^ (-|(encIn input)|)`, so
  `-log₂ z_min ≤ |(encIn input)|`. Hence `poly(n, -log z_min, 1 / δ)` is polynomial in the input
  encoding length, i.e., `Turing.MultiTapeTM.ComputableInPolyTime`.

Departure from the paper: Theorem 1.3 of the paper (`introduction.tex:50–62`) cites
`[AGMOS10, Theorem 5.2]` while claiming running time polynomial in `log(1 / ε)` (from
`[AGMOS10, Theorem 8.2]`, which additionally requires `z` in the relative interior of the spanning
tree polytope and `e^{-n²/2} < ε ≤ 1/4`, both violated in Algorithm 1). We state
`[AGMOS10, Theorem 5.2]` with unary `k = 1 / δ` (running time `poly(n, -log z_min, 1 / δ)`), which
applies directly on the boundary and still gives polynomial time in Algorithm 1 since the required
`1 / δ` is polynomial in `n`. See `corrections/paper.md`, "Theorem 1.3, the running time in `ε`". -/
def AGMOS_Theorem_5_2_Statement : Prop :=
  ∃ f : (ℕ × List ℚ) × ℕ → List ℚ,
    ComputableInPolyTime f
      (encPair (encPair encUnary (encList encRat)) encUnary)
      (encList encRat) ∧
    ∀ (n : ℕ) (z : List ℚ) (k : ℕ),
      let E := posSupportEdges (edgeVec n z)
      let lam := edgeVec n (f ((n, z), k))
      1 ≤ k →
      InSpanningTreePolytope E (edgeVec n z) →
      (∀ e ∈ E, 0 < lam e) ∧
      (∀ e ∉ E, lam e = 0) ∧
      (∀ e ∈ E, marginal (lambdaUniform E lam) e ≤ (1 + 1 / (k : ℝ)) * edgeVec n z e)

/-- **Interface for `[SV19, Theorem 10]`** (D. Straszak and N. K. Vishnoi, *Maximum entropy
distributions: Bit complexity and stability*, COLT 2019, PMLR 99, pp. 2861–2891, Theorem 10, p. 16;
simplified version Theorem 4, p. 4; arXiv:1711.02036v2 Theorem 5.1; cited in the paper at
`overview.tex:81`), specialized to spanning tree distributions of a loopless graph `(V, E)`.

**How each word and explicit constant follows from `[SV19, Theorem 10]` and its proof:**
* Family and polytope: `ℱ = {1_T ∈ {0, 1}^E : T ∈ spanningTrees E} ⊆ ℤ^m` (`m = |E|`, `n = |V| ≥ 3`),
  uniform prior `p ≡ 1` (`L_p = 0`), convex hull `P = conv(ℱ)` the spanning tree polytope of
  `(V, E)`. By Edmonds' description, `P` has unary facet complexity `M = fc(P) = 1`; by Cayley's
  formula, `|ℱ| ≤ n^{n - 2}`; and for any two spanning trees `T₁, T₂`,
  `‖1_{T₁} - 1_{T₂}‖₂² = |T₁ Δ T₂| ≤ 2(n - 1)`, so Euclidean diameter `d ≤ √(2(n - 1))`.
* Distributions: `μ = q^x` satisfies `IsMaxEntropyDist E x μ` (forcing `(spanningTrees E).Nonempty`,
  so `G = (V, E)` is connected with `m ≥ n - 1 ≥ 2`, and `x ∈ P`), and `μ_λ = lambdaUniform E lam`
  with `∀ e ∈ E, 0 < lam e` is the unique maximum entropy distribution for its own marginal vector
  `θ^λ` (`q^{θ^λ} = μ_λ`).
* Explicit constants from the proof (`sv19_colt.pdf`, pp. 10–12, 16–18; `Entropy-arxiv.tex:694–891`):
  1. In Theorem 7, with `M = 1`, `L_p = 0`, `|ℱ| ≤ n^{n - 2}`, truncating at
     `Δ = (n - 2) ln n + ln(2 m / δ₀)` (correcting the missing factor `2` in `Entropy-arxiv.tex:735`)
     ensures `|ℱ| e^{-Δ} ≤ δ₀ / (2 m)`, so `m` truncation steps increase `h_θ` by at most `δ₀ / 2`,
     yielding `y₁, y₂ ∈ B(0, R)` with `R = m^{3/2} Δ = m √m ((n - 2) ln n + ln(2 m / δ₀))` and
     `h_{θ_i}(y_i) - g(θ_i) ≤ δ₀` (when `Δ > 0`; if `Δ ≤ 0`, then `δ₀ > 2 m ≥ 4`, so
     `√(2 δ₀) > 2 ≥ ‖μ_λ - μ‖₁` already holds unconditionally).
  2. In Lemma 12, strong duality on `P` (including `∂P`) + Pinsker gives
     `‖q^{θ_i} - q^{y_i}‖₁ ≤ √(2 δ₀)`, and `L`-smoothness of `h_θ` (with `uᵀ ∇²h_θ u = Var(⟨u, α⟩) ≤ d²/4`,
     fixing the entrywise Hessian slip at `Entropy-arxiv.tex:775–776`) gives
     `‖θ^{y₂} - θ₂‖₂ ≤ 2 d √δ₀`.
  3. In Theorem 10, convexity of `h_{θ₁}` + Cauchy–Schwarz + `‖θ₁ - θ₂‖₂ ≤ ‖θ₁ - θ₂‖₁ ≤ ε` give
     `h_{θ₁}(y₂) - g(θ₁) ≤ δ₀ + 2 R (2 d √δ₀ + ε)` (replacing the garbled intermediate line
     `h_{θ₁}(y₂) ≤ g(θ₁) + 10 R d √ε` at `Entropy-arxiv.tex:881`). Setting
     `δ₀ := ε² / (8 (n - 1))` makes `2 d √δ₀ ≤ 2 √(2(n - 1)) · ε / (2 √(2(n - 1))) = ε`, so
     `h_{θ₁}(y₂) - g(θ₁) ≤ δ₀ + 4 R ε`. Applying Lemma 12(1) to `(y₂, θ₁)` and `(y₂, θ₂)` and
     the triangle inequality yields `‖μ_λ - μ‖₁ ≤ √(2 (δ₀ + 4 R ε)) + √(2 δ₀)`.

Departure from the paper: the paper (`overview.tex:81`) claims `‖μ - μ_λ‖₁ ≤ O(n⁴ δ)` from
`[SV19, Theorem 4]`, whereas `[SV19, Theorems 4 and 10]` give `O(√(R ε))` (square-root dependence
on `ε`, not linear). See `corrections/paper.md`, "Theorem 1.1, the stability bound of [SV19]". -/
def SV19_Theorem_10_Statement : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V]
    (E : Finset (Sym2 V)) (x lam : Sym2 V → ℝ) (μ : Finset (Sym2 V) → ℝ) (ε : ℝ),
    3 ≤ Fintype.card V →
    (∀ e ∈ E, ¬ e.IsDiag) →
    IsMaxEntropyDist E x μ →
    (∀ e ∈ E, 0 < lam e) →
    0 < ε →
    ∑ e ∈ E, |marginal (lambdaUniform E lam) e - x e| ≤ ε →
    let n : ℝ := (Fintype.card V : ℝ)
    let m : ℝ := (E.card : ℝ)
    let δ₀ : ℝ := ε ^ 2 / (8 * (n - 1))
    let R : ℝ := m * Real.sqrt m * ((n - 2) * Real.log n + Real.log (2 * m / δ₀))
    ∑ T, |lambdaUniform E lam T - μ T| ≤
      Real.sqrt (2 * (δ₀ + 4 * R * ε)) + Real.sqrt (2 * δ₀)

/-! ### Non-vacuity example on `K₃` -/

private theorem k3_edgePairs : edgePairs 3 = [(0, 1), (0, 2), (1, 2)] := by decide

private theorem k3_edgeVec_uniform (u v : Fin 3) (huv : u ≠ v) :
    edgeVec 3 [(2 / 3 : ℚ), 2 / 3, 2 / 3] s(u, v) = 2 / 3 := by
  fin_cases u <;> fin_cases v
  all_goals first
    | exact absurd rfl huv
    | simp [edgeVec_mk, edgeEntry, k3_edgePairs]

private theorem k3_edgeVec_one (u v : Fin 3) (huv : u ≠ v) :
    edgeVec 3 [(1 : ℚ), 1, 1] s(u, v) = 1 := by
  fin_cases u <;> fin_cases v
  all_goals first
    | exact absurd rfl huv
    | (simp [edgeVec_mk, edgeEntry, k3_edgePairs])

private theorem k3_spanningTrees_eq :
    spanningTrees (completeEdges (Fin 3)) =
      {{s((0 : Fin 3), 1), s(0, 2)}, {s(0, 1), s(1, 2)}, {s(0, 2), s(1, 2)}} := by
  classical
  have htree : ∀ a b c : Fin 3, a ≠ b → a ≠ c → b ≠ c →
      IsSpanningTree (completeEdges (Fin 3)) {s(a, b), s(a, c)} := by
    intro a b c hab hac hbc
    refine ⟨?_, ?_⟩
    · intro e he
      simp only [mem_insert, mem_singleton] at he
      rcases he with rfl | rfl <;> simp [completeEdges, Sym2.mk_isDiag_iff, hab, hac]
    · have hconn : (SimpleGraph.fromEdgeSet (({s(a, b), s(a, c)} : Finset (Sym2 (Fin 3))) : Set (Sym2 (Fin 3)))).Connected := by
        refine ⟨fun u v => ?_⟩
        have hadj_ab : (SimpleGraph.fromEdgeSet (({s(a, b), s(a, c)} : Finset (Sym2 (Fin 3))) : Set (Sym2 (Fin 3)))).Adj a b := by
          simp [SimpleGraph.fromEdgeSet, hab]
        have hadj_ac : (SimpleGraph.fromEdgeSet (({s(a, b), s(a, c)} : Finset (Sym2 (Fin 3))) : Set (Sym2 (Fin 3)))).Adj a c := by
          simp [SimpleGraph.fromEdgeSet, hac]
        have hu : u = a ∨ u = b ∨ u = c := by fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases u <;> simp_all
        have hv : v = a ∨ v = b ∨ v = c := by fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases v <;> simp_all
        have hto_a : ∀ w, w = a ∨ w = b ∨ w = c →
            (SimpleGraph.fromEdgeSet (({s(a, b), s(a, c)} : Finset (Sym2 (Fin 3))) : Set (Sym2 (Fin 3)))).Reachable w a := by
          rintro w (rfl | rfl | rfl)
          · exact SimpleGraph.Reachable.refl _
          · exact hadj_ab.symm.reachable
          · exact hadj_ac.symm.reachable
        exact (hto_a u hu).trans (hto_a v hv).symm
      rw [SimpleGraph.isTree_iff_connected_and_card]
      refine ⟨hconn, ?_⟩
      have hedge : (SimpleGraph.fromEdgeSet (({s(a, b), s(a, c)} : Finset (Sym2 (Fin 3))) : Set (Sym2 (Fin 3)))).edgeFinset = {s(a, b), s(a, c)} := by
        ext e
        simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.edgeSet_fromEdgeSet, Set.mem_sdiff,
          mem_coe, mem_insert, mem_singleton, Sym2.diagSet, Set.mem_ofPred_eq]
        constructor
        · exact fun h => h.1
        · rintro (rfl | rfl)
          · exact ⟨Or.inl rfl, by simp [Sym2.mk_isDiag_iff, hab]⟩
          · exact ⟨Or.inr rfl, by simp [Sym2.mk_isDiag_iff, hac]⟩
      have hne_pair : s(a, b) ≠ s(a, c) := by
        intro h
        rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨h1, _⟩
        · exact hbc h2
        · exact hac h1
      rw [← SimpleGraph.coe_edgeFinset, hedge]
      simp [Nat.card_eq_fintype_card, card_pair hne_pair]
  ext T
  simp only [spanningTrees, mem_filter, mem_powerset, mem_insert, mem_singleton]
  constructor
  · intro ⟨hsub, hT⟩
    have hcard : T.card = 2 := by
      have := isSpanningTree_card (fun _ h => mem_completeEdges.mp h) hT
      simpa using this
    have hCE : completeEdges (Fin 3) = {s((0 : Fin 3), 1), s(0, 2), s(1, 2)} := by decide
    rw [hCE] at hsub
    have hsub3 : T ∈ ({s((0 : Fin 3), 1), s(0, 2), s(1, 2)} : Finset (Sym2 (Fin 3))).powersetCard 2 :=
      mem_powersetCard.mpr ⟨hsub, hcard⟩
    have hpc : ({s((0 : Fin 3), 1), s(0, 2), s(1, 2)} : Finset (Sym2 (Fin 3))).powersetCard 2 =
        {{s((0 : Fin 3), 1), s(0, 2)}, {s(0, 1), s(1, 2)}, {s(0, 2), s(1, 2)}} := by decide
    rw [hpc] at hsub3
    simpa only [mem_insert, mem_singleton] using hsub3
  · rintro (rfl | rfl | rfl)
    · have h := htree 0 1 2 (by decide) (by decide) (by decide)
      exact ⟨h.1, h⟩
    · have h := htree 1 0 2 (by decide) (by decide) (by decide)
      have heq : ({s((1 : Fin 3), 0), s(1, 2)} : Finset (Sym2 (Fin 3))) = {s(0, 1), s(1, 2)} := by
        ext e; simp [Sym2.eq_swap]
      rw [heq] at h
      exact ⟨h.1, h⟩
    · have h := htree 2 0 1 (by decide) (by decide) (by decide)
      have heq : ({s((2 : Fin 3), 0), s(2, 1)} : Finset (Sym2 (Fin 3))) = {s(0, 2), s(1, 2)} := by
        ext e; simp [Sym2.eq_swap]
      rw [heq] at h
      exact ⟨h.1, h⟩

/-- Non-vacuity example for both `AGMOS_Theorem_5_2_Statement` and `SV19_Theorem_10_Statement`:
on `K₃` with `z = [2/3, 2/3, 2/3]`, `λ = [1, 1, 1]`, `μ = lambdaUniform E (edgeVec 3 λ)`, `k = 1`,
and `ε = 1`, all hypotheses of both interfaces hold simultaneously. -/
theorem exampleK3_maxEntropyAlgorithm_hypotheses :
    let z : List ℚ := [2 / 3, 2 / 3, 2 / 3]
    let lamL : List ℚ := [1, 1, 1]
    let x := edgeVec 3 z
    let lam := edgeVec 3 lamL
    let E := posSupportEdges x
    let μ := lambdaUniform E lam
    3 ≤ Fintype.card (Fin 3) ∧
    (∀ e ∈ E, ¬ e.IsDiag) ∧
    InSpanningTreePolytope E x ∧
    IsMaxEntropyDist E x μ ∧
    (∀ e ∈ E, 0 < lam e) ∧
    (1 : ℕ) ≤ 1 ∧
    (0 : ℝ) < 1 ∧
    ∑ e ∈ E, |marginal (lambdaUniform E lam) e - x e| ≤ 1 := by
  classical
  intro z lamL x lam E μ
  have hE_eq : E = completeEdges (Fin 3) := by
    ext e
    induction e using Sym2.ind with
    | _ u v =>
      simp only [E, mem_posSupportEdges, mem_completeEdges, Sym2.mk_isDiag_iff, x]
      constructor
      · exact fun h => h.1
      · intro huv
        refine ⟨huv, ?_⟩
        rw [k3_edgeVec_uniform u v huv]
        norm_num
  have hCE : completeEdges (Fin 3) = {s((0 : Fin 3), 1), s(0, 2), s(1, 2)} := by decide
  have hnoDiag : ∀ e ∈ E, ¬ e.IsDiag := fun e he => (mem_posSupportEdges.mp he).1
  have hlam_pos : ∀ e ∈ E, 0 < lam e := by
    intro e he
    rw [hE_eq] at he
    induction e using Sym2.ind with
    | _ u v =>
      have huv : u ≠ v := Sym2.mk_isDiag_iff.not.mp (mem_completeEdges.mp he)
      simp only [lam]
      rw [k3_edgeVec_one u v huv]
      norm_num
  have hlam_one : ∀ e ∈ E, lam e = 1 := by
    intro e he
    rw [hE_eq] at he
    induction e using Sym2.ind with
    | _ u v =>
      have huv : u ≠ v := Sym2.mk_isDiag_iff.not.mp (mem_completeEdges.mp he)
      exact k3_edgeVec_one u v huv
  have hx_val : ∀ e ∈ E, x e = 2 / 3 := by
    intro e he
    rw [hE_eq] at he
    induction e using Sym2.ind with
    | _ u v =>
      have huv : u ≠ v := Sym2.mk_isDiag_iff.not.mp (mem_completeEdges.mp he)
      exact k3_edgeVec_uniform u v huv
  have hpoly : InSpanningTreePolytope E x := by
    refine ⟨?_, ?_, ?_⟩
    · rw [sum_congr rfl hx_val, hE_eq, hCE]
      have hcard : ({s((0 : Fin 3), 1), s(0, 2), s(1, 2)} : Finset (Sym2 (Fin 3))).card = 3 := by decide
      simp [hcard]
      norm_num
    · intro S hS
      have hle3 : S.card ≤ 3 := by simpa using card_le_univ S
      have hpos : 1 ≤ S.card := card_pos.mpr hS
      rw [sum_congr rfl fun e he => hx_val e (edgesIn_subset E S he)]
      simp only [sum_const, nsmul_eq_mul]
      have hedge_card : (edgesIn E S).card ≤ S.card * (S.card - 1) / 2 := by
        rw [hE_eq, hCE]
        revert S
        decide
      have hcases : S.card = 1 ∨ S.card = 2 ∨ S.card = 3 := by omega
      rcases hcases with h1 | h2 | h3
      · rw [h1] at hedge_card
        have : (edgesIn E S).card = 0 := by omega
        simp [this, h1]
      · rw [h2] at hedge_card
        have : (edgesIn E S).card ≤ 1 := by omega
        have h' : ((edgesIn E S).card : ℝ) ≤ 1 := by exact_mod_cast this
        rw [h2]; norm_num; linarith
      · rw [h3] at hedge_card
        have : (edgesIn E S).card ≤ 3 := by omega
        have h' : ((edgesIn E S).card : ℝ) ≤ 3 := by exact_mod_cast this
        rw [h3]; norm_num; linarith
    · intro e he; rw [hx_val e he]; norm_num
  have hT_eq : spanningTrees E =
      {{s((0 : Fin 3), 1), s(0, 2)}, {s(0, 1), s(1, 2)}, {s(0, 2), s(1, 2)}} := by
    rw [hE_eq]; exact k3_spanningTrees_eq
  have hwt_one : ∀ T ∈ spanningTrees E, treeWeight lam T = 1 := by
    intro T hT
    have hTE : T ⊆ E := (mem_filter.mp hT).2.1
    simp only [treeWeight]
    exact prod_eq_one fun e he => hlam_one e (hTE he)
  have hZ : ∑ T ∈ spanningTrees E, treeWeight lam T = 3 := by
    rw [sum_congr rfl hwt_one, hT_eq]
    have hcard : ({{s((0 : Fin 3), 1), s(0, 2)}, {s(0, 1), s(1, 2)}, {s(0, 2), s(1, 2)}} :
        Finset (Finset (Sym2 (Fin 3)))).card = 3 := by decide
    simp [hcard]
  have hμ_val : ∀ T, μ T = if T ∈ spanningTrees E then (1 / 3 : ℝ) else 0 := by
    intro T
    simp only [μ, lambdaUniform, hZ]
    by_cases hT : IsSpanningTree E T
    · have hmem : T ∈ spanningTrees E := by
        simp [spanningTrees, hT, hT.1]
      simp [hT, hmem, hwt_one T hmem]
    · have hnot : T ∉ spanningTrees E := by simp [spanningTrees, hT]
      simp [hT, hnot]
  have hμ_tree : IsSpanningTreeDist E μ :=
    isLambdaUniform_isSpanningTreeDist ⟨lam, fun e he => (hlam_pos e he).le, by linarith, rfl⟩
  have hμ_marg : HasMarginals μ E x := by
    intro e he
    rw [hx_val e he]
    simp only [marginal, prob]
    trans (∑ T ∈ spanningTrees E, if e ∈ T then (1 / 3 : ℝ) else 0)
    · rw [← sum_subset (subset_univ (spanningTrees E))]
      · refine sum_congr rfl fun T hT => ?_
        by_cases heT : e ∈ T <;> simp [heT, hμ_val T, hT]
      · intro T _ hnot
        simp [hμ_val T, hnot]
    rw [hT_eq]
    rw [hE_eq, hCE] at he
    simp only [mem_insert, mem_singleton] at he
    rcases he with rfl | rfl | rfl
    · rw [sum_insert (by decide), sum_insert (by decide), sum_singleton]
      have h1 : s((0 : Fin 3), 1) ∈ ({s((0 : Fin 3), 1), s(0, 2)} : Finset (Sym2 (Fin 3))) := by decide
      have h2 : s((0 : Fin 3), 1) ∈ ({s((0 : Fin 3), 1), s(1, 2)} : Finset (Sym2 (Fin 3))) := by decide
      have h3 : s((0 : Fin 3), 1) ∉ ({s((0 : Fin 3), 2), s(1, 2)} : Finset (Sym2 (Fin 3))) := by decide
      simp [h1, h2, h3]; norm_num
    · rw [sum_insert (by decide), sum_insert (by decide), sum_singleton]
      have h1 : s((0 : Fin 3), 2) ∈ ({s((0 : Fin 3), 1), s(0, 2)} : Finset (Sym2 (Fin 3))) := by decide
      have h2 : s((0 : Fin 3), 2) ∉ ({s((0 : Fin 3), 1), s(1, 2)} : Finset (Sym2 (Fin 3))) := by decide
      have h3 : s((0 : Fin 3), 2) ∈ ({s((0 : Fin 3), 2), s(1, 2)} : Finset (Sym2 (Fin 3))) := by decide
      simp [h1, h2, h3]; norm_num
    · rw [sum_insert (by decide), sum_insert (by decide), sum_singleton]
      have h1 : s((1 : Fin 3), 2) ∉ ({s((0 : Fin 3), 1), s(0, 2)} : Finset (Sym2 (Fin 3))) := by decide
      have h2 : s((1 : Fin 3), 2) ∈ ({s((0 : Fin 3), 1), s(1, 2)} : Finset (Sym2 (Fin 3))) := by decide
      have h3 : s((1 : Fin 3), 2) ∈ ({s((0 : Fin 3), 2), s(1, 2)} : Finset (Sym2 (Fin 3))) := by decide
      simp [h1, h2, h3]; norm_num
  have hμ_max : IsMaxEntropyDist E x μ := by
    refine ⟨hμ_tree, hμ_marg, fun ν hν _ => ?_⟩
    -- Uniform distribution on the 3 spanning trees maximizes entropy (Gibbs' inequality).
    have hμ_ent : entropy μ = Real.log 3 := by
      unfold entropy
      have hsum : (∑ S : Finset (Sym2 (Fin 3)), μ S * Real.log (μ S)) =
          ∑ S ∈ spanningTrees E, (1 / 3 : ℝ) * Real.log (1 / 3) := by
        rw [← sum_subset (subset_univ (spanningTrees E))]
        · exact sum_congr rfl fun S hS => by rw [hμ_val S]; simp only [hS, ↓reduceIte]
        · intro S _ hnot; simp [hμ_val S, hnot]
      rw [hsum, hT_eq]
      have hcard : ({{s((0 : Fin 3), 1), s(0, 2)}, {s(0, 1), s(1, 2)}, {s(0, 2), s(1, 2)}} :
          Finset (Finset (Sym2 (Fin 3)))).card = 3 := by decide
      simp only [sum_const, hcard, nsmul_eq_mul, one_div, Real.log_inv]
      ring
    rw [hμ_ent]
    unfold entropy
    have hν_sum : ∑ S ∈ spanningTrees E, ν S = 1 := by
      rw [← hν.1.2]
      refine sum_subset (subset_univ _) fun S _ hnot => ?_
      by_contra h0
      have hT := hν.2 S h0
      exact hnot (mem_filter.mpr ⟨mem_powerset.mpr hT.1, hT⟩)
    have hν_ent : ∑ S : Finset (Sym2 (Fin 3)), ν S * Real.log (ν S) =
        ∑ S ∈ spanningTrees E, ν S * Real.log (ν S) := by
      symm
      refine sum_subset (subset_univ _) fun S _ hnot => ?_
      have h0 : ν S = 0 := by
        by_contra hne
        have hT := hν.2 S hne
        exact hnot (mem_filter.mpr ⟨mem_powerset.mpr hT.1, hT⟩)
      simp [h0]
    rw [hν_ent]
    -- Show `∑_{S ∈ spanningTrees E} ν S * (log(ν S) + log 3) ≥ 0` via `log(1 / (3 ν S)) ≤ 1/(3 ν S) - 1`.
    have hterm : ∀ S ∈ spanningTrees E,
        ν S * Real.log (1 / 3) - (1 / 3 - ν S) ≤ ν S * Real.log (ν S) := by
      intro S _
      have hnn := hν.1.1 S
      by_cases h0 : ν S = 0
      · simp [h0]
      · have hpos : 0 < ν S := lt_of_le_of_ne hnn (Ne.symm h0)
        have hlog := Real.log_le_sub_one_of_pos (div_pos (by norm_num : (0 : ℝ) < 1 / 3) hpos)
        rw [Real.log_div (by norm_num) hpos.ne'] at hlog
        have hmul := mul_le_mul_of_nonneg_left hlog hpos.le
        have heq : ν S * (1 / 3 / ν S - 1) = 1 / 3 - ν S := by field_simp [hpos.ne']
        linarith
    have hcard : (spanningTrees E).card = 3 := by rw [hT_eq]; decide
    have hsum_le := sum_le_sum hterm
    simp only [sum_sub_distrib, ← sum_mul, sum_const, hcard, nsmul_eq_mul, hν_sum, one_mul,
      one_div, Real.log_inv] at hsum_le
    linarith
  have hmarg_dist : ∑ e ∈ E, |marginal (lambdaUniform E lam) e - x e| ≤ 1 := by
    have hzero : ∑ e ∈ E, |marginal (lambdaUniform E lam) e - x e| = 0 :=
      sum_eq_zero fun e he => by
        change |marginal μ e - x e| = 0
        rw [hμ_marg e he, sub_self, abs_zero]
    linarith
  exact ⟨le_rfl, hnoDiag, hpoly, hμ_max, hlam_pos, le_rfl, zero_lt_one, hmarg_dist⟩

end MetricTSP
