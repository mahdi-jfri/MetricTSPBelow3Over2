module

public import MetricTSP.Cited.MaxEntropyAlgorithm
public import MetricTSP.Basic.Polytopes
public import MetricTSP.Basic.SpanningTrees
public import MetricTSP.Algorithm.Edges
public import MetricTSP.Tour.Split
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Rat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair

import MetricTSP.Prelim.Polyhedral
import MetricTSP.Cited.StronglyRayleigh
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Computing `λ` for Algorithm 1 (Section 1.1 and Section 3)

From the two cited interfaces `AGMOS_Theorem_5_2_Statement` (`[AGMOS10, Theorem 5.2]`) and
`SV19_Theorem_10_Statement` (`[SV19, Theorem 10]`), this file constructs the polynomial-time
procedure for the second step of Algorithm 1 (`introduction.tex:69`, `overview.tex:78–86`):

* `spanningTrees_nonempty_of_inSpanningTreePolytope`: any nonempty loopless graph `(V, E)` whose
  spanning tree polytope is nonempty is connected and therefore has a spanning tree.
* `sum_marginal_eq_card_sub_one`: for any spanning tree distribution `ν` on a loopless graph
  `(V, E)`, `∑_{e ∈ E} P_ν[e ∈ T] = |V| - 1`.
* `sum_abs_marginal_sub_le_of_one_sided`: converting one-sided marginal preservation
  `P_ν[e ∈ T] ≤ (1 + δ) x_e` into the `ℓ₁` marginal bound `∑_{e ∈ E} |P_ν[e ∈ T] - x_e| ≤ 2(|V| - 1)δ`.
* `sv19_bound_le_inv`: choosing `k = agmosPrecision N Q = max 1 (107584 * N ^ 12 * Q ^ 4)` makes
  the explicit `[SV19, Theorem 10]` bound at `ε = 2(N - 1)/k` at most `1 / Q`.
* `zeroSplitEdge` and `computeLambda`: zeroing the split edge `e₀ = (0, n)` in the layout
  `edgePairs (n + 1)` and calling the `[AGMOS10, Theorem 5.2]` algorithm at precision
  `agmosPrecision (n + 1) Q`, proved `ComputableInPolyTime` (`computeLambda_polyTime`).
* `computeLambda_spec` and `computeLambda_for_tourBound`: main theorems proving
  total-variation error `≤ 1 / Q` (and `≤ 1 / (10^36 * n)` when instantiated with `Q = 10^36 * n`)
  together with positivity on `E`, vanishing outside `E`, and the one-sided marginal bound.

Departure from the paper: Step 3 of Algorithm 1 asks for weights whose marginals are within a
factor `1 ± 2^{-n}` of `x`. The cited algorithm gives only the upper bound `(1 + δ) x_e`, and in
time polynomial in `1/δ`, so this file asks for `P[e ∈ T] ≤ (1 + δ) x_e` with `1/δ` a polynomial
in `n`. See `corrections/paper.md`, "Algorithm 1, the accuracy of the weights `λ`".
-/

@[expose] public section

namespace MetricTSP

open Finset Turing.MultiTapeTM

/-! ### Edge-pair layout helpers -/

/-- Zero out the entry of `e₀ = (0, n)` in a rational edge vector `xs` in layout
`edgePairs (n + 1)`. -/
def zeroSplitEdge (n : ℕ) (xs : List ℚ) : List ℚ :=
  (edgePairs (n + 1)).zipIdx.map fun p =>
    if p.1 = (0, n) then 0 else xs.getD p.2 0

theorem edgeEntry_zeroSplitEdge {n : ℕ} {xs : List ℚ} {u v : ℕ}
    (hu : u < n + 1) (hv : v < n + 1) :
    edgeEntry (n + 1) (zeroSplitEdge n xs) u v =
      if (min u v, max u v) = (0, n) then 0 else edgeEntry (n + 1) xs u v := by
  unfold edgeEntry
  by_cases huv : u = v
  · subst huv
    simp only [↓reduceIte, min_self, max_self, ite_self]
  · simp only [huv, ↓reduceIte]
    have hmem : (min u v, max u v) ∈ edgePairs (n + 1) :=
      mem_edgePairs.mpr ⟨by omega, by omega⟩
    set idx := (edgePairs (n + 1)).idxOf (min u v, max u v)
    have hlt : idx < (edgePairs (n + 1)).length := List.idxOf_lt_length_of_mem hmem
    have hget : (edgePairs (n + 1))[idx]'hlt = (min u v, max u v) :=
      List.getElem_idxOf hlt
    have hlen : (zeroSplitEdge n xs).length = (edgePairs (n + 1)).length := by
      simp [zeroSplitEdge]
    rw [List.getD_eq_getElem _ _ (by omega)]
    simp only [zeroSplitEdge, List.getElem_map, List.getElem_zipIdx, zero_add, hget]

theorem edgeVec_zeroSplitEdge {n : ℕ} (hn : 0 < n) (xs : List ℚ) (e : Sym2 (Fin (n + 1))) :
    edgeVec (n + 1) (zeroSplitEdge n xs) e =
      if e = splitEdge n then 0 else edgeVec (n + 1) xs e := by
  induction e using Sym2.ind with
  | _ u v =>
    rw [edgeVec_mk, edgeVec_mk, edgeEntry_zeroSplitEdge u.isLt v.isLt]
    have hiff : (min u.val v.val, max u.val v.val) = (0, n) ↔ s(u, v) = splitEdge n := by
      simp only [Prod.mk.injEq, splitEdge, splitU0, splitV0, Sym2.eq_iff, Fin.ext_iff,
        Fin.val_last]
      have hu := u.isLt
      have hv := v.isLt
      omega
    by_cases h : s(u, v) = splitEdge n
    · have h' := hiff.mpr h
      simp [h, h']
    · have h' : (min u.val v.val, max u.val v.val) ≠ (0, n) := fun hc => h (hiff.mp hc)
      simp [h, h']

/-! ### Spanning tree existence and one-sided-to-`ℓ₁` marginal bound -/

/-- If `InSpanningTreePolytope E z` holds on a nonempty loopless graph `(V, E)`, then `(V, E)` is
connected and therefore has at least one spanning tree. -/
theorem spanningTrees_nonempty_of_inSpanningTreePolytope {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] {E : Finset (Sym2 V)} {z : Sym2 V → ℝ}
    (hE : ∀ e ∈ E, ¬ e.IsDiag) (hpoly : InSpanningTreePolytope E z) :
    (spanningTrees E).Nonempty := by
  classical
  let G : SimpleGraph V := SimpleGraph.fromEdgeSet (E : Set (Sym2 V))
  have hconn : G.Connected := by
    by_contra hnot
    obtain ⟨v₀⟩ := ‹Nonempty V›
    have hex : ∃ v₁ : V, ¬ G.Reachable v₀ v₁ := by
      by_contra hall
      push Not at hall
      exact hnot ⟨fun u w => (hall u).symm.trans (hall w)⟩
    obtain ⟨v₁, hv₁⟩ := hex
    let C : Finset V := univ.filter fun v => G.Reachable v₀ v
    have hCne : C.Nonempty := ⟨v₀, mem_filter.mpr ⟨mem_univ _, SimpleGraph.Reachable.refl _⟩⟩
    have hCcne : Cᶜ.Nonempty := ⟨v₁, mem_compl.mpr (by simp [C, hv₁])⟩
    have hsplit : E = edgesIn E C ∪ edgesIn E Cᶜ := by
      ext e
      induction e using Sym2.ind with
      | _ a b =>
        simp only [mem_union, mem_edgesIn, mem_compl]
        constructor
        · intro he
          have hab : G.Adj a b := by
            have hnd : a ≠ b := Sym2.mk_isDiag_iff.not.mp (hE s(a, b) he)
            exact ⟨he, hnd⟩
          by_cases ha : a ∈ C
          · left
            refine ⟨he, ha, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
            exact (mem_filter.mp ha).2.trans hab.reachable
          · right
            refine ⟨he, ha, fun hb => ha (mem_filter.mpr ⟨mem_univ _, ?_⟩)⟩
            exact (mem_filter.mp hb).2.trans hab.symm.reachable
        · rintro (⟨he, _, _⟩ | ⟨he, _, _⟩) <;> exact he
    have hdisj : Disjoint (edgesIn E C) (edgesIn E Cᶜ) := by
      rw [disjoint_left]
      intro e h1 h2
      induction e using Sym2.ind with
      | _ a b =>
        exact (mem_compl.mp (mem_edgesIn.mp h2).2.1) (mem_edgesIn.mp h1).2.1
    have hsum : ∑ e ∈ E, z e = ∑ e ∈ edgesIn E C, z e + ∑ e ∈ edgesIn E Cᶜ, z e := by
      conv_lhs => rw [hsplit]
      exact sum_union hdisj
    have h1 := hpoly.2.1 C hCne
    have h2 := hpoly.2.1 Cᶜ hCcne
    have hcard : (C.card : ℝ) + (Cᶜ.card : ℝ) = (Fintype.card V : ℝ) := by
      exact_mod_cast card_add_card_compl C
    linarith [hpoly.1]
  obtain ⟨T, hTG, hTtree⟩ := hconn.exists_isTree_le
  have hTsub : T.edgeFinset ⊆ E := by
    intro e he
    have heG : e ∈ G.edgeSet := SimpleGraph.edgeSet_mono hTG (SimpleGraph.mem_edgeFinset.mp he)
    rw [SimpleGraph.edgeSet_fromEdgeSet] at heG
    exact heG.1
  have hfrom : SimpleGraph.fromEdgeSet (T.edgeFinset : Set (Sym2 V)) = T := by
    rw [SimpleGraph.coe_edgeFinset, SimpleGraph.fromEdgeSet_edgeSet]
  refine ⟨T.edgeFinset, ?_⟩
  simp only [spanningTrees, mem_filter, mem_powerset]
  exact ⟨hTsub, hTsub, by rwa [hfrom]⟩

/-- If `lam e > 0` for all `e ∈ E` and `InSpanningTreePolytope E z` holds on a nonempty loopless
graph `(V, E)`, then `lambdaUniform E lam` is a `λ`-uniform spanning tree distribution. -/
theorem isLambdaUniform_of_pos_of_inSpanningTreePolytope {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] {E : Finset (Sym2 V)} {z lam : Sym2 V → ℝ}
    (hE : ∀ e ∈ E, ¬ e.IsDiag) (hpoly : InSpanningTreePolytope E z)
    (hpos : ∀ e ∈ E, 0 < lam e) :
    IsLambdaUniform E (lambdaUniform E lam) := by
  obtain ⟨T₀, hT₀⟩ := spanningTrees_nonempty_of_inSpanningTreePolytope hE hpoly
  have hT₀sub : T₀ ⊆ E := (by simpa [spanningTrees] using hT₀ : T₀ ⊆ E ∧ IsSpanningTree E T₀).1
  have hwt_pos : 0 < treeWeight lam T₀ :=
    prod_pos fun e he => hpos e (hT₀sub he)
  have hwt_nn : ∀ T ∈ spanningTrees E, 0 ≤ treeWeight lam T := fun T hT => by
    have hsub : T ⊆ E := (by simpa [spanningTrees] using hT : T ⊆ E ∧ IsSpanningTree E T).1
    exact prod_nonneg fun e he => (hpos e (hsub he)).le
  refine ⟨lam, fun e he => (hpos e he).le, ?_, rfl⟩
  exact lt_of_lt_of_le hwt_pos (single_le_sum hwt_nn hT₀)

/-- For any spanning tree distribution `ν` on a loopless graph `(V, E)`, the marginals sum to
`|V| - 1`. -/
theorem sum_marginal_eq_card_sub_one {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] {E : Finset (Sym2 V)} {ν : Finset (Sym2 V) → ℝ}
    (hE : ∀ e ∈ E, ¬ e.IsDiag) (hν : IsSpanningTreeDist E ν) :
    ∑ e ∈ E, marginal ν e = (Fintype.card V : ℝ) - 1 := by
  have hsupp : IsSupportedOn ν E := fun T hT => (hν.2 T hT).1
  have hexp := expect_cost_eq_sum_marginal hsupp (fun _ => (1 : ℝ))
  simp only [one_mul, sum_const, nsmul_eq_mul, mul_one] at hexp
  rw [← hexp]
  unfold expect
  have hpos : 1 ≤ Fintype.card V := Fintype.card_pos
  have hterm : ∀ T : Finset (Sym2 V),
      ν T * (T.card : ℝ) = ν T * ((Fintype.card V : ℝ) - 1) := by
    intro T
    by_cases h0 : ν T = 0
    · simp [h0]
    · have hc := isSpanningTree_card hE (hν.2 T h0)
      rw [hc, Nat.cast_sub hpos, Nat.cast_one]
  simp_rw [hterm, ← sum_mul, hν.1.2, one_mul]

/-- **One-sided marginal bound to `ℓ₁` marginal distance** (`overview.tex:80`, corrected factor `2`):
if `ν` is a spanning tree distribution on a loopless graph `(V, E)`, `x ∈ InSpanningTreePolytope E x`,
`0 ≤ δ`, and `P_ν[e ∈ T] ≤ (1 + δ) x_e` for every `e ∈ E`, then
`∑_{e ∈ E} |P_ν[e ∈ T] - x_e| ≤ 2 (|V| - 1) δ`. -/
theorem sum_abs_marginal_sub_le_of_one_sided {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] {E : Finset (Sym2 V)} {ν : Finset (Sym2 V) → ℝ} {x : Sym2 V → ℝ} {δ : ℝ}
    (hE : ∀ e ∈ E, ¬ e.IsDiag) (hν : IsSpanningTreeDist E ν)
    (hpoly : InSpanningTreePolytope E x) (hδ : 0 ≤ δ)
    (hmarg : ∀ e ∈ E, marginal ν e ≤ (1 + δ) * x e) :
    ∑ e ∈ E, |marginal ν e - x e| ≤ 2 * ((Fintype.card V : ℝ) - 1) * δ := by
  classical
  set Epos := E.filter fun e => x e ≤ marginal ν e
  set Eneg := E.filter fun e => ¬ (x e ≤ marginal ν e)
  have hdisj : Disjoint Epos Eneg := disjoint_filter.mpr fun _ _ h1 h2 => h2 h1
  have hunion : Epos ∪ Eneg = E := filter_union_filter_not_eq _ E
  have hsum_eq : ∑ e ∈ E, (marginal ν e - x e) = 0 := by
    rw [sum_sub_distrib, sum_marginal_eq_card_sub_one hE hν, hpoly.1, sub_self]
  have hsplit_diff :
      ∑ e ∈ Epos, (marginal ν e - x e) + ∑ e ∈ Eneg, (marginal ν e - x e) = 0 := by
    rw [← sum_union hdisj, hunion, hsum_eq]
  have hsplit_abs :
      ∑ e ∈ E, |marginal ν e - x e| =
        ∑ e ∈ Epos, (marginal ν e - x e) + ∑ e ∈ Eneg, (x e - marginal ν e) := by
    conv_lhs => rw [← hunion]
    rw [sum_union hdisj]
    congr 1
    · refine sum_congr rfl fun e he => ?_
      have hle : x e ≤ marginal ν e := (mem_filter.mp he).2
      rw [abs_of_nonneg (by linarith)]
    · refine sum_congr rfl fun e he => ?_
      have hlt : marginal ν e < x e := lt_of_not_ge (mem_filter.mp he).2
      rw [abs_of_neg (by linarith)]
      ring
  have hneg_eq : ∑ e ∈ Eneg, (x e - marginal ν e) = ∑ e ∈ Epos, (marginal ν e - x e) := by
    have h1 : ∑ e ∈ Eneg, (x e - marginal ν e) = - ∑ e ∈ Eneg, (marginal ν e - x e) := by
      rw [← sum_neg_distrib]
      exact sum_congr rfl fun _ _ => by ring
    linarith
  have hpos_le : ∑ e ∈ Epos, (marginal ν e - x e) ≤ ∑ e ∈ E, δ * x e := by
    calc ∑ e ∈ Epos, (marginal ν e - x e)
        ≤ ∑ e ∈ Epos, δ * x e := by
          refine sum_le_sum fun e he => ?_
          linarith [hmarg e (mem_filter.mp he).1]
      _ ≤ ∑ e ∈ E, δ * x e :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ E) fun e he _ =>
            mul_nonneg hδ (hpoly.2.2 e he)
  have hsum_dx : ∑ e ∈ E, δ * x e = ((Fintype.card V : ℝ) - 1) * δ := by
    rw [← mul_sum, hpoly.1, mul_comm]
  linarith

/-! ### Precision choice and elementary bound on `[SV19, Theorem 10]` -/

/-- Precision parameter `k` passed to `[AGMOS10, Theorem 5.2]` on an `N`-vertex graph to achieve
total-variation error at most `1 / Q` via `[SV19, Theorem 10]`. -/
def agmosPrecision (N Q : ℕ) : ℕ :=
  max 1 (107584 * N ^ 12 * Q ^ 4)

private theorem card_completeEdges_mul_two {V : Type*} [Fintype V] [DecidableEq V] :
    2 * (completeEdges V).card = Fintype.card V * (Fintype.card V - 1) := by
  classical
  have h := sum_degreeIn_eq (T := completeEdges V) (fun _ h => mem_completeEdges.mp h) univ
  have hcut_univ : cut (completeEdges V) univ = ∅ := by
    ext e; induction e using Sym2.ind; simp [mem_cut]
  rw [edgesIn_univ, hcut_univ, card_empty, add_zero] at h
  have hdeg : ∀ v : V, degreeIn (completeEdges V) v = Fintype.card V - 1 := by
    intro v
    rw [← card_cut_singleton (fun _ h => mem_completeEdges.mp h) v]
    have hbij : ((univ : Finset V).erase v).card = (cut (completeEdges V) {v}).card := by
      refine card_bij (fun w _ => s(v, w)) ?_ ?_ ?_
      · intro w hw
        have hne : w ≠ v := ne_of_mem_erase hw
        rw [mem_cut]
        exact ⟨mem_completeEdges_mk.mpr hne.symm, Or.inl ⟨mem_singleton_self v, by simp [hne]⟩⟩
      · intro w₁ _ w₂ _ h
        rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨h1, h2⟩
        · exact h2
        · exact h2.trans h1
      · intro e he
        induction e using Sym2.ind with
        | _ a b =>
          rcases mem_cut.mp he with ⟨_, ⟨ha, hb⟩ | ⟨hb, ha⟩⟩
          · have hav : a = v := mem_singleton.mp ha
            have hbv : b ≠ v := by simpa using hb
            subst hav
            exact ⟨b, mem_erase.mpr ⟨hbv, mem_univ b⟩, rfl⟩
          · have hbv : b = v := mem_singleton.mp hb
            have hav : a ≠ v := by simpa using ha
            subst hbv
            exact ⟨a, mem_erase.mpr ⟨hav, mem_univ a⟩, Sym2.eq_swap⟩
    rw [← hbij, card_erase_of_mem (mem_univ v), card_univ]
  simp_rw [hdeg, sum_const, card_univ, smul_eq_mul] at h
  exact h.symm

private theorem log_le_four_sqrt_sqrt {t : ℝ} (ht : 0 < t) :
    Real.log t ≤ 4 * Real.sqrt (Real.sqrt t) := by
  have hs1 : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
  have hs2 : 0 < Real.sqrt (Real.sqrt t) := Real.sqrt_pos.mpr hs1
  have hpow : t = (Real.sqrt (Real.sqrt t)) ^ 4 := by
    have h1 : (Real.sqrt (Real.sqrt t)) ^ 2 = Real.sqrt t := Real.sq_sqrt hs1.le
    have h2 : (Real.sqrt t) ^ 2 = t := Real.sq_sqrt ht.le
    calc t = (Real.sqrt t) ^ 2 := h2.symm
      _ = ((Real.sqrt (Real.sqrt t)) ^ 2) ^ 2 := by rw [h1]
      _ = (Real.sqrt (Real.sqrt t)) ^ 4 := by ring
  conv_lhs => rw [hpow]
  rw [Real.log_pow]
  have hlog := Real.log_le_sub_one_of_pos hs2
  push_cast
  linarith

/-- The bound `R ≤ 5 n⁵ √k` on the radius of `[SV19, Theorem 10]`, with `δ₀ = (n - 1) / (2 k²)`. -/
private theorem sv19_R_le {n mR k : ℝ} (hn3 : 3 ≤ n) (hm1 : 1 ≤ mR)
    (hm : 2 * mR ≤ n * (n - 1)) (hk1 : 1 ≤ k) :
    mR * Real.sqrt mR *
        ((n - 2) * Real.log n + Real.log (2 * mR / ((n - 1) / (2 * k ^ 2)))) ≤
      5 * n ^ 5 * Real.sqrt k := by
  have hn0 : (0 : ℝ) ≤ n := by linarith
  have hn1_pos : (0 : ℝ) < n - 1 := by linarith
  have hk_pos : (0 : ℝ) < k := by linarith
  have hsk_ge1 : (1 : ℝ) ≤ Real.sqrt k := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hk1
  have hsk_sq : (Real.sqrt k) ^ 2 = k := Real.sq_sqrt hk_pos.le
  -- `2 m / δ₀ ≤ 2 n k²`.
  have hratio_le : 2 * mR / ((n - 1) / (2 * k ^ 2)) ≤ 2 * n * k ^ 2 := by
    rw [div_div_eq_mul_div, div_le_iff₀ hn1_pos]
    calc 2 * mR * (2 * k ^ 2) = (2 * k ^ 2) * (2 * mR) := by ring
      _ ≤ (2 * k ^ 2) * (n * (n - 1)) := mul_le_mul_of_nonneg_left hm (by positivity)
      _ = 2 * n * k ^ 2 * (n - 1) := by ring
  have hratio_pos : 0 < 2 * mR / ((n - 1) / (2 * k ^ 2)) := by
    have : (0 : ℝ) < mR := by linarith
    positivity
  -- `log (2 m / δ₀) ≤ 4 n √k`, through `√(√(2 n k²)) ≤ n √k`.
  have h2n : 2 * n ≤ n ^ 4 := by
    have h27 : (27 : ℝ) ≤ n ^ 3 := by
      have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 3) hn3 3
      norm_num at h
      exact h
    calc 2 * n ≤ n ^ 3 * n := mul_le_mul_of_nonneg_right (by linarith) hn0
      _ = n ^ 4 := by ring
  have hsqrt4 : Real.sqrt (Real.sqrt (2 * n * k ^ 2)) ≤ n * Real.sqrt k := by
    have h1 : Real.sqrt (2 * n * k ^ 2) ≤ (n * Real.sqrt k) ^ 2 := by
      rw [Real.sqrt_le_left (by positivity)]
      calc 2 * n * k ^ 2 ≤ n ^ 4 * k ^ 2 := mul_le_mul_of_nonneg_right h2n (by positivity)
        _ = n ^ 4 * ((Real.sqrt k) ^ 2) ^ 2 := by rw [hsk_sq]
        _ = ((n * Real.sqrt k) ^ 2) ^ 2 := by ring
    calc Real.sqrt (Real.sqrt (2 * n * k ^ 2))
        ≤ Real.sqrt ((n * Real.sqrt k) ^ 2) := Real.sqrt_le_sqrt h1
      _ = n * Real.sqrt k := Real.sqrt_sq (by positivity)
  have hlog_ratio : Real.log (2 * mR / ((n - 1) / (2 * k ^ 2))) ≤ 4 * n * Real.sqrt k := by
    calc Real.log (2 * mR / ((n - 1) / (2 * k ^ 2)))
        ≤ Real.log (2 * n * k ^ 2) := Real.log_le_log hratio_pos hratio_le
      _ ≤ 4 * Real.sqrt (Real.sqrt (2 * n * k ^ 2)) := log_le_four_sqrt_sqrt (by positivity)
      _ ≤ 4 * (n * Real.sqrt k) := by linarith
      _ = 4 * n * Real.sqrt k := by ring
  -- `(n - 2) log n ≤ n²`.
  have hlog_n : (n - 2) * Real.log n ≤ n ^ 2 := by
    have h1 : Real.log n ≤ n := by
      linarith [Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < n)]
    calc (n - 2) * Real.log n ≤ (n - 2) * n := mul_le_mul_of_nonneg_left h1 (by linarith)
      _ = n ^ 2 - 2 * n := by ring
      _ ≤ n ^ 2 := by linarith
  -- `m √m ≤ n³`.
  have hm_le_sq : mR ≤ n ^ 2 := by
    have h : n * (n - 1) = n ^ 2 - n := by ring
    linarith
  have hm32 : mR * Real.sqrt mR ≤ n ^ 3 := by
    have hsm : Real.sqrt mR ≤ n := by
      calc Real.sqrt mR ≤ Real.sqrt (n ^ 2) := Real.sqrt_le_sqrt hm_le_sq
        _ = n := Real.sqrt_sq hn0
    calc mR * Real.sqrt mR ≤ n ^ 2 * n :=
          mul_le_mul hm_le_sq hsm (Real.sqrt_nonneg _) (by positivity)
      _ = n ^ 3 := by ring
  have hinner_le : (n - 2) * Real.log n + Real.log (2 * mR / ((n - 1) / (2 * k ^ 2))) ≤
      5 * n ^ 2 * Real.sqrt k := by
    have h1 : n ^ 2 ≤ n ^ 2 * Real.sqrt k := le_mul_of_one_le_right (by positivity) hsk_ge1
    have hnn : n ≤ n ^ 2 := by
      calc n = n * 1 := by ring
        _ ≤ n * n := mul_le_mul_of_nonneg_left (by linarith) hn0
        _ = n ^ 2 := by ring
    have h2 : 4 * n * Real.sqrt k ≤ 4 * n ^ 2 * Real.sqrt k := by
      calc 4 * n * Real.sqrt k = (4 * Real.sqrt k) * n := by ring
        _ ≤ (4 * Real.sqrt k) * n ^ 2 := mul_le_mul_of_nonneg_left hnn (by positivity)
        _ = 4 * n ^ 2 * Real.sqrt k := by ring
    linarith
  calc mR * Real.sqrt mR *
        ((n - 2) * Real.log n + Real.log (2 * mR / ((n - 1) / (2 * k ^ 2))))
      ≤ mR * Real.sqrt mR * (5 * n ^ 2 * Real.sqrt k) :=
        mul_le_mul_of_nonneg_left hinner_le (by positivity)
    _ ≤ n ^ 3 * (5 * n ^ 2 * Real.sqrt k) := mul_le_mul_of_nonneg_right hm32 (by positivity)
    _ = 5 * n ^ 5 * Real.sqrt k := by ring

/-- The bound `δ₀ ≤ n⁶ / √k` for `δ₀ = (n - 1) / (2 k²)`. -/
private theorem sv19_delta_le {n k : ℝ} (hn3 : 3 ≤ n) (hk1 : 1 ≤ k) :
    (n - 1) / (2 * k ^ 2) ≤ n ^ 6 / Real.sqrt k := by
  have hk_pos : (0 : ℝ) < k := by linarith
  have hsk_pos : (0 : ℝ) < Real.sqrt k := Real.sqrt_pos.mpr hk_pos
  rw [div_le_div_iff₀ (by positivity) hsk_pos]
  have hsk_le : Real.sqrt k ≤ k ^ 2 := by
    rw [Real.sqrt_le_left (by positivity)]
    calc k = k ^ 1 := (pow_one k).symm
      _ ≤ k ^ 4 := pow_le_pow_right₀ hk1 (by norm_num)
      _ = (k ^ 2) ^ 2 := by ring
  have hn6 : n - 1 ≤ n ^ 6 := by
    have h : n ^ 1 ≤ n ^ 6 := pow_le_pow_right₀ (by linarith) (by norm_num)
    rw [pow_one] at h
    linarith
  calc (n - 1) * Real.sqrt k ≤ (n - 1) * k ^ 2 :=
        mul_le_mul_of_nonneg_left hsk_le (by linarith)
    _ ≤ n ^ 6 * k ^ 2 := mul_le_mul_of_nonneg_right hn6 (by positivity)
    _ ≤ n ^ 6 * k ^ 2 + n ^ 6 * k ^ 2 := le_add_of_nonneg_right (by positivity)
    _ = n ^ 6 * (2 * k ^ 2) := by ring

/-- For `N ≥ 3`, `1 ≤ Q`, `2 * m ≤ N * (N - 1)`, and `k = agmosPrecision N Q`, the explicit
`[SV19, Theorem 10]` stability bound at `ε = 2 * (N - 1) / k` is at most `1 / Q`. -/
theorem sv19_bound_le_inv {N m Q : ℕ} (hN : 3 ≤ N) (hQ : 1 ≤ Q)
    (hm_pos : 1 ≤ m) (hm : 2 * m ≤ N * (N - 1)) :
    let k : ℝ := (agmosPrecision N Q : ℝ)
    let n : ℝ := (N : ℝ)
    let mR : ℝ := (m : ℝ)
    let ε : ℝ := 2 * (n - 1) / k
    let δ₀ : ℝ := ε ^ 2 / (8 * (n - 1))
    let R : ℝ := mR * Real.sqrt mR * ((n - 2) * Real.log n + Real.log (2 * mR / δ₀))
    Real.sqrt (2 * (δ₀ + 4 * R * ε)) + Real.sqrt (2 * δ₀) ≤ 1 / (Q : ℝ) := by
  intro k n mR ε δ₀ R
  have hn3 : (3 : ℝ) ≤ n := by dsimp only [n]; exact_mod_cast hN
  have hQ1 : (1 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ
  have hQpos : (0 : ℝ) < (Q : ℝ) := by linarith
  have hn1_pos : (0 : ℝ) < n - 1 := by linarith
  have hm_posR : (1 : ℝ) ≤ mR := by dsimp only [mR]; exact_mod_cast hm_pos
  have hk_ge_nat : 107584 * N ^ 12 * Q ^ 4 ≤ agmosPrecision N Q := le_max_right _ _
  have hk_ge : (107584 : ℝ) * n ^ 12 * (Q : ℝ) ^ 4 ≤ k := by dsimp only [k, n]; exact_mod_cast hk_ge_nat
  have hk_ge1 : (1 : ℝ) ≤ k := by
    have : 1 ≤ agmosPrecision N Q := le_max_left _ _
    dsimp only [k]; exact_mod_cast this
  have hk_pos : (0 : ℝ) < k := by linarith
  have hsk_pos : (0 : ℝ) < Real.sqrt k := Real.sqrt_pos.mpr hk_pos
  have hsk_ge1 : (1 : ℝ) ≤ Real.sqrt k := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hk_ge1
  have hsk_sq : (Real.sqrt k) ^ 2 = k := Real.sq_sqrt hk_pos.le
  -- Simplify `δ₀` and bound `2 * mR / δ₀ ≤ 2 * n * k ^ 2`.
  have hδ₀_eq : δ₀ = (n - 1) / (2 * k ^ 2) := by
    dsimp only [δ₀, ε]
    field_simp [hn1_pos.ne', hk_pos.ne']
    ring
  have hδ₀_pos : 0 < δ₀ := by rw [hδ₀_eq]; positivity
  have hm_le_mul : 2 * mR ≤ n * (n - 1) := by
    have hcast : ((2 * m : ℕ) : ℝ) ≤ ((N * (N - 1) : ℕ) : ℝ) := by exact_mod_cast hm
    have hsub : ((N - 1 : ℕ) : ℝ) = n - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
    push_cast at hcast
    rw [hsub] at hcast
    exact hcast
  have hR_le : R ≤ 5 * n ^ 5 * Real.sqrt k := by
    have h := sv19_R_le hn3 hm_posR hm_le_mul hk_ge1
    dsimp only [R]
    rw [hδ₀_eq]
    exact h
  -- Bound `4 * R * ε ≤ 40 * n ^ 6 / √k`.
  have hε_le : ε ≤ 2 * n / k := by
    dsimp only [ε]
    exact div_le_div_of_nonneg_right (by linarith) hk_pos.le
  have hε_pos : 0 < ε := by dsimp only [ε]; positivity
  have h4Rε : 4 * R * ε ≤ 40 * n ^ 6 / Real.sqrt k := by
    have h1 : 4 * R * ε ≤ 4 * (5 * n ^ 5 * Real.sqrt k) * (2 * n / k) := by
      have h1a : 4 * R ≤ 4 * (5 * n ^ 5 * Real.sqrt k) := by linarith
      exact mul_le_mul h1a hε_le hε_pos.le (by positivity)
    have h2 : 4 * (5 * n ^ 5 * Real.sqrt k) * (2 * n / k) = 40 * n ^ 6 / Real.sqrt k := by
      have hdiv : Real.sqrt k / k = 1 / Real.sqrt k := by
        rw [div_eq_div_iff hk_pos.ne' hsk_pos.ne', one_mul, ← sq, hsk_sq]
      calc 4 * (5 * n ^ 5 * Real.sqrt k) * (2 * n / k)
          = 40 * n ^ 6 * (Real.sqrt k / k) := by ring
        _ = 40 * n ^ 6 * (1 / Real.sqrt k) := by rw [hdiv]
        _ = 40 * n ^ 6 / Real.sqrt k := by ring
    linarith
  -- Bound `δ₀ ≤ n ^ 6 / √k`.
  have hδ₀_le : δ₀ ≤ n ^ 6 / Real.sqrt k := by
    rw [hδ₀_eq]
    exact sv19_delta_le hn3 hk_ge1
  -- Combine into `2 * √(82 * n ^ 6 / √k) ≤ 1 / Q`.
  have h82_eq : 82 * n ^ 6 / Real.sqrt k = 2 * (n ^ 6 / Real.sqrt k + 40 * n ^ 6 / Real.sqrt k) := by
    ring
  have h40_nn : 0 ≤ 40 * n ^ 6 / Real.sqrt k := by positivity
  have hterm1 : Real.sqrt (2 * (δ₀ + 4 * R * ε)) ≤ Real.sqrt (82 * n ^ 6 / Real.sqrt k) :=
    Real.sqrt_le_sqrt (by rw [h82_eq]; linarith)
  have hterm2 : Real.sqrt (2 * δ₀) ≤ Real.sqrt (82 * n ^ 6 / Real.sqrt k) :=
    Real.sqrt_le_sqrt (by rw [h82_eq]; linarith)
  have hsk_lower : 328 * n ^ 6 * (Q : ℝ) ^ 2 ≤ Real.sqrt k := by
    rw [Real.le_sqrt (by positivity) hk_pos.le]
    have heq : (328 * n ^ 6 * (Q : ℝ) ^ 2) ^ 2 = 107584 * n ^ 12 * (Q : ℝ) ^ 4 := by ring
    linarith
  have hfinal_sq : 328 * n ^ 6 / Real.sqrt k ≤ 1 / (Q : ℝ) ^ 2 := by
    rw [div_le_div_iff₀ hsk_pos (by positivity)]
    linarith
  have htwo_sqrt : 2 * Real.sqrt (82 * n ^ 6 / Real.sqrt k) ≤ 1 / (Q : ℝ) := by
    have h2eq : 2 * Real.sqrt (82 * n ^ 6 / Real.sqrt k) =
        Real.sqrt (328 * n ^ 6 / Real.sqrt k) := by
      have h4 : (2 : ℝ) = Real.sqrt 4 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
      conv_lhs => rw [h4, ← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]
      congr 1; ring
    rw [h2eq]
    calc Real.sqrt (328 * n ^ 6 / Real.sqrt k)
        ≤ Real.sqrt (1 / (Q : ℝ) ^ 2) := Real.sqrt_le_sqrt hfinal_sq
      _ = 1 / (Q : ℝ) := by
          rw [Real.sqrt_div zero_le_one, Real.sqrt_one, Real.sqrt_sq hQpos.le]
  linarith

/-! ### The Algorithm 1 `λ` step and its polynomial-time computability -/

/-- Given a procedure `f` implementing `[AGMOS10, Theorem 5.2]`, compute weights `λ` for the split
Held–Karp solution `x` on `n + 1` cities (with `e₀ = splitEdge n`) to total-variation accuracy
`1 / Q`. -/
def computeLambda (f : (ℕ × List ℚ) × ℕ → List ℚ) (n : ℕ) (x : List ℚ) (Q : ℕ) : List ℚ :=
  f (((n + 1), zeroSplitEdge n x), agmosPrecision (n + 1) Q)

theorem computableInPolyTime_edgePairs :
    ComputableInPolyTime edgePairs encUnary (encList (encPair encUnary encUnary)) := by
  unfold edgePairs
  have hrange : ComputableInPolyTime List.range encUnary (encList encUnary) :=
    ComputableInPolyTime.range
  refine ComputableInPolyTime.flatMapWithInput hrange ?_
  have hinner_range : ComputableInPolyTime (fun p : ℕ × ℕ => List.range p.1)
      (encPair encUnary encUnary) (encList encUnary) :=
    hrange.comp (ComputableInPolyTime.fst encUnary encUnary)
  have hfilt : ComputableInPolyTime
      (fun p : ℕ × ℕ => (List.range p.1).filter (fun v => decide (p.2 < v)))
      (encPair encUnary encUnary) (encList encUnary) := by
    refine ComputableInPolyTime.filterWithInput hinner_range ?_
    exact ComputableInPolyTime.unary_lt' (by fun_prop) (by fun_prop)
  refine ComputableInPolyTime.mapWithInput hfilt ?_
  fun_prop

theorem computableInPolyTime_zeroSplitEdge :
    ComputableInPolyTime (fun p : ℕ × List ℚ => zeroSplitEdge p.1 p.2)
      (encPair encUnary (encList encRat)) (encList encRat) := by
  unfold zeroSplitEdge
  have hpairs : ComputableInPolyTime (fun p : ℕ × List ℚ => (edgePairs (p.1 + 1)).zipIdx)
      (encPair encUnary (encList encRat))
      (encList (encPair (encPair encUnary encUnary) encUnary)) := by
    have h1 : ComputableInPolyTime (fun p : ℕ × List ℚ => p.1 + 1)
        (encPair encUnary (encList encRat)) encUnary := by fun_prop
    exact (ComputableInPolyTime.zipIdx (encPair encUnary encUnary)).comp
      (computableInPolyTime_edgePairs.comp h1)
  refine ComputableInPolyTime.mapWithInput hpairs ?_
  refine ComputableInPolyTime.ite_decide ?_ (ComputableInPolyTime.const 0) ?_
  · have hleft : ComputableInPolyTime
        (fun x : (ℕ × List ℚ) × (ℕ × ℕ) × ℕ => x.2.1)
        (encPair (encPair encUnary (encList encRat))
          (encPair (encPair encUnary encUnary) encUnary))
        (encPair encUnary encUnary) := by fun_prop
    have hright : ComputableInPolyTime
        (fun x : (ℕ × List ℚ) × (ℕ × ℕ) × ℕ => (0, x.1.1))
        (encPair (encPair encUnary (encList encRat))
          (encPair (encPair encUnary encUnary) encUnary))
        (encPair encUnary encUnary) := by fun_prop
    exact (ComputableInPolyTime.beq hleft hright).of_enc_eq fun x =>
      congrArg encBool (by by_cases h : x.2.1 = (0, x.1.1) <;> simp [h])
  · have hxs : ComputableInPolyTime
        (fun x : (ℕ × List ℚ) × (ℕ × ℕ) × ℕ => x.1.2)
        (encPair (encPair encUnary (encList encRat))
          (encPair (encPair encUnary encUnary) encUnary))
        (encList encRat) :=
      (ComputableInPolyTime.snd encUnary (encList encRat)).comp
        (ComputableInPolyTime.fst _ _)
    have hidx : ComputableInPolyTime
        (fun x : (ℕ × List ℚ) × (ℕ × ℕ) × ℕ => x.2.2)
        (encPair (encPair encUnary (encList encRat))
          (encPair (encPair encUnary encUnary) encUnary))
        encUnary :=
      (ComputableInPolyTime.snd (encPair encUnary encUnary) encUnary).comp
        (ComputableInPolyTime.snd _ _)
    exact ComputableInPolyTime.listGetDWithInput hxs hidx 0

section PolyTimeLocal
attribute [local irreducible] encUnary encRat encList encPair

theorem computableInPolyTime_agmosPrecision :
    ComputableInPolyTime (fun p : ℕ × ℕ => agmosPrecision p.1 p.2)
      (encPair encUnary encUnary) encUnary := by
  unfold agmosPrecision
  have h1 : ComputableInPolyTime (fun p : ℕ × ℕ => p.1 ^ 12) (encPair encUnary encUnary) encUnary :=
    (ComputableInPolyTime.unary_pow 12).comp' (ComputableInPolyTime.fst encUnary encUnary)
  have h2 : ComputableInPolyTime (fun p : ℕ × ℕ => p.2 ^ 4) (encPair encUnary encUnary) encUnary :=
    (ComputableInPolyTime.unary_pow 4).comp' (ComputableInPolyTime.snd encUnary encUnary)
  have h3 : ComputableInPolyTime (fun p : ℕ × ℕ => 107584 * p.1 ^ 12 * p.2 ^ 4)
      (encPair encUnary encUnary) encUnary := by
    have ha : ComputableInPolyTime (fun p : ℕ × ℕ => 107584 * p.1 ^ 12)
        (encPair encUnary encUnary) encUnary :=
      ComputableInPolyTime.unary_mul.comp' ((ComputableInPolyTime.const 107584).prod h1)
    exact ComputableInPolyTime.unary_mul.comp' (ha.prod h2)
  exact ComputableInPolyTime.unary_max.comp' ((ComputableInPolyTime.const 1).prod h3)

/-- `computeLambda f` is computable in polynomial time whenever `f` is. -/
theorem computeLambda_polyTime {f : (ℕ × List ℚ) × ℕ → List ℚ}
    (hf : ComputableInPolyTime f
      (encPair (encPair encUnary (encList encRat)) encUnary)
      (encList encRat)) :
    ComputableInPolyTime (fun p : (ℕ × List ℚ) × ℕ => computeLambda f p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary (encList encRat)) encUnary)
      (encList encRat) := by
  have hfst := ComputableInPolyTime.fst (encPair encUnary (encList encRat)) encUnary
  have hsnd := ComputableInPolyTime.snd (encPair encUnary (encList encRat)) encUnary
  have hn := (ComputableInPolyTime.fst encUnary (encList encRat)).comp' hfst
  have hN := ComputableInPolyTime.unary_add.comp' (hn.prod (ComputableInPolyTime.const 1))
  have hz := computableInPolyTime_zeroSplitEdge.comp' hfst
  have hk := computableInPolyTime_agmosPrecision.comp' (hN.prod hsnd)
  exact hf.comp' ((hN.prod hz).prod hk)

end PolyTimeLocal

/-! ### Correctness of the Algorithm 1 `λ` step -/

/-- **Main theorem of Step 2 of Algorithm 1**: from `AGMOS_Theorem_5_2_Statement` and
`SV19_Theorem_10_Statement`, there is a polynomial-time computable function `g` that takes the
number of original cities `n`, the split Held–Karp LP solution `x` on `n + 1` vertices (layout
`edgePairs (n + 1)`), and an inverse accuracy `Q ≥ 1` (in unary), and outputs rational weights `λ`
such that for `E = supportEdges x0 \ {splitEdge n}` and `μ` with `IsMaxEntropyDist E x0 μ`:
1. `λ` is positive on `E` and zero outside `E` (so `lambdaUniform E λ` is `λ`-uniform),
2. `P_{μ_λ}[e ∈ T] ≤ (1 + 1 / (2 Q)) x0_e` for every `e ∈ E`,
3. `∑ T, |lambdaUniform E λ T - μ T| ≤ 1 / Q`. -/
theorem computeLambda_spec
    (hAGMOS : AGMOS_Theorem_5_2_Statement)
    (hSV19 : SV19_Theorem_10_Statement) :
    ∃ g : (ℕ × List ℚ) × ℕ → List ℚ,
      ComputableInPolyTime g
        (encPair (encPair encUnary (encList encRat)) encUnary)
        (encList encRat) ∧
      ∀ (n : ℕ) (x : List ℚ) (Q : ℕ) (μ : Finset (Sym2 (Fin (n + 1))) → ℝ),
        let x0 := edgeVec (n + 1) x
        let E := supportEdges x0 \ {splitEdge n}
        let lam := edgeVec (n + 1) (g ((n, x), Q))
        2 ≤ n →
        1 ≤ Q →
        IsHeldKarpFeasible x0 →
        x0 (splitEdge n) = 1 →
        IsMaxEntropyDist E x0 μ →
        (∀ e ∈ E, 0 < lam e) ∧
        (∀ e ∉ E, lam e = 0) ∧
        IsLambdaUniform E (lambdaUniform E lam) ∧
        (∀ e ∈ E, marginal (lambdaUniform E lam) e ≤ (1 + 1 / (2 * (Q : ℝ))) * x0 e) ∧
        ∑ T, |lambdaUniform E lam T - μ T| ≤ 1 / (Q : ℝ) := by
  obtain ⟨f, hf_pt, hf_spec⟩ := hAGMOS
  refine ⟨fun p => computeLambda f p.1.1 p.1.2 p.2, computeLambda_polyTime hf_pt, ?_⟩
  intro n x Q μ x0 E lam hn hQ hx0 he0 hμ
  have hn0 : 0 < n := by omega
  let zList := zeroSplitEdge n x
  let zVec := edgeVec (n + 1) zList
  have hzVec : ∀ e, zVec e = if e = splitEdge n then 0 else x0 e :=
    edgeVec_zeroSplitEdge hn0 x
  have hzVec_fun : zVec = fun e => if e = splitEdge n then 0 else x0 e := funext hzVec
  have hzero := inSpanningTreePolytope_zeroEdge hx0 (splitU0_ne_splitV0 hn0) he0
  change posSupportEdges (fun e => if e = splitEdge n then 0 else x0 e) = E ∧
    InSpanningTreePolytope (posSupportEdges (fun e => if e = splitEdge n then 0 else x0 e))
      (fun e => if e = splitEdge n then 0 else x0 e) at hzero
  rw [← hzVec_fun] at hzero
  have hE_eq : posSupportEdges zVec = E := hzero.1
  have hpoly_z : InSpanningTreePolytope (posSupportEdges zVec) zVec := hzero.2
  have hk1 : 1 ≤ agmosPrecision (n + 1) Q := le_max_left _ _
  have hag := hf_spec (n + 1) zList (agmosPrecision (n + 1) Q) hk1 hpoly_z
  change (∀ e ∈ posSupportEdges zVec, 0 < lam e) ∧
      (∀ e ∉ posSupportEdges zVec, lam e = 0) ∧
      (∀ e ∈ posSupportEdges zVec,
        marginal (lambdaUniform (posSupportEdges zVec) lam) e ≤
          (1 + 1 / (agmosPrecision (n + 1) Q : ℝ)) * zVec e) at hag
  rw [hE_eq] at hag
  have hlam_pos : ∀ e ∈ E, 0 < lam e := hag.1
  have hlam_zero : ∀ e ∉ E, lam e = 0 := hag.2.1
  have hz_eq_x0 : ∀ e ∈ E, zVec e = x0 e := by
    intro e he
    have hne : e ≠ splitEdge n := by simpa using (mem_sdiff.mp he).2
    rw [hzVec e]; simp only [hne, ↓reduceIte]
  have hE_noloop : ∀ e ∈ E, ¬ e.IsDiag := fun e he =>
    mem_completeEdges.mp (supportEdges_subset_completeEdges x0 (mem_sdiff.mp he).1)
  have hpoly_x0 : InSpanningTreePolytope E x0 :=
    fact_2_1 hx0 (splitU0_ne_splitV0 hn0) he0
  have hlu : IsLambdaUniform E (lambdaUniform E lam) :=
    isLambdaUniform_of_pos_of_inSpanningTreePolytope hE_noloop hpoly_x0 hlam_pos
  have hν_dist : IsSpanningTreeDist E (lambdaUniform E lam) :=
    isLambdaUniform_isSpanningTreeDist hlu
  set k : ℕ := agmosPrecision (n + 1) Q
  have hk_ge : 107584 * (n + 1) ^ 12 * Q ^ 4 ≤ k := le_max_right _ _
  have hk_posR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hk1)
  have hmarg_k : ∀ e ∈ E, marginal (lambdaUniform E lam) e ≤ (1 + 1 / (k : ℝ)) * x0 e := by
    intro e he
    have h := hag.2.2 e he
    rwa [hz_eq_x0 e he] at h
  -- Strengthen `1 / k ≤ 1 / (2 * Q)`.
  have hk_ge_2Q : 2 * Q ≤ k := by
    have h1 : 1 ≤ (n + 1) ^ 12 := Nat.one_le_pow _ _ (by omega)
    have h2 : Q ≤ Q ^ 4 := by
      have : Q ^ 1 ≤ Q ^ 4 := Nat.pow_le_pow_right hQ (by omega)
      simpa using this
    have h3 : 107584 * 1 * Q ≤ 107584 * (n + 1) ^ 12 * Q ^ 4 :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ h1) h2
    omega
  have hmarg_2Q : ∀ e ∈ E, marginal (lambdaUniform E lam) e ≤ (1 + 1 / (2 * (Q : ℝ))) * x0 e := by
    intro e he
    have hinv : (1 : ℝ) / (k : ℝ) ≤ 1 / (2 * (Q : ℝ)) := by
      have hQpos : (0 : ℝ) < 2 * (Q : ℝ) := by positivity
      have hcast : 2 * (Q : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_ge_2Q
      exact one_div_le_one_div_of_le hQpos hcast
    have hxnn : 0 ≤ x0 e := hx0.2.2.1 e
    exact (hmarg_k e he).trans (mul_le_mul_of_nonneg_right (by linarith) hxnn)
  -- Convert one-sided marginals to `ℓ₁` marginal distance.
  have hl1 : ∑ e ∈ E, |marginal (lambdaUniform E lam) e - x0 e| ≤
      2 * ((Fintype.card (Fin (n + 1)) : ℝ) - 1) * (1 / (k : ℝ)) :=
    sum_abs_marginal_sub_le_of_one_sided hE_noloop hν_dist hpoly_x0 (by positivity) hmarg_k
  -- Apply `SV19_Theorem_10_Statement`.
  have hcardN : Fintype.card (Fin (n + 1)) = n + 1 := Fintype.card_fin (n + 1)
  have hN3 : 3 ≤ Fintype.card (Fin (n + 1)) := by omega
  set ε : ℝ := 2 * (((n + 1 : ℕ) : ℝ) - 1) / (k : ℝ)
  have hε_pos : 0 < ε := by
    have : (1 : ℝ) < ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 < n + 1 by omega)
    dsimp only [ε]; positivity
  have hl1' : ∑ e ∈ E, |marginal (lambdaUniform E lam) e - x0 e| ≤ ε := by
    simpa only [hcardN, ε, mul_one_div] using hl1
  have hsv := hSV19 (Fin (n + 1)) E x0 lam μ ε hN3 hE_noloop hμ hlam_pos hε_pos hl1'
  -- Verify `1 ≤ E.card` and `2 * E.card ≤ (n + 1) * n`.
  have hm_pos : 1 ≤ E.card := by
    obtain ⟨T₀, hT₀⟩ := spanningTrees_nonempty_of_inSpanningTreePolytope hE_noloop hpoly_x0
    have hT₀_tree : IsSpanningTree E T₀ :=
      (by simpa [spanningTrees] using hT₀ : T₀ ⊆ E ∧ IsSpanningTree E T₀).2
    have hT₀_card : T₀.card = n := by
      have := isSpanningTree_card hE_noloop hT₀_tree
      omega
    have hle : T₀.card ≤ E.card := card_le_card hT₀_tree.1
    omega
  have hm_le : 2 * E.card ≤ (n + 1) * (n + 1 - 1) := by
    have hsub : E ⊆ completeEdges (Fin (n + 1)) :=
      Subset.trans sdiff_subset (supportEdges_subset_completeEdges x0)
    have hce := card_completeEdges_mul_two (V := Fin (n + 1))
    rw [hcardN] at hce
    have := card_le_card hsub
    omega
  have hbound := sv19_bound_le_inv (N := n + 1) (m := E.card) (Q := Q) (by omega) hQ hm_pos hm_le
  simp only [hcardN] at hsv
  exact ⟨hlam_pos, hlam_zero, hlu, hmarg_2Q, hsv.trans hbound⟩

/-- Specialization of `computeLambda_spec` to `Q = 10 ^ 36 * n`, giving total-variation distance
at most `10⁻³⁶ / n` and one-sided marginal factor at most `1 + 1 / (2 * 10^36 * n)` (hence
`≤ 1 + 5 · 10⁻³⁷`, matching `MetricTSP/Overview/TourBound.lean`). -/
theorem computeLambda_for_tourBound
    (hAGMOS : AGMOS_Theorem_5_2_Statement)
    (hSV19 : SV19_Theorem_10_Statement) :
    ∃ g : ℕ × List ℚ → List ℚ,
      ComputableInPolyTime g
        (encPair encUnary (encList encRat))
        (encList encRat) ∧
      ∀ (n : ℕ) (x : List ℚ) (μ : Finset (Sym2 (Fin (n + 1))) → ℝ),
        let x0 := edgeVec (n + 1) x
        let E := supportEdges x0 \ {splitEdge n}
        let lam := edgeVec (n + 1) (g (n, x))
        2 ≤ n →
        IsHeldKarpFeasible x0 →
        x0 (splitEdge n) = 1 →
        IsMaxEntropyDist E x0 μ →
        (∀ e ∈ E, 0 < lam e) ∧
        (∀ e ∉ E, lam e = 0) ∧
        IsLambdaUniform E (lambdaUniform E lam) ∧
        (∀ e ∈ E, marginal (lambdaUniform E lam) e ≤
          (1 + 1 / (2 * (10 ^ 36 : ℝ) * (n : ℝ))) * x0 e) ∧
        ∑ T, |lambdaUniform E lam T - μ T| ≤ 1 / ((10 ^ 36 : ℝ) * (n : ℝ)) := by
  obtain ⟨g₀, hg₀_pt, hg₀_spec⟩ := computeLambda_spec hAGMOS hSV19
  have hQ_pt : ComputableInPolyTime (fun p : ℕ × List ℚ => 10 ^ 36 * p.1)
      (encPair encUnary (encList encRat)) encUnary :=
    ComputableInPolyTime.unary_mul.comp
      ((ComputableInPolyTime.const (10 ^ 36)).prod (ComputableInPolyTime.fst _ _))
  refine ⟨fun p => g₀ (p, 10 ^ 36 * p.1), hg₀_pt.comp (ComputableInPolyTime.id'.prod hQ_pt), ?_⟩
  intro n x μ x0 E lam hn hx0 he0 hμ
  have hQ : 1 ≤ 10 ^ 36 * n := by
    have : 1 ≤ 10 ^ 36 := Nat.one_le_pow _ _ (by omega)
    exact Nat.mul_pos this (by omega)
  have hres := hg₀_spec n x (10 ^ 36 * n) μ hn hQ hx0 he0 hμ
  have hcastQ : ((10 ^ 36 * n : ℕ) : ℝ) = (10 ^ 36 : ℝ) * (n : ℝ) := by
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  refine ⟨hres.1, hres.2.1, hres.2.2.1, ?_, ?_⟩
  · intro e he
    have h := hres.2.2.2.1 e he
    rw [hcastQ] at h
    convert h using 2
    ring
  · have h := hres.2.2.2.2
    rw [hcastQ] at h
    exact h

end MetricTSP
