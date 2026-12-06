module

public import MetricTSP.Hierarchy.Defs
public import MetricTSP.GoodEdges.Defs
public import MetricTSP.Basic.SpanningTrees

import MetricTSP.Hierarchy.Basic
import MetricTSP.Cuts.Basic
import Mathlib.Tactic.Linarith

/-!
# Definitions for the Matching Lemma (Section 6)

Formalization of **Definition 6.1** (`tar:epsF`, `matching.tex:25–27`), the parameters `F_u` and
`Z_u` (`matching.tex:37–38`), the Section 6 subset notation (`matching.tex:59–64`), and the
statement of **Lemma 6.2** (`lem:matching`, `matching.tex:29–40`):

* `IsFractional ε_F z`: `z` is `ε_F`-fractional when `ε_F ≤ z ≤ 1 - ε_F` (Definition 6.1).
* `matchingF H ε_F ε_B u`: `F_u = 1 - ε_B · 1_{x(δ↑(u)) is ε_F-fractional}`.
* `matchingZ H S ε_F u`: `Z_u = 1 + 1_{|𝒜(S)| ≥ 4 ∧ x(δ↑(u)) < ε_F}` (with strict `< ε_F` at the
  boundary; see `Lemma_6_2_Statement` and `corrections/paper.md`, "Lemma 6.2, the case
  `x(δ↑(u)) = ε_F`").
* `cutUpSet H W` (`δ↑(W)`), `cutAcrossSet H W` (`δ→(W)`), `incidentBundlePairs H S u` (the pairs
  indexing `δ→(u)`), `incidentBundlePairsSet H S W` (the pairs indexing `δ→(W)`),
  `goodBundlePairs H μ ε₁₂ S`, and `badBundlePairs H μ ε₁₂ S`.
* `BadEdgeProps H μ ε₁₂ S`: the two conclusions of Theorem 5.14 (`thm:badedges`) for a degree cut
  `S` (`x(δ↑(u)) ≤ 1/2 + 9 ε_{1/2}` for every endpoint `u` of a bad bundle, and at most one bad
  bundle incident to each atom `u ∈ 𝒜(S)`).
* `Lemma_6_2_Statement`: the exact statement of the Matching Lemma (Lemma 6.2) for Section 7.
-/

namespace MetricTSP

open Finset

@[expose] public section

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {x₀ : Sym2 V → ℝ} {u₀ v₀ : V} {ε_η : ℝ}

/-- **Definition 6.1** (`tar:epsF`, `matching.tex:25–27`):
a real number `z` (used for `z = x(δ↑(u)) ≥ 0`) is *`ε_F`-fractional* if `ε_F ≤ z ≤ 1 - ε_F`.
See `corrections/paper.md`, "Lemma 6.2, the case `x(δ↑(u)) = ε_F`". -/
def IsFractional (ε_F z : ℝ) : Prop :=
  ε_F ≤ z ∧ z ≤ 1 - ε_F

open Classical in
/-- The parameter `F_u := 1 - ε_B · 1_{x(δ↑(u)) is ε_F-fractional}` of Lemma 6.2
(`tar:Fu`, `matching.tex:37`). -/
noncomputable def matchingF (H : Hierarchy x₀ u₀ v₀ ε_η) (ε_F ε_B : ℝ) (u : Finset V) : ℝ :=
  if IsFractional ε_F (H.bundleWeight (H.cutUp u)) then 1 - ε_B else 1

open Classical in
/-- The parameter `Z_u := 1 + 1_{|𝒜(S)| ≥ 4, x(δ↑(u)) < ε_F}` of Lemma 6.2
(`tar:Zu`, `matching.tex:38`).

Departure from the paper: `matching.tex:38` writes `x(δ↑(u)) ≤ ε_F`, which overlaps with
Definition 6.1 (`ε_F ≤ z ≤ 1 - ε_F`) at `x(δ↑(u)) = ε_F` (where both `F_u = 1 - ε_B` and `Z_u = 2`
trigger, contradicting Section 7's `F_u = 1` assumption at `payment.tex:197, 505, 511, 515`).
Using strict `x(δ↑(u)) < ε_F` keeps Definition 6.1 closed and partitions the cases cleanly in both
Section 6 and Section 7. See `corrections/paper.md`, "Lemma 6.2, the case `x(δ↑(u)) = ε_F`". -/
noncomputable def matchingZ (H : Hierarchy x₀ u₀ v₀ ε_η) (S : Finset V) (ε_F : ℝ)
    (u : Finset V) : ℝ :=
  if 4 ≤ (H.children S).card ∧ H.bundleWeight (H.cutUp u) < ε_F then 2 else 1

/-- `δ↑(W) := ⋃_{u ∈ W} δ↑(u)` (`matching.tex:62`). -/
noncomputable def cutUpSet (H : Hierarchy x₀ u₀ v₀ ε_η) (W : Finset (Finset V)) : Finset (Sym2 V) :=
  W.biUnion H.cutUp

/-- `δ→(W) := ⋃_{u ∈ W} δ→(u)` (`matching.tex:63`). Note that `δ→(W)` includes edges between
atoms in `W`, as well as edges between `W` and `𝒜(S) \ W`. -/
noncomputable def cutAcrossSet (H : Hierarchy x₀ u₀ v₀ ε_η) (W : Finset (Finset V)) :
    Finset (Sym2 V) :=
  W.biUnion H.cutAcross

/-- The unordered pairs `p = s(u, v) ∈ H.topBundlePairs S` incident to a child `u ∈ 𝒜(S)`,
indexing the top edge bundles in `δ→(u)`. -/
def incidentBundlePairs (H : Hierarchy x₀ u₀ v₀ ε_η) (S u : Finset V) :
    Finset (Sym2 (Finset V)) :=
  (H.topBundlePairs S).filter fun p => u ∈ p

/-- The unordered pairs `p ∈ H.topBundlePairs S` with at least one endpoint in `W ⊆ 𝒜(S)`,
indexing the top edge bundles in `δ→(W)`. -/
def incidentBundlePairsSet (H : Hierarchy x₀ u₀ v₀ ε_η) (S : Finset V)
    (W : Finset (Finset V)) : Finset (Sym2 (Finset V)) :=
  (H.topBundlePairs S).filter fun p => ∃ u ∈ W, u ∈ p

open Classical in
/-- The good top edge bundle pairs in `E→(S)`. -/
noncomputable def goodBundlePairs (H : Hierarchy x₀ u₀ v₀ ε_η) (μ : Finset (Sym2 V) → ℝ)
    (ε₁₂ : ℝ) (S : Finset V) : Finset (Sym2 (Finset V)) :=
  (H.topBundlePairs S).filter (IsGoodTopBundlePair H μ ε₁₂)

open Classical in
/-- The bad top edge bundle pairs in `E→(S)`. -/
noncomputable def badBundlePairs (H : Hierarchy x₀ u₀ v₀ ε_η) (μ : Finset (Sym2 V) → ℝ)
    (ε₁₂ : ℝ) (S : Finset V) : Finset (Sym2 (Finset V)) :=
  (H.topBundlePairs S).filter (IsBadTopBundlePair H μ ε₁₂)

/-- The two structural consequences of **Theorem 5.14** (`thm:badedges`, `probabilistic.tex:40–47`)
for a degree cut `S ∈ ℋ`:
1. Every endpoint `u` of a bad top edge bundle `(u, v)` in `S` has
   `x(δ↑(u)) ≤ 1/2 + 9 ε_{1/2}`.
2. Every atom `u ∈ 𝒜(S)` is incident to at most one bad top edge bundle in `S`. -/
def BadEdgeProps (H : Hierarchy x₀ u₀ v₀ ε_η) (μ : Finset (Sym2 V) → ℝ) (ε₁₂ : ℝ)
    (S : Finset V) : Prop :=
  (∀ u ∈ H.children S, ∀ v ∈ H.children S, u ≠ v →
    IsBadTopBundle H μ ε₁₂ u v →
    H.bundleWeight (H.cutUp u) ≤ 1 / 2 + 9 * ε₁₂) ∧
  (∀ u ∈ H.children S, ∀ v₁ ∈ H.children S, ∀ v₂ ∈ H.children S,
    u ≠ v₁ → u ≠ v₂ →
    IsBadTopBundle H μ ε₁₂ u v₁ → IsBadTopBundle H μ ε₁₂ u v₂ → v₁ = v₂)

/-- **Lemma 6.2** (`lem:matching`, "Matching Lemma", `matching.tex:29–40`), the statement:

> For any degree cut `S ∈ ℋ`, `0 ≤ ε_{1/2} ≤ 0.0002`, `ε_η ≤ ε_{1/2}²`, `ε_F ≤ 1/10`,
> `ε_B ≥ 21 ε_{1/2}`, `α ≥ 2 ε_η`, there is a matching `m_{e, u} ≥ 0` from good edge bundles in
> `E→(S)` to edges in `δ(S)` (vanishing outside good bundles incident to `u`) such that:
> * Eq. (26) (`eq:uvbadematch`): `m_{e, u} F_u + m_{e, v} F_v ≤ x_e (1 + α)` for every bundle
>   `e = (u, v)` of `S`;
> * Eq. (27) (`eq:matchedamount`): `∑_{e ∈ δ→(u)} m_{e, u} = x(δ↑(u)) Z_u` for every `u ∈ 𝒜(S)`.

Departure from the paper:
1. We restrict to degree cuts `H.IsDegreeCut S` (the printed statement says "any `S ∈ ℋ`", which
   fails on 2-child triangle polygon cuts). See `corrections/paper.md`, "Lemma 6.2, polygon cuts".
   Under `Hierarchy` (see `README.md`, "Where the proof departs from the paper"), every non-leaf
   degree cut has `|𝒜(S)| ≥ 3`, while singleton leaf degree cuts have `𝒜(S) = ∅` and are satisfied
   vacuously by `m = 0`.
2. The printed statement omits `0 ≤ ε_{1/2}` (without which negative `ε_B` makes `F_u` arbitrarily
   large and falsifies Eq. (26)) and `ε_η ≤ ε_{1/2}²` (needed by Theorem 5.14 and Claim 6.5). No
   upper bound on `ε_B` or lower bound on `ε_F` is required in the statement.
3. The printed statement omits `m p u ≥ 0` and `m p u = 0` outside good bundles in `E→(S)` incident
   to `u` (constructed by the proof and used in Section 7, `payment.tex:109, 124, 567`). See
   `corrections/paper.md`, "Lemma 6.2, the hypotheses on the constants and on `m`".
4. We use strict `x(δ↑(u)) < ε_F` in `matchingZ` (`Z_u`), resolving the boundary overlap with
   Definition 6.1 at `x(δ↑(u)) = ε_F`. See `corrections/paper.md`, "Lemma 6.2, the case
   `x(δ↑(u)) = ε_F`". -/
def Lemma_6_2_Statement : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (x₀ : Sym2 V → ℝ) (u₀ v₀ : V)
    (ε_η ε₁₂ ε_F ε_B α : ℝ) (H : Hierarchy x₀ u₀ v₀ ε_η) (μ : Finset (Sym2 V) → ℝ)
    (S : Finset V),
    IsHeldKarpFeasible x₀ → u₀ ≠ v₀ → x₀ s(u₀, v₀) = 1 →
    IsMaxEntropyDist H.E x₀ μ →
    H.IsDegreeCut S →
    0 ≤ ε₁₂ → ε₁₂ ≤ 1 / 5000 → ε_η ≤ ε₁₂ ^ 2 →
    ε_F ≤ 1 / 10 → 21 * ε₁₂ ≤ ε_B → 2 * ε_η ≤ α →
    ∃ m : Sym2 (Finset V) → Finset V → ℝ,
      (∀ p u, 0 ≤ m p u) ∧
      (∀ p u, ¬ (p ∈ H.topBundlePairs S ∧ u ∈ p ∧ IsGoodTopBundlePair H μ ε₁₂ p) → m p u = 0) ∧
      (∀ u ∈ H.children S, ∀ v ∈ H.children S, u ≠ v →
        m s(u, v) u * matchingF H ε_F ε_B u + m s(u, v) v * matchingF H ε_F ε_B v ≤
          H.bundleWeight (H.topBundle u v) * (1 + α)) ∧
      (∀ u ∈ H.children S,
        ∑ p ∈ incidentBundlePairs H S u, m p u =
          H.bundleWeight (H.cutUp u) * matchingZ H S ε_F u)

end -- @[expose] public section

public section

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {x₀ : Sym2 V → ℝ} {u₀ v₀ : V} {ε_η : ℝ}

/-! ### Basic properties of `matchingF`, `matchingZ`, and Section 6 bundle notation -/

theorem matchingF_of_isFractional (H : Hierarchy x₀ u₀ v₀ ε_η) {ε_F ε_B : ℝ} {u : Finset V}
    (h : IsFractional ε_F (H.bundleWeight (H.cutUp u))) :
    matchingF H ε_F ε_B u = 1 - ε_B := by
  classical
  simp [matchingF, h]

theorem matchingF_of_not_isFractional (H : Hierarchy x₀ u₀ v₀ ε_η) {ε_F ε_B : ℝ} {u : Finset V}
    (h : ¬ IsFractional ε_F (H.bundleWeight (H.cutUp u))) :
    matchingF H ε_F ε_B u = 1 := by
  classical
  simp [matchingF, h]

theorem matchingF_le_one (H : Hierarchy x₀ u₀ v₀ ε_η) {ε_F ε_B : ℝ} (hε_B : 0 ≤ ε_B)
    (u : Finset V) : matchingF H ε_F ε_B u ≤ 1 := by
  classical
  unfold matchingF
  split_ifs <;> linarith

theorem one_sub_le_matchingF (H : Hierarchy x₀ u₀ v₀ ε_η) {ε_F ε_B : ℝ} (hε_B : 0 ≤ ε_B)
    (u : Finset V) : 1 - ε_B ≤ matchingF H ε_F ε_B u := by
  classical
  unfold matchingF
  split_ifs <;> linarith

theorem matchingF_pos (H : Hierarchy x₀ u₀ v₀ ε_η) {ε_F ε_B : ℝ} (hε_B : ε_B < 1)
    (u : Finset V) : 0 < matchingF H ε_F ε_B u := by
  classical
  unfold matchingF
  split_ifs <;> linarith

/-- `matchingF` is antitone in `ε_B`: used in `lemma_6_2` to lift the flow built at
`ε_{B,0} = 21 ε_{1/2}` to any `ε_B ≥ 21 ε_{1/2}` (see `corrections/paper.md`, "Lemma 6.2, large
`ε_B`"). -/
theorem matchingF_anti (H : Hierarchy x₀ u₀ v₀ ε_η) {ε_F ε_B₁ ε_B₂ : ℝ} (h : ε_B₁ ≤ ε_B₂)
    (u : Finset V) : matchingF H ε_F ε_B₂ u ≤ matchingF H ε_F ε_B₁ u := by
  classical
  unfold matchingF
  split_ifs <;> linarith

theorem matchingZ_of_lt (H : Hierarchy x₀ u₀ v₀ ε_η) {S : Finset V} {ε_F : ℝ} {u : Finset V}
    (hcard : 4 ≤ (H.children S).card) (hlt : H.bundleWeight (H.cutUp u) < ε_F) :
    matchingZ H S ε_F u = 2 := by
  classical
  simp [matchingZ, hcard, hlt]

theorem matchingZ_of_le (H : Hierarchy x₀ u₀ v₀ ε_η) {S : Finset V} {ε_F : ℝ} {u : Finset V}
    (hle : ε_F ≤ H.bundleWeight (H.cutUp u)) :
    matchingZ H S ε_F u = 1 := by
  classical
  unfold matchingZ
  rw [ite_eq_right_iff]
  intro ⟨_, hlt⟩
  linarith

theorem matchingZ_of_card_lt (H : Hierarchy x₀ u₀ v₀ ε_η) {S : Finset V} {ε_F : ℝ} {u : Finset V}
    (hcard : (H.children S).card < 4) :
    matchingZ H S ε_F u = 1 := by
  classical
  unfold matchingZ
  rw [ite_eq_right_iff]
  intro ⟨h4, _⟩
  omega

theorem one_le_matchingZ (H : Hierarchy x₀ u₀ v₀ ε_η) (S : Finset V) (ε_F : ℝ) (u : Finset V) :
    1 ≤ matchingZ H S ε_F u := by
  classical
  unfold matchingZ
  split_ifs <;> norm_num

theorem matchingZ_le_two (H : Hierarchy x₀ u₀ v₀ ε_η) (S : Finset V) (ε_F : ℝ) (u : Finset V) :
    matchingZ H S ε_F u ≤ 2 := by
  classical
  unfold matchingZ
  split_ifs <;> norm_num

theorem nonneg_eps_eta (H : Hierarchy x₀ u₀ v₀ ε_η) (hx₀ : IsHeldKarpFeasible x₀) :
    0 ≤ ε_η := by
  have hlo : (2 : ℝ) ≤ ∑ e ∈ cut H.E H.root, x₀ e :=
    H.two_le_cut_of_isHeldKarpFeasible hx₀ H.root_mem
  have hhi : ∑ e ∈ cut H.E H.root, x₀ e ≤ 2 + ε_η :=
    H.nearMinCut H.root H.root_mem
  linarith

theorem bundleWeight_nonneg (H : Hierarchy x₀ u₀ v₀ ε_η) (hx₀ : IsHeldKarpFeasible x₀)
    (F : Finset (Sym2 V)) : 0 ≤ H.bundleWeight F :=
  sum_nonneg fun e _ => hx₀.2.2.1 e

theorem mem_topBundlePairs_iff (H : Hierarchy x₀ u₀ v₀ ε_η) {S : Finset V}
    {p : Sym2 (Finset V)} :
    p ∈ H.topBundlePairs S ↔
      ∃ u ∈ H.children S, ∃ v ∈ H.children S, u ≠ v ∧ p = s(u, v) := by
  unfold Hierarchy.topBundlePairs
  rw [mem_filter, Finset.mem_sym2_iff]
  induction p using Sym2.ind with
  | _ u v =>
    rw [Sym2.mk_isDiag_iff]
    constructor
    · rintro ⟨hmem, hne⟩
      exact ⟨u, hmem u (Sym2.mem_mk_left u v), v, hmem v (Sym2.mem_mk_right u v), hne, rfl⟩
    · rintro ⟨u', hu', v', hv', huv', heq⟩
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · refine ⟨fun w hw => ?_, huv'⟩
        rcases Sym2.mem_iff.mp hw with rfl | rfl <;> assumption
      · refine ⟨fun w hw => ?_, huv'.symm⟩
        rcases Sym2.mem_iff.mp hw with rfl | rfl <;> assumption

theorem mk_mem_topBundlePairs (H : Hierarchy x₀ u₀ v₀ ε_η) {S u v : Finset V}
    (hu : u ∈ H.children S) (hv : v ∈ H.children S) (huv : u ≠ v) :
    s(u, v) ∈ H.topBundlePairs S :=
  (mem_topBundlePairs_iff H).mpr ⟨u, hu, v, hv, huv, rfl⟩

theorem mem_of_mem_topBundlePairs (H : Hierarchy x₀ u₀ v₀ ε_η) {S : Finset V}
    {p : Sym2 (Finset V)} (hp : p ∈ H.topBundlePairs S) {u : Finset V} (hu : u ∈ p) :
    u ∈ H.children S := by
  rcases (mem_topBundlePairs_iff H).mp hp with ⟨a, ha, b, hb, _, rfl⟩
  rcases Sym2.mem_iff.mp hu with rfl | rfl <;> assumption

theorem mem_incidentBundlePairs_iff (H : Hierarchy x₀ u₀ v₀ ε_η) {S u : Finset V}
    {p : Sym2 (Finset V)} :
    p ∈ incidentBundlePairs H S u ↔ p ∈ H.topBundlePairs S ∧ u ∈ p := by
  simp [incidentBundlePairs]

theorem mem_incidentBundlePairsSet_iff (H : Hierarchy x₀ u₀ v₀ ε_η) {S : Finset V}
    {W : Finset (Finset V)} {p : Sym2 (Finset V)} :
    p ∈ incidentBundlePairsSet H S W ↔ p ∈ H.topBundlePairs S ∧ ∃ u ∈ W, u ∈ p := by
  simp [incidentBundlePairsSet]

theorem mem_goodBundlePairs_iff (H : Hierarchy x₀ u₀ v₀ ε_η) {μ : Finset (Sym2 V) → ℝ}
    {ε₁₂ : ℝ} {S : Finset V} {p : Sym2 (Finset V)} :
    p ∈ goodBundlePairs H μ ε₁₂ S ↔ p ∈ H.topBundlePairs S ∧ IsGoodTopBundlePair H μ ε₁₂ p := by
  classical
  simp [goodBundlePairs]

theorem mem_badBundlePairs_iff (H : Hierarchy x₀ u₀ v₀ ε_η) {μ : Finset (Sym2 V) → ℝ}
    {ε₁₂ : ℝ} {S : Finset V} {p : Sym2 (Finset V)} :
    p ∈ badBundlePairs H μ ε₁₂ S ↔ p ∈ H.topBundlePairs S ∧ IsBadTopBundlePair H μ ε₁₂ p := by
  classical
  simp [badBundlePairs]

/-- Summing over `incidentBundlePairs H S u` is the same as summing over `v ∈ (H.children S).erase u`
evaluated at `s(u, v)` (useful in both Sections 6 and 7). -/
theorem sum_incidentBundlePairs_eq_sum_erase {α : Type*} [AddCommMonoid α]
    (H : Hierarchy x₀ u₀ v₀ ε_η) {S u : Finset V} (hu : u ∈ H.children S)
    (f : Sym2 (Finset V) → α) :
    ∑ p ∈ incidentBundlePairs H S u, f p = ∑ v ∈ (H.children S).erase u, f s(u, v) := by
  symm
  refine sum_bij (fun v _ => s(u, v)) ?_ ?_ ?_ ?_
  · intro v hv
    rcases mem_erase.mp hv with ⟨hvu, hvC⟩
    exact (mem_incidentBundlePairs_iff H).mpr
      ⟨mk_mem_topBundlePairs H hu hvC hvu.symm, Sym2.mem_mk_left u v⟩
  · intro v₁ hv₁ v₂ hv₂ heq
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨_, h⟩ | ⟨h1, _⟩
    · exact h
    · exact absurd h1.symm (mem_erase.mp hv₂).1
  · intro p hp
    rcases (mem_incidentBundlePairs_iff H).mp hp with ⟨hpT, hup⟩
    rcases (mem_topBundlePairs_iff H).mp hpT with ⟨a, ha, b, hb, hab, rfl⟩
    rcases Sym2.mem_iff.mp hup with rfl | rfl
    · exact ⟨b, mem_erase.mpr ⟨hab.symm, hb⟩, rfl⟩
    · exact ⟨a, mem_erase.mpr ⟨hab, ha⟩, Sym2.eq_swap⟩
  · intro _ _; rfl

/-- Distinct top bundle pairs of `S` give disjoint edge sets `H.bundleOfPair p`. -/
theorem bundleOfPair_pairwiseDisjoint (H : Hierarchy x₀ u₀ v₀ ε_η) (S : Finset V) :
    (H.topBundlePairs S : Set (Sym2 (Finset V))).PairwiseDisjoint H.bundleOfPair := by
  intro p₁ hp₁ p₂ hp₂ hne
  rcases (mem_topBundlePairs_iff H).mp hp₁ with ⟨u₁, hu₁, v₁, hv₁, huv₁, rfl⟩
  rcases (mem_topBundlePairs_iff H).mp hp₂ with ⟨u₂, hu₂, v₂, hv₂, huv₂, rfl⟩
  change Disjoint (H.topBundle u₁ v₁) (H.topBundle u₂ v₂)
  unfold Hierarchy.topBundle
  rw [Finset.disjoint_left]
  intro e he₁ he₂
  induction e using Sym2.ind with
  | _ a b =>
    rcases mem_edgesBetween.mp he₁ with ⟨_, ⟨ha1, hb1⟩ | ⟨hb1, ha1⟩⟩ <;>
    rcases mem_edgesBetween.mp he₂ with ⟨_, ⟨ha2, hb2⟩ | ⟨hb2, ha2⟩⟩
    · have h1 : u₁ = u₂ := by
        by_contra h; exact Finset.disjoint_left.mp (H.children_pairwiseDisjoint S hu₁ hu₂ h) ha1 ha2
      have h2 : v₁ = v₂ := by
        by_contra h; exact Finset.disjoint_left.mp (H.children_pairwiseDisjoint S hv₁ hv₂ h) hb1 hb2
      exact hne (by rw [h1, h2])
    · have h1 : u₁ = v₂ := by
        by_contra h; exact Finset.disjoint_left.mp (H.children_pairwiseDisjoint S hu₁ hv₂ h) ha1 ha2
      have h2 : v₁ = u₂ := by
        by_contra h; exact Finset.disjoint_left.mp (H.children_pairwiseDisjoint S hv₁ hu₂ h) hb1 hb2
      exact hne (by rw [h1, h2, Sym2.eq_swap])
    · have h1 : u₁ = v₂ := by
        by_contra h; exact Finset.disjoint_left.mp (H.children_pairwiseDisjoint S hu₁ hv₂ h) hb1 hb2
      have h2 : v₁ = u₂ := by
        by_contra h; exact Finset.disjoint_left.mp (H.children_pairwiseDisjoint S hv₁ hu₂ h) ha1 ha2
      exact hne (by rw [h1, h2, Sym2.eq_swap])
    · have h1 : u₁ = u₂ := by
        by_contra h; exact Finset.disjoint_left.mp (H.children_pairwiseDisjoint S hu₁ hu₂ h) hb1 hb2
      have h2 : v₁ = v₂ := by
        by_contra h; exact Finset.disjoint_left.mp (H.children_pairwiseDisjoint S hv₁ hv₂ h) ha1 ha2
      exact hne (by rw [h1, h2])

/-- The union of `H.bundleOfPair p` over `p ∈ H.topBundlePairs S` is `H.edgesAcross S`. -/
theorem biUnion_topBundlePairs_eq_edgesAcross (H : Hierarchy x₀ u₀ v₀ ε_η) {S : Finset V}
    (hS : S ∈ H.cuts) :
    (H.topBundlePairs S).biUnion H.bundleOfPair = H.edgesAcross S := by
  ext e
  rw [mem_biUnion, H.mem_edgesAcross_iff hS]
  constructor
  · rintro ⟨p, hp, hep⟩
    rcases (mem_topBundlePairs_iff H).mp hp with ⟨u, hu, v, hv, huv, rfl⟩
    exact ⟨u, hu, v, hv, huv, hep⟩
  · rintro ⟨u, hu, v, hv, huv, he⟩
    exact ⟨s(u, v), mk_mem_topBundlePairs H hu hv huv, he⟩

/-- Total weight of all top bundle pairs of `S` equals `x(E→(S))`. -/
theorem sum_bundleWeight_topBundlePairs (H : Hierarchy x₀ u₀ v₀ ε_η) {S : Finset V}
    (hS : S ∈ H.cuts) :
    ∑ p ∈ H.topBundlePairs S, H.bundleWeight (H.bundleOfPair p) =
      H.bundleWeight (H.edgesAcross S) := by
  unfold Hierarchy.bundleWeight
  rw [← biUnion_topBundlePairs_eq_edgesAcross H hS,
    Finset.sum_biUnion (bundleOfPair_pairwiseDisjoint H S)]

/-- For a child `u ∈ 𝒜(S)` of `S ∈ ℋ`, `δ→(u)` is the disjoint union of `H.topBundle u v`
over `v ∈ (H.children S).erase u`. -/
theorem cutAcross_eq_biUnion_erase (H : Hierarchy x₀ u₀ v₀ ε_η) {S u : Finset V}
    (hS : S ∈ H.cuts) (hu : u ∈ H.children S) :
    H.cutAcross u = ((H.children S).erase u).biUnion (fun v => H.topBundle u v) := by
  rcases (H.mem_children_iff hS).mp hu with ⟨huC, hu_ne, hpu⟩
  have hcard : 2 ≤ S.card := by
    have h1 : 1 ≤ u.card := card_pos.mpr (H.nonempty u huC)
    have hlt := card_lt_card (H.child_ssubset hu)
    omega
  rw [H.cutAcross_eq_edgesBetween huC hu_ne, hpu]
  have hsdiff : S \ u = ((H.children S).erase u).biUnion id := by
    have hbiU := H.biUnion_children_eq hS hcard
    ext x
    simp only [mem_sdiff, mem_biUnion, mem_erase, id_eq]
    constructor
    · rintro ⟨hxS, hxu⟩
      rw [← hbiU, mem_biUnion] at hxS
      rcases hxS with ⟨v, hv, hxv⟩
      exact ⟨v, ⟨fun h => hxu (h ▸ hxv), hv⟩, hxv⟩
    · rintro ⟨v, ⟨hvu, hv⟩, hxv⟩
      refine ⟨hbiU ▸ mem_biUnion.mpr ⟨v, hv, hxv⟩, fun hxu => ?_⟩
      exact Finset.disjoint_left.mp (H.children_pairwiseDisjoint S hv hu hvu) hxv hxu
  rw [hsdiff, edgesBetween_biUnion_right]
  rfl

/-- For `W ⊆ 𝒜(S)`, `δ→(W)` is the disjoint union of `H.bundleOfPair p` over
`p ∈ incidentBundlePairsSet H S W`. -/
theorem biUnion_incidentBundlePairsSet_eq_cutAcrossSet (H : Hierarchy x₀ u₀ v₀ ε_η)
    {S : Finset V} (hS : S ∈ H.cuts) {W : Finset (Finset V)} (hW : W ⊆ H.children S) :
    (incidentBundlePairsSet H S W).biUnion H.bundleOfPair = cutAcrossSet H W := by
  ext e
  simp only [mem_biUnion, mem_incidentBundlePairsSet_iff, cutAcrossSet]
  constructor
  · rintro ⟨p, ⟨hpT, u, huW, hup⟩, hep⟩
    rcases (mem_topBundlePairs_iff H).mp hpT with ⟨a, ha, b, hb, hab, rfl⟩
    rcases Sym2.mem_iff.mp hup with h1 | h2
    · subst h1
      refine ⟨u, huW, ?_⟩
      rw [cutAcross_eq_biUnion_erase H hS (hW huW)]
      exact mem_biUnion.mpr ⟨b, mem_erase.mpr ⟨hab.symm, hb⟩, hep⟩
    · subst h2
      refine ⟨u, huW, ?_⟩
      rw [cutAcross_eq_biUnion_erase H hS (hW huW)]
      refine mem_biUnion.mpr ⟨a, mem_erase.mpr ⟨hab, ha⟩, ?_⟩
      simpa [Hierarchy.bundleOfPair, Hierarchy.topBundle, edgesBetween_comm] using hep
  · rintro ⟨u, huW, he⟩
    rw [cutAcross_eq_biUnion_erase H hS (hW huW), mem_biUnion] at he
    rcases he with ⟨v, hv, hev⟩
    rcases mem_erase.mp hv with ⟨hvu, hvC⟩
    exact ⟨s(u, v), ⟨mk_mem_topBundlePairs H (hW huW) hvC hvu.symm, u, huW,
      Sym2.mem_mk_left u v⟩, hev⟩

/-- For `W ⊆ 𝒜(S)`, the total weight of `incidentBundlePairsSet H S W` equals `x(δ→(W))`. -/
theorem sum_bundleWeight_incidentBundlePairsSet (H : Hierarchy x₀ u₀ v₀ ε_η)
    {S : Finset V} (hS : S ∈ H.cuts) {W : Finset (Finset V)} (hW : W ⊆ H.children S) :
    ∑ p ∈ incidentBundlePairsSet H S W, H.bundleWeight (H.bundleOfPair p) =
      H.bundleWeight (cutAcrossSet H W) := by
  unfold Hierarchy.bundleWeight
  rw [← biUnion_incidentBundlePairsSet_eq_cutAcrossSet H hS hW, Finset.sum_biUnion]
  exact (bundleOfPair_pairwiseDisjoint H S).subset (filter_subset _ _)

/-- For `S ∈ ℋ` and `u ∈ 𝒜(S)`, `δ↑(u) = E(u, Sᶜ)`. -/
theorem cutUp_eq_edgesBetween_of_mem_children (H : Hierarchy x₀ u₀ v₀ ε_η) {S u : Finset V}
    (hS : S ∈ H.cuts) (hu : u ∈ H.children S) :
    H.cutUp u = edgesBetween H.E u Sᶜ := by
  rcases (H.mem_children_iff hS).mp hu with ⟨huC, hu_ne, hpu⟩
  rw [H.cutUp_eq_edgesBetween huC hu_ne, hpu]

/-- For `S ∈ ℋ` and `W ⊆ 𝒜(S)`, the sets `δ↑(u)` (`u ∈ W`) are pairwise disjoint and their union
is `E(W.biUnion id, Sᶜ)`. -/
theorem cutUp_pairwiseDisjoint (H : Hierarchy x₀ u₀ v₀ ε_η) {S : Finset V} (hS : S ∈ H.cuts) :
    (H.children S : Set (Finset V)).PairwiseDisjoint H.cutUp := by
  intro u hu v hv huv
  change Disjoint (H.cutUp u) (H.cutUp v)
  rw [cutUp_eq_edgesBetween_of_mem_children H hS hu,
    cutUp_eq_edgesBetween_of_mem_children H hS hv]
  exact disjoint_edgesBetween_left (H.children_pairwiseDisjoint S hu hv huv)
    (disjoint_compl_right.mono_left (H.child_ssubset hu).subset)

/-- For `S ∈ ℋ` and `W ⊆ 𝒜(S)`, `δ↑(W) = E(W.biUnion id, Sᶜ)` and
`x(δ↑(W)) = ∑ u ∈ W, x(δ↑(u))`. -/
theorem cutUpSet_eq_edgesBetween (H : Hierarchy x₀ u₀ v₀ ε_η) {S : Finset V} (hS : S ∈ H.cuts)
    {W : Finset (Finset V)} (hW : W ⊆ H.children S) :
    cutUpSet H W = edgesBetween H.E (W.biUnion id) Sᶜ := by
  rw [cutUpSet, edgesBetween_biUnion_left]
  exact biUnion_congr rfl fun u hu => cutUp_eq_edgesBetween_of_mem_children H hS (hW hu)

theorem sum_bundleWeight_cutUp (H : Hierarchy x₀ u₀ v₀ ε_η) {S : Finset V} (hS : S ∈ H.cuts)
    {W : Finset (Finset V)} (hW : W ⊆ H.children S) :
    ∑ u ∈ W, H.bundleWeight (H.cutUp u) = H.bundleWeight (cutUpSet H W) := by
  unfold Hierarchy.bundleWeight cutUpSet
  rw [Finset.sum_biUnion ((cutUp_pairwiseDisjoint H hS).subset hW)]

/-- For a non-singleton cut `S ∈ ℋ`, `∑ u ∈ 𝒜(S), x(δ↑(u)) = x(δ(S))`. -/
theorem sum_bundleWeight_cutUp_children (H : Hierarchy x₀ u₀ v₀ ε_η) {S : Finset V}
    (hS : S ∈ H.cuts) (hcard : 2 ≤ S.card) :
    ∑ u ∈ H.children S, H.bundleWeight (H.cutUp u) = H.bundleWeight (cut H.E S) := by
  rw [sum_bundleWeight_cutUp H hS subset_rfl, cutUpSet_eq_edgesBetween H hS subset_rfl,
    H.biUnion_children_eq hS hcard, cut_eq_edgesBetween_compl]

end -- public section

end MetricTSP
