module

public import MetricTSP.Basic.Graph
public import MetricTSP.Basic.Measures
public import MetricTSP.Basic.SpanningTrees
public import MetricTSP.Cited.StronglyRayleigh
public import MetricTSP.Cited.MaxEntropy
public import MetricTSP.Prelim.StronglyRayleigh

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Random spanning trees (Section 2.6): Lemma 2.23, Corollary 2.24, and Fact 2.25

This file formalizes the first three results of Section 2.6 of the paper
(`preliminaries.tex:553-589`):

* `lemma_2_23_prob`, `lemma_2_23` (`lem:treeconditioning`), and `lemma_2_23_maxEntropy`: for a
  nonempty `ε`-near min cut `S` avoiding `u₀, v₀`, `P_μ[S is a tree] ≥ 1 - ε / 2` for every
  spanning tree distribution `μ` with marginals `x`; if `μ` is also strongly Rayleigh (in
  particular, if `μ` is the max-entropy distribution) and `ε < 2`, conditioning on `S` being a
  tree changes the expectation of any `A ⊆ E(S)` by `[0, ε/2]` and any `B` disjoint from `E(S)`
  by `[-ε/2, 0]`.
* `corollary_2_24` (`lem:treeoneedge`): for disjoint near-min cuts `A, B` with `A ∪ B` also a
  near-min cut (all avoiding `u₀, v₀`), `P_μ[E(A, B)_T = 1] ≥ 1 - (ε_A + ε_B + ε_{A ∪ B}) / 2`.
* `fact_2_25` (`fact:0edgerandomspanningtree`): for any `A ⊆ E`, `P_μ[T ∩ A = ∅] ≥ 1 - x(A)`.

Lemmas 2.26 and 2.27 are in `MetricTSP/Prelim/WPath.lean` and
`MetricTSP/Prelim/CrossingCorrelation.lean`.
-/

@[expose] public section

namespace MetricTSP

open Finset

/-! ### Section 2.6: Lemma 2.23, Corollary 2.24, and Fact 2.25 -/

/-- Handshake identity for a vertex set `S` in a loopless graph `(V, E)`:
`2 x(E(S)) + x(δ(S)) = ∑_{v ∈ S} x(δ({v}))`. -/
private theorem two_mul_edgesIn_add_cut {V : Type*} [DecidableEq V]
    (E : Finset (Sym2 V)) (x : Sym2 V → ℝ) (S : Finset V)
    (hE : ∀ e ∈ E, ¬ e.IsDiag) :
    2 * (∑ e ∈ edgesIn E S, x e) + ∑ e ∈ cut E S, x e =
      ∑ v ∈ S, ∑ e ∈ cut E {v}, x e := by
  have hcard : ∀ e ∈ E,
      (if e ∈ edgesIn E S then (2 : ℝ) else 0) + (if e ∈ cut E S then (1 : ℝ) else 0) =
        ∑ v ∈ S, if e ∈ cut E {v} then (1 : ℝ) else 0 := by
    intro e he
    induction e using Sym2.ind with
    | _ a b =>
      have hab : a ≠ b := fun h => hE s(a, b) he (by simp [h])
      have hcut_v : ∀ v : V, s(a, b) ∈ cut E {v} ↔ v = a ∨ v = b := fun v => by
        rw [mem_cut]
        simp only [he, true_and, mem_singleton]
        constructor
        · rintro (⟨rfl, _⟩ | ⟨rfl, _⟩)
          · exact Or.inl rfl
          · exact Or.inr rfl
        · rintro (rfl | rfl)
          · exact Or.inl ⟨rfl, hab.symm⟩
          · exact Or.inr ⟨rfl, hab⟩
      have hsum_v : (∑ v ∈ S, if s(a, b) ∈ cut E {v} then (1 : ℝ) else 0) =
          (if a ∈ S then (1 : ℝ) else 0) + (if b ∈ S then (1 : ℝ) else 0) := by
        have h1 : (∑ v ∈ S, if s(a, b) ∈ cut E {v} then (1 : ℝ) else 0) =
            ∑ v ∈ S, ((if v = a then (1 : ℝ) else 0) + (if v = b then (1 : ℝ) else 0)) := by
          refine sum_congr rfl fun v _ => ?_
          by_cases hva : v = a
          · subst hva
            simp [hcut_v, hab]
          · by_cases hvb : v = b
            · subst hvb; simp [hcut_v, hva]
            · simp [hcut_v, hva, hvb]
        rw [h1, sum_add_distrib]
        simp [sum_ite_eq']
      rw [hsum_v]
      by_cases ha : a ∈ S <;> by_cases hb : b ∈ S
      · have h1 : s(a, b) ∈ edgesIn E S := mem_edgesIn.mpr ⟨he, ha, hb⟩
        have h2 : s(a, b) ∉ cut E S := by rw [mem_cut]; tauto
        simp [h1, h2, ha, hb]; norm_num
      · have h1 : s(a, b) ∉ edgesIn E S := by rw [mem_edgesIn]; tauto
        have h2 : s(a, b) ∈ cut E S := mem_cut.mpr ⟨he, Or.inl ⟨ha, hb⟩⟩
        simp [h1, h2, ha, hb]
      · have h1 : s(a, b) ∉ edgesIn E S := by rw [mem_edgesIn]; tauto
        have h2 : s(a, b) ∈ cut E S := mem_cut.mpr ⟨he, Or.inr ⟨hb, ha⟩⟩
        simp [h1, h2, ha, hb]
      · have h1 : s(a, b) ∉ edgesIn E S := by rw [mem_edgesIn]; tauto
        have h2 : s(a, b) ∉ cut E S := by rw [mem_cut]; tauto
        simp [h1, h2, ha, hb]
  have hL1 : ∑ e ∈ edgesIn E S, x e = ∑ e ∈ E, if e ∈ edgesIn E S then x e else 0 := by
    rw [← sum_filter]
    congr 1
    ext e
    simp only [mem_filter]
    exact ⟨fun h => ⟨edgesIn_subset E S h, h⟩, fun h => h.2⟩
  have hL2 : ∑ e ∈ cut E S, x e = ∑ e ∈ E, if e ∈ cut E S then x e else 0 := by
    rw [← sum_filter]
    congr 1
    ext e
    simp only [mem_filter]
    exact ⟨fun h => ⟨cut_subset E S h, h⟩, fun h => h.2⟩
  have hR : ∑ v ∈ S, ∑ e ∈ cut E {v}, x e =
      ∑ e ∈ E, ∑ v ∈ S, if e ∈ cut E {v} then x e else 0 := by
    rw [sum_comm]
    refine sum_congr rfl fun v _ => ?_
    rw [← sum_filter]
    congr 1
    ext e
    simp only [mem_filter]
    exact ⟨fun h => ⟨cut_subset E {v} h, h⟩, fun h => h.2⟩
  rw [hL1, hL2, hR, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun e he => ?_
  have hc := congr_arg (· * x e) (hcard e he)
  rw [add_mul, sum_mul] at hc
  have h1 : (if e ∈ edgesIn E S then (2 : ℝ) else 0) * x e =
      2 * (if e ∈ edgesIn E S then x e else 0) := by split_ifs <;> ring
  have h2 : (if e ∈ cut E S then (1 : ℝ) else 0) * x e =
      if e ∈ cut E S then x e else 0 := by split_ifs <;> ring
  have h3 : (∑ v ∈ S, (if e ∈ cut E {v} then (1 : ℝ) else 0) * x e) =
      ∑ v ∈ S, if e ∈ cut E {v} then x e else 0 := by
    refine sum_congr rfl fun v _ => by split_ifs <;> ring
  linarith

/-- Helper: expectation of `E(S)_T` under a spanning tree distribution with marginals `G.x` is at
least `|S| - 1 - ε / 2` for any nonempty `ε`-near min cut `S` avoiding `u₀, v₀`. -/
private theorem expect_edgesIn_ge_of_nearMinCut {V : Type*} [Fintype V] [DecidableEq V]
    {G : WeightedGraph V} {μ : Finset (Sym2 V) → ℝ} {S : Finset V} {ε : ℝ}
    (hmarg : HasMarginals μ G.E G.x)
    (hu₀ : G.u₀ ∉ S) (hv₀ : G.v₀ ∉ S)
    (hcut : IsNearMinCut G.E G.x ε S) :
    (S.card : ℝ) - 1 - ε / 2 ≤ expect μ (fun T => ((edgesIn G.E S ∩ T).card : ℝ)) := by
  have hhand := two_mul_edgesIn_add_cut G.E G.x S G.not_isDiag
  have hdeg : (2 : ℝ) * S.card ≤ ∑ v ∈ S, ∑ e ∈ cut G.E {v}, G.x e := by
    calc (2 : ℝ) * S.card = ∑ _v ∈ S, (2 : ℝ) := by simp [mul_comm]
      _ ≤ ∑ v ∈ S, ∑ e ∈ cut G.E {v}, G.x e := by
        refine sum_le_sum fun v hv => ?_
        have hne_u : G.u₀ ∉ ({v} : Finset V) := by
          simp only [mem_singleton]; exact fun h => hu₀ (h ▸ hv)
        have hne_v : G.v₀ ∉ ({v} : Finset V) := by
          simp only [mem_singleton]; exact fun h => hv₀ (h ▸ hv)
        have hne_univ : ({v} : Finset V) ≠ univ := fun h => hne_u (h.symm ▸ mem_univ G.u₀)
        exact G.two_le_cut {v} (singleton_nonempty v) hne_univ hne_u hne_v
  have hExp : expect μ (fun T => ((edgesIn G.E S ∩ T).card : ℝ)) = ∑ e ∈ edgesIn G.E S, G.x e := by
    rw [expect_card_inter]
    exact sum_congr rfl fun e he => hmarg e (edgesIn_subset G.E S he)
  rw [hExp]
  have hcut' : ∑ e ∈ cut G.E S, G.x e ≤ 2 + ε := hcut
  linarith

/-- **Lemma 2.23** (`lem:treeconditioning`, `preliminaries.tex:554-575`), first part:
For any spanning tree distribution `μ` on `G = (V, E, x)` with marginals `x` and any nonempty
`ε`-near min cut `S ⊆ V` with `u₀, v₀ ∉ S`,
`P_{T ~ μ}[S is a tree] ≥ 1 - ε / 2`. -/
theorem lemma_2_23_prob {V : Type*} [Fintype V] [DecidableEq V]
    {G : WeightedGraph V} {μ : Finset (Sym2 V) → ℝ} {S : Finset V} {ε : ℝ}
    (htree : IsSpanningTreeDist G.E μ) (hmarg : HasMarginals μ G.E G.x)
    (hS : S.Nonempty) (hu₀ : G.u₀ ∉ S) (hv₀ : G.v₀ ∉ S)
    (hcut : IsNearMinCut G.E G.x ε S) :
    1 - ε / 2 ≤ prob μ (IsTreeOn G.E S) := by
  classical
  have hExp_ge := expect_edgesIn_ge_of_nearMinCut hmarg hu₀ hv₀ hcut
  have hSpos : 1 ≤ S.card := card_pos.mpr hS
  have hScast : ((S.card - 1 : ℕ) : ℝ) = (S.card : ℝ) - 1 := by
    rw [Nat.cast_sub hSpos, Nat.cast_one]
  -- Pointwise: `|(E(S) ∩ T)| ≤ (|S| - 1) - 1_{¬ IsTreeOn E S T}` for every `T` in `supp μ`.
  have hExp_le : expect μ (fun T => ((edgesIn G.E S ∩ T).card : ℝ)) ≤
      ((S.card : ℝ) - 1) - (1 - prob μ (IsTreeOn G.E S)) := by
    have hpt : ∀ T, μ T * ((edgesIn G.E S ∩ T).card : ℝ) ≤
        μ T * ((S.card : ℝ) - 1) - (if IsTreeOn G.E S T then 0 else μ T) := by
      intro T
      by_cases hμT : μ T = 0
      · simp [hμT]
      · have hle : (edgesIn G.E S ∩ T).card ≤ S.card - 1 :=
          isSpanningTree_edgesIn_card_le G.not_isDiag (htree.2 T hμT) hS
        have hμnn : 0 ≤ μ T := htree.1.1 T
        by_cases hTon : IsTreeOn G.E S T
        · simp only [hTon, ↓reduceIte, sub_zero]
          have heq : (edgesIn G.E S ∩ T).card = S.card - 1 := hTon
          rw [heq, hScast]
        · simp only [hTon, ↓reduceIte]
          have hlt : (edgesIn G.E S ∩ T).card + 1 ≤ S.card - 1 := by
            have hne : (edgesIn G.E S ∩ T).card ≠ S.card - 1 := hTon
            omega
          have hltR : ((edgesIn G.E S ∩ T).card : ℝ) + 1 ≤ (S.card : ℝ) - 1 := by
            have h1 : (((edgesIn G.E S ∩ T).card + 1 : ℕ) : ℝ) ≤ ((S.card - 1 : ℕ) : ℝ) :=
              Nat.cast_le.mpr hlt
            rw [Nat.cast_add, Nat.cast_one, hScast] at h1
            exact h1
          nlinarith
    have hsum := sum_le_sum fun T (_ : T ∈ univ) => hpt T
    rw [sum_sub_distrib, ← sum_mul, htree.1.2, one_mul] at hsum
    have hcomp : (∑ T : Finset (Sym2 V), if IsTreeOn G.E S T then 0 else μ T) =
        1 - prob μ (IsTreeOn G.E S) := by
      have htot : prob μ (IsTreeOn G.E S) +
          (∑ T : Finset (Sym2 V), if IsTreeOn G.E S T then 0 else μ T) = 1 := by
        rw [← htree.1.2]
        simp only [prob, ← sum_add_distrib]
        refine sum_congr rfl fun T _ => by split_ifs <;> ring
      linarith
    rw [hcomp] at hsum
    exact hsum
  linarith

/-- **Lemma 2.23** (`lem:treeconditioning`, `preliminaries.tex:554-575`):
For a strongly Rayleigh spanning tree distribution `μ` on `G = (V, E, x)` with marginals `x` and
a nonempty `ε`-near min cut `S ⊆ V` with `u₀, v₀ ∉ S` and `ε < 2`:
1. `P_μ[S is a tree] ≥ 1 - ε / 2`;
2. For any `A ⊆ E(S)` and `B` disjoint from `E(S)`,
   `E_μ[A_T] ≤ E_μ[A_T | S is a tree] ≤ E_μ[A_T] + ε / 2` and
   `E_μ[B_T] - ε / 2 ≤ E_μ[B_T | S is a tree] ≤ E_μ[B_T]`. -/
theorem lemma_2_23 (hUpDown : Fact_2_11_Statement)
    {V : Type} [Fintype V] [DecidableEq V]
    {G : WeightedGraph V} {μ : Finset (Sym2 V) → ℝ} {S : Finset V} {ε : ℝ}
    (htree : IsSpanningTreeDist G.E μ) (hmarg : HasMarginals μ G.E G.x)
    (hSR : IsStronglyRayleigh μ)
    (hS : S.Nonempty) (hu₀ : G.u₀ ∉ S) (hv₀ : G.v₀ ∉ S)
    (hcut : IsNearMinCut G.E G.x ε S) (hε : ε < 2) :
    1 - ε / 2 ≤ prob μ (IsTreeOn G.E S) ∧
    ∀ (A B : Finset (Sym2 V)), A ⊆ edgesIn G.E S → Disjoint B (edgesIn G.E S) →
      (expect μ (fun T => ((A ∩ T).card : ℝ)) ≤
          expect (cond μ (IsTreeOn G.E S)) (fun T => ((A ∩ T).card : ℝ)) ∧
        expect (cond μ (IsTreeOn G.E S)) (fun T => ((A ∩ T).card : ℝ)) ≤
          expect μ (fun T => ((A ∩ T).card : ℝ)) + ε / 2) ∧
      (expect μ (fun T => ((B ∩ T).card : ℝ)) - ε / 2 ≤
          expect (cond μ (IsTreeOn G.E S)) (fun T => ((B ∩ T).card : ℝ)) ∧
        expect (cond μ (IsTreeOn G.E S)) (fun T => ((B ∩ T).card : ℝ)) ≤
          expect μ (fun T => ((B ∩ T).card : ℝ))) := by
  have hp := lemma_2_23_prob htree hmarg hS hu₀ hv₀ hcut
  have hpos : 0 < prob μ (IsTreeOn G.E S) := by linarith
  have hq : (S.card - 1 : ℝ) - expect μ (fun T => ((edgesIn G.E S ∩ T).card : ℝ)) ≤ ε / 2 := by
    linarith [expect_edgesIn_ge_of_nearMinCut hmarg hu₀ hv₀ hcut]
  refine ⟨hp, fun A B hA hB => ?_⟩
  have h12 := fact_2_12_tree hUpDown G.not_isDiag htree hSR hS hpos hA hB
  refine ⟨⟨h12.2.1, by linarith [h12.2.2]⟩, ⟨by linarith [h12.1.1], h12.1.2⟩⟩

/-- **Lemma 2.23** (`lem:treeconditioning`) specialized to the maximum entropy distribution `μ`
with marginals `G.x`. -/
theorem lemma_2_23_maxEntropy (hMaxSR : MaxEntropyIsSR) (hUpDown : Fact_2_11_Statement)
    {V : Type} [Fintype V] [DecidableEq V]
    {G : WeightedGraph V} {μ : Finset (Sym2 V) → ℝ} {S : Finset V} {ε : ℝ}
    (hmax : IsMaxEntropyDist G.E G.x μ)
    (hS : S.Nonempty) (hu₀ : G.u₀ ∉ S) (hv₀ : G.v₀ ∉ S)
    (hcut : IsNearMinCut G.E G.x ε S) (hε : ε < 2) :
    1 - ε / 2 ≤ prob μ (IsTreeOn G.E S) ∧
    ∀ (A B : Finset (Sym2 V)), A ⊆ edgesIn G.E S → Disjoint B (edgesIn G.E S) →
      (expect μ (fun T => ((A ∩ T).card : ℝ)) ≤
          expect (cond μ (IsTreeOn G.E S)) (fun T => ((A ∩ T).card : ℝ)) ∧
        expect (cond μ (IsTreeOn G.E S)) (fun T => ((A ∩ T).card : ℝ)) ≤
          expect μ (fun T => ((A ∩ T).card : ℝ)) + ε / 2) ∧
      (expect μ (fun T => ((B ∩ T).card : ℝ)) - ε / 2 ≤
          expect (cond μ (IsTreeOn G.E S)) (fun T => ((B ∩ T).card : ℝ)) ∧
        expect (cond μ (IsTreeOn G.E S)) (fun T => ((B ∩ T).card : ℝ)) ≤
          expect μ (fun T => ((B ∩ T).card : ℝ))) :=
  lemma_2_23 hUpDown hmax.1 hmax.2.1 (hMaxSR V G.E G.x μ G.not_isDiag hmax) hS hu₀ hv₀ hcut hε

/-- **Corollary 2.24** (`lem:treeoneedge`, `preliminaries.tex:576-583`):
For disjoint nonempty sets `A, B ⊆ V` avoiding `u₀, v₀` such that `A, B, A ∪ B` are
`ε_A, ε_B, ε_{A ∪ B}`-near min cuts w.r.t. `G.x`, and any spanning tree distribution `μ` with
marginals `G.x`:
`P_{T ~ μ}[E(A, B)_T = 1] ≥ 1 - (ε_A + ε_B + ε_{A ∪ B}) / 2`. -/
theorem corollary_2_24 {V : Type*} [Fintype V] [DecidableEq V]
    {G : WeightedGraph V} {μ : Finset (Sym2 V) → ℝ}
    {A B : Finset V} {εA εB εAB : ℝ}
    (htree : IsSpanningTreeDist G.E μ) (hmarg : HasMarginals μ G.E G.x)
    (hdisj : Disjoint A B) (hA : A.Nonempty) (hB : B.Nonempty)
    (hu₀A : G.u₀ ∉ A) (hv₀A : G.v₀ ∉ A)
    (hu₀B : G.u₀ ∉ B) (hv₀B : G.v₀ ∉ B)
    (hcutA : IsNearMinCut G.E G.x εA A)
    (hcutB : IsNearMinCut G.E G.x εB B)
    (hcutAB : IsNearMinCut G.E G.x εAB (A ∪ B)) :
    1 - (εA + εB + εAB) / 2 ≤ prob μ (fun T => (edgesBetween G.E A B ∩ T).card = 1) := by
  classical
  have hpA := lemma_2_23_prob htree hmarg hA hu₀A hv₀A hcutA
  have hpB := lemma_2_23_prob htree hmarg hB hu₀B hv₀B hcutB
  have hu₀AB : G.u₀ ∉ A ∪ B := by simp [hu₀A, hu₀B]
  have hv₀AB : G.v₀ ∉ A ∪ B := by simp [hv₀A, hv₀B]
  have hpAB := lemma_2_23_prob htree hmarg (hA.mono subset_union_left) hu₀AB hv₀AB hcutAB
  -- Partition `edgesIn G.E (A ∪ B)` into `edgesIn G.E A`, `edgesIn G.E B`, and `edgesBetween G.E A B`.
  have hpart : edgesIn G.E (A ∪ B) = edgesIn G.E A ∪ edgesIn G.E B ∪ edgesBetween G.E A B := by
    ext e
    induction e using Sym2.ind with
    | _ u v =>
      simp only [mem_union, mem_edgesIn, mem_edgesBetween]
      tauto
  have hdAB : Disjoint (edgesIn G.E A) (edgesIn G.E B) := by
    rw [disjoint_left]
    intro e heA heB
    induction e using Sym2.ind with
    | _ u v =>
      exact disjoint_left.mp hdisj (mem_edgesIn.mp heA).2.1 (mem_edgesIn.mp heB).2.1
  have hdAB_bet : Disjoint (edgesIn G.E A ∪ edgesIn G.E B) (edgesBetween G.E A B) := by
    rw [disjoint_left]
    intro e he1 he2
    induction e using Sym2.ind with
    | _ u v =>
      rcases mem_edgesBetween.mp he2 with ⟨_, ⟨huA, hvB⟩ | ⟨hvA, huB⟩⟩
      · rcases mem_union.mp he1 with h1 | h1
        · exact disjoint_left.mp hdisj (mem_edgesIn.mp h1).2.2 hvB
        · exact disjoint_left.mp hdisj huA (mem_edgesIn.mp h1).2.1
      · rcases mem_union.mp he1 with h1 | h1
        · exact disjoint_left.mp hdisj (mem_edgesIn.mp h1).2.1 huB
        · exact disjoint_left.mp hdisj hvA (mem_edgesIn.mp h1).2.2
  have himp : ∀ T, IsTreeOn G.E A T → IsTreeOn G.E B T → IsTreeOn G.E (A ∪ B) T →
      (edgesBetween G.E A B ∩ T).card = 1 := by
    intro T hTA hTB hTAB
    have h1 : (edgesIn G.E (A ∪ B) ∩ T).card =
        (edgesIn G.E A ∩ T).card + (edgesIn G.E B ∩ T).card + (edgesBetween G.E A B ∩ T).card := by
      rw [hpart, union_inter_distrib_right, union_inter_distrib_right,
        card_union_of_disjoint (hdAB_bet.mono (by
          rw [← union_inter_distrib_right]; exact inter_subset_left) inter_subset_left),
        card_union_of_disjoint (hdAB.mono inter_subset_left inter_subset_left)]
    have hApos : 1 ≤ A.card := card_pos.mpr hA
    have hBpos : 1 ≤ B.card := card_pos.mpr hB
    simp only [IsTreeOn] at hTA hTB hTAB
    rw [card_union_of_disjoint hdisj] at hTAB
    omega
  -- Union bound: `P[E(A, B)_T = 1] ≥ P[A tree] + P[B tree] + P[A ∪ B tree] - 2`.
  have hunion : prob μ (IsTreeOn G.E A) + prob μ (IsTreeOn G.E B) + prob μ (IsTreeOn G.E (A ∪ B)) -
      2 ≤ prob μ (fun T => (edgesBetween G.E A B ∩ T).card = 1) := by
    have hpt : ∀ T : Finset (Sym2 V),
        (if IsTreeOn G.E A T then μ T else 0) + (if IsTreeOn G.E B T then μ T else 0) +
          (if IsTreeOn G.E (A ∪ B) T then μ T else 0) - 2 * μ T ≤
        if (edgesBetween G.E A B ∩ T).card = 1 then μ T else 0 := by
      intro T
      have hnn : 0 ≤ μ T := htree.1.1 T
      by_cases h1 : IsTreeOn G.E A T <;> by_cases h2 : IsTreeOn G.E B T <;>
        by_cases h3 : IsTreeOn G.E (A ∪ B) T
      · simp only [h1, h2, h3, himp T h1 h2 h3, ↓reduceIte]; linarith
      · simp only [h1, h2, h3, ↓reduceIte]; split_ifs <;> linarith
      · simp only [h1, h2, h3, ↓reduceIte]; split_ifs <;> linarith
      · simp only [h1, h2, h3, ↓reduceIte]; split_ifs <;> linarith
      · simp only [h1, h2, h3, ↓reduceIte]; split_ifs <;> linarith
      · simp only [h1, h2, h3, ↓reduceIte]; split_ifs <;> linarith
      · simp only [h1, h2, h3, ↓reduceIte]; split_ifs <;> linarith
      · simp only [h1, h2, h3, ↓reduceIte]; split_ifs <;> linarith
    have hsum := sum_le_sum fun T (_ : T ∈ univ) => hpt T
    rw [sum_sub_distrib, sum_add_distrib, sum_add_distrib, ← mul_sum, htree.1.2, mul_one] at hsum
    simp only [prob]
    convert hsum using 2
    congr 1
  linarith

/-- **Fact 2.25** (`fact:0edgerandomspanningtree`, `preliminaries.tex:586-589`):
For a spanning tree distribution `μ` on `(V, E)` with marginals `x` and any `A ⊆ E`,
`P_{T ~ μ}[T ∩ A = ∅] ≥ 1 - x(A)`. -/
theorem fact_2_25 {V : Type*} [Fintype V] [DecidableEq V]
    {E : Finset (Sym2 V)} {x : Sym2 V → ℝ} {μ : Finset (Sym2 V) → ℝ} {A : Finset (Sym2 V)}
    (htree : IsSpanningTreeDist E μ) (hmarg : HasMarginals μ E x) (hA : A ⊆ E) :
    1 - ∑ e ∈ A, x e ≤ prob μ (fun T => T ∩ A = ∅) := by
  classical
  have hExp : expect μ (fun T => ((A ∩ T).card : ℝ)) = ∑ e ∈ A, x e := by
    rw [expect_card_inter]
    exact sum_congr rfl fun e he => hmarg e (hA he)
  have hpt : ∀ T : Finset (Sym2 V),
      μ T - μ T * ((A ∩ T).card : ℝ) ≤ if T ∩ A = ∅ then μ T else 0 := by
    intro T
    have hnn : 0 ≤ μ T := htree.1.1 T
    by_cases hemp : T ∩ A = ∅
    · simp only [hemp, ↓reduceIte]
      have hcard0 : (A ∩ T).card = 0 := by rw [inter_comm, hemp, card_empty]
      simp [hcard0]
    · simp only [hemp, ↓reduceIte]
      have hne : (A ∩ T).Nonempty := by
        rw [inter_comm]; exact nonempty_iff_ne_empty.mpr hemp
      have h1 : (1 : ℝ) ≤ ((A ∩ T).card : ℝ) := by exact_mod_cast card_pos.mpr hne
      nlinarith
  have hsum := sum_le_sum fun T (_ : T ∈ univ) => hpt T
  rw [sum_sub_distrib, htree.1.2] at hsum
  have hsum' : 1 - expect μ (fun T => ((A ∩ T).card : ℝ)) ≤ prob μ (fun T => T ∩ A = ∅) := by
    simp only [expect, prob]
    refine le_trans hsum (le_of_eq (sum_congr rfl fun T _ => ?_))
    by_cases h : T ∩ A = ∅ <;> simp [h]
  rwa [hExp] at hsum'


end MetricTSP
