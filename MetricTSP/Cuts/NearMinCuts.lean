module

public import MetricTSP.Basic.Graph

import MetricTSP.Cuts.Basic
import Mathlib.Tactic.Linarith

/-!
# Structure of near minimum cuts (Section 2.3)

Formalization of Section 2.3 (`preliminaries.tex`, "Structure of Near Minimum Cuts"):

* `lemma_2_5` (`lem:cutdecrement`): if `A, B` are crossing `ε_A`- and `ε_B`-near min cuts
  (not containing `u₀, v₀`), then `A ∩ B`, `A ∪ B`, `A \ B`, and `B \ A` are
  `(ε_A + ε_B)`-near min cuts.
* `lemma_2_6` (`lem:nmcuts_largeedges`, cited from [Ben97, Lemma 5.3.5] and proved directly):
  if `A, B` are crossing `ε`-near min cuts (not containing `u₀, v₀`), then each of the four
  adjacent corner edge sets `E(A ∩ B, A \ B)`, `E(A ∩ B, B \ A)`, `E((A ∪ B)ᶜ, A \ B)`, and
  `E((A ∪ B)ᶜ, B \ A)` has weight at least `1 - ε / 2`.
* `lemma_2_7` (`lem:shared-edges`): if `A ⊂ B` are `ε`-near min cuts (with `A` nonempty and
  `u₀, v₀ ∉ B`), then `x(δ(A) ∩ δ(B)) = x(E(A, Bᶜ)) ≤ 1 + ε` and
  `x(δ(A) \ δ(B)) ≥ 1 - ε / 2`.
-/

public section

namespace MetricTSP

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Lemma 2.5** (`lem:cutdecrement`, Section 2.3).
For `G = (V, E, x)`, let `A, B ⊊ V` (with `u₀, v₀ ∉ A, B`) be two crossing `ε_A`- and `ε_B`-near
min cuts respectively. Then `A ∩ B`, `A ∪ B`, `A \ B`, and `B \ A` are `(ε_A + ε_B)`-near min
cuts. -/
theorem lemma_2_5 (G : WeightedGraph V) {A B : Finset V} {εA εB : ℝ}
    (huA : G.u₀ ∉ A) (hvA : G.v₀ ∉ A) (huB : G.u₀ ∉ B) (hvB : G.v₀ ∉ B)
    (hcross : Crosses A B)
    (hA : IsNearMinCut G.E G.x εA A) (hB : IsNearMinCut G.E G.x εB B) :
    IsNearMinCut G.E G.x (εA + εB) (A ∩ B) ∧
    IsNearMinCut G.E G.x (εA + εB) (A ∪ B) ∧
    IsNearMinCut G.E G.x (εA + εB) (A \ B) ∧
    IsNearMinCut G.E G.x (εA + εB) (B \ A) := by
  have hsub := sum_cut_submodular G.E G.x G.x_nonneg A B
  have hpos := sum_cut_posimodular G.E G.x G.x_nonneg A B
  have hAB_inter : 2 ≤ ∑ e ∈ cut G.E (A ∩ B), G.x e :=
    G.two_le_cut' hcross.1
      (fun h => huA (mem_inter.mp h).1) (fun h => hvA (mem_inter.mp h).1)
  have hAB_union : 2 ≤ ∑ e ∈ cut G.E (A ∪ B), G.x e :=
    G.two_le_cut' (hcross.1.mono (inter_subset_left.trans subset_union_left))
      (fun h => (mem_union.mp h).elim huA huB) (fun h => (mem_union.mp h).elim hvA hvB)
  have hAB_sdiff : 2 ≤ ∑ e ∈ cut G.E (A \ B), G.x e :=
    G.two_le_cut' hcross.2.1
      (fun h => huA (mem_sdiff.mp h).1) (fun h => hvA (mem_sdiff.mp h).1)
  have hBA_sdiff : 2 ≤ ∑ e ∈ cut G.E (B \ A), G.x e :=
    G.two_le_cut' hcross.2.2.1
      (fun h => huB (mem_sdiff.mp h).1) (fun h => hvB (mem_sdiff.mp h).1)
  unfold IsNearMinCut at hA hB ⊢
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- **Lemma 2.6** (`lem:nmcuts_largeedges`, Section 2.3; cited from [Ben97, Lemma 5.3.5]).
For `G = (V, E, x)`, let `A, B ⊊ V` (with `u₀, v₀ ∉ A, B`) be two crossing `ε`-near minimum cuts.
Then each of `x(E(A ∩ B, A \ B))`, `x(E(A ∩ B, B \ A))`, `x(E((A ∪ B)ᶜ, A \ B))`, and
`x(E((A ∪ B)ᶜ, B \ A))` is at least `1 - ε / 2`. -/
theorem lemma_2_6 (G : WeightedGraph V) {A B : Finset V} {ε : ℝ}
    (huA : G.u₀ ∉ A) (hvA : G.v₀ ∉ A) (huB : G.u₀ ∉ B) (hvB : G.v₀ ∉ B)
    (hcross : Crosses A B)
    (hA : IsNearMinCut G.E G.x ε A) (hB : IsNearMinCut G.E G.x ε B) :
    1 - ε / 2 ≤ ∑ e ∈ edgesBetween G.E (A ∩ B) (A \ B), G.x e ∧
    1 - ε / 2 ≤ ∑ e ∈ edgesBetween G.E (A ∩ B) (B \ A), G.x e ∧
    1 - ε / 2 ≤ ∑ e ∈ edgesBetween G.E (A ∪ B)ᶜ (A \ B), G.x e ∧
    1 - ε / 2 ≤ ∑ e ∈ edgesBetween G.E (A ∪ B)ᶜ (B \ A), G.x e := by
  have h_inter : 2 ≤ ∑ e ∈ cut G.E (A ∩ B), G.x e :=
    G.two_le_cut' hcross.1
      (fun h => huA (mem_inter.mp h).1) (fun h => hvA (mem_inter.mp h).1)
  have h_union : 2 ≤ ∑ e ∈ cut G.E (A ∪ B), G.x e :=
    G.two_le_cut' (hcross.1.mono (inter_subset_left.trans subset_union_left))
      (fun h => (mem_union.mp h).elim huA huB) (fun h => (mem_union.mp h).elim hvA hvB)
  have h_sdiffAB : 2 ≤ ∑ e ∈ cut G.E (A \ B), G.x e :=
    G.two_le_cut' hcross.2.1
      (fun h => huA (mem_sdiff.mp h).1) (fun h => hvA (mem_sdiff.mp h).1)
  have h_sdiffBA : 2 ≤ ∑ e ∈ cut G.E (B \ A), G.x e :=
    G.two_le_cut' hcross.2.2.1
      (fun h => huB (mem_sdiff.mp h).1) (fun h => hvB (mem_sdiff.mp h).1)
  unfold IsNearMinCut at hA hB
  -- 1. E(A ∩ B, A \ B): (A ∩ B) ⊔ (A \ B) = A
  have h1 : 1 - ε / 2 ≤ ∑ e ∈ edgesBetween G.E (A ∩ B) (A \ B), G.x e := by
    have hd : Disjoint (A ∩ B) (A \ B) := by
      rw [Finset.disjoint_left]; intro v hv1 hv2
      exact (mem_sdiff.mp hv2).2 (mem_inter.mp hv1).2
    have hid := sum_cut_add_of_disjoint G.E G.x hd
    have hu : (A ∩ B) ∪ (A \ B) = A := by ext v; simp only [mem_union, mem_inter, mem_sdiff]; tauto
    rw [hu] at hid
    linarith
  -- 2. E(A ∩ B, B \ A): (A ∩ B) ⊔ (B \ A) = B
  have h2 : 1 - ε / 2 ≤ ∑ e ∈ edgesBetween G.E (A ∩ B) (B \ A), G.x e := by
    have hd : Disjoint (A ∩ B) (B \ A) := by
      rw [Finset.disjoint_left]; intro v hv1 hv2
      exact (mem_sdiff.mp hv2).2 (mem_inter.mp hv1).1
    have hid := sum_cut_add_of_disjoint G.E G.x hd
    have hu : (A ∩ B) ∪ (B \ A) = B := by ext v; simp only [mem_union, mem_inter, mem_sdiff]; tauto
    rw [hu] at hid
    linarith
  -- 3. E((A ∪ B)ᶜ, A \ B): (A ∪ B)ᶜ ⊔ (A \ B) = Bᶜ
  have h3 : 1 - ε / 2 ≤ ∑ e ∈ edgesBetween G.E (A ∪ B)ᶜ (A \ B), G.x e := by
    have hd : Disjoint (A ∪ B)ᶜ (A \ B) := by
      rw [Finset.disjoint_left]; intro v hv1 hv2
      exact (mem_compl.mp hv1) (mem_union_left B (mem_sdiff.mp hv2).1)
    have hid := sum_cut_add_of_disjoint G.E G.x hd
    have hu : (A ∪ B)ᶜ ∪ (A \ B) = Bᶜ := by
      ext v; simp only [mem_union, mem_compl, mem_sdiff]; tauto
    rw [hu, cut_compl G.E (A ∪ B), cut_compl G.E B] at hid
    linarith
  -- 4. E((A ∪ B)ᶜ, B \ A): (A ∪ B)ᶜ ⊔ (B \ A) = Aᶜ
  have h4 : 1 - ε / 2 ≤ ∑ e ∈ edgesBetween G.E (A ∪ B)ᶜ (B \ A), G.x e := by
    have hd : Disjoint (A ∪ B)ᶜ (B \ A) := by
      rw [Finset.disjoint_left]; intro v hv1 hv2
      exact (mem_compl.mp hv1) (mem_union_right A (mem_sdiff.mp hv2).1)
    have hid := sum_cut_add_of_disjoint G.E G.x hd
    have hu : (A ∪ B)ᶜ ∪ (B \ A) = Aᶜ := by
      ext v; simp only [mem_union, mem_compl, mem_sdiff]; tauto
    rw [hu, cut_compl G.E (A ∪ B), cut_compl G.E A] at hid
    linarith
  exact ⟨h1, h2, h3, h4⟩

/-- **Lemma 2.7** (`lem:shared-edges`, Section 2.3).
For `G = (V, E, x)`, let `A, B ⊊ V` be two `ε`-near min cuts such that `A` is nonempty,
`A ⊂ B`, and `u₀, v₀ ∉ B` (hence also `u₀, v₀ ∉ A`). Then
`x(δ(A) ∩ δ(B)) = x(E(A, Bᶜ)) ≤ 1 + ε` and `x(δ(A) \ δ(B)) ≥ 1 - ε / 2`. -/
theorem lemma_2_7 (G : WeightedGraph V) {A B : Finset V} {ε : ℝ}
    (hA_ne : A.Nonempty) (hAB : A ⊂ B)
    (huB : G.u₀ ∉ B) (hvB : G.v₀ ∉ B)
    (hA : IsNearMinCut G.E G.x ε A) (hB : IsNearMinCut G.E G.x ε B) :
    (∑ e ∈ cut G.E A ∩ cut G.E B, G.x e = ∑ e ∈ edgesBetween G.E A Bᶜ, G.x e) ∧
    (∑ e ∈ edgesBetween G.E A Bᶜ, G.x e ≤ 1 + ε) ∧
    (1 - ε / 2 ≤ ∑ e ∈ cut G.E A \ cut G.E B, G.x e) := by
  have hsub : A ⊆ B := hAB.subset
  have hBA_ne : (B \ A).Nonempty := sdiff_nonempty.mpr hAB.not_subset
  have huA : G.u₀ ∉ A := fun h => huB (hsub h)
  have hvA : G.v₀ ∉ A := fun h => hvB (hsub h)
  have h_cutA : 2 ≤ ∑ e ∈ cut G.E A, G.x e := G.two_le_cut' hA_ne huA hvA
  have h_cutBA : 2 ≤ ∑ e ∈ cut G.E (B \ A), G.x e :=
    G.two_le_cut' hBA_ne (fun h => huB (mem_sdiff.mp h).1) (fun h => hvB (mem_sdiff.mp h).1)
  have h1 := sum_cut_of_subset G.E G.x hsub
  have h2 := sum_cut_superset_of_subset G.E G.x hsub
  have h3 := sum_cut_sdiff_of_subset G.E G.x hsub
  have hdisj : Disjoint A (B \ A) := disjoint_sdiff_self_right
  have hid := sum_cut_add_of_disjoint G.E G.x hdisj
  rw [union_sdiff_of_subset hsub] at hid
  unfold IsNearMinCut at hA hB
  refine ⟨by rw [cut_inter_cut_of_subset G.E hsub], by linarith, ?_⟩
  rw [cut_sdiff_cut_of_subset G.E hsub]
  linarith

end MetricTSP
