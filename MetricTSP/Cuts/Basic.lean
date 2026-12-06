module

public import MetricTSP.Basic.Graph

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# General properties of cuts and edge sets in weighted graphs

General combinatorial identities and inequalities for `cut`, `edgesIn`, `edgesBetween`, and
`Crosses` on a finite vertex set `V` with edge set `E : Finset (Sym2 V)` and weights
`x : Sym2 V → ℝ`.

Main results:
* Basic set identities for `cut` and `edgesBetween` (`edgesBetween_comm`,
  `cut_eq_edgesBetween_compl`, `cut_union_of_disjoint`, `cut_inter_cut_of_subset`,
  `cut_sdiff_cut_of_subset`, decomposition over disjoint `Finset.biUnion`).
* `sum_cut_add_of_disjoint`: for disjoint `A, B`,
  `x(δ(A)) + x(δ(B)) = x(δ(A ∪ B)) + 2 x(E(A, B))`.
* `sum_cut_submodular_eq` and `sum_cut_submodular`:
  `x(δ(A ∩ B)) + x(δ(A ∪ B)) + 2 x(E(A \ B, B \ A)) = x(δ(A)) + x(δ(B))`, hence
  `x(δ(A ∩ B)) + x(δ(A ∪ B)) ≤ x(δ(A)) + x(δ(B))` when `x ≥ 0` on `E`.
* `sum_cut_posimodular_eq` and `sum_cut_posimodular`:
  `x(δ(A \ B)) + x(δ(B \ A)) + 2 x(E(A ∩ B, (A ∪ B)ᶜ)) = x(δ(A)) + x(δ(B))`, hence
  `x(δ(A \ B)) + x(δ(B \ A)) ≤ x(δ(A)) + x(δ(B))` when `x ≥ 0` on `E`.
* `sum_cut_singleton_eq`: for loopless `E`,
  `∑ v ∈ S, x(δ({v})) = x(δ(S)) + 2 x(E(S))`.
-/

public section

namespace MetricTSP

open Finset

variable {V : Type*} [DecidableEq V]

/-! ### Basic set identities for `cut`, `edgesBetween`, and `edgesIn` -/

theorem edgesBetween_comm (E : Finset (Sym2 V)) (A B : Finset V) :
    edgesBetween E A B = edgesBetween E B A := by
  ext e
  induction e using Sym2.ind with
  | _ u v => simp only [mem_edgesBetween]; tauto

theorem edgesBetween_empty_left (E : Finset (Sym2 V)) (B : Finset V) :
    edgesBetween E ∅ B = ∅ := by
  ext e
  induction e using Sym2.ind with
  | _ u v => simp [mem_edgesBetween]

theorem edgesBetween_empty_right (E : Finset (Sym2 V)) (A : Finset V) :
    edgesBetween E A ∅ = ∅ := by
  rw [edgesBetween_comm, edgesBetween_empty_left]

theorem cut_empty (E : Finset (Sym2 V)) : cut E ∅ = ∅ := by
  ext e
  induction e using Sym2.ind with
  | _ u v => simp [mem_cut]

theorem cut_univ [Fintype V] (E : Finset (Sym2 V)) : cut E univ = ∅ := by
  ext e
  induction e using Sym2.ind with
  | _ u v => simp [mem_cut]

theorem cut_eq_edgesBetween_compl [Fintype V] (E : Finset (Sym2 V)) (S : Finset V) :
    cut E S = edgesBetween E S Sᶜ := by
  ext e
  induction e using Sym2.ind with
  | _ u v => simp only [mem_cut, mem_edgesBetween, mem_compl]

theorem edgesBetween_mono {E : Finset (Sym2 V)} {A₁ A₂ B₁ B₂ : Finset V}
    (hA : A₁ ⊆ A₂) (hB : B₁ ⊆ B₂) :
    edgesBetween E A₁ B₁ ⊆ edgesBetween E A₂ B₂ := by
  intro e he
  induction e using Sym2.ind with
  | _ u v =>
    rw [mem_edgesBetween] at he ⊢
    rcases he with ⟨heE, ⟨hu, hv⟩ | ⟨hv, hu⟩⟩
    · exact ⟨heE, Or.inl ⟨hA hu, hB hv⟩⟩
    · exact ⟨heE, Or.inr ⟨hA hv, hB hu⟩⟩

theorem edgesBetween_union_left (E : Finset (Sym2 V)) (A₁ A₂ B : Finset V) :
    edgesBetween E (A₁ ∪ A₂) B = edgesBetween E A₁ B ∪ edgesBetween E A₂ B := by
  ext e
  induction e using Sym2.ind with
  | _ u v => simp only [mem_edgesBetween, mem_union]; tauto

theorem edgesBetween_union_right (E : Finset (Sym2 V)) (A B₁ B₂ : Finset V) :
    edgesBetween E A (B₁ ∪ B₂) = edgesBetween E A B₁ ∪ edgesBetween E A B₂ := by
  rw [edgesBetween_comm, edgesBetween_union_left, edgesBetween_comm E B₁ A, edgesBetween_comm E B₂ A]

theorem edgesBetween_biUnion_left {ι : Type*} (E : Finset (Sym2 V)) (I : Finset ι)
    (f : ι → Finset V) (B : Finset V) :
    edgesBetween E (I.biUnion f) B = I.biUnion (fun i => edgesBetween E (f i) B) := by
  ext e
  induction e using Sym2.ind with
  | _ u v =>
    simp only [mem_edgesBetween, mem_biUnion]
    constructor
    · rintro ⟨he, ⟨⟨i, hi, hu⟩, hv⟩ | ⟨⟨i, hi, hv⟩, hu⟩⟩
      · exact ⟨i, hi, he, Or.inl ⟨hu, hv⟩⟩
      · exact ⟨i, hi, he, Or.inr ⟨hv, hu⟩⟩
    · rintro ⟨i, hi, he, ⟨hu, hv⟩ | ⟨hv, hu⟩⟩
      · exact ⟨he, Or.inl ⟨⟨i, hi, hu⟩, hv⟩⟩
      · exact ⟨he, Or.inr ⟨⟨i, hi, hv⟩, hu⟩⟩

theorem edgesBetween_biUnion_right {ι : Type*} (E : Finset (Sym2 V)) (A : Finset V)
    (I : Finset ι) (f : ι → Finset V) :
    edgesBetween E A (I.biUnion f) = I.biUnion (fun i => edgesBetween E A (f i)) := by
  rw [edgesBetween_comm, edgesBetween_biUnion_left]
  exact biUnion_congr rfl fun _ _ => edgesBetween_comm _ _ _

theorem disjoint_edgesBetween {E : Finset (Sym2 V)} {A B C D : Finset V}
    (h1 : Disjoint A C ∨ Disjoint B D) (h2 : Disjoint A D ∨ Disjoint B C) :
    Disjoint (edgesBetween E A B) (edgesBetween E C D) := by
  rw [Finset.disjoint_left]
  intro e he1 he2
  induction e using Sym2.ind with
  | _ u v =>
    rw [mem_edgesBetween] at he1 he2
    rcases he1 with ⟨_, ⟨huA, hvB⟩ | ⟨hvA, huB⟩⟩ <;>
    rcases he2 with ⟨_, ⟨huC, hvD⟩ | ⟨hvC, huD⟩⟩
    · rcases h1 with h | h
      · exact Finset.disjoint_left.mp h huA huC
      · exact Finset.disjoint_left.mp h hvB hvD
    · rcases h2 with h | h
      · exact Finset.disjoint_left.mp h huA huD
      · exact Finset.disjoint_left.mp h hvB hvC
    · rcases h2 with h | h
      · exact Finset.disjoint_left.mp h hvA hvD
      · exact Finset.disjoint_left.mp h huB huC
    · rcases h1 with h | h
      · exact Finset.disjoint_left.mp h hvA hvC
      · exact Finset.disjoint_left.mp h huB huD

theorem disjoint_edgesBetween_left {E : Finset (Sym2 V)} {A₁ A₂ B : Finset V}
    (h12 : Disjoint A₁ A₂) (h1B : Disjoint A₁ B) :
    Disjoint (edgesBetween E A₁ B) (edgesBetween E A₂ B) :=
  disjoint_edgesBetween (Or.inl h12) (Or.inl h1B)

theorem disjoint_edgesBetween_right {E : Finset (Sym2 V)} {A B₁ B₂ : Finset V}
    (h12 : Disjoint B₁ B₂) (hA2 : Disjoint A B₂) :
    Disjoint (edgesBetween E A B₁) (edgesBetween E A B₂) :=
  disjoint_edgesBetween (Or.inr h12) (Or.inl hA2)

theorem sum_edgesBetween_biUnion_left {ι : Type*} (E : Finset (Sym2 V)) (x : Sym2 V → ℝ)
    (I : Finset ι) (f : ι → Finset V) (B : Finset V)
    (hpair : (I : Set ι).PairwiseDisjoint f)
    (hdisjB : ∀ i ∈ I, Disjoint (f i) B) :
    ∑ e ∈ edgesBetween E (I.biUnion f) B, x e =
      ∑ i ∈ I, ∑ e ∈ edgesBetween E (f i) B, x e := by
  rw [edgesBetween_biUnion_left, Finset.sum_biUnion]
  intro i hi j hj hij
  exact disjoint_edgesBetween_left (hpair hi hj hij) (hdisjB i hi)

theorem sum_edgesBetween_biUnion_right {ι : Type*} (E : Finset (Sym2 V)) (x : Sym2 V → ℝ)
    (A : Finset V) (I : Finset ι) (f : ι → Finset V)
    (hpair : (I : Set ι).PairwiseDisjoint f)
    (hdisjA : ∀ i ∈ I, Disjoint A (f i)) :
    ∑ e ∈ edgesBetween E A (I.biUnion f), x e =
      ∑ i ∈ I, ∑ e ∈ edgesBetween E A (f i), x e := by
  rw [edgesBetween_comm, sum_edgesBetween_biUnion_left E x I f A hpair (fun i hi => (hdisjA i hi).symm)]
  exact sum_congr rfl fun i _ => by rw [edgesBetween_comm]

theorem sum_cut_eq_sum_biUnion_compl [Fintype V] {ι : Type*} (E : Finset (Sym2 V))
    (x : Sym2 V → ℝ) (S : Finset V) (I : Finset ι) (f : ι → Finset V)
    (hcover : Sᶜ = I.biUnion f) (hpair : (I : Set ι).PairwiseDisjoint f) :
    ∑ e ∈ cut E S, x e = ∑ i ∈ I, ∑ e ∈ edgesBetween E S (f i), x e := by
  rw [cut_eq_edgesBetween_compl, hcover]
  refine sum_edgesBetween_biUnion_right E x S I f hpair fun i hi => ?_
  rw [Finset.disjoint_left]
  intro v hvS hvf
  have hvSc : v ∈ Sᶜ := by
    rw [hcover]
    exact mem_biUnion.mpr ⟨i, hi, hvf⟩
  exact (mem_compl.mp hvSc) hvS

theorem cut_eq_edgesBetween_of_subset [Fintype V] (E : Finset (Sym2 V)) {A B : Finset V}
    (hAB : A ⊆ B) :
    cut E A = edgesBetween E A (B \ A) ∪ edgesBetween E A Bᶜ := by
  rw [cut_eq_edgesBetween_compl, ← edgesBetween_union_right]
  congr 1
  ext v
  simp only [mem_compl, mem_union, mem_sdiff]
  by_cases hvB : v ∈ B
  · simp [hvB]
  · simp [hvB]
    exact fun hvA => hvB (hAB hvA)

theorem cut_inter_cut_of_subset [Fintype V] (E : Finset (Sym2 V)) {A B : Finset V}
    (hAB : A ⊆ B) :
    cut E A ∩ cut E B = edgesBetween E A Bᶜ := by
  ext e
  induction e using Sym2.ind with
  | _ u v =>
    simp only [mem_inter, mem_cut, mem_edgesBetween, mem_compl]
    constructor
    · rintro ⟨⟨he, ⟨huA, hvA⟩ | ⟨hvA, huA⟩⟩, ⟨_, ⟨huB, hvB⟩ | ⟨hvB, huB⟩⟩⟩
      · exact ⟨he, Or.inl ⟨huA, hvB⟩⟩
      · exact absurd (hAB huA) huB
      · exact absurd (hAB hvA) hvB
      · exact ⟨he, Or.inr ⟨hvA, huB⟩⟩
    · rintro ⟨he, ⟨huA, hvB⟩ | ⟨hvA, huB⟩⟩
      · exact ⟨⟨he, Or.inl ⟨huA, fun hvA => hvB (hAB hvA)⟩⟩, ⟨he, Or.inl ⟨hAB huA, hvB⟩⟩⟩
      · exact ⟨⟨he, Or.inr ⟨hvA, fun huA => huB (hAB huA)⟩⟩, ⟨he, Or.inr ⟨hAB hvA, huB⟩⟩⟩

theorem cut_sdiff_cut_of_subset [Fintype V] (E : Finset (Sym2 V)) {A B : Finset V}
    (hAB : A ⊆ B) :
    cut E A \ cut E B = edgesBetween E A (B \ A) := by
  ext e
  induction e using Sym2.ind with
  | _ u v =>
    simp only [mem_sdiff, mem_cut, mem_edgesBetween]
    constructor
    · rintro ⟨⟨he, ⟨huA, hvA⟩ | ⟨hvA, huA⟩⟩, hB⟩
      · refine ⟨he, Or.inl ⟨huA, ?_, hvA⟩⟩
        by_contra hvB
        exact hB ⟨he, Or.inl ⟨hAB huA, hvB⟩⟩
      · refine ⟨he, Or.inr ⟨hvA, ?_, huA⟩⟩
        by_contra huB
        exact hB ⟨he, Or.inr ⟨hAB hvA, huB⟩⟩
    · rintro ⟨he, ⟨huA, hvB, hvA⟩ | ⟨hvA, huB, huA⟩⟩
      · refine ⟨⟨he, Or.inl ⟨huA, hvA⟩⟩, ?_⟩
        rintro ⟨_, ⟨_, hv⟩ | ⟨_, hu⟩⟩
        · exact hv hvB
        · exact hu (hAB huA)
      · refine ⟨⟨he, Or.inr ⟨hvA, huA⟩⟩, ?_⟩
        rintro ⟨_, ⟨_, hv⟩ | ⟨_, hu⟩⟩
        · exact hv (hAB hvA)
        · exact hu huB

theorem cut_sdiff_of_subset [Fintype V] (E : Finset (Sym2 V)) {A B : Finset V} (hAB : A ⊆ B) :
    cut E (B \ A) = edgesBetween E A (B \ A) ∪ edgesBetween E (B \ A) Bᶜ := by
  rw [cut_eq_edgesBetween_compl, edgesBetween_comm E A (B \ A), ← edgesBetween_union_right]
  congr 1
  ext v
  simp only [mem_compl, mem_sdiff, mem_union]
  by_cases hvB : v ∈ B <;> by_cases hvA : v ∈ A
  · simp [hvB, hvA]
  · simp [hvB, hvA]
  · exact absurd (hAB hvA) hvB
  · simp [hvB, hvA]

theorem cut_superset_of_subset [Fintype V] (E : Finset (Sym2 V)) {A B : Finset V} (hAB : A ⊆ B) :
    cut E B = edgesBetween E A Bᶜ ∪ edgesBetween E (B \ A) Bᶜ := by
  rw [cut_eq_edgesBetween_compl, ← edgesBetween_union_left, union_sdiff_of_subset hAB]

/-! ### Disjoint-union cut identity -/

theorem sum_cut_of_subset [Fintype V] (E : Finset (Sym2 V)) (x : Sym2 V → ℝ) {A B : Finset V}
    (hAB : A ⊆ B) :
    ∑ e ∈ cut E A, x e =
      ∑ e ∈ edgesBetween E A (B \ A), x e + ∑ e ∈ edgesBetween E A Bᶜ, x e := by
  rw [cut_eq_edgesBetween_of_subset E hAB, sum_union]
  refine disjoint_edgesBetween_right ?_ ?_
  · rw [Finset.disjoint_left]
    intro v hv1 hv2
    exact (mem_compl.mp hv2) (mem_sdiff.mp hv1).1
  · rw [Finset.disjoint_left]
    intro v hv1 hv2
    exact (mem_compl.mp hv2) (hAB hv1)

theorem sum_cut_superset_of_subset [Fintype V] (E : Finset (Sym2 V)) (x : Sym2 V → ℝ)
    {A B : Finset V} (hAB : A ⊆ B) :
    ∑ e ∈ cut E B, x e =
      ∑ e ∈ edgesBetween E A Bᶜ, x e + ∑ e ∈ edgesBetween E (B \ A) Bᶜ, x e := by
  rw [cut_superset_of_subset E hAB, sum_union]
  refine disjoint_edgesBetween_left disjoint_sdiff_self_right ?_
  rw [Finset.disjoint_left]
  intro v hv1 hv2
  exact (mem_compl.mp hv2) (hAB hv1)

theorem sum_cut_sdiff_of_subset [Fintype V] (E : Finset (Sym2 V)) (x : Sym2 V → ℝ)
    {A B : Finset V} (hAB : A ⊆ B) :
    ∑ e ∈ cut E (B \ A), x e =
      ∑ e ∈ edgesBetween E A (B \ A), x e + ∑ e ∈ edgesBetween E (B \ A) Bᶜ, x e := by
  rw [cut_sdiff_of_subset E hAB, sum_union]
  rw [edgesBetween_comm E A (B \ A)]
  refine disjoint_edgesBetween_right ?_ ?_
  · rw [Finset.disjoint_left]
    intro v hv1 hv2
    exact (mem_compl.mp hv2) (hAB hv1)
  · rw [Finset.disjoint_left]
    intro v hv1 hv2
    exact (mem_compl.mp hv2) (mem_sdiff.mp hv1).1

/-- Disjoint-union cut identity: for disjoint `A` and `B`,
`x(δ(A)) + x(δ(B)) = x(δ(A ∪ B)) + 2 x(E(A, B))`. -/
theorem sum_cut_add_of_disjoint [Fintype V] (E : Finset (Sym2 V)) (x : Sym2 V → ℝ)
    {A B : Finset V} (hAB : Disjoint A B) :
    ∑ e ∈ cut E A, x e + ∑ e ∈ cut E B, x e =
      ∑ e ∈ cut E (A ∪ B), x e + 2 * ∑ e ∈ edgesBetween E A B, x e := by
  have hsub : A ⊆ A ∪ B := subset_union_left
  have hsdiff : (A ∪ B) \ A = B := union_sdiff_cancel_left hAB
  have h1 := sum_cut_of_subset E x hsub
  have h2 := sum_cut_sdiff_of_subset E x hsub
  have h3 := sum_cut_superset_of_subset E x hsub
  rw [hsdiff] at h1 h2 h3
  linarith

/-! ### Submodularity and posimodularity of the cut function -/

/-- Exact submodularity identity for cuts:
`x(δ(A ∩ B)) + x(δ(A ∪ B)) + 2 x(E(A \ B, B \ A)) = x(δ(A)) + x(δ(B))`. -/
theorem sum_cut_submodular_eq [Fintype V] (E : Finset (Sym2 V)) (x : Sym2 V → ℝ)
    (A B : Finset V) :
    ∑ e ∈ cut E (A ∩ B), x e + ∑ e ∈ cut E (A ∪ B), x e +
        2 * ∑ e ∈ edgesBetween E (A \ B) (B \ A), x e =
      ∑ e ∈ cut E A, x e + ∑ e ∈ cut E B, x e := by
  have hAB : A \ (A ∩ B) = A \ B := sdiff_inter_self_left A B
  have hdisj1 : Disjoint (A \ B) (B \ A) := disjoint_sdiff_sdiff
  have hdisj2 : Disjoint (A ∩ B) (A \ B) := by
    rw [← hAB]; exact disjoint_sdiff_self_right
  have hdisj3 : Disjoint (A ∩ B) (B \ A) := by
    rw [Finset.disjoint_left]; intro v hv1 hv2
    exact (mem_sdiff.mp hv2).2 (mem_inter.mp hv1).1
  have hA : (A ∩ B) ∪ (A \ B) = A := by ext v; simp only [mem_union, mem_inter, mem_sdiff]; tauto
  have hB : (A ∩ B) ∪ (B \ A) = B := by ext v; simp only [mem_union, mem_inter, mem_sdiff]; tauto
  have hU : (A ∩ B) ∪ ((A \ B) ∪ (B \ A)) = A ∪ B := by ext v; simp only [mem_union, mem_inter, mem_sdiff]; tauto
  -- Apply disjoint-union cut identity four times
  have eqA := sum_cut_add_of_disjoint E x hdisj2
  rw [hA] at eqA
  have eqB := sum_cut_add_of_disjoint E x hdisj3
  rw [hB] at eqB
  have eqSym := sum_cut_add_of_disjoint E x hdisj1
  have hdisj4 : Disjoint (A ∩ B) ((A \ B) ∪ (B \ A)) := disjoint_union_right.mpr ⟨hdisj2, hdisj3⟩
  have eqU := sum_cut_add_of_disjoint E x hdisj4
  rw [hU] at eqU
  have hEB : ∑ e ∈ edgesBetween E (A ∩ B) ((A \ B) ∪ (B \ A)), x e =
      ∑ e ∈ edgesBetween E (A ∩ B) (A \ B), x e + ∑ e ∈ edgesBetween E (A ∩ B) (B \ A), x e := by
    rw [edgesBetween_union_right, sum_union (disjoint_edgesBetween_right hdisj1 hdisj3)]
  linarith

/-- Cut submodularity: when `x ≥ 0` on `E`,
`x(δ(A ∩ B)) + x(δ(A ∪ B)) ≤ x(δ(A)) + x(δ(B))`. -/
theorem sum_cut_submodular [Fintype V] (E : Finset (Sym2 V)) (x : Sym2 V → ℝ)
    (hx : ∀ e ∈ E, 0 ≤ x e) (A B : Finset V) :
    ∑ e ∈ cut E (A ∩ B), x e + ∑ e ∈ cut E (A ∪ B), x e ≤
      ∑ e ∈ cut E A, x e + ∑ e ∈ cut E B, x e := by
  have heq := sum_cut_submodular_eq E x A B
  have hnn : 0 ≤ ∑ e ∈ edgesBetween E (A \ B) (B \ A), x e :=
    sum_nonneg fun e he => hx e (edgesBetween_subset E _ _ he)
  linarith

/-- Exact posimodularity identity for cuts:
`x(δ(A \ B)) + x(δ(B \ A)) + 2 x(E(A ∩ B, (A ∪ B)ᶜ)) = x(δ(A)) + x(δ(B))`. -/
theorem sum_cut_posimodular_eq [Fintype V] (E : Finset (Sym2 V)) (x : Sym2 V → ℝ)
    (A B : Finset V) :
    ∑ e ∈ cut E (A \ B), x e + ∑ e ∈ cut E (B \ A), x e +
        2 * ∑ e ∈ edgesBetween E (A ∩ B) (A ∪ B)ᶜ, x e =
      ∑ e ∈ cut E A, x e + ∑ e ∈ cut E B, x e := by
  have h := sum_cut_submodular_eq E x A Bᶜ
  have h1 : A ∩ Bᶜ = A \ B := by ext v; simp [mem_sdiff]
  have h2 : (A ∪ Bᶜ)ᶜ = B \ A := by ext v; simp [mem_sdiff]; tauto
  have h3 : A \ Bᶜ = A ∩ B := by ext v; simp
  have h4 : Bᶜ \ A = (A ∪ B)ᶜ := by ext v; simp [mem_sdiff]; tauto
  rw [h1, h3, h4, cut_compl E B, ← cut_compl E (A ∪ Bᶜ), h2] at h
  exact h

/-- Cut posimodularity: when `x ≥ 0` on `E`,
`x(δ(A \ B)) + x(δ(B \ A)) ≤ x(δ(A)) + x(δ(B))`. -/
theorem sum_cut_posimodular [Fintype V] (E : Finset (Sym2 V)) (x : Sym2 V → ℝ)
    (hx : ∀ e ∈ E, 0 ≤ x e) (A B : Finset V) :
    ∑ e ∈ cut E (A \ B), x e + ∑ e ∈ cut E (B \ A), x e ≤
      ∑ e ∈ cut E A, x e + ∑ e ∈ cut E B, x e := by
  have heq := sum_cut_posimodular_eq E x A B
  have hnn : 0 ≤ ∑ e ∈ edgesBetween E (A ∩ B) (A ∪ B)ᶜ, x e :=
    sum_nonneg fun e he => hx e (edgesBetween_subset E _ _ he)
  linarith

/-! ### Sum of vertex degrees over a set -/

/-- For a loopless edge set `E` and any vertex set `S`,
`∑ v ∈ S, x(δ({v})) = x(δ(S)) + 2 x(E(S))`. -/
theorem sum_cut_singleton_eq [Fintype V] (E : Finset (Sym2 V)) (x : Sym2 V → ℝ)
    (hloop : ∀ e ∈ E, ¬ e.IsDiag) (S : Finset V) :
    ∑ v ∈ S, ∑ e ∈ cut E {v}, x e =
      ∑ e ∈ cut E S, x e + 2 * ∑ e ∈ edgesIn E S, x e := by
  induction S using Finset.induction_on with
  | empty =>
    have hE : edgesIn E ∅ = ∅ := by
      ext e; induction e using Sym2.ind with | _ u v => simp [mem_edgesIn]
    simp [cut_empty, hE]
  | @insert a s has ih =>
    rw [sum_insert has, ih]
    have hdisj : Disjoint {a} s := disjoint_singleton_left.mpr has
    have hcut := sum_cut_add_of_disjoint E x hdisj
    rw [singleton_union] at hcut
    have hIn : edgesIn E (insert a s) = edgesIn E s ∪ edgesBetween E {a} s := by
      ext e
      induction e using Sym2.ind with
      | _ u v =>
        simp only [mem_edgesIn, mem_union, mem_edgesBetween, mem_insert, mem_singleton]
        constructor
        · rintro ⟨he, rfl | hu, rfl | hv⟩
          · exact absurd rfl (hloop _ he)
          · exact Or.inr ⟨he, Or.inl ⟨rfl, hv⟩⟩
          · exact Or.inr ⟨he, Or.inr ⟨rfl, hu⟩⟩
          · exact Or.inl ⟨he, hu, hv⟩
        · rintro (⟨he, hu, hv⟩ | ⟨he, ⟨rfl, hv⟩ | ⟨rfl, hu⟩⟩)
          · exact ⟨he, Or.inr hu, Or.inr hv⟩
          · exact ⟨he, Or.inl rfl, Or.inr hv⟩
          · exact ⟨he, Or.inr hu, Or.inl rfl⟩
    have hdisjE : Disjoint (edgesIn E s) (edgesBetween E {a} s) := by
      rw [Finset.disjoint_left]
      intro e he1 he2
      induction e using Sym2.ind with
      | _ u v =>
        rw [mem_edgesIn] at he1
        simp only [mem_edgesBetween, mem_singleton] at he2
        rcases he2 with ⟨_, ⟨rfl, _⟩ | ⟨rfl, _⟩⟩
        · exact has he1.2.1
        · exact has he1.2.2
    rw [hIn, sum_union hdisjE]
    linarith

/-! ### Basic facts about `Crosses` -/

theorem Crosses.symm [Fintype V] {A B : Finset V} (h : Crosses A B) : Crosses B A :=
  ⟨by simpa [inter_comm] using h.1, h.2.2.1, h.2.1, by simpa [union_comm] using h.2.2.2⟩

theorem Crosses.nonempty_left [Fintype V] {A B : Finset V} (h : Crosses A B) : A.Nonempty :=
  h.1.mono inter_subset_left

theorem Crosses.nonempty_right [Fintype V] {A B : Finset V} (h : Crosses A B) : B.Nonempty :=
  h.1.mono inter_subset_right

theorem Crosses.ne_univ_left [Fintype V] {A B : Finset V} (h : Crosses A B) : A ≠ univ := by
  obtain ⟨v, hv⟩ := h.2.2.2
  intro hA
  simp [hA] at hv

theorem Crosses.ne_univ_right [Fintype V] {A B : Finset V} (h : Crosses A B) : B ≠ univ :=
  h.symm.ne_univ_left

theorem Crosses.union_ne_univ [Fintype V] {A B : Finset V} (h : Crosses A B) : A ∪ B ≠ univ := by
  obtain ⟨v, hv⟩ := h.2.2.2
  intro hU
  rw [hU] at hv
  exact (mem_compl.mp hv) (mem_univ v)

theorem WeightedGraph.ne_univ_of_not_mem_u₀ [Fintype V] (G : WeightedGraph V) {S : Finset V}
    (hu : G.u₀ ∉ S) : S ≠ univ := by
  intro hS
  rw [hS] at hu
  exact hu (mem_univ G.u₀)

theorem WeightedGraph.two_le_cut' [Fintype V] (G : WeightedGraph V) {S : Finset V}
    (hS : S.Nonempty) (hu : G.u₀ ∉ S) (hv : G.v₀ ∉ S) :
    2 ≤ ∑ e ∈ cut G.E S, G.x e :=
  G.two_le_cut S hS (G.ne_univ_of_not_mem_u₀ hu) hu hv

end MetricTSP
