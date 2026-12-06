module

public import MetricTSP.Basic.Graph
public import MetricTSP.Basic.Measures
public import MetricTSP.Basic.SpanningTrees

import MetricTSP.Prelim.StronglyRayleigh
import MetricTSP.Prelim.TreeConditioning
import MetricTSP.Prelim.CrossingCorrelation
import MetricTSP.Cited.Proofs.Hurwitz
import MetricTSP.Cited.Proofs.StronglyRayleigh
import MetricTSP.Cited.Proofs.Fact211
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith

/-!
# Bundle-level Lemma 2.27 via contraction

This file lifts Lemma 2.27 (`lem:crossingcorrelation`, `MetricTSP/Prelim/CrossingCorrelation.lean`)
from single edges between vertices to parallel edge bundles `e = E(u, v)` and `f = E(v, w)` between
disjoint vertex sets `u, v, w` conditioned to be trees.

In Lemma 5.17 (`probabilistic.tex:236`), the paper applies Lemma 2.27 after conditioning on
`u, v, w` being trees and implicitly contracting `u, v, w` to single vertices (merging parallel
edges in `E(u, v)`, `E(v, w)`, etc.). Here we formalize that contraction in three identical
single-set contraction steps using `isSpanningTree_and_isTreeOn_iff` from
`MetricTSP/Prelim/TreeConditioning.lean`:

* On the support of a spanning tree distribution `ν` where `S` is a tree, the contraction map
  `Sym2.map (contractVertex S)` is injective on `T ∩ (E \ E(S))` and maps it to a spanning tree of
  the simple contracted graph `(Contracted V S, E')`.
* The generating polynomial of the pushforward measure `contractMeasure E S ν` satisfies
  `genPoly (contractMeasure E S ν) z' = genPoly (projection ν (E \ E(S))) (z' ∘ Sym2.map q)`,
  so `IsStronglyRayleigh` transfers immediately via `srClosedProjection`.
* Iterating three times (contracting `u`, then `v`, then `w`) reduces directly to `lemma_2_27`.
-/

@[expose] public section

namespace MetricTSP

open Finset

/-! ### Single-step contraction of a tree-conditioned set `S` -/

private def contractEdges {V : Type*} [DecidableEq V] (E : Finset (Sym2 V)) (S : Finset V) :
    Finset (Sym2 (Contracted V S)) :=
  (E \ edgesIn E S).image (Sym2.map (contractVertex S))

open Classical in
private noncomputable def contractMeasure {V : Type*} [Fintype V] [DecidableEq V]
    (E : Finset (Sym2 V)) (S : Finset V) (ν : Finset (Sym2 V) → ℝ) :
    Finset (Sym2 (Contracted V S)) → ℝ :=
  fun T' => ∑ T : Finset (Sym2 V),
    if (T ∩ (E \ edgesIn E S)).image (Sym2.map (contractVertex S)) = T' then ν T else 0

private theorem contractVertex_eq_iff {V : Type*} [DecidableEq V] (S : Finset V) (a b : V) :
    contractVertex S a = contractVertex S b ↔ (a ∈ S ∧ b ∈ S) ∨ (a ∉ S ∧ b ∉ S ∧ a = b) := by
  simp only [contractVertex]
  by_cases ha : a ∈ S <;> by_cases hb : b ∈ S
  · simp [ha, hb]
  · simp [ha, hb]
  · simp [ha, hb]
  · simp [ha, hb]

private theorem contractEdges_not_isDiag {V : Type*} [DecidableEq V]
    {E : Finset (Sym2 V)} {S : Finset V} (hE : ∀ e ∈ E, ¬ e.IsDiag) :
    ∀ e' ∈ contractEdges E S, ¬ e'.IsDiag := by
  intro e' he'
  rcases mem_image.mp he' with ⟨e, he, rfl⟩
  induction e using Sym2.ind with
  | _ a b =>
    rw [mem_sdiff, mem_edgesIn] at he
    have hab : a ≠ b := fun h => hE s(a, b) he.1 (by simp [h])
    change contractVertex S a ≠ contractVertex S b
    intro h
    rcases (contractVertex_eq_iff S a b).mp h with ⟨ha, hb⟩ | ⟨_, _, rfl⟩
    · exact he.2 ⟨he.1, ha, hb⟩
    · exact hab rfl

private theorem contractStep_support {V : Type*} [Fintype V] [DecidableEq V]
    {E : Finset (Sym2 V)} {S : Finset V} {T : Finset (Sym2 V)}
    (hE : ∀ e ∈ E, ¬ e.IsDiag) (hS : S.Nonempty)
    (hT : IsSpanningTree E T) (hTS : IsTreeOn E S T) :
    IsContractedSpanningTree E S (T ∩ (E \ edgesIn E S)) := by
  have hT_split : (T ∩ edgesIn E S) ∪ (T ∩ (E \ edgesIn E S)) = T := by
    ext e
    simp only [mem_union, mem_inter, mem_sdiff]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro he
      by_cases h : e ∈ edgesIn E S
      · exact Or.inl ⟨he, h⟩
      · exact Or.inr ⟨he, hT.1 he, h⟩
  have hiff := (isSpanningTree_and_isTreeOn_iff hE hS
    (T₁ := T ∩ edgesIn E S) (T₂ := T ∩ (E \ edgesIn E S))
    inter_subset_right inter_subset_right).mp
  rw [hT_split] at hiff
  exact (hiff ⟨hT, hTS⟩).2

private theorem contractMeasure_expect {V : Type*} [Fintype V] [DecidableEq V]
    (E : Finset (Sym2 V)) (S : Finset V) (ν : Finset (Sym2 V) → ℝ)
    (g : Finset (Sym2 (Contracted V S)) → ℝ) :
    expect (contractMeasure E S ν) g =
      expect ν (fun T => g ((T ∩ (E \ edgesIn E S)).image (Sym2.map (contractVertex S)))) := by
  classical
  simp only [expect, contractMeasure, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun T _ => ?_
  simp only [ite_mul, zero_mul, sum_ite_eq, mem_univ, ↓reduceIte]

private theorem contractMeasure_prob {V : Type*} [Fintype V] [DecidableEq V]
    (E : Finset (Sym2 V)) (S : Finset V) (ν : Finset (Sym2 V) → ℝ)
    (P : Finset (Sym2 (Contracted V S)) → Prop) :
    prob (contractMeasure E S ν) P =
      prob ν (fun T => P ((T ∩ (E \ edgesIn E S)).image (Sym2.map (contractVertex S)))) := by
  classical
  have h1 : prob (contractMeasure E S ν) P =
      expect (contractMeasure E S ν) (fun T' => if P T' then (1 : ℝ) else 0) := by
    simp [prob, expect]
  have h2 : prob ν (fun T => P ((T ∩ (E \ edgesIn E S)).image (Sym2.map (contractVertex S)))) =
      expect ν (fun T => if P ((T ∩ (E \ edgesIn E S)).image (Sym2.map (contractVertex S)))
        then (1 : ℝ) else 0) := by
    simp [prob, expect]
  rw [h1, h2, contractMeasure_expect]

private theorem contractMeasure_cond_expect {V : Type*} [Fintype V] [DecidableEq V]
    (E : Finset (Sym2 V)) (S : Finset V) (ν : Finset (Sym2 V) → ℝ)
    (P : Finset (Sym2 (Contracted V S)) → Prop) (P₀ : Finset (Sym2 V) → Prop)
    (g : Finset (Sym2 (Contracted V S)) → ℝ) (g₀ : Finset (Sym2 V) → ℝ)
    (hP : ∀ T, ν T ≠ 0 →
      (P ((T ∩ (E \ edgesIn E S)).image (Sym2.map (contractVertex S))) ↔ P₀ T))
    (hg : ∀ T, ν T ≠ 0 →
      g ((T ∩ (E \ edgesIn E S)).image (Sym2.map (contractVertex S))) = g₀ T) :
    expect (cond (contractMeasure E S ν) P) g = expect (cond ν P₀) g₀ := by
  classical
  have hprob_eq : prob (contractMeasure E S ν) P = prob ν P₀ := by
    rw [contractMeasure_prob]
    simp only [prob]
    refine sum_congr rfl fun T _ => ?_
    by_cases hT : ν T = 0
    · simp [hT]
    · simp [hP T hT]
  have hnum_eq : expect (contractMeasure E S ν) (fun T' => if P T' then g T' else 0) =
      expect ν (fun T => if P₀ T then g₀ T else 0) := by
    rw [contractMeasure_expect]
    simp only [expect]
    refine sum_congr rfl fun T _ => ?_
    by_cases hT : ν T = 0
    · simp [hT]
    · simp [hP T hT, hg T hT]
  have hlhs : expect (cond (contractMeasure E S ν) P) g =
      expect (contractMeasure E S ν) (fun T' => if P T' then g T' else 0) /
        prob (contractMeasure E S ν) P := by
    simp only [expect, cond, sum_div]
    refine sum_congr rfl fun T' _ => ?_
    by_cases h : P T' <;> simp [h, div_mul_eq_mul_div]
  have hrhs : expect (cond ν P₀) g₀ =
      expect ν (fun T => if P₀ T then g₀ T else 0) / prob ν P₀ := by
    simp only [expect, cond, sum_div]
    refine sum_congr rfl fun T _ => ?_
    by_cases h : P₀ T <;> simp [h, div_mul_eq_mul_div]
  rw [hlhs, hrhs, hnum_eq, hprob_eq]

private theorem contractMeasure_isSpanningTreeDist {V : Type*} [Fintype V] [DecidableEq V]
    {E : Finset (Sym2 V)} {S : Finset V} {ν : Finset (Sym2 V) → ℝ}
    (hE : ∀ e ∈ E, ¬ e.IsDiag) (hS : S.Nonempty)
    (htree : IsSpanningTreeDist E ν) (hS_tree : ∀ T, ν T ≠ 0 → IsTreeOn E S T) :
    IsSpanningTreeDist (contractEdges E S) (contractMeasure E S ν) := by
  classical
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro T'
    exact sum_nonneg fun T _ => by split_ifs; exact htree.1.1 T; exact le_rfl
  · have h := contractMeasure_expect E S ν (fun _ => (1 : ℝ))
    simp only [expect, mul_one] at h
    rw [h, htree.1.2]
  · intro T' hT'
    have hex : ∃ T : Finset (Sym2 V),
        (T ∩ (E \ edgesIn E S)).image (Sym2.map (contractVertex S)) = T' ∧ ν T ≠ 0 := by
      by_contra h
      push Not at h
      apply hT'
      simp only [contractMeasure]
      refine sum_eq_zero fun T _ => ?_
      split_ifs with heq
      · exact h T heq
      · rfl
    obtain ⟨T, rfl, hνT⟩ := hex
    have hct := contractStep_support hE hS (htree.2 T hνT) (hS_tree T hνT)
    exact ⟨image_subset_image hct.1, hct.2.2⟩

private theorem contractMeasure_isStronglyRayleigh {V : Type} [Fintype V] [DecidableEq V]
    {E : Finset (Sym2 V)} {S : Finset V} {ν : Finset (Sym2 V) → ℝ}
    (hE : ∀ e ∈ E, ¬ e.IsDiag) (hS : S.Nonempty)
    (htree : IsSpanningTreeDist E ν) (hSR : IsStronglyRayleigh ν)
    (hS_tree : ∀ T, ν T ≠ 0 → IsTreeOn E S T) :
    IsStronglyRayleigh (contractMeasure E S ν) := by
  classical
  let E₂ := E \ edgesIn E S
  let φ : Sym2 V → Sym2 (Contracted V S) := Sym2.map (contractVertex S)
  have hSR_proj : IsStronglyRayleigh (projection ν E₂) :=
    srClosedProjection (Sym2 V) ν E₂ htree.1 hSR
  intro z' hz'
  have hgen : genPoly (contractMeasure E S ν) z' =
      genPoly (projection ν E₂) (fun e => z' (φ e)) := by
    have hlhs : genPoly (contractMeasure E S ν) z' =
        ∑ T : Finset (Sym2 V), (ν T : ℂ) * ∏ e' ∈ (T ∩ E₂).image φ, z' e' := by
      simp only [genPoly, contractMeasure, Complex.ofReal_sum, sum_mul]
      rw [sum_comm]
      refine sum_congr rfl fun T _ => ?_
      have hite : ∀ T' : Finset (Sym2 (Contracted V S)),
          ((if (T ∩ E₂).image φ = T' then ν T else 0 : ℝ) : ℂ) =
            if (T ∩ E₂).image φ = T' then (ν T : ℂ) else 0 := fun T' => by
        split_ifs <;> simp
      simp only [E₂, φ] at hite
      simp only [hite, ite_mul, zero_mul, sum_ite_eq, mem_univ, ↓reduceIte]
      rfl
    have hrhs : genPoly (projection ν E₂) (fun e => z' (φ e)) =
        ∑ T : Finset (Sym2 V), (ν T : ℂ) * ∏ e ∈ T ∩ E₂, z' (φ e) := by
      simp only [genPoly, projection]
      calc
        ∑ A : Finset (Sym2 V),
            ((if A ⊆ E₂ then ∑ T : Finset (Sym2 V), if T ∩ E₂ = A then ν T else 0 else 0 : ℝ) : ℂ) *
              ∏ e ∈ A, z' (φ e)
          = ∑ A : Finset (Sym2 V),
              (∑ T : Finset (Sym2 V), if T ∩ E₂ = A then (ν T : ℂ) else 0) *
                ∏ e ∈ A, z' (φ e) := by
            refine sum_congr rfl fun A _ => ?_
            split_ifs with hsub
            · congr 1
              rw [Complex.ofReal_sum]
              refine sum_congr rfl fun T _ => by split_ifs <;> simp
            · simp only [Complex.ofReal_zero, zero_mul]
              symm
              rw [sum_eq_zero]
              · simp
              · intro T _
                split_ifs with heq
                · exact absurd (heq ▸ inter_subset_right) hsub
                · rfl
        _ = ∑ T : Finset (Sym2 V), (ν T : ℂ) * ∏ e ∈ T ∩ E₂, z' (φ e) := by
            simp only [sum_mul]
            rw [sum_comm]
            refine sum_congr rfl fun T _ => ?_
            simp only [ite_mul, zero_mul, sum_ite_eq, mem_univ, ↓reduceIte]
    rw [hlhs, hrhs]
    refine sum_congr rfl fun T _ => ?_
    by_cases hT : ν T = 0
    · simp [hT]
    · congr 1
      have hinj := (contractStep_support hE hS (htree.2 T hT) (hS_tree T hT)).2.1
      exact Finset.prod_image fun a ha b hb h => hinj ha hb h
  rw [hgen]
  exact hSR_proj (fun e => z' (φ e)) (fun e => hz' (φ e))

/-! ### Saturated vertex sets and fiber preservation -/

private def IsSaturated {V : Type*} [DecidableEq V] (S A : Finset V) : Prop :=
  S ⊆ A ∨ Disjoint A S

private theorem mem_image_contractVertex_iff {V : Type*} [DecidableEq V]
    {S A : Finset V} (hA : IsSaturated S A) (x : V) :
    contractVertex S x ∈ A.image (contractVertex S) ↔ x ∈ A := by
  constructor
  · intro h
    rcases mem_image.mp h with ⟨y, hyA, hyx⟩
    rcases (contractVertex_eq_iff S y x).mp hyx with ⟨hyS, hxS⟩ | ⟨_, _, rfl⟩
    · rcases hA with hsub | hdisj
      · exact hsub hxS
      · exact absurd hyS (disjoint_left.mp hdisj hyA)
    · exact hyA
  · exact mem_image_of_mem _

private theorem image_contractVertex_disjoint {V : Type*} [DecidableEq V]
    {S A B : Finset V} (_hA : IsSaturated S A) (hB : IsSaturated S B) (hAB : Disjoint A B) :
    Disjoint (A.image (contractVertex S)) (B.image (contractVertex S)) := by
  rw [disjoint_left]
  intro x' hxA hxB
  rcases mem_image.mp hxA with ⟨a, haA, rfl⟩
  have haB : a ∈ B := (mem_image_contractVertex_iff hB a).mp hxB
  exact disjoint_left.mp hAB haA haB

private theorem image_contractVertex_card_of_disjoint {V : Type*} [DecidableEq V]
    {S A : Finset V} (hAS : Disjoint A S) :
    (A.image (contractVertex S)).card = A.card := by
  refine card_image_of_injOn fun a ha b hb hab => ?_
  rcases (contractVertex_eq_iff S a b).mp hab with ⟨haS, _⟩ | ⟨_, _, h⟩
  · exact absurd haS (disjoint_left.mp hAS ha)
  · exact h

private theorem image_contractVertex_self {V : Type*} [DecidableEq V]
    {S : Finset V} (hS : S.Nonempty) :
    S.image (contractVertex S) = {Sum.inr ()} := by
  ext x
  simp only [mem_image, mem_singleton]
  constructor
  · rintro ⟨a, ha, rfl⟩; simp [contractVertex, ha]
  · rintro rfl; exact ⟨hS.choose, hS.choose_spec, by simp [contractVertex, hS.choose_spec]⟩

private theorem card_inter_image_eq_of_fiber {V : Type*} [DecidableEq V]
    {E : Finset (Sym2 V)} {T F : Finset (Sym2 V)}
    {S_v : Finset V} {F' : Finset (Sym2 (Contracted V S_v))}
    (hinj : Set.InjOn (Sym2.map (contractVertex S_v))
      ((T ∩ (E \ edgesIn E S_v) : Finset (Sym2 V)) : Set (Sym2 V)))
    (hFsub : F ⊆ E \ edgesIn E S_v)
    (hfiber : ∀ e ∈ E \ edgesIn E S_v, e ∈ F ↔ Sym2.map (contractVertex S_v) e ∈ F') :
    (F' ∩ (T ∩ (E \ edgesIn E S_v)).image (Sym2.map (contractVertex S_v))).card =
      (F ∩ T).card := by
  let E₂ := E \ edgesIn E S_v
  let φ := Sym2.map (contractVertex S_v)
  have heq : F' ∩ (T ∩ E₂).image φ = (F ∩ T).image φ := by
    ext e'
    simp only [mem_inter, mem_image]
    constructor
    · rintro ⟨he'F', e, ⟨heT, heE₂⟩, rfl⟩
      exact ⟨e, ⟨(hfiber e heE₂).mpr he'F', heT⟩, rfl⟩
    · rintro ⟨e, ⟨heF, heT⟩, rfl⟩
      have heE₂ : e ∈ E₂ := hFsub heF
      exact ⟨(hfiber e heE₂).mp heF, e, ⟨heT, heE₂⟩, rfl⟩
  rw [heq, card_image_of_injOn]
  intro a ha b hb h
  exact hinj (mem_coe.mpr (mem_inter.mpr ⟨(mem_inter.mp ha).2, hFsub (mem_inter.mp ha).1⟩))
    (mem_coe.mpr (mem_inter.mpr ⟨(mem_inter.mp hb).2, hFsub (mem_inter.mp hb).1⟩)) h

private theorem fiber_edgesIn {V : Type*} [DecidableEq V]
    {E : Finset (Sym2 V)} {S A : Finset V} (hAS : Disjoint A S) :
    edgesIn E A ⊆ E \ edgesIn E S ∧
      ∀ e ∈ E \ edgesIn E S,
        e ∈ edgesIn E A ↔ Sym2.map (contractVertex S) e ∈
          edgesIn (contractEdges E S) (A.image (contractVertex S)) := by
  refine ⟨fun e he => mem_sdiff.mpr ⟨edgesIn_subset E A he, fun hS => ?_⟩, fun e he => ?_⟩
  · induction e using Sym2.ind with
    | _ a b => exact disjoint_left.mp hAS (mem_edgesIn.mp he).2.1 (mem_edgesIn.mp hS).2.1
  · induction e using Sym2.ind with
    | _ a b =>
      change s(a, b) ∈ edgesIn E A ↔
        s(contractVertex S a, contractVertex S b) ∈
          edgesIn (contractEdges E S) (A.image (contractVertex S))
      simp only [mem_edgesIn, mem_image_contractVertex_iff (Or.inr hAS)]
      exact ⟨fun ⟨_, ha, hb⟩ => ⟨mem_image_of_mem _ he, ha, hb⟩,
        fun ⟨_, ha, hb⟩ => ⟨(mem_sdiff.mp he).1, ha, hb⟩⟩

private theorem fiber_edgesBetween {V : Type*} [DecidableEq V]
    {E : Finset (Sym2 V)} {S A B : Finset V} (hS : S.Nonempty)
    (hA : IsSaturated S A) (hB : IsSaturated S B) (hAB : Disjoint A B) :
    edgesBetween E A B ⊆ E \ edgesIn E S ∧
      ∀ e ∈ E \ edgesIn E S,
        e ∈ edgesBetween E A B ↔ Sym2.map (contractVertex S) e ∈
          edgesBetween (contractEdges E S) (A.image (contractVertex S))
            (B.image (contractVertex S)) := by
  refine ⟨fun e he => mem_sdiff.mpr ⟨edgesBetween_subset E A B he, fun hES => ?_⟩, fun e he => ?_⟩
  · induction e using Sym2.ind with
    | _ a b =>
      rcases mem_edgesIn.mp hES with ⟨_, haS, hbS⟩
      rcases (mem_edgesBetween.mp he).2 with ⟨haA, hbB⟩ | ⟨hbA, haB⟩
      · have hSA : S ⊆ A := hA.resolve_right fun hd => disjoint_left.mp hd haA haS
        have hSB : S ⊆ B := hB.resolve_right fun hd => disjoint_left.mp hd hbB hbS
        exact disjoint_left.mp hAB (hSA hS.choose_spec) (hSB hS.choose_spec)
      · have hSA : S ⊆ A := hA.resolve_right fun hd => disjoint_left.mp hd hbA hbS
        have hSB : S ⊆ B := hB.resolve_right fun hd => disjoint_left.mp hd haB haS
        exact disjoint_left.mp hAB (hSA hS.choose_spec) (hSB hS.choose_spec)
  · induction e using Sym2.ind with
    | _ a b =>
      change s(a, b) ∈ edgesBetween E A B ↔
        s(contractVertex S a, contractVertex S b) ∈
          edgesBetween (contractEdges E S) (A.image (contractVertex S))
            (B.image (contractVertex S))
      simp only [mem_edgesBetween, mem_image_contractVertex_iff hA, mem_image_contractVertex_iff hB]
      exact ⟨fun ⟨_, h⟩ => ⟨mem_image_of_mem _ he, h⟩,
        fun ⟨_, h⟩ => ⟨(mem_sdiff.mp he).1, h⟩⟩

private theorem fiber_cut_sdiff_edgesBetween {V : Type*} [DecidableEq V]
    {E : Finset (Sym2 V)} {S A B : Finset V} (hS : S.Nonempty)
    (hA : IsSaturated S A) (hB : IsSaturated S B) (hAB : Disjoint A B) :
    cut E A \ edgesBetween E A B ⊆ E \ edgesIn E S ∧
      ∀ e ∈ E \ edgesIn E S,
        e ∈ cut E A \ edgesBetween E A B ↔ Sym2.map (contractVertex S) e ∈
          cut (contractEdges E S) (A.image (contractVertex S)) \
            edgesBetween (contractEdges E S) (A.image (contractVertex S))
              (B.image (contractVertex S)) := by
  have hcut : cut E A ⊆ E \ edgesIn E S ∧
      ∀ e ∈ E \ edgesIn E S,
        e ∈ cut E A ↔ Sym2.map (contractVertex S) e ∈
          cut (contractEdges E S) (A.image (contractVertex S)) := by
    refine ⟨fun e he => mem_sdiff.mpr ⟨cut_subset E A he, fun hES => ?_⟩, fun e he => ?_⟩
    · induction e using Sym2.ind with
      | _ a b =>
        rcases mem_edgesIn.mp hES with ⟨_, haS, hbS⟩
        rcases (mem_cut.mp he).2 with ⟨haA, hbA⟩ | ⟨hbA, haA⟩
        · rcases hA with hsub | hdisj
          · exact hbA (hsub hbS)
          · exact disjoint_left.mp hdisj haA haS
        · rcases hA with hsub | hdisj
          · exact haA (hsub haS)
          · exact disjoint_left.mp hdisj hbA hbS
    · induction e using Sym2.ind with
      | _ a b =>
        change s(a, b) ∈ cut E A ↔
          s(contractVertex S a, contractVertex S b) ∈
            cut (contractEdges E S) (A.image (contractVertex S))
        simp only [mem_cut, mem_image_contractVertex_iff hA]
        exact ⟨fun ⟨_, h⟩ => ⟨mem_image_of_mem _ he, h⟩,
          fun ⟨_, h⟩ => ⟨(mem_sdiff.mp he).1, h⟩⟩
  have hbet := fiber_edgesBetween (E := E) hS hA hB hAB
  refine ⟨sdiff_subset.trans hcut.1, fun e he => ?_⟩
  simp only [mem_sdiff, hcut.2 e he, hbet.2 e he]

/-! ### Lifting one contraction step for a triple `(u, v, w)` -/

private theorem contractStep_triple {V : Type} [Fintype V] [DecidableEq V]
    {E : Finset (Sym2 V)} {ν : Finset (Sym2 V) → ℝ} {S u v w : Finset V}
    (hE : ∀ e ∈ E, ¬ e.IsDiag) (hS : S.Nonempty)
    (htree : IsSpanningTreeDist E ν) (hSR : IsStronglyRayleigh ν)
    (hS_tree : ∀ T, ν T ≠ 0 → IsTreeOn E S T)
    (hu : IsSaturated S u) (hv : IsSaturated S v) (hw : IsSaturated S w)
    (huv : Disjoint u v) (hvw : Disjoint v w) (huw : Disjoint u w) :
    let E' := contractEdges E S
    let ν' := contractMeasure E S ν
    let q := contractVertex S
    let u' := u.image q
    let v' := v.image q
    let w' := w.image q
    (∀ e' ∈ E', ¬ e'.IsDiag) ∧
    IsSpanningTreeDist E' ν' ∧
    IsStronglyRayleigh ν' ∧
    Disjoint u' v' ∧ Disjoint v' w' ∧ Disjoint u' w' ∧
    (expect ν' (fun T' => ((edgesBetween E' u' v' ∩ T').card : ℝ)) =
      expect ν (fun T => ((edgesBetween E u v ∩ T).card : ℝ))) ∧
    (expect ν' (fun T' => ((edgesBetween E' v' w' ∩ T').card : ℝ)) =
      expect ν (fun T => ((edgesBetween E v w ∩ T).card : ℝ))) ∧
    (expect ν' (fun T' => (((cut E' u' \ edgesBetween E' u' v') ∩ T').card : ℝ)) =
      expect ν (fun T => (((cut E u \ edgesBetween E u v) ∩ T).card : ℝ))) ∧
    (expect ν' (fun T' => (((cut E' w' \ edgesBetween E' v' w') ∩ T').card : ℝ)) =
      expect ν (fun T => (((cut E w \ edgesBetween E v w) ∩ T).card : ℝ))) ∧
    (expect (cond ν' fun T' => (edgesBetween E' u' v' ∩ T').card = 0)
        (fun T' => (((cut E' w' \ edgesBetween E' v' w') ∩ T').card : ℝ)) =
      expect (cond ν fun T => (edgesBetween E u v ∩ T).card = 0)
        (fun T => (((cut E w \ edgesBetween E v w) ∩ T).card : ℝ))) ∧
    (expect (cond ν' fun T' => (edgesBetween E' v' w' ∩ T').card = 0)
        (fun T' => (((cut E' u' \ edgesBetween E' u' v') ∩ T').card : ℝ)) =
      expect (cond ν fun T => (edgesBetween E v w ∩ T).card = 0)
        (fun T => (((cut E u \ edgesBetween E u v) ∩ T).card : ℝ))) ∧
    (∀ A : Finset V, Disjoint A S → (∀ T, ν T ≠ 0 → IsTreeOn E A T) →
      ∀ T', ν' T' ≠ 0 → IsTreeOn E' (A.image q) T') := by
  classical
  intro E' ν' q u' v' w'
  have hE' := contractEdges_not_isDiag (S := S) hE
  have htree' := contractMeasure_isSpanningTreeDist hE hS htree hS_tree
  have hSR' := contractMeasure_isStronglyRayleigh hE hS htree hSR hS_tree
  have huv' := image_contractVertex_disjoint hu hv huv
  have hvw' := image_contractVertex_disjoint hv hw hvw
  have huw' := image_contractVertex_disjoint hu hw huw
  have hf_uv := fiber_edgesBetween (E := E) hS hu hv huv
  have hf_vw := fiber_edgesBetween (E := E) hS hv hw hvw
  have hf_U := fiber_cut_sdiff_edgesBetween (E := E) hS hu hv huv
  have hf_W := fiber_cut_sdiff_edgesBetween (E := E) hS hw hv hvw.symm
  have hvw_sym : edgesBetween E w v = edgesBetween E v w := by
    ext e; induction e using Sym2.ind with
    | _ a b => simp only [mem_edgesBetween]; tauto
  have hvw'_sym : edgesBetween E' w' v' = edgesBetween E' v' w' := by
    ext e; induction e using Sym2.ind with
    | _ a b => simp only [mem_edgesBetween]; tauto
  rw [hvw_sym, hvw'_sym] at hf_W
  have hcard_eq : ∀ {F : Finset (Sym2 V)} {F' : Finset (Sym2 (Contracted V S))},
      F ⊆ E \ edgesIn E S →
      (∀ e ∈ E \ edgesIn E S, e ∈ F ↔ Sym2.map q e ∈ F') →
      ∀ T, ν T ≠ 0 →
        (F' ∩ (T ∩ (E \ edgesIn E S)).image (Sym2.map q)).card = (F ∩ T).card := by
    intro F F' hsub hfib T hνT
    have hinj := (contractStep_support hE hS (htree.2 T hνT) (hS_tree T hνT)).2.1
    exact card_inter_image_eq_of_fiber hinj hsub hfib
  have hexp_eq : ∀ {F : Finset (Sym2 V)} {F' : Finset (Sym2 (Contracted V S))},
      F ⊆ E \ edgesIn E S →
      (∀ e ∈ E \ edgesIn E S, e ∈ F ↔ Sym2.map q e ∈ F') →
      expect ν' (fun T' => ((F' ∩ T').card : ℝ)) = expect ν (fun T => ((F ∩ T).card : ℝ)) := by
    intro F F' hsub hfib
    rw [contractMeasure_expect]
    simp only [expect]
    refine sum_congr rfl fun T _ => ?_
    by_cases hT : ν T = 0
    · simp [hT]
    · rw [hcard_eq hsub hfib T hT]
  refine ⟨hE', htree', hSR', huv', hvw', huw',
    hexp_eq hf_uv.1 hf_uv.2, hexp_eq hf_vw.1 hf_vw.2,
    hexp_eq hf_U.1 hf_U.2, hexp_eq hf_W.1 hf_W.2, ?_, ?_, ?_⟩
  · exact contractMeasure_cond_expect E S ν _ _ _ _
      (fun T hT => by rw [hcard_eq hf_uv.1 hf_uv.2 T hT])
      (fun T hT => by rw [hcard_eq hf_W.1 hf_W.2 T hT])
  · exact contractMeasure_cond_expect E S ν _ _ _ _
      (fun T hT => by rw [hcard_eq hf_vw.1 hf_vw.2 T hT])
      (fun T hT => by rw [hcard_eq hf_U.1 hf_U.2 T hT])
  · intro A hAS hAT T' hν'T'
    have hex : ∃ T : Finset (Sym2 V),
        (T ∩ (E \ edgesIn E S)).image (Sym2.map q) = T' ∧ ν T ≠ 0 := by
      by_contra h; push Not at h; apply hν'T'
      simp only [ν', contractMeasure]
      exact sum_eq_zero fun T _ => by split_ifs with heq; exact h T heq; rfl
    obtain ⟨T, rfl, hνT⟩ := hex
    have hfA := fiber_edgesIn (E := E) hAS
    simp only [IsTreeOn]
    rw [hcard_eq hfA.1 hfA.2 T hνT, image_contractVertex_card_of_disjoint hAS]
    exact hAT T hνT

/-! ### Bundle-level Lemma 2.27 via 3 single-step contractions -/

private theorem lemma_2_27_singletons
    {V : Type} [Fintype V] [DecidableEq V]
    {E : Finset (Sym2 V)} {ν : Finset (Sym2 V) → ℝ} {u' v' w' : V} {ε : ℝ}
    (hE : ∀ e ∈ E, ¬ e.IsDiag)
    (htree : IsSpanningTreeDist E ν) (hSR : IsStronglyRayleigh ν)
    (huv' : u' ≠ v') (hvw' : v' ≠ w') (huw' : u' ≠ w')
    (he_marg : |expect ν (fun T => ((edgesBetween E {u'} {v'} ∩ T).card : ℝ)) - 1 / 2| < ε)
    (hf_marg : |expect ν (fun T => ((edgesBetween E {v'} {w'} ∩ T).card : ℝ)) - 1 / 2| < ε)
    (hε : ε < 1 / 1000) :
    expect (cond ν fun T => (edgesBetween E {u'} {v'} ∩ T).card = 0)
        (fun T => (((cut E {w'} \ edgesBetween E {v'} {w'}) ∩ T).card : ℝ)) +
      expect (cond ν fun T => (edgesBetween E {v'} {w'} ∩ T).card = 0)
        (fun T => (((cut E {u'} \ edgesBetween E {u'} {v'}) ∩ T).card : ℝ)) ≤
      expect ν (fun T => (((cut E {w'} \ edgesBetween E {v'} {w'}) ∩ T).card : ℝ)) +
        expect ν (fun T => (((cut E {u'} \ edgesBetween E {u'} {v'}) ∩ T).card : ℝ)) +
        81 / 100 := by
  have hbet_single : ∀ {a b : V},
      a ≠ b → edgesBetween E {a} {b} = if s(a, b) ∈ E then {s(a, b)} else ∅ := by
    intro a b _
    ext x
    induction x using Sym2.ind with
    | _ p q =>
      simp only [mem_edgesBetween, mem_singleton]
      split_ifs with hmem
      · simp only [mem_singleton, Sym2.eq_iff]
        exact ⟨fun ⟨_, h⟩ => by tauto, fun h => ⟨by
          rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hmem
          · rwa [Sym2.eq_swap], by tauto⟩⟩
      · simp only [notMem_empty, iff_false, not_and]
        rintro hpq (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact hmem hpq
        · exact hmem (by rwa [Sym2.eq_swap] at hpq)
  have heE : s(u', v') ∈ E := by
    by_contra hnot
    have hemp : edgesBetween E {u'} {v'} = ∅ := by simp [hbet_single huv', hnot]
    have h0 : expect ν (fun T => ((edgesBetween E {u'} {v'} ∩ T).card : ℝ)) = 0 := by
      rw [hemp]; simp [expect]
    rw [h0, abs_lt] at he_marg
    linarith only [he_marg.1, hε]
  have hfE : s(v', w') ∈ E := by
    by_contra hnot
    have hemp : edgesBetween E {v'} {w'} = ∅ := by simp [hbet_single hvw', hnot]
    have h0 : expect ν (fun T => ((edgesBetween E {v'} {w'} ∩ T).card : ℝ)) = 0 := by
      rw [hemp]; simp [expect]
    rw [h0, abs_lt] at hf_marg
    linarith only [hf_marg.1, hε]
  have he_set : edgesBetween E {u'} {v'} = {s(u', v')} := by simp [hbet_single huv', heE]
  have hf_set : edgesBetween E {v'} {w'} = {s(v', w')} := by simp [hbet_single hvw', hfE]
  have hmarg_single : ∀ x : Sym2 V, marginal ν x = expect ν (fun T => (({x} ∩ T).card : ℝ)) := by
    intro x
    simp only [marginal, expect]
    refine sum_congr rfl fun T _ => ?_
    by_cases hx : x ∈ T
    · simp [hx]
    · have : ({x} ∩ T : Finset _) = ∅ := by ext y; simp [hx]
      simp [hx, this]
  have he_marg' : |marginal ν s(u', v') - 1 / 2| < ε := by
    rw [hmarg_single, ← he_set]; exact he_marg
  have hf_marg' : |marginal ν s(v', w') - 1 / 2| < ε := by
    rw [hmarg_single, ← hf_set]; exact hf_marg
  have h227 := lemma_2_27 srClosedProjection theorem_2_10 fact_2_11
    hE htree hSR huv' hvw' huw' heE hfE he_marg' hf_marg' hε
  have hU_erase : (cut E {u'}).erase s(u', v') = cut E {u'} \ edgesBetween E {u'} {v'} := by
    rw [he_set, sdiff_singleton_eq_erase]
  have hW_erase : (cut E {w'}).erase s(v', w') = cut E {w'} \ edgesBetween E {v'} {w'} := by
    rw [hf_set, sdiff_singleton_eq_erase]
  have hcond_e : (fun T : Finset (Sym2 V) => s(u', v') ∉ T) =
      (fun T => (edgesBetween E {u'} {v'} ∩ T).card = 0) := by
    funext T; rw [he_set, card_eq_zero, eq_empty_iff_forall_notMem]
    simp only [mem_inter, mem_singleton, not_and, forall_eq]
  have hcond_f : (fun T : Finset (Sym2 V) => s(v', w') ∉ T) =
      (fun T => (edgesBetween E {v'} {w'} ∩ T).card = 0) := by
    funext T; rw [hf_set, card_eq_zero, eq_empty_iff_forall_notMem]
    simp only [mem_inter, mem_singleton, not_and, forall_eq]
  dsimp only at h227
  rwa [hU_erase, hW_erase, hcond_e, hcond_f] at h227

private theorem lemma_2_27_one_set
    {V : Type} [Fintype V] [DecidableEq V]
    {E : Finset (Sym2 V)} {ν : Finset (Sym2 V) → ℝ} {u' v' : V} {w : Finset V} {ε : ℝ}
    (hE : ∀ e ∈ E, ¬ e.IsDiag)
    (htree : IsSpanningTreeDist E ν) (hSR : IsStronglyRayleigh ν)
    (hw : w.Nonempty)
    (huv : Disjoint ({u'} : Finset V) {v'}) (hvw : Disjoint ({v'} : Finset V) w)
    (huw : Disjoint ({u'} : Finset V) w)
    (hw_tree : ∀ T, ν T ≠ 0 → IsTreeOn E w T)
    (he_marg : |expect ν (fun T => ((edgesBetween E {u'} {v'} ∩ T).card : ℝ)) - 1 / 2| < ε)
    (hf_marg : |expect ν (fun T => ((edgesBetween E {v'} w ∩ T).card : ℝ)) - 1 / 2| < ε)
    (hε : ε < 1 / 1000) :
    expect (cond ν fun T => (edgesBetween E {u'} {v'} ∩ T).card = 0)
        (fun T => (((cut E w \ edgesBetween E {v'} w) ∩ T).card : ℝ)) +
      expect (cond ν fun T => (edgesBetween E {v'} w ∩ T).card = 0)
        (fun T => (((cut E {u'} \ edgesBetween E {u'} {v'}) ∩ T).card : ℝ)) ≤
      expect ν (fun T => (((cut E w \ edgesBetween E {v'} w) ∩ T).card : ℝ)) +
        expect ν (fun T => (((cut E {u'} \ edgesBetween E {u'} {v'}) ∩ T).card : ℝ)) +
        81 / 100 := by
  obtain ⟨hE', htree', hSR', huv', hvw', huw', he', hf', hU', hW', hcW', hcU', _⟩ :=
    contractStep_triple hE hw htree hSR hw_tree
      (Or.inr huw) (Or.inr hvw) (Or.inl subset_rfl) huv hvw huw
  simp only [image_singleton, image_contractVertex_self hw] at huv' hvw' huw' he' hf' hU' hW' hcW' hcU'
  have hres := lemma_2_27_singletons hE' htree' hSR'
    (fun h => disjoint_singleton.mp huv' h)
    (fun h => disjoint_singleton.mp hvw' h)
    (fun h => disjoint_singleton.mp huw' h)
    (he'.symm ▸ he_marg) (hf'.symm ▸ hf_marg) hε
  rwa [hcW', hcU', hW', hU'] at hres

private theorem lemma_2_27_two_sets
    {V : Type} [Fintype V] [DecidableEq V]
    {E : Finset (Sym2 V)} {ν : Finset (Sym2 V) → ℝ} {u' : V} {v w : Finset V} {ε : ℝ}
    (hE : ∀ e ∈ E, ¬ e.IsDiag)
    (htree : IsSpanningTreeDist E ν) (hSR : IsStronglyRayleigh ν)
    (hv : v.Nonempty) (hw : w.Nonempty)
    (huv : Disjoint ({u'} : Finset V) v) (hvw : Disjoint v w) (huw : Disjoint ({u'} : Finset V) w)
    (hv_tree : ∀ T, ν T ≠ 0 → IsTreeOn E v T)
    (hw_tree : ∀ T, ν T ≠ 0 → IsTreeOn E w T)
    (he_marg : |expect ν (fun T => ((edgesBetween E {u'} v ∩ T).card : ℝ)) - 1 / 2| < ε)
    (hf_marg : |expect ν (fun T => ((edgesBetween E v w ∩ T).card : ℝ)) - 1 / 2| < ε)
    (hε : ε < 1 / 1000) :
    expect (cond ν fun T => (edgesBetween E {u'} v ∩ T).card = 0)
        (fun T => (((cut E w \ edgesBetween E v w) ∩ T).card : ℝ)) +
      expect (cond ν fun T => (edgesBetween E v w ∩ T).card = 0)
        (fun T => (((cut E {u'} \ edgesBetween E {u'} v) ∩ T).card : ℝ)) ≤
      expect ν (fun T => (((cut E w \ edgesBetween E v w) ∩ T).card : ℝ)) +
        expect ν (fun T => (((cut E {u'} \ edgesBetween E {u'} v) ∩ T).card : ℝ)) +
        81 / 100 := by
  obtain ⟨hE', htree', hSR', huv', hvw', huw', he', hf', hU', hW', hcW', hcU', htr⟩ :=
    contractStep_triple hE hv htree hSR hv_tree
      (Or.inr huv) (Or.inl subset_rfl) (Or.inr hvw.symm) huv hvw huw
  simp only [image_singleton, image_contractVertex_self hv] at huv' hvw' huw' he' hf' hU' hW' hcW' hcU'
  have hres := lemma_2_27_one_set hE' htree' hSR' (hw.image _)
    huv' hvw' huw' (htr w hvw.symm hw_tree)
    (he'.symm ▸ he_marg) (hf'.symm ▸ hf_marg) hε
  rwa [hcW', hcU', hW', hU'] at hres

/-- **Bundle-level Lemma 2.27** (`lem:crossingcorrelation`, `probabilistic.tex:236`):
For a strongly Rayleigh spanning tree distribution `ν` on a loopless graph `(V, E)` and pairwise
disjoint nonempty sets `u, v, w ⊆ V` that are trees on the support of `ν`, if the parallel edge
bundles `e = E(u, v)` and `f = E(v, w)` have expected intersection within `ε < 1/1000` of `1/2`,
then for `U = δ(u) \ e` and `W = δ(w) \ f`:
`E_ν[W_T | e_T = 0] + E_ν[U_T | f_T = 0] ≤ E_ν[W_T] + E_ν[U_T] + 0.81`. -/
theorem lemma_2_27_bundles
    {V : Type} [Fintype V] [DecidableEq V]
    {E : Finset (Sym2 V)} {ν : Finset (Sym2 V) → ℝ} {u v w : Finset V} {ε : ℝ}
    (hE : ∀ e ∈ E, ¬ e.IsDiag)
    (htree : IsSpanningTreeDist E ν) (hSR : IsStronglyRayleigh ν)
    (hu : u.Nonempty) (hv : v.Nonempty) (hw : w.Nonempty)
    (huv : Disjoint u v) (hvw : Disjoint v w) (huw : Disjoint u w)
    (hu_tree : ∀ T, ν T ≠ 0 → IsTreeOn E u T)
    (hv_tree : ∀ T, ν T ≠ 0 → IsTreeOn E v T)
    (hw_tree : ∀ T, ν T ≠ 0 → IsTreeOn E w T)
    (he_marg : |expect ν (fun T => ((edgesBetween E u v ∩ T).card : ℝ)) - 1 / 2| < ε)
    (hf_marg : |expect ν (fun T => ((edgesBetween E v w ∩ T).card : ℝ)) - 1 / 2| < ε)
    (hε : ε < 1 / 1000) :
    let e := edgesBetween E u v
    let f := edgesBetween E v w
    let U := cut E u \ e
    let W := cut E w \ f
    expect (cond ν fun T => (e ∩ T).card = 0) (fun T => ((W ∩ T).card : ℝ)) +
      expect (cond ν fun T => (f ∩ T).card = 0) (fun T => ((U ∩ T).card : ℝ)) ≤
      expect ν (fun T => ((W ∩ T).card : ℝ)) + expect ν (fun T => ((U ∩ T).card : ℝ)) +
        81 / 100 := by
  obtain ⟨hE', htree', hSR', huv', hvw', huw', he', hf', hU', hW', hcW', hcU', htr⟩ :=
    contractStep_triple hE hu htree hSR hu_tree
      (Or.inl subset_rfl) (Or.inr huv.symm) (Or.inr huw.symm) huv hvw huw
  simp only [image_contractVertex_self hu] at huv' huw' he' hf' hU' hW' hcW' hcU'
  have hres := lemma_2_27_two_sets hE' htree' hSR' (hv.image _) (hw.image _)
    huv' hvw' huw' (htr v huv.symm hv_tree) (htr w huw.symm hw_tree)
    (he'.symm ▸ he_marg) (hf'.symm ▸ hf_marg) hε
  dsimp only
  rwa [hcW', hcU', hW', hU'] at hres

end MetricTSP
