module

public import MetricTSP.Basic.Graph
public import MetricTSP.Basic.Measures
public import MetricTSP.Basic.SpanningTrees

import MetricTSP.Prelim.TreeConditioning
import MetricTSP.Prelim.CrossingCorrelation
import MetricTSP.Cited.Proofs.Hurwitz
import MetricTSP.Cited.Proofs.StronglyRayleigh
import MetricTSP.Cited.Proofs.Fact211
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Three-cut contraction and bundle version of Lemma 2.27

In Lemma 5.23 (`lem:one-of-two-211`, `probabilistic-app.tex:189-192`), the paper applies
Lemma 2.27 (`lem:crossingcorrelation`) after conditioning on three pairwise disjoint sets
`u, v, w` being trees and contracting `u, v, w` into single vertices, merging any parallel edges
between each pair into a single edge bundle.

This file formalizes that single-cut contraction step (`contractOne_exists`) preserving:
* looplessness,
* the spanning-tree support (`IsSpanningTreeDist`, via `isSpanningTree_and_isTreeOn_iff`),
* the strongly Rayleigh property (`IsStronglyRayleigh`, via `genPoly` substitution and
  `srClosedProjection`),
* `IsTreeOn` for every set disjoint from the contracted cut, and
* exact edge-count preservation on `edgesBetween` and `cut \ edgesBetween`.

Iterating `contractOne_exists` three times on `u, v, w` lifts `lemma_2_27` to
`lemma_2_27_bundles`.
-/

public section

namespace MetricTSP.TwoOneOne

open Finset

section SingleContraction

variable {V : Type} [DecidableEq V]

/-- The edge map `Sym2.map (contractVertex S)` induced by contracting `S`. -/
private def contractEdge (S : Finset V) : Sym2 V → Sym2 (Contracted V S) :=
  Sym2.map (contractVertex S)

/-- Contracted simple edge set `E' = (E \ E(S)).image (contractEdge S)`. -/
private def contractedEdges (E : Finset (Sym2 V)) (S : Finset V) :
    Finset (Sym2 (Contracted V S)) :=
  (E \ edgesIn E S).image (contractEdge S)

/-- Pushforward of a tree distribution `ν` under contracting `S`:
`ν'(T') = ∑_{T : (T \ E(S)).image φ = T'} ν(T)`. -/
private noncomputable def contractedMeasure [Fintype V] (E : Finset (Sym2 V)) (S : Finset V)
    (ν : Finset (Sym2 V) → ℝ) : Finset (Sym2 (Contracted V S)) → ℝ :=
  fun T' => ∑ T, if (T \ edgesIn E S).image (contractEdge S) = T' then ν T else 0

private lemma contractEdge_not_isDiag {E : Finset (Sym2 V)} {S : Finset V} {e : Sym2 V}
    (hE : ∀ e' ∈ E, ¬ e'.IsDiag) (he : e ∈ E \ edgesIn E S) :
    ¬ (contractEdge S e).IsDiag := by
  induction e using Sym2.ind with
  | _ a b =>
    rw [mem_sdiff, mem_edgesIn] at he
    have hab : a ≠ b := fun h => hE s(a, b) he.1 (by simp [h])
    change contractVertex S a ≠ contractVertex S b
    simp only [contractVertex]
    by_cases ha : a ∈ S <;> by_cases hb : b ∈ S
    · exact absurd ⟨he.1, ha, hb⟩ he.2
    · simp [ha, hb]
    · simp [ha, hb]
    · simp only [ha, hb, ↓reduceDIte, ne_eq, Sum.inl.injEq, Subtype.mk.injEq]
      exact hab

private lemma contractedEdges_loopless {E : Finset (Sym2 V)} {S : Finset V}
    (hE : ∀ e' ∈ E, ¬ e'.IsDiag) :
    ∀ e' ∈ contractedEdges E S, ¬ e'.IsDiag := by
  intro e' he'
  rcases mem_image.mp he' with ⟨e, he, rfl⟩
  exact contractEdge_not_isDiag hE he

private lemma contractVertex_mem_image_iff {S R : Finset V}
    (hSR : R = S ∨ Disjoint R S) (v : V) :
    contractVertex S v ∈ R.image (contractVertex S) ↔ v ∈ R := by
  rcases hSR with rfl | hdisj
  · simp only [mem_image, contractVertex]
    constructor
    · rintro ⟨w, hw, hvw⟩
      by_cases hv : v ∈ R
      · exact hv
      · simp [hw, hv] at hvw
    · intro hv; exact ⟨v, hv, rfl⟩
  · simp only [mem_image, contractVertex]
    constructor
    · rintro ⟨w, hw, hvw⟩
      have hwS : w ∉ S := Finset.disjoint_left.mp hdisj hw
      by_cases hv : v ∈ S
      · simp [hwS, hv] at hvw
      · simp only [hwS, hv, ↓reduceDIte, Sum.inl.injEq, Subtype.mk.injEq] at hvw
        exact hvw ▸ hw
    · intro hv; exact ⟨v, hv, rfl⟩

private lemma contractVertex_image_disjoint {S R₁ R₂ : Finset V}
    (h₂ : R₂ = S ∨ Disjoint R₂ S) (h12 : Disjoint R₁ R₂) :
    Disjoint (R₁.image (contractVertex S)) (R₂.image (contractVertex S)) := by
  rw [Finset.disjoint_left]
  intro x hx1 hx2
  rcases mem_image.mp hx1 with ⟨v, hv1, rfl⟩
  have hv2 : v ∈ R₂ := (contractVertex_mem_image_iff h₂ v).mp hx2
  exact Finset.disjoint_left.mp h12 hv1 hv2

private lemma contractVertex_image_eq_singleton {S : Finset V} (hS : S.Nonempty) :
    S.image (contractVertex S) = {Sum.inr ()} := by
  ext x
  simp only [mem_image, mem_singleton, contractVertex]
  constructor
  · rintro ⟨v, hv, rfl⟩; simp [hv]
  · rintro rfl
    rcases hS with ⟨v, hv⟩
    exact ⟨v, hv, by simp [hv]⟩

private lemma contractVertex_image_card_of_disjoint {S R : Finset V} (hdisj : Disjoint R S) :
    (R.image (contractVertex S)).card = R.card := by
  refine card_image_of_injOn fun a ha b hb hab => ?_
  have haS : a ∉ S := Finset.disjoint_left.mp hdisj ha
  have hbS : b ∉ S := Finset.disjoint_left.mp hdisj hb
  simp only [contractVertex, haS, hbS, ↓reduceDIte, Sum.inl.injEq, Subtype.mk.injEq] at hab
  exact hab

private lemma isContractedSpanningTree_of_treeOn [Fintype V]
    {E T : Finset (Sym2 V)} {S : Finset V}
    (hE : ∀ e' ∈ E, ¬ e'.IsDiag) (hS : S.Nonempty)
    (hT : IsSpanningTree E T) (hTS : IsTreeOn E S T) :
    IsContractedSpanningTree E S (T \ edgesIn E S) := by
  have hsplit : (T ∩ edgesIn E S) ∪ (T \ edgesIn E S) = T := by
    ext e; simp only [mem_union, mem_inter, mem_sdiff]; tauto
  have h1 : T ∩ edgesIn E S ⊆ edgesIn E S := inter_subset_right
  have h2 : T \ edgesIn E S ⊆ E \ edgesIn E S := sdiff_subset_sdiff hT.1 subset_rfl
  rw [← hsplit] at hT hTS
  exact ((isSpanningTree_and_isTreeOn_iff hE hS h1 h2).mp ⟨hT, hTS⟩).2

private lemma contractedMeasure_isSpanningTreeDist [Fintype V]
    {E : Finset (Sym2 V)} {S : Finset V} {ν : Finset (Sym2 V) → ℝ}
    (hE : ∀ e' ∈ E, ¬ e'.IsDiag) (hS : S.Nonempty)
    (hTree : IsSpanningTreeDist E ν) (hS_tree : ∀ T, ν T ≠ 0 → IsTreeOn E S T) :
    IsSpanningTreeDist (contractedEdges E S) (contractedMeasure E S ν) := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro T'
    exact sum_nonneg fun T _ => by split_ifs; exact hTree.1.1 T; exact le_rfl
  · unfold contractedMeasure
    rw [sum_comm]
    calc
      ∑ T : Finset (Sym2 V), ∑ T' : Finset (Sym2 (Contracted V S)),
          (if (T \ edgesIn E S).image (contractEdge S) = T' then ν T else 0)
        = ∑ T : Finset (Sym2 V), ν T := by
            refine sum_congr rfl fun T _ => ?_
            rw [sum_ite_eq, ite_eq_left (mem_univ _)]
      _ = 1 := hTree.1.2
  · intro T' hT'
    have hex : ∃ T : Finset (Sym2 V),
        (T \ edgesIn E S).image (contractEdge S) = T' ∧ ν T ≠ 0 := by
      by_contra h
      push Not at h
      apply hT'
      refine sum_eq_zero fun T _ => ?_
      split_ifs with heq
      · exact h T heq
      · rfl
    rcases hex with ⟨T, rfl, hνT⟩
    have hc := isContractedSpanningTree_of_treeOn hE hS (hTree.2 T hνT) (hS_tree T hνT)
    exact ⟨image_subset_image hc.1, hc.2.2⟩

private lemma contractedMeasure_isSR [Fintype V]
    {E : Finset (Sym2 V)} {S : Finset V} {ν : Finset (Sym2 V) → ℝ}
    (hE : ∀ e' ∈ E, ¬ e'.IsDiag) (hS : S.Nonempty)
    (hTree : IsSpanningTreeDist E ν) (hSR : IsStronglyRayleigh ν)
    (hS_tree : ∀ T, ν T ≠ 0 → IsTreeOn E S T) :
    IsStronglyRayleigh (contractedMeasure E S ν) := by
  intro z hz
  have hproj_sr : IsStronglyRayleigh (projection ν (E \ edgesIn E S)) :=
    srClosedProjection (Sym2 V) ν (E \ edgesIn E S) hTree.1 hSR
  have hgen : genPoly (contractedMeasure E S ν) z =
      genPoly (projection ν (E \ edgesIn E S)) (fun e => z (contractEdge S e)) := by
    classical
    have hlhs : genPoly (contractedMeasure E S ν) z =
        ∑ T : Finset (Sym2 V), (ν T : ℂ) *
          ∏ e' ∈ (T \ edgesIn E S).image (contractEdge S), z e' := by
      unfold genPoly contractedMeasure
      simp_rw [Complex.ofReal_sum, sum_mul]
      rw [sum_comm]
      refine sum_congr rfl fun T _ => ?_
      calc
        ∑ T' : Finset (Sym2 (Contracted V S)),
            ((if (T \ edgesIn E S).image (contractEdge S) = T' then ν T else 0 : ℝ) : ℂ) *
              ∏ e' ∈ T', z e'
          = ∑ T' : Finset (Sym2 (Contracted V S)),
              if (T \ edgesIn E S).image (contractEdge S) = T' then
                (ν T : ℂ) * ∏ e' ∈ T', z e' else 0 := by
              refine sum_congr rfl fun T' _ => by split_ifs <;> simp
        _ = (ν T : ℂ) * ∏ e' ∈ (T \ edgesIn E S).image (contractEdge S), z e' := by
              rw [sum_ite_eq, ite_eq_left (mem_univ _)]
    have hrhs : genPoly (projection ν (E \ edgesIn E S)) (fun e => z (contractEdge S e)) =
        ∑ T : Finset (Sym2 V), (ν T : ℂ) *
          ∏ e ∈ T ∩ (E \ edgesIn E S), z (contractEdge S e) := by
      unfold genPoly projection
      calc
        ∑ A : Finset (Sym2 V),
            ((if A ⊆ E \ edgesIn E S then ∑ T, if T ∩ (E \ edgesIn E S) = A then ν T else 0 else 0 : ℝ) : ℂ) *
              ∏ e ∈ A, z (contractEdge S e)
          = ∑ A : Finset (Sym2 V), ∑ T : Finset (Sym2 V),
              if T ∩ (E \ edgesIn E S) = A then (ν T : ℂ) * ∏ e ∈ A, z (contractEdge S e) else 0 := by
              refine sum_congr rfl fun A _ => ?_
              by_cases hA : A ⊆ E \ edgesIn E S
              · simp only [hA, ↓reduceIte, Complex.ofReal_sum, sum_mul]
                refine sum_congr rfl fun T _ => by split_ifs <;> simp
              · simp only [hA, ↓reduceIte, Complex.ofReal_zero, zero_mul]
                symm
                refine sum_eq_zero fun T _ => ?_
                rw [ite_eq_right]
                intro hEq; exact absurd (hEq ▸ inter_subset_right) hA
        _ = ∑ T : Finset (Sym2 V), ∑ A : Finset (Sym2 V),
              if T ∩ (E \ edgesIn E S) = A then (ν T : ℂ) * ∏ e ∈ A, z (contractEdge S e) else 0 :=
              sum_comm
        _ = ∑ T : Finset (Sym2 V), (ν T : ℂ) *
              ∏ e ∈ T ∩ (E \ edgesIn E S), z (contractEdge S e) := by
              refine sum_congr rfl fun T _ => by rw [sum_ite_eq, ite_eq_left (mem_univ _)]
    rw [hlhs, hrhs]
    refine sum_congr rfl fun T _ => ?_
    by_cases hνT : ν T = 0
    · simp [hνT]
    · have hT := hTree.2 T hνT
      have hc := isContractedSpanningTree_of_treeOn hE hS hT (hS_tree T hνT)
      have hset : T \ edgesIn E S = T ∩ (E \ edgesIn E S) := by
        ext e; simp only [mem_sdiff, mem_inter]
        exact ⟨fun ⟨h1, h2⟩ => ⟨h1, hT.1 h1, h2⟩, fun ⟨h1, _, h2⟩ => ⟨h1, h2⟩⟩
      rw [Finset.prod_image (f := z) (g := contractEdge S) (fun a ha b hb hab => hc.2.1 ha hb hab), hset]
  rw [hgen]
  exact hproj_sr (fun e => z (contractEdge S e)) (fun e => hz (contractEdge S e))

private lemma expect_contractedMeasure [Fintype V] {E : Finset (Sym2 V)} {S : Finset V}
    {ν : Finset (Sym2 V) → ℝ} (f : Finset (Sym2 (Contracted V S)) → ℝ) :
    expect (contractedMeasure E S ν) f =
      expect ν (fun T => f ((T \ edgesIn E S).image (contractEdge S))) := by
  unfold expect contractedMeasure
  simp_rw [sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun T _ => ?_
  calc
    ∑ T' : Finset (Sym2 (Contracted V S)),
        (if (T \ edgesIn E S).image (contractEdge S) = T' then ν T else 0) * f T'
      = ∑ T' : Finset (Sym2 (Contracted V S)),
          if (T \ edgesIn E S).image (contractEdge S) = T' then ν T * f T' else 0 := by
          refine sum_congr rfl fun T' _ => by split_ifs <;> ring
    _ = ν T * f ((T \ edgesIn E S).image (contractEdge S)) := by
          rw [sum_ite_eq, ite_eq_left (mem_univ _)]

private lemma prob_contractedMeasure [Fintype V] {E : Finset (Sym2 V)} {S : Finset V}
    {ν : Finset (Sym2 V) → ℝ} (P : Finset (Sym2 (Contracted V S)) → Prop) :
    prob (contractedMeasure E S ν) P =
      prob ν (fun T => P ((T \ edgesIn E S).image (contractEdge S))) := by
  have h1 : prob (contractedMeasure E S ν) P =
      expect (contractedMeasure E S ν) (fun T' => by classical exact if P T' then 1 else 0) := by
    unfold prob expect
    refine sum_congr rfl fun T' _ => by by_cases h : P T' <;> simp [h]
  have h2 : prob ν (fun T => P ((T \ edgesIn E S).image (contractEdge S))) =
      expect ν (fun T => by classical exact if P ((T \ edgesIn E S).image (contractEdge S)) then 1 else 0) := by
    unfold prob expect
    refine sum_congr rfl fun T _ => by by_cases h : P ((T \ edgesIn E S).image (contractEdge S)) <;> simp [h]
  rw [h1, h2, expect_contractedMeasure]

private lemma expect_cond_contractedMeasure [Fintype V] {E : Finset (Sym2 V)} {S : Finset V}
    {ν : Finset (Sym2 V) → ℝ}
    (P : Finset (Sym2 (Contracted V S)) → Prop)
    (f : Finset (Sym2 (Contracted V S)) → ℝ) :
    expect (cond (contractedMeasure E S ν) P) f =
      expect (cond ν (fun T => P ((T \ edgesIn E S).image (contractEdge S))))
        (fun T => f ((T \ edgesIn E S).image (contractEdge S))) := by
  have hrew : ∀ {ι : Type} [Fintype ι] (μ : Finset ι → ℝ) (Q : Finset ι → Prop)
      (g : Finset ι → ℝ),
      expect (cond μ Q) g = expect μ (fun T => by classical exact if Q T then g T else 0) / prob μ Q := by
    intro ι _ μ Q g
    unfold expect cond
    rw [Finset.sum_div]
    refine sum_congr rfl fun T _ => by by_cases h : Q T <;> simp [h, div_mul_eq_mul_div]
  rw [hrew, hrew, prob_contractedMeasure, expect_contractedMeasure]

/-! ### Exact cardinality preservation under single-cut contraction -/

private lemma card_inter_contract_eq [Fintype V]
    {E T : Finset (Sym2 V)} {S : Finset V}
    {A : Finset (Sym2 V)} {A' : Finset (Sym2 (Contracted V S))}
    (hE : ∀ e' ∈ E, ¬ e'.IsDiag) (hS : S.Nonempty)
    (hT : IsSpanningTree E T) (hTS : IsTreeOn E S T)
    (hA_disj : Disjoint A (edgesIn E S))
    (hA_iff : ∀ e ∈ T \ edgesIn E S, e ∈ A ↔ contractEdge S e ∈ A') :
    (A' ∩ (T \ edgesIn E S).image (contractEdge S)).card = (A ∩ T).card := by
  have hc := isContractedSpanningTree_of_treeOn hE hS hT hTS
  have hAT : A ∩ T = A ∩ (T \ edgesIn E S) := by
    ext e; simp only [mem_inter, mem_sdiff]
    exact ⟨fun ⟨h1, h2⟩ => ⟨h1, h2, Finset.disjoint_left.mp hA_disj h1⟩, fun ⟨h1, h2, _⟩ => ⟨h1, h2⟩⟩
  rw [hAT]
  symm
  refine Finset.card_bij (fun e _ => contractEdge S e) ?_ ?_ ?_
  · intro e he
    rcases mem_inter.mp he with ⟨heA, heT⟩
    exact mem_inter.mpr ⟨(hA_iff e heT).mp heA, mem_image_of_mem _ heT⟩
  · intro e₁ he₁ e₂ he₂ heq
    exact hc.2.1 (mem_inter.mp he₁).2 (mem_inter.mp he₂).2 heq
  · intro e' he'
    rcases mem_inter.mp he' with ⟨he'A, he'img⟩
    rcases mem_image.mp he'img with ⟨e, heT, rfl⟩
    exact ⟨e, mem_inter.mpr ⟨(hA_iff e heT).mpr he'A, heT⟩, rfl⟩

private lemma card_edgesIn_contract_eq [Fintype V]
    {E T : Finset (Sym2 V)} {S R : Finset V}
    (hE : ∀ e' ∈ E, ¬ e'.IsDiag) (hS : S.Nonempty)
    (hT : IsSpanningTree E T) (hTS : IsTreeOn E S T)
    (hdisj : Disjoint R S) :
    (edgesIn (contractedEdges E S) (R.image (contractVertex S)) ∩
        (T \ edgesIn E S).image (contractEdge S)).card =
      (edgesIn E R ∩ T).card := by
  refine card_inter_contract_eq hE hS hT hTS ?_ ?_
  · rw [Finset.disjoint_left]; intro e heR heS
    induction e using Sym2.ind with
    | _ a b =>
      rw [mem_edgesIn] at heR heS
      exact Finset.disjoint_left.mp hdisj heR.2.1 heS.2.1
  · intro e heT
    have heE : e ∈ E \ edgesIn E S := sdiff_subset_sdiff hT.1 subset_rfl heT
    induction e using Sym2.ind with
    | _ a b =>
      change s(a, b) ∈ edgesIn E R ↔
        s(contractVertex S a, contractVertex S b) ∈
          edgesIn (contractedEdges E S) (R.image (contractVertex S))
      rw [mem_edgesIn, mem_edgesIn]
      have h1 : s(a, b) ∈ E := (mem_sdiff.mp heE).1
      have h2 : s(contractVertex S a, contractVertex S b) ∈ contractedEdges E S :=
        mem_image_of_mem (contractEdge S) heE
      simp only [h1, h2, true_and, contractVertex_mem_image_iff (Or.inr hdisj)]

private lemma isTreeOn_contract_of_disjoint [Fintype V]
    {E T : Finset (Sym2 V)} {S R : Finset V}
    (hE : ∀ e' ∈ E, ¬ e'.IsDiag) (hS : S.Nonempty)
    (hT : IsSpanningTree E T) (hTS : IsTreeOn E S T) (hdisj : Disjoint R S)
    (hTR : IsTreeOn E R T) :
    IsTreeOn (contractedEdges E S) (R.image (contractVertex S))
      ((T \ edgesIn E S).image (contractEdge S)) := by
  unfold IsTreeOn at hTR ⊢
  rw [card_edgesIn_contract_eq hE hS hT hTS hdisj,
    contractVertex_image_card_of_disjoint hdisj, hTR]

private lemma card_edgesBetween_contract_eq [Fintype V]
    {E T : Finset (Sym2 V)} {S R₁ R₂ : Finset V}
    (hE : ∀ e' ∈ E, ¬ e'.IsDiag) (hS : S.Nonempty)
    (hT : IsSpanningTree E T) (hTS : IsTreeOn E S T)
    (h₁ : R₁ = S ∨ Disjoint R₁ S) (h₂ : R₂ = S ∨ Disjoint R₂ S) (h12 : Disjoint R₁ R₂) :
    (edgesBetween (contractedEdges E S) (R₁.image (contractVertex S)) (R₂.image (contractVertex S)) ∩
        (T \ edgesIn E S).image (contractEdge S)).card =
      (edgesBetween E R₁ R₂ ∩ T).card := by
  refine card_inter_contract_eq hE hS hT hTS ?_ ?_
  · rw [Finset.disjoint_left]; intro e he12 heS
    induction e using Sym2.ind with
    | _ a b =>
      rw [mem_edgesBetween] at he12; rw [mem_edgesIn] at heS
      rcases he12.2 with ⟨ha, hb⟩ | ⟨hb, ha⟩
      · rcases h₁ with rfl | hd1
        · rcases h₂ with rfl | hd2
          · exact Finset.disjoint_left.mp h12 ha ha
          · exact Finset.disjoint_left.mp hd2 hb heS.2.2
        · exact Finset.disjoint_left.mp hd1 ha heS.2.1
      · rcases h₁ with rfl | hd1
        · rcases h₂ with rfl | hd2
          · exact Finset.disjoint_left.mp h12 hb hb
          · exact Finset.disjoint_left.mp hd2 ha heS.2.1
        · exact Finset.disjoint_left.mp hd1 hb heS.2.2
  · intro e heT
    have heE : e ∈ E \ edgesIn E S := sdiff_subset_sdiff hT.1 subset_rfl heT
    induction e using Sym2.ind with
    | _ a b =>
      change s(a, b) ∈ edgesBetween E R₁ R₂ ↔
        s(contractVertex S a, contractVertex S b) ∈
          edgesBetween (contractedEdges E S) (R₁.image (contractVertex S)) (R₂.image (contractVertex S))
      rw [mem_edgesBetween, mem_edgesBetween]
      have h1 : s(a, b) ∈ E := (mem_sdiff.mp heE).1
      have h2 : s(contractVertex S a, contractVertex S b) ∈ contractedEdges E S :=
        mem_image_of_mem (contractEdge S) heE
      simp only [h1, h2, true_and, contractVertex_mem_image_iff h₁, contractVertex_mem_image_iff h₂]

private lemma card_cut_sdiff_edgesBetween_contract_eq [Fintype V]
    {E T : Finset (Sym2 V)} {S R₁ R₂ : Finset V}
    (hE : ∀ e' ∈ E, ¬ e'.IsDiag) (hS : S.Nonempty)
    (hT : IsSpanningTree E T) (hTS : IsTreeOn E S T)
    (h₁ : R₁ = S ∨ Disjoint R₁ S) (h₂ : R₂ = S ∨ Disjoint R₂ S) :
    ((cut (contractedEdges E S) (R₁.image (contractVertex S)) \
        edgesBetween (contractedEdges E S) (R₁.image (contractVertex S)) (R₂.image (contractVertex S))) ∩
        (T \ edgesIn E S).image (contractEdge S)).card =
      ((cut E R₁ \ edgesBetween E R₁ R₂) ∩ T).card := by
  refine card_inter_contract_eq hE hS hT hTS ?_ ?_
  · rw [Finset.disjoint_left]; intro e he heS
    have hecut := (mem_sdiff.mp he).1
    induction e using Sym2.ind with
    | _ a b =>
      rw [mem_cut] at hecut; rw [mem_edgesIn] at heS
      rcases h₁ with rfl | hd1
      · rcases hecut.2 with ⟨_, hb⟩ | ⟨_, ha⟩
        · exact hb heS.2.2
        · exact ha heS.2.1
      · rcases hecut.2 with ⟨ha, _⟩ | ⟨hb, _⟩
        · exact Finset.disjoint_left.mp hd1 ha heS.2.1
        · exact Finset.disjoint_left.mp hd1 hb heS.2.2
  · intro e heT
    have heE : e ∈ E \ edgesIn E S := sdiff_subset_sdiff hT.1 subset_rfl heT
    induction e using Sym2.ind with
    | _ a b =>
      change s(a, b) ∈ cut E R₁ \ edgesBetween E R₁ R₂ ↔
        s(contractVertex S a, contractVertex S b) ∈
          cut (contractedEdges E S) (R₁.image (contractVertex S)) \
            edgesBetween (contractedEdges E S) (R₁.image (contractVertex S)) (R₂.image (contractVertex S))
      rw [mem_sdiff, mem_sdiff, mem_cut, mem_cut, mem_edgesBetween, mem_edgesBetween]
      have h1 : s(a, b) ∈ E := (mem_sdiff.mp heE).1
      have h2 : s(contractVertex S a, contractVertex S b) ∈ contractedEdges E S :=
        mem_image_of_mem (contractEdge S) heE
      simp only [h1, h2, true_and, contractVertex_mem_image_iff h₁, contractVertex_mem_image_iff h₂]

/-- Existentially packaged single-cut contraction step. Hiding `Contracted V S` behind an opaque
vertex type `V'` keeps repeated contractions fast and avoids nested `DecidableEq`/`Fintype`
instance blowup. -/
private lemma contractOne_exists [Fintype V]
    {E : Finset (Sym2 V)} {ν : Finset (Sym2 V) → ℝ} {S R₁ R₂ : Finset V}
    (hE : ∀ e' ∈ E, ¬ e'.IsDiag)
    (hTree : IsSpanningTreeDist E ν) (hSR : IsStronglyRayleigh ν)
    (hS : S.Nonempty) (hR₁ : R₁.Nonempty) (hR₂ : R₂.Nonempty)
    (hSR₁ : Disjoint S R₁) (hSR₂ : Disjoint S R₂) (hR₁₂ : Disjoint R₁ R₂)
    (hTree_S : ∀ T, ν T ≠ 0 → IsTreeOn E S T) :
    ∃ (V' : Type) (_ : Fintype V') (_ : DecidableEq V')
      (E' : Finset (Sym2 V')) (ν' : Finset (Sym2 V') → ℝ)
      (S' R₁' R₂' : Finset V') (s' : V') (step : Finset (Sym2 V) → Finset (Sym2 V')),
      (∀ e' ∈ E', ¬ e'.IsDiag) ∧
      IsSpanningTreeDist E' ν' ∧
      IsStronglyRayleigh ν' ∧
      S' = {s'} ∧
      R₁'.Nonempty ∧ R₂'.Nonempty ∧
      Disjoint S' R₁' ∧ Disjoint S' R₂' ∧ Disjoint R₁' R₂' ∧
      (∀ v, R₁ = {v} → ∃ v', R₁' = {v'}) ∧
      (∀ v, R₂ = {v} → ∃ v', R₂' = {v'}) ∧
      (∀ f, expect ν' f = expect ν (fun T => f (step T))) ∧
      (∀ P f, expect (cond ν' P) f = expect (cond ν (fun T => P (step T))) (fun T => f (step T))) ∧
      ((∀ T, ν T ≠ 0 → IsTreeOn E R₁ T) → ∀ T', ν' T' ≠ 0 → IsTreeOn E' R₁' T') ∧
      ((∀ T, ν T ≠ 0 → IsTreeOn E R₂ T) → ∀ T', ν' T' ≠ 0 → IsTreeOn E' R₂' T') ∧
      (∀ T, ν T ≠ 0 →
        (edgesBetween E' S' R₁' ∩ step T).card = (edgesBetween E S R₁ ∩ T).card ∧
        (edgesBetween E' R₁' S' ∩ step T).card = (edgesBetween E R₁ S ∩ T).card ∧
        (edgesBetween E' S' R₂' ∩ step T).card = (edgesBetween E S R₂ ∩ T).card ∧
        (edgesBetween E' R₂' S' ∩ step T).card = (edgesBetween E R₂ S ∩ T).card ∧
        (edgesBetween E' R₁' R₂' ∩ step T).card = (edgesBetween E R₁ R₂ ∩ T).card ∧
        (edgesBetween E' R₂' R₁' ∩ step T).card = (edgesBetween E R₂ R₁ ∩ T).card ∧
        ((cut E' S' \ edgesBetween E' S' R₁') ∩ step T).card = ((cut E S \ edgesBetween E S R₁) ∩ T).card ∧
        ((cut E' S' \ edgesBetween E' S' R₂') ∩ step T).card = ((cut E S \ edgesBetween E S R₂) ∩ T).card ∧
        ((cut E' R₁' \ edgesBetween E' R₁' S') ∩ step T).card = ((cut E R₁ \ edgesBetween E R₁ S) ∩ T).card ∧
        ((cut E' R₁' \ edgesBetween E' R₁' R₂') ∩ step T).card = ((cut E R₁ \ edgesBetween E R₁ R₂) ∩ T).card ∧
        ((cut E' R₂' \ edgesBetween E' R₂' S') ∩ step T).card = ((cut E R₂ \ edgesBetween E R₂ S) ∩ T).card ∧
        ((cut E' R₂' \ edgesBetween E' R₂' R₁') ∩ step T).card = ((cut E R₂ \ edgesBetween E R₂ R₁) ∩ T).card) := by
  refine ⟨Contracted V S, inferInstance, inferInstance,
    contractedEdges E S, contractedMeasure E S ν,
    S.image (contractVertex S), R₁.image (contractVertex S), R₂.image (contractVertex S),
    Sum.inr (), fun T => (T \ edgesIn E S).image (contractEdge S),
    contractedEdges_loopless hE,
    contractedMeasure_isSpanningTreeDist hE hS hTree hTree_S,
    contractedMeasure_isSR hE hS hTree hSR hTree_S,
    contractVertex_image_eq_singleton hS,
    hR₁.image _, hR₂.image _,
    contractVertex_image_disjoint (Or.inr hSR₁.symm) hSR₁,
    contractVertex_image_disjoint (Or.inr hSR₂.symm) hSR₂,
    contractVertex_image_disjoint (Or.inr hSR₂.symm) hR₁₂,
    fun v hv => ⟨contractVertex S v, by simp [hv]⟩,
    fun v hv => ⟨contractVertex S v, by simp [hv]⟩,
    expect_contractedMeasure,
    expect_cond_contractedMeasure,
    ?_, ?_, ?_⟩
  · intro hTree_R₁ T' hT'
    have hex : ∃ T, (T \ edgesIn E S).image (contractEdge S) = T' ∧ ν T ≠ 0 := by
      by_contra h; push Not at h; apply hT'
      exact sum_eq_zero fun T _ => by split_ifs with heq; exact h T heq; rfl
    rcases hex with ⟨T, rfl, hνT⟩
    exact isTreeOn_contract_of_disjoint hE hS (hTree.2 T hνT) (hTree_S T hνT) hSR₁.symm (hTree_R₁ T hνT)
  · intro hTree_R₂ T' hT'
    have hex : ∃ T, (T \ edgesIn E S).image (contractEdge S) = T' ∧ ν T ≠ 0 := by
      by_contra h; push Not at h; apply hT'
      exact sum_eq_zero fun T _ => by split_ifs with heq; exact h T heq; rfl
    rcases hex with ⟨T, rfl, hνT⟩
    exact isTreeOn_contract_of_disjoint hE hS (hTree.2 T hνT) (hTree_S T hνT) hSR₂.symm (hTree_R₂ T hνT)
  · intro T hνT
    have hT := hTree.2 T hνT
    have hTS := hTree_S T hνT
    exact ⟨
      card_edgesBetween_contract_eq hE hS hT hTS (Or.inl rfl) (Or.inr hSR₁.symm) hSR₁,
      card_edgesBetween_contract_eq hE hS hT hTS (Or.inr hSR₁.symm) (Or.inl rfl) hSR₁.symm,
      card_edgesBetween_contract_eq hE hS hT hTS (Or.inl rfl) (Or.inr hSR₂.symm) hSR₂,
      card_edgesBetween_contract_eq hE hS hT hTS (Or.inr hSR₂.symm) (Or.inl rfl) hSR₂.symm,
      card_edgesBetween_contract_eq hE hS hT hTS (Or.inr hSR₁.symm) (Or.inr hSR₂.symm) hR₁₂,
      card_edgesBetween_contract_eq hE hS hT hTS (Or.inr hSR₂.symm) (Or.inr hSR₁.symm) hR₁₂.symm,
      card_cut_sdiff_edgesBetween_contract_eq hE hS hT hTS (Or.inl rfl) (Or.inr hSR₁.symm),
      card_cut_sdiff_edgesBetween_contract_eq hE hS hT hTS (Or.inl rfl) (Or.inr hSR₂.symm),
      card_cut_sdiff_edgesBetween_contract_eq hE hS hT hTS (Or.inr hSR₁.symm) (Or.inl rfl),
      card_cut_sdiff_edgesBetween_contract_eq hE hS hT hTS (Or.inr hSR₁.symm) (Or.inr hSR₂.symm),
      card_cut_sdiff_edgesBetween_contract_eq hE hS hT hTS (Or.inr hSR₂.symm) (Or.inl rfl),
      card_cut_sdiff_edgesBetween_contract_eq hE hS hT hTS (Or.inr hSR₂.symm) (Or.inr hSR₁.symm)⟩

end SingleContraction

/-! ### Three-cut contraction and `lemma_2_27_bundles` -/

private lemma edgesBetween_singletons_eq {V : Type} [DecidableEq V]
    {E : Finset (Sym2 V)} {a b : V} (he : s(a, b) ∈ E) :
    edgesBetween E {a} {b} = {s(a, b)} := by
  ext e
  induction e using Sym2.ind with
  | _ x y =>
    rw [mem_edgesBetween]
    simp only [mem_singleton, Sym2.eq_iff]
    constructor
    · rintro ⟨_, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr ⟨rfl, rfl⟩
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact ⟨he, Or.inl ⟨rfl, rfl⟩⟩
      · exact ⟨by simpa [Sym2.eq_swap] using he, Or.inr ⟨rfl, rfl⟩⟩

private lemma edgesBetween_symm {V : Type} [DecidableEq V]
    (E : Finset (Sym2 V)) (A B : Finset V) :
    edgesBetween E A B = edgesBetween E B A := by
  ext e
  induction e using Sym2.ind with
  | _ x y => simp only [mem_edgesBetween]; tauto

/-- **Bundle version of Lemma 2.27** (`lem:crossingcorrelation` after contracting three disjoint
trees `u, v, w` and merging parallel edges, used in Lemma 5.23 `probabilistic-app.tex:189-192`).

Given a strongly Rayleigh spanning-tree distribution `ν` on a loopless graph `(V, E)` supported on
trees in which three pairwise disjoint nonempty sets `u, v, w` are each trees, if
`|E_ν[E(u, v)_T] - 1/2| < ε`, `|E_ν[E(v, w)_T] - 1/2| < ε`, and `ε < 1/1000`, then
`E_ν[W_T | E(u, v)_T = 0] + E_ν[U_T | E(v, w)_T = 0] ≤ E_ν[W_T + U_T] + 0.81`,
where `U = δ(u) \ E(u, v)` and `W = δ(w) \ E(v, w)`. -/
theorem lemma_2_27_bundles {V : Type} [Fintype V] [DecidableEq V]
    {E : Finset (Sym2 V)} {ν : Finset (Sym2 V) → ℝ} {u v w : Finset V} {ε : ℝ}
    (hE : ∀ e ∈ E, ¬ e.IsDiag)
    (hTree : IsSpanningTreeDist E ν) (hSR : IsStronglyRayleigh ν)
    (hu : u.Nonempty) (hv : v.Nonempty) (hw : w.Nonempty)
    (huv : Disjoint u v) (hvw : Disjoint v w) (huw : Disjoint u w)
    (hTree_u : ∀ T, ν T ≠ 0 → IsTreeOn E u T)
    (hTree_v : ∀ T, ν T ≠ 0 → IsTreeOn E v T)
    (hTree_w : ∀ T, ν T ≠ 0 → IsTreeOn E w T)
    (he_marg : |expect ν (fun T => ((edgesBetween E u v ∩ T).card : ℝ)) - 1 / 2| < ε)
    (hf_marg : |expect ν (fun T => ((edgesBetween E v w ∩ T).card : ℝ)) - 1 / 2| < ε)
    (hε : ε < 1 / 1000) :
    let eB := edgesBetween E u v
    let fB := edgesBetween E v w
    let U := cut E u \ eB
    let W := cut E w \ fB
    expect (cond ν fun T => (eB ∩ T).card = 0) (fun T => ((W ∩ T).card : ℝ)) +
      expect (cond ν fun T => (fB ∩ T).card = 0) (fun T => ((U ∩ T).card : ℝ)) ≤
      expect ν (fun T => ((W ∩ T).card : ℝ)) + expect ν (fun T => ((U ∩ T).card : ℝ)) +
        81 / 100 := by
  intro eB fB U W
  -- Step 1: contract `u`.
  obtain ⟨V₁, _, _, E₁, ν₁, u₁, v₁, w₁, a₁, step1,
    hE₁, hTree₁, hSR₁, hu₁_eq, hv₁_ne, hw₁_ne, huv₁, huw₁, hvw₁, _, _,
    hexp1, hcond1, hT1v, hT1w, hcards1⟩ :=
    contractOne_exists hE hTree hSR hu hv hw huv huw hvw hTree_u
  have hTree₁_v := hT1v hTree_v
  have hTree₁_w := hT1w hTree_w
  -- Step 2: contract `v₁`.
  obtain ⟨V₂, _, _, E₂, ν₂, v₂, u₂, w₂, b₂, step2,
    hE₂, hTree₂, hSR₂, hv₂_eq, hu₂_ne, hw₂_ne, hvu₂, hvw₂, huw₂, hu₂_sing, _,
    hexp2, hcond2, _, hT2w, hcards2⟩ :=
    contractOne_exists hE₁ hTree₁ hSR₁ hv₁_ne (by rw [hu₁_eq]; exact singleton_nonempty _) hw₁_ne
      huv₁.symm hvw₁ huw₁ hTree₁_v
  obtain ⟨a₂, hu₂_eq⟩ := hu₂_sing a₁ hu₁_eq
  have hTree₂_w := hT2w hTree₁_w
  -- Step 3: contract `w₂`.
  obtain ⟨V₃, _, _, E₃, ν₃, w₃, u₃, v₃, c₃, step3,
    hE₃, hTree₃, hSR₃, hw₃_eq, _, _, hwu₃, hwv₃, huv₃, hu₃_sing, hv₃_sing,
    hexp3, hcond3, _, _, hcards3⟩ :=
    contractOne_exists hE₂ hTree₂ hSR₂ hw₂_ne hu₂_ne (by rw [hv₂_eq]; exact singleton_nonempty _)
      huw₂.symm hvw₂.symm hvu₂.symm hTree₂_w
  obtain ⟨a₃, hu₃_eq⟩ := hu₃_sing a₂ hu₂_eq
  obtain ⟨b₃, hv₃_eq⟩ := hv₃_sing b₂ hv₂_eq
  have hab : a₃ ≠ b₃ := by rw [hu₃_eq, hv₃_eq, disjoint_singleton] at huv₃; exact huv₃
  have hbc : b₃ ≠ c₃ := by rw [hw₃_eq, hv₃_eq, disjoint_singleton] at hwv₃; exact hwv₃.symm
  have hac : a₃ ≠ c₃ := by rw [hw₃_eq, hu₃_eq, disjoint_singleton] at hwu₃; exact hwu₃.symm
  -- Composed map `T ↦ step3 (step2 (step1 T))`.
  let map3 : Finset (Sym2 V) → Finset (Sym2 V₃) := fun T => step3 (step2 (step1 T))
  have hexp_all : ∀ f : Finset (Sym2 V₃) → ℝ, expect ν₃ f = expect ν (fun T => f (map3 T)) := by
    intro f; rw [hexp3, hexp2, hexp1]
  have hcond_all : ∀ (P : Finset (Sym2 V₃) → Prop) (f : Finset (Sym2 V₃) → ℝ),
      expect (cond ν₃ P) f = expect (cond ν (fun T => P (map3 T))) (fun T => f (map3 T)) := by
    intro P f; rw [hcond3, hcond2, hcond1]
  -- Support propagation: `ν T ≠ 0 → ν₁ (step1 T) ≠ 0 → ν₂ (step2 (step1 T)) ≠ 0`.
  have hsupp1 : ∀ T, ν T ≠ 0 → ν₁ (step1 T) ≠ 0 := by
    intro T hνT hzero
    have hpos : 0 < expect ν (fun T' => if step1 T' = step1 T then 1 else 0) := by
      have hterm : 0 < ν T * (if step1 T = step1 T then (1 : ℝ) else 0) := by
        have hnn := hTree.1.1 T
        have hposT : 0 < ν T := lt_of_le_of_ne hnn (Ne.symm hνT)
        simp [hposT]
      have hle : ν T * (if step1 T = step1 T then (1 : ℝ) else 0) ≤
          ∑ T' : Finset (Sym2 V), ν T' * (if step1 T' = step1 T then (1 : ℝ) else 0) :=
        single_le_sum (f := fun T' => ν T' * (if step1 T' = step1 T then (1 : ℝ) else 0))
          (fun T' _ => by by_cases h : step1 T' = step1 T <;> simp [h, hTree.1.1 T']) (mem_univ T)
      exact lt_of_lt_of_le hterm hle
    have hEq : expect ν₁ (fun T₁ => if T₁ = step1 T then 1 else 0) =
        expect ν (fun T' => if step1 T' = step1 T then 1 else 0) := hexp1 _
    have hval : expect ν₁ (fun T₁ => if T₁ = step1 T then 1 else 0) = ν₁ (step1 T) := by
      unfold expect
      rw [sum_eq_single (step1 T)]
      · simp
      · intro T₁ _ hne; simp [hne]
      · intro h; exact absurd (mem_univ _) h
    linarith
  have hsupp2 : ∀ T₁, ν₁ T₁ ≠ 0 → ν₂ (step2 T₁) ≠ 0 := by
    intro T₁ hν₁ hzero
    have hpos : 0 < expect ν₁ (fun T₁' => if step2 T₁' = step2 T₁ then 1 else 0) := by
      have hterm : 0 < ν₁ T₁ * (if step2 T₁ = step2 T₁ then (1 : ℝ) else 0) := by
        have hnn := hTree₁.1.1 T₁
        have hposT : 0 < ν₁ T₁ := lt_of_le_of_ne hnn (Ne.symm hν₁)
        simp [hposT]
      have hle : ν₁ T₁ * (if step2 T₁ = step2 T₁ then (1 : ℝ) else 0) ≤
          ∑ T₁' : Finset (Sym2 V₁), ν₁ T₁' * (if step2 T₁' = step2 T₁ then (1 : ℝ) else 0) :=
        single_le_sum (f := fun T₁' => ν₁ T₁' * (if step2 T₁' = step2 T₁ then (1 : ℝ) else 0))
          (fun T₁' _ => by by_cases h : step2 T₁' = step2 T₁ <;> simp [h, hTree₁.1.1 T₁']) (mem_univ T₁)
      exact lt_of_lt_of_le hterm hle
    have hEq : expect ν₂ (fun T₂ => if T₂ = step2 T₁ then 1 else 0) =
        expect ν₁ (fun T₁' => if step2 T₁' = step2 T₁ then 1 else 0) := hexp2 _
    have hval : expect ν₂ (fun T₂ => if T₂ = step2 T₁ then 1 else 0) = ν₂ (step2 T₁) := by
      unfold expect
      rw [sum_eq_single (step2 T₁)]
      · simp
      · intro T₂ _ hne; simp [hne]
      · intro h; exact absurd (mem_univ _) h
    linarith
  -- Pointwise cardinality equalities on the support of `ν`.
  have hcard_eB : ∀ T, ν T ≠ 0 → (edgesBetween E₃ u₃ v₃ ∩ map3 T).card = (eB ∩ T).card := by
    intro T hνT
    have h1 := hcards1 T hνT
    have h2 := hcards2 (step1 T) (hsupp1 T hνT)
    have h3 := hcards3 (step2 (step1 T)) (hsupp2 (step1 T) (hsupp1 T hνT))
    exact h3.2.2.2.2.1.trans (h2.2.1.trans h1.1)
  have hcard_fB : ∀ T, ν T ≠ 0 → (edgesBetween E₃ v₃ w₃ ∩ map3 T).card = (fB ∩ T).card := by
    intro T hνT
    have h1 := hcards1 T hνT
    have h2 := hcards2 (step1 T) (hsupp1 T hνT)
    have h3 := hcards3 (step2 (step1 T)) (hsupp2 (step1 T) (hsupp1 T hνT))
    exact h3.2.2.2.1.trans (h2.2.2.1.trans h1.2.2.2.2.1)
  have hcard_U : ∀ T, ν T ≠ 0 →
      ((cut E₃ u₃ \ edgesBetween E₃ u₃ v₃) ∩ map3 T).card = (U ∩ T).card := by
    intro T hνT
    have h1 := hcards1 T hνT
    have h2 := hcards2 (step1 T) (hsupp1 T hνT)
    have h3 := hcards3 (step2 (step1 T)) (hsupp2 (step1 T) (hsupp1 T hνT))
    exact h3.2.2.2.2.2.2.2.2.2.1.trans (h2.2.2.2.2.2.2.2.2.1.trans h1.2.2.2.2.2.2.1)
  have hcard_W : ∀ T, ν T ≠ 0 →
      ((cut E₃ w₃ \ edgesBetween E₃ w₃ v₃) ∩ map3 T).card = (W ∩ T).card := by
    intro T hνT
    have h1 := hcards1 T hνT
    have h2 := hcards2 (step1 T) (hsupp1 T hνT)
    have h3 := hcards3 (step2 (step1 T)) (hsupp2 (step1 T) (hsupp1 T hνT))
    have hW_eq : cut E w \ edgesBetween E w v = W := by rw [edgesBetween_symm E w v]
    rw [← hW_eq]
    exact h3.2.2.2.2.2.2.2.1.trans (h2.2.2.2.2.2.2.2.2.2.2.1.trans h1.2.2.2.2.2.2.2.2.2.2.2)
  -- Show `s(a₃, b₃) ∈ E₃` and `s(b₃, c₃) ∈ E₃` from positive bundle expectations.
  have hε_pos : 0 < ε := by
    have := (abs_lt.mp he_marg).1; have := (abs_lt.mp he_marg).2; linarith
  have he3_mem : s(a₃, b₃) ∈ E₃ := by
    by_contra hnot
    have hempty : edgesBetween E₃ u₃ v₃ = ∅ := by
      rw [eq_empty_iff_forall_notMem]
      intro e he; induction e using Sym2.ind with
      | _ x y =>
        rw [mem_edgesBetween, hu₃_eq, hv₃_eq] at he
        simp only [mem_singleton] at he
        rcases he.2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hnot he.1
        · exact hnot (by simpa [Sym2.eq_swap] using he.1)
    have hzero : expect ν (fun T => ((eB ∩ T).card : ℝ)) = 0 := by
      unfold expect
      refine sum_eq_zero fun T _ => ?_
      dsimp only
      by_cases hνT : ν T = 0
      · simp [hνT]
      · rw [← hcard_eB T hνT, hempty]; simp
    rw [hzero] at he_marg; have := (abs_lt.mp he_marg).1; linarith
  have hf3_mem : s(b₃, c₃) ∈ E₃ := by
    by_contra hnot
    have hempty : edgesBetween E₃ v₃ w₃ = ∅ := by
      rw [eq_empty_iff_forall_notMem]
      intro e he; induction e using Sym2.ind with
      | _ x y =>
        rw [mem_edgesBetween, hv₃_eq, hw₃_eq] at he
        simp only [mem_singleton] at he
        rcases he.2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hnot he.1
        · exact hnot (by simpa [Sym2.eq_swap] using he.1)
    have hzero : expect ν (fun T => ((fB ∩ T).card : ℝ)) = 0 := by
      unfold expect
      refine sum_eq_zero fun T _ => ?_
      dsimp only
      by_cases hνT : ν T = 0
      · simp [hνT]
      · rw [← hcard_fB T hνT, hempty]; simp
    rw [hzero] at hf_marg; have := (abs_lt.mp hf_marg).1; linarith
  have heB3 : edgesBetween E₃ u₃ v₃ = {s(a₃, b₃)} := by
    rw [hu₃_eq, hv₃_eq]; exact edgesBetween_singletons_eq he3_mem
  have hfB3 : edgesBetween E₃ v₃ w₃ = {s(b₃, c₃)} := by
    rw [hv₃_eq, hw₃_eq]; exact edgesBetween_singletons_eq hf3_mem
  have hfB3_symm : edgesBetween E₃ w₃ v₃ = {s(b₃, c₃)} := by
    rw [edgesBetween_symm E₃ w₃ v₃, hfB3]
  have hmarg_e3 : marginal ν₃ s(a₃, b₃) = expect ν (fun T => ((eB ∩ T).card : ℝ)) := by
    have h1 : marginal ν₃ s(a₃, b₃) =
        expect ν₃ (fun T₃ => ((edgesBetween E₃ u₃ v₃ ∩ T₃).card : ℝ)) := by
      rw [heB3]; unfold marginal prob expect
      refine sum_congr rfl fun T₃ _ => ?_
      dsimp only
      by_cases h : s(a₃, b₃) ∈ T₃
      · simp [h]
      · simp [h, singleton_inter_of_notMem h]
    rw [h1, hexp_all]; unfold expect
    refine sum_congr rfl fun T _ => ?_
    dsimp only
    by_cases hνT : ν T = 0
    · simp [hνT]
    · rw [hcard_eB T hνT]
  have hmarg_f3 : marginal ν₃ s(b₃, c₃) = expect ν (fun T => ((fB ∩ T).card : ℝ)) := by
    have h1 : marginal ν₃ s(b₃, c₃) =
        expect ν₃ (fun T₃ => ((edgesBetween E₃ v₃ w₃ ∩ T₃).card : ℝ)) := by
      rw [hfB3]; unfold marginal prob expect
      refine sum_congr rfl fun T₃ _ => ?_
      dsimp only
      by_cases h : s(b₃, c₃) ∈ T₃
      · simp [h]
      · simp [h, singleton_inter_of_notMem h]
    rw [h1, hexp_all]; unfold expect
    refine sum_congr rfl fun T _ => ?_
    dsimp only
    by_cases hνT : ν T = 0
    · simp [hνT]
    · rw [hcard_fB T hνT]
  have h227 := lemma_2_27 srClosedProjection theorem_2_10 fact_2_11
    hE₃ hTree₃ hSR₃ hab hbc hac he3_mem hf3_mem
    (hmarg_e3.symm ▸ he_marg) (hmarg_f3.symm ▸ hf_marg) hε
  dsimp only at h227
  have hU3_eq : (cut E₃ {a₃}).erase s(a₃, b₃) = cut E₃ u₃ \ edgesBetween E₃ u₃ v₃ := by
    rw [heB3, hu₃_eq, sdiff_singleton_eq_erase]
  have hW3_eq : (cut E₃ {c₃}).erase s(b₃, c₃) = cut E₃ w₃ \ edgesBetween E₃ w₃ v₃ := by
    rw [hfB3_symm, hw₃_eq, sdiff_singleton_eq_erase]
  have hexp_U : expect ν₃ (fun T₃ => ((((cut E₃ {a₃}).erase s(a₃, b₃)) ∩ T₃).card : ℝ)) =
      expect ν (fun T => ((U ∩ T).card : ℝ)) := by
    rw [hU3_eq, hexp_all]; unfold expect
    refine sum_congr rfl fun T _ => ?_
    dsimp only
    by_cases hνT : ν T = 0
    · simp [hνT]
    · rw [hcard_U T hνT]
  have hexp_W : expect ν₃ (fun T₃ => ((((cut E₃ {c₃}).erase s(b₃, c₃)) ∩ T₃).card : ℝ)) =
      expect ν (fun T => ((W ∩ T).card : ℝ)) := by
    rw [hW3_eq, hexp_all]; unfold expect
    refine sum_congr rfl fun T _ => ?_
    dsimp only
    by_cases hνT : ν T = 0
    · simp [hνT]
    · rw [hcard_W T hνT]
  have hcond_W : expect (cond ν₃ fun T₃ => s(a₃, b₃) ∉ T₃)
      (fun T₃ => ((((cut E₃ {c₃}).erase s(b₃, c₃)) ∩ T₃).card : ℝ)) =
      expect (cond ν fun T => (eB ∩ T).card = 0) (fun T => ((W ∩ T).card : ℝ)) := by
    rw [hW3_eq, hcond_all]
    have hiff_all : ∀ T, ν T ≠ 0 → (s(a₃, b₃) ∉ map3 T ↔ (eB ∩ T).card = 0) := fun T hνT => by
      rw [← hcard_eB T hνT, heB3]
      by_cases h : s(a₃, b₃) ∈ map3 T
      · simp [h]
      · simp [h, singleton_inter_of_notMem h]
    have hprob_eq : prob ν (fun T => s(a₃, b₃) ∉ map3 T) = prob ν (fun T => (eB ∩ T).card = 0) := by
      unfold prob
      refine sum_congr rfl fun T _ => ?_
      dsimp only
      by_cases hνT : ν T = 0
      · simp [hνT]
      · simp [hiff_all T hνT]
    unfold expect cond
    refine sum_congr rfl fun T _ => ?_
    dsimp only
    by_cases hνT : ν T = 0
    · simp [hνT]
    · rw [hprob_eq, hcard_W T hνT]; simp [hiff_all T hνT]
  have hcond_U : expect (cond ν₃ fun T₃ => s(b₃, c₃) ∉ T₃)
      (fun T₃ => ((((cut E₃ {a₃}).erase s(a₃, b₃)) ∩ T₃).card : ℝ)) =
      expect (cond ν fun T => (fB ∩ T).card = 0) (fun T => ((U ∩ T).card : ℝ)) := by
    rw [hU3_eq, hcond_all]
    have hiff_all : ∀ T, ν T ≠ 0 → (s(b₃, c₃) ∉ map3 T ↔ (fB ∩ T).card = 0) := fun T hνT => by
      rw [← hcard_fB T hνT, hfB3]
      by_cases h : s(b₃, c₃) ∈ map3 T
      · simp [h]
      · simp [h, singleton_inter_of_notMem h]
    have hprob_eq : prob ν (fun T => s(b₃, c₃) ∉ map3 T) = prob ν (fun T => (fB ∩ T).card = 0) := by
      unfold prob
      refine sum_congr rfl fun T _ => ?_
      dsimp only
      by_cases hνT : ν T = 0
      · simp [hνT]
      · simp [hiff_all T hνT]
    unfold expect cond
    refine sum_congr rfl fun T _ => ?_
    dsimp only
    by_cases hνT : ν T = 0
    · simp [hνT]
    · rw [hprob_eq, hcard_U T hνT]; simp [hiff_all T hνT]
  linarith

end MetricTSP.TwoOneOne

end -- public section
