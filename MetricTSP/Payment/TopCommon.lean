module

public import MetricTSP.MaxFlow.Event
public import MetricTSP.Prelim.TreeConditioning

import MetricTSP.MaxFlow.Corollary59
import MetricTSP.Prelim.MaxEntropyTreeIndep
import MetricTSP.Cuts.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Shared probabilistic and graph helpers for Section 7.1

Helper lemmas shared by Claims 7.4–7.5 (`TopClaims.lean`) and Lemma 7.3 (`TopEdge.lean`):

* `exp_neg_le_one_sub_add_half_sq`: `e^{-x} ≤ 1 - x + x² / 2` for `x ≥ 0`.
* Graph/tree connectivity helpers: `edgesIn_subset_edgesIn`, `cut_sdiff_cut_subset_edgesIn`,
  `cut_inter_cut_subset_sdiff_edgesIn`, `edgesIn_subset_sdiff_edgesIn_of_disjoint`,
  `one_le_cut_sdiff_card_of_isSpanningTreeOn`, `one_le_cut_sdiff_card_of_isTreeOn`.
* Product-measure helpers: `condTree_eq_product`, `prob_product_left`, `expect_product_left`,
  `prob_product_and_of_dependsOn`, `dependsOn_randEventOfPred_card`, `dependsOn_card_inter`,
  `dependsOn_randEventOfPred_and`.
* Nested tree conditioning: `isTreeOn_iff_sdiff_of_isTreeOn`, `prob_isTreeOn_condTree_ge`.
-/

public section

namespace MetricTSP

open Finset

section Analytic

/-- For every `x ≥ 0`, `e^{-x} ≤ 1 - x + x² / 2` (used in Claim 7.5, `payment.tex:490`). -/
theorem exp_neg_le_one_sub_add_half_sq {x : ℝ} (hx : 0 ≤ x) :
    Real.exp (-x) ≤ 1 - x + x ^ 2 / 2 := by
  let f : ℝ → ℝ := fun t => 1 - t + t ^ 2 / 2 - Real.exp (-t)
  have hderiv : ∀ t : ℝ, HasDerivAt f (-1 + t + Real.exp (-t)) t := fun t => by
    have h1 : HasDerivAt (fun s : ℝ => (1 : ℝ) - s) (-1) t := by
      have h := (hasDerivAt_id t).const_sub (1 : ℝ)
      simpa using h
    have h2 : HasDerivAt (fun s : ℝ => s ^ 2 / 2) t t := by
      have hsq : HasDerivAt (fun s : ℝ => s * s) (1 * t + t * 1) t :=
        (hasDerivAt_id t).mul (hasDerivAt_id t)
      have hsq' : HasDerivAt (fun s : ℝ => s ^ 2) (2 * t) t := by
        convert hsq using 1
        · funext s; ring
        · ring
      convert hsq'.div_const (2 : ℝ) using 1
      ring
    have h3 : HasDerivAt (fun s : ℝ => Real.exp (-s)) (-Real.exp (-t)) t := by
      have := (hasDerivAt_neg t).exp
      simpa using this
    convert (h1.add h2).sub h3 using 1
    ring
  have hmono : Monotone f := by
    refine monotone_of_deriv_nonneg (fun t => (hderiv t).differentiableAt) fun t => ?_
    rw [(hderiv t).deriv]
    linarith [Real.add_one_le_exp (-t)]
  have h0 : f 0 ≤ f x := hmono hx
  simp only [f, neg_zero, Real.exp_zero] at h0
  linarith

end Analytic

section GraphHelpers

variable {V : Type*} [DecidableEq V]

/-- Monotonicity of `edgesIn E` in the vertex set. -/
theorem edgesIn_subset_edgesIn {E : Finset (Sym2 V)} {u u' : Finset V} (hsub : u ⊆ u') :
    edgesIn E u ⊆ edgesIn E u' := by
  intro e he
  induction e using Sym2.ind with
  | _ a b =>
    rcases mem_edgesIn.mp he with ⟨heE, ha, hb⟩
    exact mem_edgesIn.mpr ⟨heE, hsub ha, hsub hb⟩

/-- For `u ⊆ u'`, `cut E u \ cut E u' ⊆ edgesIn E u'`. -/
theorem cut_sdiff_cut_subset_edgesIn [Fintype V] {E : Finset (Sym2 V)} {u u' : Finset V}
    (hsub : u ⊆ u') : cut E u \ cut E u' ⊆ edgesIn E u' := by
  rw [cut_sdiff_cut_of_subset E hsub]
  intro e he
  induction e using Sym2.ind with
  | _ a b =>
    rcases mem_edgesBetween.mp he with ⟨heE, ⟨ha, hb⟩ | ⟨hb, ha⟩⟩
    · exact mem_edgesIn.mpr ⟨heE, hsub ha, (mem_sdiff.mp hb).1⟩
    · exact mem_edgesIn.mpr ⟨heE, (mem_sdiff.mp ha).1, hsub hb⟩

/-- For any `u, u'`, `cut E u ∩ cut E u' ⊆ E \ edgesIn E u'`. -/
theorem cut_inter_cut_subset_sdiff_edgesIn {E : Finset (Sym2 V)} {u u' : Finset V} :
    cut E u ∩ cut E u' ⊆ E \ edgesIn E u' := by
  intro e he
  have heu' : e ∈ cut E u' := (mem_inter.mp he).2
  refine mem_sdiff.mpr ⟨cut_subset E u' heu', fun heIn => ?_⟩
  induction e using Sym2.ind with
  | _ a b =>
    rcases mem_cut.mp heu' with ⟨_, ⟨_, hnb⟩ | ⟨_, hna⟩⟩
    · exact hnb (mem_edgesIn.mp heIn).2.2
    · exact hna (mem_edgesIn.mp heIn).2.1

/-- For disjoint vertex sets `u, v`, `edgesIn E v ⊆ E \ edgesIn E u`. -/
theorem edgesIn_subset_sdiff_edgesIn_of_disjoint {E : Finset (Sym2 V)} {u v : Finset V}
    (hdisj : Disjoint u v) : edgesIn E v ⊆ E \ edgesIn E u := by
  intro e he
  refine mem_sdiff.mpr ⟨edgesIn_subset E v he, fun heu => ?_⟩
  induction e using Sym2.ind with
  | _ a b =>
    exact Finset.disjoint_left.mp hdisj (mem_edgesIn.mp heu).2.1 (mem_edgesIn.mp he).2.1

/-- For a spanning tree `T₁` of `G[u']` (`IsSpanningTreeOn E u' T₁`), any nonempty proper subset
`u ⊂ u'` has at least one edge of `T₁` in `cut E u \ cut E u'`. -/
theorem one_le_cut_sdiff_card_of_isSpanningTreeOn [Fintype V] {E T₁ : Finset (Sym2 V)}
    {u u' : Finset V} (hu_ne : u.Nonempty) (huu' : u ⊂ u') (hOn : IsSpanningTreeOn E u' T₁) :
    1 ≤ ((cut E u \ cut E u') ∩ T₁).card := by
  obtain ⟨a, ha⟩ := hu_ne
  obtain ⟨b, hb⟩ := Finset.sdiff_nonempty.mpr huu'.not_subset
  rcases mem_sdiff.mp hb with ⟨hbu', hbu⟩
  obtain ⟨w⟩ := hOn.2.1 ⟨a, huu'.subset ha⟩ ⟨b, hbu'⟩
  suffices h : ∃ e, e ∈ (cut E u \ cut E u') ∩ T₁ from card_pos.mpr h
  have hwalk : ∀ {x y : {v : V // v ∈ u'}}
      (p : ((SimpleGraph.fromEdgeSet (T₁ : Set (Sym2 V))).induce (u' : Set V)).Walk x y),
      x.1 ∈ u → y.1 ∉ u → ∃ e, e ∈ (cut E u \ cut E u') ∩ T₁ := by
    intro x y p
    induction p with
    | nil => intro hx hnx; exact absurd hx hnx
    | @cons x z y hadj p' ih =>
      intro hx hny
      by_cases hz : z.1 ∈ u
      · exact ih hz hny
      · have heT₁ : s(x.1, z.1) ∈ T₁ := hadj.1
        refine ⟨s(x.1, z.1), mem_inter.mpr ⟨?_, heT₁⟩⟩
        rw [cut_sdiff_cut_of_subset E huu'.subset]
        exact mem_edgesBetween.mpr ⟨edgesIn_subset E u' (hOn.1 heT₁),
          Or.inl ⟨hx, mem_sdiff.mpr ⟨z.2, hz⟩⟩⟩
  exact hwalk w ha hbu

/-- For a spanning tree `T` in which `u'` is a tree (`IsTreeOn E u' T`), any nonempty proper
subset `u ⊂ u'` has at least one edge of `T` in `cut E u \ cut E u'`. -/
theorem one_le_cut_sdiff_card_of_isTreeOn [Fintype V] {E T : Finset (Sym2 V)} {u u' : Finset V}
    (hE : ∀ e ∈ E, ¬ e.IsDiag) (hu_ne : u.Nonempty) (huu' : u ⊂ u')
    (hsp : IsSpanningTree E T) (htree : IsTreeOn E u' T) :
    1 ≤ ((cut E u \ cut E u') ∩ T).card := by
  have hu'_ne : u'.Nonempty := hu_ne.mono huu'.subset
  have hT_split : T = (T ∩ edgesIn E u') ∪ (T ∩ (E \ edgesIn E u')) := by
    rw [← inter_union_distrib_left, union_sdiff_of_subset (edgesIn_subset E u'),
      inter_eq_left.mpr hsp.1]
  have hT_pair : IsSpanningTree E ((T ∩ edgesIn E u') ∪ (T ∩ (E \ edgesIn E u'))) ∧
      IsTreeOn E u' ((T ∩ edgesIn E u') ∪ (T ∩ (E \ edgesIn E u'))) := by
    rw [← hT_split]; exact ⟨hsp, htree⟩
  have hOn := ((isSpanningTree_and_isTreeOn_iff hE hu'_ne inter_subset_right
    inter_subset_right).mp hT_pair).1
  have h1 := one_le_cut_sdiff_card_of_isSpanningTreeOn hu_ne huu' hOn
  exact h1.trans (card_le_card (inter_subset_inter_left inter_subset_left))

/-- Under `IsTreeOn E u' T` with `u' ⊆ u''` and `u'` nonempty, `IsTreeOn E u'' T` is equivalent
to `((edgesIn E u'' \ edgesIn E u') ∩ T).card = u''.card - u'.card`, which depends only on
`E \ edgesIn E u'`. -/
theorem isTreeOn_iff_sdiff_of_isTreeOn {E T : Finset (Sym2 V)} {u' u'' : Finset V}
    (hu'_ne : u'.Nonempty) (hsub : u' ⊆ u'') (htree : IsTreeOn E u' T) :
    IsTreeOn E u'' T ↔
      ((edgesIn E u'' \ edgesIn E u') ∩ T).card = u''.card - u'.card := by
  have hInSub : edgesIn E u' ⊆ edgesIn E u'' := edgesIn_subset_edgesIn hsub
  have hsplit : edgesIn E u'' ∩ T =
      (edgesIn E u' ∩ T) ∪ ((edgesIn E u'' \ edgesIn E u') ∩ T) := by
    rw [← union_inter_distrib_right, union_sdiff_of_subset hInSub]
  have hdisj : Disjoint (edgesIn E u' ∩ T) ((edgesIn E u'' \ edgesIn E u') ∩ T) :=
    disjoint_sdiff.mono inter_subset_left inter_subset_left
  have hcard : (edgesIn E u'' ∩ T).card =
      (edgesIn E u' ∩ T).card + ((edgesIn E u'' \ edgesIn E u') ∩ T).card := by
    rw [hsplit, card_union_of_disjoint hdisj]
  have h1 : 1 ≤ u'.card := card_pos.mpr hu'_ne
  have hle : u'.card ≤ u''.card := card_le_card hsub
  simp only [IsTreeOn] at htree ⊢
  omega

end GraphHelpers

section ProbHelpers

variable {ι : Type*} [Fintype ι]

theorem prob_nonneg_of_isProbMeasure {μ : Finset ι → ℝ} (hprob : IsProbMeasure μ)
    (P : Finset ι → Prop) : 0 ≤ prob μ P := by
  classical
  exact sum_nonneg fun T _ => by split_ifs; exact hprob.1 T; exact le_rfl

theorem prob_le_one_of_isProbMeasure {μ : Finset ι → ℝ} (hprob : IsProbMeasure μ)
    (P : Finset ι → Prop) : prob μ P ≤ 1 := by
  classical
  calc prob μ P ≤ ∑ T, μ T := sum_le_sum fun T _ => by split_ifs; exact le_rfl; exact hprob.1 T
    _ = 1 := hprob.2

/-- Under `product ν₁ ν₂ E₁ E₂` (with disjoint `E₁, E₂`), an event depending only on `E₁` has the
same probability as under `ν₁`. -/
theorem prob_product_left [DecidableEq ι]
    {ν₁ ν₂ : Finset ι → ℝ} {E₁ E₂ : Finset ι} {P : Finset ι → Prop}
    (hdisj : Disjoint E₁ E₂) (hν₂_prob : IsProbMeasure ν₂)
    (hν₁_supp : IsSupportedOn ν₁ E₁) (hν₂_supp : IsSupportedOn ν₂ E₂)
    (hP_dep : DependsOn (randEventOfPred P) E₁) :
    prob (product ν₁ ν₂ E₁ E₂) P = prob ν₁ P := by
  have hswap : product ν₁ ν₂ E₁ E₂ = product ν₂ ν₁ E₂ E₁ := by
    ext S
    simp only [product, union_comm E₁ E₂, mul_comm]
  rw [hswap, ← randProb_ofPred, ← randProb_ofPred]
  exact randProb_product_right hdisj.symm hν₂_prob hν₂_supp hν₁_supp hP_dep

/-- Under `product ν₁ ν₂ E₁ E₂` (with disjoint `E₁, E₂`), the expectation of a function depending
only on `E₁` equals its expectation under `ν₁`. -/
theorem expect_product_left [DecidableEq ι]
    {ν₁ ν₂ : Finset ι → ℝ} {E₁ E₂ : Finset ι} {f : Finset ι → ℝ}
    (hdisj : Disjoint E₁ E₂) (hν₂_prob : IsProbMeasure ν₂)
    (hν₁_supp : IsSupportedOn ν₁ E₁) (hν₂_supp : IsSupportedOn ν₂ E₂)
    (hf_dep : DependsOn f E₁) :
    expect (product ν₁ ν₂ E₁ E₂) f = expect ν₁ f := by
  have hswap : product ν₁ ν₂ E₁ E₂ = product ν₂ ν₁ E₂ E₁ := by
    ext S
    simp only [product, union_comm E₁ E₂, mul_comm]
  rw [hswap]
  exact randProb_product_right hdisj.symm hν₂_prob hν₂_supp hν₁_supp hf_dep

/-- Under `product ν₁ ν₂ E₁ E₂`, a conjunction of an `E₁`-event `P₁` and an `E₂`-event `P₂`
factors as `prob ν₁ P₁ * prob ν₂ P₂`. -/
theorem prob_product_and_of_dependsOn [DecidableEq ι]
    {ν₁ ν₂ : Finset ι → ℝ} {E₁ E₂ : Finset ι} {P₁ P₂ : Finset ι → Prop}
    (hdisj : Disjoint E₁ E₂)
    (hν₁_supp : IsSupportedOn ν₁ E₁) (hν₂_supp : IsSupportedOn ν₂ E₂)
    (h1_dep : DependsOn (randEventOfPred P₁) E₁)
    (h2_dep : DependsOn (randEventOfPred P₂) E₂) :
    prob (product ν₁ ν₂ E₁ E₂) (fun S => P₁ S ∧ P₂ S) = prob ν₁ P₁ * prob ν₂ P₂ := by
  have hiff : ∀ S, (P₁ S ∧ P₂ S) ↔ (P₁ (S ∩ E₁) ∧ P₂ (S ∩ E₂)) := by
    intro S
    have h1 : randEventOfPred P₁ S = randEventOfPred P₁ (S ∩ E₁) :=
      h1_dep S (S ∩ E₁) (by rw [inter_assoc, inter_self])
    have h2 : randEventOfPred P₂ S = randEventOfPred P₂ (S ∩ E₂) :=
      h2_dep S (S ∩ E₂) (by rw [inter_assoc, inter_self])
    classical
    simp only [randEventOfPred] at h1 h2
    have hp1 : P₁ S ↔ P₁ (S ∩ E₁) := by
      by_cases a : P₁ S <;> by_cases b : P₁ (S ∩ E₁) <;> simp_all
    have hp2 : P₂ S ↔ P₂ (S ∩ E₂) := by
      by_cases a : P₂ S <;> by_cases b : P₂ (S ∩ E₂) <;> simp_all
    exact and_congr hp1 hp2
  have heq : prob (product ν₁ ν₂ E₁ E₂) (fun S => P₁ S ∧ P₂ S) =
      prob (product ν₁ ν₂ E₁ E₂) (fun S => P₁ (S ∩ E₁) ∧ P₂ (S ∩ E₂)) := by
    classical
    simp only [prob]
    refine sum_congr rfl fun S _ => by simp [hiff S]
  rw [heq]
  exact prob_product_and hdisj hν₁_supp hν₂_supp P₁ P₂

omit [Fintype ι] in
/-- `DependsOn` for any cardinality predicate on `F`. -/
theorem dependsOn_randEventOfPred_card [DecidableEq ι] (F : Finset ι) (P : ℕ → Prop) :
    DependsOn (randEventOfPred (fun T : Finset ι => P (F ∩ T).card)) F := by
  classical
  intro T₁ T₂ heq
  simp only [randEventOfPred, inter_comm F T₁, inter_comm F T₂, heq]

omit [Fintype ι] in
/-- `DependsOn` for `fun T => ((F ∩ T).card : ℝ)`. -/
theorem dependsOn_card_inter [DecidableEq ι] (F : Finset ι) :
    DependsOn (fun T : Finset ι => ((F ∩ T).card : ℝ)) F := by
  intro T₁ T₂ heq
  simp only [inter_comm F T₁, inter_comm F T₂, heq]

omit [Fintype ι] in
/-- `DependsOn` for conjunction of two predicates depending on `F`. -/
theorem dependsOn_randEventOfPred_and [DecidableEq ι] {F : Finset ι}
    {P Q : Finset ι → Prop}
    (hP : DependsOn (randEventOfPred P) F) (hQ : DependsOn (randEventOfPred Q) F) :
    DependsOn (randEventOfPred (fun T => P T ∧ Q T)) F := by
  classical
  intro T₁ T₂ heq
  have h1 := hP T₁ T₂ heq
  have h2 := hQ T₁ T₂ heq
  simp only [randEventOfPred] at h1 h2 ⊢
  by_cases hp1 : P T₁ <;> by_cases hp2 : P T₂ <;> by_cases hq1 : Q T₁ <;> by_cases hq2 : Q T₂ <;>
    simp_all

end ProbHelpers

section HierarchyTreeHelpers

variable {V : Type} [Fintype V] [DecidableEq V]
variable {x₀ : Sym2 V → ℝ} {u₀ v₀ : V} {ε_η : ℝ}

/-- Fact 2.8 (`fact_2_8_maxEntropy`) stated directly in terms of `condTree`, `condTreeInside`,
and `condTreeOutside`. -/
theorem condTree_eq_product (H : Hierarchy x₀ u₀ v₀ ε_η) {μ : Finset (Sym2 V) → ℝ}
    (hmax : IsMaxEntropyDist H.E x₀ μ) {S : Finset V} (hS : S ∈ H.cuts)
    (hpos : 0 < prob μ (IsTreeOn H.E S)) :
    condTree H μ S =
      product (condTreeInside H μ S) (condTreeOutside H μ S)
        (edgesIn H.E S) (H.E \ edgesIn H.E S) :=
  (fact_2_8_maxEntropy (fun _ he => H.mem_E_not_isDiag he) (H.nonempty S hS) hmax hpos).1

/-- For `u' ⊆ u''` in `H.cuts` and `ε_η < 2`, `P[u' is a tree | u'' is a tree] ≥ 1 - ε_η / 2`. -/
theorem prob_isTreeOn_condTree_ge (H : Hierarchy x₀ u₀ v₀ ε_η) {μ : Finset (Sym2 V) → ℝ}
    {u' u'' : Finset V}
    (hx₀ : IsHeldKarpFeasible x₀) (hmax : IsMaxEntropyDist H.E x₀ μ)
    (hu' : u' ∈ H.cuts) (hu'' : u'' ∈ H.cuts) (hsub : u' ⊆ u'') (hε : ε_η < 2) :
    1 - ε_η / 2 ≤ prob (condTree H μ u'') (IsTreeOn H.E u') := by
  classical
  have hpos : 0 < prob μ (IsTreeOn H.E u'') := prob_isTreeOn_pos hx₀ hmax hu'' hε
  have hprob_ν : IsProbMeasure (condTree H μ u'') := cond_isProbMeasure hmax.1.1 hpos
  have h223 := (lemma_2_23_hierarchy hx₀ hmax hu'' hε).2 (edgesIn H.E u') ∅
    (edgesIn_subset_edgesIn hsub) (disjoint_empty_left _)
  have hExp_μ : expect μ (fun T => ((edgesIn H.E u' ∩ T).card : ℝ)) =
      ∑ e ∈ edgesIn H.E u', x₀ e :=
    expect_card_inter_maxEntropy hmax (edgesIn_subset H.E u')
  have hExp_ge : (u'.card : ℝ) - 1 - ε_η / 2 ≤
      expect (condTree H μ u'') (fun T => ((edgesIn H.E u' ∩ T).card : ℝ)) := by
    have hhand : 2 * (∑ e ∈ edgesIn H.E u', x₀ e) + ∑ e ∈ cut H.E u', x₀ e =
        ∑ v ∈ u', ∑ e ∈ cut H.E {v}, x₀ e := by
      have hcard : ∀ e ∈ H.E,
          (if e ∈ edgesIn H.E u' then (2 : ℝ) else 0) + (if e ∈ cut H.E u' then (1 : ℝ) else 0) =
            ∑ v ∈ u', if e ∈ cut H.E {v} then (1 : ℝ) else 0 := by
        intro e he
        induction e using Sym2.ind with
        | _ a b =>
          have hab : a ≠ b := fun h => H.mem_E_not_isDiag he (by simp [h])
          have hcut_v : ∀ v : V, s(a, b) ∈ cut H.E {v} ↔ v = a ∨ v = b := fun v => by
            rw [mem_cut]; simp only [he, true_and, mem_singleton]
            constructor
            · rintro (⟨rfl, _⟩ | ⟨rfl, _⟩); exact Or.inl rfl; exact Or.inr rfl
            · rintro (rfl | rfl); exact Or.inl ⟨rfl, hab.symm⟩; exact Or.inr ⟨rfl, hab⟩
          have hsum_v : (∑ v ∈ u', if s(a, b) ∈ cut H.E {v} then (1 : ℝ) else 0) =
              (if a ∈ u' then (1 : ℝ) else 0) + (if b ∈ u' then (1 : ℝ) else 0) := by
            have h1 : (∑ v ∈ u', if s(a, b) ∈ cut H.E {v} then (1 : ℝ) else 0) =
                ∑ v ∈ u', ((if v = a then (1 : ℝ) else 0) + (if v = b then (1 : ℝ) else 0)) := by
              refine sum_congr rfl fun v _ => ?_
              by_cases hva : v = a
              · subst hva; simp [hcut_v, hab]
              · by_cases hvb : v = b
                · subst hvb; simp [hcut_v, hva]
                · simp [hcut_v, hva, hvb]
            rw [h1, sum_add_distrib]; simp [sum_ite_eq']
          rw [hsum_v]
          by_cases ha : a ∈ u' <;> by_cases hb : b ∈ u'
          · have h1 : s(a, b) ∈ edgesIn H.E u' := mem_edgesIn.mpr ⟨he, ha, hb⟩
            have h2 : s(a, b) ∉ cut H.E u' := by rw [mem_cut]; tauto
            simp [h1, h2, ha, hb]; norm_num
          · have h1 : s(a, b) ∉ edgesIn H.E u' := by rw [mem_edgesIn]; tauto
            have h2 : s(a, b) ∈ cut H.E u' := mem_cut.mpr ⟨he, Or.inl ⟨ha, hb⟩⟩
            simp [h1, h2, ha, hb]
          · have h1 : s(a, b) ∉ edgesIn H.E u' := by rw [mem_edgesIn]; tauto
            have h2 : s(a, b) ∈ cut H.E u' := mem_cut.mpr ⟨he, Or.inr ⟨hb, ha⟩⟩
            simp [h1, h2, ha, hb]
          · have h1 : s(a, b) ∉ edgesIn H.E u' := by rw [mem_edgesIn]; tauto
            have h2 : s(a, b) ∉ cut H.E u' := by rw [mem_cut]; tauto
            simp [h1, h2, ha, hb]
      have hL1 : ∑ e ∈ edgesIn H.E u', x₀ e = ∑ e ∈ H.E, if e ∈ edgesIn H.E u' then x₀ e else 0 := by
        rw [← sum_filter]; congr 1; ext e; simp only [mem_filter]
        exact ⟨fun h => ⟨edgesIn_subset H.E u' h, h⟩, fun h => h.2⟩
      have hL2 : ∑ e ∈ cut H.E u', x₀ e = ∑ e ∈ H.E, if e ∈ cut H.E u' then x₀ e else 0 := by
        rw [← sum_filter]; congr 1; ext e; simp only [mem_filter]
        exact ⟨fun h => ⟨cut_subset H.E u' h, h⟩, fun h => h.2⟩
      have hR : ∑ v ∈ u', ∑ e ∈ cut H.E {v}, x₀ e =
          ∑ e ∈ H.E, ∑ v ∈ u', if e ∈ cut H.E {v} then x₀ e else 0 := by
        rw [sum_comm]; refine sum_congr rfl fun v _ => ?_
        rw [← sum_filter]; congr 1; ext e; simp only [mem_filter]
        exact ⟨fun h => ⟨cut_subset H.E {v} h, h⟩, fun h => h.2⟩
      rw [hL1, hL2, hR, mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun e he => ?_
      have hc := congr_arg (· * x₀ e) (hcard e he)
      rw [add_mul, sum_mul] at hc
      have h1 : (if e ∈ edgesIn H.E u' then (2 : ℝ) else 0) * x₀ e =
          2 * (if e ∈ edgesIn H.E u' then x₀ e else 0) := by split_ifs <;> ring
      have h2 : (if e ∈ cut H.E u' then (1 : ℝ) else 0) * x₀ e =
          if e ∈ cut H.E u' then x₀ e else 0 := by split_ifs <;> ring
      have h3 : (∑ v ∈ u', (if e ∈ cut H.E {v} then (1 : ℝ) else 0) * x₀ e) =
          ∑ v ∈ u', if e ∈ cut H.E {v} then x₀ e else 0 :=
        sum_congr rfl fun v _ => by split_ifs <;> ring
      linarith
    have hdeg : (2 : ℝ) * u'.card ≤ ∑ v ∈ u', ∑ e ∈ cut H.E {v}, x₀ e := by
      calc (2 : ℝ) * u'.card = ∑ _v ∈ u', (2 : ℝ) := by simp [mul_comm]
        _ ≤ ∑ v ∈ u', ∑ e ∈ cut H.E {v}, x₀ e :=
          sum_le_sum fun v hv => H.two_le_cut_of_isHeldKarpFeasible hx₀
            (H.singleton_mem v (fun h => H.u₀_not_mem u' hu' (h ▸ hv))
              (fun h => H.v₀_not_mem u' hu' (h ▸ hv)))
    have hcut : ∑ e ∈ cut H.E u', x₀ e ≤ 2 + ε_η := H.nearMinCut u' hu'
    linarith [h223.1.1, hExp_μ]
  have hu'pos : 1 ≤ u'.card := card_pos.mpr (H.nonempty u' hu')
  have hcast : ((u'.card - 1 : ℕ) : ℝ) = (u'.card : ℝ) - 1 := by
    rw [Nat.cast_sub hu'pos, Nat.cast_one]
  have hExp_le : expect (condTree H μ u'') (fun T => ((edgesIn H.E u' ∩ T).card : ℝ)) ≤
      ((u'.card : ℝ) - 1) - (1 - prob (condTree H μ u'') (IsTreeOn H.E u')) := by
    have hpt : ∀ T, condTree H μ u'' T * ((edgesIn H.E u' ∩ T).card : ℝ) ≤
        condTree H μ u'' T * ((u'.card : ℝ) - 1) -
          (if IsTreeOn H.E u' T then 0 else condTree H μ u'' T) := by
      intro T
      by_cases hνT : condTree H μ u'' T = 0
      · simp [hνT]
      · have hμT : μ T ≠ 0 := fun h0 => hνT (by simp [condTree, cond, h0])
        have hle : (edgesIn H.E u' ∩ T).card ≤ u'.card - 1 :=
          isSpanningTree_edgesIn_card_le (fun _ he => H.mem_E_not_isDiag he)
            (hmax.1.2 T hμT) (H.nonempty u' hu')
        have hnn : 0 ≤ condTree H μ u'' T := hprob_ν.1 T
        by_cases hTon : IsTreeOn H.E u' T
        · simp only [hTon, ↓reduceIte, sub_zero]
          have heq : (edgesIn H.E u' ∩ T).card = u'.card - 1 := hTon
          rw [heq, hcast]
        · simp only [hTon, ↓reduceIte]
          have hlt : (edgesIn H.E u' ∩ T).card + 1 ≤ u'.card - 1 := by
            have hne : (edgesIn H.E u' ∩ T).card ≠ u'.card - 1 := hTon
            omega
          have hltR : ((edgesIn H.E u' ∩ T).card : ℝ) + 1 ≤ (u'.card : ℝ) - 1 := by
            have h1 : (((edgesIn H.E u' ∩ T).card + 1 : ℕ) : ℝ) ≤ ((u'.card - 1 : ℕ) : ℝ) :=
              Nat.cast_le.mpr hlt
            rw [Nat.cast_add, Nat.cast_one, hcast] at h1
            exact h1
          nlinarith
    have hsum := sum_le_sum fun T (_ : T ∈ univ) => hpt T
    rw [sum_sub_distrib, ← sum_mul, hprob_ν.2, one_mul] at hsum
    have hcomp : (∑ T : Finset (Sym2 V), if IsTreeOn H.E u' T then 0 else condTree H μ u'' T) =
        1 - prob (condTree H μ u'') (IsTreeOn H.E u') := by
      have htot : prob (condTree H μ u'') (IsTreeOn H.E u') +
          (∑ T : Finset (Sym2 V), if IsTreeOn H.E u' T then 0 else condTree H μ u'' T) = 1 := by
        rw [← hprob_ν.2]
        simp only [prob, ← sum_add_distrib]
        refine sum_congr rfl fun T _ => by split_ifs <;> ring
      linarith
    rw [hcomp] at hsum
    exact hsum
  linarith

end HierarchyTreeHelpers

end MetricTSP

end -- public section
