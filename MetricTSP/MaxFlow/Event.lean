module

public import MetricTSP.Hierarchy.Basic
public import MetricTSP.MaxFlow.Proposition56
public import MetricTSP.Prelim.MaxEntropyTreeIndep
public import MetricTSP.Prelim.RandomSpanningTrees
import MetricTSP.MaxFlow.SRBounds
import MetricTSP.Cited.Proofs.Fact211
import MetricTSP.Cited.Proofs.Hoeffding
import MetricTSP.Cited.Proofs.Hurwitz
import MetricTSP.Cited.Proofs.MaxEntropy
import MetricTSP.Cited.Proofs.RankSeq
import MetricTSP.Cited.Proofs.StronglyRayleigh
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Definition 5.8 (`def:max-flow-event`): The Max-Flow Event `ℰ_S`

This file formalizes Definition 5.8 (`def:max-flow-event`, `maxflow.tex:121–125`) of Karlin, Klein,
and Oveis Gharan (2023): for a polygon cut `S ∈ ℋ` of a hierarchy `H : Hierarchy x₀ u₀ v₀ ε_η` with
polygon partition `A, B, C` and a maximum-entropy spanning tree distribution `μ` with marginals
`x₀` on `H.E`:

1. Condition `μ` on `S` being a tree (`IsTreeOn H.E S`) and `C_T = 0`. By Fact 2.8
   (`fact_2_8_maxEntropy`), the resulting measure `ν` factors as `ν_S × ν_{G/S}` over
   `E(S)` and `E \ E(S)`, where `ν_S` is supported on spanning trees of `G[S]` and `ν_{G/S}` is
   supported on contracted spanning trees of `G/S` with `C_T = 0`.
2. Apply Proposition 5.6 (`proposition_5_6`) to the homogeneous strongly Rayleigh distribution
   `ν_{G/S}` with sets `A = H.polyA S`, `B = H.polyB S`, `ζ = epsM := 1 / 4000`, and
   `ε = 2 * ε_η`, obtaining the randomized event `ℰ_{A,B}` depending only on `A ∪ B ⊆ E \ E(S)`.
3. Restrict `ℰ_{A,B}` to the conditioning event `IsTreeOn H.E S ∧ C_T = 0` to obtain
   `maxFlowEvent H μ S : Finset (Sym2 V) → ℝ`, an acceptance probability function (`IsRandEvent`).

All cited strongly Rayleigh, maximum-entropy, and Hoeffding interfaces are discharged internally
from `MetricTSP/Cited/Proofs/`, so downstream corollaries take no cited-interface hypotheses.
-/

@[expose] public section

namespace MetricTSP

open Finset

/-- The global constant `ε_M := 1 / 4000` (`maxflow.tex:124`, `payment.tex:91`). -/
noncomputable def epsM : ℝ := 1 / 4000

section Definitions

variable {V : Type} [Fintype V] [DecidableEq V]
variable {x₀ : Sym2 V → ℝ} {u₀ v₀ : V} {ε_η : ℝ}

/-- `μ` conditioned on `S` being a tree (`IsTreeOn H.E S`). -/
noncomputable def condTree (H : Hierarchy x₀ u₀ v₀ ε_η) (μ : Finset (Sym2 V) → ℝ)
    (S : Finset V) : Finset (Sym2 V) → ℝ :=
  cond μ (IsTreeOn H.E S)

/-- The factor `ν_S` on `E(S)` in Fact 2.8: projection of `{μ | S is a tree}` onto `E(S)`. -/
noncomputable def condTreeInside (H : Hierarchy x₀ u₀ v₀ ε_η) (μ : Finset (Sym2 V) → ℝ)
    (S : Finset V) : Finset (Sym2 V) → ℝ :=
  projection (condTree H μ S) (edgesIn H.E S)

/-- The projection of `{μ | S is a tree}` onto `E \ E(S)` (before conditioning on `C_T = 0`). -/
noncomputable def condTreeOutside (H : Hierarchy x₀ u₀ v₀ ε_η) (μ : Finset (Sym2 V) → ℝ)
    (S : Finset V) : Finset (Sym2 V) → ℝ :=
  projection (condTree H μ S) (H.E \ edgesIn H.E S)

/-- The factor `ν_{G/S}` of Definition 5.8: `{μ | S is a tree, C_T = 0}` projected onto `E \ E(S)`,
equivalently `condTreeOutside H μ S` conditioned on `C_T = 0`. -/
noncomputable def condTreeOutsideC0 (H : Hierarchy x₀ u₀ v₀ ε_η) (μ : Finset (Sym2 V) → ℝ)
    (S : Finset V) : Finset (Sym2 V) → ℝ :=
  cond (condTreeOutside H μ S) (fun T => (H.polyC S ∩ T).card = 0)

/-- The Proposition 5.6 specification for the inner max-flow randomized event `ℰ_{A,B}` on
`ν_{G/S} = condTreeOutsideC0 H μ S` with `ζ = epsM` and `ε = 2 * ε_η`. -/
def MaxFlowInnerSpec (H : Hierarchy x₀ u₀ v₀ ε_η) (μ : Finset (Sym2 V) → ℝ)
    (S : Finset V) (a : Finset (Sym2 V) → ℝ) : Prop :=
  let νGS := condTreeOutsideC0 H μ S
  IsRandEvent a ∧
  DependsOn a (H.polyA S ∪ H.polyB S) ∧
  (246 / 10000 : ℝ) * epsM ^ 2 * (1 - epsM / (21 / 10) - 2 * ε_η) ≤ randProb νGS a ∧
  prob (condRand νGS a) (fun T => (H.polyA S ∩ T).card = 1 ∧ (H.polyB S ∩ T).card = 1) = 1 ∧
  (∀ T, νGS T ≠ 0 → a T ≠ 0 → (H.polyA S ∩ T).card = 1 ∧ (H.polyB S ∩ T).card = 1) ∧
  ∑ e ∈ H.polyA S, |marginal νGS e - marginal (condRand νGS a) e| ≤ epsM ∧
  ∑ e ∈ H.polyB S, |marginal νGS e - marginal (condRand νGS a) e| ≤ epsM

/-- The inner randomized event `ℰ_{A,B}` on `ν_{G/S}`, chosen once via `Classical.choose` from
Proposition 5.6 (`proposition_5_6`). -/
noncomputable def maxFlowEventInner (H : Hierarchy x₀ u₀ v₀ ε_η) (μ : Finset (Sym2 V) → ℝ)
    (S : Finset V) : Finset (Sym2 V) → ℝ := by
  classical
  exact if h : ∃ a, MaxFlowInnerSpec H μ S a then Classical.choose h else fun _ => 0

/-- **Definition 5.8** (`def:max-flow-event`, `maxflow.tex:121–125`): the max-flow event `ℰ_S`
for a polygon cut `S ∈ ℋ`, represented as a randomized event (`IsRandEvent`) on `Finset (Sym2 V)`.

For a sample `T ∼ μ`, `ℰ_S` occurs with probability `maxFlowEventInner H μ S T` when `S` is a tree
in `T` and `C_T = 0`, and with probability `0` otherwise. Since `maxFlowEventInner H μ S` depends
only on `A ∪ B ⊆ E \ E(S)`, conditioning `μ` on `maxFlowEvent H μ S` factors as
`ν_S × (condRand ν_{G/S} ℰ_{A,B})` over `E(S)` and `E \ E(S)`. -/
noncomputable def maxFlowEvent (H : Hierarchy x₀ u₀ v₀ ε_η) (μ : Finset (Sym2 V) → ℝ)
    (S : Finset V) : Finset (Sym2 V) → ℝ :=
  randEventRestrict (fun T => IsTreeOn H.E S T ∧ (H.polyC S ∩ T).card = 0)
    (maxFlowEventInner H μ S)

end Definitions

end MetricTSP

end -- @[expose] public section

public section

namespace MetricTSP

open Finset

section BasicHelpers

variable {V : Type} [Fintype V] [DecidableEq V]

omit [Fintype V] in
/-- Cut edges `δ(S)` are disjoint from interior edges `E(S)`. -/
theorem disjoint_cut_edgesIn (E : Finset (Sym2 V)) (S : Finset V) :
    Disjoint (cut E S) (edgesIn E S) := by
  rw [disjoint_left]
  intro e he_cut he_in
  induction e using Sym2.ind with
  | _ u v =>
    rw [mem_cut] at he_cut
    rw [mem_edgesIn] at he_in
    rcases he_cut.2 with ⟨_, hv⟩ | ⟨_, hu⟩
    · exact hv he_in.2.2
    · exact hu he_in.2.1

omit [Fintype V] in
/-- Cut edges `δ(S)` lie in `E \ E(S)`. -/
theorem cut_subset_sdiff_edgesIn (E : Finset (Sym2 V)) (S : Finset V) :
    cut E S ⊆ E \ edgesIn E S :=
  subset_sdiff.mpr ⟨cut_subset E S, disjoint_cut_edgesIn E S⟩

/-- `DependsOn` is monotone in the coordinate set. -/
theorem dependsOn_mono {ι : Type*} [DecidableEq ι] {a : Finset ι → ℝ} {F₁ F₂ : Finset ι}
    (hdep : DependsOn a F₁) (hsub : F₁ ⊆ F₂) : DependsOn a F₂ := by
  intro T₁ T₂ heq
  apply hdep T₁ T₂
  have h1 : T₁ ∩ F₁ = (T₁ ∩ F₂) ∩ F₁ := by
    rw [inter_assoc, inter_eq_right.mpr hsub]
  have h2 : T₂ ∩ F₁ = (T₂ ∩ F₂) ∩ F₁ := by
    rw [inter_assoc, inter_eq_right.mpr hsub]
  rw [h1, h2, heq]

/-- `DependsOn` for an indicator `randEventOfPred` of a cardinality predicate on `F`. -/
theorem dependsOn_randEventOfPred_card_zero {ι : Type*} [DecidableEq ι] (F : Finset ι) :
    DependsOn (randEventOfPred (fun T : Finset ι => (F ∩ T).card = 0)) F := by
  intro T₁ T₂ heq
  simp only [randEventOfPred, inter_comm F T₁, inter_comm F T₂, heq]

/-- `maxFlowEvent` is always a valid randomized event (`0 ≤ a T ≤ 1`). -/
theorem isRandEvent_maxFlowEvent {x₀ : Sym2 V → ℝ} {u₀ v₀ : V} {ε_η : ℝ}
    (H : Hierarchy x₀ u₀ v₀ ε_η) (μ : Finset (Sym2 V) → ℝ) (S : Finset V) :
    IsRandEvent (maxFlowEvent H μ S) := by
  classical
  refine isRandEvent_restrict ?_ _
  simp only [maxFlowEventInner]
  split_ifs with h
  · exact (Classical.choose_spec h).1
  · intro _; exact ⟨le_rfl, zero_le_one⟩

/-- For any feasible Held–Karp solution and any cut `S ∈ H.cuts`, `0 ≤ ε_η`. -/
theorem eps_eta_nonneg_of_mem_cuts {x₀ : Sym2 V → ℝ} {u₀ v₀ : V} {ε_η : ℝ}
    (H : Hierarchy x₀ u₀ v₀ ε_η) (hx₀ : IsHeldKarpFeasible x₀)
    {S : Finset V} (hS : S ∈ H.cuts) : 0 ≤ ε_η := by
  have hlo : (2 : ℝ) ≤ ∑ e ∈ cut H.E S, x₀ e := H.two_le_cut_of_isHeldKarpFeasible hx₀ hS
  have hhi : ∑ e ∈ cut H.E S, x₀ e ≤ 2 + ε_η := H.nearMinCut S hS
  linarith only [hlo, hhi]

/-- Conditioning twice on `P` then `Q` equals conditioning on `P ∧ Q`. -/
theorem cond_cond_eq_and {ι : Type*} [Fintype ι] {μ : Finset ι → ℝ} {P Q : Finset ι → Prop}
    (hP : 0 < prob μ P) :
    cond (cond μ P) Q = cond μ (fun T => P T ∧ Q T) := by
  classical
  have hprod : prob μ (fun T => P T ∧ Q T) = prob μ P * prob (cond μ P) Q := by
    have h1 := randProb_restrict (μ := μ) (a := randEventOfPred Q) hP
    rw [randProb_ofPred] at h1
    rw [← h1]
    simp only [prob, randProb, randEventRestrict, randEventOfPred]
    refine sum_congr rfl fun T _ => ?_
    by_cases hPT : P T <;> by_cases hQT : Q T <;> simp [hPT, hQT]
  ext T
  simp only [cond, hprod]
  by_cases hPT : P T <;> by_cases hQT : Q T
  · simp only [hPT, hQT, and_self, ↓reduceIte]
    rw [div_div]
  · simp [hPT, hQT]
  · simp [hPT, hQT]
  · simp [hPT, hQT]

/-- Chain rule for `prob μ (fun T => P T ∧ Q T)`. -/
theorem prob_and_eq_mul_cond {ι : Type*} [Fintype ι] {μ : Finset ι → ℝ} {P Q : Finset ι → Prop}
    (hP : 0 < prob μ P) :
    prob μ (fun T => P T ∧ Q T) = prob μ P * prob (cond μ P) Q := by
  classical
  have h1 := randProb_restrict (μ := μ) (a := randEventOfPred Q) hP
  rw [randProb_ofPred] at h1
  rw [← h1]
  simp only [prob, randProb, randEventRestrict, randEventOfPred]
  refine sum_congr rfl fun T _ => ?_
  by_cases hPT : P T <;> by_cases hQT : Q T <;> simp [hPT, hQT]

/-- `marginal (projection μ E₀) e = marginal μ e` for `e ∈ E₀`. -/
theorem marginal_projection_of_mem {ι : Type*} [Fintype ι] [DecidableEq ι]
    {μ : Finset ι → ℝ} {E₀ : Finset ι} {e : ι} (he : e ∈ E₀) :
    marginal (projection μ E₀) e = marginal μ e := by
  classical
  rw [marginal, marginal, prob_projection]
  simp only [prob]
  refine sum_congr rfl fun T _ => ?_
  by_cases h : e ∈ T <;> simp [h, he]

/-- `expect (projection μ E₀) (fun T => ((F ∩ T).card : ℝ)) = expect μ ...` for `F ⊆ E₀`. -/
theorem expect_card_inter_projection {ι : Type*} [Fintype ι] [DecidableEq ι]
    {μ : Finset ι → ℝ} {E₀ F : Finset ι} (hF : F ⊆ E₀) :
    expect (projection μ E₀) (fun T => ((F ∩ T).card : ℝ)) =
      expect μ (fun T => ((F ∩ T).card : ℝ)) := by
  rw [expect_card_inter, expect_card_inter]
  exact sum_congr rfl fun e he => marginal_projection_of_mem (hF he)

/-- Support of `projection μ E₀` is contained in `E₀`. -/
theorem isSupportedOn_projection {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ : Finset ι → ℝ) (E₀ : Finset ι) :
    IsSupportedOn (projection μ E₀) E₀ := by
  intro A hA
  by_contra h
  exact hA (by simp [projection, h])

/-- Support of `cond μ P` is contained in `E₀` whenever `μ` is supported on `E₀`. -/
theorem isSupportedOn_cond {ι : Type*} [Fintype ι]
    {μ : Finset ι → ℝ} {E₀ : Finset ι} {P : Finset ι → Prop}
    (hsupp : IsSupportedOn μ E₀) : IsSupportedOn (cond μ P) E₀ := by
  classical
  intro A hA
  apply hsupp A
  intro h0
  apply hA
  simp [cond, h0]

/-- `IsHomogeneous` is preserved under conditioning (for a probability measure `μ`). -/
theorem isHomogeneous_cond {ι : Type*} [Fintype ι]
    {μ : Finset ι → ℝ} {d : ℕ} {P : Finset ι → Prop}
    (hprob : IsProbMeasure μ) (hhom : IsHomogeneous μ d) : IsHomogeneous (cond μ P) d := by
  classical
  refine isHomogeneous_of_support_card fun S hS => ?_
  have hμS : μ S ≠ 0 := by
    intro h0; exact hS (by simp [cond, h0])
  exact isHomogeneous_support_card hprob hhom S hμS

end BasicHelpers

section Setup

variable {V : Type} [Fintype V] [DecidableEq V]
variable {x₀ : Sym2 V → ℝ} {u₀ v₀ : V} {ε_η : ℝ}
variable {H : Hierarchy x₀ u₀ v₀ ε_η} {μ : Finset (Sym2 V) → ℝ} {S : Finset V}

/-- Applying Lemma 2.23 (`lemma_2_23_maxEntropy`) to a hierarchy cut `S ∈ H.cuts`. -/
theorem lemma_2_23_hierarchy (hx₀ : IsHeldKarpFeasible x₀)
    (hmax : IsMaxEntropyDist H.E x₀ μ) (hS : S ∈ H.cuts) (hε : ε_η < 2) :
    1 - ε_η / 2 ≤ prob μ (IsTreeOn H.E S) ∧
    ∀ (A B : Finset (Sym2 V)), A ⊆ edgesIn H.E S → Disjoint B (edgesIn H.E S) →
      (expect μ (fun T => ((A ∩ T).card : ℝ)) ≤
          expect (condTree H μ S) (fun T => ((A ∩ T).card : ℝ)) ∧
        expect (condTree H μ S) (fun T => ((A ∩ T).card : ℝ)) ≤
          expect μ (fun T => ((A ∩ T).card : ℝ)) + ε_η / 2) ∧
      (expect μ (fun T => ((B ∩ T).card : ℝ)) - ε_η / 2 ≤
          expect (condTree H μ S) (fun T => ((B ∩ T).card : ℝ)) ∧
        expect (condTree H μ S) (fun T => ((B ∩ T).card : ℝ)) ≤
          expect μ (fun T => ((B ∩ T).card : ℝ))) :=
  lemma_2_23_maxEntropy (G := weightedGraphOfHeldKarp x₀ u₀ v₀ hx₀)
    maxEntropyIsSR fact_2_11 hmax
    (H.nonempty S hS) (H.u₀_not_mem S hS) (H.v₀_not_mem S hS) (H.nearMinCut S hS) hε

/-- Lower bound `1 - ε_η / 2 ≤ P_μ[S is a tree]` and strict positivity. -/
theorem prob_isTreeOn_ge (hx₀ : IsHeldKarpFeasible x₀)
    (hmax : IsMaxEntropyDist H.E x₀ μ) (hS : S ∈ H.cuts) (hε : ε_η < 2) :
    1 - ε_η / 2 ≤ prob μ (IsTreeOn H.E S) :=
  (lemma_2_23_hierarchy hx₀ hmax hS hε).1

/-- Strict positivity `0 < P_μ[S is a tree]` for `ε_η < 2`. -/
theorem prob_isTreeOn_pos (hx₀ : IsHeldKarpFeasible x₀)
    (hmax : IsMaxEntropyDist H.E x₀ μ) (hS : S ∈ H.cuts) (hε : ε_η < 2) :
    0 < prob μ (IsTreeOn H.E S) := by
  have h := prob_isTreeOn_ge hx₀ hmax hS hε
  linarith only [h, hε]

/-- `condTree H μ S` is strongly Rayleigh (via `srClosedMaxCard`). -/
theorem isStronglyRayleigh_condTree (hx₀ : IsHeldKarpFeasible x₀)
    (hmax : IsMaxEntropyDist H.E x₀ μ) (hS : S ∈ H.cuts) (hε : ε_η < 2) :
    IsStronglyRayleigh (condTree H μ S) := by
  have hSR_μ : IsStronglyRayleigh μ :=
    maxEntropyIsSR V H.E x₀ μ (fun _ he => H.mem_E_not_isDiag he) hmax
  have hpos : 0 < prob μ (IsTreeOn H.E S) := prob_isTreeOn_pos hx₀ hmax hS hε
  have hcond_eq : condTree H μ S =
      cond μ (fun T => (T ∩ edgesIn H.E S).card = S.card - 1) := by
    refine cond_congr_support fun T _ => ?_
    simp only [IsTreeOn, inter_comm]
  rw [hcond_eq]
  refine srClosedMaxCard (Sym2 V) μ (edgesIn H.E S) (S.card - 1) hmax.1.1 hSR_μ ?_ ?_
  · intro T hT
    rw [inter_comm]
    exact isSpanningTree_edgesIn_card_le (fun _ he => H.mem_E_not_isDiag he)
      (hmax.1.2 T hT) (H.nonempty S hS)
  · convert hpos using 2
    ext T
    simp only [IsTreeOn, inter_comm]

/-- `condTreeInside H μ S` is strongly Rayleigh. -/
theorem isStronglyRayleigh_condTreeInside (hx₀ : IsHeldKarpFeasible x₀)
    (hmax : IsMaxEntropyDist H.E x₀ μ) (hS : S ∈ H.cuts) (hε : ε_η < 2) :
    IsStronglyRayleigh (condTreeInside H μ S) :=
  srClosedProjection (Sym2 V) (condTree H μ S) (edgesIn H.E S)
    (cond_isProbMeasure hmax.1.1 (prob_isTreeOn_pos hx₀ hmax hS hε))
    (isStronglyRayleigh_condTree hx₀ hmax hS hε)

/-- `condTreeOutside H μ S` is strongly Rayleigh. -/
theorem isStronglyRayleigh_condTreeOutside (hx₀ : IsHeldKarpFeasible x₀)
    (hmax : IsMaxEntropyDist H.E x₀ μ) (hS : S ∈ H.cuts) (hε : ε_η < 2) :
    IsStronglyRayleigh (condTreeOutside H μ S) :=
  srClosedProjection (Sym2 V) (condTree H μ S) (H.E \ edgesIn H.E S)
    (cond_isProbMeasure hmax.1.1 (prob_isTreeOn_pos hx₀ hmax hS hε))
    (isStronglyRayleigh_condTree hx₀ hmax hS hε)

/-- `condTreeOutside H μ S` is homogeneous of degree `Fintype.card V - S.card`. -/
theorem isHomogeneous_condTreeOutside
    (hmax : IsMaxEntropyDist H.E x₀ μ) (hS : S ∈ H.cuts) :
    IsHomogeneous (condTreeOutside H μ S) (Fintype.card V - S.card) := by
  classical
  refine isHomogeneous_of_support_card fun T₂ hT₂ => ?_
  have hsub : T₂ ⊆ H.E \ edgesIn H.E S := isSupportedOn_projection _ _ T₂ hT₂
  have hex : ∃ T, T ∩ (H.E \ edgesIn H.E S) = T₂ ∧ condTree H μ S T ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hT₂
    simp only [condTreeOutside, projection, hsub, ↓reduceIte]
    refine sum_eq_zero fun T _ => ?_
    split_ifs with heq
    · exact hall T heq
    · rfl
  rcases hex with ⟨T, rfl, hνT⟩
  have hTreeS : IsTreeOn H.E S T := by
    by_contra hnot
    exact hνT (by simp [condTree, cond, hnot])
  have hμT : μ T ≠ 0 := by
    intro h0
    exact hνT (by simp [condTree, cond, h0])
  have hsp : IsSpanningTree H.E T := hmax.1.2 T hμT
  have hT_card : T.card = Fintype.card V - 1 :=
    isSpanningTree_card (fun _ he => H.mem_E_not_isDiag he) hsp
  have hT₁_card : (T ∩ edgesIn H.E S).card = S.card - 1 := by
    rw [inter_comm]; exact hTreeS
  have hsplit : T = (T ∩ edgesIn H.E S) ∪ (T ∩ (H.E \ edgesIn H.E S)) := by
    rw [← inter_union_distrib_left, union_sdiff_of_subset (edgesIn_subset H.E S),
      inter_eq_left.mpr hsp.1]
  have hdisj : Disjoint (T ∩ edgesIn H.E S) (T ∩ (H.E \ edgesIn H.E S)) :=
    disjoint_sdiff.mono inter_subset_right inter_subset_right
  have hsum_card : T.card = (T ∩ edgesIn H.E S).card + (T ∩ (H.E \ edgesIn H.E S)).card := by
    conv_lhs => rw [hsplit]
    exact card_union_of_disjoint hdisj
  have hSpos : 1 ≤ S.card := card_pos.mpr (H.nonempty S hS)
  have hSle : S.card ≤ Fintype.card V := card_le_univ S
  omega

/-- For any `F ⊆ H.E`, `expect μ (fun T => ((F ∩ T).card : ℝ)) = ∑ e ∈ F, x₀ e`. -/
theorem expect_card_inter_maxEntropy (hmax : IsMaxEntropyDist H.E x₀ μ)
    {F : Finset (Sym2 V)} (hF : F ⊆ H.E) :
    expect μ (fun T => ((F ∩ T).card : ℝ)) = ∑ e ∈ F, x₀ e := by
  rw [expect_card_inter]
  exact sum_congr rfl fun e he => hmax.2.1 e (hF he)

/-- Lower bound `1 - ε_η ≤ P_{ν_{G/S}}[C_T = 0]` for a polygon cut `S`. -/
theorem prob_polyC_zero_condTreeOutside_ge (hx₀ : IsHeldKarpFeasible x₀)
    (hmax : IsMaxEntropyDist H.E x₀ μ) (hS : S ∈ H.polygonCuts) (hε : ε_η < 2) :
    1 - ε_η ≤ prob (condTreeOutside H μ S) (fun T => (H.polyC S ∩ T).card = 0) := by
  have hScuts : S ∈ H.cuts := H.polygonCuts_subset hS
  have hpos : 0 < prob μ (IsTreeOn H.E S) := prob_isTreeOn_pos hx₀ hmax hScuts hε
  have hprob_out : IsProbMeasure (condTreeOutside H μ S) :=
    projection_isProbMeasure (cond_isProbMeasure hmax.1.1 hpos) _
  have hCsub : H.polyC S ⊆ H.E \ edgesIn H.E S :=
    (H.polyC_subset_cut S).trans (cut_subset_sdiff_edgesIn H.E S)
  have hCdisj : Disjoint (H.polyC S) (edgesIn H.E S) :=
    (disjoint_cut_edgesIn H.E S).mono_left (H.polyC_subset_cut S)
  have hExp_eq : expect (condTreeOutside H μ S) (fun T => ((H.polyC S ∩ T).card : ℝ)) =
      expect (condTree H μ S) (fun T => ((H.polyC S ∩ T).card : ℝ)) :=
    expect_card_inter_projection hCsub
  have h223 := (lemma_2_23_hierarchy hx₀ hmax hScuts hε).2 ∅ (H.polyC S) (empty_subset _) hCdisj
  have hExp_μ : expect μ (fun T => ((H.polyC S ∩ T).card : ℝ)) = ∑ e ∈ H.polyC S, x₀ e :=
    expect_card_inter_maxEntropy hmax ((H.polyC_subset_cut S).trans (cut_subset H.E S))
  have hC_le : ∑ e ∈ H.polyC S, x₀ e ≤ ε_η := H.polyC_weight_le hS
  have hmarkov := one_sub_expect_le_prob_card_zero hprob_out (H.polyC S)
  linarith only [hExp_eq, h223.2.2, hExp_μ, hC_le, hmarkov]

/-- Strict positivity `0 < P_{ν_{G/S}}[C_T = 0]` for `ε_η < 1`. -/
theorem prob_polyC_zero_condTreeOutside_pos (hx₀ : IsHeldKarpFeasible x₀)
    (hmax : IsMaxEntropyDist H.E x₀ μ) (hS : S ∈ H.polygonCuts) (hε : ε_η < 1) :
    0 < prob (condTreeOutside H μ S) (fun T => (H.polyC S ∩ T).card = 0) := by
  have h := prob_polyC_zero_condTreeOutside_ge hx₀ hmax hS (by linarith only [hε])
  linarith only [h, hε]

/-- `prob (condTree H μ S) (C_T = 0) = prob (condTreeOutside H μ S) (C_T = 0)`. -/
theorem prob_polyC_zero_condTree_eq :
    prob (condTree H μ S) (fun T => (H.polyC S ∩ T).card = 0) =
      prob (condTreeOutside H μ S) (fun T => (H.polyC S ∩ T).card = 0) := by
  classical
  have hCsub : H.polyC S ⊆ H.E \ edgesIn H.E S :=
    (H.polyC_subset_cut S).trans (cut_subset_sdiff_edgesIn H.E S)
  rw [condTreeOutside, prob_projection]
  simp only [prob]
  refine sum_congr rfl fun T _ => ?_
  have h1 : H.polyC S ∩ (T ∩ (H.E \ edgesIn H.E S)) = H.polyC S ∩ T := by
    rw [inter_comm T, ← inter_assoc, inter_eq_left.mpr hCsub]
  by_cases h : (H.polyC S ∩ T).card = 0 <;> simp [h1, h]

/-- Lower bound `1 - (3 / 2) * ε_η ≤ P_μ[S is a tree ∧ C_T = 0]`. -/
theorem prob_tree_and_polyC_zero_ge (hx₀ : IsHeldKarpFeasible x₀)
    (hmax : IsMaxEntropyDist H.E x₀ μ) (hS : S ∈ H.polygonCuts) (hε : ε_η < 1) :
    1 - (3 / 2 : ℝ) * ε_η ≤ prob μ (fun T => IsTreeOn H.E S T ∧ (H.polyC S ∩ T).card = 0) := by
  have hScuts : S ∈ H.cuts := H.polygonCuts_subset hS
  have hε_nn : 0 ≤ ε_η := eps_eta_nonneg_of_mem_cuts H hx₀ hScuts
  have hε2 : ε_η < 2 := by linarith only [hε]
  have hpos : 0 < prob μ (IsTreeOn H.E S) := prob_isTreeOn_pos hx₀ hmax hScuts hε2
  rw [prob_and_eq_mul_cond hpos]
  change (1 - (3 / 2 : ℝ) * ε_η) ≤
    prob μ (IsTreeOn H.E S) * prob (condTree H μ S) (fun T => (H.polyC S ∩ T).card = 0)
  rw [prob_polyC_zero_condTree_eq]
  have h1 : 1 - ε_η / 2 ≤ prob μ (IsTreeOn H.E S) := prob_isTreeOn_ge hx₀ hmax hScuts hε2
  have h2 : 1 - ε_η ≤ prob (condTreeOutside H μ S) (fun T => (H.polyC S ∩ T).card = 0) :=
    prob_polyC_zero_condTreeOutside_ge hx₀ hmax hS hε2
  have hmul : (1 - ε_η / 2) * (1 - ε_η) ≤
      prob μ (IsTreeOn H.E S) *
        prob (condTreeOutside H μ S) (fun T => (H.polyC S ∩ T).card = 0) :=
    mul_le_mul h1 h2 (by linarith only [hε]) hpos.le
  have hsq : 0 ≤ ε_η * ε_η := mul_nonneg hε_nn hε_nn
  linarith only [hmul, hsq]

/-- Product decomposition of `{μ | S is a tree, C_T = 0}`:
`cond μ (IsTreeOn H.E S ∧ C_T = 0) = product (condTreeInside H μ S) (condTreeOutsideC0 H μ S) E(S) (E \ E(S))`. -/
theorem cond_tree_and_polyC_zero_eq_product (hx₀ : IsHeldKarpFeasible x₀)
    (hmax : IsMaxEntropyDist H.E x₀ μ) (hS : S ∈ H.polygonCuts) (hε : ε_η < 1) :
    cond μ (fun T => IsTreeOn H.E S T ∧ (H.polyC S ∩ T).card = 0) =
      product (condTreeInside H μ S) (condTreeOutsideC0 H μ S)
        (edgesIn H.E S) (H.E \ edgesIn H.E S) := by
  have hScuts : S ∈ H.cuts := H.polygonCuts_subset hS
  have hε2 : ε_η < 2 := by linarith only [hε]
  have hpos_tree : 0 < prob μ (IsTreeOn H.E S) := prob_isTreeOn_pos hx₀ hmax hScuts hε2
  rw [← cond_cond_eq_and hpos_tree]
  change cond (condTree H μ S) (fun T => (H.polyC S ∩ T).card = 0) = _
  have hfact := fact_2_8_maxEntropy (fun _ he => H.mem_E_not_isDiag he)
    (H.nonempty S hScuts) hmax hpos_tree
  have hprod_tree : condTree H μ S =
      product (condTreeInside H μ S) (condTreeOutside H μ S)
        (edgesIn H.E S) (H.E \ edgesIn H.E S) := hfact.1
  have hprob_in : IsProbMeasure (condTreeInside H μ S) :=
    projection_isProbMeasure (cond_isProbMeasure hmax.1.1 hpos_tree) _
  have hCsub : H.polyC S ⊆ H.E \ edgesIn H.E S :=
    (H.polyC_subset_cut S).trans (cut_subset_sdiff_edgesIn H.E S)
  have hdep : DependsOn (randEventOfPred (fun T : Finset (Sym2 V) => (H.polyC S ∩ T).card = 0))
      (H.E \ edgesIn H.E S) :=
    dependsOn_mono (dependsOn_randEventOfPred_card_zero (H.polyC S)) hCsub
  have hsupp_in : IsSupportedOn (condTreeInside H μ S) (edgesIn H.E S) :=
    isSupportedOn_projection _ _
  have hsupp_out : IsSupportedOn (condTreeOutside H μ S) (H.E \ edgesIn H.E S) :=
    isSupportedOn_projection _ _
  rw [hprod_tree, ← condRand_ofPred,
    condRand_product_right disjoint_sdiff hprob_in hsupp_in hsupp_out hdep,
    condRand_ofPred]
  rfl

/-- `condTreeOutsideC0 H μ S` is a probability measure. -/
theorem isProbMeasure_condTreeOutsideC0 (hx₀ : IsHeldKarpFeasible x₀)
    (hmax : IsMaxEntropyDist H.E x₀ μ) (hS : S ∈ H.polygonCuts) (hε : ε_η < 1) :
    IsProbMeasure (condTreeOutsideC0 H μ S) :=
  cond_isProbMeasure
    (projection_isProbMeasure
      (cond_isProbMeasure hmax.1.1 (prob_isTreeOn_pos hx₀ hmax (H.polygonCuts_subset hS)
        (by linarith only [hε]))) _)
    (prob_polyC_zero_condTreeOutside_pos hx₀ hmax hS hε)

/-- `condTreeOutsideC0 H μ S` is strongly Rayleigh. -/
theorem isStronglyRayleigh_condTreeOutsideC0 (hx₀ : IsHeldKarpFeasible x₀)
    (hmax : IsMaxEntropyDist H.E x₀ μ) (hS : S ∈ H.polygonCuts) (hε : ε_η < 1) :
    IsStronglyRayleigh (condTreeOutsideC0 H μ S) :=
  sr_cond_card_zero srClosedCondOut
    (projection_isProbMeasure
      (cond_isProbMeasure hmax.1.1 (prob_isTreeOn_pos hx₀ hmax (H.polygonCuts_subset hS)
        (by linarith only [hε]))) _)
    (isStronglyRayleigh_condTreeOutside hx₀ hmax (H.polygonCuts_subset hS) (by linarith only [hε]))
    (H.polyC S)
    (prob_polyC_zero_condTreeOutside_pos hx₀ hmax hS hε)

/-- `condTreeOutsideC0 H μ S` is homogeneous of degree `Fintype.card V - S.card`. -/
theorem isHomogeneous_condTreeOutsideC0 (hx₀ : IsHeldKarpFeasible x₀)
    (hmax : IsMaxEntropyDist H.E x₀ μ) (hS : S ∈ H.polygonCuts) (hε : ε_η < 1) :
    IsHomogeneous (condTreeOutsideC0 H μ S) (Fintype.card V - S.card) :=
  isHomogeneous_cond
    (projection_isProbMeasure
      (cond_isProbMeasure hmax.1.1 (prob_isTreeOn_pos hx₀ hmax (H.polygonCuts_subset hS)
        (by linarith only [hε]))) _)
    (isHomogeneous_condTreeOutside hmax (H.polygonCuts_subset hS))

/-- Under `condTreeOutsideC0 H μ S`, `E[A_T] ∈ [1 - 2 ε_η, 1 + 2 ε_η]`. -/
theorem expect_polyA_condTreeOutsideC0_bounds (hx₀ : IsHeldKarpFeasible x₀)
    (hmax : IsMaxEntropyDist H.E x₀ μ) (hS : S ∈ H.polygonCuts) (hε : ε_η < 1) :
    1 - 2 * ε_η ≤ expect (condTreeOutsideC0 H μ S) (fun T => ((H.polyA S ∩ T).card : ℝ)) ∧
    expect (condTreeOutsideC0 H μ S) (fun T => ((H.polyA S ∩ T).card : ℝ)) ≤ 1 + 2 * ε_η := by
  have hScuts : S ∈ H.cuts := H.polygonCuts_subset hS
  have hε_nn : 0 ≤ ε_η := eps_eta_nonneg_of_mem_cuts H hx₀ hScuts
  have hε2 : ε_η < 2 := by linarith only [hε]
  have hpos_tree : 0 < prob μ (IsTreeOn H.E S) := prob_isTreeOn_pos hx₀ hmax hScuts hε2
  have hprob_out : IsProbMeasure (condTreeOutside H μ S) :=
    projection_isProbMeasure (cond_isProbMeasure hmax.1.1 hpos_tree) _
  have hpos_C : 0 < prob (condTreeOutside H μ S) (fun T => (H.polyC S ∩ T).card = 0) :=
    prob_polyC_zero_condTreeOutside_pos hx₀ hmax hS hε
  have h12 := fact_2_12_zero fact_2_11 hprob_out
    (isStronglyRayleigh_condTreeOutside hx₀ hmax hScuts hε2)
    (isHomogeneous_condTreeOutside hmax hScuts)
    (H.disjoint_polyA_polyC S).symm hpos_C
  have hAsub : H.polyA S ⊆ H.E \ edgesIn H.E S :=
    (H.polyA_subset_cut hS).trans (cut_subset_sdiff_edgesIn H.E S)
  have hCsub : H.polyC S ⊆ H.E \ edgesIn H.E S :=
    (H.polyC_subset_cut S).trans (cut_subset_sdiff_edgesIn H.E S)
  have hAeq : expect (condTreeOutside H μ S) (fun T => ((H.polyA S ∩ T).card : ℝ)) =
      expect (condTree H μ S) (fun T => ((H.polyA S ∩ T).card : ℝ)) :=
    expect_card_inter_projection hAsub
  have hCeq : expect (condTreeOutside H μ S) (fun T => ((H.polyC S ∩ T).card : ℝ)) =
      expect (condTree H μ S) (fun T => ((H.polyC S ∩ T).card : ℝ)) :=
    expect_card_inter_projection hCsub
  have hAdisj : Disjoint (H.polyA S) (edgesIn H.E S) :=
    (disjoint_cut_edgesIn H.E S).mono_left (H.polyA_subset_cut hS)
  have hCdisj : Disjoint (H.polyC S) (edgesIn H.E S) :=
    (disjoint_cut_edgesIn H.E S).mono_left (H.polyC_subset_cut S)
  have h223A := (lemma_2_23_hierarchy hx₀ hmax hScuts hε2).2 ∅ (H.polyA S) (empty_subset _) hAdisj
  have h223C := (lemma_2_23_hierarchy hx₀ hmax hScuts hε2).2 ∅ (H.polyC S) (empty_subset _) hCdisj
  have hExpA := expect_card_inter_maxEntropy hmax ((H.polyA_subset_cut hS).trans (cut_subset H.E S))
  have hExpC := expect_card_inter_maxEntropy hmax ((H.polyC_subset_cut S).trans (cut_subset H.E S))
  have hsum_cut : ∑ e ∈ cut H.E S, x₀ e =
      (∑ e ∈ H.polyA S, x₀ e) + (∑ e ∈ H.polyB S, x₀ e) + ∑ e ∈ H.polyC S, x₀ e := by
    rw [H.cut_eq_polyA_union_polyB_union_polyC hS,
      sum_union (disjoint_union_left.mpr ⟨H.disjoint_polyA_polyC S, H.disjoint_polyB_polyC S⟩),
      sum_union (H.disjoint_polyA_polyB hS)]
  have hA_lo : 1 - ε_η ≤ ∑ e ∈ H.polyA S, x₀ e := H.polyA_weight_ge hS
  have hB_lo : 1 - ε_η ≤ ∑ e ∈ H.polyB S, x₀ e := H.polyB_weight_ge hS
  have hcut_hi : ∑ e ∈ cut H.E S, x₀ e ≤ 2 + ε_η := H.nearMinCut S hScuts
  change expect (condTreeOutside H μ S) (fun T => ((H.polyA S ∩ T).card : ℝ)) ≤
      expect (condTreeOutsideC0 H μ S) (fun T => ((H.polyA S ∩ T).card : ℝ)) ∧
    expect (condTreeOutsideC0 H μ S) (fun T => ((H.polyA S ∩ T).card : ℝ)) ≤
      expect (condTreeOutside H μ S) (fun T => ((H.polyA S ∩ T).card : ℝ)) +
        expect (condTreeOutside H μ S) (fun T => ((H.polyC S ∩ T).card : ℝ)) at h12
  constructor
  · linarith only [h12.1, hAeq, h223A.2.1, hExpA, hA_lo, hε_nn]
  · linarith only [h12.2, hAeq, hCeq, h223A.2.2, h223C.2.2, hExpA, hExpC, hsum_cut, hB_lo, hcut_hi]

/-- Under `condTreeOutsideC0 H μ S`, `E[B_T] ∈ [1 - 2 ε_η, 1 + 2 ε_η]`. -/
theorem expect_polyB_condTreeOutsideC0_bounds (hx₀ : IsHeldKarpFeasible x₀)
    (hmax : IsMaxEntropyDist H.E x₀ μ) (hS : S ∈ H.polygonCuts) (hε : ε_η < 1) :
    1 - 2 * ε_η ≤ expect (condTreeOutsideC0 H μ S) (fun T => ((H.polyB S ∩ T).card : ℝ)) ∧
    expect (condTreeOutsideC0 H μ S) (fun T => ((H.polyB S ∩ T).card : ℝ)) ≤ 1 + 2 * ε_η := by
  have hScuts : S ∈ H.cuts := H.polygonCuts_subset hS
  have hε_nn : 0 ≤ ε_η := eps_eta_nonneg_of_mem_cuts H hx₀ hScuts
  have hε2 : ε_η < 2 := by linarith only [hε]
  have hpos_tree : 0 < prob μ (IsTreeOn H.E S) := prob_isTreeOn_pos hx₀ hmax hScuts hε2
  have hprob_out : IsProbMeasure (condTreeOutside H μ S) :=
    projection_isProbMeasure (cond_isProbMeasure hmax.1.1 hpos_tree) _
  have hpos_C : 0 < prob (condTreeOutside H μ S) (fun T => (H.polyC S ∩ T).card = 0) :=
    prob_polyC_zero_condTreeOutside_pos hx₀ hmax hS hε
  have h12 := fact_2_12_zero fact_2_11 hprob_out
    (isStronglyRayleigh_condTreeOutside hx₀ hmax hScuts hε2)
    (isHomogeneous_condTreeOutside hmax hScuts)
    (H.disjoint_polyB_polyC S).symm hpos_C
  have hBsub : H.polyB S ⊆ H.E \ edgesIn H.E S :=
    (H.polyB_subset_cut hS).trans (cut_subset_sdiff_edgesIn H.E S)
  have hCsub : H.polyC S ⊆ H.E \ edgesIn H.E S :=
    (H.polyC_subset_cut S).trans (cut_subset_sdiff_edgesIn H.E S)
  have hBeq : expect (condTreeOutside H μ S) (fun T => ((H.polyB S ∩ T).card : ℝ)) =
      expect (condTree H μ S) (fun T => ((H.polyB S ∩ T).card : ℝ)) :=
    expect_card_inter_projection hBsub
  have hCeq : expect (condTreeOutside H μ S) (fun T => ((H.polyC S ∩ T).card : ℝ)) =
      expect (condTree H μ S) (fun T => ((H.polyC S ∩ T).card : ℝ)) :=
    expect_card_inter_projection hCsub
  have hBdisj : Disjoint (H.polyB S) (edgesIn H.E S) :=
    (disjoint_cut_edgesIn H.E S).mono_left (H.polyB_subset_cut hS)
  have hCdisj : Disjoint (H.polyC S) (edgesIn H.E S) :=
    (disjoint_cut_edgesIn H.E S).mono_left (H.polyC_subset_cut S)
  have h223B := (lemma_2_23_hierarchy hx₀ hmax hScuts hε2).2 ∅ (H.polyB S) (empty_subset _) hBdisj
  have h223C := (lemma_2_23_hierarchy hx₀ hmax hScuts hε2).2 ∅ (H.polyC S) (empty_subset _) hCdisj
  have hExpB := expect_card_inter_maxEntropy hmax ((H.polyB_subset_cut hS).trans (cut_subset H.E S))
  have hExpC := expect_card_inter_maxEntropy hmax ((H.polyC_subset_cut S).trans (cut_subset H.E S))
  have hsum_cut : ∑ e ∈ cut H.E S, x₀ e =
      (∑ e ∈ H.polyA S, x₀ e) + (∑ e ∈ H.polyB S, x₀ e) + ∑ e ∈ H.polyC S, x₀ e := by
    rw [H.cut_eq_polyA_union_polyB_union_polyC hS,
      sum_union (disjoint_union_left.mpr ⟨H.disjoint_polyA_polyC S, H.disjoint_polyB_polyC S⟩),
      sum_union (H.disjoint_polyA_polyB hS)]
  have hA_lo : 1 - ε_η ≤ ∑ e ∈ H.polyA S, x₀ e := H.polyA_weight_ge hS
  have hB_lo : 1 - ε_η ≤ ∑ e ∈ H.polyB S, x₀ e := H.polyB_weight_ge hS
  have hcut_hi : ∑ e ∈ cut H.E S, x₀ e ≤ 2 + ε_η := H.nearMinCut S hScuts
  change expect (condTreeOutside H μ S) (fun T => ((H.polyB S ∩ T).card : ℝ)) ≤
      expect (condTreeOutsideC0 H μ S) (fun T => ((H.polyB S ∩ T).card : ℝ)) ∧
    expect (condTreeOutsideC0 H μ S) (fun T => ((H.polyB S ∩ T).card : ℝ)) ≤
      expect (condTreeOutside H μ S) (fun T => ((H.polyB S ∩ T).card : ℝ)) +
        expect (condTreeOutside H μ S) (fun T => ((H.polyC S ∩ T).card : ℝ)) at h12
  constructor
  · linarith only [h12.1, hBeq, h223B.2.1, hExpB, hB_lo, hε_nn]
  · linarith only [h12.2, hBeq, hCeq, h223B.2.2, h223C.2.2, hExpB, hExpC, hsum_cut, hA_lo, hcut_hi]

/-- Existence of a randomized event satisfying `MaxFlowInnerSpec H μ S`, obtained from
Proposition 5.6 (`proposition_5_6`) with all cited interfaces discharged. -/
theorem exists_maxFlowInnerSpec (hx₀ : IsHeldKarpFeasible x₀)
    (hmax : IsMaxEntropyDist H.E x₀ μ) (hS : S ∈ H.polygonCuts) (hε : 660 * ε_η < epsM) :
    ∃ a, MaxFlowInnerSpec H μ S a := by
  have hε1 : ε_η < 1 := by
    have : epsM = 1 / 4000 := rfl
    linarith only [hε, this]
  have hζ_lo : 330 * (2 * ε_η) < epsM := by linarith only [hε]
  have hζ_hi : epsM < 2 / 1000 := by unfold epsM; norm_num
  have hA := expect_polyA_condTreeOutsideC0_bounds hx₀ hmax hS hε1
  have hB := expect_polyB_condTreeOutsideC0_bounds hx₀ hmax hS hε1
  exact proposition_5_6
    srClosedCondOut srNegativelyAssociated srClosedProjection srClosedTruncation
    theorem_2_10 srRankSeqLogConcave srRankSeqBernoulliSum theorem_2_15 hoeffding_theorem_4
    (isProbMeasure_condTreeOutsideC0 hx₀ hmax hS hε1)
    (isStronglyRayleigh_condTreeOutsideC0 hx₀ hmax hS hε1)
    (isHomogeneous_condTreeOutsideC0 hx₀ hmax hS hε1)
    (H.disjoint_polyA_polyB hS) hζ_lo hζ_hi hA.1 hA.2 hB.1 hB.2

/-- `maxFlowEventInner H μ S` satisfies `MaxFlowInnerSpec H μ S`. -/
theorem maxFlowEventInner_spec (hx₀ : IsHeldKarpFeasible x₀)
    (hmax : IsMaxEntropyDist H.E x₀ μ) (hS : S ∈ H.polygonCuts) (hε : 660 * ε_η < epsM) :
    MaxFlowInnerSpec H μ S (maxFlowEventInner H μ S) := by
  classical
  have hex := exists_maxFlowInnerSpec hx₀ hmax hS hε
  simp only [maxFlowEventInner, hex, ↓reduceDIte]
  exact Classical.choose_spec hex

/-- `maxFlowEventInner H μ S` depends only on `H.E \ edgesIn H.E S`. -/
theorem dependsOn_maxFlowEventInner_outside (hx₀ : IsHeldKarpFeasible x₀)
    (hmax : IsMaxEntropyDist H.E x₀ μ) (hS : S ∈ H.polygonCuts) (hε : 660 * ε_η < epsM) :
    DependsOn (maxFlowEventInner H μ S) (H.E \ edgesIn H.E S) := by
  have hspec := maxFlowEventInner_spec hx₀ hmax hS hε
  have hABsub : H.polyA S ∪ H.polyB S ⊆ H.E \ edgesIn H.E S :=
    union_subset
      ((H.polyA_subset_cut hS).trans (cut_subset_sdiff_edgesIn H.E S))
      ((H.polyB_subset_cut hS).trans (cut_subset_sdiff_edgesIn H.E S))
  exact dependsOn_mono hspec.2.1 hABsub

/-- Probability factorization of the max-flow event `ℰ_S`:
`P_μ[ℰ_S] = P_μ[S is a tree ∧ C_T = 0] * P_{ν_{G/S}}[ℰ_{A,B}]`. -/
theorem randProb_maxFlowEvent_eq (hx₀ : IsHeldKarpFeasible x₀)
    (hmax : IsMaxEntropyDist H.E x₀ μ) (hS : S ∈ H.polygonCuts) (hε : 660 * ε_η < epsM) :
    randProb μ (maxFlowEvent H μ S) =
      prob μ (fun T => IsTreeOn H.E S T ∧ (H.polyC S ∩ T).card = 0) *
        randProb (condTreeOutsideC0 H μ S) (maxFlowEventInner H μ S) := by
  have hε1 : ε_η < 1 := by unfold epsM at hε; linarith only [hε]
  have hScuts : S ∈ H.cuts := H.polygonCuts_subset hS
  have hpos_tree : 0 < prob μ (IsTreeOn H.E S) :=
    prob_isTreeOn_pos hx₀ hmax hScuts (by linarith only [hε1])
  have hpos_tc : 0 < prob μ (fun T => IsTreeOn H.E S T ∧ (H.polyC S ∩ T).card = 0) := by
    have hge := prob_tree_and_polyC_zero_ge hx₀ hmax hS hε1
    unfold epsM at hε
    linarith only [hge, hε]
  have hprob_in : IsProbMeasure (condTreeInside H μ S) :=
    projection_isProbMeasure (cond_isProbMeasure hmax.1.1 hpos_tree) _
  have hsupp_in : IsSupportedOn (condTreeInside H μ S) (edgesIn H.E S) :=
    isSupportedOn_projection _ _
  have hsupp_out : IsSupportedOn (condTreeOutsideC0 H μ S) (H.E \ edgesIn H.E S) :=
    isSupportedOn_cond (isSupportedOn_projection _ _)
  rw [maxFlowEvent, randProb_restrict hpos_tc,
    cond_tree_and_polyC_zero_eq_product hx₀ hmax hS hε1,
    randProb_product_right disjoint_sdiff hprob_in hsupp_in hsupp_out
      (dependsOn_maxFlowEventInner_outside hx₀ hmax hS hε)]

/-- Product decomposition of `{μ | ℰ_S}`:
`condRand μ (maxFlowEvent H μ S) = product ν_S (condRand ν_{G/S} ℰ_{A,B}) E(S) (E \ E(S))`. -/
theorem condRand_maxFlowEvent_eq_product (hx₀ : IsHeldKarpFeasible x₀)
    (hmax : IsMaxEntropyDist H.E x₀ μ) (hS : S ∈ H.polygonCuts) (hε : 660 * ε_η < epsM) :
    condRand μ (maxFlowEvent H μ S) =
      product (condTreeInside H μ S)
        (condRand (condTreeOutsideC0 H μ S) (maxFlowEventInner H μ S))
        (edgesIn H.E S) (H.E \ edgesIn H.E S) := by
  have hε1 : ε_η < 1 := by unfold epsM at hε; linarith only [hε]
  have hScuts : S ∈ H.cuts := H.polygonCuts_subset hS
  have hpos_tree : 0 < prob μ (IsTreeOn H.E S) :=
    prob_isTreeOn_pos hx₀ hmax hScuts (by linarith only [hε1])
  have hpos_tc : 0 < prob μ (fun T => IsTreeOn H.E S T ∧ (H.polyC S ∩ T).card = 0) := by
    have hge := prob_tree_and_polyC_zero_ge hx₀ hmax hS hε1
    unfold epsM at hε
    linarith only [hge, hε]
  have hprob_in : IsProbMeasure (condTreeInside H μ S) :=
    projection_isProbMeasure (cond_isProbMeasure hmax.1.1 hpos_tree) _
  have hsupp_in : IsSupportedOn (condTreeInside H μ S) (edgesIn H.E S) :=
    isSupportedOn_projection _ _
  have hsupp_out : IsSupportedOn (condTreeOutsideC0 H μ S) (H.E \ edgesIn H.E S) :=
    isSupportedOn_cond (isSupportedOn_projection _ _)
  rw [maxFlowEvent, ← condRand_restrict hpos_tc,
    cond_tree_and_polyC_zero_eq_product hx₀ hmax hS hε1,
    condRand_product_right disjoint_sdiff hprob_in hsupp_in hsupp_out
      (dependsOn_maxFlowEventInner_outside hx₀ hmax hS hε)]

/-- Strict positivity of `randProb μ (maxFlowEvent H μ S)`. -/
theorem randProb_maxFlowEvent_pos (hx₀ : IsHeldKarpFeasible x₀)
    (hmax : IsMaxEntropyDist H.E x₀ μ) (hS : S ∈ H.polygonCuts) (hε : 660 * ε_η < epsM) :
    0 < randProb μ (maxFlowEvent H μ S) := by
  rw [randProb_maxFlowEvent_eq hx₀ hmax hS hε]
  have hε1 : ε_η < 1 := by unfold epsM at hε; linarith only [hε]
  have h1 : 0 < prob μ (fun T => IsTreeOn H.E S T ∧ (H.polyC S ∩ T).card = 0) := by
    have hge := prob_tree_and_polyC_zero_ge hx₀ hmax hS hε1
    unfold epsM at hε
    linarith only [hge, hε]
  have h2 : 0 < randProb (condTreeOutsideC0 H μ S) (maxFlowEventInner H μ S) := by
    have hge := (maxFlowEventInner_spec hx₀ hmax hS hε).2.2.1
    have hpos_rhs : 0 < (246 / 10000 : ℝ) * epsM ^ 2 * (1 - epsM / (21 / 10) - 2 * ε_η) := by
      have hfac1 : (0 : ℝ) < (246 / 10000 : ℝ) * epsM ^ 2 := by unfold epsM; norm_num
      have hfac2 : (0 : ℝ) < 1 - epsM / (21 / 10) - 2 * ε_η := by
        unfold epsM at hε ⊢; linarith only [hε]
      exact mul_pos hfac1 hfac2
    linarith only [hge, hpos_rhs]
  exact mul_pos h1 h2

/-- `condRand μ (maxFlowEvent H μ S)` is a probability measure. -/
theorem isProbMeasure_condRand_maxFlowEvent (hx₀ : IsHeldKarpFeasible x₀)
    (hmax : IsMaxEntropyDist H.E x₀ μ) (hS : S ∈ H.polygonCuts) (hε : 660 * ε_η < epsM) :
    IsProbMeasure (condRand μ (maxFlowEvent H μ S)) :=
  isProbMeasure_condRand hmax.1.1 (isRandEvent_maxFlowEvent H μ S)
    (randProb_maxFlowEvent_pos hx₀ hmax hS hε)

/-- Every `T` in the support of `condRand μ (maxFlowEvent H μ S)` is a spanning tree of `H.E` on
which `S` is a tree, `A_T = 1`, `B_T = 1`, and `C_T = 0`. -/
theorem support_condRand_maxFlowEvent (hx₀ : IsHeldKarpFeasible x₀)
    (hmax : IsMaxEntropyDist H.E x₀ μ) (hS : S ∈ H.polygonCuts) (hε : 660 * ε_η < epsM)
    {T : Finset (Sym2 V)} (hT : condRand μ (maxFlowEvent H μ S) T ≠ 0) :
    IsSpanningTree H.E T ∧ IsTreeOn H.E S T ∧
      (H.polyA S ∩ T).card = 1 ∧ (H.polyB S ∩ T).card = 1 ∧ (H.polyC S ∩ T).card = 0 := by
  classical
  have hpos := randProb_maxFlowEvent_pos hx₀ hmax hS hε
  have ⟨hμT, haT⟩ := (condRand_ne_zero_iff hpos T).mp hT
  have hsp : IsSpanningTree H.E T := hmax.1.2 T hμT
  have htc : IsTreeOn H.E S T ∧ (H.polyC S ∩ T).card = 0 := by
    by_contra hnot
    exact haT (by simp only [maxFlowEvent, randEventRestrict, hnot, ↓reduceIte])
  have hinner_ne : maxFlowEventInner H μ S T ≠ 0 := by
    simpa [maxFlowEvent, randEventRestrict, htc] using haT
  -- Restrict to `T₂ = T ∩ (H.E \ edgesIn H.E S)` using the product decomposition.
  have hprod := condRand_maxFlowEvent_eq_product hx₀ hmax hS hε
  rw [hprod] at hT
  simp only [product] at hT
  split_ifs at hT with hsub
  · have hright : condRand (condTreeOutsideC0 H μ S) (maxFlowEventInner H μ S)
        (T ∩ (H.E \ edgesIn H.E S)) ≠ 0 := right_ne_zero_of_mul hT
    have hspec := maxFlowEventInner_spec hx₀ hmax hS hε
    have hpos_r : 0 < randProb (condTreeOutsideC0 H μ S) (maxFlowEventInner H μ S) := by
      have hge := hspec.2.2.1
      have hfac1 : (0 : ℝ) < (246 / 10000 : ℝ) * epsM ^ 2 := by unfold epsM; norm_num
      have hfac2 : (0 : ℝ) < 1 - epsM / (21 / 10) - 2 * ε_η := by
        unfold epsM at hε ⊢; linarith only [hε]
      linarith only [hge, mul_pos hfac1 hfac2]
    have ⟨hνGS_ne, haGS_ne⟩ := (condRand_ne_zero_iff hpos_r _).mp hright
    have ⟨hA1, hB1⟩ := hspec.2.2.2.2.1 _ hνGS_ne haGS_ne
    have hAsub : H.polyA S ⊆ H.E \ edgesIn H.E S :=
      (H.polyA_subset_cut hS).trans (cut_subset_sdiff_edgesIn H.E S)
    have hBsub : H.polyB S ⊆ H.E \ edgesIn H.E S :=
      (H.polyB_subset_cut hS).trans (cut_subset_sdiff_edgesIn H.E S)
    have hAeq : H.polyA S ∩ (T ∩ (H.E \ edgesIn H.E S)) = H.polyA S ∩ T := by
      rw [inter_comm T, ← inter_assoc, inter_eq_left.mpr hAsub]
    have hBeq : H.polyB S ∩ (T ∩ (H.E \ edgesIn H.E S)) = H.polyB S ∩ T := by
      rw [inter_comm T, ← inter_assoc, inter_eq_left.mpr hBsub]
    rw [hAeq] at hA1
    rw [hBeq] at hB1
    exact ⟨hsp, htc.1, hA1, hB1, htc.2⟩
  · exact absurd rfl hT

end Setup

end MetricTSP

end
