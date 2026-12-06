module

public import MetricTSP.Basic.Graph
public import MetricTSP.Basic.Measures
public import MetricTSP.Basic.SpanningTrees
public import MetricTSP.Cited.StronglyRayleigh
public import MetricTSP.Cited.MaxEntropy
public import MetricTSP.Prelim.StronglyRayleigh
public import MetricTSP.Prelim.WPath

import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Random spanning trees (Section 2.6): Lemma 2.27 (`lem:crossingcorrelation`)

This file proves **Lemma 2.27** (`lem:crossingcorrelation`, `preliminaries.tex:654-694`):
for a strongly Rayleigh spanning tree distribution `μ` on a loopless graph `(V, E)`, distinct
vertices `u, v, w`, and edges `e = (u, v), f = (v, w) ∈ E` with `|P_μ[e] - 1/2| < ε`,
`|P_μ[f] - 1/2| < ε`, and `ε < 1/1000`,
`E_μ[W_T | e ∉ T] + E_μ[U_T | f ∉ T] ≤ E_μ[W_T + U_T] + 0.81`,
where `U = δ(u) \ {e}` and `W = δ(w) \ {f}`.

`lemma_2_27_maxEntropy` specializes this to a maximum entropy distribution `μ` via `MaxEntropyIsSR`.
-/

public section

namespace MetricTSP

open Finset
/-- Path exclusivity in a tree (Section 2.6, `preliminaries.tex:679`): for distinct vertices
`u, v, w` in a spanning tree `T`, it cannot be that both `w ∈ P_{u,v}(T)` and `u ∈ P_{v,w}(T)`. -/
private theorem not_both_onTreePath {V : Type*} [Fintype V] [DecidableEq V]
    {E T : Finset (Sym2 V)} {u v w : V}
    (hT : IsSpanningTree E T) (huv : u ≠ v) (hvw : v ≠ w) (huw : u ≠ w) :
    ¬ (onTreePath T u v w ∧ onTreePath T v w u) := by
  classical
  rintro ⟨⟨p₁, hp₁, hw₁⟩, ⟨p₂, hp₂, hu₂⟩⟩
  let q := (p₁.dropUntil w hw₁).reverse
  have hq_path : q.IsPath := (hp₁.dropUntil hw₁).reverse
  have hu_not_drop : u ∉ (p₁.dropUntil w hw₁).support := by
    have hnd : p₁.support.Nodup := hp₁.support_nodup
    intro hu_in
    have hu_not_tail : u ∉ p₁.support.tail := by
      cases hs : p₁.support with
      | nil => exact absurd hs (SimpleGraph.Walk.support_ne_nil p₁)
      | cons a l =>
        have ha : a = u := by
          have := SimpleGraph.Walk.head_support p₁
          simp only [hs, List.head_cons] at this; exact this
        subst ha
        rw [hs] at hnd
        exact (List.nodup_cons.mp hnd).1
    -- `p₁.support = (p₁.takeUntil w hw₁).support ++ (p₁.dropUntil w hw₁).support.tail`,
    -- and `w = head (dropUntil.support) ≠ u`.
    have hdrop_cons : (p₁.dropUntil w hw₁).support = w :: (p₁.dropUntil w hw₁).support.tail := by
      cases hd : (p₁.dropUntil w hw₁).support with
      | nil => exact absurd hd (SimpleGraph.Walk.support_ne_nil _)
      | cons b t =>
        have hb : b = w := by
          have := SimpleGraph.Walk.head_support (p₁.dropUntil w hw₁)
          simp only [hd, List.head_cons] at this; exact this
        rw [hb]; rfl
    rw [hdrop_cons, List.mem_cons] at hu_in
    rcases hu_in with rfl | hu_dtail
    · exact huw rfl
    · apply hu_not_tail
      have hsup_eq : p₁.support =
          (p₁.takeUntil w hw₁).support ++ (p₁.dropUntil w hw₁).support.tail := by
        have h := congr_arg SimpleGraph.Walk.support (SimpleGraph.Walk.take_spec p₁ hw₁).symm
        rw [SimpleGraph.Walk.support_append] at h
        exact h
      rw [hsup_eq]
      cases ht : (p₁.takeUntil w hw₁).support with
      | nil => exact absurd ht (SimpleGraph.Walk.support_ne_nil _)
      | cons a l =>
        simp only [List.cons_append, List.tail_cons, List.mem_append]
        exact Or.inr hu_dtail
  have hu_not_q : u ∉ q.support := by
    simp only [q, SimpleGraph.Walk.support_reverse, List.mem_reverse]
    exact hu_not_drop
  have hq_eq_p₂ : q = p₂ :=
    ((SimpleGraph.isTree_iff_existsUnique_path.mp hT.2).2 v w).unique hq_path hp₂
  exact hu_not_q (hq_eq_p₂ ▸ hu₂)

/-- **Lemma 2.27** (`lem:crossingcorrelation`, `preliminaries.tex:654-694`):
For a strongly Rayleigh spanning tree distribution `μ` on a loopless graph `(V, E)`, distinct
vertices `u, v, w : V`, edges `e = (u, v) ∈ E` and `f = (v, w) ∈ E` with
`|P_μ[e] - 1/2| < ε`, `|P_μ[f] - 1/2| < ε`, and `ε < 1/1000`:
`E_μ[W_T | e ∉ T] + E_μ[U_T | f ∉ T] ≤ E_μ[W_T + U_T] + 0.81`,
where `U = δ(u) \ {e}` and `W = δ(w) \ {f}`.

Departure from the paper: (1) Like Lemma 2.26, we weaken `IsLambdaUniform` to
`IsSpanningTreeDist ∧ IsStronglyRayleigh` so it applies directly to the maximum entropy
distribution `μ` (see `corrections/paper.md`, "Theorem 1.1, the distribution `μ_{λ*}` on the
boundary"). (2) We make the implicit distinctness hypothesis `u ≠ w` explicit. (3) The proof splits
on `min(P[f | e ∉ T], P[e | f ∉ T]) ≤ 0.6` instead of `P[f | e ∉ T] ≤ 0.6` (`preliminaries.tex:691`),
since `P[f | e ∉ T] ≥ 0.6` does not imply `P[e | f ∉ T] ≥ 0.6` when `P[e] < P[f]`. -/
theorem lemma_2_27 (hProj : SRClosedProjection) (hSD : Theorem_2_10_Statement)
    (hUpDown : Fact_2_11_Statement)
    {V : Type} [Fintype V] [DecidableEq V]
    {E : Finset (Sym2 V)} {μ : Finset (Sym2 V) → ℝ} {u v w : V} {ε : ℝ}
    (hE : ∀ e' ∈ E, ¬ e'.IsDiag)
    (htree : IsSpanningTreeDist E μ) (hSR : IsStronglyRayleigh μ)
    (huv : u ≠ v) (hvw : v ≠ w) (huw : u ≠ w)
    (heE : s(u, v) ∈ E) (hfE : s(v, w) ∈ E)
    (he_marg : |marginal μ s(u, v) - 1 / 2| < ε)
    (hf_marg : |marginal μ s(v, w) - 1 / 2| < ε)
    (hε : ε < 1 / 1000) :
    let e := s(u, v)
    let f := s(v, w)
    let U := (cut E {u}).erase e
    let W := (cut E {w}).erase f
    expect (cond μ fun T => e ∉ T) (fun T => ((W ∩ T).card : ℝ)) +
      expect (cond μ fun T => f ∉ T) (fun T => ((U ∩ T).card : ℝ)) ≤
      expect μ (fun T => ((W ∩ T).card : ℝ)) + expect μ (fun T => ((U ∩ T).card : ℝ)) +
        81 / 100 := by
  classical
  intro e f U W
  have he_bounds : 1 / 2 - ε < marginal μ e ∧ marginal μ e < 1 / 2 + ε := by
    rw [abs_lt] at he_marg; constructor <;> linarith
  have hf_bounds : 1 / 2 - ε < marginal μ f ∧ marginal μ f < 1 / 2 + ε := by
    rw [abs_lt] at hf_marg; constructor <;> linarith
  have hε_pos : 0 < ε := by linarith [he_bounds.1, he_bounds.2]
  have hp_compl : ∀ x : Sym2 V, prob μ (fun T => x ∉ T) = 1 - marginal μ x := fun x => by
    have hsum : marginal μ x + prob μ (fun T => x ∉ T) = 1 := by
      rw [← htree.1.2]
      simp only [marginal, prob, ← sum_add_distrib]
      refine sum_congr rfl fun T _ => by by_cases h : x ∈ T <;> simp [h]
    linarith
  have hpe_out_pos : 0 < prob μ (fun T => e ∉ T) := by rw [hp_compl]; linarith
  have hpf_out_pos : 0 < prob μ (fun T => f ∉ T) := by rw [hp_compl]; linarith
  have hef : e ≠ f := by
    intro h
    simp only [e, f, Sym2.eq_iff] at h
    rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩
    · exact huv rfl
    · exact huw rfl
  -- Step 1: Bound `E[W_T | e ∉ T]` using Lemma 2.26 + Fact 2.11 (negative association).
  have hW_mem_f : f ∈ cut E {w} := by
    simp [f, mem_cut, hfE, hvw]
  have hU_mem_e : e ∈ cut E {u} := by
    simp [e, mem_cut, heE, huv.symm]
  have hW_split : ∀ ν : Finset (Sym2 V) → ℝ,
      expect ν (fun T => ((cut E {w} ∩ T).card : ℝ)) =
        expect ν (fun T => ((W ∩ T).card : ℝ)) + marginal ν f := fun ν => by
    rw [expect_card_inter, expect_card_inter, ← sum_erase_add _ _ hW_mem_f]
  have hU_split : ∀ ν : Finset (Sym2 V) → ℝ,
      expect ν (fun T => ((cut E {u} ∩ T).card : ℝ)) =
        expect ν (fun T => ((U ∩ T).card : ℝ)) + marginal ν e := fun ν => by
    rw [expect_card_inter, expect_card_inter, ← sum_erase_add _ _ hU_mem_e]
  have hcond_eq_le0 : ∀ x : Sym2 V,
      cond μ (fun T => x ∉ T) = cond μ (fun T => ({x} ∩ T).card ≤ 0) := fun x =>
    cond_congr_support fun T _ => by
      simp only [Nat.le_zero, card_eq_zero, eq_empty_iff_forall_notMem, mem_inter, mem_singleton]
      exact ⟨fun hx y hy => hx (hy.1 ▸ hy.2), fun h hx => h x ⟨rfl, hx⟩⟩
  have hprob_eq_le0 : ∀ x : Sym2 V,
      prob μ (fun T => ({x} ∩ T).card ≤ 0) = prob μ (fun T => x ∉ T) := fun x => by
    simp only [prob]
    refine sum_congr rfl fun T _ => ?_
    have hiff : ({x} ∩ T).card ≤ 0 ↔ x ∉ T := by
      simp only [Nat.le_zero, card_eq_zero, eq_empty_iff_forall_notMem, mem_inter, mem_singleton]
      exact ⟨fun h hx => h x ⟨rfl, hx⟩, fun hx y hy => hx (hy.1 ▸ hy.2)⟩
    simp [hiff]
  have hf_up : marginal μ f ≤ marginal (cond μ fun T => e ∉ T) f := by
    rw [hcond_eq_le0 e]
    exact (hUpDown (Sym2 V) μ {e} f 0 htree.1 hSR).2.1
      (by simp [Ne.symm hef]) (by rw [hprob_eq_le0]; exact hpe_out_pos)
  have he_up : marginal μ e ≤ marginal (cond μ fun T => f ∉ T) e := by
    rw [hcond_eq_le0 f]
    exact (hUpDown (Sym2 V) μ {f} e 0 htree.1 hSR).2.1
      (by simp [hef]) (by rw [hprob_eq_le0]; exact hpf_out_pos)
  -- Check both cases of `min(P[f | e ∉ T], P[e | f ∉ T]) ≤ 3/5`.
  let α₁ := marginal (cond μ fun T => e ∉ T) f
  let α₂ := marginal (cond μ fun T => f ∉ T) e
  by_cases hcase : α₁ ≤ 3 / 5 ∨ α₂ ≤ 3 / 5
  · -- Case 1: at least one conditional marginal is `≤ 3/5`. Use Lemma 2.26 + path exclusivity.
    have h226_W := lemma_2_26 hProj hSD hE htree hSR heE huw.symm hvw.symm hpe_out_pos
    have h226_U := lemma_2_26 hProj hSD hE htree hSR (by rw [Sym2.eq_swap]; exact hfE)
      huw huv (by simpa only [f, Sym2.eq_swap] using hpf_out_pos)
    dsimp only at h226_W h226_U
    rw [hW_split, hW_split] at h226_W
    rw [hU_split, hU_split] at h226_U
    have hcond_prob_mul : ∀ (Q R : Finset (Sym2 V) → Prop), 0 < prob μ R →
        prob (cond μ R) Q * prob μ R = prob μ (fun T => Q T ∧ R T) := fun Q R hR => by
      simp only [prob, cond, sum_mul]
      refine sum_congr rfl fun T _ => ?_
      by_cases hQ : Q T <;> by_cases hRT : R T
      · simp only [hQ, hRT, and_self, ↓reduceIte]
        exact div_mul_cancel₀ _ hR.ne'
      · simp [hQ, hRT]
      · simp [hQ, hRT]
      · simp [hQ, hRT]
    have hprob_le_one : ∀ (Q R : Finset (Sym2 V) → Prop), 0 < prob μ R →
        prob (cond μ R) Q ≤ 1 := fun Q R hR => by
      have hν := cond_isProbMeasure htree.1 hR
      rw [← hν.2]
      refine sum_le_sum fun T _ => by split_ifs <;> [exact le_rfl; exact hν.1 T]
    have hprob_nn : ∀ (Q R : Finset (Sym2 V) → Prop), 0 < prob μ R →
        0 ≤ prob (cond μ R) Q := fun Q R hR => by
      have hν := cond_isProbMeasure htree.1 hR
      exact sum_nonneg fun T _ => by split_ifs <;> [exact hν.1 T; exact le_rfl]
    have hW_step :
        expect (cond μ fun T => e ∉ T) (fun T => ((W ∩ T).card : ℝ)) ≤
          expect μ (fun T => ((W ∩ T).card : ℝ)) +
            prob μ (fun T => onTreePath T u v w ∧ e ∉ T) + 2 * ε := by
      have h1 : prob (cond μ fun T => e ∉ T) (fun T => onTreePath T u v w) * marginal μ e ≤
          prob μ (fun T => onTreePath T u v w ∧ e ∉ T) + 2 * ε := by
        rw [← hcond_prob_mul (fun T => onTreePath T u v w) (fun T => e ∉ T) hpe_out_pos]
        have hdiff : marginal μ e - prob μ (fun T => e ∉ T) ≤ 2 * ε := by
          rw [hp_compl]; linarith [he_bounds.2]
        have hle1 := hprob_le_one (fun T => onTreePath T u v w) (fun T => e ∉ T) hpe_out_pos
        have hnn := hprob_nn (fun T => onTreePath T u v w) (fun T => e ∉ T) hpe_out_pos
        nlinarith
      linarith
    have hU_step :
        expect (cond μ fun T => f ∉ T) (fun T => ((U ∩ T).card : ℝ)) ≤
          expect μ (fun T => ((U ∩ T).card : ℝ)) +
            prob μ (fun T => onTreePath T v w u ∧ f ∉ T) + 2 * ε := by
      have hswap : ∀ T, onTreePath T w v u ↔ onTreePath T v w u := fun T =>
        ⟨fun ⟨p, hp, hu⟩ => ⟨p.reverse, hp.reverse, by simpa using hu⟩,
         fun ⟨p, hp, hu⟩ => ⟨p.reverse, hp.reverse, by simpa using hu⟩⟩
      have heq_f : s(w, v) = f := Sym2.eq_swap
      have h226_U' : expect (cond μ fun T => f ∉ T) (fun T => ((U ∩ T).card : ℝ)) +
            marginal (cond μ fun T => f ∉ T) e ≤
          expect μ (fun T => ((U ∩ T).card : ℝ)) + marginal μ e +
            prob (cond μ fun T => f ∉ T) (fun T => onTreePath T v w u) * marginal μ f := by
        have hpeq : prob (cond μ fun T => f ∉ T) (fun T => onTreePath T w v u) =
            prob (cond μ fun T => f ∉ T) (fun T => onTreePath T v w u) := by
          simp only [prob]
          exact sum_congr rfl fun T _ => by simp [hswap T]
        rw [heq_f, hpeq] at h226_U
        exact h226_U
      have h1 : prob (cond μ fun T => f ∉ T) (fun T => onTreePath T v w u) * marginal μ f ≤
          prob μ (fun T => onTreePath T v w u ∧ f ∉ T) + 2 * ε := by
        rw [← hcond_prob_mul (fun T => onTreePath T v w u) (fun T => f ∉ T) hpf_out_pos]
        have hdiff : marginal μ f - prob μ (fun T => f ∉ T) ≤ 2 * ε := by
          rw [hp_compl]; linarith [hf_bounds.2]
        have hle1 := hprob_le_one (fun T => onTreePath T v w u) (fun T => f ∉ T) hpf_out_pos
        have hnn := hprob_nn (fun T => onTreePath T v w u) (fun T => f ∉ T) hpf_out_pos
        nlinarith
      linarith
    -- Path exclusivity bound: `P[w ∈ P_{u,v} ∧ e ∉ T] + P[u ∈ P_{v,w} ∧ f ∉ T] ≤ 1 - P[e ∈ T ∧ f ∈ T]`.
    have hexcl :
        prob μ (fun T => onTreePath T u v w ∧ e ∉ T) +
          prob μ (fun T => onTreePath T v w u ∧ f ∉ T) ≤
        1 - prob μ (fun T => e ∈ T ∧ f ∈ T) := by
      have hpt : ∀ T : Finset (Sym2 V),
          (if onTreePath T u v w ∧ e ∉ T then μ T else 0) +
            (if onTreePath T v w u ∧ f ∉ T then μ T else 0) ≤
          μ T - if e ∈ T ∧ f ∈ T then μ T else 0 := by
        intro T
        by_cases hμT : μ T = 0
        · simp [hμT]
        · have hnn : 0 ≤ μ T := htree.1.1 T
          have hnotboth := not_both_onTreePath (htree.2 T hμT) huv hvw huw
          by_cases heT : e ∈ T <;> by_cases hfT : f ∈ T
          · simp [heT, hfT]
          · by_cases h2 : onTreePath T v w u <;> simp [heT, hfT, h2, hnn]
          · by_cases h1 : onTreePath T u v w <;> simp [heT, hfT, h1, hnn]
          · by_cases h1 : onTreePath T u v w <;> by_cases h2 : onTreePath T v w u
            · exact absurd ⟨h1, h2⟩ hnotboth
            · simp [heT, hfT, h1, h2]
            · simp [heT, hfT, h1, h2]
            · simp [heT, hfT, h1, h2, hnn]
      have hsum := sum_le_sum fun T (_ : T ∈ univ) => hpt T
      rw [sum_add_distrib, sum_sub_distrib, htree.1.2] at hsum
      simp only [prob]
      convert hsum using 2 <;> exact sum_congr rfl fun T _ => by split_ifs <;> rfl
    -- Lower-bound `P[e ∈ T ∧ f ∈ T] ≥ 1/5 - (8/5) ε`.
    have hjoint : 1 / 5 - 8 / 5 * ε ≤ prob μ (fun T => e ∈ T ∧ f ∈ T) := by
      rcases hcase with hα₁ | hα₂
      · have hsplit : prob μ (fun T => e ∈ T ∧ f ∈ T) =
            marginal μ f - prob μ (fun T => f ∈ T ∧ e ∉ T) := by
          have h1 : prob μ (fun T => e ∈ T ∧ f ∈ T) + prob μ (fun T => f ∈ T ∧ e ∉ T) =
              marginal μ f := by
            simp only [marginal, prob, ← sum_add_distrib]
            refine sum_congr rfl fun T _ => by by_cases h1 : e ∈ T <;> by_cases h2 : f ∈ T <;> simp [h1, h2]
          linarith
        have hmul : prob μ (fun T => f ∈ T ∧ e ∉ T) = α₁ * prob μ (fun T => e ∉ T) :=
          (hcond_prob_mul (fun T => f ∈ T) (fun T => e ∉ T) hpe_out_pos).symm
        rw [hsplit, hmul, hp_compl e]
        nlinarith [he_bounds.1, hf_bounds.1]
      · have hsplit : prob μ (fun T => e ∈ T ∧ f ∈ T) =
            marginal μ e - prob μ (fun T => e ∈ T ∧ f ∉ T) := by
          have h1 : prob μ (fun T => e ∈ T ∧ f ∈ T) + prob μ (fun T => e ∈ T ∧ f ∉ T) =
              marginal μ e := by
            simp only [marginal, prob, ← sum_add_distrib]
            refine sum_congr rfl fun T _ => by by_cases h1 : e ∈ T <;> by_cases h2 : f ∈ T <;> simp [h1, h2]
          linarith
        have hmul : prob μ (fun T => e ∈ T ∧ f ∉ T) = α₂ * prob μ (fun T => f ∉ T) :=
          (hcond_prob_mul (fun T => e ∈ T) (fun T => f ∉ T) hpf_out_pos).symm
        rw [hsplit, hmul, hp_compl f]
        nlinarith [he_bounds.1, hf_bounds.1]
    linarith
  · -- Case 2: both `α₁ > 3/5` and `α₂ > 3/5`. Apply Fact 2.12 (`fact:e0`) directly.
    push Not at hcase
    rcases hcase with ⟨hα₁, hα₂⟩
    have hhom := isSpanningTreeDist_isHomogeneous hE htree
    have hcond_eq0 : ∀ x : Sym2 V,
        cond μ (fun T => x ∉ T) = cond μ (fun T => ({x} ∩ T).card = 0) := fun x =>
      cond_congr_support fun T _ => by
        simp only [card_eq_zero, eq_empty_iff_forall_notMem, mem_inter, mem_singleton]
        exact ⟨fun hx y hy => hx (hy.1 ▸ hy.2), fun h hx => h x ⟨rfl, hx⟩⟩
    have hprob_eq0 : ∀ x : Sym2 V,
        prob μ (fun T => ({x} ∩ T).card = 0) = prob μ (fun T => x ∉ T) := fun x => by
      simp only [prob]
      refine sum_congr rfl fun T _ => ?_
      have hiff : ({x} ∩ T).card = 0 ↔ x ∉ T := by
        simp only [card_eq_zero, eq_empty_iff_forall_notMem, mem_inter, mem_singleton]
        exact ⟨fun h hx => h x ⟨rfl, hx⟩, fun hx y hy => hx (hy.1 ▸ hy.2)⟩
      simp [hiff]
    have he_not_cutW : e ∉ cut E {w} := by
      simp only [e, mem_cut, mem_singleton]
      rintro ⟨_, ⟨rfl, _⟩ | ⟨rfl, _⟩⟩
      · exact huw rfl
      · exact hvw.symm rfl
    have hf_not_cutU : f ∉ cut E {u} := by
      simp only [f, mem_cut, mem_singleton]
      rintro ⟨_, ⟨rfl, _⟩ | ⟨rfl, _⟩⟩
      · exact huv.symm rfl
      · exact huw.symm rfl
    have h12_W := (fact_2_12_zero hUpDown htree.1 hSR hhom
      (disjoint_singleton_left.mpr he_not_cutW) (by rw [hprob_eq0]; exact hpe_out_pos)).2
    have h12_U := (fact_2_12_zero hUpDown htree.1 hSR hhom
      (disjoint_singleton_left.mpr hf_not_cutU) (by rw [hprob_eq0]; exact hpf_out_pos)).2
    have hEe : expect μ (fun T => (({e} ∩ T).card : ℝ)) = marginal μ e := by
      rw [expect_card_inter, sum_singleton]
    have hEf : expect μ (fun T => (({f} ∩ T).card : ℝ)) = marginal μ f := by
      rw [expect_card_inter, sum_singleton]
    rw [← hcond_eq0 e, hW_split, hW_split, hEe] at h12_W
    rw [← hcond_eq0 f, hU_split, hU_split, hEf] at h12_U
    change expect (cond μ fun T => e ∉ T) (fun T => ((W ∩ T).card : ℝ)) + α₁ ≤
      expect μ (fun T => ((W ∩ T).card : ℝ)) + marginal μ f + marginal μ e at h12_W
    change expect (cond μ fun T => f ∉ T) (fun T => ((U ∩ T).card : ℝ)) + α₂ ≤
      expect μ (fun T => ((U ∩ T).card : ℝ)) + marginal μ e + marginal μ f at h12_U
    linarith

/-- Corollary of Lemma 2.27 (`lem:crossingcorrelation`) for the maximum-entropy distribution `μ`
with marginals `x`. -/
theorem lemma_2_27_maxEntropy (hMaxSR : MaxEntropyIsSR)
    (hProj : SRClosedProjection) (hSD : Theorem_2_10_Statement)
    (hUpDown : Fact_2_11_Statement)
    {V : Type} [Fintype V] [DecidableEq V]
    {E : Finset (Sym2 V)} {x : Sym2 V → ℝ} {μ : Finset (Sym2 V) → ℝ} {u v w : V} {ε : ℝ}
    (hE : ∀ e' ∈ E, ¬ e'.IsDiag)
    (hmax : IsMaxEntropyDist E x μ)
    (huv : u ≠ v) (hvw : v ≠ w) (huw : u ≠ w)
    (heE : s(u, v) ∈ E) (hfE : s(v, w) ∈ E)
    (he_marg : |marginal μ s(u, v) - 1 / 2| < ε)
    (hf_marg : |marginal μ s(v, w) - 1 / 2| < ε)
    (hε : ε < 1 / 1000) :
    let e := s(u, v)
    let f := s(v, w)
    let U := (cut E {u}).erase e
    let W := (cut E {w}).erase f
    expect (cond μ fun T => e ∉ T) (fun T => ((W ∩ T).card : ℝ)) +
      expect (cond μ fun T => f ∉ T) (fun T => ((U ∩ T).card : ℝ)) ≤
      expect μ (fun T => ((W ∩ T).card : ℝ)) + expect μ (fun T => ((U ∩ T).card : ℝ)) +
        81 / 100 :=
  lemma_2_27 hProj hSD hUpDown hE hmax.1 (hMaxSR V E x μ hE hmax) huv hvw huw heE hfE
    he_marg hf_marg hε

end MetricTSP
