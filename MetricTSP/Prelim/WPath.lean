module

public import MetricTSP.Basic.Graph
public import MetricTSP.Basic.Measures
public import MetricTSP.Basic.SpanningTrees
public import MetricTSP.Cited.StronglyRayleigh
public import MetricTSP.Cited.MaxEntropy
public import MetricTSP.Prelim.StronglyRayleigh

import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Random spanning trees (Section 2.6): Lemma 2.26 (`lem:wpath`)

This file defines `onTreePath T u v w` ("`w ∈ P_{u,v}(T)`") and proves **Lemma 2.26**
(`lem:wpath`, `preliminaries.tex:598-632`): for any strongly Rayleigh spanning tree distribution
`μ` on a loopless graph `(V, E)`, edge `e = (u, v) ∈ E` with `P_μ[e ∉ T] > 0`, and vertex
`w ≠ u, v`,
`E_μ[W_T | e ∉ T] ≤ E_μ[W_T] + P_μ[w ∈ P_{u,v} | e ∉ T] · P_μ[e ∈ T]`,
where `W_T = |T ∩ δ(w)|`.

`lemma_2_26_maxEntropy` specializes this to a maximum entropy distribution `μ` via `MaxEntropyIsSR`.
-/

@[expose] public section

namespace MetricTSP

open Finset
/-! ### Section 2.6: Lemma 2.26 (`lem:wpath`) and Lemma 2.27 (`lem:crossingcorrelation`) -/

/-- `w` lies on a simple path from `u` to `v` in the graph with edge set `T` (which is the unique
`u`-`v` path when `T` is a spanning tree; Section 2.6, `preliminaries.tex:602`). -/
def onTreePath {V : Type*} [DecidableEq V] (T : Finset (Sym2 V)) (u v w : V) : Prop :=
  ∃ p : (SimpleGraph.fromEdgeSet (T : Set (Sym2 V))).Walk u v, p.IsPath ∧ w ∈ p.support

/-- Exchange path property used in Lemma 2.26 (`preliminaries.tex:608, 631`):
if `T_in ∪ {e}` (`e = s(u, v)`) and `T_out = insert f T_in` are spanning trees with `e ∉ T_out`
and `f ∉ T_in`, then `f` lies on the unique `u`-`v` path in `T_out`. Consequently, for any
`w ≠ u, v`, `|δ(w) ∩ T_out| ≤ |δ(w) ∩ T_in| + 1`, with equality `|δ(w) ∩ T_out| = |δ(w) ∩ T_in|`
whenever `w` is not on the `u`-`v` path in `T_out`. -/
private theorem exchange_edge_on_path {V : Type*} [Fintype V] [DecidableEq V]
    {E T_in T_out : Finset (Sym2 V)} {u v w : V}
    (hE : ∀ e' ∈ E, ¬ e'.IsDiag)
    (heE : s(u, v) ∈ E) (hwu : w ≠ u) (hwv : w ≠ v)
    (hsub : T_in ⊆ T_out) (hcard1 : (T_out \ T_in).card = 1)
    (he_not_out : s(u, v) ∉ T_out)
    (hTin : IsSpanningTree E (insert s(u, v) T_in))
    (hTout : IsSpanningTree E T_out) :
    (cut E {w} ∩ T_out).card ≤ (cut E {w} ∩ T_in).card + 1 ∧
    (¬ onTreePath T_out u v w → (cut E {w} ∩ T_out).card = (cut E {w} ∩ T_in).card) := by
  classical
  obtain ⟨f, hf_eq⟩ := card_eq_one.mp hcard1
  have hf_mem : f ∈ T_out \ T_in := by rw [hf_eq]; exact mem_singleton_self f
  have hf_out : f ∈ T_out := (mem_sdiff.mp hf_mem).1
  have hf_not_in : f ∉ T_in := (mem_sdiff.mp hf_mem).2
  have hTout_eq : T_out = insert f T_in := by
    ext e'
    simp only [mem_insert]
    constructor
    · intro h
      by_cases h' : e' ∈ T_in
      · exact Or.inr h'
      · left
        have hs : e' ∈ T_out \ T_in := mem_sdiff.mpr ⟨h, h'⟩
        rw [hf_eq] at hs
        exact mem_singleton.mp hs
    · rintro (rfl | h)
      · exact hf_out
      · exact hsub h
  have hle1 : (cut E {w} ∩ T_out).card ≤ (cut E {w} ∩ T_in).card + 1 := by
    rw [hTout_eq]
    by_cases hfw : f ∈ cut E {w}
    · have h1 : cut E {w} ∩ insert f T_in = insert f (cut E {w} ∩ T_in) := by
        ext x; simp only [mem_inter, mem_insert]; constructor
        · rintro ⟨hx1, rfl | hx2⟩; exact Or.inl rfl; exact Or.inr ⟨hx1, hx2⟩
        · rintro (rfl | ⟨hx1, hx2⟩); exact ⟨hfw, Or.inl rfl⟩; exact ⟨hx1, Or.inr hx2⟩
      rw [h1, card_insert_of_notMem (fun h => hf_not_in (mem_inter.mp h).2)]
    · have h1 : cut E {w} ∩ insert f T_in = cut E {w} ∩ T_in := by
        ext x; simp only [mem_inter, mem_insert]; constructor
        · rintro ⟨hx1, rfl | hx2⟩; exact absurd hx1 hfw; exact ⟨hx1, hx2⟩
        · rintro ⟨hx1, hx2⟩; exact ⟨hx1, Or.inr hx2⟩
      rw [h1]
      omega
  refine ⟨hle1, fun hnotpath => ?_⟩
  -- Obtain the unique `u`-`v` path `p` in `T_out`.
  let G_out := SimpleGraph.fromEdgeSet (T_out : Set (Sym2 V))
  let G_in := SimpleGraph.fromEdgeSet ((insert s(u, v) T_in : Finset (Sym2 V)) : Set (Sym2 V))
  obtain ⟨p, hp⟩ := hTout.2.1.exists_isPath u v
  -- Show `f ∈ p.edges`.
  have hf_edges : f ∈ p.edges := by
    by_contra hf_not_p
    -- Lift `p` into `G_in` (every edge of `p` is in `T_out \ {f} = T_in ⊆ insert e T_in`).
    have hlift : ∀ {a b : V} (q : G_out.Walk a b), f ∉ q.edges →
        ∃ q' : G_in.Walk a b, q'.support = q.support ∧ s(u, v) ∉ q'.edges := by
      intro a b q
      induction q with
      | nil => intro _; exact ⟨.nil, rfl, by simp⟩
      | @cons a b c hadj q ih =>
        intro hnotf
        simp only [SimpleGraph.Walk.edges_cons, List.mem_cons, not_or] at hnotf
        have hmem_out : s(a, b) ∈ T_out := hadj.1
        rw [hTout_eq, mem_insert] at hmem_out
        have hmem_in : s(a, b) ∈ T_in := by
          rcases hmem_out with hEq | hIn
          · exact absurd hEq.symm hnotf.1
          · exact hIn
        have hadj_in : G_in.Adj a b := ⟨mem_insert_of_mem hmem_in, hadj.2⟩
        obtain ⟨q', hsup', he_not'⟩ := ih hnotf.2
        refine ⟨.cons hadj_in q', ?_, ?_⟩
        · simp [hsup']
        · simp only [SimpleGraph.Walk.edges_cons, List.mem_cons, not_or]
          exact ⟨fun h => he_not_out (h ▸ hsub hmem_in), he_not'⟩
    obtain ⟨p', hp'_sup, he_not_p'⟩ := hlift p hf_not_p
    have hp'_path : p'.IsPath := by
      rw [SimpleGraph.Walk.isPath_def, hp'_sup]
      exact hp.support_nodup
    have huv : u ≠ v := fun h => hE s(u, v) heE (by simp [h])
    let pe : G_in.Walk u v := .cons ⟨mem_insert_self _ _, huv⟩ .nil
    have hpe_path : pe.IsPath := by
      rw [SimpleGraph.Walk.isPath_def]
      change [u, v].Nodup
      simp [huv]
    have hpeq : p' = pe :=
      ((SimpleGraph.isTree_iff_existsUnique_path.mp hTin.2).2 u v).unique hp'_path hpe_path
    apply he_not_p'
    rw [hpeq]
    exact List.mem_cons_self
  -- Since `f ∈ p.edges` and `w ∉ p.support`, `w ∉ f`, hence `f ∉ cut E {w}`.
  have hw_not_sup : w ∉ p.support := fun hmem => hnotpath ⟨p, hp, hmem⟩
  have hfw : f ∉ cut E {w} := by
    induction f using Sym2.ind with
    | _ a b =>
      intro hmem
      have ha : a ∈ p.support := SimpleGraph.Walk.fst_mem_support_of_mem_edges p hf_edges
      have hb : b ∈ p.support := SimpleGraph.Walk.snd_mem_support_of_mem_edges p hf_edges
      rw [mem_cut] at hmem
      simp only [mem_singleton] at hmem
      rcases hmem.2 with ⟨rfl, _⟩ | ⟨rfl, _⟩
      · exact hw_not_sup ha
      · exact hw_not_sup hb
  rw [hTout_eq]
  have h1 : cut E {w} ∩ insert f T_in = cut E {w} ∩ T_in := by
    ext x; simp only [mem_inter, mem_insert]; constructor
    · rintro ⟨hx1, rfl | hx2⟩; exact absurd hx1 hfw; exact ⟨hx1, hx2⟩
    · rintro ⟨hx1, hx2⟩; exact ⟨hx1, Or.inr hx2⟩
  rw [h1]

/-- **Lemma 2.26** (`lem:wpath`, `preliminaries.tex:598-632`):
For a strongly Rayleigh spanning tree distribution `μ` on a loopless graph `(V, E)`, an edge
`e = (u, v) ∈ E` with `P_μ[e ∉ T] > 0`, and a vertex `w ≠ u, v`,
`E_μ[W_T | e ∉ T] ≤ E_μ[W_T] + P_μ[w ∈ P_{u,v} | e ∉ T] · P_μ[e ∈ T]`,
where `W_T = |T ∩ δ(w)|`.

Departure from the paper: the paper states Lemma 2.26 for a `λ`-uniform spanning tree distribution
`μ`, but applies it (via Lemma 2.27) to the maximum entropy distribution `μ` on the boundary of
the spanning tree polytope. The paper's proof only uses that `μ` is a strongly Rayleigh spanning
tree distribution, which is our hypothesis here. See `corrections/paper.md`, "Theorem 1.1, the
distribution `μ_{λ*}` on the boundary". -/
theorem lemma_2_26 (hProj : SRClosedProjection) (hSD : Theorem_2_10_Statement)
    {V : Type} [Fintype V] [DecidableEq V]
    {E : Finset (Sym2 V)} {μ : Finset (Sym2 V) → ℝ} {u v w : V}
    (hE : ∀ e' ∈ E, ¬ e'.IsDiag)
    (htree : IsSpanningTreeDist E μ) (hSR : IsStronglyRayleigh μ)
    (heE : s(u, v) ∈ E) (hwu : w ≠ u) (hwv : w ≠ v)
    (hpos_out : 0 < prob μ (fun T => s(u, v) ∉ T)) :
    let W := cut E {w}
    expect (cond μ fun T => s(u, v) ∉ T) (fun T => ((W ∩ T).card : ℝ)) ≤
      expect μ (fun T => ((W ∩ T).card : ℝ)) +
      prob (cond μ fun T => s(u, v) ∉ T) (fun T => onTreePath T u v w) *
        marginal μ s(u, v) := by
  classical
  intro W
  let e := s(u, v)
  let xe := marginal μ e
  -- Handle `xe = 0` separately (then `cond μ (e ∉ T) = μ`).
  by_cases hxe0 : xe = 0
  · have hcond_eq : cond μ (fun T => e ∉ T) = μ := by
      have hp1 : prob μ (fun T => e ∉ T) = 1 := by
        have hsum : marginal μ e + prob μ (fun T => e ∉ T) = 1 := by
          rw [← htree.1.2]
          simp only [marginal, prob, ← sum_add_distrib]
          refine sum_congr rfl fun T _ => by by_cases h : e ∈ T <;> simp [h]
        linarith
      ext T
      simp only [cond, hp1, div_one]
      by_cases h : e ∉ T
      · simp [h]
      · simp only [h, ↓reduceIte]
        have heT : e ∈ T := not_not.mp h
        have hle : μ T ≤ marginal μ e := by
          simp only [marginal, prob]
          have := single_le_sum
            (f := fun S : Finset (Sym2 V) => @ite ℝ (e ∈ S) (Classical.propDecidable _) (μ S) 0)
            (fun S _ => by by_cases hs : e ∈ S <;> simp [hs, htree.1.1 S]) (mem_univ T)
          simpa [heT] using this
        linarith [htree.1.1 T]
    rw [hcond_eq]
    change expect μ (fun T => ((W ∩ T).card : ℝ)) ≤
      expect μ (fun T => ((W ∩ T).card : ℝ)) + _ * xe
    rw [hxe0, mul_zero, add_zero]
  have hxe_nn : 0 ≤ xe := sum_nonneg fun T _ => by split_ifs <;> [exact htree.1.1 T; exact le_rfl]
  have hxe_pos : 0 < xe := lt_of_le_of_ne hxe_nn (Ne.symm hxe0)
  have hxe_compl : prob μ (fun T => e ∉ T) = 1 - xe := by
    have hsum : xe + prob μ (fun T => e ∉ T) = 1 := by
      rw [← htree.1.2]
      simp only [xe, marginal, prob, ← sum_add_distrib]
      refine sum_congr rfl fun T _ => by by_cases h : e ∈ T <;> simp [h]
    linarith
  -- Project `μ` onto `E' = E.erase e`.
  have huv : u ≠ v := fun h => hE e heE (by simp [e, h])
  have hn2 : 2 ≤ Fintype.card V := by
    have hcard : ({u, v} : Finset V).card = 2 := card_pair huv
    exact hcard ▸ card_le_univ _
  let E' := E.erase e
  let μ' := projection μ E'
  have hμ'_prob : IsProbMeasure μ' := projection_isProbMeasure htree.1 E'
  have hμ'_SR : IsStronglyRayleigh μ' := hProj (Sym2 V) μ E' htree.1 hSR
  -- Characterize `T ∩ E'` for spanning trees `T`.
  have hinter_eq : ∀ T, μ T ≠ 0 →
      (e ∈ T → T ∩ E' = T.erase e ∧ (T ∩ E').card = Fintype.card V - 2) ∧
      (e ∉ T → T ∩ E' = T ∧ (T ∩ E').card = Fintype.card V - 1) := by
    intro T hT
    have hTsp := htree.2 T hT
    have hTcard := isSpanningTree_card hE hTsp
    have h1 : T ∩ E' = T.erase e := by
      ext x
      simp only [E', mem_inter, mem_erase]
      exact ⟨fun ⟨hxT, hne, _⟩ => ⟨hne, hxT⟩, fun ⟨hne, hxT⟩ => ⟨hxT, hne, hTsp.1 hxT⟩⟩
    constructor
    · intro heT
      refine ⟨h1, ?_⟩
      rw [h1, card_erase_of_mem heT, hTcard]; omega
    · intro heT
      have h2 : T.erase e = T := erase_eq_of_notMem heT
      rw [h1, h2]
      exact ⟨rfl, hTcard⟩
  -- `rankSeq μ' (n - 2) = xe > 0` and `rankSeq μ' (n - 1) = 1 - xe > 0`.
  have hrank_in : rankSeq μ' (Fintype.card V - 2) = xe := by
    dsimp only [μ', xe]
    rw [rankSeq, prob_projection, marginal]
    simp only [prob]
    refine sum_congr rfl fun T _ => ?_
    by_cases hμT : μ T = 0
    · simp [hμT]
    · by_cases heT : e ∈ T
      · simp [(hinter_eq T hμT).1 heT |>.2, heT]
      · have hne : (T ∩ E').card ≠ Fintype.card V - 2 := by
          rw [(hinter_eq T hμT).2 heT |>.2]; omega
        simp [hne, heT]
  have hrank_out : rankSeq μ' (Fintype.card V - 1) = prob μ (fun T => e ∉ T) := by
    dsimp only [μ']
    rw [rankSeq, prob_projection]
    simp only [prob]
    refine sum_congr rfl fun T _ => ?_
    by_cases hμT : μ T = 0
    · simp [hμT]
    · by_cases heT : e ∈ T
      · have hne : (T ∩ E').card ≠ Fintype.card V - 1 := by
          rw [(hinter_eq T hμT).1 heT |>.2]; omega
        simp [hne, heT]
      · simp [(hinter_eq T hμT).2 heT |>.2, heT]
  have hk_succ : Fintype.card V - 2 + 1 = Fintype.card V - 1 := by omega
  have hrank_in_pos : 0 < rankSeq μ' (Fintype.card V - 2) := hrank_in ▸ hxe_pos
  have hrank_out_pos : 0 < rankSeq μ' (Fintype.card V - 2 + 1) := by
    rw [hk_succ, hrank_out]; exact hpos_out
  -- Apply Theorem 2.10 (`thm:stochDom`) to get the coupling `ρ` between `μ_in` and `μ_out`.
  obtain ⟨ρ, hρ_nn, hρ_in, hρ_out, hρ_sub⟩ :=
    hSD (Sym2 V) μ' (Fintype.card V - 2) hμ'_prob hμ'_SR hrank_in_pos hrank_out_pos
  let μ_in := truncation μ' (Fintype.card V - 2)
  let μ_out := truncation μ' (Fintype.card V - 1)
  have hρ_out' : ∀ B, ∑ A, ρ A B = μ_out B := fun B => by
    have := hρ_out B; rwa [hk_succ] at this
  -- Identify `μ_out` with `cond μ (e ∉ T)` and `μ_in` with `T ↦ cond μ (e ∈ T) (insert e T)`.
  have hμ_out_eq : μ_out = cond μ (fun T => e ∉ T) := by
    ext T
    have hden : (∑ S : Finset (Sym2 V), if S.card = Fintype.card V - 1 then μ' S else 0) =
        prob μ (fun S => e ∉ S) := by
      rw [← hrank_out]; simp only [rankSeq, prob]
      refine sum_congr rfl fun S _ => by by_cases h : S.card = Fintype.card V - 1 <;> simp [h]
    simp only [μ_out, truncation, hden, cond]
    by_cases hμT : μ T = 0
    · by_cases hc : T.card = Fintype.card V - 1
      · by_cases heT : e ∉ T
        · simp only [hc, heT, ↓reduceIte, hμT, zero_div]
          suffices h0 : μ' T = 0 by simp [h0]
          simp only [μ', projection]
          split_ifs with hsub
          · refine sum_eq_zero fun S _ => ?_
            split_ifs with hSeq
            · by_contra hμS
              by_cases heS : e ∈ S
              · have hc1 := ((hinter_eq S hμS).1 heS).2
                rw [hSeq, hc] at hc1; omega
              · have h2 := ((hinter_eq S hμS).2 heS).1
                rw [h2] at hSeq
                exact hμS (hSeq ▸ hμT)
            · rfl
          · rfl
        · simp only [hc, heT, ↓reduceIte]
          suffices h0 : μ' T = 0 by simp [h0]
          simp only [μ', projection]
          have hnot : ¬ T ⊆ E' := fun hsub =>
            (mem_erase.mp (hsub (not_not.mp heT))).1 rfl
          simp [hnot]
      · by_cases heT : e ∉ T <;> simp [hc, heT, hμT]
    · have hTcard := isSpanningTree_card hE (htree.2 T hμT)
      by_cases heT : e ∉ T
      · have hsub : T ⊆ E' := fun x hx =>
          mem_erase.mpr ⟨fun h => heT (h ▸ hx), (htree.2 T hμT).1 hx⟩
        have hμ'T : μ' T = μ T := by
          simp only [μ', projection, hsub, ↓reduceIte]
          rw [sum_eq_single T]
          · simp [((hinter_eq T hμT).2 heT).1]
          · intro S _ hne
            split_ifs with hSeq
            · by_contra hμS
              by_cases heS : e ∈ S
              · have hc1 := ((hinter_eq S hμS).1 heS).2
                rw [hSeq, hTcard] at hc1; omega
              · exact hne (((hinter_eq S hμS).2 heS).1 ▸ hSeq)
            · rfl
          · intro h; exact absurd (mem_univ _) h
        simp [hTcard, heT, hμ'T]
      · have hnot : ¬ T ⊆ E' := fun hsub => by
          have := hsub (not_not.mp heT); exact (mem_erase.mp this).1 rfl
        simp [hTcard, heT, μ', projection, hnot]
  have hμ_in_eq : ∀ T_in, μ_in T_in = if e ∉ T_in then μ (insert e T_in) / xe else 0 := by
    intro T_in
    have hden : (∑ S : Finset (Sym2 V), if S.card = Fintype.card V - 2 then μ' S else 0) = xe := by
      rw [← hrank_in]; simp only [rankSeq, prob]
      refine sum_congr rfl fun S _ => by by_cases h : S.card = Fintype.card V - 2 <;> simp [h]
    simp only [μ_in, truncation, hden]
    by_cases heIn : e ∉ T_in
    · simp only [heIn]
      by_cases hμins : μ (insert e T_in) = 0
      · by_cases hc : T_in.card = Fintype.card V - 2
        · simp only [hc, ↓reduceIte, hμins, zero_div]
          suffices h0 : μ' T_in = 0 by simp [h0]
          simp only [μ', projection]
          split_ifs with hsub
          · refine sum_eq_zero fun S _ => ?_
            split_ifs with hSeq
            · by_contra hμS
              by_cases heS : e ∈ S
              · have h1 := ((hinter_eq S hμS).1 heS).1
                have hSe : S = insert e T_in := by
                  rw [← hSeq, h1, insert_erase heS]
                exact hμS (hSe ▸ hμins)
              · have hc2 := ((hinter_eq S hμS).2 heS).2
                rw [hSeq, hc] at hc2; omega
            · rfl
          · rfl
        · simp [hc, hμins]
      · have hTsp := htree.2 (insert e T_in) hμins
        have hc : T_in.card = Fintype.card V - 2 := by
          have h1 := isSpanningTree_card hE hTsp
          rw [card_insert_of_notMem heIn] at h1; omega
        have hsub : T_in ⊆ E' := fun x hx =>
          mem_erase.mpr ⟨fun h => heIn (h ▸ hx), hTsp.1 (mem_insert_of_mem hx)⟩
        have hμ'T : μ' T_in = μ (insert e T_in) := by
          simp only [μ', projection, hsub, ↓reduceIte]
          rw [sum_eq_single (insert e T_in)]
          · have h1 := ((hinter_eq (insert e T_in) hμins).1 (mem_insert_self _ _)).1
            rw [h1, erase_insert heIn]; simp
          · intro S _ hne
            split_ifs with hSeq
            · by_contra hμS
              by_cases heS : e ∈ S
              · have h1 := ((hinter_eq S hμS).1 heS).1
                exact hne (by rw [← hSeq, h1, insert_erase heS])
              · have hc2 := ((hinter_eq S hμS).2 heS).2
                rw [hSeq, hc] at hc2; omega
            · rfl
          · intro h; exact absurd (mem_univ _) h
        simp [hc, hμ'T]
    · have heIn' : e ∈ T_in := not_not.mp heIn
      have hnot : ¬ T_in ⊆ E' := fun hsub => (mem_erase.mp (hsub heIn')).1 rfl
      have hμ'0 : μ' T_in = 0 := by simp [μ', projection, hnot]
      simp [heIn', hμ'0]
  -- Check `e ∉ W` since `w ≠ u` and `w ≠ v`.
  have he_not_W : e ∉ W := by
    simp only [W, e, mem_cut, mem_singleton]
    rintro ⟨_, ⟨rfl, _⟩ | ⟨rfl, _⟩⟩
    · exact hwu rfl
    · exact hwv rfl
  -- Equation (7) (`eq:EZT`): `E[W_T] = ∑_{T_in, T_out} ρ(T_in, T_out) ((1 - xe) W_{T_out} + xe W_{T_in})`.
  let wVal : Finset (Sym2 V) → ℝ := fun T => ((W ∩ T).card : ℝ)
  have hEW_in : expect μ (fun T => if e ∈ T then wVal T else 0) =
      xe * ∑ T_in, μ_in T_in * wVal T_in := by
    have hL : (∑ T_in, μ_in T_in * wVal T_in) =
        (∑ T_in, if e ∉ T_in then μ (insert e T_in) * wVal (insert e T_in) else 0) / xe := by
      rw [sum_div]
      refine sum_congr rfl fun T_in _ => ?_
      rw [hμ_in_eq T_in]
      by_cases heIn : e ∉ T_in
      · simp only [heIn, not_false_eq_true, ↓reduceIte]
        have hWeq : wVal (insert e T_in) = wVal T_in := by
          simp only [wVal]
          congr 2
          ext x; simp only [mem_inter, mem_insert]
          exact ⟨fun ⟨hxW, h⟩ => ⟨hxW, h.resolve_left (fun hEq => he_not_W (hEq ▸ hxW))⟩,
            fun ⟨hxW, hxT⟩ => ⟨hxW, Or.inr hxT⟩⟩
        rw [hWeq, div_mul_eq_mul_div]
      · simp [heIn]
    rw [hL, mul_div_cancel₀ _ hxe_pos.ne']
    simp only [expect]
    have hR : (∑ T : Finset (Sym2 V), μ T * if e ∈ T then wVal T else 0) =
        ∑ T ∈ univ.filter (fun T => e ∈ T), μ T * wVal T := by
      rw [sum_filter]
      refine sum_congr rfl fun T _ => by split_ifs <;> ring
    have hL2 : (∑ T_in : Finset (Sym2 V), if e ∉ T_in then μ (insert e T_in) * wVal (insert e T_in) else 0) =
        ∑ T_in ∈ univ.filter (fun T => e ∉ T), μ (insert e T_in) * wVal (insert e T_in) := by
      rw [sum_filter]
    rw [hR, hL2]
    symm
    refine sum_bij (fun T_in _ => insert e T_in) ?_ ?_ ?_ ?_
    · intro T_in _; simp
    · intro T₁ hT₁ T₂ hT₂ heq
      have h1 : e ∉ T₁ := (mem_filter.mp hT₁).2
      have h2 : e ∉ T₂ := (mem_filter.mp hT₂).2
      have := congr_arg (fun S => S.erase e) heq
      simpa [erase_insert h1, erase_insert h2] using this
    · intro T hT
      have heT : e ∈ T := (mem_filter.mp hT).2
      exact ⟨T.erase e, mem_filter.mpr ⟨mem_univ _, notMem_erase e T⟩, insert_erase heT⟩
    · intro _ _; rfl
  have hEW_out : expect μ (fun T => if e ∉ T then wVal T else 0) =
      (1 - xe) * expect μ_out wVal := by
    rw [hμ_out_eq, ← hxe_compl]
    simp only [expect, cond, mul_sum]
    refine sum_congr rfl fun T _ => ?_
    by_cases heT : e ∉ T
    · simp only [heT, not_false_eq_true, ↓reduceIte]
      rw [← mul_assoc, mul_div_cancel₀ _ hpos_out.ne']
    · simp [heT]
  have hEW_split : expect μ wVal =
      (1 - xe) * expect μ_out wVal + xe * ∑ T_in, μ_in T_in * wVal T_in := by
    rw [← hEW_out, ← hEW_in]
    simp only [expect, ← sum_add_distrib]
    refine sum_congr rfl fun T _ => by by_cases h : e ∈ T <;> simp [h]
  have hEq7 : expect μ wVal =
      ∑ T_in, ∑ T_out, ρ T_in T_out * ((1 - xe) * wVal T_out + xe * wVal T_in) := by
    rw [hEW_split]
    have h1 : (1 - xe) * expect μ_out wVal =
        ∑ T_in, ∑ T_out, ρ T_in T_out * ((1 - xe) * wVal T_out) := by
      simp only [expect, mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun T_out _ => ?_
      rw [← sum_mul, hρ_out' T_out]
      ring
    have h2 : xe * ∑ T_in, μ_in T_in * wVal T_in =
        ∑ T_in, ∑ T_out, ρ T_in T_out * (xe * wVal T_in) := by
      rw [mul_sum]
      refine sum_congr rfl fun T_in _ => ?_
      rw [← sum_mul, hρ_in T_in]
      ring
    rw [h1, h2, ← sum_add_distrib]
    refine sum_congr rfl fun T_in _ => ?_
    rw [← sum_add_distrib]
    refine sum_congr rfl fun T_out _ => by ring
  -- Main calculation (`preliminaries.tex:622-630`).
  have hL_coup : expect (cond μ fun T => e ∉ T) wVal =
      ∑ T_in, ∑ T_out, ρ T_in T_out * wVal T_out := by
    rw [← hμ_out_eq]
    simp only [expect]
    rw [sum_comm]
    refine sum_congr rfl fun T_out _ => ?_
    rw [← sum_mul, hρ_out' T_out]
  have hR_prob : prob (cond μ fun T => e ∉ T) (fun T => onTreePath T u v w) * xe =
      ∑ T_in, ∑ T_out, if onTreePath T_out u v w then ρ T_in T_out * xe else 0 := by
    rw [← hμ_out_eq]
    simp only [prob, sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun T_out _ => ?_
    by_cases hp : onTreePath T_out u v w
    · simp only [hp, ↓reduceIte, ← sum_mul, hρ_out' T_out]
    · simp [hp]
  rw [hL_coup, hEq7, hR_prob, ← sum_add_distrib]
  refine sum_le_sum fun T_in _ => ?_
  rw [← sum_add_distrib]
  refine sum_le_sum fun T_out _ => ?_
  by_cases hρ0 : ρ T_in T_out = 0
  · simp [hρ0]
  have hρpos : 0 < ρ T_in T_out := lt_of_le_of_ne (hρ_nn T_in T_out) (Ne.symm hρ0)
  obtain ⟨hsub, _, _, hcard1⟩ :=
    theorem_2_10_coupling_card_sdiff hρ_nn hρ_in hρ_out hρ_sub hρpos
  have hμin_pos : 0 < μ_in T_in := by
    dsimp only [μ_in]
    rw [← hρ_in T_in]
    exact lt_of_lt_of_le hρpos (single_le_sum (fun B _ => hρ_nn T_in B) (mem_univ T_out))
  have hμout_pos : 0 < μ_out T_out := by
    rw [← hρ_out' T_out]
    exact lt_of_lt_of_le hρpos (single_le_sum (fun A _ => hρ_nn A T_out) (mem_univ T_in))
  have he_not_out : e ∉ T_out := by
    rw [hμ_out_eq] at hμout_pos
    by_contra h; simp [cond, h] at hμout_pos
  have hTout_tree : IsSpanningTree E T_out := by
    rw [hμ_out_eq] at hμout_pos
    have hμT : μ T_out ≠ 0 := by
      intro h0; simp [cond, h0] at hμout_pos
    exact htree.2 T_out hμT
  have hTin_tree : IsSpanningTree E (insert e T_in) := by
    rw [hμ_in_eq T_in] at hμin_pos
    have heIn : e ∉ T_in := fun h => he_not_out (hsub h)
    have hμT : μ (insert e T_in) ≠ 0 := by
      intro h0; simp [heIn, h0] at hμin_pos
    exact htree.2 (insert e T_in) hμT
  have hexch := exchange_edge_on_path hE heE hwu hwv hsub hcard1 he_not_out hTin_tree hTout_tree
  by_cases hp : onTreePath T_out u v w
  · simp only [hp, ↓reduceIte]
    have hleR : wVal T_out ≤ wVal T_in + 1 := by
      simp only [wVal]
      exact_mod_cast hexch.1
    have hmul : (ρ T_in T_out * xe) * wVal T_out ≤ (ρ T_in T_out * xe) * (wVal T_in + 1) :=
      mul_le_mul_of_nonneg_left hleR (mul_nonneg hρpos.le hxe_pos.le)
    linarith
  · simp only [hp, ↓reduceIte, add_zero]
    have heqR : wVal T_out = wVal T_in := by
      simp only [wVal]
      exact_mod_cast hexch.2 hp
    rw [heqR]
    linarith

/-- **Lemma 2.26** (`lem:wpath`) specialized to a maximum entropy distribution `μ` with marginals
`x`. -/
theorem lemma_2_26_maxEntropy (hMaxSR : MaxEntropyIsSR)
    (hProj : SRClosedProjection) (hSD : Theorem_2_10_Statement)
    {V : Type} [Fintype V] [DecidableEq V]
    {E : Finset (Sym2 V)} {x : Sym2 V → ℝ} {μ : Finset (Sym2 V) → ℝ} {u v w : V}
    (hE : ∀ e' ∈ E, ¬ e'.IsDiag)
    (hmax : IsMaxEntropyDist E x μ)
    (heE : s(u, v) ∈ E) (hwu : w ≠ u) (hwv : w ≠ v)
    (hpos_out : 0 < prob μ (fun T => s(u, v) ∉ T)) :
    let W := cut E {w}
    expect (cond μ fun T => s(u, v) ∉ T) (fun T => ((W ∩ T).card : ℝ)) ≤
      expect μ (fun T => ((W ∩ T).card : ℝ)) +
      prob (cond μ fun T => s(u, v) ∉ T) (fun T => onTreePath T u v w) *
        marginal μ s(u, v) :=
  lemma_2_26 hProj hSD hE hmax.1 (hMaxSR V E x μ hE hmax) heE hwu hwv hpos_out

end MetricTSP
