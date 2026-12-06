module

public import MetricTSP.TwoOneOne.Defs

import MetricTSP.TwoOneOne.SRCond
import MetricTSP.TwoOneOne.ExpBounds
import MetricTSP.TwoOneOne.Lemma521
import MetricTSP.Hierarchy.Basic
import MetricTSP.Prelim.StronglyRayleigh
import MetricTSP.Gurvits.UpDownTruncation
import MetricTSP.MaxFlow.SRBounds
import MetricTSP.Cited.Proofs.Hurwitz
import MetricTSP.Cited.Proofs.StronglyRayleigh
import MetricTSP.Cited.Proofs.RankSeq
import MetricTSP.Cited.Proofs.MaxEntropy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Setup and Claim A.2 for Lemma 5.27 (`lem:222`)

Shared set-theoretic, disjointness, weight, and conditioning helpers for the three-cut geometry
`(u, v, w)` of **Lemma 5.27** (`lem:222`, `probabilistic.tex:434–439`, proof in
`probabilistic-app.tex:296–441`), together with **Claim A.2** (the unnamed claim at
`probabilistic-app.tex:315–336`):

* `U = δ(u) \ e` and `W = δ(w) \ f` are explicitly defined from Figure 16
  (`probabilistic-app.tex:265–295`).
* `claim_A_2`: given `P_μ[U_T + (A \ e)_T = 2] ≥ 1 - ε`, `P_μ[W_T + (B \ f)_T = 2] ≥ 1 - ε`,
  `0 < ε ≤ 1/15`, and `15 ε_η ≤ ε`, letting `Z = δ(u) ∩ δ(w)`, either
  `E[Z_T | u, v, w trees] ≤ 3 ε` or `1 - 3 ε ≤ E[Z_T | u, v, w trees]`.
-/

public section

namespace MetricTSP

open Finset TwoOneOne

namespace TwoOneOne

/-! ### Reusable structural helpers for three pairwise disjoint cuts `u, v, w` -/

theorem disjoint_cut_sdiff_bundle_cut {V : Type*} [DecidableEq V]
    (E : Finset (Sym2 V)) {u v : Finset V} (huv : Disjoint u v) :
    Disjoint (cut E u \ edgesBetween E v u) (cut E v) := by
  rw [Finset.disjoint_left]
  intro e he1 he2
  have heu : e ∈ cut E u := (mem_sdiff.mp he1).1
  have hne : e ∉ edgesBetween E v u := (mem_sdiff.mp he1).2
  apply hne
  rw [edgesBetween_comm, ← cut_inter_cut_eq_edgesBetween_of_disjoint E huv]
  exact mem_inter.mpr ⟨heu, he2⟩

theorem edgesBetween_union_eq_union {V : Type*} [DecidableEq V]
    (E : Finset (Sym2 V)) (u w v : Finset V) :
    edgesBetween E (u ∪ w) v = edgesBetween E v u ∪ edgesBetween E v w := by
  ext e
  induction e using Sym2.ind with
  | _ a b =>
    simp only [mem_edgesBetween, mem_union]
    tauto

theorem disjoint_edgesBetween_right {V : Type*} [DecidableEq V]
    (E : Finset (Sym2 V)) {v u w : Finset V}
    (huv : Disjoint u v) (hvw : Disjoint v w) (huw : Disjoint u w) :
    Disjoint (edgesBetween E v u) (edgesBetween E v w) := by
  rw [Finset.disjoint_left]
  intro e h1 h2
  induction e using Sym2.ind with
  | _ a b =>
    rcases (mem_edgesBetween.mp h1).2 with ⟨hav, hbu⟩ | ⟨hbv, hau⟩ <;>
    rcases (mem_edgesBetween.mp h2).2 with ⟨hav', hbw⟩ | ⟨hbv', haw⟩
    · exact Finset.disjoint_left.mp huw hbu hbw
    · exact Finset.disjoint_left.mp huv hbu hbv'
    · exact Finset.disjoint_left.mp hvw hbv hbw
    · exact Finset.disjoint_left.mp huw hau haw

theorem disjoint_edgesBetween_of_disjoint_three {V : Type*} [DecidableEq V]
    (E : Finset (Sym2 V)) {u v w : Finset V} (huv : Disjoint u v) (hvw : Disjoint v w) :
    Disjoint (edgesBetween E u w) (cut E v) := by
  rw [Finset.disjoint_left]
  intro e h1 h2
  induction e using Sym2.ind with
  | _ a b =>
    rcases (mem_edgesBetween.mp h1).2 with ⟨hau, hbw⟩ | ⟨hbu, haw⟩ <;>
    rcases (mem_cut.mp h2).2 with ⟨hav, _⟩ | ⟨hbv, _⟩
    · exact Finset.disjoint_left.mp huv hau hav
    · exact Finset.disjoint_left.mp hvw hbv hbw
    · exact Finset.disjoint_left.mp hvw hav haw
    · exact Finset.disjoint_left.mp huv hbu hbv

theorem cut_inter_sdiff_eq_Z {V : Type*} [DecidableEq V]
    (E : Finset (Sym2 V)) {u v w : Finset V}
    (huv : Disjoint u v) (hvw : Disjoint v w) (huw : Disjoint u w) :
    (cut E u \ edgesBetween E v u) ∩ (cut E w \ edgesBetween E v w) = cut E u ∩ cut E w := by
  have hZ : cut E u ∩ cut E w = edgesBetween E u w :=
    cut_inter_cut_eq_edgesBetween_of_disjoint E huw
  have hZ_disj_v : Disjoint (cut E u ∩ cut E w) (cut E v) := by
    rw [hZ]; exact disjoint_edgesBetween_of_disjoint_three E huv hvw
  ext e
  simp only [mem_inter, mem_sdiff]
  constructor
  · rintro ⟨⟨hu, _⟩, ⟨hw, _⟩⟩; exact ⟨hu, hw⟩
  · rintro ⟨hu, hw⟩
    have hnv : e ∉ cut E v := Finset.disjoint_left.mp hZ_disj_v (mem_inter.mpr ⟨hu, hw⟩)
    refine ⟨⟨hu, fun h => hnv ?_⟩, ⟨hw, fun h => hnv ?_⟩⟩
    · rw [edgesBetween_comm, ← cut_inter_cut_eq_edgesBetween_of_disjoint E huv] at h
      exact (mem_inter.mp h).2
    · rw [← cut_inter_cut_eq_edgesBetween_of_disjoint E hvw] at h
      exact (mem_inter.mp h).1

/-- For a probability measure `μ` and event `P` with `0 < c ≤ P_μ[P]`, if `1 - δ ≤ P_μ[Q]` then
`1 - δ / c ≤ P_{cond μ P}[Q]`. -/
theorem prob_cond_ge_one_sub_div {ι : Type*} [Fintype ι] [DecidableEq ι]
    {μ : Finset ι → ℝ} (hprob : IsProbMeasure μ) {P Q : Finset ι → Prop}
    {c δ : ℝ} (hc : 0 < c) (hP : c ≤ prob μ P) (hQ : 1 - δ ≤ prob μ Q) :
    1 - δ / c ≤ prob (cond μ P) Q := by
  have hP_pos : 0 < prob μ P := lt_of_lt_of_le hc hP
  have hnotQ : prob μ (fun T => ¬ Q T) ≤ δ := by
    have := prob_add_prob_not hprob Q; linarith
  have hcond_notQ : prob (cond μ P) (fun T => ¬ Q T) ≤ δ / c := by
    rw [prob_cond_eq_div]
    have hnum : prob μ (fun T => ¬ Q T ∧ P T) ≤ δ :=
      le_trans (prob_mono hprob fun _ h => h.1) hnotQ
    have hnum_nn : 0 ≤ prob μ (fun T => ¬ Q T ∧ P T) := prob_nonneg hprob _
    calc prob μ (fun T => ¬ Q T ∧ P T) / prob μ P
        ≤ δ / prob μ P := div_le_div_of_nonneg_right hnum hP_pos.le
      _ ≤ δ / c := div_le_div_of_nonneg_left (le_trans hnum_nn hnum) hc hP
  have hcomp := prob_add_prob_not (cond_isProbMeasure hprob hP_pos) Q
  linarith

/-- For a probability measure `μ` and set `F` with `E_μ[F_T] ≤ m`, `1 - m ≤ P_μ[F_T = 0]`
(Markov's inequality at `k = 0`). -/
theorem prob_card_zero_ge_one_sub_expect {ι : Type*} [Fintype ι] [DecidableEq ι]
    {μ : Finset ι → ℝ} (hprob : IsProbMeasure μ) (F : Finset ι) :
    1 - expect μ (fun T => ((F ∩ T).card : ℝ)) ≤ prob μ (fun T => (F ∩ T).card = 0) := by
  have h := markov_card_le_of_ge hprob F (a := 0) (k := 0) (fun _ _ => Nat.zero_le _) le_rfl
  simp only [Nat.cast_zero, sub_zero, zero_add, Nat.sub_zero, Nat.cast_one, div_one] at h
  have hcongr : prob μ (fun T => (F ∩ T).card ≤ 0) = prob μ (fun T => (F ∩ T).card = 0) :=
    prob_congr fun T _ => by omega
  linarith

/-- For any spanning tree `T`, if `u, v, w` are pairwise disjoint nonempty sets with `u, v, w`,
`u ∪ w`, and `u ∪ v` all trees in `T`, then `(E(v, w) ∩ T).card = 0`. -/
theorem bundle_vw_card_zero_of_trees {V : Type} [Fintype V] [DecidableEq V]
    {E T : Finset (Sym2 V)} {u v w : Finset V}
    (hE : ∀ e ∈ E, ¬ e.IsDiag) (hT : IsSpanningTree E T)
    (hu : u.Nonempty) (hv : v.Nonempty)
    (huv : Disjoint u v) (hvw : Disjoint v w) (huw : Disjoint u w)
    (hTu : IsTreeOn E u T) (hTv : IsTreeOn E v T)
    (hTuw : IsTreeOn E (u ∪ w) T) (hTuv : IsTreeOn E (u ∪ v) T) :
    (edgesBetween E v w ∩ T).card = 0 := by
  have he1 : (edgesBetween E v u ∩ T).card = 1 := by
    rw [edgesBetween_comm]
    exact (bundle_card_le_one_and_isTreeOn_union_iff hE hT hu hv huv hTu hTv).2.mp hTuv
  have hdisj_uw_v : Disjoint (u ∪ w) v := Finset.disjoint_union_left.mpr ⟨huv, hvw.symm⟩
  have hle1 : (edgesBetween E (u ∪ w) v ∩ T).card ≤ 1 :=
    (bundle_card_le_one_and_isTreeOn_union_iff hE hT (hu.mono subset_union_left) hv hdisj_uw_v
      hTuw hTv).1
  rw [edgesBetween_union_eq_union, union_inter_distrib_right,
    card_union_of_disjoint ((disjoint_edgesBetween_right E huv hvw huw).mono
      inter_subset_left inter_subset_left)] at hle1
  omega

/-- Implication to `Is222Happy H u v w T` on a spanning tree `T` whenever `u, v, w` and `u ∪ v`
are trees, `C_T = 0`, `eBB_T = 0`, `fB_T = 0`, `A''_T = 1`, `B''_T = 0`,
`U_T + A'_T = 2`, and `W_T + B'_T = 2`. Works identically in both Case 1 (`Z_T = 0`) and
Case 2 (`Z_T = 1`) of Lemma 5.27. -/
theorem is222Happy_of_lemma527_events {V : Type} [Fintype V] [DecidableEq V]
    {x₀ : Sym2 V → ℝ} {u₀ v₀ : V} {ε_η ε₁₁ : ℝ}
    {H : Hierarchy x₀ u₀ v₀ ε_η} {u v w : Finset V} {A B C : Finset (Sym2 V)}
    (hu : u ∈ H.cuts) (hv : v ∈ H.cuts)
    (huv : Disjoint u v) (hvw : Disjoint v w) (huw : Disjoint u w)
    (hpart : IsBalancedCutPartition H ε₁₁ v A B C)
    {T : Finset (Sym2 V)} (hsp : IsSpanningTree H.E T)
    (hTu : IsTreeOn H.E u T) (hTv : IsTreeOn H.E v T) (hTw : IsTreeOn H.E w T)
    (hTuv : IsTreeOn H.E (u ∪ v) T)
    (hC0 : (C ∩ T).card = 0)
    (heBB0 : ((H.topBundle v u ∩ B) ∩ T).card = 0)
    (hfB0 : (H.topBundle v w ∩ T).card = 0)
    (hA''1 : ((A \ (H.topBundle v u ∪ H.topBundle v w)) ∩ T).card = 1)
    (hB''0 : ((B \ (H.topBundle v u ∪ H.topBundle v w)) ∩ T).card = 0)
    (hUA2 : ((cut H.E u \ H.topBundle v u) ∩ T).card + ((A \ H.topBundle v u) ∩ T).card = 2)
    (hWB2 : ((cut H.E w \ H.topBundle v w) ∩ T).card + ((B \ H.topBundle v w) ∩ T).card = 2) :
    Is222Happy H u v w T := by
  let eB := H.topBundle v u
  let fB := H.topBundle v w
  have heBB0' : ((eB ∩ B) ∩ T).card = 0 := heBB0
  have hfB0' : (fB ∩ T).card = 0 := hfB0
  have hA''1' : ((A \ (eB ∪ fB)) ∩ T).card = 1 := hA''1
  have hB''0' : ((B \ (eB ∪ fB)) ∩ T).card = 0 := hB''0
  have hUA2' : ((cut H.E u \ eB) ∩ T).card + ((A \ eB) ∩ T).card = 2 := hUA2
  have hWB2' : ((cut H.E w \ fB) ∩ T).card + ((B \ fB) ∩ T).card = 2 := hWB2
  have hE : ∀ e ∈ H.E, ¬ e.IsDiag := fun _ he => H.mem_E_not_isDiag he
  have heB_inter : cut H.E v ∩ cut H.E u = eB :=
    cut_inter_cut_eq_edgesBetween_of_disjoint H.E huv.symm
  have hfB_inter : cut H.E v ∩ cut H.E w = fB :=
    cut_inter_cut_eq_edgesBetween_of_disjoint H.E hvw
  have heB_sub_v : eB ⊆ cut H.E v := by rw [← heB_inter]; exact inter_subset_left
  have heB_sub_u : eB ⊆ cut H.E u := by rw [← heB_inter]; exact inter_subset_right
  have hfB_sub_w : fB ⊆ cut H.E w := by rw [← hfB_inter]; exact inter_subset_right
  have hdisj_ef : Disjoint eB fB := disjoint_edgesBetween_right H.E huv hvw huw
  have heB1 : (eB ∩ T).card = 1 := by
    change (edgesBetween H.E v u ∩ T).card = 1
    rw [edgesBetween_comm]
    exact (bundle_card_le_one_and_isTreeOn_union_iff hE hsp (H.nonempty u hu) (H.nonempty v hv)
      huv hTu hTv).2.mp hTuv
  have hfBA0 : ((fB ∩ A) ∩ T).card = 0 :=
    Nat.eq_zero_of_le_zero (hfB0 ▸ card_le_card (inter_subset_inter_right inter_subset_left))
  have hfBB0 : ((fB ∩ B) ∩ T).card = 0 :=
    Nat.eq_zero_of_le_zero (hfB0 ▸ card_le_card (inter_subset_inter_right inter_subset_left))
  have heBC0 : ((eB ∩ C) ∩ T).card = 0 :=
    Nat.eq_zero_of_le_zero (hC0 ▸ card_le_card (inter_subset_inter_right inter_subset_right))
  -- `(A \ eB)_T = 1` and `(B \ fB)_T = 0`.
  have hA'_eq : A \ eB = (A \ (eB ∪ fB)) ∪ (fB ∩ A) := by
    ext e; simp only [mem_sdiff, mem_union, mem_inter]
    constructor
    · rintro ⟨hA, hne⟩; by_cases hf : e ∈ fB
      · exact Or.inr ⟨hf, hA⟩
      · exact Or.inl ⟨hA, fun h => h.elim hne hf⟩
    · rintro (⟨hA, hnef⟩ | ⟨hf, hA⟩)
      · exact ⟨hA, fun h => hnef (Or.inl h)⟩
      · exact ⟨hA, Finset.disjoint_right.mp hdisj_ef hf⟩
  have hA'_disj : Disjoint (A \ (eB ∪ fB)) (fB ∩ A) := by
    rw [Finset.disjoint_left]; intro e h1 h2
    exact (mem_sdiff.mp h1).2 (mem_union_right _ (mem_inter.mp h2).1)
  have hA'1 : ((A \ eB) ∩ T).card = 1 := by
    rw [hA'_eq, union_inter_distrib_right,
      card_union_of_disjoint (hA'_disj.mono inter_subset_left inter_subset_left), hA''1, hfBA0]
  have hB'_eq : B \ fB = (B \ (eB ∪ fB)) ∪ (eB ∩ B) := by
    ext e; simp only [mem_sdiff, mem_union, mem_inter]
    constructor
    · rintro ⟨hB, hnf⟩; by_cases he : e ∈ eB
      · exact Or.inr ⟨he, hB⟩
      · exact Or.inl ⟨hB, fun h => h.elim he hnf⟩
    · rintro (⟨hB, hnef⟩ | ⟨he, hB⟩)
      · exact ⟨hB, fun h => hnef (Or.inr h)⟩
      · exact ⟨hB, Finset.disjoint_left.mp hdisj_ef he⟩
  have hB'_disj : Disjoint (B \ (eB ∪ fB)) (eB ∩ B) := by
    rw [Finset.disjoint_left]; intro e h1 h2
    exact (mem_sdiff.mp h1).2 (mem_union_left _ (mem_inter.mp h2).1)
  have hB'0 : ((B \ fB) ∩ T).card = 0 := by
    rw [hB'_eq, union_inter_distrib_right,
      card_union_of_disjoint (hB'_disj.mono inter_subset_left inter_subset_left), hB''0, heBB0]
  -- `(eB ∩ A)_T = 1`.
  have heB_part : eB = (eB ∩ A) ∪ (eB ∩ B) ∪ (eB ∩ C) := by
    ext e; simp only [mem_union, mem_inter]
    constructor
    · intro he
      have hv' : e ∈ A ∪ B ∪ C := hpart.union_eq ▸ heB_sub_v he
      rcases mem_union.mp hv' with hAB | hC
      · rcases mem_union.mp hAB with hA | hB
        · exact Or.inl (Or.inl ⟨he, hA⟩)
        · exact Or.inl (Or.inr ⟨he, hB⟩)
      · exact Or.inr ⟨he, hC⟩
    · rintro ((⟨he, _⟩ | ⟨he, _⟩) | ⟨he, _⟩) <;> exact he
  have heBA1 : ((eB ∩ A) ∩ T).card = 1 := by
    have hd1 : Disjoint (eB ∩ A) (eB ∩ B) := hpart.disjoint_AB.mono inter_subset_right inter_subset_right
    have hd2 : Disjoint ((eB ∩ A) ∪ (eB ∩ B)) (eB ∩ C) :=
      Finset.disjoint_union_left.mpr
        ⟨hpart.disjoint_AC.mono inter_subset_right inter_subset_right,
         hpart.disjoint_BC.mono inter_subset_right inter_subset_right⟩
    have hc : (eB ∩ T).card = ((eB ∩ A) ∩ T).card + ((eB ∩ B) ∩ T).card + ((eB ∩ C) ∩ T).card := by
      conv_lhs => rw [heB_part]
      rw [union_inter_distrib_right,
        card_union_of_disjoint (hd2.mono inter_subset_left inter_subset_left),
        union_inter_distrib_right,
        card_union_of_disjoint (hd1.mono inter_subset_left inter_subset_left)]
    omega
  -- Cut cardinalities of `u`, `v`, `w`.
  have hcu : (cut H.E u ∩ T).card = 2 := by
    have hcov : (cut H.E u \ eB) ∪ eB = cut H.E u := sdiff_union_of_subset heB_sub_u
    conv_lhs => rw [← hcov]
    rw [union_inter_distrib_right,
      card_union_of_disjoint (disjoint_sdiff_self_left.mono inter_subset_left inter_subset_left)]
    omega
  have hcw : (cut H.E w ∩ T).card = 2 := by
    have hcov : (cut H.E w \ fB) ∪ fB = cut H.E w := sdiff_union_of_subset hfB_sub_w
    conv_lhs => rw [← hcov]
    rw [union_inter_distrib_right,
      card_union_of_disjoint (disjoint_sdiff_self_left.mono inter_subset_left inter_subset_left)]
    omega
  have hcv : (cut H.E v ∩ T).card = 2 := by
    have hA_cov : (A \ eB) ∪ (eB ∩ A) = A := by ext e; simp only [mem_union, mem_sdiff, mem_inter]; tauto
    have hB_cov : (B \ fB) ∪ (fB ∩ B) = B := by ext e; simp only [mem_union, mem_sdiff, mem_inter]; tauto
    have hA_card : (A ∩ T).card = 2 := by
      conv_lhs => rw [← hA_cov]
      rw [union_inter_distrib_right,
        card_union_of_disjoint ((disjoint_sdiff_self_left.mono_right inter_subset_left).mono
          inter_subset_left inter_subset_left), hA'1, heBA1]
    have hB_card : (B ∩ T).card = 0 := by
      conv_lhs => rw [← hB_cov]
      rw [union_inter_distrib_right,
        card_union_of_disjoint ((disjoint_sdiff_self_left.mono_right inter_subset_left).mono
          inter_subset_left inter_subset_left), hB'0, hfBB0]
    have hd_AB_C : Disjoint (A ∪ B) C :=
      Finset.disjoint_union_left.mpr ⟨hpart.disjoint_AC, hpart.disjoint_BC⟩
    conv_lhs => rw [← hpart.union_eq]
    rw [union_inter_distrib_right,
      card_union_of_disjoint (hd_AB_C.mono inter_subset_left inter_subset_left),
      union_inter_distrib_right,
      card_union_of_disjoint (hpart.disjoint_AB.mono inter_subset_left inter_subset_left),
      hA_card, hB_card, hC0]
  exact ⟨hcu, hcv, hcw, hTu, hTv, hTw⟩

end TwoOneOne

/-! ### Claim A.2 (unnamed claim inside Lemma 5.27, `probabilistic-app.tex:315–336`) -/

/-- **Claim A.2** (unnamed claim at `probabilistic-app.tex:315–336` inside the proof of Lemma 5.27):
for three pairwise disjoint cuts `u, v, w ∈ ℋ` and disjoint `A, B ⊆ δ(v)`, let `U = δ(u) \ e`,
`W = δ(w) \ f`, and `Z = δ(u) ∩ δ(w)`. If `0 < ε ≤ 1/15`, `15 ε_η ≤ ε`,
`P_μ[U_T + (A \ e)_T = 2] ≥ 1 - ε`, and `P_μ[W_T + (B \ f)_T = 2] ≥ 1 - ε`, then
`E[Z_T | u, v, w trees] ≤ 3 ε` or `1 - 3 ε ≤ E[Z_T | u, v, w trees]`. -/
theorem claim_A_2 {V : Type} [Fintype V] [DecidableEq V]
    {x₀ : Sym2 V → ℝ} {u₀ v₀ : V} {ε_η ε : ℝ}
    {H : Hierarchy x₀ u₀ v₀ ε_η} {μ : Finset (Sym2 V) → ℝ}
    {u v w : Finset V} {A B : Finset (Sym2 V)}
    (hx₀ : IsHeldKarpFeasible x₀)
    (hμ : IsMaxEntropyDist H.E x₀ μ)
    (hu : u ∈ H.cuts) (hv : v ∈ H.cuts) (hw : w ∈ H.cuts)
    (huv : Disjoint u v) (hvw : Disjoint v w) (huw : Disjoint u w)
    (hA_sub : A ⊆ cut H.E v) (hB_sub : B ⊆ cut H.E v) (hAB_disj : Disjoint A B)
    (hε_pos : 0 < ε) (hε_le : ε ≤ 1 / 15)
    (hε_η : 15 * ε_η ≤ ε)
    (heq56_u : 1 - ε ≤ prob μ (fun T =>
      ((cut H.E u \ H.topBundle v u) ∩ T).card + ((A \ H.topBundle v u) ∩ T).card = 2))
    (heq56_w : 1 - ε ≤ prob μ (fun T =>
      ((cut H.E w \ H.topBundle v w) ∩ T).card + ((B \ H.topBundle v w) ∩ T).card = 2)) :
    let Z := cut H.E u ∩ cut H.E w
    let ν := cond μ fun T => IsTreeOn H.E u T ∧ IsTreeOn H.E v T ∧ IsTreeOn H.E w T
    expect ν (fun T => ((Z ∩ T).card : ℝ)) ≤ 3 * ε ∨
      1 - 3 * ε ≤ expect ν (fun T => ((Z ∩ T).card : ℝ)) := by
  classical
  intro Z ν
  have hE : ∀ e ∈ H.E, ¬ e.IsDiag := fun _ he => H.mem_E_not_isDiag he
  have hSR : IsStronglyRayleigh μ := maxEntropyIsSR V H.E x₀ μ hE hμ
  have h3η : 3 * ε_η < 2 := by linarith only [hε_le, hε_η]
  have hcond := sr_cond_three_trees H hx₀ hμ.1 hμ.2.1 hSR hu hv hw huv hvw huw h3η
  have hP3_ge : 1 - 3 * ε_η / 2 ≤ prob μ (fun T => IsTreeOn H.E u T ∧ IsTreeOn H.E v T ∧ IsTreeOn H.E w T) :=
    hcond.1
  have hP3_pos : 0 < prob μ (fun T => IsTreeOn H.E u T ∧ IsTreeOn H.E v T ∧ IsTreeOn H.E w T) := by
    linarith only [hP3_ge, h3η]
  have hTree_ν : IsSpanningTreeDist H.E ν := hcond.2.1
  have hSR_ν : IsStronglyRayleigh ν := hcond.2.2.1
  -- Edge sets `U, W, A', B', D`.
  let eB := H.topBundle v u
  let fB := H.topBundle v w
  let U := cut H.E u \ eB
  let W := cut H.E w \ fB
  let A' := A \ eB
  let B' := B \ fB
  let D := (U ∪ W ∪ A' ∪ B') \ Z
  have hZ_eq : Z = edgesBetween H.E u w := cut_inter_cut_eq_edgesBetween_of_disjoint H.E huw
  have hUW_eq_Z : U ∩ W = Z := cut_inter_sdiff_eq_Z H.E huv hvw huw
  have hZ_sub_U : Z ⊆ U := by rw [← hUW_eq_Z]; exact inter_subset_left
  have hZ_sub_W : Z ⊆ W := by rw [← hUW_eq_Z]; exact inter_subset_right
  have hU_disj_v : Disjoint U (cut H.E v) := disjoint_cut_sdiff_bundle_cut H.E huv
  have hW_disj_v : Disjoint W (cut H.E v) := disjoint_cut_sdiff_bundle_cut H.E hvw.symm
  have hZ_disj_v : Disjoint Z (cut H.E v) := by
    rw [hZ_eq]; exact disjoint_edgesBetween_of_disjoint_three H.E huv hvw
  have hA'_sub_v : A' ⊆ cut H.E v := sdiff_subset.trans hA_sub
  have hB'_sub_v : B' ⊆ cut H.E v := sdiff_subset.trans hB_sub
  -- Cardinality identity: `D_T + 2 Z_T = U_T + W_T + A'_T + B'_T`.
  have hD_card : ∀ T, (D ∩ T).card + 2 * (Z ∩ T).card =
      (U ∩ T).card + (W ∩ T).card + (A' ∩ T).card + (B' ∩ T).card := by
    intro T
    have hD_eq : D = ((U \ Z) ∪ (W \ Z)) ∪ (A' ∪ B') := by
      ext e; simp only [D, mem_sdiff, mem_union]
      constructor
      · rintro ⟨(((hU | hW) | hA) | hB), hneZ⟩
        · exact Or.inl (Or.inl ⟨hU, hneZ⟩)
        · exact Or.inl (Or.inr ⟨hW, hneZ⟩)
        · exact Or.inr (Or.inl hA)
        · exact Or.inr (Or.inr hB)
      · rintro ((⟨hU, hneZ⟩ | ⟨hW, hneZ⟩) | (hA | hB))
        · exact ⟨Or.inl (Or.inl (Or.inl hU)), hneZ⟩
        · exact ⟨Or.inl (Or.inl (Or.inr hW)), hneZ⟩
        · exact ⟨Or.inl (Or.inr hA), Finset.disjoint_right.mp hZ_disj_v (hA'_sub_v hA)⟩
        · exact ⟨Or.inr hB, Finset.disjoint_right.mp hZ_disj_v (hB'_sub_v hB)⟩
    have hd_UZ_WZ : Disjoint (U \ Z) (W \ Z) := by
      rw [Finset.disjoint_left]; intro e h1 h2
      exact (mem_sdiff.mp h1).2 (hUW_eq_Z ▸ mem_inter.mpr ⟨(mem_sdiff.mp h1).1, (mem_sdiff.mp h2).1⟩)
    have hd_AB' : Disjoint A' B' := hAB_disj.mono sdiff_subset sdiff_subset
    have hd_UW_AB : Disjoint ((U \ Z) ∪ (W \ Z)) (A' ∪ B') :=
      Finset.disjoint_union_left.mpr
        ⟨Finset.disjoint_union_right.mpr
          ⟨hU_disj_v.mono sdiff_subset hA'_sub_v, hU_disj_v.mono sdiff_subset hB'_sub_v⟩,
         Finset.disjoint_union_right.mpr
          ⟨hW_disj_v.mono sdiff_subset hA'_sub_v, hW_disj_v.mono sdiff_subset hB'_sub_v⟩⟩
    have hD_sum : (D ∩ T).card = ((U \ Z) ∩ T).card + ((W \ Z) ∩ T).card + (A' ∩ T).card + (B' ∩ T).card := by
      rw [hD_eq, union_inter_distrib_right,
        card_union_of_disjoint (hd_UW_AB.mono inter_subset_left inter_subset_left),
        union_inter_distrib_right,
        card_union_of_disjoint (hd_UZ_WZ.mono inter_subset_left inter_subset_left),
        union_inter_distrib_right,
        card_union_of_disjoint (hd_AB'.mono inter_subset_left inter_subset_left)]
      omega
    have hU_sum : (U ∩ T).card = ((U \ Z) ∩ T).card + (Z ∩ T).card := by
      conv_lhs => rw [← sdiff_union_of_subset hZ_sub_U]
      rw [union_inter_distrib_right,
        card_union_of_disjoint (disjoint_sdiff_self_left.mono inter_subset_left inter_subset_left)]
    have hW_sum : (W ∩ T).card = ((W \ Z) ∩ T).card + (Z ∩ T).card := by
      conv_lhs => rw [← sdiff_union_of_subset hZ_sub_W]
      rw [union_inter_distrib_right,
        card_union_of_disjoint (disjoint_sdiff_self_left.mono inter_subset_left inter_subset_left)]
    omega
  -- On `supp(ν)`, `Z_T ≤ 1`, so `z := E_ν[Z_T] = P_ν[Z_T = 1]` and `1 - z = P_ν[Z_T = 0]`.
  have hZ_le1 : ∀ T, ν T ≠ 0 → (Z ∩ T).card ≤ 1 := by
    intro T hT
    have h3 : IsTreeOn H.E u T ∧ IsTreeOn H.E v T ∧ IsTreeOn H.E w T := by
      by_contra h; exact hT (by simp [ν, cond, h])
    rw [hZ_eq]
    exact (bundle_card_le_one_and_isTreeOn_union_iff hE (hTree_ν.2 T hT)
      (H.nonempty u hu) (H.nonempty w hw) huw h3.1 h3.2.2).1
  let z := expect ν (fun T => ((Z ∩ T).card : ℝ))
  have hz_eq1 : z = prob ν (fun T => (Z ∩ T).card = 1) := by
    rw [prob_eq_expect_indicator]
    simp only [z, expect]
    refine sum_congr rfl fun T _ => ?_
    by_cases hT : ν T = 0
    · simp [hT]
    · have hle := hZ_le1 T hT
      by_cases h1 : (Z ∩ T).card = 1
      · simp [h1]
      · have h0 : (Z ∩ T).card = 0 := by omega
        simp [h0]
  have hz_eq0 : 1 - z = prob ν (fun T => (Z ∩ T).card = 0) := by
    have hcomp := prob_add_prob_not hTree_ν.1 (fun T => (Z ∩ T).card = 1)
    have hcongr : prob ν (fun T => ¬ (Z ∩ T).card = 1) = prob ν (fun T => (Z ∩ T).card = 0) :=
      prob_congr fun T hT => by have := hZ_le1 T hT; omega
    linarith only [hz_eq1, hcomp, hcongr]
  -- `P_ν[D_T + 2 Z_T ≠ 4] ≤ 2.1 ε`.
  have hbad_le : prob ν (fun T => (D ∩ T).card + 2 * (Z ∩ T).card ≠ 4) ≤ (21 / 10 : ℝ) * ε := by
    have hboth : 1 - 2 * ε ≤ prob μ (fun T =>
        ((U ∩ T).card + (A' ∩ T).card = 2) ∧ ((W ∩ T).card + (B' ∩ T).card = 2)) := by
      have hnotw : prob μ (fun T => ¬ ((W ∩ T).card + (B' ∩ T).card = 2)) ≤ ε := by
        have := prob_add_prob_not hμ.1.1 (fun T => (W ∩ T).card + (B' ∩ T).card = 2)
        linarith only [this, heq56_w]
      have hsub := prob_card_le_sub_prob_not hμ.1.1
        (fun T => (U ∩ T).card + (A' ∩ T).card = 2) (fun T => (W ∩ T).card + (B' ∩ T).card = 2)
      linarith only [hsub, heq56_u, hnotw]
    have h4_μ : 1 - 2 * ε ≤ prob μ (fun T => (D ∩ T).card + 2 * (Z ∩ T).card = 4) :=
      le_trans hboth (prob_mono hμ.1.1 fun T ⟨h1, h2⟩ => by have := hD_card T; omega)
    have h4_ν : 1 - 2 * ε - 3 * ε_η / 2 ≤ prob ν (fun T => (D ∩ T).card + 2 * (Z ∩ T).card = 4) := by
      have hnot3 : prob μ (fun T => ¬ (IsTreeOn H.E u T ∧ IsTreeOn H.E v T ∧ IsTreeOn H.E w T)) ≤
          3 * ε_η / 2 := by
        have := prob_add_prob_not hμ.1.1 (fun T => IsTreeOn H.E u T ∧ IsTreeOn H.E v T ∧ IsTreeOn H.E w T)
        linarith only [this, hP3_ge]
      have hsub := prob_card_le_sub_prob_not hμ.1.1
        (fun T => (D ∩ T).card + 2 * (Z ∩ T).card = 4)
        (fun T => IsTreeOn H.E u T ∧ IsTreeOn H.E v T ∧ IsTreeOn H.E w T)
      have hle1 : prob μ (fun T => IsTreeOn H.E u T ∧ IsTreeOn H.E v T ∧ IsTreeOn H.E w T) ≤ 1 :=
        prob_le_one hμ.1.1 _
      have hdiv : prob μ (fun T => (D ∩ T).card + 2 * (Z ∩ T).card = 4 ∧
          (IsTreeOn H.E u T ∧ IsTreeOn H.E v T ∧ IsTreeOn H.E w T)) ≤
          prob ν (fun T => (D ∩ T).card + 2 * (Z ∩ T).card = 4) := by
        rw [prob_cond_eq_div, le_div_iff₀ hP3_pos]
        have hnn := prob_nonneg hμ.1.1 (fun T => (D ∩ T).card + 2 * (Z ∩ T).card = 4 ∧
          (IsTreeOn H.E u T ∧ IsTreeOn H.E v T ∧ IsTreeOn H.E w T))
        nlinarith only [hle1, hnn]
      linarith only [hdiv, hsub, h4_μ, hnot3]
    have hcomp := prob_add_prob_not hTree_ν.1 (fun T => (D ∩ T).card + 2 * (Z ∩ T).card = 4)
    linarith only [hcomp, h4_ν, hε_η]
  -- Log-concavity of `D_T`: `P_ν[D_T = 2] * P_ν[D_T = 4] ≤ P_ν[D_T = 3]^2 ≤ (2.1 ε)^2`.
  let s2 := prob ν (fun T => (D ∩ T).card = 2)
  let s3 := prob ν (fun T => (D ∩ T).card = 3)
  let s4 := prob ν (fun T => (D ∩ T).card = 4)
  have hs3_le : s3 ≤ (21 / 10 : ℝ) * ε := by
    have hle : s3 ≤ prob ν (fun T => (D ∩ T).card + 2 * (Z ∩ T).card ≠ 4) := by
      have hcongr : s3 = prob ν (fun T => (D ∩ T).card = 3 ∧ (Z ∩ T).card ≤ 1) :=
        prob_congr fun T hT => by simp [hZ_le1 T hT]
      rw [hcongr]
      exact prob_mono hTree_ν.1 fun T ⟨h3, hle⟩ => by omega
    linarith only [hle, hbad_le]
  have hlc : s2 * s4 ≤ s3 ^ 2 := by
    by_cases hcard4 : 4 ≤ Fintype.card (Sym2 V)
    · have hproj_prob := isProbMeasure_projection hTree_ν.1 D
      have hproj_SR := srClosedProjection (Sym2 V) ν D hTree_ν.1 hSR_ν
      have hLC := (srRankSeqLogConcave (Sym2 V) (projection ν D) hproj_prob hproj_SR).1
      have h3 := hLC 3 (by omega) (by omega)
      have hrank : ∀ k, rankSeq (projection ν D) k = prob ν (fun T => (D ∩ T).card = k) := fun k => by
        rw [rankSeq_projection]; exact prob_congr fun T _ => by rw [inter_comm]
      simpa [hrank, s2, s3, s4] using h3
    · have hs4_zero : s4 = 0 := by
        have heq : s4 = prob ν (fun _ => False) := prob_congr fun T _ => by
          have hle : (D ∩ T).card ≤ Fintype.card (Sym2 V) := card_le_univ _
          simp only [iff_false]; omega
        rw [heq, prob_false]
      rw [hs4_zero, mul_zero]; exact sq_nonneg s3
  -- Relate `z` and `1 - z` to `s2` and `s4`.
  have hz_le : z ≤ s2 + (21 / 10 : ℝ) * ε := by
    rw [hz_eq1]
    have hsplit : prob ν (fun T => (Z ∩ T).card = 1) ≤
        prob ν (fun T => (D ∩ T).card = 2 ∧ (Z ∩ T).card = 1) +
        prob ν (fun T => (D ∩ T).card + 2 * (Z ∩ T).card ≠ 4) := by
      have h1 : prob ν (fun T => (Z ∩ T).card = 1) =
          prob ν (fun T => (Z ∩ T).card = 1 ∧ (D ∩ T).card + 2 * (Z ∩ T).card = 4) +
          prob ν (fun T => (Z ∩ T).card = 1 ∧ (D ∩ T).card + 2 * (Z ∩ T).card ≠ 4) := by
        rw [← prob_or_of_disjoint (fun _ h => h.2.2 h.1.2)]
        exact prob_congr fun _ _ => by tauto
      rw [h1]
      exact add_le_add
        (prob_mono hTree_ν.1 fun T ⟨h1, h4⟩ => ⟨by omega, h1⟩)
        (prob_mono hTree_ν.1 fun _ h => h.2)
    have h2 : prob ν (fun T => (D ∩ T).card = 2 ∧ (Z ∩ T).card = 1) ≤ s2 :=
      prob_mono hTree_ν.1 fun _ h => h.1
    linarith only [hsplit, h2, hbad_le]
  have h1mz_le : 1 - z ≤ s4 + (21 / 10 : ℝ) * ε := by
    rw [hz_eq0]
    have hsplit : prob ν (fun T => (Z ∩ T).card = 0) ≤
        prob ν (fun T => (D ∩ T).card = 4 ∧ (Z ∩ T).card = 0) +
        prob ν (fun T => (D ∩ T).card + 2 * (Z ∩ T).card ≠ 4) := by
      have h1 : prob ν (fun T => (Z ∩ T).card = 0) =
          prob ν (fun T => (Z ∩ T).card = 0 ∧ (D ∩ T).card + 2 * (Z ∩ T).card = 4) +
          prob ν (fun T => (Z ∩ T).card = 0 ∧ (D ∩ T).card + 2 * (Z ∩ T).card ≠ 4) := by
        rw [← prob_or_of_disjoint (fun _ h => h.2.2 h.1.2)]
        exact prob_congr fun _ _ => by tauto
      rw [h1]
      exact add_le_add
        (prob_mono hTree_ν.1 fun T ⟨h0, h4⟩ => ⟨by omega, h0⟩)
        (prob_mono hTree_ν.1 fun _ h => h.2)
    have h2 : prob ν (fun T => (D ∩ T).card = 4 ∧ (Z ∩ T).card = 0) ≤ s4 :=
      prob_mono hTree_ν.1 fun _ h => h.1
    linarith only [hsplit, h2, hbad_le]
  -- Conclude `z ≤ 3 ε ∨ 1 - 3 ε ≤ z`.
  by_contra hmid
  push Not at hmid
  have hprod : (z - (21 / 10 : ℝ) * ε) * (1 - z - (21 / 10 : ℝ) * ε) ≤ s2 * s4 :=
    mul_le_mul (by linarith only [hz_le]) (by linarith only [h1mz_le])
      (by linarith only [hmid.2, hε_pos]) (prob_nonneg hTree_ν.1 _)
  have hs3_nn : 0 ≤ s3 := prob_nonneg hTree_ν.1 _
  have hs3_sq : s3 ^ 2 ≤ ((21 / 10 : ℝ) * ε) ^ 2 := by nlinarith only [hs3_le, hs3_nn, hε_pos]
  have hz_quad : z * (1 - z) ≤ (21 / 10 : ℝ) * ε := by nlinarith only [hprod, hlc, hs3_sq]
  have hlower : (3 * ε) * (1 - 3 * ε) < z * (1 - z) := by
    nlinarith only [hmid.1, hmid.2]
  nlinarith only [hz_quad, hlower, hε_pos, hε_le]

end MetricTSP

end -- public section
