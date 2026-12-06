module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Farkas
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Real-valued flows and max-flow / min-cut via Farkas' lemma

This module defines real-valued `s`–`t` flows on `Fin n` with nonnegative capacities `W` and proves
weak duality (`flowNetOut_le_cut`) together with max-flow existence from a cut lower bound
(`exists_feasibleFlow_of_two_le_cuts`), using Farkas' lemma (`Matrix.exists_mulVec_le_iff`) and a
threshold-cut decomposition over the sorted values of the dual potential.

(The definitions in `CslibFrontier.Algorithms.Lean.MaxFlow.RealFlow` are not `@[expose]`d, so
downstream modules cannot unfold `IsFeasibleRealFlow` or `realNetOut`; this file supplies a
self-contained, exposed version tailored to the Held–Karp flow formulation.)
-/

@[expose] public section

namespace MetricTSP

open Finset Matrix

/-- Net outflow `∑ w, f (v, w) - ∑ u, f (u, v)` of a directed flow `f` at vertex `v`. -/
def flowNetOut {n : ℕ} (f : Fin n × Fin n → ℝ) (v : Fin n) : ℝ :=
  ∑ w : Fin n, f (v, w) - ∑ u : Fin n, f (u, v)

/-- A feasible real `s`–`t` flow under capacities `W`: every arc value lies in `[0, W u v]`, and
inflow equals outflow at every vertex other than `s` and `t`. -/
def IsFeasibleFlow {n : ℕ} (W : Fin n → Fin n → ℝ) (s t : Fin n)
    (f : Fin n × Fin n → ℝ) : Prop :=
  (∀ u v, 0 ≤ f (u, v)) ∧ (∀ u v, f (u, v) ≤ W u v) ∧
    ∀ w, w ≠ s → w ≠ t → ∑ u : Fin n, f (u, w) = ∑ v : Fin n, f (w, v)

/-- Weak duality: the net outflow of a feasible `s`–`t` flow at `s` is at most the capacity of
every `s`–`t` cut `X`. -/
theorem flowNetOut_le_cut {n : ℕ} {W : Fin n → Fin n → ℝ} {s t : Fin n}
    {f : Fin n × Fin n → ℝ} (hf : IsFeasibleFlow W s t f) {X : Finset (Fin n)}
    (hs : s ∈ X) (ht : t ∉ X) :
    flowNetOut f s ≤ ∑ u ∈ X, ∑ v ∈ univ \ X, W u v := by
  have hzero : ∀ x ∈ X, x ≠ s → flowNetOut f x = 0 := by
    intro x hx hxs
    have hxt : x ≠ t := fun h => ht (h ▸ hx)
    rw [flowNetOut, hf.2.2 x hxs hxt, sub_self]
  have hsplit (x : Fin n) : flowNetOut f x =
      (∑ v ∈ univ \ X, f (x, v) - ∑ v ∈ univ \ X, f (v, x)) +
      (∑ v ∈ X, f (x, v) - ∑ v ∈ X, f (v, x)) := by
    rw [flowNetOut, ← sum_sdiff (subset_univ X) (f := fun v => f (x, v)),
      ← sum_sdiff (subset_univ X) (f := fun v => f (v, x))]
    ring
  have hval : flowNetOut f s =
      ∑ u ∈ X, ∑ v ∈ univ \ X, f (u, v) - ∑ u ∈ X, ∑ v ∈ univ \ X, f (v, u) := by
    rw [← sum_eq_single_of_mem s hs hzero, sum_congr rfl fun x _ => hsplit x,
      sum_add_distrib, sum_sub_distrib, sum_sub_distrib,
      sum_comm (s := X) (t := X) (f := fun x v => f (v, x)), sub_self, add_zero]
  rw [hval]
  have h1 : ∑ u ∈ X, ∑ v ∈ univ \ X, f (u, v) ≤ ∑ u ∈ X, ∑ v ∈ univ \ X, W u v :=
    sum_le_sum fun u _ => sum_le_sum fun v _ => hf.2.1 u v
  have h2 : 0 ≤ ∑ u ∈ X, ∑ v ∈ univ \ X, f (v, u) :=
    sum_nonneg fun u _ => sum_nonneg fun v _ => hf.1 v u
  linarith

/-- Telescoping threshold-cut identity on a sorted list `rs`: summing `p.2 - p.1` over consecutive
pairs `(p.1, p.2)` with `b < p.2 ≤ a` yields `max (a - b) 0`. -/
private theorem sum_zip_threshold_eq_max_sub :
    ∀ {rs : List ℝ}, rs.Pairwise (· ≤ ·) → ∀ {a b : ℝ}, a ∈ rs → b ∈ rs →
      ((rs.zip rs.tail).map fun p => if p.2 ≤ a ∧ ¬ p.2 ≤ b then p.2 - p.1 else 0).sum =
        max (a - b) 0
  | [], _, _, _, ha, _ => by cases ha
  | [x], _, a, b, ha, hb => by
    simp only [List.mem_singleton] at ha hb
    subst ha; subst hb
    simp
  | x :: y :: rest, hsort, a, b, ha, hb => by
    have hxy : x ≤ y := (List.pairwise_cons.mp hsort).1 y List.mem_cons_self
    have hsort' : (y :: rest).Pairwise (· ≤ ·) := (List.pairwise_cons.mp hsort).2
    have hle_tail : ∀ z ∈ y :: rest, y ≤ z := by
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hz'
      · exact le_rfl
      · exact (List.pairwise_cons.mp hsort').1 z hz'
    simp only [List.tail_cons, List.zip_cons_cons, List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp ha with hax | ha'
    · subst hax
      have hxb : a ≤ b := by
        rcases List.mem_cons.mp hb with hba | hb'
        · subst hba; exact le_rfl
        · exact hxy.trans (hle_tail b hb')
      have hzero_tail : ∀ p ∈ (y :: rest).zip rest,
          (if p.2 ≤ a ∧ ¬ p.2 ≤ b then p.2 - p.1 else 0) = 0 := by
        intro p _
        split_ifs with h
        · exact absurd (h.1.trans hxb) h.2
        · rfl
      have hfirst : (if y ≤ a ∧ ¬ y ≤ b then y - a else 0) = 0 := by
        split_ifs with h
        · exact absurd (h.1.trans hxb) h.2
        · rfl
      rw [hfirst, zero_add, List.sum_eq_zero]
      · simp [sub_nonpos.mpr hxb]
      · intro r hr
        rcases List.mem_map.mp hr with ⟨p, hp, rfl⟩
        exact hzero_tail p hp
    · have hya : y ≤ a := hle_tail a ha'
      rcases List.mem_cons.mp hb with hbx | hb'
      · subst hbx
        have hfirst : (if y ≤ a ∧ ¬ y ≤ b then y - b else 0) = y - b := by
          split_ifs with h
          · rfl
          · have : y ≤ b := by tauto
            linarith
        have hpair_ge : ∀ (L : List ℝ), L.Pairwise (· ≤ ·) → ∀ p ∈ L.zip L.tail,
            p.1 ≤ p.2 ∧ p.1 ∈ L := by
          intro L
          induction L with
          | nil => intro _ _ hp; simp at hp
          | cons u Us ih =>
            intro hL p hp
            cases Us with
            | nil => simp at hp
            | cons v Vs =>
              simp only [List.tail_cons, List.zip_cons_cons, List.mem_cons] at hp
              rcases hp with rfl | hp'
              · exact ⟨(List.pairwise_cons.mp hL).1 v List.mem_cons_self, List.mem_cons_self⟩
              · obtain ⟨h1, h2⟩ := ih (List.pairwise_cons.mp hL).2 p hp'
                exact ⟨h1, List.mem_cons_of_mem u h2⟩
        have hcongr : ((y :: rest).zip rest).map (fun p => if p.2 ≤ a ∧ ¬ p.2 ≤ b then p.2 - p.1 else 0) =
            ((y :: rest).zip (y :: rest).tail).map (fun p => if p.2 ≤ a ∧ ¬ p.2 ≤ y then p.2 - p.1 else 0) := by
          rw [List.tail_cons]
          refine List.map_congr_left fun p hp => ?_
          obtain ⟨h12, hp1⟩ := hpair_ge (y :: rest) hsort' p hp
          have hyp1 : y ≤ p.1 := hle_tail p.1 hp1
          by_cases hy2 : p.2 ≤ y
          · have : p.2 - p.1 = 0 := by linarith
            simp [this]
          · have hb2 : ¬ p.2 ≤ b := fun h => hy2 (h.trans hxy)
            simp [hy2, hb2]
        have hih := sum_zip_threshold_eq_max_sub hsort' ha' List.mem_cons_self
        rw [hfirst, hcongr, hih, max_eq_left (sub_nonneg.mpr hya),
          max_eq_left (sub_nonneg.mpr (hxy.trans hya))]
        ring
      · have hyb : y ≤ b := hle_tail b hb'
        have hfirst : (if y ≤ a ∧ ¬ y ≤ b then y - x else 0) = 0 := by
          simp [hyb]
        rw [hfirst, zero_add]
        exact sum_zip_threshold_eq_max_sub hsort' ha' hb'

/-- Telescoping sum of `p.2 - p.1` over consecutive pairs of a nonempty list. -/
private theorem sum_zip_sub :
    ∀ (x : ℝ) (rest : List ℝ),
      (((x :: rest).zip rest).map fun p => p.2 - p.1).sum =
        (x :: rest).getLast (List.cons_ne_nil _ _) - x
  | x, [] => by simp
  | x, y :: rest => by
    simp only [List.zip_cons_cons, List.map_cons, List.sum_cons, List.getLast_cons_cons]
    have ih := sum_zip_sub y rest
    linarith

/-- Clamping `x ↦ min α (max 0 x)` does not increase positive differences `max (u - v) 0`. -/
private theorem max_sub_clamp_le {α : ℝ} (hα : 0 ≤ α) (a b : ℝ) :
    max (min α (max 0 a) - min α (max 0 b)) 0 ≤ max (a - b) 0 := by
  have hclamp : ∀ x y : ℝ, min α (max 0 x) - min α (max 0 y) ≤ max (x - y) 0 := by
    intro x y
    rcases le_total x y with hxy | hyx
    · have hmono : min α (max 0 x) ≤ min α (max 0 y) :=
        min_le_min_left α (max_le_max_left 0 hxy)
      linarith [le_max_right (x - y) 0]
    · have h1 : min α (max 0 x) ≤ α := min_le_left _ _
      have h2 : min α (max 0 x) ≤ max 0 x := min_le_right _ _
      have h3 : 0 ≤ min α (max 0 y) := le_min hα (le_max_left _ _)
      rcases le_total 0 x with hx0 | hx0 <;> rcases le_total x α with hxα | hxα <;>
        rcases le_total 0 y with hy0 | hy0 <;> rcases le_total y α with hyα | hyα
      all_goals
        simp only [max_eq_right, max_eq_left, min_eq_right, min_eq_left, *] at *
        linarith [le_max_left (x - y) 0, le_max_right (x - y) 0]
  exact max_le (hclamp a b) (le_max_right _ _)

/-- **Max-flow existence from a cut lower bound** (proved from Farkas' lemma via threshold cuts):
if `W ≥ 0` and every `s`–`t` cut has weight at least `2`, then there is a feasible `s`–`t` flow of
net outflow at least `2`. -/
theorem exists_feasibleFlow_of_two_le_cuts {n : ℕ} {W : Fin n → Fin n → ℝ}
    (hW : ∀ u v, 0 ≤ W u v) {s t : Fin n} (hst : s ≠ t)
    (hcut : ∀ X : Finset (Fin n), s ∈ X → t ∉ X → 2 ≤ ∑ u ∈ X, ∑ v ∈ univ \ X, W u v) :
    ∃ f : Fin n × Fin n → ℝ, IsFeasibleFlow W s t f ∧ 2 ≤ flowNetOut f s := by
  classical
  let inflow : Fin n → Fin n × Fin n → ℝ :=
    fun v e => (if e.2 = v then 1 else 0) - (if e.1 = v then 1 else 0)
  have hinflow_dot (v : Fin n) (f : Fin n × Fin n → ℝ) :
      inflow v ⬝ᵥ f = ∑ u : Fin n, f (u, v) - ∑ w : Fin n, f (v, w) := by
    simp only [dotProduct, inflow, sub_mul, ite_mul, one_mul, zero_mul, sum_sub_distrib,
      Fintype.sum_prod_type]
    congr 1
    · simp
    · rw [sum_eq_single v (fun a _ ha => by simp [ha]) (by simp)]
      simp
  let C : Matrix (Fin n) (Fin n × Fin n) ℝ :=
    Matrix.of fun v e => if v = s ∨ v = t then 0 else inflow v e
  let outRow : Matrix Unit (Fin n × Fin n) ℝ := Matrix.of fun _ e => inflow s e
  let M : Matrix ((Fin n × Fin n) ⊕ (Fin n × Fin n) ⊕ (Fin n ⊕ Fin n) ⊕ Unit)
      (Fin n × Fin n) ℝ :=
    fromRows 1 (fromRows (-1) (fromRows (fromRows C (-C)) outRow))
  let b : (Fin n × Fin n) ⊕ (Fin n × Fin n) ⊕ (Fin n ⊕ Fin n) ⊕ Unit → ℝ :=
    Sum.elim (fun e => W e.1 e.2) (Sum.elim 0 (Sum.elim (Sum.elim 0 0) (fun _ => -2)))
  suffices hfeas : ∃ f : Fin n × Fin n → ℝ, M *ᵥ f ≤ b by
    obtain ⟨f, hf⟩ := hfeas
    refine ⟨f, ⟨?_, ?_, ?_⟩, ?_⟩
    · intro u v
      have h := hf (.inr (.inl (u, v)))
      simp only [M, b, fromRows_mulVec, neg_mulVec, one_mulVec, Sum.elim_inr, Sum.elim_inl,
        Pi.neg_apply, Pi.zero_apply, neg_nonpos] at h
      exact h
    · intro u v
      have h := hf (.inl (u, v))
      simp only [M, b, fromRows_mulVec, one_mulVec, Sum.elim_inl] at h
      exact h
    · intro w hws hwt
      have h1 := hf (.inr (.inr (.inl (.inl w))))
      have h2 := hf (.inr (.inr (.inl (.inr w))))
      simp only [M, b, fromRows_mulVec, neg_mulVec, Sum.elim_inr, Sum.elim_inl, Pi.neg_apply,
        Pi.zero_apply] at h1 h2
      simp only [C, mulVec, Matrix.of_apply, hws, hwt, or_self, ↓reduceIte, hinflow_dot] at h1 h2
      linarith
    · have h := hf (.inr (.inr (.inr ())))
      simp only [M, b, fromRows_mulVec, Sum.elim_inr] at h
      simp only [outRow, mulVec, Matrix.of_apply, hinflow_dot] at h
      unfold flowNetOut
      linarith
  rw [Matrix.exists_mulVec_le_iff]
  intro y hy hyM
  let yCap : Fin n × Fin n → ℝ := fun e => y (.inl e)
  let yNN : Fin n × Fin n → ℝ := fun e => y (.inr (.inl e))
  let yP : Fin n → ℝ := fun v => y (.inr (.inr (.inl (.inl v))))
  let yN : Fin n → ℝ := fun v => y (.inr (.inr (.inl (.inr v))))
  let α : ℝ := y (.inr (.inr (.inr ())))
  have hα : 0 ≤ α := hy _
  let p : Fin n → ℝ := fun v =>
    if v = s then α else if v = t then 0 else yP v - yN v
  have hp_s : p s = α := by simp [p]
  have hp_t : p t = 0 := by simp [p, hst.symm]
  have hdual_e : ∀ u v : Fin n, max (p u - p v) 0 ≤ yCap (u, v) := by
    intro u v
    have h0 := congr_fun hyM (u, v)
    have hcomp : ∀ (g : Fin n → ℝ),
        ∑ w : Fin n, g w * (if w = s ∨ w = t then (0 : ℝ) else inflow w (u, v)) =
          (if v = s ∨ v = t then 0 else g v) - (if u = s ∨ u = t then 0 else g u) := by
      intro g
      have hstep (w : Fin n) :
          g w * (if w = s ∨ w = t then (0 : ℝ) else inflow w (u, v)) =
            (if v = w then (if w = s ∨ w = t then 0 else g w) else 0) -
            (if u = w then (if w = s ∨ w = t then 0 else g w) else 0) := by
        dsimp only [inflow]
        by_cases hst' : w = s ∨ w = t <;> by_cases hwv : v = w <;> by_cases hwu : u = w
        all_goals simp [hst', hwv, hwu]
      simp only [hstep, sum_sub_distrib, sum_ite_eq, mem_univ, ↓reduceIte]
    have hvec : (y ᵥ* M) (u, v) =
        yCap (u, v) - yNN (u, v) +
          (∑ w : Fin n, yP w * C w (u, v) - ∑ w : Fin n, yN w * C w (u, v)) +
          α * inflow s (u, v) := by
      simp only [M, vecMul, dotProduct, Fintype.sum_sum_type, fromRows_apply_inl,
        fromRows_apply_inr, Matrix.one_apply, Matrix.neg_apply, mul_ite, mul_one, mul_zero,
        mul_neg, sum_ite_eq', mem_univ, ↓reduceIte, Fintype.sum_unique, outRow,
        Matrix.of_apply, sum_neg_distrib, yCap, yNN, yP, yN, α]
      ring
    have hcalc : (y ᵥ* M) (u, v) = yCap (u, v) - yNN (u, v) + p v - p u := by
      have hp_eq (w : Fin n) :
          (if w = s ∨ w = t then (0 : ℝ) else yP w) - (if w = s ∨ w = t then 0 else yN w) +
            α * (if w = s then 1 else 0) = p w := by
        dsimp only [p]
        by_cases h1 : w = s
        · subst h1; simp
        · by_cases h2 : w = t <;> simp [h1, h2]
      rw [hvec]
      dsimp only [C, Matrix.of_apply]
      rw [hcomp yP, hcomp yN]
      dsimp only [inflow]
      linarith [hp_eq u, hp_eq v]
    rw [hcalc, Pi.zero_apply] at h0
    have hnn : 0 ≤ yNN (u, v) := hy _
    have hcap : 0 ≤ yCap (u, v) := hy _
    exact max_le (by linarith) hcap
  let q : Fin n → ℝ := fun v => min α (max 0 (p v))
  have hqs : q s = α := by simp [q, hp_s, hα]
  have hqt : q t = 0 := by simp [q, hp_t, hα]
  have hq_bounds : ∀ v : Fin n, 0 ≤ q v ∧ q v ≤ α := fun v =>
    ⟨le_min hα (le_max_left _ _), min_le_left _ _⟩
  let vals : Finset ℝ := univ.image q
  let rs : List ℝ := vals.sort (· ≤ ·)
  have hrs_sort : rs.Pairwise (· ≤ ·) := Finset.pairwise_sort vals (· ≤ ·)
  have hmem_rs : ∀ v : Fin n, q v ∈ rs := fun v =>
    (Finset.mem_sort (· ≤ ·)).mpr (Finset.mem_image.mpr ⟨v, mem_univ v, rfl⟩)
  have hrs_ne : rs ≠ [] := by
    intro h
    have := hmem_rs t
    rw [h] at this
    cases this
  have hhead_le : ∀ r ∈ rs, rs.head hrs_ne ≤ r := by
    have haux : ∀ (L : List ℝ) (hL : L ≠ []), L.Pairwise (· ≤ ·) → ∀ r ∈ L, L.head hL ≤ r := by
      intro L hL hsort r hr
      cases L with
      | nil => exact absurd rfl hL
      | cons x rest =>
        rcases List.mem_cons.mp hr with rfl | hr'
        · exact le_rfl
        · exact (List.pairwise_cons.mp hsort).1 r hr'
    exact haux rs hrs_ne hrs_sort
  have hle_last : ∀ r ∈ rs, r ≤ rs.getLast hrs_ne := by
    intro r hr
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hr
    have hlast : rs.getLast hrs_ne = rs[rs.length - 1]'(by omega) := List.getLast_eq_getElem hrs_ne
    rw [hlast]
    by_cases hlt : i < rs.length - 1
    · exact List.pairwise_iff_getElem.mp hrs_sort i (rs.length - 1) hi (by omega) hlt
    · have : i = rs.length - 1 := by omega
      subst this; exact le_rfl
  have hhead_eq : rs.head hrs_ne = 0 := by
    apply le_antisymm
    · rw [← hqt]; exact hhead_le _ (hmem_rs t)
    · have hmem : rs.head hrs_ne ∈ vals := (Finset.mem_sort (· ≤ ·)).mp (List.head_mem hrs_ne)
      obtain ⟨v, _, hv⟩ := Finset.mem_image.mp hmem
      rw [← hv]; exact (hq_bounds v).1
  have hlast_eq : rs.getLast hrs_ne = α := by
    apply le_antisymm
    · have hmem : rs.getLast hrs_ne ∈ vals := (Finset.mem_sort (· ≤ ·)).mp (List.getLast_mem hrs_ne)
      obtain ⟨v, _, hv⟩ := Finset.mem_image.mp hmem
      rw [← hv]; exact (hq_bounds v).2
    · rw [← hqs]; exact hle_last _ (hmem_rs s)
  have h2α_le : 2 * α ≤ ∑ u : Fin n, ∑ v : Fin n, max (q u - q v) 0 * W u v := by
    have hsum_id : ∑ u : Fin n, ∑ v : Fin n, max (q u - q v) 0 * W u v =
        ((rs.zip rs.tail).map fun pr =>
          (pr.2 - pr.1) * ∑ u ∈ univ.filter (fun v => pr.2 ≤ q v),
            ∑ v ∈ univ \ univ.filter (fun v => pr.2 ≤ q v), W u v).sum := by
      have hrhs : ∀ pr : ℝ × ℝ,
          (pr.2 - pr.1) * ∑ u ∈ univ.filter (fun v => pr.2 ≤ q v),
              ∑ v ∈ univ \ univ.filter (fun v => pr.2 ≤ q v), W u v =
            ∑ u : Fin n, ∑ v : Fin n,
              (if pr.2 ≤ q u ∧ ¬ pr.2 ≤ q v then pr.2 - pr.1 else 0) * W u v := by
        intro pr
        rw [Finset.mul_sum]
        have h1 : ∀ u : Fin n,
            ∑ v ∈ univ \ univ.filter (fun v => pr.2 ≤ q v), W u v =
              ∑ v : Fin n, if ¬ pr.2 ≤ q v then W u v else 0 := by
          intro u
          rw [Finset.sdiff_eq_filter, Finset.sum_filter]
          refine Finset.sum_congr rfl fun v _ => by simp
        simp_rw [h1, Finset.sum_filter, Finset.mul_sum]
        refine Finset.sum_congr rfl fun u _ => ?_
        by_cases hu : pr.2 ≤ q u
        · simp only [hu, ↓reduceIte, true_and]
          refine Finset.sum_congr rfl fun v _ => by split_ifs <;> ring
        · simp only [hu, ↓reduceIte, false_and, zero_mul, Finset.sum_const_zero]
      simp_rw [hrhs]
      have hswap : ∀ (L : List (ℝ × ℝ)),
          (L.map fun pr => ∑ u : Fin n, ∑ v : Fin n,
            (if pr.2 ≤ q u ∧ ¬ pr.2 ≤ q v then pr.2 - pr.1 else 0) * W u v).sum =
          ∑ u : Fin n, ∑ v : Fin n,
            (L.map fun pr => if pr.2 ≤ q u ∧ ¬ pr.2 ≤ q v then pr.2 - pr.1 else 0).sum * W u v := by
        intro L
        induction L with
        | nil => simp
        | cons pr Ls ih =>
          simp only [List.map_cons, List.sum_cons, ih, add_mul, Finset.sum_add_distrib]
      rw [hswap]
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
      rw [sum_zip_threshold_eq_max_sub hrs_sort (hmem_rs u) (hmem_rs v)]
    rw [hsum_id]
    have hpair_le : ∀ pr ∈ rs.zip rs.tail,
        2 * (pr.2 - pr.1) ≤
          (pr.2 - pr.1) * ∑ u ∈ univ.filter (fun v => pr.2 ≤ q v),
            ∑ v ∈ univ \ univ.filter (fun v => pr.2 ≤ q v), W u v := by
      intro pr hpr
      have hmem_pair : pr.1 ≤ pr.2 ∧ pr.1 ∈ rs ∧ pr.2 ∈ rs := by
        have haux : ∀ (L : List ℝ), L.Pairwise (· ≤ ·) → ∀ p ∈ L.zip L.tail,
            p.1 ≤ p.2 ∧ p.1 ∈ L ∧ p.2 ∈ L := by
          intro L
          induction L with
          | nil => intro _ _ hp; simp at hp
          | cons a Ls ih =>
            intro hL p hp
            cases Ls with
            | nil => simp at hp
            | cons b Ls' =>
              simp only [List.tail_cons, List.zip_cons_cons, List.mem_cons] at hp
              rcases hp with rfl | hp'
              · exact ⟨(List.pairwise_cons.mp hL).1 b List.mem_cons_self,
                  List.mem_cons_self, List.mem_cons_of_mem a List.mem_cons_self⟩
              · obtain ⟨h1, h2, h3⟩ := ih (List.pairwise_cons.mp hL).2 p hp'
                exact ⟨h1, List.mem_cons_of_mem a h2, List.mem_cons_of_mem a h3⟩
        exact haux rs hrs_sort pr hpr
      rcases eq_or_lt_of_le hmem_pair.1 with heq | hlt
      · simp [heq]
      · have hpr1_nonneg : 0 ≤ pr.1 := by
          rw [← hhead_eq]; exact hhead_le pr.1 hmem_pair.2.1
        have hpr2_le : pr.2 ≤ α := by
          rw [← hlast_eq]; exact hle_last pr.2 hmem_pair.2.2
        have hsX : s ∈ univ.filter (fun v => pr.2 ≤ q v) :=
          mem_filter.mpr ⟨mem_univ s, hqs ▸ hpr2_le⟩
        have htX : t ∉ univ.filter (fun v => pr.2 ≤ q v) := by
          simp only [mem_filter, mem_univ, true_and, hqt]
          linarith
        have hc := hcut _ hsX htX
        nlinarith
    have hlist_le : ∀ (L : List (ℝ × ℝ)) (f g : ℝ × ℝ → ℝ),
        (∀ x ∈ L, f x ≤ g x) → (L.map f).sum ≤ (L.map g).sum := by
      intro L f g hfg
      induction L with
      | nil => exact le_rfl
      | cons a Ls ih =>
        simp only [List.map_cons, List.sum_cons]
        exact add_le_add (hfg a List.mem_cons_self)
          (ih fun x hx => hfg x (List.mem_cons_of_mem a hx))
    have htele : ((rs.zip rs.tail).map fun pr => 2 * (pr.2 - pr.1)).sum = 2 * α := by
      cases h : rs with
      | nil => exact absurd h hrs_ne
      | cons x rest =>
        have hx0 : x = 0 := by
          have := hhead_eq
          simp only [h, List.head_cons] at this
          exact this
        have hlast' : (x :: rest).getLast (List.cons_ne_nil _ _) = α := by
          simpa [h] using hlast_eq
        have hmul_sum : ∀ L : List (ℝ × ℝ),
            (L.map fun pr => 2 * (pr.2 - pr.1)).sum = 2 * (L.map fun pr => pr.2 - pr.1).sum := by
          intro L; induction L with | nil => simp | cons a Ls ih => simp [ih, mul_add]
        rw [List.tail_cons, hmul_sum, sum_zip_sub, hlast', hx0, sub_zero]
    rw [← htele]
    exact hlist_le _ _ _ hpair_le
  have hstep : ∑ u : Fin n, ∑ v : Fin n, max (q u - q v) 0 * W u v ≤
      ∑ u : Fin n, ∑ v : Fin n, yCap (u, v) * W u v :=
    sum_le_sum fun u _ => sum_le_sum fun v _ =>
      mul_le_mul_of_nonneg_right ((max_sub_clamp_le hα (p u) (p v)).trans (hdual_e u v)) (hW u v)
  have hyb : y ⬝ᵥ b = (∑ u : Fin n, ∑ v : Fin n, yCap (u, v) * W u v) - 2 * α := by
    simp only [dotProduct, b, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply,
      mul_zero, sum_const_zero, add_zero, Fintype.sum_prod_type, Fintype.sum_unique, yCap, α]
    ring
  linarith

end MetricTSP
