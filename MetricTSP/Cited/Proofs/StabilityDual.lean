module

public import MetricTSP.Cited.Proofs.StabilityKL

import MetricTSP.Cited.Proofs.GreedySpanningTree
import MetricTSP.Cited.StronglyRayleigh
import Mathlib.Data.List.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Bounded near-optimal dual vectors via greedy truncation

Proves `exists_bounded_near_optimal_dual`, the specialization of `[SV19, Theorem 7]` to spanning
tree distributions: given any spanning tree distribution `q` with marginals `θ`, any dual vector
`y : Sym2 V → ℝ`, and any threshold `Δ > 0`, there is a truncated dual vector `y'` with
`|y' e| ≤ |E| · Δ` on `E` whose dual objective `dualObj E θ y'` increases by at most
`|E| · |spanningTrees E| · exp(-Δ)`.

The proof sorts `E` by decreasing `y`, invokes `exists_simultaneous_max_spanningTree` to get a
greedy spanning tree `T*` maximizing `|T ∩ E_k|` simultaneously for all prefixes `E_k`, shifts `y`
by a constant (leaving `dualObj` unchanged), and truncates each nonnegative cone coefficient to at
most `Δ` one coordinate at a time.
-/

@[expose] public section

namespace MetricTSP

open Finset

/-! ### Shift invariance and prefix marginal bound -/

private theorem dualObj_shift {V : Type*} [Fintype V] [DecidableEq V]
    {E : Finset (Sym2 V)} {q : Finset (Sym2 V) → ℝ} {θ : Sym2 V → ℝ}
    (hE : ∀ e ∈ E, ¬ e.IsDiag)
    (hq : IsSpanningTreeDist E q) (hθ : HasMarginals q E θ)
    (y : Sym2 V → ℝ) (c : ℝ) :
    dualObj E θ (fun e => if e ∈ E then y e - c else 0) = dualObj E θ y := by
  classical
  have hΩ : (spanningTrees E).Nonempty := spanningTrees_nonempty_of_dist hq
  let d : ℝ := ((Fintype.card V - 1 : ℕ) : ℝ)
  have hmem_of_ne : ∀ T, q T ≠ 0 → T ∈ spanningTrees E := fun T hne =>
    let hT := hq.2 T hne
    mem_filter.mpr ⟨mem_powerset.mpr hT.1, hT⟩
  have hq_sum_Ω : ∑ T ∈ spanningTrees E, q T = 1 := by
    rw [← hq.1.2]
    refine sum_subset (subset_univ _) fun T _ hnot => ?_
    by_contra hne
    exact hnot (hmem_of_ne T hne)
  have hZ : dualZ E (fun e => if e ∈ E then y e - c else 0) =
      Real.exp (-(d * c)) * dualZ E y := by
    unfold dualZ
    rw [mul_sum]
    refine sum_congr rfl fun T hT => ?_
    have htree : IsSpanningTree E T := (mem_filter.mp hT).2
    have hsumT : ∑ e ∈ T, (if e ∈ E then y e - c else 0) = (∑ e ∈ T, y e) - d * c := by
      have h1 : ∑ e ∈ T, (if e ∈ E then y e - c else 0) = ∑ e ∈ T, (y e - c) :=
        sum_congr rfl fun e he => by simp [htree.1 he]
      rw [h1, sum_sub_distrib, sum_const, nsmul_eq_mul, isSpanningTree_card hE htree]
    rw [hsumT, sub_eq_add_neg, Real.exp_add, mul_comm]
  have hθ_sum : ∑ e ∈ E, θ e = d := by
    have h1 : ∑ e ∈ E, θ e = ∑ T ∈ spanningTrees E, q T * (T.card : ℝ) := by
      have hmarg : ∀ e ∈ E, θ e = ∑ T ∈ spanningTrees E, if e ∈ T then q T else 0 := by
        intro e he
        rw [← hθ e he]
        unfold marginal prob
        symm
        refine (sum_subset (subset_univ _) fun T _ hnot => ?_).trans
          (sum_congr rfl fun T _ => by by_cases h : e ∈ T <;> simp [h])
        by_cases heT : e ∈ T
        · simp only [heT, ↓reduceIte]
          by_contra hne
          exact hnot (hmem_of_ne T hne)
        · simp [heT]
      rw [sum_congr rfl hmarg, sum_comm]
      refine sum_congr rfl fun T hT => ?_
      have hTE : T ⊆ E := (mem_filter.mp hT).2.1
      rw [← sum_filter]
      have hfilt : E.filter (fun e => e ∈ T) = T := by
        ext e; simp only [mem_filter, and_iff_right_iff_imp]; exact fun he => hTE he
      rw [hfilt, sum_const, nsmul_eq_mul, mul_comm]
    rw [h1]
    have h2 : ∑ T ∈ spanningTrees E, q T * (T.card : ℝ) = ∑ T ∈ spanningTrees E, q T * d :=
      sum_congr rfl fun T hT => by rw [isSpanningTree_card hE (mem_filter.mp hT).2]
    rw [h2, ← sum_mul, hq_sum_Ω, one_mul]
  have hlin : ∑ e ∈ E, (if e ∈ E then y e - c else 0) * θ e =
      (∑ e ∈ E, y e * θ e) - d * c := by
    have h1 : ∑ e ∈ E, (if e ∈ E then y e - c else 0) * θ e =
        ∑ e ∈ E, (y e * θ e - c * θ e) :=
      sum_congr rfl fun e he => by simp only [he, ↓reduceIte]; ring
    rw [h1, sum_sub_distrib, ← mul_sum, hθ_sum]
    ring
  unfold dualObj
  rw [hZ, Real.log_mul (Real.exp_pos _).ne' (dualZ_pos hΩ y).ne', Real.log_exp, hlin]
  ring

private theorem sum_θ_subset_le_max {V : Type*} [Fintype V] [DecidableEq V]
    {E F : Finset (Sym2 V)} {q : Finset (Sym2 V) → ℝ} {θ : Sym2 V → ℝ}
    (hq : IsSpanningTreeDist E q) (hθ : HasMarginals q E θ)
    (hFE : F ⊆ E) {r : ℕ} (hr : ∀ T ∈ spanningTrees E, (T ∩ F).card ≤ r) :
    ∑ e ∈ F, θ e ≤ (r : ℝ) := by
  classical
  have hmem_of_ne : ∀ T, q T ≠ 0 → T ∈ spanningTrees E := fun T hne =>
    let hT := hq.2 T hne
    mem_filter.mpr ⟨mem_powerset.mpr hT.1, hT⟩
  have hq_sum_Ω : ∑ T ∈ spanningTrees E, q T = 1 := by
    rw [← hq.1.2]
    refine sum_subset (subset_univ _) fun T _ hnot => ?_
    by_contra hne
    exact hnot (hmem_of_ne T hne)
  have hmarg : ∀ e ∈ F, θ e = ∑ T ∈ spanningTrees E, if e ∈ T then q T else 0 := by
    intro e he
    rw [← hθ e (hFE he)]
    unfold marginal prob
    symm
    refine (sum_subset (subset_univ _) fun T _ hnot => ?_).trans
      (sum_congr rfl fun T _ => by by_cases h : e ∈ T <;> simp [h])
    by_cases heT : e ∈ T
    · simp only [heT, ↓reduceIte]
      by_contra hne
      exact hnot (hmem_of_ne T hne)
    · simp [heT]
  have hEq : ∑ e ∈ F, θ e = ∑ T ∈ spanningTrees E, q T * ((T ∩ F).card : ℝ) := by
    rw [sum_congr rfl hmarg, sum_comm]
    refine sum_congr rfl fun T _ => ?_
    rw [← sum_filter]
    have hfilt : F.filter (fun e => e ∈ T) = T ∩ F := by
      ext e; simp [and_comm]
    rw [hfilt, sum_const, nsmul_eq_mul, mul_comm]
  rw [hEq]
  calc ∑ T ∈ spanningTrees E, q T * ((T ∩ F).card : ℝ)
      ≤ ∑ T ∈ spanningTrees E, q T * (r : ℝ) :=
        sum_le_sum fun T hT => mul_le_mul_of_nonneg_left (by exact_mod_cast hr T hT) (hq.1.1 T)
    _ = (∑ T ∈ spanningTrees E, q T) * (r : ℝ) := (sum_mul _ _ _).symm
    _ = (r : ℝ) := by rw [hq_sum_Ω, one_mul]

/-! ### Cone representation and one-step truncation -/

private def coneVec {V : Type*} [DecidableEq V] {k : ℕ}
    (P : Fin k → Finset (Sym2 V)) (α : Fin k → ℝ) : Sym2 V → ℝ :=
  fun e => ∑ i : Fin k, if e ∈ P i then α i else 0

private theorem sum_coneVec {V : Type*} [DecidableEq V] {k : ℕ}
    (P : Fin k → Finset (Sym2 V)) (α : Fin k → ℝ) (T : Finset (Sym2 V)) :
    ∑ e ∈ T, coneVec P α e = ∑ i : Fin k, α i * ((T ∩ P i).card : ℝ) := by
  unfold coneVec
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_filter]
  have hfilt : T.filter (fun e => e ∈ P i) = T ∩ P i := by ext e; simp
  rw [hfilt, sum_const, nsmul_eq_mul, mul_comm]

private theorem coneVec_update {V : Type*} [DecidableEq V] {k : ℕ}
    (P : Fin k → Finset (Sym2 V)) (α : Fin k → ℝ) (j : Fin k) (val : ℝ) (e : Sym2 V) :
    coneVec P (Function.update α j val) e =
      coneVec P α e + (if e ∈ P j then val - α j else 0) := by
  unfold coneVec
  have h1 : ∀ i : Fin k,
      (if e ∈ P i then Function.update α j val i else 0) =
      (if e ∈ P i then α i else 0) +
        (if i = j then (if e ∈ P j then val - α j else 0) else 0) := by
    intro i
    by_cases hij : i = j
    · subst hij
      by_cases he : e ∈ P i <;> simp [he]
    · simp [hij]
  rw [sum_congr rfl fun i _ => h1 i, sum_add_distrib, sum_ite_eq' univ j]
  simp

private theorem truncate_step {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ}
    {E : Finset (Sym2 V)} {q : Finset (Sym2 V) → ℝ} {θ : Sym2 V → ℝ}
    (hq : IsSpanningTreeDist E q) (hθ : HasMarginals q E θ)
    (P : Fin k → Finset (Sym2 V)) (hPE : ∀ i, P i ⊆ E)
    {T_star : Finset (Sym2 V)} (hT_star : T_star ∈ spanningTrees E)
    (hmax : ∀ (i : Fin k) (T : Finset (Sym2 V)), T ∈ spanningTrees E →
      (T ∩ P i).card ≤ (T_star ∩ P i).card)
    (α : Fin k → ℝ) (hα : ∀ i, 0 ≤ α i) (j : Fin k) {Δ : ℝ} (hΔ : 0 < Δ) :
    dualObj E θ (coneVec P (Function.update α j (min (α j) Δ))) ≤
      dualObj E θ (coneVec P α) + ((spanningTrees E).card : ℝ) * Real.exp (-Δ) := by
  classical
  have hΩ : (spanningTrees E).Nonempty := ⟨T_star, hT_star⟩
  by_cases hle : α j ≤ Δ
  · have hmin : min (α j) Δ = α j := min_eq_left hle
    rw [hmin, Function.update_eq_self]
    have hnn : 0 ≤ ((spanningTrees E).card : ℝ) * Real.exp (-Δ) :=
      mul_nonneg (Nat.cast_nonneg _) (Real.exp_pos _).le
    linarith
  · push Not at hle
    have hmin : min (α j) Δ = Δ := min_eq_right hle.le
    rw [hmin]
    set α' := Function.update α j Δ
    set t := α j - Δ with ht_def
    have ht_pos : 0 < t := by linarith
    have hα'_nn : ∀ i, 0 ≤ α' i := by
      intro i
      by_cases hij : i = j
      · subst hij; simp [α', hΔ.le]
      · simp [α', hij, hα i]
    have hα'_j : α' j = Δ := by simp [α']
    set r : ℕ := (T_star ∩ P j).card
    have hθ_Pj : ∑ e ∈ P j, θ e ≤ (r : ℝ) :=
      sum_θ_subset_le_max hq hθ (hPE j) (fun T hT => hmax j T hT)
    have hlin_diff :
        ∑ e ∈ E, coneVec P α' e * θ e =
          (∑ e ∈ E, coneVec P α e * θ e) - t * (∑ e ∈ P j, θ e) := by
      have h1 : ∀ e ∈ E, coneVec P α' e * θ e =
          coneVec P α e * θ e - (if e ∈ P j then t * θ e else 0) := by
        intro e _
        rw [coneVec_update]
        by_cases he : e ∈ P j
        · simp only [he, ↓reduceIte, ht_def]; ring
        · simp [he]
      rw [sum_congr rfl h1, sum_sub_distrib, ← sum_filter, mul_sum]
      have hfilt : E.filter (fun e => e ∈ P j) = P j := by
        ext e; simp only [mem_filter, and_iff_right_iff_imp]; exact fun he => hPE j he
      rw [hfilt]
    have hZ_old_pos : 0 < dualZ E (coneVec P α) := dualZ_pos hΩ _
    have hZ_new_pos : 0 < dualZ E (coneVec P α') := dualZ_pos hΩ _
    have hZ_bound : Real.exp (t * (r : ℝ)) * dualZ E (coneVec P α') ≤
        (1 + ((spanningTrees E).card : ℝ) * Real.exp (-Δ)) * dualZ E (coneVec P α) := by
      let Ω_top := (spanningTrees E).filter fun T => (T ∩ P j).card = r
      let Ω_bot := (spanningTrees E).filter fun T => (T ∩ P j).card ≠ r
      have hsplit : Real.exp (t * (r : ℝ)) * dualZ E (coneVec P α') =
          (∑ T ∈ Ω_top, Real.exp ((∑ e ∈ T, coneVec P α' e) + t * (r : ℝ))) +
          (∑ T ∈ Ω_bot, Real.exp ((∑ e ∈ T, coneVec P α' e) + t * (r : ℝ))) := by
        unfold dualZ
        rw [mul_sum, ← sum_filter_add_sum_filter_not (spanningTrees E) (fun T => (T ∩ P j).card = r)]
        congr 1
        · refine sum_congr rfl fun T _ => by rw [← Real.exp_add, add_comm]
        · refine sum_congr rfl fun T _ => by rw [← Real.exp_add, add_comm]
      have hdiff_T : ∀ T : Finset (Sym2 V),
          (∑ e ∈ T, coneVec P α' e) =
            (∑ e ∈ T, coneVec P α e) - t * ((T ∩ P j).card : ℝ) := by
        intro T
        have h1 : ∀ e ∈ T, coneVec P α' e = coneVec P α e - (if e ∈ P j then t else 0) := by
          intro e _
          rw [coneVec_update]
          by_cases he : e ∈ P j
          · simp only [he, ↓reduceIte, ht_def]; ring
          · simp [he]
        rw [sum_congr rfl h1, sum_sub_distrib, ← sum_filter]
        have hfilt : T.filter (fun e => e ∈ P j) = T ∩ P j := by ext e; simp
        rw [hfilt, sum_const, nsmul_eq_mul, mul_comm]
      have htop : ∑ T ∈ Ω_top, Real.exp ((∑ e ∈ T, coneVec P α' e) + t * (r : ℝ)) ≤
          dualZ E (coneVec P α) := by
        have h1 : ∑ T ∈ Ω_top, Real.exp ((∑ e ∈ T, coneVec P α' e) + t * (r : ℝ)) =
            ∑ T ∈ Ω_top, Real.exp (∑ e ∈ T, coneVec P α e) := by
          refine sum_congr rfl fun T hT => ?_
          have hcard : (T ∩ P j).card = r := (mem_filter.mp hT).2
          rw [hdiff_T T, hcard, sub_add_cancel]
        rw [h1]
        exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => (Real.exp_pos _).le
      have hbot : ∑ T ∈ Ω_bot, Real.exp ((∑ e ∈ T, coneVec P α' e) + t * (r : ℝ)) ≤
          ((spanningTrees E).card : ℝ) * Real.exp (-Δ) * dualZ E (coneVec P α) := by
        have hterm : ∀ T ∈ Ω_bot,
            Real.exp ((∑ e ∈ T, coneVec P α' e) + t * (r : ℝ)) ≤
              Real.exp (-Δ) * dualZ E (coneVec P α) := by
          intro T hT
          have hT_mem : T ∈ spanningTrees E := (mem_filter.mp hT).1
          have hne_r : (T ∩ P j).card ≠ r := (mem_filter.mp hT).2
          have hle_r : (T ∩ P j).card ≤ r := hmax j T hT_mem
          have hlt_r : ((T ∩ P j).card : ℝ) ≤ (r : ℝ) - 1 := by
            have : (T ∩ P j).card + 1 ≤ r := by omega
            have : ((T ∩ P j).card : ℝ) + 1 ≤ (r : ℝ) := by exact_mod_cast this
            linarith
          have hsum_le : ∑ e ∈ T, coneVec P α' e ≤ (∑ e ∈ T_star, coneVec P α' e) - Δ := by
            rw [sum_coneVec, sum_coneVec]
            have h1 : ∀ i : Fin k,
                α' i * ((T ∩ P i).card : ℝ) ≤
                  α' i * ((T_star ∩ P i).card : ℝ) - (if i = j then Δ else 0) := by
              intro i
              by_cases hij : i = j
              · subst hij
                simp only [↓reduceIte, hα'_j]
                have := mul_le_mul_of_nonneg_left hlt_r hΔ.le
                linarith
              · simp only [hij, ↓reduceIte, sub_zero]
                exact mul_le_mul_of_nonneg_left (by exact_mod_cast hmax i T hT_mem) (hα'_nn i)
            have h2 := sum_le_sum fun i (_ : i ∈ univ) => h1 i
            rw [sum_sub_distrib, sum_ite_eq' univ j] at h2
            simpa using h2
          have hexp_le : (∑ e ∈ T, coneVec P α' e) + t * (r : ℝ) ≤
              (∑ e ∈ T_star, coneVec P α e) + (-Δ) := by
            have hstar := hdiff_T T_star
            have : (∑ e ∈ T_star, coneVec P α' e) + t * (r : ℝ) = ∑ e ∈ T_star, coneVec P α e := by
              linarith
            linarith
          calc Real.exp ((∑ e ∈ T, coneVec P α' e) + t * (r : ℝ))
              ≤ Real.exp ((∑ e ∈ T_star, coneVec P α e) + (-Δ)) := Real.exp_le_exp.mpr hexp_le
            _ = Real.exp (-Δ) * Real.exp (∑ e ∈ T_star, coneVec P α e) := by
                rw [Real.exp_add, mul_comm]
            _ ≤ Real.exp (-Δ) * dualZ E (coneVec P α) := by
                refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
                unfold dualZ
                exact single_le_sum (f := fun T => Real.exp (∑ e ∈ T, coneVec P α e))
                  (fun _ _ => (Real.exp_pos _).le) hT_star
        calc ∑ T ∈ Ω_bot, Real.exp ((∑ e ∈ T, coneVec P α' e) + t * (r : ℝ))
            ≤ ∑ _T ∈ Ω_bot, (Real.exp (-Δ) * dualZ E (coneVec P α)) := sum_le_sum hterm
          _ = (Ω_bot.card : ℝ) * (Real.exp (-Δ) * dualZ E (coneVec P α)) := by
              rw [sum_const, nsmul_eq_mul]
          _ ≤ ((spanningTrees E).card : ℝ) * (Real.exp (-Δ) * dualZ E (coneVec P α)) := by
              refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (Real.exp_pos _).le hZ_old_pos.le)
              exact_mod_cast card_le_card (filter_subset _ _)
          _ = ((spanningTrees E).card : ℝ) * Real.exp (-Δ) * dualZ E (coneVec P α) := by ring
      rw [hsplit]
      linarith
    have hdiv_le : Real.exp (t * (r : ℝ)) * dualZ E (coneVec P α') / dualZ E (coneVec P α) ≤
        1 + ((spanningTrees E).card : ℝ) * Real.exp (-Δ) :=
      (div_le_iff₀ hZ_old_pos).mpr hZ_bound
    have hlog_step : Real.log (dualZ E (coneVec P α')) - Real.log (dualZ E (coneVec P α)) +
        t * (r : ℝ) ≤ ((spanningTrees E).card : ℝ) * Real.exp (-Δ) := by
      have hpos_lhs : 0 < Real.exp (t * (r : ℝ)) * dualZ E (coneVec P α') / dualZ E (coneVec P α) :=
        div_pos (mul_pos (Real.exp_pos _) hZ_new_pos) hZ_old_pos
      have hpos_rhs : 0 < 1 + ((spanningTrees E).card : ℝ) * Real.exp (-Δ) := by
        have : 0 ≤ ((spanningTrees E).card : ℝ) * Real.exp (-Δ) :=
          mul_nonneg (Nat.cast_nonneg _) (Real.exp_pos _).le
        linarith
      have h1 := Real.log_le_log hpos_lhs hdiv_le
      have h2 := Real.log_le_sub_one_of_pos hpos_rhs
      rw [Real.log_div (mul_pos (Real.exp_pos _) hZ_new_pos).ne' hZ_old_pos.ne',
        Real.log_mul (Real.exp_pos _).ne' hZ_new_pos.ne', Real.log_exp] at h1
      linarith
    have htr : t * (∑ e ∈ P j, θ e) ≤ t * (r : ℝ) := mul_le_mul_of_nonneg_left hθ_Pj ht_pos.le
    unfold dualObj
    rw [hlin_diff]
    linarith

/-! ### Bounded near-optimal dual theorem -/

/-- **Bounded near-optimal duals** (`[SV19, Theorem 7]`, specialized to spanning tree
distributions): for any loopless graph `(V, E)`, any spanning tree distribution `q` with
marginals `θ`, any dual vector `y : Sym2 V → ℝ`, and any threshold `Δ > 0`, there exists a
bounded dual vector `y' : Sym2 V → ℝ` with `∀ e ∈ E, |y' e| ≤ |E| · Δ` and
`dualObj E θ y' ≤ dualObj E θ y + |E| · |spanningTrees E| · exp(-Δ)`. -/
theorem exists_bounded_near_optimal_dual {V : Type*} [Fintype V] [DecidableEq V]
    {E : Finset (Sym2 V)} {q : Finset (Sym2 V) → ℝ} {θ : Sym2 V → ℝ}
    (hE : ∀ e ∈ E, ¬ e.IsDiag)
    (hq : IsSpanningTreeDist E q) (hθ : HasMarginals q E θ)
    (y : Sym2 V → ℝ) {Δ : ℝ} (hΔ : 0 < Δ) :
    ∃ y' : Sym2 V → ℝ,
      (∀ e ∈ E, |y' e| ≤ (E.card : ℝ) * Δ) ∧
      dualObj E θ y' ≤
        dualObj E θ y + (E.card : ℝ) * ((spanningTrees E).card : ℝ) * Real.exp (-Δ) := by
  classical
  have hΩ : (spanningTrees E).Nonempty := spanningTrees_nonempty_of_dist hq
  by_cases hm0 : E.card = 0
  · have hE_emp : E = ∅ := card_eq_zero.mp hm0
    refine ⟨fun _ => 0, fun e he => by rw [hE_emp] at he; exact absurd he (notMem_empty e), ?_⟩
    have hZ : dualZ E (fun _ => 0) = dualZ E y := by
      unfold dualZ
      refine sum_congr rfl fun T hT => ?_
      have hTE : T ⊆ E := (mem_filter.mp hT).2.1
      have hT_emp : T = ∅ := subset_empty.mp (hE_emp ▸ hTE)
      simp [hT_emp]
    unfold dualObj
    rw [hZ, hE_emp]
    simp
  · have hm_pos : 0 < E.card := Nat.pos_of_ne_zero hm0
    let cmp : Sym2 V → Sym2 V → Bool := fun a b => decide (y b ≤ y a)
    let L : List (Sym2 V) := E.toList.mergeSort cmp
    have hperm : L.Perm E.toList := List.mergeSort_perm E.toList cmp
    have hL_nd : L.Nodup := hperm.nodup_iff.mpr (nodup_toList E)
    have hL_mem : ∀ e, e ∈ L ↔ e ∈ E := fun e => by rw [hperm.mem_iff, mem_toList]
    have hL_len : L.length = E.card := by rw [hperm.length_eq, length_toList]
    have hL_sorted : L.Pairwise (fun a b => y b ≤ y a) := by
      have hp := List.pairwise_mergeSort (le := cmp)
        (fun a b c hab hbc => by
          simp only [cmp, decide_eq_true_eq] at hab hbc ⊢
          exact le_trans hbc hab)
        (fun a b => by
          simp only [cmp, Bool.or_eq_true, decide_eq_true_eq]
          exact le_total (y b) (y a))
        E.toList
      exact hp.imp fun h => by simpa [cmp] using h
    have hL_mono : ∀ (i j : ℕ) (hi : i < L.length) (hj : j < L.length),
        i ≤ j → y (L[j]'hj) ≤ y (L[i]'hi) := by
      intro i j hi hj hij
      rcases eq_or_lt_of_le hij with rfl | hlt
      · exact le_rfl
      · exact List.pairwise_iff_getElem.mp hL_sorted i j hi hj hlt
    have hm1_lt : E.card - 1 < L.length := by omega
    let c : ℝ := y (L[E.card - 1]'hm1_lt)
    let y₀ : Sym2 V → ℝ := fun e => if e ∈ E then y e - c else 0
    have hy₀_obj : dualObj E θ y₀ = dualObj E θ y := dualObj_shift hE hq hθ y c
    let k := E.card - 1
    let P : Fin k → Finset (Sym2 V) := fun i => (L.take (i.1 + 1)).toFinset
    have hPE : ∀ i : Fin k, P i ⊆ E := fun i e he =>
      (hL_mem e).mp (List.mem_of_mem_take (List.mem_toFinset.mp he))
    let β : Fin k → ℝ := fun i =>
      y (L[i.1]'(by omega)) - y (L[i.1 + 1]'(by omega))
    have hβ_nn : ∀ i : Fin k, 0 ≤ β i := fun i =>
      sub_nonneg.mpr (hL_mono i.1 (i.1 + 1) (by omega) (by omega) (Nat.le_succ _))
    have hy₀_eq : y₀ = coneVec P β := by
      funext e
      by_cases he : e ∈ E
      · obtain ⟨idx, hidx⟩ := List.mem_iff_get.mp ((hL_mem e).mpr he)
        have hmem_P : ∀ i : Fin k, e ∈ P i ↔ idx.1 ≤ i.1 := by
          intro i
          simp only [P, List.mem_toFinset]
          constructor
          · intro hmem
            obtain ⟨t, ht⟩ := List.mem_iff_get.mp hmem
            have ht_lt : t.1 < i.1 + 1 := lt_of_lt_of_le t.2 (List.length_take_le _ _)
            have ht_L : t.1 < L.length := lt_of_lt_of_le t.2 (List.length_take_le' _ _)
            have hget : L[t.1]'ht_L = L[idx.1] := by
              have h1 : (L.take (i.1 + 1)).get t = L[t.1]'ht_L := List.getElem_take
              rw [← h1, ht, ← hidx]; rfl
            have heq : t.1 = idx.1 := (List.Nodup.getElem_inj_iff hL_nd).mp hget
            omega
          · intro hle
            have hlt_take : idx.1 < (L.take (i.1 + 1)).length := by
              rw [List.length_take]
              exact lt_min (by omega) idx.2
            have hmem : (L.take (i.1 + 1))[idx.1]'hlt_take ∈ L.take (i.1 + 1) :=
              List.getElem_mem hlt_take
            rw [List.getElem_take] at hmem
            have : L[idx.1] = e := hidx
            rwa [this] at hmem
        let fL : ℕ → ℝ := fun i => if h : i < L.length then y (L[i]'h) else 0
        have hcone : coneVec P β e = ∑ i ∈ Ico idx.1 k, (fL i - fL (i + 1)) := by
          unfold coneVec
          have h1 : (∑ i : Fin k, if e ∈ P i then β i else 0) =
              ∑ i ∈ (univ : Finset (Fin k)).filter (fun i => idx.1 ≤ i.1), β i := by
            rw [sum_filter]
            exact sum_congr rfl fun i _ => by simp only [hmem_P i]
          rw [h1]
          refine sum_bij (fun (i : Fin k) _ => i.1) ?_ ?_ ?_ ?_
          · intro i hi
            exact mem_Ico.mpr ⟨(mem_filter.mp hi).2, i.2⟩
          · intro i₁ _ i₂ _ h; exact Fin.ext h
          · intro n hn
            obtain ⟨h1, h2⟩ := mem_Ico.mp hn
            exact ⟨⟨n, h2⟩, mem_filter.mpr ⟨mem_univ _, h1⟩, rfl⟩
          · intro i _
            have hi1 : i.1 < L.length := by omega
            have hi2 : i.1 + 1 < L.length := by omega
            simp only [β, fL, hi1, hi2, ↓reduceDIte]
        have htele : ∀ s : ℕ, idx.1 ≤ s →
            (∑ i ∈ Ico idx.1 s, (fL i - fL (i + 1))) = fL idx.1 - fL s := by
          intro s
          induction s with
          | zero =>
            intro h1
            have hidx0 : idx.1 = 0 := by omega
            simp [hidx0]
          | succ s ih =>
            intro h1
            by_cases hEq : idx.1 = s + 1
            · simp [hEq]
            · have hle : idx.1 ≤ s := by omega
              rw [sum_Ico_succ_top hle, ih hle]
              ring
        have hidx_le : idx.1 ≤ k := by omega
        have hsum_val := htele k hidx_le
        have hfL_idx : fL idx.1 = y e := by
          have hLe : L[idx.1] = e := hidx
          simp only [fL, idx.2, ↓reduceDIte, hLe]
        have hfL_k : fL k = c := by
          have hk_lt : k < L.length := by omega
          simp only [fL, hk_lt, ↓reduceDIte, c, k]
        simp only [y₀, he, ↓reduceIte, hcone, hsum_val, hfL_idx, hfL_k]
      · simp only [y₀, he, ↓reduceIte]
        unfold coneVec
        symm
        exact sum_eq_zero fun i _ => by
          have hnot : e ∉ P i := fun h => he (hPE i h)
          simp [hnot]
    obtain ⟨T_star, hT_star, hmax⟩ := exists_simultaneous_max_spanningTree hE hΩ L hL_nd hL_mem
    let αStep : ℕ → Fin k → ℝ := fun s i => if i.1 < s then min (β i) Δ else β i
    have hα_nn : ∀ s i, 0 ≤ αStep s i := fun s i => by
      dsimp only [αStep]
      split_ifs
      · exact le_min (hβ_nn i) hΔ.le
      · exact hβ_nn i
    have hα_zero : αStep 0 = β := by ext i; simp [αStep]
    have hα_succ : ∀ (s : ℕ) (hs : s < k),
        αStep (s + 1) = Function.update (αStep s) ⟨s, hs⟩ (min (αStep s ⟨s, hs⟩) Δ) := by
      intro s hs
      ext i
      by_cases hij : i = ⟨s, hs⟩
      · subst hij; simp [αStep]
      · have hne : i.1 ≠ s := fun h => hij (Fin.ext h)
        have hiff : i.1 < s + 1 ↔ i.1 < s := by omega
        simp [αStep, hij, hiff]
    have hind : ∀ s : ℕ, s ≤ k →
        dualObj E θ (coneVec P (αStep s)) ≤
          dualObj E θ y₀ + (s : ℝ) * ((spanningTrees E).card : ℝ) * Real.exp (-Δ) := by
      intro s
      induction s with
      | zero =>
        intro _
        rw [hα_zero, ← hy₀_eq]
        simp
      | succ s ih =>
        intro hs
        have hs_lt : s < k := by omega
        rw [hα_succ s hs_lt]
        have hstep := truncate_step hq hθ P hPE hT_star
          (fun i T hT => hmax (i.1 + 1) T hT) (αStep s) (hα_nn s) ⟨s, hs_lt⟩ hΔ
        have hih := ih (by omega)
        push_cast
        linarith
    refine ⟨coneVec P (αStep k), ?_, ?_⟩
    · intro e _
      have hnn : 0 ≤ coneVec P (αStep k) e := by
        unfold coneVec
        refine sum_nonneg fun i _ => ?_
        split_ifs
        · exact hα_nn k i
        · exact le_rfl
      have hle : coneVec P (αStep k) e ≤ (E.card : ℝ) * Δ := by
        unfold coneVec
        calc ∑ i : Fin k, (if e ∈ P i then αStep k i else 0)
            ≤ ∑ _i : Fin k, Δ := by
              refine sum_le_sum fun i _ => ?_
              split_ifs
              · simp only [αStep, i.2, ↓reduceIte]
                exact min_le_right _ _
              · exact hΔ.le
          _ = (k : ℝ) * Δ := by simp
          _ ≤ (E.card : ℝ) * Δ := by
              refine mul_le_mul_of_nonneg_right ?_ hΔ.le
              exact_mod_cast Nat.sub_le E.card 1
      rw [abs_of_nonneg hnn]
      exact hle
    · have hk := hind k le_rfl
      rw [hy₀_obj] at hk
      have hk_le : (k : ℝ) ≤ (E.card : ℝ) := by exact_mod_cast Nat.sub_le E.card 1
      have hnn : 0 ≤ ((spanningTrees E).card : ℝ) * Real.exp (-Δ) :=
        mul_nonneg (Nat.cast_nonneg _) (Real.exp_pos _).le
      have hmul : (k : ℝ) * (((spanningTrees E).card : ℝ) * Real.exp (-Δ)) ≤
          (E.card : ℝ) * (((spanningTrees E).card : ℝ) * Real.exp (-Δ)) :=
        mul_le_mul_of_nonneg_right hk_le hnn
      linarith

end MetricTSP
