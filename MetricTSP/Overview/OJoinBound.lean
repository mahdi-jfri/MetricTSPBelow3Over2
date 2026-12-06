module

public import MetricTSP.Overview.MainTechnical
public import MetricTSP.Cited.OJoin
public import MetricTSP.Tour.Statements
import MetricTSP.Prelim.Polyhedral
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The `O`-join bound in the proof of Theorem 1.1 (Section 3)

This file formalizes the `O`-join part of the proof of Theorem 1.1 from Theorem 3.1
(`overview.tex`, lines 42–76):

* `Overview.cycleEdges_subset_completeEdges` and `Overview.two_le_card_cut_of_isHamiltonianCycle`:
  local helper lemmas on Hamiltonian cycles (edges are non-loops; every nontrivial cut meets a
  Hamiltonian cycle in at least two edges), placed in the namespace `MetricTSP.Overview`.
* `etaMain` and `betaMain`: the exact rational parameters `η = ε_P / 1308` (`eq:whatiseta`) and
  `β = η / 4.1` (`def:decrease-param`).
* `ojoinY` and `ojoinYStar`: the `O`-join LP vectors `y` and `y*` built from the slack vectors
  `s` and `s*` (with `y_{e₀} = 1` in place of the paper's `∞`, which gives the same cut bound
  while keeping the vector real-valued and preserving cost since `c(e₀) = 0`).
* `ojoin_feasible`: `y + y*` is feasible for the `O`-join LP on `completeEdges V` with
  `O = oddVertices T`, following the paper's case analysis and chain of inequalities.
* `expected_ojoin_cost_le`: `E_μ[c(y) + c(y*)] ≤ (1/2 - ε_P β / 6) OPT`.
* `expected_matching_le_of_theorem_3_1`: combining Theorem 3.1, Proposition 2.3 and
  `MatchingLeOJoin_Statement` yields
  `E_μ[minMatchingCost c (oddVertices T)] ≤ (1/2 - ε_P β / 6) OPT`.
-/

public section

namespace MetricTSP

open Finset

/-! ### Local Hamiltonian-cycle helpers (`MetricTSP.Overview`) -/

namespace Overview

private theorem finRotate_val {n : ℕ} (hn : 2 ≤ n) (i : Fin n) :
    (finRotate n i).val = (i.val + 1) % n := by
  cases n with
  | zero => omega
  | succ m =>
    have hrot : finRotate (m + 1) i = i + 1 := by simp
    have h1 : (1 : Fin (m + 1)).val = 1 := by
      change 1 % (m + 1) = 1
      exact Nat.mod_eq_of_lt (by omega)
    rw [hrot, Fin.val_add, h1]

private theorem finRotate_iterate_val {n : ℕ} (hn : 2 ≤ n) (i : Fin n) (k : ℕ) :
    ((finRotate n)^[k] i).val = (i.val + k) % n := by
  induction k with
  | zero => simp [Nat.mod_eq_of_lt i.isLt]
  | succ k ih =>
    rw [Function.iterate_succ_apply', finRotate_val hn, ih, Nat.mod_add_mod, add_assoc]

/-- Every edge of a Hamiltonian cycle (on at least `3` vertices) is a non-loop edge in
`completeEdges V`. -/
theorem cycleEdges_subset_completeEdges {V : Type*} [Fintype V] [DecidableEq V]
    {n : ℕ} (hn : 3 ≤ n) (σ : Fin n ≃ V) :
    cycleEdges σ ⊆ completeEdges V := by
  intro e he
  rcases mem_image.mp he with ⟨i, -, rfl⟩
  rw [mem_completeEdges_mk]
  intro heq
  have hval := congrArg Fin.val (σ.injective heq)
  rw [finRotate_val (by omega)] at hval
  have hi := i.isLt
  by_cases h : i.val + 1 < n
  · rw [Nat.mod_eq_of_lt h] at hval; omega
  · have h1 : i.val + 1 = n := by omega
    rw [h1, Nat.mod_self] at hval
    omega

/-- Every nontrivial cut `∅ ≠ S ≠ univ` meets a Hamiltonian cycle in at least `2` edges. -/
theorem two_le_card_cut_of_isHamiltonianCycle {V : Type*} [Fintype V] [DecidableEq V]
    {Estar : Finset (Sym2 V)} (hEstar : IsHamiltonianCycle Estar)
    {S : Finset V} (hS : S.Nonempty) (hSuniv : S ≠ univ) :
    2 ≤ (cut Estar S).card := by
  obtain ⟨hn, σ, rfl⟩ := hEstar
  let n := Fintype.card V
  have exists_transition : ∀ (P : Fin n → Prop), (∃ a, P a) → (∃ b, ¬ P b) →
      ∃ i : Fin n, P i ∧ ¬ P (finRotate n i) := by
    intro P ⟨a, ha⟩ ⟨b, hb⟩
    by_contra hno
    push Not at hno
    have hall : ∀ k : ℕ, P ((finRotate n)^[k] a) := by
      intro k
      induction k with
      | zero => simpa using ha
      | succ k ih =>
        rw [Function.iterate_succ_apply']
        exact hno _ ih
    let k : ℕ := (b.val + n - a.val) % n
    have hk : (finRotate n)^[k] a = b := by
      ext
      rw [finRotate_iterate_val (by omega)]
      have ha' := a.isLt
      have hb' := b.isLt
      have h1 : (a.val + (b.val + n - a.val) % n) % n = (a.val + (b.val + n - a.val)) % n := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      rw [h1]
      have h2 : a.val + (b.val + n - a.val) = b.val + n := by omega
      rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt hb']
    exact hb (hk ▸ hall k)
  obtain ⟨u, hu⟩ := hS
  have hcompl : (univ \ S).Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty, sdiff_eq_empty_iff_subset] at h
    exact hSuniv (Subset.antisymm (subset_univ S) h)
  obtain ⟨w, hw⟩ := hcompl
  rw [mem_sdiff] at hw
  obtain ⟨i, hiS, hi'S⟩ := exists_transition (fun k => σ k ∈ S)
    ⟨σ.symm u, by simpa using hu⟩ ⟨σ.symm w, by simpa using hw.2⟩
  obtain ⟨j, hjS, hj'S⟩ := exists_transition (fun k => σ k ∉ S)
    ⟨σ.symm w, by simpa using hw.2⟩ ⟨σ.symm u, by simpa using hu⟩
  push Not at hj'S
  let e₁ : Sym2 V := s(σ i, σ (finRotate n i))
  let e₂ : Sym2 V := s(σ j, σ (finRotate n j))
  have he₁ : e₁ ∈ cut (cycleEdges σ) S := by
    rw [mem_cut]
    exact ⟨mem_image.mpr ⟨i, mem_univ i, rfl⟩, Or.inl ⟨hiS, hi'S⟩⟩
  have he₂ : e₂ ∈ cut (cycleEdges σ) S := by
    rw [mem_cut]
    exact ⟨mem_image.mpr ⟨j, mem_univ j, rfl⟩, Or.inr ⟨hj'S, hjS⟩⟩
  have hne : e₁ ≠ e₂ := by
    intro heq
    rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, h2⟩
    · have hij : i = j := σ.injective h1
      exact hjS (hij ▸ hiS)
    · have h1' : i = finRotate n j := σ.injective h1
      have h2' : finRotate n i = j := σ.injective h2
      have hrot2 : (finRotate n)^[2] i = i := by
        rw [Function.iterate_succ_apply', Function.iterate_one, h2', h1']
      have hval := congrArg Fin.val hrot2
      rw [finRotate_iterate_val (by omega)] at hval
      have hi := i.isLt
      by_cases hlt : i.val + 2 < n
      · rw [Nat.mod_eq_of_lt hlt] at hval; omega
      · have hsub : (i.val + 2) % n = i.val + 2 - n := by
          have := Nat.mod_eq_sub_mod (show n ≤ i.val + 2 by omega)
          rw [this, Nat.mod_eq_of_lt (by omega)]
        rw [hsub] at hval
        omega
  have hpair_sub : ({e₁, e₂} : Finset (Sym2 V)) ⊆ cut (cycleEdges σ) S := by
    intro e he
    simp only [mem_insert, mem_singleton] at he
    rcases he with rfl | rfl
    · exact he₁
    · exact he₂
  calc 2 = ({e₁, e₂} : Finset (Sym2 V)).card := (card_pair hne).symm
    _ ≤ (cut (cycleEdges σ) S).card := card_le_card hpair_sub

end Overview

/-! ### Exact rational constants and `O`-join vectors -/

/-- The parameter `η = ε_P / 1308 = 312 / (1308 · 10¹⁸)` chosen by `218 η = ε_P / 6`
(`eq:whatiseta`, `overview.tex:73-75`). -/
@[expose]
noncomputable def etaMain : ℝ := epsP / 1308

/-- The parameter `β = η / 4.1` (`def:decrease-param`, `overview.tex:65`). -/
@[expose]
noncomputable def betaMain : ℝ := etaMain / (41 / 10)

theorem etaMain_eq : etaMain = 312 / (1308 * 10 ^ 18) := by
  unfold etaMain epsP
  norm_num

theorem etaMain_pos : 0 < etaMain := by
  unfold etaMain epsP
  norm_num

theorem etaMain_le : etaMain ≤ 1 / 10 ^ 12 := by
  unfold etaMain epsP
  norm_num

theorem betaMain_pos : 0 < betaMain := by
  unfold betaMain etaMain epsP
  norm_num

theorem two_one_eight_mul_etaMain : 218 * etaMain = epsP / 6 := by
  unfold etaMain epsP
  norm_num

/-- The LP-edge part `y` of the `O`-join vector (`overview.tex:47-51`):
`y_e = x_e / 4 + s_e` on `E = supportEdges x0 \ {e₀}`, `y_{e₀} = 1`, and `0` elsewhere.

The paper sets `y_{e₀} = ∞`; taking `y_{e₀} = 1` achieves the same cut bound `y(δ(S)) ≥ 1`
whenever `e₀ ∈ δ(S)` while keeping all entries finite real numbers and preserving cost when
`c(e₀) = 0`. -/
@[expose]
noncomputable def ojoinY {V : Type*} [Fintype V] [DecidableEq V]
    (x0 : Sym2 V → ℝ) (e₀ : Sym2 V) (sT : Sym2 V → ℝ) : Sym2 V → ℝ :=
  fun e =>
    if e ∈ supportEdges x0 \ {e₀} then x0 e / 4 + sT e
    else if e = e₀ then 1
    else 0

/-- The tour-edge part `y*` of the `O`-join vector (`overview.tex:52`):
`y*_{e*} = 1 / 4 + s*_{e*}` for `e* ∈ E*`, and `0` elsewhere. -/
@[expose]
noncomputable def ojoinYStar {V : Type*} [DecidableEq V]
    (Estar : Finset (Sym2 V)) (sstarT : Sym2 V → ℝ) : Sym2 V → ℝ :=
  fun e => if e ∈ Estar then 1 / 4 + sstarT e else 0

/-! ### Feasibility of `y + y*` (`ojoin_feasible`) -/

/-- **Feasibility of `y + y*` for the `O`-join LP** (`overview.tex:46-65`):
for a tree `T ⊆ E = supportEdges x0 \ {e₀}` and slack vectors `s, s*` satisfying properties (i)
and (ii) of Theorem 3.1 (with `s* ≥ 0`), `0 < η ≤ 10⁻¹²` and `β = η / 4.1`, the vector
`y + y*` is feasible for the `O`-join linear program on `completeEdges V` with
`O = oddVertices T`.

The paper sets `y_{e₀} = ∞`; we use `y_{e₀} = 1` (`ojoinY`), which already ensures
`y(δ(S)) + y*(δ(S)) ≥ 1` for every cut with `e₀ ∈ δ(S)` and contributes `0` to the cost when
`c(e₀) = 0`. In `overview.tex:64`, property (i) is misprinted without the minus sign as
`s_e ≥ x_e β`; the proof uses `-(x0 e * β) ≤ sT e`. See `corrections/paper.md`, "Theorem 1.1, the
sign in property (i)". -/
theorem ojoin_feasible {V : Type*} [Fintype V] [DecidableEq V]
    {x0 : Sym2 V → ℝ} {u₀ v₀ : V} {Estar : Finset (Sym2 V)}
    {sT sstarT : Sym2 V → ℝ} {T : Finset (Sym2 V)} {η β : ℝ}
    (hx0 : IsHeldKarpFeasible x0) (hne : u₀ ≠ v₀)
    (hEstar : IsHamiltonianCycle Estar)
    (hTE : T ⊆ supportEdges x0 \ {s(u₀, v₀)})
    (hη0 : 0 < η) (hηle : η ≤ 1 / 10 ^ 12) (hβ : β = η / (41 / 10))
    (hs_lb : ∀ e ∈ supportEdges x0 \ {s(u₀, v₀)}, -(x0 e * β) ≤ sT e)
    (hsstar_nn : ∀ e ∈ Estar, 0 ≤ sstarT e)
    (hs_near : ∀ S : Finset V, u₀ ∉ S → v₀ ∉ S →
      IsNearMinCut (completeEdges V) (zVector x0 Estar) η S →
      Odd (cut (supportEdges x0 \ {s(u₀, v₀)}) S ∩ T).card →
      0 ≤ ∑ e ∈ cut (supportEdges x0 \ {s(u₀, v₀)}) S, sT e +
        ∑ e ∈ cut Estar S, sstarT e) :
    IsOJoinFeasible (completeEdges V) (oddVertices T)
      (fun e => ojoinY x0 s(u₀, v₀) sT e + ojoinYStar Estar sstarT e) := by
  set e₀ : Sym2 V := s(u₀, v₀)
  set E : Finset (Sym2 V) := supportEdges x0 \ {e₀}
  have hβ_pos : 0 < β := by rw [hβ]; linarith
  have hβ_le : β ≤ 1 / 4 := by rw [hβ]; linarith
  have hy_nn : ∀ e, 0 ≤ ojoinY x0 e₀ sT e := by
    intro e
    unfold ojoinY
    split_ifs with heE he0
    · have h1 := hs_lb e heE
      have hx_nn := hx0.2.2.1 e
      nlinarith
    · norm_num
    · exact le_rfl
  have hystar_nn : ∀ e, 0 ≤ ojoinYStar Estar sstarT e := by
    intro e
    unfold ojoinYStar
    split_ifs with he
    · have := hsstar_nn e he; linarith
    · exact le_rfl
  refine ⟨?_, fun e _ => add_nonneg (hy_nn e) (hystar_nn e)⟩
  have hE_sub : E ⊆ completeEdges V :=
    Subset.trans sdiff_subset (supportEdges_subset_completeEdges x0)
  have hT_sub : T ⊆ completeEdges V := Subset.trans hTE hE_sub
  have hEstar_sub : Estar ⊆ completeEdges V := by
    obtain ⟨hn, σ, rfl⟩ := hEstar
    exact Overview.cycleEdges_subset_completeEdges hn σ
  have hO_even : Even (oddVertices T).card := even_card_oddVertices hT_sub
  intro S₀ hS₀_odd
  -- Case 1: `e₀ ∈ δ(S₀)`.
  by_cases he0_cut : e₀ ∈ cut (completeEdges V) S₀
  · have hy_e0 : ojoinY x0 e₀ sT e₀ = 1 := by
      simp [ojoinY]
    calc (1 : ℝ) = ojoinY x0 e₀ sT e₀ := hy_e0.symm
      _ ≤ ojoinY x0 e₀ sT e₀ + ojoinYStar Estar sstarT e₀ := by linarith [hystar_nn e₀]
      _ ≤ ∑ e ∈ cut (completeEdges V) S₀, (ojoinY x0 e₀ sT e + ojoinYStar Estar sstarT e) :=
          single_le_sum (fun e _ => add_nonneg (hy_nn e) (hystar_nn e)) he0_cut
  -- Case 2: `e₀ ∉ δ(S₀)`. Replace `S₀` by `S₀ᶜ` if needed so that `u₀, v₀ ∉ S`.
  have hS₀_nonempty : S₀.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty] at h
    subst h
    simp at hS₀_odd
  have hS₀_ne_univ : S₀ ≠ univ := by
    intro h
    subst h
    rw [univ_inter] at hS₀_odd
    exact Nat.not_odd_iff_even.mpr hO_even hS₀_odd
  have hu0_iff_v0 : u₀ ∈ S₀ ↔ v₀ ∈ S₀ := by
    have he0_comp : e₀ ∈ completeEdges V := mem_completeEdges_mk.mpr hne
    rw [mem_cut] at he0_cut
    push Not at he0_cut
    have h := he0_cut he0_comp
    tauto
  -- Choose `S` to be either `S₀` or `S₀ᶜ` so that `u₀ ∉ S ∧ v₀ ∉ S`.
  suffices hmain : ∀ S : Finset V, S.Nonempty → S ≠ univ → u₀ ∉ S → v₀ ∉ S →
      Odd (S ∩ oddVertices T).card →
      1 ≤ ∑ e ∈ cut (completeEdges V) S, (ojoinY x0 e₀ sT e + ojoinYStar Estar sstarT e) by
    by_cases hu : u₀ ∈ S₀
    · have hv : v₀ ∈ S₀ := hu0_iff_v0.mp hu
      rw [← cut_compl (completeEdges V) S₀]
      have hSc_nonempty : S₀ᶜ.Nonempty := by
        by_contra h
        rw [not_nonempty_iff_eq_empty, compl_eq_empty_iff] at h
        exact hS₀_ne_univ h
      have hSc_ne_univ : S₀ᶜ ≠ univ := by
        intro h
        have h0 : S₀ = ∅ := by simpa using congrArg Compl.compl h
        exact hS₀_nonempty.ne_empty h0
      have hSc_odd : Odd (S₀ᶜ ∩ oddVertices T).card := by
        have hpart : (S₀ ∩ oddVertices T).card + (S₀ᶜ ∩ oddVertices T).card =
            (oddVertices T).card := by
          have hunion : (S₀ ∩ oddVertices T) ∪ (S₀ᶜ ∩ oddVertices T) = oddVertices T := by
            ext v; by_cases h : v ∈ S₀ <;> simp [h]
          have hdisj : Disjoint (S₀ ∩ oddVertices T) (S₀ᶜ ∩ oddVertices T) :=
            Disjoint.mono inter_subset_left inter_subset_left disjoint_compl_right
          rw [← card_union_of_disjoint hdisj, hunion]
        obtain ⟨a, ha⟩ := hS₀_odd
        obtain ⟨b, hb⟩ := hO_even
        exact ⟨b - a - 1, by omega⟩
      exact hmain S₀ᶜ hSc_nonempty hSc_ne_univ (by simp [hu]) (by simp [hv]) hSc_odd
    · have hv : v₀ ∉ S₀ := mt hu0_iff_v0.mpr hu
      exact hmain S₀ hS₀_nonempty hS₀_ne_univ hu hv hS₀_odd
  intro S hS hSuniv hu0 hv0 hS_odd
  have he0_not_cut : e₀ ∉ cut (completeEdges V) S := by
    rw [mem_cut]
    simp [hu0, hv0]
  -- Express `y(δ(S)) + y*(δ(S))` in terms of `z(δ(S))`, `s(δ_E(S))`, and `s*(δ_{E*}(S))`.
  have hsum_y : ∑ e ∈ cut (completeEdges V) S, ojoinY x0 e₀ sT e =
      (∑ e ∈ cut (completeEdges V) S, x0 e) / 4 + ∑ e ∈ cut E S, sT e := by
    have h1 : ∑ e ∈ cut (completeEdges V) S, ojoinY x0 e₀ sT e =
        ∑ e ∈ cut E S, (x0 e / 4 + sT e) := by
      rw [← cut_inter_eq hE_sub S]
      symm
      calc ∑ e ∈ cut (completeEdges V) S ∩ E, (x0 e / 4 + sT e)
          = ∑ e ∈ cut (completeEdges V) S ∩ E, ojoinY x0 e₀ sT e := by
            refine sum_congr rfl fun e he => ?_
            have heE : e ∈ supportEdges x0 \ {e₀} := (mem_inter.mp he).2
            simp only [ojoinY, heE, ↓reduceIte]
        _ = ∑ e ∈ cut (completeEdges V) S, ojoinY x0 e₀ sT e := by
            refine sum_subset inter_subset_left fun e hecut henot => ?_
            have henotE : e ∉ supportEdges x0 \ {e₀} := fun h => henot (mem_inter.mpr ⟨hecut, h⟩)
            have hene0 : e ≠ e₀ := fun h => he0_not_cut (h ▸ hecut)
            simp only [ojoinY, henotE, hene0, ↓reduceIte]
    have h2 : ∑ e ∈ cut E S, x0 e = ∑ e ∈ cut (completeEdges V) S, x0 e := by
      rw [← cut_inter_eq hE_sub S]
      refine sum_subset inter_subset_left fun e hecut henot => ?_
      have henotE : e ∉ E := fun h => henot (mem_inter.mpr ⟨hecut, h⟩)
      have hene0 : e ≠ e₀ := fun h => he0_not_cut (h ▸ hecut)
      have hecomp : e ∈ completeEdges V := cut_subset _ _ hecut
      by_contra hxne
      exact henotE (mem_sdiff.mpr ⟨mem_filter.mpr ⟨hecomp, hxne⟩, by simp [hene0]⟩)
    rw [h1, sum_add_distrib, ← sum_div, h2]
  have hsum_ystar : ∑ e ∈ cut (completeEdges V) S, ojoinYStar Estar sstarT e =
      ((cut Estar S).card : ℝ) / 4 + ∑ e ∈ cut Estar S, sstarT e := by
    have h1 : ∑ e ∈ cut (completeEdges V) S, ojoinYStar Estar sstarT e =
        ∑ e ∈ cut Estar S, (1 / 4 + sstarT e) := by
      rw [← cut_inter_eq hEstar_sub S]
      symm
      calc ∑ e ∈ cut (completeEdges V) S ∩ Estar, (1 / 4 + sstarT e)
          = ∑ e ∈ cut (completeEdges V) S ∩ Estar, ojoinYStar Estar sstarT e := by
            refine sum_congr rfl fun e he => ?_
            have he' : e ∈ Estar := (mem_inter.mp he).2
            simp [ojoinYStar, he']
        _ = ∑ e ∈ cut (completeEdges V) S, ojoinYStar Estar sstarT e := by
            refine sum_subset inter_subset_left fun e hecut henot => ?_
            have henot' : e ∉ Estar := fun h => henot (mem_inter.mpr ⟨hecut, h⟩)
            simp [ojoinYStar, henot']
    rw [h1, sum_add_distrib, sum_const, nsmul_eq_mul]
    ring
  have hsum_z : ∑ e ∈ cut (completeEdges V) S, zVector x0 Estar e =
      (∑ e ∈ cut (completeEdges V) S, x0 e + ((cut Estar S).card : ℝ)) / 2 := by
    unfold zVector
    rw [← sum_div, sum_add_distrib]
    congr 2
    rw [← sum_filter, filter_mem_eq_inter, cut_inter_eq hEstar_sub S]
    simp
  have htotal : ∑ e ∈ cut (completeEdges V) S, (ojoinY x0 e₀ sT e + ojoinYStar Estar sstarT e) =
      (∑ e ∈ cut (completeEdges V) S, zVector x0 Estar e) / 2 +
        ∑ e ∈ cut E S, sT e + ∑ e ∈ cut Estar S, sstarT e := by
    rw [sum_add_distrib, hsum_y, hsum_ystar, hsum_z]
    ring
  have hx_ge : 2 ≤ ∑ e ∈ cut (completeEdges V) S, x0 e := hx0.2.1 S hS hSuniv
  have hstar_ge : (2 : ℝ) ≤ ((cut Estar S).card : ℝ) := by
    exact_mod_cast Overview.two_le_card_cut_of_isHamiltonianCycle hEstar hS hSuniv
  have hz_ge : 2 ≤ ∑ e ∈ cut (completeEdges V) S, zVector x0 Estar e := by
    rw [hsum_z]; linarith
  -- Subcase 2a: `S` is an `η`-near-min cut of `z`.
  by_cases hnear : IsNearMinCut (completeEdges V) (zVector x0 Estar) η S
  · have hcut_odd : Odd (cut E S ∩ T).card := by
      have hE_noloop : ∀ e ∈ E, ¬ e.IsDiag := subset_completeEdges_iff.mp hE_sub
      exact (odd_card_inter_oddVertices_iff_cut hE_noloop hTE S).mp hS_odd
    have hslack := hs_near S hu0 hv0 hnear hcut_odd
    linarith
  -- Subcase 2b: `S` is not an `η`-near-min cut of `z`, i.e., `2 + η < z(δ(S))`.
  · have hz_gt : 2 + η < ∑ e ∈ cut (completeEdges V) S, zVector x0 Estar e := by
      unfold IsNearMinCut at hnear
      linarith
    have hx_E_eq : ∑ e ∈ cut E S, x0 e = ∑ e ∈ cut (completeEdges V) S, x0 e := by
      rw [← cut_inter_eq hE_sub S]
      refine sum_subset inter_subset_left fun e hecut henot => ?_
      have henotE : e ∉ E := fun h => henot (mem_inter.mpr ⟨hecut, h⟩)
      have hene0 : e ≠ e₀ := fun h => he0_not_cut (h ▸ hecut)
      have hecomp : e ∈ completeEdges V := cut_subset _ _ hecut
      by_contra hxne
      exact henotE (mem_sdiff.mpr ⟨mem_filter.mpr ⟨hecomp, hxne⟩, by simp [hene0]⟩)
    have hs_sum_ge : -(β * ∑ e ∈ cut (completeEdges V) S, x0 e) ≤ ∑ e ∈ cut E S, sT e := by
      rw [← hx_E_eq, mul_sum, ← sum_neg_distrib]
      refine sum_le_sum fun e he => ?_
      have heE : e ∈ E := cut_subset E S he
      linarith [hs_lb e heE]
    have hsstar_sum_nn : 0 ≤ ∑ e ∈ cut Estar S, sstarT e :=
      sum_nonneg fun e he => hsstar_nn e (cut_subset Estar S he)
    have hx_le_z : ∑ e ∈ cut (completeEdges V) S, x0 e ≤
        2 * (∑ e ∈ cut (completeEdges V) S, zVector x0 Estar e - 1) := by
      rw [hsum_z]; linarith
    have hcoeff_nn : 0 ≤ 1 / 2 - 2 * β := by linarith
    -- Follow the paper's exact chain of inequalities (`overview.tex:60-65`).
    have hchain : (2 + η) * (1 / 2 - 2 * β) + 2 * β ≤
        ∑ e ∈ cut (completeEdges V) S, (ojoinY x0 e₀ sT e + ojoinYStar Estar sstarT e) := by
      set zS := ∑ e ∈ cut (completeEdges V) S, zVector x0 Estar e
      set xS := ∑ e ∈ cut (completeEdges V) S, x0 e
      calc (2 + η) * (1 / 2 - 2 * β) + 2 * β
          ≤ zS * (1 / 2 - 2 * β) + 2 * β := by nlinarith
        _ = zS / 2 - β * (2 * (zS - 1)) := by ring
        _ ≤ zS / 2 - β * xS := by nlinarith
        _ ≤ zS / 2 + ∑ e ∈ cut E S, sT e + ∑ e ∈ cut Estar S, sstarT e := by linarith
        _ = ∑ e ∈ cut (completeEdges V) S,
            (ojoinY x0 e₀ sT e + ojoinYStar Estar sstarT e) := htotal.symm
    have hlast : (1 : ℝ) ≤ (2 + η) * (1 / 2 - 2 * β) + 2 * β := by
      rw [hβ]
      have hid : (2 + η) * (1 / 2 - 2 * (η / (41 / 10))) + 2 * (η / (41 / 10)) =
          1 + η * (1 - 40 * η) / 82 := by ring
      rw [hid]
      have hpos : 0 ≤ η * (1 - 40 * η) / 82 := by
        have h1 : 0 ≤ 1 - 40 * η := by linarith
        nlinarith
      linarith
    linarith

/-! ### Expected cost of `y + y*` (`expected_ojoin_cost_le`) -/

/-- Linearity of `expect` for a sum over a finite index set. -/
private theorem expect_finset_sum {ι κ : Type*} [Fintype ι]
    (μ : Finset ι → ℝ) (A : Finset κ) (f : κ → Finset ι → ℝ) :
    expect μ (fun T => ∑ a ∈ A, f a T) = ∑ a ∈ A, expect μ (f a) := by
  unfold expect
  simp_rw [mul_sum]
  exact sum_comm

/-- **Expected cost of `y + y*`** (`overview.tex:67-76`):
using `c(e₀) = 0`, `lpCost c x0 ≤ OPT`, `218 η = ε_P / 6` (`eq:whatiseta`), and property (iii)
of Theorem 3.1, `E_μ[c(y) + c(y*)] ≤ (1/2 - ε_P β / 6) OPT`, where `OPT = Σ_{e ∈ E*} c_e`. -/
theorem expected_ojoin_cost_le {V : Type*} [Fintype V] [DecidableEq V]
    {x0 c : Sym2 V → ℝ} {u₀ v₀ : V} {Estar : Finset (Sym2 V)}
    {μ : Finset (Sym2 V) → ℝ} {s sstar : Finset (Sym2 V) → Sym2 V → ℝ} {η β : ℝ}
    (hμ : IsProbMeasure μ) (hEstar : IsHamiltonianCycle Estar)
    (hc_nn : ∀ e, 0 ≤ c e) (hc0 : c s(u₀, v₀) = 0)
    (hlp_le : lpCost c x0 ≤ ∑ e ∈ Estar, c e)
    (hη : 218 * η = epsP / 6) (hβ_le : epsP * β ≤ 3 / 4)
    (hsstar_exp : ∀ e ∈ Estar, expect μ (fun T => sstar T e) ≤ 218 * η * β)
    (hs_exp : ∀ e ∈ supportEdges x0 \ {s(u₀, v₀)},
      expect μ (fun T => s T e) ≤ -(1 / 3) * x0 e * epsP * β) :
    expect μ (fun T => ∑ e ∈ completeEdges V,
      c e * (ojoinY x0 s(u₀, v₀) (s T) e + ojoinYStar Estar (sstar T) e)) ≤
    (1 / 2 - epsP * β / 6) * ∑ e ∈ Estar, c e := by
  set e₀ : Sym2 V := s(u₀, v₀)
  set E : Finset (Sym2 V) := supportEdges x0 \ {e₀}
  set OPT : ℝ := ∑ e ∈ Estar, c e
  have hE_sub : E ⊆ completeEdges V :=
    Subset.trans sdiff_subset (supportEdges_subset_completeEdges x0)
  have hEstar_sub : Estar ⊆ completeEdges V := by
    obtain ⟨hn, σ, rfl⟩ := hEstar
    exact Overview.cycleEdges_subset_completeEdges hn σ
  have hcx_eq : ∑ e ∈ E, c e * x0 e = lpCost c x0 := by
    unfold lpCost
    have h1 : ∑ e ∈ completeEdges V, x0 e * c e = ∑ e ∈ E, x0 e * c e := by
      symm
      refine sum_subset hE_sub fun e hecomp henotE => ?_
      by_cases he0 : e = e₀
      · subst he0; simp [hc0]
      · have hnot_supp : e ∉ supportEdges x0 := fun hs =>
          henotE (mem_sdiff.mpr ⟨hs, by simp [he0]⟩)
        have hx0_e : x0 e = 0 := by
          simp only [supportEdges, mem_filter] at hnot_supp
          push Not at hnot_supp
          exact hnot_supp hecomp
        simp [hx0_e]
    rw [h1]
    exact sum_congr rfl fun e _ => mul_comm _ _
  have hpoint : ∀ T : Finset (Sym2 V),
      ∑ e ∈ completeEdges V, c e * (ojoinY x0 e₀ (s T) e + ojoinYStar Estar (sstar T) e) =
        OPT / 4 + lpCost c x0 / 4 +
          (∑ e ∈ E, c e * s T e) + (∑ e ∈ Estar, c e * sstar T e) := by
    intro T
    have hy_sum : ∑ e ∈ completeEdges V, c e * ojoinY x0 e₀ (s T) e =
        lpCost c x0 / 4 + ∑ e ∈ E, c e * s T e := by
      have h1 : ∑ e ∈ completeEdges V, c e * ojoinY x0 e₀ (s T) e =
          ∑ e ∈ E, c e * (x0 e / 4 + s T e) := by
        symm
        calc ∑ e ∈ E, c e * (x0 e / 4 + s T e)
            = ∑ e ∈ E, c e * ojoinY x0 e₀ (s T) e := by
              refine sum_congr rfl fun e he => ?_
              have he' : e ∈ supportEdges x0 \ {e₀} := he
              simp only [ojoinY, he', ↓reduceIte]
          _ = ∑ e ∈ completeEdges V, c e * ojoinY x0 e₀ (s T) e := by
              refine sum_subset hE_sub fun e _ henotE => ?_
              by_cases he0 : e = e₀
              · subst he0; simp [hc0]
              · have henotE' : e ∉ supportEdges x0 \ {e₀} := henotE
                simp only [ojoinY, henotE', he0, ↓reduceIte, mul_zero]
      rw [h1]
      have h2 : ∑ e ∈ E, c e * (x0 e / 4 + s T e) =
          (∑ e ∈ E, c e * x0 e) / 4 + ∑ e ∈ E, c e * s T e := by
        rw [sum_div, ← sum_add_distrib]
        exact sum_congr rfl fun e _ => by ring
      rw [h2, hcx_eq]
    have hystar_sum : ∑ e ∈ completeEdges V, c e * ojoinYStar Estar (sstar T) e =
        OPT / 4 + ∑ e ∈ Estar, c e * sstar T e := by
      have h1 : ∑ e ∈ completeEdges V, c e * ojoinYStar Estar (sstar T) e =
          ∑ e ∈ Estar, c e * (1 / 4 + sstar T e) := by
        symm
        calc ∑ e ∈ Estar, c e * (1 / 4 + sstar T e)
            = ∑ e ∈ Estar, c e * ojoinYStar Estar (sstar T) e := by
              refine sum_congr rfl fun e he => ?_
              simp [ojoinYStar, he]
          _ = ∑ e ∈ completeEdges V, c e * ojoinYStar Estar (sstar T) e := by
              refine sum_subset hEstar_sub fun e _ henot => ?_
              simp [ojoinYStar, henot]
      rw [h1]
      have h2 : ∑ e ∈ Estar, c e * (1 / 4 + sstar T e) =
          (∑ e ∈ Estar, c e) / 4 + ∑ e ∈ Estar, c e * sstar T e := by
        rw [sum_div, ← sum_add_distrib]
        exact sum_congr rfl fun e _ => by ring
      rw [h2]
    have hsplit : ∑ e ∈ completeEdges V,
          c e * (ojoinY x0 e₀ (s T) e + ojoinYStar Estar (sstar T) e) =
        ∑ e ∈ completeEdges V, c e * ojoinY x0 e₀ (s T) e +
          ∑ e ∈ completeEdges V, c e * ojoinYStar Estar (sstar T) e := by
      rw [← sum_add_distrib]
      exact sum_congr rfl fun e _ => by ring
    rw [hsplit, hy_sum, hystar_sum]
    ring
  have hexp_eq : expect μ (fun T => ∑ e ∈ completeEdges V,
        c e * (ojoinY x0 e₀ (s T) e + ojoinYStar Estar (sstar T) e)) =
      OPT / 4 + lpCost c x0 / 4 +
        (∑ e ∈ E, c e * expect μ (fun T => s T e)) +
        (∑ e ∈ Estar, c e * expect μ (fun T => sstar T e)) := by
    have h1 : expect μ (fun T => ∑ e ∈ completeEdges V,
          c e * (ojoinY x0 e₀ (s T) e + ojoinYStar Estar (sstar T) e)) =
        expect μ (fun T => OPT / 4 + lpCost c x0 / 4 +
          (∑ e ∈ E, c e * s T e) + (∑ e ∈ Estar, c e * sstar T e)) := by
      unfold expect
      exact sum_congr rfl fun T _ => by dsimp only; rw [hpoint T]
    rw [h1]
    have hconst : expect μ (fun _ => OPT / 4 + lpCost c x0 / 4) = OPT / 4 + lpCost c x0 / 4 := by
      unfold expect
      rw [← sum_mul, hμ.2, one_mul]
    have hadd : ∀ f g : Finset (Sym2 V) → ℝ,
        expect μ (fun T => f T + g T) = expect μ f + expect μ g := by
      intro f g
      unfold expect
      rw [← sum_add_distrib]
      exact sum_congr rfl fun T _ => by ring
    have hmul : ∀ (a : ℝ) (f : Finset (Sym2 V) → ℝ),
        expect μ (fun T => a * f T) = a * expect μ f := by
      intro a f
      unfold expect
      rw [mul_sum]
      exact sum_congr rfl fun T _ => by ring
    rw [hadd, hadd, hconst, expect_finset_sum, expect_finset_sum]
    congr 1
    · congr 1
      exact sum_congr rfl fun e _ => hmul (c e) (fun T => s T e)
    · exact sum_congr rfl fun e _ => hmul (c e) (fun T => sstar T e)
  have hs_bound : ∑ e ∈ E, c e * expect μ (fun T => s T e) ≤
      -(1 / 3) * epsP * β * lpCost c x0 := by
    calc ∑ e ∈ E, c e * expect μ (fun T => s T e)
        ≤ ∑ e ∈ E, c e * (-(1 / 3) * x0 e * epsP * β) :=
          sum_le_sum fun e he => mul_le_mul_of_nonneg_left (hs_exp e he) (hc_nn e)
      _ = -(1 / 3) * epsP * β * ∑ e ∈ E, c e * x0 e := by
          rw [mul_sum]
          exact sum_congr rfl fun e _ => by ring
      _ = -(1 / 3) * epsP * β * lpCost c x0 := by rw [hcx_eq]
  have hsstar_bound : ∑ e ∈ Estar, c e * expect μ (fun T => sstar T e) ≤
      218 * η * β * OPT := by
    calc ∑ e ∈ Estar, c e * expect μ (fun T => sstar T e)
        ≤ ∑ e ∈ Estar, c e * (218 * η * β) :=
          sum_le_sum fun e he => mul_le_mul_of_nonneg_left (hsstar_exp e he) (hc_nn e)
      _ = 218 * η * β * OPT := by
          rw [mul_sum]
          exact sum_congr rfl fun e _ => by ring
  have h218 : 218 * η * β = epsP * β / 6 := by
    calc 218 * η * β = (218 * η) * β := rfl
      _ = (epsP / 6) * β := by rw [hη]
      _ = epsP * β / 6 := by ring
  have hcoeff_nn : 0 ≤ 1 / 4 - (1 / 3) * epsP * β := by linarith
  calc expect μ (fun T => ∑ e ∈ completeEdges V,
          c e * (ojoinY x0 e₀ (s T) e + ojoinYStar Estar (sstar T) e))
      = OPT / 4 + lpCost c x0 / 4 +
          (∑ e ∈ E, c e * expect μ (fun T => s T e)) +
          (∑ e ∈ Estar, c e * expect μ (fun T => sstar T e)) := hexp_eq
    _ ≤ OPT / 4 + lpCost c x0 / 4 + -(1 / 3) * epsP * β * lpCost c x0 +
          218 * η * β * OPT := by linarith
    _ = OPT / 4 + (1 / 4 - (1 / 3) * epsP * β) * lpCost c x0 +
          (epsP * β / 6) * OPT := by rw [h218]; ring
    _ ≤ OPT / 4 + (1 / 4 - (1 / 3) * epsP * β) * OPT +
          (epsP * β / 6) * OPT := by nlinarith
    _ = (1 / 2 - epsP * β / 6) * OPT := by ring

/-! ### Expected minimum-cost matching bound (`expected_matching_le_of_theorem_3_1`) -/

/-- **Expected minimum-cost matching bound from Theorem 3.1** (`overview.tex:42-76`):
with `η = ε_P / 1308` (`etaMain`, `eq:whatiseta`) and `β = η / 4.1` (`betaMain`,
`def:decrease-param`), Theorem 3.1, Proposition 2.3 and `MatchingLeOJoin_Statement` imply
`E_μ[minMatchingCost c (oddVertices T)] ≤ (1/2 - ε_P β / 6) OPT`. -/
theorem expected_matching_le_of_theorem_3_1
    (h31 : Theorem_3_1_Statement)
    (h23 : Proposition_2_3_Statement)
    (hMJ : MatchingLeOJoin_Statement)
    {V : Type} [Fintype V] [DecidableEq V]
    {x0 c : Sym2 V → ℝ} {u₀ v₀ : V} {Estar : Finset (Sym2 V)}
    {μ : Finset (Sym2 V) → ℝ}
    (hx0 : IsHeldKarpFeasible x0) (hne : u₀ ≠ v₀) (he0 : x0 s(u₀, v₀) = 1)
    (hEstar : IsHamiltonianCycle Estar) (he0_star : s(u₀, v₀) ∈ Estar)
    (hμ : IsMaxEntropyDist (supportEdges x0 \ {s(u₀, v₀)}) x0 μ)
    (hc : IsMetricCost c) (hc0 : c s(u₀, v₀) = 0)
    (hlp_le : lpCost c x0 ≤ ∑ e ∈ Estar, c e) :
    expect μ (fun T => minMatchingCost c (oddVertices T)) ≤
      (1 / 2 - epsP * betaMain / 6) * ∑ e ∈ Estar, c e := by
  obtain ⟨s, sstar, hs_lb, hsstar_nn, hs_near, hsstar_exp, hs_exp⟩ :=
    h31 V x0 u₀ v₀ Estar μ etaMain betaMain hx0 hne he0 hEstar he0_star hμ
      etaMain_pos etaMain_le betaMain_pos
  have hpoint_le : ∀ T : Finset (Sym2 V), μ T ≠ 0 →
      minMatchingCost c (oddVertices T) ≤
        ∑ e ∈ completeEdges V,
          c e * (ojoinY x0 s(u₀, v₀) (s T) e + ojoinYStar Estar (sstar T) e) := by
    intro T hμT
    have hTE : T ⊆ supportEdges x0 \ {s(u₀, v₀)} := (hμ.1.2 T hμT).1
    have hT_sub : T ⊆ completeEdges V :=
      Subset.trans hTE (Subset.trans sdiff_subset (supportEdges_subset_completeEdges x0))
    have hO_even : Even (oddVertices T).card := even_card_oddVertices hT_sub
    have hfeas : IsOJoinFeasible (completeEdges V) (oddVertices T)
        (fun e => ojoinY x0 s(u₀, v₀) (s T) e + ojoinYStar Estar (sstar T) e) :=
      ojoin_feasible hx0 hne hEstar hTE etaMain_pos etaMain_le rfl
        (hs_lb T hμT) (hsstar_nn T hμT) (hs_near T hμT)
    obtain ⟨J, hJ, hJcost⟩ := h23 V (completeEdges V) c (oddVertices T)
      (fun e => ojoinY x0 s(u₀, v₀) (s T) e + ojoinYStar Estar (sstar T) e)
      (fun _ h => mem_completeEdges.mp h) (fun e _ => hc.1 e) hO_even hfeas
    have hmatch : minMatchingCost c (oddVertices T) ≤ ∑ e ∈ J, c e :=
      hMJ V c (oddVertices T) J hc hJ
    exact le_trans hmatch hJcost
  have hexp_le : expect μ (fun T => minMatchingCost c (oddVertices T)) ≤
      expect μ (fun T => ∑ e ∈ completeEdges V,
        c e * (ojoinY x0 s(u₀, v₀) (s T) e + ojoinYStar Estar (sstar T) e)) := by
    unfold expect
    refine sum_le_sum fun T _ => ?_
    by_cases hμT : μ T = 0
    · simp [hμT]
    · exact mul_le_mul_of_nonneg_left (hpoint_le T hμT) (hμ.1.1.1 T)
  have hβ_le : epsP * betaMain ≤ 3 / 4 := by
    unfold betaMain etaMain epsP
    norm_num
  exact le_trans hexp_le (expected_ojoin_cost_le hμ.1.1 hEstar hc.1 hc0 hlp_le
    two_one_eight_mul_etaMain hβ_le hsstar_exp hs_exp)

end MetricTSP
