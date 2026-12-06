module

public import MetricTSP.Overview.MainTechnical
public import MetricTSP.Polygons.Statements

import MetricTSP.Cuts.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Proof of the Main Technical Theorem (Section 4.2)

Formalization of Section 4.2 (`polygons.tex`, "Proof of the Main Technical Theorem"): deriving
Theorem 3.1 (`thm:maintechnical`, `Theorem_3_1_Statement`) from Theorem 4.6
(`lem:beforetechnicalthm`, `Theorem_4_6_Statement`) and Theorem 4.2 (`thm:cutsbothsides`,
`Theorem_4_2_Statement`).

Main components:
* `polygonSetting_of_hamiltonianCycle`: given a feasible Held–Karp solution `x⁰` with
  `x⁰_{(u₀, v₀)} = 1` and a Hamiltonian cycle `E*` containing `(u₀, v₀)`, constructs a
  `PolygonSetting V` whose `Eopt = E*`, `E = supportEdges x⁰ \ {e₀}`, and whose `z`-near minimum
  cuts avoiding `u₀, v₀` coincide with those of `zVector x⁰ E*`.
* `card_cut_compl_u0v0_eq_two`: for any spanning tree distribution `μ` on `(V, P.E)` with
  marginals `P.x`, every tree `T` in the support of `μ` has `δ(V \ {u₀, v₀})_T = 2`
  (`polygons.tex:348`).
* `theorem_3_1`: constructs the auxiliary vector `s̃` (`eq:tildesdef`), verifies
  `s̃(δ(S)) + s̃*(δ(S)) ≥ 0` on all odd `η`-near minimum cuts (`eq:tildeScutsok`,
  `eq:tildeScutstwo`, and `V \ {u₀, v₀}`), and forms the convex combination
  `s = γ s̃ + (1 - γ) ŝ`, `s* = γ s̃* + (1 - γ) ŝ*` with `γ = (15 / 32) ε_P` (`polygons.tex:364`).
-/

public section

namespace MetricTSP

open Finset

section CycleToSetting

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Cyclic shift permutation `i ↦ (i + k) mod n` on `Fin n`. -/
private def finShift {n : ℕ} (hn : 0 < n) (k : ℕ) : Fin n ≃ Fin n where
  toFun i := ⟨(i.val + k) % n, Nat.mod_lt _ hn⟩
  invFun j := ⟨(j.val + (n - k % n)) % n, Nat.mod_lt _ hn⟩
  left_inv i := by
    apply Fin.ext
    dsimp only
    have hi := i.isLt
    have hk : k % n < n := Nat.mod_lt k hn
    rw [Nat.mod_add_mod, show i.val + k + (n - k % n) = i.val + n + (k - k % n) by
      have := Nat.mod_le k n; omega]
    have hdiv : n ∣ k - k % n := ⟨k / n, by have := Nat.div_add_mod k n; omega⟩
    obtain ⟨q, hq⟩ := hdiv
    rw [hq, show i.val + n + n * q = i.val + n * (q + 1) by ring,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hi]
  right_inv j := by
    apply Fin.ext
    dsimp only
    have hj := j.isLt
    have hk : k % n < n := Nat.mod_lt k hn
    rw [Nat.mod_add_mod, show j.val + (n - k % n) + k = j.val + n + (k - k % n) by
      have := Nat.mod_le k n; omega]
    have hdiv : n ∣ k - k % n := ⟨k / n, by have := Nat.div_add_mod k n; omega⟩
    obtain ⟨q, hq⟩ := hdiv
    rw [hq, show j.val + n + n * q = j.val + n * (q + 1) by ring,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hj]

private theorem finRotate_val {n : ℕ} (hn : 2 ≤ n) (i : Fin n) :
    (finRotate n i).val = (i.val + 1) % n := by
  cases n with
  | zero => omega
  | succ m =>
    rw [coe_finRotate]
    have hi := i.isLt
    split_ifs with h
    · subst h; simp
    · have hne : i.val ≠ m := fun hv => h (Fin.ext hv)
      exact (Nat.mod_eq_of_lt (by omega)).symm

private theorem finShift_finRotate {n : ℕ} (hn : 2 ≤ n) (k : ℕ) (i : Fin n) :
    finShift (by omega) k (finRotate n i) = finRotate n (finShift (by omega) k i) := by
  apply Fin.ext
  rw [finRotate_val hn]
  dsimp [finShift]
  rw [finRotate_val hn, Nat.mod_add_mod, Nat.mod_add_mod]
  congr 1
  omega

omit [Fintype V] in
private theorem cycleEdges_comp_finShift {n : ℕ} (hn : 2 ≤ n) (σ : Fin n ≃ V) (k : ℕ) :
    cycleEdges ((finShift (by omega) k).trans σ) = cycleEdges σ := by
  ext e
  simp only [cycleEdges, mem_image, mem_univ, true_and, Equiv.trans_apply]
  constructor
  · rintro ⟨i, rfl⟩
    refine ⟨finShift (by omega) k i, ?_⟩
    rw [finShift_finRotate hn k i]
  · rintro ⟨j, rfl⟩
    refine ⟨(finShift (by omega) k).symm j, ?_⟩
    rw [finShift_finRotate hn k, Equiv.apply_symm_apply]

private theorem finRotate_rev_finRotate {n : ℕ} (hn : 2 ≤ n) (i : Fin n) :
    finRotate n (finRotate n i).rev = i.rev := by
  apply Fin.ext
  rw [finRotate_val hn, Fin.val_rev, Fin.val_rev, finRotate_val hn]
  have hi := i.isLt
  by_cases hlast : i.val + 1 = n
  · rw [hlast, Nat.mod_self]
    have h1 : n - (0 + 1) + 1 = n := by omega
    rw [h1, Nat.mod_self]; omega
  · have hmod : (i.val + 1) % n = i.val + 1 := Nat.mod_eq_of_lt (by omega)
    rw [hmod]
    have h1 : n - (i.val + 1 + 1) + 1 = n - (i.val + 1) := by omega
    rw [h1, Nat.mod_eq_of_lt (by omega)]

omit [Fintype V] in
private theorem cycleEdges_comp_revPerm {n : ℕ} (hn : 2 ≤ n) (σ : Fin n ≃ V) :
    cycleEdges (Fin.revPerm.trans σ) = cycleEdges σ := by
  ext e
  simp only [cycleEdges, mem_image, mem_univ, true_and, Equiv.trans_apply, Fin.revPerm_apply]
  constructor
  · rintro ⟨i, rfl⟩
    refine ⟨(finRotate n i).rev, ?_⟩
    rw [finRotate_rev_finRotate hn i, Sym2.eq_swap]
  · rintro ⟨j, rfl⟩
    refine ⟨(finRotate n j).rev, ?_⟩
    rw [Fin.rev_rev, finRotate_rev_finRotate hn j, Fin.rev_rev, Sym2.eq_swap]

/-- From a Hamiltonian cycle `E*` containing `s(u₀, v₀)`, build an ordering `τ : Fin |V| ≃ V`
with `τ 0 = u₀`, `τ (|V| - 1) = v₀`, and `cycleEdges τ = E*`. -/
private theorem exists_cycle_order {u₀ v₀ : V} {Estar : Finset (Sym2 V)}
    (hham : IsHamiltonianCycle Estar) (he0 : s(u₀, v₀) ∈ Estar) :
    ∃ τ : Fin (Fintype.card V) ≃ V,
      τ ⟨0, by have := hham.1; omega⟩ = u₀ ∧
      τ ⟨Fintype.card V - 1, by have := hham.1; omega⟩ = v₀ ∧
      cycleEdges τ = Estar := by
  obtain ⟨hn3, σ, rfl⟩ := hham
  let n := Fintype.card V
  have hn2 : 2 ≤ n := by omega
  have hn0 : 0 < n := by omega
  -- Helper: given an orientation with `σ' k = v₀` and `σ' (finRotate n k) = u₀`, shift it.
  have of_oriented : ∀ (σ' : Fin n ≃ V), cycleEdges σ' = cycleEdges σ →
      (∃ k : Fin n, σ' k = v₀ ∧ σ' (finRotate n k) = u₀) →
      ∃ τ : Fin n ≃ V, τ ⟨0, hn0⟩ = u₀ ∧ τ ⟨n - 1, by omega⟩ = v₀ ∧
        cycleEdges τ = cycleEdges σ := by
    intro σ' hcy ⟨k, hkv, hku⟩
    refine ⟨(finShift hn0 (k.val + 1)).trans σ', ?_, ?_, ?_⟩
    · dsimp [finShift]
      have hfin : (⟨(0 + (k.val + 1)) % n, Nat.mod_lt _ hn0⟩ : Fin n) = finRotate n k := by
        apply Fin.ext; rw [finRotate_val hn2]; simp
      rw [hfin, hku]
    · dsimp [finShift]
      have hfin : (⟨(n - 1 + (k.val + 1)) % n, Nat.mod_lt _ hn0⟩ : Fin n) = k := by
        apply Fin.ext
        dsimp only
        rw [show n - 1 + (k.val + 1) = k.val + n by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt k.isLt]
      rw [hfin, hkv]
    · rw [cycleEdges_comp_finShift hn2 σ' (k.val + 1), hcy]
  rcases mem_image.mp he0 with ⟨k, _, hk⟩
  rw [Sym2.eq_iff] at hk
  rcases hk with ⟨hku, hkv⟩ | ⟨hkv, hku⟩
  · -- Reverse `σ` to swap the direction of `(u₀, v₀)`.
    apply of_oriented (Fin.revPerm.trans σ) (cycleEdges_comp_revPerm hn2 σ)
    refine ⟨(finRotate n k).rev, ?_, ?_⟩
    · simp only [Equiv.trans_apply, Fin.revPerm_apply, Fin.rev_rev]
      exact hkv
    · simp only [Equiv.trans_apply, Fin.revPerm_apply, finRotate_rev_finRotate hn2 k, Fin.rev_rev,
        hku]
  · exact of_oriented σ rfl ⟨k, hkv, hku⟩

/-- Build a `PolygonSetting V` from a feasible Held–Karp solution `x⁰` with `x⁰_{(u₀, v₀)} = 1`
and a Hamiltonian cycle `E*` containing `(u₀, v₀)`. -/
noncomputable def polygonSetting_of_hamiltonianCycle (x0 : Sym2 V → ℝ) (u₀ v₀ : V)
    (Estar : Finset (Sym2 V))
    (hx0 : IsHeldKarpFeasible x0) (he0 : x0 s(u₀, v₀) = 1)
    (hham : IsHamiltonianCycle Estar) (he0_star : s(u₀, v₀) ∈ Estar) :
    PolygonSetting V :=
  let h := exists_cycle_order hham he0_star
  let τ := h.choose
  { x₀ := x0
    u₀ := u₀
    v₀ := v₀
    hx₀ := hx0
    hx₀_e₀ := he0
    pos := τ.symm
    pos_u₀ := by
      have h0 := h.choose_spec.1
      rw [← h0, Equiv.symm_apply_apply]
    pos_v₀ := by
      have h1 := h.choose_spec.2.1
      rw [← h1, Equiv.symm_apply_apply] }

theorem polygonSetting_of_hamiltonianCycle_Eopt (x0 : Sym2 V → ℝ) (u₀ v₀ : V)
    (Estar : Finset (Sym2 V))
    (hx0 : IsHeldKarpFeasible x0) (he0 : x0 s(u₀, v₀) = 1)
    (hham : IsHamiltonianCycle Estar) (he0_star : s(u₀, v₀) ∈ Estar) :
    (polygonSetting_of_hamiltonianCycle x0 u₀ v₀ Estar hx0 he0 hham he0_star).Eopt = Estar := by
  unfold polygonSetting_of_hamiltonianCycle PolygonSetting.Eopt PolygonSetting.optEdge
  dsimp only
  set h := exists_cycle_order hham he0_star
  have hcy := h.choose_spec.2.2
  have hn2 : 2 ≤ Fintype.card V := by have := hham.1; omega
  trans cycleEdges h.choose
  · unfold cycleEdges
    refine image_congr fun i _ => ?_
    simp only [Equiv.symm_symm]
    congr 2
    apply Fin.ext
    exact (finRotate_val hn2 i).symm
  · exact hcy

theorem polygonSetting_E_eq_supportEdges_sdiff (P : PolygonSetting V) :
    P.E = supportEdges P.x₀ \ {P.e₀} := by
  ext e
  simp only [PolygonSetting.mem_E, mem_sdiff, supportEdges, mem_filter, completeEdges, mem_univ,
    true_and, mem_singleton]
  tauto

theorem polygonSetting_sum_cut_zVector_eq (P : PolygonSetting V) {S : Finset V}
    (hu : P.u₀ ∉ S) (hv : P.v₀ ∉ S) :
    ∑ e ∈ cut (completeEdges V) S, zVector P.x₀ P.Eopt e = ∑ e ∈ cut P.Ez S, P.z e := by
  have hsub : cut P.Ez S ⊆ cut (completeEdges V) S := by
    intro e he
    induction e using Sym2.ind with
    | _ a b =>
      rw [mem_cut] at he ⊢
      exact ⟨mem_filter.mpr ⟨mem_univ _, P.Ez_not_isDiag _ he.1⟩, he.2⟩
  have hne_e0 : ∀ e ∈ cut (completeEdges V) S, e ≠ P.e₀ := by
    intro e he hEq
    rw [hEq, PolygonSetting.e₀, mem_cut] at he
    rcases he.2 with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact hu h1
    · exact hv h1
  rw [← sum_subset hsub]
  · refine sum_congr rfl fun e he => ?_
    have hne : e ≠ P.e₀ := hne_e0 e (hsub he)
    simp only [zVector, PolygonSetting.z, PolygonSetting.x, PolygonSetting.optVec, hne, ↓reduceIte]
  · intro e he hnot
    have hne : e ≠ P.e₀ := hne_e0 e he
    induction e using Sym2.ind with
    | _ a b =>
      rw [mem_cut] at he hnot
      have hnd : ¬ (s(a, b) : Sym2 V).IsDiag := (mem_filter.mp he.1).2
      have hnotEz : s(a, b) ∉ P.Ez := fun hmem => hnot ⟨hmem, he.2⟩
      have hnotE : s(a, b) ∉ P.E := fun hmem => hnotEz (mem_union_left _ hmem)
      have hnotO : s(a, b) ∉ P.Eopt := fun hmem => hnotEz (mem_union_right _ hmem)
      have hx0 : P.x₀ s(a, b) = 0 := by
        by_contra h0
        exact hnotE (P.mem_E.mpr ⟨hnd, h0, hne⟩)
      simp [zVector, hx0, hnotO]

end CycleToSetting

section ComplCutDegree

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- For any edge subset `A ⊆ E` and any distribution `μ` with marginals `x` on `E`,
`E_μ[|A ∩ T|] = x(A)`. -/
theorem expect_card_inter_eq_sum {E A : Finset (Sym2 V)} {μ : Finset (Sym2 V) → ℝ}
    {x : Sym2 V → ℝ} (hmarg : HasMarginals μ E x) (hAE : A ⊆ E) :
    expect μ (fun T => ((A ∩ T).card : ℝ)) = ∑ e ∈ A, x e := by
  unfold expect
  have hcard : ∀ T : Finset (Sym2 V),
      ((A ∩ T).card : ℝ) = ∑ e ∈ A, (if e ∈ T then (1 : ℝ) else 0) := by
    intro T
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
    congr 1
  simp_rw [hcard, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun e he => ?_
  rw [← hmarg e (hAE he)]
  unfold marginal prob
  refine sum_congr rfl fun T _ => ?_
  split_ifs <;> ring

/-- In any spanning tree `T` of `(V, E)` with `|V| ≥ 2`, every vertex `w` has at least one incident
edge in `T`. -/
private theorem one_le_card_cut_singleton_of_isSpanningTree {E T : Finset (Sym2 V)}
    (hcard : 2 ≤ Fintype.card V) (hT : IsSpanningTree E T) (w : V) :
    1 ≤ (cut E {w} ∩ T).card := by
  have hex : ∃ v : V, v ≠ w := by
    by_contra hall
    push Not at hall
    have hsub : (univ : Finset V) ⊆ {w} := fun v _ => mem_singleton.mpr (hall v)
    have hle := card_le_card hsub
    rw [card_univ, card_singleton] at hle
    omega
  obtain ⟨v, hvw⟩ := hex
  have hconn := hT.2.connected
  obtain ⟨p⟩ := hconn.preconnected w v
  cases p with
  | nil => exact absurd rfl hvw
  | @cons _ u _ hadj _ =>
    have hadj' := (SimpleGraph.fromEdgeSet_adj _).mp hadj
    have hmemT : s(w, u) ∈ T := hadj'.1
    have hne : w ≠ u := hadj'.2
    have hmemE : s(w, u) ∈ E := hT.1 hmemT
    have hmemCut : s(w, u) ∈ cut E {w} := by
      rw [mem_cut]
      exact ⟨hmemE, Or.inl ⟨mem_singleton_self w, fun h => hne (mem_singleton.mp h).symm⟩⟩
    exact card_pos.mpr ⟨s(w, u), mem_inter.mpr ⟨hmemCut, hmemT⟩⟩

/-- In `PolygonSetting`, `x(δ_E(u₀)) = 1` and `x(δ_E(v₀)) = 1`. -/
private theorem sum_cut_singleton_u0_or_v0 (P : PolygonSetting V) {w : V}
    (hw : w = P.u₀ ∨ w = P.v₀) :
    ∑ e ∈ cut P.E {w}, P.x e = 1 := by
  have hdeg : ∑ e ∈ cut (completeEdges V) {w}, P.x₀ e = 2 := P.hx₀.1 w
  have he0_mem : P.e₀ ∈ cut (completeEdges V) {w} := by
    rw [PolygonSetting.e₀, mem_cut]
    refine ⟨mem_filter.mpr ⟨mem_univ _, P.e₀_not_isDiag⟩, ?_⟩
    rcases hw with rfl | rfl
    · exact Or.inl ⟨mem_singleton_self _, fun h => P.u₀_ne_v₀ (mem_singleton.mp h).symm⟩
    · exact Or.inr ⟨mem_singleton_self _, fun h => P.u₀_ne_v₀ (mem_singleton.mp h)⟩
  have hsub : cut P.E {w} ⊆ (cut (completeEdges V) {w}).erase P.e₀ := by
    intro e he
    have heE : e ∈ P.E := cut_subset _ _ he
    have hne : e ≠ P.e₀ := (P.mem_E.mp heE).2.2
    rw [mem_erase]
    refine ⟨hne, ?_⟩
    induction e using Sym2.ind with
    | _ a b =>
      rw [mem_cut] at he ⊢
      exact ⟨mem_filter.mpr ⟨mem_univ _, P.E_not_isDiag _ he.1⟩, he.2⟩
  have hsum_erase : ∑ e ∈ (cut (completeEdges V) {w}).erase P.e₀, P.x₀ e =
      ∑ e ∈ cut P.E {w}, P.x e := by
    rw [← sum_subset hsub]
    · refine sum_congr rfl fun e he => (P.x_eq_x₀_of_mem_E (cut_subset _ _ he)).symm
    · intro e he hnot
      rw [mem_erase] at he
      induction e using Sym2.ind with
      | _ a b =>
        rw [mem_cut] at he hnot
        have hnd : ¬ (s(a, b) : Sym2 V).IsDiag := (mem_filter.mp he.2.1).2
        by_contra h0
        exact hnot ⟨P.mem_E.mpr ⟨hnd, h0, he.1⟩, he.2.2⟩
  have hadd := add_sum_erase (cut (completeEdges V) {w}) P.x₀ he0_mem
  rw [hdeg, hsum_erase, PolygonSetting.e₀, P.hx₀_e₀] at hadd
  linarith

/-- For any spanning tree distribution `μ` on `(V, P.E)` with marginals `P.x`, every tree `T` in
the support of `μ` has `δ(u₀)_T = 1` and `δ(v₀)_T = 1`. -/
private theorem card_cut_singleton_u0_or_v0_eq_one (P : PolygonSetting V)
    {μ : Finset (Sym2 V) → ℝ} (hdist : IsSpanningTreeDist P.E μ)
    (hmarg : HasMarginals μ P.E P.x) {w : V} (hw : w = P.u₀ ∨ w = P.v₀)
    {T : Finset (Sym2 V)} (hT : μ T ≠ 0) :
    (cut P.E {w} ∩ T).card = 1 := by
  have hcard2 : 2 ≤ Fintype.card V := by have := P.three_le_card; omega
  have hexp : expect μ (fun T' => ((cut P.E {w} ∩ T').card : ℝ)) = 1 := by
    rw [expect_card_inter_eq_sum hmarg (cut_subset _ _), sum_cut_singleton_u0_or_v0 P hw]
  have hsum0 : ∑ T' : Finset (Sym2 V), μ T' * (((cut P.E {w} ∩ T').card : ℝ) - 1) = 0 := by
    have hrewrite :
        ∑ T' : Finset (Sym2 V), μ T' * (((cut P.E {w} ∩ T').card : ℝ) - 1) =
          expect μ (fun T' => ((cut P.E {w} ∩ T').card : ℝ)) - ∑ T', μ T' := by
      unfold expect
      rw [← sum_sub_distrib]
      refine sum_congr rfl fun T' _ => by ring
    rw [hrewrite, hexp, hdist.1.2, sub_self]
  have hnonneg : ∀ T' ∈ (univ : Finset (Finset (Sym2 V))),
      0 ≤ μ T' * (((cut P.E {w} ∩ T').card : ℝ) - 1) := by
    intro T' _
    by_cases h0 : μ T' = 0
    · rw [h0, zero_mul]
    · have h1 : (1 : ℝ) ≤ ((cut P.E {w} ∩ T').card : ℝ) := by
        exact_mod_cast one_le_card_cut_singleton_of_isSpanningTree hcard2 (hdist.2 T' h0) w
      exact mul_nonneg (hdist.1.1 T') (by linarith)
  have hzero := (sum_eq_zero_iff_of_nonneg hnonneg).mp hsum0 T (mem_univ T)
  have hsub0 : ((cut P.E {w} ∩ T).card : ℝ) - 1 = 0 :=
    (mul_eq_zero.mp hzero).resolve_left hT
  have hreal : ((cut P.E {w} ∩ T).card : ℝ) = 1 := by linarith
  exact_mod_cast hreal

/-- Unnumbered claim in Section 4.2 (`polygons.tex:348`): for `S = V \ {u₀, v₀}` and any spanning
tree distribution `μ` on `(V, P.E)` with marginals `P.x`, every tree `T` in the support of `μ`
satisfies `δ(S)_T = δ(u₀)_T + δ(v₀)_T = 2`. -/
theorem card_cut_compl_u0v0_eq_two (P : PolygonSetting V) {μ : Finset (Sym2 V) → ℝ}
    (hdist : IsSpanningTreeDist P.E μ) (hmarg : HasMarginals μ P.E P.x)
    {T : Finset (Sym2 V)} (hT : μ T ≠ 0) :
    (cut P.E (univ \ {P.u₀, P.v₀}) ∩ T).card = 2 := by
  have hcut_eq : cut P.E (univ \ {P.u₀, P.v₀}) = cut P.E {P.u₀} ∪ cut P.E {P.v₀} := by
    have hcompl : univ \ ({P.u₀, P.v₀} : Finset V) = ({P.u₀, P.v₀} : Finset V)ᶜ := by
      ext v; simp
    rw [hcompl, cut_compl]
    ext e
    induction e using Sym2.ind with
    | _ a b =>
      simp only [mem_cut, mem_union, mem_insert, mem_singleton]
      constructor
      · rintro ⟨he, ⟨rfl | rfl, hnot⟩ | ⟨rfl | rfl, hnot⟩⟩
        · exact Or.inl ⟨he, Or.inl ⟨rfl, fun h => hnot (Or.inl h)⟩⟩
        · exact Or.inr ⟨he, Or.inl ⟨rfl, fun h => hnot (Or.inr h)⟩⟩
        · exact Or.inl ⟨he, Or.inr ⟨rfl, fun h => hnot (Or.inl h)⟩⟩
        · exact Or.inr ⟨he, Or.inr ⟨rfl, fun h => hnot (Or.inr h)⟩⟩
      · rintro (⟨he, ⟨rfl, hb⟩ | ⟨rfl, ha⟩⟩ | ⟨he, ⟨rfl, hb⟩ | ⟨rfl, ha⟩⟩)
        · refine ⟨he, Or.inl ⟨Or.inl rfl, ?_⟩⟩
          rintro (rfl | rfl)
          · exact hb rfl
          · exact P.e₀_not_mem_E he
        · refine ⟨he, Or.inr ⟨Or.inl rfl, ?_⟩⟩
          rintro (rfl | rfl)
          · exact ha rfl
          · exact P.e₀_not_mem_E (by unfold PolygonSetting.e₀; rw [Sym2.eq_swap]; exact he)
        · refine ⟨he, Or.inl ⟨Or.inr rfl, ?_⟩⟩
          rintro (rfl | rfl)
          · exact P.e₀_not_mem_E (by unfold PolygonSetting.e₀; rw [Sym2.eq_swap]; exact he)
          · exact hb rfl
        · refine ⟨he, Or.inr ⟨Or.inr rfl, ?_⟩⟩
          rintro (rfl | rfl)
          · exact P.e₀_not_mem_E he
          · exact ha rfl
  have hdisj : Disjoint (cut P.E {P.u₀}) (cut P.E {P.v₀}) := by
    rw [Finset.disjoint_left]
    intro e h1 h2
    induction e using Sym2.ind with
    | _ a b =>
      simp only [mem_cut, mem_singleton] at h1 h2
      rcases h1.2 with ⟨rfl, hb⟩ | ⟨rfl, ha⟩ <;> rcases h2.2 with ⟨h, _⟩ | ⟨h, _⟩
      · exact P.u₀_ne_v₀ h
      · exact P.e₀_not_mem_E (by unfold PolygonSetting.e₀; rw [← h]; exact h1.1)
      · exact P.e₀_not_mem_E (by unfold PolygonSetting.e₀; rw [← h, Sym2.eq_swap]; exact h1.1)
      · exact P.u₀_ne_v₀ h
  rw [hcut_eq, union_inter_distrib_right, card_union_of_disjoint (hdisj.mono inter_subset_left inter_subset_left)]
  rw [card_cut_singleton_u0_or_v0_eq_one P hdist hmarg (Or.inl rfl) hT,
    card_cut_singleton_u0_or_v0_eq_one P hdist hmarg (Or.inr rfl) hT]

end ComplCutDegree

section ProofOfMainTechnical

/-- Auxiliary slack vector `s̃` from (`eq:tildesdef`), with `s̃(e₀) = 0` (any real works, since
`e₀ ∉ δ(S)` for cuts avoiding `u₀, v₀`). -/
private noncomputable def sTilde {V : Type*} [Fintype V] [DecidableEq V] (P : PolygonSetting V)
    (Eg : Finset (Sym2 V)) (η β : ℝ) (e : Sym2 V) : ℝ :=
  if e = P.e₀ then 0
  else if e ∈ Eg then P.x e * (4 * β / 3)
  else -(P.x e * (4 * β / 5) * (1 - 2 * η))

private theorem sTilde_ge_neg {V : Type*} [Fintype V] [DecidableEq V] (P : PolygonSetting V)
    (Eg : Finset (Sym2 V)) {η β : ℝ} (hη0 : 0 < η) (hβ : 0 < β) {e : Sym2 V} (he : e ∈ P.E) :
    -(P.x e * β) ≤ sTilde P Eg η β e := by
  have hne : e ≠ P.e₀ := (P.mem_E.mp he).2.2
  have hx : 0 ≤ P.x e := P.x_nonneg e
  have hxβ : 0 ≤ P.x e * β := mul_nonneg hx (le_of_lt hβ)
  unfold sTilde
  simp only [hne, ↓reduceIte]
  split_ifs
  · nlinarith
  · have hcoeff : (4 / 5 : ℝ) * (1 - 2 * η) ≤ 1 := by linarith
    have hmul := mul_le_mul_of_nonneg_left hcoeff hxβ
    linarith

/-- Equation (`eq:tildeScutsok`): for any `η`-near minimum cut `S` of `z` crossed on at most one
side with `S ≠ V \ {u₀, v₀}`, if `x(δ(S) ∩ E_g) ≥ 3/4`, then `s̃(δ(S)) ≥ 0`. -/
private theorem sum_sTilde_cut_nonneg {V : Type*} [Fintype V] [DecidableEq V] (P : PolygonSetting V)
    (Eg : Finset (Sym2 V)) {η β : ℝ} (hη0 : 0 < η) (hη : η ≤ 1 / 10 ^ 12) (hβ : 0 < β)
    {S : Finset V} (hS : P.IsZNearMinCut η S)
    (hgood : (3 / 4 : ℝ) ≤ ∑ e ∈ cut P.E S ∩ Eg, P.x e) :
    0 ≤ ∑ e ∈ cut P.E S, sTilde P Eg η β e := by
  have hsplit : cut P.E S = (cut P.E S ∩ Eg) ∪ (cut P.E S \ Eg) := by
    ext e; simp only [mem_union, mem_inter, mem_sdiff]; tauto
  have hdisj : Disjoint (cut P.E S ∩ Eg) (cut P.E S \ Eg) := by
    rw [Finset.disjoint_left]
    intro e h1 h2
    exact (mem_sdiff.mp h2).2 (mem_inter.mp h1).2
  have hsum_split : ∑ e ∈ cut P.E S, sTilde P Eg η β e =
      (4 * β / 3) * (∑ e ∈ cut P.E S ∩ Eg, P.x e) -
      (4 * β / 5) * (1 - 2 * η) * (∑ e ∈ cut P.E S \ Eg, P.x e) := by
    conv_lhs => rw [hsplit]
    rw [sum_union hdisj]
    have h1 : ∑ e ∈ cut P.E S ∩ Eg, sTilde P Eg η β e =
        (4 * β / 3) * ∑ e ∈ cut P.E S ∩ Eg, P.x e := by
      rw [mul_sum]
      refine sum_congr rfl fun e he => ?_
      have heE : e ∈ P.E := cut_subset _ _ (mem_inter.mp he).1
      have hne : e ≠ P.e₀ := (P.mem_E.mp heE).2.2
      have heg : e ∈ Eg := (mem_inter.mp he).2
      unfold sTilde
      simp only [hne, heg, ↓reduceIte]
      ring
    have h2 : ∑ e ∈ cut P.E S \ Eg, sTilde P Eg η β e =
        -((4 * β / 5) * (1 - 2 * η) * ∑ e ∈ cut P.E S \ Eg, P.x e) := by
      rw [mul_sum, ← sum_neg_distrib]
      refine sum_congr rfl fun e he => ?_
      have heE : e ∈ P.E := cut_subset _ _ (mem_sdiff.mp he).1
      have hne : e ≠ P.e₀ := (P.mem_E.mp heE).2.2
      have heg : e ∉ Eg := (mem_sdiff.mp he).2
      unfold sTilde
      simp only [hne, heg, ↓reduceIte]
      ring
    rw [h1, h2]
    ring
  have hx_cut : ∑ e ∈ cut P.E S, P.x e ≤ 2 + 2 * η := P.isNearMinCut_x_of_isZNearMinCut hS
  have hx_split : ∑ e ∈ cut P.E S, P.x e =
      (∑ e ∈ cut P.E S ∩ Eg, P.x e) + (∑ e ∈ cut P.E S \ Eg, P.x e) := by
    conv_lhs => rw [hsplit]
    rw [sum_union hdisj]
  set g := ∑ e ∈ cut P.E S ∩ Eg, P.x e
  set b := ∑ e ∈ cut P.E S \ Eg, P.x e
  have hb_le : b ≤ 5 / 4 + 2 * η := by linarith
  have h1m2η : 0 ≤ 1 - 2 * η := by linarith
  have hcoeff : 0 ≤ (4 * β / 5) * (1 - 2 * η) := by nlinarith
  have hstep : (4 * β / 5) * (1 - 2 * η) * b ≤ (4 * β / 5) * (1 - 2 * η) * (5 / 4 + 2 * η) :=
    mul_le_mul_of_nonneg_left hb_le hcoeff
  have hquad : (4 * β / 5) * (1 - 2 * η) * (5 / 4 + 2 * η) ≤ β := by
    have hdiff : β - (4 * β / 5) * (1 - 2 * η) * (5 / 4 + 2 * η) =
        β * ((2 / 5) * η + (16 / 5) * η ^ 2) := by ring
    have hpos : 0 ≤ β * ((2 / 5) * η + (16 / 5) * η ^ 2) := by nlinarith
    linarith
  rw [hsum_split]
  nlinarith

private theorem expect_const {ι : Type*} [Fintype ι] {μ : Finset ι → ℝ} (hμ : IsProbMeasure μ)
    (c : ℝ) : expect μ (fun _ => c) = c := by
  unfold expect
  rw [← sum_mul, hμ.2, one_mul]

private theorem expect_linear_comb {ι : Type*} [Fintype ι] (μ : Finset ι → ℝ) (a b : ℝ)
    (f g : Finset ι → ℝ) :
    expect μ (fun T => a * f T + b * g T) = a * expect μ f + b * expect μ g := by
  unfold expect
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun T _ => by ring

/-- **Theorem 3.1** (`thm:maintechnical`, Section 4.2): proof of the Main Technical Theorem from
Theorem 4.6 (`Theorem_4_6_Statement`) and Theorem 4.2 (`Theorem_4_2_Statement`).

Follows `polygons.tex:334–365` with the paper's mixture weight `γ = (15 / 32) ε_P`. -/
theorem theorem_3_1 (h46 : Theorem_4_6_Statement) (h42 : Theorem_4_2_Statement) :
    Theorem_3_1_Statement := by
  intro V _ _ x0 u₀ v₀ Estar μ η β hx0 huv he0 hham he0_star hμ hη0 hη hβ
  -- Construct the PolygonSetting for `(x0, u₀, v₀, Estar)`.
  let P := polygonSetting_of_hamiltonianCycle x0 u₀ v₀ Estar hx0 he0 hham he0_star
  have hEopt : P.Eopt = Estar :=
    polygonSetting_of_hamiltonianCycle_Eopt x0 u₀ v₀ Estar hx0 he0 hham he0_star
  have hE : P.E = supportEdges x0 \ {s(u₀, v₀)} :=
    polygonSetting_E_eq_supportEdges_sdiff P
  have hx_eq : ∀ e ∈ P.E, P.x e = x0 e := fun _ he => P.x_eq_x₀_of_mem_E he
  have hmarg_iff : ∀ ν, HasMarginals ν P.E P.x ↔ HasMarginals ν (supportEdges x0 \ {s(u₀, v₀)}) x0 := by
    intro ν
    rw [← hE]
    exact ⟨fun h e he => by rw [← hx_eq e he]; exact h e he,
      fun h e he => by rw [hx_eq e he]; exact h e he⟩
  have hμP : IsMaxEntropyDist P.E P.x μ := by
    refine ⟨?_, (hmarg_iff μ).mpr hμ.2.1, fun ν hνd hνm => ?_⟩
    · rw [hE]; exact hμ.1
    · exact hμ.2.2 ν (by rw [← hE]; exact hνd) ((hmarg_iff ν).mp hνm)
  -- Apply Theorem 4.6 (`lem:beforetechnicalthm`) and Theorem 4.2 (`thm:cutsbothsides`).
  obtain ⟨Eg, shat, shatstar, hEg_sub, hshat_ge, hshat_zero, hshatstar_nn, hshat_cut,
    hshat_exp, hshatstar_exp, hEg_cut⟩ := h46 V P μ η β hμP hη0 hη hβ
  have hη_nonneg : 0 ≤ η := le_of_lt hη0
  have hη_lt : η < 1 / 100 := by linarith
  obtain ⟨stildestar, hstildestar_nn, hstildestar_cut, hstildestar_exp⟩ :=
    h42 V P μ η β hμP.1 hμP.2.1 hη_nonneg hη_lt hβ
  -- Mixture weight `γ = (15 / 32) * ε_P` (`polygons.tex:364`).
  set γ : ℝ := (15 / 32 : ℝ) * epsP
  have hγ_nonneg : 0 ≤ γ := by unfold γ epsP; norm_num
  have hγ_le_one : γ ≤ 1 := by unfold γ epsP; norm_num
  have h1mγ_nonneg : 0 ≤ 1 - γ := by linarith
  -- Define `s = γ s̃ + (1 - γ) ŝ` and `s* = γ s̃* + (1 - γ) ŝ*`.
  refine ⟨fun T e => γ * sTilde P Eg η β e + (1 - γ) * shat T e,
    fun T e => γ * stildestar T e + (1 - γ) * shatstar T e, ?_, ?_, ?_, ?_, ?_⟩
  · -- (i) Lower bound `s_e ≥ -x_e β` for `e ∈ E`.
    intro T hT e he
    have heP : e ∈ P.E := by rw [hE]; exact he
    have h1 : -(P.x e * β) ≤ sTilde P Eg η β e := sTilde_ge_neg P Eg hη0 hβ heP
    have h2 : -(P.x e * β) ≤ shat T e := by
      by_cases heg : e ∈ Eg
      · exact hshat_ge T hT e heg
      · rw [hshat_zero T hT e (mem_sdiff.mpr ⟨heP, heg⟩)]
        have := P.x_nonneg e
        nlinarith
    rw [← hx_eq e heP]
    nlinarith
  · -- Nonnegativity of `s*` on `E*`.
    intro T hT e he
    have heP : e ∈ P.Eopt := by rw [hEopt]; exact he
    have h1 := hstildestar_nn T hT e heP
    have h2 := hshatstar_nn T hT e heP
    nlinarith
  · -- (ii) Satisfaction of odd `η`-near minimum cuts of `z`.
    intro T hT S hu hv hnmc hodd
    rw [← hE] at hodd ⊢
    rw [← hEopt]
    have hSne : S.Nonempty := by
      by_contra hempty
      rw [not_nonempty_iff_eq_empty] at hempty
      rw [hempty, cut_empty, empty_inter, card_empty] at hodd
      exact Nat.not_odd_zero hodd
    have hnmcP : IsNearMinCut P.Ez P.z η S := by
      unfold IsNearMinCut at hnmc ⊢
      have hsum := polygonSetting_sum_cut_zVector_eq P hu hv
      have hx0P : P.x₀ = x0 := rfl
      rw [hEopt, hx0P] at hsum
      linarith
    have hS : P.IsZNearMinCut η S := ⟨hSne, hu, hv, hnmcP⟩
    -- Check `s̃(δ(S)) + s̃*(δ(S)) ≥ 0` (`eq:tildeScutsok`, `eq:tildeScutstwo`, `V \ {u₀, v₀}`).
    have htilde_ok :
        0 ≤ ∑ e ∈ cut P.E S, sTilde P Eg η β e + ∑ e ∈ cut P.Eopt S, stildestar T e := by
      by_cases hcompl : S = univ \ {P.u₀, P.v₀}
      · exfalso
        have h2 := card_cut_compl_u0v0_eq_two P hμP.1 hμP.2.1 hT
        rw [hcompl, h2] at hodd
        exact (by decide : ¬ Odd 2) hodd
      · by_cases hboth : P.CrossedOnBothSides η S
        · exact hstildestar_cut T hT (sTilde P Eg η β)
            (fun e he => sTilde_ge_neg P Eg hη0 hβ he) S hS hboth hodd
        · have h1 : 0 ≤ ∑ e ∈ cut P.E S, sTilde P Eg η β e :=
            sum_sTilde_cut_nonneg P Eg hη0 hη hβ hS (hEg_cut S hS hboth hcompl)
          have h2 : 0 ≤ ∑ e ∈ cut P.Eopt S, stildestar T e :=
            sum_nonneg fun e he => hstildestar_nn T hT e (cut_subset _ _ he)
          linarith
    have hhat_ok :
        0 ≤ ∑ e ∈ cut P.E S, shat T e + ∑ e ∈ cut P.Eopt S, shatstar T e :=
      hshat_cut T hT S hS hodd
    have hcomb :
        ∑ e ∈ cut P.E S, (γ * sTilde P Eg η β e + (1 - γ) * shat T e) +
          ∑ e ∈ cut P.Eopt S, (γ * stildestar T e + (1 - γ) * shatstar T e) =
        γ * (∑ e ∈ cut P.E S, sTilde P Eg η β e + ∑ e ∈ cut P.Eopt S, stildestar T e) +
          (1 - γ) * (∑ e ∈ cut P.E S, shat T e + ∑ e ∈ cut P.Eopt S, shatstar T e) := by
      simp only [sum_add_distrib, ← mul_sum]
      ring
    rw [hcomb]
    nlinarith
  · -- (iii) Expectation bound on `s*`: `E[s*_{e*}] ≤ 218 η β`.
    intro e he
    have heP : e ∈ P.Eopt := by rw [hEopt]; exact he
    rw [expect_linear_comb]
    have h1 := hstildestar_exp e heP
    have h2 := hshatstar_exp e heP
    have hηβ : 0 ≤ η * β := mul_nonneg (le_of_lt hη0) (le_of_lt hβ)
    have h1' : expect μ (fun T => stildestar T e) ≤ 218 * η * β := by linarith
    nlinarith
  · -- (iii) Expectation bound on `s`: `E[s_e] ≤ -(1/3) x_e ε_P β`.
    intro e he
    have heP : e ∈ P.E := by rw [hE]; exact he
    have hne : e ≠ P.e₀ := (P.mem_E.mp heP).2.2
    have hx_nn : 0 ≤ P.x e := P.x_nonneg e
    rw [← hx_eq e heP, expect_linear_comb, expect_const hμP.1.1]
    by_cases heg : e ∈ Eg
    · -- Good edge `e ∈ E_g`.
      have hst : sTilde P Eg η β e = P.x e * (4 * β / 3) := by
        unfold sTilde; simp only [hne, heg, ↓reduceIte]
      have hsh : expect μ (fun T => shat T e) ≤ -(epsP * β * P.x e) := hshat_exp e heg
      have hconst : γ * (4 / 3) - (1 - γ) * epsP ≤ -(1 / 3) * epsP := by
        unfold γ epsP; norm_num
      have hfactor :
          γ * (P.x e * (4 * β / 3)) + (1 - γ) * (-(epsP * β * P.x e)) =
            P.x e * β * (γ * (4 / 3) - (1 - γ) * epsP) := by ring
      rw [hst]
      have hstep :
          γ * (P.x e * (4 * β / 3)) + (1 - γ) * expect μ (fun T => shat T e) ≤
            P.x e * β * (γ * (4 / 3) - (1 - γ) * epsP) := by
        rw [← hfactor]
        nlinarith
      have hstep2 :
          P.x e * β * (γ * (4 / 3) - (1 - γ) * epsP) ≤ P.x e * β * (-(1 / 3) * epsP) :=
        mul_le_mul_of_nonneg_left hconst (mul_nonneg hx_nn (le_of_lt hβ))
      linarith
    · -- Bad edge `e ∈ E \ E_g`.
      have hst : sTilde P Eg η β e = -(P.x e * (4 * β / 5) * (1 - 2 * η)) := by
        unfold sTilde; simp only [hne, heg, ↓reduceIte]
      have hsh : expect μ (fun T => shat T e) = 0 := by
        unfold expect
        refine sum_eq_zero fun T _ => ?_
        by_cases h0 : μ T = 0
        · rw [h0, zero_mul]
        · dsimp only
          rw [hshat_zero T h0 e (mem_sdiff.mpr ⟨heP, heg⟩), mul_zero]
      have heps_pos : 0 < epsP := by unfold epsP; norm_num
      have hconst : (1 / 3 : ℝ) ≤ (3 / 8 : ℝ) * (1 - 2 * η) := by linarith
      have hfactor :
          γ * (-(P.x e * (4 * β / 5) * (1 - 2 * η))) =
            -(P.x e * epsP * β * ((3 / 8 : ℝ) * (1 - 2 * η))) := by
        unfold γ; ring
      rw [hst, hsh, mul_zero, add_zero, hfactor]
      have hnonneg : 0 ≤ P.x e * epsP * β :=
        mul_nonneg (mul_nonneg hx_nn (le_of_lt heps_pos)) (le_of_lt hβ)
      have hstep := mul_le_mul_of_nonneg_left hconst hnonneg
      linarith

end ProofOfMainTechnical

end MetricTSP
