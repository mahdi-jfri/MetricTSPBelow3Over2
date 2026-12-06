module

public import MetricTSP.Algorithm.HeldKarpLP
public import MetricTSP.Tour.Instance
import MetricTSP.Algorithm.HeldKarpSystem
import MetricTSP.Tour.Cycle

/-!
# Correctness of the Held–Karp LP solver

This file proves that for every metric TSP instance `c : Fin n → Fin n → ℕ` with `3 ≤ n`, the
rational edge vector returned by `heldKarpSolve (instanceList c)` is an optimal solution of the
Held–Karp relaxation (`IsHeldKarpOptimal (symCost c) (edgeVec n (heldKarpSolve (instanceList c)))`).

The proof combines:
* **Projection (`isHeldKarpFeasible_of_isCompactFeasible`)**: weak max-flow/min-cut duality
  (`flowNetOut_le_cut`) shows that every compact feasible vector projects to a Held–Karp feasible
  edge vector.
* **Lifting (`exists_isCompactFeasible_of_isHeldKarpFeasible`)**: real max-flow/min-cut
  (`exists_feasibleFlow_of_two_le_cuts`) extends every Held–Karp feasible edge vector to a compact
  feasible vector.
* **Feasibility and lower bound (`exists_isCompactFeasible`, `bddBelow_hkObjective`)**: lifting the
  indicator of a Hamiltonian cycle gives a feasible point, and `c ≥ 0`, `z ≥ 0` bound the objective
  below by `0`.
* **Optimality (`heldKarpSolve_optimal`)**: applying `PaperLib.Optimization.EllipsoidLP.lpMinimize_spec`
  and `hkObjective_sum_eq_lpCost` yields an exact optimal solution of the Held–Karp relaxation.
-/

public section

namespace MetricTSP

open Finset Matrix Cslib.Complexity PaperLib.Optimization.EllipsoidLP

/-- Bridge between directed cut sums `∑ u ∈ S, ∑ v ∈ univ \ S, x s(u, v)` and the undirected
`cut (completeEdges (Fin n)) S`. -/
private theorem sum_directed_cut_eq_sum_cut {n : ℕ} (x : Sym2 (Fin n) → ℝ) (S : Finset (Fin n)) :
    ∑ u ∈ S, ∑ v ∈ univ \ S, x s(u, v) = ∑ e ∈ cut (completeEdges (Fin n)) S, x e := by
  rw [← Finset.sum_product']
  refine Finset.sum_nbij (fun p : Fin n × Fin n => s(p.1, p.2)) ?_ ?_ ?_ ?_
  · intro p hp
    rcases Finset.mem_product.mp hp with ⟨hp1, hp2⟩
    have hv : p.2 ∉ S := (Finset.mem_sdiff.mp hp2).2
    have hne : p.1 ≠ p.2 := fun h => hv (h ▸ hp1)
    rw [mem_cut]
    refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Or.inl ⟨hp1, hv⟩⟩
    exact (Sym2.mk_isDiag_iff).not.mpr hne
  · intro p₁ hp₁ p₂ hp₂ heq
    rcases Finset.mem_product.mp hp₁ with ⟨h11, h12⟩
    rcases Finset.mem_product.mp hp₂ with ⟨h21, h22⟩
    have hv1 : p₁.2 ∉ S := (Finset.mem_sdiff.mp h12).2
    have hv2 : p₂.2 ∉ S := (Finset.mem_sdiff.mp h22).2
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exact Prod.ext ha hb
    · exact absurd (ha ▸ h11) hv2
  · intro e he
    induction e using Sym2.ind with
    | _ a b =>
      rw [Finset.mem_coe, mem_cut] at he
      rcases he.2 with ⟨ha, hb⟩ | ⟨hb, ha⟩
      · exact ⟨(a, b), Finset.mem_coe.mpr (Finset.mem_product.mpr
          ⟨ha, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hb⟩⟩), rfl⟩
      · exact ⟨(b, a), Finset.mem_coe.mpr (Finset.mem_product.mpr
          ⟨hb, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ha⟩⟩), Sym2.eq_swap⟩
  · intro p _
    rfl

/-- **(a) Projection**: every feasible solution of the compact flow LP projects to a Held–Karp
feasible edge vector. -/
private theorem isHeldKarpFeasible_of_isCompactFeasible {n : ℕ} (hn : 0 < n)
    {z : Fin (hkNumVars n) → ℝ} (hz : IsCompactFeasible n z) :
    IsHeldKarpFeasible (edgeOfVec n z) := by
  obtain ⟨hnn, hdeg, hflow⟩ := (isCompactFeasible_iff hn z).mp hz
  refine ⟨hdeg, ?_, ?_, fun e he => edgeOfVec_of_isDiag n z he⟩
  · intro S hSne hSuniv
    have hcase : ∀ T : Finset (Fin n), ⟨0, hn⟩ ∈ T → T ≠ Finset.univ →
        2 ≤ ∑ e ∈ cut (completeEdges (Fin n)) T, edgeOfVec n z e := by
      intro T h0T hTuniv
      obtain ⟨t, ht⟩ : ∃ t : Fin n, t ∉ T := by
        by_contra h
        push Not at h
        exact hTuniv (Finset.eq_univ_iff_forall.mpr h)
      have ht0 : t.val ≠ 0 := fun h0 => ht ((Fin.ext h0 : t = ⟨0, hn⟩) ▸ h0T)
      have hk : t.val - 1 < n - 1 := by omega
      have htk : (⟨t.val - 1 + 1, by omega⟩ : Fin n) = t := Fin.ext (by dsimp; omega)
      obtain ⟨hft, hout⟩ := hflow (t.val - 1) hk
      rw [htk] at hft
      have hweak := flowNetOut_le_cut hft h0T ht
      rw [sum_directed_cut_eq_sum_cut] at hweak
      exact hout.trans hweak
    by_cases h0 : ⟨0, hn⟩ ∈ S
    · exact hcase S h0 hSuniv
    · have h0c : ⟨0, hn⟩ ∈ Sᶜ := Finset.mem_compl.mpr h0
      have hcuniv : Sᶜ ≠ Finset.univ := by
        intro h
        obtain ⟨u, hu⟩ := hSne
        have : u ∈ Sᶜ := h ▸ Finset.mem_univ u
        exact (Finset.mem_compl.mp this) hu
      rw [← cut_compl]
      exact hcase Sᶜ h0c hcuniv
  · intro e
    induction e using Sym2.ind with
    | _ u v =>
      rw [edgeOfVec_mk]
      split_ifs
      · exact le_rfl
      · exact hnn _

/-- **(b) Lifting**: every Held–Karp feasible vector extends to a feasible solution of the compact
flow LP, by the real max-flow min-cut theorem. -/
private theorem exists_isCompactFeasible_of_isHeldKarpFeasible {n : ℕ} (hn : 0 < n)
    {x : Sym2 (Fin n) → ℝ} (hx : IsHeldKarpFeasible x) :
    ∃ z : Fin (hkNumVars n) → ℝ, IsCompactFeasible n z ∧ edgeOfVec n z = x := by
  classical
  obtain ⟨hdeg, hcut, hxnn, hxdiag⟩ := hx
  let W : Fin n → Fin n → ℝ := fun u v => x s(u, v)
  have hW : ∀ u v, 0 ≤ W u v := fun u v => hxnn _
  have hflow_ex : ∀ (k : ℕ) (hk : k < n - 1),
      ∃ f : Fin n × Fin n → ℝ,
        IsFeasibleFlow W ⟨0, hn⟩ ⟨k + 1, by omega⟩ f ∧ 2 ≤ flowNetOut f ⟨0, hn⟩ := by
    intro k hk
    have hne : (⟨0, hn⟩ : Fin n) ≠ ⟨k + 1, by omega⟩ := by
      intro h; have := congrArg Fin.val h; dsimp at this; omega
    exact exists_feasibleFlow_of_two_le_cuts hW hne fun X h0X htX => by
      rw [sum_directed_cut_eq_sum_cut]
      exact hcut X ⟨⟨0, hn⟩, h0X⟩ (fun huniv => htX (huniv ▸ Finset.mem_univ _))
  let fChoice : ∀ k : ℕ, k < n - 1 → Fin n × Fin n → ℝ :=
    fun k hk => Classical.choose (hflow_ex k hk)
  let z : Fin (hkNumVars n) → ℝ := fun j =>
    if hj : j.val < (edgePairs n).length then
      x (edgeOfIdx n ⟨j.val, hj⟩)
    else
      let r := j.val - (edgePairs n).length
      let k := r / (n * n)
      let rem := r % (n * n)
      let u := rem / n
      let v := rem % n
      if hk : k < n - 1 then
        fChoice k hk (⟨u, Nat.div_lt_of_lt_mul (by
            have hlt : rem < n * n := Nat.mod_lt _ (Nat.mul_pos hn hn)
            rwa [Nat.mul_comm])⟩,
          ⟨v, Nat.mod_lt _ hn⟩)
      else 0
  have hedge : edgeOfVec n z = x := by
    funext e
    induction e using Sym2.ind with
    | _ u v =>
      by_cases huv : u = v
      · subst huv
        rw [edgeOfVec_of_isDiag n z (Sym2.mk_isDiag_iff.mpr rfl),
          hxdiag _ (Sym2.mk_isDiag_iff.mpr rfl)]
      · have hmem : s(u, v) ∈ completeEdges (Fin n) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Sym2.mk_isDiag_iff).not.mpr huv⟩
        obtain ⟨j, hj⟩ := exists_edgeOfIdx_eq hmem
        rw [← hj, edgeOfVec_edgeOfIdx]
        simp only [z, j.isLt, ↓reduceDIte]
  have hflow_eq : ∀ (k : ℕ) (hk : k < n - 1), flowOfVec n z k hk = fChoice k hk := by
    intro k hk
    funext ⟨u, v⟩
    unfold flowOfVec
    dsimp only [z]
    have hge : ¬ hkFlowVar n k u.val v.val < (edgePairs n).length :=
      Nat.not_lt.mpr (hkFlowVar_ge_length_edgePairs n k u.val v.val)
    rw [dite_eq_right_of_eq_false (eq_false hge)]
    have hr : hkFlowVar n k u.val v.val - (edgePairs n).length = k * (n * n) + (u.val * n + v.val) := by
      unfold hkFlowVar
      rw [Nat.add_mul, Nat.mul_assoc]
      omega
    have huv_lt : u.val * n + v.val < n * n := by
      have h1 : (u.val + 1) * n ≤ n * n := Nat.mul_le_mul_right n (by omega)
      rw [Nat.add_mul, Nat.one_mul] at h1
      omega
    have hnn_pos : 0 < n * n := Nat.mul_pos hn hn
    have hk_eq : (hkFlowVar n k u.val v.val - (edgePairs n).length) / (n * n) = k := by
      rw [hr, Nat.mul_comm k (n * n), Nat.mul_add_div hnn_pos, Nat.div_eq_of_lt huv_lt, Nat.add_zero]
    have hrem_eq : (hkFlowVar n k u.val v.val - (edgePairs n).length) % (n * n) =
        u.val * n + v.val := by
      rw [hr, Nat.mul_comm k (n * n), Nat.mul_add_mod, Nat.mod_eq_of_lt huv_lt]
    have hu_eq : (u.val * n + v.val) / n = u.val := by
      rw [Nat.mul_comm, Nat.mul_add_div hn, Nat.div_eq_of_lt v.isLt, Nat.add_zero]
    have hv_eq : (u.val * n + v.val) % n = v.val := by
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt v.isLt]
    simp only [hk_eq, hk, ↓reduceDIte, hrem_eq]
    congr 1
    exact Prod.ext (Fin.ext hu_eq) (Fin.ext hv_eq)
  refine ⟨z, (isCompactFeasible_iff hn z).mpr ⟨?_, ?_, ?_⟩, hedge⟩
  · intro j
    dsimp only [z]
    split_ifs with hj hk
    · exact hxnn _
    · exact (Classical.choose_spec (hflow_ex _ hk)).1.1 _ _
    · exact le_rfl
  · rw [hedge]; exact hdeg
  · intro k hk
    rw [hedge, hflow_eq k hk]
    exact Classical.choose_spec (hflow_ex k hk)

/-- **(c1) Feasibility**: for `3 ≤ n`, the compact LP has a feasible real solution (lifting the
indicator vector of a Hamiltonian cycle). -/
private theorem exists_isCompactFeasible {n : ℕ} (hn : 3 ≤ n) :
    ∃ z : Fin (hkNumVars n) → ℝ, IsCompactFeasible n z := by
  have hH : IsHamiltonianCycle (cycleEdges (finCongr (Fintype.card_fin n))) :=
    ⟨by simpa using hn, finCongr (Fintype.card_fin n), rfl⟩
  obtain ⟨z, hz, _⟩ := exists_isCompactFeasible_of_isHeldKarpFeasible (by omega)
    (isHeldKarpFeasible_edgeIndicator hH)
  exact ⟨z, hz⟩

/-- **(c2) Lower bound**: the LP objective is bounded below by `0` on the compact feasible set. -/
private theorem bddBelow_hkObjective (n : ℕ) (inst : List ℕ) :
    BddBelow ((fun z : Fin (hkNumVars n) → ℝ =>
        ∑ j : Fin (hkNumVars n), ((hkObjective n inst).getD j.val 0 : ℝ) * z j) ''
      {z : Fin (hkNumVars n) → ℝ | IsCompactFeasible n z}) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  have hnn := isCompactFeasible_nonneg hz
  exact Finset.sum_nonneg fun j _ =>
    mul_nonneg (by exact_mod_cast getD_hkObjective_nonneg n inst j.val) (hnn j)

/-- Lifting a rational matrix inequality `A *ᵥ x ≤ b` from `ℚ` to `ℝ`. -/
private theorem rat_feasible_to_real {N : ℕ} (C : List LinearInequality) (x : List ℚ)
    (hx : (LPFeasibility.matrix C N).map (Int.cast : ℤ → ℚ) *ᵥ (fun j : Fin N => x.getD j.val 0) ≤
      fun i => (LPFeasibility.rhs C i : ℚ)) :
    (LPFeasibility.matrix C N).map (Int.cast : ℤ → ℝ) *ᵥ (fun j : Fin N => (x.getD j.val 0 : ℝ)) ≤
      fun i => (LPFeasibility.rhs C i : ℝ) := by
  intro i
  have hi := hx i
  have hcast : (((LPFeasibility.matrix C N).map (Int.cast : ℤ → ℚ) *ᵥ
      (fun j : Fin N => x.getD j.val 0)) i : ℝ) ≤ ((LPFeasibility.rhs C i : ℚ) : ℝ) := by
    exact_mod_cast hi
  simpa [Matrix.mulVec, dotProduct] using hcast

/-- **Length of `heldKarpSolve` on valid instances (`3 ≤ n`)**: returns one rational entry per
unordered pair in `edgePairs n`. -/
theorem length_heldKarpSolve {n : ℕ} (hn : 3 ≤ n) (c : Fin n → Fin n → ℕ) :
    (heldKarpSolve (instanceList c)).length = (edgePairs n).length := by
  obtain ⟨xRat, hmin, hlen, -, -⟩ :=
    lpMinimize_spec (hkNumVars n) (hkSystem n) (hkObjective n (instanceList c))
      (exists_isCompactFeasible hn) (bddBelow_hkObjective n (instanceList c))
  unfold heldKarpSolve
  dsimp only
  rw [hkNumCities_instanceList, ite_eq_right_iff.mpr (by omega), hmin]
  simp only [Option.getD_some, List.length_take, hlen]
  exact Nat.min_eq_left (Nat.le_add_right _ _)

/-- **Correctness of the Held–Karp LP solver**: for every metric TSP instance `c` on `n ≥ 3`
cities, `edgeVec n (heldKarpSolve (instanceList c))` is an optimal solution of the Held–Karp
relaxation (`IsHeldKarpOptimal (symCost c)`). -/
theorem heldKarpSolve_optimal {n : ℕ} (hn : 3 ≤ n) (c : Fin n → Fin n → ℕ) (hc : IsMetric c) :
    IsHeldKarpOptimal (symCost c) (edgeVec n (heldKarpSolve (instanceList c))) := by
  obtain ⟨xRat, hmin, hlen, hfeasQ, hopt⟩ :=
    lpMinimize_spec (hkNumVars n) (hkSystem n) (hkObjective n (instanceList c))
      (exists_isCompactFeasible hn) (bddBelow_hkObjective n (instanceList c))
  have hsol : heldKarpSolve (instanceList c) = xRat.take (edgePairs n).length := by
    unfold heldKarpSolve
    dsimp only
    rw [hkNumCities_instanceList, ite_eq_right_iff.mpr (by omega), hmin]
    rfl
  let zRat : Fin (hkNumVars n) → ℝ := fun j => (xRat.getD j.val 0 : ℝ)
  have hfeasR : IsCompactFeasible n zRat :=
    rat_feasible_to_real (hkSystem n) xRat hfeasQ
  have hedge : edgeVec n (heldKarpSolve (instanceList c)) = edgeOfVec n zRat := by
    rw [hsol, ← edgeOfVec_eq_edgeVec_take]
  rw [hedge]
  refine ⟨isHeldKarpFeasible_of_isCompactFeasible (by omega) hfeasR, ?_⟩
  intro y hy
  obtain ⟨z', hz', rfl⟩ := exists_isCompactFeasible_of_isHeldKarpFeasible (by omega) hy
  rw [← hkObjective_sum_eq_lpCost hc.1 zRat, ← hkObjective_sum_eq_lpCost hc.1 z']
  exact hopt z' hz'

end MetricTSP
