module

public import MetricTSP.Overview.TourBound
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Satisfiability example for `expected_tour_cost_le_final`

Shows that all hypotheses of `expected_tour_cost_le_final` other than the four theorem statements
(`Theorem_3_1_Statement`, `Proposition_2_3_Statement`, `MatchingLeOJoin_Statement`,
`MatchingLeHalfCycle_Statement`) hold simultaneously on a concrete instance on `Fin 3`:

* `u₀ = 0`, `v₀ = 1`, `e₀ = s(0, 1)`;
* `x0 e = 1` on the three off-diagonal edges and `0` on loops, so
  `E = supportEdges x0 \ {e₀} = {s(0, 2), s(1, 2)}`;
* `E* = cycleEdges (Equiv.refl (Fin 3))` is the triangle on `Fin 3`;
* `E` has a unique spanning tree (`E` itself), so the point mass `μ = ν` on `E` is the unique
  spanning tree distribution on `(Fin 3, E)` and therefore maximizes entropy;
* `c` assigns distance `0` to `s(0, 1)` (and loops) and `1` to `s(0, 2)` and `s(1, 2)`, a
  metric with `c(e₀) = 0` and `lpCost c x0 = OPT = 2`.
-/

public section

namespace MetricTSP

namespace Overview

open Finset

private def fin3X0 : Sym2 (Fin 3) → ℝ :=
  fun e => if e.IsDiag then 0 else 1

private def fin3C : Sym2 (Fin 3) → ℝ :=
  fun e => if e.IsDiag ∨ e = s((0 : Fin 3), 1) then 0 else 1

private def fin3E : Finset (Sym2 (Fin 3)) :=
  {s((0 : Fin 3), 2), s((1 : Fin 3), 2)}

private def fin3Estar : Finset (Sym2 (Fin 3)) :=
  cycleEdges (Equiv.refl (Fin 3))

private def fin3Mu : Finset (Sym2 (Fin 3)) → ℝ :=
  fun T => if T = fin3E then 1 else 0

private theorem fin3_completeEdges :
    completeEdges (Fin 3) = {s((0 : Fin 3), 1), s((0 : Fin 3), 2), s((1 : Fin 3), 2)} := by
  decide

private theorem fin3_supportEdges_sdiff :
    supportEdges fin3X0 \ {s((0 : Fin 3), 1)} = fin3E := by
  ext e
  simp only [supportEdges, mem_sdiff, mem_filter, mem_singleton, fin3X0, fin3E,
    mem_insert, fin3_completeEdges]
  induction e using Sym2.ind with
  | _ a b =>
    fin_cases a <;> fin_cases b <;> simp

private theorem fin3_isHeldKarpFeasible : IsHeldKarpFeasible fin3X0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro v
    fin_cases v
    · change ∑ e ∈ cut (completeEdges (Fin 3)) {0}, fin3X0 e = 2
      have hcut : cut (completeEdges (Fin 3)) {0} = {s((0 : Fin 3), 1), s((0 : Fin 3), 2)} := by
        decide
      rw [hcut, sum_pair (by decide)]
      simp only [fin3X0]
      norm_num
    · change ∑ e ∈ cut (completeEdges (Fin 3)) {1}, fin3X0 e = 2
      have hcut : cut (completeEdges (Fin 3)) {1} = {s((0 : Fin 3), 1), s((1 : Fin 3), 2)} := by
        decide
      rw [hcut, sum_pair (by decide)]
      simp only [fin3X0]
      norm_num
    · change ∑ e ∈ cut (completeEdges (Fin 3)) {2}, fin3X0 e = 2
      have hcut : cut (completeEdges (Fin 3)) {2} = {s((0 : Fin 3), 2), s((1 : Fin 3), 2)} := by
        decide
      rw [hcut, sum_pair (by decide)]
      simp only [fin3X0]
      norm_num
  · intro S hS hSuniv
    have hcard : 2 ≤ (cut (completeEdges (Fin 3)) S).card := by
      have hcard_S : S.card = 1 ∨ S.card = 2 := by
        have hpos : 0 < S.card := card_pos.mpr hS
        have hlt : S.card < 3 := by
          have hle : S.card ≤ (univ : Finset (Fin 3)).card := card_le_card (subset_univ S)
          have hne : S.card ≠ (univ : Finset (Fin 3)).card := fun heq =>
            hSuniv (eq_of_subset_of_card_le (subset_univ S) (le_of_eq heq.symm))
          have hu : (univ : Finset (Fin 3)).card = 3 := by decide
          omega
        omega
      rcases hcard_S with h1 | h2
      · obtain ⟨v, rfl⟩ := card_eq_one.mp h1
        fin_cases v <;> decide
      · have hcompl_card : Sᶜ.card = 1 := by
          have := card_compl S
          have hu : Fintype.card (Fin 3) = 3 := by decide
          omega
        obtain ⟨v, hv⟩ := card_eq_one.mp hcompl_card
        rw [← cut_compl, hv]
        fin_cases v <;> decide
    have hsum : ∑ e ∈ cut (completeEdges (Fin 3)) S, fin3X0 e =
        ((cut (completeEdges (Fin 3)) S).card : ℝ) := by
      calc ∑ e ∈ cut (completeEdges (Fin 3)) S, fin3X0 e
          = ∑ _e ∈ cut (completeEdges (Fin 3)) S, (1 : ℝ) := by
            refine sum_congr rfl fun e he => ?_
            have hnd : ¬ e.IsDiag := by
              have := cut_subset (completeEdges (Fin 3)) S he
              simpa [completeEdges] using this
            simp [fin3X0, hnd]
        _ = ((cut (completeEdges (Fin 3)) S).card : ℝ) := by simp
    rw [hsum]
    exact_mod_cast hcard
  · intro e
    dsimp only [fin3X0]
    split_ifs <;> norm_num
  · intro e he
    simp [fin3X0, he]

private theorem fin3_isHamiltonianCycle : IsHamiltonianCycle fin3Estar :=
  ⟨by decide, Equiv.refl (Fin 3), rfl⟩

private theorem fin3_e0_mem_Estar : s((0 : Fin 3), 1) ∈ fin3Estar := by
  decide

private theorem fin3_isSpanningTree_iff (T : Finset (Sym2 (Fin 3))) :
    IsSpanningTree fin3E T ↔ T = fin3E := by
  constructor
  · rintro ⟨hTE, htree⟩
    have hconn := htree.connected
    have h02 : s((0 : Fin 3), 2) ∈ T := by
      obtain ⟨p⟩ := hconn 0 2
      cases p with
      | @cons _ w _ hadj _ =>
        have hmemT : s((0 : Fin 3), w) ∈ T := hadj.1
        have hmemE : s((0 : Fin 3), w) ∈ fin3E := hTE hmemT
        simp only [fin3E, mem_insert, mem_singleton] at hmemE
        rcases hmemE with h | h
        · exact h ▸ hmemT
        · exfalso
          fin_cases w <;> simp at h
    have h12 : s((1 : Fin 3), 2) ∈ T := by
      obtain ⟨p⟩ := hconn 1 2
      cases p with
      | @cons _ w _ hadj _ =>
        have hmemT : s((1 : Fin 3), w) ∈ T := hadj.1
        have hmemE : s((1 : Fin 3), w) ∈ fin3E := hTE hmemT
        simp only [fin3E, mem_insert, mem_singleton] at hmemE
        rcases hmemE with h | h
        · exfalso
          fin_cases w <;> simp at h
        · exact h ▸ hmemT
    refine Subset.antisymm hTE ?_
    intro e he
    simp only [fin3E, mem_insert, mem_singleton] at he
    rcases he with rfl | rfl
    · exact h02
    · exact h12
  · rintro rfl
    refine ⟨Subset.refl _, ?_⟩
    set G := SimpleGraph.fromEdgeSet (fin3E : Set (Sym2 (Fin 3)))
    rw [SimpleGraph.isTree_iff_connected_and_card]
    have hadj02 : G.Adj 0 2 := ⟨by simp [fin3E], by decide⟩
    have hadj12 : G.Adj 1 2 := ⟨by simp [fin3E], by decide⟩
    have hconn : G.Connected :=
      { preconnected := fun u v => by
          have hu2 : G.Reachable u 2 := by
            fin_cases u
            · exact hadj02.reachable
            · exact hadj12.reachable
            · exact SimpleGraph.Reachable.refl 2
          have hv2 : G.Reachable v 2 := by
            fin_cases v
            · exact hadj02.reachable
            · exact hadj12.reachable
            · exact SimpleGraph.Reachable.refl 2
          exact hu2.trans hv2.symm
        nonempty := ⟨0⟩ }
    refine ⟨hconn, ?_⟩
    have hedge : G.edgeSet = (fin3E : Set (Sym2 (Fin 3))) := by
      ext e
      simp only [G, SimpleGraph.edgeSet_fromEdgeSet, Set.mem_sdiff, Finset.mem_coe]
      constructor
      · exact fun h => h.1
      · intro he
        refine ⟨he, ?_⟩
        simp only [fin3E, mem_insert, mem_singleton] at he
        rcases he with rfl | rfl <;> decide
    rw [hedge, Nat.card_coe_set_eq, Set.ncard_coe_finset]
    have hcardE : fin3E.card = 2 := by decide
    have hcardV : Nat.card (Fin 3) = 3 := by simp
    omega

private theorem fin3_isSpanningTreeDist : IsSpanningTreeDist fin3E fin3Mu := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro T
    dsimp only [fin3Mu]
    split_ifs <;> norm_num
  · simp [fin3Mu]
  · intro T hT
    have hEq : T = fin3E := by
      by_contra hne
      exact hT (by simp [fin3Mu, hne])
    exact (fin3_isSpanningTree_iff T).mpr hEq

private theorem fin3_isMaxEntropyDist : IsMaxEntropyDist fin3E fin3X0 fin3Mu := by
  refine ⟨fin3_isSpanningTreeDist, ?_, ?_⟩
  · intro e he
    unfold marginal prob fin3Mu
    rw [sum_eq_single fin3E]
    · simp only [he, ↓reduceIte]
      simp only [fin3E, mem_insert, mem_singleton] at he
      rcases he with rfl | rfl <;> simp [fin3X0]
    · intro T _ hne
      simp [hne]
    · intro h; exact absurd (mem_univ fin3E) h
  · intro ν hν _
    have hν_eq : ν = fin3Mu := by
      funext T
      by_cases hT : T = fin3E
      · subst hT
        have hsum := hν.1.2
        rw [sum_eq_single fin3E] at hsum
        · simp [fin3Mu, hsum]
        · intro T' _ hne
          by_contra hnz
          exact hne ((fin3_isSpanningTree_iff T').mp (hν.2 T' hnz))
        · intro h; exact absurd (mem_univ fin3E) h
      · simp only [fin3Mu, hT, ↓reduceIte]
        by_contra hnz
        exact hT ((fin3_isSpanningTree_iff T).mp (hν.2 T hnz))
    rw [hν_eq]

private theorem fin3_isMetricCost : IsMetricCost fin3C := by
  refine ⟨?_, ?_⟩
  · intro e
    dsimp only [fin3C]
    split_ifs <;> norm_num
  · intro u v w
    fin_cases u <;> fin_cases v <;> fin_cases w <;> simp [fin3C]

private theorem fin3_lpCost : lpCost fin3C fin3X0 = 2 := by
  unfold lpCost
  rw [fin3_completeEdges]
  have h1 : s((0 : Fin 3), 1) ∉ ({s((0 : Fin 3), 2), s((1 : Fin 3), 2)} : Finset (Sym2 (Fin 3))) := by
    decide
  have h2 : s((0 : Fin 3), 2) ≠ s((1 : Fin 3), 2) := by decide
  rw [sum_insert h1, sum_pair h2]
  simp only [fin3C, fin3X0]
  norm_num

private theorem fin3_optCost : ∑ e ∈ fin3Estar, fin3C e = 2 := by
  have hEstar : fin3Estar = {s((0 : Fin 3), 1), s((0 : Fin 3), 2), s((1 : Fin 3), 2)} := by decide
  rw [hEstar]
  have h1 : s((0 : Fin 3), 1) ∉ ({s((0 : Fin 3), 2), s((1 : Fin 3), 2)} : Finset (Sym2 (Fin 3))) := by
    decide
  have h2 : s((0 : Fin 3), 2) ≠ s((1 : Fin 3), 2) := by decide
  rw [sum_insert h1, sum_pair h2]
  simp only [fin3C]
  norm_num

/-- **Non-vacuity of `expected_tour_cost_le_final`**: all hypotheses of
`expected_tour_cost_le_final` other than the four theorem statements (`h31`, `h23`, `hMJ`, `hMH`)
can hold simultaneously, witnessed by the triangle on `Fin 3` with `e₀ = s(0, 1)` and
`E = {s(0, 2), s(1, 2)}`. -/
theorem exists_expected_tour_cost_le_final_instance :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V)
      (x0 c : Sym2 V → ℝ) (u₀ v₀ : V) (Estar : Finset (Sym2 V))
      (μ ν : Finset (Sym2 V) → ℝ) (q δ : ℝ),
      IsHeldKarpFeasible x0 ∧ u₀ ≠ v₀ ∧ x0 s(u₀, v₀) = 1 ∧
      IsHamiltonianCycle Estar ∧ s(u₀, v₀) ∈ Estar ∧
      IsMaxEntropyDist (supportEdges x0 \ {s(u₀, v₀)}) x0 μ ∧
      IsSpanningTreeDist (supportEdges x0 \ {s(u₀, v₀)}) ν ∧
      IsMetricCost c ∧ c s(u₀, v₀) = 0 ∧
      lpCost c x0 ≤ ∑ e ∈ Estar, c e ∧
      ∑ T, |ν T - μ T| ≤ q ∧
      expect ν (fun T => ∑ e ∈ T, c e) ≤ lpCost c x0 + δ * ∑ e ∈ Estar, c e ∧
      q ≤ 1 / 10 ^ 36 ∧ δ ≤ 5 / 10 ^ 37 := by
  refine ⟨Fin 3, inferInstance, inferInstance, fin3X0, fin3C, 0, 1, fin3Estar, fin3Mu, fin3Mu,
    0, 0, fin3_isHeldKarpFeasible, by decide, by simp [fin3X0], fin3_isHamiltonianCycle,
    fin3_e0_mem_Estar, ?_, ?_, fin3_isMetricCost, by simp [fin3C], ?_, ?_, ?_,
    by norm_num, by norm_num⟩
  · rw [fin3_supportEdges_sdiff]; exact fin3_isMaxEntropyDist
  · rw [fin3_supportEdges_sdiff]; exact fin3_isSpanningTreeDist
  · rw [fin3_lpCost, fin3_optCost]
  · simp
  · rw [fin3_lpCost, fin3_optCost]
    unfold expect fin3Mu
    rw [sum_eq_single fin3E]
    · simp only [↓reduceIte, one_mul, zero_mul, add_zero]
      rw [fin3E, sum_pair (by decide : s((0 : Fin 3), 2) ≠ s((1 : Fin 3), 2))]
      simp only [fin3C]
      norm_num
    · intro T _ hne; simp [hne]
    · intro h; exact absurd (mem_univ fin3E) h

/-- Direct application of `expected_tour_cost_le_final` to the `Fin 3` witness, confirming
that its non-statement hypotheses match the theorem's signature. -/
private theorem expected_tour_cost_le_final_fin3_example
    (h31 : Theorem_3_1_Statement)
    (h23 : Proposition_2_3_Statement)
    (hMJ : MatchingLeOJoin_Statement)
    (hMH : MatchingLeHalfCycle_Statement) :
    expect fin3Mu (fun T => (∑ e ∈ T, fin3C e) + minMatchingCost fin3C (oddVertices T)) ≤
      (3 / 2 - 2 / 10 ^ 36) * ∑ e ∈ fin3Estar, fin3C e := by
  have htree : expect fin3Mu (fun T => ∑ e ∈ T, fin3C e) ≤
      lpCost fin3C fin3X0 + 0 * ∑ e ∈ fin3Estar, fin3C e := by
    rw [fin3_lpCost, fin3_optCost]
    unfold expect fin3Mu
    rw [sum_eq_single fin3E]
    · simp only [↓reduceIte, one_mul, zero_mul, add_zero]
      rw [fin3E, sum_pair (by decide : s((0 : Fin 3), 2) ≠ s((1 : Fin 3), 2))]
      simp only [fin3C]
      norm_num
    · intro T _ hne; simp [hne]
    · intro h; exact absurd (mem_univ fin3E) h
  exact expected_tour_cost_le_final h31 h23 hMJ hMH
    fin3_isHeldKarpFeasible (by decide) (by simp [fin3X0])
    fin3_isHamiltonianCycle fin3_e0_mem_Estar
    (by rw [fin3_supportEdges_sdiff]; exact fin3_isMaxEntropyDist)
    (by rw [fin3_supportEdges_sdiff]; exact fin3_isSpanningTreeDist)
    fin3_isMetricCost (by simp [fin3C])
    (by rw [fin3_lpCost, fin3_optCost])
    (by simp : ∑ T, |fin3Mu T - fin3Mu T| ≤ 0)
    htree (by norm_num) (by norm_num)

end Overview

end MetricTSP
