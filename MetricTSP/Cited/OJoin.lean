module

public import MetricTSP.Basic.Polytopes
import MetricTSP.Prelim.Polyhedral
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The `O`-join polytope (Proposition 2.3, [EJ73])

Section 2.2 of the paper states Proposition 2.3 (`prop:tjoin`, Edmonds–Johnson 1973):
for any graph `G = (V, E)`, nonnegative costs `c : E → ℝ≥0`, and a set `O ⊆ V` of even size,
the minimum weight of an `O`-join equals the optimum value of the linear program (3) (`eq:tjoinlp`).

This file provides:
* `Proposition_2_3_Statement`: the cited direction — for any loopless edge set `E`, nonnegative
  costs `c` on `E`, even-sized `O`, and feasible `y` for the `O`-join LP (`IsOJoinFeasible E O y`),
  there exists an `O`-join `J` of `E` with `Σ_{e ∈ J} c_e ≤ Σ_{e ∈ E} c_e y_e`.
* `isOJoinFeasible_indicator`: the elementary converse — the indicator vector of any `O`-join `J`
  of a loopless graph `(V, E)` is feasible for the `O`-join LP, with objective value
  `Σ_{e ∈ J} c_e`.

Together, these two halves give the equality of Proposition 2.3: every `O`-join yields a feasible
LP solution of the same cost (so `LP OPT ≤ min O-join cost`), and every feasible LP solution is
dominated in cost by some `O`-join (so `min O-join cost ≤ LP OPT`).

The proof of `proposition_2_3 : Proposition_2_3_Statement` is in `MetricTSP/Cited/OJoinProof.lean`,
so that files using only the statement do not load `TSPGap`.
-/

public section

namespace MetricTSP

open Finset

/-- **Proposition 2.3** (`prop:tjoin`, [EJ73]), cited direction:
for any loopless graph `(V, E)`, nonnegative costs `c` on `E`, even-sized `O ⊆ V`, and feasible
solution `y` of the `O`-join linear program (`eq:tjoinlp`), there exists an `O`-join `J` of
`(V, E)` with cost `Σ_{e ∈ J} c_e ≤ Σ_{e ∈ E} c_e y_e`.

Combined with `isOJoinFeasible_indicator`, this yields the equality stated in Proposition 2.3:
the minimum weight of an `O`-join equals the optimum value of the `O`-join LP. -/
@[expose]
def Proposition_2_3_Statement : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (E : Finset (Sym2 V)) (c : Sym2 V → ℝ)
    (O : Finset V) (y : Sym2 V → ℝ),
    (∀ e ∈ E, ¬ e.IsDiag) → (∀ e ∈ E, 0 ≤ c e) → Even O.card → IsOJoinFeasible E O y →
    ∃ J, IsOJoin E O J ∧ ∑ e ∈ J, c e ≤ ∑ e ∈ E, c e * y e

/-- Elementary half of **Proposition 2.3** (`prop:tjoin`): the indicator vector of an `O`-join `J`
of a loopless graph `(V, E)` is feasible for the `O`-join LP (`eq:tjoinlp`).

Together with `Proposition_2_3_Statement`, this establishes the equality of Proposition 2.3
between the minimum weight of an `O`-join and the optimum value of the `O`-join LP. -/
theorem isOJoinFeasible_indicator {V : Type*} [Fintype V] [DecidableEq V]
    {E : Finset (Sym2 V)} {O : Finset V} {J : Finset (Sym2 V)}
    (hE : ∀ e ∈ E, ¬ e.IsDiag) (hJ : IsOJoin E O J) :
    IsOJoinFeasible E O (fun e => if e ∈ J then (1 : ℝ) else 0) := by
  refine ⟨?_, fun e _ => by dsimp only; split_ifs <;> norm_num⟩
  intro S hSodd
  have hO_eq : O = oddVertices J := by
    ext v
    simp only [oddVertices, mem_filter, mem_univ, true_and]
    exact (hJ.2 v).symm
  rw [hO_eq] at hSodd
  have hcut_odd : Odd (cut E S ∩ J).card :=
    (odd_card_inter_oddVertices_iff_cut hE hJ.1 S).mp hSodd
  have hpos : 1 ≤ (cut E S ∩ J).card := by
    obtain ⟨k, hk⟩ := hcut_odd
    omega
  have hsum : ∑ e ∈ cut E S, (if e ∈ J then (1 : ℝ) else 0) = ((cut E S ∩ J).card : ℝ) := by
    rw [← sum_filter, filter_mem_eq_inter]
    simp
  rw [hsum]
  exact_mod_cast hpos

/-- The LP cost of the indicator vector of `J ⊆ E` equals `Σ_{e ∈ J} c_e`. -/
theorem sum_mul_indicator_eq {V : Type*} [DecidableEq V]
    {E J : Finset (Sym2 V)} (hJE : J ⊆ E) (c : Sym2 V → ℝ) :
    ∑ e ∈ E, c e * (if e ∈ J then (1 : ℝ) else 0) = ∑ e ∈ J, c e := by
  have h : ∀ e, c e * (if e ∈ J then (1 : ℝ) else 0) = if e ∈ J then c e else 0 := by
    intro e; split_ifs <;> ring
  simp_rw [h, ← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr hJE]

end MetricTSP
