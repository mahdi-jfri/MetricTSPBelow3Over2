module

public import MetricTSP.Statement.Main
public import MetricTSP.Basic.Tours

/-!
# Metric instances and edge costs

Converts a TSP instance `c : Fin n → Fin n → ℕ` from `MetricTSP/Statement/Main.lean` into a
symmetric real-valued edge cost function `symCost c : Sym2 (Fin n) → ℝ` on unordered pairs of
cities, assigning `0` to loops `s(v, v)` and `min (c u v) (c v u)` to distinct pairs `s(u, v)`.

Main results:
* `symCost_diag`: `symCost c s(v, v) = 0`.
* `symCost_mk`: for symmetric `c` and `u ≠ v`, `symCost c s(u, v) = (c u v : ℝ)`.
* `isMetricCost_symCost`: if `IsMetric c`, then `IsMetricCost (symCost c)`.
-/

@[expose] public section

namespace MetricTSP

/-- The symmetric real-valued edge cost on `Sym2 (Fin n)` associated with `c : Fin n → Fin n → ℕ`:
`min (c u v) (c v u)` on pairs of distinct cities and `0` on loops, so that the triangle inequality
holds on loops as well. -/
def symCost {n : ℕ} (c : Fin n → Fin n → ℕ) : Sym2 (Fin n) → ℝ :=
  Sym2.lift ⟨fun u v => if u = v then 0 else ((min (c u v) (c v u) : ℕ) : ℝ), fun u v => by
    by_cases h : u = v
    · subst h; simp
    · have h' : v ≠ u := Ne.symm h
      simp [h, h', min_comm]⟩

@[simp]
theorem symCost_diag {n : ℕ} (c : Fin n → Fin n → ℕ) (v : Fin n) :
    symCost c s(v, v) = 0 := by
  simp [symCost]

theorem symCost_of_isDiag {n : ℕ} (c : Fin n → Fin n → ℕ) {e : Sym2 (Fin n)} (he : e.IsDiag) :
    symCost c e = 0 := by
  induction e using Sym2.ind with
  | _ u v =>
    have h : u = v := Sym2.mk_isDiag_iff.mp he
    subst h
    exact symCost_diag c u

theorem symCost_nonneg {n : ℕ} (c : Fin n → Fin n → ℕ) (e : Sym2 (Fin n)) :
    0 ≤ symCost c e := by
  induction e using Sym2.ind with
  | _ u v =>
    simp only [symCost, Sym2.lift_mk]
    split_ifs
    · exact le_rfl
    · exact Nat.cast_nonneg _

/-- On distinct cities `u ≠ v` of a symmetric distance function `c`, `symCost c s(u, v) = c u v`. -/
theorem symCost_mk {n : ℕ} {c : Fin n → Fin n → ℕ}
    (hsym : ∀ u v, c u v = c v u) {u v : Fin n} (huv : u ≠ v) :
    symCost c s(u, v) = (c u v : ℝ) := by
  simp [symCost, huv, hsym u v]

/-- On distinct cities `u ≠ v` of a symmetric distance function `c`,
`symCost c s(u, v) = dist c u.val v.val`. -/
theorem symCost_mk_eq_dist {n : ℕ} {c : Fin n → Fin n → ℕ}
    (hsym : ∀ u v, c u v = c v u) {u v : Fin n} (huv : u ≠ v) :
    symCost c s(u, v) = (dist c u.val v.val : ℝ) := by
  rw [symCost_mk hsym huv, dist]
  simp [u.isLt, v.isLt]

/-- A metric TSP instance `c : Fin n → Fin n → ℕ` yields metric edge costs `symCost c`. -/
theorem isMetricCost_symCost {n : ℕ} {c : Fin n → Fin n → ℕ} (hc : IsMetric c) :
    IsMetricCost (symCost c) := by
  refine ⟨symCost_nonneg c, fun u v w => ?_⟩
  by_cases huw : u = w
  · subst huw
    rw [symCost_diag]
    exact add_nonneg (symCost_nonneg c _) (symCost_nonneg c _)
  · by_cases huv : u = v
    · subst huv
      rw [symCost_diag, zero_add]
    · by_cases hvw : v = w
      · subst hvw
        rw [symCost_diag, add_zero]
      · rw [symCost_mk hc.1 huw, symCost_mk hc.1 huv, symCost_mk hc.1 hvw]
        exact_mod_cast hc.2 u v w

end MetricTSP
