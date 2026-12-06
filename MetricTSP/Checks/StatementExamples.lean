module

public import MetricTSP.Statement.Main
import Mathlib.Data.List.Permutation

/-!
# Examples of the definitions of the statement

Small instances, computed by `decide`, that show the definitions of `MetricTSP/Statement/Main.lean`
mean what the statement says they mean: which distances are metric, which lists are tours, the
cost of a tour (with the edge from the last city back to the first), the optimum, and how
instances and outputs are written for the machine. `decide` does not unfold a definition to find
its `Decidable` instance, so the examples unfold `IsMetric` and `IsTour` first.
-/

namespace MetricTSP.Checks

open Computability

/-- Three cities at distance `1` from each other. -/
def triangle : Fin 3 → Fin 3 → ℕ := fun u v => if u = v then 0 else 1

/-- Four cities on a line at the points `0, 1, 2, 3`. -/
def line : Fin 4 → Fin 4 → ℕ := fun u v => max u.val v.val - min u.val v.val

/-- Three cities where the direct distance `5` from city `0` to city `2` is longer than the path
of length `2` through city `1`. -/
def notMetric : Fin 3 → Fin 3 → ℕ := fun u v =>
  if u = v then 0 else if u.val + v.val = 2 then 5 else 1

example : IsMetric triangle := by unfold IsMetric; decide
example : IsMetric line := by unfold IsMetric; decide
example : ¬IsMetric notMetric := by unfold IsMetric; decide

/-- Asymmetric distances are not metric. -/
example : ¬IsMetric (fun u v : Fin 2 => if u.val < v.val then 1 else 0) := by
  unfold IsMetric; decide

/-! A tour lists every city exactly once, in any order and from any start. -/

example : IsTour 3 [2, 0, 1] := by unfold IsTour; decide
example : ¬IsTour 3 [0, 1] := by unfold IsTour; decide
example : ¬IsTour 3 [0, 1, 1] := by unfold IsTour; decide
example : ¬IsTour 3 [0, 1, 3] := by unfold IsTour; decide
example : IsTour 0 [] := by unfold IsTour; decide

/-! The cost of a tour includes the edge from the last city back to the first. -/

example : tourCost triangle [0, 1, 2] = 3 := by decide
example : tourCost line [0, 1, 2, 3] = 6 := by decide
example : tourCost line [0, 2, 1, 3] = 8 := by decide
example : tourCost line [3, 1, 0, 2] = 6 := by decide

/-- Every tour of four cities on a line costs at least `6`, twice the length of the line. -/
theorem line_tourCost_ge (t : List ℕ) (ht : IsTour 4 t) : 6 ≤ tourCost line t := by
  have key : ∀ t ∈ (List.range 4).permutations', 6 ≤ tourCost line t := by decide
  exact key t (List.mem_permutations'.mpr ht)

/-- The optimum on four cities on a line is `6`. -/
example : optCost line = 6 := by
  obtain ⟨t, ht, hc⟩ : optCost line ∈ {x | ∃ t, IsTour 4 t ∧ tourCost line t = x} :=
    Nat.sInf_mem ⟨6, [0, 1, 2, 3], by unfold IsTour; decide, by decide⟩
  refine le_antisymm ?_ ?_
  · exact Nat.sInf_le ⟨[0, 1, 2, 3], by unfold IsTour; decide, by decide⟩
  · rw [← hc]
    exact line_tourCost_ge t ht

/-- The optimum on the triangle is `3`. -/
example : optCost triangle = 3 := by
  have key : ∀ t ∈ (List.range 3).permutations', tourCost triangle t = 3 := by decide
  obtain ⟨t, ht, hc⟩ : optCost triangle ∈ {x | ∃ t, IsTour 3 t ∧ tourCost triangle t = x} :=
    Nat.sInf_mem ⟨3, [0, 1, 2], by unfold IsTour; decide, by decide⟩
  rw [← hc]
  exact key t (List.mem_permutations'.mpr ht)

/-! How the machine reads instances and writes tours. -/

/-- The triangle is written as `n = 3`, then its distances row by row. -/
example : instanceList triangle = [3, 0, 1, 1, 1, 0, 1, 1, 1, 0] := by decide

/-- `2` is written by its binary digits, lowest first (`0`, then `1`), then the end mark; `0` has
no digits. -/
example : natsEncoding.encode [2, 0] = [some false, some true, none, none] := by decide

example : natsEncoding.decode [some false, some true, none, none] = some [2, 0] := by decide

/-- The input of the machine: the written instance, then the random bits. -/
example : inputEncoding.encode ([1], [true, false]) =
    [.inl (some true), .inl none, .inr true, .inr false] := by decide

/-- Different lists are written differently, and so are different inputs. -/
example : Function.Injective natsEncoding.encode := natsEncoding.encode_injective
example : Function.Injective inputEncoding.encode := inputEncoding.encode_injective

end MetricTSP.Checks
