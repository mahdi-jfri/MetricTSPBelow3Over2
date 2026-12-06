module

public import MetricTSP.Algorithm.Edges
public import MetricTSP.Statement.Main
public import PaperLib.Optimization.LinearProgramming.EllipsoidLP
import Mathlib.Data.List.GetD

/-!
# Compact linear program for the Held–Karp relaxation

Algorithm 1 (`introduction.tex`) begins by solving the Held–Karp relaxation, LP (1) of the paper.
Since the relaxation has exponentially many subtour-elimination constraints `x(δ(S)) ≥ 2`, we solve
it via an equivalent polynomial-size extended formulation with multi-sink flows:

* Edge variables `x_{u, v}` for `(u, v) ∈ edgePairs n` (`0 ≤ u < v < n`), at indices
  `0, …, (edgePairs n).length - 1`.
* Directed flow variables `f^{k+1}_{u, v}` for each sink `k + 1 ∈ {1, …, n - 1}` and ordered pair
  `(u, v) ∈ {0, …, n - 1}²`, at index `(edgePairs n).length + (k * n + u) * n + v`.

The integer inequality system `hkSystem n` (which depends only on `n`, not on the costs) encodes:
1. Nonnegativity of all variables (`hkNonneg`).
2. Degree `2` at every city (`hkDegree`).
3. Edge capacities `f^{k+1}_{u, v} ≤ x_{{u, v}}` and `f^{k+1}_{u, u} ≤ 0` (`hkCap`).
4. Net outflow at least `2` from city `0` for each sink `k + 1` (`hkFlowOut`).
5. Flow conservation at every city `w ∉ {0, k + 1}` (`hkFlowCons`).

`heldKarpSolve` validates that the input list has length `n * n + 1` for `n := inst.headD 0`
(returning `[]` on malformed lists or `n < 3`), runs `PaperLib.Optimization.EllipsoidLP.lpMinimize`
on `(hkNumVars n, hkSystem n, hkObjective n inst)`, and keeps the first `(edgePairs n).length`
entries corresponding to `edgePairs n`.
-/

@[expose] public section

namespace MetricTSP

open Cslib.Complexity PaperLib.Optimization.EllipsoidLP

/-- Number of variables of the compact Held–Karp linear program on `n` cities:
`(edgePairs n).length` edge variables followed by `(n - 1) * n * n` directed flow variables. -/
def hkNumVars (n : ℕ) : ℕ :=
  (edgePairs n).length + (n - 1) * n * n

/-- Variable index of the directed flow `f^{k+1}_{u, v}` (for sink `k + 1`, `0 ≤ k < n - 1`,
and cities `u, v < n`). -/
def hkFlowVar (n k u v : ℕ) : ℕ :=
  (edgePairs n).length + (k * n + u) * n + v

/-- Nonnegativity constraints `-z_j ≤ 0` for every variable `j < hkNumVars n`. -/
def hkNonneg (n : ℕ) : List LinearInequality :=
  (List.range (hkNumVars n)).map fun j => ⟨List.replicate j 0 ++ [-1], 0⟩

/-- Degree constraints `∑_{e ∈ δ(v)} x_e ≤ 2` and `-∑_{e ∈ δ(v)} x_e ≤ -2` for every city
`v < n`. -/
def hkDegree (n : ℕ) : List LinearInequality :=
  (List.range n).flatMap fun v =>
    [⟨(edgePairs n).map fun p => if (p.1 == v) || (p.2 == v) then (1 : ℤ) else 0, 2⟩,
     ⟨(edgePairs n).map fun p => if (p.1 == v) || (p.2 == v) then (-1 : ℤ) else 0, -2⟩]

/-- Edge capacity constraints `f^{k+1}_{u, v} - x_{{u, v}} ≤ 0` (and `f^{k+1}_{u, u} ≤ 0` on
loops) for every sink `k + 1` (`k < n - 1`) and every ordered pair `(u, v)` (`u, v < n`). -/
def hkCap (n : ℕ) : List LinearInequality :=
  (List.range (n - 1)).flatMap fun k =>
    (List.range n).flatMap fun u =>
      (List.range n).map fun v =>
        ⟨((edgePairs n).map fun p =>
            if (p.1 == min u v) && (p.2 == max u v) then (-1 : ℤ) else 0) ++
          List.replicate ((k * n + u) * n + v) 0 ++ [1], 0⟩

/-- A linear inequality acting only on the `n * n` flow variables of sink `k + 1`. -/
def hkFlowBlock (n k : ℕ) (coeff : ℕ → ℕ → ℤ) (bound : ℤ) : LinearInequality :=
  ⟨List.replicate ((edgePairs n).length + k * n * n) 0 ++
    (List.range n).flatMap fun u => (List.range n).map fun v => coeff u v, bound⟩

/-- Source outflow constraints `∑_u f^{k+1}_{u, 0} - ∑_v f^{k+1}_{0, v} ≤ -2` (i.e. net outflow
at least `2` from city `0`) for each sink `k + 1` (`k < n - 1`). -/
def hkFlowOut (n : ℕ) : List LinearInequality :=
  (List.range (n - 1)).map fun k =>
    hkFlowBlock n k (fun u v => (if v == 0 then (1 : ℤ) else 0) - (if u == 0 then 1 else 0)) (-2)

/-- Flow conservation constraints `∑_u f^{k+1}_{u, w} = ∑_v f^{k+1}_{w, v}` (as two opposite
inequalities) for each sink `k + 1` (`k < n - 1`) and every city `w ∉ {0, k + 1}`. -/
def hkFlowCons (n : ℕ) : List LinearInequality :=
  (List.range (n - 1)).flatMap fun k =>
    ((List.range n).filter fun w => !(w == 0) && !(w == k + 1)).flatMap fun w =>
      [hkFlowBlock n k (fun u v => (if v == w then (1 : ℤ) else 0) - (if u == w then 1 else 0)) 0,
       hkFlowBlock n k (fun u v => (if u == w then (1 : ℤ) else 0) - (if v == w then 1 else 0)) 0]

/-- The compact Held–Karp constraint system on `n` cities (independent of edge costs). -/
def hkSystem (n : ℕ) : List LinearInequality :=
  hkNonneg n ++ hkDegree n ++ hkCap n ++ hkFlowOut n ++ hkFlowCons n

/-- The linear objective `c` for the Held–Karp LP read from `inst : List ℕ` (in `instanceList`
layout): entry `(u, v)` of `edgePairs n` gets `inst.getD (1 + u * n + v) 0`, and flow variables
have coefficient `0`. -/
def hkObjective (n : ℕ) (inst : List ℕ) : List ℤ :=
  (edgePairs n).map fun p => (inst.getD (1 + p.1 * n + p.2) 0 : ℤ)

/-- Extract the number of cities `n := inst.headD 0` when `inst.length = n * n + 1`, and `0` on
malformed input lists. -/
def hkNumCities (inst : List ℕ) : ℕ :=
  let n := inst.headD 0
  if inst.length == n * n + 1 then n else 0

/-- Solve the Held–Karp relaxation on `inst : List ℕ` via the compact flow LP and PaperLib's
`lpMinimize`, returning the first `(edgePairs n).length` entries (or `[]` when `inst` is malformed
or has fewer than `3` cities). -/
def heldKarpSolve (inst : List ℕ) : List ℚ :=
  let n := hkNumCities inst
  if n < 3 then []
  else
    ((lpMinimize (hkNumVars n) (hkSystem n) (hkObjective n inst)).getD []).take
      (edgePairs n).length

/-! ## Basic properties of indices and `instanceList` -/

theorem hkFlowVar_ge_length_edgePairs (n k u v : ℕ) :
    (edgePairs n).length ≤ hkFlowVar n k u v := by
  unfold hkFlowVar
  omega

theorem hkFlowVar_lt {n k u v : ℕ} (hk : k < n - 1) (hu : u < n) (hv : v < n) :
    hkFlowVar n k u v < hkNumVars n := by
  unfold hkFlowVar hkNumVars
  have h1 : k * n + u + 1 ≤ (n - 1) * n := by
    have hkn : (k + 1) * n ≤ (n - 1) * n := Nat.mul_le_mul_right n (by omega)
    rw [Nat.add_mul, Nat.one_mul] at hkn
    omega
  have h2 : (k * n + u) * n + v < (k * n + u + 1) * n := by
    rw [Nat.add_mul (k * n + u) 1 n, Nat.one_mul]
    omega
  have h3 : (k * n + u + 1) * n ≤ (n - 1) * n * n :=
    Nat.mul_le_mul_right n h1
  omega

theorem hkFlowVar_eq_iff {n k₁ k₂ u₁ u₂ v₁ v₂ : ℕ}
    (hu₁ : u₁ < n) (hu₂ : u₂ < n) (hv₁ : v₁ < n) (hv₂ : v₂ < n) :
    hkFlowVar n k₁ u₁ v₁ = hkFlowVar n k₂ u₂ v₂ ↔ k₁ = k₂ ∧ u₁ = u₂ ∧ v₁ = v₂ := by
  constructor
  · intro h
    unfold hkFlowVar at h
    have h0 : (k₁ * n + u₁) * n + v₁ = (k₂ * n + u₂) * n + v₂ := by omega
    have hn : 0 < n := by omega
    have hdiv_step (a b : ℕ) (hb : b < n) : (a * n + b) / n = a := by
      rw [Nat.mul_comm, Nat.mul_add_div hn, Nat.div_eq_of_lt hb, Nat.add_zero]
    have hmod_step (a b : ℕ) (hb : b < n) : (a * n + b) % n = b := by
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hb]
    have hdiv := congrArg (· / n) h0
    have hmod := congrArg (· % n) h0
    rw [hdiv_step _ _ hv₁, hdiv_step _ _ hv₂] at hdiv
    rw [hmod_step _ _ hv₁, hmod_step _ _ hv₂] at hmod
    have hdiv2 := congrArg (· / n) hdiv
    have hmod2 := congrArg (· % n) hdiv
    rw [hdiv_step _ _ hu₁, hdiv_step _ _ hu₂] at hdiv2
    rw [hmod_step _ _ hu₁, hmod_step _ _ hu₂] at hmod2
    exact ⟨hdiv2, hmod2, hmod⟩
  · rintro ⟨rfl, rfl, rfl⟩
    rfl

theorem hkNumCities_le_length (inst : List ℕ) : hkNumCities inst ≤ inst.length := by
  unfold hkNumCities
  dsimp only
  split_ifs with h
  · rw [beq_iff_eq] at h
    have hle : inst.headD 0 ≤ inst.headD 0 * inst.headD 0 + 1 := by
      cases inst.headD 0 with
      | zero => omega
      | succ k =>
        have : k + 1 ≤ (k + 1) * (k + 1) := Nat.le_mul_self (k + 1)
        omega
    omega
  · exact Nat.zero_le _

theorem length_instanceList {n : ℕ} (c : Fin n → Fin n → ℕ) :
    (instanceList c).length = n * n + 1 := by
  unfold instanceList
  simp only [List.length_cons, List.length_flatMap, List.length_map, List.length_finRange,
    List.map_const', List.sum_replicate, smul_eq_mul]

theorem headD_instanceList {n : ℕ} (c : Fin n → Fin n → ℕ) :
    (instanceList c).headD 0 = n := rfl

theorem hkNumCities_instanceList {n : ℕ} (c : Fin n → Fin n → ℕ) :
    hkNumCities (instanceList c) = n := by
  unfold hkNumCities
  dsimp only
  rw [headD_instanceList, length_instanceList]
  simp

theorem getD_instanceList {n : ℕ} (c : Fin n → Fin n → ℕ) (u v : Fin n) :
    (instanceList c).getD (1 + u.val * n + v.val) 0 = c u v := by
  unfold instanceList
  have h1 : 1 + u.val * n + v.val = (u.val * n + v.val) + 1 := by omega
  rw [h1, List.getD_cons_succ]
  let row : Fin n → List ℕ := fun a => (List.finRange n).map fun b => c a b
  have hrow_len : ∀ a, (row a).length = n := fun a => by simp [row]
  have hlt : u.val * n + v.val < ((List.finRange n).flatMap row).length := by
    simp only [List.length_flatMap, hrow_len, List.map_const', List.length_finRange,
      List.sum_replicate, smul_eq_mul]
    have hmul : (u.val + 1) * n ≤ n * n := Nat.mul_le_mul_right n (by omega)
    rw [Nat.add_mul, Nat.one_mul] at hmul
    omega
  rw [List.getD_eq_getElem _ _ hlt]
  have hflat : ∀ (L : List (Fin n)) (idx : ℕ) (hidx : idx < (L.flatMap row).length),
      (L.flatMap row)[idx]'hidx =
        c (L[idx / n]'(by
            have hlen : (L.flatMap row).length = L.length * n := by
              simp [List.length_flatMap, hrow_len, List.map_const']
            rw [hlen] at hidx
            exact Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])))
          ⟨idx % n, Nat.mod_lt _ (Nat.pos_of_ne_zero (by intro h0; subst h0; exact u.elim0))⟩ := by
    intro L
    induction L with
    | nil => intro idx hidx; simp at hidx
    | cons a Ls ih =>
      intro idx hidx
      simp only [List.flatMap_cons]
      have ha_len : (row a).length = n := hrow_len a
      by_cases h : idx < n
      · rw [List.getElem_append_left (by omega)]
        have hdiv0 : idx / n = 0 := Nat.div_eq_of_lt h
        have hmod : idx % n = idx := Nat.mod_eq_of_lt h
        simp only [row, List.getElem_map, List.getElem_finRange, hdiv0, List.getElem_cons_zero]
        congr 1
        exact Fin.ext hmod.symm
      · rw [List.getElem_append_right (by omega)]
        have hsub : idx - (row a).length = idx - n := by omega
        have hidx' : idx - n < (Ls.flatMap row).length := by
          have : (a :: Ls).flatMap row = row a ++ Ls.flatMap row := List.flatMap_cons
          rw [this, List.length_append, ha_len] at hidx
          omega
        have hrec := ih (idx - n) hidx'
        have hdiv : idx / n = (idx - n) / n + 1 := by
          have hn : 0 < n := by omega
          rw [Nat.div_eq_sub_div hn (by omega)]
        have hmod : idx % n = (idx - n) % n := by
          have hn : 0 < n := by omega
          rw [Nat.mod_eq_sub_mod (by omega)]
        simp only [hsub, hrec, hdiv, List.getElem_cons_succ]
        congr 1
        exact Fin.ext hmod.symm
  rw [hflat (List.finRange n) (u.val * n + v.val) hlt]
  have hn : 0 < n := by omega
  have hdiv : (u.val * n + v.val) / n = u.val := by
    rw [Nat.mul_comm, Nat.mul_add_div hn, Nat.div_eq_of_lt v.isLt, Nat.add_zero]
  have hmod : (u.val * n + v.val) % n = v.val := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt v.isLt]
  simp only [List.getElem_finRange, hdiv]
  congr 1
  exact Fin.ext (by simp [hmod])

theorem length_hkObjective (n : ℕ) (inst : List ℕ) :
    (hkObjective n inst).length = (edgePairs n).length := by
  simp [hkObjective]

theorem getD_hkObjective_lt (n : ℕ) (inst : List ℕ) {j : ℕ} (hj : j < (edgePairs n).length) :
    (hkObjective n inst).getD j 0 =
      (inst.getD (1 + ((edgePairs n)[j]'hj).1 * n + ((edgePairs n)[j]'hj).2) 0 : ℤ) := by
  unfold hkObjective
  rw [List.getD_eq_getElem _ _ (by simp [hj]), List.getElem_map]

theorem getD_hkObjective_ge (n : ℕ) (inst : List ℕ) {j : ℕ} (hj : (edgePairs n).length ≤ j) :
    (hkObjective n inst).getD j 0 = 0 := by
  rw [List.getD_eq_default _ _ (by rw [length_hkObjective]; exact hj)]

theorem getD_hkObjective_nonneg (n : ℕ) (inst : List ℕ) (j : ℕ) :
    0 ≤ (hkObjective n inst).getD j 0 := by
  by_cases hj : j < (edgePairs n).length
  · rw [getD_hkObjective_lt n inst hj]
    exact Int.natCast_nonneg _
  · rw [getD_hkObjective_ge n inst (Nat.le_of_not_lt hj)]

end MetricTSP
