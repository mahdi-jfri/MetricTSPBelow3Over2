module

public import MetricTSP.Algorithm.HeldKarpLP
public import MetricTSP.Algorithm.RealFlow
public import MetricTSP.Tour.Instance
import MetricTSP.Tour.Cycle
import Mathlib.Data.List.GetD
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Characterization of the compact Held–Karp LP system

This module extracts the edge weights `edgeOfVec` and directed flows `flowOfVec` from a real vector
`z : Fin (hkNumVars n) → ℝ`, evaluates each constraint block of `hkSystem n`, proves the full
feasibility equivalence `isCompactFeasible_iff`, and shows that the LP objective
`hkObjective n (instanceList c)` equals `lpCost (symCost c) (edgeOfVec n z)` (`hkObjective_sum_eq_lpCost`).
-/

@[expose] public section

namespace MetricTSP

open Finset Matrix Cslib.Complexity

/-- The undirected edge weight vector on `Sym2 (Fin n)` read from the first `(edgePairs n).length`
entries of a compact LP vector `z : Fin (hkNumVars n) → ℝ`, vanishing on loops. -/
noncomputable def edgeOfVec (n : ℕ) (z : Fin (hkNumVars n) → ℝ) : Sym2 (Fin n) → ℝ :=
  Sym2.lift ⟨fun u v =>
    if h : u.val = v.val then 0
    else z ⟨(edgePairs n).idxOf (min u.val v.val, max u.val v.val),
      (idxOf_edgePairs_lt (by omega) (by omega)).trans_le (Nat.le_add_right _ _)⟩,
    fun u v => by
      dsimp only
      by_cases h : u.val = v.val
      · have h' : v.val = u.val := h.symm
        rw [dite_eq_left_of_eq_true (eq_true h), dite_eq_left_of_eq_true (eq_true h')]
      · have h' : v.val ≠ u.val := Ne.symm h
        rw [dite_eq_right_of_eq_false (eq_false h), dite_eq_right_of_eq_false (eq_false h')]
        congr 1
        apply Fin.ext
        dsimp only
        rw [min_comm, max_comm]⟩

theorem edgeOfVec_mk (n : ℕ) (z : Fin (hkNumVars n) → ℝ) (u v : Fin n) :
    edgeOfVec n z s(u, v) =
      if h : u.val = v.val then 0
      else z ⟨(edgePairs n).idxOf (min u.val v.val, max u.val v.val),
        (idxOf_edgePairs_lt (by omega) (by omega)).trans_le (Nat.le_add_right _ _)⟩ :=
  rfl

theorem edgeOfVec_of_isDiag (n : ℕ) (z : Fin (hkNumVars n) → ℝ) {e : Sym2 (Fin n)}
    (he : e.IsDiag) : edgeOfVec n z e = 0 := by
  induction e using Sym2.ind with
  | _ u v =>
    rw [Sym2.mk_isDiag_iff] at he
    subst he
    simp [edgeOfVec_mk]

theorem edgeOfVec_edgeOfIdx (n : ℕ) (z : Fin (hkNumVars n) → ℝ)
    (j : Fin (edgePairs n).length) :
    edgeOfVec n z (edgeOfIdx n j) = z ⟨j.val, j.isLt.trans_le (Nat.le_add_right _ _)⟩ := by
  unfold edgeOfIdx
  rw [edgeOfVec_mk]
  have hp := mem_edgePairs_prod.mp (List.getElem_mem j.isLt)
  have hne : ((edgePairs n)[j.val]'j.isLt).1 ≠ ((edgePairs n)[j.val]'j.isLt).2 :=
    Nat.ne_of_lt hp.1
  rw [dite_eq_right_of_eq_false (eq_false hne)]
  congr 1
  apply Fin.ext
  dsimp only
  rw [min_eq_left hp.1.le, max_eq_right hp.1.le]
  exact (nodup_edgePairs n).idxOf_getElem j.val j.isLt

theorem edgeOfVec_eq_edgeVec_take (n : ℕ) (xs : List ℚ) :
    edgeOfVec n (fun j : Fin (hkNumVars n) => (xs.getD j.val 0 : ℝ)) =
      edgeVec n (xs.take (edgePairs n).length) := by
  rw [edgeVec_take le_rfl]
  funext e
  induction e using Sym2.ind with
  | _ u v =>
    rw [edgeOfVec_mk, edgeVec_mk, edgeEntry]
    split_ifs with h
    · simp
    · rfl

/-- The directed flow `f^{k+1}` extracted from a compact LP vector `z`. -/
def flowOfVec (n : ℕ) (z : Fin (hkNumVars n) → ℝ) (k : ℕ) (hk : k < n - 1) :
    Fin n × Fin n → ℝ :=
  fun p => z ⟨hkFlowVar n k p.1.val p.2.val, hkFlowVar_lt hk p.1.isLt p.2.isLt⟩

/-- Feasibility of a real vector `z` for the compact LP system `hkSystem n`. -/
def IsCompactFeasible (n : ℕ) (z : Fin (hkNumVars n) → ℝ) : Prop :=
  (LPFeasibility.matrix (hkSystem n) (hkNumVars n)).map (Int.cast : ℤ → ℝ) *ᵥ z ≤
    fun i => (LPFeasibility.rhs (hkSystem n) i : ℝ)

/-- Dot product of a single `LinearInequality` with `z : Fin N → ℝ`. -/
private def rowSum {N : ℕ} (z : Fin N → ℝ) (ineq : LinearInequality) : ℝ :=
  ∑ j : Fin N, (ineq.coeffs.getD j.val 0 : ℝ) * z j

private theorem mulVec_le_rhs_iff_forall_mem {N : ℕ} (C : List LinearInequality) (z : Fin N → ℝ) :
    ((LPFeasibility.matrix C N).map (Int.cast : ℤ → ℝ) *ᵥ z ≤
      fun i => (LPFeasibility.rhs C i : ℝ)) ↔
    ∀ ineq ∈ C, rowSum z ineq ≤ (ineq.bound : ℝ) := by
  constructor
  · intro h ineq hineq
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hineq
    exact h ⟨i, hi⟩
  · intro h i
    exact h C[i.val] (List.getElem_mem i.isLt)

/-! ## Evaluating each constraint block of `hkSystem n` -/

private theorem hkNonneg_sat_iff (n : ℕ) (z : Fin (hkNumVars n) → ℝ) :
    (∀ ineq ∈ hkNonneg n, rowSum z ineq ≤ (ineq.bound : ℝ)) ↔
      ∀ j : Fin (hkNumVars n), 0 ≤ z j := by
  have hrow : ∀ (j₀ : Fin (hkNumVars n)),
      rowSum z ⟨List.replicate j₀.val 0 ++ [-1], 0⟩ = -z j₀ := by
    intro j₀
    unfold rowSum
    dsimp only
    rw [Finset.sum_eq_single j₀]
    · have hget : (List.replicate j₀.val (0 : ℤ) ++ [-1]).getD j₀.val 0 = -1 := by
        rw [List.getD_append_right _ _ _ _ (by simp), List.length_replicate, Nat.sub_self]
        rfl
      rw [hget]
      norm_num
    · intro i _ hij
      have hget : (List.replicate j₀.val (0 : ℤ) ++ [-1]).getD i.val 0 = 0 := by
        by_cases hlt : i.val < j₀.val
        · rw [List.getD_append _ _ _ _ (by simp [hlt]),
            List.getD_eq_getElem _ _ (by simp [hlt]), List.getElem_replicate]
        · have hgt : j₀.val + 1 ≤ i.val := by
            have : i.val ≠ j₀.val := fun heq => hij (Fin.ext heq)
            omega
          rw [List.getD_eq_default _ _ (by simp; omega)]
      rw [hget]
      simp
    · intro hmem; exact absurd (Finset.mem_univ j₀) hmem
  simp only [hkNonneg, List.mem_map, List.mem_range, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂]
  constructor
  · intro h j
    have hj := h j.val j.isLt
    rw [hrow j] at hj
    norm_num at hj
    linarith
  · intro h j₀ hj₀
    rw [hrow ⟨j₀, hj₀⟩]
    have := h ⟨j₀, hj₀⟩
    norm_num
    linarith

theorem isCompactFeasible_nonneg {n : ℕ} {z : Fin (hkNumVars n) → ℝ}
    (hz : IsCompactFeasible n z) : ∀ j : Fin (hkNumVars n), 0 ≤ z j := by
  have hsat := (mulVec_le_rhs_iff_forall_mem (hkSystem n) z).mp hz
  exact (hkNonneg_sat_iff n z).mp fun ineq hineq =>
    hsat ineq (by unfold hkSystem; simp [hineq])

private theorem rowSum_edgeMap (n : ℕ) (z : Fin (hkNumVars n) → ℝ) (f : ℕ × ℕ → ℤ) (b : ℤ) :
    rowSum z ⟨(edgePairs n).map f, b⟩ =
      ∑ j : Fin (edgePairs n).length,
        (f ((edgePairs n)[j.val]'j.isLt) : ℝ) * edgeOfVec n z (edgeOfIdx n j) := by
  unfold rowSum hkNumVars
  dsimp only
  rw [Fin.sum_univ_add]
  have hzero : ∑ j : Fin ((n - 1) * n * n),
      (((edgePairs n).map f).getD ((Fin.natAdd (edgePairs n).length j).val) 0 : ℝ) *
        z (Fin.natAdd (edgePairs n).length j) = 0 := by
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [List.getD_eq_default _ _ (by simp)]
    simp
  rw [hzero, add_zero]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Fin.val_castAdd, List.getD_eq_getElem _ _ (by simp [j.isLt]), List.getElem_map,
    edgeOfVec_edgeOfIdx]
  rfl

private theorem rowSum_degree_eq (n : ℕ) (z : Fin (hkNumVars n) → ℝ) (v : Fin n) (s b : ℤ) :
    rowSum z ⟨(edgePairs n).map fun p => if (p.1 == v.val) || (p.2 == v.val) then s else 0, b⟩ =
      (s : ℝ) * ∑ e ∈ cut (completeEdges (Fin n)) {v}, edgeOfVec n z e := by
  rw [rowSum_edgeMap]
  have hcut : cut (completeEdges (Fin n)) {v} =
      (completeEdges (Fin n)).filter fun e => v ∈ e :=
    cut_singleton_eq_filter (fun e he => (Finset.mem_filter.mp he).2) v
  rw [hcut, Finset.sum_filter, sum_completeEdges_eq_sum_fin_edgePairs, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hiff : (((edgePairs n)[j.val]'j.isLt).1 == v.val ||
      ((edgePairs n)[j.val]'j.isLt).2 == v.val) = true ↔ v ∈ edgeOfIdx n j := by
    unfold edgeOfIdx
    simp only [Bool.or_eq_true, beq_iff_eq, Sym2.mem_iff, Fin.ext_iff]
    tauto
  by_cases hv : v ∈ edgeOfIdx n j
  · have hb := hiff.mpr hv
    simp [hv, hb]
  · have hb : (((edgePairs n)[j.val]'j.isLt).1 == v.val ||
        ((edgePairs n)[j.val]'j.isLt).2 == v.val) = false :=
      Bool.eq_false_iff.mpr fun h => hv (hiff.mp h)
    simp [hv, hb]

private theorem hkDegree_sat_iff (n : ℕ) (z : Fin (hkNumVars n) → ℝ) :
    (∀ ineq ∈ hkDegree n, rowSum z ineq ≤ (ineq.bound : ℝ)) ↔
      ∀ v : Fin n, ∑ e ∈ cut (completeEdges (Fin n)) {v}, edgeOfVec n z e = 2 := by
  simp only [hkDegree, List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil,
    or_false, forall_exists_index, and_imp]
  constructor
  · intro h v
    have h1 := h _ v.val v.isLt (Or.inl rfl)
    have h2 := h _ v.val v.isLt (Or.inr rfl)
    rw [rowSum_degree_eq n z v 1 2] at h1
    rw [rowSum_degree_eq n z v (-1) (-2)] at h2
    norm_num at h1 h2
    linarith
  · intro h ineq v hv hineq
    rcases hineq with rfl | rfl
    · rw [rowSum_degree_eq n z ⟨v, hv⟩ 1 2, h ⟨v, hv⟩]
      norm_num
    · rw [rowSum_degree_eq n z ⟨v, hv⟩ (-1) (-2), h ⟨v, hv⟩]
      norm_num

private theorem rowSum_hkCap {n k : ℕ} (hk : k < n - 1) (u v : Fin n)
    (z : Fin (hkNumVars n) → ℝ) :
    rowSum z ⟨((edgePairs n).map fun p =>
        if (p.1 == min u.val v.val) && (p.2 == max u.val v.val) then (-1 : ℤ) else 0) ++
        List.replicate ((k * n + u.val) * n + v.val) 0 ++ [1], 0⟩ =
      flowOfVec n z k hk (u, v) - edgeOfVec n z s(u, v) := by
  let capEdge : List ℤ := (edgePairs n).map fun p : ℕ × ℕ =>
    if (p.1 == min u.val v.val) && (p.2 == max u.val v.val) then (-1 : ℤ) else 0
  let coeffs : List ℤ := capEdge ++ List.replicate ((k * n + u.val) * n + v.val) 0 ++ [1]
  change rowSum z ⟨coeffs, 0⟩ = flowOfVec n z k hk (u, v) - edgeOfVec n z s(u, v)
  unfold rowSum hkNumVars
  dsimp only
  rw [Fin.sum_univ_add]
  have h1 : ∑ j : Fin (edgePairs n).length,
      (coeffs.getD (Fin.castAdd ((n - 1) * n * n) j).val 0 : ℝ) *
        z (Fin.castAdd ((n - 1) * n * n) j) = -edgeOfVec n z s(u, v) := by
    have hterm : ∀ j : Fin (edgePairs n).length,
        (coeffs.getD (Fin.castAdd ((n - 1) * n * n) j).val 0 : ℝ) *
          z (Fin.castAdd ((n - 1) * n * n) j) =
        (if (edgePairs n)[j.val]'j.isLt = (min u.val v.val, max u.val v.val)
          then -z (Fin.castAdd ((n - 1) * n * n) j) else 0) := by
      intro j
      dsimp only [coeffs]
      rw [Fin.val_castAdd, List.append_assoc,
        List.getD_append _ _ _ _ (by simp [capEdge, j.isLt]),
        List.getD_eq_getElem _ _ (by simp [capEdge, j.isLt])]
      dsimp only [capEdge]
      rw [List.getElem_map]
      by_cases hp : (edgePairs n)[j.val]'j.isLt = (min u.val v.val, max u.val v.val)
      · simp [hp]
      · have hb : (((edgePairs n)[j.val]'j.isLt).1 == min u.val v.val &&
            ((edgePairs n)[j.val]'j.isLt).2 == max u.val v.val) = false := by
          rw [Bool.eq_false_iff]
          intro h
          simp only [Bool.and_eq_true, beq_iff_eq] at h
          exact hp (Prod.ext h.1 h.2)
        simp [hp, hb]
    simp_rw [hterm]
    rw [edgeOfVec_mk]
    by_cases huv : u.val = v.val
    · rw [dite_eq_left_of_eq_true (eq_true huv), neg_zero]
      refine Finset.sum_eq_zero fun j _ => ?_
      have hp := mem_edgePairs_prod.mp (List.getElem_mem j.isLt)
      have hne : (edgePairs n)[j.val]'j.isLt ≠ (min u.val v.val, max u.val v.val) := by
        intro heq
        have ha := congrArg Prod.fst heq
        have hb := congrArg Prod.snd heq
        omega
      simp [hne]
    · rw [dite_eq_right_of_eq_false (eq_false huv)]
      have hlt : min u.val v.val < max u.val v.val := by omega
      have hmax : max u.val v.val < n := by omega
      let j₀ : Fin (edgePairs n).length :=
        ⟨(edgePairs n).idxOf (min u.val v.val, max u.val v.val), idxOf_edgePairs_lt hlt hmax⟩
      rw [Finset.sum_eq_single j₀]
      · have hget : (edgePairs n)[j₀.val]'j₀.isLt = (min u.val v.val, max u.val v.val) :=
          List.getElem_idxOf j₀.isLt
        rw [ite_eq_left_iff.mpr (fun h => absurd hget h)]
        rfl
      · intro j _ hj
        have hne : (edgePairs n)[j.val]'j.isLt ≠ (min u.val v.val, max u.val v.val) := by
          intro heq
          apply hj
          apply Fin.ext
          have := (nodup_edgePairs n).idxOf_getElem j.val j.isLt
          rw [heq] at this
          exact this.symm
        simp [hne]
      · intro hmem; exact absurd (Finset.mem_univ j₀) hmem
  have h2 : ∑ j : Fin ((n - 1) * n * n),
      (coeffs.getD (Fin.natAdd (edgePairs n).length j).val 0 : ℝ) *
        z (Fin.natAdd (edgePairs n).length j) = flowOfVec n z k hk (u, v) := by
    have hr_lt : (k * n + u.val) * n + v.val < (n - 1) * n * n := by
      have := hkFlowVar_lt hk u.isLt v.isLt
      unfold hkFlowVar hkNumVars at this
      omega
    let r₀ : Fin ((n - 1) * n * n) := ⟨(k * n + u.val) * n + v.val, hr_lt⟩
    rw [Finset.sum_eq_single r₀]
    · have hget : coeffs.getD (Fin.natAdd (edgePairs n).length r₀).val 0 = 1 := by
        dsimp only [coeffs]
        have hlen_l : (capEdge ++ List.replicate ((k * n + u.val) * n + v.val) 0).length =
            (edgePairs n).length + ((k * n + u.val) * n + v.val) := by
          simp [capEdge]
        rw [List.getD_append_right _ _ _ _ (by rw [hlen_l, Fin.val_natAdd])]
        have hsub : (Fin.natAdd (edgePairs n).length r₀).val -
            (capEdge ++ List.replicate ((k * n + u.val) * n + v.val) 0).length = 0 := by
          rw [hlen_l, Fin.val_natAdd]; dsimp [r₀]; omega
        rw [hsub]
        rfl
      rw [hget]
      norm_num
      unfold flowOfVec hkFlowVar
      congr 1
      apply Fin.ext
      dsimp [r₀]
      omega
    · intro r _ hr
      have hget : coeffs.getD (Fin.natAdd (edgePairs n).length r).val 0 = 0 := by
        dsimp only [coeffs]
        rw [List.append_assoc, List.getD_append_right _ _ _ _ (by simp [capEdge]),
          show capEdge.length = (edgePairs n).length by simp [capEdge],
          Fin.val_natAdd, Nat.add_sub_cancel_left]
        by_cases hlt : r.val < (k * n + u.val) * n + v.val
        · rw [List.getD_append _ _ _ _ (by simp [hlt]),
            List.getD_eq_getElem _ _ (by simp [hlt]), List.getElem_replicate]
        · have hne : r.val ≠ (k * n + u.val) * n + v.val := fun heq => hr (Fin.ext heq)
          rw [List.getD_eq_default _ _ (by simp; omega)]
      rw [hget]
      simp
    · intro hmem; exact absurd (Finset.mem_univ r₀) hmem
  rw [h1, h2]
  ring

private theorem hkCap_sat_iff (n : ℕ) (z : Fin (hkNumVars n) → ℝ) :
    (∀ ineq ∈ hkCap n, rowSum z ineq ≤ (ineq.bound : ℝ)) ↔
      ∀ (k : ℕ) (hk : k < n - 1) (u v : Fin n),
        flowOfVec n z k hk (u, v) ≤ edgeOfVec n z s(u, v) := by
  simp only [hkCap, List.mem_flatMap, List.mem_map, List.mem_range, forall_exists_index, and_imp]
  constructor
  · intro h k hk u v
    have hrow := h _ k hk u.val u.isLt v.val v.isLt rfl
    rw [rowSum_hkCap hk u v z] at hrow
    norm_num at hrow
    linarith
  · intro h ineq k hk u hu v hv hineq
    subst hineq
    rw [rowSum_hkCap hk ⟨u, hu⟩ ⟨v, hv⟩ z]
    have := h k hk ⟨u, hu⟩ ⟨v, hv⟩
    norm_num
    linarith

private theorem getElem_flatMap_range_grid (n : ℕ) (coeff : ℕ → ℕ → ℤ) :
    ∀ (L : List ℕ) (idx : ℕ)
      (hidx : idx < (L.flatMap fun u => (List.range n).map fun v => coeff u v).length),
      (L.flatMap fun u => (List.range n).map fun v => coeff u v)[idx]'hidx =
        coeff (L[idx / n]'(by
          have hlen : (L.flatMap fun u => (List.range n).map fun v => coeff u v).length =
              L.length * n := by
            simp [List.length_flatMap, List.map_const']
          rw [hlen] at hidx
          exact Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])))
          (idx % n) := by
  intro L
  induction L with
  | nil => intro idx hidx; simp at hidx
  | cons a Ls ih =>
    intro idx hidx
    simp only [List.flatMap_cons]
    have hn : 0 < n := by
      by_contra h0
      have : n = 0 := by omega
      subst this
      simp at hidx
    by_cases h : idx < n
    · rw [List.getElem_append_left (by simp [h])]
      have hdiv0 : idx / n = 0 := Nat.div_eq_of_lt h
      have hmod : idx % n = idx := Nat.mod_eq_of_lt h
      simp [hdiv0, hmod]
    · rw [List.getElem_append_right (by simp; omega)]
      have hsub : idx - ((List.range n).map fun v => coeff a v).length = idx - n := by simp
      have hidx' : idx - n < (Ls.flatMap fun u => (List.range n).map fun v => coeff u v).length := by
        have : ((a :: Ls).flatMap fun u => (List.range n).map fun v => coeff u v).length =
            n + (Ls.flatMap fun u => (List.range n).map fun v => coeff u v).length := by
          simp
        omega
      have hrec := ih (idx - n) hidx'
      have hdiv : idx / n = (idx - n) / n + 1 := Nat.div_eq_sub_div hn (by omega)
      have hmod : idx % n = (idx - n) % n := Nat.mod_eq_sub_mod (by omega)
      simp only [hsub, hrec, hdiv, List.getElem_cons_succ, hmod]

private theorem rowSum_hkFlowBlock {n k : ℕ} (hk : k < n - 1)
    (coeff : ℕ → ℕ → ℤ) (bound : ℤ) (z : Fin (hkNumVars n) → ℝ) :
    rowSum z (hkFlowBlock n k coeff bound) =
      ∑ u : Fin n, ∑ v : Fin n, (coeff u.val v.val : ℝ) * flowOfVec n z k hk (u, v) := by
  unfold rowSum hkFlowBlock
  dsimp only
  let idxFn : Fin n × Fin n → Fin (hkNumVars n) :=
    fun p => ⟨hkFlowVar n k p.1.val p.2.val, hkFlowVar_lt hk p.1.isLt p.2.isLt⟩
  have hinj : Function.Injective idxFn := by
    intro p₁ p₂ h
    have hv := congrArg Fin.val h
    dsimp [idxFn] at hv
    have ⟨_, hu, hv'⟩ := (hkFlowVar_eq_iff p₁.1.isLt p₂.1.isLt p₁.2.isLt p₂.2.isLt).mp hv
    exact Prod.ext (Fin.ext hu) (Fin.ext hv')
  let S : Finset (Fin (hkNumVars n)) := Finset.univ.image idxFn
  have hzero : ∀ j ∈ (Finset.univ : Finset (Fin (hkNumVars n))), j ∉ S →
      ((List.replicate ((edgePairs n).length + k * n * n) (0 : ℤ) ++
        (List.range n).flatMap fun u => (List.range n).map fun v => coeff u v).getD j.val 0 : ℝ) *
        z j = 0 := by
    intro j _ hjS
    have hnot : j.val < (edgePairs n).length + k * n * n ∨
        (edgePairs n).length + k * n * n + n * n ≤ j.val := by
      by_contra h
      push Not at h
      have hn : 0 < n := by omega
      let idx := j.val - ((edgePairs n).length + k * n * n)
      have hidx : idx < n * n := by omega
      have hu : idx / n < n := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
      have hv : idx % n < n := Nat.mod_lt _ hn
      apply hjS
      refine Finset.mem_image.mpr ⟨(⟨idx / n, hu⟩, ⟨idx % n, hv⟩), Finset.mem_univ _, ?_⟩
      apply Fin.ext
      dsimp [idxFn, hkFlowVar]
      have hdm : n * (idx / n) + idx % n = idx := Nat.div_add_mod idx n
      have hexp : (k * n + idx / n) * n + idx % n = k * n * n + idx := by
        rw [Nat.add_mul, Nat.mul_comm (idx / n) n]
        omega
      omega
    have hget : (List.replicate ((edgePairs n).length + k * n * n) (0 : ℤ) ++
        (List.range n).flatMap fun u => (List.range n).map fun v => coeff u v).getD j.val 0 = 0 := by
      rcases hnot with hlt | hge
      · rw [List.getD_append _ _ _ _ (by simp [hlt]),
          List.getD_eq_getElem _ _ (by simp [hlt]), List.getElem_replicate]
      · rw [List.getD_eq_default _ _ ?_]
        simp only [List.length_append, List.length_replicate, List.length_flatMap,
          List.length_map, List.length_range, List.map_const', List.sum_replicate, smul_eq_mul]
        exact hge
    rw [hget]
    simp
  rw [← Finset.sum_subset (Finset.subset_univ S) hzero,
    Finset.sum_image (fun _ _ _ _ h => hinj h), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  have hn : 0 < n := by omega
  have hval : (idxFn (u, v)).val = (edgePairs n).length + k * n * n + (u.val * n + v.val) := by
    dsimp [idxFn, hkFlowVar]
    rw [Nat.add_mul]
    omega
  have hsub : (idxFn (u, v)).val - ((edgePairs n).length + k * n * n) = u.val * n + v.val := by
    omega
  have hgrid_len : ((List.range n).flatMap fun u => (List.range n).map fun v => coeff u v).length =
      n * n := by
    simp [List.length_flatMap, List.map_const']
  have hidx_lt : u.val * n + v.val < n * n := by
    have h1 : (u.val + 1) * n ≤ n * n := Nat.mul_le_mul_right n (by omega)
    rw [Nat.add_mul, Nat.one_mul] at h1
    omega
  have hget : (List.replicate ((edgePairs n).length + k * n * n) (0 : ℤ) ++
      (List.range n).flatMap fun u => (List.range n).map fun v => coeff u v).getD
        (idxFn (u, v)).val 0 = coeff u.val v.val := by
    rw [List.getD_append_right _ _ _ _ (by simp [hval]), List.length_replicate, hsub,
      List.getD_eq_getElem _ _ (by rw [hgrid_len]; exact hidx_lt),
      getElem_flatMap_range_grid]
    have hdiv : (u.val * n + v.val) / n = u.val := by
      rw [Nat.mul_comm, Nat.mul_add_div hn, Nat.div_eq_of_lt v.isLt, Nat.add_zero]
    have hmod : (u.val * n + v.val) % n = v.val := by
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt v.isLt]
    simp [hdiv, hmod]
  rw [hget]
  rfl

private theorem sum_flow_diff {n : ℕ} (f : Fin n × Fin n → ℝ) (w : Fin n) :
    ∑ u : Fin n, ∑ v : Fin n,
      ((((if v.val == w.val then (1 : ℤ) else 0) - (if u.val == w.val then 1 else 0) : ℤ) : ℝ)) *
        f (u, v) =
      (∑ u : Fin n, f (u, w)) - (∑ v : Fin n, f (w, v)) := by
  have hstep : ∀ u v : Fin n,
      ((((if v.val == w.val then (1 : ℤ) else 0) - (if u.val == w.val then 1 else 0) : ℤ) : ℝ)) *
        f (u, v) =
      (if v = w then f (u, v) else 0) - (if u = w then f (u, v) else 0) := by
    intro u v
    by_cases hv : v = w <;> by_cases hu : u = w
    · simp [hv, hu]
    · have hu' : (u.val == w.val) = false := beq_false_of_ne (Fin.val_ne_of_ne hu)
      simp [hv, hu, hu']
    · have hv' : (v.val == w.val) = false := beq_false_of_ne (Fin.val_ne_of_ne hv)
      simp [hv, hu, hv']
    · have hu' : (u.val == w.val) = false := beq_false_of_ne (Fin.val_ne_of_ne hu)
      have hv' : (v.val == w.val) = false := beq_false_of_ne (Fin.val_ne_of_ne hv)
      simp [hv, hu, hu', hv']
  simp_rw [hstep, Finset.sum_sub_distrib]
  congr 1
  · refine Finset.sum_congr rfl fun u _ => by simp
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => by simp

private theorem hkFlowOut_sat_iff {n : ℕ} (hn : 0 < n) (z : Fin (hkNumVars n) → ℝ) :
    (∀ ineq ∈ hkFlowOut n, rowSum z ineq ≤ (ineq.bound : ℝ)) ↔
      ∀ (k : ℕ) (hk : k < n - 1),
        2 ≤ flowNetOut (flowOfVec n z k hk) ⟨0, hn⟩ := by
  simp only [hkFlowOut, List.mem_map, List.mem_range, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂]
  constructor
  · intro h k hk
    have hrow := h k hk
    rw [rowSum_hkFlowBlock hk _ _ z, sum_flow_diff (flowOfVec n z k hk) ⟨0, hn⟩] at hrow
    dsimp only [hkFlowBlock] at hrow
    unfold flowNetOut
    norm_num at hrow
    linarith
  · intro h k hk
    rw [rowSum_hkFlowBlock hk _ _ z, sum_flow_diff (flowOfVec n z k hk) ⟨0, hn⟩]
    dsimp only [hkFlowBlock]
    have := h k hk
    unfold flowNetOut at this
    norm_num
    linarith

private theorem hkFlowCons_sat_iff {n : ℕ} (hn : 0 < n) (z : Fin (hkNumVars n) → ℝ) :
    (∀ ineq ∈ hkFlowCons n, rowSum z ineq ≤ (ineq.bound : ℝ)) ↔
      ∀ (k : ℕ) (hk : k < n - 1) (w : Fin n),
        w ≠ ⟨0, hn⟩ → w ≠ ⟨k + 1, by omega⟩ →
          ∑ u : Fin n, flowOfVec n z k hk (u, w) = ∑ v : Fin n, flowOfVec n z k hk (w, v) := by
  simp only [hkFlowCons, List.mem_flatMap, List.mem_filter, List.mem_range, List.mem_cons,
    List.not_mem_nil, or_false, Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne,
    forall_exists_index, and_imp]
  constructor
  · intro h k hk w hw0 hwk
    have h1 := h _ k hk w.val w.isLt (Fin.val_ne_of_ne hw0) (Fin.val_ne_of_ne hwk) (Or.inl rfl)
    have h2 := h _ k hk w.val w.isLt (Fin.val_ne_of_ne hw0) (Fin.val_ne_of_ne hwk) (Or.inr rfl)
    rw [rowSum_hkFlowBlock hk _ _ z, sum_flow_diff (flowOfVec n z k hk) w] at h1
    rw [rowSum_hkFlowBlock hk _ _ z] at h2
    dsimp only [hkFlowBlock] at h1 h2
    have hneg : ∑ u : Fin n, ∑ v : Fin n,
        ((((if u.val == w.val then (1 : ℤ) else 0) - (if v.val == w.val then 1 else 0) : ℤ) : ℝ)) *
          flowOfVec n z k hk (u, v) =
        -((∑ u : Fin n, flowOfVec n z k hk (u, w)) -
          (∑ v : Fin n, flowOfVec n z k hk (w, v))) := by
      rw [← sum_flow_diff (flowOfVec n z k hk) w, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun v _ => ?_
      push_cast
      ring
    rw [hneg] at h2
    norm_num at h1 h2
    linarith
  · intro h ineq k hk w hw hw0 hwk hineq
    have hw_eq := h k hk ⟨w, hw⟩ (fun heq => hw0 (congrArg Fin.val heq))
      (fun heq => hwk (congrArg Fin.val heq))
    rcases hineq with rfl | rfl
    · rw [rowSum_hkFlowBlock hk _ _ z, sum_flow_diff (flowOfVec n z k hk) ⟨w, hw⟩, hw_eq]
      dsimp only [hkFlowBlock]
      norm_num
    · rw [rowSum_hkFlowBlock hk _ _ z]
      dsimp only [hkFlowBlock]
      have hneg : ∑ u : Fin n, ∑ v : Fin n,
          ((((if u.val == w then (1 : ℤ) else 0) - (if v.val == w then 1 else 0) : ℤ) : ℝ)) *
            flowOfVec n z k hk (u, v) =
          -((∑ u : Fin n, flowOfVec n z k hk (u, ⟨w, hw⟩)) -
            (∑ v : Fin n, flowOfVec n z k hk (⟨w, hw⟩, v))) := by
        rw [← sum_flow_diff (flowOfVec n z k hk) ⟨w, hw⟩, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun v _ => ?_
        push_cast
        ring
      rw [hneg, hw_eq]
      norm_num

/-- Complete characterization of compact LP feasibility in terms of `edgeOfVec` and
`IsFeasibleFlow`. -/
theorem isCompactFeasible_iff {n : ℕ} (hn : 0 < n) (z : Fin (hkNumVars n) → ℝ) :
    IsCompactFeasible n z ↔
      (∀ j : Fin (hkNumVars n), 0 ≤ z j) ∧
      (∀ v : Fin n, ∑ e ∈ cut (completeEdges (Fin n)) {v}, edgeOfVec n z e = 2) ∧
      ∀ (k : ℕ) (hk : k < n - 1),
        IsFeasibleFlow (fun u v => edgeOfVec n z s(u, v)) ⟨0, hn⟩ ⟨k + 1, by omega⟩
          (flowOfVec n z k hk) ∧
        2 ≤ flowNetOut (flowOfVec n z k hk) ⟨0, hn⟩ := by
  unfold IsCompactFeasible
  rw [mulVec_le_rhs_iff_forall_mem]
  have hmem : (∀ ineq ∈ hkSystem n, rowSum z ineq ≤ (ineq.bound : ℝ)) ↔
      (∀ ineq ∈ hkNonneg n, rowSum z ineq ≤ (ineq.bound : ℝ)) ∧
      (∀ ineq ∈ hkDegree n, rowSum z ineq ≤ (ineq.bound : ℝ)) ∧
      (∀ ineq ∈ hkCap n, rowSum z ineq ≤ (ineq.bound : ℝ)) ∧
      (∀ ineq ∈ hkFlowOut n, rowSum z ineq ≤ (ineq.bound : ℝ)) ∧
      (∀ ineq ∈ hkFlowCons n, rowSum z ineq ≤ (ineq.bound : ℝ)) := by
    unfold hkSystem
    simp only [List.mem_append]
    constructor
    · intro h
      exact ⟨fun x hx => h x (Or.inl (Or.inl (Or.inl (Or.inl hx)))),
        fun x hx => h x (Or.inl (Or.inl (Or.inl (Or.inr hx)))),
        fun x hx => h x (Or.inl (Or.inl (Or.inr hx))),
        fun x hx => h x (Or.inl (Or.inr hx)),
        fun x hx => h x (Or.inr hx)⟩
    · rintro ⟨h1, h2, h3, h4, h5⟩ x ((((hx | hx) | hx) | hx) | hx)
      · exact h1 x hx
      · exact h2 x hx
      · exact h3 x hx
      · exact h4 x hx
      · exact h5 x hx
  rw [hmem, hkNonneg_sat_iff, hkDegree_sat_iff, hkCap_sat_iff, hkFlowOut_sat_iff hn,
    hkFlowCons_sat_iff hn]
  constructor
  · rintro ⟨hnn, hdeg, hcap, hout, hcons⟩
    exact ⟨hnn, hdeg, fun k hk => ⟨⟨fun u v => hnn _, hcap k hk, hcons k hk⟩, hout k hk⟩⟩
  · rintro ⟨hnn, hdeg, hflow⟩
    exact ⟨hnn, hdeg, fun k hk u v => (hflow k hk).1.2.1 u v,
      fun k hk => (hflow k hk).2, fun k hk => (hflow k hk).1.2.2⟩

/-- **(d) Objective correspondence**: for symmetric distances `c`, the linear objective of the
compact LP at `z` equals `lpCost (symCost c) (edgeOfVec n z)`. -/
theorem hkObjective_sum_eq_lpCost {n : ℕ} {c : Fin n → Fin n → ℕ}
    (hsym : ∀ u v, c u v = c v u) (z : Fin (hkNumVars n) → ℝ) :
    ∑ j : Fin (hkNumVars n), ((hkObjective n (instanceList c)).getD j.val 0 : ℝ) * z j =
      lpCost (symCost c) (edgeOfVec n z) := by
  unfold hkNumVars lpCost
  rw [Fin.sum_univ_add]
  have hzero : ∑ j : Fin ((n - 1) * n * n),
      ((hkObjective n (instanceList c)).getD (Fin.natAdd (edgePairs n).length j).val 0 : ℝ) *
        z (Fin.natAdd (edgePairs n).length j) = 0 := by
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [getD_hkObjective_ge n (instanceList c) (by simp)]
    simp
  rw [hzero, add_zero, sum_completeEdges_eq_sum_fin_edgePairs]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Fin.val_castAdd, getD_hkObjective_lt n (instanceList c) j.isLt, edgeOfVec_edgeOfIdx]
  have hp := mem_edgePairs_prod.mp (List.getElem_mem j.isLt)
  let u : Fin n := ⟨((edgePairs n)[j.val]'j.isLt).1, by omega⟩
  let v : Fin n := ⟨((edgePairs n)[j.val]'j.isLt).2, hp.2⟩
  have huv : u ≠ v := fun h => by have := congrArg Fin.val h; dsimp [u, v] at this; omega
  have hget : (instanceList c).getD (1 + ((edgePairs n)[j.val]'j.isLt).1 * n +
      ((edgePairs n)[j.val]'j.isLt).2) 0 = c u v :=
    getD_instanceList c u v
  rw [hget, Int.cast_natCast]
  have hcost : symCost c (edgeOfIdx n j) = (c u v : ℝ) := by
    unfold edgeOfIdx
    exact symCost_mk hsym huv
  rw [hcost, mul_comm]
  rfl

end MetricTSP
