module

public import MetricTSP.Tour.Cycle
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The vertex split: costs and Held–Karp vector (Section 1.1)

Formalizes the vertex split of Section 1.1 (`introduction.tex:40-43`): given `0 < n` (for
Held–Karp feasibility, `2 ≤ n`), a metric instance `c` on `Fin n`, and a Held–Karp feasible
vector `x : Sym2 (Fin n) → ℝ`, split city `0` into `u₀ = 0` (`splitU0 n`) and the new city
`v₀ = n` (`splitV0 n`) in `Fin (n + 1)` connected by `e₀ = s(u₀, v₀)` (`splitEdge n`):

* `splitProj hn v`: sends `v₀ = n` to `0` and fixes `0, …, n - 1`.
* `splitDist hn c`: metric distance matrix on `Fin (n + 1)` with `c'(u, v) = 0` whenever
  `splitProj hn u = splitProj hn v` (in particular `c'(u₀, v₀) = 0`) and
  `c'(u, v) = c (splitProj hn u) (splitProj hn v)` otherwise.
* `splitSymCost hn c`: metric edge cost on `Sym2 (Fin (n + 1))` agreeing with `symCost (splitDist hn c)`.
* `splitVec hn x`: Held–Karp feasible vector on `Sym2 (Fin (n + 1))` with `x'_{e₀} = 1`,
  `x'_{(u₀, w)} = x'_{(v₀, w)} = x_{(0, w)} / 2` for `w ≠ 0`, and `x'_{(a, b)} = x_{(a, b)}` for
  `a, b ≠ 0`, preserving the LP objective (`lpCost_splitVec`).
-/

@[expose] public section

namespace MetricTSP

open Finset

/-! ## Vertices, projection, and split costs -/

/-- The original city `u₀ = 0` in `Fin (n + 1)`. -/
def splitU0 (n : ℕ) : Fin (n + 1) := ⟨0, Nat.zero_lt_succ n⟩

/-- The newly created city `v₀ = n` in `Fin (n + 1)`. -/
def splitV0 (n : ℕ) : Fin (n + 1) := Fin.last n

/-- The distinguished edge `e₀ = {u₀, v₀}` in `Sym2 (Fin (n + 1))`. -/
def splitEdge (n : ℕ) : Sym2 (Fin (n + 1)) := s(splitU0 n, splitV0 n)

theorem splitU0_ne_splitV0 {n : ℕ} (hn : 0 < n) : splitU0 n ≠ splitV0 n := by
  intro h
  have hv := congrArg Fin.val h
  simp [splitU0, splitV0] at hv
  omega

theorem splitEdge_not_isDiag {n : ℕ} (hn : 0 < n) : ¬ (splitEdge n).IsDiag := by
  rw [splitEdge, Sym2.mk_isDiag_iff]
  exact splitU0_ne_splitV0 hn

theorem castSucc_ne_splitU0 {n : ℕ} (hn : 0 < n) {w : Fin n} (hw : w ≠ ⟨0, hn⟩) :
    w.castSucc ≠ splitU0 n := by
  intro h
  exact hw (Fin.ext (by have := congrArg Fin.val h; simpa [splitU0] using this))

theorem castSucc_ne_splitV0 {n : ℕ} (w : Fin n) : w.castSucc ≠ splitV0 n := by
  intro h
  have := congrArg Fin.val h
  simp [splitV0] at this
  omega

/-- Project `Fin (n + 1)` onto `Fin n` by sending `v₀ = n` to `0` and fixing `0, …, n - 1`. -/
def splitProj {n : ℕ} (hn : 0 < n) (v : Fin (n + 1)) : Fin n :=
  if h : v.val < n then ⟨v.val, h⟩ else ⟨0, hn⟩

@[simp]
theorem splitProj_u0 {n : ℕ} (hn : 0 < n) : splitProj hn (splitU0 n) = ⟨0, hn⟩ := by
  simp [splitProj, splitU0, hn]

@[simp]
theorem splitProj_v0 {n : ℕ} (hn : 0 < n) : splitProj hn (splitV0 n) = ⟨0, hn⟩ := by
  simp [splitProj, splitV0]

@[simp]
theorem splitProj_castSucc {n : ℕ} (hn : 0 < n) (v : Fin n) :
    splitProj hn v.castSucc = v := by
  simp [splitProj, v.isLt]

theorem splitProj_eq_iff {n : ℕ} (hn : 0 < n) (u v : Fin (n + 1)) :
    splitProj hn u = splitProj hn v ↔ u = v ∨ s(u, v) = splitEdge n := by
  unfold splitProj splitEdge splitU0 splitV0
  by_cases hu : u.val < n <;> by_cases hv : v.val < n
  · simp only [hu, hv, ↓reduceDIte, Fin.ext_iff, Sym2.eq_iff, Fin.val_last]
    constructor
    · intro h; left; exact h
    · rintro (h | ⟨_, h2⟩ | ⟨h1, _⟩)
      · exact h
      · omega
      · omega
  · have hvn : v.val = n := by have := v.isLt; omega
    simp only [hu, hv, ↓reduceDIte, Fin.ext_iff, Sym2.eq_iff, Fin.val_last]
    constructor
    · intro h; right; left; exact ⟨h, hvn⟩
    · rintro (h | ⟨h1, _⟩ | ⟨h1, _⟩)
      · omega
      · exact h1
      · omega
  · have hun : u.val = n := by have := u.isLt; omega
    simp only [hu, hv, ↓reduceDIte, Fin.ext_iff, Sym2.eq_iff, Fin.val_last]
    constructor
    · intro h; right; right; exact ⟨hun, h.symm⟩
    · rintro (h | ⟨h1, _⟩ | ⟨_, h2⟩)
      · omega
      · omega
      · exact h2.symm
  · have hun : u.val = n := by have := u.isLt; omega
    have hvn : v.val = n := by have := v.isLt; omega
    simp only [hu, hv, ↓reduceDIte, Fin.ext_iff]
    exact ⟨fun _ => Or.inl (by omega), fun _ => trivial⟩

/-- Distance matrix on `Fin (n + 1)` obtained by splitting city `0` into `u₀ = 0` and `v₀ = n`:
`0` whenever the two vertices project to the same city (in particular on loops and on `(u₀, v₀)`),
and `c (splitProj hn u) (splitProj hn v)` otherwise. -/
def splitDist {n : ℕ} (hn : 0 < n) (c : Fin n → Fin n → ℕ) (u v : Fin (n + 1)) : ℕ :=
  if splitProj hn u = splitProj hn v then 0 else c (splitProj hn u) (splitProj hn v)

@[simp]
theorem splitDist_u0_v0 {n : ℕ} (hn : 0 < n) (c : Fin n → Fin n → ℕ) :
    splitDist hn c (splitU0 n) (splitV0 n) = 0 := by
  simp [splitDist]

@[simp]
theorem splitDist_v0_u0 {n : ℕ} (hn : 0 < n) (c : Fin n → Fin n → ℕ) :
    splitDist hn c (splitV0 n) (splitU0 n) = 0 := by
  simp [splitDist]

theorem splitDist_castSucc {n : ℕ} (hn : 0 < n) (c : Fin n → Fin n → ℕ) {a b : Fin n}
    (hab : a ≠ b) :
    splitDist hn c a.castSucc b.castSucc = c a b := by
  simp [splitDist, hab]

theorem splitDist_v0_castSucc {n : ℕ} (hn : 0 < n) (c : Fin n → Fin n → ℕ) {w : Fin n}
    (hw : w ≠ ⟨0, hn⟩) :
    splitDist hn c (splitV0 n) w.castSucc = c ⟨0, hn⟩ w := by
  simp [splitDist, hw.symm]

/-- Splitting a metric instance `c` on `Fin n` produces a metric instance on `Fin (n + 1)`. -/
theorem isMetric_splitDist {n : ℕ} (hn : 0 < n) {c : Fin n → Fin n → ℕ} (hc : IsMetric c) :
    IsMetric (splitDist hn c) := by
  refine ⟨fun u v => ?_, fun u v w => ?_⟩
  · unfold splitDist
    by_cases h : splitProj hn u = splitProj hn v
    · simp [h]
    · have h' : splitProj hn v ≠ splitProj hn u := Ne.symm h
      simp [h, h', hc.1]
  · unfold splitDist
    by_cases huw : splitProj hn u = splitProj hn w
    · simp [huw]
    · by_cases huv : splitProj hn u = splitProj hn v
      · have hvw : splitProj hn v ≠ splitProj hn w := by rw [← huv]; exact huw
        simp [huv, hvw]
      · by_cases hvw : splitProj hn v = splitProj hn w
        · simp [huw, hvw]
        · simp [huw, huv, hvw, hc.2]

/-- Edge costs on `Sym2 (Fin (n + 1))` obtained by splitting city `0` into `u₀ = 0` and `v₀ = n`:
`0` on loops and on `e₀ = s(u₀, v₀)`, and `c (e.map (splitProj hn))` otherwise. -/
def splitSymCost {n : ℕ} (hn : 0 < n) (c : Sym2 (Fin n) → ℝ) (e : Sym2 (Fin (n + 1))) : ℝ :=
  if e.IsDiag ∨ e = splitEdge n then 0 else c (e.map (splitProj hn))

@[simp]
theorem splitSymCost_splitEdge {n : ℕ} (hn : 0 < n) (c : Sym2 (Fin n) → ℝ) :
    splitSymCost hn c (splitEdge n) = 0 := by
  simp [splitSymCost]

theorem splitSymCost_mk {n : ℕ} (hn : 0 < n) (c : Sym2 (Fin n) → ℝ) (u v : Fin (n + 1)) :
    splitSymCost hn c s(u, v) =
      if splitProj hn u = splitProj hn v then 0 else c s(splitProj hn u, splitProj hn v) := by
  unfold splitSymCost
  have hiff : s(u, v).IsDiag ∨ s(u, v) = splitEdge n ↔ splitProj hn u = splitProj hn v := by
    rw [Sym2.mk_isDiag_iff, splitProj_eq_iff]
  by_cases h : splitProj hn u = splitProj hn v
  · have h' : s(u, v).IsDiag ∨ s(u, v) = splitEdge n := hiff.mpr h
    simp only [h', h, ↓reduceIte]
  · have h' : ¬ (s(u, v).IsDiag ∨ s(u, v) = splitEdge n) := fun hc => h (hiff.mp hc)
    simp only [h', h, ↓reduceIte]
    rfl

/-- `symCost (splitDist hn c)` agrees with `splitSymCost hn (symCost c)` on every edge. -/
theorem symCost_splitDist {n : ℕ} (hn : 0 < n) (c : Fin n → Fin n → ℕ) :
    symCost (splitDist hn c) = splitSymCost hn (symCost c) := by
  funext e
  induction e using Sym2.ind with
  | _ u v =>
    rw [splitSymCost_mk]
    by_cases hp : splitProj hn u = splitProj hn v
    · simp only [hp, ↓reduceIte, symCost, Sym2.lift_mk, splitDist]
      split_ifs <;> simp
    · have huv : u ≠ v := fun h => hp (by rw [h])
      have hp' : splitProj hn v ≠ splitProj hn u := Ne.symm hp
      simp [symCost, splitDist, huv, hp, hp']

/-- Splitting metric edge costs `c : Sym2 (Fin n) → ℝ` yields metric edge costs on
`Sym2 (Fin (n + 1))`. -/
theorem isMetricCost_splitSymCost {n : ℕ} (hn : 0 < n) {c : Sym2 (Fin n) → ℝ}
    (hc : IsMetricCost c) :
    IsMetricCost (splitSymCost hn c) := by
  refine ⟨fun e => ?_, fun u v w => ?_⟩
  · unfold splitSymCost
    split_ifs
    · exact le_rfl
    · exact hc.1 _
  · rw [splitSymCost_mk, splitSymCost_mk, splitSymCost_mk]
    by_cases huw : splitProj hn u = splitProj hn w
    · simp only [huw, ↓reduceIte]
      have h1 := hc.1 s(splitProj hn w, splitProj hn v)
      have h2 := hc.1 s(splitProj hn v, splitProj hn w)
      split_ifs <;> linarith
    · by_cases huv : splitProj hn u = splitProj hn v
      · have hvw : splitProj hn v ≠ splitProj hn w := by rw [← huv]; exact huw
        simp [huv, hvw]
      · by_cases hvw : splitProj hn v = splitProj hn w
        · simp [huw, hvw]
        · simp only [huw, huv, hvw, ↓reduceIte]
          exact hc.2 (splitProj hn u) (splitProj hn v) (splitProj hn w)

/-! ## Split Held–Karp vector `splitVec` -/

/-- The split LP vector `x'` on `Sym2 (Fin (n + 1))` (Section 1.1):
`x'_{e} = 0` on loops, `x'_{e₀} = 1`, `x'_{(u₀, w)} = x'_{(v₀, w)} = x_{(0, w)} / 2` for `w ≠ 0`,
and `x'_{(a, b)} = x_{(a, b)}` for `a, b ≠ 0`. -/
noncomputable def splitVec {n : ℕ} (hn : 0 < n) (x : Sym2 (Fin n) → ℝ)
    (e : Sym2 (Fin (n + 1))) : ℝ :=
  if e.IsDiag then 0
  else if e = splitEdge n then 1
  else if splitU0 n ∈ e ∨ splitV0 n ∈ e then x (e.map (splitProj hn)) / 2
  else x (e.map (splitProj hn))

@[simp]
theorem splitVec_splitEdge {n : ℕ} (hn : 0 < n) (x : Sym2 (Fin n) → ℝ) :
    splitVec hn x (splitEdge n) = 1 := by
  simp [splitVec, splitEdge_not_isDiag hn]

theorem splitVec_of_isDiag {n : ℕ} (hn : 0 < n) (x : Sym2 (Fin n) → ℝ)
    {e : Sym2 (Fin (n + 1))} (he : e.IsDiag) :
    splitVec hn x e = 0 := by
  simp [splitVec, he]

theorem splitVec_nonneg {n : ℕ} (hn : 0 < n) {x : Sym2 (Fin n) → ℝ}
    (hx : ∀ e, 0 ≤ x e) (e : Sym2 (Fin (n + 1))) :
    0 ≤ splitVec hn x e := by
  unfold splitVec
  split_ifs
  · exact le_rfl
  · norm_num
  · linarith [hx (e.map (splitProj hn))]
  · exact hx (e.map (splitProj hn))

theorem splitVec_u0_castSucc {n : ℕ} (hn : 0 < n) (x : Sym2 (Fin n) → ℝ) {w : Fin n}
    (hw : w ≠ ⟨0, hn⟩) :
    splitVec hn x s(splitU0 n, w.castSucc) = x s(⟨0, hn⟩, w) / 2 := by
  have h1 : splitU0 n ≠ w.castSucc := (castSucc_ne_splitU0 hn hw).symm
  have h2 : s(splitU0 n, w.castSucc) ≠ splitEdge n := by
    intro h
    rcases Sym2.eq_iff.mp h with ⟨_, hb⟩ | ⟨ha, _⟩
    · exact castSucc_ne_splitV0 w hb
    · exact splitU0_ne_splitV0 hn ha
  simp [splitVec, Sym2.mk_isDiag_iff, h1, h2]

theorem splitVec_v0_castSucc {n : ℕ} (hn : 0 < n) (x : Sym2 (Fin n) → ℝ) {w : Fin n}
    (hw : w ≠ ⟨0, hn⟩) :
    splitVec hn x s(splitV0 n, w.castSucc) = x s(⟨0, hn⟩, w) / 2 := by
  have h1 : splitV0 n ≠ w.castSucc := (castSucc_ne_splitV0 w).symm
  have h2 : s(splitV0 n, w.castSucc) ≠ splitEdge n := by
    intro h
    rcases Sym2.eq_iff.mp h with ⟨ha, _⟩ | ⟨_, hb⟩
    · exact (splitU0_ne_splitV0 hn).symm ha
    · exact castSucc_ne_splitU0 hn hw hb
  simp [splitVec, Sym2.mk_isDiag_iff, h1, h2]

theorem splitVec_castSucc_castSucc {n : ℕ} (hn : 0 < n) (x : Sym2 (Fin n) → ℝ) {a b : Fin n}
    (hab : a ≠ b) (ha : a ≠ ⟨0, hn⟩) (hb : b ≠ ⟨0, hn⟩) :
    splitVec hn x s(a.castSucc, b.castSucc) = x s(a, b) := by
  have h1 : a.castSucc ≠ b.castSucc := fun h => hab (Fin.castSucc_injective n h)
  have hau : splitU0 n ≠ a.castSucc := (castSucc_ne_splitU0 hn ha).symm
  have hbu : splitU0 n ≠ b.castSucc := (castSucc_ne_splitU0 hn hb).symm
  have hav : splitV0 n ≠ a.castSucc := (castSucc_ne_splitV0 a).symm
  have hbv : splitV0 n ≠ b.castSucc := (castSucc_ne_splitV0 b).symm
  have h2 : s(a.castSucc, b.castSucc) ≠ splitEdge n := by
    intro h
    rcases Sym2.eq_iff.mp h with ⟨h', _⟩ | ⟨h', _⟩
    · exact hau h'.symm
    · exact hav h'.symm
  simp [splitVec, Sym2.mk_isDiag_iff, h1, h2, hau, hbu, hav, hbv]

private theorem fin_succ_cases {n : ℕ} (hn : 0 < n) (v : Fin (n + 1)) :
    v = splitU0 n ∨ v = splitV0 n ∨ ∃ w : Fin n, w ≠ ⟨0, hn⟩ ∧ v = w.castSucc := by
  by_cases h0 : v.val = 0
  · left; exact Fin.ext h0
  · by_cases hlt : v.val < n
    · right; right
      refine ⟨⟨v.val, hlt⟩, fun h => h0 (congrArg Fin.val h), Fin.ext rfl⟩
    · right; left
      exact Fin.ext (by simp [splitV0]; omega)

private theorem pair_fixed_castSucc_inj {n : ℕ} (p : Fin (n + 1)) :
    Function.Injective (fun w : Fin n => s(p, w.castSucc)) := by
  intro w₁ w₂ h
  rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨h1, h2⟩
  · exact Fin.castSucc_injective n h2
  · exact Fin.castSucc_injective n (h2.trans h1)

/-- Sum of `x s(⟨0, hn⟩, w)` over `w ≠ ⟨0, hn⟩` equals the cut sum `∑ e ∈ cut {0}, x e`. -/
private theorem sum_ne_zero_eq_cut_zero {n : ℕ} (hn : 0 < n) (x : Sym2 (Fin n) → ℝ) :
    ∑ w ∈ (univ : Finset (Fin n)).erase ⟨0, hn⟩, x s(⟨0, hn⟩, w) =
      ∑ e ∈ cut (completeEdges (Fin n)) {⟨0, hn⟩}, x e := by
  refine Finset.sum_bij (fun w _ => s(⟨0, hn⟩, w)) ?_ ?_ ?_ ?_
  · intro w hw
    have hne : w ≠ ⟨0, hn⟩ := ne_of_mem_erase hw
    rw [mem_cut]
    exact ⟨mem_completeEdges.mpr (by rw [Sym2.mk_isDiag_iff]; exact hne.symm),
      Or.inl ⟨mem_singleton_self _, by simp [hne]⟩⟩
  · intro w₁ _ w₂ _ h
    rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨h1, h2⟩
    · exact h2
    · exact h2.trans h1
  · intro e he
    induction e using Sym2.ind with
    | _ a b =>
      rcases mem_cut.mp he with ⟨_, ⟨ha, hb⟩ | ⟨hb, ha⟩⟩
      · have ha0 : a = ⟨0, hn⟩ := mem_singleton.mp ha
        have hb0 : b ≠ ⟨0, hn⟩ := by simpa using hb
        subst ha0
        exact ⟨b, mem_erase.mpr ⟨hb0, mem_univ _⟩, rfl⟩
      · have hb0 : b = ⟨0, hn⟩ := mem_singleton.mp hb
        have ha0 : a ≠ ⟨0, hn⟩ := by simpa using ha
        subst hb0
        exact ⟨a, mem_erase.mpr ⟨ha0, mem_univ _⟩, Sym2.eq_swap⟩
  · intro _ _; rfl

/-- The LP objective is preserved by the vertex split:
`lpCost (splitSymCost hn c) (splitVec hn x) = lpCost c x`. -/
theorem lpCost_splitVec {n : ℕ} (hn : 0 < n) (c x : Sym2 (Fin n) → ℝ) :
    lpCost (splitSymCost hn c) (splitVec hn x) = lpCost c x := by
  unfold lpCost
  set U : Finset (Fin n) := univ.erase ⟨0, hn⟩
  set E₀ : Finset (Sym2 (Fin (n + 1))) := {splitEdge n}
  set E_u : Finset (Sym2 (Fin (n + 1))) := U.image fun w => s(splitU0 n, w.castSucc)
  set E_v : Finset (Sym2 (Fin (n + 1))) := U.image fun w => s(splitV0 n, w.castSucc)
  set E_r_base : Finset (Sym2 (Fin n)) := (completeEdges (Fin n)).filter fun e => ⟨0, hn⟩ ∉ e
  set E_r : Finset (Sym2 (Fin (n + 1))) := E_r_base.image fun e => e.map Fin.castSucc
  have hpart : completeEdges (Fin (n + 1)) = E₀ ∪ (E_u ∪ (E_v ∪ E_r)) := by
    ext e
    induction e using Sym2.ind with
    | _ a b =>
      simp only [mem_completeEdges, Sym2.mk_isDiag_iff, mem_union, mem_singleton, E₀, E_u, E_v, E_r,
        E_r_base, U, mem_image, mem_erase, mem_univ, and_true, mem_filter]
      constructor
      · intro hab
        rcases fin_succ_cases hn a with rfl | rfl | ⟨wa, hwa, rfl⟩ <;>
        rcases fin_succ_cases hn b with rfl | rfl | ⟨wb, hwb, rfl⟩
        · exact absurd rfl hab
        · left; rfl
        · right; left; exact ⟨wb, hwb, rfl⟩
        · left; exact Sym2.eq_swap
        · exact absurd rfl hab
        · right; right; left; exact ⟨wb, hwb, rfl⟩
        · right; left; exact ⟨wa, hwa, Sym2.eq_swap⟩
        · right; right; left; exact ⟨wa, hwa, Sym2.eq_swap⟩
        · right; right; right
          refine ⟨s(wa, wb), ⟨?_, ?_⟩, rfl⟩
          · intro h; rw [Sym2.mk_isDiag_iff] at h; exact hab (by rw [h])
          · rw [Sym2.mem_iff]; push Not; exact ⟨hwa.symm, hwb.symm⟩
      · rintro (h | ⟨w, hw, h⟩ | ⟨w, hw, h⟩ | ⟨e', ⟨he', _⟩, h⟩)
        · rw [← Sym2.mk_isDiag_iff, h]; exact splitEdge_not_isDiag hn
        · rw [← Sym2.mk_isDiag_iff, ← h, Sym2.mk_isDiag_iff]
          exact (castSucc_ne_splitU0 hn hw).symm
        · rw [← Sym2.mk_isDiag_iff, ← h, Sym2.mk_isDiag_iff]
          exact (castSucc_ne_splitV0 w).symm
        · rw [← Sym2.mk_isDiag_iff, ← h]
          induction e' using Sym2.ind with
          | _ x' y' =>
            change ¬ s(x'.castSucc, y'.castSucc).IsDiag
            rw [Sym2.mk_isDiag_iff]
            rw [Sym2.mk_isDiag_iff] at he'
            exact fun hxy => he' (Fin.castSucc_injective n hxy)
  have hdisj_Eu_Ev : Disjoint E_u E_v := by
    rw [disjoint_left]
    intro e h1 h2
    rcases mem_image.mp h1 with ⟨w₁, _, rfl⟩
    rcases mem_image.mp h2 with ⟨w₂, _, h⟩
    rcases Sym2.eq_iff.mp h with ⟨h', _⟩ | ⟨h', _⟩
    · exact splitU0_ne_splitV0 hn h'.symm
    · exact castSucc_ne_splitV0 w₁ h'.symm
  have hdisj_Ev_Er : Disjoint E_v E_r := by
    rw [disjoint_left]
    intro e h1 h2
    rcases mem_image.mp h1 with ⟨w, _, rfl⟩
    rcases mem_image.mp h2 with ⟨e', _, h⟩
    induction e' using Sym2.ind with
    | _ x' y' =>
      change s(x'.castSucc, y'.castSucc) = s(splitV0 n, w.castSucc) at h
      rcases Sym2.eq_iff.mp h with ⟨h', _⟩ | ⟨_, h'⟩
      · exact castSucc_ne_splitV0 x' h'
      · exact castSucc_ne_splitV0 y' h'
  have hdisj_Eu_Er : Disjoint E_u E_r := by
    rw [disjoint_left]
    intro e h1 h2
    rcases mem_image.mp h1 with ⟨w, _, rfl⟩
    rcases mem_image.mp h2 with ⟨e', he', h⟩
    have hnot0 : ⟨0, hn⟩ ∉ e' := (mem_filter.mp he').2
    induction e' using Sym2.ind with
    | _ x' y' =>
      change s(x'.castSucc, y'.castSucc) = s(splitU0 n, w.castSucc) at h
      rcases Sym2.eq_iff.mp h with ⟨h', _⟩ | ⟨_, h'⟩
      · exact hnot0 (Sym2.mem_iff.mpr (Or.inl (Fin.ext (by have := congrArg Fin.val h'; simpa [splitU0] using this)).symm))
      · exact hnot0 (Sym2.mem_iff.mpr (Or.inr (Fin.ext (by have := congrArg Fin.val h'; simpa [splitU0] using this)).symm))
  have hdisj_E0 : Disjoint E₀ (E_u ∪ (E_v ∪ E_r)) := by
    rw [disjoint_singleton_left]
    simp only [mem_union, E_u, E_v, E_r, mem_image, not_or]
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨w, _, h⟩
      rcases Sym2.eq_iff.mp h with ⟨_, h'⟩ | ⟨h', _⟩
      · exact castSucc_ne_splitV0 w h'
      · exact splitU0_ne_splitV0 hn h'
    · rintro ⟨w, hw, h⟩
      rcases Sym2.eq_iff.mp h with ⟨h', _⟩ | ⟨_, h'⟩
      · exact splitU0_ne_splitV0 hn h'.symm
      · exact castSucc_ne_splitU0 hn (ne_of_mem_erase hw) h'
    · rintro ⟨e', _, h⟩
      induction e' using Sym2.ind with
      | _ x' y' =>
        change s(x'.castSucc, y'.castSucc) = s(splitU0 n, splitV0 n) at h
        rcases Sym2.eq_iff.mp h with ⟨_, h'⟩ | ⟨h', _⟩
        · exact castSucc_ne_splitV0 y' h'
        · exact castSucc_ne_splitV0 x' h'
  rw [hpart, sum_union hdisj_E0, sum_union (disjoint_union_right.mpr ⟨hdisj_Eu_Ev, hdisj_Eu_Er⟩),
    sum_union hdisj_Ev_Er]
  have hsum0 : ∑ e ∈ E₀, splitVec hn x e * splitSymCost hn c e = 0 := by simp [E₀]
  have hsum_u : ∑ e ∈ E_u, splitVec hn x e * splitSymCost hn c e =
      ∑ w ∈ U, (x s(⟨0, hn⟩, w) / 2) * c s(⟨0, hn⟩, w) := by
    rw [sum_image (fun _ _ _ _ h => pair_fixed_castSucc_inj (splitU0 n) h)]
    refine sum_congr rfl fun w hw => ?_
    have hne : w ≠ ⟨0, hn⟩ := ne_of_mem_erase hw
    rw [splitVec_u0_castSucc hn x hne, splitSymCost_mk]
    simp [hne.symm]
  have hsum_v : ∑ e ∈ E_v, splitVec hn x e * splitSymCost hn c e =
      ∑ w ∈ U, (x s(⟨0, hn⟩, w) / 2) * c s(⟨0, hn⟩, w) := by
    rw [sum_image (fun _ _ _ _ h => pair_fixed_castSucc_inj (splitV0 n) h)]
    refine sum_congr rfl fun w hw => ?_
    have hne : w ≠ ⟨0, hn⟩ := ne_of_mem_erase hw
    rw [splitVec_v0_castSucc hn x hne, splitSymCost_mk]
    simp [hne.symm]
  have hsum_r : ∑ e ∈ E_r, splitVec hn x e * splitSymCost hn c e =
      ∑ e ∈ E_r_base, x e * c e := by
    rw [sum_image (fun _ _ _ _ h => Sym2.map.injective (Fin.castSucc_injective n) h)]
    refine sum_congr rfl fun e he => ?_
    rcases mem_filter.mp he with ⟨heC, hnot0⟩
    induction e using Sym2.ind with
    | _ a b =>
      have hab : a ≠ b := Sym2.mk_isDiag_iff.not.mp (mem_completeEdges.mp heC)
      have ha : a ≠ ⟨0, hn⟩ := fun h => hnot0 (Sym2.mem_iff.mpr (Or.inl h.symm))
      have hb : b ≠ ⟨0, hn⟩ := fun h => hnot0 (Sym2.mem_iff.mpr (Or.inr h.symm))
      change splitVec hn x s(a.castSucc, b.castSucc) *
          splitSymCost hn c s(a.castSucc, b.castSucc) = x s(a, b) * c s(a, b)
      rw [splitVec_castSucc_castSucc hn x hab ha hb, splitSymCost_mk]
      simp [hab]
  rw [hsum0, hsum_u, hsum_v, hsum_r, zero_add, ← add_assoc, ← sum_add_distrib]
  have hhalf : ∑ w ∈ U, ((x s(⟨0, hn⟩, w) / 2) * c s(⟨0, hn⟩, w) +
      (x s(⟨0, hn⟩, w) / 2) * c s(⟨0, hn⟩, w)) =
      ∑ e ∈ cut (completeEdges (Fin n)) {⟨0, hn⟩}, x e * c e := by
    have h1 : ∀ w ∈ U, (x s(⟨0, hn⟩, w) / 2) * c s(⟨0, hn⟩, w) +
        (x s(⟨0, hn⟩, w) / 2) * c s(⟨0, hn⟩, w) = x s(⟨0, hn⟩, w) * c s(⟨0, hn⟩, w) := by
      intro w _; ring
    rw [sum_congr rfl h1]
    exact sum_ne_zero_eq_cut_zero hn (fun e => x e * c e)
  rw [hhalf]
  have hpart_n : completeEdges (Fin n) = cut (completeEdges (Fin n)) {⟨0, hn⟩} ∪ E_r_base := by
    ext e
    rw [mem_union, cut_singleton_eq_filter (fun _ he => mem_completeEdges.mp he)]
    simp only [E_r_base, mem_filter]
    tauto
  have hdisj_n : Disjoint (cut (completeEdges (Fin n)) {⟨0, hn⟩}) E_r_base := by
    rw [cut_singleton_eq_filter (fun _ he => mem_completeEdges.mp he), disjoint_left]
    intro e h1 h2
    exact (mem_filter.mp h2).2 (mem_filter.mp h1).2
  conv_rhs => rw [hpart_n, sum_union hdisj_n]

/-- Cut sum of `splitVec hn x` for a cut `S` containing neither `u₀` nor `v₀` equals the cut sum
of `x` for the projected set `T = S.image (splitProj hn)`. -/
private theorem cut_splitVec_of_notMem {n : ℕ} (hn : 0 < n) (x : Sym2 (Fin n) → ℝ)
    {S : Finset (Fin (n + 1))} (hu : splitU0 n ∉ S) (hv : splitV0 n ∉ S) :
    ∑ e ∈ cut (completeEdges (Fin (n + 1))) S, splitVec hn x e =
      ∑ e ∈ cut (completeEdges (Fin n)) (S.image (splitProj hn)), x e := by
  set T : Finset (Fin n) := S.image (splitProj hn)
  have h0T : ⟨0, hn⟩ ∉ T := by
    intro h0
    rcases mem_image.mp h0 with ⟨a, haS, ha0⟩
    rcases fin_succ_cases hn a with rfl | rfl | ⟨w, hw, rfl⟩
    · exact hu haS
    · exact hv haS
    · simp only [splitProj_castSucc] at ha0; exact hw ha0
  have hmemS_iff : ∀ w : Fin n, w.castSucc ∈ S ↔ w ∈ T := by
    intro w
    constructor
    · intro hw; exact mem_image.mpr ⟨w.castSucc, hw, splitProj_castSucc hn w⟩
    · intro hw
      rcases mem_image.mp hw with ⟨a, haS, haw⟩
      rcases fin_succ_cases hn a with rfl | rfl | ⟨w', _, rfl⟩
      · exact absurd haS hu
      · exact absurd haS hv
      · simp only [splitProj_castSucc] at haw; rwa [← haw]
  set C_u : Finset (Sym2 (Fin (n + 1))) := T.image fun w => s(splitU0 n, w.castSucc)
  set C_v : Finset (Sym2 (Fin (n + 1))) := T.image fun w => s(splitV0 n, w.castSucc)
  set C_r_base : Finset (Sym2 (Fin n)) := (cut (completeEdges (Fin n)) T).filter fun e => ⟨0, hn⟩ ∉ e
  set C_r : Finset (Sym2 (Fin (n + 1))) := C_r_base.image fun e => e.map Fin.castSucc
  have hpart : cut (completeEdges (Fin (n + 1))) S = C_u ∪ (C_v ∪ C_r) := by
    ext e
    induction e using Sym2.ind with
    | _ a b =>
      simp only [mem_cut, mem_completeEdges, Sym2.mk_isDiag_iff, mem_union, C_u, C_v, C_r,
        C_r_base, mem_image, mem_filter]
      constructor
      · rintro ⟨hab, ⟨haS, hbS⟩ | ⟨hbS, haS⟩⟩
        · rcases fin_succ_cases hn a with rfl | rfl | ⟨wa, hwa, rfl⟩
          · exact absurd haS hu
          · exact absurd haS hv
          · have hwaT : wa ∈ T := (hmemS_iff wa).mp haS
            rcases fin_succ_cases hn b with rfl | rfl | ⟨wb, hwb, rfl⟩
            · left; exact ⟨wa, hwaT, Sym2.eq_swap⟩
            · right; left; exact ⟨wa, hwaT, Sym2.eq_swap⟩
            · right; right
              refine ⟨s(wa, wb), ⟨?_, ?_⟩, rfl⟩
              · rw [mem_cut]
                exact ⟨mem_completeEdges.mpr (by rw [Sym2.mk_isDiag_iff]; exact fun h => hab (by rw [h])),
                  Or.inl ⟨hwaT, mt (hmemS_iff wb).mpr hbS⟩⟩
              · rw [Sym2.mem_iff]; push Not; exact ⟨hwa.symm, hwb.symm⟩
        · rcases fin_succ_cases hn b with rfl | rfl | ⟨wb, hwb, rfl⟩
          · exact absurd hbS hu
          · exact absurd hbS hv
          · have hwbT : wb ∈ T := (hmemS_iff wb).mp hbS
            rcases fin_succ_cases hn a with rfl | rfl | ⟨wa, hwa, rfl⟩
            · left; exact ⟨wb, hwbT, rfl⟩
            · right; left; exact ⟨wb, hwbT, rfl⟩
            · right; right
              refine ⟨s(wa, wb), ⟨?_, ?_⟩, rfl⟩
              · rw [mem_cut]
                exact ⟨mem_completeEdges.mpr (by rw [Sym2.mk_isDiag_iff]; exact fun h => hab (by rw [h])),
                  Or.inr ⟨hwbT, mt (hmemS_iff wa).mpr haS⟩⟩
              · rw [Sym2.mem_iff]; push Not; exact ⟨hwa.symm, hwb.symm⟩
      · rintro (⟨w, hwT, h⟩ | ⟨w, hwT, h⟩ | ⟨e', ⟨he', _⟩, h⟩)
        · have hwS : w.castSucc ∈ S := (hmemS_iff w).mpr hwT
          rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact ⟨fun heq => hu (heq ▸ hwS), Or.inr ⟨hwS, hu⟩⟩
          · exact ⟨fun heq => hu (heq ▸ hwS), Or.inl ⟨hwS, hu⟩⟩
        · have hwS : w.castSucc ∈ S := (hmemS_iff w).mpr hwT
          rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact ⟨fun heq => hv (heq ▸ hwS), Or.inr ⟨hwS, hv⟩⟩
          · exact ⟨fun heq => hv (heq ▸ hwS), Or.inl ⟨hwS, hv⟩⟩
        · induction e' using Sym2.ind with
          | _ x' y' =>
            rcases mem_cut.mp he' with ⟨heC, hcut'⟩
            have hxy : x' ≠ y' := Sym2.mk_isDiag_iff.not.mp (mem_completeEdges.mp heC)
            change s(x'.castSucc, y'.castSucc) = s(a, b) at h
            rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · refine ⟨fun heq => hxy (Fin.castSucc_injective n heq), ?_⟩
              rcases hcut' with ⟨hx, hy⟩ | ⟨hy, hx⟩
              · exact Or.inl ⟨(hmemS_iff x').mpr hx, mt (hmemS_iff y').mp hy⟩
              · exact Or.inr ⟨(hmemS_iff y').mpr hy, mt (hmemS_iff x').mp hx⟩
            · refine ⟨fun heq => hxy (Fin.castSucc_injective n heq.symm), ?_⟩
              rcases hcut' with ⟨hx, hy⟩ | ⟨hy, hx⟩
              · exact Or.inr ⟨(hmemS_iff x').mpr hx, mt (hmemS_iff y').mp hy⟩
              · exact Or.inl ⟨(hmemS_iff y').mpr hy, mt (hmemS_iff x').mp hx⟩
  have hdisj_Cu_Cv : Disjoint C_u C_v := by
    rw [disjoint_left]
    intro e h1 h2
    rcases mem_image.mp h1 with ⟨w₁, _, rfl⟩
    rcases mem_image.mp h2 with ⟨w₂, _, h⟩
    rcases Sym2.eq_iff.mp h with ⟨h', _⟩ | ⟨h', _⟩
    · exact splitU0_ne_splitV0 hn h'.symm
    · exact castSucc_ne_splitV0 w₁ h'.symm
  have hdisj_Cv_Cr : Disjoint C_v C_r := by
    rw [disjoint_left]
    intro e h1 h2
    rcases mem_image.mp h1 with ⟨w, _, rfl⟩
    rcases mem_image.mp h2 with ⟨e', _, h⟩
    induction e' using Sym2.ind with
    | _ x' y' =>
      change s(x'.castSucc, y'.castSucc) = s(splitV0 n, w.castSucc) at h
      rcases Sym2.eq_iff.mp h with ⟨h', _⟩ | ⟨_, h'⟩
      · exact castSucc_ne_splitV0 x' h'
      · exact castSucc_ne_splitV0 y' h'
  have hdisj_Cu_Cr : Disjoint C_u C_r := by
    rw [disjoint_left]
    intro e h1 h2
    rcases mem_image.mp h1 with ⟨w, _, rfl⟩
    rcases mem_image.mp h2 with ⟨e', he', h⟩
    have hnot0 : ⟨0, hn⟩ ∉ e' := (mem_filter.mp he').2
    induction e' using Sym2.ind with
    | _ x' y' =>
      change s(x'.castSucc, y'.castSucc) = s(splitU0 n, w.castSucc) at h
      rcases Sym2.eq_iff.mp h with ⟨h', _⟩ | ⟨_, h'⟩
      · exact hnot0 (Sym2.mem_iff.mpr (Or.inl (Fin.ext (by have := congrArg Fin.val h'; simpa [splitU0] using this)).symm))
      · exact hnot0 (Sym2.mem_iff.mpr (Or.inr (Fin.ext (by have := congrArg Fin.val h'; simpa [splitU0] using this)).symm))
  rw [hpart, sum_union (disjoint_union_right.mpr ⟨hdisj_Cu_Cv, hdisj_Cu_Cr⟩), sum_union hdisj_Cv_Cr]
  have hsum_u : ∑ e ∈ C_u, splitVec hn x e = ∑ w ∈ T, x s(⟨0, hn⟩, w) / 2 := by
    rw [sum_image (fun _ _ _ _ h => pair_fixed_castSucc_inj (splitU0 n) h)]
    exact sum_congr rfl fun w hw => splitVec_u0_castSucc hn x (fun h => h0T (h ▸ hw))
  have hsum_v : ∑ e ∈ C_v, splitVec hn x e = ∑ w ∈ T, x s(⟨0, hn⟩, w) / 2 := by
    rw [sum_image (fun _ _ _ _ h => pair_fixed_castSucc_inj (splitV0 n) h)]
    exact sum_congr rfl fun w hw => splitVec_v0_castSucc hn x (fun h => h0T (h ▸ hw))
  have hsum_r : ∑ e ∈ C_r, splitVec hn x e = ∑ e ∈ C_r_base, x e := by
    rw [sum_image (fun _ _ _ _ h => Sym2.map.injective (Fin.castSucc_injective n) h)]
    refine sum_congr rfl fun e he => ?_
    rcases mem_filter.mp he with ⟨heC, hnot0⟩
    have heComp : e ∈ completeEdges (Fin n) := cut_subset _ _ heC
    induction e using Sym2.ind with
    | _ a b =>
      have hab : a ≠ b := Sym2.mk_isDiag_iff.not.mp (mem_completeEdges.mp heComp)
      have ha : a ≠ ⟨0, hn⟩ := fun h => hnot0 (Sym2.mem_iff.mpr (Or.inl h.symm))
      have hb : b ≠ ⟨0, hn⟩ := fun h => hnot0 (Sym2.mem_iff.mpr (Or.inr h.symm))
      change splitVec hn x s(a.castSucc, b.castSucc) = x s(a, b)
      exact splitVec_castSucc_castSucc hn x hab ha hb
  rw [hsum_u, hsum_v, hsum_r, ← add_assoc, ← sum_add_distrib]
  set C_0 : Finset (Sym2 (Fin n)) := (cut (completeEdges (Fin n)) T).filter fun e => ⟨0, hn⟩ ∈ e
  have hsum_0 : ∑ w ∈ T, (x s(⟨0, hn⟩, w) / 2 + x s(⟨0, hn⟩, w) / 2) = ∑ e ∈ C_0, x e := by
    have hadd : ∀ w ∈ T, x s(⟨0, hn⟩, w) / 2 + x s(⟨0, hn⟩, w) / 2 = x s(⟨0, hn⟩, w) := by
      intro w _; ring
    rw [sum_congr rfl hadd]
    refine Finset.sum_bij (fun w _ => s(⟨0, hn⟩, w)) ?_ ?_ ?_ ?_
    · intro w hw
      have hne : w ≠ ⟨0, hn⟩ := fun h => h0T (h ▸ hw)
      exact mem_filter.mpr ⟨mem_cut.mpr ⟨mem_completeEdges.mpr (by rw [Sym2.mk_isDiag_iff]; exact hne.symm),
        Or.inr ⟨hw, h0T⟩⟩, Sym2.mem_mk_left _ _⟩
    · intro w₁ _ w₂ _ h
      rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨h1, h2⟩
      · exact h2
      · exact h2.trans h1
    · intro e he
      rcases mem_filter.mp he with ⟨heC, h0e⟩
      induction e using Sym2.ind with
      | _ a b =>
        rcases mem_cut.mp heC with ⟨_, ⟨ha, hb⟩ | ⟨hb, ha⟩⟩
        · rcases Sym2.mem_iff.mp h0e with rfl | rfl
          · exact absurd ha h0T
          · exact ⟨a, ha, Sym2.eq_swap⟩
        · rcases Sym2.mem_iff.mp h0e with rfl | rfl
          · exact ⟨b, hb, rfl⟩
          · exact absurd hb h0T
    · intro _ _; rfl
  rw [hsum_0]
  have hpart_T : cut (completeEdges (Fin n)) T = C_0 ∪ C_r_base := by
    ext e; simp only [C_0, C_r_base, mem_union, mem_filter]; tauto
  have hdisj_T : Disjoint C_0 C_r_base := by
    rw [disjoint_left]; intro e h1 h2; exact (mem_filter.mp h2).2 (mem_filter.mp h1).2
  rw [hpart_T, sum_union hdisj_T]

/-- For `2 ≤ n`, splitting a Held–Karp feasible vector `x` on `Fin n` produces a Held–Karp
feasible vector `splitVec hn x` on `Fin (n + 1)` (Section 1.1). -/
theorem isHeldKarpFeasible_splitVec {n : ℕ} (hn : 2 ≤ n) {x : Sym2 (Fin n) → ℝ}
    (hx : IsHeldKarpFeasible x) :
    IsHeldKarpFeasible (splitVec (by omega) x) := by
  have hn0 : 0 < n := by omega
  have hdeg0 : ∑ w ∈ (univ : Finset (Fin n)).erase ⟨0, hn0⟩, x s(⟨0, hn0⟩, w) = 2 := by
    rw [sum_ne_zero_eq_cut_zero hn0 x]
    exact hx.1 ⟨0, hn0⟩
  have hnonneg : ∀ e, 0 ≤ splitVec hn0 x e := splitVec_nonneg hn0 hx.2.2.1
  refine ⟨?_, ?_, hnonneg, fun e he => splitVec_of_isDiag hn0 x he⟩
  · -- Degree 2 at every vertex `v : Fin (n + 1)`.
    intro v
    rcases fin_succ_cases hn0 v with rfl | rfl | ⟨w, hw, rfl⟩
    · -- `v = splitU0 n`
      set U := (univ : Finset (Fin n)).erase ⟨0, hn0⟩
      set rest := U.image fun w => s(splitU0 n, w.castSucc)
      have hcut_u0 : cut (completeEdges (Fin (n + 1))) {splitU0 n} = insert (splitEdge n) rest := by
        ext e
        induction e using Sym2.ind with
        | _ a b =>
          simp only [mem_cut, mem_completeEdges, Sym2.mk_isDiag_iff, mem_singleton, mem_insert,
            rest, U, mem_image, mem_erase, mem_univ, and_true]
          constructor
          · rintro ⟨hab, ⟨rfl, hb⟩ | ⟨rfl, ha⟩⟩
            · rcases fin_succ_cases hn0 b with rfl | rfl | ⟨wb, hwb, rfl⟩
              · exact absurd rfl hb
              · left; rfl
              · right; exact ⟨wb, hwb, rfl⟩
            · rcases fin_succ_cases hn0 a with rfl | rfl | ⟨wa, hwa, rfl⟩
              · exact absurd rfl ha
              · left; exact Sym2.eq_swap
              · right; exact ⟨wa, hwa, Sym2.eq_swap⟩
          · rintro (h | ⟨w, hw, h⟩)
            · rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact ⟨splitU0_ne_splitV0 hn0, Or.inl ⟨rfl, (splitU0_ne_splitV0 hn0).symm⟩⟩
              · exact ⟨(splitU0_ne_splitV0 hn0).symm, Or.inr ⟨rfl, (splitU0_ne_splitV0 hn0).symm⟩⟩
            · have hne : splitU0 n ≠ w.castSucc := (castSucc_ne_splitU0 hn0 hw).symm
              rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact ⟨hne, Or.inl ⟨rfl, hne.symm⟩⟩
              · exact ⟨hne.symm, Or.inr ⟨rfl, hne.symm⟩⟩
      have hnotmem : splitEdge n ∉ rest := by
        intro h
        rcases mem_image.mp h with ⟨w, _, heq⟩
        rcases Sym2.eq_iff.mp heq with ⟨_, h2⟩ | ⟨h1, _⟩
        · exact castSucc_ne_splitV0 w h2
        · exact splitU0_ne_splitV0 hn0 h1
      rw [hcut_u0, sum_insert hnotmem, splitVec_splitEdge,
        sum_image (fun _ _ _ _ h => pair_fixed_castSucc_inj (splitU0 n) h)]
      have hsum : ∑ w ∈ U, splitVec hn0 x s(splitU0 n, w.castSucc) =
          (∑ w ∈ U, x s(⟨0, hn0⟩, w)) / 2 := by
        rw [Finset.sum_div]
        exact sum_congr rfl fun w hw => splitVec_u0_castSucc hn0 x (ne_of_mem_erase hw)
      rw [hsum, hdeg0]; norm_num
    · -- `v = splitV0 n`
      set U := (univ : Finset (Fin n)).erase ⟨0, hn0⟩
      set rest := U.image fun w => s(splitV0 n, w.castSucc)
      have hcut_v0 : cut (completeEdges (Fin (n + 1))) {splitV0 n} = insert (splitEdge n) rest := by
        ext e
        induction e using Sym2.ind with
        | _ a b =>
          simp only [mem_cut, mem_completeEdges, Sym2.mk_isDiag_iff, mem_singleton, mem_insert,
            rest, U, mem_image, mem_erase, mem_univ, and_true]
          constructor
          · rintro ⟨hab, ⟨rfl, hb⟩ | ⟨rfl, ha⟩⟩
            · rcases fin_succ_cases hn0 b with rfl | rfl | ⟨wb, hwb, rfl⟩
              · left; exact Sym2.eq_swap
              · exact absurd rfl hb
              · right; exact ⟨wb, hwb, rfl⟩
            · rcases fin_succ_cases hn0 a with rfl | rfl | ⟨wa, hwa, rfl⟩
              · left; rfl
              · exact absurd rfl ha
              · right; exact ⟨wa, hwa, Sym2.eq_swap⟩
          · rintro (h | ⟨w, hw, h⟩)
            · rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact ⟨splitU0_ne_splitV0 hn0, Or.inr ⟨rfl, splitU0_ne_splitV0 hn0⟩⟩
              · exact ⟨(splitU0_ne_splitV0 hn0).symm, Or.inl ⟨rfl, splitU0_ne_splitV0 hn0⟩⟩
            · have hne : splitV0 n ≠ w.castSucc := (castSucc_ne_splitV0 w).symm
              rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact ⟨hne, Or.inl ⟨rfl, hne.symm⟩⟩
              · exact ⟨hne.symm, Or.inr ⟨rfl, hne.symm⟩⟩
      have hnotmem : splitEdge n ∉ rest := by
        intro h
        rcases mem_image.mp h with ⟨w, hw, heq⟩
        rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact splitU0_ne_splitV0 hn0 h1.symm
        · exact castSucc_ne_splitU0 hn0 (ne_of_mem_erase hw) h2
      rw [hcut_v0, sum_insert hnotmem, splitVec_splitEdge,
        sum_image (fun _ _ _ _ h => pair_fixed_castSucc_inj (splitV0 n) h)]
      have hsum : ∑ w ∈ U, splitVec hn0 x s(splitV0 n, w.castSucc) =
          (∑ w ∈ U, x s(⟨0, hn0⟩, w)) / 2 := by
        rw [Finset.sum_div]
        exact sum_congr rfl fun w hw => splitVec_v0_castSucc hn0 x (ne_of_mem_erase hw)
      rw [hsum, hdeg0]; norm_num
    · -- `v = w.castSucc` with `w ≠ 0`
      have hu : splitU0 n ∉ ({w.castSucc} : Finset (Fin (n + 1))) := by
        simp [Ne.symm (castSucc_ne_splitU0 hn0 hw)]
      have hv : splitV0 n ∉ ({w.castSucc} : Finset (Fin (n + 1))) := by
        simp [Ne.symm (castSucc_ne_splitV0 w)]
      rw [cut_splitVec_of_notMem hn0 x hu hv]
      have himg : ({w.castSucc} : Finset (Fin (n + 1))).image (splitProj hn0) = {w} := by simp
      rw [himg]
      exact hx.1 w
  · -- Cut constraint `2 ≤ ∑ e ∈ cut S, splitVec hn0 x e` for nonempty `S ≠ univ`.
    intro S hS hSu
    have hsep : ∀ T : Finset (Fin (n + 1)), splitU0 n ∈ T → splitV0 n ∉ T →
        2 ≤ ∑ e ∈ cut (completeEdges (Fin (n + 1))) T, splitVec hn0 x e := by
      intro T huT hvT
      set U := (univ : Finset (Fin n)).erase ⟨0, hn0⟩
      set φ : Fin n → Sym2 (Fin (n + 1)) := fun w =>
        if w.castSucc ∈ T then s(w.castSucc, splitV0 n) else s(splitU0 n, w.castSucc)
      have hφ_mem : ∀ w ∈ U, φ w ∈ cut (completeEdges (Fin (n + 1))) T := by
        intro w hw
        have hne0 : w ≠ ⟨0, hn0⟩ := ne_of_mem_erase hw
        dsimp only [φ]
        split_ifs with hwT
        · rw [mem_cut]
          exact ⟨mem_completeEdges.mpr (by rw [Sym2.mk_isDiag_iff]; exact castSucc_ne_splitV0 w),
            Or.inl ⟨hwT, hvT⟩⟩
        · rw [mem_cut]
          exact ⟨mem_completeEdges.mpr (by rw [Sym2.mk_isDiag_iff]; exact (castSucc_ne_splitU0 hn0 hne0).symm),
            Or.inl ⟨huT, hwT⟩⟩
      have hφ_ne_e0 : ∀ w ∈ U, φ w ≠ splitEdge n := by
        intro w hw h
        have hne0 : w ≠ ⟨0, hn0⟩ := ne_of_mem_erase hw
        dsimp only [φ] at h
        split_ifs at h
        · rcases Sym2.eq_iff.mp h with ⟨ha, _⟩ | ⟨ha, _⟩
          · exact castSucc_ne_splitU0 hn0 hne0 ha
          · exact castSucc_ne_splitV0 w ha
        · rcases Sym2.eq_iff.mp h with ⟨_, hb⟩ | ⟨ha, _⟩
          · exact castSucc_ne_splitV0 w hb
          · exact splitU0_ne_splitV0 hn0 ha
      have hφ_inj : Set.InjOn φ U := by
        intro w₁ hw₁ w₂ hw₂ h
        have h1ne0 : w₁ ≠ ⟨0, hn0⟩ := ne_of_mem_erase hw₁
        have h2ne0 : w₂ ≠ ⟨0, hn0⟩ := ne_of_mem_erase hw₂
        dsimp only [φ] at h
        split_ifs at h with h1 h2 h2
        · rcases Sym2.eq_iff.mp h with ⟨ha, _⟩ | ⟨ha, _⟩
          · exact Fin.castSucc_injective n ha
          · exact absurd ha (castSucc_ne_splitV0 w₁)
        · rcases Sym2.eq_iff.mp h with ⟨ha, _⟩ | ⟨_, hb⟩
          · exact absurd ha (castSucc_ne_splitU0 hn0 h1ne0)
          · exact absurd hb.symm (splitU0_ne_splitV0 hn0)
        · rcases Sym2.eq_iff.mp h with ⟨ha, _⟩ | ⟨ha, _⟩
          · exact absurd ha.symm (castSucc_ne_splitU0 hn0 h2ne0)
          · exact absurd ha (splitU0_ne_splitV0 hn0)
        · rcases Sym2.eq_iff.mp h with ⟨_, hb⟩ | ⟨ha, _⟩
          · exact Fin.castSucc_injective n hb
          · exact absurd ha.symm (castSucc_ne_splitU0 hn0 h2ne0)
      have hsub : insert (splitEdge n) (U.image φ) ⊆ cut (completeEdges (Fin (n + 1))) T := by
        intro e he
        rcases mem_insert.mp he with rfl | he'
        · rw [splitEdge, mem_cut]
          exact ⟨mem_completeEdges.mpr (splitEdge_not_isDiag hn0), Or.inl ⟨huT, hvT⟩⟩
        · rcases mem_image.mp he' with ⟨w, hw, rfl⟩
          exact hφ_mem w hw
      have hnotmem : splitEdge n ∉ U.image φ := by
        intro h
        rcases mem_image.mp h with ⟨w, hw, heq⟩
        exact hφ_ne_e0 w hw heq
      have hval : ∀ w ∈ U, splitVec hn0 x (φ w) = x s(⟨0, hn0⟩, w) / 2 := by
        intro w hw
        have hne0 : w ≠ ⟨0, hn0⟩ := ne_of_mem_erase hw
        dsimp only [φ]
        split_ifs
        · rw [Sym2.eq_swap]; exact splitVec_v0_castSucc hn0 x hne0
        · exact splitVec_u0_castSucc hn0 x hne0
      have hsum_sub : ∑ e ∈ insert (splitEdge n) (U.image φ), splitVec hn0 x e = 2 := by
        rw [sum_insert hnotmem, splitVec_splitEdge, sum_image hφ_inj, sum_congr rfl hval,
          ← Finset.sum_div, hdeg0]
        norm_num
      calc (2 : ℝ) = ∑ e ∈ insert (splitEdge n) (U.image φ), splitVec hn0 x e := hsum_sub.symm
        _ ≤ ∑ e ∈ cut (completeEdges (Fin (n + 1))) T, splitVec hn0 x e :=
          sum_le_sum_of_subset_of_nonneg hsub fun e _ _ => hnonneg e
    have hboth_out : ∀ T : Finset (Fin (n + 1)), T.Nonempty → splitU0 n ∉ T → splitV0 n ∉ T →
        2 ≤ ∑ e ∈ cut (completeEdges (Fin (n + 1))) T, splitVec hn0 x e := by
      intro T hT huT hvT
      rw [cut_splitVec_of_notMem hn0 x huT hvT]
      have hne : (T.image (splitProj hn0)).Nonempty := hT.image _
      have hnu : T.image (splitProj hn0) ≠ univ := by
        intro huniv
        have h0 : (⟨0, hn0⟩ : Fin n) ∈ T.image (splitProj hn0) := huniv ▸ mem_univ _
        rcases mem_image.mp h0 with ⟨a, haT, ha0⟩
        rcases fin_succ_cases hn0 a with rfl | rfl | ⟨w, hw, rfl⟩
        · exact huT haT
        · exact hvT haT
        · simp only [splitProj_castSucc] at ha0; exact hw ha0
      exact hx.2.1 _ hne hnu
    by_cases huS : splitU0 n ∈ S <;> by_cases hvS : splitV0 n ∈ S
    · rw [← cut_compl]
      have hSc_ne : Sᶜ.Nonempty := by
        by_contra h
        rw [not_nonempty_iff_eq_empty, compl_eq_empty_iff] at h
        exact hSu h
      exact hboth_out Sᶜ hSc_ne (by simpa using huS) (by simpa using hvS)
    · exact hsep S huS hvS
    · rw [← cut_compl]
      exact hsep Sᶜ (by simpa using huS) (by simpa using hvS)
    · exact hboth_out S hS huS hvS

end MetricTSP
