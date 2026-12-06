module

public import MetricTSP.Basic.Graph
public import MetricTSP.Basic.Polytopes
public import Mathlib.Data.Finset.Max

import MetricTSP.Cuts.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-!
# The setting of Section 4: Held–Karp LP, optimal tour `OPT`, `z = (x + OPT) / 2`, and intervals

Formalization of the opening of Section 4 (`polygons.tex`, lines 1–66), Section 1.1, and
Section 3 up to Theorem 3.1:

* `PolygonSetting V`: an undirected graph on a finite vertex set `V` with a feasible Held–Karp
  solution `x⁰` (`IsHeldKarpFeasible x⁰`), special vertices `u₀, v₀` with `x⁰_{(u₀, v₀)} = 1`,
  and a Hamiltonian cycle `OPT` visiting `u₀` and `v₀` consecutively, represented by a bijection
  `pos : V ≃ Fin (Fintype.card V)` with `pos u₀ = 0` and `pos v₀ = |V| - 1`.
* Derived objects: `e₀ = (u₀, v₀)`, `E₀ = supp(x⁰)`, `E = E₀ \ {e₀}`, `x = x⁰|_E`,
  `Eopt` (the edge set `E*` of `OPT`), `optVec` (indicator vector of `E*`), `Ez = E ∪ E*`,
  `z = (x + OPT) / 2`, and the `WeightedGraph` instances `graphX` and `graphZ`.
* Interval characterization: for `S ⊆ V` with `u₀, v₀ ∉ S`, `OPT(δ(S))` is even and at least `2`
  when `S` is nonempty; `OPT(δ(S)) = 2` iff `S` is a nonempty contiguous interval `interval a b`
  (`1 ≤ a < b ≤ |V| - 1`) along `OPT`. Hence for `η < 1`, every nonempty `η`-near minimum cut of
  `z` avoiding `u₀, v₀` is an interval along `OPT` and a `2η`-near minimum cut of `x`.
* Left/right orientation along `OPT` (`IsLeftOf`, `leftEnd`, `rightEnd`) and **Definition 4.1**
  (`CrossesOnLeft`, `CrossesOnRight`, `CrossedOnLeft`, `CrossedOnRight`, `CrossedOnBothSides`,
  `CrossedOnOneSide`, `CrossedOnAtMostOneSide`).
-/

namespace MetricTSP

open Finset

@[expose] public section

/-- The setting of Section 4 (`polygons.tex:5–15`, Section 1.1):
* `x⁰` is a feasible solution of the Held–Karp relaxation (`eq:tsplp`) with `x⁰_{(u₀, v₀)} = 1`;
* `OPT` is a Hamiltonian cycle visiting `u₀` and `v₀` consecutively, given by a numbering
  `pos : V ≃ Fin |V|` along the cycle with `pos u₀ = 0` and `pos v₀ = |V| - 1`.

Deleting `e₀ = (u₀, v₀)` from `OPT` leaves the path `u₀, v₁, …, v_{n-2}, v₀` ordered left to right
(clockwise to counterclockwise). Every subset `S ⊆ V \ {u₀, v₀}` lies in `{1, …, n - 2}`. -/
structure PolygonSetting (V : Type*) [Fintype V] [DecidableEq V] where
  /-- The feasible Held–Karp LP solution `x⁰`. -/
  x₀ : Sym2 V → ℝ
  /-- The special vertex `u₀`. -/
  u₀ : V
  /-- The special vertex `v₀`. -/
  v₀ : V
  /-- `x⁰` is feasible for the Held–Karp relaxation (`eq:tsplp`). -/
  hx₀ : IsHeldKarpFeasible x₀
  /-- The special edge `e₀ = (u₀, v₀)` has LP value `1`. -/
  hx₀_e₀ : x₀ s(u₀, v₀) = 1
  /-- Numbering of `V` along the Hamiltonian cycle `OPT`, with `u₀` at index `0` and `v₀` at
  index `|V| - 1`. -/
  pos : V ≃ Fin (Fintype.card V)
  /-- `u₀` sits at position `0`. -/
  pos_u₀ : (pos u₀).val = 0
  /-- `v₀` sits at position `|V| - 1`. -/
  pos_v₀ : (pos v₀).val = Fintype.card V - 1

namespace PolygonSetting

variable {V : Type*} [Fintype V] [DecidableEq V] (P : PolygonSetting V)

/-- The special edge `e₀ = (u₀, v₀)`. -/
def e₀ : Sym2 V := s(P.u₀, P.v₀)

/-- The support `E₀` of the Held–Karp solution `x⁰` (Section 1.1). -/
noncomputable def E₀ : Finset (Sym2 V) :=
  letI := Classical.decPred fun e : Sym2 V => P.x₀ e ≠ 0
  (completeEdges V).filter fun e => P.x₀ e ≠ 0

/-- The LP edge set `E = E₀ \ {e₀}` (Section 1.1). -/
noncomputable def E : Finset (Sym2 V) := P.E₀.erase P.e₀

/-- `x = x⁰|_E`, the restriction of `x⁰` to `E` (vanishing on `e₀` and outside `E₀`). -/
def x (e : Sym2 V) : ℝ := if e = P.e₀ then 0 else P.x₀ e

/-- The `i`-th edge of the Hamiltonian cycle `OPT`, joining `pos.symm i` to
`pos.symm ((i + 1) % |V|)`. For `i = |V| - 1`, this is `s(v₀, u₀) = e₀`. -/
def optEdge (i : Fin (Fintype.card V)) : Sym2 V :=
  s(P.pos.symm i,
    P.pos.symm ⟨(i.val + 1) % Fintype.card V, Nat.mod_lt _ (Fintype.card_pos_iff.mpr ⟨P.u₀⟩)⟩)

/-- The edge set `E*` of the Hamiltonian cycle `OPT`. -/
def Eopt : Finset (Sym2 V) := Finset.univ.image P.optEdge

/-- The indicator vector of the optimal tour `OPT`. -/
def optVec (e : Sym2 V) : ℝ := if e ∈ P.Eopt then 1 else 0

/-- The combined edge set `E ∪ E*` on which `z = (x + OPT) / 2` is supported. -/
noncomputable def Ez : Finset (Sym2 V) := P.E ∪ P.Eopt

/-- The averaged weight vector `z = (x + OPT) / 2` (Sections 3 and 4). -/
noncomputable def z (e : Sym2 V) : ℝ := (P.x e + P.optVec e) / 2

/-- The half-open interval `{v ∈ V : a ≤ pos v < b}` along `OPT`. -/
def interval (a b : ℕ) : Finset V :=
  Finset.univ.filter fun v => a ≤ (P.pos v).val ∧ (P.pos v).val < b

/-- `S` is a nonempty contiguous interval along `OPT` that avoids `u₀` and `v₀`. -/
def IsOptInterval (S : Finset V) : Prop :=
  ∃ a b, 1 ≤ a ∧ a < b ∧ b ≤ Fintype.card V - 1 ∧ S = P.interval a b

/-- The leftmost cycle index of a nonempty set `S` (and `0` if `S = ∅`). -/
def leftEnd (S : Finset V) : ℕ :=
  if h : S.Nonempty then (S.image fun v => (P.pos v).val).min' (h.image _) else 0

/-- One past the rightmost cycle index of a nonempty set `S` (and `0` if `S = ∅`), so that
`S = interval (leftEnd S) (rightEnd S)` for every OPT-interval `S`. -/
def rightEnd (S : Finset V) : ℕ :=
  if h : S.Nonempty then (S.image fun v => (P.pos v).val).max' (h.image _) + 1 else 0

/-- Vertex `u` is to the left of (clockwise from) vertex `v` along `OPT` (`polygons.tex:15`):
both lie in `V \ {u₀, v₀}` and `pos u < pos v`. -/
def IsLeftOf (u v : V) : Prop :=
  u ≠ P.u₀ ∧ u ≠ P.v₀ ∧ v ≠ P.u₀ ∧ v ≠ P.v₀ ∧ (P.pos u).val < (P.pos v).val

/-- `S` is a nonempty `η`-near minimum cut with respect to `z` avoiding `u₀, v₀`
(`polygons.tex:11–13`). -/
def IsZNearMinCut (η : ℝ) (S : Finset V) : Prop :=
  S.Nonempty ∧ P.u₀ ∉ S ∧ P.v₀ ∉ S ∧ IsNearMinCut P.Ez P.z η S

/-- **Definition 4.1** (`polygons.tex:57–65`): `S` crosses `S'` on the left if `S` and `S'` cross
and the leftmost endpoint of `S` is strictly to the left of the leftmost endpoint of `S'`. -/
def CrossesOnLeft (S S' : Finset V) : Prop :=
  Crosses S S' ∧ P.leftEnd S < P.leftEnd S'

/-- **Definition 4.1** (`polygons.tex:57–65`): `S` crosses `S'` on the right if `S` and `S'` cross
and the leftmost endpoint of `S'` is strictly to the left of the leftmost endpoint of `S`. -/
def CrossesOnRight (S S' : Finset V) : Prop :=
  Crosses S S' ∧ P.leftEnd S' < P.leftEnd S

/-- **Definition 4.1**: `S` is crossed on the left (in the family of `η`-near min cuts of `z`)
if some `η`-near min cut `S'` of `z` crosses `S` on the left. -/
def CrossedOnLeft (η : ℝ) (S : Finset V) : Prop :=
  ∃ S', P.IsZNearMinCut η S' ∧ P.CrossesOnLeft S' S

/-- **Definition 4.1**: `S` is crossed on the right (in the family of `η`-near min cuts of `z`)
if some `η`-near min cut `S'` of `z` crosses `S` on the right. -/
def CrossedOnRight (η : ℝ) (S : Finset V) : Prop :=
  ∃ S', P.IsZNearMinCut η S' ∧ P.CrossesOnRight S' S

/-- **Definition 4.1**: `S` is crossed on both sides if it is crossed on both the left and the
right. -/
def CrossedOnBothSides (η : ℝ) (S : Finset V) : Prop :=
  P.CrossedOnLeft η S ∧ P.CrossedOnRight η S

/-- **Definition 4.1**: `S` is crossed on one side if it is crossed on the left or on the right,
but not both. -/
def CrossedOnOneSide (η : ℝ) (S : Finset V) : Prop :=
  (P.CrossedOnLeft η S ∧ ¬ P.CrossedOnRight η S) ∨
  (¬ P.CrossedOnLeft η S ∧ P.CrossedOnRight η S)

/-- `S` is crossed on at most one side if it is not crossed on both sides (`polygons.tex:398`). -/
def CrossedOnAtMostOneSide (η : ℝ) (S : Finset V) : Prop :=
  ¬ P.CrossedOnBothSides η S

end PolygonSetting

end -- @[expose] public section

public section

namespace PolygonSetting

variable {V : Type*} [Fintype V] [DecidableEq V] (P : PolygonSetting V)

/-! ### Basic cardinality and LP support properties -/

theorem u₀_ne_v₀ : P.u₀ ≠ P.v₀ := by
  intro h
  have hdiag : (s(P.u₀, P.v₀) : Sym2 V).IsDiag := by rw [h]; exact Sym2.mk_isDiag_iff.mpr rfl
  have h0 : P.x₀ s(P.u₀, P.v₀) = 0 := P.hx₀.2.2.2 _ hdiag
  linarith [P.hx₀_e₀]

theorem three_le_card (P : PolygonSetting V) : 3 ≤ Fintype.card V := by
  by_contra hlt
  have hcard : Fintype.card V ≤ 2 := by omega
  have hpair : ∀ w : V, w = P.u₀ ∨ w = P.v₀ := by
    intro w
    by_contra hne
    push Not at hne
    have hsub : ({P.u₀, P.v₀, w} : Finset V).card ≤ Fintype.card V := card_le_univ _
    have h3 : ({P.u₀, P.v₀, w} : Finset V).card = 3 := by
      rw [card_insert_of_notMem, card_insert_of_notMem, card_singleton]
      · simp [hne.2.symm]
      · simp [P.u₀_ne_v₀, hne.1.symm]
    omega
  have hcut : cut (completeEdges V) {P.u₀} = {P.e₀} := by
    ext e
    induction e using Sym2.ind with
    | _ a b =>
      simp only [mem_cut, completeEdges, mem_filter, mem_univ, true_and, mem_singleton,
        Sym2.mk_isDiag_iff, e₀, Sym2.eq_iff]
      constructor
      · rintro ⟨hab, ⟨rfl, hb⟩ | ⟨rfl, ha⟩⟩
        · rcases hpair b with rfl | rfl
          · exact absurd rfl hb
          · exact Or.inl ⟨rfl, rfl⟩
        · rcases hpair a with rfl | rfl
          · exact absurd rfl ha
          · exact Or.inr ⟨rfl, rfl⟩
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact ⟨P.u₀_ne_v₀, Or.inl ⟨rfl, P.u₀_ne_v₀.symm⟩⟩
        · exact ⟨P.u₀_ne_v₀.symm, Or.inr ⟨rfl, P.u₀_ne_v₀.symm⟩⟩
  have hdeg := P.hx₀.1 P.u₀
  rw [hcut, sum_singleton, e₀] at hdeg
  linarith [P.hx₀_e₀]

theorem pos_u₀_eq : P.pos P.u₀ = ⟨0, by have := P.three_le_card; omega⟩ :=
  Fin.ext P.pos_u₀

theorem pos_v₀_eq : P.pos P.v₀ = ⟨Fintype.card V - 1, by have := P.three_le_card; omega⟩ :=
  Fin.ext P.pos_v₀

theorem pos_symm_zero : P.pos.symm ⟨0, by have := P.three_le_card; omega⟩ = P.u₀ := by
  rw [← P.pos_u₀_eq, Equiv.symm_apply_apply]

theorem pos_symm_last :
    P.pos.symm ⟨Fintype.card V - 1, by have := P.three_le_card; omega⟩ = P.v₀ := by
  rw [← P.pos_v₀_eq, Equiv.symm_apply_apply]

theorem mem_E₀ {e : Sym2 V} : e ∈ P.E₀ ↔ ¬ e.IsDiag ∧ P.x₀ e ≠ 0 := by
  simp [E₀, completeEdges]

theorem e₀_not_isDiag : ¬ P.e₀.IsDiag :=
  Sym2.mk_isDiag_iff.not.mpr P.u₀_ne_v₀

theorem e₀_mem_E₀ : P.e₀ ∈ P.E₀ :=
  P.mem_E₀.mpr ⟨P.e₀_not_isDiag, by rw [e₀, P.hx₀_e₀]; norm_num⟩

theorem mem_E {e : Sym2 V} : e ∈ P.E ↔ ¬ e.IsDiag ∧ P.x₀ e ≠ 0 ∧ e ≠ P.e₀ := by
  simp only [E, mem_erase, P.mem_E₀]; tauto

theorem e₀_not_mem_E : P.e₀ ∉ P.E := notMem_erase _ _

theorem E₀_eq_insert : P.E₀ = insert P.e₀ P.E :=
  (insert_erase P.e₀_mem_E₀).symm

theorem E_not_isDiag : ∀ e ∈ P.E, ¬ e.IsDiag :=
  fun _ he => (P.mem_E.mp he).1

theorem x_nonneg (e : Sym2 V) : 0 ≤ P.x e := by
  unfold x
  split_ifs
  · exact le_refl 0
  · exact P.hx₀.2.2.1 e

theorem x_eq_x₀_of_mem_E {e : Sym2 V} (he : e ∈ P.E) : P.x e = P.x₀ e := by
  unfold x
  simp only [(P.mem_E.mp he).2.2, ↓reduceIte]

theorem x_eq_zero_of_not_mem_E {e : Sym2 V} (he : e ∉ P.E) : P.x e = 0 := by
  unfold x
  split_ifs with h
  · rfl
  · by_cases hd : e.IsDiag
    · exact P.hx₀.2.2.2 e hd
    · by_contra hne
      exact he (P.mem_E.mpr ⟨hd, hne, h⟩)

theorem sum_cut_E_eq_completeEdges {S : Finset V} (hu : P.u₀ ∉ S) (hv : P.v₀ ∉ S) :
    ∑ e ∈ cut P.E S, P.x e = ∑ e ∈ cut (completeEdges V) S, P.x₀ e := by
  have hsub : cut P.E S ⊆ cut (completeEdges V) S := by
    intro e he
    induction e using Sym2.ind with
    | _ a b =>
      rw [mem_cut] at he ⊢
      exact ⟨mem_filter.mpr ⟨mem_univ _, P.E_not_isDiag _ he.1⟩, he.2⟩
  rw [← sum_subset hsub]
  · refine sum_congr rfl fun e he => P.x_eq_x₀_of_mem_E (cut_subset _ _ he)
  · intro e he hnot
    induction e using Sym2.ind with
    | _ a b =>
      rw [mem_cut] at he hnot
      have hne_e₀ : s(a, b) ≠ P.e₀ := by
        intro h
        rw [e₀, Sym2.eq_iff] at h
        rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases he.2 with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
          first | exact hu h1 | exact hv h1
      have hnd : ¬ (s(a, b) : Sym2 V).IsDiag := (mem_filter.mp he.1).2
      by_contra h0
      exact hnot ⟨P.mem_E.mpr ⟨hnd, h0, hne_e₀⟩, he.2⟩

/-- `G = (V, E, x)` as a `WeightedGraph V`. -/
@[expose] noncomputable def graphX : WeightedGraph V where
  E := P.E
  x := P.x
  u₀ := P.u₀
  v₀ := P.v₀
  not_isDiag := P.E_not_isDiag
  x_nonneg := fun e _ => P.x_nonneg e
  two_le_cut := fun S hne huniv hu hv => by
    rw [P.sum_cut_E_eq_completeEdges hu hv]
    exact P.hx₀.2.1 S hne huniv

/-! ### Cycle edges `E*` and parity / interval characterization of `OPT(δ(S))` -/

theorem optEdge_not_isDiag (i : Fin (Fintype.card V)) : ¬ (P.optEdge i).IsDiag := by
  unfold optEdge
  rw [Sym2.mk_isDiag_iff]
  intro h
  have hinj := P.pos.symm.injective h
  have hval : i.val = (i.val + 1) % Fintype.card V := congrArg Fin.val hinj
  have h3 := P.three_le_card
  have hi := i.isLt
  by_cases hlast : i.val + 1 = Fintype.card V
  · rw [hlast, Nat.mod_self] at hval; omega
  · rw [Nat.mod_eq_of_lt (by omega)] at hval; omega

theorem Eopt_not_isDiag : ∀ e ∈ P.Eopt, ¬ e.IsDiag := by
  intro e he
  rcases mem_image.mp he with ⟨i, _, rfl⟩
  exact P.optEdge_not_isDiag i

theorem Ez_not_isDiag : ∀ e ∈ P.Ez, ¬ e.IsDiag := by
  intro e he
  rcases mem_union.mp he with h | h
  · exact P.E_not_isDiag e h
  · exact P.Eopt_not_isDiag e h

theorem optEdge_last :
    P.optEdge ⟨Fintype.card V - 1, by have := P.three_le_card; omega⟩ = P.e₀ := by
  have h3 := P.three_le_card
  have hmod : (Fintype.card V - 1 + 1) % Fintype.card V = 0 := by
    rw [Nat.sub_add_cancel (by omega), Nat.mod_self]
  unfold optEdge e₀
  have h1 : P.pos.symm ⟨Fintype.card V - 1, by omega⟩ = P.v₀ := P.pos_symm_last
  have h2 : P.pos.symm ⟨(Fintype.card V - 1 + 1) % Fintype.card V,
      Nat.mod_lt _ (Fintype.card_pos_iff.mpr ⟨P.u₀⟩)⟩ = P.u₀ := by
    convert P.pos_symm_zero using 2
    exact Fin.ext hmod
  rw [h1, h2, Sym2.eq_swap]

theorem e₀_mem_Eopt : P.e₀ ∈ P.Eopt := by
  rw [← P.optEdge_last]
  exact mem_image_of_mem _ (mem_univ _)

theorem optEdge_injective : Function.Injective P.optEdge := by
  intro i j hij
  unfold optEdge at hij
  rw [Sym2.eq_iff] at hij
  have h3 := P.three_le_card
  have hi := i.isLt
  have hj := j.isLt
  rcases hij with ⟨h1, _⟩ | ⟨h1, h2⟩
  · exact P.pos.symm.injective h1
  · have hv1 : i.val = (j.val + 1) % Fintype.card V := congrArg Fin.val (P.pos.symm.injective h1)
    have hv2 : (i.val + 1) % Fintype.card V = j.val := congrArg Fin.val (P.pos.symm.injective h2)
    by_cases h1last : j.val + 1 = Fintype.card V <;> by_cases h2last : i.val + 1 = Fintype.card V
    · rw [h1last, Nat.mod_self] at hv1; omega
    · rw [h1last, Nat.mod_self] at hv1
      rw [Nat.mod_eq_of_lt (by omega)] at hv2; omega
    · rw [Nat.mod_eq_of_lt (by omega)] at hv1
      rw [h2last, Nat.mod_self] at hv2; omega
    · rw [Nat.mod_eq_of_lt (by omega)] at hv1
      rw [Nat.mod_eq_of_lt (by omega)] at hv2; omega

theorem card_Eopt : P.Eopt.card = Fintype.card V := by
  rw [Eopt, card_image_of_injective _ P.optEdge_injective, card_univ, Fintype.card_fin]

/-! #### Counting entries and exits of a boolean indicator along `0, …, n - 1` -/

private theorem bool_entries_eq_exits (f : ℕ → Bool) (hf0 : f 0 = false) :
    ∀ m : ℕ,
      ((range m).filter fun k => f k = false ∧ f (k + 1) = true).card =
      ((range m).filter fun k => f k = true ∧ f (k + 1) = false).card +
        if f m = true then 1 else 0 := by
  intro m
  induction m with
  | zero => simp [hf0]
  | succ m ih =>
    rw [range_add_one, filter_insert, filter_insert]
    cases hm : f m <;> cases hm1 : f (m + 1) <;> simp [hm, hm1, ih]

private theorem bool_exists_entry {f : ℕ → Bool} (hf0 : f 0 = false) {k m : ℕ}
    (hk : k ≤ m) (hfk : f k = true) :
    ∃ j < m, f j = false ∧ f (j + 1) = true := by
  induction k with
  | zero => simp [hf0] at hfk
  | succ k ih =>
    cases h : f k
    · exact ⟨k, by omega, h, hfk⟩
    · exact ih (by omega) h

private theorem bool_interval_of_unique_transitions {f : ℕ → Bool} (hf0 : f 0 = false)
    {n a b : ℕ} (ha : a < n) (hb : b < n)
    (h_ent : ∀ j < n, (f j = false ∧ f (j + 1) = true) ↔ j = a)
    (h_ext : ∀ j < n, (f j = true ∧ f (j + 1) = false) ↔ j = b) :
    a < b ∧ ∀ k ≤ n, f k = true ↔ a + 1 ≤ k ∧ k < b + 1 := by
  have hfa : f a = false ∧ f (a + 1) = true := (h_ent a ha).mpr rfl
  have hfb : f b = true ∧ f (b + 1) = false := (h_ext b hb).mpr rfl
  have hfalse_le : ∀ k ≤ a, f k = false := by
    intro k hk
    induction k with
    | zero => exact hf0
    | succ k ih =>
      have hk' := ih (by omega)
      cases h : f (k + 1)
      · rfl
      · have heq := (h_ent k (by omega)).mp ⟨hk', h⟩
        omega
  have hab : a < b := by
    by_contra hle
    have := hfalse_le b (by omega)
    rw [this] at hfb
    exact Bool.false_ne_true hfb.1
  have htrue_mid : ∀ k, a + 1 ≤ k → k ≤ b → f k = true := by
    intro k hk1 hk2
    obtain ⟨d, rfl⟩ : ∃ d, k = a + 1 + d := ⟨k - (a + 1), by omega⟩
    induction d with
    | zero => simpa using hfa.2
    | succ d ih =>
      have hd := ih (by omega) (by omega)
      cases h : f (a + 1 + d + 1)
      · have heq := (h_ext (a + 1 + d) (by omega)).mp ⟨hd, h⟩
        omega
      · rfl
  have hfalse_ge : ∀ k, b + 1 ≤ k → k ≤ n → f k = false := by
    intro k hk1 hk2
    obtain ⟨d, rfl⟩ : ∃ d, k = b + 1 + d := ⟨k - (b + 1), by omega⟩
    induction d with
    | zero => simpa using hfb.2
    | succ d ih =>
      have hd := ih (by omega) (by omega)
      cases h : f (b + 1 + d + 1)
      · rfl
      · have heq := (h_ent (b + 1 + d) (by omega)).mp ⟨hd, h⟩
        omega
  refine ⟨hab, fun k hk => ⟨fun hfk => ?_, fun ⟨h1, h2⟩ => htrue_mid k h1 (by omega)⟩⟩
  by_contra hnot
  rcases le_or_gt k a with hle | hgt
  · rw [hfalse_le k hle] at hfk; exact Bool.false_ne_true hfk
  · have hge : b + 1 ≤ k := by omega
    rw [hfalse_ge k hge hk] at hfk; exact Bool.false_ne_true hfk

private def cutIndicator (S : Finset V) (k : ℕ) : Bool :=
  if h : k < Fintype.card V then decide (P.pos.symm ⟨k, h⟩ ∈ S) else false

private theorem cut_Eopt_card_eq_transitions {S : Finset V} (hu : P.u₀ ∉ S) (hv : P.v₀ ∉ S) :
    (cut P.Eopt S).card =
      ((range (Fintype.card V - 1)).filter fun k =>
        P.cutIndicator S k = false ∧ P.cutIndicator S (k + 1) = true).card +
      ((range (Fintype.card V - 1)).filter fun k =>
        P.cutIndicator S k = true ∧ P.cutIndicator S (k + 1) = false).card := by
  have h3 := P.three_le_card
  have hcut_eq : cut P.Eopt S =
      ((range (Fintype.card V - 1)).filter fun k =>
        P.cutIndicator S k ≠ P.cutIndicator S (k + 1)).attach.image
        fun ⟨k, hk⟩ => P.optEdge ⟨k, by have := mem_range.mp (mem_filter.mp hk).1; omega⟩ := by
    ext e
    simp only [mem_image, mem_attach, true_and, Subtype.exists]
    constructor
    · intro he
      have heOpt : e ∈ P.Eopt := cut_subset _ _ he
      rcases mem_image.mp heOpt with ⟨i, _, rfl⟩
      have hi : i.val < Fintype.card V := i.isLt
      have hne_last : i.val ≠ Fintype.card V - 1 := by
        intro hlast
        have hi_eq : i = ⟨Fintype.card V - 1, by omega⟩ := Fin.ext hlast
        rw [hi_eq, P.optEdge_last] at he
        rw [e₀, mem_cut] at he
        rcases he.2 with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact hu h1
        · exact hv h1
      refine ⟨i.val, mem_filter.mpr ⟨mem_range.mpr (by omega), ?_⟩, rfl⟩
      unfold optEdge at he
      rw [mem_cut] at he
      have hmod : (i.val + 1) % Fintype.card V = i.val + 1 := Nat.mod_eq_of_lt (by omega)
      have hpos1 : P.pos.symm ⟨(i.val + 1) % Fintype.card V,
          Nat.mod_lt _ (Fintype.card_pos_iff.mpr ⟨P.u₀⟩)⟩ =
          P.pos.symm ⟨i.val + 1, by omega⟩ := by congr 1; exact Fin.ext hmod
      rw [hpos1] at he
      have hi1 : i.val + 1 < Fintype.card V := by omega
      simp only [cutIndicator, hi, hi1, ↓reduceDIte]
      intro heq
      rcases he.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · simp [h1, h2] at heq
      · simp [h1, h2] at heq
    · rintro ⟨k, hk, rfl⟩
      have hklt : k < Fintype.card V - 1 := mem_range.mp (mem_filter.mp hk).1
      have hdiff := (mem_filter.mp hk).2
      have hk1 : k < Fintype.card V := by omega
      have hk2 : k + 1 < Fintype.card V := by omega
      simp only [cutIndicator, hk1, hk2, ↓reduceDIte] at hdiff
      unfold optEdge
      rw [mem_cut]
      refine ⟨mem_image_of_mem _ (mem_univ _), ?_⟩
      have hmod : (k + 1) % Fintype.card V = k + 1 := Nat.mod_eq_of_lt (by omega)
      have hpos1 : P.pos.symm ⟨(k + 1) % Fintype.card V,
          Nat.mod_lt _ (Fintype.card_pos_iff.mpr ⟨P.u₀⟩)⟩ =
          P.pos.symm ⟨k + 1, by omega⟩ := by congr 1; exact Fin.ext hmod
      rw [hpos1]
      by_cases h1 : P.pos.symm ⟨k, by omega⟩ ∈ S <;>
        by_cases h2 : P.pos.symm ⟨k + 1, by omega⟩ ∈ S <;> simp [h1, h2] at hdiff ⊢
  rw [hcut_eq, card_image_of_injective]
  · rw [card_attach]
    have hsplit :
        ((range (Fintype.card V - 1)).filter fun k =>
          P.cutIndicator S k ≠ P.cutIndicator S (k + 1)) =
        ((range (Fintype.card V - 1)).filter fun k =>
          P.cutIndicator S k = false ∧ P.cutIndicator S (k + 1) = true) ∪
        ((range (Fintype.card V - 1)).filter fun k =>
          P.cutIndicator S k = true ∧ P.cutIndicator S (k + 1) = false) := by
      ext k
      simp only [mem_filter, mem_union]
      cases P.cutIndicator S k <;> cases P.cutIndicator S (k + 1) <;> simp
    rw [hsplit, card_union_of_disjoint]
    rw [Finset.disjoint_left]
    intro k hk1 hk2
    have h1 := (mem_filter.mp hk1).2.1
    have h2 := (mem_filter.mp hk2).2.1
    rw [h1] at h2
    exact Bool.false_ne_true h2
  · intro ⟨a, ha⟩ ⟨b, hb⟩ hab
    have := P.optEdge_injective hab
    exact Subtype.ext (congrArg Fin.val this)

/-- For any `S ⊆ V` with `u₀, v₀ ∉ S`, the number of `OPT` edges crossing `S` is even. -/
theorem even_card_cut_Eopt {S : Finset V} (hu : P.u₀ ∉ S) (hv : P.v₀ ∉ S) :
    Even (cut P.Eopt S).card := by
  have h3 := P.three_le_card
  have hf0 : P.cutIndicator S 0 = false := by
    simp [cutIndicator, show 0 < Fintype.card V by omega, P.pos_symm_zero, hu]
  have hflast : P.cutIndicator S (Fintype.card V - 1) = false := by
    simp [cutIndicator, show Fintype.card V - 1 < Fintype.card V by omega, P.pos_symm_last, hv]
  have heq := bool_entries_eq_exits (P.cutIndicator S) hf0 (Fintype.card V - 1)
  rw [hflast] at heq
  simp only [Bool.false_eq_true, ↓reduceIte, add_zero] at heq
  rw [P.cut_Eopt_card_eq_transitions hu hv, heq]
  exact ⟨_, rfl⟩

/-- For any nonempty `S ⊆ V` with `u₀, v₀ ∉ S`, at least `2` edges of `OPT` cross `S`. -/
theorem two_le_card_cut_Eopt {S : Finset V} (hS : S.Nonempty) (hu : P.u₀ ∉ S) (hv : P.v₀ ∉ S) :
    2 ≤ (cut P.Eopt S).card := by
  have h3 := P.three_le_card
  have hf0 : P.cutIndicator S 0 = false := by
    simp [cutIndicator, show 0 < Fintype.card V by omega, P.pos_symm_zero, hu]
  have hflast : P.cutIndicator S (Fintype.card V - 1) = false := by
    simp [cutIndicator, show Fintype.card V - 1 < Fintype.card V by omega, P.pos_symm_last, hv]
  have heq := bool_entries_eq_exits (P.cutIndicator S) hf0 (Fintype.card V - 1)
  rw [hflast] at heq
  simp only [Bool.false_eq_true, ↓reduceIte, add_zero] at heq
  obtain ⟨w, hw⟩ := hS
  have hw_lt : (P.pos w).val ≤ Fintype.card V - 1 := by have := (P.pos w).isLt; omega
  have hfw : P.cutIndicator S (P.pos w).val = true := by
    simp [cutIndicator, (P.pos w).isLt, hw]
  obtain ⟨j, hjlt, hj0, hj1⟩ := bool_exists_entry hf0 hw_lt hfw
  have hpos : 0 < ((range (Fintype.card V - 1)).filter fun k =>
      P.cutIndicator S k = false ∧ P.cutIndicator S (k + 1) = true).card :=
    card_pos.mpr ⟨j, mem_filter.mpr ⟨mem_range.mpr hjlt, hj0, hj1⟩⟩
  rw [P.cut_Eopt_card_eq_transitions hu hv]
  omega

theorem mem_interval {a b : ℕ} {v : V} :
    v ∈ P.interval a b ↔ a ≤ (P.pos v).val ∧ (P.pos v).val < b := by
  simp [interval]

theorem u₀_not_mem_interval {a b : ℕ} (ha : 1 ≤ a) : P.u₀ ∉ P.interval a b := by
  rw [P.mem_interval, P.pos_u₀]; omega

theorem v₀_not_mem_interval {a b : ℕ} (hb : b ≤ Fintype.card V - 1) : P.v₀ ∉ P.interval a b := by
  rw [P.mem_interval, P.pos_v₀]; omega

theorem interval_nonempty {a b : ℕ} (hab : a < b) (hb : b ≤ Fintype.card V) :
    (P.interval a b).Nonempty :=
  ⟨P.pos.symm ⟨a, by omega⟩, P.mem_interval.mpr (by simp; omega)⟩

/-- The `OPT` edges crossing `interval a b` (`1 ≤ a < b ≤ |V| - 1`) are precisely the left and
right boundary edges `optEdge (a - 1)` and `optEdge (b - 1)`. -/
theorem cut_Eopt_interval {a b : ℕ} (ha : 1 ≤ a) (hab : a < b) (hb : b ≤ Fintype.card V - 1) :
    cut P.Eopt (P.interval a b) =
      {P.optEdge ⟨a - 1, by omega⟩, P.optEdge ⟨b - 1, by omega⟩} := by
  have h3 := P.three_le_card
  ext e
  constructor
  · intro he
    rcases mem_image.mp (cut_subset _ _ he) with ⟨i, _, rfl⟩
    have hi := i.isLt
    have hne_last : i.val ≠ Fintype.card V - 1 := by
      intro hlast
      have hi_eq : i = ⟨Fintype.card V - 1, by omega⟩ := Fin.ext hlast
      rw [hi_eq, P.optEdge_last, e₀, mem_cut] at he
      rcases he.2 with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact P.u₀_not_mem_interval ha h1
      · exact P.v₀_not_mem_interval hb h1
    unfold optEdge at he
    rw [mem_cut] at he
    have hmod : (i.val + 1) % Fintype.card V = i.val + 1 := Nat.mod_eq_of_lt (by omega)
    have hpos1 : P.pos.symm ⟨(i.val + 1) % Fintype.card V,
        Nat.mod_lt _ (Fintype.card_pos_iff.mpr ⟨P.u₀⟩)⟩ =
        P.pos.symm ⟨i.val + 1, by omega⟩ := by congr 1; exact Fin.ext hmod
    rw [hpos1] at he
    simp only [P.mem_interval, Equiv.apply_symm_apply] at he
    simp only [mem_insert, mem_singleton]
    rcases he.2 with ⟨⟨h1, h2⟩, hnot⟩ | ⟨⟨h1, h2⟩, hnot⟩
    · right; congr 1; apply Fin.ext; dsimp; omega
    · left; congr 1; apply Fin.ext; dsimp; omega
  · intro he
    simp only [mem_insert, mem_singleton] at he
    rcases he with rfl | rfl
    · unfold optEdge
      rw [mem_cut]
      refine ⟨mem_image_of_mem _ (mem_univ _), Or.inr ?_⟩
      have hmod : (a - 1 + 1) % Fintype.card V = a := by
        rw [Nat.sub_add_cancel ha, Nat.mod_eq_of_lt (by omega)]
      simp only [P.mem_interval, Equiv.apply_symm_apply, hmod]
      omega
    · unfold optEdge
      rw [mem_cut]
      refine ⟨mem_image_of_mem _ (mem_univ _), Or.inl ?_⟩
      have hmod : (b - 1 + 1) % Fintype.card V = b := by
        rw [Nat.sub_add_cancel (by omega), Nat.mod_eq_of_lt (by omega)]
      simp only [P.mem_interval, Equiv.apply_symm_apply, hmod]
      omega

theorem card_cut_Eopt_interval {a b : ℕ} (ha : 1 ≤ a) (hab : a < b)
    (hb : b ≤ Fintype.card V - 1) :
    (cut P.Eopt (P.interval a b)).card = 2 := by
  rw [P.cut_Eopt_interval ha hab hb, card_pair]
  intro h
  have := congrArg Fin.val (P.optEdge_injective h)
  dsimp at this
  omega

/-- A set `S` avoiding `u₀, v₀` has `OPT(δ(S)) = 2` iff `S` is a nonempty contiguous interval
along `OPT`. -/
theorem card_cut_Eopt_eq_two_iff {S : Finset V} (hu : P.u₀ ∉ S) (hv : P.v₀ ∉ S) :
    (cut P.Eopt S).card = 2 ↔ P.IsOptInterval S := by
  constructor
  · intro hcard
    have h3 := P.three_le_card
    have hf0 : P.cutIndicator S 0 = false := by
      simp [cutIndicator, show 0 < Fintype.card V by omega, P.pos_symm_zero, hu]
    have hflast : P.cutIndicator S (Fintype.card V - 1) = false := by
      simp [cutIndicator, show Fintype.card V - 1 < Fintype.card V by omega, P.pos_symm_last, hv]
    have heq := bool_entries_eq_exits (P.cutIndicator S) hf0 (Fintype.card V - 1)
    rw [hflast] at heq
    simp only [Bool.false_eq_true, ↓reduceIte, add_zero] at heq
    rw [P.cut_Eopt_card_eq_transitions hu hv] at hcard
    have h1 : ((range (Fintype.card V - 1)).filter fun k =>
        P.cutIndicator S k = false ∧ P.cutIndicator S (k + 1) = true).card = 1 := by omega
    have h2 : ((range (Fintype.card V - 1)).filter fun k =>
        P.cutIndicator S k = true ∧ P.cutIndicator S (k + 1) = false).card = 1 := by omega
    obtain ⟨a, ha_eq⟩ := card_eq_one.mp h1
    obtain ⟨b, hb_eq⟩ := card_eq_one.mp h2
    have ha_mem : a ∈ (range (Fintype.card V - 1)).filter fun k =>
        P.cutIndicator S k = false ∧ P.cutIndicator S (k + 1) = true := by
      rw [ha_eq]; exact mem_singleton_self a
    have hb_mem : b ∈ (range (Fintype.card V - 1)).filter fun k =>
        P.cutIndicator S k = true ∧ P.cutIndicator S (k + 1) = false := by
      rw [hb_eq]; exact mem_singleton_self b
    have h_ent : ∀ j < Fintype.card V - 1,
        (P.cutIndicator S j = false ∧ P.cutIndicator S (j + 1) = true) ↔ j = a := by
      intro j hj
      have := (Finset.ext_iff.mp ha_eq j)
      simpa [mem_filter, mem_range, hj] using this
    have h_ext : ∀ j < Fintype.card V - 1,
        (P.cutIndicator S j = true ∧ P.cutIndicator S (j + 1) = false) ↔ j = b := by
      intro j hj
      have := (Finset.ext_iff.mp hb_eq j)
      simpa [mem_filter, mem_range, hj] using this
    obtain ⟨hab, hchar⟩ := bool_interval_of_unique_transitions hf0
      (mem_range.mp (mem_filter.mp ha_mem).1) (mem_range.mp (mem_filter.mp hb_mem).1) h_ent h_ext
    refine ⟨a + 1, b + 1, by omega, by omega,
      by have := mem_range.mp (mem_filter.mp hb_mem).1; omega, ?_⟩
    ext v
    rw [P.mem_interval]
    have hvlt : (P.pos v).val ≤ Fintype.card V - 1 := by have := (P.pos v).isLt; omega
    have hiff := hchar (P.pos v).val hvlt
    simpa [cutIndicator, (P.pos v).isLt] using hiff
  · rintro ⟨a, b, ha, hab, hb, rfl⟩
    exact P.card_cut_Eopt_interval ha hab hb

/-! ### `z = (x + OPT) / 2` and near minimum cuts of `z` -/

theorem sum_cut_z_eq (S : Finset V) :
    ∑ e ∈ cut P.Ez S, P.z e =
      (∑ e ∈ cut P.E S, P.x e + ((cut P.Eopt S).card : ℝ)) / 2 := by
  have hz_sum : ∑ e ∈ cut P.Ez S, P.z e =
      (∑ e ∈ cut P.Ez S, P.x e + ∑ e ∈ cut P.Ez S, P.optVec e) / 2 := by
    simp only [z, div_eq_mul_inv, ← sum_mul, sum_add_distrib]
  rw [hz_sum]
  have hsubE : cut P.E S ⊆ cut P.Ez S := by
    intro e he; induction e using Sym2.ind with | _ a b =>
      rw [mem_cut] at he ⊢; exact ⟨mem_union_left _ he.1, he.2⟩
  have hsubO : cut P.Eopt S ⊆ cut P.Ez S := by
    intro e he; induction e using Sym2.ind with | _ a b =>
      rw [mem_cut] at he ⊢; exact ⟨mem_union_right _ he.1, he.2⟩
  have hx_eq : ∑ e ∈ cut P.Ez S, P.x e = ∑ e ∈ cut P.E S, P.x e := by
    rw [← sum_subset hsubE]
    intro e he hnot
    induction e using Sym2.ind with | _ a b =>
      rw [mem_cut] at he hnot
      exact P.x_eq_zero_of_not_mem_E fun hmem => hnot ⟨hmem, he.2⟩
  have ho_eq : ∑ e ∈ cut P.Ez S, P.optVec e = ((cut P.Eopt S).card : ℝ) := by
    rw [← sum_subset hsubO]
    · trans ∑ _e ∈ cut P.Eopt S, (1 : ℝ)
      · refine sum_congr rfl fun e he => ?_
        simp only [optVec, cut_subset _ _ he, ↓reduceIte]
      · simp
    · intro e he hnot
      induction e using Sym2.ind with | _ a b =>
        rw [mem_cut] at he hnot
        unfold optVec
        have hnot' : s(a, b) ∉ P.Eopt := fun hmem => hnot ⟨hmem, he.2⟩
        simp only [hnot', ↓reduceIte]
  rw [hx_eq, ho_eq]

/-- `G = (V, E ∪ E*, z)` as a `WeightedGraph V`. -/
@[expose] noncomputable def graphZ : WeightedGraph V where
  E := P.Ez
  x := P.z
  u₀ := P.u₀
  v₀ := P.v₀
  not_isDiag := P.Ez_not_isDiag
  x_nonneg := fun e _ => by
    unfold z optVec
    have := P.x_nonneg e
    split_ifs <;> linarith
  two_le_cut := fun S hne huniv hu hv => by
    rw [P.sum_cut_z_eq S]
    have hx2 : 2 ≤ ∑ e ∈ cut P.E S, P.x e := P.graphX.two_le_cut S hne huniv hu hv
    have ho2 : (2 : ℝ) ≤ ((cut P.Eopt S).card : ℝ) := by
      exact_mod_cast P.two_le_card_cut_Eopt hne hu hv
    linarith

/-- Every `η`-near min cut of `z` (avoiding `u₀, v₀`) is a `2η`-near min cut of `x`
(`polygons.tex:13`). -/
theorem isNearMinCut_x_of_isZNearMinCut {η : ℝ} {S : Finset V} (hS : P.IsZNearMinCut η S) :
    IsNearMinCut P.E P.x (2 * η) S := by
  obtain ⟨hne, hu, hv, hz⟩ := hS
  unfold IsNearMinCut at hz ⊢
  rw [P.sum_cut_z_eq S] at hz
  have ho2 : (2 : ℝ) ≤ ((cut P.Eopt S).card : ℝ) := by
    exact_mod_cast P.two_le_card_cut_Eopt hne hu hv
  linarith

/-- For `η < 1`, every nonempty `η`-near min cut of `z` avoiding `u₀, v₀` crosses `OPT`
exactly twice (`overview.tex:153`, `polygons.tex:13`). -/
theorem card_cut_Eopt_eq_two_of_isZNearMinCut {η : ℝ} (hη : η < 1) {S : Finset V}
    (hS : P.IsZNearMinCut η S) :
    (cut P.Eopt S).card = 2 := by
  obtain ⟨hne, hu, hv, hz⟩ := hS
  unfold IsNearMinCut at hz
  rw [P.sum_cut_z_eq S] at hz
  have hx2 : 2 ≤ ∑ e ∈ cut P.E S, P.x e := P.graphX.two_le_cut' hne hu hv
  have ho_lt : ((cut P.Eopt S).card : ℝ) < 4 := by linarith
  have ho_lt_nat : (cut P.Eopt S).card < 4 := by exact_mod_cast ho_lt
  have ho_ge : 2 ≤ (cut P.Eopt S).card := P.two_le_card_cut_Eopt hne hu hv
  obtain ⟨k, hk⟩ := P.even_card_cut_Eopt hu hv
  omega

/-- For `η < 1`, every nonempty `η`-near min cut of `z` avoiding `u₀, v₀` is a contiguous
interval along `OPT` (`polygons.tex:13`). -/
theorem isOptInterval_of_isZNearMinCut {η : ℝ} (hη : η < 1) {S : Finset V}
    (hS : P.IsZNearMinCut η S) :
    P.IsOptInterval S :=
  (P.card_cut_Eopt_eq_two_iff hS.2.1 hS.2.2.1).mp
    (P.card_cut_Eopt_eq_two_of_isZNearMinCut hη hS)

/-! ### Interval endpoints and crossing arithmetic (Definition 4.1) -/

theorem leftEnd_interval {a b : ℕ} (hab : a < b) (hb : b ≤ Fintype.card V) :
    P.leftEnd (P.interval a b) = a := by
  have hne : (P.interval a b).Nonempty := P.interval_nonempty hab hb
  unfold leftEnd
  simp only [hne, ↓reduceDIte]
  apply le_antisymm
  · exact min'_le _ a (mem_image.mpr ⟨P.pos.symm ⟨a, by omega⟩,
      P.mem_interval.mpr (by simp; omega), by simp⟩)
  · rw [le_min'_iff]
    intro y hy
    rcases mem_image.mp hy with ⟨v, hv, rfl⟩
    exact (P.mem_interval.mp hv).1

theorem rightEnd_interval {a b : ℕ} (hab : a < b) (hb : b ≤ Fintype.card V) :
    P.rightEnd (P.interval a b) = b := by
  have hne : (P.interval a b).Nonempty := P.interval_nonempty hab hb
  unfold rightEnd
  simp only [hne, ↓reduceDIte]
  have hmax : ((P.interval a b).image fun v => (P.pos v).val).max' (hne.image _) = b - 1 := by
    apply le_antisymm
    · rw [max'_le_iff]
      intro y hy
      rcases mem_image.mp hy with ⟨v, hv, rfl⟩
      have := (P.mem_interval.mp hv).2
      omega
    · exact le_max' _ (b - 1) (mem_image.mpr ⟨P.pos.symm ⟨b - 1, by omega⟩,
        P.mem_interval.mpr (by simp; omega), by simp⟩)
  rw [hmax]
  omega

theorem eq_interval_leftEnd_rightEnd {S : Finset V} (hS : P.IsOptInterval S) :
    1 ≤ P.leftEnd S ∧ P.leftEnd S < P.rightEnd S ∧ P.rightEnd S ≤ Fintype.card V - 1 ∧
      S = P.interval (P.leftEnd S) (P.rightEnd S) := by
  rcases hS with ⟨a, b, ha, hab, hb, rfl⟩
  have hb' : b ≤ Fintype.card V := by omega
  rw [P.leftEnd_interval hab hb', P.rightEnd_interval hab hb']
  exact ⟨ha, hab, hb, rfl⟩

theorem interval_subset_iff {a b c d : ℕ} (hab : a < b) (hb : b ≤ Fintype.card V) :
    P.interval a b ⊆ P.interval c d ↔ c ≤ a ∧ b ≤ d := by
  constructor
  · intro hsub
    have h1 : P.pos.symm ⟨a, by omega⟩ ∈ P.interval c d :=
      hsub (P.mem_interval.mpr (by simp; omega))
    have h2 : P.pos.symm ⟨b - 1, by omega⟩ ∈ P.interval c d :=
      hsub (P.mem_interval.mpr (by simp; omega))
    rw [P.mem_interval, Equiv.apply_symm_apply] at h1 h2
    dsimp at h1 h2
    omega
  · rintro ⟨hca, hbd⟩ v hv
    rw [P.mem_interval] at hv ⊢
    omega

theorem interval_disjoint_iff {a b c d : ℕ} (hb : b ≤ Fintype.card V) :
    Disjoint (P.interval a b) (P.interval c d) ↔ b ≤ c ∨ d ≤ a ∨ b ≤ a ∨ d ≤ c := by
  constructor
  · intro hdisj
    by_contra h
    push Not at h
    rcases h with ⟨h1, h2, h3, h4⟩
    let k := max a c
    have hk : k < Fintype.card V := by omega
    have hmem1 : P.pos.symm ⟨k, hk⟩ ∈ P.interval a b :=
      P.mem_interval.mpr (by simp [k]; omega)
    have hmem2 : P.pos.symm ⟨k, hk⟩ ∈ P.interval c d :=
      P.mem_interval.mpr (by simp [k]; omega)
    exact Finset.disjoint_left.mp hdisj hmem1 hmem2
  · intro h
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    rw [P.mem_interval] at hv1 hv2
    omega

theorem interval_crosses_iff {a b c d : ℕ} (ha : 1 ≤ a) (hab : a < b)
    (hb : b ≤ Fintype.card V - 1) (hc : 1 ≤ c) (hcd : c < d) (hd : d ≤ Fintype.card V - 1) :
    Crosses (P.interval a b) (P.interval c d) ↔
      (a < c ∧ c < b ∧ b < d) ∨ (c < a ∧ a < d ∧ d < b) := by
  have h3 := P.three_le_card
  constructor
  · rintro ⟨⟨v₁, hv₁⟩, ⟨v₂, hv₂⟩, ⟨v₃, hv₃⟩, _⟩
    rw [mem_inter, P.mem_interval, P.mem_interval] at hv₁
    rw [mem_sdiff, P.mem_interval, P.mem_interval] at hv₂ hv₃
    omega
  · intro h
    refine ⟨?_, ?_, ?_, ⟨P.u₀, mem_compl.mpr fun hu => ?_⟩⟩
    · refine ⟨P.pos.symm ⟨max a c, by omega⟩, mem_inter.mpr ⟨?_, ?_⟩⟩ <;>
        rw [P.mem_interval, Equiv.apply_symm_apply] <;> dsimp <;> omega
    · rcases h with ⟨h1, h2, h3'⟩ | ⟨h1, h2, h3'⟩
      · refine ⟨P.pos.symm ⟨a, by omega⟩, mem_sdiff.mpr ⟨?_, ?_⟩⟩ <;>
          rw [P.mem_interval, Equiv.apply_symm_apply] <;> dsimp <;> omega
      · refine ⟨P.pos.symm ⟨d, by omega⟩, mem_sdiff.mpr ⟨?_, ?_⟩⟩ <;>
          rw [P.mem_interval, Equiv.apply_symm_apply] <;> dsimp <;> omega
    · rcases h with ⟨h1, h2, h3'⟩ | ⟨h1, h2, h3'⟩
      · refine ⟨P.pos.symm ⟨b, by omega⟩, mem_sdiff.mpr ⟨?_, ?_⟩⟩ <;>
          rw [P.mem_interval, Equiv.apply_symm_apply] <;> dsimp <;> omega
      · refine ⟨P.pos.symm ⟨c, by omega⟩, mem_sdiff.mpr ⟨?_, ?_⟩⟩ <;>
          rw [P.mem_interval, Equiv.apply_symm_apply] <;> dsimp <;> omega
    · rcases mem_union.mp hu with h1 | h1
      · exact P.u₀_not_mem_interval ha h1
      · exact P.u₀_not_mem_interval hc h1

theorem interval_crossesOnLeft_iff {a b c d : ℕ} (ha : 1 ≤ a) (hab : a < b)
    (hb : b ≤ Fintype.card V - 1) (hc : 1 ≤ c) (hcd : c < d) (hd : d ≤ Fintype.card V - 1) :
    P.CrossesOnLeft (P.interval a b) (P.interval c d) ↔ a < c ∧ c < b ∧ b < d := by
  unfold CrossesOnLeft
  rw [P.interval_crosses_iff ha hab hb hc hcd hd,
    P.leftEnd_interval hab (by omega), P.leftEnd_interval hcd (by omega)]
  omega

theorem interval_crossesOnRight_iff {a b c d : ℕ} (ha : 1 ≤ a) (hab : a < b)
    (hb : b ≤ Fintype.card V - 1) (hc : 1 ≤ c) (hcd : c < d) (hd : d ≤ Fintype.card V - 1) :
    P.CrossesOnRight (P.interval a b) (P.interval c d) ↔ c < a ∧ a < d ∧ d < b := by
  unfold CrossesOnRight
  rw [P.interval_crosses_iff ha hab hb hc hcd hd,
    P.leftEnd_interval hab (by omega), P.leftEnd_interval hcd (by omega)]
  omega

theorem crossesOnRight_iff_crossesOnLeft_symm {S S' : Finset V} :
    P.CrossesOnRight S S' ↔ P.CrossesOnLeft S' S := by
  unfold CrossesOnRight CrossesOnLeft
  exact ⟨fun ⟨h, hlt⟩ => ⟨h.symm, hlt⟩, fun ⟨h, hlt⟩ => ⟨h.symm, hlt⟩⟩

theorem crosses_iff_crossesOnLeft_or_right {S S' : Finset V}
    (hS : P.IsOptInterval S) (hS' : P.IsOptInterval S') :
    Crosses S S' ↔ P.CrossesOnLeft S S' ∨ P.CrossesOnRight S S' := by
  rcases hS with ⟨a, b, ha, hab, hb, rfl⟩
  rcases hS' with ⟨c, d, hc, hcd, hd, rfl⟩
  rw [P.interval_crosses_iff ha hab hb hc hcd hd,
    P.interval_crossesOnLeft_iff ha hab hb hc hcd hd,
    P.interval_crossesOnRight_iff ha hab hb hc hcd hd]

theorem not_crossesOnLeft_and_right {S S' : Finset V} :
    ¬ (P.CrossesOnLeft S S' ∧ P.CrossesOnRight S S') := by
  rintro ⟨⟨_, h1⟩, ⟨_, h2⟩⟩
  omega

/-- Existence check: `PolygonSetting (Fin 3)` is inhabited (the 3-cycle with unit weights). -/
theorem exists_polygonSetting_fin3 : Nonempty (PolygonSetting (Fin 3)) := by
  have hsum : ∀ S : Finset (Fin 3),
      ∑ e ∈ cut (completeEdges (Fin 3)) S, (if e.IsDiag then (0 : ℝ) else 1) =
        ((cut (completeEdges (Fin 3)) S).card : ℝ) := by
    intro S
    trans ∑ _e ∈ cut (completeEdges (Fin 3)) S, (1 : ℝ)
    · refine sum_congr rfl fun e he => ?_
      have hnd : ¬ e.IsDiag := (mem_filter.mp (cut_subset _ _ he)).2
      simp only [hnd, ↓reduceIte]
    · simp
  have hdeg : ∀ v : Fin 3, (cut (completeEdges (Fin 3)) {v}).card = 2 := by decide
  have hcut : ∀ S : Finset (Fin 3), S.Nonempty → S ≠ univ →
      2 ≤ (cut (completeEdges (Fin 3)) S).card := by decide
  refine ⟨⟨fun e => if e.IsDiag then 0 else 1, 0, 2, ?_, ?_, Equiv.refl _, rfl, rfl⟩⟩
  · refine ⟨?_, ?_, ?_, ?_⟩
    · intro v; rw [hsum, hdeg]; norm_num
    · intro S hne huniv; rw [hsum]; exact_mod_cast hcut S hne huniv
    · intro e; dsimp only; split_ifs <;> norm_num
    · intro e h; simp [h]
  · have hnd : ¬ (s((0 : Fin 3), 2)).IsDiag := by decide
    simp [hnd]

end PolygonSetting

end -- public section

end MetricTSP
