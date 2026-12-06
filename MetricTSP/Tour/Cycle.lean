module

public import MetricTSP.Tour.Instance
public import MetricTSP.Prelim.Polyhedral
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.Perm.Basic
import Mathlib.Data.List.OfFn
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith

/-!
# Hamiltonian cycles, Held–Karp feasibility, and TSP tours

This file establishes the combinatorial properties of Hamiltonian cycles (`cycleEdges`,
`IsHamiltonianCycle`), proves that the Held–Karp relaxation is a lower bound on the cost of every
Hamiltonian cycle ([DFJ59, HK70]), and connects `IsTour`/`tourCost`/`optCost` on `Fin n` (for
`3 ≤ n`) to `IsHamiltonianCycle` and `symCost`.

Main results:
* `cycleEdges_subset_completeEdges`, `card_cycleEdges`, `degreeIn_cycleEdges`: for `3 ≤ n`,
  `cycleEdges σ` consists of `n` non-loop edges and is `2`-regular.
* `even_card_cut_cycleEdges`, `two_le_card_cut_cycleEdges` (and the `IsHamiltonianCycle`
  versions): every nonempty proper cut `S` meets a Hamiltonian cycle in an even number of edges,
  and at least `2`.
* `isHeldKarpFeasible_cycleIndicator`, `lpCost_le_of_isHamiltonianCycle`: the indicator vector of
  a Hamiltonian cycle is feasible for the Held–Karp relaxation, so any Held–Karp optimal solution
  has LP cost at most the cost of any Hamiltonian cycle.
* `tourEquiv`, `equivToTour`, `sum_symCost_cycleEdges_tourEquiv`: for `3 ≤ n` and symmetric `c`,
  tours `IsTour n t` correspond bijectively (up to cycle equivalence) to Hamiltonian cycles on
  `Fin n`, preserving cost.
* `optCost_le_of_isHamiltonianCycle`, `exists_hamiltonianCycle_eq_optCost`, `lpCost_le_optCost`:
  for `3 ≤ n` and symmetric `c`, `optCost c` is the minimum cost of a Hamiltonian cycle on `Fin n`,
  attained by some Hamiltonian cycle, and bounded below by the Held–Karp LP optimum.
-/

@[expose] public section

namespace MetricTSP

open Finset

/-! ## Helpers on cuts and degrees -/

section CutDegree

variable {V : Type*} [DecidableEq V]

/-- For a loopless edge set `E`, the cut `δ({v})` consists of the edges of `E` incident to `v`. -/
theorem cut_singleton_eq_filter {E : Finset (Sym2 V)} (hE : ∀ e ∈ E, ¬ e.IsDiag) (v : V) :
    cut E {v} = E.filter fun e => v ∈ e := by
  ext e
  induction e using Sym2.ind with
  | _ a b =>
    simp only [mem_cut, mem_singleton, mem_filter, Sym2.mem_iff]
    constructor
    · rintro ⟨he, (⟨rfl, _⟩ | ⟨rfl, _⟩)⟩
      · exact ⟨he, Or.inl rfl⟩
      · exact ⟨he, Or.inr rfl⟩
    · rintro ⟨he, h | h⟩
      · subst h
        have hab : v ≠ b := fun heq => hE _ he (by rw [heq]; exact Sym2.mk_isDiag_iff.mpr rfl)
        exact ⟨he, Or.inl ⟨rfl, hab.symm⟩⟩
      · subst h
        have hab : a ≠ v := fun heq => hE _ he (by rw [heq]; exact Sym2.mk_isDiag_iff.mpr rfl)
        exact ⟨he, Or.inr ⟨rfl, hab⟩⟩

/-- Intersecting `cut E₁ S` with `E₂` gives `cut (E₁ ∩ E₂) S`. -/
theorem cut_inter_eq_cut_inter (E₁ E₂ : Finset (Sym2 V)) (S : Finset V) :
    cut E₁ S ∩ E₂ = cut (E₁ ∩ E₂) S := by
  ext e
  induction e using Sym2.ind with
  | _ a b =>
    simp only [mem_inter, mem_cut]
    tauto

/-- If `E ⊆ completeEdges V`, then `cut (completeEdges V) S ∩ E = cut E S`. -/
theorem cut_completeEdges_inter [Fintype V] {E : Finset (Sym2 V)} (hE : E ⊆ completeEdges V)
    (S : Finset V) :
    cut (completeEdges V) S ∩ E = cut E S := by
  rw [cut_inter_eq_cut_inter, inter_eq_right.mpr hE]

end CutDegree

/-! ## Properties of `finRotate` and `cycleEdges` -/

section CycleEdges

private theorem finRotate_val_eq {n : ℕ} (hn : 0 < n) (i : Fin n) :
    (finRotate n i).val = (i.val + 1) % n := by
  cases n with
  | zero => omega
  | succ m =>
    rw [coe_finRotate]
    by_cases h : i = Fin.last m
    · subst h; simp
    · have hi : i.val < m := Fin.val_lt_last h
      simp [h, Nat.mod_eq_of_lt (show i.val + 1 < m + 1 by omega)]

private theorem finRotate_ne_self {n : ℕ} (hn : 2 ≤ n) (i : Fin n) :
    finRotate n i ≠ i := by
  intro h
  have hv := congrArg Fin.val h
  rw [finRotate_val_eq (by omega)] at hv
  have hi := i.isLt
  by_cases h1 : i.val + 1 < n
  · rw [Nat.mod_eq_of_lt h1] at hv; omega
  · have : i.val + 1 = n := by omega
    rw [this, Nat.mod_self] at hv; omega

private theorem finRotate_finRotate_ne_self {n : ℕ} (hn : 3 ≤ n) (i : Fin n) :
    finRotate n (finRotate n i) ≠ i := by
  intro h
  have hv := congrArg Fin.val h
  rw [finRotate_val_eq (by omega), finRotate_val_eq (by omega)] at hv
  have hmod : ((i.val + 1) % n + 1) % n = (i.val + 2) % n := by
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  rw [hmod] at hv
  have hi := i.isLt
  by_cases h1 : i.val + 2 < n
  · rw [Nat.mod_eq_of_lt h1] at hv; omega
  · have h2 : i.val + 2 - n < n := by omega
    have : (i.val + 2) % n = i.val + 2 - n := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt h2]
    rw [this] at hv; omega

private theorem finRotate_iterate_val {n : ℕ} (hn : 0 < n) (a : Fin n) (k : ℕ) :
    ((finRotate n)^[k] a).val = (a.val + k) % n := by
  induction k with
  | zero => simp [Nat.mod_eq_of_lt a.isLt]
  | succ k ih =>
    rw [Function.iterate_succ_apply', finRotate_val_eq hn, ih]
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]

variable {V : Type*}

/-- For `3 ≤ n`, the map `i ↦ s(σ i, σ (finRotate n i))` is injective. -/
theorem cycleEdge_injective {n : ℕ} (hn : 3 ≤ n) (σ : Fin n ≃ V) :
    Function.Injective (fun i : Fin n => s(σ i, σ (finRotate n i))) := by
  intro i j h
  rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, h2⟩
  · exact σ.injective h1
  · have hi : i = finRotate n j := σ.injective h1
    have hj : finRotate n i = j := σ.injective h2
    rw [hi] at hj
    exact absurd hj (finRotate_finRotate_ne_self hn j)

/-- For `2 ≤ n`, every edge of `cycleEdges σ` is non-diagonal. -/
theorem cycleEdges_not_isDiag [DecidableEq V] {n : ℕ} (hn : 2 ≤ n) (σ : Fin n ≃ V)
    {e : Sym2 V} (he : e ∈ cycleEdges σ) : ¬ e.IsDiag := by
  rcases mem_image.mp he with ⟨i, -, rfl⟩
  rw [Sym2.mk_isDiag_iff]
  intro h
  exact finRotate_ne_self hn i (σ.injective h).symm

/-- For `2 ≤ n`, `cycleEdges σ ⊆ completeEdges V`. -/
theorem cycleEdges_subset_completeEdges [Fintype V] [DecidableEq V] {n : ℕ} (hn : 2 ≤ n)
    (σ : Fin n ≃ V) :
    cycleEdges σ ⊆ completeEdges V := fun _ he =>
  mem_completeEdges.mpr (cycleEdges_not_isDiag hn σ he)

/-- For `3 ≤ n`, `cycleEdges σ` has exactly `n` edges. -/
theorem card_cycleEdges [DecidableEq V] {n : ℕ} (hn : 3 ≤ n) (σ : Fin n ≃ V) :
    (cycleEdges σ).card = n := by
  rw [cycleEdges, card_image_of_injective _ (cycleEdge_injective hn σ), card_univ, Fintype.card_fin]

/-- For `3 ≤ n`, every vertex has degree `2` in `cycleEdges σ`. -/
theorem degreeIn_cycleEdges [DecidableEq V] {n : ℕ} (hn : 3 ≤ n) (σ : Fin n ≃ V) (v : V) :
    degreeIn (cycleEdges σ) v = 2 := by
  obtain ⟨k, rfl⟩ := σ.surjective v
  set f : Fin n → Sym2 V := fun i => s(σ i, σ (finRotate n i))
  have hfilt : (cycleEdges σ).filter (fun e => σ k ∈ e) =
      {f k, f ((finRotate n).symm k)} := by
    ext e
    simp only [mem_filter, cycleEdges, mem_image, mem_univ, true_and, mem_insert, mem_singleton]
    constructor
    · rintro ⟨⟨i, rfl⟩, hk⟩
      rcases Sym2.mem_iff.mp hk with h1 | h2
      · left; rw [σ.injective h1]
      · right
        have hi : finRotate n i = k := (σ.injective h2).symm
        have : i = (finRotate n).symm k := by rw [← hi, Equiv.symm_apply_apply]
        rw [this]
    · rintro (rfl | rfl)
      · exact ⟨⟨k, rfl⟩, Sym2.mem_mk_left _ _⟩
      · refine ⟨⟨(finRotate n).symm k, rfl⟩, ?_⟩
        dsimp only [f]
        rw [Equiv.apply_symm_apply]
        exact Sym2.mem_mk_right _ _
  have hne : f k ≠ f ((finRotate n).symm k) := by
    intro h
    have hk := cycleEdge_injective hn σ h
    exact finRotate_ne_self (by omega) ((finRotate n).symm k)
      (by rw [Equiv.apply_symm_apply]; exact hk)
  rw [degreeIn, hfilt, card_pair hne]

/-- The cut of `cycleEdges σ` across `S` is the image of the indices where membership in `S`
changes across one step of `finRotate n`. -/
private theorem cut_cycleEdges_eq_image [DecidableEq V] {n : ℕ} (σ : Fin n ≃ V) (S : Finset V) :
    cut (cycleEdges σ) S =
      ((univ.filter fun i : Fin n => σ i ∈ S ∧ σ (finRotate n i) ∉ S) ∪
       (univ.filter fun i : Fin n => σ i ∉ S ∧ σ (finRotate n i) ∈ S)).image
        (fun i => s(σ i, σ (finRotate n i))) := by
  ext e
  simp only [cycleEdges, mem_image, mem_union, mem_filter, mem_univ, true_and]
  constructor
  · intro he
    have he' : e ∈ cycleEdges σ := cut_subset _ _ he
    rcases mem_image.mp he' with ⟨i, -, rfl⟩
    have hcut := (mem_cut.mp he).2
    refine ⟨i, ?_, rfl⟩
    tauto
  · rintro ⟨i, hi, rfl⟩
    rw [mem_cut]
    exact ⟨mem_image.mpr ⟨i, mem_univ i, rfl⟩, by tauto⟩

/-- For `3 ≤ n`, the number of edges of `cycleEdges σ` crossing any vertex set `S` is twice the
number of steps leaving `S`. -/
private theorem card_cut_cycleEdges_eq_two_mul [DecidableEq V] {n : ℕ} (hn : 3 ≤ n) (σ : Fin n ≃ V)
    (S : Finset V) :
    (cut (cycleEdges σ) S).card =
      2 * (univ.filter fun i : Fin n => σ i ∈ S ∧ σ (finRotate n i) ∉ S).card := by
  set A := univ.filter fun i : Fin n => σ i ∈ S
  set B := univ.filter fun i : Fin n => σ (finRotate n i) ∈ S
  have hAB_card : A.card = B.card := by
    refine Finset.card_bij (fun i _ => (finRotate n).symm i) ?_ ?_ ?_
    · intro i hi
      simp only [A, B, mem_filter, mem_univ, true_and, Equiv.apply_symm_apply] at hi ⊢
      exact hi
    · intro i₁ _ i₂ _ h
      exact (finRotate n).symm.injective h
    · intro j hj
      refine ⟨finRotate n j, ?_, Equiv.symm_apply_apply _ _⟩
      simp only [A, B, mem_filter, mem_univ, true_and] at hj ⊢
      exact hj
  have h1 : A \ B = univ.filter fun i : Fin n => σ i ∈ S ∧ σ (finRotate n i) ∉ S := by
    ext i; simp [A, B]
  have h2 : B \ A = univ.filter fun i : Fin n => σ i ∉ S ∧ σ (finRotate n i) ∈ S := by
    ext i; simp [A, B, and_comm]
  have hcard_sdiff : (A \ B).card = (B \ A).card := by
    have hA : (A \ B).card + (A ∩ B).card = A.card := card_sdiff_add_card_inter A B
    have hB : (B \ A).card + (B ∩ A).card = B.card := card_sdiff_add_card_inter B A
    rw [inter_comm] at hB
    omega
  have hdisj : Disjoint (A \ B) (B \ A) := disjoint_sdiff_sdiff
  rw [cut_cycleEdges_eq_image, ← h1, ← h2,
    card_image_of_injective _ (cycleEdge_injective hn σ),
    card_union_of_disjoint hdisj, ← hcard_sdiff, two_mul, h1]

/-- For `3 ≤ n`, every cut meets `cycleEdges σ` in an even number of edges. -/
theorem even_card_cut_cycleEdges [DecidableEq V] {n : ℕ} (hn : 3 ≤ n) (σ : Fin n ≃ V)
    (S : Finset V) :
    Even (cut (cycleEdges σ) S).card := by
  rw [card_cut_cycleEdges_eq_two_mul hn σ S]
  exact even_two_mul _

/-- For `3 ≤ n`, every nonempty proper cut meets `cycleEdges σ` in at least `2` edges. -/
theorem two_le_card_cut_cycleEdges [Fintype V] [DecidableEq V] {n : ℕ} (hn : 3 ≤ n) (σ : Fin n ≃ V)
    {S : Finset V} (hS : S.Nonempty) (hSu : S ≠ univ) :
    2 ≤ (cut (cycleEdges σ) S).card := by
  rw [card_cut_cycleEdges_eq_two_mul hn σ S]
  obtain ⟨u, hu⟩ := hS
  obtain ⟨v, hv⟩ : ∃ v : V, v ∉ S := by
    by_contra h
    push Not at h
    exact hSu (eq_univ_iff_forall.mpr h)
  set a := σ.symm u
  set b := σ.symm v
  have ha : σ a ∈ S := by simpa [a] using hu
  have hb : σ b ∉ S := by simpa [b] using hv
  -- Walk forward from `a` to `b` in `k` steps of `finRotate n`.
  set k := (b.val + n - a.val) % n
  have hreach : (finRotate n)^[k] a = b := by
    apply Fin.ext
    rw [finRotate_iterate_val (by omega)]
    have ha_lt := a.isLt
    have hb_lt := b.isLt
    have : (a.val + k) % n = (a.val + (b.val + n - a.val)) % n := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    rw [this]
    have : a.val + (b.val + n - a.val) = b.val + n := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hb_lt]
  have hex : ∃ i : Fin n, σ i ∈ S ∧ σ (finRotate n i) ∉ S := by
    have hstep : ∀ m : ℕ, σ ((finRotate n)^[m] a) ∉ S →
        ∃ i : Fin n, σ i ∈ S ∧ σ (finRotate n i) ∉ S := by
      intro m
      induction m with
      | zero => intro h0; exact absurd ha h0
      | succ m ih =>
        intro hm
        by_cases hprev : σ ((finRotate n)^[m] a) ∈ S
        · refine ⟨(finRotate n)^[m] a, hprev, ?_⟩
          rwa [← Function.iterate_succ_apply' (finRotate n) m a]
        · exact ih hprev
    exact hstep k (by rwa [hreach])
  obtain ⟨i, hi1, hi2⟩ := hex
  have hpos : 0 < (univ.filter fun j : Fin n => σ j ∈ S ∧ σ (finRotate n j) ∉ S).card :=
    card_pos.mpr ⟨i, mem_filter.mpr ⟨mem_univ i, hi1, hi2⟩⟩
  omega

/-- Reindexing `cycleEdges` along `finCongr` does not change the edge set. -/
theorem cycleEdges_finCongr [DecidableEq V] {m n : ℕ} (h : m = n) (σ : Fin n ≃ V) :
    cycleEdges ((finCongr h).trans σ) = cycleEdges σ := by
  subst h
  rfl

variable [Fintype V] [DecidableEq V]

/-- Every Hamiltonian cycle consists of non-loop edges (`E* ⊆ completeEdges V`). -/
theorem IsHamiltonianCycle.subset_completeEdges {Estar : Finset (Sym2 V)}
    (hH : IsHamiltonianCycle Estar) : Estar ⊆ completeEdges V := by
  rcases hH with ⟨hn, σ, rfl⟩
  exact cycleEdges_subset_completeEdges (by omega) σ

/-- Every Hamiltonian cycle has `|V|` edges. -/
theorem IsHamiltonianCycle.card_eq {Estar : Finset (Sym2 V)}
    (hH : IsHamiltonianCycle Estar) : Estar.card = Fintype.card V := by
  rcases hH with ⟨hn, σ, rfl⟩
  exact card_cycleEdges hn σ

/-- Every vertex has degree `2` in a Hamiltonian cycle. -/
theorem IsHamiltonianCycle.degreeIn_eq_two {Estar : Finset (Sym2 V)}
    (hH : IsHamiltonianCycle Estar) (v : V) : degreeIn Estar v = 2 := by
  rcases hH with ⟨hn, σ, rfl⟩
  exact degreeIn_cycleEdges hn σ v

/-- Every cut meets a Hamiltonian cycle in an even number of edges. -/
theorem IsHamiltonianCycle.even_card_cut {Estar : Finset (Sym2 V)}
    (hH : IsHamiltonianCycle Estar) (S : Finset V) :
    Even (cut Estar S).card := by
  rcases hH with ⟨hn, σ, rfl⟩
  exact even_card_cut_cycleEdges hn σ S

/-- Every nonempty proper cut meets a Hamiltonian cycle in at least `2` edges. -/
theorem IsHamiltonianCycle.two_le_card_cut {Estar : Finset (Sym2 V)}
    (hH : IsHamiltonianCycle Estar) {S : Finset V} (hS : S.Nonempty) (hSu : S ≠ univ) :
    2 ≤ (cut Estar S).card := by
  rcases hH with ⟨hn, σ, rfl⟩
  exact two_le_card_cut_cycleEdges hn σ hS hSu

/-- `|δ(S) ∩ E*|` is even for every cut `S` and Hamiltonian cycle `E*`. -/
theorem IsHamiltonianCycle.even_card_cut_inter {Estar : Finset (Sym2 V)}
    (hH : IsHamiltonianCycle Estar) (S : Finset V) :
    Even (cut (completeEdges V) S ∩ Estar).card := by
  rw [cut_completeEdges_inter hH.subset_completeEdges]
  exact hH.even_card_cut S

/-- `2 ≤ |δ(S) ∩ E*|` for every nonempty proper cut `S` and Hamiltonian cycle `E*`. -/
theorem IsHamiltonianCycle.two_le_card_cut_inter {Estar : Finset (Sym2 V)}
    (hH : IsHamiltonianCycle Estar) {S : Finset V} (hS : S.Nonempty) (hSu : S ≠ univ) :
    2 ≤ (cut (completeEdges V) S ∩ Estar).card := by
  rw [cut_completeEdges_inter hH.subset_completeEdges]
  exact hH.two_le_card_cut hS hSu

end CycleEdges

/-! ## Held–Karp relaxation lower bound ([DFJ59, HK70]) -/

section HeldKarp

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The `0/1` indicator vector of an edge set `E*` on `Sym2 V`. -/
def edgeIndicator (Estar : Finset (Sym2 V)) : Sym2 V → ℝ :=
  fun e => if e ∈ Estar then 1 else 0

/-- The indicator vector of a Hamiltonian cycle is feasible for the Held–Karp relaxation
(Section 1.1, `eq:tsplp`). -/
theorem isHeldKarpFeasible_edgeIndicator {Estar : Finset (Sym2 V)}
    (hH : IsHamiltonianCycle Estar) :
    IsHeldKarpFeasible (edgeIndicator Estar) := by
  have hsub := hH.subset_completeEdges
  have hdiag : ∀ e ∈ Estar, ¬ e.IsDiag := fun e he => mem_completeEdges.mp (hsub he)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro v
    simp only [edgeIndicator, sum_boole]
    have hfilt : (cut (completeEdges V) {v}).filter (fun e => e ∈ Estar) = cut Estar {v} := by
      rw [filter_mem_eq_inter, cut_completeEdges_inter hsub]
    rw [hfilt, card_cut_singleton hdiag, hH.degreeIn_eq_two]
    norm_num
  · intro S hS hSu
    simp only [edgeIndicator, sum_boole]
    have hfilt : (cut (completeEdges V) S).filter (fun e => e ∈ Estar) = cut Estar S := by
      rw [filter_mem_eq_inter, cut_completeEdges_inter hsub]
    rw [hfilt]
    exact_mod_cast hH.two_le_card_cut hS hSu
  · intro e
    simp only [edgeIndicator]
    split_ifs <;> norm_num
  · intro e he
    simp only [edgeIndicator]
    have hnot : e ∉ Estar := fun h => hdiag e h he
    simp [hnot]

/-- The LP cost of the indicator vector of a loopless edge set `E*` equals `∑ e ∈ E*, c e`. -/
theorem lpCost_edgeIndicator {c : Sym2 V → ℝ} {Estar : Finset (Sym2 V)}
    (hsub : Estar ⊆ completeEdges V) :
    lpCost c (edgeIndicator Estar) = ∑ e ∈ Estar, c e := by
  unfold lpCost edgeIndicator
  have : ∑ e ∈ completeEdges V, (if e ∈ Estar then (1 : ℝ) else 0) * c e =
      ∑ e ∈ completeEdges V, if e ∈ Estar then c e else 0 := by
    refine sum_congr rfl fun e _ => ?_
    split_ifs <;> simp
  rw [this, sum_ite_mem, inter_eq_right.mpr hsub]

/-- **Held–Karp lower bound** ([DFJ59, HK70]): every optimal solution `x` of the Held–Karp
relaxation satisfies `lpCost c x ≤ ∑ e ∈ E*, c e` for every Hamiltonian cycle `E*`. -/
theorem lpCost_le_of_isHamiltonianCycle {c x : Sym2 V → ℝ} {Estar : Finset (Sym2 V)}
    (hx : IsHeldKarpOptimal c x) (hH : IsHamiltonianCycle Estar) :
    lpCost c x ≤ ∑ e ∈ Estar, c e := by
  calc lpCost c x ≤ lpCost c (edgeIndicator Estar) :=
        hx.2 _ (isHeldKarpFeasible_edgeIndicator hH)
    _ = ∑ e ∈ Estar, c e := lpCost_edgeIndicator hH.subset_completeEdges

end HeldKarp

/-! ## Correspondence between `IsTour` and `IsHamiltonianCycle` on `Fin n` -/

section ToursAndCycles

/-- A tour `t` (`IsTour n t`) has length `n`. -/
theorem IsTour.length_eq {n : ℕ} {t : List ℕ} (ht : IsTour n t) : t.length = n := by
  simpa using List.Perm.length_eq ht

/-- A tour `t` has no duplicate cities. -/
theorem IsTour.nodup {n : ℕ} {t : List ℕ} (ht : IsTour n t) : t.Nodup :=
  ht.nodup_iff.mpr List.nodup_range

/-- Every entry of a tour of `n` cities is `< n`. -/
theorem IsTour.mem_lt {n : ℕ} {t : List ℕ} (ht : IsTour n t) {x : ℕ} (hx : x ∈ t) : x < n :=
  List.mem_range.mp (ht.mem_iff.mp hx)

/-- The permutation `Fin n ≃ Fin n` listing the cities of a tour `t` in order. -/
noncomputable def tourEquiv {n : ℕ} {t : List ℕ} (ht : IsTour n t) : Fin n ≃ Fin n :=
  Equiv.ofBijective
    (fun i : Fin n => ⟨t[i.val]'(by rw [ht.length_eq]; exact i.isLt),
      ht.mem_lt (List.getElem_mem _)⟩)
    (Finite.injective_iff_bijective.mp fun i j hij => by
      have hval : t[i.val]'(by rw [ht.length_eq]; exact i.isLt) =
          t[j.val]'(by rw [ht.length_eq]; exact j.isLt) := congrArg Fin.val hij
      exact Fin.ext ((List.Nodup.getElem_inj_iff ht.nodup).mp hval))

theorem tourEquiv_apply_val {n : ℕ} {t : List ℕ} (ht : IsTour n t) (i : Fin n) :
    (tourEquiv ht i).val = t[i.val]'(by rw [ht.length_eq]; exact i.isLt) := rfl

/-- The list of cities corresponding to an ordering `σ : Fin n ≃ Fin n`. -/
def equivToTour {n : ℕ} (σ : Fin n ≃ Fin n) : List ℕ :=
  List.ofFn fun i : Fin n => (σ i).val

/-- `equivToTour σ` is a tour of `n` cities. -/
theorem isTour_equivToTour {n : ℕ} (σ : Fin n ≃ Fin n) : IsTour n (equivToTour σ) := by
  have hnd : (equivToTour σ).Nodup := by
    rw [equivToTour, List.nodup_ofFn]
    intro i j h
    exact σ.injective (Fin.ext h)
  refine (List.perm_ext_iff_of_nodup hnd List.nodup_range).mpr fun x => ?_
  simp only [equivToTour, List.mem_ofFn, List.mem_range]
  constructor
  · rintro ⟨i, rfl⟩; exact (σ i).isLt
  · intro hx; exact ⟨σ.symm ⟨x, hx⟩, by simp⟩

/-- `tourEquiv` of `equivToTour σ` recovers `σ`. -/
theorem tourEquiv_equivToTour {n : ℕ} (σ : Fin n ≃ Fin n) :
    tourEquiv (isTour_equivToTour σ) = σ := by
  ext i
  simp [tourEquiv, equivToTour]

/-- `equivToTour` of `tourEquiv ht` recovers `t`. -/
theorem equivToTour_tourEquiv {n : ℕ} {t : List ℕ} (ht : IsTour n t) :
    equivToTour (tourEquiv ht) = t := by
  apply List.ext_getElem
  · simp [equivToTour, ht.length_eq]
  · intro i hi1 hi2
    simp [equivToTour, tourEquiv]

/-- Express `tourCost c t` as a sum over `i : Fin n` using `tourEquiv ht`. -/
theorem tourCost_eq_sum_tourEquiv {n : ℕ} (c : Fin n → Fin n → ℕ) {t : List ℕ} (ht : IsTour n t) :
    tourCost c t = ∑ i : Fin n, c (tourEquiv ht i) (tourEquiv ht (finRotate n i)) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have ht0 : t = [] := List.eq_nil_of_length_eq_zero ht.length_eq
    simp [tourCost, ht0]
  · unfold tourCost
    have hlen : t.length = n := ht.length_eq
    have hlen_zip : (t.zip (t.rotate 1)).length = n := by simp [hlen]
    have hmap : ((t.zip (t.rotate 1)).map fun p => dist c p.1 p.2) =
        List.ofFn (fun i : Fin n => c (tourEquiv ht i) (tourEquiv ht (finRotate n i))) := by
      apply List.ext_getElem
      · simp [hlen_zip]
      · intro i hi1 hi2
        have hi : i < n := by simpa [hlen_zip] using hi1
        simp only [List.getElem_map, List.getElem_zip, List.getElem_rotate, List.getElem_ofFn]
        have hrot : (i + 1) % t.length = (finRotate n ⟨i, hi⟩).val := by
          rw [hlen, finRotate_val_eq hn]
        have h1 : t[i]'(by omega) = (tourEquiv ht ⟨i, hi⟩).val := rfl
        have h2 : t[(i + 1) % t.length]'(Nat.mod_lt _ (by omega)) =
            (tourEquiv ht (finRotate n ⟨i, hi⟩)).val := by
          rw [tourEquiv_apply_val]
          congr 1
        rw [h1, h2, dist]
        simp [(tourEquiv ht ⟨i, hi⟩).isLt]
    rw [hmap, List.sum_ofFn]

/-- For `3 ≤ n` and symmetric `c`, the Hamiltonian cycle `cycleEdges (tourEquiv ht)` of a tour `t`
has total `symCost` equal to `tourCost c t`. -/
theorem sum_symCost_cycleEdges_tourEquiv {n : ℕ} (hn : 3 ≤ n) {c : Fin n → Fin n → ℕ}
    (hsym : ∀ u v, c u v = c v u) {t : List ℕ} (ht : IsTour n t) :
    ∑ e ∈ cycleEdges (tourEquiv ht), symCost c e = (tourCost c t : ℝ) := by
  rw [cycleEdges, sum_image (fun i _ j _ h => cycleEdge_injective hn (tourEquiv ht) h)]
  rw [tourCost_eq_sum_tourEquiv c ht, Nat.cast_sum]
  refine sum_congr rfl fun i _ => ?_
  have hne : tourEquiv ht i ≠ tourEquiv ht (finRotate n i) := fun h =>
    finRotate_ne_self (by omega) i ((tourEquiv ht).injective h).symm
  exact symCost_mk hsym hne

/-- For `3 ≤ n`, every tour `t` gives a Hamiltonian cycle `cycleEdges (tourEquiv ht)` on `Fin n`. -/
theorem isHamiltonianCycle_tourEquiv {n : ℕ} (hn : 3 ≤ n) {t : List ℕ} (ht : IsTour n t) :
    IsHamiltonianCycle (cycleEdges (tourEquiv ht)) := by
  refine ⟨by simpa using hn, (finCongr (Fintype.card_fin n)).trans (tourEquiv ht), ?_⟩
  exact (cycleEdges_finCongr (Fintype.card_fin n) (tourEquiv ht)).symm

/-- For `3 ≤ n` and symmetric `c`, every Hamiltonian cycle `E*` on `Fin n` comes from a tour `t`
with `E* = cycleEdges (tourEquiv ht)` and `(tourCost c t : ℝ) = ∑ e ∈ E*, symCost c e`. -/
theorem exists_tour_of_isHamiltonianCycle {n : ℕ} {c : Fin n → Fin n → ℕ}
    (hsym : ∀ u v, c u v = c v u) {Estar : Finset (Sym2 (Fin n))}
    (hH : IsHamiltonianCycle Estar) :
    ∃ (t : List ℕ) (ht : IsTour n t),
      Estar = cycleEdges (tourEquiv ht) ∧ (tourCost c t : ℝ) = ∑ e ∈ Estar, symCost c e := by
  rcases hH with ⟨hn', σ', rfl⟩
  have hn : 3 ≤ n := by simpa using hn'
  set σ : Fin n ≃ Fin n := (finCongr (Fintype.card_fin n).symm).trans σ'
  have hEq : cycleEdges σ' = cycleEdges σ :=
    (cycleEdges_finCongr (Fintype.card_fin n).symm σ').symm
  refine ⟨equivToTour σ, isTour_equivToTour σ, ?_, ?_⟩
  · rw [tourEquiv_equivToTour, hEq]
  · rw [hEq, ← sum_symCost_cycleEdges_tourEquiv hn hsym (isTour_equivToTour σ),
      tourEquiv_equivToTour]

/-- There exists an optimal tour attaining `optCost c`. -/
theorem exists_optimal_tour {n : ℕ} (c : Fin n → Fin n → ℕ) :
    ∃ t : List ℕ, IsTour n t ∧ tourCost c t = optCost c := by
  have hne : {x | ∃ t, IsTour n t ∧ tourCost c t = x}.Nonempty :=
    ⟨tourCost c (List.range n), List.range n, List.Perm.refl _, rfl⟩
  exact Nat.sInf_mem hne

/-- `optCost c ≤ tourCost c t` for every tour `t`. -/
theorem optCost_le_tourCost {n : ℕ} (c : Fin n → Fin n → ℕ) {t : List ℕ} (ht : IsTour n t) :
    optCost c ≤ tourCost c t :=
  Nat.sInf_le ⟨t, ht, rfl⟩

/-- For symmetric `c`, `optCost c` is at most the cost of every Hamiltonian cycle on `Fin n`. -/
theorem optCost_le_of_isHamiltonianCycle {n : ℕ} {c : Fin n → Fin n → ℕ}
    (hsym : ∀ u v, c u v = c v u) {Estar : Finset (Sym2 (Fin n))}
    (hH : IsHamiltonianCycle Estar) :
    (optCost c : ℝ) ≤ ∑ e ∈ Estar, symCost c e := by
  obtain ⟨t, ht, -, hcost⟩ := exists_tour_of_isHamiltonianCycle hsym hH
  rw [← hcost]
  exact_mod_cast optCost_le_tourCost c ht

/-- For `3 ≤ n` and symmetric `c`, there is a Hamiltonian cycle on `Fin n` whose cost is exactly
`optCost c`. -/
theorem exists_hamiltonianCycle_eq_optCost {n : ℕ} (hn : 3 ≤ n) {c : Fin n → Fin n → ℕ}
    (hsym : ∀ u v, c u v = c v u) :
    ∃ Estar : Finset (Sym2 (Fin n)),
      IsHamiltonianCycle Estar ∧ ∑ e ∈ Estar, symCost c e = (optCost c : ℝ) := by
  obtain ⟨t, ht, hopt⟩ := exists_optimal_tour c
  refine ⟨cycleEdges (tourEquiv ht), isHamiltonianCycle_tourEquiv hn ht, ?_⟩
  rw [sum_symCost_cycleEdges_tourEquiv hn hsym ht, hopt]

/-- For `3 ≤ n`, symmetric `c`, and a Held–Karp optimal `x`, `lpCost (symCost c) x ≤ optCost c`. -/
theorem lpCost_le_optCost {n : ℕ} (hn : 3 ≤ n) {c : Fin n → Fin n → ℕ}
    (hsym : ∀ u v, c u v = c v u) {x : Sym2 (Fin n) → ℝ}
    (hx : IsHeldKarpOptimal (symCost c) x) :
    lpCost (symCost c) x ≤ (optCost c : ℝ) := by
  obtain ⟨Estar, hH, hcost⟩ := exists_hamiltonianCycle_eq_optCost hn hsym
  rw [← hcost]
  exact lpCost_le_of_isHamiltonianCycle hx hH

end ToursAndCycles

end MetricTSP
