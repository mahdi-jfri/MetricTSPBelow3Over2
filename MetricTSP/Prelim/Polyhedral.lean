module

public import MetricTSP.Basic.Polytopes
public import MetricTSP.Basic.SpanningTrees
public import MetricTSP.Basic.Tours
import MetricTSP.Cuts.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Polyhedral background (Section 2.2) and the parity bridge

This file formalizes Section 2.2 of the paper (Facts 2.1 and 2.2) together with the handshake
identities and the parity bridge relating odd-degree vertices of a subgraph to odd cuts.

* `fact_2_1` (`fact:sptreepolytope`): if `x0` is feasible for the Held–Karp relaxation with
  `x0 e₀ = 1` on `e₀ = s(u₀, v₀)` (`u₀ ≠ v₀`), then `x0` restricted to `E = supportEdges x0 \ {e₀}`
  lies in the spanning tree polytope of `(V, E)`.
* `expect_cost_eq_sum_marginal` and `fact_2_2` (`fact:expcostT`): linearity of expectation for
  edge costs under any measure supported on `E`, and in particular `E_μ[c(T ∪ {e₀})] = Σ_{e ∈ E} c_e x_e`
  for a spanning tree distribution `μ` with marginals `x` when `c(e₀) = 0` and `e₀ ∉ E`.
* `even_card_oddVertices`, `card_inter_oddVertices_mod_two` and `odd_card_inter_oddVertices_iff`:
  for any loopless edge set `T ⊆ completeEdges V`, `|oddVertices T|` is even and
  `|S ∩ oddVertices T| ≡ |δ(S) ∩ T| (mod 2)` for every `S ⊆ V`.
-/

public section

namespace MetricTSP

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ### Basic edge-set and handshake identities -/

theorem mem_completeEdges {e : Sym2 V} : e ∈ completeEdges V ↔ ¬ e.IsDiag := by
  simp [completeEdges]

theorem mem_completeEdges_mk {u v : V} : s(u, v) ∈ completeEdges V ↔ u ≠ v := by
  simp [completeEdges, Sym2.mk_isDiag_iff]

theorem subset_completeEdges_iff {E : Finset (Sym2 V)} :
    E ⊆ completeEdges V ↔ ∀ e ∈ E, ¬ e.IsDiag := by
  simp [Finset.subset_iff, mem_completeEdges]

theorem supportEdges_subset_completeEdges (x : Sym2 V → ℝ) :
    supportEdges x ⊆ completeEdges V :=
  filter_subset _ _

omit [Fintype V] in
theorem cut_inter_eq {E T : Finset (Sym2 V)} (hTE : T ⊆ E) (S : Finset V) :
    cut E S ∩ T = cut T S := by
  ext e
  induction e using Sym2.ind with
  | _ u v =>
    simp only [mem_inter, mem_cut]
    exact ⟨fun ⟨⟨_, h⟩, ht⟩ => ⟨ht, h⟩, fun ⟨ht, h⟩ => ⟨⟨hTE ht, h⟩, ht⟩⟩

theorem edgesIn_univ (E : Finset (Sym2 V)) : edgesIn E univ = E := by
  ext e
  induction e using Sym2.ind with
  | _ u v => simp [mem_edgesIn]

omit [Fintype V] in
theorem cut_singleton_eq_filter_mem {E : Finset (Sym2 V)} (hE : ∀ e ∈ E, ¬ e.IsDiag) (v : V) :
    cut E {v} = E.filter (fun e => v ∈ e) := by
  ext e
  induction e using Sym2.ind with
  | _ a b =>
    simp only [mem_cut, mem_singleton, mem_filter, Sym2.mem_iff]
    constructor
    · rintro ⟨he, ⟨rfl, _⟩ | ⟨rfl, _⟩⟩
      · exact ⟨he, Or.inl rfl⟩
      · exact ⟨he, Or.inr rfl⟩
    · rintro ⟨he, h | h⟩
      · have hne : a ≠ b := by simpa [Sym2.mk_isDiag_iff] using hE s(a, b) he
        exact ⟨he, Or.inl ⟨h.symm, fun hb => hne (h.symm.trans hb.symm)⟩⟩
      · have hne : a ≠ b := by simpa [Sym2.mk_isDiag_iff] using hE s(a, b) he
        exact ⟨he, Or.inr ⟨h.symm, fun ha => hne (ha.trans h)⟩⟩

omit [Fintype V] in
theorem card_cut_singleton {E : Finset (Sym2 V)} (hE : ∀ e ∈ E, ¬ e.IsDiag) (v : V) :
    (cut E {v}).card = degreeIn E v := by
  rw [cut_singleton_eq_filter_mem hE, degreeIn]

/-- Unweighted handshake identity on `ℕ`: for a loopless edge set `T`,
`Σ_{v ∈ S} deg_T(v) = 2 |E_T(S)| + |δ_T(S)|`. -/
theorem sum_degreeIn_eq {T : Finset (Sym2 V)} (hT : ∀ e ∈ T, ¬ e.IsDiag) (S : Finset V) :
    ∑ v ∈ S, degreeIn T v = 2 * (edgesIn T S).card + (cut T S).card := by
  have hR := sum_cut_singleton_eq T (fun _ => (1 : ℝ)) hT S
  simp only [sum_const, nsmul_eq_mul, mul_one, card_cut_singleton hT] at hR
  have hR' : ((∑ v ∈ S, degreeIn T v : ℕ) : ℝ) =
      ((2 * (edgesIn T S).card + (cut T S).card : ℕ) : ℝ) := by
    push_cast; linarith
  exact_mod_cast hR'

/-! ### Fact 2.1 (`fact:sptreepolytope`) -/

/-- Helper: summing `x0` over any `A ⊆ completeEdges V` equals summing over `A ∩ supportEdges x0`. -/
private theorem sum_eq_sum_inter_support {x0 : Sym2 V → ℝ} {A : Finset (Sym2 V)}
    (hA : A ⊆ completeEdges V) :
    ∑ e ∈ A, x0 e = ∑ e ∈ A ∩ supportEdges x0, x0 e := by
  symm
  refine sum_subset inter_subset_left fun e heA henot => ?_
  simp only [mem_inter, supportEdges, mem_filter] at henot
  push Not at henot
  exact henot heA (hA heA)

/-- Helper: `edgesIn (supportEdges x0 \ {e₀}) S` equals
`(edgesIn (completeEdges V) S ∩ supportEdges x0) \ {e₀}`. -/
private theorem edgesIn_support_sdiff (x0 : Sym2 V → ℝ) (e₀ : Sym2 V) (S : Finset V) :
    edgesIn (supportEdges x0 \ {e₀}) S =
      (edgesIn (completeEdges V) S ∩ supportEdges x0) \ {e₀} := by
  ext e
  induction e using Sym2.ind with
  | _ u w =>
    simp only [mem_edgesIn, mem_sdiff, mem_singleton, mem_inter]
    constructor
    · rintro ⟨⟨hsupp, hne⟩, hu, hw⟩
      exact ⟨⟨⟨supportEdges_subset_completeEdges x0 hsupp, hu, hw⟩, hsupp⟩, hne⟩
    · rintro ⟨⟨⟨_, hu, hw⟩, hsupp⟩, hne⟩
      exact ⟨⟨hsupp, hne⟩, hu, hw⟩

/-- **Fact 2.1** (`fact:sptreepolytope`, Section 2.2):
Let `x0` be a feasible solution of the Held–Karp relaxation with `x0 e₀ = 1` on `e₀ = s(u₀, v₀)`
(`u₀ ≠ v₀`), and let `E = supportEdges x0 \ {e₀}`. Then `x0` restricted to `E` lies in the
spanning tree polytope of `G = (V, E)`.

The proof follows the three cases of the paper (`preliminaries.tex:46-54`): `u₀, v₀ ∉ S`; exactly
one of `u₀, v₀` in `S`; and `u₀, v₀ ∈ S` (noting that in the third case the paper writes
`≤ |S| - 2` for `S ⊊ V`, while for `S = V` the cut is empty and `x(E(V)) = |V| - 1`). -/
theorem fact_2_1 {x0 : Sym2 V → ℝ} {u₀ v₀ : V}
    (hx0 : IsHeldKarpFeasible x0) (hne : u₀ ≠ v₀) (he0 : x0 s(u₀, v₀) = 1) :
    InSpanningTreePolytope (supportEdges x0 \ {s(u₀, v₀)}) x0 := by
  set e₀ : Sym2 V := s(u₀, v₀)
  set E : Finset (Sym2 V) := supportEdges x0 \ {e₀}
  have he0_complete : e₀ ∈ completeEdges V := mem_completeEdges_mk.mpr hne
  have he0_supp : e₀ ∈ supportEdges x0 := by
    simp only [supportEdges, mem_filter]
    exact ⟨he0_complete, by linarith⟩
  have hcomplete_noloop : ∀ e ∈ completeEdges V, ¬ e.IsDiag := fun _ h => mem_completeEdges.mp h
  have hsum_all : ∑ e ∈ completeEdges V, x0 e = (Fintype.card V : ℝ) := by
    have hhs := sum_cut_singleton_eq (completeEdges V) x0 hcomplete_noloop univ
    rw [edgesIn_univ, cut_univ, sum_empty, zero_add] at hhs
    have hdeg : ∑ v ∈ (univ : Finset V), ∑ e ∈ cut (completeEdges V) {v}, x0 e =
        2 * (Fintype.card V : ℝ) := by
      calc ∑ v ∈ (univ : Finset V), ∑ e ∈ cut (completeEdges V) {v}, x0 e
          = ∑ _v ∈ (univ : Finset V), (2 : ℝ) := sum_congr rfl fun v _ => hx0.1 v
        _ = 2 * (Fintype.card V : ℝ) := by simp [mul_comm]
    linarith
  have hsum_E : ∑ e ∈ E, x0 e = (Fintype.card V : ℝ) - 1 := by
    have h1 : ∑ e ∈ supportEdges x0, x0 e = (Fintype.card V : ℝ) := by
      rw [← hsum_all, sum_eq_sum_inter_support (Subset.refl _),
        inter_eq_right.mpr (supportEdges_subset_completeEdges x0)]
    have h2 : ∑ e ∈ E, x0 e + x0 e₀ = ∑ e ∈ supportEdges x0, x0 e := by
      rw [← sum_sdiff (singleton_subset_iff.mpr he0_supp), sum_singleton]
    linarith
  refine ⟨hsum_E, ?_, fun e _ => hx0.2.2.1 e⟩
  intro S hS
  have hhs := sum_cut_singleton_eq (completeEdges V) x0 hcomplete_noloop S
  have hdegS : ∑ v ∈ S, ∑ e ∈ cut (completeEdges V) {v}, x0 e = 2 * (S.card : ℝ) := by
    calc ∑ v ∈ S, ∑ e ∈ cut (completeEdges V) {v}, x0 e
        = ∑ _v ∈ S, (2 : ℝ) := sum_congr rfl fun v _ => hx0.1 v
      _ = 2 * (S.card : ℝ) := by simp [mul_comm]
  have hhs' : 2 * ∑ e ∈ edgesIn (completeEdges V) S, x0 e +
      ∑ e ∈ cut (completeEdges V) S, x0 e = 2 * (S.card : ℝ) := by
    linarith
  have hedges_eq : ∑ e ∈ edgesIn (completeEdges V) S, x0 e =
      ∑ e ∈ edgesIn (completeEdges V) S ∩ supportEdges x0, x0 e :=
    sum_eq_sum_inter_support (edgesIn_subset _ _)
  by_cases hu : u₀ ∈ S <;> by_cases hv : v₀ ∈ S
  · -- Case 3: `u₀ ∈ S` and `v₀ ∈ S`.
    have he0_in : e₀ ∈ edgesIn (completeEdges V) S ∩ supportEdges x0 :=
      mem_inter.mpr ⟨mem_edgesIn.mpr ⟨he0_complete, hu, hv⟩, he0_supp⟩
    have hE_S : ∑ e ∈ edgesIn E S, x0 e =
        ∑ e ∈ edgesIn (completeEdges V) S, x0 e - 1 := by
      rw [edgesIn_support_sdiff, hedges_eq]
      have hsplit := sum_sdiff (f := x0) (singleton_subset_iff.mpr he0_in)
      rw [sum_singleton] at hsplit
      linarith
    have hcut_nonneg : 0 ≤ ∑ e ∈ cut (completeEdges V) S, x0 e :=
      sum_nonneg fun e _ => hx0.2.2.1 e
    -- For `S ≠ univ`, `x0(δ(S)) ≥ 2` gives `x(E(S)) ≤ |S| - 2 ≤ |S| - 1`; for `S = univ`,
    -- `x0(δ(S)) = 0` gives `x(E(S)) = |S| - 1`.
    linarith
  · -- Case 2a: `u₀ ∈ S` and `v₀ ∉ S`.
    have hne_univ : S ≠ univ := fun h => hv (h ▸ mem_univ v₀)
    have hcut : 2 ≤ ∑ e ∈ cut (completeEdges V) S, x0 e := hx0.2.1 S hS hne_univ
    have he0_not : e₀ ∉ edgesIn (completeEdges V) S ∩ supportEdges x0 := by
      simp [e₀, mem_inter, mem_edgesIn, hv]
    have hE_S : ∑ e ∈ edgesIn E S, x0 e = ∑ e ∈ edgesIn (completeEdges V) S, x0 e := by
      rw [edgesIn_support_sdiff, sdiff_singleton_eq_erase, erase_eq_of_notMem he0_not, ← hedges_eq]
    linarith
  · -- Case 2b: `u₀ ∉ S` and `v₀ ∈ S`.
    have hne_univ : S ≠ univ := fun h => hu (h ▸ mem_univ u₀)
    have hcut : 2 ≤ ∑ e ∈ cut (completeEdges V) S, x0 e := hx0.2.1 S hS hne_univ
    have he0_not : e₀ ∉ edgesIn (completeEdges V) S ∩ supportEdges x0 := by
      simp [e₀, mem_inter, mem_edgesIn, hu]
    have hE_S : ∑ e ∈ edgesIn E S, x0 e = ∑ e ∈ edgesIn (completeEdges V) S, x0 e := by
      rw [edgesIn_support_sdiff, sdiff_singleton_eq_erase, erase_eq_of_notMem he0_not, ← hedges_eq]
    linarith
  · -- Case 1: `u₀ ∉ S` and `v₀ ∉ S`.
    have hne_univ : S ≠ univ := fun h => hu (h ▸ mem_univ u₀)
    have hcut : 2 ≤ ∑ e ∈ cut (completeEdges V) S, x0 e := hx0.2.1 S hS hne_univ
    have he0_not : e₀ ∉ edgesIn (completeEdges V) S ∩ supportEdges x0 := by
      simp [e₀, mem_inter, mem_edgesIn, hu]
    have hE_S : ∑ e ∈ edgesIn E S, x0 e = ∑ e ∈ edgesIn (completeEdges V) S, x0 e := by
      rw [edgesIn_support_sdiff, sdiff_singleton_eq_erase, erase_eq_of_notMem he0_not, ← hedges_eq]
    linarith

/-! ### Fact 2.2 (`fact:expcostT`) -/

/-- Linearity of expectation for the cost of a random subset `T` of `E`:
`E_μ[c(T)] = Σ_{e ∈ E} c_e P_μ[e ∈ T]` for any measure `μ` supported on subsets of `E`. -/
theorem expect_cost_eq_sum_marginal {ι : Type*} [Fintype ι] [DecidableEq ι]
    {E : Finset ι} {μ : Finset ι → ℝ} (hsupp : IsSupportedOn μ E) (c : ι → ℝ) :
    expect μ (fun T => ∑ e ∈ T, c e) = ∑ e ∈ E, c e * marginal μ e := by
  classical
  unfold expect marginal prob
  have hstep : ∀ T : Finset ι,
      μ T * ∑ e ∈ T, c e = ∑ e ∈ E, if e ∈ T then μ T * c e else 0 := by
    intro T
    by_cases hμT : μ T = 0
    · simp [hμT]
    · have hTE : T ⊆ E := hsupp T hμT
      rw [mul_sum, ← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr hTE]
  simp_rw [hstep]
  rw [sum_comm]
  refine sum_congr rfl fun e _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun T _ => ?_
  split_ifs <;> ring

/-- **Fact 2.2** (`fact:expcostT`, Section 2.2):
For every distribution `μ` of spanning trees of `G = (V, E)` with marginals `x` on `E`, if
`c(e₀) = 0` and `e₀ ∉ E`, then `E_μ[c(T ∪ {e₀})] = Σ_{e ∈ E} c_e x_e`. -/
theorem fact_2_2 {E : Finset (Sym2 V)} {x c : Sym2 V → ℝ} {e₀ : Sym2 V}
    {μ : Finset (Sym2 V) → ℝ}
    (hμ : IsSpanningTreeDist E μ) (hmarg : HasMarginals μ E x)
    (hc0 : c e₀ = 0) (he0 : e₀ ∉ E) :
    expect μ (fun T => ∑ e ∈ T ∪ {e₀}, c e) = ∑ e ∈ E, c e * x e := by
  have hsupp : IsSupportedOn μ E := fun T hT => (hμ.2 T hT).1
  have heq : expect μ (fun T => ∑ e ∈ T ∪ {e₀}, c e) = expect μ (fun T => ∑ e ∈ T, c e) := by
    unfold expect
    refine sum_congr rfl fun T _ => ?_
    by_cases hμT : μ T = 0
    · simp [hμT]
    · have he0_not : e₀ ∉ T := fun h => he0 (hsupp T hμT h)
      dsimp only
      rw [union_singleton, sum_insert he0_not, hc0, zero_add]
  rw [heq, expect_cost_eq_sum_marginal hsupp]
  exact sum_congr rfl fun e he => by rw [hmarg e he]

/-! ### The parity bridge -/

private theorem sum_mod_two_eq_card_odd {α : Type*} [DecidableEq α]
    (S : Finset α) (f : α → ℕ) :
    (∑ a ∈ S, f a) % 2 = (S.filter fun a => Odd (f a)).card % 2 := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [sum_insert ha, filter_insert]
    by_cases hodd : Odd (f a)
    · simp only [hodd, ↓reduceIte, card_insert_of_notMem (show a ∉ s.filter _ by simp [ha])]
      obtain ⟨k, hk⟩ := hodd
      omega
    · simp only [hodd, ↓reduceIte]
      have heven : Even (f a) := Nat.not_odd_iff_even.mp hodd
      obtain ⟨k, hk⟩ := heven
      omega

/-- **Parity bridge**: for any loopless edge set `T ⊆ completeEdges V` and any `S ⊆ V`,
`|S ∩ oddVertices T| ≡ |δ(S) ∩ T| (mod 2)`. -/
theorem card_inter_oddVertices_mod_two {T : Finset (Sym2 V)} (hT : T ⊆ completeEdges V)
    (S : Finset V) :
    (S ∩ oddVertices T).card % 2 = (cut (completeEdges V) S ∩ T).card % 2 := by
  have hTnoloop : ∀ e ∈ T, ¬ e.IsDiag := subset_completeEdges_iff.mp hT
  have hhs := sum_degreeIn_eq hTnoloop S
  have hfilter : S ∩ oddVertices T = S.filter (fun v => Odd (degreeIn T v)) := by
    ext v
    simp [oddVertices]
  rw [hfilter, ← sum_mod_two_eq_card_odd, hhs, cut_inter_eq hT]
  omega

/-- For any loopless edge set `T ⊆ completeEdges V` and any `S ⊆ V`,
`|S ∩ oddVertices T|` is odd iff `|δ(S) ∩ T|` is odd. -/
theorem odd_card_inter_oddVertices_iff {T : Finset (Sym2 V)} (hT : T ⊆ completeEdges V)
    (S : Finset V) :
    Odd (S ∩ oddVertices T).card ↔ Odd (cut (completeEdges V) S ∩ T).card := by
  rw [Nat.odd_iff, Nat.odd_iff, card_inter_oddVertices_mod_two hT S]

/-- For any loopless edge set `E` and `T ⊆ E`, `|S ∩ oddVertices T|` is odd iff
`|δ_E(S) ∩ T|` is odd. -/
theorem odd_card_inter_oddVertices_iff_cut {E T : Finset (Sym2 V)}
    (hE : ∀ e ∈ E, ¬ e.IsDiag) (hTE : T ⊆ E) (S : Finset V) :
    Odd (S ∩ oddVertices T).card ↔ Odd (cut E S ∩ T).card := by
  have hT : T ⊆ completeEdges V :=
    Subset.trans hTE (subset_completeEdges_iff.mpr hE)
  rw [odd_card_inter_oddVertices_iff hT S, cut_inter_eq hT, cut_inter_eq hTE]

/-- For any loopless edge set `T ⊆ completeEdges V`, the number of odd-degree vertices of `T` is
even. -/
theorem even_card_oddVertices {T : Finset (Sym2 V)} (hT : T ⊆ completeEdges V) :
    Even (oddVertices T).card := by
  have h := card_inter_oddVertices_mod_two hT univ
  rw [univ_inter, cut_univ, empty_inter, card_empty] at h
  exact Nat.even_iff.mpr h

end MetricTSP
