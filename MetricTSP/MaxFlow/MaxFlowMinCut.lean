module

public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic

import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Logic.Relation
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Real-valued Max-Flow Min-Cut on a finite network

This file proves the real-valued Max-Flow Min-Cut Theorem on a finite directed network `(V, W)`
with nonnegative real capacities `W : V → V → ℝ` and distinct source `s` and sink `t`:

* `netOut f v`: net outflow `∑ w, f (v, w) - ∑ u, f (u, v)` at vertex `v`.
* `IsFeasibleFlow W s t f`: capacity (`0 ≤ f (u, v) ≤ W u v`) and flow conservation at all
  vertices other than `s` and `t`.
* `cutCap W X`: total capacity `∑ u ∈ X, ∑ v ∈ univ \ X, W u v` of arcs leaving `X`.
* `exists_flow_eq_cutCap`: there exist a feasible `s`–`t` flow `f` and an `s`–`t` cut `X`
  (`s ∈ X`, `t ∉ X`) with `netOut f s = cutCap W X`.
* `exists_feasibleFlow_ge_of_cutCap_ge`: if every `s`–`t` cut has capacity at least `M`, then
  there exists a feasible `s`–`t` flow of value at least `M`.

The existence of a maximum flow is obtained by compactness of the feasible polytope inside the
product box `∏ e, [0, W e.1 e.2]`, and equality with the minimum cut follows from reachability in
the residual graph (Ford–Fulkerson).
-/

namespace MetricTSP.MaxFlow

open Finset

@[expose] public section

variable {V : Type*} [Fintype V]

/-- The net outflow `∑ w, f (v, w) - ∑ u, f (u, v)` of a flow `f` at vertex `v`. -/
def netOut (f : V × V → ℝ) (v : V) : ℝ :=
  ∑ w, f (v, w) - ∑ u, f (u, v)

/-- A feasible `s`–`t` flow for capacities `W : V → V → ℝ`: every arc carries flow in
`[0, W u v]`, and inflow equals outflow at every vertex other than `s` and `t`. -/
def IsFeasibleFlow (W : V → V → ℝ) (s t : V) (f : V × V → ℝ) : Prop :=
  (∀ u v, 0 ≤ f (u, v)) ∧ (∀ u v, f (u, v) ≤ W u v) ∧
    ∀ v, v ≠ s → v ≠ t → ∑ u, f (u, v) = ∑ w, f (v, w)

/-- The capacity of the cut `(X, univ \ X)`: the sum of `W u v` over `u ∈ X` and `v ∉ X`. -/
def cutCap [DecidableEq V] (W : V → V → ℝ) (X : Finset V) : ℝ :=
  ∑ u ∈ X, ∑ v ∈ univ \ X, W u v

end

public section

variable {V : Type*} [Fintype V]

private theorem netOut_add (f g : V × V → ℝ) (v : V) :
    netOut (f + g) v = netOut f v + netOut g v := by
  simp only [netOut, Pi.add_apply, sum_add_distrib]
  ring

private theorem netOut_smul (c : ℝ) (f : V × V → ℝ) (v : V) :
    netOut (c • f) v = c * netOut f v := by
  simp only [netOut, Pi.smul_apply, smul_eq_mul, ← mul_sum]
  ring

private theorem netOut_single [DecidableEq V] (a b : V) (c : ℝ) (v : V) :
    netOut (Pi.single (a, b) c) v = (if v = a then c else 0) - (if v = b then c else 0) := by
  simp only [netOut, Pi.single_apply, Prod.mk.injEq]
  congr 1
  · by_cases hv : v = a <;> simp [hv]
  · by_cases hv : v = b <;> simp [hv]

/-- Net outflow vanishes at every interior vertex of a feasible flow. -/
theorem IsFeasibleFlow.netOut_eq_zero {W : V → V → ℝ} {s t : V} {f : V × V → ℝ}
    (hf : IsFeasibleFlow W s t f) {v : V} (hs : v ≠ s) (ht : v ≠ t) :
    netOut f v = 0 := by
  rw [netOut, hf.2.2 v hs ht, sub_self]

/-- The value `netOut f s` of a feasible flow equals its net flow across any `s`–`t` cut `X`. -/
theorem IsFeasibleFlow.netOut_eq_sub [DecidableEq V] {W : V → V → ℝ} {s t : V} {f : V × V → ℝ}
    (hf : IsFeasibleFlow W s t f) {X : Finset V} (hs : s ∈ X) (ht : t ∉ X) :
    netOut f s =
      ∑ u ∈ X, ∑ v ∈ univ \ X, f (u, v) - ∑ u ∈ X, ∑ v ∈ univ \ X, f (v, u) := by
  have hsplit (x : V) : netOut f x =
      (∑ v ∈ univ \ X, f (x, v) - ∑ v ∈ univ \ X, f (v, x)) +
        (∑ v ∈ X, f (x, v) - ∑ v ∈ X, f (v, x)) := by
    rw [netOut, ← sum_sdiff (subset_univ X) (f := fun v => f (x, v)),
      ← sum_sdiff (subset_univ X) (f := fun v => f (v, x))]
    ring
  rw [← sum_eq_single_of_mem s hs (fun x hx hxs => hf.netOut_eq_zero hxs fun h => ht (h ▸ hx)),
    sum_congr rfl fun x _ => hsplit x, sum_add_distrib, sum_sub_distrib, sum_sub_distrib,
    sum_comm (s := X) (t := X) (f := fun x v => f (v, x)), sub_self, add_zero]

/-- **Weak duality**: the value of any feasible `s`–`t` flow is at most the capacity of any
`s`–`t` cut. -/
theorem IsFeasibleFlow.netOut_le_cutCap [DecidableEq V] {W : V → V → ℝ} {s t : V} {f : V × V → ℝ}
    (hf : IsFeasibleFlow W s t f) {X : Finset V} (hs : s ∈ X) (ht : t ∉ X) :
    netOut f s ≤ cutCap W X := by
  rw [hf.netOut_eq_sub hs ht, cutCap]
  linarith [sum_le_sum (s := X) fun u _ => sum_le_sum (s := univ \ X) fun v _ => hf.2.1 u v,
    sum_nonneg (s := X) fun u _ => sum_nonneg (s := univ \ X) fun v _ => hf.1 v u]

/-- Existence of a maximum real flow by compactness of the feasible set. -/
private theorem exists_maxFlow {W : V → V → ℝ} (hW : ∀ u v, 0 ≤ W u v) (s t : V) :
    ∃ f, IsFeasibleFlow W s t f ∧
      ∀ g, IsFeasibleFlow W s t g → netOut g s ≤ netOut f s := by
  let S : Set (V × V → ℝ) := {f | IsFeasibleFlow W s t f}
  let box : Set (V × V → ℝ) := Set.univ.pi fun e => Set.Icc (0 : ℝ) (W e.1 e.2)
  have hbox_compact : IsCompact box := isCompact_univ_pi fun _ => isCompact_Icc
  have hS_sub : S ⊆ box := by
    intro f hf e _
    exact ⟨hf.1 e.1 e.2, hf.2.1 e.1 e.2⟩
  have hS_closed : IsClosed S := by
    have heq : S =
        (⋂ u : V, ⋂ v : V, {f : V × V → ℝ | 0 ≤ f (u, v)}) ∩
        (⋂ u : V, ⋂ v : V, {f : V × V → ℝ | f (u, v) ≤ W u v}) ∩
        (⋂ v : V, ⋂ _ : v ≠ s, ⋂ _ : v ≠ t,
          {f : V × V → ℝ | ∑ u, f (u, v) = ∑ w, f (v, w)}) := by
      ext f
      simp only [S, IsFeasibleFlow, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq, and_assoc]
    rw [heq]
    refine IsClosed.inter (IsClosed.inter ?_ ?_) ?_
    · exact isClosed_iInter fun u => isClosed_iInter fun v =>
        isClosed_le continuous_const (continuous_apply (u, v))
    · exact isClosed_iInter fun u => isClosed_iInter fun v =>
        isClosed_le (continuous_apply (u, v)) continuous_const
    · exact isClosed_iInter fun v => isClosed_iInter fun _ => isClosed_iInter fun _ =>
        isClosed_eq (by fun_prop) (by fun_prop)
  have hS_compact : IsCompact S := hbox_compact.of_isClosed_subset hS_closed hS_sub
  have hS_nonempty : S.Nonempty := ⟨0, fun _ _ => le_rfl, hW, fun _ _ _ => by simp⟩
  have hcont : ContinuousOn (fun f : V × V → ℝ => netOut f s) S := by
    unfold netOut
    fun_prop
  obtain ⟨f, hfS, hfmax⟩ := hS_compact.exists_isMaxOn hS_nonempty hcont
  exact ⟨f, hfS, fun g hg => hfmax hg⟩

private def Residual (W : V → V → ℝ) (f : V × V → ℝ) (u v : V) : Prop :=
  f (u, v) < W u v ∨ 0 < f (v, u)

private theorem le_add_mul_of_le {lo a d μ μ' : ℝ} (h₀ : 0 ≤ μ') (h₁ : μ' ≤ μ) (ha : lo ≤ a)
    (had : lo ≤ a + μ * d) : lo ≤ a + μ' * d := by
  rcases le_total 0 d with hd | hd
  · nlinarith [mul_nonneg h₀ hd]
  · nlinarith [mul_le_mul_of_nonpos_right h₁ hd]

private theorem add_mul_le_of_le {hi a d μ μ' : ℝ} (h₀ : 0 ≤ μ') (h₁ : μ' ≤ μ) (ha : a ≤ hi)
    (had : a + μ * d ≤ hi) : a + μ' * d ≤ hi := by
  rcases le_total 0 d with hd | hd
  · nlinarith [mul_le_mul_of_nonneg_right h₁ hd]
  · nlinarith [mul_nonpos_of_nonneg_of_nonpos h₀ hd]

private theorem exists_augmentation [DecidableEq V] {W : V → V → ℝ} {s : V} {f : V × V → ℝ}
    (hnn : ∀ e, 0 ≤ f e) (hcap : ∀ e, f e ≤ W e.1 e.2) {v : V}
    (hv : Relation.ReflTransGen (Residual W f) s v) :
    ∃ d : V × V → ℝ, ∃ μ : ℝ, 0 < μ ∧
      (∀ x, netOut d x = (if x = s then 1 else 0) - (if x = v then 1 else 0)) ∧
      ∀ e, 0 ≤ f e + μ * d e ∧ f e + μ * d e ≤ W e.1 e.2 := by
  induction hv with
  | refl =>
    refine ⟨0, 1, one_pos, fun x => by simp [netOut], fun e => ?_⟩
    simpa using ⟨hnn e, hcap e⟩
  | @tail v w _ hvw ih =>
    obtain ⟨d, μ, hμ, hnet, hb⟩ := ih
    suffices step : ∀ (e₀ : V × V) (σ r : ℝ), 0 < r →
        (∀ x, netOut (Pi.single e₀ σ) x =
          (if x = v then 1 else 0) - (if x = w then 1 else 0)) →
        (∀ μ', 0 ≤ μ' → μ' ≤ μ → μ' * (|d e₀| + 1) ≤ r →
          0 ≤ f e₀ + μ' * (d e₀ + σ) ∧ f e₀ + μ' * (d e₀ + σ) ≤ W e₀.1 e₀.2) →
        ∃ d : V × V → ℝ, ∃ μ : ℝ, 0 < μ ∧
          (∀ x, netOut d x = (if x = s then 1 else 0) - (if x = w then 1 else 0)) ∧
          ∀ e, 0 ≤ f e + μ * d e ∧ f e + μ * d e ≤ W e.1 e.2 by
      by_cases hfwd : f (v, w) < W v w
      · refine step (v, w) 1 (W v w - f (v, w)) (by linarith) (netOut_single v w 1) ?_
        intro μ' h₀ h₁ hr
        have hle : μ' * (d (v, w) + 1) ≤ μ' * (|d (v, w)| + 1) :=
          mul_le_mul_of_nonneg_left (by linarith [le_abs_self (d (v, w))]) h₀
        have hlo := le_add_mul_of_le h₀ h₁ (hnn (v, w)) (hb (v, w)).1
        constructor <;> nlinarith
      · have hbwd : 0 < f (w, v) := hvw.resolve_left hfwd
        refine step (w, v) (-1) (f (w, v)) hbwd (fun x => ?_) ?_
        · rw [netOut_single]
          split_ifs <;> ring
        · intro μ' h₀ h₁ hr
          have hle : μ' * (-(|d (w, v)|) - 1) ≤ μ' * (d (w, v) - 1) :=
            mul_le_mul_of_nonneg_left (by linarith [neg_abs_le (d (w, v))]) h₀
          have hhi := add_mul_le_of_le h₀ h₁ (hcap (w, v)) (hb (w, v)).2
          constructor <;> nlinarith
    intro e₀ σ r hr hsingle hmove
    have hpos : 0 < |d e₀| + 1 := by positivity
    refine ⟨d + Pi.single e₀ σ, min μ (r / (|d e₀| + 1)), lt_min hμ (div_pos hr hpos),
      fun x => ?_, fun e => ?_⟩
    · rw [netOut_add, hnet, hsingle]
      ring
    · have h₀ : 0 ≤ min μ (r / (|d e₀| + 1)) := (lt_min hμ (div_pos hr hpos)).le
      have h₁ : min μ (r / (|d e₀| + 1)) ≤ μ := min_le_left _ _
      by_cases he : e = e₀
      · subst he
        simpa using hmove _ h₀ h₁ ((le_div_iff₀ hpos).mp (min_le_right _ _))
      · simp only [Pi.add_apply, Pi.single_eq_of_ne he, add_zero]
        exact ⟨le_add_mul_of_le h₀ h₁ (hnn e) (hb e).1, add_mul_le_of_le h₀ h₁ (hcap e) (hb e).2⟩

/-- **Max-Flow Min-Cut Theorem** over `ℝ`: for nonnegative capacities `W` and distinct `s, t`,
there exist a feasible `s`–`t` flow `f` and an `s`–`t` cut `X` (`s ∈ X`, `t ∉ X`) such that
`netOut f s = cutCap W X`. -/
theorem exists_flow_eq_cutCap [DecidableEq V] {W : V → V → ℝ} (hW : ∀ u v, 0 ≤ W u v)
    {s t : V} (hst : s ≠ t) :
    ∃ f : V × V → ℝ, ∃ X : Finset V,
      IsFeasibleFlow W s t f ∧ s ∈ X ∧ t ∉ X ∧ netOut f s = cutCap W X := by
  classical
  obtain ⟨f, hf, hmax⟩ := exists_maxFlow hW s t
  let X : Finset V := univ.filter (Relation.ReflTransGen (Residual W f) s)
  have hsX : s ∈ X := mem_filter.mpr ⟨mem_univ s, Relation.ReflTransGen.refl⟩
  have htX : t ∉ X := by
    intro htX
    obtain ⟨d, μ, hμ, hnet, hb⟩ := exists_augmentation (fun e => hf.1 e.1 e.2)
      (fun e => hf.2.1 e.1 e.2) (mem_filter.mp htX).2
    have hfeas : IsFeasibleFlow W s t (f + μ • d) := by
      refine ⟨fun u v => (hb (u, v)).1, fun u v => (hb (u, v)).2, fun v hvs hvt => ?_⟩
      rw [eq_comm, ← sub_eq_zero, ← netOut]
      simp [netOut_add, netOut_smul, hnet, hf.netOut_eq_zero hvs hvt, hvs, hvt]
    have hle := hmax (f + μ • d) hfeas
    rw [netOut_add, netOut_smul, hnet] at hle
    simp only [↓reduceIte, hst, sub_zero, mul_one] at hle
    linarith
  have hsat : ∀ u ∈ X, ∀ v ∈ univ \ X, f (u, v) = W u v ∧ f (v, u) = 0 := by
    intro u hu v hv
    have hres : ¬ Residual W f u v := fun h =>
      (mem_sdiff.mp hv).2 (mem_filter.mpr ⟨mem_univ v, (mem_filter.mp hu).2.tail h⟩)
    simp only [Residual, not_or, not_lt] at hres
    exact ⟨le_antisymm (hf.2.1 u v) hres.1, le_antisymm hres.2 (hf.1 v u)⟩
  have hval : netOut f s = cutCap W X := by
    rw [hf.netOut_eq_sub hsX htX, cutCap,
      sum_congr rfl fun u hu => sum_congr rfl fun v hv => (hsat u hu v hv).1,
      sum_eq_zero fun u hu => sum_eq_zero fun v hv => (hsat u hu v hv).2, sub_zero]
  exact ⟨f, X, hf, hsX, htX, hval⟩

/-- If every `s`–`t` cut has capacity at least `M`, then there exists a feasible `s`–`t` flow of
value at least `M`. -/
theorem exists_feasibleFlow_ge_of_cutCap_ge [DecidableEq V] {W : V → V → ℝ}
    (hW : ∀ u v, 0 ≤ W u v) {s t : V} (hst : s ≠ t) {M : ℝ}
    (hcut : ∀ X : Finset V, s ∈ X → t ∉ X → M ≤ cutCap W X) :
    ∃ f : V × V → ℝ, IsFeasibleFlow W s t f ∧ M ≤ netOut f s := by
  obtain ⟨f, X, hf, hsX, htX, hval⟩ := exists_flow_eq_cutCap hW hst
  exact ⟨f, hf, hval ▸ hcut X hsX htX⟩

end

/-! ### 4-layer bipartite flow network on `{s, t} ∪ A ∪ B` -/

@[expose] public section

variable {ι : Type*}

/-- Vertices of the 4-layer bipartite flow network: `inl false = s`, `inl true = t`,
`inr (inl e)` for `e ∈ A`, and `inr (inr f)` for `f ∈ B`. -/
abbrev BipFlowVert (A B : Finset ι) := Bool ⊕ (↥A ⊕ ↥B)

/-- Source vertex `s` of `BipFlowVert A B`. -/
abbrev bipSource {A B : Finset ι} : BipFlowVert A B := Sum.inl false

/-- Sink vertex `t` of `BipFlowVert A B`. -/
abbrev bipSink {A B : Finset ι} : BipFlowVert A B := Sum.inl true

/-- Left vertex `e ∈ A` of `BipFlowVert A B`. -/
abbrev bipLeft {A B : Finset ι} (e : ↥A) : BipFlowVert A B := Sum.inr (Sum.inl e)

/-- Right vertex `f ∈ B` of `BipFlowVert A B`. -/
abbrev bipRight {A B : Finset ι} (f : ↥B) : BipFlowVert A B := Sum.inr (Sum.inr f)

/-- Edge capacities of the 4-layer bipartite network: `(s, e)` has capacity `β x_e`, `(e, f)` has
capacity `y_{e,f}`, `(f, t)` has capacity `β x_f`, and all other pairs have capacity `0`. -/
def bipCap (x : ι → ℝ) (y : ι → ι → ℝ) (β : ℝ) {A B : Finset ι} :
    BipFlowVert A B → BipFlowVert A B → ℝ
  | Sum.inl false, Sum.inr (Sum.inl e) => β * x e.1
  | Sum.inr (Sum.inl e), Sum.inr (Sum.inr f) => y e.1 f.1
  | Sum.inr (Sum.inr f), Sum.inl true => β * x f.1
  | _, _ => 0

end

public section

variable {ι : Type*}

theorem bipCap_nonneg {A B : Finset ι} {x : ι → ℝ} {y : ι → ι → ℝ} {β : ℝ}
    (hβ : 0 ≤ β) (hx : ∀ e, 0 ≤ x e) (hy : ∀ e f, 0 ≤ y e f) :
    ∀ u v : BipFlowVert A B, 0 ≤ bipCap x y β u v := by
  rintro (b₁ | (e₁ | f₁)) (b₂ | (e₂ | f₂))
  · cases b₁ <;> cases b₂ <;> simp [bipCap]
  · cases b₁
    · exact mul_nonneg hβ (hx e₂.1)
    · simp [bipCap]
  · cases b₁ <;> simp [bipCap]
  · cases b₂ <;> simp [bipCap]
  · simp [bipCap]
  · exact hy e₁.1 f₂.1
  · cases b₂
    · simp [bipCap]
    · exact mul_nonneg hβ (hx f₁.1)
  · simp [bipCap]
  · simp [bipCap]

/-- Capacity of an `s`–`t` cut `X` in the 4-layer bipartite network (`maxflow.tex:88`). -/
theorem cutCap_bipCap [DecidableEq ι] {A B : Finset ι} (x : ι → ℝ) (y : ι → ι → ℝ) (β : ℝ)
    {X : Finset (BipFlowVert A B)} (hs : bipSource ∈ X) (ht : bipSink ∉ X) :
    let S_A := A.filter (fun e => ∃ h : e ∈ A, bipLeft (B := B) ⟨e, h⟩ ∈ X)
    let S_B := B.filter (fun f => ∃ h : f ∈ B, bipRight (A := A) ⟨f, h⟩ ∈ X)
    cutCap (bipCap x y β) X =
      β * (∑ e ∈ A \ S_A, x e) + β * (∑ f ∈ S_B, x f) +
        ∑ e ∈ S_A, ∑ f ∈ B \ S_B, y e f := by
  classical
  intro S_A S_B
  have hcut_full : cutCap (bipCap x y β) X =
      ∑ u : BipFlowVert A B, ∑ v : BipFlowVert A B,
        if u ∈ X ∧ v ∉ X then bipCap x y β u v else 0 := by
    simp only [cutCap]
    symm
    rw [← sum_filter_add_sum_filter_not univ (· ∈ X)]
    have hnot : (∑ u ∈ univ.filter (fun u => ¬ u ∈ X), ∑ v : BipFlowVert A B,
        if u ∈ X ∧ v ∉ X then bipCap x y β u v else 0) = 0 := by
      refine sum_eq_zero fun u hu => sum_eq_zero fun v _ => ?_
      simp [(mem_filter.mp hu).2]
    rw [hnot, add_zero]
    have hfiltX : univ.filter (· ∈ X) = X := by ext u; simp
    rw [hfiltX]
    refine sum_congr rfl fun u hu => ?_
    simp only [hu, true_and]
    rw [← sum_filter]
    refine sum_congr ?_ fun _ _ => rfl
    ext v; simp
  rw [hcut_full]
  conv_lhs =>
    rw [Fintype.sum_sum_type, Fintype.sum_bool]
    arg 2
    rw [Fintype.sum_sum_type]
  have hT_zero : (∑ v : BipFlowVert A B,
      if (bipSink : BipFlowVert A B) ∈ X ∧ v ∉ X then bipCap x y β bipSink v else 0) = 0 := by
    refine sum_eq_zero fun v _ => by simp [ht]
  have hS_sum : (∑ v : BipFlowVert A B,
      if (bipSource : BipFlowVert A B) ∈ X ∧ v ∉ X then bipCap x y β bipSource v else 0) =
      β * ∑ e ∈ A \ S_A, x e := by
    rw [Fintype.sum_sum_type, Fintype.sum_bool, Fintype.sum_sum_type]
    have h1 : (if bipSource ∈ X ∧ (bipSink : BipFlowVert A B) ∉ X then
        bipCap x y β (A := A) (B := B) bipSource bipSink else 0) = 0 := by simp [bipCap]
    have h2 : (if bipSource ∈ X ∧ (bipSource : BipFlowVert A B) ∉ X then
        bipCap x y β (A := A) (B := B) bipSource bipSource else 0) = 0 := by simp
    have h3 : (∑ f : ↥B, if bipSource ∈ X ∧ bipRight (A := A) f ∉ X then
        bipCap x y β (A := A) (B := B) bipSource (bipRight f) else 0) = 0 :=
      sum_eq_zero fun f _ => by simp [bipCap]
    rw [h1, h2, h3, add_zero, zero_add, add_zero]
    simp only [hs, true_and, bipCap, mul_sum]
    have hcoe : (∑ e : ↥A, if bipLeft (B := B) e ∉ X then β * x e.1 else 0) =
        ∑ e ∈ A.attach, if bipLeft (B := B) e ∉ X then β * x e.1 else 0 := rfl
    rw [hcoe, ← sum_filter]
    refine sum_bij (fun e _ => e.1) ?_ ?_ ?_ ?_
    · intro e he
      rw [mem_filter] at he
      rw [mem_sdiff, mem_filter]
      exact ⟨e.2, fun h => he.2 (by rcases h.2 with ⟨_, hmem⟩; exact hmem)⟩
    · intro e₁ _ e₂ _ h; exact Subtype.ext h
    · intro e he
      rw [mem_sdiff, mem_filter] at he
      refine ⟨⟨e, he.1⟩, mem_filter.mpr ⟨mem_attach _ _, ?_⟩, rfl⟩
      intro hmem
      exact he.2 ⟨he.1, ⟨he.1, hmem⟩⟩
    · intro _ _; rfl
  have hB_sum : (∑ f : ↥B, ∑ v : BipFlowVert A B,
      if bipRight (A := A) f ∈ X ∧ v ∉ X then bipCap x y β (bipRight f) v else 0) =
      β * ∑ f ∈ S_B, x f := by
    have hinner : ∀ f : ↥B, (∑ v : BipFlowVert A B,
        if bipRight (A := A) f ∈ X ∧ v ∉ X then bipCap x y β (bipRight f) v else 0) =
        if bipRight (A := A) f ∈ X then β * x f.1 else 0 := by
      intro f
      rw [Fintype.sum_sum_type, Fintype.sum_bool, Fintype.sum_sum_type]
      simp [bipCap, ht]
    simp_rw [hinner]
    rw [mul_sum]
    have hcoe : (∑ f : ↥B, if bipRight (A := A) f ∈ X then β * x f.1 else 0) =
        ∑ f ∈ B.attach, if bipRight (A := A) f ∈ X then β * x f.1 else 0 := rfl
    rw [hcoe, ← sum_filter]
    refine sum_bij (fun f _ => f.1) ?_ ?_ ?_ ?_
    · intro f hf
      rw [mem_filter] at hf
      exact mem_filter.mpr ⟨f.2, f.2, hf.2⟩
    · intro f₁ _ f₂ _ h; exact Subtype.ext h
    · intro f hf
      rw [mem_filter] at hf
      rcases hf.2 with ⟨hfB, hmem⟩
      exact ⟨⟨f, hfB⟩, mem_filter.mpr ⟨mem_attach _ _, hmem⟩, rfl⟩
    · intro _ _; rfl
  have hA_sum : (∑ e : ↥A, ∑ v : BipFlowVert A B,
      if bipLeft (B := B) e ∈ X ∧ v ∉ X then bipCap x y β (bipLeft e) v else 0) =
      ∑ e ∈ S_A, ∑ f ∈ B \ S_B, y e f := by
    have hinner : ∀ e : ↥A, (∑ v : BipFlowVert A B,
        if bipLeft (B := B) e ∈ X ∧ v ∉ X then bipCap x y β (bipLeft e) v else 0) =
        if bipLeft (B := B) e ∈ X then ∑ f ∈ B \ S_B, y e.1 f else 0 := by
      intro e
      rw [Fintype.sum_sum_type, Fintype.sum_bool, Fintype.sum_sum_type]
      have h0 : (if bipLeft (B := B) e ∈ X ∧ (bipSink : BipFlowVert A B) ∉ X then
          bipCap x y β (A := A) (B := B) (bipLeft e) bipSink else 0) = 0 := by simp [bipCap]
      have h1 : (if bipLeft (B := B) e ∈ X ∧ (bipSource : BipFlowVert A B) ∉ X then
          bipCap x y β (A := A) (B := B) (bipLeft e) bipSource else 0) = 0 := by simp [bipCap]
      have h2 : (∑ e' : ↥A, if bipLeft (B := B) e ∈ X ∧ bipLeft (B := B) e' ∉ X then
          bipCap x y β (A := A) (B := B) (bipLeft e) (bipLeft e') else 0) = 0 :=
        sum_eq_zero fun _ _ => by simp [bipCap]
      rw [h0, h1, h2, add_zero, zero_add, zero_add]
      by_cases heX : bipLeft (B := B) e ∈ X
      · simp only [heX, true_and, ↓reduceIte, bipCap]
        have hcoe : (∑ f : ↥B, if bipRight (A := A) f ∉ X then y e.1 f.1 else 0) =
            ∑ f ∈ B.attach, if bipRight (A := A) f ∉ X then y e.1 f.1 else 0 := rfl
        rw [hcoe, ← sum_filter]
        refine sum_bij (fun f _ => f.1) ?_ ?_ ?_ ?_
        · intro f hf
          rw [mem_filter] at hf
          rw [mem_sdiff, mem_filter]
          exact ⟨f.2, fun h => hf.2 (by rcases h.2 with ⟨_, hmem⟩; exact hmem)⟩
        · intro f₁ _ f₂ _ h; exact Subtype.ext h
        · intro f hf
          rw [mem_sdiff, mem_filter] at hf
          refine ⟨⟨f, hf.1⟩, mem_filter.mpr ⟨mem_attach _ _, ?_⟩, rfl⟩
          intro hmem
          exact hf.2 ⟨hf.1, ⟨hf.1, hmem⟩⟩
        · intro _ _; rfl
      · simp only [heX, false_and, ↓reduceIte, sum_const_zero]
    simp_rw [hinner]
    have hcoe : (∑ e : ↥A, if bipLeft (B := B) e ∈ X then ∑ f ∈ B \ S_B, y e.1 f else 0) =
        ∑ e ∈ A.attach, if bipLeft (B := B) e ∈ X then ∑ f ∈ B \ S_B, y e.1 f else 0 := rfl
    rw [hcoe, ← sum_filter]
    refine sum_bij (fun e _ => e.1) ?_ ?_ ?_ ?_
    · intro e he
      rw [mem_filter] at he
      exact mem_filter.mpr ⟨e.2, e.2, he.2⟩
    · intro e₁ _ e₂ _ h; exact Subtype.ext h
    · intro e he
      rw [mem_filter] at he
      rcases he.2 with ⟨heA, hmem⟩
      exact ⟨⟨e, heA⟩, mem_filter.mpr ⟨mem_attach _ _, hmem⟩, rfl⟩
    · intro _ _; rfl
  rw [hT_zero, hS_sum, hA_sum, hB_sum]
  ring

/-- Extracting the middle-layer arc flows `z e f = fl (bipLeft e, bipRight f)` from a feasible
flow `fl` on `bipCap x y β`. -/
theorem feasible_bipCap_props [DecidableEq ι] {A B : Finset ι} {x : ι → ℝ} {y : ι → ι → ℝ} {β : ℝ}
    {fl : BipFlowVert A B × BipFlowVert A B → ℝ}
    (hfl : IsFeasibleFlow (bipCap x y β) bipSource bipSink fl) :
    let z : ι → ι → ℝ := fun e f =>
      if he : e ∈ A then if hf : f ∈ B then fl (bipLeft ⟨e, he⟩, bipRight ⟨f, hf⟩) else 0 else 0
    (∀ e ∈ A, ∀ f ∈ B, 0 ≤ z e f ∧ z e f ≤ y e f) ∧
    (∀ e ∈ A, ∑ f ∈ B, z e f ≤ β * x e) ∧
    (∀ f ∈ B, ∑ e ∈ A, z e f ≤ β * x f) ∧
    netOut fl bipSource = ∑ e ∈ A, ∑ f ∈ B, z e f := by
  intro z
  have hzero : ∀ u v : BipFlowVert A B, bipCap x y β u v = 0 → fl (u, v) = 0 := fun u v h0 =>
    le_antisymm (h0 ▸ hfl.2.1 u v) (hfl.1 u v)
  have hA_cons : ∀ e : ↥A, fl (bipSource, bipLeft e) = ∑ f : ↥B, fl (bipLeft e, bipRight f) := by
    intro e
    have hcons := hfl.2.2 (bipLeft e) (by simp) (by simp)
    rw [Fintype.sum_sum_type, Fintype.sum_bool, Fintype.sum_sum_type,
      Fintype.sum_sum_type, Fintype.sum_bool, Fintype.sum_sum_type] at hcons
    have hL1 : fl (bipSink, bipLeft e) = 0 := hzero _ _ rfl
    have hL2 : ∑ e' : ↥A, fl (bipLeft e', bipLeft e) = 0 := sum_eq_zero fun _ _ => hzero _ _ rfl
    have hL3 : ∑ f : ↥B, fl (bipRight f, bipLeft e) = 0 := sum_eq_zero fun _ _ => hzero _ _ rfl
    have hR1 : fl (bipLeft e, bipSink) = 0 := hzero _ _ rfl
    have hR2 : fl (bipLeft e, bipSource) = 0 := hzero _ _ rfl
    have hR3 : ∑ e' : ↥A, fl (bipLeft e, bipLeft e') = 0 := sum_eq_zero fun _ _ => hzero _ _ rfl
    linarith
  have hB_cons : ∀ f : ↥B, ∑ e : ↥A, fl (bipLeft e, bipRight f) = fl (bipRight f, bipSink) := by
    intro f
    have hcons := hfl.2.2 (bipRight f) (by simp) (by simp)
    rw [Fintype.sum_sum_type, Fintype.sum_bool, Fintype.sum_sum_type,
      Fintype.sum_sum_type, Fintype.sum_bool, Fintype.sum_sum_type] at hcons
    have hL1 : fl (bipSink, bipRight f) = 0 := hzero _ _ rfl
    have hL2 : fl (bipSource, bipRight f) = 0 := hzero _ _ rfl
    have hL3 : ∑ f' : ↥B, fl (bipRight f', bipRight f) = 0 := sum_eq_zero fun _ _ => hzero _ _ rfl
    have hR1 : fl (bipRight f, bipSource) = 0 := hzero _ _ rfl
    have hR2 : ∑ e : ↥A, fl (bipRight f, bipLeft e) = 0 := sum_eq_zero fun _ _ => hzero _ _ rfl
    have hR3 : ∑ f' : ↥B, fl (bipRight f, bipRight f') = 0 := sum_eq_zero fun _ _ => hzero _ _ rfl
    linarith
  have hsumB_eq : ∀ e : ↥A, ∑ f ∈ B, z e.1 f = ∑ f : ↥B, fl (bipLeft e, bipRight f) := by
    intro e
    rw [← sum_attach B]
    refine sum_congr rfl fun f _ => ?_
    simp [z, e.2, f.2]
  have hsumA_eq : ∀ f : ↥B, ∑ e ∈ A, z e f.1 = ∑ e : ↥A, fl (bipLeft e, bipRight f) := by
    intro f
    rw [← sum_attach A]
    refine sum_congr rfl fun e _ => ?_
    simp [z, e.2, f.2]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro e he f hf
    simp only [z, he, hf, ↓reduceDIte]
    exact ⟨hfl.1 _ _, hfl.2.1 _ _⟩
  · intro e he
    rw [hsumB_eq ⟨e, he⟩, ← hA_cons ⟨e, he⟩]
    exact hfl.2.1 bipSource (bipLeft ⟨e, he⟩)
  · intro f hf
    rw [hsumA_eq ⟨f, hf⟩, hB_cons ⟨f, hf⟩]
    exact hfl.2.1 (bipRight ⟨f, hf⟩) bipSink
  · rw [netOut, Fintype.sum_sum_type, Fintype.sum_bool, Fintype.sum_sum_type,
      Fintype.sum_sum_type, Fintype.sum_bool, Fintype.sum_sum_type]
    have h1 : fl (bipSource, bipSink) = 0 := hzero _ _ rfl
    have h2 : fl (bipSource, bipSource) = 0 := hzero _ _ rfl
    have h3 : ∑ f : ↥B, fl (bipSource, bipRight f) = 0 := sum_eq_zero fun _ _ => hzero _ _ rfl
    have h4 : fl (bipSink, bipSource) = 0 := hzero _ _ rfl
    have h5 : ∑ e : ↥A, fl (bipLeft e, bipSource) = 0 := sum_eq_zero fun _ _ => hzero _ _ rfl
    have h6 : ∑ f : ↥B, fl (bipRight f, bipSource) = 0 := sum_eq_zero fun _ _ => hzero _ _ rfl
    rw [h1, h2, h3, h4, h5, h6]
    simp only [add_zero, zero_add, sub_zero]
    rw [← sum_attach A]
    refine sum_congr rfl fun e _ => ?_
    rw [hA_cons e, ← hsumB_eq e]

end

end MetricTSP.MaxFlow
