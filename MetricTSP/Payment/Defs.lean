module

public import MetricTSP.Payment.Constants
public import MetricTSP.Hierarchy.Defs
public import MetricTSP.GoodEdges.Defs
public import MetricTSP.MaxFlow.RandEvent

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Reduction events, increase vectors, slack vector, and Theorem 7.1 (Section 7)

This file defines the Section 7 objects (`payment.tex:26–85, 102–107, 621–625`) used to prove the
Main Payment Theorem 4.33 (`thm:payment-main`):

* **Uniform subsampling** (`subsampleEvent`): realizes Footnote 1 (`payment.tex:26–27`) via
  acceptance functions (`MetricTSP/MaxFlow/RandEvent.lean`). For any randomized event `a` with
  `randProb μ a ≥ p`, `subsampleEvent μ a p T = (p / randProb μ a) * a T` has exact measure `p`
  under `μ` (`randProb_subsampleEvent`) and preserves the conditional distribution identically:
  `condRand μ (subsampleEvent μ a p) = condRand μ a` (`condRand_subsampleEvent`). In particular,
  subsampling preserves tree-conditioning independence for both bottom and top edges (where
  `payment.tex:43` omits "uniformly random" for top edges).
* **2-2 happiness** (`IsTwoTwoHappy`): formalizes "2-2 happy" (`payment.tex:39`), which is used
  without an explicit definition in Section 5 (`δ(u)_T = δ(v)_T = 2` and `u, v` trees, matching
  Definition 5.13).
* **Payment setup** (`PaymentSetup`): bundles the bottom reduction acceptance functions `ℛ_S`, the
  top reduction acceptance functions `ℛ_{(u,v), u}`, and the fractional matching amounts
  `m_{(u,v), u}` as pure data, separate from their validity conditions (`IsValidPaymentSetup`).
  `paymentSetupOfComponents` builds a `PaymentSetup` from max-flow events `ℰ_S`, top happy events
  `ℋ_{e,u}` with optional Case-3 shared pairs (`topRedEvent`), and a matching `m`, via
  `subsampleEvent`.
* **Reduction vector `r`** (`reduction`, `reductionSum`, `payment.tex:47–52`): explicitly sets
  `r_e = 0` for bad top edges and edges incident to `u₀` or `v₀` (see `corrections/paper.md`,
  "Section 7, the definitions of `r` and `s`").
* **Increase vectors `I_S`, `I_S(D)`, `I_{e,u}`, `I_e`** (`increaseBotOn`, `increaseBot`,
  `increaseBotUp`, `increaseBotAcross`, `increaseTopEnd`, `increaseTopBundle`,
  `payment.tex:61–76, 621–625`): `increaseTopEnd` guards against division by zero when
  `∑_{f ∈ δ→(u)} m_{f,u} = 0` (for example when `δ↑(u) = ∅`; see `corrections/paper.md`,
  "Section 7, the definition of `I_{e,u}` when `x(δ↑(u)) = 0`").
* **Slack vector `s`** (`slack`, `payment.tex:102–107`): sets `s_e = 0` outside `E_g` (where
  `payment.tex:102` misprints `E'` for `E_g`; see `corrections/paper.md`, "Section 7, the
  definitions of `r` and `s`").
* **Theorem 7.1** (`Theorem_7_1_For`, `thm:expI`, `payment.tex:80–85`):
  the expected increase bounds for good top edge bundles and bottom edge bundles (the global
  statement `Theorem_7_1_Statement` for the concrete setup `paymentSetup` is in
  `MetricTSP/Payment/Concrete.lean`).
-/

namespace MetricTSP

open Finset

@[expose] public section

/-! ### Uniform subsampling of randomized events (Footnote 1, `payment.tex:26–27`) -/

/-- Subsample a randomized event `a` to exact measure `p` under `μ` (Footnote 1 of Section 7,
`payment.tex:26–27`): `T ↦ (p / randProb μ a) * a T`. When `randProb μ a = 0`, this evaluates to
`0`. -/
noncomputable def subsampleEvent {ι : Type*} [Fintype ι]
    (μ a : Finset ι → ℝ) (p : ℝ) : Finset ι → ℝ :=
  fun T => (p / randProb μ a) * a T

section PaymentDefs

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {x₀ : Sym2 V → ℝ} {u₀ v₀ : V} {ε_η : ℝ}

/-! ### 2-2 happiness (`payment.tex:39`) -/

/-- A top edge bundle `(u, v)` is *2-2 happy* for tree `T` (`payment.tex:39`, matching
Definition 5.13 `probabilistic.tex:31`): `δ(u)_T = δ(v)_T = 2` and both `u` and `v` are trees in
`T`. -/
def IsTwoTwoHappy (H : Hierarchy x₀ u₀ v₀ ε_η) (u v : Finset V) (T : Finset (Sym2 V)) : Prop :=
  (cut H.E u ∩ T).card = 2 ∧ (cut H.E v ∩ T).card = 2 ∧
    IsTreeOn H.E u T ∧ IsTreeOn H.E v T

/-! ### Payment setup data (`PaymentSetup`) -/

/-- Pure data for the Section 7 reduction and payment construction (`payment.tex:30–77`):
bottom-edge reduction acceptance functions `ℛ_S`, top-edge reduction acceptance functions
`ℛ_{(u,v), u}`, and fractional matching amounts `m_{(u,v), u}`. -/
structure PaymentSetup (V : Type*) where
  /-- Bottom-edge reduction acceptance function `ℛ_S : 2^E → [0, 1]` for a polygon cut `S ∈ ℋ`. -/
  redBot : Finset V → Finset (Sym2 V) → ℝ
  /-- Top-edge reduction acceptance function `ℛ_{(u,v), u} : 2^E → [0, 1]` for an ordered pair
  `(u, v)` of distinct children of a degree cut `S` (the event with respect to endpoint `u`). -/
  redTop : Finset V → Finset V → Finset (Sym2 V) → ℝ
  /-- Fractional matching amount `m_{(u,v), u} ≥ 0` from Lemma 6.2 (`lem:matching`), for an ordered
  pair `(u, v)` of distinct children of a degree cut `S`. -/
  matchAmt : Finset V → Finset V → ℝ

/-! ### Reduction vector `r` (`payment.tex:47–52`) -/

open Classical in
/-- The reduction vector `r : 2^E → E → ℝ≥0` (`payment.tex:47–52`):
- If `e` is a bottom edge (`p(e) = S` a polygon cut), `r_e(T) = β x_e ℛ_S(T)`.
- If `e` is a good top edge with top cuts `f = (u, v)`,
  `r_e(T) = (1 / 2) τ x_e (ℛ_{(u,v), u}(T) + ℛ_{(u,v), v}(T))`.
- Otherwise (bad top edges and edges incident to `u₀` or `v₀`), `r_e(T) = 0`.

Departure from the paper: `payment.tex:48–51` omits the zero case for bad top edges and edges in
`δ({u₀, v₀})`, whereas `payment.tex:109` and Definition 5.13 (`probabilistic.tex:34`) specify that
bad edges and edges incident to `u₀, v₀` are never reduced. See `corrections/paper.md`, "Section 7,
the definitions of `r` and `s`". -/
noncomputable def reduction (H : Hierarchy x₀ u₀ v₀ ε_η) (μ : Finset (Sym2 V) → ℝ)
    (β : ℝ) (setup : PaymentSetup V) (T : Finset (Sym2 V)) (e : Sym2 V) : ℝ :=
  if H.IsBottomEdge e then
    β * x₀ e * setup.redBot (H.edgeParent e) T
  else if H.IsTopEdge e ∧ IsGoodEdge H μ epsHalf e then
    (1 / 2) * tau β * x₀ e *
      Sym2.lift ⟨fun u v => setup.redTop u v T + setup.redTop v u T,
        fun _ _ => add_comm _ _⟩ (H.topCuts e)
  else
    0

/-- Total reduction `r(D) = ∑_{f ∈ D} r_f` on a set of edges `D` (`payment.tex:62`). -/
noncomputable def reductionSum (H : Hierarchy x₀ u₀ v₀ ε_η) (μ : Finset (Sym2 V) → ℝ)
    (β : ℝ) (setup : PaymentSetup V) (T : Finset (Sym2 V)) (D : Finset (Sym2 V)) : ℝ :=
  ∑ f ∈ D, reduction H μ β setup T f

/-! ### Bottom-edge increase `I_S(D)` and `I_S` (`payment.tex:61–70, 621–625`) -/

open Classical in
/-- Bottom-edge increase `I_S(D)` restricted to a subset `D ⊆ δ(S)` (`payment.tex:621`,
`def:ISD`). -/
noncomputable def increaseBotOn (H : Hierarchy x₀ u₀ v₀ ε_η) (μ : Finset (Sym2 V) → ℝ)
    (β : ℝ) (setup : PaymentSetup V) (S : Finset V) (D : Finset (Sym2 V))
    (T : Finset (Sym2 V)) : ℝ :=
  (1 + ε_η) *
    (max (if ¬ H.IsLeftHappy S T then reductionSum H μ β setup T (H.polyA S ∩ D) else 0)
         (if ¬ H.IsRightHappy S T then reductionSum H μ β setup T (H.polyB S ∩ D) else 0) +
     if ¬ H.IsHappy S T then reductionSum H μ β setup T (H.polyC S ∩ D) else 0)

open Classical in
/-- Bottom-edge increase `I_S` for a polygon cut `S ∈ ℋ` (`payment.tex:64–70`,
`eq:IeBottom`). -/
noncomputable def increaseBot (H : Hierarchy x₀ u₀ v₀ ε_η) (μ : Finset (Sym2 V) → ℝ)
    (β : ℝ) (setup : PaymentSetup V) (S : Finset V) (T : Finset (Sym2 V)) : ℝ :=
  (1 + ε_η) *
    (max (if ¬ H.IsLeftHappy S T then reductionSum H μ β setup T (H.polyA S) else 0)
         (if ¬ H.IsRightHappy S T then reductionSum H μ β setup T (H.polyB S) else 0) +
     if ¬ H.IsHappy S T then reductionSum H μ β setup T (H.polyC S) else 0)

/-- Upward bottom-edge increase `I_S↑ = I_S(δ↑(S))` (`payment.tex:625`). -/
noncomputable def increaseBotUp (H : Hierarchy x₀ u₀ v₀ ε_η) (μ : Finset (Sym2 V) → ℝ)
    (β : ℝ) (setup : PaymentSetup V) (S : Finset V) (T : Finset (Sym2 V)) : ℝ :=
  increaseBotOn H μ β setup S (H.cutUp S) T

/-- Across bottom-edge increase `I_S→ = I_S(δ→(S))` (`payment.tex:625`). -/
noncomputable def increaseBotAcross (H : Hierarchy x₀ u₀ v₀ ε_η) (μ : Finset (Sym2 V) → ℝ)
    (β : ℝ) (setup : PaymentSetup V) (S : Finset V) (T : Finset (Sym2 V)) : ℝ :=
  increaseBotOn H μ β setup S (H.cutAcross S) T

/-! ### Top-edge increase `I_{e,u}` and `I_e` (`payment.tex:72–76`) -/

/-- Total matching amount `∑_{f ∈ δ→(u)} m_{f, u}` incident to a child `u` of `H.parent u`. Can be
`0` when `δ↑(u) = ∅` (see `corrections/paper.md`, "Section 7, the definition of `I_{e,u}` when
`x(δ↑(u)) = 0`"). -/
noncomputable def matchDenom (H : Hierarchy x₀ u₀ v₀ ε_η) (setup : PaymentSetup V)
    (u : Finset V) : ℝ :=
  ∑ w ∈ H.children (H.parent u) \ {u}, setup.matchAmt u w

open Classical in
/-- Top-edge increase `I_{(u,v), u}` for a top edge bundle `e = (u, v)` from endpoint `u`
(`payment.tex:73–76`, `eq:Ieu`).

Departure from the paper: when `matchDenom H setup u = 0` (which occurs when `δ↑(u) = ∅`),
Equation (33) would divide by `0`; we define `I_{(u,v), u} = 0` in that case. See
`corrections/paper.md`, "Section 7, the definition of `I_{e,u}` when `x(δ↑(u)) = 0`". -/
noncomputable def increaseTopEnd (H : Hierarchy x₀ u₀ v₀ ε_η) (μ : Finset (Sym2 V) → ℝ)
    (β : ℝ) (setup : PaymentSetup V) (u v : Finset V) (T : Finset (Sym2 V)) : ℝ :=
  if Odd (cut H.E u ∩ T).card ∧ matchDenom H setup u ≠ 0 then
    reductionSum H μ β setup T (H.cutUp u) * (setup.matchAmt u v / matchDenom H setup u)
  else
    0

/-- Total top-edge increase `I_{(u,v)} = I_{(u,v), u} + I_{(u,v), v}` for a top edge bundle
`e = (u, v)` (`payment.tex:76`). -/
noncomputable def increaseTopBundle (H : Hierarchy x₀ u₀ v₀ ε_η) (μ : Finset (Sym2 V) → ℝ)
    (β : ℝ) (setup : PaymentSetup V) (u v : Finset V) (T : Finset (Sym2 V)) : ℝ :=
  increaseTopEnd H μ β setup u v T + increaseTopEnd H μ β setup v u T

theorem increaseTopBundle_comm (H : Hierarchy x₀ u₀ v₀ ε_η) (μ : Finset (Sym2 V) → ℝ)
    (β : ℝ) (setup : PaymentSetup V) (u v : Finset V) (T : Finset (Sym2 V)) :
    increaseTopBundle H μ β setup u v T = increaseTopBundle H μ β setup v u T :=
  add_comm _ _

/-! ### Slack vector `s` (`payment.tex:102–107`) -/

open Classical in
/-- The slack vector `s : 2^E → E → ℝ` (`payment.tex:102–107`):
- For a bottom edge `e` with `p(e) = S` (a polygon cut), `s_e(T) = -r_e(T) + I_S(T) x_e`.
- For a good top edge `e` with top cuts `f = (u, v)`,
  `s_e(T) = -r_e(T) + I_f(T) * (x_e / x_f)`.
- For bad top edges and edges incident to `u₀` or `v₀`, `s_e(T) = 0`.

Departure from the paper: `payment.tex:102` misprints an undefined `E'` for `E_g` and omits the
zero case for bad edges and edges in `δ({u₀, v₀})`; setting `s_e = 0` outside `E_g` matches
`payment.tex:109` and Theorem 4.33 (ii). See `corrections/paper.md`, "Section 7, the definitions
of `r` and `s`". -/
noncomputable def slack (H : Hierarchy x₀ u₀ v₀ ε_η) (μ : Finset (Sym2 V) → ℝ)
    (β : ℝ) (setup : PaymentSetup V) (T : Finset (Sym2 V)) (e : Sym2 V) : ℝ :=
  if H.IsBottomEdge e then
    -reduction H μ β setup T e + increaseBot H μ β setup (H.edgeParent e) T * x₀ e
  else if H.IsTopEdge e ∧ IsGoodEdge H μ epsHalf e then
    -reduction H μ β setup T e +
      Sym2.lift ⟨fun u v => increaseTopBundle H μ β setup u v T,
        fun _ _ => add_comm _ _⟩ (H.topCuts e) *
        (x₀ e / H.bundleWeight (H.bundleOfPair (H.topCuts e)))
  else
    0

/-! ### Validity of a payment setup and concrete component builder -/

/-- The properties of a `PaymentSetup` used by the proof of Theorem 4.33 (`payment.tex:88–139`),
matching the specifications of the reduction events (`payment.tex:30–45`) and the Matching Lemma
(`lem:matching`, Lemma 6.2). -/
structure IsValidPaymentSetup (H : Hierarchy x₀ u₀ v₀ ε_η) (μ : Finset (Sym2 V) → ℝ)
    (setup : PaymentSetup V) : Prop where
  /-- Each bottom reduction acceptance function `ℛ_S` takes values in `[0, 1]`. -/
  redBot_isRandEvent : ∀ S ∈ H.polygonCuts, IsRandEvent (setup.redBot S)
  /-- Each bottom reduction event `ℛ_S` has exact measure `p` under `μ`. -/
  redBot_prob : ∀ S ∈ H.polygonCuts, randProb μ (setup.redBot S) = pConst
  /-- Whenever `ℛ_S` accepts a tree `T` in the support of `μ`, polygon `S` is happy. -/
  redBot_happy : ∀ S ∈ H.polygonCuts, ∀ T, μ T ≠ 0 → setup.redBot S T ≠ 0 → H.IsHappy S T
  /-- Each top reduction acceptance function `ℛ_{(u,v), u}` for a good top bundle takes values in
  `[0, 1]`. -/
  redTop_isRandEvent : ∀ S ∈ H.cuts, H.IsDegreeCut S →
    ∀ u ∈ H.children S, ∀ v ∈ H.children S, u ≠ v →
      IsGoodTopBundle H μ epsHalf u v → IsRandEvent (setup.redTop u v)
  /-- Each top reduction event `ℛ_{(u,v), u}` for a good top bundle has exact measure `p` under
  `μ`. -/
  redTop_prob : ∀ S ∈ H.cuts, H.IsDegreeCut S →
    ∀ u ∈ H.children S, ∀ v ∈ H.children S, u ≠ v →
      IsGoodTopBundle H μ epsHalf u v → randProb μ (setup.redTop u v) = pConst
  /-- Whenever `ℛ_{(u,v), u}` accepts a tree `T` in the support of `μ`, both `δ(u)_T = 2` and
  `δ(v)_T = 2` (since 2-1-1, 2-2, and 2-2-2 happiness all enforce degree 2 at both endpoints). -/
  redTop_deg_two : ∀ S ∈ H.cuts, H.IsDegreeCut S →
    ∀ u ∈ H.children S, ∀ v ∈ H.children S, u ≠ v →
      IsGoodTopBundle H μ epsHalf u v →
      ∀ T, μ T ≠ 0 → setup.redTop u v T ≠ 0 →
        (cut H.E u ∩ T).card = 2 ∧ (cut H.E v ∩ T).card = 2
  /-- Matching amounts are nonnegative. -/
  matchAmt_nonneg : ∀ S ∈ H.cuts, H.IsDegreeCut S →
    ∀ u ∈ H.children S, ∀ v ∈ H.children S, u ≠ v → 0 ≤ setup.matchAmt u v
  /-- Bad top edge bundles have matching amount `0` (`payment.tex:109`). -/
  matchAmt_bad_eq_zero : ∀ S ∈ H.cuts, H.IsDegreeCut S →
    ∀ u ∈ H.children S, ∀ v ∈ H.children S, u ≠ v →
      ¬ IsGoodTopBundle H μ epsHalf u v → setup.matchAmt u v = 0
  /-- Empty top edge bundles (`x_{(u,v)} = 0`) have matching amount `0` (from (`eq:uvbadematch`)
  since `F_u, F_v > 0`). -/
  matchAmt_empty_eq_zero : ∀ S ∈ H.cuts, H.IsDegreeCut S →
    ∀ u ∈ H.children S, ∀ v ∈ H.children S, u ≠ v →
      H.bundleWeight (H.topBundle u v) = 0 → setup.matchAmt u v = 0
  /-- If `∑_{f ∈ δ→(u)} m_{f,u} = 0`, then `x(δ↑(u)) = 0` (from (`eq:matchedamount`) since
  `Z_u ≥ 1 > 0`). -/
  matchDenom_eq_zero_imp : ∀ S ∈ H.cuts, H.IsDegreeCut S →
    ∀ u ∈ H.children S, matchDenom H setup u = 0 → H.bundleWeight (H.cutUp u) = 0

/-- The top-edge reduction predicate before subsampling (`payment.tex:35–45`):
if `u` is in Case 3 of Theorem 5.28 with fixed pair `case3Pair u = some (v₁, v₂)` and
`v ∈ {v₁, v₂}`, this is the shared intersection `happyTop u v₁ T ∧ happyTop u v₂ T`;
otherwise it is `happyTop u v T`. -/
def topRedEvent (happyTop : Finset V → Finset V → Finset (Sym2 V) → Prop)
    (case3Pair : Finset V → Option (Finset V × Finset V))
    (u v : Finset V) (T : Finset (Sym2 V)) : Prop :=
  (case3Pair u).elim (happyTop u v T) fun p =>
    if v = p.1 ∨ v = p.2 then happyTop u p.1 T ∧ happyTop u p.2 T else happyTop u v T

/-- Construct a `PaymentSetup` from the paper's Section 5–6 components via Footnote-1 uniform
subsampling (`payment.tex:26–45, 72`):
- `maxFlowEvt S`: the max-flow randomized event `ℰ_S` of Definition 5.8,
- `happyTop u v`: the happy predicate `ℋ_{(u,v), u}` of `payment.tex:36–42`,
- `case3Pair u`: the optional fixed pair `(v₁, v₂)` when `u` is in Case 3 (and not Case 1 or 2)
  of Theorem 5.28,
- `matchAmt u v`: the matching amounts `m_{(u,v), u}` from Lemma 6.2.

Departure from the paper: `payment.tex:43` asks only for arbitrary subsets of measure `p` of
`ℋ_{e,u}` and `ℋ_{e,v}`, omitting "uniformly random". Using `subsampleEvent` uniformly scales the
acceptance function by `p / q`, preserving conditional distributions and tree-conditioning
independence identically. -/
noncomputable def paymentSetupOfComponents (μ : Finset (Sym2 V) → ℝ)
    (maxFlowEvt : Finset V → Finset (Sym2 V) → ℝ)
    (happyTop : Finset V → Finset V → Finset (Sym2 V) → Prop)
    (case3Pair : Finset V → Option (Finset V × Finset V))
    (matchAmt : Finset V → Finset V → ℝ) : PaymentSetup V where
  redBot S := subsampleEvent μ (maxFlowEvt S) pConst
  redTop u v := subsampleEvent μ (randEventOfPred (topRedEvent happyTop case3Pair u v)) pConst
  matchAmt := matchAmt

/-! ### Theorem 7.1 (`thm:expI`, `payment.tex:80–85`) -/

/-- The expected increase bounds of **Theorem 7.1** (`thm:expI`, `payment.tex:80–85`) for a fixed
hierarchy `H`, distribution `μ`, parameter `β`, and payment setup `setup`:
- For every good top edge bundle `e = (u, v)` in a degree cut `S ∈ ℋ`,
  `E[I_e] ≤ (1 - ε_{1/1} / 6) p τ x_e`.
- For every bottom edge bundle (polygon cut) `S ∈ ℋ`,
  `E[I_S] ≤ 0.99994 β p`. -/
def Theorem_7_1_For (H : Hierarchy x₀ u₀ v₀ ε_η) (μ : Finset (Sym2 V) → ℝ)
    (β : ℝ) (setup : PaymentSetup V) : Prop :=
  (∀ S ∈ H.cuts, H.IsDegreeCut S →
    ∀ u ∈ H.children S, ∀ v ∈ H.children S, u ≠ v →
      IsGoodTopBundle H μ epsHalf u v →
      expect μ (increaseTopBundle H μ β setup u v) ≤
        (1 - epsOneOne / 6) * pConst * tau β * H.bundleWeight (H.topBundle u v)) ∧
  (∀ S ∈ H.polygonCuts,
    expect μ (increaseBot H μ β setup S) ≤ (99994 / 100000 : ℝ) * β * pConst)

end PaymentDefs

end -- @[expose] public section

public section

/-! ### Properties of `subsampleEvent` -/

section Subsample

variable {ι : Type*} [Fintype ι]

/-- Uniform subsampling of a randomized event `a` with `0 ≤ p ≤ randProb μ a` yields a valid
randomized event. -/
theorem isRandEvent_subsampleEvent {μ a : Finset ι → ℝ} {p : ℝ}
    (ha : IsRandEvent a) (hp0 : 0 ≤ p) (hple : p ≤ randProb μ a) :
    IsRandEvent (subsampleEvent μ a p) := by
  intro T
  unfold subsampleEvent
  by_cases hq : randProb μ a = 0
  · rw [hq, div_zero, zero_mul]
    exact ⟨le_rfl, zero_le_one⟩
  · have hq_pos : 0 < randProb μ a := lt_of_le_of_ne (hp0.trans hple) (Ne.symm hq)
    have hfrac_nn : 0 ≤ p / randProb μ a := div_nonneg hp0 hq_pos.le
    have hfrac_le : p / randProb μ a ≤ 1 := (div_le_one hq_pos).mpr hple
    exact ⟨mul_nonneg hfrac_nn (ha T).1,
      (mul_le_mul hfrac_le (ha T).2 (ha T).1 zero_le_one).trans_eq (one_mul 1)⟩

/-- Uniform subsampling gives exact probability `p` whenever `randProb μ a ≠ 0`. -/
theorem randProb_subsampleEvent {μ a : Finset ι → ℝ} {p : ℝ} (hq : randProb μ a ≠ 0) :
    randProb μ (subsampleEvent μ a p) = p := by
  unfold randProb subsampleEvent
  have h : ∑ T, μ T * (p / randProb μ a * a T) =
      (p / randProb μ a) * ∑ T, μ T * a T := by
    rw [mul_sum]
    exact sum_congr rfl fun T _ => by ring
  rw [h]
  change (p / randProb μ a) * randProb μ a = p
  exact div_mul_cancel₀ p hq

/-- Uniform subsampling preserves the conditional distribution identically:
`condRand μ (subsampleEvent μ a p) = condRand μ a` whenever `0 < p` and `randProb μ a ≠ 0`. -/
theorem condRand_subsampleEvent {μ a : Finset ι → ℝ} {p : ℝ}
    (hp : 0 < p) (hq : randProb μ a ≠ 0) :
    condRand μ (subsampleEvent μ a p) = condRand μ a := by
  ext T
  simp only [condRand, randProb_subsampleEvent hq, subsampleEvent]
  field_simp [hp.ne', hq]

theorem subsampleEvent_eq_zero_of_eq_zero {μ a : Finset ι → ℝ} {p : ℝ} {T : Finset ι}
    (h : a T = 0) : subsampleEvent μ a p T = 0 := by
  simp [subsampleEvent, h]

theorem subsampleEvent_ne_zero_imp {μ a : Finset ι → ℝ} {p : ℝ} {T : Finset ι}
    (h : subsampleEvent μ a p T ≠ 0) : a T ≠ 0 := by
  intro ha0
  exact h (subsampleEvent_eq_zero_of_eq_zero ha0)

theorem dependsOn_subsampleEvent [DecidableEq ι] {μ a : Finset ι → ℝ} {p : ℝ} {F : Finset ι}
    (ha : DependsOn a F) : DependsOn (subsampleEvent μ a p) F := by
  intro A B hAB
  simp only [subsampleEvent, ha A B hAB]

end Subsample

end -- public section

end MetricTSP
