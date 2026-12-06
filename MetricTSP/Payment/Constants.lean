module

public import MetricTSP.Overview.MainTechnical
public import MetricTSP.MaxFlow.Event

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Constants for reduction and payment (Section 7)

This file defines the global constants of (`eq:constants`, `payment.tex:90–92`), the matching
parameters of (`eq:matching-params`, `payment.tex:72`), and the exact expected-decrease constant
of (`eq:epsP`, `payment.tex:136`), matching Table 1 (`payment.tex:141–159`):

* `epsHalf = 0.0002 = 1 / 5000` (`ε_{1/2}`)
* `epsOneOne = epsHalf / 12 = 1 / 60000` (`ε_{1/1}`)
* `pConst = 0.005 * epsHalf ^ 2 = 2 * 10⁻¹⁰` (`p`)
* `epsM = 0.00025 = 1 / 4000` (`ε_M`, imported from `MetricTSP/MaxFlow/Event.lean`)
* `tauRatio = 0.571 = 571 / 1000` and `tau β = tauRatio * β` (`τ = 0.571 β`)
* `alphaMatch ε_η = 2 * ε_η` (`α`)
* `epsB = 21 * epsHalf = 21 / 5000` (`ε_B`)
* `epsF = 1 / 10` (`ε_F`)
* `epsPExact = (epsOneOne / 6) * pConst * tauRatio = 571 / (1.8 * 10¹⁸)` (exact `ε_P` of
  (`eq:epsP`), proved to satisfy `epsP ≤ epsPExact` where `epsP = 3.12 * 10⁻¹⁶` is the lower
  bound from `MetricTSP/Overview/MainTechnical.lean`).

It also proves the exact rational inequalities on these constants used in the proof of Theorem 4.33
(`payment.tex:88–139`) and in Sections 7.1–7.2.
-/

namespace MetricTSP

@[expose] public section

/-- `ε_{1/2} = 0.0002` (`eq:constants`, `payment.tex:91`): half-edge threshold. -/
noncomputable def epsHalf : ℝ := 2 / 10000

/-- `ε_{1/1} = ε_{1/2} / 12` (`eq:constants`, `payment.tex:91`): degree-partitioning threshold. -/
noncomputable def epsOneOne : ℝ := epsHalf / 12

/-- `p = 0.005 * ε_{1/2}²` (`eq:constants`, `payment.tex:91`): reduction event measure. -/
noncomputable def pConst : ℝ := (5 / 1000 : ℝ) * epsHalf ^ 2

/-- The ratio `τ / β = 0.571` (`eq:constants`, `payment.tex:91`). -/
noncomputable def tauRatio : ℝ := 571 / 1000

/-- `τ = 0.571 * β` (`eq:constants`, `payment.tex:91`): top-edge decrease parameter. -/
noncomputable def tau (β : ℝ) : ℝ := tauRatio * β

/-- `α = 2 * ε_η` (`eq:matching-params`, `payment.tex:72`): matching slack parameter. -/
noncomputable def alphaMatch (ε_η : ℝ) : ℝ := 2 * ε_η

/-- `ε_B = 21 * ε_{1/2}` (`eq:matching-params`, `payment.tex:72`): matching parameter. -/
noncomputable def epsB : ℝ := 21 * epsHalf

/-- `ε_F = 1 / 10` (`eq:matching-params`, `payment.tex:72`): fractionality threshold. -/
noncomputable def epsF : ℝ := 1 / 10

/-- Exact `ε_P = (ε_{1/1} / 6) * p * (τ / β)` from (`eq:epsP`, `payment.tex:136`). -/
noncomputable def epsPExact : ℝ := (epsOneOne / 6) * pConst * tauRatio

end -- @[expose] public section

public section

/-! ### Exact rational values and signs -/

theorem epsHalf_eq : epsHalf = 1 / 5000 := by
  unfold epsHalf; norm_num

theorem epsOneOne_eq : epsOneOne = 1 / 60000 := by
  unfold epsOneOne epsHalf; norm_num

theorem pConst_eq : pConst = 1 / 5000000000 := by
  unfold pConst epsHalf; norm_num

theorem epsM_eq : epsM = 1 / 4000 := rfl

theorem epsB_eq : epsB = 21 / 5000 := by
  unfold epsB epsHalf; norm_num

theorem epsF_eq : epsF = 1 / 10 := rfl

theorem epsPExact_eq : epsPExact = 571 / 1800000000000000000 := by
  unfold epsPExact epsOneOne pConst tauRatio epsHalf; norm_num

theorem epsHalf_pos : 0 < epsHalf := by
  unfold epsHalf; norm_num

theorem epsOneOne_pos : 0 < epsOneOne := by
  unfold epsOneOne epsHalf; norm_num

theorem pConst_pos : 0 < pConst := by
  unfold pConst epsHalf; norm_num

theorem epsM_pos : 0 < epsM := by
  unfold epsM; norm_num

theorem tauRatio_pos : 0 < tauRatio := by
  unfold tauRatio; norm_num

theorem tauRatio_le_one : tauRatio ≤ 1 := by
  unfold tauRatio; norm_num

theorem tau_pos {β : ℝ} (hβ : 0 < β) : 0 < tau β :=
  mul_pos tauRatio_pos hβ

theorem tau_nonneg {β : ℝ} (hβ : 0 ≤ β) : 0 ≤ tau β :=
  mul_nonneg tauRatio_pos.le hβ

theorem tau_le_beta {β : ℝ} (hβ : 0 ≤ β) : tau β ≤ β := by
  unfold tau tauRatio; linarith

theorem epsB_pos : 0 < epsB := by
  unfold epsB epsHalf; norm_num

theorem epsB_lt_one : epsB < 1 := by
  unfold epsB epsHalf; norm_num

theorem epsB_le_three_fifths : epsB ≤ 3 / 5 := by
  unfold epsB epsHalf; norm_num

theorem epsF_pos : 0 < epsF := by
  unfold epsF; norm_num

theorem epsPExact_pos : 0 < epsPExact := by
  unfold epsPExact epsOneOne pConst tauRatio epsHalf; norm_num

/-! ### Key constant inequalities for Theorem 4.33 and Section 7 -/

/-- Lower bound in (`eq:epsP`, `payment.tex:136`): `ε_P = 3.12 · 10⁻¹⁶ ≤ epsPExact`. -/
theorem epsP_le_epsPExact : epsP ≤ epsPExact := by
  unfold epsP epsPExact epsOneOne pConst tauRatio epsHalf; norm_num

/-- Intermediate bound in (`eq:epsP`, `payment.tex:136`): `0.000039 * ε_{1/2}³ ≤ epsPExact`. -/
theorem epsP_mid_le_epsPExact : (39 / 1000000 : ℝ) * epsHalf ^ 3 ≤ epsPExact := by
  unfold epsPExact epsOneOne pConst tauRatio epsHalf; norm_num

/-- Top-edge decrease coefficient identity: `(ε_{1/1} / 6) * p * τ = epsPExact * β`. -/
theorem top_decrease_coeff (β : ℝ) :
    (epsOneOne / 6) * pConst * tau β = epsPExact * β := by
  unfold epsPExact tau; ring

/-- Bottom-edge slack dominates `epsPExact` (`payment.tex:130`):
`epsPExact ≤ 0.00006 * p`, so `-0.00006 * p * β ≤ -epsPExact * β ≤ -epsP * β`. -/
theorem epsPExact_le_bottom_slack : epsPExact ≤ (6 / 100000 : ℝ) * pConst := by
  unfold epsPExact epsOneOne pConst tauRatio epsHalf; norm_num

theorem epsP_le_bottom_slack : epsP ≤ (6 / 100000 : ℝ) * pConst :=
  epsP_le_epsPExact.trans epsPExact_le_bottom_slack

/-- Max-flow event probability dominates `p` (`payment.tex:33`, Corollary 5.9 (i)):
`p ≤ 0.0245 * ε_M²`. -/
theorem pConst_le_maxFlowProb : pConst ≤ (245 / 10000 : ℝ) * epsM ^ 2 := by
  unfold pConst epsHalf epsM; norm_num

/-- Good-half-edge probability dominates `p` (`payment.tex:43`):
`p ≤ (1 - ε_η) * (3 * ε_{1/2})` whenever `ε_η ≤ 1 / 10¹⁰`. -/
theorem pConst_le_goodHalfProb {ε_η : ℝ} (hε : ε_η ≤ 1 / 10 ^ 10) :
    pConst ≤ (1 - ε_η) * (3 * epsHalf) := by
  unfold pConst epsHalf; linarith

/-- Under `ε_η ≤ 1 / 10¹⁰`, `ε_η` satisfies all smallness bounds required across Sections 5–7. -/
theorem epsEta_le_epsHalf_sq {ε_η : ℝ} (hε : ε_η ≤ 1 / 10 ^ 10) :
    ε_η ≤ epsHalf ^ 2 := by
  unfold epsHalf; linarith

theorem epsEta_le_epsOneOne_div_hundred {ε_η : ℝ} (hε : ε_η ≤ 1 / 10 ^ 10) :
    ε_η ≤ epsOneOne / 100 := by
  unfold epsOneOne epsHalf; linarith

theorem epsEta_le_epsM_div_three_hundred {ε_η : ℝ} (hε : ε_η ≤ 1 / 10 ^ 10) :
    ε_η ≤ epsM / 300 := by
  unfold epsM; linarith

theorem epsEta_le_epsM_sq {ε_η : ℝ} (hε : ε_η ≤ 1 / 10 ^ 10) :
    ε_η ≤ epsM ^ 2 := by
  unfold epsM; linarith

/-- Under `ε_η ≤ 1 / 10¹⁰`, `660 * ε_η < ε_M` (the hypothesis of `maxFlowEvent` /
`corollary_5_9`). -/
theorem six_sixty_epsEta_lt_epsM {ε_η : ℝ} (hε : ε_η ≤ 1 / 10 ^ 10) :
    660 * ε_η < epsM := by
  unfold epsM; linarith

/-- Polygon-payment inequality (`payment.tex:116`): `(1 + ε_η) * (1 - ε_η / 2) ≥ 1` for
`0 ≤ ε_η ≤ 1`. -/
theorem one_le_one_add_mul_one_sub_half {ε_η : ℝ} (h0 : 0 ≤ ε_η) (h1 : ε_η ≤ 1) :
    1 ≤ (1 + ε_η) * (1 - ε_η / 2) := by
  nlinarith

/-- Degree-cut good-edge fraction bound (`payment.tex:99`):
`1 - 10 * ε_{1/2} ≥ 3 / 4`. -/
theorem three_fourths_le_one_sub_ten_epsHalf : (3 / 4 : ℝ) ≤ 1 - 10 * epsHalf := by
  unfold epsHalf; norm_num

end -- public section

end MetricTSP
