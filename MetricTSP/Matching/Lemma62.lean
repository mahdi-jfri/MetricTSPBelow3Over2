module

public import MetricTSP.Matching.Defs

import MetricTSP.Matching.CutInequalities
import MetricTSP.Matching.FlowNetwork
import MetricTSP.Hierarchy.Basic
import MetricTSP.Cuts.NearMinCuts
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# The Matching Lemma (Lemma 6.2)

Formalization of the proof of **Lemma 6.2** (`lem:matching`, `matching.tex:205–348`):

* Counting bounds on bad bundles from Theorem 5.14 (`BadEdgeProps`):
  - `two_mul_badBundlePairs_card_le`: `2 * |badBundlePairs| ≤ |𝒜(S)|`, and equality forces every
    child `u ∈ 𝒜(S)` to be incident to a bad bundle.
  - `card_badInW_le_card_badAtomsW`: for any `W ⊆ 𝒜(S)`, the number `k` of bad bundles incident to
    `W` is at most the number `m_B` of atoms in `W` incident to a bad bundle (`k ≤ m_B ≤ |W|`).
* **Claim 6.5** (`claim_6_5`, `matching.tex:229–294`): the cut `A = {s}` has capacity at least
  `c(t) = ∑_{u ∈ 𝒜(S)} x(δ↑(u)) F_u Z_u`, proved via Equations (28)–(29) and the four cases
  `|𝒜(S)| = 3` (using Lemma 6.4), `|𝒜(S)| ≥ 5`, `|𝒜(S)| = 4` with `k ≤ 1`, and `|𝒜(S)| = 4` with
  `k = 2`.
* **Equation (30)** (`eq_30_cut_bound`, `matching.tex:299–348`): for every nonempty `W ⊊ 𝒜(S)`,
  `(1 + 2 ε_η) x_G(δ→(W)) ≥ c(W, t)`, proved via Lemma 6.3, Lemma 2.7 (`lem:shared-edges`), and
  Theorem 5.14 (`BadEdgeProps`).
* `lemma_6_2`: **Lemma 6.2** (`lem:matching`) for any degree cut `S ∈ ℋ` satisfying
  `BadEdgeProps H μ ε₁₂ S`, handling both singleton leaf cuts (vacuously) and non-leaf degree cuts
  (`|𝒜(S)| ≥ 3`) via `exists_matching_flow` at `ε_{B,0} = 21 ε_{1/2}` and monotonicity in `ε_B` and
  `α`.
* `lemma_6_2_of_theorem_5_14`: derives `Lemma_6_2_Statement` directly from Theorem 5.14.
-/

public section

namespace MetricTSP

open Finset MetricTSP.Matching

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {x₀ : Sym2 V → ℝ} {u₀ v₀ : V} {ε_η : ℝ}

/-! ### Counting bad bundles and bad-incident atoms -/

/-- Under `BadEdgeProps`, any two bad bundles in `S` sharing an endpoint `u ∈ 𝒜(S)` are equal. -/
private theorem badBundlePair_eq_of_mem (H : Hierarchy x₀ u₀ v₀ ε_η)
    {μ : Finset (Sym2 V) → ℝ} {ε₁₂ : ℝ} {S : Finset V}
    (hbad : BadEdgeProps H μ ε₁₂ S) {u : Finset V} (hu : u ∈ H.children S)
    {p₁ p₂ : Sym2 (Finset V)}
    (hp₁ : p₁ ∈ badBundlePairs H μ ε₁₂ S) (hp₂ : p₂ ∈ badBundlePairs H μ ε₁₂ S)
    (hu₁ : u ∈ p₁) (hu₂ : u ∈ p₂) : p₁ = p₂ := by
  rcases (mem_badBundlePairs_iff H).mp hp₁ with ⟨hp₁T, hp₁B⟩
  rcases (mem_badBundlePairs_iff H).mp hp₂ with ⟨hp₂T, hp₂B⟩
  rcases (mem_topBundlePairs_iff H).mp hp₁T with ⟨a₁, ha₁, b₁, hb₁, hab₁, rfl⟩
  rcases (mem_topBundlePairs_iff H).mp hp₂T with ⟨a₂, ha₂, b₂, hb₂, hab₂, rfl⟩
  rcases Sym2.mem_iff.mp hu₁ with rfl | rfl <;> rcases Sym2.mem_iff.mp hu₂ with rfl | rfl
  · have hEq := hbad.2 u hu b₁ hb₁ b₂ hb₂ hab₁ hab₂ hp₁B hp₂B
    rw [hEq]
  · have hEq := hbad.2 u hu b₁ hb₁ a₂ ha₂ hab₁ hab₂.symm hp₁B
      ((isBadTopBundle_comm H μ ε₁₂ a₂ u).mp hp₂B)
    rw [hEq, Sym2.eq_swap]
  · have hEq := hbad.2 u hu a₁ ha₁ b₂ hb₂ hab₁.symm hab₂
      ((isBadTopBundle_comm H μ ε₁₂ a₁ u).mp hp₁B) hp₂B
    rw [hEq, Sym2.eq_swap]
  · have hEq := hbad.2 u hu a₁ ha₁ a₂ ha₂ hab₁.symm hab₂.symm
      ((isBadTopBundle_comm H μ ε₁₂ a₁ u).mp hp₁B)
      ((isBadTopBundle_comm H μ ε₁₂ a₂ u).mp hp₂B)
    rw [hEq]

/-- Under `BadEdgeProps`, every atom `u ∈ 𝒜(S)` is incident to at most one bad bundle. -/
private theorem card_badBundlePairs_filter_mem_le_one (H : Hierarchy x₀ u₀ v₀ ε_η)
    {μ : Finset (Sym2 V) → ℝ} {ε₁₂ : ℝ} {S : Finset V}
    (hbad : BadEdgeProps H μ ε₁₂ S) {u : Finset V} (hu : u ∈ H.children S) :
    ((badBundlePairs H μ ε₁₂ S).filter fun p => u ∈ p).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro p₁ hp₁ p₂ hp₂
  exact badBundlePair_eq_of_mem H hbad hu (mem_filter.mp hp₁).1 (mem_filter.mp hp₂).1
    (mem_filter.mp hp₁).2 (mem_filter.mp hp₂).2

/-- Double counting on bad bundles: `2 * |badBundlePairs| ≤ |𝒜(S)|`, and when equality holds
every child `u ∈ 𝒜(S)` is incident to a bad bundle. -/
private theorem two_mul_badBundlePairs_card_le (H : Hierarchy x₀ u₀ v₀ ε_η)
    {μ : Finset (Sym2 V) → ℝ} {ε₁₂ : ℝ} {S : Finset V}
    (hbad : BadEdgeProps H μ ε₁₂ S) :
    2 * (badBundlePairs H μ ε₁₂ S).card ≤ (H.children S).card ∧
    (2 * (badBundlePairs H μ ε₁₂ S).card = (H.children S).card →
      ∀ u ∈ H.children S, ∃ v ∈ H.children S, u ≠ v ∧ IsBadTopBundle H μ ε₁₂ u v) := by
  have hdouble : 2 * (badBundlePairs H μ ε₁₂ S).card =
      ∑ u ∈ H.children S, ((badBundlePairs H μ ε₁₂ S).filter fun p => u ∈ p).card := by
    calc 2 * (badBundlePairs H μ ε₁₂ S).card
        = ∑ p ∈ badBundlePairs H μ ε₁₂ S, ((H.children S).filter fun u => u ∈ p).card := by
          rw [mul_comm, ← smul_eq_mul, ← sum_const]
          symm
          refine sum_congr rfl fun p hp => ?_
          rcases (mem_topBundlePairs_iff H).mp ((mem_badBundlePairs_iff H).mp hp).1 with
            ⟨a, ha, b, hb, hab, rfl⟩
          have hfilt : (H.children S).filter (fun u => u ∈ s(a, b)) = {a, b} := by
            ext u; simp only [mem_filter, Sym2.mem_iff, mem_insert, mem_singleton]
            exact ⟨fun h => h.2, fun h => ⟨by rcases h with rfl | rfl <;> assumption, h⟩⟩
          rw [hfilt, card_pair hab]
      _ = ∑ p ∈ badBundlePairs H μ ε₁₂ S, ∑ u ∈ H.children S, if u ∈ p then 1 else 0 := by
          refine sum_congr rfl fun p _ => ?_
          rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
      _ = ∑ u ∈ H.children S, ∑ p ∈ badBundlePairs H μ ε₁₂ S, if u ∈ p then 1 else 0 := sum_comm
      _ = ∑ u ∈ H.children S, ((badBundlePairs H μ ε₁₂ S).filter fun p => u ∈ p).card := by
          refine sum_congr rfl fun u _ => ?_
          rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
  have hle : ∑ u ∈ H.children S, ((badBundlePairs H μ ε₁₂ S).filter fun p => u ∈ p).card ≤
      ∑ _u ∈ H.children S, (1 : ℕ) :=
    sum_le_sum fun u hu => card_badBundlePairs_filter_mem_le_one H hbad hu
  have hones : ∑ _u ∈ H.children S, (1 : ℕ) = (H.children S).card := by simp
  refine ⟨by omega, fun heq u hu => ?_⟩
  have hsum_eq : ∑ w ∈ H.children S, ((badBundlePairs H μ ε₁₂ S).filter fun p => w ∈ p).card =
      ∑ _w ∈ H.children S, (1 : ℕ) := by omega
  have hu1 : ((badBundlePairs H μ ε₁₂ S).filter fun p => u ∈ p).card = 1 :=
    (sum_eq_sum_iff_of_le (fun w hw => card_badBundlePairs_filter_mem_le_one H hbad hw)).mp
      hsum_eq u hu
  obtain ⟨p, hp⟩ := card_pos.mp (by omega : 0 < ((badBundlePairs H μ ε₁₂ S).filter (u ∈ ·)).card)
  rcases mem_filter.mp hp with ⟨hpB, hup⟩
  rcases (mem_badBundlePairs_iff H).mp hpB with ⟨hpT, hpBad⟩
  rcases (mem_topBundlePairs_iff H).mp hpT with ⟨a, ha, b, hb, hab, rfl⟩
  rcases Sym2.mem_iff.mp hup with rfl | rfl
  · exact ⟨b, hb, hab, hpBad⟩
  · exact ⟨a, ha, hab.symm, (isBadTopBundle_comm H μ ε₁₂ a u).mp hpBad⟩

/-- For `W ⊆ 𝒜(S)`, the number `k` of bad bundles meeting `W` is at most the number `m_B` of
atoms in `W` incident to a bad bundle (`k ≤ m_B ≤ |W|`). -/
private theorem card_badInW_le_card_badAtomsW (H : Hierarchy x₀ u₀ v₀ ε_η)
    {μ : Finset (Sym2 V) → ℝ} {ε₁₂ : ℝ} {S : Finset V}
    (hbad : BadEdgeProps H μ ε₁₂ S) {W : Finset (Finset V)} (hW : W ⊆ H.children S) :
    let badInW := (badBundlePairs H μ ε₁₂ S).filter fun p => ∃ u ∈ W, u ∈ p
    let badAtomsW := W.filter fun u => ∃ p ∈ badBundlePairs H μ ε₁₂ S, u ∈ p
    badInW.card ≤ badAtomsW.card := by
  classical
  intro badInW badAtomsW
  let φ : Sym2 (Finset V) → Finset V := fun p =>
    if h : ∃ u ∈ W, u ∈ p then h.choose else ∅
  refine Finset.card_le_card_of_injOn φ ?_ ?_
  · intro p hp
    rcases mem_filter.mp hp with ⟨hpB, hex⟩
    have hφ : φ p = hex.choose := by simp [φ, hex]
    rw [hφ]
    exact mem_filter.mpr ⟨hex.choose_spec.1, p, hpB, hex.choose_spec.2⟩
  · intro p₁ hp₁ p₂ hp₂ heq
    rcases mem_filter.mp hp₁ with ⟨hp₁B, hex₁⟩
    rcases mem_filter.mp hp₂ with ⟨hp₂B, hex₂⟩
    have hφ₁ : φ p₁ = hex₁.choose := by simp [φ, hex₁]
    have hφ₂ : φ p₂ = hex₂.choose := by simp [φ, hex₂]
    have hu_eq : hex₁.choose = hex₂.choose := by rw [← hφ₁, ← hφ₂, heq]
    have huC : hex₁.choose ∈ H.children S := hW hex₁.choose_spec.1
    exact badBundlePair_eq_of_mem H hbad huC hp₁B hp₂B hex₁.choose_spec.2
      (hu_eq ▸ hex₂.choose_spec.2)

/-! ### Equations (28) and (29) and Claim 6.5 -/

/-- **Equation (28)** (`eq:bound-ct`, `matching.tex:233–236`):
upper bound on the total sink capacity `c(t) = ∑_{u ∈ 𝒜(S)} x(δ↑(u)) F_u Z_u`. -/
private theorem sinkCap_sum_le (H : Hierarchy x₀ u₀ v₀ ε_η) (hx₀ : IsHeldKarpFeasible x₀)
    {S : Finset V} (hS : S ∈ H.cuts) (hcard : 2 ≤ S.card)
    {ε_F ε_B₀ : ℝ} (hε_F : ε_F ≤ 1 / 10) (hε_B₀ : 0 ≤ ε_B₀) :
    ((H.children S).card < 4 →
      ∑ u ∈ H.children S, H.bundleWeight (H.cutUp u) * matchingF H ε_F ε_B₀ u *
        matchingZ H S ε_F u ≤ 2 + ε_η) ∧
    (∑ u ∈ H.children S, H.bundleWeight (H.cutUp u) * matchingF H ε_F ε_B₀ u *
        matchingZ H S ε_F u ≤ 2 + ε_η + (1 / 10 : ℝ) * ((H.children S).card : ℝ)) := by
  have hS_hi : ∑ u ∈ H.children S, H.bundleWeight (H.cutUp u) ≤ 2 + ε_η := by
    rw [sum_bundleWeight_cutUp_children H hS hcard]
    exact H.nearMinCut S hS
  constructor
  · intro hlt4
    calc ∑ u ∈ H.children S, H.bundleWeight (H.cutUp u) * matchingF H ε_F ε_B₀ u *
            matchingZ H S ε_F u
        ≤ ∑ u ∈ H.children S, H.bundleWeight (H.cutUp u) := by
          refine sum_le_sum fun u _ => ?_
          rw [matchingZ_of_card_lt H hlt4, mul_one]
          have hnn := bundleWeight_nonneg H hx₀ (H.cutUp u)
          have hF := matchingF_le_one H (ε_F := ε_F) hε_B₀ u
          nlinarith
      _ ≤ 2 + ε_η := hS_hi
  · calc ∑ u ∈ H.children S, H.bundleWeight (H.cutUp u) * matchingF H ε_F ε_B₀ u *
            matchingZ H S ε_F u
        ≤ ∑ u ∈ H.children S, (H.bundleWeight (H.cutUp u) + 1 / 10) := by
          refine sum_le_sum fun u _ => ?_
          have hnn := bundleWeight_nonneg H hx₀ (H.cutUp u)
          have hF := matchingF_le_one H (ε_F := ε_F) hε_B₀ u
          have hZ_nn : 0 ≤ matchingZ H S ε_F u := by linarith [one_le_matchingZ H S ε_F u]
          have hstep : H.bundleWeight (H.cutUp u) * matchingF H ε_F ε_B₀ u *
              matchingZ H S ε_F u ≤ H.bundleWeight (H.cutUp u) * matchingZ H S ε_F u := by
            have : H.bundleWeight (H.cutUp u) * matchingF H ε_F ε_B₀ u ≤
                H.bundleWeight (H.cutUp u) := by nlinarith
            exact mul_le_mul_of_nonneg_right this hZ_nn
          by_cases hlt : H.bundleWeight (H.cutUp u) < ε_F
          · have hZ2 := matchingZ_le_two H S ε_F u
            nlinarith
          · rw [matchingZ_of_le H (not_lt.mp hlt), mul_one]
            nlinarith
      _ = (∑ u ∈ H.children S, H.bundleWeight (H.cutUp u)) +
            (1 / 10 : ℝ) * ((H.children S).card : ℝ) := by
          rw [sum_add_distrib, sum_const, nsmul_eq_mul]; ring
      _ ≤ 2 + ε_η + (1 / 10 : ℝ) * ((H.children S).card : ℝ) := by linarith

/-- **Equation (29)** (`eq:sum-inside`, `matching.tex:245–247`):
lower bound on the total weight `x_G` of good top edge bundles in `E→(S)`. -/
private theorem goodBundlePairs_weight_ge (H : Hierarchy x₀ u₀ v₀ ε_η) (hx₀ : IsHeldKarpFeasible x₀)
    {μ : Finset (Sym2 V) → ℝ} {ε₁₂ : ℝ} {S : Finset V}
    (hS : S ∈ H.cuts) (hcard : 2 ≤ S.card) :
    ((H.children S).card : ℝ) - 1 - ε_η / 2 -
      ((badBundlePairs H μ ε₁₂ S).card : ℝ) * (1 / 2 + ε₁₂) ≤
      ∑ p ∈ goodBundlePairs H μ ε₁₂ S, H.bundleWeight (H.bundleOfPair p) := by
  classical
  have hsplit : ∑ p ∈ goodBundlePairs H μ ε₁₂ S, H.bundleWeight (H.bundleOfPair p) +
      ∑ p ∈ badBundlePairs H μ ε₁₂ S, H.bundleWeight (H.bundleOfPair p) =
      H.bundleWeight (H.edgesAcross S) := by
    rw [← sum_bundleWeight_topBundlePairs H hS]
    have hg : goodBundlePairs H μ ε₁₂ S =
        (H.topBundlePairs S).filter (IsGoodTopBundlePair H μ ε₁₂) := by
      ext p; simp [mem_goodBundlePairs_iff]
    have hb : badBundlePairs H μ ε₁₂ S =
        (H.topBundlePairs S).filter (fun p => ¬ IsGoodTopBundlePair H μ ε₁₂ p) := by
      ext p; simp [mem_badBundlePairs_iff, IsBadTopBundlePair]
    rw [hg, hb]
    exact sum_filter_add_sum_filter_not (H.topBundlePairs S) (IsGoodTopBundlePair H μ ε₁₂)
      (fun p => H.bundleWeight (H.bundleOfPair p))
  have hbad_hi : ∑ p ∈ badBundlePairs H μ ε₁₂ S, H.bundleWeight (H.bundleOfPair p) ≤
      ((badBundlePairs H μ ε₁₂ S).card : ℝ) * (1 / 2 + ε₁₂) := by
    calc ∑ p ∈ badBundlePairs H μ ε₁₂ S, H.bundleWeight (H.bundleOfPair p)
        ≤ ∑ _p ∈ badBundlePairs H μ ε₁₂ S, (1 / 2 + ε₁₂) := by
          refine sum_le_sum fun p hp => ?_
          rcases (mem_badBundlePairs_iff H).mp hp with ⟨hpT, hpBad⟩
          rcases (mem_topBundlePairs_iff H).mp hpT with ⟨u, _, v, _, _, rfl⟩
          have hhalf : IsHalfEdge H ε₁₂ u v := (isBadTopBundle_iff H μ ε₁₂ u v).mp hpBad |>.1
          have := (abs_le.mp hhalf).2
          simpa [Hierarchy.bundleOfPair] using (by linarith : H.bundleWeight (H.topBundle u v) ≤ 1 / 2 + ε₁₂)
      _ = ((badBundlePairs H μ ε₁₂ S).card : ℝ) * (1 / 2 + ε₁₂) := by
          rw [sum_const, nsmul_eq_mul]
  have hacross := edgesAcross_weight_ge H hx₀ hS hcard
  linarith

/-- **Claim 6.5** (`matching.tex:229–294`):
for any non-leaf degree cut `S ∈ ℋ` (with `|𝒜(S)| ≥ 3`), the total source capacity
`c(s, X) = (1 + 2 ε_η) x_G` is at least the total sink capacity `c(t)` at `ε_{B,0} = 21 ε_{1/2}`. -/
theorem claim_6_5 (H : Hierarchy x₀ u₀ v₀ ε_η) (hx₀ : IsHeldKarpFeasible x₀)
    {μ : Finset (Sym2 V) → ℝ} {ε₁₂ ε_F : ℝ} {S : Finset V}
    (hS : H.IsDegreeCut S) (hcardS : 2 ≤ S.card)
    (hε₁₂_nn : 0 ≤ ε₁₂) (hε₁₂ : ε₁₂ ≤ 1 / 5000) (hε_η : ε_η ≤ ε₁₂ ^ 2)
    (hε_F : ε_F ≤ 1 / 10)
    (hbad : BadEdgeProps H μ ε₁₂ S) :
    let ε_B₀ := 21 * ε₁₂
    ∑ u ∈ H.children S, H.bundleWeight (H.cutUp u) * matchingF H ε_F ε_B₀ u *
        matchingZ H S ε_F u ≤
      ∑ p ∈ goodBundlePairs H μ ε₁₂ S, (1 + 2 * ε_η) * H.bundleWeight (H.bundleOfPair p) := by
  intro ε_B₀
  have hε_B₀_eq : ε_B₀ = 21 * ε₁₂ := rfl
  rw [← mul_sum]
  have hε_η_nn : 0 ≤ ε_η := nonneg_eps_eta H hx₀
  have hε_η_le : ε_η ≤ 1 / 2 := by nlinarith
  have hε_B₀_nn : 0 ≤ ε_B₀ := by positivity
  have hcard3 : 3 ≤ (H.children S).card := H.three_le_card_children_of_isDegreeCut hS hcardS
  set xG := ∑ p ∈ goodBundlePairs H μ ε₁₂ S, H.bundleWeight (H.bundleOfPair p)
  have hxG_nn : 0 ≤ xG := sum_nonneg fun p _ => bundleWeight_nonneg H hx₀ (H.bundleOfPair p)
  have hxG : ((H.children S).card : ℝ) - 1 - ε_η / 2 -
      ((badBundlePairs H μ ε₁₂ S).card : ℝ) * (1 / 2 + ε₁₂) ≤ xG :=
    goodBundlePairs_weight_ge H hx₀ (μ := μ) (ε₁₂ := ε₁₂) hS.1 hcardS
  have hct := sinkCap_sum_le H hx₀ hS.1 hcardS hε_F hε_B₀_nn
  have hbad_cnt := two_mul_badBundlePairs_card_le H hbad
  -- Case 1: |𝒜(S)| = 3
  by_cases h3 : (H.children S).card = 3
  · have hct3 := hct.1 (by omega)
    have hbad0 : badBundlePairs H μ ε₁₂ S = ∅ :=
      badBundlePairs_eq_empty_of_card_three H hx₀ hS h3 hε₁₂ hε_η hbad
    rw [h3, hbad0, card_empty] at hxG
    norm_num at hxG
    have hmul : (1 + 2 * ε_η) * (2 - ε_η / 2) ≤ (1 + 2 * ε_η) * xG :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    nlinarith
  · -- Case 2: |𝒜(S)| ≥ 5
    by_cases h5 : 5 ≤ (H.children S).card
    · have h5R : (5 : ℝ) ≤ ((H.children S).card : ℝ) := by exact_mod_cast h5
      have hkR : 2 * ((badBundlePairs H μ ε₁₂ S).card : ℝ) ≤ ((H.children S).card : ℝ) := by
        exact_mod_cast hbad_cnt.1
      have hct_hi := hct.2
      have hxG_le : xG ≤ (1 + 2 * ε_η) * xG := by nlinarith
      nlinarith
    · -- Remaining: |𝒜(S)| = 4
      have h4 : (H.children S).card = 4 := by omega
      -- Case 3: |𝒜(S)| = 4 and k ≤ 1 bad edges
      by_cases hk1 : (badBundlePairs H μ ε₁₂ S).card ≤ 1
      · have hk1R : ((badBundlePairs H μ ε₁₂ S).card : ℝ) ≤ 1 := by exact_mod_cast hk1
        have hct_hi := hct.2
        rw [h4] at hxG hct_hi
        norm_num at hxG hct_hi
        have hxG_le : xG ≤ (1 + 2 * ε_η) * xG := by nlinarith
        nlinarith
      · -- Case 4: |𝒜(S)| = 4 and k = 2 bad edges (perfect matching inside S)
        have hk2 : (badBundlePairs H μ ε₁₂ S).card = 2 := by omega
        have hall_bad : ∀ u ∈ H.children S,
            ∃ v ∈ H.children S, u ≠ v ∧ IsBadTopBundle H μ ε₁₂ u v :=
          hbad_cnt.2 (by omega)
        have hup_le : ∀ u ∈ H.children S, H.bundleWeight (H.cutUp u) ≤ 1 / 2 + 9 * ε₁₂ := by
          intro u hu
          rcases hall_bad u hu with ⟨v, hv, huv, hbad_uv⟩
          exact hbad.1 u hu v hv huv hbad_uv
        -- Show x(δ↑(u)) ≥ ε_F for every u ∈ 𝒜(S)
        have hup_ge : ∀ u ∈ H.children S, ε_F ≤ H.bundleWeight (H.cutUp u) := by
          intro u hu
          by_contra hlt
          push Not at hlt
          have hS_ge : (2 : ℝ) ≤ ∑ w ∈ H.children S, H.bundleWeight (H.cutUp w) := by
            rw [sum_bundleWeight_cutUp_children H hS.1 hcardS]
            exact H.two_le_cut_of_isHeldKarpFeasible hx₀ hS.1
          have hsplit : ∑ w ∈ H.children S, H.bundleWeight (H.cutUp w) =
              H.bundleWeight (H.cutUp u) +
              ∑ w ∈ (H.children S).erase u, H.bundleWeight (H.cutUp w) :=
            (add_sum_erase (H.children S) (fun w => H.bundleWeight (H.cutUp w)) hu).symm
          have herase_card : ((H.children S).erase u).card = 3 := by
            rw [card_erase_of_mem hu, h4]
          have herase_le : ∑ w ∈ (H.children S).erase u, H.bundleWeight (H.cutUp w) ≤
              3 * (1 / 2 + 9 * ε₁₂) := by
            calc ∑ w ∈ (H.children S).erase u, H.bundleWeight (H.cutUp w)
                ≤ ∑ _w ∈ (H.children S).erase u, (1 / 2 + 9 * ε₁₂) :=
                  sum_le_sum fun w hw => hup_le w (mem_erase.mp hw).2
              _ = 3 * (1 / 2 + 9 * ε₁₂) := by
                  rw [sum_const, herase_card, nsmul_eq_mul]; norm_num
          linarith
        -- Hence every u ∈ 𝒜(S) is ε_F-fractional (F_u = 1 - ε_B₀) and has Z_u = 1
        have hct4 : ∑ u ∈ H.children S, H.bundleWeight (H.cutUp u) * matchingF H ε_F ε_B₀ u *
            matchingZ H S ε_F u ≤ (2 + ε_η) * (1 - ε_B₀) := by
          have heq : ∑ u ∈ H.children S, H.bundleWeight (H.cutUp u) * matchingF H ε_F ε_B₀ u *
              matchingZ H S ε_F u =
              (∑ u ∈ H.children S, H.bundleWeight (H.cutUp u)) * (1 - ε_B₀) := by
            rw [sum_mul]
            refine sum_congr rfl fun u hu => ?_
            have hfrac : IsFractional ε_F (H.bundleWeight (H.cutUp u)) :=
              ⟨hup_ge u hu, by linarith [hup_le u hu]⟩
            rw [matchingF_of_isFractional H hfrac, matchingZ_of_le H (hup_ge u hu), mul_one]
          rw [heq, sum_bundleWeight_cutUp_children H hS.1 hcardS]
          have hS_hi : H.bundleWeight (cut H.E S) ≤ 2 + ε_η := H.nearMinCut S hS.1
          have h1mB : 0 ≤ 1 - ε_B₀ := by linarith
          exact mul_le_mul_of_nonneg_right hS_hi h1mB
        rw [h4, hk2] at hxG
        norm_num at hxG
        have hstep : 2 - 2 * ε₁₂ - ε_η / 2 ≤ xG := by linarith
        have hmul : (1 + 2 * ε_η) * (2 - 2 * ε₁₂ - ε_η / 2) ≤ (1 + 2 * ε_η) * xG :=
          mul_le_mul_of_nonneg_left hstep (by linarith)
        have hdiff : (2 + ε_η) * (1 - 21 * ε₁₂) ≤ (1 + 2 * ε_η) * (2 - 2 * ε₁₂ - ε_η / 2) := by
          nlinarith
        rw [hε_B₀_eq] at hct4
        linarith

/-! ### Equation (30) for proper nonempty subsets `W ⊊ 𝒜(S)` -/

/-- **Equation (30)** (`eq:goalTdeltarigthup`, `matching.tex:299–348`):
for any nonempty proper subset `W ⊊ 𝒜(S)` of a degree cut `S`,
`c(W, t) ≤ (1 + 2 ε_η) x_G(δ→(W))` at `ε_{B,0} = 21 ε_{1/2}`. -/
theorem eq_30_cut_bound (H : Hierarchy x₀ u₀ v₀ ε_η) (hx₀ : IsHeldKarpFeasible x₀)
    {μ : Finset (Sym2 V) → ℝ} {ε₁₂ ε_F : ℝ} {S : Finset V}
    (hS : H.IsDegreeCut S)
    (hε₁₂_nn : 0 ≤ ε₁₂) (hε₁₂ : ε₁₂ ≤ 1 / 5000) (hε_η : ε_η ≤ ε₁₂ ^ 2)
    (hε_F : ε_F ≤ 1 / 10)
    (hbad : BadEdgeProps H μ ε₁₂ S)
    {W : Finset (Finset V)} (hW : W ⊂ H.children S) (hW_ne : W.Nonempty) :
    let ε_B₀ := 21 * ε₁₂
    ∑ u ∈ W, H.bundleWeight (H.cutUp u) * matchingF H ε_F ε_B₀ u *
        matchingZ H S ε_F u ≤
      ∑ p ∈ (goodBundlePairs H μ ε₁₂ S).filter (fun p => ∃ u ∈ W, u ∈ p),
        (1 + 2 * ε_η) * H.bundleWeight (H.bundleOfPair p) := by
  classical
  intro ε_B₀
  rw [← mul_sum]
  have hε_η_nn : 0 ≤ ε_η := nonneg_eps_eta H hx₀
  have hε_B₀_nn : 0 ≤ ε_B₀ := by positivity
  have hWsub : W ⊆ H.children S := hW.subset
  let badInW := (badBundlePairs H μ ε₁₂ S).filter fun p => ∃ u ∈ W, u ∈ p
  let goodInW := (goodBundlePairs H μ ε₁₂ S).filter fun p => ∃ u ∈ W, u ∈ p
  let badAtomsW := W.filter fun u => ∃ p ∈ badBundlePairs H μ ε₁₂ S, u ∈ p
  -- Step 1: Eq. (31), x_G(δ→(W)) ≥ |W| - ε_η / 2 - k * (1/2 + ε₁₂)
  have hsplit_W : ∑ p ∈ goodInW, H.bundleWeight (H.bundleOfPair p) +
      ∑ p ∈ badInW, H.bundleWeight (H.bundleOfPair p) =
      H.bundleWeight (cutAcrossSet H W) := by
    rw [← sum_bundleWeight_incidentBundlePairsSet H hS.1 hWsub]
    have hgood_eq : goodInW = (incidentBundlePairsSet H S W).filter (IsGoodTopBundlePair H μ ε₁₂) := by
      ext p
      simp only [goodInW, mem_filter, mem_goodBundlePairs_iff, mem_incidentBundlePairsSet_iff]
      tauto
    have hbad_eq : badInW = (incidentBundlePairsSet H S W).filter (fun p => ¬ IsGoodTopBundlePair H μ ε₁₂ p) := by
      ext p
      simp only [badInW, mem_filter, mem_badBundlePairs_iff, mem_incidentBundlePairsSet_iff,
        IsBadTopBundlePair]
      tauto
    rw [hgood_eq, hbad_eq]
    exact sum_filter_add_sum_filter_not (incidentBundlePairsSet H S W)
      (IsGoodTopBundlePair H μ ε₁₂) _
  have hbadW_hi : ∑ p ∈ badInW, H.bundleWeight (H.bundleOfPair p) ≤
      (badInW.card : ℝ) * (1 / 2 + ε₁₂) := by
    calc ∑ p ∈ badInW, H.bundleWeight (H.bundleOfPair p)
        ≤ ∑ _p ∈ badInW, (1 / 2 + ε₁₂) := by
          refine sum_le_sum fun p hp => ?_
          rcases (mem_badBundlePairs_iff H).mp (mem_filter.mp hp).1 with ⟨hpT, hpBad⟩
          rcases (mem_topBundlePairs_iff H).mp hpT with ⟨u, _, v, _, _, rfl⟩
          have hhalf : IsHalfEdge H ε₁₂ u v := (isBadTopBundle_iff H μ ε₁₂ u v).mp hpBad |>.1
          have := (abs_le.mp hhalf).2
          simpa [Hierarchy.bundleOfPair] using
            (by linarith : H.bundleWeight (H.topBundle u v) ≤ 1 / 2 + ε₁₂)
      _ = (badInW.card : ℝ) * (1 / 2 + ε₁₂) := by rw [sum_const, nsmul_eq_mul]
  have h63 := lemma_6_3 H hx₀ hS.1 hW
  have hxGW_lo : (W.card : ℝ) - ε_η / 2 - (badInW.card : ℝ) * (1 / 2 + ε₁₂) ≤
      ∑ p ∈ goodInW, H.bundleWeight (H.bundleOfPair p) := by linarith
  -- Step 2: per-atom upper bounds on c(u, t)
  have hcT_bad : ∀ u ∈ badAtomsW,
      H.bundleWeight (H.cutUp u) * matchingF H ε_F ε_B₀ u * matchingZ H S ε_F u ≤
        (1 / 2 + 9 * ε₁₂) * (1 - ε_B₀) := by
    intro u hu
    rcases mem_filter.mp hu with ⟨huW, p, hpB, hup⟩
    have huC : u ∈ H.children S := hWsub huW
    have hnn := bundleWeight_nonneg H hx₀ (H.cutUp u)
    have hF_le := matchingF_le_one H (ε_F := ε_F) hε_B₀_nn u
    have hZ_le := matchingZ_le_two H S ε_F u
    have hZ_nn : 0 ≤ matchingZ H S ε_F u := by linarith [one_le_matchingZ H S ε_F u]
    by_cases hlt : H.bundleWeight (H.cutUp u) < ε_F
    · have h1 : H.bundleWeight (H.cutUp u) * matchingF H ε_F ε_B₀ u ≤ H.bundleWeight (H.cutUp u) := by
        nlinarith
      have hle2 : H.bundleWeight (H.cutUp u) * matchingF H ε_F ε_B₀ u * matchingZ H S ε_F u ≤
          1 / 5 := by
        calc H.bundleWeight (H.cutUp u) * matchingF H ε_F ε_B₀ u * matchingZ H S ε_F u
            ≤ H.bundleWeight (H.cutUp u) * matchingZ H S ε_F u :=
              mul_le_mul_of_nonneg_right h1 hZ_nn
          _ ≤ 1 / 5 := by nlinarith
      nlinarith
    · push Not at hlt
      rcases (mem_badBundlePairs_iff H).mp hpB with ⟨hpT, hpBad⟩
      rcases (mem_topBundlePairs_iff H).mp hpT with ⟨a, ha, b, hb, hab, rfl⟩
      have hup_hi : H.bundleWeight (H.cutUp u) ≤ 1 / 2 + 9 * ε₁₂ := by
        rcases Sym2.mem_iff.mp hup with rfl | rfl
        · exact hbad.1 u huC b hb hab hpBad
        · exact hbad.1 u huC a ha hab.symm ((isBadTopBundle_comm H μ ε₁₂ a u).mp hpBad)
      have hfrac : IsFractional ε_F (H.bundleWeight (H.cutUp u)) := ⟨hlt, by linarith⟩
      rw [matchingF_of_isFractional H hfrac, matchingZ_of_le H hlt, mul_one]
      have h1mB : 0 ≤ 1 - ε_B₀ := by linarith
      exact mul_le_mul_of_nonneg_right hup_hi h1mB
  have hcT_other : ∀ u ∈ W,
      H.bundleWeight (H.cutUp u) * matchingF H ε_F ε_B₀ u * matchingZ H S ε_F u ≤ 1 + ε_η := by
    intro u huW
    have huC : u ∈ H.children S := hWsub huW
    have hnn := bundleWeight_nonneg H hx₀ (H.cutUp u)
    have hF_le := matchingF_le_one H (ε_F := ε_F) hε_B₀_nn u
    have hZ_le := matchingZ_le_two H S ε_F u
    have hZ_nn : 0 ≤ matchingZ H S ε_F u := by linarith [one_le_matchingZ H S ε_F u]
    by_cases hlt : H.bundleWeight (H.cutUp u) < ε_F
    · have h1 : H.bundleWeight (H.cutUp u) * matchingF H ε_F ε_B₀ u ≤ H.bundleWeight (H.cutUp u) := by
        nlinarith
      have h2 := mul_le_mul_of_nonneg_right h1 hZ_nn
      nlinarith
    · push Not at hlt
      rw [matchingZ_of_le H hlt, mul_one]
      -- By Lemma 2.7 (lem:shared-edges) applied to u ⊂ S
      have huCut : u ∈ H.cuts := H.children_subset_cuts S huC
      have h27 := lemma_2_7 (weightedGraphOfHeldKarp x₀ u₀ v₀ hx₀)
        (H.nonempty u huCut) (H.child_ssubset huC)
        (H.u₀_not_mem S hS.1) (H.v₀_not_mem S hS.1)
        (H.nearMinCut u huCut) (H.nearMinCut S hS.1)
      have hup_le : H.bundleWeight (H.cutUp u) ≤ 1 + ε_η := by
        rw [cutUp_eq_edgesBetween_of_mem_children H hS.1 huC]
        exact h27.2.1
      nlinarith
  -- Step 3: sum over W = badAtomsW ⊔ (W \ badAtomsW) and replace m_B by k ≤ m_B
  have hcT_sum : ∑ u ∈ W, H.bundleWeight (H.cutUp u) * matchingF H ε_F ε_B₀ u *
      matchingZ H S ε_F u ≤
      (badInW.card : ℝ) * ((1 / 2 + 9 * ε₁₂) * (1 - ε_B₀)) +
      ((W.card : ℝ) - (badInW.card : ℝ)) * (1 + ε_η) := by
    have hsub_bad : badAtomsW ⊆ W := filter_subset _ _
    have hW_split : ∑ u ∈ W, H.bundleWeight (H.cutUp u) * matchingF H ε_F ε_B₀ u *
        matchingZ H S ε_F u =
        (∑ u ∈ badAtomsW, H.bundleWeight (H.cutUp u) * matchingF H ε_F ε_B₀ u *
          matchingZ H S ε_F u) +
        (∑ u ∈ W \ badAtomsW, H.bundleWeight (H.cutUp u) * matchingF H ε_F ε_B₀ u *
          matchingZ H S ε_F u) := by
      rw [add_comm, sum_sdiff hsub_bad]
    have h1 : ∑ u ∈ badAtomsW, H.bundleWeight (H.cutUp u) * matchingF H ε_F ε_B₀ u *
        matchingZ H S ε_F u ≤
        (badAtomsW.card : ℝ) * ((1 / 2 + 9 * ε₁₂) * (1 - ε_B₀)) := by
      calc _ ≤ ∑ _u ∈ badAtomsW, (1 / 2 + 9 * ε₁₂) * (1 - ε_B₀) := sum_le_sum hcT_bad
        _ = (badAtomsW.card : ℝ) * ((1 / 2 + 9 * ε₁₂) * (1 - ε_B₀)) := by
            rw [sum_const, nsmul_eq_mul]
    have h2 : ∑ u ∈ W \ badAtomsW, H.bundleWeight (H.cutUp u) * matchingF H ε_F ε_B₀ u *
        matchingZ H S ε_F u ≤
        ((W.card : ℝ) - (badAtomsW.card : ℝ)) * (1 + ε_η) := by
      calc _ ≤ ∑ _u ∈ W \ badAtomsW, (1 + ε_η) :=
            sum_le_sum fun u hu => hcT_other u (mem_sdiff.mp hu).1
        _ = ((W \ badAtomsW).card : ℝ) * (1 + ε_η) := by rw [sum_const, nsmul_eq_mul]
        _ = ((W.card : ℝ) - (badAtomsW.card : ℝ)) * (1 + ε_η) := by
            rw [card_sdiff_of_subset hsub_bad, Nat.cast_sub (card_le_card hsub_bad)]
    have hk_le_mB : (badInW.card : ℝ) ≤ (badAtomsW.card : ℝ) := by
      exact_mod_cast card_badInW_le_card_badAtomsW H hbad hWsub
    have hcoef_le : (1 / 2 + 9 * ε₁₂) * (1 - ε_B₀) ≤ 1 + ε_η := by nlinarith
    nlinarith
  -- Step 4: final algebraic inequality (matching.tex:341–347)
  have hW_ge1 : (1 : ℝ) ≤ (W.card : ℝ) := by exact_mod_cast card_pos.mpr hW_ne
  have hk_nn : (0 : ℝ) ≤ (badInW.card : ℝ) := Nat.cast_nonneg _
  have hC_k : 2 * ε_η * ε₁₂ - ε₁₂ / 2 - 189 * ε₁₂ ^ 2 ≤ 0 := by nlinarith
  have hterm_k : (badInW.card : ℝ) * (2 * ε_η * ε₁₂ - ε₁₂ / 2 - 189 * ε₁₂ ^ 2) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hk_nn hC_k
  have hε_η_le : ε_η ≤ 1 / 2 := by nlinarith
  have hterm_W : 0 ≤ (W.card : ℝ) * ε_η - ε_η / 2 - ε_η ^ 2 := by nlinarith
  have hmul : (1 + 2 * ε_η) * ((W.card : ℝ) - ε_η / 2 - (badInW.card : ℝ) * (1 / 2 + ε₁₂)) ≤
      (1 + 2 * ε_η) * ∑ p ∈ goodInW, H.bundleWeight (H.bundleOfPair p) :=
    mul_le_mul_of_nonneg_left hxGW_lo (by linarith)
  have hε_B₀_eq : ε_B₀ = 21 * ε₁₂ := rfl
  rw [hε_B₀_eq] at hcT_sum
  have halg : (badInW.card : ℝ) * ((1 / 2 + 9 * ε₁₂) * (1 - 21 * ε₁₂)) +
      ((W.card : ℝ) - (badInW.card : ℝ)) * (1 + ε_η) ≤
      (1 + 2 * ε_η) * ((W.card : ℝ) - ε_η / 2 - (badInW.card : ℝ) * (1 / 2 + ε₁₂)) := by
    linarith
  exact le_trans hcT_sum (le_trans halg hmul)

/-! ### Proof of Lemma 6.2 (`lem:matching`) -/

/-- **Lemma 6.2** (`lem:matching`, `matching.tex:29–40, 205–348`), parameterized by Theorem 5.14's
conclusions `BadEdgeProps H μ ε₁₂ S` on the degree cut `S`.

Handles both singleton leaf degree cuts (`𝒜(S) = ∅`, satisfied vacuously by `m = 0`) and non-leaf
degree cuts (`|𝒜(S)| ≥ 3`, via `exists_matching_flow` with `ε_{B,0} = 21 ε_{1/2}` and `α₀ = 2 ε_η`,
followed by monotonicity in `ε_B ≥ 21 ε_{1/2}` and `α ≥ 2 ε_η`).

Departure from the paper: restricts to degree cuts, adds `0 ≤ ε_{1/2}`, `ε_η ≤ ε_{1/2}²`, and
`m ≥ 0` supported on good bundles, uses strict `x(δ↑(u)) < ε_F` in `Z_u`, builds the flow at
`ε_{B,0} = 21 ε_{1/2}` so large `ε_B` does not break capacities or division by `F_u`, and splits
cuts on `A_X = ∅`. See `corrections/paper.md`, "Lemma 6.2, polygon cuts", "Lemma 6.2, the
hypotheses on the constants and on `m`", "Lemma 6.2, the case `x(δ↑(u)) = ε_F`", "Lemma 6.2, large
`ε_B`", and "Lemma 6.2, cuts with `A_X = ∅`". -/
theorem lemma_6_2 (H : Hierarchy x₀ u₀ v₀ ε_η) (hx₀ : IsHeldKarpFeasible x₀)
    {μ : Finset (Sym2 V) → ℝ} {ε₁₂ ε_F ε_B α : ℝ} {S : Finset V}
    (hS : H.IsDegreeCut S)
    (hε₁₂_nn : 0 ≤ ε₁₂) (hε₁₂ : ε₁₂ ≤ 1 / 5000) (hε_η : ε_η ≤ ε₁₂ ^ 2)
    (hε_F : ε_F ≤ 1 / 10) (hε_B : 21 * ε₁₂ ≤ ε_B) (hα : 2 * ε_η ≤ α)
    (hbad : BadEdgeProps H μ ε₁₂ S) :
    ∃ m : Sym2 (Finset V) → Finset V → ℝ,
      (∀ p u, 0 ≤ m p u) ∧
      (∀ p u, ¬ (p ∈ H.topBundlePairs S ∧ u ∈ p ∧ IsGoodTopBundlePair H μ ε₁₂ p) → m p u = 0) ∧
      (∀ u ∈ H.children S, ∀ v ∈ H.children S, u ≠ v →
        m s(u, v) u * matchingF H ε_F ε_B u + m s(u, v) v * matchingF H ε_F ε_B v ≤
          H.bundleWeight (H.topBundle u v) * (1 + α)) ∧
      (∀ u ∈ H.children S,
        ∑ p ∈ incidentBundlePairs H S u, m p u =
          H.bundleWeight (H.cutUp u) * matchingZ H S ε_F u) := by
  classical
  -- Singleton leaf case: 𝒜(S) = ∅, so m = 0 works vacuously
  by_cases hcardS : 2 ≤ S.card
  · let ε_B₀ : ℝ := 21 * ε₁₂
    have hε_η_nn : 0 ≤ ε_η := nonneg_eps_eta H hx₀
    have hε_B₀_lt1 : ε_B₀ < 1 := by linarith
    have hF0_pos : ∀ u : Finset V, 0 < matchingF H ε_F ε_B₀ u :=
      fun u => matchingF_pos H hε_B₀_lt1 u
    let X := goodBundlePairs H μ ε₁₂ S
    let Y := H.children S
    let cS : Sym2 (Finset V) → ℝ := fun p => (1 + 2 * ε_η) * H.bundleWeight (H.bundleOfPair p)
    let cT : Finset V → ℝ := fun u =>
      H.bundleWeight (H.cutUp u) * matchingF H ε_F ε_B₀ u * matchingZ H S ε_F u
    have hX_sub : ∀ p ∈ X, ¬ p.IsDiag ∧ ∀ u ∈ p, u ∈ Y := by
      intro p hp
      have hpT : p ∈ H.topBundlePairs S := ((mem_goodBundlePairs_iff H).mp hp).1
      rcases (mem_topBundlePairs_iff H).mp hpT with ⟨a, ha, b, hb, hab, rfl⟩
      refine ⟨Sym2.mk_isDiag_iff.not.mpr hab, fun u hu => ?_⟩
      rcases Sym2.mem_iff.mp hu with rfl | rfl <;> assumption
    have hcS_nn : ∀ p ∈ X, 0 ≤ cS p := fun p _ =>
      mul_nonneg (by linarith) (bundleWeight_nonneg H hx₀ (H.bundleOfPair p))
    have hcT_nn : ∀ u ∈ Y, 0 ≤ cT u := fun u _ =>
      mul_nonneg (mul_nonneg (bundleWeight_nonneg H hx₀ (H.cutUp u)) (le_of_lt (hF0_pos u)))
        (by linarith [one_le_matchingZ H S ε_F u])
    have hclaim : ∑ u ∈ Y, cT u ≤ ∑ p ∈ X, cS p :=
      claim_6_5 H hx₀ hS hcardS hε₁₂_nn hε₁₂ hε_η hε_F hbad
    have hsub : ∀ W : Finset (Finset V), W ⊂ Y → W.Nonempty →
        ∑ u ∈ W, cT u ≤ ∑ p ∈ X.filter (fun p => ∃ u ∈ W, u ∈ p), cS p :=
      fun W hW hWne => eq_30_cut_bound H hx₀ hS hε₁₂_nn hε₁₂ hε_η hε_F hbad hW hWne
    obtain ⟨f, hf_nn, hf_supp, hf_cap, hf_sat⟩ :=
      exists_matching_flow hX_sub hcS_nn hcT_nn hclaim hsub
    -- Define m_{p, u} := f_{p, u} / F_u^{(0)}
    let m : Sym2 (Finset V) → Finset V → ℝ := fun p u => f p u / matchingF H ε_F ε_B₀ u
    refine ⟨m, ?_, ?_, ?_, ?_⟩
    · intro p u
      exact div_nonneg (hf_nn p u) (le_of_lt (hF0_pos u))
    · intro p u hnot
      have hnot' : ¬ (p ∈ X ∧ u ∈ p) := by
        intro ⟨hpX, hup⟩
        rcases (mem_goodBundlePairs_iff H).mp hpX with ⟨hpT, hpG⟩
        exact hnot ⟨hpT, hup, hpG⟩
      simp [m, hf_supp p u hnot']
    · intro u hu v hv huv
      by_cases hgood : s(u, v) ∈ X
      · have hF_u : matchingF H ε_F ε_B u ≤ matchingF H ε_F ε_B₀ u := matchingF_anti H hε_B u
        have hF_v : matchingF H ε_F ε_B v ≤ matchingF H ε_F ε_B₀ v := matchingF_anti H hε_B v
        have hm_u_nn : 0 ≤ m s(u, v) u := div_nonneg (hf_nn _ _) (le_of_lt (hF0_pos u))
        have hm_v_nn : 0 ≤ m s(u, v) v := div_nonneg (hf_nn _ _) (le_of_lt (hF0_pos v))
        have hcancel_u : m s(u, v) u * matchingF H ε_F ε_B₀ u = f s(u, v) u :=
          div_mul_cancel₀ _ (ne_of_gt (hF0_pos u))
        have hcancel_v : m s(u, v) v * matchingF H ε_F ε_B₀ v = f s(u, v) v :=
          div_mul_cancel₀ _ (ne_of_gt (hF0_pos v))
        have hcap_uv : f s(u, v) u + f s(u, v) v ≤ (1 + 2 * ε_η) * H.bundleWeight (H.topBundle u v) :=
          hf_cap u v hgood
        have hbw_nn : 0 ≤ H.bundleWeight (H.topBundle u v) :=
          bundleWeight_nonneg H hx₀ (H.topBundle u v)
        calc m s(u, v) u * matchingF H ε_F ε_B u + m s(u, v) v * matchingF H ε_F ε_B v
            ≤ m s(u, v) u * matchingF H ε_F ε_B₀ u + m s(u, v) v * matchingF H ε_F ε_B₀ v :=
              add_le_add (mul_le_mul_of_nonneg_left hF_u hm_u_nn)
                (mul_le_mul_of_nonneg_left hF_v hm_v_nn)
          _ = f s(u, v) u + f s(u, v) v := by rw [hcancel_u, hcancel_v]
          _ ≤ (1 + 2 * ε_η) * H.bundleWeight (H.topBundle u v) := hcap_uv
          _ ≤ H.bundleWeight (H.topBundle u v) * (1 + α) := by nlinarith
      · have hfu : f s(u, v) u = 0 := hf_supp _ _ fun h => hgood h.1
        have hfv : f s(u, v) v = 0 := hf_supp _ _ fun h => hgood h.1
        have hbw_nn : 0 ≤ H.bundleWeight (H.topBundle u v) :=
          bundleWeight_nonneg H hx₀ (H.topBundle u v)
        simp only [m, hfu, hfv, zero_div, zero_mul, add_zero]
        exact mul_nonneg hbw_nn (by linarith)
    · intro u hu
      have hsub_inc : X.filter (u ∈ ·) ⊆ incidentBundlePairs H S u := by
        intro p hp
        rcases mem_filter.mp hp with ⟨hpX, hup⟩
        exact (mem_incidentBundlePairs_iff H).mpr ⟨((mem_goodBundlePairs_iff H).mp hpX).1, hup⟩
      have hsum_red : ∑ p ∈ incidentBundlePairs H S u, m p u =
          ∑ p ∈ X.filter (u ∈ ·), m p u := by
        symm
        refine sum_subset hsub_inc fun p hp hnot => ?_
        have hpX : p ∉ X := fun h =>
          hnot (mem_filter.mpr ⟨h, ((mem_incidentBundlePairs_iff H).mp hp).2⟩)
        simp [m, hf_supp p u fun h => hpX h.1]
      rw [hsum_red]
      dsimp only [m]
      simp_rw [div_eq_mul_inv, ← sum_mul, hf_sat u hu]
      dsimp only [cT]
      have hne : matchingF H ε_F ε_B₀ u ≠ 0 := ne_of_gt (hF0_pos u)
      field_simp
  · -- Singleton leaf: S.card = 1, so H.children S = ∅
    have h1 : S.card = 1 := by
      have hpos : 1 ≤ S.card := card_pos.mpr (H.nonempty S hS.1)
      omega
    obtain ⟨v, hv⟩ := card_eq_one.mp h1
    have hempty : H.children S = ∅ := by rw [hv]; exact H.children_singleton_eq_empty
    refine ⟨fun _ _ => 0, fun _ _ => le_rfl, fun _ _ _ => rfl, ?_, ?_⟩
    · intro u hu; rw [hempty] at hu; exact absurd hu (notMem_empty u)
    · intro u hu; rw [hempty] at hu; exact absurd hu (notMem_empty u)

/-- Deriving the full `Lemma_6_2_Statement` from Theorem 5.14 (`thm:badedges`). See
`corrections/paper.md`, "Lemma 6.2, polygon cuts" and "Lemma 6.2, the hypotheses on the constants
and on `m`". -/
theorem lemma_6_2_of_theorem_5_14
    (h514 : ∀ (V : Type) [Fintype V] [DecidableEq V] (x₀ : Sym2 V → ℝ) (u₀ v₀ : V)
      (ε_η ε₁₂ : ℝ) (H : Hierarchy x₀ u₀ v₀ ε_η) (μ : Finset (Sym2 V) → ℝ) (S : Finset V),
      IsHeldKarpFeasible x₀ → u₀ ≠ v₀ → x₀ s(u₀, v₀) = 1 →
      IsMaxEntropyDist H.E x₀ μ →
      H.IsDegreeCut S → 0 ≤ ε₁₂ → ε₁₂ ≤ 1 / 5000 → ε_η ≤ ε₁₂ ^ 2 →
      BadEdgeProps H μ ε₁₂ S) :
    Lemma_6_2_Statement := by
  intro V _ _ x₀ u₀ v₀ ε_η ε₁₂ ε_F ε_B α H μ S hx₀ huv he₀ hμ hS hε₁₂_nn hε₁₂ hε_η hε_F hε_B hα
  exact lemma_6_2 H hx₀ hS hε₁₂_nn hε₁₂ hε_η hε_F hε_B hα
    (h514 V x₀ u₀ v₀ ε_η ε₁₂ H μ S hx₀ huv he₀ hμ hS hε₁₂_nn hε₁₂ hε_η)

end MetricTSP

end -- public section
