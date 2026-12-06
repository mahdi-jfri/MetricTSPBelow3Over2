module

public import MetricTSP.Matching.Defs

import MetricTSP.Hierarchy.Basic
import MetricTSP.Cuts.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Cut inequalities and three-child degree cuts (Lemmas 6.3 and 6.4)

Formalization of **Lemma 6.3** (`fact:anothercutineq`, `matching.tex:68–86`), **Lemma 6.4**
(`lem:three-nodes-good`, `matching.tex:89–99`), and the total internal edge weight bound
`x(E→(S)) ≥ |𝒜(S)| - 1 - ε_η / 2` (`matching.tex:240–243`):

* `sum_cutAcross_eq_two_mul_in_add_out`: double-counting identity for any `W ⊆ 𝒜(S)` relating
  `∑ u ∈ W, x(δ→(u))` to `x(δ→(W))` and `x(E(W, S \ W))`.
* `edgesAcross_weight_ge`: `x(E→(S)) ≥ |𝒜(S)| - 1 - ε_η / 2` for every non-singleton `S ∈ ℋ`.
* `lemma_6_3` (`fact:anothercutineq`): for any `S ∈ ℋ` and `W ⊊ 𝒜(S)`,
  `x(δ→(W)) ≥ (1 / 2) ∑_{u ∈ W} x(δ(u)) - ε_η / 2 ≥ |W| - ε_η / 2`.
* `lemma_6_4` (`lem:three-nodes-good`): for any degree cut `S ∈ ℋ` with `|𝒜(S)| = 3` (under
  `ε_{1/2} ≤ 0.0002`, `ε_η ≤ ε_{1/2}²`, and Theorem 5.14's `BadEdgeProps`), there are no bad top
  edge bundles in `E→(S)`.
-/

public section

namespace MetricTSP

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {x₀ : Sym2 V → ℝ} {u₀ v₀ : V} {ε_η : ℝ}

/-- For `S ∈ ℋ` and `u ∈ 𝒜(S)`, `x(δ→(u)) = ∑ p ∈ incidentBundlePairs H S u, x_p`. -/
theorem bundleWeight_cutAcross_eq_sum_incident (H : Hierarchy x₀ u₀ v₀ ε_η) {S u : Finset V}
    (hS : S ∈ H.cuts) (hu : u ∈ H.children S) :
    H.bundleWeight (H.cutAcross u) =
      ∑ p ∈ incidentBundlePairs H S u, H.bundleWeight (H.bundleOfPair p) := by
  rw [sum_incidentBundlePairs_eq_sum_erase H hu, cutAcross_eq_biUnion_erase H hS hu]
  unfold Hierarchy.bundleWeight
  rw [Finset.sum_biUnion]
  · refine sum_congr rfl fun v _ => rfl
  · intro v₁ hv₁ v₂ hv₂ hne
    change Disjoint (H.topBundle u v₁) (H.topBundle u v₂)
    unfold Hierarchy.topBundle
    have hv₁C := (mem_erase.mp hv₁).2
    have hv₂C := (mem_erase.mp hv₂).2
    have huv₂ : u ≠ v₂ := (mem_erase.mp hv₂).1.symm
    exact disjoint_edgesBetween_right (H.children_pairwiseDisjoint S hv₁C hv₂C hne)
      (H.children_pairwiseDisjoint S hu hv₂C huv₂)

/-- For `S ∈ ℋ` and `u ∈ 𝒜(S)`, `x(δ(u)) = x(δ↑(u)) + x(δ→(u))`. -/
theorem bundleWeight_cut_eq_up_add_across (H : Hierarchy x₀ u₀ v₀ ε_η) (u : Finset V) :
    H.bundleWeight (cut H.E u) =
      H.bundleWeight (H.cutUp u) + H.bundleWeight (H.cutAcross u) := by
  unfold Hierarchy.bundleWeight
  rw [H.cut_eq_cutUp_union_cutAcross u, sum_union (H.disjoint_cutUp_cutAcross u)]

/-- Double-counting identity for `W ⊆ 𝒜(S)`:
`2 * x(δ→(W)) = ∑ u ∈ W, x(δ(u)) + x(E(U_W, U_R)) - x(δ↑(W))`,
where `U_W = W.biUnion id` and `U_R = (𝒜(S) \ W).biUnion id`. -/
theorem two_mul_cutAcrossSet_eq (H : Hierarchy x₀ u₀ v₀ ε_η) {S : Finset V} (hS : S ∈ H.cuts)
    {W : Finset (Finset V)} (hW : W ⊆ H.children S) :
    2 * H.bundleWeight (cutAcrossSet H W) =
      ∑ u ∈ W, H.bundleWeight (cut H.E u) +
        H.bundleWeight (edgesBetween H.E (W.biUnion id) ((H.children S \ W).biUnion id)) -
        H.bundleWeight (cutUpSet H W) := by
  classical
  let P := incidentBundlePairsSet H S W
  let P_in := P.filter fun p => ∀ u ∈ p, u ∈ W
  let P_out := P.filter fun p => ¬ ∀ u ∈ p, u ∈ W
  have hP_split : ∑ p ∈ P, H.bundleWeight (H.bundleOfPair p) =
      ∑ p ∈ P_in, H.bundleWeight (H.bundleOfPair p) +
      ∑ p ∈ P_out, H.bundleWeight (H.bundleOfPair p) := by
    exact (sum_filter_add_sum_filter_not P (fun p => ∀ u ∈ p, u ∈ W) _).symm
  -- Step 1: ∑_{u ∈ W} x(δ→(u)) = 2 ∑_{p ∈ P_in} x_p + ∑_{p ∈ P_out} x_p
  have hsum_across : ∑ u ∈ W, H.bundleWeight (H.cutAcross u) =
      2 * ∑ p ∈ P_in, H.bundleWeight (H.bundleOfPair p) +
      ∑ p ∈ P_out, H.bundleWeight (H.bundleOfPair p) := by
    calc ∑ u ∈ W, H.bundleWeight (H.cutAcross u)
        = ∑ u ∈ W, ∑ p ∈ incidentBundlePairs H S u, H.bundleWeight (H.bundleOfPair p) :=
          sum_congr rfl fun u hu => bundleWeight_cutAcross_eq_sum_incident H hS (hW hu)
      _ = ∑ u ∈ W, ∑ p ∈ P, if u ∈ p then H.bundleWeight (H.bundleOfPair p) else 0 := by
          refine sum_congr rfl fun u hu => ?_
          rw [← sum_filter]
          refine sum_congr ?_ fun _ _ => rfl
          ext p
          simp only [P, mem_filter, mem_incidentBundlePairs_iff, mem_incidentBundlePairsSet_iff]
          exact ⟨fun ⟨hp, hup⟩ => ⟨⟨hp, u, hu, hup⟩, hup⟩, fun ⟨⟨hp, _⟩, hup⟩ => ⟨hp, hup⟩⟩
      _ = ∑ p ∈ P, ∑ u ∈ W, if u ∈ p then H.bundleWeight (H.bundleOfPair p) else 0 :=
          sum_comm
      _ = ∑ p ∈ P, ((W.filter fun u => u ∈ p).card : ℝ) * H.bundleWeight (H.bundleOfPair p) := by
          refine sum_congr rfl fun p _ => ?_
          rw [← sum_filter, sum_const, nsmul_eq_mul]
      _ = (∑ p ∈ P_in, ((W.filter fun u => u ∈ p).card : ℝ) * H.bundleWeight (H.bundleOfPair p)) +
          (∑ p ∈ P_out, ((W.filter fun u => u ∈ p).card : ℝ) * H.bundleWeight (H.bundleOfPair p)) :=
          (sum_filter_add_sum_filter_not P (fun p => ∀ u ∈ p, u ∈ W) _).symm
      _ = 2 * ∑ p ∈ P_in, H.bundleWeight (H.bundleOfPair p) +
          ∑ p ∈ P_out, H.bundleWeight (H.bundleOfPair p) := by
          rw [mul_sum]
          congr 1
          · refine sum_congr rfl fun p hp => ?_
            rcases mem_filter.mp hp with ⟨hpP, hall⟩
            rcases (mem_incidentBundlePairsSet_iff H).mp hpP with ⟨hpT, _⟩
            rcases (mem_topBundlePairs_iff H).mp hpT with ⟨a, _, b, _, hab, rfl⟩
            have hfilt : W.filter (fun u => u ∈ s(a, b)) = {a, b} := by
              ext u
              simp only [mem_filter, Sym2.mem_iff, mem_insert, mem_singleton]
              exact ⟨fun h => h.2, fun h => ⟨hall u (Sym2.mem_iff.mpr h), h⟩⟩
            rw [hfilt, card_pair hab]; norm_num
          · refine sum_congr rfl fun p hp => ?_
            rcases mem_filter.mp hp with ⟨hpP, hnotall⟩
            rcases (mem_incidentBundlePairsSet_iff H).mp hpP with ⟨hpT, u₀', hu₀'W, hu₀'p⟩
            rcases (mem_topBundlePairs_iff H).mp hpT with ⟨a, _, b, _, hab, rfl⟩
            have hcard1 : (W.filter fun u => u ∈ s(a, b)).card = 1 := by
              rcases Sym2.mem_iff.mp hu₀'p with rfl | rfl
              · have hb : b ∉ W := by
                  intro hbW
                  apply hnotall
                  intro w hw
                  rcases Sym2.mem_iff.mp hw with rfl | rfl <;> assumption
                have hfilt : W.filter (fun u => u ∈ s(u₀', b)) = {u₀'} := by
                  ext w
                  simp only [mem_filter, Sym2.mem_iff, mem_singleton]
                  constructor
                  · rintro ⟨hwW, rfl | rfl⟩
                    · rfl
                    · exact absurd hwW hb
                  · rintro rfl; exact ⟨hu₀'W, Or.inl rfl⟩
                rw [hfilt, card_singleton]
              · have ha : a ∉ W := by
                  intro haW
                  apply hnotall
                  intro w hw
                  rcases Sym2.mem_iff.mp hw with rfl | rfl <;> assumption
                have hfilt : W.filter (fun u => u ∈ s(a, u₀')) = {u₀'} := by
                  ext w
                  simp only [mem_filter, Sym2.mem_iff, mem_singleton]
                  constructor
                  · rintro ⟨hwW, rfl | rfl⟩
                    · exact absurd hwW ha
                    · rfl
                  · rintro rfl; exact ⟨hu₀'W, Or.inr rfl⟩
                rw [hfilt, card_singleton]
            rw [hcard1]; norm_num
  -- Step 2: ∑_{p ∈ P_out} x_p = x(E(W.biUnion id, (𝒜(S) \ W).biUnion id))
  have hPout_eq : P_out.biUnion H.bundleOfPair =
      edgesBetween H.E (W.biUnion id) ((H.children S \ W).biUnion id) := by
    ext e
    rw [mem_biUnion, edgesBetween_biUnion_left, mem_biUnion]
    simp only [edgesBetween_biUnion_right, mem_biUnion]
    constructor
    · rintro ⟨p, hp, hep⟩
      rcases mem_filter.mp hp with ⟨hpP, hnotall⟩
      rcases (mem_incidentBundlePairsSet_iff H).mp hpP with ⟨hpT, u, huW, hup⟩
      rcases (mem_topBundlePairs_iff H).mp hpT with ⟨a, ha, b, hb, hab, rfl⟩
      rcases Sym2.mem_iff.mp hup with rfl | rfl
      · have hbW : b ∉ W := fun hbW => hnotall fun w hw => by
          rcases Sym2.mem_iff.mp hw with rfl | rfl <;> assumption
        exact ⟨u, huW, b, mem_sdiff.mpr ⟨hb, hbW⟩, hep⟩
      · have haW : a ∉ W := fun haW => hnotall fun w hw => by
          rcases Sym2.mem_iff.mp hw with rfl | rfl <;> assumption
        exact ⟨u, huW, a, mem_sdiff.mpr ⟨ha, haW⟩, by
          simpa [Hierarchy.bundleOfPair, Hierarchy.topBundle, edgesBetween_comm] using hep⟩
    · rintro ⟨u, huW, v, hv, he⟩
      rcases mem_sdiff.mp hv with ⟨hvC, hvW⟩
      have huv : u ≠ v := fun h => hvW (h ▸ huW)
      refine ⟨s(u, v), mem_filter.mpr ⟨(mem_incidentBundlePairsSet_iff H).mpr
        ⟨mk_mem_topBundlePairs H (hW huW) hvC huv, u, huW, Sym2.mem_mk_left u v⟩, ?_⟩, he⟩
      intro hall
      exact hvW (hall v (Sym2.mem_mk_right u v))
  have hsum_out : ∑ p ∈ P_out, H.bundleWeight (H.bundleOfPair p) =
      H.bundleWeight (edgesBetween H.E (W.biUnion id) ((H.children S \ W).biUnion id)) := by
    unfold Hierarchy.bundleWeight
    rw [← hPout_eq, Finset.sum_biUnion]
    exact (bundleOfPair_pairwiseDisjoint H S).subset
      ((filter_subset _ _).trans (filter_subset _ _))
  -- Step 3: combine with x(δ(u)) = x(δ↑(u)) + x(δ→(u))
  have hcut_split : ∑ u ∈ W, H.bundleWeight (cut H.E u) =
      H.bundleWeight (cutUpSet H W) + ∑ u ∈ W, H.bundleWeight (H.cutAcross u) := by
    rw [← sum_bundleWeight_cutUp H hS hW, ← sum_add_distrib]
    exact sum_congr rfl fun u _ => bundleWeight_cut_eq_up_add_across H u
  have hP_total : H.bundleWeight (cutAcrossSet H W) =
      ∑ p ∈ P, H.bundleWeight (H.bundleOfPair p) :=
    (sum_bundleWeight_incidentBundlePairsSet H hS hW).symm
  linarith

/-- For any non-singleton `S ∈ ℋ`, `x(E→(S)) ≥ |𝒜(S)| - 1 - ε_η / 2` (`matching.tex:240–243`). -/
theorem edgesAcross_weight_ge (H : Hierarchy x₀ u₀ v₀ ε_η) (hx₀ : IsHeldKarpFeasible x₀)
    {S : Finset V} (hS : S ∈ H.cuts) (hcard : 2 ≤ S.card) :
    ((H.children S).card : ℝ) - 1 - ε_η / 2 ≤ H.bundleWeight (H.edgesAcross S) := by
  have h2 := two_mul_cutAcrossSet_eq H hS (W := H.children S) subset_rfl
  rw [Finset.sdiff_self, biUnion_empty, edgesBetween_empty_right] at h2
  have h0 : H.bundleWeight (∅ : Finset (Sym2 V)) = 0 := by simp [Hierarchy.bundleWeight]
  rw [h0, add_zero] at h2
  have hacross_eq : cutAcrossSet H (H.children S) = H.edgesAcross S := by
    rw [← biUnion_incidentBundlePairsSet_eq_cutAcrossSet H hS subset_rfl,
      ← biUnion_topBundlePairs_eq_edgesAcross H hS]
    congr 1
    ext p
    simp only [mem_incidentBundlePairsSet_iff, and_iff_left_iff_imp]
    intro hp
    rcases (mem_topBundlePairs_iff H).mp hp with ⟨a, ha, b, _, _, rfl⟩
    exact ⟨a, ha, Sym2.mem_mk_left a b⟩
  have hup_eq : H.bundleWeight (cutUpSet H (H.children S)) = H.bundleWeight (cut H.E S) := by
    rw [← sum_bundleWeight_cutUp H hS subset_rfl, sum_bundleWeight_cutUp_children H hS hcard]
  rw [hacross_eq, hup_eq] at h2
  have hsum_lo : 2 * ((H.children S).card : ℝ) ≤
      ∑ u ∈ H.children S, H.bundleWeight (cut H.E u) := by
    calc 2 * ((H.children S).card : ℝ)
        = ∑ _u ∈ H.children S, (2 : ℝ) := by rw [sum_const, nsmul_eq_mul]; ring
      _ ≤ ∑ u ∈ H.children S, H.bundleWeight (cut H.E u) :=
          sum_le_sum fun u hu => H.two_le_cut_of_isHeldKarpFeasible hx₀ (H.children_subset_cuts S hu)
  have hS_hi : H.bundleWeight (cut H.E S) ≤ 2 + ε_η := H.nearMinCut S hS
  linarith

/-- **Lemma 6.3** (`fact:anothercutineq`, `matching.tex:68–86`):
For any `S ∈ ℋ` and `W ⊊ 𝒜(S)`,
`x(δ→(W)) ≥ (1 / 2) ∑_{u ∈ W} x(δ(u)) - ε_η / 2 ≥ |W| - ε_η / 2`.

Note: `matching.tex:73` has minor typos `x(δ(a))` for `x(δ(u))` and `ε` for `ε_η`, and
`matching.tex:79, 81` have unmatched parentheses. -/
theorem lemma_6_3 (H : Hierarchy x₀ u₀ v₀ ε_η) (hx₀ : IsHeldKarpFeasible x₀)
    {S : Finset V} (hS : S ∈ H.cuts) {W : Finset (Finset V)} (hW : W ⊂ H.children S) :
    (1 / 2 : ℝ) * (∑ u ∈ W, H.bundleWeight (cut H.E u)) - ε_η / 2 ≤
      H.bundleWeight (cutAcrossSet H W) ∧
    (W.card : ℝ) - ε_η / 2 ≤
      (1 / 2 : ℝ) * (∑ u ∈ W, H.bundleWeight (cut H.E u)) - ε_η / 2 := by
  have hWsub : W ⊆ H.children S := hW.subset
  obtain ⟨v₀', hv₀'⟩ := sdiff_nonempty.mpr hW.not_subset
  have hv₀'C : v₀' ∈ H.children S := (mem_sdiff.mp hv₀').1
  have hcard : 2 ≤ S.card := by
    have h1 : 1 ≤ v₀'.card := card_pos.mpr (H.nonempty v₀' (H.children_subset_cuts S hv₀'C))
    have hlt := card_lt_card (H.child_ssubset hv₀'C)
    omega
  let U_W := W.biUnion id
  let U_R := (H.children S \ W).biUnion id
  have hdisj_UR : Disjoint U_W U_R := by
    rw [Finset.disjoint_biUnion_left]
    intro u hu
    rw [Finset.disjoint_biUnion_right]
    intro v hv
    have hvu : u ≠ v := fun h => (mem_sdiff.mp hv).2 (h ▸ hu)
    exact H.children_pairwiseDisjoint S (hWsub hu) (mem_sdiff.mp hv).1 hvu
  have hunion : U_W ∪ U_R = S := by
    rw [← union_biUnion, union_sdiff_of_subset hWsub, H.biUnion_children_eq hS hcard]
  have hUR_sub : U_R ⊆ S := hunion ▸ subset_union_right
  have hS_sdiff : S \ U_R = U_W := by
    rw [← hunion, union_sdiff_cancel_right hdisj_UR]
  have hUR_ne : U_R.Nonempty := by
    obtain ⟨x, hx⟩ := H.nonempty v₀' (H.children_subset_cuts S hv₀'C)
    exact ⟨x, mem_biUnion.mpr ⟨v₀', hv₀', hx⟩⟩
  have hUR_u₀ : u₀ ∉ U_R := fun h => H.u₀_not_mem S hS (hUR_sub h)
  have hUR_v₀ : v₀ ∉ U_R := fun h => H.v₀_not_mem S hS (hUR_sub h)
  -- (a) x(E(U_W, U_R)) + x(E(U_R, Sᶜ)) = x(δ(U_R)) ≥ 2
  have ha : (2 : ℝ) ≤
      H.bundleWeight (edgesBetween H.E U_W U_R) + H.bundleWeight (edgesBetween H.E U_R Sᶜ) := by
    have hcut_UR : cut H.E U_R = edgesBetween H.E U_R U_W ∪ edgesBetween H.E U_R Sᶜ := by
      rw [cut_eq_edgesBetween_of_subset H.E hUR_sub, hS_sdiff]
    have hdisj_e : Disjoint (edgesBetween H.E U_R U_W) (edgesBetween H.E U_R Sᶜ) :=
      disjoint_edgesBetween_right (disjoint_compl_right.mono_left (hunion ▸ subset_union_left))
        (disjoint_compl_right.mono_left hUR_sub)
    have h2 : (2 : ℝ) ≤ ∑ e ∈ cut H.E U_R, x₀ e :=
      (weightedGraphOfHeldKarp x₀ u₀ v₀ hx₀).two_le_cut' hUR_ne hUR_u₀ hUR_v₀
    unfold Hierarchy.bundleWeight
    rw [edgesBetween_comm H.E U_W U_R, ← sum_union hdisj_e, ← hcut_UR]
    exact h2
  -- (b) x(δ↑(W)) + x(E(U_R, Sᶜ)) = x(δ(S)) ≤ 2 + ε_η
  have hb : H.bundleWeight (cutUpSet H W) + H.bundleWeight (edgesBetween H.E U_R Sᶜ) ≤ 2 + ε_η := by
    rw [cutUpSet_eq_edgesBetween H hS hWsub]
    have hdisj_e : Disjoint (edgesBetween H.E U_W Sᶜ) (edgesBetween H.E U_R Sᶜ) :=
      disjoint_edgesBetween_left hdisj_UR (disjoint_compl_right.mono_left (hunion ▸ subset_union_left))
    unfold Hierarchy.bundleWeight
    rw [← sum_union hdisj_e, ← edgesBetween_union_left, hunion, ← cut_eq_edgesBetween_compl]
    exact H.nearMinCut S hS
  have hid := two_mul_cutAcrossSet_eq H hS hWsub
  have hsum_lo : 2 * (W.card : ℝ) ≤ ∑ u ∈ W, H.bundleWeight (cut H.E u) := by
    calc 2 * (W.card : ℝ)
        = ∑ _u ∈ W, (2 : ℝ) := by rw [sum_const, nsmul_eq_mul]; ring
      _ ≤ ∑ u ∈ W, H.bundleWeight (cut H.E u) :=
          sum_le_sum fun u hu => H.two_le_cut_of_isHeldKarpFeasible hx₀ (H.children_subset_cuts S (hWsub hu))
  exact ⟨by linarith, by linarith⟩

/-- **Lemma 6.4** (`lem:three-nodes-good`, `matching.tex:89–99`):
For a degree cut `S ∈ ℋ` with `|𝒜(S)| = 3`, under `ε_{1/2} ≤ 0.0002`, `ε_η ≤ ε_{1/2}²`, and
Theorem 5.14 (`BadEdgeProps`), there are no bad top edge bundles in `E→(S)`.

Note: `matching.tex:90` omits repeating "degree cut" and the ambient parameter bounds
`ε_{1/2} ≤ 0.0002`, `ε_η ≤ ε_{1/2}²` (inherited from Section 6 / Theorem 5.14). -/
theorem lemma_6_4 (H : Hierarchy x₀ u₀ v₀ ε_η) (hx₀ : IsHeldKarpFeasible x₀)
    {μ : Finset (Sym2 V) → ℝ} {ε₁₂ : ℝ} {S : Finset V}
    (hS : H.IsDegreeCut S) (hcard3 : (H.children S).card = 3)
    (hε₁₂ : ε₁₂ ≤ 1 / 5000) (hε_η : ε_η ≤ ε₁₂ ^ 2)
    (hbad : BadEdgeProps H μ ε₁₂ S) :
    ∀ p ∈ H.topBundlePairs S, IsGoodTopBundlePair H μ ε₁₂ p := by
  intro p hp
  by_contra hnotgood
  rcases (mem_topBundlePairs_iff H).mp hp with ⟨u, hu, v, hv, huv, rfl⟩
  have hbad_uv : IsBadTopBundle H μ ε₁₂ u v := hnotgood
  have hbad_vu : IsBadTopBundle H μ ε₁₂ v u := (isBadTopBundle_comm H μ ε₁₂ u v).mp hbad_uv
  have hhalf : IsHalfEdge H ε₁₂ u v := (isBadTopBundle_iff H μ ε₁₂ u v).mp hbad_uv |>.1
  have hε₁₂_nn : 0 ≤ ε₁₂ := le_trans (abs_nonneg _) hhalf
  have hx_uv : H.bundleWeight (H.topBundle u v) ≤ 1 / 2 + ε₁₂ := by
    have := (abs_le.mp hhalf).2; linarith
  have hup_u : H.bundleWeight (H.cutUp u) ≤ 1 / 2 + 9 * ε₁₂ := hbad.1 u hu v hv huv hbad_uv
  have hup_v : H.bundleWeight (H.cutUp v) ≤ 1 / 2 + 9 * ε₁₂ := hbad.1 v hv u hu huv.symm hbad_vu
  -- Extract the unique third child w of S
  have hrem_card : (((H.children S).erase u).erase v).card = 1 := by
    have hv_mem : v ∈ (H.children S).erase u := mem_erase.mpr ⟨huv.symm, hv⟩
    rw [card_erase_of_mem hv_mem, card_erase_of_mem hu, hcard3]
  obtain ⟨w, hw_eq⟩ := card_eq_one.mp hrem_card
  have hw_mem : w ∈ ((H.children S).erase u).erase v := hw_eq ▸ mem_singleton_self w
  have hwv : w ≠ v := (mem_erase.mp hw_mem).1
  have hwu : w ≠ u := (mem_erase.mp (mem_erase.mp hw_mem).2).1
  have hw : w ∈ H.children S := (mem_erase.mp (mem_erase.mp hw_mem).2).2
  have hchildren_eq : H.children S = {u, v, w} := by
    ext z
    simp only [mem_insert, mem_singleton]
    constructor
    · intro hz
      by_cases hzu : z = u
      · exact Or.inl hzu
      · by_cases hzv : z = v
        · exact Or.inr (Or.inl hzv)
        · have hz_rem : z ∈ ((H.children S).erase u).erase v :=
            mem_erase.mpr ⟨hzv, mem_erase.mpr ⟨hzu, hz⟩⟩
          rw [hw_eq, mem_singleton] at hz_rem
          exact Or.inr (Or.inr hz_rem)
    · rintro (rfl | rfl | rfl) <;> assumption
  have hcardS : 2 ≤ S.card := by
    have h1 : 1 ≤ u.card := card_pos.mpr (H.nonempty u (H.children_subset_cuts S hu))
    have hlt := card_lt_card (H.child_ssubset hu)
    omega
  -- Expand x(δ(u)), x(δ(v)), x(δ(w)), and x(δ(S))
  have herase_u : (H.children S).erase u = {v, w} := by
    ext z; rw [mem_erase, hchildren_eq]
    simp only [mem_insert, mem_singleton]
    constructor
    · rintro ⟨hzu, rfl | rfl | rfl⟩
      · exact absurd rfl hzu
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact ⟨huv.symm, Or.inr (Or.inl rfl)⟩
      · exact ⟨hwu, Or.inr (Or.inr rfl)⟩
  have herase_v : (H.children S).erase v = {u, w} := by
    ext z; rw [mem_erase, hchildren_eq]
    simp only [mem_insert, mem_singleton]
    constructor
    · rintro ⟨hzv, rfl | rfl | rfl⟩
      · exact Or.inl rfl
      · exact absurd rfl hzv
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact ⟨huv, Or.inl rfl⟩
      · exact ⟨hwv, Or.inr (Or.inr rfl)⟩
  have herase_w : (H.children S).erase w = {u, v} := by
    ext z; rw [mem_erase, hchildren_eq]
    simp only [mem_insert, mem_singleton]
    constructor
    · rintro ⟨hzw, rfl | rfl | rfl⟩
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact absurd rfl hzw
    · rintro (rfl | rfl)
      · exact ⟨hwu.symm, Or.inl rfl⟩
      · exact ⟨hwv.symm, Or.inr (Or.inl rfl)⟩
  have hdu : H.bundleWeight (cut H.E u) =
      H.bundleWeight (H.cutUp u) + H.bundleWeight (H.topBundle u v) +
      H.bundleWeight (H.topBundle u w) := by
    rw [bundleWeight_cut_eq_up_add_across, bundleWeight_cutAcross_eq_sum_incident H hS.1 hu,
      sum_incidentBundlePairs_eq_sum_erase H hu, herase_u, sum_pair hwv.symm]
    simp [Hierarchy.bundleOfPair, add_assoc]
  have hdv : H.bundleWeight (cut H.E v) =
      H.bundleWeight (H.cutUp v) + H.bundleWeight (H.topBundle u v) +
      H.bundleWeight (H.topBundle v w) := by
    rw [bundleWeight_cut_eq_up_add_across, bundleWeight_cutAcross_eq_sum_incident H hS.1 hv,
      sum_incidentBundlePairs_eq_sum_erase H hv, herase_v, sum_pair hwu.symm]
    simp [Hierarchy.bundleOfPair, Hierarchy.topBundle, edgesBetween_comm, add_assoc]
  have hdw : H.bundleWeight (cut H.E w) =
      H.bundleWeight (H.cutUp w) + H.bundleWeight (H.topBundle u w) +
      H.bundleWeight (H.topBundle v w) := by
    rw [bundleWeight_cut_eq_up_add_across, bundleWeight_cutAcross_eq_sum_incident H hS.1 hw,
      sum_incidentBundlePairs_eq_sum_erase H hw, herase_w, sum_pair huv]
    simp [Hierarchy.bundleOfPair, Hierarchy.topBundle, edgesBetween_comm, add_assoc]
  have hdS : H.bundleWeight (cut H.E S) =
      H.bundleWeight (H.cutUp u) + H.bundleWeight (H.cutUp v) + H.bundleWeight (H.cutUp w) := by
    rw [← sum_bundleWeight_cutUp_children H hS.1 hcardS, hchildren_eq,
      sum_insert (by simp [huv, hwu.symm]), sum_pair hwv.symm]
    ring
  have hdu_ge : (2 : ℝ) ≤ H.bundleWeight (cut H.E u) :=
    H.two_le_cut_of_isHeldKarpFeasible hx₀ (H.children_subset_cuts S hu)
  have hdv_ge : (2 : ℝ) ≤ H.bundleWeight (cut H.E v) :=
    H.two_le_cut_of_isHeldKarpFeasible hx₀ (H.children_subset_cuts S hv)
  have hdS_ge : (2 : ℝ) ≤ H.bundleWeight (cut H.E S) :=
    H.two_le_cut_of_isHeldKarpFeasible hx₀ hS.1
  have hdw_le : H.bundleWeight (cut H.E w) ≤ 2 + ε_η :=
    H.nearMinCut w (H.children_subset_cuts S hw)
  nlinarith

/-- Corollary of Lemma 6.4: when `|𝒜(S)| = 3`, `badBundlePairs H μ ε₁₂ S = ∅`. -/
theorem badBundlePairs_eq_empty_of_card_three (H : Hierarchy x₀ u₀ v₀ ε_η)
    (hx₀ : IsHeldKarpFeasible x₀) {μ : Finset (Sym2 V) → ℝ} {ε₁₂ : ℝ} {S : Finset V}
    (hS : H.IsDegreeCut S) (hcard3 : (H.children S).card = 3)
    (hε₁₂ : ε₁₂ ≤ 1 / 5000) (hε_η : ε_η ≤ ε₁₂ ^ 2)
    (hbad : BadEdgeProps H μ ε₁₂ S) :
    badBundlePairs H μ ε₁₂ S = ∅ := by
  rw [eq_empty_iff_forall_notMem]
  intro p hp
  rcases (mem_badBundlePairs_iff H).mp hp with ⟨hpT, hpBad⟩
  exact hpBad (lemma_6_4 H hx₀ hS hcard3 hε₁₂ hε_η hbad p hpT)

end MetricTSP

end -- public section
