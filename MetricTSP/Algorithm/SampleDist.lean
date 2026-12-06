module

public import MetricTSP.Algorithm.Sample
public import MetricTSP.Basic.SpanningTrees
import MetricTSP.Algorithm.SampleBits
import MetricTSP.Algorithm.SampleContract
import MetricTSP.Algorithm.SamplePartition
import MetricTSP.Algorithm.SampleCorrect

/-!
# Output distribution of sequential spanning-tree sampling

This file proves that the output distribution of `MetricTSP.sampleTree n t w` on a uniform random
bit string of length `L ≥ (edgePairs n).length * t` is within `2 * m / 2 ^ t` in `L¹` distance
(where `m = (edgePairs n).length`) of the `λ`-uniform spanning-tree distribution
`lambdaUniform E (edgeVec n w)`.

## Main definitions and results

* `MetricTSP.sampleTreeDist`: the empirical probability `ν T` over `{0, 1} ^ L` that
  `treeEdges n (sampleTree n t w (List.ofFn r)) = T`.
* `MetricTSP.sampleTree_dist_error`:
  `∑ T, |sampleTreeDist n t L w T - lambdaUniform E (edgeVec n w) T| ≤ 2 * m / 2 ^ t`.
-/

namespace MetricTSP

open Finset SampleBits

/-! ### Empirical output distribution -/

@[expose] public section

open Classical in
/-- The output distribution of `sampleTree n t w` over uniform random bit strings of length `L`:
`ν T = #{r : Fin L → Bool | treeEdges n (sampleTree n t w (List.ofFn r)) = T} / 2 ^ L`. -/
noncomputable def sampleTreeDist (n t L : ℕ) (w : List ℚ) (T : Finset (Sym2 (Fin n))) : ℝ :=
  (((Finset.univ : Finset (Fin L → Bool)).filter fun r =>
    treeEdges n (sampleTree n t w (List.ofFn r)) = T).card : ℝ) / (2 : ℝ) ^ L

end

/-! ### Step distribution and exact conditional target distribution -/

open Classical in
/-- Output distribution of folding `sampleStep t (2 ^ t)` over remaining edges `L` starting from
`st0` with `K` uniform random bits. -/
private noncomputable def stepDist (n t K : ℕ) (L : List (ℕ × ℕ)) (st0 : SampleState)
    (T : Finset (Sym2 (Fin n))) : ℝ :=
  (((Finset.univ : Finset (Fin K → Bool)).filter fun r =>
    treeEdges n (L.foldl (sampleStep t (2 ^ t)) { st0 with remBits := List.ofFn r }).chosen = T).card : ℝ) /
    (2 : ℝ) ^ K

open Classical in
/-- Exact `W`-weighted conditional distribution over completions `F ⊆ treeEdges n L` of forest `A`
into a spanning tree of `completeEdges (Fin n)`. -/
private noncomputable def targetDist {n : ℕ} (W : Sym2 (Fin n) → ℤ)
    (A : Finset (Sym2 (Fin n))) (L : List (ℕ × ℕ)) (T : Finset (Sym2 (Fin n))) : ℝ :=
  let Z : ℤ := ∑ F ∈ (treeEdges n L).powerset.filter
      (fun F => IsSpanningTree (completeEdges (Fin n)) (A ∪ F)), ∏ e ∈ F, W e
  if A ⊆ T ∧ T \ A ⊆ treeEdges n L ∧ IsSpanningTree (completeEdges (Fin n)) T then
    ((∏ e ∈ T \ A, W e : ℤ) : ℝ) / (Z : ℝ)
  else 0

private lemma stepDist_nonneg (n t K : ℕ) (L : List (ℕ × ℕ)) (st0 : SampleState)
    (T : Finset (Sym2 (Fin n))) : 0 ≤ stepDist n t K L st0 T := by
  unfold stepDist
  positivity

private lemma sum_stepDist (n t K : ℕ) (L : List (ℕ × ℕ)) (st0 : SampleState) :
    ∑ T : Finset (Sym2 (Fin n)), stepDist n t K L st0 T = 1 := by
  classical
  unfold stepDist
  rw [← Finset.sum_div]
  let f : (Fin K → Bool) → Finset (Sym2 (Fin n)) := fun r =>
    treeEdges n (L.foldl (sampleStep t (2 ^ t)) { st0 with remBits := List.ofFn r }).chosen
  have hsum_card : ∑ T : Finset (Sym2 (Fin n)),
      ((Finset.univ : Finset (Fin K → Bool)).filter fun r => f r = T).card = 2 ^ K := by
    rw [← Finset.card_biUnion]
    · have hbi : (Finset.univ : Finset (Finset (Sym2 (Fin n)))).biUnion
          (fun T => (Finset.univ : Finset (Fin K → Bool)).filter fun r => f r = T) = Finset.univ := by
        ext r
        simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and, iff_true]
        exact ⟨f r, rfl⟩
      rw [hbi, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    · intro T₁ _ T₂ _ hne
      refine Finset.disjoint_left.mpr fun r h1 h2 => hne ?_
      exact (Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2
  have hsumR : (∑ T : Finset (Sym2 (Fin n)),
      (((Finset.univ : Finset (Fin K → Bool)).filter fun r => f r = T).card : ℝ)) = (2 : ℝ) ^ K := by
    exact_mod_cast hsum_card
  rw [hsumR, div_self (by positivity)]

open Classical in
private lemma prod_eq_zero_of_sum_eq_zero {n : ℕ} {W : Sym2 (Fin n) → ℤ}
    (hW : ∀ e ∈ completeEdges (Fin n), 0 ≤ W e)
    {A : Finset (Sym2 (Fin n))} {S : Finset (Sym2 (Fin n))}
    (hsum : ∑ F ∈ S.powerset.filter (fun F => IsSpanningTree (completeEdges (Fin n)) (A ∪ F)),
        ∏ e ∈ F, W e = 0)
    {F : Finset (Sym2 (Fin n))} (hFS : F ⊆ S)
    (hst : IsSpanningTree (completeEdges (Fin n)) (A ∪ F)) :
    ∏ e ∈ F, W e = 0 := by
  have hmem : F ∈ S.powerset.filter (fun F => IsSpanningTree (completeEdges (Fin n)) (A ∪ F)) :=
    Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hFS, hst⟩
  have hnn : ∀ F' ∈ S.powerset.filter (fun F => IsSpanningTree (completeEdges (Fin n)) (A ∪ F)),
      0 ≤ ∏ e ∈ F', W e := fun F' hF' =>
    Finset.prod_nonneg fun e he => hW e ((Finset.mem_filter.mp hF').2.1 (Finset.mem_union_right A he))
  exact (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hsum F hmem

/-! ### Main inductive `L¹` bound along the sequential fold -/

open Classical in
private lemma foldl_sampleStep_l1_le {n t : ℕ} {W : Sym2 (Fin n) → ℤ}
    (hW : ∀ e ∈ completeEdges (Fin n), 0 ≤ W e)
    {L : List (ℕ × ℕ)} {K : ℕ} (hK : L.length * t ≤ K)
    {A : Finset (Sym2 (Fin n))} {rep : Fin n → ℕ} {st0 : SampleState}
    (hrep : IsForestRep n A st0.verts rep)
    (hrem : st0.remEdges = mappedEdges n rep W L)
    (hch : treeEdges n st0.chosen = A)
    (hL_lt : ∀ p ∈ L, p.1 < n ∧ p.2 < n ∧ p.1 ≠ p.2)
    (hL_nodup : (pairEdgeList n L).Nodup)
    (hL_disj : Disjoint A (treeEdges n L))
    (hZpos : 0 < (Cslib.Complexity.WeightedGraph.mk st0.verts st0.remEdges).weightedSpanningTreeCount) :
    ∑ T : Finset (Sym2 (Fin n)), |stepDist n t K L st0 T - targetDist W A L T| ≤
      2 * (L.length : ℝ) / (2 : ℝ) ^ t := by
  induction L generalizing K A rep st0 with
  | nil =>
    simp only [List.length_nil, Nat.cast_zero, mul_zero, zero_div]
    rw [hrem, forest_contraction_partition W hrep hL_lt hL_nodup hL_disj] at hZpos
    simp only [treeEdges_nil, Finset.powerset_empty, Finset.sum_filter, Finset.sum_singleton,
      Finset.union_empty, Finset.prod_empty] at hZpos
    have hstA : IsSpanningTree (completeEdges (Fin n)) A := by
      by_contra hnst; simp [hnst] at hZpos
    have hzero : ∀ T : Finset (Sym2 (Fin n)), stepDist n t K [] st0 T = targetDist W A [] T := by
      intro T
      unfold stepDist targetDist
      simp only [List.foldl_nil, hch, treeEdges_nil, Finset.powerset_empty, Finset.sum_filter,
        Finset.sum_singleton, Finset.union_empty, Finset.prod_empty, hstA, ↓reduceIte,
        Int.cast_one, div_one]
      by_cases hTA : A = T
      · subst hTA
        have hcond : A ⊆ A ∧ A \ A ⊆ ∅ ∧ IsSpanningTree (completeEdges (Fin n)) A :=
          ⟨Subset.rfl, by simp, hstA⟩
        rw [ite_eq_left_iff.mpr fun h => False.elim (h hcond)]
        have hcard : ((Finset.univ : Finset (Fin K → Bool)).filter fun _ => A = A).card = 2 ^ K := by
          simp [Fintype.card_bool, Fintype.card_fin]
        rw [hcard, Finset.sdiff_self, Finset.prod_empty, Int.cast_one, Nat.cast_pow, Nat.cast_ofNat,
          div_self (by positivity)]
      · have hnot : ¬ (A ⊆ T ∧ T \ A ⊆ ∅ ∧ IsSpanningTree (completeEdges (Fin n)) T) := by
          rintro ⟨hsub, hsdiff, _⟩
          have hTsub : T ⊆ A := Finset.sdiff_eq_empty_iff_subset.mp (Finset.subset_empty.mp hsdiff)
          exact hTA (Finset.Subset.antisymm hsub hTsub)
        rw [ite_eq_right_iff.mpr fun h => False.elim (hnot h)]
        have hcard : ((Finset.univ : Finset (Fin K → Bool)).filter fun _ => A = T).card = 0 := by
          simp [hTA]
        rw [hcard, Nat.cast_zero, zero_div]
    simp_rw [hzero, sub_self, abs_zero, Finset.sum_const_zero, le_rfl]
  | cons p rest ih =>
    rcases p with ⟨u, v⟩
    rcases hL_lt (u, v) List.mem_cons_self with ⟨hu, hv, huv⟩
    let uF : Fin n := ⟨u, hu⟩
    let vF : Fin n := ⟨v, hv⟩
    have huvF : uF ≠ vF := fun h => huv (congrArg Fin.val h)
    have hrest_lt : ∀ q ∈ rest, q.1 < n ∧ q.2 < n ∧ q.1 ≠ q.2 :=
      fun q hq => hL_lt q (List.mem_cons_of_mem _ hq)
    have hpe : pairEdgeList n ((u, v) :: rest) = s(uF, vF) :: pairEdgeList n rest := by
      simp [pairEdgeList, hu, hv, uF, vF]
    rw [hpe, List.nodup_cons] at hL_nodup
    rcases hL_nodup with ⟨hnot_rest, hrest_nodup⟩
    have hnot_treeRest : s(uF, vF) ∉ treeEdges n rest := by
      rwa [treeEdges_eq_toFinset_pairEdgeList, List.mem_toFinset]
    have htree_cons : treeEdges n ((u, v) :: rest) = insert s(uF, vF) (treeEdges n rest) :=
      treeEdges_cons_of_lt hu hv rest
    have hnotA : s(uF, vF) ∉ A := by
      intro hA
      exact Finset.disjoint_left.mp hL_disj hA (by rw [htree_cons]; exact Finset.mem_insert_self _ _)
    have hrest_disj : Disjoint A (treeEdges n rest) := by
      rw [htree_cons] at hL_disj
      exact Disjoint.mono_right (Finset.subset_insert _ _) hL_disj
    have hmap_cons : mappedEdges n rep W ((u, v) :: rest) =
        ⟨rep uF, rep vF, W s(uF, vF)⟩ :: mappedEdges n rep W rest := by
      simp [mappedEdges, hu, hv, uF, vF]
    have hrem' : st0.remEdges = ⟨rep uF, rep vF, W s(uF, vF)⟩ :: mappedEdges n rep W rest :=
      hrem.trans hmap_cons
    have hKt : t + rest.length * t ≤ K := by
      simp only [List.length_cons, Nat.add_mul, Nat.one_mul] at hK
      omega
    obtain ⟨K', rfl⟩ : ∃ K', K = t + K' := ⟨K - t, by omega⟩
    have hK' : rest.length * t ≤ K' := by omega
    let G : Cslib.Complexity.WeightedGraph :=
      ⟨st0.verts, ⟨rep uF, rep vF, W s(uF, vF)⟩ :: mappedEdges n rep W rest⟩
    let G' : Cslib.Complexity.WeightedGraph := ⟨st0.verts, mappedEdges n rep W rest⟩
    let Z : ℤ := G.weightedSpanningTreeCount
    let Z' : ℤ := G'.weightedSpanningTreeCount
    have hZ_gt : 0 < Z := by simpa [G, Z, hrem'] using hZpos
    have hZ_part : Z = ∑ F ∈ (treeEdges n ((u, v) :: rest)).powerset.filter
        (fun F => IsSpanningTree (completeEdges (Fin n)) (A ∪ F)), ∏ e ∈ F, W e := by
      change (Cslib.Complexity.WeightedGraph.mk st0.verts _).weightedSpanningTreeCount = _
      rw [← hmap_cons]
      exact forest_contraction_partition W hrep hL_lt
        (by rw [hpe, List.nodup_cons]; exact ⟨hnot_rest, hrest_nodup⟩) hL_disj
    have hZ'_part : Z' = ∑ F ∈ (treeEdges n rest).powerset.filter
        (fun F => IsSpanningTree (completeEdges (Fin n)) (A ∪ F)), ∏ e ∈ F, W e :=
      forest_contraction_partition W hrep hrest_lt hrest_nodup hrest_disj
    have hZ'_nn : 0 ≤ Z' := by
      rw [hZ'_part]
      exact Finset.sum_nonneg fun F hF => Finset.prod_nonneg fun e he =>
        hW e ((Finset.mem_filter.mp hF).2.1 (Finset.mem_union_right A he))
    let stNo : SampleState := ⟨st0.verts, mappedEdges n rep W rest, st0.chosen, []⟩
    let stYes : SampleState :=
      ⟨contractVerts (rep vF) st0.verts,
        contractEdges (rep uF) (rep vF) (mappedEdges n rep W rest),
        (u, v) :: st0.chosen, []⟩
    let cond : (Fin t → Bool) → Bool := fun b =>
      decide (rep uF ≠ rep vF) &&
        decide ((Cslib.BitString.binaryValue (List.ofFn b) : ℤ) * Z < ((2 ^ t : ℕ) : ℤ) * (Z - Z'))
    have hstep_split : ∀ T,
        stepDist n t (t + K') ((u, v) :: rest) st0 T =
          (((Finset.univ : Finset (Fin t → Bool)).filter fun b => cond b = true).card : ℝ) /
              (2 : ℝ) ^ t * stepDist n t K' rest stYes T +
          (((Finset.univ : Finset (Fin t → Bool)).filter fun b => cond b = false).card : ℝ) /
              (2 : ℝ) ^ t * stepDist n t K' rest stNo T := by
      intro T
      have hfun : ∀ r : Fin (t + K') → Bool,
          treeEdges n (((u, v) :: rest).foldl (sampleStep t (2 ^ t))
            { st0 with remBits := List.ofFn r }).chosen =
          if cond (splitBitsEquiv t K' r).1 then
            treeEdges n (rest.foldl (sampleStep t (2 ^ t))
              { stYes with remBits := List.ofFn (splitBitsEquiv t K' r).2 }).chosen
          else
            treeEdges n (rest.foldl (sampleStep t (2 ^ t))
              { stNo with remBits := List.ofFn (splitBitsEquiv t K' r).2 }).chosen := by
        intro r
        obtain ⟨htake, hdrop⟩ := list_ofFn_take_drop t K' r
        simp only [List.foldl_cons, sampleStep, hrem', htake, hdrop]
        change treeEdges n (rest.foldl (sampleStep t (2 ^ t))
            (if cond (splitBitsEquiv t K' r).1 = true then
              { stYes with remBits := List.ofFn (splitBitsEquiv t K' r).2 }
            else
              { stNo with remBits := List.ofFn (splitBitsEquiv t K' r).2 })).chosen = _
        cases cond (splitBitsEquiv t K' r).1 <;> rfl
      unfold stepDist
      simp_rw [hfun]
      exact prob_splitBits t K' cond
        (fun v => treeEdges n (rest.foldl (sampleStep t (2 ^ t)) { stYes with remBits := List.ofFn v }).chosen)
        (fun v => treeEdges n (rest.foldl (sampleStep t (2 ^ t)) { stNo with remBits := List.ofFn v }).chosen) T
    by_cases hsame : rep uF = rep vF
    · -- Loop case: edge is never taken, `Z = Z'`, `targetDist` unchanged.
      have hcond_false : ∀ b, cond b = false := fun b => by simp [cond, hsame]
      have hZ_eq : Z = Z' :=
        weightedSpanningTreeCount_cons_loop st0.verts _ (mappedEdges n rep W rest) hsame
      have hZ'_pos : 0 < Z' := hZ_eq ▸ hZ_gt
      have hstep_eq : ∀ T, stepDist n t (t + K') ((u, v) :: rest) st0 T =
          stepDist n t K' rest stNo T := by
        intro T
        rw [hstep_split T, card_filter_false_add_true]
        have h0 : ((Finset.univ : Finset (Fin t → Bool)).filter fun b => cond b = true).card = 0 := by
          simp [hcond_false]
        simp [h0]
      have htarget_eq : ∀ T, targetDist W A ((u, v) :: rest) T = targetDist W A rest T := by
        intro T
        unfold targetDist
        rw [← hZ_part, ← hZ'_part, hZ_eq]
        by_cases h1 : A ⊆ T ∧ T \ A ⊆ treeEdges n rest ∧ IsSpanningTree (completeEdges (Fin n)) T
        · have h2 : A ⊆ T ∧ T \ A ⊆ treeEdges n ((u, v) :: rest) ∧
              IsSpanningTree (completeEdges (Fin n)) T :=
            ⟨h1.1, h1.2.1.trans (by rw [htree_cons]; exact Finset.subset_insert _ _), h1.2.2⟩
          rw [ite_eq_left_iff.mpr fun h => False.elim (h h2),
            ite_eq_left_iff.mpr fun h => False.elim (h h1)]
        · have h2 : ¬ (A ⊆ T ∧ T \ A ⊆ treeEdges n ((u, v) :: rest) ∧
              IsSpanningTree (completeEdges (Fin n)) T) := by
            rintro ⟨hAT, hsub, hst⟩
            apply h1
            refine ⟨hAT, fun e he => ?_, hst⟩
            rw [htree_cons] at hsub
            rcases Finset.mem_insert.mp (hsub he) with rfl | hmem
            · have hT_eq : A ∪ (T \ A) = T := Finset.union_sdiff_of_subset hAT
              exact False.elim (not_isSpanningTree_of_same_rep hrep huvF hsame hnotA he
                (hT_eq.symm ▸ hst))
            · exact hmem
          rw [ite_eq_right_iff.mpr fun h => False.elim (h2 h),
            ite_eq_right_iff.mpr fun h => False.elim (h1 h)]
      simp_rw [hstep_eq, htarget_eq]
      have hih := ih hK' (st0 := stNo) hrep rfl hch hrest_lt hrest_nodup hrest_disj hZ'_pos
      refine hih.trans ?_
      have hle : (rest.length : ℝ) ≤ ((u, v) :: rest).length := by simp
      have h2t : (0 : ℝ) < (2 : ℝ) ^ t := by positivity
      exact div_le_div_of_nonneg_right (by linarith) h2t.le
    · -- Non-loop case: contraction-deletion applies.
      have hcd := weightedSpanningTreeCount_cons_contract_delete st0.verts
        (hrep.2.2.2.2.1 uF) (hrep.2.2.2.2.1 vF) hsame (W s(uF, vF)) (mappedEdges n rep W rest)
      have hrep' := isForestRep_insert hrep hsame
      have hce := contractEdges_mappedEdges (u' := rep uF) (v' := rep vF) rep W
        (fun q hq => ⟨(hrest_lt q hq).1, (hrest_lt q hq).2.1⟩)
      have hdisj' : Disjoint (insert s(uF, vF) A) (treeEdges n rest) :=
        Finset.disjoint_insert_left.mpr ⟨hnot_treeRest, hrest_disj⟩
      let Zcon : ℤ := (Cslib.Complexity.WeightedGraph.mk stYes.verts stYes.remEdges).weightedSpanningTreeCount
      have hZcon_part : Zcon = ∑ F ∈ (treeEdges n rest).powerset.filter
          (fun F => IsSpanningTree (completeEdges (Fin n)) (insert s(uF, vF) A ∪ F)), ∏ e ∈ F, W e := by
        dsimp only [Zcon, stYes]
        rw [hce]
        exact forest_contraction_partition W hrep' hrest_lt hrest_nodup hdisj'
      have hZcon_nn : 0 ≤ Zcon := by
        rw [hZcon_part]
        exact Finset.sum_nonneg fun F hF => Finset.prod_nonneg fun e he =>
          hW e ((Finset.mem_filter.mp hF).2.1 (Finset.mem_union_right _ he))
      have he_comp : s(uF, vF) ∈ completeEdges (Fin n) := by simp [completeEdges, huvF]
      have hWe_nn : 0 ≤ W s(uF, vF) := hW _ he_comp
      have hZ_sub : Z - Z' = W s(uF, vF) * Zcon := by
        change G.weightedSpanningTreeCount - G'.weightedSpanningTreeCount = W s(uF, vF) * Zcon
        linarith
      have hdiff_nn : 0 ≤ Z - Z' := hZ_sub ▸ mul_nonneg hWe_nn hZcon_nn
      have hdiff_le : Z - Z' ≤ Z := by omega
      let pHat : ℝ :=
        (((Finset.univ : Finset (Fin t → Bool)).filter fun b => cond b = true).card : ℝ) / (2 : ℝ) ^ t
      let p : ℝ := ((Z - Z' : ℤ) : ℝ) / (Z : ℝ)
      have hpHat_eq : pHat =
          (((Finset.univ : Finset (Fin t → Bool)).filter fun b =>
            (Cslib.BitString.binaryValue (List.ofFn b) : ℤ) * Z <
              ((2 ^ t : ℕ) : ℤ) * (Z - Z')).card : ℝ) / (2 : ℝ) ^ t := by
        dsimp only [pHat, cond]
        have hfeq : ((Finset.univ : Finset (Fin t → Bool)).filter fun b =>
            (decide (rep uF ≠ rep vF) &&
              decide ((Cslib.BitString.binaryValue (List.ofFn b) : ℤ) * Z <
                ((2 ^ t : ℕ) : ℤ) * (Z - Z'))) = true) =
            ((Finset.univ : Finset (Fin t → Bool)).filter fun b =>
              (Cslib.BitString.binaryValue (List.ofFn b) : ℤ) * Z <
                ((2 ^ t : ℕ) : ℤ) * (Z - Z')) := by
          ext b
          simp [hsame]
        rw [hfeq]
      have hdiff_err : |pHat - p| ≤ 1 / (2 : ℝ) ^ t := by
        rw [hpHat_eq]
        exact bitThreshold_prob_error t hdiff_nn hdiff_le hZ_gt
      have hZR : (0 : ℝ) < (Z : ℝ) := Int.cast_pos.mpr hZ_gt
      have hp0 : 0 ≤ p := div_nonneg (by exact_mod_cast hdiff_nn) hZR.le
      have hp1 : p ≤ 1 := (div_le_one hZR).mpr (Int.cast_le.mpr hdiff_le)
      have h1mp : 1 - p = (Z' : ℝ) / (Z : ℝ) := by
        dsimp only [p]; push_cast; field_simp [hZR.ne']; ring
      let μ1 : Finset (Sym2 (Fin n)) → ℝ :=
        if 0 < Z - Z' then targetDist W (insert s(uF, vF) A) rest else fun _ => 0
      let μ0 : Finset (Sym2 (Fin n)) → ℝ :=
        if 0 < Z' then targetDist W A rest else fun _ => 0
      have htarget_split : ∀ T : Finset (Sym2 (Fin n)),
          targetDist W A ((u, v) :: rest) T = p * μ1 T + (1 - p) * μ0 T := by
        intro T
        unfold targetDist
        rw [← hZ_part]
        by_cases hT : A ⊆ T ∧ T \ A ⊆ treeEdges n ((u, v) :: rest) ∧
            IsSpanningTree (completeEdges (Fin n)) T
        · rw [ite_eq_left_iff.mpr fun h => False.elim (h hT)]
          by_cases heT : s(uF, vF) ∈ T
          · have hμ0 : μ0 T = 0 := by
              dsimp only [μ0]
              split_ifs
              · unfold targetDist
                have hnotSub : ¬ (A ⊆ T ∧ T \ A ⊆ treeEdges n rest ∧
                    IsSpanningTree (completeEdges (Fin n)) T) := fun h =>
                  hnot_treeRest (h.2.1 (Finset.mem_sdiff.mpr ⟨heT, hnotA⟩))
                rw [ite_eq_right_iff.mpr fun h => False.elim (hnotSub h)]
              · rfl
            rw [hμ0, mul_zero, add_zero]
            have hT1 : insert s(uF, vF) A ⊆ T ∧ T \ insert s(uF, vF) A ⊆ treeEdges n rest ∧
                IsSpanningTree (completeEdges (Fin n)) T := by
              refine ⟨Finset.insert_subset heT hT.1, fun f hf => ?_, hT.2.2⟩
              rcases Finset.mem_sdiff.mp hf with ⟨hfT, hfnot⟩
              have hfe : f ≠ s(uF, vF) := fun h => hfnot (h ▸ Finset.mem_insert_self _ _)
              have hfnotA : f ∉ A := fun h => hfnot (Finset.mem_insert_of_mem h)
              have hfmem := hT.2.1 (Finset.mem_sdiff.mpr ⟨hfT, hfnotA⟩)
              rw [htree_cons] at hfmem
              exact (Finset.mem_insert.mp hfmem).resolve_left hfe
            have hsdiff_eq : T \ A = insert s(uF, vF) (T \ insert s(uF, vF) A) := by
              ext f
              simp only [Finset.mem_sdiff, Finset.mem_insert]
              by_cases hfe : f = s(uF, vF)
              · subst hfe; simp [heT, hnotA]
              · simp [hfe]
            have hnot_sdiff : s(uF, vF) ∉ T \ insert s(uF, vF) A := by simp
            have hprod_split : ∏ f ∈ T \ A, W f = W s(uF, vF) * ∏ f ∈ T \ insert s(uF, vF) A, W f := by
              rw [hsdiff_eq, Finset.prod_insert hnot_sdiff]
            by_cases hpos1 : 0 < Z - Z'
            · have hWe_pos : 0 < W s(uF, vF) := by
                rcases eq_or_lt_of_le hWe_nn with h0 | hpos'
                · rw [← h0, zero_mul] at hZ_sub; omega
                · exact hpos'
              have hZcon_pos : 0 < Zcon := (pos_iff_pos_of_mul_pos (hZ_sub ▸ hpos1)).mp hWe_pos
              dsimp only [μ1]
              rw [ite_eq_left_iff.mpr fun h => False.elim (h hpos1)]
              unfold targetDist
              rw [← hZcon_part, ite_eq_left_iff.mpr fun h => False.elim (h hT1)]
              dsimp only [p]
              rw [hZ_sub, hprod_split]
              have hZconR : (Zcon : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hZcon_pos.ne'
              push_cast
              field_simp [hZconR, hZR.ne']
            · have h0 : Z - Z' = 0 := by omega
              dsimp only [μ1]
              rw [ite_eq_right_iff.mpr fun h => False.elim (hpos1 h), mul_zero]
              have hprod0 : ∏ f ∈ T \ A, W f = 0 := by
                rw [hprod_split]
                rcases eq_or_lt_of_le hWe_nn with hW0 | hWpos
                · rw [← hW0, zero_mul]
                · have hZcon0 : Zcon = 0 := by
                    have hmul0 : W s(uF, vF) * Zcon = 0 := by linarith
                    exact (mul_eq_zero.mp hmul0).resolve_left hWpos.ne'
                  have hF0 : ∏ f ∈ T \ insert s(uF, vF) A, W f = 0 :=
                    prod_eq_zero_of_sum_eq_zero hW (hZcon_part ▸ hZcon0) hT1.2.1
                      (by rw [Finset.union_sdiff_of_subset hT1.1]; exact hT.2.2)
                  rw [hF0, mul_zero]
              simp [hprod0]
          · have hμ1 : μ1 T = 0 := by
              dsimp only [μ1]
              split_ifs
              · unfold targetDist
                have hnotSub : ¬ (insert s(uF, vF) A ⊆ T ∧ T \ insert s(uF, vF) A ⊆ treeEdges n rest ∧
                    IsSpanningTree (completeEdges (Fin n)) T) := fun h =>
                  heT (h.1 (Finset.mem_insert_self _ _))
                rw [ite_eq_right_iff.mpr fun h => False.elim (hnotSub h)]
              · rfl
            rw [hμ1, mul_zero, zero_add]
            have hT0 : A ⊆ T ∧ T \ A ⊆ treeEdges n rest ∧
                IsSpanningTree (completeEdges (Fin n)) T := by
              refine ⟨hT.1, fun f hf => ?_, hT.2.2⟩
              have hfe : f ≠ s(uF, vF) := fun h => heT (h ▸ (Finset.mem_sdiff.mp hf).1)
              have hfmem := hT.2.1 hf
              rw [htree_cons] at hfmem
              exact (Finset.mem_insert.mp hfmem).resolve_left hfe
            by_cases hpos0 : 0 < Z'
            · dsimp only [μ0]
              rw [ite_eq_left_iff.mpr fun h => False.elim (h hpos0)]
              unfold targetDist
              rw [← hZ'_part, ite_eq_left_iff.mpr fun h => False.elim (h hT0), h1mp]
              have hZ'R : (Z' : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hpos0.ne'
              field_simp [hZ'R, hZR.ne']
            · have h0 : Z' = 0 := by omega
              dsimp only [μ0]
              rw [ite_eq_right_iff.mpr fun h => False.elim (hpos0 h), mul_zero]
              have hprod0 : ∏ f ∈ T \ A, W f = 0 :=
                prod_eq_zero_of_sum_eq_zero hW (hZ'_part ▸ h0) hT0.2.1
                  (by rw [Finset.union_sdiff_of_subset hT.1]; exact hT.2.2)
              simp [hprod0]
        · rw [ite_eq_right_iff.mpr fun h => False.elim (hT h)]
          have hμ1 : μ1 T = 0 := by
            dsimp only [μ1]
            split_ifs
            · unfold targetDist
              have hnot1 : ¬ (insert s(uF, vF) A ⊆ T ∧ T \ insert s(uF, vF) A ⊆ treeEdges n rest ∧
                  IsSpanningTree (completeEdges (Fin n)) T) := by
                rintro ⟨hsub1, hsdiff1, hst⟩
                apply hT
                refine ⟨(Finset.subset_insert _ _).trans hsub1, fun f hf => ?_, hst⟩
                rw [htree_cons]
                by_cases hfe : f = s(uF, vF)
                · rw [hfe]; exact Finset.mem_insert_self _ _
                · rcases Finset.mem_sdiff.mp hf with ⟨hfT, hfA⟩
                  exact Finset.mem_insert_of_mem
                    (hsdiff1 (Finset.mem_sdiff.mpr ⟨hfT, by simp [hfe, hfA]⟩))
              rw [ite_eq_right_iff.mpr fun h => False.elim (hnot1 h)]
            · rfl
          have hμ0 : μ0 T = 0 := by
            dsimp only [μ0]
            split_ifs
            · unfold targetDist
              have hnot0 : ¬ (A ⊆ T ∧ T \ A ⊆ treeEdges n rest ∧
                  IsSpanningTree (completeEdges (Fin n)) T) := by
                rintro ⟨hsub0, hsdiff0, hst⟩
                exact hT ⟨hsub0, hsdiff0.trans (by rw [htree_cons]; exact Finset.subset_insert _ _), hst⟩
              rw [ite_eq_right_iff.mpr fun h => False.elim (hnot0 h)]
            · rfl
          rw [hμ1, hμ0, mul_zero, mul_zero, add_zero]
      have hstep_comb : ∀ T, stepDist n t (t + K') ((u, v) :: rest) st0 T =
          pHat * stepDist n t K' rest stYes T + (1 - pHat) * stepDist n t K' rest stNo T := by
        intro T
        rw [hstep_split T, card_filter_false_add_true]
      simp_rw [hstep_comb, htarget_split]
      have hbound1 : p * ∑ T : Finset (Sym2 (Fin n)),
            |stepDist n t K' rest stYes T - μ1 T| ≤ p * (2 * (rest.length : ℝ) / (2 : ℝ) ^ t) := by
        by_cases hpos1 : 0 < Z - Z'
        · have hWe_pos : 0 < W s(uF, vF) := by
            rcases eq_or_lt_of_le hWe_nn with h0 | hpos'
            · rw [← h0, zero_mul] at hZ_sub; omega
            · exact hpos'
          have hZcon_pos : 0 < Zcon := (pos_iff_pos_of_mul_pos (hZ_sub ▸ hpos1)).mp hWe_pos
          have hμ1_eq : μ1 = targetDist W (insert s(uF, vF) A) rest := by
            dsimp only [μ1]; rw [ite_eq_left_iff.mpr fun h => False.elim (h hpos1)]
          rw [hμ1_eq]
          refine mul_le_mul_of_nonneg_left ?_ hp0
          have hchYes : treeEdges n stYes.chosen = insert s(uF, vF) A := by
            dsimp only [stYes]
            rw [treeEdges_cons_of_lt hu hv, hch]
          exact ih hK' (st0 := stYes) hrep' hce hchYes hrest_lt hrest_nodup hdisj' hZcon_pos
        · have h0 : Z - Z' = 0 := by omega
          have hpz : p = 0 := by simp [p, h0]
          simp [hpz]
      have hbound0 : (1 - p) * ∑ T : Finset (Sym2 (Fin n)),
            |stepDist n t K' rest stNo T - μ0 T| ≤
          (1 - p) * (2 * (rest.length : ℝ) / (2 : ℝ) ^ t) := by
        by_cases hpos0 : 0 < Z'
        · have hμ0_eq : μ0 = targetDist W A rest := by
            dsimp only [μ0]; rw [ite_eq_left_iff.mpr fun h => False.elim (h hpos0)]
          rw [hμ0_eq]
          refine mul_le_mul_of_nonneg_left ?_ (sub_nonneg.mpr hp1)
          exact ih hK' (st0 := stNo) hrep rfl hch hrest_lt hrest_nodup hrest_disj hpos0
        · have h0 : Z' = 0 := by omega
          have hp1z : 1 - p = 0 := by rw [h1mp, h0]; simp
          simp [hp1z]
      have hfinal := l1_step_bound hp0 hp1 hdiff_err
        (stepDist_nonneg n t K' rest stYes) (sum_stepDist n t K' rest stYes)
        (stepDist_nonneg n t K' rest stNo) (sum_stepDist n t K' rest stNo)
        hbound1 hbound0
      refine hfinal.trans (le_of_eq ?_)
      simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
      ring

/-! ### Relating `targetDist` at initialization to `lambdaUniform` -/

open Classical in
private lemma targetDist_init_eq_lambdaUniform {n : ℕ} {E : Finset (Sym2 (Fin n))} {w : List ℚ}
    (hE : E ⊆ completeEdges (Fin n))
    (hzero : ∀ e ∈ completeEdges (Fin n), e ∉ E → edgeVec n w e = 0)
    (T : Finset (Sym2 (Fin n))) :
    targetDist (clearedWeightFn n w) ∅ (edgePairs n) T = lambdaUniform E (edgeVec n w) T := by
  let W := clearedWeightFn n w
  let D : ℝ := (commonDenom (padWeights (edgePairs n).length w) : ℝ)
  have hD_pos : 0 < D := Nat.cast_pos.mpr (commonDenom_pos _)
  have hDn_pos : 0 < D ^ (n - 1) := pow_pos hD_pos _
  have hW_zero : ∀ e ∈ completeEdges (Fin n), e ∉ E → W e = 0 := fun e he hnotE => by
    have hmul : (W e : ℝ) = 0 := by rw [clearedWeightFn_cast_real, hzero e he hnotE, mul_zero]
    exact Int.cast_eq_zero.mp hmul
  have hZ_eq :
      ((∑ F ∈ (treeEdges n (edgePairs n)).powerset.filter
          (fun F => IsSpanningTree (completeEdges (Fin n)) (∅ ∪ F)),
        ∏ e ∈ F, clearedWeightFn n w e : ℤ) : ℝ) =
      D ^ (n - 1) * ∑ F ∈ spanningTrees E, treeWeight (edgeVec n w) F := by
    rw [treeEdges_edgePairs]
    simp only [Finset.empty_union]
    have hsub : spanningTrees E ⊆
        (completeEdges (Fin n)).powerset.filter (IsSpanningTree (completeEdges (Fin n))) := by
      intro F hF
      simp only [spanningTrees, Finset.mem_filter, Finset.mem_powerset] at hF ⊢
      exact ⟨hF.1.trans hE, hF.2.1.trans hE, hF.2.2⟩
    have hsum_eq : ∑ F ∈ (completeEdges (Fin n)).powerset.filter
          (IsSpanningTree (completeEdges (Fin n))), ∏ e ∈ F, clearedWeightFn n w e =
        ∑ F ∈ spanningTrees E, ∏ e ∈ F, clearedWeightFn n w e := by
      symm
      refine Finset.sum_subset hsub fun F hF hnotE => ?_
      simp only [Finset.mem_filter, Finset.mem_powerset] at hF
      have hnotSub : ¬ F ⊆ E := fun hFE => hnotE (by
        simp only [spanningTrees, Finset.mem_filter, Finset.mem_powerset]
        exact ⟨hFE, hFE, hF.2.2⟩)
      rw [Finset.not_subset] at hnotSub
      rcases hnotSub with ⟨e, heF, henotE⟩
      exact Finset.prod_eq_zero heF (hW_zero e (hF.1 heF) henotE)
    rw [hsum_eq, Int.cast_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun F hF => ?_
    have hFst : IsSpanningTree (completeEdges (Fin n)) F :=
      (Finset.mem_filter.mp (hsub hF)).2
    exact prod_clearedWeightFn_of_isSpanningTree w hFst
  unfold targetDist lambdaUniform
  dsimp only
  rw [hZ_eq, treeEdges_edgePairs]
  simp only [Finset.empty_subset, Finset.sdiff_empty, true_and]
  by_cases hTE : IsSpanningTree E T
  · have hTcomp : T ⊆ completeEdges (Fin n) ∧ IsSpanningTree (completeEdges (Fin n)) T :=
      ⟨hTE.1.trans hE, hTE.1.trans hE, hTE.2⟩
    rw [ite_eq_left_iff.mpr fun h => False.elim (h hTcomp),
      ite_eq_left_iff.mpr fun h => False.elim (h hTE)]
    rw [prod_clearedWeightFn_of_isSpanningTree w hTcomp.2]
    exact mul_div_mul_left _ _ hDn_pos.ne'
  · rw [ite_eq_right_iff.mpr fun h => False.elim (hTE h)]
    split_ifs with hTcomp
    · have hnotSub : ¬ T ⊆ E := fun hsub => hTE ⟨hsub, hTcomp.2.2⟩
      rw [Finset.not_subset] at hnotSub
      rcases hnotSub with ⟨e, heT, henotE⟩
      have hprod0 : ∏ f ∈ T, clearedWeightFn n w f = 0 :=
        Finset.prod_eq_zero heT (hW_zero e (hTcomp.1 heT) henotE)
      simp [hprod0]
    · rfl

/-! ### Main distribution theorem -/

public section

open Classical in
/-- **Total-variation / `L¹` error bound for `sampleTree`.**
For `E ⊆ completeEdges (Fin n)` with at least one spanning tree, weights `w` with
`edgeVec n w e > 0` on `E` and `0` on `completeEdges (Fin n) \ E`, and any `L ≥ m * t` where
`m = (edgePairs n).length`, the output distribution `sampleTreeDist n t L w` satisfies
`∑ T, |sampleTreeDist n t L w T - lambdaUniform E (edgeVec n w) T| ≤ 2 * m / 2 ^ t`. -/
theorem sampleTree_dist_error {n t L : ℕ} {E : Finset (Sym2 (Fin n))} {w : List ℚ}
    (hE : E ⊆ completeEdges (Fin n))
    (hpos : ∀ e ∈ E, 0 < edgeVec n w e)
    (hzero : ∀ e ∈ completeEdges (Fin n), e ∉ E → edgeVec n w e = 0)
    (hconn : ∃ T, IsSpanningTree E T)
    (hL : (edgePairs n).length * t ≤ L) :
    ∑ T : Finset (Sym2 (Fin n)),
      |sampleTreeDist n t L w T - lambdaUniform E (edgeVec n w) T| ≤
      2 * ((edgePairs n).length : ℝ) / (2 : ℝ) ^ t := by
  let st0 : SampleState := ⟨List.range n, initWeightedEdges n w, [], []⟩
  have hstep_eq : ∀ T, sampleTreeDist n t L w T = stepDist n t L (edgePairs n) st0 T := by
    intro T
    unfold sampleTreeDist stepDist sampleTree
    simp only [treeEdges_reverse, st0]
  have htarget_eq : ∀ T, lambdaUniform E (edgeVec n w) T =
      targetDist (clearedWeightFn n w) ∅ (edgePairs n) T :=
    fun T => (targetDist_init_eq_lambdaUniform hE hzero T).symm
  simp_rw [hstep_eq, htarget_eq]
  have hW_nn : ∀ e ∈ completeEdges (Fin n), 0 ≤ clearedWeightFn n w e := fun e he => by
    have hD_pos : (0 : ℝ) < (commonDenom (padWeights (edgePairs n).length w) : ℝ) :=
      Nat.cast_pos.mpr (commonDenom_pos _)
    by_cases hmemE : e ∈ E
    · have : (0 : ℝ) < (clearedWeightFn n w e : ℝ) := by
        rw [clearedWeightFn_cast_real]; exact mul_pos hD_pos (hpos e hmemE)
      exact (Int.cast_pos.mp this).le
    · have : (clearedWeightFn n w e : ℝ) = 0 := by
        rw [clearedWeightFn_cast_real, hzero e he hmemE, mul_zero]
      exact (Int.cast_eq_zero.mp this).ge
  have hL_lt : ∀ p ∈ edgePairs n, p.1 < n ∧ p.2 < n ∧ p.1 ≠ p.2 := fun p hp => by
    rcases mem_edgePairs_iff.mp hp with ⟨h1, h2⟩
    exact ⟨lt_trans h1 h2, h2, Nat.ne_of_lt h1⟩
  have hrep0 := isForestRep_empty n
  have hrem0 := initWeightedEdges_eq_mappedEdges n w
  have hZ0_pos : 0 < (Cslib.Complexity.WeightedGraph.mk st0.verts st0.remEdges).weightedSpanningTreeCount := by
    dsimp only [st0]
    rw [hrem0, forest_contraction_partition (clearedWeightFn n w) hrep0 hL_lt
      (pairEdgeList_edgePairs_nodup n) (Finset.disjoint_empty_left _)]
    obtain ⟨T, hTE, hTtree⟩ := hconn
    have hT_mem : T ∈ (treeEdges n (edgePairs n)).powerset.filter
        (fun F => IsSpanningTree (completeEdges (Fin n)) (∅ ∪ F)) := by
      simp only [Finset.mem_filter, Finset.mem_powerset, Finset.empty_union, treeEdges_edgePairs]
      exact ⟨hTE.trans hE, hTE.trans hE, hTtree⟩
    have hD_pos : (0 : ℝ) < (commonDenom (padWeights (edgePairs n).length w) : ℝ) :=
      Nat.cast_pos.mpr (commonDenom_pos _)
    have hT_pos : 0 < ∏ e ∈ T, clearedWeightFn n w e :=
      Finset.prod_pos fun e he => by
        have : (0 : ℝ) < (clearedWeightFn n w e : ℝ) := by
          rw [clearedWeightFn_cast_real]; exact mul_pos hD_pos (hpos e (hTE he))
        exact Int.cast_pos.mp this
    refine lt_of_lt_of_le hT_pos
      (Finset.single_le_sum (f := fun F => ∏ e ∈ F, clearedWeightFn n w e) (fun F hF => ?_) hT_mem)
    exact Finset.prod_nonneg fun e he => hW_nn e ((Finset.mem_filter.mp hF).2.1 (by simpa using he))
  exact foldl_sampleStep_l1_le hW_nn hL hrep0 hrem0 (treeEdges_nil n) hL_lt
    (pairEdgeList_edgePairs_nodup n) (Finset.disjoint_empty_left _) hZ0_pos

end

end MetricTSP
