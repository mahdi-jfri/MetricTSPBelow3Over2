module

public import MetricTSP.Final.Algorithm
public import MetricTSP.Polygons.Statements
import MetricTSP.Overview.TourBound
import MetricTSP.Polygons.BothSides
import MetricTSP.Polygons.MainTechnical
import MetricTSP.Cited.OJoinProof
import MetricTSP.Cited.Proofs.MaxEntropy
import MetricTSP.Tour.Matching
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Expected tour cost bound for Algorithm 1 (Theorem 1.1, Section 3)

This file proves the average-cost bound (`algorithm1With_average_cost_le`) for
`algorithm1With`:

* `empiricalTreeDist_isProbMeasure`, `empiricalTreeDist_isSpanningTreeDist`,
  `average_eq_expect_empiricalTreeDist`: the law of the sampled tree under uniform random strings
  of length `L`, and equality of the average over `Fin L → Bool` with `expect`.
* `metricCost_le_half_hamiltonianCycle` and `tree_cost_le_half_card_mul_opt`: for any metric cost
  `c` and Hamiltonian cycle `E*`, every edge costs at most `c(E*) / 2`, so every spanning tree on
  `N` vertices costs at most `(N - 1) * c(E*) / 2`.
* `lambda_step_bounds`: specialized `[SV19, Theorem 10]` stability and one-sided marginal bounds
  for a fixed `[AGMOS10, Theorem 5.2]` solver `fA` at accuracy `algQ n`.
* `algorithm1With_average_cost_le`: combines `algorithm1With_run_spec`, `maxEntropyExists`,
  `theorem_3_1`, `theorem_4_2`, `proposition_2_3`, `matchingLeOJoin`, `matchingLeHalfCycle`, and
  `expected_tour_cost_le_final` to show that for every metric instance `c` on `n` cities, the
  average tour cost over all `2 ^ (n ^ algK)` random strings is at most
  `(3 / 2 - 2 / 10 ^ 36) * optCost c`.
-/

public section

namespace MetricTSP

open Finset

/-! ## Empirical distribution under uniform random strings -/

private theorem card_fin_bool_fun (L : ℕ) :
    Fintype.card (Fin L → Bool) = 2 ^ L := by
  simp

theorem empiricalTreeDist_isProbMeasure
    (fSamp : ℕ → ℕ → List ℚ → List Bool → List (ℕ × ℕ))
    (N t L : ℕ) (w : List ℚ) :
    IsProbMeasure (empiricalTreeDist fSamp N t L w) := by
  refine ⟨fun T => ?_, ?_⟩
  · unfold empiricalTreeDist
    positivity
  · unfold empiricalTreeDist
    rw [← sum_div]
    have hsum :
        (∑ T : Finset (Sym2 (Fin N)),
          ((univ.filter fun r : Fin L → Bool =>
              matchingEdges N (fSamp N t w (List.ofFn r)) = T).card : ℝ)) =
        (2 : ℝ) ^ L := by
      have hnat :
          (∑ T : Finset (Sym2 (Fin N)),
            (univ.filter fun r : Fin L → Bool =>
              matchingEdges N (fSamp N t w (List.ofFn r)) = T).card) = 2 ^ L := by
        have hfib := Finset.card_eq_sum_card_fiberwise
          (s := (univ : Finset (Fin L → Bool)))
          (t := (univ : Finset (Finset (Sym2 (Fin N)))))
          (f := fun r : Fin L → Bool => matchingEdges N (fSamp N t w (List.ofFn r)))
          (fun _ _ => mem_univ _)
        rw [← hfib, card_univ, card_fin_bool_fun]
      exact_mod_cast hnat
    rw [hsum, div_self (by positivity)]

theorem empiricalTreeDist_isSpanningTreeDist
    {fSamp : ℕ → ℕ → List ℚ → List Bool → List (ℕ × ℕ)}
    {N t L : ℕ} {E : Finset (Sym2 (Fin N))} {w : List ℚ}
    (htree : ∀ r : Fin L → Bool, IsSpanningTree E (matchingEdges N (fSamp N t w (List.ofFn r)))) :
    IsSpanningTreeDist E (empiricalTreeDist fSamp N t L w) := by
  refine ⟨empiricalTreeDist_isProbMeasure fSamp N t L w, fun T hT => ?_⟩
  unfold empiricalTreeDist at hT
  have hcard_ne : (univ.filter fun r : Fin L → Bool =>
      matchingEdges N (fSamp N t w (List.ofFn r)) = T).card ≠ 0 := by
    intro h0
    apply hT
    simp [h0]
  obtain ⟨r, hr⟩ := card_pos.mp (Nat.pos_of_ne_zero hcard_ne)
  have heq : matchingEdges N (fSamp N t w (List.ofFn r)) = T := (mem_filter.mp hr).2
  exact heq ▸ htree r

/-- The average of `F (matchingEdges N (fSamp N t w (List.ofFn r)))` over all `r : Fin L → Bool`
equals `expect (empiricalTreeDist fSamp N t L w) F`. -/
theorem average_eq_expect_empiricalTreeDist
    (fSamp : ℕ → ℕ → List ℚ → List Bool → List (ℕ × ℕ))
    (N t L : ℕ) (w : List ℚ) (F : Finset (Sym2 (Fin N)) → ℝ) :
    (∑ r : Fin L → Bool, F (matchingEdges N (fSamp N t w (List.ofFn r)))) / (2 : ℝ) ^ L =
      expect (empiricalTreeDist fSamp N t L w) F := by
  set g : (Fin L → Bool) → Finset (Sym2 (Fin N)) :=
    fun r => matchingEdges N (fSamp N t w (List.ofFn r))
  have hfib :
      ∑ r : Fin L → Bool, F (g r) =
        ∑ T : Finset (Sym2 (Fin N)),
          ∑ r ∈ univ.filter (fun r => g r = T), F (g r) := by
    symm
    exact Finset.sum_fiberwise_of_maps_to (fun _ _ => mem_univ _) _
  rw [hfib]
  unfold expect empiricalTreeDist
  rw [sum_div]
  refine sum_congr rfl fun T _ => ?_
  have hcongr : ∑ r ∈ univ.filter (fun r => g r = T), F (g r) =
      ((univ.filter (fun r => g r = T)).card : ℝ) * F T := by
    rw [sum_congr rfl (fun r hr => by rw [(mem_filter.mp hr).2]), sum_const, nsmul_eq_mul]
  rw [hcongr, mul_div_right_comm]

/-! ## Upper bound on spanning tree cost in a metric -/

/-- For metric edge costs `c` and any Hamiltonian cycle `E*`, every non-loop edge `e` satisfies
`c e ≤ c(E*) / 2` (applying `matchingLeHalfCycle` to the 2-vertex set of its endpoints). -/
theorem metricCost_le_half_hamiltonianCycle
    {V : Type} [Fintype V] [DecidableEq V]
    {c : Sym2 V → ℝ} {Estar : Finset (Sym2 V)}
    (hc : IsMetricCost c) (hEstar : IsHamiltonianCycle Estar)
    {e : Sym2 V} (he : e ∈ completeEdges V) :
    c e ≤ (∑ f ∈ Estar, c f) / 2 := by
  induction e using Sym2.ind with
  | _ u v =>
    have huv : u ≠ v := Sym2.mk_isDiag_iff.not.mp (mem_completeEdges.mp he)
    let O : Finset V := {u, v}
    have hO_card : O.card = 2 := card_pair huv
    have hO_even : Even O.card := by rw [hO_card]; exact ⟨1, rfl⟩
    have hpm : IsPerfectMatchingOn O {s(u, v)} := by
      refine ⟨?_, ?_⟩
      · intro f hf
        rw [mem_singleton.mp hf]
        refine ⟨Sym2.mk_isDiag_iff.not.mpr huv, fun w hw => ?_⟩
        rcases Sym2.mem_iff.mp hw with rfl | rfl <;> simp [O]
      · intro w hw
        unfold degreeIn
        have hmem : w ∈ s(u, v) := by
          simp only [O, mem_insert, mem_singleton] at hw
          rcases hw with rfl | rfl
          · exact Sym2.mem_mk_left w v
          · exact Sym2.mem_mk_right u w
        simp only [filter_singleton, hmem, ↓reduceIte, card_singleton]
    have hpm_unique : ∀ M, IsPerfectMatchingOn O M → M = {s(u, v)} := by
      intro M hM
      ext f
      simp only [mem_singleton]
      constructor
      · intro hfM
        have hnd := (hM.1 f hfM).1
        have hmem := (hM.1 f hfM).2
        induction f using Sym2.ind with
        | _ a b =>
          have hab : a ≠ b := Sym2.mk_isDiag_iff.not.mp hnd
          have ha : a = u ∨ a = v := by simpa [O] using hmem a (Sym2.mem_mk_left a b)
          have hb : b = u ∨ b = v := by simpa [O] using hmem b (Sym2.mem_mk_right a b)
          rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
          · exact absurd rfl hab
          · rfl
          · exact Sym2.eq_swap
          · exact absurd rfl hab
      · rintro rfl
        have hdeg : degreeIn M u = 1 := hM.2 u (by simp [O])
        unfold degreeIn at hdeg
        obtain ⟨f, hf⟩ := card_pos.mp (by omega : 0 < (M.filter fun f => u ∈ f).card)
        rcases mem_filter.mp hf with ⟨hfM, huf⟩
        have hnd := (hM.1 f hfM).1
        have hmem := (hM.1 f hfM).2
        induction f using Sym2.ind with
        | _ a b =>
          have hab : a ≠ b := Sym2.mk_isDiag_iff.not.mp hnd
          have ha : a = u ∨ a = v := by simpa [O] using hmem a (Sym2.mem_mk_left a b)
          have hb : b = u ∨ b = v := by simpa [O] using hmem b (Sym2.mem_mk_right a b)
          rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
          · exact absurd rfl hab
          · exact hfM
          · rwa [Sym2.eq_swap] at hfM
          · exact absurd rfl hab
    have hle : c s(u, v) ≤ minMatchingCost c O := by
      unfold minMatchingCost
      have hne : (perfectMatchings O).Nonempty := by
        refine ⟨{s(u, v)}, ?_⟩
        classical
        simp only [perfectMatchings, mem_filter, mem_powerset]
        exact ⟨singleton_subset_iff.mpr he, hpm⟩
      simp only [hne, ↓reduceDIte]
      refine le_inf' hne _ fun M hM => ?_
      classical
      have hMpm : IsPerfectMatchingOn O M := (mem_filter.mp hM).2
      rw [hpm_unique M hMpm, sum_singleton]
    exact hle.trans (matchingLeHalfCycle V c O Estar hc hO_even hEstar)

/-- Every spanning tree `T` on a loopless graph `(V, E)` has cost at most
`((|V| - 1 : ℕ) : ℝ) * (c(E*) / 2)`. -/
theorem tree_cost_le_half_card_mul_opt
    {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
    {E T Estar : Finset (Sym2 V)} {c : Sym2 V → ℝ}
    (hc : IsMetricCost c) (hEstar : IsHamiltonianCycle Estar)
    (hE : E ⊆ completeEdges V) (hT : IsSpanningTree E T) :
    ∑ e ∈ T, c e ≤ ((Fintype.card V - 1 : ℕ) : ℝ) * ((∑ f ∈ Estar, c f) / 2) := by
  have hE_noloop : ∀ e ∈ E, ¬ e.IsDiag := fun e he => mem_completeEdges.mp (hE he)
  have hcard : T.card = Fintype.card V - 1 := isSpanningTree_card hE_noloop hT
  calc ∑ e ∈ T, c e
      ≤ ∑ _e ∈ T, (∑ f ∈ Estar, c f) / 2 :=
        sum_le_sum fun e he => metricCost_le_half_hamiltonianCycle hc hEstar (hE (hT.1 he))
    _ = (T.card : ℝ) * ((∑ f ∈ Estar, c f) / 2) := by rw [sum_const, nsmul_eq_mul]
    _ = ((Fintype.card V - 1 : ℕ) : ℝ) * ((∑ f ∈ Estar, c f) / 2) := by rw [hcard]

/-! ## Stability and marginal bounds for the fixed `λ` solver `fA` -/

private theorem card_completeEdges_mul_two_fin (N : ℕ) :
    2 * (completeEdges (Fin N)).card = N * (N - 1) := by
  have hbij : (completeEdges (Fin N)).card = (edgePairs N).length := by
    symm
    rw [← Fintype.card_fin (edgePairs N).length, ← card_univ]
    refine Finset.card_bij (fun (j : Fin (edgePairs N).length) _ => edgeOfIdx N j) ?_ ?_ ?_
    · intro j _; exact edgeOfIdx_mem_completeEdges N j
    · intro j₁ _ j₂ _ h; exact edgeOfIdx_injective N h
    · intro e he
      obtain ⟨j, rfl⟩ := exists_edgeOfIdx_eq he
      exact ⟨j, mem_univ j, rfl⟩
  rw [hbij, length_edgePairs]
  have heven : 2 ∣ N * (N - 1) := by
    rcases Nat.even_or_odd N with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · exact ⟨k * (k + k - 1), by ring⟩
    · refine ⟨(2 * k + 1) * k, ?_⟩
      have hsub : 2 * k + 1 - 1 = 2 * k := by omega
      rw [hsub]; ring
  exact Nat.mul_div_cancel' heven

/-- Accuracy guarantees of the `λ` vector produced inside `algorithm1With` for a fixed `fA`
satisfying `AGMOSCorrectSpec fA`, given `SV19_Theorem_10_Statement`. -/
theorem lambda_step_bounds
    {fA : (ℕ × List ℚ) × ℕ → List ℚ} (hfA : AGMOSCorrectSpec fA)
    (hSV19 : SV19_Theorem_10_Statement)
    {n : ℕ} (hn : 3 ≤ n) {c : Fin n → Fin n → ℕ} (hc : IsMetric c)
    {μ : Finset (Sym2 (Fin (n + 1))) → ℝ}
    (hμ : IsMaxEntropyDist
      (supportEdges (edgeVec (n + 1) (splitVecList n (heldKarpSolve (instanceList c)))) \ {splitEdge n})
      (edgeVec (n + 1) (splitVecList n (heldKarpSolve (instanceList c)))) μ) :
    let x' := splitVecList n (heldKarpSolve (instanceList c))
    let x0 := edgeVec (n + 1) x'
    let E := supportEdges x0 \ {splitEdge n}
    let lamList := (computeLambda fA n x' (algQ n)).take (edgePairs (n + 1)).length
    let lam := edgeVec (n + 1) lamList
    IsLambdaUniform E (lambdaUniform E lam) ∧
    (∀ e ∈ E, marginal (lambdaUniform E lam) e ≤ (1 + 1 / (2 * (algQ n : ℝ))) * x0 e) ∧
    ∑ T, |lambdaUniform E lam T - μ T| ≤ 1 / (algQ n : ℝ) := by
  intro x' x0 E lamList lam
  obtain ⟨-, -, hx0_feas, -, hE_sub, hpoly_x0, htrees_ne, -, hlam_pos, -, hmarg_k⟩ :=
    algorithm1With_lambda_setup hfA hn hc
  have hE_noloop : ∀ e ∈ E, ¬ e.IsDiag := fun e he => mem_completeEdges.mp (hE_sub he)
  have hlu : IsLambdaUniform E (lambdaUniform E lam) :=
    isLambdaUniform_of_pos_of_inSpanningTreePolytope hE_noloop hpoly_x0 hlam_pos
  have hν_dist : IsSpanningTreeDist E (lambdaUniform E lam) :=
    isLambdaUniform_isSpanningTreeDist hlu
  set k : ℕ := agmosPrecision (n + 1) (algQ n)
  have hQ1 : 1 ≤ algQ n := by
    unfold algQ
    have h10 : 1 ≤ 10 ^ 36 := Nat.one_le_pow _ _ (by omega)
    exact Nat.mul_pos h10 (by omega)
  have hk1 : 1 ≤ k := le_max_left _ _
  have hk_ge : 107584 * (n + 1) ^ 12 * (algQ n) ^ 4 ≤ k := le_max_right _ _
  have hk_ge_2Q : 2 * algQ n ≤ k := by
    have h1 : 1 ≤ (n + 1) ^ 12 := Nat.one_le_pow _ _ (by omega)
    have h2 : algQ n ≤ (algQ n) ^ 4 := by
      have : (algQ n) ^ 1 ≤ (algQ n) ^ 4 := Nat.pow_le_pow_right hQ1 (by omega)
      simpa using this
    have h3 : 107584 * 1 * algQ n ≤ 107584 * (n + 1) ^ 12 * (algQ n) ^ 4 :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ h1) h2
    omega
  have hmarg_2Q : ∀ e ∈ E,
      marginal (lambdaUniform E lam) e ≤ (1 + 1 / (2 * (algQ n : ℝ))) * x0 e := by
    intro e he
    have hQpos : (0 : ℝ) < 2 * (algQ n : ℝ) := by
      have : (1 : ℝ) ≤ (algQ n : ℝ) := by exact_mod_cast hQ1
      linarith
    have hinv : (1 : ℝ) / (k : ℝ) ≤ 1 / (2 * (algQ n : ℝ)) :=
      one_div_le_one_div_of_le hQpos (by exact_mod_cast hk_ge_2Q)
    exact (hmarg_k e he).trans (mul_le_mul_of_nonneg_right (by linarith) (hx0_feas.2.2.1 e))
  have hl1 : ∑ e ∈ E, |marginal (lambdaUniform E lam) e - x0 e| ≤
      2 * ((Fintype.card (Fin (n + 1)) : ℝ) - 1) * (1 / (k : ℝ)) :=
    sum_abs_marginal_sub_le_of_one_sided hE_noloop hν_dist hpoly_x0 (by positivity) hmarg_k
  have hcardN : Fintype.card (Fin (n + 1)) = n + 1 := Fintype.card_fin (n + 1)
  have hN3 : 3 ≤ Fintype.card (Fin (n + 1)) := by omega
  set ε : ℝ := 2 * (((n + 1 : ℕ) : ℝ) - 1) / (k : ℝ)
  have hε_pos : 0 < ε := by
    have : (1 : ℝ) < ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 < n + 1 by omega)
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hk1)
    dsimp only [ε]; positivity
  have hl1' : ∑ e ∈ E, |marginal (lambdaUniform E lam) e - x0 e| ≤ ε := by
    simpa only [hcardN, ε, mul_one_div] using hl1
  have hsv := hSV19 (Fin (n + 1)) E x0 lam μ ε hN3 hE_noloop hμ hlam_pos hε_pos hl1'
  have hm_pos : 1 ≤ E.card := by
    obtain ⟨T₀, hT₀⟩ := htrees_ne
    have hT₀_tree : IsSpanningTree E T₀ :=
      (by simpa [spanningTrees] using hT₀ : T₀ ⊆ E ∧ IsSpanningTree E T₀).2
    have hT₀_card : T₀.card = n := by
      have := isSpanningTree_card hE_noloop hT₀_tree
      omega
    have hle : T₀.card ≤ E.card := card_le_card hT₀_tree.1
    omega
  have hm_le : 2 * E.card ≤ (n + 1) * (n + 1 - 1) := by
    have hce := card_completeEdges_mul_two_fin (n + 1)
    have hsub' : E.card ≤ (completeEdges (Fin (n + 1))).card := card_le_card hE_sub
    omega
  have hbound := sv19_bound_le_inv (N := n + 1) (m := E.card) (Q := algQ n) (by omega) hQ1 hm_pos hm_le
  simp only [hcardN] at hsv
  exact ⟨hlu, hmarg_2Q, hsv.trans hbound⟩

/-! ## Sum over `E` equals `lpCost` -/

private theorem sum_E_eq_lpCost_split
    {n : ℕ} (hn : 0 < n) (c : Fin n → Fin n → ℕ) (x0 : Sym2 (Fin (n + 1)) → ℝ) :
    ∑ e ∈ supportEdges x0 \ {splitEdge n}, symCost (splitDist hn c) e * x0 e =
      lpCost (symCost (splitDist hn c)) x0 := by
  unfold lpCost
  rw [sum_congr rfl fun e _ => mul_comm (symCost (splitDist hn c) e) (x0 e)]
  refine sum_subset (f := fun e => x0 e * symCost (splitDist hn c) e)
    (Subset.trans sdiff_subset (supportEdges_subset_completeEdges x0)) ?_
  intro e he_comp he_not
  by_cases hse : e = splitEdge n
  · rw [hse, symCost_splitDist, splitSymCost_splitEdge, mul_zero]
  · have hx0 : x0 e = 0 := by
      by_contra hne
      apply he_not
      exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨he_comp, hne⟩, by simp [hse]⟩
    rw [hx0, zero_mul]

/-! ## Average cost bound -/

/-- **Average cost bound**: with `h46 : Theorem_4_6_Statement`,
`hSV19 : SV19_Theorem_10_Statement`, and correct tools `fA`, `fSamp`, `fEuler`, for every metric
TSP instance `c` on `n` cities, the average tour cost of `algorithm1With` over all
`2 ^ (n ^ algK)` random strings is at most `(3 / 2 - 2 / 10 ^ 36) * optCost c`. See
`corrections/paper.md`, "Theorem 1.1, the final constant". -/
theorem algorithm1With_average_cost_le
    (h46 : Theorem_4_6_Statement)
    (hSV19 : SV19_Theorem_10_Statement)
    {fA : (ℕ × List ℚ) × ℕ → List ℚ} (hfA : AGMOSCorrectSpec fA)
    {fSamp : ℕ → ℕ → List ℚ → List Bool → List (ℕ × ℕ)}
    (hfSampTree : SamplerTreeSpec fSamp) (hfSampTV : SamplerTVSpec fSamp)
    {fEuler : ℕ → List (ℕ × ℕ) → List ℕ} (hfEuler : EulerCorrectSpec fEuler)
    {n : ℕ} (c : Fin n → Fin n → ℕ) (hc : IsMetric c) :
    (∑ r : Fin (n ^ algK) → Bool,
        (tourCost c (algorithm1With fA fSamp fEuler (instanceList c, List.ofFn r)) : ℝ)) /
        (2 : ℝ) ^ (n ^ algK) ≤
      (3 / 2 - 2 / (10 : ℝ) ^ 36) * (optCost c : ℝ) := by
  by_cases hn : n < 3
  · -- Small instances `n < 3`: every run outputs `List.range n`, which is optimal.
    have hconst : ∀ r : Fin (n ^ algK) → Bool,
        (tourCost c (algorithm1With fA fSamp fEuler (instanceList c, List.ofFn r)) : ℝ) =
          (optCost c : ℝ) := by
      intro r
      unfold algorithm1With
      dsimp only
      rw [hkNumCities_instanceList, ite_eq_left_iff.mpr (fun h => absurd hn h),
        tourCost_range_eq_optCost_of_lt_three hn hc.1]
    simp_rw [hconst, sum_const, card_univ, card_fin_bool_fun, nsmul_eq_mul, Nat.cast_pow,
      Nat.cast_ofNat]
    rw [mul_div_cancel_left₀ _ (by positivity)]
    have hopt_nn : (0 : ℝ) ≤ (optCost c : ℝ) := Nat.cast_nonneg _
    have hfac : (1 : ℝ) ≤ 3 / 2 - 2 / (10 : ℝ) ^ 36 := by norm_num
    nlinarith
  · -- Main case `3 ≤ n`.
    have hn3 : 3 ≤ n := by omega
    have hn0 : 0 < n := by omega
    set x := heldKarpSolve (instanceList c)
    set x' := splitVecList n x
    set x0 := edgeVec (n + 1) x'
    set E := supportEdges x0 \ {splitEdge n}
    set lamList := (computeLambda fA n x' (algQ n)).take (edgePairs (n + 1)).length
    set lam := edgeVec (n + 1) lamList
    set c' := splitDist hn0 c
    set sc' := symCost c'
    obtain ⟨hx_opt, hx0_eq, hx0_feas, he0, hE_sub, hpoly_x0, htrees_ne, hq_nn, hlam_pos, hlam_zero, -⟩ :=
      algorithm1With_lambda_setup hfA hn3 hc
    have hE_noloop : ∀ e ∈ E, ¬ e.IsDiag := fun e he => mem_completeEdges.mp (hE_sub he)
    -- Obtain the maximum-entropy spanning tree distribution `μ` on `(Fin (n + 1), E)`.
    obtain ⟨μ, hμ⟩ := maxEntropyExists (Fin (n + 1)) E x0 hE_noloop hpoly_x0
    -- Obtain `λ`-step accuracy bounds (`[SV19, Theorem 10]`).
    obtain ⟨hlu, hmarg_2Q, htv_lam⟩ := lambda_step_bounds hfA hSV19 hn3 hc hμ
    -- Obtain the empirical distribution `ν` of `fSamp`.
    set ν := empiricalTreeDist fSamp (n + 1) (algT n) (n ^ algK) lamList
    have hr_len : (edgePairs (n + 1)).length * algT n ≤ n ^ algK :=
      edgePairs_mul_algT_le_pow_algK hn3
    have hT_all : ∀ r : Fin (n ^ algK) → Bool,
        IsSpanningTree E (matchingEdges (n + 1) (fSamp (n + 1) (algT n) lamList (List.ofFn r))) := by
      intro r
      exact hfSampTree (n + 1) (algT n) E lamList (List.ofFn r) hE_sub htrees_ne hq_nn
        hlam_pos hlam_zero (by rw [List.length_ofFn]; exact hr_len)
    have hν : IsSpanningTreeDist E ν := empiricalTreeDist_isSpanningTreeDist hT_all
    have htv_samp :
        ∑ T, |ν T - lambdaUniform E lam T| ≤
          2 * ((edgePairs (n + 1)).length : ℝ) / (2 : ℝ) ^ algT n :=
      hfSampTV (n + 1) (algT n) (n ^ algK) E lamList hE_sub htrees_ne hq_nn
        hlam_pos hlam_zero hr_len
    -- Optimal split Hamiltonian cycle `Estar` containing `splitEdge n` with cost `optCost c`.
    obtain ⟨tOpt, htOpt, htOpt_cost⟩ := exists_optimal_tour c
    obtain ⟨Estar, hEstar, he0_star, hEstar_cost⟩ :=
      exists_split_hamiltonianCycle (by omega) hc.1 htOpt
    rw [htOpt_cost] at hEstar_cost
    have hc'_metric : IsMetricCost sc' := isMetricCost_symCost (isMetric_splitDist hn0 hc)
    have hc'_e0 : sc' (splitEdge n) = 0 := by
      change symCost (splitDist hn0 c) (splitEdge n) = 0
      rw [symCost_splitDist, splitSymCost_splitEdge]
    have hlp_le : lpCost sc' x0 ≤ ∑ e ∈ Estar, sc' e := by
      rw [hEstar_cost]
      change lpCost (symCost (splitDist hn0 c)) x0 ≤ (optCost c : ℝ)
      rw [symCost_splitDist, show x0 = splitVec hn0 (edgeVec n x) from hx0_eq, lpCost_splitVec]
      exact lpCost_le_optCost hn3 hc.1 hx_opt
    -- Combined total-variation bound `∑ T, |ν T - μ T| ≤ q ≤ 1 / 10 ^ 36`.
    set q : ℝ := 1 / (algQ n : ℝ) + 2 * ((edgePairs (n + 1)).length : ℝ) / (2 : ℝ) ^ algT n
    have htv_lam' : ∑ T, |lambdaUniform E lam T - μ T| ≤ 1 / (algQ n : ℝ) := htv_lam
    have htv_total : ∑ T, |ν T - μ T| ≤ q := by
      calc ∑ T, |ν T - μ T|
          ≤ ∑ T, (|ν T - lambdaUniform E lam T| + |lambdaUniform E lam T - μ T|) :=
            sum_le_sum fun T _ => by
              have h := abs_add_le (ν T - lambdaUniform E lam T) (lambdaUniform E lam T - μ T)
              simpa [sub_add_sub_cancel] using h
        _ = (∑ T, |ν T - lambdaUniform E lam T|) + ∑ T, |lambdaUniform E lam T - μ T| :=
            sum_add_distrib
        _ ≤ q := by dsimp only [q]; linarith
    -- Expected tree cost under `ν`: `E_ν[c'(T)] ≤ lpCost sc' x0 + δ * OPT`.
    set δ : ℝ := 1 / (2 * (algQ n : ℝ)) +
        ((n : ℝ) / 2) * (2 * ((edgePairs (n + 1)).length : ℝ) / (2 : ℝ) ^ algT n)
    have hμlam_dist : IsSpanningTreeDist E (lambdaUniform E lam) :=
      isLambdaUniform_isSpanningTreeDist hlu
    have hmarg_2Q' : ∀ e ∈ E, marginal (lambdaUniform E lam) e ≤ (1 + 1 / (2 * (algQ n : ℝ))) * x0 e :=
      hmarg_2Q
    have hexp_lam : expect (lambdaUniform E lam) (fun T => ∑ e ∈ T, sc' e) ≤
        (1 + 1 / (2 * (algQ n : ℝ))) * lpCost sc' x0 := by
      have hsupp : IsSupportedOn (lambdaUniform E lam) E := fun T hT => (hμlam_dist.2 T hT).1
      have h1 := expect_tree_cost_le_of_marginals hsupp (fun e _ => hc'_metric.1 e) hmarg_2Q'
      rwa [sum_E_eq_lpCost_split hn0 c x0] at h1
    have htree_bound : ∀ T, lambdaUniform E lam T ≠ 0 ∨ ν T ≠ 0 →
        ∑ e ∈ T, sc' e ≤ (n : ℝ) * ((∑ f ∈ Estar, sc' f) / 2) := by
      intro T hT
      have hTtree : IsSpanningTree E T := by
        rcases hT with h1 | h2
        · exact hμlam_dist.2 T h1
        · exact hν.2 T h2
      have hb := tree_cost_le_half_card_mul_opt hc'_metric hEstar hE_sub hTtree
      simpa [Fintype.card_fin] using hb
    have hexp_ν_le : expect ν (fun T => ∑ e ∈ T, sc' e) ≤
        expect (lambdaUniform E lam) (fun T => ∑ e ∈ T, sc' e) +
          ((n : ℝ) * ((∑ f ∈ Estar, sc' f) / 2)) * ∑ T, |ν T - lambdaUniform E lam T| :=
      expect_le_expect_add_of_nonneg (lambdaUniform E lam) ν (fun T => ∑ e ∈ T, sc' e)
        (fun T _ => sum_nonneg fun e _ => hc'_metric.1 e) htree_bound
    have hOPT_nn : 0 ≤ ∑ e ∈ Estar, sc' e := sum_nonneg fun e _ => hc'_metric.1 e
    have hQpos : (0 : ℝ) < 2 * (algQ n : ℝ) := by
      unfold algQ
      have : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn0
      positivity
    have hlp_mul : (1 / (2 * (algQ n : ℝ))) * lpCost sc' x0 ≤
        (1 / (2 * (algQ n : ℝ))) * ∑ e ∈ Estar, sc' e :=
      mul_le_mul_of_nonneg_left hlp_le (by positivity)
    have htv_tree_mul :
        ((n : ℝ) * ((∑ f ∈ Estar, sc' f) / 2)) * ∑ T, |ν T - lambdaUniform E lam T| ≤
        ((n : ℝ) / 2) * (2 * ((edgePairs (n + 1)).length : ℝ) / (2 : ℝ) ^ algT n) *
          ∑ f ∈ Estar, sc' f := by
      have h1 := mul_le_mul_of_nonneg_left htv_samp (by positivity : 0 ≤ (n : ℝ) * ((∑ f ∈ Estar, sc' f) / 2))
      linarith
    have htree_final : expect ν (fun T => ∑ e ∈ T, sc' e) ≤
        lpCost sc' x0 + δ * ∑ e ∈ Estar, sc' e := by
      dsimp only [δ]
      linarith
    -- Apply `expected_tour_cost_le_final`.
    have htour_exp := expected_tour_cost_le_final
      (theorem_3_1 h46 theorem_4_2) proposition_2_3 matchingLeOJoin matchingLeHalfCycle
      hx0_feas (splitU0_ne_splitV0 hn0) he0 hEstar he0_star hμ hν
      hc'_metric hc'_e0 hlp_le htv_total htree_final
      (alg_tv_budget_le hn3) (alg_delta_budget_le hn3)
    rw [hEstar_cost] at htour_exp
    -- Bound the average over random strings by `expect ν`.
    have hpointwise : ∀ r : Fin (n ^ algK) → Bool,
        (tourCost c (algorithm1With fA fSamp fEuler (instanceList c, List.ofFn r)) : ℝ) ≤
          (∑ e ∈ matchingEdges (n + 1) (fSamp (n + 1) (algT n) lamList (List.ofFn r)), sc' e) +
            minMatchingCost sc'
              (oddVertices (matchingEdges (n + 1) (fSamp (n + 1) (algT n) lamList (List.ofFn r)))) :=
      fun r => (algorithm1With_run_spec hfA hfSampTree hfEuler hn3 hc r).2
    have havg_le :
        (∑ r : Fin (n ^ algK) → Bool,
            (tourCost c (algorithm1With fA fSamp fEuler (instanceList c, List.ofFn r)) : ℝ)) /
            (2 : ℝ) ^ (n ^ algK) ≤
          expect ν (fun T => (∑ e ∈ T, sc' e) + minMatchingCost sc' (oddVertices T)) := by
      rw [← average_eq_expect_empiricalTreeDist]
      exact div_le_div_of_nonneg_right (sum_le_sum fun r _ => hpointwise r) (by positivity)
    exact havg_le.trans htour_exp

end MetricTSP
