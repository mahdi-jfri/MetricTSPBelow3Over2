module

public import MetricTSP.Tour.Statements
import MetricTSP.Tour.Cycle
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Trails
import Mathlib.Data.Finset.Sort
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Linarith

/-!
# Minimum-cost matchings in a metric

This file proves the two matching bounds stated in `MetricTSP/Tour/Statements.lean`:
* `matchingLeOJoin : MatchingLeOJoin_Statement`: for metric costs `c`, the minimum-cost perfect
  matching on `O` costs at most `∑ e ∈ J, c e` for any `O`-join `J` of the complete graph.
* `matchingLeHalfCycle : MatchingLeHalfCycle_Statement`: for metric costs `c` and a set `O` of
  even cardinality, the minimum-cost perfect matching on `O` costs at most half the cost of any
  Hamiltonian cycle.

Also proves basic properties of `minMatchingCost`:
* `exists_perfectMatching_of_even`: every even-sized vertex set `O` admits a perfect matching.
* `minMatchingCost_le`: `minMatchingCost c O ≤ ∑ e ∈ M, c e` for every perfect matching `M` on `O`.
* `exists_minMatching`: for even `|O|`, some perfect matching on `O` achieves `minMatchingCost c O`.
-/

@[expose] public section

namespace MetricTSP

open Finset

/-! ## Basic properties of perfect matchings and `minMatchingCost` -/

section PerfectMatchings

variable {V : Type*} [DecidableEq V]

theorem mem_perfectMatchings [Fintype V] {O : Finset V} {M : Finset (Sym2 V)} :
    M ∈ perfectMatchings O ↔ IsPerfectMatchingOn O M := by
  simp only [perfectMatchings, mem_filter, mem_powerset]
  constructor
  · exact And.right
  · intro hM
    exact ⟨fun e he => mem_completeEdges.mpr (hM.1 e he).1, hM⟩

/-- Adding a new disjoint edge `s(u, v)` to a perfect matching on `O'` gives a perfect matching
on `insert u (insert v O')`. -/
theorem IsPerfectMatchingOn.insert_pair {O' : Finset V} {M' : Finset (Sym2 V)}
    {u v : V} (huv : u ≠ v) (hu : u ∉ O') (hv : v ∉ O')
    (hM' : IsPerfectMatchingOn O' M') :
    IsPerfectMatchingOn (insert u (insert v O')) (insert s(u, v) M') ∧ s(u, v) ∉ M' := by
  have hnotmem : s(u, v) ∉ M' := fun h => hu ((hM'.1 _ h).2 u (Sym2.mem_mk_left u v))
  refine ⟨⟨?_, ?_⟩, hnotmem⟩
  · intro e he
    rcases mem_insert.mp he with rfl | he'
    · refine ⟨by rw [Sym2.mk_isDiag_iff]; exact huv, fun w hw => ?_⟩
      rcases Sym2.mem_iff.mp hw with rfl | rfl
      · exact mem_insert_self _ _
      · exact mem_insert_of_mem (mem_insert_self _ _)
    · refine ⟨(hM'.1 e he').1, fun w hw => ?_⟩
      exact mem_insert_of_mem (mem_insert_of_mem ((hM'.1 e he').2 w hw))
  · intro w hw
    have hdeg_eq : degreeIn (insert s(u, v) M') w =
        (if w ∈ s(u, v) then 1 else 0) + degreeIn M' w := by
      unfold degreeIn
      rw [filter_insert]
      split_ifs with h
      · rw [card_insert_of_notMem (fun hm => hnotmem (mem_filter.mp hm).1)]; omega
      · omega
    rw [hdeg_eq]
    rcases mem_insert.mp hw with rfl | hw'
    · have h0 : degreeIn M' w = 0 := by
        unfold degreeIn
        rw [card_eq_zero, filter_eq_empty_iff]
        intro e he hmem
        exact hu ((hM'.1 e he).2 w hmem)
      simp [h0]
    · rcases mem_insert.mp hw' with rfl | hw''
      · have h0 : degreeIn M' w = 0 := by
          unfold degreeIn
          rw [card_eq_zero, filter_eq_empty_iff]
          intro e he hmem
          exact hv ((hM'.1 e he).2 w hmem)
        simp [h0]
      · have hnot : w ∉ s(u, v) := by
          rw [Sym2.mem_iff]; push Not
          exact ⟨fun h => hu (h ▸ hw''), fun h => hv (h ▸ hw'')⟩
        simp [hnot, hM'.2 w hw'']

/-- Every set `O` of even cardinality has a perfect matching. -/
theorem exists_perfectMatching_of_even {O : Finset V} (heven : Even O.card) :
    ∃ M : Finset (Sym2 V), IsPerfectMatchingOn O M := by
  induction hn : O.card using Nat.strong_induction_on generalizing O with
  | ind n ih =>
    rcases eq_or_ne n 0 with rfl | hn0
    · have hO : O = ∅ := card_eq_zero.mp hn
      subst hO
      exact ⟨∅, ⟨fun _ h => absurd h (notMem_empty _), fun _ h => absurd h (notMem_empty _)⟩⟩
    · have hpos : 0 < O.card := by omega
      obtain ⟨u, hu⟩ := card_pos.mp hpos
      have hcard_eu : (O.erase u).card = n - 1 := by rw [card_erase_of_mem hu, hn]
      have hge2 : 2 ≤ n := by
        rcases heven with ⟨k, hk⟩
        omega
      have hpos2 : 0 < (O.erase u).card := by omega
      obtain ⟨v, hv⟩ := card_pos.mp hpos2
      have huv : u ≠ v := (ne_of_mem_erase hv).symm
      have hvO : v ∈ O := mem_of_mem_erase hv
      set O' := (O.erase u).erase v
      have hcard' : O'.card = n - 2 := by rw [card_erase_of_mem hv, hcard_eu]; omega
      have heven' : Even O'.card := by
        rcases heven with ⟨k, hk⟩
        exact ⟨k - 1, by omega⟩
      obtain ⟨M', hM'⟩ := ih (n - 2) (by omega) heven' hcard'
      have hOeq : O = insert u (insert v O') := by
        rw [insert_erase hv, insert_erase hu]
      rw [hOeq]
      exact ⟨insert s(u, v) M',
        (hM'.insert_pair huv (fun h => notMem_erase u O (mem_of_mem_erase h))
          (notMem_erase v _)).1⟩

/-- Every perfect matching `M` on `O` has cost at least `minMatchingCost c O`. -/
theorem minMatchingCost_le [Fintype V] (c : Sym2 V → ℝ) {O : Finset V} {M : Finset (Sym2 V)}
    (hM : IsPerfectMatchingOn O M) :
    minMatchingCost c O ≤ ∑ e ∈ M, c e := by
  have hmem : M ∈ perfectMatchings O := mem_perfectMatchings.mpr hM
  have hne : (perfectMatchings O).Nonempty := ⟨M, hmem⟩
  rw [minMatchingCost, dite_eq_left_of_eq_true (eq_true hne)]
  exact inf'_le _ hmem

/-- For any set `O` of even cardinality, there is a perfect matching on `O` achieving
`minMatchingCost c O`. -/
theorem exists_minMatching [Fintype V] (c : Sym2 V → ℝ) {O : Finset V} (heven : Even O.card) :
    ∃ M : Finset (Sym2 V), IsPerfectMatchingOn O M ∧ ∑ e ∈ M, c e = minMatchingCost c O := by
  obtain ⟨M₀, hM₀⟩ := exists_perfectMatching_of_even heven
  have hne : (perfectMatchings O).Nonempty := ⟨M₀, mem_perfectMatchings.mpr hM₀⟩
  obtain ⟨M, hM, hmin⟩ := exists_mem_eq_inf' hne (fun M => ∑ e ∈ M, c e)
  refine ⟨M, mem_perfectMatchings.mp hM, ?_⟩
  rw [minMatchingCost, dite_eq_left_of_eq_true (eq_true hne), hmin]

end PerfectMatchings

/-! ## Proof of `matchingLeOJoin` -/

section OJoin

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Handshaking lemma for a loopless edge set `F`: `∑ v, degreeIn F v = 2 * F.card`. -/
private theorem sum_degreeIn_eq_two_mul_card {F : Finset (Sym2 V)}
    (hF : ∀ e ∈ F, ¬ e.IsDiag) :
    ∑ v : V, degreeIn F v = 2 * F.card := by
  have h1 : ∑ v : V, degreeIn F v = ∑ v : V, ∑ e ∈ F, if v ∈ e then (1 : ℕ) else 0 := by
    refine sum_congr rfl fun v _ => ?_
    rw [degreeIn, card_eq_sum_ones, sum_filter]
  rw [h1, sum_comm]
  have htwo : ∀ e ∈ F, (∑ v : V, if v ∈ e then (1 : ℕ) else 0) = 2 := by
    intro e he
    induction e using Sym2.ind with
    | _ a b =>
      have hab : a ≠ b := fun h => hF _ he (by rw [h]; exact Sym2.mk_isDiag_iff.mpr rfl)
      have : (∑ v : V, if v ∈ s(a, b) then (1 : ℕ) else 0) =
          (univ.filter (fun v : V => v ∈ s(a, b))).card := by
        rw [card_eq_sum_ones, sum_filter]
      rw [this]
      have hpair : univ.filter (fun v : V => v ∈ s(a, b)) = {a, b} := by
        ext v; simp [Sym2.mem_iff]
      rw [hpair, card_pair hab]
  rw [sum_congr rfl htwo, sum_const, smul_eq_mul, mul_comm]

/-- Degree in `J \ P` plus degree in `P` equals degree in `J` when `P ⊆ J`. -/
private theorem degreeIn_sdiff_add {V : Type*} [DecidableEq V] {J P : Finset (Sym2 V)}
    (hPJ : P ⊆ J) (v : V) :
    degreeIn (J \ P) v + degreeIn P v = degreeIn J v := by
  unfold degreeIn
  rw [← card_union_of_disjoint]
  · congr 1
    rw [← filter_union, sdiff_union_of_subset hPJ]
  · exact disjoint_filter_filter disjoint_sdiff_self_left

/-- Along any walk from `u` to `v` in a simple graph, the number of edges incident to `x` has the
same parity as `(if x = u then 1 else 0) + (if x = v then 1 else 0)`. -/
private theorem even_countP_walk_edges {V : Type*} [DecidableEq V] {G : SimpleGraph V} {u v : V}
    (w : G.Walk u v) (x : V) :
    Even (w.edges.countP (fun e => x ∈ e) + (if x = u then 1 else 0) +
      (if x = v then 1 else 0)) := by
  induction w with
  | nil =>
    simp only [SimpleGraph.Walk.edges_nil, List.countP_nil, zero_add]
    split_ifs <;> simp
  | @cons a b c hab p ih =>
    have hne : a ≠ b := G.ne_of_adj hab
    rw [SimpleGraph.Walk.edges_cons, List.countP_cons]
    simp only [decide_eq_true_eq]
    rw [Nat.even_iff] at ih ⊢
    have hmem : (if x ∈ s(a, b) then 1 else 0 : ℕ) =
        (if x = a then 1 else 0) + (if x = b then 1 else 0) := by
      by_cases hxa : x = a <;> by_cases hxb : x = b
      · exact absurd (hxa.symm.trans hxb) hne
      all_goals simp [Sym2.mem_iff, hxa, hxb, hne, hne.symm]
    rw [hmem]
    split_ifs at ih ⊢ <;> omega

/-- Triangle inequality along a walk between distinct vertices `a ≠ b`. -/
private theorem le_sum_walk_edges {V : Type*} {G : SimpleGraph V} {c : Sym2 V → ℝ}
    (hc : IsMetricCost c) {a b : V} (w : G.Walk a b) (hne : a ≠ b) :
    c s(a, b) ≤ (w.edges.map c).sum := by
  induction w with
  | nil => exact absurd rfl hne
  | @cons x y z _ p ih =>
    rw [SimpleGraph.Walk.edges_cons, List.map_cons, List.sum_cons]
    by_cases hyz : y = z
    · subst hyz
      have h0 : 0 ≤ (p.edges.map c).sum :=
        List.sum_nonneg fun r hr => by
          rcases List.mem_map.mp hr with ⟨e, _, rfl⟩
          exact hc.1 e
      linarith
    · have h1 := ih hyz
      have h2 := hc.2 x y z
      linarith

/-- In an `O`-join `J` of the complete graph, every `u ∈ O` can reach some other `v ∈ O`
(`v ≠ u`) in the graph `(V, J)`. -/
private theorem exists_reachable_other_odd {O : Finset V} {J : Finset (Sym2 V)}
    (hJ : IsOJoin (completeEdges V) O J) {u : V} (hu : u ∈ O) :
    ∃ v ∈ O, v ≠ u ∧ (SimpleGraph.fromEdgeSet (J : Set (Sym2 V))).Reachable u v := by
  set G := SimpleGraph.fromEdgeSet (J : Set (Sym2 V))
  classical
  set C : Finset V := univ.filter fun w => G.Reachable u w
  set JC : Finset (Sym2 V) := edgesIn J C
  have hJdiag : ∀ e ∈ J, ¬ e.IsDiag := fun e he => mem_completeEdges.mp (hJ.1 he)
  have hJCdiag : ∀ e ∈ JC, ¬ e.IsDiag := fun e he => hJdiag e (edgesIn_subset J C he)
  -- For `w ∈ C`, every edge of `J` incident to `w` lies in `JC`.
  have hdeg_C : ∀ w ∈ C, degreeIn JC w = degreeIn J w := by
    intro w hw
    unfold degreeIn
    congr 1
    ext e
    induction e using Sym2.ind with
    | _ a b =>
      simp only [JC, mem_filter, mem_edgesIn]
      constructor
      · rintro ⟨⟨he, _, _⟩, hmem⟩; exact ⟨he, hmem⟩
      · rintro ⟨he, hmem⟩
        have hab : a ≠ b := fun h => hJdiag _ he (by rw [h]; exact Sym2.mk_isDiag_iff.mpr rfl)
        have hadj : G.Adj a b :=
          (SimpleGraph.fromEdgeSet_adj (s := (J : Set (Sym2 V)))).mpr ⟨he, hab⟩
        have hwu : G.Reachable u w := (mem_filter.mp hw).2
        rcases Sym2.mem_iff.mp hmem with rfl | rfl
        · refine ⟨⟨he, hw, mem_filter.mpr ⟨mem_univ _, hwu.trans hadj.reachable⟩⟩,
            Sym2.mem_mk_left _ _⟩
        · refine ⟨⟨he, mem_filter.mpr ⟨mem_univ _, hwu.trans hadj.symm.reachable⟩, hw⟩,
            Sym2.mem_mk_right _ _⟩
  -- For `w ∉ C`, `degreeIn JC w = 0`.
  have hdeg_notC : ∀ w ∉ C, degreeIn JC w = 0 := by
    intro w hw
    unfold degreeIn
    rw [card_eq_zero, filter_eq_empty_iff]
    intro e he hmem
    induction e using Sym2.ind with
    | _ a b =>
      rcases mem_edgesIn.mp he with ⟨_, ha, hb⟩
      rcases Sym2.mem_iff.mp hmem with rfl | rfl
      · exact hw ha
      · exact hw hb
  -- Sum of `degreeIn J w` over `w ∈ C` is even.
  have hsum_even : Even (∑ w ∈ C, degreeIn J w) := by
    have h1 : ∑ w ∈ C, degreeIn J w = ∑ w ∈ C, degreeIn JC w :=
      sum_congr rfl fun w hw => (hdeg_C w hw).symm
    have h2 : ∑ w ∈ C, degreeIn JC w = ∑ w : V, degreeIn JC w := by
      refine sum_subset (subset_univ C) fun w _ hw => hdeg_notC w hw
    rw [h1, h2, sum_degreeIn_eq_two_mul_card hJCdiag]
    exact even_two_mul _
  -- Since `u ∈ C` has odd degree, another vertex `v ∈ C` must have odd degree.
  have huC : u ∈ C := mem_filter.mpr ⟨mem_univ u, SimpleGraph.Reachable.refl u⟩
  by_contra hnone
  push Not at hnone
  have hother_even : ∀ w ∈ C.erase u, Even (degreeIn J w) := by
    intro w hw
    have hwC : w ∈ C := mem_of_mem_erase hw
    have hwu : w ≠ u := ne_of_mem_erase hw
    have hreach : G.Reachable u w := (mem_filter.mp hwC).2
    have hnotO : w ∉ O := fun hwO => hnone w hwO hwu hreach
    have hnotOdd : ¬ Odd (degreeIn J w) := mt (hJ.2 w).mp hnotO
    exact Nat.not_odd_iff_even.mp hnotOdd
  have hsum_rest : Even (∑ w ∈ C.erase u, degreeIn J w) :=
    Finset.even_sum _ hother_even
  have hu_odd : Odd (degreeIn J u) := (hJ.2 u).mpr hu
  have hsplit : ∑ w ∈ C, degreeIn J w = degreeIn J u + ∑ w ∈ C.erase u, degreeIn J w :=
    (add_sum_erase C (degreeIn J) huC).symm
  rw [hsplit] at hsum_even
  rcases hu_odd with ⟨a, ha⟩
  rcases hsum_rest with ⟨b, hb⟩
  rcases hsum_even with ⟨d, hd⟩
  omega

/-- Every `O`-join `J` in a metric yields a perfect matching `M` on `O` with `c(M) ≤ c(J)`. -/
theorem exists_perfectMatching_le_oJoin {c : Sym2 V → ℝ} {O : Finset V} {J : Finset (Sym2 V)}
    (hc : IsMetricCost c) (hJ : IsOJoin (completeEdges V) O J) :
    ∃ M : Finset (Sym2 V), IsPerfectMatchingOn O M ∧ ∑ e ∈ M, c e ≤ ∑ e ∈ J, c e := by
  induction hn : O.card using Nat.strong_induction_on generalizing O J with
  | ind n ih =>
    rcases eq_or_ne n 0 with rfl | hn0
    · have hO : O = ∅ := card_eq_zero.mp hn
      subst hO
      refine ⟨∅, ⟨fun _ h => absurd h (notMem_empty _), fun _ h => absurd h (notMem_empty _)⟩, ?_⟩
      simp only [sum_empty]
      exact sum_nonneg fun e _ => hc.1 e
    · obtain ⟨u, hu⟩ := card_pos.mp (by omega : 0 < O.card)
      obtain ⟨v, hv, hvu, hreach⟩ := exists_reachable_other_odd hJ hu
      have huv : u ≠ v := hvu.symm
      set G := SimpleGraph.fromEdgeSet (J : Set (Sym2 V))
      obtain ⟨w⟩ := hreach
      set p := w.toPath
      have hnd : p.1.edges.Nodup := p.2.isTrail.edges_nodup
      set P : Finset (Sym2 V) := p.1.edges.toFinset
      have hPJ : P ⊆ J := by
        intro e he
        have he' : e ∈ p.1.edges := List.mem_toFinset.mp he
        have hG : e ∈ G.edgeSet := SimpleGraph.Walk.edges_subset_edgeSet p.1 he'
        rw [SimpleGraph.edgeSet_fromEdgeSet] at hG
        exact hG.1
      -- Cost bound along the path `P`.
      have hcostP : c s(u, v) ≤ ∑ e ∈ P, c e := by
        have hsumP : ∑ e ∈ P, c e = (p.1.edges.map c).sum := by
          rw [List.sum_toFinset _ hnd]
        rw [hsumP]
        exact le_sum_walk_edges hc p.1 huv
      -- Parity of degrees in `P`.
      have hdegP : ∀ x : V, degreeIn P x = p.1.edges.countP (fun e => x ∈ e) := by
        intro x
        unfold degreeIn
        have h1 : P.filter (fun e => x ∈ e) = (p.1.edges.filter (fun e => decide (x ∈ e))).toFinset := by
          ext e; simp [P]
        rw [h1, List.toFinset_card_of_nodup (hnd.filter _), List.countP_eq_length_filter]
      set O' := (O.erase u).erase v
      set J' := J \ P
      have hJ' : IsOJoin (completeEdges V) O' J' := by
        refine ⟨sdiff_subset.trans hJ.1, fun x => ?_⟩
        have hadd := degreeIn_sdiff_add hPJ x
        have hev := even_countP_walk_edges p.1 x
        rw [← hdegP x] at hev
        have hJ_x := hJ.2 x
        simp only [O', mem_erase, J']
        by_cases hxu : x = u
        · subst hxu
          have h1 : Odd (degreeIn J x) := hJ_x.mpr hu
          have h2 : Odd (degreeIn P x) := by
            simp only [↓reduceIte, huv] at hev
            rcases hev with ⟨k, hk⟩
            exact ⟨k - 1, by omega⟩
          have h3 : ¬ Odd (degreeIn (J \ P) x) := by
            rcases h1 with ⟨a, ha⟩; rcases h2 with ⟨b, hb⟩
            intro ⟨d, hd⟩; omega
          simp [h3]
        · by_cases hxv : x = v
          · subst hxv
            have h1 : Odd (degreeIn J x) := hJ_x.mpr hv
            have h2 : Odd (degreeIn P x) := by
              simp only [hvu, ↓reduceIte] at hev
              rcases hev with ⟨k, hk⟩
              exact ⟨k - 1, by omega⟩
            have h3 : ¬ Odd (degreeIn (J \ P) x) := by
              rcases h1 with ⟨a, ha⟩; rcases h2 with ⟨b, hb⟩
              intro ⟨d, hd⟩; omega
            simp [h3]
          · have h2 : Even (degreeIn P x) := by
              simp only [hxu, hxv, ↓reduceIte, add_zero] at hev
              exact hev
            have hiff : Odd (degreeIn (J \ P) x) ↔ Odd (degreeIn J x) := by
              rcases h2 with ⟨b, hb⟩
              constructor
              · rintro ⟨d, hd⟩; exact ⟨d + b, by omega⟩
              · rintro ⟨a, ha⟩; exact ⟨a - b, by omega⟩
            simp [hiff, hJ_x, hxu, hxv]
      have hv_eu : v ∈ O.erase u := mem_erase.mpr ⟨hvu, hv⟩
      have hcard' : O'.card = n - 2 := by
        rw [card_erase_of_mem hv_eu, card_erase_of_mem hu, hn]; omega
      have hcard_lt : n - 2 < n := by
        have hpos : 2 ≤ O.card := by
          have : 1 ≤ (O.erase u).card := card_pos.mpr ⟨v, hv_eu⟩
          rw [card_erase_of_mem hu] at this
          omega
        omega
      obtain ⟨M', hM', hcost'⟩ := ih (n - 2) hcard_lt hJ' hcard'
      have hOeq : O = insert u (insert v O') := by
        rw [insert_erase hv_eu, insert_erase hu]
      have hu' : u ∉ O' := fun h => notMem_erase u O (mem_of_mem_erase h)
      have hv' : v ∉ O' := notMem_erase v _
      obtain ⟨hM, hnotmem⟩ := hM'.insert_pair huv hu' hv'
      refine ⟨insert s(u, v) M', hOeq ▸ hM, ?_⟩
      rw [sum_insert hnotmem]
      have hsumJ : ∑ e ∈ J \ P, c e + ∑ e ∈ P, c e = ∑ e ∈ J, c e := sum_sdiff hPJ
      linarith

/-- For metric costs `c`, a minimum-cost perfect matching on `O` costs at most `∑ e ∈ J, c e` for
every `O`-join `J` of the complete graph. -/
theorem matchingLeOJoin : MatchingLeOJoin_Statement := by
  intro V _ _ c O J hc hJ
  obtain ⟨M, hM, hcost⟩ := exists_perfectMatching_le_oJoin hc hJ
  exact (minMatchingCost_le c hM).trans hcost

end OJoin

/-! ## Proof of `matchingLeHalfCycle` -/

section HalfCycle

private theorem finRotate_val_eq' {n : ℕ} (hn : 0 < n) (i : Fin n) :
    (finRotate n i).val = (i.val + 1) % n := by
  cases n with
  | zero => omega
  | succ m =>
    rw [coe_finRotate]
    by_cases h : i = Fin.last m
    · subst h; simp
    · have hi : i.val < m := Fin.val_lt_last h
      simp [h, Nat.mod_eq_of_lt (show i.val + 1 < m + 1 by omega)]

private theorem finRotate_iterate_val' {n : ℕ} (hn : 0 < n) (a : Fin n) (k : ℕ) :
    ((finRotate n)^[k] a).val = (a.val + k) % n := by
  induction k with
  | zero => simp [Nat.mod_eq_of_lt a.isLt]
  | succ k ih =>
    rw [Function.iterate_succ_apply', finRotate_val_eq' hn, ih]
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]

/-- Triangle inequality along a forward arc of length `d ≥ 1` on `cycleEdges σ`. -/
private theorem triangle_along_arc {V : Type*} {n : ℕ} {c : Sym2 V → ℝ} (hc : IsMetricCost c)
    (σ : Fin n ≃ V) (a : Fin n) :
    ∀ d : ℕ, 1 ≤ d →
      c s(σ a, σ ((finRotate n)^[d] a)) ≤
        ∑ j ∈ range d, c s(σ ((finRotate n)^[j] a), σ (finRotate n ((finRotate n)^[j] a))) := by
  intro d hd
  induction d with
  | zero => omega
  | succ k ih =>
    rw [sum_range_succ, Function.iterate_succ_apply']
    rcases eq_or_ne k 0 with rfl | hk0
    · simp
    · have h1 := ih (by omega)
      have h2 := hc.2 (σ a) (σ ((finRotate n)^[k] a)) (σ (finRotate n ((finRotate n)^[k] a)))
      linarith

/-- Telescoping sum of `Ico` intervals along an increasing sequence `p : ℕ → ℕ`. -/
private theorem sum_Ico_telescope (g : ℕ → ℝ) (p : ℕ → ℕ)
    (hmono : ∀ j k, j ≤ k → p j ≤ p k) :
    ∀ k : ℕ, ∑ j ∈ range k, ∑ x ∈ Ico (p j) (p (j + 1)), g x =
      ∑ x ∈ Ico (p 0) (p k), g x := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, ih]
    exact Finset.sum_Ico_consecutive g (hmono 0 k (Nat.zero_le k)) (hmono k (k + 1) (Nat.le_succ k))

/-- Build a perfect matching on `O` from an injection `v : Fin (2 * m) ↪ V` whose range is `O`,
by pairing `v (2j)` with `v (2j + 1)` for `j : Fin m`. -/
private theorem perfectMatching_of_evenPairs {V : Type*} [DecidableEq V] (c : Sym2 V → ℝ)
    {m : ℕ} {O : Finset V}
    (v : Fin (2 * m) ↪ V) (hvO : ∀ x, x ∈ O ↔ ∃ r, v r = x) :
    let M : Finset (Sym2 V) :=
      (univ : Finset (Fin m)).image fun j =>
        s(v ⟨2 * j.val, by omega⟩, v ⟨2 * j.val + 1, by omega⟩)
    IsPerfectMatchingOn O M ∧
      ∑ e ∈ M, c e =
        ∑ j : Fin m, c s(v ⟨2 * j.val, by omega⟩, v ⟨2 * j.val + 1, by omega⟩) := by
  intro M
  set f : Fin m → Sym2 V := fun j => s(v ⟨2 * j.val, by omega⟩, v ⟨2 * j.val + 1, by omega⟩)
  have hfinj : Function.Injective f := by
    intro j₁ j₂ h
    rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
    · have h' := congrArg Fin.val (v.injective h1)
      exact Fin.ext (by dsimp at h'; omega)
    · have h' := congrArg Fin.val (v.injective h1)
      dsimp at h'; omega
  refine ⟨⟨?_, ?_⟩, sum_image (fun _ _ _ _ h => hfinj h)⟩
  · intro e he
    rcases mem_image.mp he with ⟨j, -, rfl⟩
    refine ⟨?_, fun w hw => ?_⟩
    · rw [Sym2.mk_isDiag_iff]
      intro h
      have h' := congrArg Fin.val (v.injective h)
      dsimp at h'; omega
    · rcases Sym2.mem_iff.mp hw with rfl | rfl
      · exact (hvO _).mpr ⟨_, rfl⟩
      · exact (hvO _).mpr ⟨_, rfl⟩
  · intro w hw
    obtain ⟨r, rfl⟩ := (hvO w).mp hw
    set j₀ : Fin m := ⟨r.val / 2, by omega⟩
    have hfilt : M.filter (fun e => v r ∈ e) = {f j₀} := by
      ext e
      simp only [M, f, mem_filter, mem_image, mem_univ, true_and, mem_singleton]
      constructor
      · rintro ⟨⟨j, rfl⟩, hmem⟩
        rcases Sym2.mem_iff.mp hmem with h1 | h2
        · have h' := congrArg Fin.val (v.injective h1)
          have hj : j = j₀ := Fin.ext (by dsimp [j₀] at h' ⊢; omega)
          rw [hj]
        · have h' := congrArg Fin.val (v.injective h2)
          have hj : j = j₀ := Fin.ext (by dsimp [j₀] at h' ⊢; omega)
          rw [hj]
      · rintro rfl
        refine ⟨⟨j₀, rfl⟩, ?_⟩
        rw [Sym2.mem_iff]
        by_cases hpar : r.val % 2 = 0
        · left; congr 1; apply Fin.ext; dsimp [j₀]; omega
        · right; congr 1; apply Fin.ext; dsimp [j₀]; omega
    rw [degreeIn, hfilt, card_singleton]

/-- For metric costs `c` and a set `O` with an even number of vertices, a minimum-cost perfect
matching on `O` costs at most half of the cost of every Hamiltonian cycle (Section 3, proof of
Theorem 1.1). -/
theorem matchingLeHalfCycle : MatchingLeHalfCycle_Statement := by
  intro V _ _ c O Estar hc heven hH
  set n := Fintype.card V
  rcases hH with ⟨hn, σ, rfl⟩
  rcases heven with ⟨m, hm⟩
  have hOcard : O.card = 2 * m := by omega
  rcases eq_or_ne m 0 with rfl | hm0
  · have hO : O = ∅ := card_eq_zero.mp (by omega)
    subst hO
    have hM0 : IsPerfectMatchingOn (∅ : Finset V) ∅ :=
      ⟨fun _ h => absurd h (notMem_empty _), fun _ h => absurd h (notMem_empty _)⟩
    have hle : minMatchingCost c ∅ ≤ 0 := by simpa using minMatchingCost_le c hM0
    have hnonneg : 0 ≤ ∑ e ∈ cycleEdges σ, c e := sum_nonneg fun e _ => hc.1 e
    linarith
  · -- `I` is the set of cycle indices whose vertices belong to `O`, ordered by `pos`.
    set I : Finset (Fin n) := univ.filter fun i => σ i ∈ O
    have hIcard : I.card = 2 * m := by
      have : I.card = O.card := by
        refine Finset.card_bij (fun i _ => σ i) ?_ ?_ ?_
        · intro i hi; exact (mem_filter.mp hi).2
        · intro _ _ _ _ h; exact σ.injective h
        · intro w hw; exact ⟨σ.symm w, mem_filter.mpr ⟨mem_univ _, by simpa using hw⟩, by simp⟩
      omega
    set pos : Fin (2 * m) ↪o Fin n := I.orderEmbOfFin hIcard
    have hpos_mem : ∀ r : Fin (2 * m), pos r ∈ I := fun r => orderEmbOfFin_mem I hIcard r
    -- The `2 * m` vertices of `O` in cycle order.
    set v : Fin (2 * m) ↪ V := pos.toEmbedding.trans σ.toEmbedding
    have hvO : ∀ x, x ∈ O ↔ ∃ r : Fin (2 * m), v r = x := by
      intro x
      constructor
      · intro hx
        have hmem : σ.symm x ∈ I := mem_filter.mpr ⟨mem_univ _, by simpa using hx⟩
        have hrange : σ.symm x ∈ Set.range pos := by
          rw [range_orderEmbOfFin]; exact hmem
        rcases hrange with ⟨r, hr⟩
        exact ⟨r, by simp [v, hr]⟩
      · rintro ⟨r, rfl⟩
        exact (mem_filter.mp (hpos_mem r)).2
    -- First matching `M₀`: pairs `(v (2j), v (2j + 1))`.
    obtain ⟨hM₀, hcost₀⟩ := perfectMatching_of_evenPairs (c := c) v hvO
    -- Second matching `M₁`: pairs `(v (2j + 1), v ((2j + 2) mod 2m))`, via shifted `v`.
    set v_shift : Fin (2 * m) ↪ V := (finRotate (2 * m)).toEmbedding.trans v
    have hvO_shift : ∀ x, x ∈ O ↔ ∃ r : Fin (2 * m), v_shift r = x := by
      intro x
      rw [hvO]
      constructor
      · rintro ⟨r, rfl⟩
        exact ⟨(finRotate (2 * m)).symm r, by
          simp only [v_shift, Function.Embedding.trans_apply, Equiv.coe_toEmbedding,
            Equiv.apply_symm_apply]⟩
      · rintro ⟨r, rfl⟩
        exact ⟨finRotate (2 * m) r, rfl⟩
    obtain ⟨hM₁, hcost₁⟩ := perfectMatching_of_evenPairs (c := c) v_shift hvO_shift
    have hle₀ := minMatchingCost_le c hM₀
    have hle₁ := minMatchingCost_le c hM₁
    rw [hcost₀] at hle₀
    rw [hcost₁] at hle₁
    -- Express `∑ M₀ + ∑ M₁` as the sum over all `r : Fin (2 * m)` of `c s(v r, v (finRotate r))`.
    have hsum_pair :
        (∑ j : Fin m, c s(v ⟨2 * j.val, by omega⟩, v ⟨2 * j.val + 1, by omega⟩)) +
        (∑ j : Fin m, c s(v_shift ⟨2 * j.val, by omega⟩, v_shift ⟨2 * j.val + 1, by omega⟩)) =
        ∑ r : Fin (2 * m), c s(v r, v (finRotate (2 * m) r)) := by
      have hterm0 : ∀ j : Fin m,
          c s(v ⟨2 * j.val, by omega⟩, v ⟨2 * j.val + 1, by omega⟩) =
          c s(v ⟨2 * j.val, by omega⟩, v (finRotate (2 * m) ⟨2 * j.val, by omega⟩)) := by
        intro j
        congr 3
        apply Fin.ext
        rw [finRotate_val_eq' (by omega)]
        simp [Nat.mod_eq_of_lt (show 2 * j.val + 1 < 2 * m by omega)]
      have hterm1 : ∀ j : Fin m,
          c s(v_shift ⟨2 * j.val, by omega⟩, v_shift ⟨2 * j.val + 1, by omega⟩) =
          c s(v ⟨2 * j.val + 1, by omega⟩, v (finRotate (2 * m) ⟨2 * j.val + 1, by omega⟩)) := by
        intro j
        have h1 : finRotate (2 * m) ⟨2 * j.val, by omega⟩ = ⟨2 * j.val + 1, by omega⟩ := by
          apply Fin.ext
          rw [finRotate_val_eq' (by omega)]
          simp [Nat.mod_eq_of_lt (show 2 * j.val + 1 < 2 * m by omega)]
        simp only [v_shift, Function.Embedding.trans_apply, Equiv.coe_toEmbedding, h1]
      simp_rw [hterm0, hterm1]
      -- Partition `Fin (2 * m)` into even and odd indices.
      have hpart : (univ : Finset (Fin (2 * m))) =
          (univ : Finset (Fin m)).image (fun j : Fin m => (⟨2 * j.val, by omega⟩ : Fin (2 * m))) ∪
          (univ : Finset (Fin m)).image (fun j : Fin m => (⟨2 * j.val + 1, by omega⟩ : Fin (2 * m))) := by
        ext r
        simp only [mem_univ, mem_union, mem_image, true_and, true_iff]
        by_cases hpar : r.val % 2 = 0
        · left; exact ⟨⟨r.val / 2, by omega⟩, Fin.ext (by dsimp; omega)⟩
        · right; exact ⟨⟨r.val / 2, by omega⟩, Fin.ext (by dsimp; omega)⟩
      have hdisj : Disjoint
          ((univ : Finset (Fin m)).image (fun j : Fin m => (⟨2 * j.val, by omega⟩ : Fin (2 * m))))
          ((univ : Finset (Fin m)).image (fun j : Fin m => (⟨2 * j.val + 1, by omega⟩ : Fin (2 * m)))) := by
        rw [disjoint_left]
        intro r h1 h2
        rcases mem_image.mp h1 with ⟨j₁, -, rfl⟩
        rcases mem_image.mp h2 with ⟨j₂, -, h⟩
        have h' := congrArg Fin.val h
        dsimp at h'; omega
      rw [hpart, sum_union hdisj,
        sum_image (fun j₁ _ j₂ _ h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)),
        sum_image (fun j₁ _ j₂ _ h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))]
    -- Now bound `∑ r : Fin (2 * m), c s(v r, v (finRotate (2 * m) r))` by `∑ e ∈ cycleEdges σ, c e`.
    set f : Fin n → ℝ := fun i => c s(σ i, σ (finRotate n i))
    set g : ℕ → ℝ := fun x => f ⟨x % n, Nat.mod_lt x (by omega)⟩
    have hg_arc : ∀ (a : Fin n) (d : ℕ),
        ∑ j ∈ range d, c s(σ ((finRotate n)^[j] a), σ (finRotate n ((finRotate n)^[j] a))) =
        ∑ x ∈ Ico a.val (a.val + d), g x := by
      intro a d
      have h1 : ∀ j, c s(σ ((finRotate n)^[j] a), σ (finRotate n ((finRotate n)^[j] a))) =
          g (a.val + j) := by
        intro j
        simp only [g, f]
        have hidx : (finRotate n)^[j] a = ⟨(a.val + j) % n, Nat.mod_lt _ (by omega)⟩ :=
          Fin.ext (finRotate_iterate_val' (by omega) a j)
        rw [hidx]
      simp_rw [h1]
      have hadd := Finset.sum_Ico_add' g 0 d a.val
      simp only [zero_add, Nat.add_comm d a.val, Nat.Ico_zero_eq_range] at hadd
      rw [← hadd]
      exact sum_congr rfl fun x _ => by rw [Nat.add_comm]
    -- Bound each term `r < 2*m - 1` and the wrap-around term `r = 2*m - 1`.
    set last : Fin (2 * m) := ⟨2 * m - 1, by omega⟩
    have hterm_lt : ∀ (r : Fin (2 * m)) (hr : r.val < 2 * m - 1),
        c s(v r, v (finRotate (2 * m) r)) ≤
          ∑ x ∈ Ico (pos r).val (pos ⟨r.val + 1, by omega⟩).val, g x := by
      intro r hr
      have hrot : finRotate (2 * m) r = ⟨r.val + 1, by omega⟩ := by
        apply Fin.ext
        rw [finRotate_val_eq' (by omega)]
        exact Nat.mod_eq_of_lt (by omega)
      rw [hrot]
      set a := pos r
      set b := pos ⟨r.val + 1, by omega⟩
      have hab : a.val < b.val := pos.strictMono (show r < ⟨r.val + 1, by omega⟩ by simp [Fin.lt_def])
      set d := b.val - a.val
      have hd : 1 ≤ d := by omega
      have hreach : (finRotate n)^[d] a = b := by
        apply Fin.ext
        rw [finRotate_iterate_val' (by omega)]
        have : a.val + d = b.val := by omega
        rw [this, Nat.mod_eq_of_lt b.isLt]
      have htri := triangle_along_arc hc σ a d hd
      rw [hreach, hg_arc] at htri
      have had : a.val + d = b.val := by omega
      rwa [had] at htri
    have hterm_last :
        c s(v last, v (finRotate (2 * m) last)) ≤
          (∑ x ∈ Ico (pos last).val n, g x) + ∑ x ∈ Ico 0 (pos ⟨0, by omega⟩).val, g x := by
      have hrot : finRotate (2 * m) last = ⟨0, by omega⟩ := by
        apply Fin.ext
        rw [finRotate_val_eq' (by omega)]
        have : last.val + 1 = 2 * m := by dsimp [last]; omega
        rw [this, Nat.mod_self]
      rw [hrot]
      set a := pos last
      set b := pos ⟨0, by omega⟩
      set d := (n - a.val) + b.val
      have hd : 1 ≤ d := by have := a.isLt; omega
      have hreach : (finRotate n)^[d] a = b := by
        apply Fin.ext
        rw [finRotate_iterate_val' (by omega)]
        have : a.val + d = b.val + n := by have := a.isLt; omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt b.isLt]
      have htri := triangle_along_arc hc σ a d hd
      rw [hreach, hg_arc] at htri
      have had : a.val + d = n + b.val := by have := a.isLt; omega
      rw [had, ← Finset.sum_Ico_consecutive g (Nat.le_of_lt a.isLt) (Nat.le_add_right n b.val)] at htri
      have hshift : ∑ x ∈ Ico n (n + b.val), g x = ∑ x ∈ Ico 0 b.val, g x := by
        have hper : ∀ x, g (x + n) = g x := fun x => by simp [g]
        have hadd := Finset.sum_Ico_add' g 0 b.val n
        simp only [zero_add, Nat.add_comm b.val n] at hadd
        rw [← hadd]
        exact sum_congr rfl fun x _ => hper x
      change c s(σ a, σ b) ≤ _
      linarith
    -- Sum over `r : Fin (2 * m)` by splitting off `last`.
    have hsum_all :
        ∑ r : Fin (2 * m), c s(v r, v (finRotate (2 * m) r)) ≤ ∑ e ∈ cycleEdges σ, c e := by
      set term : ℕ → ℝ := fun k =>
        if hk : k < 2 * m then c s(v ⟨k, hk⟩, v (finRotate (2 * m) ⟨k, hk⟩)) else 0
      have hsplit_fin :
          ∑ r : Fin (2 * m), c s(v r, v (finRotate (2 * m) r)) =
          (∑ j ∈ range (2 * m - 1), term j) +
          c s(v last, v (finRotate (2 * m) last)) := by
        have h2 : ∑ r : Fin (2 * m), c s(v r, v (finRotate (2 * m) r)) =
            ∑ k ∈ range (2 * m), term k := by
          rw [← Fin.sum_univ_eq_sum_range]
          refine sum_congr rfl fun r _ => ?_
          simp [term, r.isLt]
        rw [h2]
        conv_lhs => rw [show 2 * m = (2 * m - 1) + 1 by omega]
        rw [sum_range_succ]
        simp [term, last, show 2 * m - 1 < 2 * m by omega]
      rw [hsplit_fin]
      -- Telescope the first `2 * m - 1` terms.
      set p : ℕ → ℕ := fun k => if hk : k < 2 * m then (pos ⟨k, hk⟩).val else n
      have hp_mono : ∀ j k, j ≤ k → p j ≤ p k := by
        intro j k hjk
        simp only [p]
        split_ifs with hj hk hk
        · exact pos.monotone (show (⟨j, hj⟩ : Fin (2 * m)) ≤ ⟨k, hk⟩ from hjk)
        · exact Nat.le_of_lt (pos ⟨j, hj⟩).isLt
        · omega
        · exact le_rfl
      have hsum_init :
          ∑ j ∈ range (2 * m - 1), term j ≤
          ∑ x ∈ Ico (pos ⟨0, by omega⟩).val (pos last).val, g x := by
        calc ∑ j ∈ range (2 * m - 1), term j
            ≤ ∑ j ∈ range (2 * m - 1), ∑ x ∈ Ico (p j) (p (j + 1)), g x := by
              refine sum_le_sum fun j hj => ?_
              have hj' : j < 2 * m - 1 := mem_range.mp hj
              have hle := hterm_lt ⟨j, by omega⟩ hj'
              simp only [term, p, show j < 2 * m by omega, show j + 1 < 2 * m by omega, ↓reduceDIte]
              exact hle
          _ = ∑ x ∈ Ico (p 0) (p (2 * m - 1)), g x :=
              sum_Ico_telescope g p hp_mono (2 * m - 1)
          _ = ∑ x ∈ Ico (pos ⟨0, by omega⟩).val (pos last).val, g x := by
              simp [p, last, show 0 < 2 * m by omega, show 2 * m - 1 < 2 * m by omega]
      have htotal_Ico :
          (∑ x ∈ Ico 0 (pos ⟨0, by omega⟩).val, g x) +
          (∑ x ∈ Ico (pos ⟨0, by omega⟩).val (pos last).val, g x) +
          (∑ x ∈ Ico (pos last).val n, g x) =
          ∑ x ∈ Ico 0 n, g x := by
        rw [Finset.sum_Ico_consecutive g (Nat.zero_le _)
            (pos.monotone (show (⟨0, by omega⟩ : Fin (2 * m)) ≤ last by simp [last, Fin.le_def])),
          Finset.sum_Ico_consecutive g (Nat.zero_le _) (Nat.le_of_lt (pos last).isLt)]
      have hIco_eq_cycle : ∑ x ∈ Ico 0 n, g x = ∑ e ∈ cycleEdges σ, c e := by
        rw [cycleEdges, sum_image (fun i _ j _ h => cycleEdge_injective hn σ h)]
        rw [Nat.Ico_zero_eq_range, ← Fin.sum_univ_eq_sum_range]
        refine sum_congr rfl fun i _ => ?_
        simp only [g, f, Nat.mod_eq_of_lt i.isLt, Fin.eta]
        rfl
      linarith
    linarith

end HalfCycle

end MetricTSP
