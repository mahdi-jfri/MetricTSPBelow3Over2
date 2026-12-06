module

public import MetricTSP.Cited.OJoin
import TSPGap.EdmondsJoin

/-!
# Proof of Proposition 2.3 from `TSPGap`

Proves `proposition_2_3 : Proposition_2_3_Statement` by reducing a general loopless graph
`G = (V, E)` to the complete graph on `Fin (Fintype.card V)` via `TSPGap.edmondsJohnson_ojoin`,
assigning cost `(∑ e ∈ E, c e * y e) + 1` to edges outside `E` so that the returned `O`-join
cannot use any edge outside `E`.

`TSPGap.EdmondsJoin` is imported privately so that downstream files importing only the statement
or the theorem do not load `TSPGap`.
-/

public section

namespace MetricTSP

open Finset

/-- Build the equivalence `Sym2 V ≃ Sym2 W` induced by `eqv : V ≃ W`. -/
private def sym2Equiv {V W : Type*} (eqv : V ≃ W) : Sym2 V ≃ Sym2 W where
  toFun := Sym2.map eqv
  invFun := Sym2.map eqv.symm
  left_inv e := by
    induction e using Sym2.ind with
    | _ a b => simp
  right_inv f := by
    induction f using Sym2.ind with
    | _ a b => simp

private theorem sym2Equiv_isDiag_iff {V W : Type*} (eqv : V ≃ W) (e : Sym2 V) :
    (sym2Equiv eqv e).IsDiag ↔ e.IsDiag := by
  induction e using Sym2.ind with
  | _ a b => simp [sym2Equiv, Sym2.mk_isDiag_iff]

private theorem mem_sym2Equiv_iff {V W : Type*} (eqv : V ≃ W) (v : V) (e : Sym2 V) :
    eqv v ∈ sym2Equiv eqv e ↔ v ∈ e := by
  induction e using Sym2.ind with
  | _ a b => simp [sym2Equiv, Sym2.mem_iff]

/-- **Proposition 2.3** (`prop:tjoin`, [EJ73]): for any loopless graph `(V, E)`, nonnegative
costs `c` on `E`, even-sized `O ⊆ V`, and feasible solution `y` of the `O`-join LP, there exists
an `O`-join `J` of `(V, E)` with cost at most `Σ_{e ∈ E} c_e y_e`.

Proved from `TSPGap.edmondsJohnson_ojoin` by transferring along `Fintype.equivFin V` and setting
the cost of edges outside `E` to `(Σ_{e ∈ E} c_e y_e) + 1`. -/
theorem proposition_2_3 : Proposition_2_3_Statement := by
  intro V _ _ E c O y hE hc hO hy
  classical
  let n : ℕ := Fintype.card V
  let eqv : V ≃ Fin n := Fintype.equivFin V
  let eMap : Sym2 V ≃ Sym2 (Fin n) := sym2Equiv eqv
  let E' : Finset (Sym2 (Fin n)) := E.map eMap.toEmbedding
  let O' : Finset (Fin n) := O.map eqv.toEmbedding
  have hO' : Even O'.card := by
    simpa [O'] using hO
  let B : ℝ := ∑ e ∈ E, c e * y e
  have hB0 : 0 ≤ B := sum_nonneg fun e he => mul_nonneg (hc e he) (hy.2 e he)
  let M : ℝ := B + 1
  have hM0 : 0 ≤ M := by linarith
  let y' : Sym2 (Fin n) → ℝ := fun f => if eMap.symm f ∈ E then y (eMap.symm f) else 0
  let c' : Sym2 (Fin n) → ℝ := fun f => if eMap.symm f ∈ E then c (eMap.symm f) else M
  have hy'0 : ∀ f, 0 ≤ y' f := fun f => by
    dsimp only [y']
    split_ifs with hf
    · exact hy.2 _ hf
    · exact le_rfl
  have hc'0 : ∀ f, 0 ≤ c' f := fun f => by
    dsimp only [c']
    split_ifs with hf
    · exact hc _ hf
    · exact hM0
  have hE'_mem : ∀ f, f ∈ E' ↔ eMap.symm f ∈ E := fun f => by
    simp only [E', mem_map, Equiv.toEmbedding_apply]
    constructor
    · rintro ⟨e, he, rfl⟩
      simpa using he
    · intro h
      exact ⟨eMap.symm f, h, eMap.apply_symm_apply f⟩
  have hy'cut : ∀ S' : Finset (Fin n), Odd (S' ∩ O').card → 1 ≤ TSPGap.cutSum y' S' := by
    intro S' hS'odd
    let S : Finset V := S'.map eqv.symm.toEmbedding
    have hSO_card : (S ∩ O).card = (S' ∩ O').card := by
      have hmap : (S ∩ O).map eqv.toEmbedding = S' ∩ O' := by
        ext v'
        simp only [mem_map, mem_inter, Equiv.toEmbedding_apply, S, O']
        constructor
        · rintro ⟨v, ⟨⟨u', hu', rfl⟩, hvO⟩, rfl⟩
          exact ⟨by simpa using hu', ⟨eqv.symm u', hvO, by simp⟩⟩
        · rintro ⟨hv'S', ⟨v, hvO, rfl⟩⟩
          exact ⟨v, ⟨⟨eqv v, hv'S', by simp⟩, hvO⟩, rfl⟩
      rw [← hmap, card_map]
    have hSodd : Odd (S ∩ O).card := hSO_card ▸ hS'odd
    have hcut_ge : 1 ≤ ∑ e ∈ cut E S, y e := hy.1 S hSodd
    have hcut_map : (cut E S).map eMap.toEmbedding = TSPGap.cutEdges S' ∩ E' := by
      ext f
      simp only [mem_map, Equiv.toEmbedding_apply, mem_inter, hE'_mem]
      induction f using Sym2.ind with
      | _ u' v' =>
        let u := eqv.symm u'
        let v := eqv.symm v'
        have hf_eq : eMap.symm s(u', v') = s(u, v) := rfl
        have hu_mem : u ∈ S ↔ u' ∈ S' := by
          simp [S, u]
        have hv_mem : v ∈ S ↔ v' ∈ S' := by
          simp [S, v]
        constructor
        · rintro ⟨e, he, hfeq⟩
          have he' : e = s(u, v) := by
            have := congrArg eMap.symm hfeq
            simpa [u, v, hf_eq] using this
          subst he'
          rw [mem_cut] at he
          refine ⟨?_, ?_⟩
          · simp only [TSPGap.cutEdges, mem_filter, mem_univ, true_and, mem_compl]
            rcases he.2 with ⟨huS, hvS⟩ | ⟨hvS, huS⟩
            · exact ⟨u', hu_mem.mp huS, v', mt hv_mem.mpr hvS, rfl⟩
            · exact ⟨v', hv_mem.mp hvS, u', mt hu_mem.mpr huS, Sym2.eq_swap⟩
          · rw [hf_eq]; exact he.1
        · rintro ⟨hcut', hmemE⟩
          rw [hf_eq] at hmemE
          simp only [TSPGap.cutEdges, mem_filter, mem_univ, true_and, mem_compl] at hcut'
          obtain ⟨a', ha', b', hb', hab⟩ := hcut'
          refine ⟨s(u, v), ?_, by simp [eMap, sym2Equiv, u, v]⟩
          rw [mem_cut]
          refine ⟨hmemE, ?_⟩
          rcases Sym2.eq_iff.mp hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact Or.inl ⟨hu_mem.mpr ha', mt hv_mem.mp hb'⟩
          · exact Or.inr ⟨hv_mem.mpr ha', mt hu_mem.mp hb'⟩
    have hsum_eq : TSPGap.cutSum y' S' = ∑ e ∈ cut E S, y e := by
      rw [TSPGap.cutSum]
      have hsub : ∑ f ∈ TSPGap.cutEdges S', y' f = ∑ f ∈ TSPGap.cutEdges S' ∩ E', y' f := by
        symm
        refine sum_subset inter_subset_left fun f _ hfnot => ?_
        have hnotE : eMap.symm f ∉ E := fun h => hfnot (mem_inter.mpr ⟨‹_›, (hE'_mem f).mpr h⟩)
        simp [y', hnotE]
      rw [hsub, ← hcut_map, sum_map]
      refine sum_congr rfl fun e he => ?_
      have heE : e ∈ E := cut_subset E S he
      simp [y', heE]
    linarith
  have hlp_eq : TSPGap.lpCost c' y' = B := by
    rw [TSPGap.lpCost]
    have hE'_sub : E' ⊆ TSPGap.edgeFinset n := by
      intro f hf
      rw [hE'_mem] at hf
      simp only [TSPGap.edgeFinset, mem_filter, mem_univ, true_and]
      have hnd := hE _ hf
      intro hd
      apply hnd
      exact (sym2Equiv_isDiag_iff eqv (eMap.symm f)).mp (by simpa [eMap] using hd)
    have hsub : ∑ f ∈ TSPGap.edgeFinset n, c' f * y' f = ∑ f ∈ E', c' f * y' f := by
      symm
      refine sum_subset hE'_sub fun f _ hfnot => ?_
      have hnotE : eMap.symm f ∉ E := fun h => hfnot ((hE'_mem f).mpr h)
      simp [y', hnotE]
    rw [hsub, sum_map]
    refine sum_congr rfl fun e he => ?_
    simp [c', y', he]
  obtain ⟨J', hJ'diag, hJ'deg, hJ'cost⟩ :=
    TSPGap.edmondsJohnson_ojoin hc'0 O' hO' hy'0 hy'cut
  rw [hlp_eq] at hJ'cost
  have hJ'_sub : J' ⊆ E' := by
    intro f hfJ'
    by_contra hfnot
    have hnotE : eMap.symm f ∉ E := fun h => hfnot ((hE'_mem f).mpr h)
    have hcf : c' f = M := by simp [c', hnotE]
    have hle : c' f ≤ ∑ g ∈ J', c' g :=
      single_le_sum (fun g _ => hc'0 g) hfJ'
    linarith
  let J : Finset (Sym2 V) := J'.map eMap.symm.toEmbedding
  refine ⟨J, ⟨?_, ?_⟩, ?_⟩
  · intro e heJ
    rcases mem_map.mp heJ with ⟨f, hfJ', rfl⟩
    exact (hE'_mem f).mp (hJ'_sub hfJ')
  · intro v
    have hdeg_eq : degreeIn J v = TSPGap.degIn J' (eqv v) := by
      rw [degreeIn, TSPGap.degIn, filter_map, card_map]
      congr 1
      ext f
      simp only [mem_filter, Function.comp_apply, Equiv.toEmbedding_apply]
      constructor
      · rintro ⟨hfJ', hvf⟩
        have hmem : eqv v ∈ f := by
          have := (mem_sym2Equiv_iff eqv v (eMap.symm f)).mpr hvf
          simpa [eMap] using this
        exact ⟨hfJ', hmem, hJ'diag f hfJ'⟩
      · rintro ⟨hfJ', hv'f, _⟩
        have hmem : v ∈ eMap.symm f :=
          (mem_sym2Equiv_iff eqv v (eMap.symm f)).mp (by simpa [eMap] using hv'f)
        exact ⟨hfJ', hmem⟩
    rw [hdeg_eq, ← hJ'deg (eqv v)]
    simp [O']
  · calc ∑ e ∈ J, c e
        = ∑ f ∈ J', c (eMap.symm f) := by rw [sum_map]; rfl
      _ = ∑ f ∈ J', c' f := by
          refine sum_congr rfl fun f hfJ' => ?_
          have hmemE : eMap.symm f ∈ E := (hE'_mem f).mp (hJ'_sub hfJ')
          simp [c', hmemE]
      _ ≤ B := hJ'cost

end MetricTSP
