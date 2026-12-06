module

public import MetricTSP.Polygons.Happy
public import MetricTSP.Hierarchy.Basic

import MetricTSP.Cuts.Basic
import Mathlib.Tactic.Linarith

/-!
# Connected components of crossing cuts and laminarity of the constructed cut family (Section 4.5)

Provides the combinatorial core omitted from the proof of Fact 4.34 (`polygons.tex:1059–1097`):

* Connected components `compOf P η A` and `crossingComponents P η` of `P.cutsCrossedAtMostOnce η`,
  showing that singletons `{v}` (`v ≠ u₀, v₀`) and the root `univ \ {u₀, v₀}` are singleton
  components, and that every component of size `≥ 2` defines a `Polygon P η`.
* `cut_vs_polygon`: any cut `S ∈ P.cutsCrossedAtMostOnce η` outside a polygon component `poly.C`
  is either disjoint from `poly.vertexSet`, contains `poly.vertexSet`, or is contained in a single
  non-root atom `poly.atom i`.
* `polygon_trichotomy`: any two distinct polygon components `poly₁, poly₂` have vertex sets that
  are either disjoint, or one is contained in a single non-root atom of the other. In particular,
  distinct polygon components have distinct vertex sets (`polygon_vertexSet_injective`).
* `constructedCuts P η hη`: the cut family built by the procedure of `polygons.tex:1062–1063`.
* `laminar_constructedCuts`: proof that `constructedCuts P η hη` is laminar.
* `isOptInterval_of_mem_constructedCuts`: every cut in `constructedCuts P η hη` is a contiguous
  `OPT`-interval (first part of Observation 4.35).
* `isNearMinCut_of_mem_constructedCuts`: for `14 η ≤ ε_η`, every cut in `constructedCuts P η hη`
  is an `ε_η`-near min cut of `(V, P.E, P.x)` (using Lemmas 4.16 and 4.19).
* `children_polygon_vertexSet`: for every polygon `poly`, the children of `poly.vertexSet` in
  `constructedCuts P η hη` are precisely its non-root atoms `a₁, …, a_{m-1}`.
-/

namespace MetricTSP

open Finset

@[expose] public section

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The connected component of `A` in the crossing graph on `P.cutsCrossedAtMostOnce η`. -/
noncomputable def compOf (P : PolygonSetting V) (η : ℝ) (A : Finset V) : Finset (Finset V) :=
  letI := Classical.decPred fun B : Finset V =>
    CrossingReachable (P.cutsCrossedAtMostOnce η) A B
  (P.cutsCrossedAtMostOnce η).filter fun B =>
    CrossingReachable (P.cutsCrossedAtMostOnce η) A B

/-- All connected components of the crossing graph on `P.cutsCrossedAtMostOnce η`. -/
noncomputable def crossingComponents (P : PolygonSetting V) (η : ℝ) :
    Finset (Finset (Finset V)) :=
  (P.cutsCrossedAtMostOnce η).image (compOf P η)

/-- All connected components of size at least `2` (the polygon components). -/
noncomputable def polygonComponents (P : PolygonSetting V) (η : ℝ) :
    Finset (Finset (Finset V)) :=
  (crossingComponents P η).filter fun 𝒞 => 2 ≤ 𝒞.card

end -- @[expose] public section

public section

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ### Transitivity and component properties of `CrossingReachable` -/

theorem CrossingReachable.trans {ℱ : Finset (Finset V)} {A B C : Finset V}
    (h1 : CrossingReachable ℱ A B) (h2 : CrossingReachable ℱ B C) :
    CrossingReachable ℱ A C := by
  rcases h1 with ⟨L₁, ⟨hne₁, hmem₁, hch₁⟩, hhead₁, hlast₁⟩
  rcases h2 with ⟨L₂, ⟨hne₂, hmem₂, hch₂⟩, hhead₂, hlast₂⟩
  cases L₂ with
  | nil => exact absurd rfl hne₂
  | cons b t₂ =>
    simp only [List.head?_cons, Option.some.injEq] at hhead₂
    subst hhead₂
    cases t₂ with
    | nil =>
      simp only [List.getLast?_singleton, Option.some.injEq] at hlast₂
      subst hlast₂
      exact ⟨L₁, ⟨hne₁, hmem₁, hch₁⟩, hhead₁, hlast₁⟩
    | cons d rest =>
      refine ⟨L₁ ++ d :: rest, ⟨List.append_ne_nil_of_left_ne_nil hne₁ _, ?_, ?_⟩, ?_, ?_⟩
      · intro X hX
        rcases List.mem_append.mp hX with h | h
        · exact hmem₁ X h
        · exact hmem₂ X (List.mem_cons_of_mem _ h)
      · rw [List.isChain_append]
        refine ⟨hch₁, hch₂.tail, fun x hx y hy => ?_⟩
        have hxb : x = b := Option.some.inj (hx.symm.trans hlast₁)
        have hyd : y = d := Option.some.inj (hy.symm.trans rfl)
        rw [hxb, hyd]
        exact (List.isChain_cons_cons.mp hch₂).1
      · rw [List.head?_append_of_ne_nil _ hne₁]; exact hhead₁
      · rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]
        simpa using hlast₂

theorem CrossingReachable.of_crosses {ℱ : Finset (Finset V)} {A B : Finset V}
    (hA : A ∈ ℱ) (hB : B ∈ ℱ) (hcross : Crosses A B) : CrossingReachable ℱ A B :=
  ⟨[A, B], ⟨List.cons_ne_nil _ _,
    fun X hX => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hX
                   rcases hX with rfl | rfl <;> assumption,
    List.isChain_pair.mpr hcross⟩, rfl, rfl⟩

theorem mem_compOf {P : PolygonSetting V} {η : ℝ} {A B : Finset V} :
    B ∈ compOf P η A ↔
      B ∈ P.cutsCrossedAtMostOnce η ∧ CrossingReachable (P.cutsCrossedAtMostOnce η) A B := by
  simp [compOf]

theorem isCrossingComponent_compOf {P : PolygonSetting V} {η : ℝ} {A : Finset V}
    (hA : A ∈ P.cutsCrossedAtMostOnce η) :
    IsCrossingComponent P η (compOf P η A) := by
  refine ⟨⟨A, mem_compOf.mpr ⟨hA, CrossingReachable.refl hA⟩⟩,
    fun _ hB => (mem_compOf.mp hB).1, ?_, ?_⟩
  · intro X hX Y hY
    have hAX : CrossingReachable (P.cutsCrossedAtMostOnce η) A X := (mem_compOf.mp hX).2
    have hAY : CrossingReachable (P.cutsCrossedAtMostOnce η) A Y := (mem_compOf.mp hY).2
    rcases hAX.symm.trans hAY with ⟨L, ⟨hne, hmem, hch⟩, hhead, hlast⟩
    refine ⟨L, ⟨hne, fun Z hZ => ?_, hch⟩, hhead, hlast⟩
    -- Every vertex `Z` along `L` is reachable from `X`, hence from `A`
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hZ
    have hXZ : CrossingReachable (P.cutsCrossedAtMostOnce η) X (L[i]'hi) := by
      refine ⟨L.take (i + 1), ⟨by simp [hne], fun W hW => hmem W (List.mem_of_mem_take hW),
        hch.take (i + 1)⟩, ?_, ?_⟩
      · rw [List.head?_take]; simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
        exact hhead
      · rw [List.getLast?_eq_some_getLast (by simp [hne]), List.getLast_eq_getElem]
        congr 1
        simp only [List.length_take, Nat.min_eq_left (Nat.succ_le_of_lt hi), List.getElem_take]
        rfl
    exact mem_compOf.mpr ⟨hmem _ (List.getElem_mem _), hAX.trans hXZ⟩
  · intro X hX Y hY hcross
    have hAX := (mem_compOf.mp hX).2
    have hXmem := (mem_compOf.mp hX).1
    exact mem_compOf.mpr ⟨hY, hAX.trans (CrossingReachable.of_crosses hXmem hY hcross)⟩

theorem compOf_eq_of_isCrossingComponent {P : PolygonSetting V} {η : ℝ} {𝒞 : Finset (Finset V)}
    (h𝒞 : IsCrossingComponent P η 𝒞) {A : Finset V} (hA : A ∈ 𝒞) :
    compOf P η A = 𝒞 := by
  ext B
  rw [mem_compOf]
  constructor
  · rintro ⟨_, L, ⟨hne, hmem, hch⟩, hhead, hlast⟩
    have hstep : ∀ k (hk : k < L.length), L[k]'hk ∈ 𝒞 := by
      intro k
      induction k with
      | zero =>
        intro hk
        have h0 : L[0]'hk = A := by
          cases L with
          | nil => exact absurd rfl hne
          | cons x xs => simp at hhead; exact hhead
        rwa [h0]
      | succ k ih =>
        intro hk
        have hprev := ih (by omega)
        have hcross := List.isChain_iff_getElem.mp hch k (by omega)
        exact h𝒞.2.2.2 _ hprev _ (hmem _ (List.getElem_mem _)) hcross
    have hlen : 0 < L.length := List.length_pos_of_ne_nil hne
    have hlast_eq : L[L.length - 1]'(by omega) = B := by
      rw [List.getLast?_eq_some_getLast hne] at hlast
      have := Option.some.inj hlast
      rwa [List.getLast_eq_getElem] at this
    rw [← hlast_eq]
    exact hstep (L.length - 1) (by omega)
  · intro hB
    obtain ⟨L, ⟨hne, hmem, hch⟩, hhead, hlast⟩ := h𝒞.2.2.1 A hA B hB
    exact ⟨h𝒞.2.1 hB, L, ⟨hne, fun X hX => h𝒞.2.1 (hmem X hX), hch⟩, hhead, hlast⟩

theorem isCrossingComponent_iff_mem_crossingComponents {P : PolygonSetting V} {η : ℝ}
    {𝒞 : Finset (Finset V)} :
    IsCrossingComponent P η 𝒞 ↔ 𝒞 ∈ crossingComponents P η := by
  constructor
  · intro h𝒞
    obtain ⟨A, hA⟩ := h𝒞.1
    exact mem_image.mpr ⟨A, h𝒞.2.1 hA, compOf_eq_of_isCrossingComponent h𝒞 hA⟩
  · intro hmem
    rcases mem_image.mp hmem with ⟨A, hA, rfl⟩
    exact isCrossingComponent_compOf hA

theorem not_crosses_of_not_mem_component {P : PolygonSetting V} {η : ℝ} {𝒞 : Finset (Finset V)}
    (h𝒞 : IsCrossingComponent P η 𝒞) {A B : Finset V}
    (hA : A ∈ 𝒞) (hB : B ∈ P.cutsCrossedAtMostOnce η) (hBnot : B ∉ 𝒞) :
    ¬ Crosses A B :=
  fun hcross => hBnot (h𝒞.2.2.2 A hA B hB hcross)

/-- Convert a component in `polygonComponents P η` to a `Polygon P η`. -/
@[expose] noncomputable def polygonOfComp (P : PolygonSetting V) (η : ℝ) (hη : η < 1)
    (𝒞 : Finset (Finset V)) (h𝒞 : 𝒞 ∈ polygonComponents P η) : Polygon P η where
  C := 𝒞
  hη := hη
  isComp := isCrossingComponent_iff_mem_crossingComponents.mpr (mem_filter.mp h𝒞).1
  two_le_card := (mem_filter.mp h𝒞).2

/-! ### Singletons and the root `V \ {u₀, v₀}` are uncrossed `η`-near min cuts of `z` -/

theorem singleton_mem_cutsCrossedAtMostOnce {P : PolygonSetting V} {η : ℝ} (hη0 : 0 ≤ η)
    {v : V} (hu : v ≠ P.u₀) (hv : v ≠ P.v₀) :
    ({v} : Finset V) ∈ P.cutsCrossedAtMostOnce η := by
  have h3 := P.three_le_card
  have hpos_ge : 1 ≤ (P.pos v).val := by
    by_contra h0
    have hv0 : (P.pos v).val = 0 := by omega
    have : P.pos v = P.pos P.u₀ := Fin.ext (by rw [hv0, P.pos_u₀])
    exact hu (P.pos.injective this)
  have hpos_lt : (P.pos v).val < Fintype.card V - 1 := by
    have hlt := (P.pos v).isLt
    by_contra hge
    have hv1 : (P.pos v).val = Fintype.card V - 1 := by omega
    have : P.pos v = P.pos P.v₀ := Fin.ext (by rw [hv1, P.pos_v₀])
    exact hv (P.pos.injective this)
  have hEq_int : ({v} : Finset V) = P.interval (P.pos v).val ((P.pos v).val + 1) := by
    ext w
    rw [mem_singleton, P.mem_interval]
    constructor
    · rintro rfl; omega
    · intro h
      exact P.pos.injective (Fin.ext (by omega))
  have hopt2 : (cut P.Eopt ({v} : Finset V)).card = 2 := by
    rw [hEq_int]
    exact P.card_cut_Eopt_interval hpos_ge (by omega) (by omega)
  have hx2 : ∑ e ∈ cut P.E ({v} : Finset V), P.x e = 2 := by
    rw [P.sum_cut_E_eq_completeEdges (by simp [hu.symm]) (by simp [hv.symm])]
    exact P.hx₀.1 v
  rw [mem_cutsCrossedAtMostOnce]
  refine ⟨⟨singleton_nonempty v, by simp [hu.symm], by simp [hv.symm], ?_⟩, ?_⟩
  · unfold IsNearMinCut
    rw [P.sum_cut_z_eq, hx2, hopt2]
    norm_num
    linarith
  · rintro ⟨⟨S', _, hcr, _⟩, _⟩
    obtain ⟨a, ha⟩ := hcr.1
    obtain ⟨b, hb⟩ := hcr.2.2.1
    have ha' : a = v := mem_singleton.mp (mem_inter.mp ha).2
    have hb' : b = v := mem_singleton.mp (mem_sdiff.mp hb).1
    exact (mem_sdiff.mp hb).2 (hb' ▸ ha' ▸ (mem_inter.mp ha).1)

theorem compOf_singleton {P : PolygonSetting V} {η : ℝ} (hη0 : 0 ≤ η)
    {v : V} (hu : v ≠ P.u₀) (hv : v ≠ P.v₀) :
    compOf P η {v} = {{v}} := by
  have hmem := singleton_mem_cutsCrossedAtMostOnce hη0 hu hv
  have hcomp : IsCrossingComponent P η ({{v}} : Finset (Finset V)) := by
    refine ⟨singleton_nonempty _, singleton_subset_iff.mpr hmem, ?_, ?_⟩
    · intro A hA B hB
      rw [mem_singleton.mp hA, mem_singleton.mp hB]
      exact CrossingReachable.refl (mem_singleton_self _)
    · intro A hA B _ hcross
      rw [mem_singleton.mp hA] at hcross
      obtain ⟨a, ha⟩ := hcross.1
      obtain ⟨b, hb⟩ := hcross.2.1
      have ha' : a = v := mem_singleton.mp (mem_inter.mp ha).1
      have hb' : b = v := mem_singleton.mp (mem_sdiff.mp hb).1
      exact absurd (hb' ▸ ha' ▸ (mem_inter.mp ha).2) (mem_sdiff.mp hb).2
  exact compOf_eq_of_isCrossingComponent hcomp (mem_singleton_self _)

private theorem sum_cut_E_root (P : PolygonSetting V) :
    ∑ e ∈ cut P.E (univ \ {P.u₀, P.v₀}), P.x e = 2 := by
  have hcompl : (univ \ ({P.u₀, P.v₀} : Finset V)) = ({P.u₀, P.v₀} : Finset V)ᶜ := by
    ext v; simp
  have hu₀_sum : ∑ e ∈ cut P.E {P.u₀}, P.x e = 1 := by
    have hdeg := P.hx₀.1 P.u₀
    have he0_mem : P.e₀ ∈ cut (completeEdges V) {P.u₀} := by
      rw [PolygonSetting.e₀, mem_cut]
      exact ⟨mem_filter.mpr ⟨mem_univ _, P.e₀_not_isDiag⟩,
        Or.inl ⟨mem_singleton_self _, fun h => P.u₀_ne_v₀ (mem_singleton.mp h).symm⟩⟩
    have hsub : cut P.E {P.u₀} ⊆ (cut (completeEdges V) {P.u₀}).erase P.e₀ := by
      intro e he
      rw [mem_erase]
      refine ⟨(P.mem_E.mp (cut_subset _ _ he)).2.2, ?_⟩
      induction e using Sym2.ind with | _ a b =>
        rw [mem_cut] at he ⊢
        exact ⟨mem_filter.mpr ⟨mem_univ _, P.E_not_isDiag _ he.1⟩, he.2⟩
    have hsum_erase : ∑ e ∈ (cut (completeEdges V) {P.u₀}).erase P.e₀, P.x₀ e =
        ∑ e ∈ cut P.E {P.u₀}, P.x e := by
      rw [← sum_subset hsub]
      · refine sum_congr rfl fun _ he => (P.x_eq_x₀_of_mem_E (cut_subset _ _ he)).symm
      · intro e he hnot
        rw [mem_erase] at he
        induction e using Sym2.ind with | _ a b =>
          rw [mem_cut] at he hnot
          have hnd : ¬ (s(a, b) : Sym2 V).IsDiag := (mem_filter.mp he.2.1).2
          by_contra h0
          exact hnot ⟨P.mem_E.mpr ⟨hnd, h0, he.1⟩, he.2.2⟩
    have hadd := add_sum_erase (cut (completeEdges V) {P.u₀}) P.x₀ he0_mem
    rw [hdeg, hsum_erase, PolygonSetting.e₀, P.hx₀_e₀] at hadd
    linarith
  have hv₀_sum : ∑ e ∈ cut P.E {P.v₀}, P.x e = 1 := by
    have hdeg := P.hx₀.1 P.v₀
    have he0_mem : P.e₀ ∈ cut (completeEdges V) {P.v₀} := by
      rw [PolygonSetting.e₀, mem_cut]
      exact ⟨mem_filter.mpr ⟨mem_univ _, P.e₀_not_isDiag⟩,
        Or.inr ⟨mem_singleton_self _, fun h => P.u₀_ne_v₀ (mem_singleton.mp h)⟩⟩
    have hsub : cut P.E {P.v₀} ⊆ (cut (completeEdges V) {P.v₀}).erase P.e₀ := by
      intro e he
      rw [mem_erase]
      refine ⟨(P.mem_E.mp (cut_subset _ _ he)).2.2, ?_⟩
      induction e using Sym2.ind with | _ a b =>
        rw [mem_cut] at he ⊢
        exact ⟨mem_filter.mpr ⟨mem_univ _, P.E_not_isDiag _ he.1⟩, he.2⟩
    have hsum_erase : ∑ e ∈ (cut (completeEdges V) {P.v₀}).erase P.e₀, P.x₀ e =
        ∑ e ∈ cut P.E {P.v₀}, P.x e := by
      rw [← sum_subset hsub]
      · refine sum_congr rfl fun _ he => (P.x_eq_x₀_of_mem_E (cut_subset _ _ he)).symm
      · intro e he hnot
        rw [mem_erase] at he
        induction e using Sym2.ind with | _ a b =>
          rw [mem_cut] at he hnot
          have hnd : ¬ (s(a, b) : Sym2 V).IsDiag := (mem_filter.mp he.2.1).2
          by_contra h0
          exact hnot ⟨P.mem_E.mpr ⟨hnd, h0, he.1⟩, he.2.2⟩
    have hadd := add_sum_erase (cut (completeEdges V) {P.v₀}) P.x₀ he0_mem
    rw [hdeg, hsum_erase, PolygonSetting.e₀, P.hx₀_e₀] at hadd
    linarith
  have hdisj : Disjoint ({P.u₀} : Finset V) {P.v₀} := disjoint_singleton.mpr P.u₀_ne_v₀
  have hpair : ({P.u₀} : Finset V) ∪ {P.v₀} = {P.u₀, P.v₀} := by ext v; simp
  have hEB0 : edgesBetween P.E {P.u₀} {P.v₀} = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro e he
    induction e using Sym2.ind with | _ a b =>
      rcases mem_edgesBetween.mp he with ⟨heE, ⟨ha, hb⟩ | ⟨hb, ha⟩⟩
      · rw [mem_singleton.mp ha, mem_singleton.mp hb] at heE
        exact P.e₀_not_mem_E heE
      · rw [mem_singleton.mp ha, mem_singleton.mp hb, Sym2.eq_swap] at heE
        exact P.e₀_not_mem_E heE
  have hid := sum_cut_add_of_disjoint P.E P.x hdisj
  rw [hpair, hEB0, sum_empty, mul_zero, add_zero, hu₀_sum, hv₀_sum] at hid
  rw [hcompl, cut_compl]
  linarith

theorem root_mem_cutsCrossedAtMostOnce {P : PolygonSetting V} {η : ℝ} (hη0 : 0 ≤ η) :
    (univ \ {P.u₀, P.v₀} : Finset V) ∈ P.cutsCrossedAtMostOnce η := by
  have h3 := P.three_le_card
  have hEq_int : (univ \ {P.u₀, P.v₀} : Finset V) = P.interval 1 (Fintype.card V - 1) := by
    ext v
    simp only [mem_sdiff, mem_univ, true_and, mem_insert, mem_singleton, not_or, P.mem_interval]
    constructor
    · rintro ⟨hu, hv⟩
      have hlt := (P.pos v).isLt
      have hne0 : (P.pos v).val ≠ 0 := fun h0 => hu (P.pos.injective (Fin.ext (by rw [h0, P.pos_u₀])))
      have hne1 : (P.pos v).val ≠ Fintype.card V - 1 :=
        fun h1 => hv (P.pos.injective (Fin.ext (by rw [h1, P.pos_v₀])))
      omega
    · rintro ⟨h1, h2⟩
      exact ⟨fun h => by rw [h, P.pos_u₀] at h1; omega,
             fun h => by rw [h, P.pos_v₀] at h2; omega⟩
  have hopt2 : (cut P.Eopt (univ \ {P.u₀, P.v₀} : Finset V)).card = 2 := by
    rw [hEq_int]
    exact P.card_cut_Eopt_interval (le_refl 1) (by omega) (le_refl _)
  have hx2 := sum_cut_E_root P
  have hne : (univ \ {P.u₀, P.v₀} : Finset V).Nonempty := by
    rw [hEq_int]
    exact P.interval_nonempty (by omega) (by omega)
  rw [mem_cutsCrossedAtMostOnce]
  refine ⟨⟨hne, by simp, by simp, ?_⟩, ?_⟩
  · unfold IsNearMinCut
    rw [P.sum_cut_z_eq, hx2, hopt2]
    norm_num
    linarith
  · rintro ⟨⟨S', hS'Z, hcr, _⟩, _⟩
    obtain ⟨x, hx⟩ := hcr.2.1
    simp only [mem_sdiff, mem_univ, true_and, mem_insert, mem_singleton, not_or, not_and_or,
      not_not] at hx
    rcases hx.2 with rfl | rfl
    · exact hS'Z.2.1 hx.1
    · exact hS'Z.2.2.1 hx.1

theorem compOf_root {P : PolygonSetting V} {η : ℝ} (hη0 : 0 ≤ η) :
    compOf P η (univ \ {P.u₀, P.v₀}) = {univ \ {P.u₀, P.v₀}} := by
  have hmem := root_mem_cutsCrossedAtMostOnce (P := P) hη0
  have hcomp : IsCrossingComponent P η ({univ \ {P.u₀, P.v₀}} : Finset (Finset V)) := by
    refine ⟨singleton_nonempty _, singleton_subset_iff.mpr hmem, ?_, ?_⟩
    · intro A hA B hB
      rw [mem_singleton.mp hA, mem_singleton.mp hB]
      exact CrossingReachable.refl (mem_singleton_self _)
    · intro A hA B hB hcross
      rw [mem_singleton.mp hA] at hcross
      have hBZ := (mem_cutsCrossedAtMostOnce.mp hB).1
      obtain ⟨x, hx⟩ := hcross.2.2.1
      simp only [mem_sdiff, mem_univ, true_and, mem_insert, mem_singleton, not_or, not_and_or,
        not_not] at hx
      rcases hx.2 with rfl | rfl
      · exact absurd hx.1 hBZ.2.1
      · exact absurd hx.1 hBZ.2.2.1
  exact compOf_eq_of_isCrossingComponent hcomp (mem_singleton_self _)

/-! ### Claim A (`cut_vs_polygon`) and Component Trichotomy (`polygon_trichotomy`) -/

private theorem laminar_pair_of_not_crosses {P : PolygonSetting V} {A B : Finset V}
    (hA : P.IsOptInterval A) (hB : P.IsOptInterval B) (hnc : ¬ Crosses A B) :
    A ⊆ B ∨ B ⊆ A ∨ Disjoint A B := by
  rcases hA with ⟨a, b, ha, hab, hb, rfl⟩
  rcases hB with ⟨c, d, hc, hcd, hd, rfl⟩
  rw [P.interval_subset_iff hab (by omega), P.interval_subset_iff hcd (by omega),
    P.interval_disjoint_iff (by omega)]
  by_contra h
  push Not at h
  exact hnc ((P.interval_crosses_iff ha hab hb hc hcd hd).mpr (by omega))

/-- **Claim A**: any cut `S ∈ P.cutsCrossedAtMostOnce η` outside a polygon component `poly.C` is
either disjoint from `poly.vertexSet`, contains `poly.vertexSet`, or is contained in a single
non-root atom `poly.atom i`. -/
theorem cut_vs_polygon {P : PolygonSetting V} {η : ℝ} (poly : Polygon P η)
    {S : Finset V} (hS : S ∈ P.cutsCrossedAtMostOnce η) (hSnot : S ∉ poly.C) :
    Disjoint S poly.vertexSet ∨ poly.vertexSet ⊆ S ∨
      ∃ i, 1 ≤ i ∧ i < poly.m ∧ S ⊆ poly.atom i := by
  have hSZ : P.IsZNearMinCut η S := (mem_cutsCrossedAtMostOnce.mp hS).1
  have hSI : P.IsOptInterval S := P.isOptInterval_of_isZNearMinCut poly.hη hSZ
  have hlam : ∀ A ∈ poly.C, A ⊆ S ∨ S ⊆ A ∨ Disjoint S A := fun A hA =>
    (laminar_pair_of_not_crosses (poly.mem_isOptInterval hA) hSI
      (not_crosses_of_not_mem_component poly.isComp hA hS hSnot)).imp_right
      (Or.imp_right fun h => h.symm)
  -- Key propagation: if any `A ∈ poly.C` has `A ⊆ S`, then every `B ∈ poly.C` has `B ⊆ S`.
  have hprop : ∀ A ∈ poly.C, A ⊆ S → ∀ B ∈ poly.C, B ⊆ S := by
    intro A hA hAS B hB
    obtain ⟨L, hL, hhead, hlast⟩ := poly.isComp.2.2.1 A hA B hB
    have hstep : ∀ k (hk : k < L.length), L[k]'hk ⊆ S := by
      intro k
      induction k with
      | zero =>
        intro hk
        have h0 : L[0]'hk = A := by convert hL.head_eq hhead using 2
        rwa [h0]
      | succ k ih =>
        intro hk
        have hprev_sub : L[k]'(by omega) ⊆ S := ih (by omega)
        have hcross : Crosses (L[k]'(by omega)) (L[k + 1]'hk) := hL.getElem_crosses (by omega)
        have hCnext : L[k + 1]'hk ∈ poly.C := hL.2.1 _ (List.getElem_mem _)
        rcases hlam _ hCnext with hsub | hsup | hdisj
        · exact hsub
        · obtain ⟨x, hx⟩ := hcross.2.1
          exact absurd (hsup (hprev_sub (mem_sdiff.mp hx).1)) (mem_sdiff.mp hx).2
        · obtain ⟨x, hx⟩ := hcross.1
          exact absurd (mem_inter.mp hx).2
            (Finset.disjoint_left.mp hdisj (hprev_sub (mem_inter.mp hx).1))
    have hlen : 0 < L.length := List.length_pos_of_ne_nil hL.1
    rw [← hL.last_eq hlast]
    exact hstep (L.length - 1) (by omega)
  by_cases hdisj : Disjoint S poly.vertexSet
  · exact Or.inl hdisj
  · by_cases hsup : poly.vertexSet ⊆ S
    · exact Or.inr (Or.inl hsup)
    · right; right
      have hno_sub : ∀ A ∈ poly.C, ¬ A ⊆ S := by
        intro A hA hAS
        apply hsup
        rw [Polygon.vertexSet, ← poly.biUnion_C_eq_nonroot_atoms]
        intro v hv
        rcases mem_biUnion.mp hv with ⟨B, hB, hvB⟩
        exact hprop A hA hAS B hB hvB
      rw [Finset.not_disjoint_iff] at hdisj
      obtain ⟨x, hxS, hxV⟩ := hdisj
      rcases mem_biUnion.mp hxV with ⟨i, hi, hxi⟩
      rcases mem_Ico.mp hi with ⟨hi1, him⟩
      refine ⟨i, hi1, him, fun y hyS => ?_⟩
      have hagree : ∀ A ∈ poly.C, x ∈ A ↔ y ∈ A := by
        intro A hA
        rcases hlam A hA with hAS | hSA | hdisjA
        · exact absurd hAS (hno_sub A hA)
        · exact ⟨fun _ => hSA hyS, fun _ => hSA hxS⟩
        · exact ⟨fun hxA => absurd hxA (Finset.disjoint_left.mp hdisjA hxS),
                 fun hyA => absurd hyA (Finset.disjoint_left.mp hdisjA hyS)⟩
      obtain ⟨j, hj, hxj, hyj⟩ := (poly.atom_coarsest_partition x y).mp hagree
      have hij : i = j := by
        by_contra hne
        exact Finset.disjoint_left.mp (poly.atom_disjoint him hj hne) hxi hxj
      rwa [hij]

/-- **Component trichotomy**: for any two distinct polygon components `poly₁, poly₂`, their vertex
sets are either disjoint, or one is contained in a single non-root atom of the other. -/
theorem polygon_trichotomy {P : PolygonSetting V} {η : ℝ}
    (poly₁ poly₂ : Polygon P η) (hne : poly₁.C ≠ poly₂.C) :
    Disjoint poly₁.vertexSet poly₂.vertexSet ∨
    (∃ j, 1 ≤ j ∧ j < poly₂.m ∧ poly₁.vertexSet ⊆ poly₂.atom j) ∨
    (∃ i, 1 ≤ i ∧ i < poly₁.m ∧ poly₂.vertexSet ⊆ poly₁.atom i) := by
  have hdisjC : Disjoint poly₁.C poly₂.C := by
    rw [Finset.disjoint_left]
    intro A hA1 hA2
    have h1 := compOf_eq_of_isCrossingComponent poly₁.isComp hA1
    have h2 := compOf_eq_of_isCrossingComponent poly₂.isComp hA2
    exact hne (h1.symm.trans h2)
  -- Helper: if some `A ∈ poly₁.C` sits inside `poly₂.atom j`, then all of `poly₁.vertexSet` does.
  have hprop_atom : ∀ (p₁ p₂ : Polygon P η), Disjoint p₁.C p₂.C →
      (∃ A ∈ p₁.C, ∃ j, 1 ≤ j ∧ j < p₂.m ∧ A ⊆ p₂.atom j) →
      ∃ j, 1 ≤ j ∧ j < p₂.m ∧ p₁.vertexSet ⊆ p₂.atom j := by
    intro p₁ p₂ hd ⟨A, hA, j, hj1, hjm, hAj⟩
    refine ⟨j, hj1, hjm, ?_⟩
    rw [Polygon.vertexSet, ← p₁.biUnion_C_eq_nonroot_atoms]
    intro v hv
    rcases mem_biUnion.mp hv with ⟨B, hB, hvB⟩
    obtain ⟨L, hL, hhead, hlast⟩ := p₁.isComp.2.2.1 A hA B hB
    have hstep : ∀ k (hk : k < L.length), L[k]'hk ⊆ p₂.atom j := by
      intro k
      induction k with
      | zero =>
        intro hk
        have h0 : L[0]'hk = A := by convert hL.head_eq hhead using 2
        rwa [h0]
      | succ k ih =>
        intro hk
        have hprev_sub : L[k]'(by omega) ⊆ p₂.atom j := ih (by omega)
        have hcross : Crosses (L[k]'(by omega)) (L[k + 1]'hk) := hL.getElem_crosses (by omega)
        have hCnext : L[k + 1]'hk ∈ p₁.C := hL.2.1 _ (List.getElem_mem _)
        have hnot2 : L[k + 1]'hk ∉ p₂.C := Finset.disjoint_left.mp hd hCnext
        rcases cut_vs_polygon p₂ (p₁.isComp.2.1 hCnext) hnot2 with hdisj2 | hsup2 | ⟨j', _, hj'm, hsub2⟩
        · obtain ⟨x, hx⟩ := hcross.1
          have hxV : x ∈ p₂.vertexSet :=
            mem_biUnion.mpr ⟨j, mem_Ico.mpr ⟨hj1, hjm⟩, hprev_sub (mem_inter.mp hx).1⟩
          exact absurd hxV (Finset.disjoint_left.mp hdisj2 (mem_inter.mp hx).2)
        · obtain ⟨x, hx⟩ := hcross.2.1
          have hxV : x ∈ p₂.vertexSet :=
            mem_biUnion.mpr ⟨j, mem_Ico.mpr ⟨hj1, hjm⟩, hprev_sub (mem_sdiff.mp hx).1⟩
          exact absurd (hsup2 hxV) (mem_sdiff.mp hx).2
        · obtain ⟨x, hx⟩ := hcross.1
          have hjj' : j = j' := by
            by_contra hneq
            exact Finset.disjoint_left.mp (p₂.atom_disjoint hjm hj'm hneq)
              (hprev_sub (mem_inter.mp hx).1) (hsub2 (mem_inter.mp hx).2)
          rwa [hjj']
    have hlen : 0 < L.length := List.length_pos_of_ne_nil hL.1
    rw [← hL.last_eq hlast] at hvB
    exact hstep (L.length - 1) (by omega) hvB
  by_cases hex1 : ∃ A ∈ poly₁.C, ∃ j, 1 ≤ j ∧ j < poly₂.m ∧ A ⊆ poly₂.atom j
  · exact Or.inr (Or.inl (hprop_atom poly₁ poly₂ hdisjC hex1))
  · by_cases hex_sup : ∃ A ∈ poly₁.C, poly₂.vertexSet ⊆ A
    · obtain ⟨A, hA, hsup⟩ := hex_sup
      obtain ⟨B, hB⟩ := poly₂.isComp.1
      have hBsubA : B ⊆ A := by
        intro v hv
        apply hsup
        rw [Polygon.vertexSet, ← poly₂.biUnion_C_eq_nonroot_atoms]
        exact mem_biUnion.mpr ⟨B, hB, hv⟩
      have hA_ss : A ⊂ poly₁.vertexSet := by
        refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, fun hEq => ?_⟩
        · intro v hv
          rw [Polygon.vertexSet, ← poly₁.biUnion_C_eq_nonroot_atoms]
          exact mem_biUnion.mpr ⟨A, hA, hv⟩
        · obtain ⟨A', hA', hcross⟩ := poly₁.exists_crossing_in_C hA
          obtain ⟨x, hx⟩ := hcross.2.1
          have hxV : x ∈ poly₁.vertexSet := by
            rw [Polygon.vertexSet, ← poly₁.biUnion_C_eq_nonroot_atoms]
            exact mem_biUnion.mpr ⟨A', hA', (mem_sdiff.mp hx).1⟩
          exact (mem_sdiff.mp hx).2 (hEq ▸ hxV)
      have hBnot1 : B ∉ poly₁.C := Finset.disjoint_right.mp hdisjC hB
      rcases cut_vs_polygon poly₁ (poly₂.isComp.2.1 hB) hBnot1 with hdisj1 | hsup1 | ⟨i, hi1, him, hBi⟩
      · obtain ⟨x, hx⟩ := poly₂.mem_nonempty hB
        exact absurd (hA_ss.subset (hBsubA hx)) (Finset.disjoint_left.mp hdisj1 hx)
      · exact absurd (hsup1.trans hBsubA) hA_ss.not_subset
      · exact Or.inr (Or.inr (hprop_atom poly₂ poly₁ hdisjC.symm ⟨B, hB, i, hi1, him, hBi⟩))
    · left
      rw [Polygon.vertexSet, ← poly₁.biUnion_C_eq_nonroot_atoms, disjoint_biUnion_left]
      intro A hA
      have hAnot2 : A ∉ poly₂.C := Finset.disjoint_left.mp hdisjC hA
      rcases cut_vs_polygon poly₂ (poly₁.isComp.2.1 hA) hAnot2 with hdisj2 | hsup2 | hsub2
      · exact hdisj2
      · exact absurd ⟨A, hA, hsup2⟩ hex_sup
      · exact absurd ⟨A, hA, hsub2⟩ hex1

/-- Distinct polygon components have distinct vertex sets. -/
theorem polygon_vertexSet_injective {P : PolygonSetting V} {η : ℝ}
    (poly₁ poly₂ : Polygon P η) (hEq : poly₁.vertexSet = poly₂.vertexSet) :
    poly₁.C = poly₂.C := by
  by_contra hne
  rcases polygon_trichotomy poly₁ poly₂ hne with hdisj | ⟨j, hj1, hjm, hsub⟩ | ⟨i, hi1, him, hsub⟩
  · obtain ⟨v, hv⟩ := poly₁.vertexSet_nonempty
    exact Finset.disjoint_left.mp hdisj hv (hEq ▸ hv)
  · have hm2 := poly₂.four_le_m
    let k := if j = 1 then 2 else 1
    have hk1 : 1 ≤ k := by dsimp [k]; split_ifs <;> omega
    have hkm : k < poly₂.m := by dsimp [k]; split_ifs <;> omega
    have hkj : k ≠ j := by dsimp [k]; split_ifs <;> omega
    obtain ⟨v, hv⟩ := poly₂.atom_nonempty hkm
    have hvV : v ∈ poly₁.vertexSet := by
      rw [hEq]
      exact mem_biUnion.mpr ⟨k, mem_Ico.mpr ⟨hk1, hkm⟩, hv⟩
    exact Finset.disjoint_left.mp (poly₂.atom_disjoint hkm hjm hkj) hv (hsub hvV)
  · have hm1 := poly₁.four_le_m
    let k := if i = 1 then 2 else 1
    have hk1 : 1 ≤ k := by dsimp [k]; split_ifs <;> omega
    have hkm : k < poly₁.m := by dsimp [k]; split_ifs <;> omega
    have hki : k ≠ i := by dsimp [k]; split_ifs <;> omega
    obtain ⟨v, hv⟩ := poly₁.atom_nonempty hkm
    have hvV : v ∈ poly₂.vertexSet := by
      rw [← hEq]
      exact mem_biUnion.mpr ⟨k, mem_Ico.mpr ⟨hk1, hkm⟩, hv⟩
    exact Finset.disjoint_left.mp (poly₁.atom_disjoint hkm him hki) hv (hsub hvV)

/-! ### The constructed cut family `constructedCuts` and its laminarity -/

/-- The family of cuts constructed by the procedure of `polygons.tex:1062–1063`:
every cut in a singleton component, together with `poly.vertexSet` and all non-root atoms
`a₁, …, a_{m-1}` of every polygon component `poly`. -/
@[expose] noncomputable def constructedCuts (P : PolygonSetting V) (η : ℝ) (hη : η < 1) :
    Finset (Finset V) :=
  ((P.cutsCrossedAtMostOnce η).filter fun S => (compOf P η S).card = 1) ∪
  (polygonComponents P η).attach.biUnion fun ⟨𝒞, h𝒞⟩ =>
    let poly := polygonOfComp P η hη 𝒞 h𝒞
    insert poly.vertexSet ((Finset.Ico 1 poly.m).image poly.atom)

theorem mem_constructedCuts_iff {P : PolygonSetting V} {η : ℝ} (hη : η < 1) {S : Finset V} :
    S ∈ constructedCuts P η hη ↔
      (S ∈ P.cutsCrossedAtMostOnce η ∧ (compOf P η S).card = 1) ∨
      (∃ poly : Polygon P η, S = poly.vertexSet) ∨
      (∃ poly : Polygon P η, ∃ i, 1 ≤ i ∧ i < poly.m ∧ S = poly.atom i) := by
  unfold constructedCuts
  simp only [mem_union, mem_filter, mem_biUnion, mem_attach, true_and, Subtype.exists,
    mem_insert, mem_image, mem_Ico]
  constructor
  · rintro (h | ⟨𝒞, h𝒞, hS⟩)
    · exact Or.inl h
    · rcases hS with rfl | ⟨i, ⟨hi1, him⟩, rfl⟩
      · exact Or.inr (Or.inl ⟨polygonOfComp P η hη 𝒞 h𝒞, rfl⟩)
      · exact Or.inr (Or.inr ⟨polygonOfComp P η hη 𝒞 h𝒞, i, hi1, him, rfl⟩)
  · rintro (h | ⟨poly, rfl⟩ | ⟨poly, i, hi1, him, rfl⟩)
    · exact Or.inl h
    · right
      have h𝒞 : poly.C ∈ polygonComponents P η :=
        mem_filter.mpr ⟨isCrossingComponent_iff_mem_crossingComponents.mp poly.isComp, poly.two_le_card⟩
      refine ⟨poly.C, h𝒞, Or.inl rfl⟩
    · right
      have h𝒞 : poly.C ∈ polygonComponents P η :=
        mem_filter.mpr ⟨isCrossingComponent_iff_mem_crossingComponents.mp poly.isComp, poly.two_le_card⟩
      refine ⟨poly.C, h𝒞, Or.inr ⟨i, ⟨hi1, him⟩, rfl⟩⟩

theorem nonempty_of_mem_constructedCuts {P : PolygonSetting V} {η : ℝ} (hη : η < 1)
    {S : Finset V} (hS : S ∈ constructedCuts P η hη) : S.Nonempty := by
  rcases (mem_constructedCuts_iff hη).mp hS with ⟨hSc, _⟩ | ⟨poly, rfl⟩ | ⟨poly, i, _, him, rfl⟩
  · exact (mem_cutsCrossedAtMostOnce.mp hSc).1.1
  · exact poly.vertexSet_nonempty
  · exact poly.atom_nonempty him

theorem u₀_not_mem_constructedCuts {P : PolygonSetting V} {η : ℝ} (hη : η < 1)
    {S : Finset V} (hS : S ∈ constructedCuts P η hη) : P.u₀ ∉ S := by
  rcases (mem_constructedCuts_iff hη).mp hS with ⟨hSc, _⟩ | ⟨poly, rfl⟩ | ⟨poly, i, hi1, him, rfl⟩
  · exact (mem_cutsCrossedAtMostOnce.mp hSc).1.2.1
  · exact poly.u₀_not_mem_vertexSet
  · exact poly.u₀_not_mem_atom hi1 him

theorem v₀_not_mem_constructedCuts {P : PolygonSetting V} {η : ℝ} (hη : η < 1)
    {S : Finset V} (hS : S ∈ constructedCuts P η hη) : P.v₀ ∉ S := by
  rcases (mem_constructedCuts_iff hη).mp hS with ⟨hSc, _⟩ | ⟨poly, rfl⟩ | ⟨poly, i, hi1, him, rfl⟩
  · exact (mem_cutsCrossedAtMostOnce.mp hSc).1.2.2.1
  · exact poly.v₀_not_mem_vertexSet
  · exact poly.v₀_not_mem_atom hi1 him

/-- Every cut in `constructedCuts P η hη` is a contiguous `OPT`-interval (Observation 4.35, part 1). -/
theorem isOptInterval_of_mem_constructedCuts {P : PolygonSetting V} {η : ℝ} (hη : η < 1)
    {S : Finset V} (hS : S ∈ constructedCuts P η hη) : P.IsOptInterval S := by
  rcases (mem_constructedCuts_iff hη).mp hS with ⟨hSc, _⟩ | ⟨poly, rfl⟩ | ⟨poly, i, hi1, him, rfl⟩
  · exact P.isOptInterval_of_isZNearMinCut hη (mem_cutsCrossedAtMostOnce.mp hSc).1
  · exact poly.vertexSet_isOptInterval
  · exact poly.atom_isOptInterval hi1 him

/-- Every cut in `constructedCuts P η hη` is an `ε_η`-near min cut of `(V, P.E, P.x)` whenever
`0 ≤ η` and `14 * η ≤ ε_η` (Lemmas 4.16 and 4.19). -/
theorem isNearMinCut_of_mem_constructedCuts {P : PolygonSetting V} {η ε_η : ℝ}
    (hη0 : 0 ≤ η) (hη : η < 1) (hε : 14 * η ≤ ε_η)
    {S : Finset V} (hS : S ∈ constructedCuts P η hη) :
    IsNearMinCut P.E P.x ε_η S := by
  unfold IsNearMinCut
  rcases (mem_constructedCuts_iff hη).mp hS with ⟨hSc, _⟩ | ⟨poly, rfl⟩ | ⟨poly, i, hi1, him, rfl⟩
  · have h2η : ∑ e ∈ cut P.E S, P.x e ≤ 2 + 2 * η :=
      P.isNearMinCut_x_of_isZNearMinCut (mem_cutsCrossedAtMostOnce.mp hSc).1
    linarith
  · have h4η := poly.lemma_4_16
    unfold Polygon.vertexSet
    linarith
  · have h14η := poly.lemma_4_19 hi1 him
    linarith

theorem singleton_mem_constructedCuts {P : PolygonSetting V} {η : ℝ} (hη0 : 0 ≤ η) (hη : η < 1)
    {v : V} (hu : v ≠ P.u₀) (hv : v ≠ P.v₀) :
    ({v} : Finset V) ∈ constructedCuts P η hη := by
  rw [mem_constructedCuts_iff hη]
  exact Or.inl ⟨singleton_mem_cutsCrossedAtMostOnce hη0 hu hv,
    by rw [compOf_singleton hη0 hu hv, card_singleton]⟩

theorem root_mem_constructedCuts {P : PolygonSetting V} {η : ℝ} (hη0 : 0 ≤ η) (hη : η < 1) :
    (univ \ {P.u₀, P.v₀} : Finset V) ∈ constructedCuts P η hη := by
  rw [mem_constructedCuts_iff hη]
  exact Or.inl ⟨root_mem_cutsCrossedAtMostOnce hη0,
    by rw [compOf_root hη0, card_singleton]⟩

/-- The constructed cut family `constructedCuts P η hη` is laminar (omitted step of Fact 4.34). -/
theorem laminar_constructedCuts {P : PolygonSetting V} {η : ℝ} (hη : η < 1) :
    IsLaminar (constructedCuts P η hη) := by
  intro X hX Y hY
  have h1_not_in_poly : ∀ {S : Finset V} (poly : Polygon P η),
      S ∈ P.cutsCrossedAtMostOnce η → (compOf P η S).card = 1 → S ∉ poly.C := by
    intro S poly _ hcard hSC
    have hEq := compOf_eq_of_isCrossingComponent poly.isComp hSC
    rw [hEq] at hcard
    have := poly.two_le_card
    omega
  have hK1_K2 : ∀ {S : Finset V} (poly : Polygon P η),
      S ∈ P.cutsCrossedAtMostOnce η → (compOf P η S).card = 1 →
      S ⊆ poly.vertexSet ∨ poly.vertexSet ⊆ S ∨ Disjoint S poly.vertexSet := by
    intro S poly hS hcard
    rcases cut_vs_polygon poly hS (h1_not_in_poly poly hS hcard) with hd | hs | ⟨i, hi1, him, hi⟩
    · exact Or.inr (Or.inr hd)
    · exact Or.inr (Or.inl hs)
    · exact Or.inl (hi.trans (subset_biUnion_of_mem poly.atom (mem_Ico.mpr ⟨hi1, him⟩)))
  have hK1_K3 : ∀ {S : Finset V} (poly : Polygon P η) {i : ℕ},
      S ∈ P.cutsCrossedAtMostOnce η → (compOf P η S).card = 1 → 1 ≤ i → i < poly.m →
      S ⊆ poly.atom i ∨ poly.atom i ⊆ S ∨ Disjoint S (poly.atom i) := by
    intro S poly i hS hcard hi1 him
    rcases cut_vs_polygon poly hS (h1_not_in_poly poly hS hcard) with hd | hs | ⟨j, _, hjm, hj⟩
    · exact Or.inr (Or.inr (hd.mono_right (subset_biUnion_of_mem poly.atom (mem_Ico.mpr ⟨hi1, him⟩))))
    · exact Or.inr (Or.inl ((subset_biUnion_of_mem poly.atom (mem_Ico.mpr ⟨hi1, him⟩)).trans hs))
    · by_cases hij : j = i
      · exact Or.inl (hij ▸ hj)
      · exact Or.inr (Or.inr ((poly.atom_disjoint hjm him hij).mono_left hj))
  have hK2_K3 : ∀ (p₁ p₂ : Polygon P η) {j : ℕ}, 1 ≤ j → j < p₂.m →
      p₁.vertexSet ⊆ p₂.atom j ∨ p₂.atom j ⊆ p₁.vertexSet ∨ Disjoint p₁.vertexSet (p₂.atom j) := by
    intro p₁ p₂ j hj1 hjm
    by_cases hC : p₁.C = p₂.C
    · obtain rfl : p₁ = p₂ := by cases p₁; cases p₂; simp at hC; subst hC; rfl
      exact Or.inr (Or.inl (subset_biUnion_of_mem p₁.atom (mem_Ico.mpr ⟨hj1, hjm⟩)))
    · rcases polygon_trichotomy p₁ p₂ hC with hd | ⟨k, _, hkm, hk⟩ | ⟨i, hi1, him, hi⟩
      · exact Or.inr (Or.inr (hd.mono_right (subset_biUnion_of_mem p₂.atom (mem_Ico.mpr ⟨hj1, hjm⟩))))
      · by_cases hkj : k = j
        · exact Or.inl (hkj ▸ hk)
        · exact Or.inr (Or.inr ((p₂.atom_disjoint hkm hjm hkj).mono_left hk))
      · exact Or.inr (Or.inl (((subset_biUnion_of_mem p₂.atom (mem_Ico.mpr ⟨hj1, hjm⟩)).trans hi).trans
          (subset_biUnion_of_mem p₁.atom (mem_Ico.mpr ⟨hi1, him⟩))))
  rcases (mem_constructedCuts_iff hη).mp hX with
    ⟨hXc, hX1⟩ | ⟨p₁, rfl⟩ | ⟨p₁, i, hi1, him, rfl⟩ <;>
  rcases (mem_constructedCuts_iff hη).mp hY with
    ⟨hYc, hY1⟩ | ⟨p₂, rfl⟩ | ⟨p₂, j, hj1, hjm, rfl⟩
  · -- (K1, K1)
    by_cases hXY : X = Y
    · exact Or.inl hXY.subset
    · have hnot : Y ∉ compOf P η X := by
        intro hmem
        have hXmem : X ∈ compOf P η X := mem_compOf.mpr ⟨hXc, CrossingReachable.refl hXc⟩
        obtain ⟨Z, hZ⟩ := card_eq_one.mp hX1
        rw [hZ, mem_singleton] at hmem hXmem
        exact hXY (hXmem.trans hmem.symm)
      exact laminar_pair_of_not_crosses
        (P.isOptInterval_of_isZNearMinCut hη (mem_cutsCrossedAtMostOnce.mp hXc).1)
        (P.isOptInterval_of_isZNearMinCut hη (mem_cutsCrossedAtMostOnce.mp hYc).1)
        (not_crosses_of_not_mem_component (isCrossingComponent_compOf hXc)
          (mem_compOf.mpr ⟨hXc, CrossingReachable.refl hXc⟩) hYc hnot)
  · -- (K1, K2)
    exact hK1_K2 p₂ hXc hX1
  · -- (K1, K3)
    exact hK1_K3 p₂ hXc hX1 hj1 hjm
  · -- (K2, K1)
    rcases hK1_K2 p₁ hYc hY1 with h | h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inl h
    · exact Or.inr (Or.inr h.symm)
  · -- (K2, K2)
    by_cases hC : p₁.C = p₂.C
    · obtain rfl : p₁ = p₂ := by cases p₁; cases p₂; simp at hC; subst hC; rfl
      exact Or.inl subset_rfl
    · rcases polygon_trichotomy p₁ p₂ hC with hd | ⟨j, hj1, hjm, hj⟩ | ⟨i, hi1, him, hi⟩
      · exact Or.inr (Or.inr hd)
      · exact Or.inl (hj.trans (subset_biUnion_of_mem p₂.atom (mem_Ico.mpr ⟨hj1, hjm⟩)))
      · exact Or.inr (Or.inl (hi.trans (subset_biUnion_of_mem p₁.atom (mem_Ico.mpr ⟨hi1, him⟩))))
  · -- (K2, K3)
    exact hK2_K3 p₁ p₂ hj1 hjm
  · -- (K3, K1)
    rcases hK1_K3 p₁ hYc hY1 hi1 him with h | h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inl h
    · exact Or.inr (Or.inr h.symm)
  · -- (K3, K2)
    rcases hK2_K3 p₂ p₁ hi1 him with h | h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inl h
    · exact Or.inr (Or.inr h.symm)
  · -- (K3, K3)
    by_cases hC : p₁.C = p₂.C
    · obtain rfl : p₁ = p₂ := by cases p₁; cases p₂; simp at hC; subst hC; rfl
      by_cases hij : i = j
      · exact Or.inl (hij ▸ subset_rfl)
      · exact Or.inr (Or.inr (p₁.atom_disjoint him hjm hij))
    · rcases polygon_trichotomy p₁ p₂ hC with hd | ⟨k, _, hkm, hk⟩ | ⟨k, _, hkm, hk⟩
      · exact Or.inr (Or.inr (hd.mono
          (subset_biUnion_of_mem p₁.atom (mem_Ico.mpr ⟨hi1, him⟩))
          (subset_biUnion_of_mem p₂.atom (mem_Ico.mpr ⟨hj1, hjm⟩))))
      · by_cases hkj : k = j
        · exact Or.inl ((subset_biUnion_of_mem p₁.atom (mem_Ico.mpr ⟨hi1, him⟩)).trans (hkj ▸ hk))
        · exact Or.inr (Or.inr ((p₂.atom_disjoint hkm hjm hkj).mono_left
            ((subset_biUnion_of_mem p₁.atom (mem_Ico.mpr ⟨hi1, him⟩)).trans hk)))
      · by_cases hki : k = i
        · exact Or.inr (Or.inl ((subset_biUnion_of_mem p₂.atom (mem_Ico.mpr ⟨hj1, hjm⟩)).trans (hki ▸ hk)))
        · exact Or.inr (Or.inr ((p₁.atom_disjoint him hkm (Ne.symm hki)).mono_right
            ((subset_biUnion_of_mem p₂.atom (mem_Ico.mpr ⟨hj1, hjm⟩)).trans hk)))

/-- Every proper subset `W ∈ constructedCuts P η hη` of `poly.vertexSet` is contained in a single
non-root atom `poly.atom i` (`1 ≤ i < poly.m`). -/
theorem subset_atom_of_ssubset_vertexSet {P : PolygonSetting V} {η : ℝ} (hη : η < 1)
    (poly : Polygon P η) {W : Finset V} (hW : W ∈ constructedCuts P η hη)
    (hss : W ⊂ poly.vertexSet) :
    ∃ i, 1 ≤ i ∧ i < poly.m ∧ W ⊆ poly.atom i := by
  have hWne := nonempty_of_mem_constructedCuts hη hW
  rcases (mem_constructedCuts_iff hη).mp hW with
    ⟨hWc, hW1⟩ | ⟨poly₂, rfl⟩ | ⟨poly₂, j, hj1, hjm, rfl⟩
  · have hWnot : W ∉ poly.C := by
      intro hWC
      have hEq := compOf_eq_of_isCrossingComponent poly.isComp hWC
      rw [hEq] at hW1
      have := poly.two_le_card; omega
    rcases cut_vs_polygon poly hWc hWnot with hd | hs | hsub
    · obtain ⟨v, hv⟩ := hWne
      exact absurd (hss.subset hv) (Finset.disjoint_left.mp hd hv)
    · exact absurd hs hss.not_subset
    · exact hsub
  · have hneC : poly₂.C ≠ poly.C := by
      intro hC
      obtain rfl : poly₂ = poly := by cases poly₂; cases poly; simp at hC; subst hC; rfl
      exact hss.ne rfl
    rcases polygon_trichotomy poly₂ poly hneC with hd | hsub | ⟨k, hk1, hkm, hk⟩
    · obtain ⟨v, hv⟩ := hWne
      exact absurd (hss.subset hv) (Finset.disjoint_left.mp hd hv)
    · exact hsub
    · exact absurd (hk.trans (subset_biUnion_of_mem poly₂.atom (mem_Ico.mpr ⟨hk1, hkm⟩)))
        hss.not_subset
  · by_cases hC : poly₂.C = poly.C
    · obtain rfl : poly₂ = poly := by cases poly₂; cases poly; simp at hC; subst hC; rfl
      exact ⟨j, hj1, hjm, subset_rfl⟩
    · rcases polygon_trichotomy poly₂ poly hC with hd | ⟨i, hi1, him, hi⟩ | ⟨k, _, hkm, hk⟩
      · obtain ⟨v, hv⟩ := hWne
        exact absurd (hss.subset hv) (Finset.disjoint_left.mp hd
          (subset_biUnion_of_mem poly₂.atom (mem_Ico.mpr ⟨hj1, hjm⟩) hv))
      · exact ⟨i, hi1, him, (subset_biUnion_of_mem poly₂.atom (mem_Ico.mpr ⟨hj1, hjm⟩)).trans hi⟩
      · by_cases hkj : k = j
        · exact absurd (hkj ▸ hk) hss.not_subset
        · obtain ⟨v, hv⟩ := hWne
          exact absurd (hk (hss.subset hv))
            (Finset.disjoint_left.mp (poly₂.atom_disjoint hjm hkm (Ne.symm hkj)) hv)

/-- For every polygon `poly`, the children of `poly.vertexSet` in `constructedCuts P η hη` are
precisely its non-root atoms `{a₁, …, a_{m-1}}` (omitted step of Fact 4.34). -/
theorem children_polygon_vertexSet {P : PolygonSetting V} {η : ℝ} (hη : η < 1)
    (poly : Polygon P η) :
    laminarChildren (constructedCuts P η hη) poly.vertexSet =
      (Finset.Ico 1 poly.m).image poly.atom := by
  have hm := poly.four_le_m
  ext u
  unfold laminarChildren
  simp only [mem_filter, mem_image, mem_Ico]
  constructor
  · rintro ⟨huC, huss, hno⟩
    obtain ⟨i, hi1, him, hui⟩ := subset_atom_of_ssubset_vertexSet hη poly huC huss
    have hai_mem : poly.atom i ∈ constructedCuts P η hη :=
      (mem_constructedCuts_iff hη).mpr (Or.inr (Or.inr ⟨poly, i, hi1, him, rfl⟩))
    have hai_ss : poly.atom i ⊂ poly.vertexSet := by
      refine Finset.ssubset_iff_subset_ne.mpr
        ⟨subset_biUnion_of_mem poly.atom (mem_Ico.mpr ⟨hi1, him⟩), fun hEq => ?_⟩
      let k := if i = 1 then 2 else 1
      have hk1 : 1 ≤ k := by dsimp [k]; split_ifs <;> omega
      have hkm : k < poly.m := by dsimp [k]; split_ifs <;> omega
      have hki : k ≠ i := by dsimp [k]; split_ifs <;> omega
      obtain ⟨v, hv⟩ := poly.atom_nonempty hkm
      have hvV : v ∈ poly.vertexSet := mem_biUnion.mpr ⟨k, mem_Ico.mpr ⟨hk1, hkm⟩, hv⟩
      exact Finset.disjoint_left.mp (poly.atom_disjoint hkm him hki) hv (hEq.symm ▸ hvV)
    by_cases hEq : u = poly.atom i
    · exact ⟨i, ⟨hi1, him⟩, hEq.symm⟩
    · exact absurd hai_ss (hno _ hai_mem (Finset.ssubset_iff_subset_ne.mpr ⟨hui, hEq⟩))
  · rintro ⟨i, ⟨hi1, him⟩, rfl⟩
    refine ⟨(mem_constructedCuts_iff hη).mpr (Or.inr (Or.inr ⟨poly, i, hi1, him, rfl⟩)), ?_, ?_⟩
    · refine Finset.ssubset_iff_subset_ne.mpr
        ⟨subset_biUnion_of_mem poly.atom (mem_Ico.mpr ⟨hi1, him⟩), fun hEq => ?_⟩
      let k := if i = 1 then 2 else 1
      have hk1 : 1 ≤ k := by dsimp [k]; split_ifs <;> omega
      have hkm : k < poly.m := by dsimp [k]; split_ifs <;> omega
      have hki : k ≠ i := by dsimp [k]; split_ifs <;> omega
      obtain ⟨v, hv⟩ := poly.atom_nonempty hkm
      have hvV : v ∈ poly.vertexSet := mem_biUnion.mpr ⟨k, mem_Ico.mpr ⟨hk1, hkm⟩, hv⟩
      exact Finset.disjoint_left.mp (poly.atom_disjoint hkm him hki) hv (hEq.symm ▸ hvV)
    · intro W hWC haiW hWV
      obtain ⟨j, _, hjm, hWj⟩ := subset_atom_of_ssubset_vertexSet hη poly hWC hWV
      have hij : i = j := by
        by_contra hne
        obtain ⟨v, hv⟩ := poly.atom_nonempty him
        exact Finset.disjoint_left.mp (poly.atom_disjoint him hjm hne) hv (hWj (haiW.subset hv))
      exact haiW.not_subset (hij ▸ hWj)

end -- public section

end MetricTSP
