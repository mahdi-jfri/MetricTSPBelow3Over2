module

public import MetricTSP.Polygons.Setting

import MetricTSP.Cuts.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith

/-!
# Definitions and interval lemmas for cuts crossed on both sides (Section 4.1)

Combinatorial definitions and properties needed for Section 4.1 (`polygons.tex`,
"Cuts Crossed on Both Sides"):

* Interval arithmetic for `PolygonSetting`: cardinality `|interval a b| = b - a`, boundary OPT
  edges `leftOptEdge` and `rightOptEdge`, and endpoint characterizations of crossing,
  intersections, and set differences.
* **Definition 4.3** (`def:SLR`): `cutLeft` (`S_L`), `cutRight` (`S_R`), proved to exist and be
  unique when `S` is crossed on the left/right (`cutLeft_spec`, `cutLeft_unique`, `cutRight_spec`,
  `cutRight_unique`), and the disjoint partition `cutPartL` (`δ(S)_L`), `cutPartR` (`δ(S)_R`),
  `cutPartO` (`δ(S)_O`) of `δ_E(S)`.
* The maximal cuts `leftCutOfEdge` (`L(e*)`) and `rightCutOfEdge` (`R(e*)`) as
  `Option (Finset V)` (handling the case where `L(e*)` or `R(e*)` does not exist), proved to be
  unique maxima by inclusion (`leftCutOfEdge_unique`, `rightCutOfEdge_unique`).
* The increase event `optIncreaseEvent` (`ℐ₂(e*)`, (`opt-increase-event`)) and the slack vector
  `bothSidesSlack` (`s*`) of Theorem 4.2.
-/

namespace MetricTSP

open Finset

@[expose] public section

namespace PolygonSetting

variable {V : Type*} [Fintype V] [DecidableEq V] (P : PolygonSetting V)

/-! ### Boundary OPT edges of an interval -/

/-- The left (clockwise) OPT boundary edge of a cut `S`: for an OPT interval `S = [a, b)`
(`1 ≤ a < b ≤ |V| - 1`), this is `optEdge (a - 1)` joining `pos.symm (a - 1)` to `pos.symm a`. -/
def leftOptEdge (S : Finset V) : Sym2 V :=
  P.optEdge ⟨(P.leftEnd S - 1) % Fintype.card V,
    Nat.mod_lt _ (Fintype.card_pos_iff.mpr ⟨P.u₀⟩)⟩

/-- The right (counterclockwise) OPT boundary edge of a cut `S`: for an OPT interval `S = [a, b)`
(`1 ≤ a < b ≤ |V| - 1`), this is `optEdge (b - 1)` joining `pos.symm (b - 1)` to `pos.symm b`. -/
def rightOptEdge (S : Finset V) : Sym2 V :=
  P.optEdge ⟨(P.rightEnd S - 1) % Fintype.card V,
    Nat.mod_lt _ (Fintype.card_pos_iff.mpr ⟨P.u₀⟩)⟩

/-! ### Definition 4.3 (`def:SLR`): `S_L`, `S_R`, and the partition `δ(S)_L, δ(S)_R, δ(S)_O` -/

open Classical in
/-- The `η`-near minimum cuts of `z` crossing `S` on the left. -/
noncomputable def leftCrossers (η : ℝ) (S : Finset V) : Finset (Finset V) :=
  univ.filter fun C => P.IsZNearMinCut η C ∧ P.CrossesOnLeft C S

open Classical in
/-- The `η`-near minimum cuts of `z` crossing `S` on the right. -/
noncomputable def rightCrossers (η : ℝ) (S : Finset V) : Finset (Finset V) :=
  univ.filter fun C => P.IsZNearMinCut η C ∧ P.CrossesOnRight C S

open Classical in
/-- **Definition 4.3** (`def:SLR`), `S_L`: among all `η`-near minimum cuts of `z` crossing `S` on
the left, choose one minimizing `|C ∩ S|`, breaking ties by smallest cardinality `|C|` (proved
unique in `cutLeft_unique` for `η < 1`). Returns `∅` if `S` is not crossed on the left. -/
noncomputable def cutLeft (η : ℝ) (S : Finset V) : Finset V :=
  let F := P.leftCrossers η S
  if h : F.Nonempty then
    let m := (F.image fun C => (C ∩ S).card).min' (h.image fun C => (C ∩ S).card)
    let Fmin := F.filter fun C => (C ∩ S).card = m
    have hmin : Fmin.Nonempty := by
      obtain ⟨C, hC, hCm⟩ := mem_image.mp (min'_mem _ (h.image fun C => (C ∩ S).card))
      exact ⟨C, mem_filter.mpr ⟨hC, hCm⟩⟩
    let k := (Fmin.image Finset.card).min' (hmin.image Finset.card)
    let Fbest := Fmin.filter fun C => C.card = k
    have hbest : Fbest.Nonempty := by
      obtain ⟨C, hC, hCk⟩ := mem_image.mp (min'_mem _ (hmin.image Finset.card))
      exact ⟨C, mem_filter.mpr ⟨hC, hCk⟩⟩
    hbest.choose
  else ∅

open Classical in
/-- **Definition 4.3** (`def:SLR`), `S_R`: among all `η`-near minimum cuts of `z` crossing `S` on
the right, choose one minimizing `|C ∩ S|`, breaking ties by smallest cardinality `|C|` (proved
unique in `cutRight_unique` for `η < 1`). Returns `∅` if `S` is not crossed on the right. -/
noncomputable def cutRight (η : ℝ) (S : Finset V) : Finset V :=
  let F := P.rightCrossers η S
  if h : F.Nonempty then
    let m := (F.image fun C => (C ∩ S).card).min' (h.image fun C => (C ∩ S).card)
    let Fmin := F.filter fun C => (C ∩ S).card = m
    have hmin : Fmin.Nonempty := by
      obtain ⟨C, hC, hCm⟩ := mem_image.mp (min'_mem _ (h.image fun C => (C ∩ S).card))
      exact ⟨C, mem_filter.mpr ⟨hC, hCm⟩⟩
    let k := (Fmin.image Finset.card).min' (hmin.image Finset.card)
    let Fbest := Fmin.filter fun C => C.card = k
    have hbest : Fbest.Nonempty := by
      obtain ⟨C, hC, hCk⟩ := mem_image.mp (min'_mem _ (hmin.image Finset.card))
      exact ⟨C, mem_filter.mpr ⟨hC, hCk⟩⟩
    hbest.choose
  else ∅

/-- **Definition 4.3** (`def:SLR`), `δ(S)_L = E(S ∩ S_L, S_L \ S)`. -/
noncomputable def cutPartL (η : ℝ) (S : Finset V) : Finset (Sym2 V) :=
  edgesBetween P.E (S ∩ P.cutLeft η S) (P.cutLeft η S \ S)

/-- **Definition 4.3** (`def:SLR`), `δ(S)_R = E(S ∩ S_R, S_R \ S)`. -/
noncomputable def cutPartR (η : ℝ) (S : Finset V) : Finset (Sym2 V) :=
  edgesBetween P.E (S ∩ P.cutRight η S) (P.cutRight η S \ S)

/-- **Definition 4.3** (`def:SLR`), `δ(S)_O = δ(S) \ (δ(S)_L ∪ δ(S)_R)`. -/
noncomputable def cutPartO (η : ℝ) (S : Finset V) : Finset (Sym2 V) :=
  cut P.E S \ (P.cutPartL η S ∪ P.cutPartR η S)

/-! ### Maximal cuts `L(e*)`, `R(e*)` and the increase event `ℐ₂(e*)` -/

open Classical in
/-- `L(e*)` (`polygons.tex:121`): the largest `η`-near minimum cut of `z` crossed on both sides
whose right OPT boundary edge is `e*` (equivalently, for `e* = (u, v)` with `u` immediately left
of `v`, containing `u` and not `v`), or `none` if no such cut exists. -/
noncomputable def leftCutOfEdge (η : ℝ) (e : Sym2 V) : Option (Finset V) :=
  let F := univ.filter fun S =>
    P.IsZNearMinCut η S ∧ P.CrossedOnBothSides η S ∧ P.rightOptEdge S = e
  if h : F.Nonempty then
    let k := (F.image Finset.card).max' (h.image Finset.card)
    let Fmax := F.filter fun S => S.card = k
    have hmax : Fmax.Nonempty := by
      obtain ⟨S, hS, hSk⟩ := mem_image.mp (max'_mem _ (h.image Finset.card))
      exact ⟨S, mem_filter.mpr ⟨hS, hSk⟩⟩
    some hmax.choose
  else none

open Classical in
/-- `R(e*)` (`polygons.tex:121`): the largest `η`-near minimum cut of `z` crossed on both sides
whose left OPT boundary edge is `e*` (equivalently, for `e* = (u, v)` with `u` immediately left
of `v`, containing `v` and not `u`), or `none` if no such cut exists. -/
noncomputable def rightCutOfEdge (η : ℝ) (e : Sym2 V) : Option (Finset V) :=
  let F := univ.filter fun S =>
    P.IsZNearMinCut η S ∧ P.CrossedOnBothSides η S ∧ P.leftOptEdge S = e
  if h : F.Nonempty then
    let k := (F.image Finset.card).max' (h.image Finset.card)
    let Fmax := F.filter fun S => S.card = k
    have hmax : Fmax.Nonempty := by
      obtain ⟨S, hS, hSk⟩ := mem_image.mp (max'_mem _ (h.image Finset.card))
      exact ⟨S, mem_filter.mpr ⟨hS, hSk⟩⟩
    some hmax.choose
  else none

/-- Equation (`opt-increase-event`, `polygons.tex:188–192`): the increase event `ℐ₂(e*)` holds for
`T` if at least one of the four conditions
`|T ∩ δ(L(e*))_R| = 1`, `|T ∩ δ(R(e*))_L| = 1`, `T ∩ δ(L(e*))_O = ∅`, `T ∩ δ(R(e*))_O = ∅`
fails (with conditions involving `L(e*)` or `R(e*)` holding vacuously when it does not exist). -/
def optIncreaseEvent (η : ℝ) (e : Sym2 V) (T : Finset (Sym2 V)) : Prop :=
  ¬ ((∀ L, P.leftCutOfEdge η e = some L → (P.cutPartR η L ∩ T).card = 1) ∧
     (∀ R, P.rightCutOfEdge η e = some R → (P.cutPartL η R ∩ T).card = 1) ∧
     (∀ L, P.leftCutOfEdge η e = some L → P.cutPartO η L ∩ T = ∅) ∧
     (∀ R, P.rightCutOfEdge η e = some R → P.cutPartO η R ∩ T = ∅))

open Classical in
/-- The slack vector `s*` of Theorem 4.2 (`polygons.tex:305`): `s*_{e*} = 2.02 β` when `ℐ₂(e*)`
occurs, and `0` otherwise. -/
noncomputable def bothSidesSlack (η β : ℝ) (T : Finset (Sym2 V)) (e : Sym2 V) : ℝ :=
  if P.optIncreaseEvent η e T then (202 / 100 : ℝ) * β else 0

end PolygonSetting

end -- @[expose] public section

public section

namespace PolygonSetting

variable {V : Type*} [Fintype V] [DecidableEq V] (P : PolygonSetting V)

/-! ### Interval cardinality, endpoints, and OPT boundary edges -/

theorem card_interval {a b : ℕ} (hb : b ≤ Fintype.card V) :
    (P.interval a b).card = b - a := by
  have himg : (P.interval a b).image (fun v => (P.pos v).val) = Ico a b := by
    ext k
    simp only [mem_image, P.mem_interval, mem_Ico]
    constructor
    · rintro ⟨v, ⟨h1, h2⟩, rfl⟩; exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨P.pos.symm ⟨k, by omega⟩, by simp; omega, by simp⟩
  have hinj : Set.InjOn (fun v => (P.pos v).val) (P.interval a b : Set V) := by
    intro u _ v _ huv
    exact P.pos.injective (Fin.ext huv)
  rw [← card_image_of_injOn hinj, himg, Nat.card_Ico]

theorem card_eq_rightEnd_sub_leftEnd {S : Finset V} (hS : P.IsOptInterval S) :
    S.card = P.rightEnd S - P.leftEnd S := by
  obtain ⟨_, _, hb, hEq⟩ := P.eq_interval_leftEnd_rightEnd hS
  conv_lhs => rw [hEq]
  exact P.card_interval (by omega)

theorem interval_inter {a b c d : ℕ} :
    P.interval a b ∩ P.interval c d = P.interval (max a c) (min b d) := by
  ext v
  simp only [mem_inter, P.mem_interval]
  omega

theorem crossesOnLeft_iff_ends {A B : Finset V} (hA : P.IsOptInterval A) (hB : P.IsOptInterval B) :
    P.CrossesOnLeft A B ↔
      P.leftEnd A < P.leftEnd B ∧ P.leftEnd B < P.rightEnd A ∧ P.rightEnd A < P.rightEnd B := by
  obtain ⟨haA, habA, hbA, hAEq⟩ := P.eq_interval_leftEnd_rightEnd hA
  obtain ⟨haB, habB, hbB, hBEq⟩ := P.eq_interval_leftEnd_rightEnd hB
  conv_lhs => rw [hAEq, hBEq]
  exact P.interval_crossesOnLeft_iff haA habA hbA haB habB hbB

theorem crossesOnRight_iff_ends {A B : Finset V} (hA : P.IsOptInterval A) (hB : P.IsOptInterval B) :
    P.CrossesOnRight A B ↔
      P.leftEnd B < P.leftEnd A ∧ P.leftEnd A < P.rightEnd B ∧ P.rightEnd B < P.rightEnd A := by
  obtain ⟨haA, habA, hbA, hAEq⟩ := P.eq_interval_leftEnd_rightEnd hA
  obtain ⟨haB, habB, hbB, hBEq⟩ := P.eq_interval_leftEnd_rightEnd hB
  conv_lhs => rw [hAEq, hBEq]
  exact P.interval_crossesOnRight_iff haA habA hbA haB habB hbB

theorem inter_eq_interval_of_crossesOnLeft {A B : Finset V}
    (hA : P.IsOptInterval A) (hB : P.IsOptInterval B) (h : P.CrossesOnLeft A B) :
    A ∩ B = P.interval (P.leftEnd B) (P.rightEnd A) := by
  have hc := (P.crossesOnLeft_iff_ends hA hB).mp h
  obtain ⟨_, _, _, hAEq⟩ := P.eq_interval_leftEnd_rightEnd hA
  obtain ⟨_, _, _, hBEq⟩ := P.eq_interval_leftEnd_rightEnd hB
  conv_lhs => rw [hAEq, hBEq]
  rw [P.interval_inter, Nat.max_eq_right (le_of_lt hc.1), Nat.min_eq_left (le_of_lt hc.2.2)]

theorem sdiff_eq_interval_of_crossesOnLeft {A B : Finset V}
    (hA : P.IsOptInterval A) (hB : P.IsOptInterval B) (h : P.CrossesOnLeft A B) :
    A \ B = P.interval (P.leftEnd A) (P.leftEnd B) := by
  have hc := (P.crossesOnLeft_iff_ends hA hB).mp h
  obtain ⟨_, _, _, hAEq⟩ := P.eq_interval_leftEnd_rightEnd hA
  obtain ⟨_, _, _, hBEq⟩ := P.eq_interval_leftEnd_rightEnd hB
  conv_lhs => rw [hAEq, hBEq]
  ext v; simp only [mem_sdiff, P.mem_interval]; omega

theorem inter_eq_interval_of_crossesOnRight {A B : Finset V}
    (hA : P.IsOptInterval A) (hB : P.IsOptInterval B) (h : P.CrossesOnRight A B) :
    A ∩ B = P.interval (P.leftEnd A) (P.rightEnd B) := by
  have hc := (P.crossesOnRight_iff_ends hA hB).mp h
  obtain ⟨_, _, _, hAEq⟩ := P.eq_interval_leftEnd_rightEnd hA
  obtain ⟨_, _, _, hBEq⟩ := P.eq_interval_leftEnd_rightEnd hB
  conv_lhs => rw [hAEq, hBEq]
  rw [P.interval_inter, Nat.max_eq_left (le_of_lt hc.1), Nat.min_eq_right (le_of_lt hc.2.2)]

theorem sdiff_eq_interval_of_crossesOnRight {A B : Finset V}
    (hA : P.IsOptInterval A) (hB : P.IsOptInterval B) (h : P.CrossesOnRight A B) :
    A \ B = P.interval (P.rightEnd B) (P.rightEnd A) := by
  have hc := (P.crossesOnRight_iff_ends hA hB).mp h
  obtain ⟨_, _, _, hAEq⟩ := P.eq_interval_leftEnd_rightEnd hA
  obtain ⟨_, _, _, hBEq⟩ := P.eq_interval_leftEnd_rightEnd hB
  conv_lhs => rw [hAEq, hBEq]
  ext v; simp only [mem_sdiff, P.mem_interval]; omega

theorem card_inter_of_crossesOnLeft {A B : Finset V}
    (hA : P.IsOptInterval A) (hB : P.IsOptInterval B) (h : P.CrossesOnLeft A B) :
    (A ∩ B).card = P.rightEnd A - P.leftEnd B := by
  obtain ⟨_, _, hbA, _⟩ := P.eq_interval_leftEnd_rightEnd hA
  rw [P.inter_eq_interval_of_crossesOnLeft hA hB h]
  exact P.card_interval (by omega)

theorem card_inter_of_crossesOnRight {A B : Finset V}
    (hA : P.IsOptInterval A) (hB : P.IsOptInterval B) (h : P.CrossesOnRight A B) :
    (A ∩ B).card = P.rightEnd B - P.leftEnd A := by
  obtain ⟨_, _, hbB, _⟩ := P.eq_interval_leftEnd_rightEnd hB
  rw [P.inter_eq_interval_of_crossesOnRight hA hB h]
  exact P.card_interval (by omega)

theorem cut_Eopt_eq_pair_optEdges {S : Finset V} (hS : P.IsOptInterval S) :
    cut P.Eopt S = {P.leftOptEdge S, P.rightOptEdge S} ∧
    P.leftOptEdge S ≠ P.rightOptEdge S := by
  obtain ⟨ha, hab, hb, hEq⟩ := P.eq_interval_leftEnd_rightEnd hS
  have h3 := P.three_le_card
  have hL : P.leftOptEdge S = P.optEdge ⟨P.leftEnd S - 1, by omega⟩ := by
    unfold leftOptEdge
    congr 1; apply Fin.ext; dsimp only
    exact Nat.mod_eq_of_lt (by omega)
  have hR : P.rightOptEdge S = P.optEdge ⟨P.rightEnd S - 1, by omega⟩ := by
    unfold rightOptEdge
    congr 1; apply Fin.ext; dsimp only
    exact Nat.mod_eq_of_lt (by omega)
  constructor
  · conv_lhs => rw [hEq]
    rw [P.cut_Eopt_interval ha hab hb, hL, hR]
  · rw [hL, hR]
    intro h
    have := congrArg Fin.val (P.optEdge_injective h)
    dsimp at this
    omega

theorem leftEnd_eq_of_leftOptEdge_eq {S₁ S₂ : Finset V} (h1 : P.IsOptInterval S₁)
    (h2 : P.IsOptInterval S₂) (heq : P.leftOptEdge S₁ = P.leftOptEdge S₂) :
    P.leftEnd S₁ = P.leftEnd S₂ := by
  obtain ⟨ha1, hab1, hb1, _⟩ := P.eq_interval_leftEnd_rightEnd h1
  obtain ⟨ha2, hab2, hb2, _⟩ := P.eq_interval_leftEnd_rightEnd h2
  have h3 := P.three_le_card
  have hinj := congrArg Fin.val (P.optEdge_injective heq)
  dsimp only at hinj
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hinj
  omega

theorem rightEnd_eq_of_rightOptEdge_eq {S₁ S₂ : Finset V} (h1 : P.IsOptInterval S₁)
    (h2 : P.IsOptInterval S₂) (heq : P.rightOptEdge S₁ = P.rightOptEdge S₂) :
    P.rightEnd S₁ = P.rightEnd S₂ := by
  obtain ⟨ha1, hab1, hb1, _⟩ := P.eq_interval_leftEnd_rightEnd h1
  obtain ⟨ha2, hab2, hb2, _⟩ := P.eq_interval_leftEnd_rightEnd h2
  have h3 := P.three_le_card
  have hinj := congrArg Fin.val (P.optEdge_injective heq)
  dsimp only at hinj
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hinj
  omega

/-- For an OPT edge `optEdge k` (`k < |V| - 1`) joining `u = pos.symm k` to `v = pos.symm (k + 1)`
and an OPT interval `S`, `rightOptEdge S = optEdge k` iff `u ∈ S ∧ v ∉ S`. -/
theorem rightOptEdge_eq_iff_mem_notMem {S : Finset V} (hS : P.IsOptInterval S)
    {k : ℕ} (hk : k + 1 < Fintype.card V) :
    P.rightOptEdge S = P.optEdge ⟨k, by omega⟩ ↔
      P.pos.symm ⟨k, by omega⟩ ∈ S ∧ P.pos.symm ⟨k + 1, hk⟩ ∉ S := by
  obtain ⟨ha, hab, hb, hEq⟩ := P.eq_interval_leftEnd_rightEnd hS
  have hR : P.rightOptEdge S = P.optEdge ⟨P.rightEnd S - 1, by omega⟩ := by
    unfold rightOptEdge; congr 1; apply Fin.ext; dsimp only
    exact Nat.mod_eq_of_lt (by omega)
  rw [hR, P.optEdge_injective.eq_iff, Fin.ext_iff]
  dsimp only
  conv_rhs => rw [hEq]
  simp only [P.mem_interval, Equiv.apply_symm_apply]
  omega

/-- Symmetric to `rightOptEdge_eq_iff_mem_notMem`: for `optEdge k` joining `u = pos.symm k` to
`v = pos.symm (k + 1)` and an OPT interval `S`, `leftOptEdge S = optEdge k` iff `v ∈ S ∧ u ∉ S`. -/
theorem leftOptEdge_eq_iff_mem_notMem {S : Finset V} (hS : P.IsOptInterval S)
    {k : ℕ} (hk : k + 1 < Fintype.card V) :
    P.leftOptEdge S = P.optEdge ⟨k, by omega⟩ ↔
      P.pos.symm ⟨k + 1, hk⟩ ∈ S ∧ P.pos.symm ⟨k, by omega⟩ ∉ S := by
  obtain ⟨ha, hab, hb, hEq⟩ := P.eq_interval_leftEnd_rightEnd hS
  have hL : P.leftOptEdge S = P.optEdge ⟨P.leftEnd S - 1, by omega⟩ := by
    unfold leftOptEdge; congr 1; apply Fin.ext; dsimp only
    exact Nat.mod_eq_of_lt (by omega)
  rw [hL, P.optEdge_injective.eq_iff, Fin.ext_iff]
  dsimp only
  conv_rhs => rw [hEq]
  simp only [P.mem_interval, Equiv.apply_symm_apply]
  omega

/-! ### Existence and uniqueness of `S_L` and `S_R` (Definition 4.3) -/

theorem cutLeft_spec {η : ℝ} {S : Finset V} (hL : P.CrossedOnLeft η S) :
    P.IsZNearMinCut η (P.cutLeft η S) ∧
    P.CrossesOnLeft (P.cutLeft η S) S ∧
    (∀ C, P.IsZNearMinCut η C → P.CrossesOnLeft C S →
      (P.cutLeft η S ∩ S).card ≤ (C ∩ S).card) ∧
    (∀ C, P.IsZNearMinCut η C → P.CrossesOnLeft C S →
      (C ∩ S).card = (P.cutLeft η S ∩ S).card →
      (P.cutLeft η S).card ≤ C.card) := by
  classical
  have hne : (P.leftCrossers η S).Nonempty := by
    obtain ⟨C, hC, hCL⟩ := hL
    exact ⟨C, mem_filter.mpr ⟨mem_univ _, hC, hCL⟩⟩
  unfold cutLeft
  simp only [hne, ↓reduceDIte]
  set F := P.leftCrossers η S
  set m := (F.image fun C => (C ∩ S).card).min' (hne.image fun C => (C ∩ S).card)
  set Fmin := F.filter fun C => (C ∩ S).card = m
  have hmin : Fmin.Nonempty := by
    obtain ⟨C, hC, hCm⟩ := mem_image.mp (min'_mem _ (hne.image fun C => (C ∩ S).card))
    exact ⟨C, mem_filter.mpr ⟨hC, hCm⟩⟩
  set k := (Fmin.image Finset.card).min' (hmin.image Finset.card)
  set Fbest := Fmin.filter fun C => C.card = k
  have hbest : Fbest.Nonempty := by
    obtain ⟨C, hC, hCk⟩ := mem_image.mp (min'_mem _ (hmin.image Finset.card))
    exact ⟨C, mem_filter.mpr ⟨hC, hCk⟩⟩
  have hspec := hbest.choose_spec
  have hFmin : hbest.choose ∈ Fmin := (mem_filter.mp hspec).1
  have hcard : hbest.choose.card = k := (mem_filter.mp hspec).2
  have hF : hbest.choose ∈ F := (mem_filter.mp hFmin).1
  have hinter : (hbest.choose ∩ S).card = m := (mem_filter.mp hFmin).2
  have hmem := (mem_filter.mp hF).2
  refine ⟨hmem.1, hmem.2, ?_, ?_⟩
  · intro C hC hCL
    rw [hinter]
    exact min'_le _ _ (mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _, hC, hCL⟩))
  · intro C hC hCL hEq
    rw [hcard]
    have hCmin : C ∈ Fmin := mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hC, hCL⟩, hEq.trans hinter⟩
    exact min'_le _ _ (mem_image_of_mem _ hCmin)

theorem cutRight_spec {η : ℝ} {S : Finset V} (hR : P.CrossedOnRight η S) :
    P.IsZNearMinCut η (P.cutRight η S) ∧
    P.CrossesOnRight (P.cutRight η S) S ∧
    (∀ C, P.IsZNearMinCut η C → P.CrossesOnRight C S →
      (P.cutRight η S ∩ S).card ≤ (C ∩ S).card) ∧
    (∀ C, P.IsZNearMinCut η C → P.CrossesOnRight C S →
      (C ∩ S).card = (P.cutRight η S ∩ S).card →
      (P.cutRight η S).card ≤ C.card) := by
  classical
  have hne : (P.rightCrossers η S).Nonempty := by
    obtain ⟨C, hC, hCR⟩ := hR
    exact ⟨C, mem_filter.mpr ⟨mem_univ _, hC, hCR⟩⟩
  unfold cutRight
  simp only [hne, ↓reduceDIte]
  set F := P.rightCrossers η S
  set m := (F.image fun C => (C ∩ S).card).min' (hne.image fun C => (C ∩ S).card)
  set Fmin := F.filter fun C => (C ∩ S).card = m
  have hmin : Fmin.Nonempty := by
    obtain ⟨C, hC, hCm⟩ := mem_image.mp (min'_mem _ (hne.image fun C => (C ∩ S).card))
    exact ⟨C, mem_filter.mpr ⟨hC, hCm⟩⟩
  set k := (Fmin.image Finset.card).min' (hmin.image Finset.card)
  set Fbest := Fmin.filter fun C => C.card = k
  have hbest : Fbest.Nonempty := by
    obtain ⟨C, hC, hCk⟩ := mem_image.mp (min'_mem _ (hmin.image Finset.card))
    exact ⟨C, mem_filter.mpr ⟨hC, hCk⟩⟩
  have hspec := hbest.choose_spec
  have hFmin : hbest.choose ∈ Fmin := (mem_filter.mp hspec).1
  have hcard : hbest.choose.card = k := (mem_filter.mp hspec).2
  have hF : hbest.choose ∈ F := (mem_filter.mp hFmin).1
  have hinter : (hbest.choose ∩ S).card = m := (mem_filter.mp hFmin).2
  have hmem := (mem_filter.mp hF).2
  refine ⟨hmem.1, hmem.2, ?_, ?_⟩
  · intro C hC hCR
    rw [hinter]
    exact min'_le _ _ (mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _, hC, hCR⟩))
  · intro C hC hCR hEq
    rw [hcard]
    have hCmin : C ∈ Fmin := mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hC, hCR⟩, hEq.trans hinter⟩
    exact min'_le _ _ (mem_image_of_mem _ hCmin)

/-- Uniqueness of `S_L` (Definition 4.3): among `η`-near min cuts crossing `S` on the left,
minimizing `|C ∩ S|` fixes the right endpoint of `C`, and minimizing `|C|` then fixes the left
endpoint uniquely. -/
theorem cutLeft_unique {η : ℝ} (hη : η < 1) {S C : Finset V} (hS : P.IsZNearMinCut η S)
    (hC : P.IsZNearMinCut η C) (hCL : P.CrossesOnLeft C S)
    (hmin_inter : ∀ C', P.IsZNearMinCut η C' → P.CrossesOnLeft C' S →
      (C ∩ S).card ≤ (C' ∩ S).card)
    (hmin_card : ∀ C', P.IsZNearMinCut η C' → P.CrossesOnLeft C' S →
      (C' ∩ S).card = (C ∩ S).card → C.card ≤ C'.card) :
    C = P.cutLeft η S := by
  have hL : P.CrossedOnLeft η S := ⟨C, hC, hCL⟩
  obtain ⟨hSL, hSLL, hSL_inter, hSL_card⟩ := P.cutLeft_spec hL
  have hinter_eq : (C ∩ S).card = (P.cutLeft η S ∩ S).card :=
    le_antisymm (hmin_inter _ hSL hSLL) (hSL_inter _ hC hCL)
  have hcard_eq : C.card = (P.cutLeft η S).card :=
    le_antisymm (hmin_card _ hSL hSLL hinter_eq.symm) (hSL_card _ hC hCL hinter_eq)
  have hSi := P.isOptInterval_of_isZNearMinCut hη hS
  have hCi := P.isOptInterval_of_isZNearMinCut hη hC
  have hSLi := P.isOptInterval_of_isZNearMinCut hη hSL
  have hcrossC := (P.crossesOnLeft_iff_ends hCi hSi).mp hCL
  have hcrossSL := (P.crossesOnLeft_iff_ends hSLi hSi).mp hSLL
  have hCS := P.card_inter_of_crossesOnLeft hCi hSi hCL
  have hSLS := P.card_inter_of_crossesOnLeft hSLi hSi hSLL
  have hCcard := P.card_eq_rightEnd_sub_leftEnd hCi
  have hSLcard := P.card_eq_rightEnd_sub_leftEnd hSLi
  have hrEq : P.rightEnd C = P.rightEnd (P.cutLeft η S) := by omega
  have hlEq : P.leftEnd C = P.leftEnd (P.cutLeft η S) := by omega
  obtain ⟨_, _, _, hCEq⟩ := P.eq_interval_leftEnd_rightEnd hCi
  obtain ⟨_, _, _, hSLEq⟩ := P.eq_interval_leftEnd_rightEnd hSLi
  rw [hCEq, hSLEq, hlEq, hrEq]

/-- Uniqueness of `S_R` (Definition 4.3), symmetric to `cutLeft_unique`. -/
theorem cutRight_unique {η : ℝ} (hη : η < 1) {S C : Finset V} (hS : P.IsZNearMinCut η S)
    (hC : P.IsZNearMinCut η C) (hCR : P.CrossesOnRight C S)
    (hmin_inter : ∀ C', P.IsZNearMinCut η C' → P.CrossesOnRight C' S →
      (C ∩ S).card ≤ (C' ∩ S).card)
    (hmin_card : ∀ C', P.IsZNearMinCut η C' → P.CrossesOnRight C' S →
      (C' ∩ S).card = (C ∩ S).card → C.card ≤ C'.card) :
    C = P.cutRight η S := by
  have hR : P.CrossedOnRight η S := ⟨C, hC, hCR⟩
  obtain ⟨hSR, hSRR, hSR_inter, hSR_card⟩ := P.cutRight_spec hR
  have hinter_eq : (C ∩ S).card = (P.cutRight η S ∩ S).card :=
    le_antisymm (hmin_inter _ hSR hSRR) (hSR_inter _ hC hCR)
  have hcard_eq : C.card = (P.cutRight η S).card :=
    le_antisymm (hmin_card _ hSR hSRR hinter_eq.symm) (hSR_card _ hC hCR hinter_eq)
  have hSi := P.isOptInterval_of_isZNearMinCut hη hS
  have hCi := P.isOptInterval_of_isZNearMinCut hη hC
  have hSRi := P.isOptInterval_of_isZNearMinCut hη hSR
  have hcrossC := (P.crossesOnRight_iff_ends hCi hSi).mp hCR
  have hcrossSR := (P.crossesOnRight_iff_ends hSRi hSi).mp hSRR
  have hCS := P.card_inter_of_crossesOnRight hCi hSi hCR
  have hSRS := P.card_inter_of_crossesOnRight hSRi hSi hSRR
  have hCcard := P.card_eq_rightEnd_sub_leftEnd hCi
  have hSRcard := P.card_eq_rightEnd_sub_leftEnd hSRi
  have hlEq : P.leftEnd C = P.leftEnd (P.cutRight η S) := by omega
  have hrEq : P.rightEnd C = P.rightEnd (P.cutRight η S) := by omega
  obtain ⟨_, _, _, hCEq⟩ := P.eq_interval_leftEnd_rightEnd hCi
  obtain ⟨_, _, _, hSREq⟩ := P.eq_interval_leftEnd_rightEnd hSRi
  rw [hCEq, hSREq, hlEq, hrEq]

/-! ### Partition properties of `δ(S)_L`, `δ(S)_R`, `δ(S)_O` -/

theorem cutPartL_subset_cut (η : ℝ) (S : Finset V) : P.cutPartL η S ⊆ cut P.E S := by
  intro e he
  induction e using Sym2.ind with
  | _ u v =>
    rw [cutPartL, mem_edgesBetween] at he
    rw [mem_cut]
    rcases he with ⟨heE, ⟨hu, hv⟩ | ⟨hv, hu⟩⟩
    · exact ⟨heE, Or.inl ⟨(mem_inter.mp hu).1, (mem_sdiff.mp hv).2⟩⟩
    · exact ⟨heE, Or.inr ⟨(mem_inter.mp hv).1, (mem_sdiff.mp hu).2⟩⟩

theorem cutPartR_subset_cut (η : ℝ) (S : Finset V) : P.cutPartR η S ⊆ cut P.E S := by
  intro e he
  induction e using Sym2.ind with
  | _ u v =>
    rw [cutPartR, mem_edgesBetween] at he
    rw [mem_cut]
    rcases he with ⟨heE, ⟨hu, hv⟩ | ⟨hv, hu⟩⟩
    · exact ⟨heE, Or.inl ⟨(mem_inter.mp hu).1, (mem_sdiff.mp hv).2⟩⟩
    · exact ⟨heE, Or.inr ⟨(mem_inter.mp hv).1, (mem_sdiff.mp hu).2⟩⟩

theorem cutPartO_subset_cut (η : ℝ) (S : Finset V) : P.cutPartO η S ⊆ cut P.E S :=
  sdiff_subset

theorem disjoint_cutPartL_cutPartR {η : ℝ} (hη : η < 1) {S : Finset V}
    (hS : P.IsZNearMinCut η S) (hboth : P.CrossedOnBothSides η S) :
    Disjoint (P.cutPartL η S) (P.cutPartR η S) := by
  obtain ⟨hSL, hSLL, _, _⟩ := P.cutLeft_spec hboth.1
  obtain ⟨hSR, hSRR, _, _⟩ := P.cutRight_spec hboth.2
  have hSi := P.isOptInterval_of_isZNearMinCut hη hS
  have hSLi := P.isOptInterval_of_isZNearMinCut hη hSL
  have hSRi := P.isOptInterval_of_isZNearMinCut hη hSR
  obtain ⟨_, habS, _, _⟩ := P.eq_interval_leftEnd_rightEnd hSi
  have hdisj_sdiff : Disjoint (P.cutLeft η S \ S) (P.cutRight η S \ S) := by
    rw [P.sdiff_eq_interval_of_crossesOnLeft hSLi hSi hSLL,
      P.sdiff_eq_interval_of_crossesOnRight hSRi hSi hSRR, Finset.disjoint_left]
    intro v hv1 hv2
    rw [P.mem_interval] at hv1 hv2
    omega
  have hdisj_cross : Disjoint (S ∩ P.cutLeft η S) (P.cutRight η S \ S) := by
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    exact (mem_sdiff.mp hv2).2 (mem_inter.mp hv1).1
  exact disjoint_edgesBetween (Or.inr hdisj_sdiff) (Or.inl hdisj_cross)

theorem sum_cut_eq_parts {η : ℝ} (hη : η < 1) {S : Finset V} (hS : P.IsZNearMinCut η S)
    (hboth : P.CrossedOnBothSides η S) (f : Sym2 V → ℝ) :
    ∑ e ∈ cut P.E S, f e =
      (∑ e ∈ P.cutPartL η S, f e) + (∑ e ∈ P.cutPartR η S, f e) + (∑ e ∈ P.cutPartO η S, f e) := by
  have hsub : P.cutPartL η S ∪ P.cutPartR η S ⊆ cut P.E S :=
    union_subset (P.cutPartL_subset_cut η S) (P.cutPartR_subset_cut η S)
  have hcov : (P.cutPartL η S ∪ P.cutPartR η S) ∪ P.cutPartO η S = cut P.E S :=
    union_sdiff_of_subset hsub
  have hdisjLR := P.disjoint_cutPartL_cutPartR hη hS hboth
  have hdisjO : Disjoint (P.cutPartL η S ∪ P.cutPartR η S) (P.cutPartO η S) :=
    disjoint_sdiff
  rw [← hcov, sum_union hdisjO, sum_union hdisjLR]

theorem card_cut_inter_eq_parts {η : ℝ} (hη : η < 1) {S : Finset V} (hS : P.IsZNearMinCut η S)
    (hboth : P.CrossedOnBothSides η S) (T : Finset (Sym2 V)) :
    (cut P.E S ∩ T).card =
      (P.cutPartL η S ∩ T).card + (P.cutPartR η S ∩ T).card + (P.cutPartO η S ∩ T).card := by
  have hsub : P.cutPartL η S ∪ P.cutPartR η S ⊆ cut P.E S :=
    union_subset (P.cutPartL_subset_cut η S) (P.cutPartR_subset_cut η S)
  have hcov : (P.cutPartL η S ∪ P.cutPartR η S) ∪ P.cutPartO η S = cut P.E S :=
    union_sdiff_of_subset hsub
  have hdisjLR := P.disjoint_cutPartL_cutPartR hη hS hboth
  have hdisjO : Disjoint (P.cutPartL η S ∪ P.cutPartR η S) (P.cutPartO η S) :=
    disjoint_sdiff
  rw [← hcov, union_inter_distrib_right,
    card_union_of_disjoint (hdisjO.mono inter_subset_left inter_subset_left),
    union_inter_distrib_right,
    card_union_of_disjoint (hdisjLR.mono inter_subset_left inter_subset_left)]

/-! ### Properties and uniqueness of `L(e*)` and `R(e*)` -/

theorem leftCutOfEdge_spec {η : ℝ} {e : Sym2 V} {L : Finset V}
    (hL : P.leftCutOfEdge η e = some L) :
    P.IsZNearMinCut η L ∧ P.CrossedOnBothSides η L ∧ P.rightOptEdge L = e ∧
    ∀ S, P.IsZNearMinCut η S → P.CrossedOnBothSides η S → P.rightOptEdge S = e →
      S.card ≤ L.card := by
  classical
  unfold leftCutOfEdge at hL
  dsimp only at hL
  set F := univ.filter fun S =>
    P.IsZNearMinCut η S ∧ P.CrossedOnBothSides η S ∧ P.rightOptEdge S = e
  split_ifs at hL with hne
  simp only [Option.some.injEq] at hL
  set k := (F.image Finset.card).max' (hne.image Finset.card)
  set Fmax := F.filter fun S => S.card = k
  have hmax : Fmax.Nonempty := by
    obtain ⟨S, hS, hSk⟩ := mem_image.mp (max'_mem _ (hne.image Finset.card))
    exact ⟨S, mem_filter.mpr ⟨hS, hSk⟩⟩
  have hspec := hmax.choose_spec
  rw [hL] at hspec
  have hmemF := (mem_filter.mp hspec).1
  have hcard := (mem_filter.mp hspec).2
  have hpred := (mem_filter.mp hmemF).2
  refine ⟨hpred.1, hpred.2.1, hpred.2.2, fun S hS hboth hre => ?_⟩
  rw [hcard]
  exact le_max' _ _ (mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _, hS, hboth, hre⟩))

theorem leftCutOfEdge_exists {η : ℝ} {S : Finset V} (hS : P.IsZNearMinCut η S)
    (hboth : P.CrossedOnBothSides η S) :
    ∃ L, P.leftCutOfEdge η (P.rightOptEdge S) = some L := by
  classical
  unfold leftCutOfEdge
  have hne : (univ.filter fun C =>
      P.IsZNearMinCut η C ∧ P.CrossedOnBothSides η C ∧ P.rightOptEdge C = P.rightOptEdge S).Nonempty :=
    ⟨S, mem_filter.mpr ⟨mem_univ _, hS, hboth, rfl⟩⟩
  simp only [hne, ↓reduceDIte]
  exact ⟨_, rfl⟩

/-- Uniqueness and inclusion-maximality of `L(e*)`: every candidate `S` is a subset of `L`, and
any candidate of maximum cardinality equals `L`. -/
theorem leftCutOfEdge_subset_and_unique {η : ℝ} (hη : η < 1) {e : Sym2 V} {L S : Finset V}
    (hL : P.leftCutOfEdge η e = some L)
    (hS : P.IsZNearMinCut η S) (hboth : P.CrossedOnBothSides η S) (hre : P.rightOptEdge S = e) :
    S ⊆ L ∧ (L.card ≤ S.card → S = L) := by
  have hspec := P.leftCutOfEdge_spec hL
  have hSi := P.isOptInterval_of_isZNearMinCut hη hS
  have hLi := P.isOptInterval_of_isZNearMinCut hη hspec.1
  obtain ⟨_, habS, hbS, hSEq⟩ := P.eq_interval_leftEnd_rightEnd hSi
  obtain ⟨_, habL, hbL, hLEq⟩ := P.eq_interval_leftEnd_rightEnd hLi
  have hrEq : P.rightEnd S = P.rightEnd L :=
    P.rightEnd_eq_of_rightOptEdge_eq hSi hLi (hre.trans hspec.2.2.1.symm)
  have hcard_le := hspec.2.2.2 S hS hboth hre
  have hScard := P.card_eq_rightEnd_sub_leftEnd hSi
  have hLcard := P.card_eq_rightEnd_sub_leftEnd hLi
  refine ⟨by rw [hSEq, hLEq, P.interval_subset_iff habS (by omega)]; omega, fun hge => ?_⟩
  have hlEq : P.leftEnd S = P.leftEnd L := by omega
  rw [hSEq, hLEq, hlEq, hrEq]

theorem rightCutOfEdge_spec {η : ℝ} {e : Sym2 V} {R : Finset V}
    (hR : P.rightCutOfEdge η e = some R) :
    P.IsZNearMinCut η R ∧ P.CrossedOnBothSides η R ∧ P.leftOptEdge R = e ∧
    ∀ S, P.IsZNearMinCut η S → P.CrossedOnBothSides η S → P.leftOptEdge S = e →
      S.card ≤ R.card := by
  classical
  unfold rightCutOfEdge at hR
  dsimp only at hR
  set F := univ.filter fun S =>
    P.IsZNearMinCut η S ∧ P.CrossedOnBothSides η S ∧ P.leftOptEdge S = e
  split_ifs at hR with hne
  simp only [Option.some.injEq] at hR
  set k := (F.image Finset.card).max' (hne.image Finset.card)
  set Fmax := F.filter fun S => S.card = k
  have hmax : Fmax.Nonempty := by
    obtain ⟨S, hS, hSk⟩ := mem_image.mp (max'_mem _ (hne.image Finset.card))
    exact ⟨S, mem_filter.mpr ⟨hS, hSk⟩⟩
  have hspec := hmax.choose_spec
  rw [hR] at hspec
  have hmemF := (mem_filter.mp hspec).1
  have hcard := (mem_filter.mp hspec).2
  have hpred := (mem_filter.mp hmemF).2
  refine ⟨hpred.1, hpred.2.1, hpred.2.2, fun S hS hboth hle => ?_⟩
  rw [hcard]
  exact le_max' _ _ (mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _, hS, hboth, hle⟩))

theorem rightCutOfEdge_exists {η : ℝ} {S : Finset V} (hS : P.IsZNearMinCut η S)
    (hboth : P.CrossedOnBothSides η S) :
    ∃ R, P.rightCutOfEdge η (P.leftOptEdge S) = some R := by
  classical
  unfold rightCutOfEdge
  have hne : (univ.filter fun C =>
      P.IsZNearMinCut η C ∧ P.CrossedOnBothSides η C ∧ P.leftOptEdge C = P.leftOptEdge S).Nonempty :=
    ⟨S, mem_filter.mpr ⟨mem_univ _, hS, hboth, rfl⟩⟩
  simp only [hne, ↓reduceDIte]
  exact ⟨_, rfl⟩

/-- Uniqueness and inclusion-maximality of `R(e*)`: every candidate `S` is a subset of `R`, and
any candidate of maximum cardinality equals `R`. -/
theorem rightCutOfEdge_subset_and_unique {η : ℝ} (hη : η < 1) {e : Sym2 V} {R S : Finset V}
    (hR : P.rightCutOfEdge η e = some R)
    (hS : P.IsZNearMinCut η S) (hboth : P.CrossedOnBothSides η S) (hle : P.leftOptEdge S = e) :
    S ⊆ R ∧ (R.card ≤ S.card → S = R) := by
  have hspec := P.rightCutOfEdge_spec hR
  have hSi := P.isOptInterval_of_isZNearMinCut hη hS
  have hRi := P.isOptInterval_of_isZNearMinCut hη hspec.1
  obtain ⟨_, habS, hbS, hSEq⟩ := P.eq_interval_leftEnd_rightEnd hSi
  obtain ⟨_, habR, hbR, hREq⟩ := P.eq_interval_leftEnd_rightEnd hRi
  have hlEq : P.leftEnd S = P.leftEnd R :=
    P.leftEnd_eq_of_leftOptEdge_eq hSi hRi (hle.trans hspec.2.2.1.symm)
  have hcard_le := hspec.2.2.2 S hS hboth hle
  have hScard := P.card_eq_rightEnd_sub_leftEnd hSi
  have hRcard := P.card_eq_rightEnd_sub_leftEnd hRi
  refine ⟨by rw [hSEq, hREq, P.interval_subset_iff habS (by omega)]; omega, fun hge => ?_⟩
  have hrEq : P.rightEnd S = P.rightEnd R := by omega
  rw [hSEq, hREq, hlEq, hrEq]

end PolygonSetting

end -- public section

end MetricTSP
