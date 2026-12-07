module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Kempe, Sixie Yu, Yevgeniy
   Vorobeychik, "Inducing Equilibria in Networked Public Goods Games through Network Structure
   Modification", arXiv:2002.10627, https://arxiv.org/abs/2002.10627. Original paper copyright
   (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Basic.ENNReal.Basic

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith

/-!
# Binary Networked Public Goods Games and Investment Degree Sets

Formalizes the game-theoretic model of Section 2 (`sec:model`) of David Kempe, Sixie Yu, and
Yevgeniy Vorobeychik, *Inducing Equilibria in Networked Public Goods Games through Network
Structure Modification* (`arXiv:2002.10627`):

- Discrete concavity, convexity, and generalized sigmoid externality functions, together with
  Lemma 2.1 (`lemma:D_i`) characterizing induced investment degree sets
  (`lemma_degree_set_forward`, `lemma_degree_set_converse`).
- Binary Networked Public Goods (BNPG) games (`BNPGGame`), pure strategy Nash equilibria with
  investment-favoring tie-breaking (`BNPGGame.IsPSNE`, Definition 2.1 `defn:PSNE`), and their
  degree-set characterization (`BNPGGame.isPSNE_iff_inducedDegreeSet`).
- Network Design for BNPG (Definition 2.2 `def:main-problem-functions`), Network Design for
  Degree Sets `NDDS` (Definition 2.3 `def:realize`), the four target PSNE classes (`psneAll`,
  `psneExact`, `psneSuperset`, `psneAtLeast`), and the equivalence
  `hasBNPGDesign_iff_hasNDDSDesign`.
-/

public section

namespace Papers.arxiv_2002_10627

/-! ### Discrete externality functions and Lemma 2.1 (`lemma:D_i`) -/

/-- Discrete forward difference `Δg(z) = g(z + 1) - g(z)`. -/
def discreteDeriv (g : ℕ → ℝ) (z : ℕ) : ℝ :=
  g (z + 1) - g z

/-- Non-negativity of `g` on `{0, …, n}`. -/
def IsNonNegOn (n : ℕ) (g : ℕ → ℝ) : Prop :=
  ∀ z ≤ n, 0 ≤ g z

/-- Non-decreasing monotonicity of `g` on `{0, …, n}`. -/
def IsNonDecreasingOn (n : ℕ) (g : ℕ → ℝ) : Prop :=
  ∀ a b, a ≤ b → b ≤ n → g a ≤ g b

/-- Discrete concavity on `{0, …, n}`: the discrete derivative `Δg` is non-increasing on
`{0, …, n - 1}`. -/
def IsConcaveOn (n : ℕ) (g : ℕ → ℝ) : Prop :=
  ∀ z, z + 1 < n → discreteDeriv g (z + 1) ≤ discreteDeriv g z

/-- Discrete convexity on `{0, …, n}`: the discrete derivative `Δg` is non-decreasing on
`{0, …, n - 1}`. -/
def IsConvexOn (n : ℕ) (g : ℕ → ℝ) : Prop :=
  ∀ z, z + 1 < n → discreteDeriv g z ≤ discreteDeriv g (z + 1)

/-- Generalized discrete sigmoid on `{0, …, n}`: there exists `zHat ≤ n` such that `g` is
convex on `{0, …, zHat}` and concave on `{zHat, …, n}`. -/
def IsSigmoidOn (n : ℕ) (g : ℕ → ℝ) : Prop :=
  ∃ zHat ≤ n,
    (∀ z, z + 1 < zHat → discreteDeriv g z ≤ discreteDeriv g (z + 1)) ∧
    (∀ z, zHat ≤ z → z + 1 < n → discreteDeriv g (z + 1) ≤ discreteDeriv g z)

/-- Every concave function on `{0, …, n}` is sigmoid (with `zHat = 0`). -/
theorem IsConcaveOn.isSigmoidOn {n : ℕ} {g : ℕ → ℝ} (h : IsConcaveOn n g) :
    IsSigmoidOn n g :=
  ⟨0, Nat.zero_le n, fun _ hz ↦ by omega, fun z _ hz ↦ h z hz⟩

/-- Every convex function on `{0, …, n}` is sigmoid (with `zHat = n`). -/
theorem IsConvexOn.isSigmoidOn {n : ℕ} {g : ℕ → ℝ} (h : IsConvexOn n g) :
    IsSigmoidOn n g :=
  ⟨n, le_rfl, fun z hz ↦ h z hz, fun _ hge hlt ↦ by omega⟩

/-- A subset `D ⊆ {0, …, n - 1}` is downward-closed. -/
def IsDownwardClosed (n : ℕ) (D : Finset ℕ) : Prop :=
  (∀ z ∈ D, z < n) ∧ ∀ a b, a ≤ b → b ∈ D → a ∈ D

/-- A subset `D ⊆ {0, …, n - 1}` is upward-closed inside `{0, …, n - 1}`. -/
def IsUpwardClosed (n : ℕ) (D : Finset ℕ) : Prop :=
  (∀ z ∈ D, z < n) ∧ ∀ a b, a ≤ b → b < n → a ∈ D → b ∈ D

/-- A subset `D ⊆ {0, …, n - 1}` is a discrete interval. -/
def IsInterval (n : ℕ) (D : Finset ℕ) : Prop :=
  (∀ z ∈ D, z < n) ∧ ∀ a b c, a ≤ b → b ≤ c → a ∈ D → c ∈ D → b ∈ D

/-- Characterization of `IsDownwardClosed`. -/
theorem isDownwardClosed_iff {n : ℕ} {D : Finset ℕ} :
    IsDownwardClosed n D ↔ (∀ z ∈ D, z < n) ∧ ∀ a b, a ≤ b → b ∈ D → a ∈ D := by
  rfl

/-- Characterization of `IsUpwardClosed`. -/
theorem isUpwardClosed_iff {n : ℕ} {D : Finset ℕ} :
    IsUpwardClosed n D ↔ (∀ z ∈ D, z < n) ∧ ∀ a b, a ≤ b → b < n → a ∈ D → b ∈ D := by
  rfl

/-- Characterization of `IsInterval`. -/
theorem isInterval_iff {n : ℕ} {D : Finset ℕ} :
    IsInterval n D ↔
      (∀ z ∈ D, z < n) ∧ ∀ a b c, a ≤ b → b ≤ c → a ∈ D → c ∈ D → b ∈ D := by
  rfl

/-- Every downward-closed subset of `{0, …, n - 1}` is an interval. -/
theorem IsDownwardClosed.isInterval {n : ℕ} {D : Finset ℕ} (h : IsDownwardClosed n D) :
    IsInterval n D :=
  ⟨h.1, fun _ b c _ hbc _ hc ↦ h.2 b c hbc hc⟩

/-- Every upward-closed subset of `{0, …, n - 1}` is an interval. -/
theorem IsUpwardClosed.isInterval {n : ℕ} {D : Finset ℕ} (h : IsUpwardClosed n D) :
    IsInterval n D :=
  ⟨h.1, fun a b c hab hbc ha hc ↦ h.2 a b hab (hbc.trans_lt (h.1 c hc)) ha⟩

/-- The investment degree set `D_i = {z < n | g(z + 1) - g(z) ≥ c}` induced by externality
function `g` and investment cost `c`. -/
noncomputable def inducedDegreeSet (n : ℕ) (g : ℕ → ℝ) (c : ℝ) : Finset ℕ := by
  classical
  exact (Finset.range n).filter fun z ↦ c ≤ discreteDeriv g z

/-- Characterization of membership in `inducedDegreeSet`. -/
theorem mem_inducedDegreeSet_iff {n : ℕ} {g : ℕ → ℝ} {c : ℝ} {z : ℕ} :
    z ∈ inducedDegreeSet n g c ↔ z < n ∧ c ≤ discreteDeriv g z := by
  classical
  simp [inducedDegreeSet]

private theorem discreteDeriv_antitone_of_concave {n : ℕ} {g : ℕ → ℝ} {lo : ℕ}
    (h : ∀ z, lo ≤ z → z + 1 < n → discreteDeriv g (z + 1) ≤ discreteDeriv g z)
    {a b : ℕ} (hlo : lo ≤ a) (hab : a ≤ b) (hb : b < n) :
    discreteDeriv g b ≤ discreteDeriv g a := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hab
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep := h (a + k) (by omega) (by omega)
    have hprev := ih (by omega) (by omega)
    rw [← Nat.add_assoc]
    linarith

private theorem discreteDeriv_monotone_of_convex {hi : ℕ} {g : ℕ → ℝ}
    (h : ∀ z, z + 1 < hi → discreteDeriv g z ≤ discreteDeriv g (z + 1))
    {a b : ℕ} (hab : a ≤ b) (hb : b < hi) :
    discreteDeriv g a ≤ discreteDeriv g b := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hab
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep := h (a + k) (by omega)
    have hprev := ih (by omega) (by omega)
    rw [← Nat.add_assoc]
    linarith

/-- **Lemma 2.1 (forward direction, `lemma:D_i`)**: Every externality function `g` on
`{0, …, n}` and cost `c` determines a unique investment degree set `D ⊆ {0, …, n - 1}` such
that investing (`x_i = 1`) is a best response to `z` investing neighbors iff `z ∈ D`.
Moreover, concave/convex/sigmoid `g` yield downward-closed/upward-closed/interval `D`. -/
theorem lemma_degree_set_forward (n : ℕ) (g : ℕ → ℝ) (c : ℝ) :
    (∃! D : Finset ℕ, (∀ z ∈ D, z < n) ∧
      ∀ z < n, (g (z + 1) - c ≥ g z ↔ z ∈ D)) ∧
    (IsConcaveOn n g → IsDownwardClosed n (inducedDegreeSet n g c)) ∧
    (IsConvexOn n g → IsUpwardClosed n (inducedDegreeSet n g c)) ∧
    (IsSigmoidOn n g → IsInterval n (inducedDegreeSet n g c)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨inducedDegreeSet n g c,
      ⟨fun z hz ↦ (mem_inducedDegreeSet_iff.mp hz).1, fun z hz ↦ ?_⟩, fun D' ⟨hD'lt, hD'⟩ ↦ ?_⟩
    · rw [mem_inducedDegreeSet_iff]
      simp only [hz, true_and, discreteDeriv, ge_iff_le]
      constructor <;> intro h <;> linarith
    · ext z
      rw [mem_inducedDegreeSet_iff]
      by_cases hz : z < n
      · rw [← hD' z hz]
        simp only [hz, true_and, discreteDeriv, ge_iff_le]
        constructor <;> intro h <;> linarith
      · exact ⟨fun h ↦ (hz (hD'lt z h)).elim, fun h ↦ (hz h.1).elim⟩
  · intro hconc
    refine ⟨fun z hz ↦ (mem_inducedDegreeSet_iff.mp hz).1, fun a b hab hb ↦ ?_⟩
    obtain ⟨hblt, hbc⟩ := mem_inducedDegreeSet_iff.mp hb
    rw [mem_inducedDegreeSet_iff]
    refine ⟨hab.trans_lt hblt, hbc.trans ?_⟩
    exact discreteDeriv_antitone_of_concave (fun z _ hz ↦ hconc z hz) (Nat.zero_le a) hab hblt
  · intro hconv
    refine ⟨fun z hz ↦ (mem_inducedDegreeSet_iff.mp hz).1, fun a b hab hblt ha ↦ ?_⟩
    obtain ⟨_, hac⟩ := mem_inducedDegreeSet_iff.mp ha
    rw [mem_inducedDegreeSet_iff]
    refine ⟨hblt, hac.trans ?_⟩
    exact discreteDeriv_monotone_of_convex hconv hab hblt
  · rintro ⟨zHat, hzHat, hconv, hconc⟩
    refine ⟨fun z hz ↦ (mem_inducedDegreeSet_iff.mp hz).1, fun a b d hab hbd ha hd ↦ ?_⟩
    obtain ⟨_, hac⟩ := mem_inducedDegreeSet_iff.mp ha
    obtain ⟨hdlt, hdc⟩ := mem_inducedDegreeSet_iff.mp hd
    rw [mem_inducedDegreeSet_iff]
    refine ⟨hbd.trans_lt hdlt, ?_⟩
    by_cases hb : b < zHat
    · exact hac.trans (discreteDeriv_monotone_of_convex hconv hab hb)
    · exact hdc.trans (discreteDeriv_antitone_of_concave hconc (Nat.le_of_not_lt hb) hbd hdlt)

/-- Realizing externality function for the converse of Lemma 2.1: `g(0) = 0` and
`Δg(z) = 2` if `z ∈ D`, else `0`. -/
def realizingExternality (D : Finset ℕ) (z : ℕ) : ℝ :=
  2 * (((Finset.range z).filter (· ∈ D)).card : ℝ)

private theorem discreteDeriv_realizingExternality (D : Finset ℕ) (z : ℕ) :
    discreteDeriv (realizingExternality D) z = if z ∈ D then 2 else 0 := by
  unfold discreteDeriv realizingExternality
  rw [Finset.range_add_one, Finset.filter_insert]
  split_ifs with hz
  · rw [Finset.card_insert_of_notMem (by simp)]
    push_cast
    ring
  · ring

/-- **Lemma 2.1 (converse direction, `lemma:D_i`)**: Every set `D ⊆ {0, …, n - 1}` is realized
by a non-negative non-decreasing externality function `g` and cost `c = 1`, which is
respectively concave, convex, or sigmoid whenever `D` is downward-closed, upward-closed, or
an interval. -/
theorem lemma_degree_set_converse (n : ℕ) (D : Finset ℕ) (hD : ∀ z ∈ D, z < n) :
    ∃ (g : ℕ → ℝ) (c : ℝ),
      IsNonNegOn n g ∧
      IsNonDecreasingOn n g ∧
      (∀ z < n, g (z + 1) - c ≥ g z ↔ z ∈ D) ∧
      (IsDownwardClosed n D → IsConcaveOn n g) ∧
      (IsUpwardClosed n D → IsConvexOn n g) ∧
      (IsInterval n D → IsSigmoidOn n g) := by
  refine ⟨realizingExternality D, 1, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro z _
    unfold realizingExternality
    positivity
  · intro a b hab _
    unfold realizingExternality
    have hsub : (Finset.range a).filter (· ∈ D) ⊆ (Finset.range b).filter (· ∈ D) :=
      Finset.filter_subset_filter _ (Finset.range_mono hab)
    have hcard : ((Finset.range a).filter (· ∈ D)).card ≤
        ((Finset.range b).filter (· ∈ D)).card := Finset.card_le_card hsub
    have hcast : (((Finset.range a).filter (· ∈ D)).card : ℝ) ≤
        (((Finset.range b).filter (· ∈ D)).card : ℝ) := by exact_mod_cast hcard
    linarith
  · intro z _
    have hdiff := discreteDeriv_realizingExternality D z
    unfold discreteDeriv at hdiff
    by_cases hz : z ∈ D
    · simp only [hz, ↓reduceIte] at hdiff
      simp only [hz, iff_true, ge_iff_le]
      linarith
    · simp only [hz, ↓reduceIte] at hdiff
      simp only [hz, iff_false, ge_iff_le, not_le]
      linarith
  · intro hdown z hz
    rw [discreteDeriv_realizingExternality, discreteDeriv_realizingExternality]
    split_ifs with h1 h2
    · linarith
    · exact absurd (hdown.2 z (z + 1) (Nat.le_succ z) h1) h2
    · linarith
    · linarith
  · intro hup z hz
    rw [discreteDeriv_realizingExternality, discreteDeriv_realizingExternality]
    split_ifs with h1 h2
    · linarith
    · exact absurd (hup.2 z (z + 1) (Nat.le_succ z) hz h1) h2
    · linarith
    · linarith
  · intro hint
    by_cases hne : D.Nonempty
    · refine ⟨D.max' hne, (hD _ (Finset.max'_mem D hne)).le, ?_, ?_⟩
      · intro z hz
        rw [discreteDeriv_realizingExternality, discreteDeriv_realizingExternality]
        split_ifs with h1 h2
        · linarith
        · have hmem := hint.2 z (z + 1) (D.max' hne) (Nat.le_succ z) hz.le h1
            (Finset.max'_mem D hne)
          exact absurd hmem h2
        · linarith
        · linarith
      · intro z hz _
        rw [discreteDeriv_realizingExternality, discreteDeriv_realizingExternality]
        have hnot : z + 1 ∉ D := fun hmem ↦ by
          have hle := Finset.le_max' D (z + 1) hmem
          omega
        simp only [hnot, ↓reduceIte]
        split_ifs <;> linarith
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      subst hne
      refine ⟨0, Nat.zero_le n, fun _ hz ↦ by omega, fun z _ _ ↦ ?_⟩
      simp [discreteDeriv_realizingExternality]

/-! ### Binary Networked Public Goods Games (Section 2.1, Definition `defn:PSNE`) -/

/-- A Binary Networked Public Goods (BNPG) game on a finite player set `V`. -/
structure BNPGGame (V : Type*) [Fintype V] where
  /-- Underlying interaction graph `G = (V, E)`. -/
  graph : SimpleGraph V
  /-- Externality functions `g_i : {0, …, |V|} → ℝ`. -/
  ext : V → ℕ → ℝ
  /-- Investment costs `c_i : ℝ`. -/
  cost : V → ℝ
  /-- Each `g_i` is non-negative on `{0, …, |V|}`. -/
  ext_nonneg : ∀ i, IsNonNegOn (Fintype.card V) (ext i)
  /-- Each `g_i` is non-decreasing on `{0, …, |V|}`. -/
  ext_mono : ∀ i, IsNonDecreasingOn (Fintype.card V) (ext i)

/-- The set of investing players associated with a binary action profile `x : V → Bool`. -/
def investingSet {V : Type*} [Fintype V] (x : V → Bool) : Finset V :=
  Finset.univ.filter fun j ↦ x j = true

/-- Number of investing neighbors `n_i^{G, I} = |N_i^G ∩ I|` of player `i`. -/
def investingNeighbors {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    (I : Finset V) (i : V) : ℕ :=
  (I.filter (G.Adj i)).card

/-- Number of investing neighbors is strictly less than `|V|`. -/
theorem investingNeighbors_lt_card {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (I : Finset V) (i : V) :
    investingNeighbors G I i < Fintype.card V := by
  classical
  unfold investingNeighbors
  have hsub : I.filter (G.Adj i) ⊆ Finset.univ.erase i := by
    intro j hj
    rw [Finset.mem_erase]
    have hadj := (Finset.mem_filter.mp hj).2
    exact ⟨hadj.ne.symm, Finset.mem_univ j⟩
  have hle := Finset.card_le_card hsub
  rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ] at hle
  have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨i⟩
  omega

/-- Utility `U_i(x) = g_i(x_i + n_i^x) - c_i * x_i` (Equation `eq:utility`). -/
def BNPGGame.utility {V : Type*} [Fintype V] (Γ : BNPGGame V) [DecidableRel Γ.graph.Adj]
    (x : V → Bool) (i : V) : ℝ :=
  Γ.ext i ((x i).toNat + investingNeighbors Γ.graph (investingSet x) i) -
    Γ.cost i * ((x i).toNat : ℝ)

/-- **Definition 2.1 (`defn:PSNE`)**: A pure strategy Nash equilibrium (PSNE) of a BNPG game,
with tie-breaking in favor of investing (`x_i = 1`). -/
def BNPGGame.IsPSNE {V : Type*} [Fintype V] [DecidableEq V] (Γ : BNPGGame V)
    [DecidableRel Γ.graph.Adj] (x : V → Bool) : Prop :=
  ∀ i : V,
    Γ.utility x i > Γ.utility (Function.update x i (!x i)) i ∨
    (Γ.utility x i = Γ.utility (Function.update x i (!x i)) i ∧ x i = true)

private theorem investingNeighbors_update_self {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x : V → Bool) (i : V) (b : Bool) :
    investingNeighbors G (investingSet (Function.update x i b)) i =
      investingNeighbors G (investingSet x) i := by
  unfold investingNeighbors investingSet
  congr 1
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  by_cases hji : j = i
  · subst hji
    simp
  · simp [Function.update_of_ne hji]

/-- Characterization of PSNE in terms of induced investment degree sets `D_i`. -/
theorem BNPGGame.isPSNE_iff_inducedDegreeSet {V : Type*} [Fintype V] [DecidableEq V]
    (Γ : BNPGGame V) [DecidableRel Γ.graph.Adj] (x : V → Bool) :
    Γ.IsPSNE x ↔
      (∀ i ∈ investingSet x,
        investingNeighbors Γ.graph (investingSet x) i ∈
          inducedDegreeSet (Fintype.card V) (Γ.ext i) (Γ.cost i)) ∧
      (∀ i ∉ investingSet x,
        investingNeighbors Γ.graph (investingSet x) i ∉
          inducedDegreeSet (Fintype.card V) (Γ.ext i) (Γ.cost i)) := by
  unfold BNPGGame.IsPSNE BNPGGame.utility
  constructor
  · intro h
    constructor <;> intro i hi
    · have hxi : x i = true := (Finset.mem_filter.mp hi).2
      have hi' := h i
      rw [investingNeighbors_update_self] at hi'
      simp only [hxi, Bool.not_true, Function.update_self, Bool.toNat_true, Bool.toNat_false,
        Nat.cast_one, Nat.cast_zero, mul_one, mul_zero, sub_zero, zero_add, Nat.add_comm 1,
        and_true, gt_iff_lt] at hi'
      rw [mem_inducedDegreeSet_iff]
      refine ⟨investingNeighbors_lt_card Γ.graph _ i, ?_⟩
      unfold discreteDeriv
      rcases hi' with hlt | heq <;> linarith
    · have hxi : x i = false := by
        simp only [investingSet, Finset.mem_filter, Finset.mem_univ, true_and] at hi
        cases hx : x i <;> simp_all
      have hi' := h i
      rw [investingNeighbors_update_self] at hi'
      simp only [hxi, Bool.not_false, Function.update_self, Bool.toNat_true, Bool.toNat_false,
        Nat.cast_one, Nat.cast_zero, mul_one, mul_zero, sub_zero, zero_add, Nat.add_comm 1,
        Bool.false_eq_true, and_false, or_false, gt_iff_lt] at hi'
      rw [mem_inducedDegreeSet_iff]
      rintro ⟨_, hle⟩
      unfold discreteDeriv at hle
      linarith
  · rintro ⟨hin, hout⟩ i
    rw [investingNeighbors_update_self]
    cases hxi : x i
    · have hnot : i ∉ investingSet x := by simp [investingSet, hxi]
      have hmem := hout i hnot
      rw [mem_inducedDegreeSet_iff] at hmem
      have hlt := investingNeighbors_lt_card Γ.graph (investingSet x) i
      have hnotle : ¬ Γ.cost i ≤ discreteDeriv (Γ.ext i)
          (investingNeighbors Γ.graph (investingSet x) i) := fun hc ↦ hmem ⟨hlt, hc⟩
      unfold discreteDeriv at hnotle
      left
      simp only [Function.update_self, Bool.not_false, Bool.toNat_false, Bool.toNat_true,
        Nat.cast_zero, Nat.cast_one, mul_zero, mul_one, sub_zero, zero_add, Nat.add_comm 1,
        gt_iff_lt]
      linarith
    · have hmem : i ∈ investingSet x := by simp [investingSet, hxi]
      have hd := (mem_inducedDegreeSet_iff.mp (hin i hmem)).2
      unfold discreteDeriv at hd
      simp only [Function.update_self, Bool.not_true, Bool.toNat_true, Bool.toNat_false,
        Nat.cast_one, Nat.cast_zero, mul_one, mul_zero, sub_zero, zero_add, Nat.add_comm 1,
        and_true, gt_iff_lt]
      rcases lt_or_eq_of_le hd with hlt | heq
      · left; linarith
      · right; linarith

/-! ### Target PSNE classes and Network Design Definitions -/

/-- Target class `all`: every player invests. -/
def psneAll {V : Type*} [Fintype V] : Set (Finset V) :=
  {Finset.univ}

/-- Target class `= S`: exactly the players in `S` invest. -/
def psneExact {V : Type*} (S : Finset V) : Set (Finset V) :=
  {S}

/-- Target class `⊇ S`: at least the players in `S` invest. -/
def psneSuperset {V : Type*} (S : Finset V) : Set (Finset V) :=
  {I | S ⊆ I}

/-- Target class `≥ r`: at least `r` players invest. -/
def psneAtLeast {V : Type*} (r : ℕ) : Set (Finset V) :=
  {I | r ≤ I.card}

/-- Total cost `∑_{e ∈ E △ E'} γ_e` of modifying graph `G'` into graph `G`. -/
noncomputable def modCost {V : Type*} [Fintype V] (G' G : SimpleGraph V)
    (γ : Sym2 V → ENNReal) : ENNReal := by
  classical
  exact ∑ e ∈ symmDiff G'.edgeFinset G.edgeFinset, γ e

/-- **Definition 2.2 (`def:main-problem-functions`)**: Network Design for BNPG — there exists
a modified graph `G` of modification cost at most `B` whose BNPG game admits a PSNE in `X`. -/
def HasBNPGDesign {V : Type*} [Fintype V] [DecidableEq V]
    (Γ : BNPGGame V) (γ : Sym2 V → ENNReal) (B : ENNReal) (X : Set (Finset V)) : Prop :=
  ∃ G : SimpleGraph V, modCost Γ.graph G γ ≤ B ∧
    ∃ x : V → Bool, investingSet x ∈ X ∧
      let _ : DecidableRel G.Adj := Classical.decRel G.Adj
      ({ Γ with graph := G } : BNPGGame V).IsPSNE x

/-- Equilibrium condition on `I` for degree sets `D`: every `i ∈ I` has `|N_i^G ∩ I| ∈ D_i`
and every `i ∉ I` has `|N_i^G ∩ I| ∉ D_i`. -/
def IsDegreeSetEquilibrium {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    (D : V → Finset ℕ) (I : Finset V) : Prop :=
  (∀ i ∈ I, investingNeighbors G I i ∈ D i) ∧
  (∀ i ∉ I, investingNeighbors G I i ∉ D i)

/-- **Definition 2.3 (`def:realize`)**: Network Design for Degree Sets (`NDDS`) — there exists
a modified graph `G` of cost at most `B` and an investing set `I ∈ X` satisfying the degree-set
equilibrium conditions. -/
def HasNDDSDesign {V : Type*} [Fintype V] (G' : SimpleGraph V)
    (D : V → Finset ℕ) (γ : Sym2 V → ENNReal) (B : ENNReal) (X : Set (Finset V)) : Prop :=
  ∃ G : SimpleGraph V, modCost G' G γ ≤ B ∧
    ∃ I ∈ X,
      let _ : DecidableRel G.Adj := Classical.decRel G.Adj
      IsDegreeSetEquilibrium G D I

/-- Equivalence between Network Design for BNPG (Definition 2.2) and NDDS (Definition 2.3) via
induced investment degree sets (Lemma 2.1). -/
theorem hasBNPGDesign_iff_hasNDDSDesign {V : Type*} [Fintype V] [DecidableEq V]
    (Γ : BNPGGame V) (γ : Sym2 V → ENNReal) (B : ENNReal) (X : Set (Finset V)) :
    HasBNPGDesign Γ γ B X ↔
      HasNDDSDesign Γ.graph
        (fun i ↦ inducedDegreeSet (Fintype.card V) (Γ.ext i) (Γ.cost i)) γ B X := by
  classical
  constructor
  · rintro ⟨G, hcost, x, hxX, hpsne⟩
    refine ⟨G, hcost, investingSet x, hxX, ?_⟩
    have hiff := ({ Γ with graph := G } : BNPGGame V).isPSNE_iff_inducedDegreeSet x
    simpa [IsDegreeSetEquilibrium] using hiff.mp hpsne
  · rintro ⟨G, hcost, I, hIX, heq⟩
    let x : V → Bool := fun i ↦ decide (i ∈ I)
    have hxI : investingSet x = I := by
      ext i
      simp [investingSet, x]
    refine ⟨G, hcost, x, hxI ▸ hIX, ?_⟩
    have hiff := ({ Γ with graph := G } : BNPGGame V).isPSNE_iff_inducedDegreeSet x
    rw [hiff]
    simpa [IsDegreeSetEquilibrium, hxI] using heq

/-- For `psneAll`, `investingNeighbors G univ i` equals `G.degree i`. -/
theorem investingNeighbors_univ_eq_degree {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (i : V) :
    investingNeighbors G Finset.univ i = G.degree i := by
  unfold investingNeighbors SimpleGraph.degree SimpleGraph.neighborFinset SimpleGraph.neighborSet
  congr 1
  ext j
  simp

/-- Characterization of `investingNeighbors`. -/
theorem investingNeighbors_eq_card_filter {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    (I : Finset V) (i : V) :
    investingNeighbors G I i = (I.filter (G.Adj i)).card := by
  rfl

/-- Characterization of `modCost`. -/
theorem modCost_eq_sum_symmDiff {V : Type*} [Fintype V] [DecidableEq V] (G' G : SimpleGraph V)
    [DecidableRel G'.Adj] [DecidableRel G.Adj] (γ : Sym2 V → ENNReal) :
    modCost G' G γ = ∑ e ∈ symmDiff G'.edgeFinset G.edgeFinset, γ e := by
  classical
  unfold modCost
  congr 1
  ext e
  simp only [Finset.mem_symmDiff, SimpleGraph.mem_edgeFinset]

/-- Characterization of membership in `psneAll`. -/
theorem mem_psneAll_iff {V : Type*} [Fintype V] {I : Finset V} :
    I ∈ psneAll ↔ I = Finset.univ := by
  rfl

/-- Characterization of membership in `psneExact`. -/
theorem mem_psneExact_iff {V : Type*} {S I : Finset V} :
    I ∈ psneExact S ↔ I = S := by
  rfl

/-- Characterization of membership in `psneSuperset`. -/
theorem mem_psneSuperset_iff {V : Type*} {S I : Finset V} :
    I ∈ psneSuperset S ↔ S ⊆ I := by
  rfl

/-- Characterization of membership in `psneAtLeast`. -/
theorem mem_psneAtLeast_iff {V : Type*} {r : ℕ} {I : Finset V} :
    I ∈ psneAtLeast r ↔ r ≤ I.card := by
  rfl

/-- Characterization of `IsDegreeSetEquilibrium`. -/
theorem isDegreeSetEquilibrium_iff {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    (D : V → Finset ℕ) (I : Finset V) :
    IsDegreeSetEquilibrium G D I ↔
      (∀ i ∈ I, investingNeighbors G I i ∈ D i) ∧
      (∀ i ∉ I, investingNeighbors G I i ∉ D i) := by
  rfl

/-- `IsDegreeSetEquilibrium` is invariant under graph equality and `DecidableRel` instances. -/
theorem isDegreeSetEquilibrium_congr {V : Type*} {G₁ G₂ : SimpleGraph V} (hG : G₁ = G₂)
    [inst₁ : DecidableRel G₁.Adj] [inst₂ : DecidableRel G₂.Adj]
    (D : V → Finset ℕ) (I : Finset V) :
    IsDegreeSetEquilibrium G₁ D I ↔ IsDegreeSetEquilibrium G₂ D I := by
  subst hG
  rw [Subsingleton.elim inst₁ inst₂]

/-- Characterization of `HasNDDSDesign`. -/
theorem hasNDDSDesign_iff {V : Type*} [Fintype V] (G' : SimpleGraph V)
    (D : V → Finset ℕ) (γ : Sym2 V → ENNReal) (B : ENNReal) (X : Set (Finset V)) :
    HasNDDSDesign G' D γ B X ↔
      ∃ G : SimpleGraph V, modCost G' G γ ≤ B ∧
        ∃ I ∈ X,
          let _ : DecidableRel G.Adj := Classical.decRel G.Adj
          IsDegreeSetEquilibrium G D I := by
  rfl

/-- For `psneAll`, `HasNDDSDesign` simplifies to achieving `G.degree i ∈ D i` for all `i`. -/
theorem hasNDDSDesign_psneAll_iff {V : Type*} [Fintype V] (G' : SimpleGraph V)
    (D : V → Finset ℕ) (γ : Sym2 V → ENNReal) (B : ENNReal) :
    HasNDDSDesign G' D γ B psneAll ↔
      ∃ G : SimpleGraph V, modCost G' G γ ≤ B ∧
        let _ : DecidableRel G.Adj := Classical.decRel G.Adj
        ∀ i : V, G.degree i ∈ D i := by
  classical
  unfold HasNDDSDesign psneAll IsDegreeSetEquilibrium
  constructor
  · rintro ⟨G, hcost, I, hI, hin, _⟩
    rw [Set.mem_singleton_iff] at hI
    subst hI
    refine ⟨G, hcost, fun i ↦ ?_⟩
    rw [← investingNeighbors_univ_eq_degree]
    exact hin i (Finset.mem_univ i)
  · rintro ⟨G, hcost, hdeg⟩
    refine ⟨G, hcost, Finset.univ, Set.mem_singleton _, fun i _ ↦ ?_, fun i hi ↦
      (hi (Finset.mem_univ i)).elim⟩
    rw [investingNeighbors_univ_eq_degree]
    exact hdeg i

/-! ### Semantic Characterization Lemmas for Model Predicates -/

/-- Evaluation of the discrete forward difference `Δg(z) = g(z + 1) - g(z)`. -/
theorem discreteDeriv_eq (g : ℕ → ℝ) (z : ℕ) :
    discreteDeriv g z = g (z + 1) - g z := by
  rfl

/-- Semantic characterization of `IsNonNegOn`. -/
theorem isNonNegOn_iff {n : ℕ} {g : ℕ → ℝ} :
    IsNonNegOn n g ↔ ∀ z ≤ n, 0 ≤ g z := by
  rfl

/-- Semantic characterization of `IsNonDecreasingOn`. -/
theorem isNonDecreasingOn_iff {n : ℕ} {g : ℕ → ℝ} :
    IsNonDecreasingOn n g ↔ ∀ a b, a ≤ b → b ≤ n → g a ≤ g b := by
  rfl

/-- Semantic characterization of `IsConcaveOn`. -/
theorem isConcaveOn_iff {n : ℕ} {g : ℕ → ℝ} :
    IsConcaveOn n g ↔ ∀ z, z + 1 < n → discreteDeriv g (z + 1) ≤ discreteDeriv g z := by
  rfl

/-- Semantic characterization of `IsConvexOn`. -/
theorem isConvexOn_iff {n : ℕ} {g : ℕ → ℝ} :
    IsConvexOn n g ↔ ∀ z, z + 1 < n → discreteDeriv g z ≤ discreteDeriv g (z + 1) := by
  rfl

/-- Semantic characterization of `IsSigmoidOn`. -/
theorem isSigmoidOn_iff {n : ℕ} {g : ℕ → ℝ} :
    IsSigmoidOn n g ↔
      ∃ zHat ≤ n,
        (∀ z, z + 1 < zHat → discreteDeriv g z ≤ discreteDeriv g (z + 1)) ∧
        (∀ z, zHat ≤ z → z + 1 < n → discreteDeriv g (z + 1) ≤ discreteDeriv g z) := by
  rfl

/-- Evaluation of `realizingExternality`. -/
theorem realizingExternality_eq (D : Finset ℕ) (z : ℕ) :
    realizingExternality D z = 2 * (((Finset.range z).filter (· ∈ D)).card : ℝ) := by
  rfl

/-- Membership characterization of `investingSet`. -/
theorem mem_investingSet_iff {V : Type*} [Fintype V] {x : V → Bool} {i : V} :
    i ∈ investingSet x ↔ x i = true := by
  simp [investingSet]

/-- Evaluation of `BNPGGame.utility`. -/
theorem BNPGGame.utility_eq {V : Type*} [Fintype V] (Γ : BNPGGame V) [DecidableRel Γ.graph.Adj]
    (x : V → Bool) (i : V) :
    Γ.utility x i =
      Γ.ext i ((x i).toNat + investingNeighbors Γ.graph (investingSet x) i) -
        Γ.cost i * ((x i).toNat : ℝ) := by
  rfl

/-- Semantic characterization of `BNPGGame.IsPSNE`. -/
theorem BNPGGame.isPSNE_iff {V : Type*} [Fintype V] [DecidableEq V] (Γ : BNPGGame V)
    [DecidableRel Γ.graph.Adj] (x : V → Bool) :
    Γ.IsPSNE x ↔
      ∀ i : V,
        Γ.utility x i > Γ.utility (Function.update x i (!x i)) i ∨
        (Γ.utility x i = Γ.utility (Function.update x i (!x i)) i ∧ x i = true) := by
  rfl

/-- Semantic characterization of `HasBNPGDesign`. -/
theorem hasBNPGDesign_iff {V : Type*} [Fintype V] [DecidableEq V]
    (Γ : BNPGGame V) (γ : Sym2 V → ENNReal) (B : ENNReal) (X : Set (Finset V)) :
    HasBNPGDesign Γ γ B X ↔
      ∃ G : SimpleGraph V, modCost Γ.graph G γ ≤ B ∧
        ∃ x : V → Bool, investingSet x ∈ X ∧
          let _ : DecidableRel G.Adj := Classical.decRel G.Adj
          ({ Γ with graph := G } : BNPGGame V).IsPSNE x := by
  rfl

end Papers.arxiv_2002_10627
