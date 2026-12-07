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

public import Papers.arxiv_2002_10627.Blossom.Grow
public import Papers.arxiv_2002_10627.Blossom.ExpandUpdates

import Mathlib.Data.Finset.Card
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith

/-!
# Preservation and Potential Decrease for `doExpand`

This module proves that `doExpand` on a zero-dual Inner non-trivial blossom preserves
`BlossomRunningInv`, preserves `exposedCard`, and strictly decreases `phasePhi`.
-/

public section

namespace Papers.arxiv_2002_10627

/-- Ancestor-shifted depth function used in the `ForestInv` proof for `doExpand`. -/
private noncomputable def expandDepth (n : ℕ) (s : BlossomState) (r : BlossomRec)
    (b j : ℕ) (depth : ℕ → ℕ) (c : ℕ) : ℕ :=
  let shift := expandShift r.sub.length j
  let updIdx := expandUpdIdx r.sub.length j
  if h : ∃ idx ≤ shift, c = r.sub.getD (updIdx idx) 0 then
    depth b + h.choose
  else if (s.label.getD c 0 = 1 ∨ s.label.getD c 0 = 2) ∧ b ∈ pathFromRoot n s c then
    depth c + shift
  else depth c

/-- Forest-invariant Case A for `doExpand`: newly exposed sub-blossoms `c ∈ r.sub`. -/
private theorem expand_forest_sub {inst : MinWeightPMInst} {s : BlossomState}
    {k : Fin inst.cost.length} {r : BlossomRec}
    (hrun : BlossomRunningInv inst s)
    (hlb : s.label.getD (inst.cost.length + k.1) 0 = 2)
    (hget : s.blossoms.getD k.1 none = some r)
    (hz0 : r.z = 0)
    {depth : ℕ → ℕ}
    (hdepth : ∀ b, IsSurfaceBlossom inst.cost.length s b →
      let baseB := blossomBase inst.cost.length s.blossoms b
      (∃ hb : baseB < inst.cost.length,
        (⟨baseB, hb⟩ : Fin inst.cost.length) ∈ blossomVertSet inst.cost.length s.blossoms b ∧
        ∀ w : Fin inst.cost.length, w ∈ blossomVertSet inst.cost.length s.blossoms b →
          s.mate.getD baseB none ≠ some w.1) ∧
      (s.mate.getD baseB none = none →
        s.label.getD b 0 = 1 ∧ s.parentEdge.getD b none = none ∧
        s.root.getD b b = b ∧ depth b = 0) ∧
      (s.label.getD b 0 = 0 →
        s.parentEdge.getD b none = none ∧ s.root.getD b b = b ∧
        ∃ m : Fin inst.cost.length, s.mate.getD baseB none = some m.1 ∧
          let bm := s.surface.getD m.1 m.1
          bm ≠ b ∧ s.label.getD bm 0 = 0 ∧
          m.1 = blossomBase inst.cost.length s.blossoms bm) ∧
      (s.label.getD b 0 = 1 → (s.mate.getD baseB none).isSome →
        ∃ m : Fin inst.cost.length, s.mate.getD baseB none = some m.1 ∧
          let bm := s.surface.getD m.1 m.1
          bm ≠ b ∧ s.label.getD bm 0 = 2 ∧ s.parentEdge.getD b none = some (m.1, baseB) ∧
          s.root.getD b b = s.root.getD bm bm ∧ depth b = depth bm + 1 ∧ Even (depth b)) ∧
      (s.label.getD b 0 = 2 →
        (∃ p q : Fin inst.cost.length, s.parentEdge.getD b none = some (p.1, q.1) ∧
          let bp := s.surface.getD p.1 p.1
          bp ≠ b ∧ q ∈ blossomVertSet inst.cost.length s.blossoms b ∧ s.label.getD bp 0 = 1 ∧
          (pmGraph inst).Adj p q ∧ isTightEdge inst.cost s.y p.1 q.1 = true ∧
          s.root.getD b b = s.root.getD bp bp ∧ depth b = depth bp + 1 ∧ Odd (depth b)) ∧
        (∃ m : Fin inst.cost.length, s.mate.getD baseB none = some m.1 ∧
          let bm := s.surface.getD m.1 m.1
          bm ≠ b ∧ s.label.getD bm 0 = 1 ∧
          m.1 = blossomBase inst.cost.length s.blossoms bm ∧
          s.parentEdge.getD bm none = some (baseB, m.1))))
    {c : ℕ} (hcSub : c ∈ r.sub) :
    let n := inst.cost.length
    let b := n + k.1
    let s' := doExpand n s b
    let entry := (s.parentEdge.getD b none).getD (0, 0)
    let j := findIdxDefault r.sub fun c ↦ blossomVerts n s.blossoms c entry.2
    let depth' := expandDepth n s r b j depth
    let baseC := blossomBase n s'.blossoms c
    (∃ hb : baseC < n,
      (⟨baseC, hb⟩ : Fin n) ∈ blossomVertSet n s'.blossoms c ∧
      ∀ w : Fin n, w ∈ blossomVertSet n s'.blossoms c → s'.mate.getD baseC none ≠ some w.1) ∧
    (s'.mate.getD baseC none = none →
      s'.label.getD c 0 = 1 ∧ s'.parentEdge.getD c none = none ∧
      s'.root.getD c c = c ∧ depth' c = 0) ∧
    (s'.label.getD c 0 = 0 →
      s'.parentEdge.getD c none = none ∧ s'.root.getD c c = c ∧
      ∃ m : Fin n, s'.mate.getD baseC none = some m.1 ∧
        let bm := s'.surface.getD m.1 m.1
        bm ≠ c ∧ s'.label.getD bm 0 = 0 ∧ m.1 = blossomBase n s'.blossoms bm) ∧
    (s'.label.getD c 0 = 1 → (s'.mate.getD baseC none).isSome →
      ∃ m : Fin n, s'.mate.getD baseC none = some m.1 ∧
        let bm := s'.surface.getD m.1 m.1
        bm ≠ c ∧ s'.label.getD bm 0 = 2 ∧ s'.parentEdge.getD c none = some (m.1, baseC) ∧
        s'.root.getD c c = s'.root.getD bm bm ∧ depth' c = depth' bm + 1 ∧ Even (depth' c)) ∧
    (s'.label.getD c 0 = 2 →
      (∃ p q : Fin n, s'.parentEdge.getD c none = some (p.1, q.1) ∧
        let bp := s'.surface.getD p.1 p.1
        bp ≠ c ∧ q ∈ blossomVertSet n s'.blossoms c ∧ s'.label.getD bp 0 = 1 ∧
        (pmGraph inst).Adj p q ∧ isTightEdge inst.cost s'.y p.1 q.1 = true ∧
        s'.root.getD c c = s'.root.getD bp bp ∧ depth' c = depth' bp + 1 ∧ Odd (depth' c)) ∧
      (∃ m : Fin n, s'.mate.getD baseC none = some m.1 ∧
        let bm := s'.surface.getD m.1 m.1
        bm ≠ c ∧ s'.label.getD bm 0 = 1 ∧ m.1 = blossomBase n s'.blossoms bm ∧
        s'.parentEdge.getD bm none = some (baseC, m.1))) := by
  classical
  let n := inst.cost.length
  let b := n + k.1
  have hrunOrig : BlossomRunningInv inst s := hrun
  obtain ⟨_, _, hmValid, _, hrec, hlam, _, ⟨hlabB, _⟩⟩ := hrun
  have hbSurf : IsSurfaceBlossom n s b := by
    by_contra hnot
    have := (hlabB b (by omega)).2 hnot
    dsimp only [b, n] at this
    omega
  have hvr := hrec k r hget
  obtain ⟨_, _, _, _, _, hgeS, hoddS, hndS, _, hsubAct,
    _, hpart, _, _, hbase0, hbaseP, hinnerP, hnotSelf⟩ := hvr
  have hnotSelfB : b ∉ r.sub := hnotSelf
  obtain ⟨hbaseLt, hbaseInR, _⟩ := hbaseP
  have hbn : b - n = k.1 := by omega
  let s' := doExpand n s b
  let L := r.sub.length
  let entry := (s.parentEdge.getD b none).getD (0, 0)
  let rt := s.root.getD b b
  let j := findIdxDefault r.sub fun c ↦ blossomVerts n s.blossoms c entry.2
  let shift := expandShift L j
  let updIdx := expandUpdIdx L j
  let updates := expandUpdatesList r j entry rt
  obtain ⟨_, hs'Mate, hs'Y, _, hbl'VertSet, hbl'Base, hsurf'Char, hsubUniq,
    hsurf'OfChild, hchildNotSurfS, _, _, _, _, hjLt, hchildBase,
    hbridgeTight, hlbl'OfUpd, hpe'OfUpd, hrt'OfUpd, hnotUpdGet, houtsideGet⟩ :=
    expand_rec_laminar_dual hrunOrig hlb hget hz0
  obtain ⟨hshiftEven, hupdLen, hupdIdxLt, hupdIdxInj, hupdIdxLast, hupdGet, _, _, _, _,
    hnonUpdPair⟩ := expand_updates_spec r j entry rt hgeS hoddS hndS hjLt
  obtain ⟨⟨pIn, qIn, hpeB, hbpNeB, hqInB, hlbpIn, hadjIn, htightIn, hrtB, hdepB, hoddDepB⟩,
    ⟨mOut, hmOut, hbmNeB, hlbmOut, hmOutBase, hpeOut⟩⟩ := (hdepth b hbSurf).2.2.2.2 hlb
  have hbaseBEq : blossomBase n s.blossoms b = r.base := by
    simp only [blossomBase_eq]; rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega)), hbn, hget]
  have hVbEq : blossomVertSet n s.blossoms b = blossomVertFinset n r :=
    blossomVertSet_of_some (by omega) (by rw [hbn]; exact hget)
  have hentryEq : entry = (pIn.1, qIn.1) := by unfold entry; rw [hpeB]; rfl
  have hqInJ : qIn ∈ blossomVertSet n s.blossoms (r.sub.getD j 0) := by
    obtain ⟨c0, hc0Mem, hqC0⟩ := (hpart qIn).mp (hVbEq ▸ hqInB)
    have hexQ : ∃ c ∈ r.sub, blossomVerts n s.blossoms c entry.2 = true :=
      ⟨c0, hc0Mem, by rw [hentryEq]; exact (Finset.mem_filter.mp hqC0).2⟩
    obtain ⟨hjlt, hjp, _⟩ := findIdxDefault_spec r.sub
      (fun c ↦ blossomVerts n s.blossoms c entry.2) hexQ
    rw [List.getD_eq_getElem _ _ hjlt]
    have h2 : entry.2 = qIn.1 := congrArg Prod.snd hentryEq
    have hp : blossomVerts n s.blossoms (r.sub[j]'hjlt) qIn.1 = true := h2 ▸ hjp hjlt
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ qIn, hp⟩
  have hjLtL : j < L := hjLt
  have hdepth'OfUpd : ∀ idx ≤ shift,
      expandDepth n s r b j depth (r.sub.getD (updIdx idx) 0) = depth b + idx := by
    intro idx hidx
    have hex : ∃ i ≤ expandShift r.sub.length j,
        r.sub.getD (updIdx idx) 0 = r.sub.getD (expandUpdIdx r.sub.length j i) 0 :=
      ⟨idx, hidx, rfl⟩
    unfold expandDepth; dsimp only; split
    · next h' =>
      have hchoose := h'.choose_spec
      have h1 : updIdx idx = updIdx h'.choose := by
        have hEq' : r.sub[updIdx idx]'(hupdIdxLt idx hidx) =
            r.sub[updIdx h'.choose]'(hupdIdxLt _ hchoose.1) := by
          rw [← List.getD_eq_getElem _ 0, ← List.getD_eq_getElem _ 0]; exact hchoose.2
        exact congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hndS)
          (a₁ := ⟨updIdx idx, hupdIdxLt idx hidx⟩)
          (a₂ := ⟨updIdx h'.choose, hupdIdxLt _ hchoose.1⟩) hEq')
      have hiEq := hupdIdxInj idx hidx h'.choose hchoose.1 h1
      omega
    · next h' => exact absurd hex h'
  have hdepth'Out : ∀ c0, c0 ∉ r.sub →
      expandDepth n s r b j depth c0 =
        if (s.label.getD c0 0 = 1 ∨ s.label.getD c0 0 = 2) ∧ b ∈ pathFromRoot n s c0 then
          depth c0 + shift
        else depth c0 := by
    intro c0 hnotSub
    have hno : ¬ ∃ idx ≤ expandShift r.sub.length j,
        c0 = r.sub.getD (expandUpdIdx r.sub.length j idx) 0 := by
      rintro ⟨idx, hidx, rfl⟩
      have hcMem : r.sub.getD (updIdx idx) 0 ∈ r.sub := by
        rw [List.getD_eq_getElem _ _ (hupdIdxLt idx hidx)]; exact List.getElem_mem _
      exact hnotSub hcMem
    unfold expandDepth; dsimp only; split
    · next h' => exact absurd h' hno
    · rfl
  have hbase0InSub0 :
      (⟨r.base, hbaseLt⟩ : Fin n) ∈ blossomVertSet n s.blossoms (r.sub.getD 0 0) := by
    have hc0Mem : r.sub.getD 0 0 ∈ r.sub := by
      rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem (by omega)
    obtain ⟨_, hbaseIn0, _⟩ := (hchildBase _ hc0Mem).1
    convert hbaseIn0 using 1
    exact Fin.ext hbase0
  have hbNotInBp : b ∉ pathFromRoot n s (s.surface.getD pIn.1 pIn.1) := by
    intro hmem
    obtain ⟨_, hlenBp, _, _, _, hallBp, _⟩ := pathFromRoot_spec hdepth ⟨pIn, rfl⟩ (Or.inl hlbpIn)
    obtain ⟨i, hi, hgetI⟩ := List.getElem_of_mem hmem
    have hdi := (hallBp i hi).2.1
    rw [hgetI] at hdi
    dsimp only [n] at hi hlenBp
    omega
  dsimp only
  rw [hs'Mate, hs'Y]
  have hcNeB : c ≠ b := fun h ↦ hnotSelfB (h ▸ hcSub)
  have hcLt : c < 2 * n := lt_two_mul_of_isActiveBlossom (hsubAct c hcSub).1
  obtain ⟨hbaseC, hinnerC⟩ := hchildBase c hcSub
  obtain ⟨hbaseCLt, hbaseCIn, hbaseCOut⟩ := hbaseC
  rw [hbl'Base c hcNeB, hbl'VertSet c hcNeB]
  by_cases hU : ∃ idx ≤ shift, c = r.sub.getD (updIdx idx) 0
  · -- Subcase A1: `c = r.sub[updIdx idx]` is on the alternating path in `updates`
    obtain ⟨idx, hidx, rfl⟩ := hU
    have hlblC := hlbl'OfUpd idx hidx
    have hpeC := hpe'OfUpd idx hidx
    have hrtC := hrt'OfUpd idx hidx
    have hdepC := hdepth'OfUpd idx hidx
    obtain ⟨_, _, _, hpe0, hpePos⟩ := hupdGet idx hidx
    -- Note `base(c)` is ALWAYS matched (either inside `b` if `idx < shift`, or to `mOut` if
    -- `idx = shift`)!
    have hmateBaseSome :
        (s.mate.getD (blossomBase n s.blossoms (r.sub.getD (updIdx idx) 0)) none).isSome := by
      by_cases hlast : idx = shift
      · subst hlast
        dsimp only [updIdx, shift, L]
        rw [hupdIdxLast, ← hbase0, ← hbaseBEq, hmOut]; rfl
      · have hneBase : blossomBase n s.blossoms (r.sub.getD (updIdx idx) 0) ≠ r.base := by
          intro heq
          have hIn0 : (⟨blossomBase n s.blossoms (r.sub.getD (updIdx idx) 0),
              hbaseCLt⟩ : Fin n) ∈ blossomVertSet n s.blossoms (r.sub.getD 0 0) := by
            convert hbase0InSub0 using 1; exact Fin.ext heq
          have hc0Mem : r.sub.getD 0 0 ∈ r.sub := by
            rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem (by omega)
          have hEqC := hsubUniq hcSub hc0Mem ⟨_, hbaseCLt⟩ hbaseCIn hIn0
          have hEqC' : r.sub[updIdx idx]'(hupdIdxLt idx hidx) = r.sub[0]'(by omega) := by
            rw [← List.getD_eq_getElem _ 0, ← List.getD_eq_getElem _ 0]; exact hEqC
          have h0Eq : updIdx idx = 0 :=
            congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hndS)
            (a₁ := ⟨updIdx idx, hupdIdxLt idx hidx⟩) (a₂ := ⟨0, by omega⟩) hEqC')
          have := hupdIdxInj idx hidx shift le_rfl (h0Eq.trans hupdIdxLast.symm)
          exact hlast this
        have hInR : (⟨blossomBase n s.blossoms (r.sub.getD (updIdx idx) 0),
          hbaseCLt⟩ : Fin n) ∈
            blossomVertFinset n r := (hpart _).mpr ⟨_, hcSub, hbaseCIn⟩
        obtain ⟨w, _, hmw⟩ := hinnerP _ hInR hneBase
        rw [hmw]; rfl
    refine ⟨⟨hbaseCLt, hbaseCIn, hbaseCOut⟩,
      fun hnone ↦ (by rw [hnone] at hmateBaseSome; cases hmateBaseSome),
      fun h0 ↦ (by rw [hlblC] at h0; split_ifs at h0), ?_, ?_⟩
    · -- `s'.label[c] = 1` (`idx` is ODD, `0 < idx < shift`):
      intro h1 _
      rw [hlblC] at h1
      have hidxOdd : idx % 2 = 1 := by split_ifs at h1 <;> omega
      have hidxPos : 0 < idx := by omega
      have hidxLtS : idx < shift := by
        obtain ⟨m, hm⟩ := hshiftEven; dsimp only [shift, L] at hm hidx ⊢; omega
      have hprevIdx : idx - 1 ≤ shift := by omega
      have hpeVal := hpePos hidxPos
      by_cases hj1 : j % 2 = 1
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hj1)] at hpeVal
        have hjNe0 : j ≠ 0 := by omega
        have htLt : j + idx - 1 < L := by
          dsimp only [shift, expandShift_eq] at hidxLtS
          rw [ite_eq_right_of_eq_false _ _ (eq_false hjNe0),
            ite_eq_left_of_eq_true _ _ (eq_true hj1)] at hidxLtS
          omega
        have htOdd : (j + idx - 1) % 2 = 1 := by omega
        obtain ⟨hu, hv, _, _, hcNe, _, _, hoddB⟩ := hbridgeTight (j + idx - 1) htLt
        obtain ⟨he1, he2, hmateE⟩ := hoddB htOdd
        have huIdx1 : updIdx (idx - 1) = j + idx - 1 := by
          dsimp only [updIdx, expandUpdIdx_eq]
          rw [ite_eq_right_of_eq_false _ _ (eq_false hjNe0),
            ite_eq_left_of_eq_true _ _ (eq_true hj1)]
          have : j + (idx - 1) = j + idx - 1 := by omega
          rw [this, Nat.mod_eq_of_lt htLt]
        have huIdx2 : updIdx idx = (j + idx - 1 + 1) % L := by
          dsimp only [updIdx, expandUpdIdx_eq]
          rw [ite_eq_right_of_eq_false _ _ (eq_false hjNe0),
            ite_eq_left_of_eq_true _ _ (eq_true hj1)]
          have : j + idx - 1 + 1 = j + idx := by omega
          rw [this]
        have hcNe' : r.sub.getD (updIdx (idx - 1)) 0 ≠ r.sub.getD (updIdx idx) 0 := by
          rw [huIdx1, huIdx2]; exact hcNe
        have he1' : (r.bridge.getD (j + idx - 1) (0, 0)).1 =
            blossomBase n s.blossoms (r.sub.getD (updIdx (idx - 1)) 0) := by
          rw [huIdx1]; exact he1
        have he2' : (r.bridge.getD (j + idx - 1) (0, 0)).2 =
            blossomBase n s.blossoms (r.sub.getD (updIdx idx) 0) := by
          rw [huIdx2]; exact he2
        obtain ⟨_, _, hsym⟩ := hmValid.2 ⟨_, hu⟩ _ hmateE
        have hsurfE1 : s'.surface.getD (r.bridge.getD (j + idx - 1) (0, 0)).1
            (r.bridge.getD (j + idx - 1) (0, 0)).1 = r.sub.getD (updIdx (idx - 1)) 0 := by
          have hc1Mem : r.sub.getD (updIdx (idx - 1)) 0 ∈ r.sub := by
            rw [List.getD_eq_getElem _ _ (hupdIdxLt _ hprevIdx)]; exact List.getElem_mem _
          obtain ⟨_, hbaseIn1, _⟩ := (hchildBase _ hc1Mem).1
          exact hsurf'OfChild hc1Mem ⟨_, hu⟩ (by convert hbaseIn1)
        refine ⟨⟨_, hu⟩, by rw [← he2']; exact hsym, ?_⟩
        rw [hsurfE1]
        refine ⟨hcNe', by rw [hlbl'OfUpd (idx - 1) hprevIdx]; simp [show (idx - 1) % 2 =
          0 by omega],
          by rw [hpeC, hpeVal, ← he2'], by rw [hrtC, hrt'OfUpd (idx - 1) hprevIdx],
          by rw [hdepC, hdepth'OfUpd (idx - 1) hprevIdx]; omega,
          by rw [hdepC]; obtain ⟨a, ha⟩ := hoddDepB; exact ⟨a + (idx + 1) / 2, by omega⟩⟩
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hj1)] at hpeVal
        have hjNe0 : j ≠ 0 := by
          intro h0; dsimp only [shift, expandShift_eq] at hidxLtS
          rw [ite_eq_left_of_eq_true _ _ (eq_true h0)] at hidxLtS; omega
        have hidxLeJ : idx ≤ j := by
          dsimp only [shift, expandShift_eq] at hidx
          rw [ite_eq_right_of_eq_false _ _ (eq_false hjNe0),
            ite_eq_right_of_eq_false _ _ (eq_false hj1)] at hidx; exact hidx
        have htLt : j - idx < L := by omega
        have htOdd : (j - idx) % 2 = 1 := by omega
        obtain ⟨hu, hv, _, _, hcNe, _, _, hoddB⟩ := hbridgeTight (j - idx) htLt
        obtain ⟨he1, he2, hmateE⟩ := hoddB htOdd
        have huIdx1 : updIdx idx = j - idx := by
          dsimp only [updIdx, expandUpdIdx_eq]
          rw [ite_eq_right_of_eq_false _ _ (eq_false hjNe0),
            ite_eq_right_of_eq_false _ _ (eq_false hj1)]
        have huIdx2 : updIdx (idx - 1) = (j - idx + 1) % L := by
          dsimp only [updIdx, expandUpdIdx_eq]
          rw [ite_eq_right_of_eq_false _ _ (eq_false hjNe0),
            ite_eq_right_of_eq_false _ _ (eq_false hj1)]
          have : j - idx + 1 = j - (idx - 1) := by omega
          rw [this, Nat.mod_eq_of_lt (by omega)]
        have hcNe' : r.sub.getD (updIdx idx) 0 ≠ r.sub.getD (updIdx (idx - 1)) 0 := by
          rw [huIdx1, huIdx2]; exact hcNe
        have he1' : (r.bridge.getD (j - idx) (0, 0)).1 =
            blossomBase n s.blossoms (r.sub.getD (updIdx idx) 0) := by
          rw [huIdx1]; exact he1
        have he2' : (r.bridge.getD (j - idx) (0, 0)).2 =
            blossomBase n s.blossoms (r.sub.getD (updIdx (idx - 1)) 0) := by
          rw [huIdx2]; exact he2
        have hsurfE2 : s'.surface.getD (r.bridge.getD (j - idx) (0, 0)).2
            (r.bridge.getD (j - idx) (0, 0)).2 = r.sub.getD (updIdx (idx - 1)) 0 := by
          have hc2Mem : r.sub.getD (updIdx (idx - 1)) 0 ∈ r.sub := by
            rw [List.getD_eq_getElem _ _ (hupdIdxLt _ hprevIdx)]; exact List.getElem_mem _
          obtain ⟨_, hbaseIn2, _⟩ := (hchildBase _ hc2Mem).1
          exact hsurf'OfChild hc2Mem ⟨_, hv⟩ (by convert hbaseIn2)
        refine ⟨⟨_, hv⟩, by rw [← he1']; exact hmateE, ?_⟩
        rw [hsurfE2]
        refine ⟨hcNe'.symm, by rw [hlbl'OfUpd (idx - 1) hprevIdx]; simp [show (idx - 1) % 2 =
          0 by omega],
          by rw [hpeC, hpeVal, ← he1'], by rw [hrtC, hrt'OfUpd (idx - 1) hprevIdx],
          by rw [hdepC, hdepth'OfUpd (idx - 1) hprevIdx]; omega,
          by rw [hdepC]; obtain ⟨a, ha⟩ := hoddDepB; exact ⟨a + (idx + 1) / 2, by omega⟩⟩
    · -- `s'.label[c] = 2` (`idx` is EVEN):
      intro h2
      rw [hlblC] at h2
      have hidxEven : idx % 2 = 0 := by split_ifs at h2 <;> omega
      constructor
      · -- Parent edge of Inner `c`: `idx = 0` (`entry = (pIn, qIn)`) or bridge from `idx - 1`
        by_cases hi0 : idx = 0
        · subst hi0
          have hbpNotSub : s.surface.getD pIn.1 pIn.1 ∉ r.sub := fun hc ↦
            hchildNotSurfS _ hc ⟨pIn, rfl⟩
          have hbpLt : s.surface.getD pIn.1 pIn.1 < 2 * n :=
            lt_two_mul_of_isActiveBlossom (hlam.2.2 pIn).1
          have hsurfPIn : s'.surface.getD pIn.1 pIn.1 = s.surface.getD pIn.1 pIn.1 :=
            (hsurf'Char pIn).1 hbpNeB
          have hbpNeC : s.surface.getD pIn.1 pIn.1 ≠ r.sub.getD (updIdx 0) 0 := fun h ↦
            hbpNotSub (h ▸ hcSub)
          have hu0 : updIdx 0 = j := by
            dsimp only [updIdx, expandUpdIdx_eq]; split_ifs with h0 h1
            · exact h0.symm
            · exact Nat.mod_eq_of_lt hjLt
            · omega
          refine ⟨pIn, qIn, by rw [hpeC, hpe0 rfl, hentryEq], ?_⟩
          rw [hsurfPIn]
          refine ⟨hbpNeC, by rw [hu0]; exact hqInJ,
            by rw [(houtsideGet _ hbpLt hbpNeB hbpNotSub).1]; exact hlbpIn, hadjIn, htightIn,
            by rw [hrtC, (houtsideGet _ hbpLt hbpNeB hbpNotSub).2.2]; exact hrtB,
            by rw [hdepC, hdepth'Out _ hbpNotSub]
               simp only [hbNotInBp, and_false, ↓reduceIte]; omega,
            by rw [hdepC]; simpa using hoddDepB⟩
        · have hidxPos : 0 < idx := by omega
          have hprevIdx : idx - 1 ≤ shift := by omega
          have hpeVal := hpePos hidxPos
          by_cases hj1 : j % 2 = 1
          · rw [ite_eq_left_of_eq_true _ _ (eq_true hj1)] at hpeVal
            have hjNe0 : j ≠ 0 := by omega
            have htLt : j + idx - 1 < L := by
              dsimp only [shift, expandShift_eq] at hidx
              rw [ite_eq_right_of_eq_false _ _ (eq_false hjNe0),
                ite_eq_left_of_eq_true _ _ (eq_true hj1)] at hidx; omega
            obtain ⟨hu, hv, h1, h2', hcNe, hadjE, htightE, _⟩ :=
              hbridgeTight (j + idx - 1) htLt
            have huIdx1 : updIdx (idx - 1) = j + idx - 1 := by
              dsimp only [updIdx, expandUpdIdx_eq]
              rw [ite_eq_right_of_eq_false _ _ (eq_false hjNe0),
                ite_eq_left_of_eq_true _ _ (eq_true hj1)]
              have : j + (idx - 1) = j + idx - 1 := by omega
              rw [this, Nat.mod_eq_of_lt htLt]
            have huIdx2 : updIdx idx = (j + idx - 1 + 1) % L := by
              dsimp only [updIdx, expandUpdIdx_eq]
              rw [ite_eq_right_of_eq_false _ _ (eq_false hjNe0),
                ite_eq_left_of_eq_true _ _ (eq_true hj1)]
              have : j + idx - 1 + 1 = j + idx := by omega
              rw [this]
            have hcNe' : r.sub.getD (updIdx (idx - 1)) 0 ≠ r.sub.getD (updIdx idx) 0 := by
              rw [huIdx1, huIdx2]; exact hcNe
            have h1' : (⟨(r.bridge.getD (j + idx - 1) (0, 0)).1, hu⟩ : Fin n) ∈
                blossomVertSet n s.blossoms (r.sub.getD (updIdx (idx - 1)) 0) := by
              rw [huIdx1]; exact h1
            have h2'' : (⟨(r.bridge.getD (j + idx - 1) (0, 0)).2, hv⟩ : Fin n) ∈
                blossomVertSet n s.blossoms (r.sub.getD (updIdx idx) 0) := by
              rw [huIdx2]; exact h2'
            have hc1Mem : r.sub.getD (updIdx (idx - 1)) 0 ∈ r.sub := by
              rw [List.getD_eq_getElem _ _ (hupdIdxLt _ hprevIdx)]; exact List.getElem_mem _
            have hsurfE1 := hsurf'OfChild hc1Mem ⟨_, hu⟩ h1'
            refine ⟨⟨_, hu⟩, ⟨_, hv⟩, by rw [hpeC, hpeVal], ?_⟩
            rw [hsurfE1]
            refine ⟨hcNe', h2'',
              by rw [hlbl'OfUpd (idx - 1) hprevIdx]; simp [show (idx - 1) % 2 ≠ 0 by omega],
              hadjE, htightE, by rw [hrtC, hrt'OfUpd (idx - 1) hprevIdx],
              by rw [hdepC, hdepth'OfUpd (idx - 1) hprevIdx]; omega,
              by rw [hdepC]; obtain ⟨a, ha⟩ := hoddDepB; exact ⟨a + idx / 2, by omega⟩⟩
          · rw [ite_eq_right_of_eq_false _ _ (eq_false hj1)] at hpeVal
            have hjNe0 : j ≠ 0 := by
              intro h0; dsimp only [shift, expandShift_eq] at hidx
              rw [ite_eq_left_of_eq_true _ _ (eq_true h0)] at hidx; omega
            have hidxLeJ : idx ≤ j := by
              dsimp only [shift, expandShift_eq] at hidx
              rw [ite_eq_right_of_eq_false _ _ (eq_false hjNe0),
                ite_eq_right_of_eq_false _ _ (eq_false hj1)] at hidx; exact hidx
            have htLt : j - idx < L := by omega
            obtain ⟨hu, hv, h1, h2', hcNe, hadjE, htightE, _⟩ := hbridgeTight (j - idx) htLt
            have huIdx1 : updIdx idx = j - idx := by
              dsimp only [updIdx, expandUpdIdx_eq]
              rw [ite_eq_right_of_eq_false _ _ (eq_false hjNe0),
                ite_eq_right_of_eq_false _ _ (eq_false hj1)]
            have huIdx2 : updIdx (idx - 1) = (j - idx + 1) % L := by
              dsimp only [updIdx, expandUpdIdx_eq]
              rw [ite_eq_right_of_eq_false _ _ (eq_false hjNe0),
                ite_eq_right_of_eq_false _ _ (eq_false hj1)]
              have : j - idx + 1 = j - (idx - 1) := by omega
              rw [this, Nat.mod_eq_of_lt (by omega)]
            have hcNe' : r.sub.getD (updIdx idx) 0 ≠ r.sub.getD (updIdx (idx - 1)) 0 := by
              rw [huIdx1, huIdx2]; exact hcNe
            have h1' : (⟨(r.bridge.getD (j - idx) (0, 0)).1, hu⟩ : Fin n) ∈
                blossomVertSet n s.blossoms (r.sub.getD (updIdx idx) 0) := by
              rw [huIdx1]; exact h1
            have h2'' : (⟨(r.bridge.getD (j - idx) (0, 0)).2, hv⟩ : Fin n) ∈
                blossomVertSet n s.blossoms (r.sub.getD (updIdx (idx - 1)) 0) := by
              rw [huIdx2]; exact h2'
            have hc2Mem : r.sub.getD (updIdx (idx - 1)) 0 ∈ r.sub := by
              rw [List.getD_eq_getElem _ _ (hupdIdxLt _ hprevIdx)]; exact List.getElem_mem _
            have hsurfE2 := hsurf'OfChild hc2Mem ⟨_, hv⟩ h2''
            have htightSym : isTightEdge inst.cost s.y (r.bridge.getD (j - idx) (0, 0)).2
                (r.bridge.getD (j - idx) (0, 0)).1 = true := by
              obtain ⟨hA, hEq⟩ :=
                (isTightEdge_eq_true_iff inst s.y ⟨_, hu⟩ ⟨_, hv⟩).mp htightE
              exact (isTightEdge_eq_true_iff inst s.y ⟨_, hv⟩ ⟨_, hu⟩).mpr
                ⟨hA.symm, by rw [Sym2.eq_swap]; omega⟩
            refine ⟨⟨_, hv⟩, ⟨_, hu⟩, by rw [hpeC, hpeVal], ?_⟩
            rw [hsurfE2]
            refine ⟨hcNe'.symm, h1',
              by rw [hlbl'OfUpd (idx - 1) hprevIdx]; simp [show (idx - 1) % 2 ≠ 0 by omega],
              hadjE.symm, htightSym, by rw [hrtC, hrt'OfUpd (idx - 1) hprevIdx],
              by rw [hdepC, hdepth'OfUpd (idx - 1) hprevIdx]; omega,
              by rw [hdepC]; obtain ⟨a, ha⟩ := hoddDepB; exact ⟨a + idx / 2, by omega⟩⟩
      · -- Matched Outer child of Inner `c`: `idx = shift` (`mOut`) or `idx + 1 ≤ shift`
        by_cases hlast : idx = shift
        · subst hlast
          have hbmNotSub : s.surface.getD mOut.1 mOut.1 ∉ r.sub := fun hc ↦
            hchildNotSurfS _ hc ⟨mOut, rfl⟩
          have hbmLt : s.surface.getD mOut.1 mOut.1 < 2 * n :=
            lt_two_mul_of_isActiveBlossom (hlam.2.2 mOut).1
          have hsurfMOut : s'.surface.getD mOut.1 mOut.1 = s.surface.getD mOut.1 mOut.1 :=
            (hsurf'Char mOut).1 hbmNeB
          have hbmNeC : s.surface.getD mOut.1 mOut.1 ≠ r.sub.getD (updIdx shift) 0 :=
            fun h ↦ hbmNotSub (h ▸ hcSub)
          have hbaseEq0 : blossomBase n s.blossoms (r.sub.getD (updIdx shift) 0) =
            r.base := by
            dsimp only [updIdx, shift, L]; rw [hupdIdxLast, ← hbase0]
          refine ⟨mOut, by rw [hbaseEq0, ← hbaseBEq]; exact hmOut, ?_⟩
          rw [hsurfMOut]
          refine ⟨hbmNeC, by rw [(houtsideGet _ hbmLt hbmNeB hbmNotSub).1]; exact hlbmOut,
            by rw [hbl'Base _ hbmNeB]; exact hmOutBase,
            by rw [(houtsideGet _ hbmLt hbmNeB hbmNotSub).2.1, hbaseEq0,
              ← hbaseBEq]; exact hpeOut⟩
        · have hnextIdx : idx + 1 ≤ shift := by omega
          have hpeNext := hpe'OfUpd (idx + 1) hnextIdx
          have hpeVal := (hupdGet (idx + 1) hnextIdx).2.2.2.2 (by omega)
          by_cases hj1 : j % 2 = 1
          · rw [ite_eq_left_of_eq_true _ _ (eq_true hj1)] at hpeVal
            have hjNe0 : j ≠ 0 := by omega
            have htLt : j + idx < L := by
              dsimp only [shift, expandShift_eq] at hnextIdx
              rw [ite_eq_right_of_eq_false _ _ (eq_false hjNe0),
                ite_eq_left_of_eq_true _ _ (eq_true hj1)] at hnextIdx; omega
            have htOdd : (j + idx) % 2 = 1 := by omega
            obtain ⟨hu, hv, _, _, hcNe, _, _, hoddB⟩ := hbridgeTight (j + idx) htLt
            obtain ⟨he1, he2, hmateE⟩ := hoddB htOdd
            have huIdx1 : updIdx idx = j + idx := by
              dsimp only [updIdx, expandUpdIdx_eq]
              rw [ite_eq_right_of_eq_false _ _ (eq_false hjNe0),
                ite_eq_left_of_eq_true _ _ (eq_true hj1)]
              exact Nat.mod_eq_of_lt htLt
            have huIdx2 : updIdx (idx + 1) = (j + idx + 1) % L := by
              dsimp only [updIdx, expandUpdIdx_eq]
              rw [ite_eq_right_of_eq_false _ _ (eq_false hjNe0),
                ite_eq_left_of_eq_true _ _ (eq_true hj1)]
              have : j + (idx + 1) = j + idx + 1 := by omega
              rw [this]
            have hcNe' : r.sub.getD (updIdx idx) 0 ≠ r.sub.getD (updIdx (idx + 1)) 0 := by
              rw [huIdx1, huIdx2]; exact hcNe
            have he1' : (r.bridge.getD (j + idx) (0, 0)).1 =
                blossomBase n s.blossoms (r.sub.getD (updIdx idx) 0) := by
              rw [huIdx1]; exact he1
            have he2' : (r.bridge.getD (j + idx) (0, 0)).2 =
                blossomBase n s.blossoms (r.sub.getD (updIdx (idx + 1)) 0) := by
              rw [huIdx2]; exact he2
            have hc2Mem : r.sub.getD (updIdx (idx + 1)) 0 ∈ r.sub := by
              rw [List.getD_eq_getElem _ _ (hupdIdxLt _ hnextIdx)]; exact List.getElem_mem _
            have hc2NeB : r.sub.getD (updIdx (idx + 1)) 0 ≠ b :=
              fun h ↦ hnotSelfB (h ▸ hc2Mem)
            have hsurfE2 : s'.surface.getD (r.bridge.getD (j + idx) (0, 0)).2
                (r.bridge.getD (j + idx) (0, 0)).2 = r.sub.getD (updIdx (idx + 1)) 0 := by
              obtain ⟨_, hbaseIn2, _⟩ := (hchildBase _ hc2Mem).1
              exact hsurf'OfChild hc2Mem ⟨_, hv⟩ (by convert hbaseIn2)
            refine ⟨⟨_, hv⟩, by rw [← he1']; exact hmateE, ?_⟩
            rw [hsurfE2]
            refine ⟨hcNe'.symm,
              by rw [hlbl'OfUpd (idx + 1) hnextIdx]; simp [show (idx + 1) % 2 ≠ 0 by omega],
              by rw [hbl'Base _ hc2NeB]; exact he2',
              by rw [hpeNext, hpeVal, show j + (idx + 1) - 1 = j + idx by omega, ← he1']⟩
          · rw [ite_eq_right_of_eq_false _ _ (eq_false hj1)] at hpeVal
            have hjNe0 : j ≠ 0 := by
              intro h0; dsimp only [shift, expandShift_eq] at hnextIdx
              rw [ite_eq_left_of_eq_true _ _ (eq_true h0)] at hnextIdx; omega
            have hnextLeJ : idx + 1 ≤ j := by
              dsimp only [shift, expandShift_eq] at hnextIdx
              rw [ite_eq_right_of_eq_false _ _ (eq_false hjNe0),
                ite_eq_right_of_eq_false _ _ (eq_false hj1)] at hnextIdx; exact hnextIdx
            have htLt : j - (idx + 1) < L := by omega
            have htOdd : (j - (idx + 1)) % 2 = 1 := by omega
            obtain ⟨hu, hv, _, _, hcNe, _, _, hoddB⟩ := hbridgeTight (j - (idx + 1)) htLt
            obtain ⟨he1, he2, hmateE⟩ := hoddB htOdd
            have huIdx1 : updIdx (idx + 1) = j - (idx + 1) := by
              dsimp only [updIdx, expandUpdIdx_eq]
              rw [ite_eq_right_of_eq_false _ _ (eq_false hjNe0),
                ite_eq_right_of_eq_false _ _ (eq_false hj1)]
            have huIdx2 : updIdx idx = (j - (idx + 1) + 1) % L := by
              dsimp only [updIdx, expandUpdIdx_eq]
              rw [ite_eq_right_of_eq_false _ _ (eq_false hjNe0),
                ite_eq_right_of_eq_false _ _ (eq_false hj1)]
              have : j - (idx + 1) + 1 = j - idx := by omega
              rw [this, Nat.mod_eq_of_lt (by omega)]
            have hcNe' : r.sub.getD (updIdx (idx + 1)) 0 ≠ r.sub.getD (updIdx idx) 0 := by
              rw [huIdx1, huIdx2]; exact hcNe
            have he1' : (r.bridge.getD (j - (idx + 1)) (0, 0)).1 =
                blossomBase n s.blossoms (r.sub.getD (updIdx (idx + 1)) 0) := by
              rw [huIdx1]; exact he1
            have he2' : (r.bridge.getD (j - (idx + 1)) (0, 0)).2 =
                blossomBase n s.blossoms (r.sub.getD (updIdx idx) 0) := by
              rw [huIdx2]; exact he2
            obtain ⟨_, _, hsym⟩ := hmValid.2 ⟨_, hu⟩ _ hmateE
            have hc1Mem : r.sub.getD (updIdx (idx + 1)) 0 ∈ r.sub := by
              rw [List.getD_eq_getElem _ _ (hupdIdxLt _ hnextIdx)]; exact List.getElem_mem _
            have hc1NeB : r.sub.getD (updIdx (idx + 1)) 0 ≠ b :=
              fun h ↦ hnotSelfB (h ▸ hc1Mem)
            have hsurfE1 : s'.surface.getD (r.bridge.getD (j - (idx + 1)) (0, 0)).1
                (r.bridge.getD (j - (idx + 1)) (0, 0)).1 =
                  r.sub.getD (updIdx (idx + 1)) 0 := by
              obtain ⟨_, hbaseIn1, _⟩ := (hchildBase _ hc1Mem).1
              exact hsurf'OfChild hc1Mem ⟨_, hu⟩ (by convert hbaseIn1)
            refine ⟨⟨_, hu⟩, by rw [← he2']; exact hsym, ?_⟩
            rw [hsurfE1]
            refine ⟨hcNe',
              by rw [hlbl'OfUpd (idx + 1) hnextIdx]; simp [show (idx + 1) % 2 ≠ 0 by omega],
              by rw [hbl'Base _ hc1NeB]; exact he1',
              by rw [hpeNext, hpeVal, ← he2']⟩
  · -- Subcase A2: `c ∈ r.sub` is NOT in `updates` (matched Free pair!)
    push Not at hU
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hcSub
    have hgetI : r.sub.getD i 0 = r.sub[i]'hi := List.getD_eq_getElem _ _ hi
    have hnotU' : ∀ idx ≤ shift, r.sub.getD i 0 ≠ r.sub.getD (updIdx idx) 0 :=
      fun idx hidx ↦ hgetI.symm ▸ hU idx hidx
    obtain ⟨t, htLt, htOdd, hcases, hnotT1, hnotT2⟩ := hnonUpdPair i hi hnotU'
    have hnm : natMem r.sub (r.sub[i]'hi) = true := (natMem_eq_true_iff _ _).mpr hcSub
    obtain ⟨hl0, hpe0, hrt0⟩ := hnotUpdGet _ hcLt hU
    simp only [hnm, Bool.or_true, ↓reduceIte] at hl0 hpe0 hrt0
    obtain ⟨hu, hv, _, _, hcNe, _, _, hoddB⟩ := hbridgeTight t htLt
    obtain ⟨he1, he2, hmateE⟩ := hoddB htOdd
    have hmod := Nat.mod_lt (t + 1) (by omega : 0 < L)
    have hct1Mem : r.sub.getD t 0 ∈ r.sub := by
      rw [List.getD_eq_getElem _ _ htLt]; exact List.getElem_mem htLt
    have hct2Mem : r.sub.getD ((t + 1) % L) 0 ∈ r.sub := by
      rw [List.getD_eq_getElem _ _ hmod]; exact List.getElem_mem hmod
    have hct1Lt : r.sub.getD t 0 < 2 * n :=
      lt_two_mul_of_isActiveBlossom (hsubAct _ hct1Mem).1
    have hct2Lt : r.sub.getD ((t + 1) % L) 0 < 2 * n :=
      lt_two_mul_of_isActiveBlossom (hsubAct _ hct2Mem).1
    have hct1NeB : r.sub.getD t 0 ≠ b := fun h ↦ hnotSelfB (h ▸ hct1Mem)
    have hct2NeB : r.sub.getD ((t + 1) % L) 0 ≠ b := fun h ↦ hnotSelfB (h ▸ hct2Mem)
    have hlblT1 : s'.label.getD (r.sub.getD t 0) 0 = 0 := by
      have h := (hnotUpdGet _ hct1Lt hnotT1).1
      simp only [(natMem_eq_true_iff _ _).mpr hct1Mem, Bool.or_true, ↓reduceIte] at h
      exact h
    have hlblT2 : s'.label.getD (r.sub.getD ((t + 1) % L) 0) 0 = 0 := by
      have h := (hnotUpdGet _ hct2Lt hnotT2).1
      simp only [(natMem_eq_true_iff _ _).mpr hct2Mem, Bool.or_true, ↓reduceIte] at h
      exact h
    rcases hcases with hiEq | hiEq
    · subst i
      have hsurfE2 : s'.surface.getD (r.bridge.getD t (0, 0)).2
          (r.bridge.getD t (0, 0)).2 = r.sub.getD ((t + 1) % L) 0 := by
        obtain ⟨_, hbaseIn2, _⟩ := (hchildBase _ hct2Mem).1
        exact hsurf'OfChild hct2Mem ⟨_, hv⟩ (by convert hbaseIn2)
      have hbaseC' : ∃ hb : blossomBase n s.blossoms (r.sub.getD t 0) < n,
          (⟨blossomBase n s.blossoms (r.sub.getD t 0), hb⟩ : Fin n) ∈
            blossomVertSet n s.blossoms (r.sub.getD t 0) ∧
          ∀ w : Fin n, w ∈ blossomVertSet n s.blossoms (r.sub.getD t 0) →
            s.mate.getD (blossomBase n s.blossoms (r.sub.getD t 0)) none ≠ some w.1 :=
        hgetI.symm ▸ ⟨hbaseCLt, hbaseCIn, hbaseCOut⟩
      rw [← hgetI]
      refine ⟨hbaseC', fun hnone ↦ (by rw [← he1, hmateE] at hnone; cases hnone),
        fun _ ↦ ⟨hgetI ▸ hpe0, hgetI ▸ hrt0, ⟨_, hv⟩, by rw [← he1]; exact hmateE,
          by rw [hsurfE2]; exact ⟨hcNe.symm, hlblT2, by rw [hbl'Base _ hct2NeB]; exact he2⟩⟩,
        fun h1 _ ↦ (by rw [hgetI, hl0] at h1; omega),
        fun h2 ↦ (by rw [hgetI, hl0] at h2; omega)⟩
    · subst i
      have hmodEq : (t + 1) % L = t + 1 := Nat.mod_eq_of_lt hi
      rw [hmodEq] at he2 hcNe hct2Mem hlblT2
      obtain ⟨_, _, hsym⟩ := hmValid.2 ⟨_, hu⟩ _ hmateE
      have hsurfE1 : s'.surface.getD (r.bridge.getD t (0, 0)).1
          (r.bridge.getD t (0, 0)).1 = r.sub.getD t 0 := by
        obtain ⟨_, hbaseIn1, _⟩ := (hchildBase _ hct1Mem).1
        exact hsurf'OfChild hct1Mem ⟨_, hu⟩ (by convert hbaseIn1)
      have hbaseC' : ∃ hb : blossomBase n s.blossoms (r.sub.getD (t + 1) 0) < n,
          (⟨blossomBase n s.blossoms (r.sub.getD (t + 1) 0), hb⟩ : Fin n) ∈
            blossomVertSet n s.blossoms (r.sub.getD (t + 1) 0) ∧
          ∀ w : Fin n, w ∈ blossomVertSet n s.blossoms (r.sub.getD (t + 1) 0) →
            s.mate.getD (blossomBase n s.blossoms (r.sub.getD (t + 1) 0)) none ≠ some w.1 :=
        hgetI.symm ▸ ⟨hbaseCLt, hbaseCIn, hbaseCOut⟩
      rw [← hgetI]
      refine ⟨hbaseC', fun hnone ↦ (by rw [← he2, hsym] at hnone; cases hnone),
        fun _ ↦ ⟨hgetI ▸ hpe0, hgetI ▸ hrt0, ⟨_, hu⟩, by rw [← he2]; exact hsym,
          by rw [hsurfE1]; exact ⟨hcNe, hlblT1, by rw [hbl'Base _ hct1NeB]; exact he1⟩⟩,
        fun h1 _ ↦ (by rw [hgetI, hl0] at h1; omega),
        fun h2 ↦ (by rw [hgetI, hl0] at h2; omega)⟩

/-- `doExpand` on an Inner non-trivial surface blossom `b = n + k` with `r.z = 0` preserves
`BlossomRunningInv`, preserves `exposedCard`, and strictly decreases `phasePhi`. -/
theorem blossomInv_doExpand {inst : MinWeightPMInst} {s : BlossomState} {k : Fin inst.cost.length}
    {r : BlossomRec}
    (hrun : BlossomRunningInv inst s)
    (hlb : s.label.getD (inst.cost.length + k.1) 0 = 2)
    (hget : s.blossoms.getD k.1 none = some r)
    (hz0 : r.z = 0) :
    BlossomRunningInv inst (doExpand inst.cost.length s (inst.cost.length + k.1)) ∧
    exposedCard inst.cost.length (doExpand inst.cost.length s (inst.cost.length + k.1)).mate =
      exposedCard inst.cost.length s.mate ∧
    phasePhi inst.cost.length (doExpand inst.cost.length s (inst.cost.length + k.1)) + 1 ≤
      phasePhi inst.cost.length s := by
  classical
  let n := inst.cost.length
  let b := n + k.1
  have hrunOrig : BlossomRunningInv inst s := hrun
  obtain ⟨hnEven, _, hmValid, hexV, hrec, hlam, _, ⟨hlabB, ⟨depth, hdepth⟩⟩⟩ := hrun
  have hbSurf : IsSurfaceBlossom n s b := by
    by_contra hnot
    have := (hlabB b (by omega)).2 hnot
    dsimp only [b, n] at this
    omega
  have hvr := hrec k r hget
  obtain ⟨_, _, _, _, _, hgeS, hoddS, hndS, _, hsubAct,
    _, _, _, _, hbase0, hbaseP, hinnerP, _⟩ := hvr
  obtain ⟨hbaseLt, hbaseInR, _⟩ := hbaseP
  have hbn : b - n = k.1 := by omega
  let s' := doExpand n s b
  let L := r.sub.length
  let entry := (s.parentEdge.getD b none).getD (0, 0)
  let rt := s.root.getD b b
  let j := findIdxDefault r.sub fun c ↦ blossomVerts n s.blossoms c entry.2
  let shift := expandShift L j
  let updIdx := expandUpdIdx L j
  obtain ⟨hlen', hs'Mate, hs'Y, hbl'Get, hbl'VertSet, hbl'Base, hsurf'Char, _,
    hsurf'OfChild, hchildNotSurfS, hsurf'Iff, hrec', hlam', hdualInv', hjLt, hchildBase,
    _, hlbl'OfUpd, _, hrt'OfUpd, hnotUpdGet, houtsideGet⟩ :=
    expand_rec_laminar_dual hrunOrig hlb hget hz0
  obtain ⟨hshiftEven, _, hupdIdxLt, hupdIdxInj, hupdIdxLast, _, _, _, _, _, _⟩ :=
    expand_updates_spec r j entry rt hgeS hoddS hndS hjLt
  have hVbEq : blossomVertSet n s.blossoms b = blossomVertFinset n r :=
    blossomVertSet_of_some (by omega) (by rw [hbn]; exact hget)
  let depth' := expandDepth n s r b j depth
  have hdepth'OfUpd : ∀ idx ≤ shift, depth' (r.sub.getD (updIdx idx) 0) = depth b + idx := by
    intro idx hidx
    have hex : ∃ i ≤ expandShift r.sub.length j,
        r.sub.getD (updIdx idx) 0 = r.sub.getD (expandUpdIdx r.sub.length j i) 0 :=
      ⟨idx, hidx, rfl⟩
    unfold depth' expandDepth; dsimp only; split
    · next h' =>
      have hchoose := h'.choose_spec
      have h1 : updIdx idx = updIdx h'.choose := by
        have hEq' : r.sub[updIdx idx]'(hupdIdxLt idx hidx) =
            r.sub[updIdx h'.choose]'(hupdIdxLt _ hchoose.1) := by
          rw [← List.getD_eq_getElem _ 0, ← List.getD_eq_getElem _ 0]; exact hchoose.2
        exact congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hndS)
          (a₁ := ⟨updIdx idx, hupdIdxLt idx hidx⟩)
          (a₂ := ⟨updIdx h'.choose, hupdIdxLt _ hchoose.1⟩) hEq')
      have hiEq := hupdIdxInj idx hidx h'.choose hchoose.1 h1
      omega
    · next h' => exact absurd hex h'
  have hdepth'Out : ∀ c, c ∉ r.sub →
      depth' c =
        if (s.label.getD c 0 = 1 ∨ s.label.getD c 0 = 2) ∧ b ∈ pathFromRoot n s c then
          depth c + shift
        else depth c := by
    intro c hnotSub
    have hno : ¬ ∃ idx ≤ expandShift r.sub.length j,
        c = r.sub.getD (expandUpdIdx r.sub.length j idx) 0 := by
      rintro ⟨idx, hidx, rfl⟩
      have hcMem : r.sub.getD (updIdx idx) 0 ∈ r.sub := by
        rw [List.getD_eq_getElem _ _ (hupdIdxLt idx hidx)]; exact List.getElem_mem _
      exact hnotSub hcMem
    unfold depth' expandDepth; dsimp only; split
    · next h' => exact absurd h' hno
    · rfl
  have hbase0InSub0 :
      (⟨r.base, hbaseLt⟩ : Fin n) ∈ blossomVertSet n s.blossoms (r.sub.getD 0 0) := by
    have hc0Mem : r.sub.getD 0 0 ∈ r.sub := by
      rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem (by omega)
    obtain ⟨_, hbaseIn0, _⟩ := (hchildBase _ hc0Mem).1
    convert hbaseIn0 using 1
    exact Fin.ext hbase0
  have hsurf'Base : s'.surface.getD r.base r.base = r.sub.getD 0 0 := by
    have hc0Mem : r.sub.getD 0 0 ∈ r.sub := by
      rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem (by omega)
    exact hsurf'OfChild hc0Mem ⟨r.base, hbaseLt⟩ hbase0InSub0
  have hforest' : ForestInv inst s' := by
    refine ⟨?_, ⟨depth', ?_⟩⟩
    · intro c hc
      by_cases hU : ∃ idx ≤ shift, c = r.sub.getD (updIdx idx) 0
      · obtain ⟨idx, hidx, rfl⟩ := hU
        have hcMem : r.sub.getD (updIdx idx) 0 ∈ r.sub := by
          rw [List.getD_eq_getElem _ _ (hupdIdxLt idx hidx)]; exact List.getElem_mem _
        rw [hlbl'OfUpd idx hidx]
        exact ⟨by split_ifs <;> omega, fun hnot ↦ absurd ((hsurf'Iff _).mpr (Or.inl hcMem)) hnot⟩
      · push Not at hU
        have hlblC := (hnotUpdGet c hc hU).1
        rw [hlblC]
        split_ifs with hcond
        · exact ⟨by omega, fun _ ↦ rfl⟩
        · have hneB : c ≠ b := by
            intro h; dsimp only [b, n] at h; rw [h] at hcond; simp at hcond
          have hnotSub : c ∉ r.sub := by
            intro hmem
            have hnm := (natMem_eq_true_iff r.sub c).mpr hmem
            simp [hnm] at hcond
          refine ⟨(hlabB c hc).1, fun hnot ↦ (hlabB c hc).2 fun hsurf ↦ ?_⟩
          exact hnot ((hsurf'Iff c).mpr (Or.inr ⟨hneB, hsurf⟩))
    · intro c hcSurf'
      rcases (hsurf'Iff c).mp hcSurf' with hcSub | ⟨hcNeB, hcSurfS⟩
      · exact expand_forest_sub hrunOrig hlb hget hz0 hdepth hcSub
      · -- Case B: `c ≠ b` was already a surface blossom of `s` (`c ∉ r.sub`)
        rw [hs'Mate, hs'Y]
        have hcNotSub : c ∉ r.sub := fun h ↦ hchildNotSurfS c h hcSurfS
        have hcLt : c < 2 * n :=
          lt_two_mul_of_isActiveBlossom (isActiveBlossom_of_surface hlam hcSurfS)
        obtain ⟨hlblC, hpeC, hrtC⟩ := houtsideGet c hcLt hcNeB hcNotSub
        obtain ⟨h1, h2, h3, h4, h5⟩ := hdepth c hcSurfS
        rw [hbl'Base c hcNeB, hbl'VertSet c hcNeB]
        refine ⟨h1, ?_, ?_, ?_, ?_⟩
        · intro hnone
          obtain ⟨a1, a2, a3, a4⟩ := h2 hnone
          have hbNotInC : b ∉ pathFromRoot n s c := by
            intro hmem
            obtain ⟨_, hlenC, _, _, _, hallC, _⟩ := pathFromRoot_spec hdepth hcSurfS (Or.inl a1)
            obtain ⟨i, hi, hgetI⟩ := List.getElem_of_mem hmem
            have hdi := (hallC i hi).2.1
            obtain ⟨⟨_, _, _, _, _, _, _, _, _, _, hoddB⟩, _⟩ := (hdepth b hbSurf).2.2.2.2 hlb
            obtain ⟨mb, hmb⟩ := hoddB
            rw [hgetI] at hdi; dsimp only [b, n] at hdi hmb hi hlenC; omega
          refine ⟨hlblC.trans a1, hpeC.trans a2, hrtC.trans a3, ?_⟩
          rw [hdepth'Out c hcNotSub]
          simp only [hbNotInC, and_false, ↓reduceIte]; exact a4
        · intro h0
          rw [hlblC] at h0
          obtain ⟨a1, a2, m0, hm0, hne0, hlbm0, hmBase0⟩ := h3 h0
          have hbmNeB : s.surface.getD m0.1 m0.1 ≠ b := fun heq ↦ by
            rw [heq] at hlbm0; dsimp only [b, n] at hlbm0; omega
          have hbmNotSub : s.surface.getD m0.1 m0.1 ∉ r.sub := fun h ↦ hchildNotSurfS _ h ⟨m0, rfl⟩
          have hbmLt : s.surface.getD m0.1 m0.1 < 2 * n :=
            lt_two_mul_of_isActiveBlossom (hlam.2.2 m0).1
          refine ⟨hpeC.trans a1, hrtC.trans a2, m0, hm0, ?_⟩
          dsimp only; rw [(hsurf'Char m0).1 hbmNeB]
          exact ⟨hne0, (houtsideGet _ hbmLt hbmNeB hbmNotSub).1.trans hlbm0,
            by rw [hbl'Base _ hbmNeB]; exact hmBase0⟩
        · intro h1' hsome
          rw [hlblC] at h1'
          obtain ⟨m0, hm0, hne0, hlbm0, hpe0, hrt0, hd0, heven0⟩ := h4 h1' hsome
          by_cases hbmB : s.surface.getD m0.1 m0.1 = b
          · -- `c` is matched Outer child of `b`, so `m0.1 = r.base` and new parent is `r.sub[0]`!
            have hm0R : m0 ∈ blossomVertFinset n r := hVbEq ▸ (hbmB ▸ (hlam.2.2 m0).2.1)
            have hm0Base : m0.1 = r.base := by
              by_contra hneBase
              obtain ⟨hcLt1, hcIn1, _⟩ := h1
              obtain ⟨w, hwR, hmw⟩ := hinnerP m0 hm0R hneBase
              obtain ⟨_, _, hsym⟩ := hmValid.2 ⟨blossomBase n s.blossoms c, hcLt1⟩ m0.1 hm0
              rw [hsym] at hmw
              have hwBase : blossomBase n s.blossoms c = w.1 := Option.some.inj hmw
              have hbaseInB : (⟨blossomBase n s.blossoms c, hcLt1⟩ : Fin n) ∈
                  blossomVertSet n s.blossoms b := by
                  have hfw : (⟨blossomBase n s.blossoms c, hcLt1⟩ : Fin n) = w := Fin.ext hwBase
                  exact hVbEq.symm ▸ (hfw.symm ▸ hwR)
              obtain ⟨v0, hv0⟩ := hbSurf
              have hsc := (hlam.2.2 v0).2.2.2 ⟨blossomBase n s.blossoms c,
                hcLt1⟩ (hv0.symm ▸ hbaseInB)
              obtain ⟨vc, hvc⟩ := hcSurfS
              have hsc2 := (hlam.2.2 vc).2.2.2 ⟨blossomBase n s.blossoms c,
                hcLt1⟩ (hvc.symm ▸ hcIn1)
              exact hcNeB (by rw [← hvc, ← hsc2, hsc, hv0])
            have hsurf'M0 : s'.surface.getD m0.1 m0.1 = r.sub.getD (updIdx shift) 0 := by
              dsimp only [updIdx, shift, L]
              rw [hupdIdxLast, hm0Base]; exact hsurf'Base
            have hparC : parentBlossom s c = some b := by
              simp only [parentBlossom_eq]; rw [hpe0]; exact congrArg some hbmB
            have hbInC : b ∈ pathFromRoot n s c := by
              rw [pathFromRoot_mem_iff_parent hdepth hcSurfS (Or.inl h1') hbSurf
                (Or.inr hlb) hparC (hbmB ▸ hd0) hcNeB.symm]
              exact self_mem_pathFromRoot hdepth hbSurf (Or.inr hlb)
            refine ⟨m0, hm0, ?_⟩
            rw [hsurf'M0]
            have hc0Mem : r.sub.getD (updIdx shift) 0 ∈ r.sub := by
              rw [List.getD_eq_getElem _ _ (hupdIdxLt shift le_rfl)]; exact List.getElem_mem _
            refine ⟨fun h ↦ hcNotSub (h ▸ hc0Mem),
              by rw [hlbl'OfUpd shift le_rfl]; obtain ⟨a, ha⟩ := hshiftEven
                 dsimp only [shift, L] at ha ⊢
                 simp [show expandShift r.sub.length j % 2 = 0 by omega],
              hpeC.trans hpe0, by rw [hrtC, hrt'OfUpd shift le_rfl, hrt0, hbmB], ?_, ?_⟩
            · rw [hdepth'Out c hcNotSub, hdepth'OfUpd shift le_rfl]
              simp only [h1', true_or, hbInC, and_self, ↓reduceIte]
              rw [hbmB] at hd0; omega
            · rw [hdepth'Out c hcNotSub]
              simp only [h1', true_or, hbInC, and_self, ↓reduceIte]
              obtain ⟨a, ha⟩ := heven0; obtain ⟨a2, ha2⟩ := hshiftEven
              dsimp only [shift, L] at ha2 ⊢
              exact ⟨a + a2, by omega⟩
          · -- `m0`'s surface blossom `bm ≠ b`
            have hbmNotSub : s.surface.getD m0.1 m0.1 ∉ r.sub :=
              fun h ↦ hchildNotSurfS _ h ⟨m0, rfl⟩
            have hbmLt : s.surface.getD m0.1 m0.1 < 2 * n :=
              lt_two_mul_of_isActiveBlossom (hlam.2.2 m0).1
            have hparC : parentBlossom s c = some (s.surface.getD m0.1 m0.1) := by
              simp only [parentBlossom_eq]; rw [hpe0]
            have hbIff := pathFromRoot_mem_iff_parent hdepth hcSurfS (Or.inl h1')
              ⟨m0, rfl⟩ (Or.inr hlbm0) hparC hd0 hcNeB.symm
            refine ⟨m0, hm0, ?_⟩
            rw [(hsurf'Char m0).1 hbmB]
            refine ⟨hne0, (houtsideGet _ hbmLt hbmB hbmNotSub).1.trans hlbm0, hpeC.trans hpe0,
              by rw [hrtC, (houtsideGet _ hbmLt hbmB hbmNotSub).2.2]; exact hrt0, ?_, ?_⟩
            · rw [hdepth'Out c hcNotSub, hdepth'Out _ hbmNotSub]
              by_cases hbIn : b ∈ pathFromRoot n s (s.surface.getD m0.1 m0.1)
              · have hbInC : b ∈ pathFromRoot n s c := hbIff.mpr hbIn
                simp only [h1', hlbm0, true_or, or_true, hbIn, hbInC, and_self, ↓reduceIte]; omega
              · have hbNotC : b ∉ pathFromRoot n s c := fun h ↦ hbIn (hbIff.mp h)
                simp only [hbIn, hbNotC, and_false, ↓reduceIte]; exact hd0
            · rw [hdepth'Out c hcNotSub]
              split_ifs
              · obtain ⟨a, ha⟩ := heven0; obtain ⟨a2, ha2⟩ := hshiftEven
                dsimp only [shift, L] at ha2 ⊢; exact ⟨a + a2, by omega⟩
              · exact heven0
        · intro h2'
          rw [hlblC] at h2'
          obtain ⟨⟨p0, q0, hpe0, hne0, hqB, hlbp0, hadj0, htight0, hrt0, hd0, hodd0⟩,
            ⟨m0, hm0, hneM, hlbm0, hmBase0, hpeM⟩⟩ := h5 h2'
          have hbpNeB : s.surface.getD p0.1 p0.1 ≠ b := fun heq ↦ by
            rw [heq] at hlbp0; dsimp only [b, n] at hlbp0; omega
          have hbpNotSub : s.surface.getD p0.1 p0.1 ∉ r.sub := fun h ↦ hchildNotSurfS _ h ⟨p0, rfl⟩
          have hbpLt : s.surface.getD p0.1 p0.1 < 2 * n :=
            lt_two_mul_of_isActiveBlossom (hlam.2.2 p0).1
          have hbmNeB0 : s.surface.getD m0.1 m0.1 ≠ b := fun heq ↦ by
            rw [heq] at hlbm0; dsimp only [b, n] at hlbm0; omega
          have hbmNotSub0 : s.surface.getD m0.1 m0.1 ∉ r.sub := fun h ↦ hchildNotSurfS _ h ⟨m0, rfl⟩
          have hbmLt0 : s.surface.getD m0.1 m0.1 < 2 * n :=
            lt_two_mul_of_isActiveBlossom (hlam.2.2 m0).1
          have hparC : parentBlossom s c = some (s.surface.getD p0.1 p0.1) := by
            simp only [parentBlossom_eq]; rw [hpe0]
          have hbIff := pathFromRoot_mem_iff_parent hdepth hcSurfS (Or.inr h2')
            ⟨p0, rfl⟩ (Or.inl hlbp0) hparC hd0 hcNeB.symm
          refine ⟨⟨p0, q0, hpeC.trans hpe0, ?_⟩, ⟨m0, hm0, ?_⟩⟩
          · rw [(hsurf'Char p0).1 hbpNeB]
            refine ⟨hne0, hqB, (houtsideGet _ hbpLt hbpNeB hbpNotSub).1.trans hlbp0,
              hadj0, htight0, by rw [hrtC, (houtsideGet _ hbpLt hbpNeB hbpNotSub).2.2]; exact hrt0,
              ?_, ?_⟩
            · rw [hdepth'Out c hcNotSub, hdepth'Out _ hbpNotSub]
              by_cases hbIn : b ∈ pathFromRoot n s (s.surface.getD p0.1 p0.1)
              · have hbInC : b ∈ pathFromRoot n s c := hbIff.mpr hbIn
                simp only [h2', hlbp0, true_or, or_true, hbIn, hbInC, and_self, ↓reduceIte]; omega
              · have hbNotC : b ∉ pathFromRoot n s c := fun h ↦ hbIn (hbIff.mp h)
                simp only [hbIn, hbNotC, and_false, ↓reduceIte]; exact hd0
            · rw [hdepth'Out c hcNotSub]
              split_ifs
              · obtain ⟨a, ha⟩ := hodd0; obtain ⟨a2, ha2⟩ := hshiftEven
                dsimp only [shift, L] at ha2 ⊢; exact ⟨a + a2, by omega⟩
              · exact hodd0
          · rw [(hsurf'Char m0).1 hbmNeB0]
            refine ⟨hneM, (houtsideGet _ hbmLt0 hbmNeB0 hbmNotSub0).1.trans hlbm0,
              by rw [hbl'Base _ hbmNeB0]; exact hmBase0,
              (houtsideGet _ hbmLt0 hbmNeB0 hbmNotSub0).2.1.trans hpeM⟩
  -- 6. Assemble `BlossomRunningInv inst s'` and prove strict decrease of `phasePhi`:
  have hrun' : BlossomRunningInv inst s' :=
    ⟨hnEven, hlen', hs'Mate.symm ▸ hmValid, hs'Mate.symm ▸ hexV,
      hrec', hlam', hdualInv', hforest'⟩
  have hOuterGe : outerVertsCard n s ≤ outerVertsCard n s' := by
    refine Finset.card_le_card fun x hx ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    have hneB : s.surface.getD x.1 x.1 ≠ b := fun heq ↦ by
      rw [heq] at hx; dsimp only [b, n] at hx; omega
    have hnotSub : s.surface.getD x.1 x.1 ∉ r.sub := fun h ↦ hchildNotSurfS _ h ⟨x, rfl⟩
    have hsxLt : s.surface.getD x.1 x.1 < 2 * n := lt_two_mul_of_isActiveBlossom (hlam.2.2 x).1
    rw [(hsurf'Char x).1 hneB, (houtsideGet _ hsxLt hneB hnotSub).1]
    exact hx
  have hOuterLe : outerVertsCard n s' ≤ n := by
    simp only [outerVertsCard_eq]
    simpa [Fintype.card_fin] using Finset.card_filter_le (Finset.univ : Finset (Fin n)) _
  have hNonOuterLt : nonOuterBlossomsCard n s' + 1 ≤ nonOuterBlossomsCard n s := by
    simp only [nonOuterBlossomsCard_eq]
    refine Finset.card_lt_card ?_
    rw [Finset.ssubset_iff_of_subset]
    · refine ⟨k, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, hget, decide_eq_true_eq]
        obtain ⟨v0, hv0⟩ := hbSurf
        have hsBase : s.surface.getD r.base r.base = b := by
          have := (hlam.2.2 v0).2.2.2 ⟨r.base, hbaseLt⟩ (hv0.symm ▸ (hVbEq.symm ▸ hbaseInR))
          rw [this, hv0]
        rw [hsBase, hlb]; omega
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [hbl'Get k.1 k.isLt, ite_eq_left_of_eq_true _ _ (eq_true rfl)]
        simp
    · intro k' hk'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk' ⊢
      rw [hbl'Get k'.1 k'.isLt] at hk'
      by_cases hkEq : k'.1 = k.1
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hkEq)] at hk'
        cases hk'
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hkEq)] at hk'
        cases hget' : s.blossoms.getD k'.1 none with
        | none => rw [hget'] at hk'; cases hk'
        | some r0 =>
          rw [hget'] at hk'
          simp only [decide_eq_true_eq] at hk' ⊢
          intro hl1
          obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, ⟨hr0Lt, _, _⟩, _, _⟩ :=
            hrec k' r0 hget'
          have hneB : s.surface.getD r0.base r0.base ≠ b := fun heq ↦ by
            rw [heq] at hl1; dsimp only [b, n] at hl1; omega
          have hnotSub : s.surface.getD r0.base r0.base ∉ r.sub := fun h ↦
            hchildNotSurfS _ h ⟨⟨r0.base, hr0Lt⟩, rfl⟩
          have hsr0Lt : s.surface.getD r0.base r0.base < 2 * n :=
            lt_two_mul_of_isActiveBlossom (hlam.2.2 ⟨r0.base, hr0Lt⟩).1
          rw [(hsurf'Char ⟨r0.base, hr0Lt⟩).1 hneB,
            (houtsideGet _ hsr0Lt hneB hnotSub).1] at hk'
          exact hk' hl1
  exact ⟨hrun', hs'Mate ▸ rfl, by
    simp only [phasePhi_eq]
    dsimp only [n, s', b] at hOuterGe hOuterLe hNonOuterLt
    omega⟩

end Papers.arxiv_2002_10627
