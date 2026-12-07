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

public import Papers.arxiv_2002_10627.Blossom.Defs
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Iteration

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith

/-!
# Polynomial-Time Encodings and Subroutines for Edmonds' Blossom Algorithm

This module defines polynomial-time binary/unary encodings for `BlossomRec` and `BlossomState`,
proves polynomial-time computability of the list/option/integer combinators used in
`Blossom/Defs.lean` (including encoding length helpers `length_encUnary_eq`, `length_encBool_eq`,
and branching combinator `cpt_iteP`), and proves polynomial-time computability of `pathFromRoot`
and `runReroot`.
-/

public section

namespace Papers.arxiv_2002_10627

open Turing.MultiTapeTM
open Turing.MultiTapeTM.ComputableInPolyTime

/-! ### Encoding Tuples and Struct Accessors -/

/-- Encoding of `BlossomRec` as nested pairs of its five fields. -/
@[expose] def encBlossomRec : BlossomRec ↪ List Bool :=
  ⟨fun r ↦ encPair (encPair (encPair (encPair encIntBin (encList encUnary))
      (encList (encPair encUnary encUnary))) (encList encBool)) encUnary
      ((((r.z, r.sub), r.bridge), r.verts), r.base),
    fun a b h ↦ by
      have hp := (encPair (encPair (encPair (encPair encIntBin (encList encUnary))
        (encList (encPair encUnary encUnary))) (encList encBool)) encUnary).injective h
      cases a; cases b
      simp only [Prod.mk.injEq] at hp
      rcases hp with ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩
      subst h1; subst h2; subst h3; subst h4; subst h5; rfl⟩

/-- Encoding of `BlossomState` as nested pairs of its eight fields. -/
@[expose] def encBlossomState : BlossomState ↪ List Bool :=
  ⟨fun s ↦
      encPair
        (encPair (encPair (encList (encOption encUnary)) (encList encIntBin))
          (encPair (encList (encOption encBlossomRec)) (encList encUnary)))
        (encPair (encPair (encList encUnary) (encList (encOption (encPair encUnary encUnary))))
          (encPair (encList encUnary) (encOption encBool)))
        (((s.mate, s.y), (s.blossoms, s.surface)),
          ((s.label, s.parentEdge), (s.root, s.done))),
    fun a b h ↦ by
      have hp := (encPair
        (encPair (encPair (encList (encOption encUnary)) (encList encIntBin))
          (encPair (encList (encOption encBlossomRec)) (encList encUnary)))
        (encPair (encPair (encList encUnary) (encList (encOption (encPair encUnary encUnary))))
          (encPair (encList encUnary) (encOption encBool)))).injective h
      cases a; cases b
      simp only [Prod.mk.injEq] at hp
      rcases hp with ⟨⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩, ⟨⟨h5, h6⟩, ⟨h7, h8⟩⟩⟩
      subst h1; subst h2; subst h3; subst h4; subst h5; subst h6; subst h7; subst h8; rfl⟩

/-- Length of a unary-encoded natural number equals the number itself. -/
theorem length_encUnary_eq (n : ℕ) : (encUnary n).length = n := List.length_replicate

/-- Length of an encoded Boolean is `1`. -/
theorem length_encBool_eq (b : Bool) : (encBool b).length = 1 := rfl

/-- Exact encoded length formula for `BlossomRec`. -/
theorem length_encBlossomRec_eq (r : BlossomRec) :
    (encBlossomRec r).length =
      2 * (2 * (2 * (2 * (encIntBin r.z).length + 1 + (encList encUnary r.sub).length) + 1 +
        (encList (encPair encUnary encUnary) r.bridge).length) + 1 +
        (encList encBool r.verts).length) + 1 + r.base := by
  change (encPair _ _ _).length = _
  simp only [length_encPair, length_encUnary_eq]

/-- Exact encoded length formula for `BlossomState`. -/
theorem length_encBlossomState_eq (s : BlossomState) :
    (encBlossomState s).length =
      2 * (2 * (2 * (encList (encOption encUnary) s.mate).length + 1 +
          (encList encIntBin s.y).length) + 1 +
        (2 * (encList (encOption encBlossomRec) s.blossoms).length + 1 +
          (encList encUnary s.surface).length)) + 1 +
      (2 * (2 * (encList encUnary s.label).length + 1 +
          (encList (encOption (encPair encUnary encUnary)) s.parentEdge).length) + 1 +
        (2 * (encList encUnary s.root).length + 1 +
          (encOption encBool s.done).length)) := by
  change (encPair _ _ _).length = _
  simp only [length_encPair]

/-- `MinWeightPMInst.cost` projection is poly-time. -/
theorem cpt_pmInst_cost :
    ComputableInPolyTime (fun x : MinWeightPMInst ↦ x.cost)
      encMinWeightPMInst (encList (encList (encOption encNat))) :=
  (fst _ _).comp (of_eq (f := fun x : MinWeightPMInst ↦ (x.cost, x.budget)) fun _ ↦ rfl)

/-- `MinWeightPMInst.budget` projection is poly-time. -/
theorem cpt_pmInst_budget :
    ComputableInPolyTime (fun x : MinWeightPMInst ↦ x.budget) encMinWeightPMInst encNat :=
  (snd _ _).comp (of_eq (f := fun x : MinWeightPMInst ↦ (x.cost, x.budget)) fun _ ↦ rfl)

private def blossomRecToTuple (r : BlossomRec) :=
  ((((r.z, r.sub), r.bridge), r.verts), r.base)

private theorem cpt_blossomRecToTuple :
    ComputableInPolyTime blossomRecToTuple encBlossomRec
      (encPair (encPair (encPair (encPair encIntBin (encList encUnary))
        (encList (encPair encUnary encUnary))) (encList encBool)) encUnary) :=
  of_eq fun _ ↦ rfl

/-- `BlossomRec.mk` is poly-time. -/
theorem cpt_blossomRec_mk {α : Type} {enc : α ↪ List Bool}
    {fz : α → ℤ} {fsub : α → List ℕ} {fbr : α → List (ℕ × ℕ)} {fv : α → List Bool} {fb : α → ℕ}
    (hz : ComputableInPolyTime fz enc encIntBin)
    (hsub : ComputableInPolyTime fsub enc (encList encUnary))
    (hbr : ComputableInPolyTime fbr enc (encList (encPair encUnary encUnary)))
    (hv : ComputableInPolyTime fv enc (encList encBool))
    (hb : ComputableInPolyTime fb enc encUnary) :
    ComputableInPolyTime (fun a ↦ BlossomRec.mk (fz a) (fsub a) (fbr a) (fv a) (fb a))
      enc encBlossomRec :=
  (of_eq (f := fun t : (((ℤ × List ℕ) × List (ℕ × ℕ)) × List Bool) × ℕ ↦
      BlossomRec.mk t.1.1.1.1 t.1.1.1.2 t.1.1.2 t.1.2 t.2) fun _ ↦ rfl).comp
    ((((hz.prod hsub).prod hbr).prod hv).prod hb)

/-- `BlossomRec.z` projection is poly-time. -/
theorem cpt_blossomRec_z : ComputableInPolyTime BlossomRec.z encBlossomRec encIntBin :=
  ((((fst _ _).comp (fst _ _)).comp (fst _ _)).comp (fst _ _)).comp cpt_blossomRecToTuple

/-- `BlossomRec.sub` projection is poly-time. -/
theorem cpt_blossomRec_sub :
    ComputableInPolyTime BlossomRec.sub encBlossomRec (encList encUnary) :=
  ((((snd _ _).comp (fst _ _)).comp (fst _ _)).comp (fst _ _)).comp cpt_blossomRecToTuple

/-- `BlossomRec.bridge` projection is poly-time. -/
theorem cpt_blossomRec_bridge :
    ComputableInPolyTime BlossomRec.bridge encBlossomRec (encList (encPair encUnary encUnary)) :=
  (((snd _ _).comp (fst _ _)).comp (fst _ _)).comp cpt_blossomRecToTuple

/-- `BlossomRec.verts` projection is poly-time. -/
theorem cpt_blossomRec_verts :
    ComputableInPolyTime BlossomRec.verts encBlossomRec (encList encBool) :=
  ((snd _ _).comp (fst _ _)).comp cpt_blossomRecToTuple

/-- `BlossomRec.base` projection is poly-time. -/
theorem cpt_blossomRec_base : ComputableInPolyTime BlossomRec.base encBlossomRec encUnary :=
  (snd _ _).comp cpt_blossomRecToTuple

private def blossomStateToTuple (s : BlossomState) :=
  (((s.mate, s.y), (s.blossoms, s.surface)), ((s.label, s.parentEdge), (s.root, s.done)))

private theorem cpt_blossomStateToTuple :
    ComputableInPolyTime blossomStateToTuple encBlossomState
      (encPair
        (encPair (encPair (encList (encOption encUnary)) (encList encIntBin))
          (encPair (encList (encOption encBlossomRec)) (encList encUnary)))
        (encPair (encPair (encList encUnary) (encList (encOption (encPair encUnary encUnary))))
          (encPair (encList encUnary) (encOption encBool)))) :=
  of_eq fun _ ↦ rfl

/-- `BlossomState.mk` is poly-time. -/
theorem cpt_blossomState_mk {α : Type} {enc : α ↪ List Bool}
    {fm : α → List (Option ℕ)} {fy : α → List ℤ} {fbl : α → List (Option BlossomRec)}
    {fs : α → List ℕ} {fl : α → List ℕ} {fp : α → List (Option (ℕ × ℕ))}
    {fr : α → List ℕ} {fd : α → Option Bool}
    (hm : ComputableInPolyTime fm enc (encList (encOption encUnary)))
    (hy : ComputableInPolyTime fy enc (encList encIntBin))
    (hbl : ComputableInPolyTime fbl enc (encList (encOption encBlossomRec)))
    (hs : ComputableInPolyTime fs enc (encList encUnary))
    (hl : ComputableInPolyTime fl enc (encList encUnary))
    (hp : ComputableInPolyTime fp enc (encList (encOption (encPair encUnary encUnary))))
    (hr : ComputableInPolyTime fr enc (encList encUnary))
    (hd : ComputableInPolyTime fd enc (encOption encBool)) :
    ComputableInPolyTime
      (fun a ↦ BlossomState.mk (fm a) (fy a) (fbl a) (fs a) (fl a) (fp a) (fr a) (fd a))
      enc encBlossomState :=
  (of_eq (f := fun t :
      (((List (Option ℕ) × List ℤ) × (List (Option BlossomRec) × List ℕ)) ×
        ((List ℕ × List (Option (ℕ × ℕ))) × (List ℕ × Option Bool))) ↦
      BlossomState.mk t.1.1.1 t.1.1.2 t.1.2.1 t.1.2.2 t.2.1.1 t.2.1.2 t.2.2.1 t.2.2.2)
    fun _ ↦ rfl).comp (((hm.prod hy).prod (hbl.prod hs)).prod ((hl.prod hp).prod (hr.prod hd)))

/-- `BlossomState.mate` projection is poly-time. -/
theorem cpt_state_mate :
    ComputableInPolyTime BlossomState.mate encBlossomState (encList (encOption encUnary)) :=
  (((fst _ _).comp (fst _ _)).comp (fst _ _)).comp cpt_blossomStateToTuple

/-- `BlossomState.y` projection is poly-time. -/
theorem cpt_state_y :
    ComputableInPolyTime BlossomState.y encBlossomState (encList encIntBin) :=
  (((snd _ _).comp (fst _ _)).comp (fst _ _)).comp cpt_blossomStateToTuple

/-- `BlossomState.blossoms` projection is poly-time. -/
theorem cpt_state_blossoms :
    ComputableInPolyTime BlossomState.blossoms encBlossomState
      (encList (encOption encBlossomRec)) :=
  (((fst _ _).comp (snd _ _)).comp (fst _ _)).comp cpt_blossomStateToTuple

/-- `BlossomState.surface` projection is poly-time. -/
theorem cpt_state_surface :
    ComputableInPolyTime BlossomState.surface encBlossomState (encList encUnary) :=
  (((snd _ _).comp (snd _ _)).comp (fst _ _)).comp cpt_blossomStateToTuple

/-- `BlossomState.label` projection is poly-time. -/
theorem cpt_state_label :
    ComputableInPolyTime BlossomState.label encBlossomState (encList encUnary) :=
  (((fst _ _).comp (fst _ _)).comp (snd _ _)).comp cpt_blossomStateToTuple

/-- `BlossomState.parentEdge` projection is poly-time. -/
theorem cpt_state_parentEdge :
    ComputableInPolyTime BlossomState.parentEdge encBlossomState
      (encList (encOption (encPair encUnary encUnary))) :=
  (((snd _ _).comp (fst _ _)).comp (snd _ _)).comp cpt_blossomStateToTuple

/-- `BlossomState.root` projection is poly-time. -/
theorem cpt_state_root :
    ComputableInPolyTime BlossomState.root encBlossomState (encList encUnary) :=
  (((fst _ _).comp (snd _ _)).comp (snd _ _)).comp cpt_blossomStateToTuple

/-- `BlossomState.done` projection is poly-time. -/
theorem cpt_state_done :
    ComputableInPolyTime BlossomState.done encBlossomState (encOption encBool) :=
  (((snd _ _).comp (snd _ _)).comp (snd _ _)).comp cpt_blossomStateToTuple

/-! ### Generic Poly-Time Combinators -/

/-- Extensionality for `ComputableInPolyTime`. -/
theorem cpt_congr {α β : Type} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {f g : α → β} (hf : ComputableInPolyTime f encA encB) (h : ∀ x, f x = g x) :
    ComputableInPolyTime g encA encB := by
  have heq : f = g := funext h
  exact heq ▸ hf

/-- Uncurried `mapWithInput`. -/
theorem cpt_mapWithInput' {α β γ : Type} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {encIn : γ ↪ List Bool} {l : γ → List α} {f : γ × α → β}
    (hl : ComputableInPolyTime l encIn (encList encA))
    (hf : ComputableInPolyTime f (encPair encIn encA) encB) :
    ComputableInPolyTime (fun x ↦ (l x).map fun a ↦ f (x, a)) encIn (encList encB) :=
  mapWithInput hl hf

/-- Uncurried `filterWithInput`. -/
theorem cpt_filterWithInput' {α γ : Type} {encA : α ↪ List Bool} {encIn : γ ↪ List Bool}
    {l : γ → List α} {p : γ × α → Bool}
    (hl : ComputableInPolyTime l encIn (encList encA))
    (hp : ComputableInPolyTime p (encPair encIn encA) encBool) :
    ComputableInPolyTime (fun x ↦ (l x).filter fun a ↦ p (x, a)) encIn (encList encA) :=
  filterWithInput hl hp

/-- Uncurried `flatMapWithInput`. -/
theorem cpt_flatMapWithInput' {α β γ : Type} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {encIn : γ ↪ List Bool} {l : γ → List α} {f : γ × α → List β}
    (hl : ComputableInPolyTime l encIn (encList encA))
    (hf : ComputableInPolyTime f (encPair encIn encA) (encList encB)) :
    ComputableInPolyTime (fun x ↦ (l x).flatMap fun a ↦ f (x, a)) encIn (encList encB) :=
  flatMapWithInput hl hf

/-- Uncurried `findWithInput`. -/
theorem cpt_findWithInput' {α γ : Type} {encA : α ↪ List Bool} {encIn : γ ↪ List Bool}
    {l : γ → List α} {p : γ × α → Bool}
    (hl : ComputableInPolyTime l encIn (encList encA))
    (hp : ComputableInPolyTime p (encPair encIn encA) encBool) :
    ComputableInPolyTime (fun x ↦ (l x).find? fun a ↦ p (x, a)) encIn (encOption encA) :=
  findWithInput hl hp

/-- Uncurried `anyWithInput`. -/
theorem cpt_anyWithInput' {α γ : Type} {encA : α ↪ List Bool} {encIn : γ ↪ List Bool}
    {l : γ → List α} {p : γ × α → Bool}
    (hl : ComputableInPolyTime l encIn (encList encA))
    (hp : ComputableInPolyTime p (encPair encIn encA) encBool) :
    ComputableInPolyTime (fun x ↦ (l x).any fun a ↦ p (x, a)) encIn encBool :=
  anyWithInput hl hp

/-- Branching on `Option` with `match` syntax is poly-time (curried body). -/
theorem cpt_optionMatch {α β γ : Type} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {encC : γ ↪ List Bool} {value : α → Option β} {fallback : α → γ} {body : α → β → γ}
    (hvalue : ComputableInPolyTime value encA (encOption encB))
    (hfallback : ComputableInPolyTime fallback encA encC)
    (hbody : ComputableInPolyTime (fun p : α × β ↦ body p.1 p.2) (encPair encA encB) encC) :
    ComputableInPolyTime (fun a ↦ match value a with | none => fallback a | some b => body a b)
      encA encC := by
  have h := optionElimWithInput hvalue hfallback hbody
  convert h using 1; funext a; cases value a <;> rfl

/-- Branching on `Option` with `match` syntax is poly-time (uncurried body). -/
theorem cpt_optionMatch' {α β γ : Type} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {encC : γ ↪ List Bool} {value : α → Option β} {fallback : α → γ} {body : α × β → γ}
    (hvalue : ComputableInPolyTime value encA (encOption encB))
    (hfallback : ComputableInPolyTime fallback encA encC)
    (hbody : ComputableInPolyTime body (encPair encA encB) encC) :
    ComputableInPolyTime
      (fun a ↦ match value a with | none => fallback a | some b => body (a, b))
      encA encC :=
  cpt_optionMatch hvalue hfallback hbody

/-- `if P a then t a else e a` for poly-time decidable `P` is poly-time. -/
theorem cpt_iteP {α β : Type} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {P : α → Prop} [DecidablePred P] {t e : α → β}
    (hc : ComputableInPolyTime (fun a ↦ decide (P a)) encA encBool)
    (ht : ComputableInPolyTime t encA encB) (he : ComputableInPolyTime e encA encB) :
    ComputableInPolyTime (fun a ↦ if P a then t a else e a) encA encB := by
  simpa only [decide_eq_true_eq] using ComputableInPolyTime.ite hc ht he

/-- `listSet` is poly-time. -/
theorem cpt_listSet {α γ : Type} {encA : α ↪ List Bool} {encIn : γ ↪ List Bool}
    {l : γ → List α} {idx : γ → ℕ} {val : γ → α}
    (hl : ComputableInPolyTime l encIn (encList encA))
    (hidx : ComputableInPolyTime idx encIn encUnary)
    (hval : ComputableInPolyTime val encIn encA) :
    ComputableInPolyTime (fun x ↦ listSet (l x) (idx x) (val x)) encIn (encList encA) := by
  simp only [listSet_eq]
  apply mapWithInput ((zipIdx encA).comp hl)
  exact cpt_iteP (((snd _ _).comp (snd _ _)).decide_eq' (hidx.comp (fst _ _)))
    (hval.comp (fst _ _)) ((fst _ _).comp (snd _ _))

/-- `natMem` is poly-time. -/
theorem cpt_natMem {γ : Type} {encIn : γ ↪ List Bool} {l : γ → List ℕ} {x : γ → ℕ}
    (hl : ComputableInPolyTime l encIn (encList encUnary))
    (hx : ComputableInPolyTime x encIn encUnary) :
    ComputableInPolyTime (fun a ↦ natMem (l a) (x a)) encIn encBool := by
  simp only [natMem_eq]
  exact anyWithInput hl ((snd _ _).decide_eq' (hx.comp (fst _ _)))

/-- `commonPrefixLen` is poly-time. -/
theorem cpt_commonPrefixLen {γ : Type} {encIn : γ ↪ List Bool} {a b : γ → List ℕ}
    (ha : ComputableInPolyTime a encIn (encList encUnary))
    (hb : ComputableInPolyTime b encIn (encList encUnary)) :
    ComputableInPolyTime (fun x ↦ commonPrefixLen (a x) (b x)) encIn encUnary := by
  simp only [commonPrefixLen_eq]
  have hm : ComputableInPolyTime (fun x ↦ min (a x).length (b x).length) encIn encUnary :=
    unary_min.comp (((length_list encUnary).comp ha).prod ((length_list encUnary).comp hb))
  have hf : ComputableInPolyTime
      (fun x ↦ (List.range (min (a x).length (b x).length)).find? fun i ↦
        decide ((a x).getD i 0 ≠ (b x).getD i 0))
      encIn (encOption encUnary) := by
    apply findWithInput (range.comp hm)
    have hga := listGetDWithInput (ha.comp (fst _ _)) (snd _ _) 0
    have hgb := listGetDWithInput (hb.comp (fst _ _)) (snd _ _) 0
    have hne : ComputableInPolyTime
        (fun p : γ × ℕ ↦ !(decide ((a p.1).getD p.2 0 = (b p.1).getD p.2 0)))
        (encPair encIn encUnary) encBool := bool_not.comp (hga.decide_eq' hgb)
    simpa only [ne_eq, decide_not] using hne
  exact optionGetDWithInput hf hm

/-- `rotateList` is poly-time. -/
theorem cpt_rotateList {α γ : Type} {encA : α ↪ List Bool} {encIn : γ ↪ List Bool}
    {l : γ → List α} {k : γ → ℕ}
    (hl : ComputableInPolyTime l encIn (encList encA))
    (hk : ComputableInPolyTime k encIn encUnary) :
    ComputableInPolyTime (fun x ↦ rotateList (l x) (k x)) encIn (encList encA) :=
  (listAppend encA).comp ((listDropWithInput hl hk).prod (listTakeWithInput hl hk))

/-- `findIdxDefault` is poly-time (curried predicate). -/
theorem cpt_findIdxDefault {α γ : Type} {encA : α ↪ List Bool} {encIn : γ ↪ List Bool}
    {l : γ → List α} {p : γ → α → Bool}
    (hl : ComputableInPolyTime l encIn (encList encA))
    (hp : ComputableInPolyTime (fun q : γ × α ↦ p q.1 q.2) (encPair encIn encA) encBool) :
    ComputableInPolyTime (fun x ↦ findIdxDefault (l x) (p x)) encIn encUnary := by
  simp only [findIdxDefault_eq]
  have hfind : ComputableInPolyTime
      (fun x ↦ (l x).zipIdx.find? fun q ↦ p x q.1)
      encIn (encOption (encPair encA encUnary)) :=
    findWithInput ((zipIdx encA).comp hl) (hp.comp ((fst _ _).prod ((fst _ _).comp (snd _ _))))
  have hmap : ComputableInPolyTime
      (fun x ↦ ((l x).zipIdx.find? fun q ↦ p x q.1).map Prod.snd) encIn (encOption encUnary) :=
    optionMapWithInput hfind ((snd _ _).comp (snd _ _))
  exact optionGetDWithInput hmap (const 0)

/-- `findIdxDefault` is poly-time (uncurried predicate). -/
theorem cpt_findIdxDefault' {α γ : Type} {encA : α ↪ List Bool} {encIn : γ ↪ List Bool}
    {l : γ → List α} {p : γ × α → Bool}
    (hl : ComputableInPolyTime l encIn (encList encA))
    (hp : ComputableInPolyTime p (encPair encIn encA) encBool) :
    ComputableInPolyTime (fun x ↦ findIdxDefault (l x) fun a ↦ p (x, a)) encIn encUnary :=
  cpt_findIdxDefault hl hp

/-- `halfNonneg` is poly-time on `encIntBin`. -/
theorem cpt_halfNonneg : ComputableInPolyTime halfNonneg encIntBin encIntBin :=
  intBin_natCast.comp (binary_shiftRight.comp (intBin_natAbs_toNat_aux))
where
  intBin_natAbs_toNat_aux :
      ComputableInPolyTime (fun x : ℤ ↦ (x.toNat, 1)) encIntBin (encPair encNat encNat) :=
    intBin_toNat.prod (const 1)

/-- `pmCost2` is poly-time. -/
theorem cpt_pmCost2 :
    ComputableInPolyTime (fun p : (List (List (Option ℕ)) × ℕ) × ℕ ↦ pmCost2 p.1.1 p.1.2 p.2)
      (encPair (encPair (encList (encList (encOption encNat))) encUnary) encUnary)
      (encOption encIntBin) := by
  simp only [pmCost2_eq]
  let encP := encPair (encPair (encList (encList (encOption encNat))) encUnary) encUnary
  refine cpt_iteP (((snd _ _).comp (fst _ _)).decide_eq' (snd _ _)) (const none) ?_
  have hmap : ComputableInPolyTime
      (fun p : (List (List (Option ℕ)) × ℕ) × ℕ ↦
        (costTableGet p.1.1 p.1.2 p.2).map fun w : ℕ ↦ (2 : ℤ) * (w : ℤ))
      encP (encOption encIntBin) :=
    optionMapWithInput (encB := encNat) (encC := encIntBin) computableInPolyTime_costTableGet
      (intBin_mul' (const (encIn := encPair encP encNat) (encOut := encIntBin) (2 : ℤ))
        (intBin_natCast.comp (snd encP encNat)))
  convert hmap using 1
  funext p; cases costTableGet p.1.1 p.1.2 p.2 <;> rfl

/-- `optMinInt` is poly-time. -/
theorem cpt_optMinInt :
    ComputableInPolyTime (fun p : Option ℤ × Option ℤ ↦ optMinInt p.1 p.2)
      (encPair (encOption encIntBin) (encOption encIntBin)) (encOption encIntBin) := by
  let encP := encPair (encOption encIntBin) (encOption encIntBin)
  have h := cpt_optionMatch' (fst (encOption encIntBin) (encOption encIntBin))
    (snd (encOption encIntBin) (encOption encIntBin))
    (cpt_optionMatch' ((snd (encOption encIntBin) (encOption encIntBin)).comp (fst encP encIntBin))
      ((optionSome encIntBin).comp (snd encP encIntBin))
      ((optionSome encIntBin).comp
        (cpt_iteP
          (intBin_le' ((snd encP encIntBin).comp (fst (encPair encP encIntBin) encIntBin))
            (snd (encPair encP encIntBin) encIntBin))
          ((snd encP encIntBin).comp (fst (encPair encP encIntBin) encIntBin))
          (snd (encPair encP encIntBin) encIntBin))))
  convert h using 1
  funext ⟨a, b⟩
  cases a <;> cases b <;> rfl

/-- `optMinList` is poly-time. -/
theorem cpt_optMinList :
    ComputableInPolyTime optMinList (encList (encOption encIntBin)) (encOption encIntBin) := by
  change ComputableInPolyTime (fun l ↦ optMinList l)
    (encList (encOption encIntBin)) (encOption encIntBin)
  simp only [optMinList_eq]
  refine foldl' (encA := encOption encIntBin) (encB := encOption encIntBin)
    (encL := encList (encOption encIntBin))
    (id' (encIn := encList (encOption encIntBin))) (const none) cpt_optMinInt
    (B := fun l ↦ (encList (encOption encIntBin) l).length + 1)
    (PolyBounded.of_forall_le 1 1 fun l ↦ by simp) fun l i _ ↦ ?_
  have hmem : ∀ (init : Option ℤ) (xs : List (Option ℤ)),
      (xs.foldl optMinInt init = none ∨ xs.foldl optMinInt init = init ∨
        xs.foldl optMinInt init ∈ xs) := by
    intro init xs
    induction xs generalizing init with
    | nil => right; left; rfl
    | cons a t ih =>
      rw [List.foldl_cons]
      rcases ih (optMinInt init a) with h0 | h1 | h2
      · exact Or.inl h0
      · rw [h1]
        cases init with
        | none => cases a <;> simp [optMinInt_eq]
        | some i0 =>
          cases a with
          | none => simp [optMinInt_eq]
          | some a0 => simp only [optMinInt_eq]; split_ifs <;> simp
      · exact Or.inr (Or.inr (List.mem_cons_of_mem a h2))
  rcases hmem none (l.take i) with h0 | h0 | h0
  · rw [h0, encOption_none]; simp
  · rw [h0, encOption_none]; simp
  · have hmemL : (l.take i).foldl optMinInt none ∈ l := List.mem_of_mem_take h0
    have hle : (encOption encIntBin ((l.take i).foldl optMinInt none)).length ≤
        (encList (encOption encIntBin) l).length := by
      have hsum := sum_length_le_length_encList (enc := encOption encIntBin) l
      have h1 : (encOption encIntBin ((l.take i).foldl optMinInt none)).length ≤
          (l.map fun a ↦ (encOption encIntBin a).length).sum :=
        List.le_sum_of_mem (List.mem_map_of_mem hmemL)
      exact h1.trans hsum
    omega

/-! ### Blossom Helpers, `pathFromRoot`, and `runReroot` -/

/-- `blossomVerts` is poly-time. -/
theorem cpt_blossomVerts :
    ComputableInPolyTime
      (fun p : ((ℕ × List (Option BlossomRec)) × ℕ) × ℕ ↦ blossomVerts p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair encUnary (encList (encOption encBlossomRec))) encUnary) encUnary)
      encBool := by
  simp only [blossomVerts_eq]
  let encA := encPair encUnary (encList (encOption encBlossomRec))
  let encB := encPair encA encUnary
  let encP := encPair encB encUnary
  have hN : ComputableInPolyTime (fun p : ((ℕ × List (Option BlossomRec)) × ℕ) × ℕ ↦ p.1.1.1)
      encP encUnary := ((fst _ _).comp (fst encA encUnary)).comp (fst encB encUnary)
  have hBl : ComputableInPolyTime (fun p : ((ℕ × List (Option BlossomRec)) × ℕ) × ℕ ↦ p.1.1.2)
      encP (encList (encOption encBlossomRec)) :=
    ((snd _ _).comp (fst encA encUnary)).comp (fst encB encUnary)
  have hId : ComputableInPolyTime (fun p : ((ℕ × List (Option BlossomRec)) × ℕ) × ℕ ↦ p.1.2)
      encP encUnary := (snd encA encUnary).comp (fst encB encUnary)
  have hV : ComputableInPolyTime (fun p : ((ℕ × List (Option BlossomRec)) × ℕ) × ℕ ↦ p.2)
      encP encUnary := snd encB encUnary
  refine cpt_iteP (unary_lt.comp (hId.prod hN)) (hV.decide_eq' hId) ?_
  have hslot := listGetDWithInput hBl (unary_sub.comp (hId.prod hN)) none
  have h := cpt_optionMatch' hslot (const false)
    (listGetDWithInput (cpt_blossomRec_verts.comp (snd encP encBlossomRec))
      (hV.comp (fst encP encBlossomRec)) false)
  refine cpt_congr h fun p ↦ ?_
  dsimp only [Function.comp_apply]
  cases p.1.1.2.getD (p.1.2 - p.1.1.1) none <;> rfl

/-- `blossomBase` is poly-time. -/
theorem cpt_blossomBase :
    ComputableInPolyTime
      (fun p : (ℕ × List (Option BlossomRec)) × ℕ ↦ blossomBase p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary (encList (encOption encBlossomRec))) encUnary) encUnary := by
  simp only [blossomBase_eq]
  let encA := encPair encUnary (encList (encOption encBlossomRec))
  let encP := encPair encA encUnary
  have hN : ComputableInPolyTime (fun p : (ℕ × List (Option BlossomRec)) × ℕ ↦ p.1.1)
      encP encUnary := (fst _ _).comp (fst encA encUnary)
  have hBl : ComputableInPolyTime (fun p : (ℕ × List (Option BlossomRec)) × ℕ ↦ p.1.2)
      encP (encList (encOption encBlossomRec)) := (snd _ _).comp (fst encA encUnary)
  have hId : ComputableInPolyTime (fun p : (ℕ × List (Option BlossomRec)) × ℕ ↦ p.2)
      encP encUnary := snd encA encUnary
  refine cpt_iteP (unary_lt.comp (hId.prod hN)) hId ?_
  have hslot := listGetDWithInput hBl (unary_sub.comp (hId.prod hN)) none
  have h := cpt_optionMatch' hslot hId (cpt_blossomRec_base.comp (snd encP encBlossomRec))
  refine cpt_congr h fun p ↦ ?_
  dsimp only [Function.comp_apply]
  cases p.1.2.getD (p.2 - p.1.1) none <;> rfl

/-- `edgeSlack` is poly-time. -/
theorem cpt_edgeSlack :
    ComputableInPolyTime
      (fun p : ((List (List (Option ℕ)) × List ℤ) × ℕ) × ℕ ↦ edgeSlack p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair (encList (encList (encOption encNat))) (encList encIntBin))
        encUnary) encUnary) (encOption encIntBin) := by
  simp only [edgeSlack_eq]
  let encC := encList (encList (encOption encNat))
  let encA := encPair encC (encList encIntBin)
  let encB := encPair encA encUnary
  let encP := encPair encB encUnary
  have hCost : ComputableInPolyTime
      (fun p : ((List (List (Option ℕ)) × List ℤ) × ℕ) × ℕ ↦ p.1.1.1) encP encC :=
    ((fst encC (encList encIntBin)).comp (fst encA encUnary)).comp (fst encB encUnary)
  have hY : ComputableInPolyTime
      (fun p : ((List (List (Option ℕ)) × List ℤ) × ℕ) × ℕ ↦ p.1.1.2) encP (encList encIntBin) :=
    ((snd encC (encList encIntBin)).comp (fst encA encUnary)).comp (fst encB encUnary)
  have hU : ComputableInPolyTime
      (fun p : ((List (List (Option ℕ)) × List ℤ) × ℕ) × ℕ ↦ p.1.2) encP encUnary :=
    (snd encA encUnary).comp (fst encB encUnary)
  have hV : ComputableInPolyTime
      (fun p : ((List (List (Option ℕ)) × List ℤ) × ℕ) × ℕ ↦ p.2) encP encUnary :=
    snd encB encUnary
  have hc := cpt_pmCost2.comp ((hCost.prod hU).prod hV)
  refine optionMapWithInput hc ?_
  have hyu := listGetDWithInput (hY.comp (fst encP encIntBin))
    (hU.comp (fst encP encIntBin)) (0 : ℤ)
  have hyv := listGetDWithInput (hY.comp (fst encP encIntBin))
    (hV.comp (fst encP encIntBin)) (0 : ℤ)
  exact intBin_sub' (intBin_sub' (snd encP encIntBin) hyu) hyv

/-- `isTightEdge` is poly-time. -/
theorem cpt_isTightEdge :
    ComputableInPolyTime
      (fun p : ((List (List (Option ℕ)) × List ℤ) × ℕ) × ℕ ↦
        isTightEdge p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair (encList (encList (encOption encNat))) (encList encIntBin))
        encUnary) encUnary) encBool := by
  simp only [isTightEdge_eq]
  have h := cpt_optionMatch' cpt_edgeSlack (const false) (intBin_isZero.comp (snd _ _))
  convert h using 1; funext p; cases edgeSlack p.1.1.1 p.1.1.2 p.1.2 p.2 <;> rfl

/-- `parentBlossom` is poly-time. -/
theorem cpt_parentBlossom :
    ComputableInPolyTime (fun p : BlossomState × ℕ ↦ parentBlossom p.1 p.2)
      (encPair encBlossomState encUnary) (encOption encUnary) := by
  simp only [parentBlossom_eq]
  let encP := encPair encBlossomState encUnary
  let encE := encPair encUnary encUnary
  have hpe := listGetDWithInput (cpt_state_parentEdge.comp (fst encBlossomState encUnary))
    (snd encBlossomState encUnary) none
  have hsf : ComputableInPolyTime (fun q : (BlossomState × ℕ) × (ℕ × ℕ) ↦ q.1.1.surface)
      (encPair encP encE) (encList encUnary) :=
    cpt_state_surface.comp ((fst encBlossomState encUnary).comp (fst encP encE))
  have hp1 : ComputableInPolyTime (fun q : (BlossomState × ℕ) × (ℕ × ℕ) ↦ q.2.1)
      (encPair encP encE) encUnary := (fst encUnary encUnary).comp (snd encP encE)
  have hlen := (length_list encUnary).comp hsf
  have hlt := unary_lt.comp (hp1.prod hlen)
  have hget := listGetDWithInput hsf hp1 0
  have heq : ComputableInPolyTime
      (fun q : (BlossomState × ℕ) × (ℕ × ℕ) ↦
        if q.2.1 < q.1.1.surface.length then q.1.1.surface.getD q.2.1 0 else q.2.1)
      (encPair encP encE) encUnary := cpt_iteP hlt hget hp1
  have h := cpt_optionMatch' hpe (const none) ((optionSome encUnary).comp heq)
  refine cpt_congr h fun ⟨s, b⟩ ↦ ?_
  dsimp only [Function.comp_apply]
  cases s.parentEdge.getD b none with
  | none => rfl
  | some e =>
    dsimp only
    congr 1
    by_cases hlt' : e.1 < s.surface.length
    · simp [hlt']
    · simp [hlt']

/-- Helper: `l.getD k k` is poly-time for unary `List ℕ`. -/
theorem cpt_listGetD_self {γ : Type} {encIn : γ ↪ List Bool}
    {l : γ → List ℕ} {k : γ → ℕ}
    (hl : ComputableInPolyTime l encIn (encList encUnary))
    (hk : ComputableInPolyTime k encIn encUnary) :
    ComputableInPolyTime (fun x ↦ (l x).getD (k x) (k x)) encIn encUnary := by
  have h := cpt_iteP (unary_lt.comp (hk.prod ((length_list encUnary).comp hl)))
    (listGetDWithInput hl hk 0) hk
  convert h using 1
  funext x
  by_cases hlt : k x < (l x).length
  · simp [hlt]
  · simp [hlt]

/-- `pathStep` is poly-time. -/
theorem cpt_pathStep :
    ComputableInPolyTime (fun p : BlossomState × (ℕ × List ℕ) ↦ pathStep p.1 p.2)
      (encPair encBlossomState (encPair encUnary (encList encUnary)))
      (encPair encUnary (encList encUnary)) := by
  simp only [pathStep_eq]
  let encSt := encPair encUnary (encList encUnary)
  let encIn := encPair encBlossomState encSt
  have hpb := cpt_parentBlossom.comp
    ((fst encBlossomState encSt).prod
      ((fst encUnary (encList encUnary)).comp (snd encBlossomState encSt)))
  have h := cpt_optionMatch' hpb (snd encBlossomState encSt)
    ((snd encIn encUnary).prod ((cons encUnary).comp
      ((snd encIn encUnary).prod
        ((snd encUnary (encList encUnary)).comp
          ((snd encBlossomState encSt).comp (fst encIn encUnary))))))
  refine cpt_congr h fun ⟨s, ⟨cur, acc⟩⟩ ↦ ?_
  dsimp only [Function.comp_apply]
  cases parentBlossom s cur <;> rfl

/-- Elementwise length bound on `encUnary` list. -/
theorem length_encList_unary_le (l : List ℕ) {B : ℕ} (h : ∀ x ∈ l, x ≤ B) :
    (encList encUnary l).length ≤ l.length * (2 * B + 1) :=
  length_encList_le encUnary l fun x hx ↦ by rw [length_encUnary_eq]; exact h x hx

/-- Every unary element of `l` is bounded by `(encList encUnary l).length`. -/
theorem mem_le_length_encList_unary {l : List ℕ} {x : ℕ} (hx : x ∈ l) :
    x ≤ (encList encUnary l).length := by
  have h1 : (encUnary x).length ≤ (l.map fun a ↦ (encUnary a).length).sum :=
    List.le_sum_of_mem (List.mem_map_of_mem hx)
  have h2 := sum_length_le_length_encList (enc := encUnary) l
  rw [length_encUnary_eq] at h1
  exact h1.trans h2

/-- `pathFromRoot` is poly-time. -/
theorem cpt_pathFromRoot :
    ComputableInPolyTime
      (fun p : (ℕ × BlossomState) × ℕ ↦ pathFromRoot p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary encBlossomState) encUnary) (encList encUnary) := by
  simp only [pathFromRoot_eq]
  let encIn := encPair (encPair encUnary encBlossomState) encUnary
  let encSt := encPair encUnary (encList encUnary)
  have hinit : ComputableInPolyTime (fun p : (ℕ × BlossomState) × ℕ ↦ (p.2, [p.2]))
      encIn encSt :=
    (snd _ _).prod ((cons encUnary).comp ((snd _ _).prod (const [])))
  have hiter : ComputableInPolyTime
      (fun p : (ℕ × BlossomState) × ℕ ↦ (pathStep p.1.2)^[p.1.1] (p.2, [p.2])) encIn encSt := by
    refine iterateWith ((snd _ _).comp (fst _ _)) ((fst _ _).comp (fst _ _)) hinit cpt_pathStep
      (bound := fun p ↦ 4 * ((encIn p).length + 1) ^ 2)
      (PolyBounded.of_forall_le 4 2 fun _ ↦ le_rfl) fun p i hi ↦ ?_
    set L := (encIn p).length
    have hLdef : L = 2 * (2 * p.1.1 + 1 + (encBlossomState p.1.2).length) + 1 + p.2 := by
      simp [L, encIn, length_encPair]
    have hL_n : p.1.1 ≤ L := by omega
    have hL_b : p.2 ≤ L := by omega
    have hL_s : (encBlossomState p.1.2).length ≤ L := by omega
    have hL_pe : (encList (encOption (encPair encUnary encUnary)) p.1.2.parentEdge).length ≤ L := by
      have h1 := length_encBlossomState_eq p.1.2; omega
    have hL_sf : (encList encUnary p.1.2.surface).length ≤ L := by
      have h1 := length_encBlossomState_eq p.1.2; omega
    have hpb_le : ∀ cur q, parentBlossom p.1.2 cur = some q → q ≤ L := by
      intro cur q hq
      simp only [parentBlossom_eq] at hq
      cases hpe : p.1.2.parentEdge.getD cur none with
      | none =>
        rw [hpe] at hq; cases hq
      | some e =>
        rw [hpe] at hq
        injection hq with hq'
        subst hq'
        by_cases hlt : e.1 < p.1.2.surface.length
        · rw [List.getD_eq_getElem _ _ hlt]
          exact (mem_le_length_encList_unary (List.getElem_mem hlt)).trans hL_sf
        · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hlt)]
          by_cases hcur : cur < p.1.2.parentEdge.length
          · rw [List.getD_eq_getElem _ _ hcur] at hpe
            have hmem : some e ∈ p.1.2.parentEdge := hpe ▸ List.getElem_mem hcur
            have h1 : (encOption (encPair encUnary encUnary) (some e)).length ≤
                (encList (encOption (encPair encUnary encUnary)) p.1.2.parentEdge).length :=
              (List.le_sum_of_mem (List.mem_map_of_mem
                (f := fun a ↦ (encOption (encPair encUnary encUnary) a).length) hmem)).trans
                (sum_length_le_length_encList _ p.1.2.parentEdge)
            simp only [encOption_some, List.length_cons, length_encPair, length_encUnary_eq] at h1
            omega
          · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hcur)] at hpe
            cases hpe
    have hinv : ∀ t, ((pathStep p.1.2)^[t] (p.2, [p.2])).1 ≤ L ∧
        ((pathStep p.1.2)^[t] (p.2, [p.2])).2.length ≤ t + 1 ∧
        ∀ x ∈ ((pathStep p.1.2)^[t] (p.2, [p.2])).2, x ≤ L := by
      intro t
      induction t with
      | zero => simp [hL_b]
      | succ k ih =>
        rw [Function.iterate_succ_apply']
        set st := (pathStep p.1.2)^[k] (p.2, [p.2])
        dsimp only [pathStep_eq]
        cases hq : parentBlossom p.1.2 st.1 with
        | none =>
          dsimp only
          exact ⟨ih.1, by omega, ih.2.2⟩
        | some q =>
          have hqL := hpb_le _ _ hq
          dsimp only
          refine ⟨hqL, by simp only [List.length_cons]; omega, ?_⟩
          intro x hx
          rcases List.mem_cons.mp hx with rfl | hmem
          · exact hqL
          · exact ih.2.2 x hmem
    obtain ⟨h1, hlen, hmem⟩ := hinv i
    have hlist := length_encList_unary_le _ hmem
    simp only [encSt, length_encPair, length_encUnary_eq]
    have hle1 : ((pathStep p.1.2)^[i] (p.2, [p.2])).2.length ≤ L + 1 := by omega
    nlinarith
  exact (snd _ _).comp hiter

/-- `allocBlossomSlot` is poly-time. -/
theorem cpt_allocBlossomSlot :
    ComputableInPolyTime (fun p : ℕ × List (Option BlossomRec) ↦ allocBlossomSlot p.1 p.2)
      (encPair encUnary (encList (encOption encBlossomRec))) encUnary := by
  simp only [allocBlossomSlot_eq]
  let encB := encList (encOption encBlossomRec)
  let encP := encPair encUnary encB
  have hf : ComputableInPolyTime
      (fun p : ℕ × List (Option BlossomRec) ↦
        (List.range p.1).find? fun k ↦ (p.2.getD k none).isNone)
      encP (encOption encUnary) := by
    apply findWithInput (range.comp (fst encUnary encB))
    have hget := listGetDWithInput
      ((snd encUnary encB).comp (fst encP encUnary)) (snd encP encUnary) none
    have h := bool_not.comp (optionIsSome hget)
    refine cpt_congr h fun q ↦ ?_
    dsimp only [Function.comp_apply]
    cases q.1.2.getD q.2 none <;> rfl
  exact optionGetDWithInput hf (const 0)

/-- `findPair` for any poly-time binary predicate is poly-time (curried predicate). -/
theorem cpt_findPair {γ : Type} {encIn : γ ↪ List Bool} {n : γ → ℕ} {p : γ → ℕ → ℕ → Bool}
    (hn : ComputableInPolyTime n encIn encUnary)
    (hp : ComputableInPolyTime (fun r : (γ × ℕ) × ℕ ↦ p r.1.1 r.1.2 r.2)
      (encPair (encPair encIn encUnary) encUnary) encBool) :
    ComputableInPolyTime (fun x ↦ findPair (n x) (p x))
      encIn (encOption (encPair encUnary encUnary)) := by
  simp only [findPair_eq]
  have hpairs : ComputableInPolyTime
      (fun x ↦ (List.range (n x)).flatMap fun u ↦ (List.range (n x)).map fun v ↦ (u, v))
      encIn (encList (encPair encUnary encUnary)) := by
    apply flatMapWithInput (range.comp hn)
    apply mapWithInput (range.comp (hn.comp (fst _ _)))
    exact ((snd _ _).comp (fst _ _)).prod (snd _ _)
  exact findWithInput hpairs
    (hp.comp (((fst _ _).prod ((fst _ _).comp (snd _ _))).prod ((snd _ _).comp (snd _ _))))

/-- `findPair` for any poly-time binary predicate is poly-time (uncurried predicate). -/
theorem cpt_findPair' {γ : Type} {encIn : γ ↪ List Bool} {n : γ → ℕ} {p : (γ × ℕ) × ℕ → Bool}
    (hn : ComputableInPolyTime n encIn encUnary)
    (hp : ComputableInPolyTime p (encPair (encPair encIn encUnary) encUnary) encBool) :
    ComputableInPolyTime (fun x ↦ findPair (n x) fun u v ↦ p ((x, u), v))
      encIn (encOption (encPair encUnary encUnary)) :=
  cpt_findPair hn hp

/-- `applyMatchPairs` is poly-time. -/
theorem cpt_applyMatchPairs :
    ComputableInPolyTime
      (fun p : List (Option ℕ) × List (ℕ × ℕ) ↦ applyMatchPairs p.1 p.2)
      (encPair (encList (encOption encUnary)) (encList (encPair encUnary encUnary)))
      (encList (encOption encUnary)) := by
  simp only [applyMatchPairs_eq]
  let encM := encList (encOption encUnary)
  let encE := encList (encPair encUnary encUnary)
  let encP := encPair encM encE
  let encQ := encPair encP encUnary
  apply mapWithInput (range.comp ((length_list (encOption encUnary)).comp (fst encM encE)))
  have hfind : ComputableInPolyTime
      (fun q : (List (Option ℕ) × List (ℕ × ℕ)) × ℕ ↦
        q.1.2.find? fun e ↦ decide (e.1 = q.2) || decide (e.2 = q.2))
      encQ (encOption (encPair encUnary encUnary)) := by
    apply findWithInput ((snd encM encE).comp (fst encP encUnary))
    exact bool_or.comp
      ((((fst _ _).comp (snd _ _)).decide_eq' ((snd _ _).comp (fst _ _))).prod
        (((snd _ _).comp (snd _ _)).decide_eq' ((snd _ _).comp (fst _ _))))
  have h := cpt_optionMatch' hfind
    (listGetDWithInput ((fst encM encE).comp (fst encP encUnary)) (snd encP encUnary) none)
    ((optionSome encUnary).comp
      (cpt_iteP
        (((fst encUnary encUnary).comp (snd encQ (encPair encUnary encUnary))).decide_eq'
          ((snd encP encUnary).comp (fst encQ (encPair encUnary encUnary))))
        ((snd encUnary encUnary).comp (snd encQ (encPair encUnary encUnary)))
        ((fst encUnary encUnary).comp (snd encQ (encPair encUnary encUnary)))))
  convert h using 1
  funext ⟨⟨mate, edges⟩, u⟩
  cases edges.find? (fun e ↦ decide (e.1 = u) || decide (e.2 = u)) <;> rfl

/-- `rerootStep` is poly-time. -/
theorem cpt_rerootStep :
    ComputableInPolyTime
      (fun p : ℕ × ((List (Option ℕ) × List (Option BlossomRec)) × List (ℕ × ℕ)) ↦
        rerootStep p.1 p.2)
      (encPair encUnary (encPair (encPair (encList (encOption encUnary))
        (encList (encOption encBlossomRec))) (encList (encPair encUnary encUnary))))
      (encPair (encPair (encList (encOption encUnary))
        (encList (encOption encBlossomRec))) (encList (encPair encUnary encUnary))) := by
  let encT := encPair encUnary encUnary
  let encMB := encPair (encList (encOption encUnary)) (encList (encOption encBlossomRec))
  let encSt := encPair encMB (encList encT)
  let encIn := encPair encUnary encSt
  have hN : ComputableInPolyTime (fun p : ℕ × _ ↦ p.1) encIn encUnary := fst encUnary encSt
  have hS : ComputableInPolyTime (fun p : ℕ × _ ↦ p.2) encIn encSt := snd encUnary encSt
  have hMB := (fst encMB (encList encT)).comp hS
  have hTasksIn := (snd encMB (encList encT)).comp hS
  have hEmpty := (listIsEmpty' encT).comp hTasksIn
  have hHead := (headD (encA := encT) (encL := encList encT) (0, 0)).comp hTasksIn
  have hRest := (listTail encT).comp hTasksIn
  have hMate := (fst (encList (encOption encUnary)) (encList (encOption encBlossomRec))).comp hMB
  have hBl := (snd (encList (encOption encUnary)) (encList (encOption encBlossomRec))).comp hMB
  have hB := (fst encUnary encUnary).comp hHead
  have hW := (snd encUnary encUnary).comp hHead
  have hSlot := listGetDWithInput hBl (unary_sub.comp (hB.prod hN)) none
  -- Build the `some r` branch bottom-up (input `(p, r)`):
  let encQ := encPair encIn encBlossomRec
  have hP_n := hN.comp (fst encIn encBlossomRec)
  have hP_mate := hMate.comp (fst encIn encBlossomRec)
  have hP_bl := hBl.comp (fst encIn encBlossomRec)
  have hP_b := hB.comp (fst encIn encBlossomRec)
  have hP_w := hW.comp (fst encIn encBlossomRec)
  have hP_rest := hRest.comp (fst encIn encBlossomRec)
  have hR_z := cpt_blossomRec_z.comp (snd encIn encBlossomRec)
  have hR_sub := cpt_blossomRec_sub.comp (snd encIn encBlossomRec)
  have hR_br := cpt_blossomRec_bridge.comp (snd encIn encBlossomRec)
  have hR_verts := cpt_blossomRec_verts.comp (snd encIn encBlossomRec)
  have hL := (length_list encUnary).comp hR_sub
  have hJ := cpt_findIdxDefault' hR_sub
    (cpt_blossomVerts.comp
      ((((hP_n.comp (fst encQ encUnary)).prod (hP_bl.comp (fst encQ encUnary))).prod
        (snd encQ encUnary)).prod (hP_w.comp (fst encQ encUnary))))
  have hChildJ := listGetDWithInput hR_sub hJ 0
  have h2N := unary_mul.comp ((const 2).prod hP_n)
  have hJ0 :=
    let hR' := cpt_blossomRec_mk hR_z hR_sub hR_br hR_verts hP_w
    let hBl' := cpt_listSet hP_bl (unary_sub.comp (hP_b.prod hP_n))
      ((optionSome encBlossomRec).comp hR')
    let hTasks := listTakeWithInput
      (cpt_iteP (unary_lt.comp (hChildJ.prod hP_n)) hP_rest
        ((cons encT).comp ((hChildJ.prod hP_w).prod hP_rest))) h2N
    (hP_mate.prod hBl').prod hTasks
  have hIdxsEven :=
    cpt_filterWithInput' (range.comp hJ)
      ((unary_mod.comp ((snd encQ encUnary).prod (const 2))).decide_eq' (const 0))
  have hIdxsOddRaw :=
    cpt_filterWithInput' (range.comp hL)
      (bool_and.comp
        ((unary_lt.comp ((hJ.comp (fst encQ encUnary)).prod (snd encQ encUnary))).prod
          ((unary_mod.comp ((snd encQ encUnary).prod (const 2))).decide_eq' (const 0))))
  have hIdxs := cpt_iteP ((unary_mod.comp (hJ.prod (const 2))).decide_eq' (const 0))
    hIdxsEven hIdxsOddRaw
  have hNewEdges := cpt_mapWithInput' hIdxs
    (listGetDWithInput (hR_br.comp (fst encQ encUnary)) (snd encQ encUnary) (0, 0))
  have hMate' := cpt_applyMatchPairs.comp (hP_mate.prod hNewEdges)
  have hChildTasks :=
    let hE := listGetDWithInput (hR_br.comp (fst encQ encUnary)) (snd encQ encUnary) (0, 0)
    let hC1 := listGetDWithInput (hR_sub.comp (fst encQ encUnary)) (snd encQ encUnary) 0
    let hC2 := listGetDWithInput (hR_sub.comp (fst encQ encUnary))
      (unary_mod.comp
        ((unary_add.comp ((snd encQ encUnary).prod (const 1))).prod
          (hL.comp (fst encQ encUnary)))) 0
    let hPart1 := cpt_iteP (unary_lt.comp (hC1.prod (hP_n.comp (fst encQ encUnary)))) (const [])
      ((cons encT).comp ((hC1.prod ((fst encUnary encUnary).comp hE)).prod (const [])))
    let hPart2 := cpt_iteP (unary_lt.comp (hC2.prod (hP_n.comp (fst encQ encUnary)))) (const [])
      ((cons encT).comp ((hC2.prod ((snd encUnary encUnary).comp hE)).prod (const [])))
    cpt_flatMapWithInput' hIdxs ((listAppend encT).comp (hPart1.prod hPart2))
  have hR' := cpt_blossomRec_mk hR_z (cpt_rotateList hR_sub hJ) (cpt_rotateList hR_br hJ)
    hR_verts hP_w
  have hBl' := cpt_listSet hP_bl (unary_sub.comp (hP_b.prod hP_n))
    ((optionSome encBlossomRec).comp hR')
  have hHeadTask := cpt_iteP (unary_lt.comp (hChildJ.prod hP_n)) (const [])
    ((cons encT).comp ((hChildJ.prod hP_w).prod (const [])))
  have hTasks := listTakeWithInput
    ((listAppend encT).comp (((listAppend encT).comp (hHeadTask.prod hChildTasks)).prod hP_rest))
    h2N
  have hJne := (hMate'.prod hBl').prod hTasks
  have hSome := cpt_iteP (hJ.decide_eq' (const 0)) hJ0 hJne
  have hOpt := cpt_optionMatch' hSlot (hMB.prod hRest) hSome
  have hNonEmpty := cpt_iteP (unary_lt.comp (hB.prod hN)) (hMB.prod hRest) hOpt
  have hAll := ComputableInPolyTime.ite hEmpty hS hNonEmpty
  refine cpt_congr hAll fun ⟨n, ⟨⟨mate, bl⟩, tasks⟩⟩ ↦ ?_
  cases tasks with
  | nil => rfl
  | cons q rest =>
    rcases q with ⟨b, w⟩
    simp only [rerootStep_eq]
    simp only [Function.comp_apply, List.headD_cons, List.tail_cons, List.isEmpty_cons,
      Bool.false_eq_true, ↓reduceIte]
    by_cases hbn : b < n
    · simp only [hbn, ↓reduceIte]
    · simp only [hbn, ↓reduceIte]
      cases bl.getD (b - n) none with
      | none => rfl
      | some r =>
        dsimp only
        by_cases hj0 : findIdxDefault r.sub (fun c ↦ blossomVerts n bl c w) = 0
        · simp only [hj0, ↓reduceIte]
        · simp only [hj0, ↓reduceIte]
          by_cases hje : findIdxDefault r.sub (fun c ↦ blossomVerts n bl c w) % 2 = 0
          · simp only [hje, ↓reduceIte]; congr 1
          · simp only [hje, ↓reduceIte]; congr 1

/-- Boundedness invariant for arbitrary runs of `rerootStep`: no new large integers or long lists
are ever created. -/
private def RerootBound (n B : ℕ)
    (st : (List (Option ℕ) × List (Option BlossomRec)) × List (ℕ × ℕ)) : Prop :=
  st.1.1.length ≤ B ∧
  (∀ x ∈ st.1.1, ∀ v, x = some v → v ≤ B) ∧
  st.1.2.length ≤ B ∧
  (∀ o ∈ st.1.2, ∀ r : BlossomRec, o = some r →
    r.z.natAbs.size ≤ B ∧ r.sub.length ≤ B ∧ (∀ c ∈ r.sub, c ≤ B) ∧
    r.bridge.length ≤ B ∧ (∀ e ∈ r.bridge, e.1 ≤ B ∧ e.2 ≤ B) ∧
    r.verts.length ≤ B ∧ r.base ≤ B) ∧
  st.2.length ≤ max (2 * n) B ∧
  (∀ q ∈ st.2, q.1 ≤ B ∧ q.2 ≤ B)

private theorem rerootBound_step {n B : ℕ} {st} (h : RerootBound n B st) :
    RerootBound n B (rerootStep n st) := by
  rcases st with ⟨⟨mate, bl⟩, tasks⟩
  cases tasks with
  | nil => exact h
  | cons q rest =>
    rcases q with ⟨b, w⟩
    obtain ⟨hmLen, hmV, hblLen, hblV, htLen, htV⟩ := h
    have hwB : w ≤ B := (htV (b, w) (List.mem_cons_self ..)).2
    have hrestV : ∀ q' ∈ rest, q'.1 ≤ B ∧ q'.2 ≤ B := fun q' hq' ↦
      htV q' (List.mem_cons_of_mem _ hq')
    simp only [rerootStep_eq]
    split_ifs with hbn
    · exact ⟨hmLen, hmV, hblLen, hblV, by simp at htLen ⊢; omega, hrestV⟩
    · cases hget : bl.getD (b - n) none with
      | none => exact ⟨hmLen, hmV, hblLen, hblV, by simp at htLen ⊢; omega, hrestV⟩
      | some r =>
        have hrMem : some r ∈ bl := by
          by_cases hlt : b - n < bl.length
          · rw [List.getD_eq_getElem _ _ hlt] at hget; exact hget ▸ List.getElem_mem hlt
          · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hlt)] at hget; cases hget
        obtain ⟨hrz, hrsubL, hrsubV, hrbrL, hrbrV, hrvL, _⟩ := hblV (some r) hrMem r rfl
        have hsubGet : ∀ i, r.sub.getD i 0 ≤ B := fun i ↦ by
          by_cases hlt : i < r.sub.length
          · rw [List.getD_eq_getElem _ _ hlt]; exact hrsubV _ (List.getElem_mem hlt)
          · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hlt)]; exact Nat.zero_le _
        have hbrGet : ∀ i, (r.bridge.getD i (0, 0)).1 ≤ B ∧ (r.bridge.getD i (0, 0)).2 ≤ B :=
          fun i ↦ by
            by_cases hlt : i < r.bridge.length
            · rw [List.getD_eq_getElem _ _ hlt]; exact hrbrV _ (List.getElem_mem hlt)
            · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hlt)]
              exact ⟨Nat.zero_le _, Nat.zero_le _⟩
        dsimp only
        have hblMem : ∀ p : Option BlossomRec × ℕ, p ∈ bl.zipIdx → p.1 ∈ bl := by
          intro p hp
          have hget' : bl[p.2]? = some p.1 := by simpa using List.mem_zipIdx_iff_getElem?.mp hp
          by_cases hlt : p.2 < bl.length
          · rw [List.getElem?_eq_getElem hlt] at hget'
            exact (Option.some.inj hget') ▸ List.getElem_mem hlt
          · rw [List.getElem?_eq_none (Nat.le_of_not_lt hlt)] at hget'; cases hget'
        by_cases hj0 : findIdxDefault r.sub (fun c ↦ blossomVerts n bl c w) = 0
        · simp only [hj0, ↓reduceIte]
          refine ⟨hmLen, hmV, by rw [listSet_length]; exact hblLen, ?_,
            (List.length_take_le _ _).trans (le_max_left _ _), ?_⟩
          · intro o ho r' hr'
            subst hr'
            simp only [listSet_eq] at ho
            obtain ⟨p, hp, hpeq⟩ := List.mem_map.mp ho
            split_ifs at hpeq
            · injection hpeq with hrEq; subst hrEq
              exact ⟨hrz, hrsubL, hrsubV, hrbrL, hrbrV, hrvL, hwB⟩
            · exact hblV p.1 (hblMem p hp) r' hpeq
          · intro q' hq'
            have hq'' := List.mem_of_mem_take hq'
            split_ifs at hq''
            · exact hrestV q' hq''
            · rcases List.mem_cons.mp hq'' with rfl | hmem
              · exact ⟨hsubGet _, hwB⟩
              · exact hrestV q' hmem
        · simp only [hj0, ↓reduceIte]
          refine ⟨by simp [applyMatchPairs_eq, hmLen], ?_, by rw [listSet_length]; exact hblLen, ?_,
            (List.length_take_le _ _).trans (le_max_left _ _), ?_⟩
          · intro o ho v hv
            subst hv
            simp only [applyMatchPairs_eq] at ho
            obtain ⟨x, hx, hxeq⟩ := List.mem_map.mp ho
            cases hfind : List.find? _ _ with
            | none =>
              rw [hfind] at hxeq
              by_cases hlt : x < mate.length
              · rw [List.getD_eq_getElem _ _ hlt] at hxeq
                exact hmV _ (List.getElem_mem hlt) v hxeq
              · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hlt)] at hxeq; cases hxeq
            | some e =>
              rw [hfind] at hxeq
              injection hxeq with hveq
              have heMem := List.mem_of_find?_eq_some hfind
              obtain ⟨t, _, rfl⟩ := List.mem_map.mp heMem
              have ⟨h1, h2⟩ := hbrGet t
              subst hveq; split_ifs <;> assumption
          · intro o ho r' hr'
            subst hr'
            simp only [listSet_eq] at ho
            obtain ⟨p, hp, hpeq⟩ := List.mem_map.mp ho
            split_ifs at hpeq
            · injection hpeq with hrEq; subst hrEq
              have hrotLen : ∀ {α} (l : List α) k, (rotateList l k).length = l.length := by
                intro α l k; simp only [rotateList_eq]; simp; omega
              have hrotMem : ∀ {α} (l : List α) k a, a ∈ rotateList l k → a ∈ l := by
                intro α l k a ha
                simp only [rotateList_eq] at ha
                rcases List.mem_append.mp ha with h1 | h2
                · exact List.mem_of_mem_drop h1
                · exact List.mem_of_mem_take h2
              exact ⟨hrz, by rw [hrotLen]; exact hrsubL, fun c hc ↦ hrsubV c (hrotMem _ _ c hc),
                by rw [hrotLen]; exact hrbrL, fun e he ↦ hrbrV e (hrotMem _ _ e he), hrvL, hwB⟩
            · exact hblV p.1 (hblMem p hp) r' hpeq
          · intro q' hq'
            have hq'' := List.mem_of_mem_take hq'
            rcases List.mem_append.mp hq'' with h1 | hrest
            · rcases List.mem_append.mp h1 with hhead | hch
              · split_ifs at hhead
                · cases hhead
                · simp only [List.mem_singleton] at hhead; subst hhead
                  exact ⟨hsubGet _, hwB⟩
              · obtain ⟨t, _, htmem⟩ := List.mem_flatMap.mp hch
                rcases List.mem_append.mp htmem with h1' | h2'
                · split_ifs at h1'
                  · cases h1'
                  · simp only [List.mem_singleton] at h1'; subst h1'
                    exact ⟨hsubGet t, (hbrGet t).1⟩
                · split_ifs at h2'
                  · cases h2'
                  · simp only [List.mem_singleton] at h2'; subst h2'
                    exact ⟨hsubGet _, (hbrGet t).2⟩
            · exact hrestV q' hrest

/-- Encoding length bound for `BlossomRec` under component bound `B`. -/
theorem length_encBlossomRec_le {r : BlossomRec} {B : ℕ}
    (hz : r.z.natAbs.size ≤ B) (hsubL : r.sub.length ≤ B) (hsubV : ∀ c ∈ r.sub, c ≤ B)
    (hbrL : r.bridge.length ≤ B) (hbrV : ∀ e ∈ r.bridge, e.1 ≤ B ∧ e.2 ≤ B)
    (hvL : r.verts.length ≤ B) (hbase : r.base ≤ B) :
    (encBlossomRec r).length ≤ 64 * (B + 1) ^ 2 := by
  have h1 : (encIntBin r.z).length ≤ B + 1 := by rw [length_encIntBin]; omega
  have h2 : (encList encUnary r.sub).length ≤ B * (2 * B + 1) :=
    (length_encList_unary_le r.sub hsubV).trans (Nat.mul_le_mul_right _ hsubL)
  have h3 : (encList (encPair encUnary encUnary) r.bridge).length ≤ B * (2 * (3 * B + 1) + 1) := by
    refine (length_encList_le _ r.bridge fun e he ↦ ?_).trans (Nat.mul_le_mul_right _ hbrL)
    have ⟨h1', h2'⟩ := hbrV e he
    simp only [length_encPair, length_encUnary_eq]; omega
  have h4 : (encList encBool r.verts).length ≤ 3 * B := by
    have h4' := length_encList_le encBool r.verts (b := 1) fun b _ ↦ by rw [length_encBool_eq]
    omega
  rw [length_encBlossomRec_eq]
  nlinarith

/-- `runReroot` is poly-time. -/
theorem cpt_runReroot :
    ComputableInPolyTime
      (fun p : (ℕ × List (Option ℕ)) × (List (Option BlossomRec) × List (ℕ × ℕ)) ↦
        runReroot p.1.1 p.1.2 p.2.1 p.2.2)
      (encPair (encPair encUnary (encList (encOption encUnary)))
        (encPair (encList (encOption encBlossomRec)) (encList (encPair encUnary encUnary))))
      (encPair (encList (encOption encUnary)) (encList (encOption encBlossomRec))) := by
  simp only [runReroot_eq]
  let encT := encPair encUnary encUnary
  let encSt := encPair (encPair (encList (encOption encUnary))
    (encList (encOption encBlossomRec))) (encList encT)
  let encIn := encPair (encPair encUnary (encList (encOption encUnary)))
    (encPair (encList (encOption encBlossomRec)) (encList encT))
  have hinit : ComputableInPolyTime
      (fun p : (ℕ × List (Option ℕ)) × (List (Option BlossomRec) × List (ℕ × ℕ)) ↦
        ((p.1.2, p.2.1), p.2.2)) encIn encSt :=
    (((snd _ _).comp (fst _ _)).prod ((fst _ _).comp (snd _ _))).prod ((snd _ _).comp (snd _ _))
  have hiter : ComputableInPolyTime
      (fun p : (ℕ × List (Option ℕ)) × (List (Option BlossomRec) × List (ℕ × ℕ)) ↦
        (rerootStep p.1.1)^[p.1.1] ((p.1.2, p.2.1), p.2.2)) encIn encSt := by
    refine iterateWith ((fst _ _).comp (fst _ _)) ((fst _ _).comp (fst _ _)) hinit cpt_rerootStep
      (bound := fun p ↦ 2000 * ((encIn p).length + 1) ^ 3)
      (PolyBounded.of_forall_le 2000 3 fun _ ↦ le_rfl) fun p i _ ↦ ?_
    set L := (encIn p).length
    have hLdef : L = 2 * (2 * p.1.1 + 1 + (encList (encOption encUnary) p.1.2).length) + 1 +
        (2 * (encList (encOption encBlossomRec) p.2.1).length + 1 +
          (encList (encPair encUnary encUnary) p.2.2).length) := by
      simp [L, encIn, encT, length_encPair]
    have hL_n : p.1.1 ≤ L := by omega
    have hL_m : (encList (encOption encUnary) p.1.2).length ≤ L := by omega
    have hL_bl : (encList (encOption encBlossomRec) p.2.1).length ≤ L := by omega
    have hL_t : (encList (encPair encUnary encUnary) p.2.2).length ≤ L := by omega
    have hListLen : ∀ {α} (e : α ↪ List Bool) (l : List α), l.length ≤ (encList e l).length := by
      intro α e l
      induction l with
      | nil => simp [encList_nil]
      | cons a t ih =>
        rw [encList_cons, List.length_append, length_frame]; simp; omega
    have hinitB : RerootBound p.1.1 L ((p.1.2, p.2.1), p.2.2) := by
      refine ⟨(hListLen _ _).trans hL_m, ?_, (hListLen _ _).trans hL_bl, ?_,
        ((hListLen _ _).trans hL_t).trans (le_max_right _ _), ?_⟩
      · intro x hx v hv; subst hv
        have h1 := (List.le_sum_of_mem (List.mem_map_of_mem
          (f := fun a ↦ (encOption encUnary a).length) hx)).trans
          (sum_length_le_length_encList (enc := encOption encUnary) p.1.2)
        simp only [encOption_some, List.length_cons, length_encUnary_eq] at h1; omega
      · intro o ho r hr; subst hr
        have h1 := (List.le_sum_of_mem (List.mem_map_of_mem
          (f := fun a ↦ (encOption encBlossomRec a).length) ho)).trans
          (sum_length_le_length_encList (enc := encOption encBlossomRec) p.2.1)
        have hrL : (encBlossomRec r).length ≤ L := by
          simp only [encOption_some, List.length_cons] at h1; omega
        have hrEq := length_encBlossomRec_eq r
        have hrz : r.z.natAbs.size ≤ L := by
          have := length_encIntBin r.z; omega
        have hsubE : (encList encUnary r.sub).length ≤ L := by omega
        have hbrE : (encList (encPair encUnary encUnary) r.bridge).length ≤ L := by omega
        have hvE : (encList encBool r.verts).length ≤ L := by omega
        have hbase : r.base ≤ L := by omega
        refine ⟨hrz, (hListLen _ _).trans hsubE,
          fun c hc ↦ (mem_le_length_encList_unary hc).trans hsubE,
          (hListLen _ _).trans hbrE, fun e he ↦ ?_, (hListLen _ _).trans hvE, hbase⟩
        have h2 := (List.le_sum_of_mem (List.mem_map_of_mem
          (f := fun a ↦ (encPair encUnary encUnary a).length) he)).trans
          (sum_length_le_length_encList (enc := encPair encUnary encUnary) r.bridge)
        simp only [length_encPair, length_encUnary_eq] at h2; omega
      · intro q hq
        have h2 := (List.le_sum_of_mem (List.mem_map_of_mem
          (f := fun a ↦ (encPair encUnary encUnary a).length) hq)).trans
          (sum_length_le_length_encList (enc := encPair encUnary encUnary) p.2.2)
        simp only [length_encPair, length_encUnary_eq] at h2; omega
    have hstBAll : ∀ t, RerootBound p.1.1 L ((rerootStep p.1.1)^[t] ((p.1.2, p.2.1), p.2.2)) := by
      intro t
      induction t with
      | zero => exact hinitB
      | succ k ih => rw [Function.iterate_succ_apply']; exact rerootBound_step ih
    set st := (rerootStep p.1.1)^[i] ((p.1.2, p.2.1), p.2.2)
    obtain ⟨hmLen, hmV, hblLen, hblV, htLen, htV⟩ := hstBAll i
    have hEncM : (encList (encOption encUnary) st.1.1).length ≤ L * (2 * (L + 1) + 1) := by
      refine (length_encList_le _ _ fun o ho ↦ ?_).trans (Nat.mul_le_mul_right _ hmLen)
      cases o with
      | none => simp [encOption_none]
      | some v =>
        simp only [encOption_some, List.length_cons, length_encUnary_eq]
        have := hmV _ ho v rfl; omega
    have hEncBl : (encList (encOption encBlossomRec) st.1.2).length ≤
        L * (2 * (64 * (L + 1) ^ 2 + 1) + 1) := by
      refine (length_encList_le _ _ fun o ho ↦ ?_).trans (Nat.mul_le_mul_right _ hblLen)
      cases o with
      | none => simp [encOption_none]
      | some r =>
        obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := hblV _ ho r rfl
        have hrl := length_encBlossomRec_le a1 a2 a3 a4 a5 a6 a7
        simp only [encOption_some, List.length_cons]; omega
    have hEncT : (encList encT st.2).length ≤ (2 * L) * (2 * (3 * L + 1) + 1) := by
      have htLen' : st.2.length ≤ 2 * L :=
        htLen.trans (max_le (by omega) (by omega))
      refine (length_encList_le _ _ fun q hq ↦ ?_).trans (Nat.mul_le_mul_right _ htLen')
      have ⟨h1, h2⟩ := htV q hq
      simp only [encT, length_encPair, length_encUnary_eq]; omega
    change (encSt st).length ≤ _
    simp only [encSt, length_encPair]
    nlinarith
  exact (fst _ _).comp hiter

/-- `initState` is poly-time. -/
theorem cpt_initState :
    ComputableInPolyTime initState encMinWeightPMInst encBlossomState := by
  have hn : ComputableInPolyTime (fun x : MinWeightPMInst ↦ x.cost.length)
      encMinWeightPMInst encUnary :=
    (length_list (encList (encOption encNat))).comp cpt_pmInst_cost
  have h2n : ComputableInPolyTime (fun x : MinWeightPMInst ↦ 2 * x.cost.length)
      encMinWeightPMInst encUnary := unary_mul.comp ((const 2).prod hn)
  have hmate := replicate hn
    (const (encIn := encMinWeightPMInst) (encOut := encOption encUnary) (none : Option ℕ))
  have hy := replicate hn
    (const (encIn := encMinWeightPMInst) (encOut := encIntBin) (0 : ℤ))
  have hbl := replicate hn
    (const (encIn := encMinWeightPMInst) (encOut := encOption encBlossomRec)
      (none : Option BlossomRec))
  have hsurf := range.comp hn
  have hlbl := cpt_mapWithInput' (range.comp h2n)
    (cpt_iteP (unary_lt.comp ((snd encMinWeightPMInst encUnary).prod
      (hn.comp (fst encMinWeightPMInst encUnary))))
      (const (encOut := encUnary) 1) (const (encOut := encUnary) 0))
  have hpe := replicate h2n
    (const (encIn := encMinWeightPMInst) (encOut := encOption (encPair encUnary encUnary))
      (none : Option (ℕ × ℕ)))
  have hrt := range.comp h2n
  have hdone := cpt_iteP (hn.decide_eq' (const 0))
    (const (encIn := encMinWeightPMInst) (encOut := encOption encBool) (some true))
    (cpt_iteP ((unary_mod.comp (hn.prod (const 2))).decide_eq' (const 1))
      (const (encIn := encMinWeightPMInst) (encOut := encOption encBool) (some false))
      (const (encIn := encMinWeightPMInst) (encOut := encOption encBool) none))
  have hAll := cpt_blossomState_mk hmate hy hbl hsurf hlbl hpe hrt hdone
  refine cpt_congr hAll fun x ↦ ?_
  rfl

/-- `resetForest` is poly-time. -/
theorem cpt_resetForest :
    ComputableInPolyTime
      (fun p : ℕ × ((List (Option ℕ) × List ℤ) × (List (Option BlossomRec) × List ℕ)) ↦
        resetForest p.1 p.2.1.1 p.2.1.2 p.2.2.1 p.2.2.2)
      (encPair encUnary (encPair (encPair (encList (encOption encUnary)) (encList encIntBin))
        (encPair (encList (encOption encBlossomRec)) (encList encUnary))))
      encBlossomState := by
  let encA := encPair (encList (encOption encUnary)) (encList encIntBin)
  let encB := encPair (encList (encOption encBlossomRec)) (encList encUnary)
  let encAB := encPair encA encB
  let encP := encPair encUnary encAB
  have hN := fst encUnary encAB
  have h2N := unary_mul.comp ((const 2).prod hN)
  have hAB := snd encUnary encAB
  have hA := (fst encA encB).comp hAB
  have hB := (snd encA encB).comp hAB
  have hMate := (fst (encList (encOption encUnary)) (encList encIntBin)).comp hA
  have hY := (snd (encList (encOption encUnary)) (encList encIntBin)).comp hA
  have hBl := (fst (encList (encOption encBlossomRec)) (encList encUnary)).comp hB
  have hSurf := (snd (encList (encOption encBlossomRec)) (encList encUnary)).comp hB
  have hHasExp := cpt_anyWithInput' (range.comp hN)
    (bool_not.comp (optionIsSome
      (listGetDWithInput (hMate.comp (fst encP encUnary)) (snd encP encUnary) none)))
  have hLbl :=
    let hmem := cpt_natMem (hSurf.comp (fst encP encUnary)) (snd encP encUnary)
    let hbase := cpt_blossomBase.comp
      (((hN.comp (fst encP encUnary)).prod (hBl.comp (fst encP encUnary))).prod (snd encP encUnary))
    let hnone := bool_not.comp (optionIsSome
      (listGetDWithInput (hMate.comp (fst encP encUnary)) hbase none))
    cpt_mapWithInput' (range.comp h2N)
      (ComputableInPolyTime.ite (bool_and.comp (hmem.prod hnone))
        (const (encOut := encUnary) 1) (const (encOut := encUnary) 0))
  have hPe := replicate h2N
    (const (encIn := encP) (encOut := encOption (encPair encUnary encUnary))
      (none : Option (ℕ × ℕ)))
  have hRt := range.comp h2N
  have hDone := ComputableInPolyTime.ite hHasExp
    (const (encIn := encP) (encOut := encOption encBool) (none : Option Bool))
    (const (encIn := encP) (encOut := encOption encBool) (some true))
  have hAll := cpt_blossomState_mk hMate hY hBl hSurf hLbl hPe hRt hDone
  refine cpt_congr hAll fun ⟨n, ⟨⟨mate, y⟩, ⟨bl, surf⟩⟩⟩ ↦ ?_
  simp only [resetForest_eq]
  dsimp only [Function.comp_apply]
  have h1 : (List.range n).any (fun a ↦ !(mate.getD a none).isSome) =
      (List.range n).any (fun v ↦ (mate.getD v none).isNone) := by
    congr 1; funext v; cases mate.getD v none <;> rfl
  have h2 : (List.range (2 * n)).map (fun a ↦
        if (natMem surf a && !(mate.getD (blossomBase n bl a) none).isSome) = true
        then 1 else 0) =
      (List.range (2 * n)).map (fun b ↦
        if (natMem surf b && (mate.getD (blossomBase n bl b) none).isNone) = true
        then 1 else 0) := by
    congr 1; funext b; cases mate.getD (blossomBase n bl b) none <;> rfl
  simp only [h1, h2]

/-- `doAugment` is poly-time. -/
theorem cpt_doAugment :
    ComputableInPolyTime
      (fun p : (ℕ × BlossomState) × (ℕ × ℕ) ↦ doAugment p.1.1 p.1.2 p.2.1 p.2.2)
      (encPair (encPair encUnary encBlossomState) (encPair encUnary encUnary))
      encBlossomState := by
  simp only [doAugment_eq]
  let encNS := encPair encUnary encBlossomState
  let encE := encPair encUnary encUnary
  let encP := encPair encNS encE
  have hNS := fst encNS encE
  have hUV := snd encNS encE
  have hN := (fst encUnary encBlossomState).comp hNS
  have hS := (snd encUnary encBlossomState).comp hNS
  have hU := (fst encUnary encUnary).comp hUV
  have hV := (snd encUnary encUnary).comp hUV
  have hSurf := cpt_state_surface.comp hS
  have hBu := cpt_listGetD_self hSurf hU
  have hBv := cpt_listGetD_self hSurf hV
  have hPathU := cpt_pathFromRoot.comp (hNS.prod hBu)
  have hPathV := cpt_pathFromRoot.comp (hNS.prod hBv)
  have hEdgesOf : ∀ (f : (ℕ × BlossomState) × (ℕ × ℕ) → List ℕ),
      ComputableInPolyTime f encP (encList encUnary) →
      ComputableInPolyTime (fun p ↦
        ((List.range (f p).length).filter fun idx ↦ decide (idx % 2 = 1)).map fun idx ↦
          (p.1.2.parentEdge.getD ((f p).getD idx 0) none).getD (0, 0)) encP (encList encE) := by
    intro f hf
    have hfilt : ComputableInPolyTime
        (fun p ↦ (List.range (f p).length).filter fun idx ↦ decide (idx % 2 = 1))
        encP (encList encUnary) :=
      filterWithInput (range.comp ((length_list encUnary).comp hf))
        ((unary_mod.comp ((snd encP encUnary).prod (const 2))).decide_eq' (const 1))
    apply mapWithInput hfilt
    have hidx := listGetDWithInput (hf.comp (fst encP encUnary)) (snd encP encUnary) 0
    have hpe := listGetDWithInput (cpt_state_parentEdge.comp (hS.comp (fst encP encUnary)))
      hidx none
    exact optionGetDWithInput hpe (const (0, 0))
  have hNewEdges :=
    (listAppend encE).comp
      (((listAppend encE).comp
        ((hEdgesOf _ hPathU).prod ((cons encE).comp (hUV.prod
          (const (encIn := encP) (encOut := encList encE) []))))).prod
        (hEdgesOf _ hPathV))
  have hTasks :=
    let hN' := hN.comp (fst encP encE)
    let hS' := hSurf.comp (fst encP encE)
    let hE1 := (fst encUnary encUnary).comp (snd encP encE)
    let hE2 := (snd encUnary encUnary).comp (snd encP encE)
    let hB1 := cpt_listGetD_self hS' hE1
    let hB2 := cpt_listGetD_self hS' hE2
    let hP1 := cpt_iteP (unary_lt.comp (hB1.prod hN'))
      (const (encIn := encPair encP encE) (encOut := encList encE) [])
      ((cons encE).comp ((hB1.prod hE1).prod
        (const (encIn := encPair encP encE) (encOut := encList encE) [])))
    let hP2 := cpt_iteP (unary_lt.comp (hB2.prod hN'))
      (const (encIn := encPair encP encE) (encOut := encList encE) [])
      ((cons encE).comp ((hB2.prod hE2).prod
        (const (encIn := encPair encP encE) (encOut := encList encE) [])))
    cpt_flatMapWithInput' hNewEdges ((listAppend encE).comp (hP1.prod hP2))
  have hRR := cpt_runReroot.comp
    ((hN.prod (cpt_state_mate.comp hS)).prod ((cpt_state_blossoms.comp hS).prod hTasks))
  have hMate1 := (fst (encList (encOption encUnary)) (encList (encOption encBlossomRec))).comp hRR
  have hBl1 := (snd (encList (encOption encUnary)) (encList (encOption encBlossomRec))).comp hRR
  have hMate2 := cpt_applyMatchPairs.comp (hMate1.prod hNewEdges)
  have hAll := cpt_resetForest.comp
    (hN.prod ((hMate2.prod (cpt_state_y.comp hS)).prod (hBl1.prod hSurf)))
  refine cpt_congr hAll fun ⟨⟨n, s⟩, ⟨u, v⟩⟩ ↦ rfl

/-- `doGrow` is poly-time. -/
theorem cpt_doGrow :
    ComputableInPolyTime
      (fun p : (ℕ × BlossomState) × (ℕ × ℕ) ↦ doGrow p.1.1 p.1.2 p.2.1 p.2.2)
      (encPair (encPair encUnary encBlossomState) (encPair encUnary encUnary))
      encBlossomState := by
  simp only [doGrow_eq]
  let encNS := encPair encUnary encBlossomState
  let encE := encPair encUnary encUnary
  have hNS := fst encNS encE
  have hUV := snd encNS encE
  have hN := (fst encUnary encBlossomState).comp hNS
  have hS := (snd encUnary encBlossomState).comp hNS
  have hU := (fst encUnary encUnary).comp hUV
  have hV := (snd encUnary encUnary).comp hUV
  have hSurf := cpt_state_surface.comp hS
  have hBu := cpt_listGetD_self hSurf hU
  have hBv := cpt_listGetD_self hSurf hV
  have hR := cpt_blossomBase.comp ((hN.prod (cpt_state_blossoms.comp hS)).prod hBv)
  have hM := optionGetDWithInput (listGetDWithInput (cpt_state_mate.comp hS) hR none) hR
  have hBm := cpt_listGetD_self hSurf hM
  have hRt := cpt_listGetD_self (cpt_state_root.comp hS) hBu
  have hLbl := cpt_listSet (cpt_listSet (cpt_state_label.comp hS) hBv (const 2)) hBm (const 1)
  have hPe := cpt_listSet
    (cpt_listSet (cpt_state_parentEdge.comp hS) hBv ((optionSome encE).comp hUV))
    hBm ((optionSome encE).comp (hR.prod hM))
  have hRoot := cpt_listSet (cpt_listSet (cpt_state_root.comp hS) hBv hRt) hBm hRt
  exact cpt_blossomState_mk (cpt_state_mate.comp hS) (cpt_state_y.comp hS)
    (cpt_state_blossoms.comp hS) hSurf hLbl hPe hRoot (cpt_state_done.comp hS)

end Papers.arxiv_2002_10627
