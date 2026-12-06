module

public import Mathlib.Computability.TuringMachine.Computable
import MetricTSP.Machine.TM2StackBound
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith

/-!
# Alphabet recoding for Mathlib's `TM2ComputableInPolyTime`

This file proves a general alphabet-recoding theorem for Mathlib's polynomial-time stack Turing
machines (`Turing.TM2ComputableInPolyTime`): given finite alphabets `αΓ` and `βΓ`, an encoding
`codeA : αΓ → List Bool` of input symbols as bit strings, and a fixed-length encoding
`codeB : βΓ → List Bool` of positive length `kB` with left inverse `decodeB : List Bool → βΓ`,
any polynomial-time TM2 machine computing `f` on the bit-encoded words `(ea a).flatMap codeA`
and `(eb (f a)).flatMap codeB` yields a polynomial-time TM2 machine computing `f` directly on the
alphabets `αΓ` and `βΓ`.

## Construction

The wrapper machine keeps all stacks of the inner machine `tm` together with four new stacks:
`inStk` (alphabet `αΓ`), `revIn` (alphabet `Bool`), `revOut` (alphabet `βΓ`), and `outStk`
(alphabet `βΓ`). Execution runs in six phases:
1. `encIn`: pop each symbol `x` from `inStk` and push `codeA x` onto `revIn`.
2. `revIn`: reverse `revIn` onto `tm.k₀` (mapped via `inputAlphabet.symm`).
3. `run`: execute `tm` step for step, replacing `TM2.Stmt.halt` with a jump to `decOut`.
4. `decOut`: while `tm.k₁` is nonempty, pop `kB` bits, apply `decodeB`, and push onto `revOut`.
5. `revOut`: reverse `revOut` onto `outStk`.
6. `finish`: reset the internal state to `initialState` and halt.

## Main result

* `MetricTSP.tm2ComputableInPolyTime_of_blockCode`: polynomial-time alphabet recoding for
  `Turing.TM2ComputableInPolyTime`.
-/

namespace MetricTSP

open Turing StateTransition

attribute [local instance] FinTM2.kDecidableEq FinTM2.kFin FinTM2.ΛFin FinTM2.σFin

section Helpers

private lemma polynomial_eval_mono (p : Polynomial ℕ) {a b : ℕ} (h : a ≤ b) :
    p.eval a ≤ p.eval b := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [Polynomial.eval_add]
    exact Nat.add_le_add hp hq
  | monomial n c =>
    simp only [Polynomial.eval_monomial]
    exact Nat.mul_le_mul_left c (Nat.pow_le_pow_left h n)

private lemma length_flatMap_le_mul {α β : Type*} (f : α → List β) (M : ℕ)
    (hM : ∀ x, (f x).length ≤ M) (l : List α) :
    (l.flatMap f).length ≤ M * l.length := by
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    have hx := hM x
    rw [Nat.mul_succ]
    omega

private lemma length_flatMap_const {α β : Type*} (f : α → List β) (k : ℕ)
    (hk : ∀ x, (f x).length = k) (l : List α) :
    (l.flatMap f).length = k * l.length := by
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons, hk, ih, Nat.mul_succ]
    omega

end Helpers

/-! ### Wrapper machine construction -/

section Wrapper

noncomputable section

private inductive WrapK (K : Type)
  | inner (k : K)
  | inStk
  | revIn
  | revOut
  | outStk
  deriving DecidableEq

private def wrapKEquiv (K : Type) : WrapK K ≃ K ⊕ Fin 4 where
  toFun
    | .inner k => .inl k
    | .inStk => .inr 0
    | .revIn => .inr 1
    | .revOut => .inr 2
    | .outStk => .inr 3
  invFun
    | .inl k => .inner k
    | .inr ⟨0, _⟩ => .inStk
    | .inr ⟨1, _⟩ => .revIn
    | .inr ⟨2, _⟩ => .revOut
    | .inr ⟨3, _⟩ => .outStk
  left_inv x := by cases x <;> rfl
  right_inv x := by
    rcases x with k | ⟨i, hi⟩
    · rfl
    · interval_cases i <;> rfl

private instance wrapKFintype (K : Type) [Fintype K] : Fintype (WrapK K) :=
  Fintype.ofEquiv _ (wrapKEquiv K).symm

private inductive WrapΛ (Λ : Type)
  | encIn
  | revIn
  | run (l : Λ)
  | decOut
  | revOut
  | finish
  deriving DecidableEq

private def wrapΛEquiv (Λ : Type) : WrapΛ Λ ≃ Λ ⊕ Fin 5 where
  toFun
    | .run l => .inl l
    | .encIn => .inr 0
    | .revIn => .inr 1
    | .decOut => .inr 2
    | .revOut => .inr 3
    | .finish => .inr 4
  invFun
    | .inl l => .run l
    | .inr ⟨0, _⟩ => .encIn
    | .inr ⟨1, _⟩ => .revIn
    | .inr ⟨2, _⟩ => .decOut
    | .inr ⟨3, _⟩ => .revOut
    | .inr ⟨4, _⟩ => .finish
  left_inv x := by cases x <;> rfl
  right_inv x := by
    rcases x with l | ⟨i, hi⟩
    · rfl
    · interval_cases i <;> rfl

private instance wrapΛFintype (Λ : Type) [Fintype Λ] : Fintype (WrapΛ Λ) :=
  Fintype.ofEquiv _ (wrapΛEquiv Λ).symm

private structure Wrapσ (αΓ βΓ σ : Type) where
  inner : σ
  curA : Option αΓ
  curBit : Option Bool
  curB : Option βΓ

private def wrapσEquiv (αΓ βΓ σ : Type) :
    Wrapσ αΓ βΓ σ ≃ σ × Option αΓ × Option Bool × Option βΓ where
  toFun v := (v.inner, v.curA, v.curBit, v.curB)
  invFun p := ⟨p.1, p.2.1, p.2.2.1, p.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private instance wrapσFintype (αΓ βΓ σ : Type) [Fintype αΓ] [Fintype βΓ] [Fintype σ] :
    Fintype (Wrapσ αΓ βΓ σ) :=
  Fintype.ofEquiv _ (wrapσEquiv αΓ βΓ σ).symm

private abbrev WrapΓ (tm : FinTM2) (αΓ βΓ : Type) : WrapK tm.K → Type
  | .inner k => tm.Γ k
  | .inStk => αΓ
  | .revIn => Bool
  | .revOut => βΓ
  | .outStk => βΓ

private def mkStk {tm : FinTM2} {αΓ βΓ : Type}
    (inS : List αΓ) (revInS : List Bool) (innerS : ∀ k, List (tm.Γ k))
    (revOutS outS : List βΓ) : ∀ k : WrapK tm.K, List (WrapΓ tm αΓ βΓ k)
  | .inner k => innerS k
  | .inStk => inS
  | .revIn => revInS
  | .revOut => revOutS
  | .outStk => outS

private lemma update_mkStk_inStk {tm : FinTM2} {αΓ βΓ : Type}
    (inS inS' : List αΓ) (revInS : List Bool) (innerS : ∀ k, List (tm.Γ k))
    (revOutS outS : List βΓ) :
    Function.update (mkStk inS revInS innerS revOutS outS) .inStk inS' =
      mkStk inS' revInS innerS revOutS outS := by
  funext k; cases k <;> rfl

private lemma update_mkStk_revIn {tm : FinTM2} {αΓ βΓ : Type}
    (inS : List αΓ) (revInS revInS' : List Bool) (innerS : ∀ k, List (tm.Γ k))
    (revOutS outS : List βΓ) :
    Function.update (mkStk inS revInS innerS revOutS outS) .revIn revInS' =
      mkStk inS revInS' innerS revOutS outS := by
  funext k; cases k <;> rfl

private lemma update_mkStk_inner {tm : FinTM2} {αΓ βΓ : Type}
    (inS : List αΓ) (revInS : List Bool) (innerS : ∀ k, List (tm.Γ k))
    (revOutS outS : List βΓ) (j : tm.K) (v : List (tm.Γ j)) :
    Function.update (mkStk inS revInS innerS revOutS outS) (.inner j) v =
      mkStk inS revInS (Function.update innerS j v) revOutS outS := by
  funext k
  cases k with
  | inner k =>
    by_cases h : k = j
    · subst h; simp [mkStk]
    · have h' : (WrapK.inner k) ≠ WrapK.inner j := fun heq => h (WrapK.inner.inj heq)
      simp [mkStk, h, h']
  | inStk | revIn | revOut | outStk => rfl

private lemma update_mkStk_revOut {tm : FinTM2} {αΓ βΓ : Type}
    (inS : List αΓ) (revInS : List Bool) (innerS : ∀ k, List (tm.Γ k))
    (revOutS revOutS' outS : List βΓ) :
    Function.update (mkStk inS revInS innerS revOutS outS) .revOut revOutS' =
      mkStk inS revInS innerS revOutS' outS := by
  funext k; cases k <;> rfl

private lemma update_mkStk_outStk {tm : FinTM2} {αΓ βΓ : Type}
    (inS : List αΓ) (revInS : List Bool) (innerS : ∀ k, List (tm.Γ k))
    (revOutS outS outS' : List βΓ) :
    Function.update (mkStk inS revInS innerS revOutS outS) .outStk outS' =
      mkStk inS revInS innerS revOutS outS' := by
  funext k; cases k <;> rfl

/-! ### Statement combinators -/

private def pushList {K : Type*} {Γ : K → Type*} {Λ σ : Type*}
    (k : K) : List (Γ k) → TM2.Stmt Γ Λ σ → TM2.Stmt Γ Λ σ
  | [], next => next
  | b :: bs, next => .push k (fun _ => b) (pushList k bs next)

private lemma stepAux_pushList {K : Type*} [DecidableEq K] {Γ : K → Type*} {Λ σ : Type*}
    (k : K) (bs : List (Γ k)) (next : TM2.Stmt Γ Λ σ) (v : σ) (S : ∀ j, List (Γ j)) :
    TM2.stepAux (pushList k bs next) v S =
      TM2.stepAux next v (Function.update S k (bs.reverse ++ S k)) := by
  induction bs generalizing S with
  | nil => simp [pushList]
  | cons b bs ih =>
    simp only [pushList, TM2.stepAux]
    rw [ih, Function.update_idem]
    simp [List.reverse_cons, List.append_assoc]

private def dispatchList {K : Type*} {Γ : K → Type*} {Λ σ ι : Type*} [DecidableEq ι]
    (get : σ → ι) (body : ι → TM2.Stmt Γ Λ σ) (fallback : TM2.Stmt Γ Λ σ) :
    List ι → TM2.Stmt Γ Λ σ
  | [] => fallback
  | x :: xs =>
    .branch (fun v => decide (get v = x)) (body x) (dispatchList get body fallback xs)

private lemma stepAux_dispatchList {K : Type*} [DecidableEq K] {Γ : K → Type*} {Λ σ ι : Type*}
    [DecidableEq ι] (get : σ → ι) (body : ι → TM2.Stmt Γ Λ σ) (fallback : TM2.Stmt Γ Λ σ)
    (xs : List ι) (v : σ) (S : ∀ j, List (Γ j)) (hmem : get v ∈ xs) :
    TM2.stepAux (dispatchList get body fallback xs) v S = TM2.stepAux (body (get v)) v S := by
  induction xs with
  | nil => simp at hmem
  | cons x xs ih =>
    simp only [dispatchList, TM2.stepAux]
    by_cases h : get v = x
    · simp [h]
    · simp only [h, decide_false, Bool.cond_false]
      exact ih ((List.mem_cons.mp hmem).resolve_left h)

private def popBits {tm : FinTM2} {αΓ βΓ : Type}
    (outEquiv : tm.Γ tm.k₁ ≃ Bool)
    (onDone : List Bool → TM2.Stmt (WrapΓ tm αΓ βΓ) (WrapΛ tm.Λ) (Wrapσ αΓ βΓ tm.σ)) :
    ℕ → List Bool → TM2.Stmt (WrapΓ tm αΓ βΓ) (WrapΛ tm.Λ) (Wrapσ αΓ βΓ tm.σ)
  | 0, acc => onDone acc.reverse
  | n + 1, acc =>
    .pop (.inner tm.k₁) (fun v o => { v with curBit := o.map outEquiv })
      (.branch (fun v => v.curBit.getD false)
        (popBits outEquiv onDone n (true :: acc))
        (popBits outEquiv onDone n (false :: acc)))

private lemma stepAux_popBits {tm : FinTM2} {αΓ βΓ : Type}
    (outEquiv : tm.Γ tm.k₁ ≃ Bool)
    (onDone : List Bool → TM2.Stmt (WrapΓ tm αΓ βΓ) (WrapΛ tm.Λ) (Wrapσ αΓ βΓ tm.σ))
    (n : ℕ) (acc bs : List Bool) (hbs : bs.length = n)
    (rest : List (tm.Γ tm.k₁)) (v : Wrapσ αΓ βΓ tm.σ)
    (S : ∀ k : WrapK tm.K, List (WrapΓ tm αΓ βΓ k))
    (hSk : S (.inner tm.k₁) = bs.map outEquiv.symm ++ rest) :
    ∃ v' : Wrapσ αΓ βΓ tm.σ,
      TM2.stepAux (popBits outEquiv onDone n acc) v S =
        TM2.stepAux (onDone (acc.reverse ++ bs)) v' (Function.update S (.inner tm.k₁) rest) := by
  induction n generalizing acc bs v S with
  | zero =>
    cases bs with
    | nil =>
      refine ⟨v, ?_⟩
      simp only [popBits, List.append_nil]
      have hupd : Function.update S (.inner tm.k₁) rest = S := by
        funext k
        by_cases hk : k = .inner tm.k₁
        · subst hk; simp [hSk]
        · simp [hk]
      rw [hupd]
    | cons _ _ => simp at hbs
  | succ n ih =>
    cases bs with
    | nil => simp at hbs
    | cons b bs =>
      have hbs' : bs.length = n := by simpa using hbs
      simp only [popBits, TM2.stepAux, hSk, List.map_cons, List.cons_append, List.head?_cons,
        List.tail_cons, Option.map_some, Equiv.apply_symm_apply, Option.getD_some]
      have hSk' : (Function.update S (.inner tm.k₁) (bs.map outEquiv.symm ++ rest)) (.inner tm.k₁) =
          bs.map outEquiv.symm ++ rest := by simp
      cases b
      · simp only [Bool.cond_false]
        obtain ⟨v', heq⟩ := ih (false :: acc) bs hbs' _ _ hSk'
        refine ⟨v', ?_⟩
        rw [heq, Function.update_idem]
        simp [List.reverse_cons, List.append_assoc]
      · simp only [Bool.cond_true]
        obtain ⟨v', heq⟩ := ih (true :: acc) bs hbs' _ _ hSk'
        refine ⟨v', ?_⟩
        rw [heq, Function.update_idem]
        simp [List.reverse_cons, List.append_assoc]

/-! ### Lifting `tm`'s statements -/

private def liftStmt {tm : FinTM2} {αΓ βΓ : Type} :
    TM2.Stmt tm.Γ tm.Λ tm.σ →
      TM2.Stmt (WrapΓ tm αΓ βΓ) (WrapΛ tm.Λ) (Wrapσ αΓ βΓ tm.σ)
  | .push k f q => .push (.inner k) (fun v => f v.inner) (liftStmt q)
  | .peek k f q => .peek (.inner k) (fun v o => { v with inner := f v.inner o }) (liftStmt q)
  | .pop k f q => .pop (.inner k) (fun v o => { v with inner := f v.inner o }) (liftStmt q)
  | .load f q => .load (fun v => { v with inner := f v.inner }) (liftStmt q)
  | .branch f q₁ q₂ => .branch (fun v => f v.inner) (liftStmt q₁) (liftStmt q₂)
  | .goto f => .goto (fun v => .run (f v.inner))
  | .halt => .goto (fun _ => .decOut)

private def liftCfg {tm : FinTM2} {αΓ βΓ : Type} (c : tm.Cfg) :
    TM2.Cfg (WrapΓ tm αΓ βΓ) (WrapΛ tm.Λ) (Wrapσ αΓ βΓ tm.σ) where
  l := some (c.l.elim .decOut .run)
  var := ⟨c.var, none, none, none⟩
  stk := mkStk [] [] c.stk [] []

private lemma stepAux_liftStmt {tm : FinTM2} {αΓ βΓ : Type}
    (q : TM2.Stmt tm.Γ tm.Λ tm.σ) (v : tm.σ) (S : ∀ k, List (tm.Γ k)) :
    TM2.stepAux (liftStmt (αΓ := αΓ) (βΓ := βΓ) q) ⟨v, none, none, none⟩ (mkStk [] [] S [] []) =
      liftCfg (TM2.stepAux q v S) := by
  induction q generalizing v S with
  | push k f q ih =>
    simp only [liftStmt, TM2.stepAux]
    rw [update_mkStk_inner]
    exact ih v (Function.update S k (f v :: S k))
  | peek k f q ih =>
    simp only [liftStmt, TM2.stepAux]
    exact ih (f v (S k).head?) S
  | pop k f q ih =>
    simp only [liftStmt, TM2.stepAux]
    rw [update_mkStk_inner]
    exact ih (f v (S k).head?) (Function.update S k (S k).tail)
  | load f q ih =>
    simp only [liftStmt, TM2.stepAux]
    exact ih (f v) S
  | branch f q₁ q₂ ih₁ ih₂ =>
    simp only [liftStmt, TM2.stepAux]
    cases f v
    · exact ih₂ v S
    · exact ih₁ v S
  | goto f => rfl
  | halt => rfl

/-! ### The wrapper `FinTM2` and its phases -/

variable (tm : FinTM2) (inEquiv : tm.Γ tm.k₀ ≃ Bool) (outEquiv : tm.Γ tm.k₁ ≃ Bool)
  {αΓ βΓ : Type} [Fintype αΓ] [DecidableEq αΓ] [Fintype βΓ]
  (codeA : αΓ → List Bool) (kB : ℕ) (decodeB : List Bool → βΓ)

private def wrapM :
    WrapΛ tm.Λ → TM2.Stmt (WrapΓ tm αΓ βΓ) (WrapΛ tm.Λ) (Wrapσ αΓ βΓ tm.σ)
  | .encIn =>
    .pop .inStk (fun v o => { v with curA := o })
      (.branch (fun v => v.curA.isSome)
        (dispatchList (fun v => v.curA)
          (fun o => match o with
            | some a => pushList .revIn (codeA a) (.goto (fun _ => .encIn))
            | none => .goto (fun _ => .revIn))
          (.goto (fun _ => .revIn))
          ((Finset.univ : Finset αΓ).toList.map some))
        (.goto (fun _ => .revIn)))
  | .revIn =>
    .pop .revIn (fun v o => { v with curBit := o })
      (.branch (fun v => v.curBit.isSome)
        (.push (.inner tm.k₀) (fun v => inEquiv.symm (v.curBit.getD false))
          (.goto (fun _ => .revIn)))
        (.load (fun _ => ⟨tm.initialState, none, none, none⟩)
          (.goto (fun _ => .run tm.main))))
  | .run l => liftStmt (tm.m l)
  | .decOut =>
    .peek (.inner tm.k₁) (fun v o => { v with curBit := o.map outEquiv })
      (.branch (fun v => v.curBit.isSome)
        (popBits outEquiv (fun bs => .push .revOut (fun _ => decodeB bs)
          (.goto (fun _ => .decOut))) kB [])
        (.goto (fun _ => .revOut)))
  | .revOut =>
    .pop .revOut (fun v o => { v with curB := o })
      (.branch (fun v => v.curB.isSome)
        (.push .outStk (fun v => v.curB.getD (decodeB [])) (.goto (fun _ => .revOut)))
        (.goto (fun _ => .finish)))
  | .finish =>
    .load (fun _ => ⟨tm.initialState, none, none, none⟩) .halt

private abbrev wrapTM : FinTM2 where
  K := WrapK tm.K
  k₀ := .inStk
  k₁ := .outStk
  Γ := WrapΓ tm αΓ βΓ
  Λ := WrapΛ tm.Λ
  main := .encIn
  σ := Wrapσ αΓ βΓ tm.σ
  initialState := ⟨tm.initialState, none, none, none⟩
  m := wrapM tm inEquiv outEquiv codeA kB decodeB

private lemma initList_wrapTM (xs : List αΓ) :
    initList (wrapTM tm inEquiv outEquiv codeA kB decodeB) xs =
      ⟨some .encIn, ⟨tm.initialState, none, none, none⟩,
        mkStk xs [] (fun _ => []) [] []⟩ := by
  dsimp only [initList, wrapTM]
  congr 1
  funext k
  cases k <;> rfl

private lemma haltList_wrapTM (ys : List βΓ) :
    haltList (wrapTM tm inEquiv outEquiv codeA kB decodeB) ys =
      ⟨none, ⟨tm.initialState, none, none, none⟩,
        mkStk [] [] (fun _ => []) [] ys⟩ := by
  dsimp only [haltList, wrapTM]
  congr 1
  funext k
  cases k <;> rfl

private def phase_encIn (xs : List αΓ) (acc : List Bool) (v : Wrapσ αΓ βΓ tm.σ) :
    Σ v' : Wrapσ αΓ βΓ tm.σ,
      EvalsToInTime (TM2.step (wrapM tm inEquiv outEquiv codeA kB decodeB))
        ⟨some .encIn, v, mkStk xs acc (fun _ => []) [] []⟩
        (some ⟨some .revIn, v', mkStk [] ((xs.flatMap codeA).reverse ++ acc)
          (fun _ => []) [] []⟩)
        (xs.length + 1) := by
  set M := wrapM tm inEquiv outEquiv codeA kB decodeB
  induction xs generalizing acc v with
  | nil =>
    refine ⟨{ v with curA := none }, ⟨⟨1, ?_⟩, le_rfl⟩⟩
    simp [flip, bind, TM2.step, M, wrapM, TM2.stepAux, mkStk, update_mkStk_inStk]
  | cons a xs ih =>
    have hmem : (some a : Option αΓ) ∈ (Finset.univ : Finset αΓ).toList.map some :=
      List.mem_map.mpr ⟨a, Finset.mem_toList.mpr (Finset.mem_univ a), rfl⟩
    have hstep : TM2.step M ⟨some .encIn, v, mkStk (a :: xs) acc (fun _ => []) [] []⟩ =
        some ⟨some .encIn, { v with curA := some a },
          mkStk xs ((codeA a).reverse ++ acc) (fun _ => []) [] []⟩ := by
      simp only [TM2.step, M, wrapM, TM2.stepAux, mkStk, List.head?_cons, List.tail_cons,
        Option.isSome_some, Bool.cond_true, update_mkStk_inStk]
      rw [stepAux_dispatchList (fun v : Wrapσ αΓ βΓ tm.σ => v.curA) _ _ _ _ _ hmem]
      simp only [stepAux_pushList, TM2.stepAux, mkStk, update_mkStk_revIn]
    obtain ⟨v', hrest⟩ := ih ((codeA a).reverse ++ acc) { v with curA := some a }
    have h1 : EvalsToInTime (TM2.step M)
        ⟨some .encIn, v, mkStk (a :: xs) acc (fun _ => []) [] []⟩
        (some ⟨some .encIn, { v with curA := some a },
          mkStk xs ((codeA a).reverse ++ acc) (fun _ => []) [] []⟩) 1 :=
      ⟨⟨1, by simpa [flip, bind] using hstep⟩, le_rfl⟩
    have htot := EvalsToInTime.trans (TM2.step M) 1 (xs.length + 1) _ _ _ h1 hrest
    refine ⟨v', ?_⟩
    simpa only [List.flatMap_cons, List.reverse_append, List.append_assoc, List.length_cons,
      Nat.add_comm 1, Nat.add_assoc] using htot

private def phase_revIn (bs : List Bool) (acc : List (tm.Γ tm.k₀)) (v : Wrapσ αΓ βΓ tm.σ) :
    EvalsToInTime (TM2.step (wrapM tm inEquiv outEquiv codeA kB decodeB))
      ⟨some .revIn, v, mkStk [] bs (Function.update (fun _ => []) tm.k₀ acc) [] []⟩
      (some (liftCfg (initList tm (bs.reverse.map inEquiv.symm ++ acc))))
      (bs.length + 1) := by
  set M := wrapM tm inEquiv outEquiv codeA kB decodeB
  induction bs generalizing acc v with
  | nil =>
    refine ⟨⟨1, ?_⟩, le_rfl⟩
    simp only [Function.iterate_one, flip, bind, Option.bind_some, List.reverse_nil, List.map_nil,
      List.nil_append, TM2.step, M, wrapM, TM2.stepAux, mkStk, List.head?_nil, List.tail_nil,
      Option.isSome_none, Bool.cond_false, update_mkStk_revIn, Option.some.injEq]
    dsimp only [liftCfg, initList]
    congr 1
    funext k
    cases k with
    | inner j =>
      dsimp only [mkStk]
      by_cases hj : j = tm.k₀
      · subst hj; simp
      · simp [hj]
    | inStk | revIn | revOut | outStk => rfl
  | cons b bs ih =>
    have hstep : TM2.step M
        ⟨some .revIn, v, mkStk [] (b :: bs) (Function.update (fun _ => []) tm.k₀ acc) [] []⟩ =
        some ⟨some .revIn, { v with curBit := some b },
          mkStk [] bs (Function.update (fun _ => []) tm.k₀ (inEquiv.symm b :: acc)) [] []⟩ := by
      simp only [TM2.step, M, wrapM, TM2.stepAux, mkStk, List.head?_cons, List.tail_cons,
        Option.isSome_some, Bool.cond_true, update_mkStk_revIn, Option.getD_some,
        update_mkStk_inner, Function.update_self, Function.update_idem]
    have h1 : EvalsToInTime (TM2.step M)
        ⟨some .revIn, v, mkStk [] (b :: bs) (Function.update (fun _ => []) tm.k₀ acc) [] []⟩
        (some ⟨some .revIn, { v with curBit := some b },
          mkStk [] bs (Function.update (fun _ => []) tm.k₀ (inEquiv.symm b :: acc)) [] []⟩) 1 :=
      ⟨⟨1, by simpa [flip, bind] using hstep⟩, le_rfl⟩
    have hrest := ih (inEquiv.symm b :: acc) { v with curBit := some b }
    have htot := EvalsToInTime.trans (TM2.step M) 1 (bs.length + 1) _ _ _ h1 hrest
    simpa only [List.reverse_cons, List.map_append, List.map_singleton, List.append_assoc,
      List.singleton_append, List.length_cons, Nat.add_comm 1, Nat.add_assoc] using htot

private def phase_run (n : ℕ) {c c' : tm.Cfg} (hcl : c.l.isSome) (hc'l : c'.l = none)
    (h : (flip bind tm.step)^[n] (some c) = some c') :
    EvalsToInTime (TM2.step (wrapM tm inEquiv outEquiv codeA kB decodeB))
      (liftCfg c)
      (some ⟨some .decOut, ⟨c'.var, none, none, none⟩, mkStk [] [] c'.stk [] []⟩) n := by
  set M := wrapM tm inEquiv outEquiv codeA kB decodeB
  induction n generalizing c with
  | zero =>
    simp only [Function.iterate_zero_apply, Option.some.injEq] at h
    subst h
    exact absurd (by simp [hc'l] : c.l.isSome = false) (by simp [hcl])
  | succ n ih =>
    rw [Function.iterate_succ_apply] at h
    have h' : (flip bind tm.step)^[n] (tm.step c) = some c' := by
      simpa only [flip, bind, Option.bind_some] using h
    cases c with
    | mk l v S =>
      cases l with
      | none => exact absurd hcl (by simp)
      | some l =>
        let c₁ : tm.Cfg := TM2.stepAux (tm.m l) v S
        have htm : tm.step ⟨some l, v, S⟩ = some c₁ := rfl
        rw [htm] at h'
        have hstepW : TM2.step M (liftCfg ⟨some l, v, S⟩) = some (liftCfg c₁) := by
          simp only [TM2.step, liftCfg, Option.elim_some, M, wrapM, stepAux_liftStmt, c₁]
        cases hl₁ : c₁.l with
        | none =>
          cases n with
          | zero =>
            simp only [Function.iterate_zero_apply, Option.some.injEq] at h'
            subst h'
            refine ⟨⟨1, ?_⟩, le_rfl⟩
            simp only [Function.iterate_one, flip, bind, Option.bind_some]
            rw [hstepW]
            simp [liftCfg, hl₁]
          | succ n =>
            rw [Function.iterate_succ_apply] at h'
            have hnone : tm.step c₁ = none := by
              rcases c₁ with ⟨l₁, v₁, S₁⟩
              change l₁ = none at hl₁
              subst hl₁
              rfl
            have hbot : (flip bind tm.step)^[n] (tm.step c₁) = some c' := by
              simpa only [flip, bind, Option.bind_some] using h'
            rw [hnone, iterate_bind_none] at hbot
            exact absurd hbot (by simp)
        | some l₁ =>
          have h1 : EvalsToInTime (TM2.step M) (liftCfg ⟨some l, v, S⟩) (some (liftCfg c₁)) 1 :=
            ⟨⟨1, by simpa [flip, bind] using hstepW⟩, le_rfl⟩
          have hrest := ih (by simp [hl₁]) h'
          have htot := EvalsToInTime.trans (TM2.step M) 1 n _ _ _ h1 hrest
          simpa [Nat.add_comm] using htot

private def phase_decOut (hkB : 1 ≤ kB)
    (codeB : βΓ → List Bool) (hcodeB_len : ∀ y, (codeB y).length = kB)
    (hdecodeB : ∀ y, decodeB (codeB y) = y)
    (ys acc : List βΓ) (v : Wrapσ αΓ βΓ tm.σ) :
    Σ v' : Wrapσ αΓ βΓ tm.σ,
      EvalsToInTime (TM2.step (wrapM tm inEquiv outEquiv codeA kB decodeB))
        ⟨some .decOut, v,
          mkStk [] [] (Function.update (fun _ => []) tm.k₁
            ((ys.flatMap codeB).map outEquiv.symm)) acc []⟩
        (some ⟨some .revOut, v', mkStk [] [] (fun _ => []) (ys.reverse ++ acc) []⟩)
        (ys.length + 1) := by
  set M := wrapM tm inEquiv outEquiv codeA kB decodeB
  induction ys generalizing acc v with
  | nil =>
    refine ⟨{ v with curBit := none }, ⟨⟨1, ?_⟩, le_rfl⟩⟩
    simp [flip, bind, TM2.step, M, wrapM, TM2.stepAux, mkStk]
  | cons y ys ih =>
    have hne : (codeB y).map outEquiv.symm ++ (ys.flatMap codeB).map outEquiv.symm ≠ [] := by
      intro hnil
      have h0 := congrArg List.length hnil
      simp only [List.length_append, List.length_map, hcodeB_len, List.length_nil] at h0
      omega
    have hhead : (((codeB y).map outEquiv.symm ++
        (ys.flatMap codeB).map outEquiv.symm).head?.map outEquiv).isSome = true := by
      cases hcons : (codeB y).map outEquiv.symm ++ (ys.flatMap codeB).map outEquiv.symm with
      | nil => exact absurd hcons hne
      | cons _ _ => rfl
    set S₀ := mkStk (tm := tm) (αΓ := αΓ) (βΓ := βΓ) [] []
      (Function.update (fun _ => []) tm.k₁ (((y :: ys).flatMap codeB).map outEquiv.symm)) acc []
    have hSk : S₀ (.inner tm.k₁) =
        (codeB y).map outEquiv.symm ++ (ys.flatMap codeB).map outEquiv.symm := by
      simp [S₀, mkStk]
    have hpopEx := stepAux_popBits (tm := tm) (αΓ := αΓ) (βΓ := βΓ) outEquiv
      (fun bs => .push .revOut (fun _ => decodeB bs) (.goto (fun _ => .decOut)))
      kB [] (codeB y) (hcodeB_len y) ((ys.flatMap codeB).map outEquiv.symm)
      { v with curBit := (S₀ (.inner tm.k₁)).head?.map outEquiv } S₀ hSk
    have hpop := hpopEx.choose_spec
    set v₁ := hpopEx.choose
    have hstep : TM2.step M ⟨some .decOut, v, S₀⟩ =
        some ⟨some .decOut, v₁,
          mkStk [] [] (Function.update (fun _ => []) tm.k₁
            ((ys.flatMap codeB).map outEquiv.symm)) (y :: acc) []⟩ := by
      simp only [TM2.step, M, wrapM, TM2.stepAux]
      have hisSome : ((S₀ (.inner tm.k₁)).head?.map outEquiv).isSome = true := by
        rw [hSk]; exact hhead
      rw [hisSome, Bool.cond_true, hpop]
      simp only [List.reverse_nil, List.nil_append, hdecodeB, TM2.stepAux]
      congr 2
      simp only [S₀, update_mkStk_inner, Function.update_idem, update_mkStk_revOut, mkStk]
    obtain ⟨v', hrest⟩ := ih (y :: acc) v₁
    have h1 : EvalsToInTime (TM2.step M) ⟨some .decOut, v, S₀⟩
        (some ⟨some .decOut, v₁,
          mkStk [] [] (Function.update (fun _ => []) tm.k₁
            ((ys.flatMap codeB).map outEquiv.symm)) (y :: acc) []⟩) 1 :=
      ⟨⟨1, by simpa [flip, bind] using hstep⟩, le_rfl⟩
    have htot := EvalsToInTime.trans (TM2.step M) 1 (ys.length + 1) _ _ _ h1 hrest
    refine ⟨v', ?_⟩
    simpa only [List.reverse_cons, List.append_assoc, List.singleton_append, List.length_cons,
      Nat.add_comm 1, Nat.add_assoc] using htot

private def phase_revOut (ys acc : List βΓ) (v : Wrapσ αΓ βΓ tm.σ) :
    Σ v' : Wrapσ αΓ βΓ tm.σ,
      EvalsToInTime (TM2.step (wrapM tm inEquiv outEquiv codeA kB decodeB))
        ⟨some .revOut, v, mkStk [] [] (fun _ => []) ys acc⟩
        (some ⟨some .finish, v', mkStk [] [] (fun _ => []) [] (ys.reverse ++ acc)⟩)
        (ys.length + 1) := by
  set M := wrapM tm inEquiv outEquiv codeA kB decodeB
  induction ys generalizing acc v with
  | nil =>
    refine ⟨{ v with curB := none }, ⟨⟨1, ?_⟩, le_rfl⟩⟩
    simp [flip, bind, TM2.step, M, wrapM, TM2.stepAux, mkStk, update_mkStk_revOut]
  | cons y ys ih =>
    have hstep : TM2.step M ⟨some .revOut, v, mkStk [] [] (fun _ => []) (y :: ys) acc⟩ =
        some ⟨some .revOut, { v with curB := some y },
          mkStk [] [] (fun _ => []) ys (y :: acc)⟩ := by
      simp only [TM2.step, M, wrapM, TM2.stepAux, mkStk, List.head?_cons, List.tail_cons,
        Option.isSome_some, Bool.cond_true, Option.getD_some, update_mkStk_revOut,
        update_mkStk_outStk]
    obtain ⟨v', hrest⟩ := ih (y :: acc) { v with curB := some y }
    have h1 : EvalsToInTime (TM2.step M)
        ⟨some .revOut, v, mkStk [] [] (fun _ => []) (y :: ys) acc⟩
        (some ⟨some .revOut, { v with curB := some y },
          mkStk [] [] (fun _ => []) ys (y :: acc)⟩) 1 :=
      ⟨⟨1, by simpa [flip, bind] using hstep⟩, le_rfl⟩
    have htot := EvalsToInTime.trans (TM2.step M) 1 (ys.length + 1) _ _ _ h1 hrest
    refine ⟨v', ?_⟩
    simpa only [List.reverse_cons, List.append_assoc, List.singleton_append, List.length_cons,
      Nat.add_comm 1, Nat.add_assoc] using htot

private def phase_finish (ys : List βΓ) (v : Wrapσ αΓ βΓ tm.σ) :
    EvalsToInTime (TM2.step (wrapM tm inEquiv outEquiv codeA kB decodeB))
      ⟨some .finish, v, mkStk [] [] (fun _ => []) [] ys⟩
      (some ⟨none, ⟨tm.initialState, none, none, none⟩, mkStk [] [] (fun _ => []) [] ys⟩) 1 :=
  ⟨⟨1, by simp [flip, bind, TM2.step, wrapM, TM2.stepAux]⟩, le_rfl⟩

end

end Wrapper

/-! ### Main theorem -/

public section

/-- **Polynomial-time alphabet recoding for Mathlib's `TM2ComputableInPolyTime`.**
Given finite alphabets `αΓ` and `βΓ`, a binary code `codeA : αΓ → List Bool`, and a fixed-length
binary code `codeB : βΓ → List Bool` of positive length `kB` with left inverse `decodeB`, any
polynomial-time TM2 machine computing `f` on the bit-encoded words `(ea a).flatMap codeA` and
`(eb (f a)).flatMap codeB` yields a polynomial-time TM2 machine computing `f` directly on the
alphabets `αΓ` and `βΓ`. -/
theorem tm2ComputableInPolyTime_of_blockCode {α β αΓ βΓ : Type}
    [Fintype αΓ] [DecidableEq αΓ] [Fintype βΓ]
    {ea : α → List αΓ} {eb : β → List βΓ} {f : α → β}
    (codeA : αΓ → List Bool) {kB : ℕ} (hkB : 1 ≤ kB)
    (codeB : βΓ → List Bool) (hcodeB_len : ∀ y, (codeB y).length = kB)
    (decodeB : List Bool → βΓ) (hdecodeB : ∀ y, decodeB (codeB y) = y)
    (h : TM2ComputableInPolyTime (fun a => (ea a).flatMap codeA)
      (fun b => (eb b).flatMap codeB) f) :
    Nonempty (TM2ComputableInPolyTime ea eb f) := by
  set maxA : ℕ := Finset.univ.sup fun x : αΓ => (codeA x).length
  have hmaxA : ∀ x : αΓ, (codeA x).length ≤ maxA :=
    fun x => Finset.le_sup (f := fun x : αΓ => (codeA x).length) (Finset.mem_univ x)
  set C : ℕ := tm2MaxPush h.tm
  let pTime : Polynomial ℕ :=
    Polynomial.C (1 + 3 * maxA) * Polynomial.X +
      Polynomial.C (1 + 2 * C) * h.time.comp (Polynomial.C maxA * Polynomial.X) +
      Polynomial.C 5
  refine ⟨{
    tm := wrapTM h.tm h.inputAlphabet h.outputAlphabet codeA kB decodeB
    inputAlphabet := Equiv.refl αΓ
    outputAlphabet := Equiv.refl βΓ
    time := pTime
    outputsFun := fun a => ?_ }⟩
  simp only [Equiv.refl, Equiv.invFun_as_coe, Equiv.coe_fn_symm_mk, List.map_id]
  have hInner := h.outputsFun a
  set inpBits : List Bool := (ea a).flatMap codeA
  set outBits : List Bool := (eb (f a)).flatMap codeB
  have hInpLen : inpBits.length ≤ maxA * (ea a).length :=
    length_flatMap_le_mul codeA maxA hmaxA (ea a)
  have hOutBitsLen : outBits.length ≤ inpBits.length + h.time.eval inpBits.length * C := by
    have hbound := output_length_le_of_tm2OutputsInTime h.tm
      (inpBits.map h.inputAlphabet.invFun) (outBits.map h.outputAlphabet.invFun)
      (h.time.eval inpBits.length) hInner
    simpa [List.length_map] using hbound
  have hOutLen : (eb (f a)).length ≤ inpBits.length + h.time.eval inpBits.length * C := by
    have hmul : kB * (eb (f a)).length = outBits.length :=
      (length_flatMap_const codeB kB hcodeB_len (eb (f a))).symm
    have hle : (eb (f a)).length ≤ kB * (eb (f a)).length :=
      Nat.le_mul_of_pos_left _ (by omega)
    exact (hle.trans_eq hmul).trans hOutBitsLen
  have hTimeMono : h.time.eval inpBits.length ≤ h.time.eval (maxA * (ea a).length) :=
    polynomial_eval_mono h.time hInpLen
  set M := wrapM h.tm h.inputAlphabet h.outputAlphabet codeA kB decodeB
  obtain ⟨v₁, hP1⟩ := phase_encIn h.tm h.inputAlphabet h.outputAlphabet codeA kB decodeB
    (ea a) [] ⟨h.tm.initialState, none, none, none⟩
  have hP1' : EvalsToInTime (TM2.step M)
      (initList (wrapTM h.tm h.inputAlphabet h.outputAlphabet codeA kB decodeB) (ea a))
      (some ⟨some .revIn, v₁, mkStk [] inpBits.reverse (fun _ => []) [] []⟩)
      ((ea a).length + 1) := by
    rw [initList_wrapTM]
    simpa [inpBits] using hP1
  have hP2 := phase_revIn h.tm h.inputAlphabet h.outputAlphabet codeA kB decodeB
    inpBits.reverse [] v₁
  have hupd0 : Function.update (fun k : h.tm.K => ([] : List (h.tm.Γ k))) h.tm.k₀ [] =
      fun _ => [] := by
    funext k; by_cases hk : k = h.tm.k₀ <;> simp [hk]
  have hP2' : EvalsToInTime (TM2.step M)
      ⟨some .revIn, v₁, mkStk [] inpBits.reverse (fun _ => []) [] []⟩
      (some (liftCfg (initList h.tm (inpBits.map h.inputAlphabet.invFun))))
      (inpBits.length + 1) := by
    simpa [hupd0, Equiv.invFun_as_coe] using hP2
  have hP3 := phase_run h.tm h.inputAlphabet h.outputAlphabet codeA kB decodeB
    hInner.steps (by simp [initList]) rfl hInner.evals_in_steps
  have hP3' : EvalsToInTime (TM2.step M)
      (liftCfg (initList h.tm (inpBits.map h.inputAlphabet.invFun)))
      (some ⟨some .decOut, ⟨h.tm.initialState, none, none, none⟩,
        mkStk [] [] (Function.update (fun _ => []) h.tm.k₁
          (outBits.map h.outputAlphabet.symm)) [] []⟩)
      (h.time.eval inpBits.length) := by
    have hstk : (haltList h.tm (outBits.map h.outputAlphabet.invFun)).stk =
        Function.update (fun _ => []) h.tm.k₁ (outBits.map h.outputAlphabet.symm) := by
      funext k
      simp only [haltList, Equiv.invFun_as_coe]
      by_cases hk : k = h.tm.k₁
      · subst hk; simp
      · simp [hk]
    have hP3b : EvalsToInTime (TM2.step M)
        (liftCfg (initList h.tm (inpBits.map h.inputAlphabet.invFun)))
        (some ⟨some .decOut, ⟨h.tm.initialState, none, none, none⟩,
          mkStk [] [] (Function.update (fun _ => []) h.tm.k₁
            (outBits.map h.outputAlphabet.symm)) [] []⟩)
        hInner.steps := by
      rw [hstk] at hP3
      simpa [haltList] using hP3
    exact ⟨hP3b.toEvalsTo, hP3b.steps_le_m.trans hInner.steps_le_m⟩
  obtain ⟨v₄, hP4⟩ := phase_decOut h.tm h.inputAlphabet h.outputAlphabet codeA kB decodeB hkB codeB
    hcodeB_len hdecodeB (eb (f a)) [] ⟨h.tm.initialState, none, none, none⟩
  have hP4' : EvalsToInTime (TM2.step M)
      ⟨some .decOut, ⟨h.tm.initialState, none, none, none⟩,
        mkStk [] [] (Function.update (fun _ => []) h.tm.k₁
          (outBits.map h.outputAlphabet.symm)) [] []⟩
      (some ⟨some .revOut, v₄, mkStk [] [] (fun _ => []) (eb (f a)).reverse []⟩)
      ((eb (f a)).length + 1) := by
    simpa [outBits] using hP4
  obtain ⟨v₅, hP5⟩ := phase_revOut h.tm h.inputAlphabet h.outputAlphabet codeA kB decodeB
    (eb (f a)).reverse [] v₄
  have hP5' : EvalsToInTime (TM2.step M)
      ⟨some .revOut, v₄, mkStk [] [] (fun _ => []) (eb (f a)).reverse []⟩
      (some ⟨some .finish, v₅, mkStk [] [] (fun _ => []) [] (eb (f a))⟩)
      ((eb (f a)).length + 1) := by
    simpa using hP5
  have hP6 := phase_finish h.tm h.inputAlphabet h.outputAlphabet codeA kB decodeB (eb (f a)) v₅
  have hP6' : EvalsToInTime (TM2.step M)
      ⟨some .finish, v₅, mkStk [] [] (fun _ => []) [] (eb (f a))⟩
      (some (haltList (wrapTM h.tm h.inputAlphabet h.outputAlphabet codeA kB decodeB) (eb (f a))))
      1 := by
    rw [haltList_wrapTM]
    exact hP6
  have h12 := EvalsToInTime.trans (TM2.step M) _ _ _ _ _ hP1' hP2'
  have h123 := EvalsToInTime.trans (TM2.step M) _ _ _ _ _ h12 hP3'
  have h1234 := EvalsToInTime.trans (TM2.step M) _ _ _ _ _ h123 hP4'
  have h12345 := EvalsToInTime.trans (TM2.step M) _ _ _ _ _ h1234 hP5'
  have hAll := EvalsToInTime.trans (TM2.step M) _ _ _ _ _ h12345 hP6'
  refine ⟨hAll.toEvalsTo, hAll.steps_le_m.trans ?_⟩
  simp only [pTime, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
    Polynomial.eval_comp]
  have hCmul : h.time.eval inpBits.length * C ≤ h.time.eval (maxA * (ea a).length) * C :=
    Nat.mul_le_mul_right C hTimeMono
  nlinarith

end

end MetricTSP
