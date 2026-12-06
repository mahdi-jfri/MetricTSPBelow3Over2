module

public import Mathlib.Computability.TuringMachine.Computable

/-!
# Output-length bound for Mathlib's `FinTM2`

In Mathlib's `TM2` model (`Turing.FinTM2`), each transition executes one statement from a finite
program, so it can push at most a fixed constant number of symbols (`maxPush tm`) onto any stack.
Consequently, a halted run of at most `t` steps from an input of length `n` leaves an output of
length at most `n + t * maxPush tm`.

## Main definitions and results

* `MetricTSP.tm2MaxPush`: the maximum number of `push` instructions along any control path in a
  `FinTM2` program.
* `MetricTSP.output_length_le_of_tm2OutputsInTime`: a `TM2OutputsInTime` run of at most `t` steps
  from input `inp` produces an output of length at most `inp.length + t * tm2MaxPush tm`.
-/

namespace MetricTSP

open Turing StateTransition

attribute [local instance] FinTM2.kDecidableEq FinTM2.ΛFin

private def pushBound {K : Type*} {Γ : K → Type*} {Λ σ : Type*} :
    TM2.Stmt Γ Λ σ → ℕ
  | .push _ _ q => pushBound q + 1
  | .peek _ _ q | .pop _ _ q | .load _ q => pushBound q
  | .branch _ q₁ q₂ => max (pushBound q₁) (pushBound q₂)
  | .goto _ | .halt => 0

private lemma stepAux_stack_bound {K : Type*} [DecidableEq K] {Γ : K → Type*} {Λ σ : Type*}
    (q : TM2.Stmt Γ Λ σ) (v : σ) (S : ∀ k, List (Γ k)) (B : ℕ)
    (hS : ∀ k, (S k).length ≤ B) :
    ∀ k, ((TM2.stepAux q v S).stk k).length ≤ B + pushBound q := by
  induction q generalizing v S B with
  | push j f q ih =>
    have hupd : ∀ k, (Function.update S j (f v :: S j) k).length ≤ B + 1 := by
      intro k
      by_cases hk : k = j
      · subst hk; simp only [Function.update_self, List.length_cons]; have := hS k; omega
      · simp only [Function.update_of_ne hk]; have := hS k; omega
    intro k
    simpa only [TM2.stepAux, pushBound, Nat.add_assoc, Nat.add_comm 1] using ih v _ (B + 1) hupd k
  | peek j f q ih => exact ih _ _ B hS
  | pop j f q ih =>
    apply ih _ _ B
    intro k
    by_cases hk : k = j
    · subst hk; simp only [Function.update_self, List.length_tail]; have := hS k; omega
    · simp only [Function.update_of_ne hk]; exact hS k
  | load f q ih => exact ih _ _ B hS
  | branch f q₁ q₂ ih₁ ih₂ =>
    intro k
    cases hf : f v
    · simpa only [TM2.stepAux, hf, Bool.cond_false, pushBound] using
        (ih₂ v S B hS k).trans (Nat.add_le_add_left (Nat.le_max_right _ _) B)
    · simpa only [TM2.stepAux, hf, Bool.cond_true, pushBound] using
        (ih₁ v S B hS k).trans (Nat.add_le_add_left (Nat.le_max_left _ _) B)
  | goto f => exact hS
  | halt => exact hS

public section

/-- An upper bound on the number of symbols that a single step of `tm` can push onto any stack. -/
def tm2MaxPush (tm : FinTM2) : ℕ :=
  Finset.univ.sup fun l : tm.Λ => pushBound (tm.m l)

/-- Iterating `flip bind f` from `none` stays at `none`. -/
lemma iterate_bind_none {σ : Type*} (f : σ → Option σ) (n : ℕ) :
    (flip bind f)^[n] none = none := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    simpa [flip, bind] using ih

private lemma step_stack_bound (tm : FinTM2) {c c' : tm.Cfg} (hstep : tm.step c = some c')
    {B : ℕ} (hB : ∀ k, (c.stk k).length ≤ B) :
    ∀ k, (c'.stk k).length ≤ B + tm2MaxPush tm := by
  cases c with
  | mk l v S =>
    cases l with
    | none => simp [FinTM2.step, TM2.step] at hstep
    | some l =>
      simp only [FinTM2.step, TM2.step] at hstep
      rcases Option.some.inj hstep with rfl
      intro k
      have hle : pushBound (tm.m l) ≤ tm2MaxPush tm :=
        Finset.le_sup (f := fun l : tm.Λ => pushBound (tm.m l)) (Finset.mem_univ l)
      exact (stepAux_stack_bound (tm.m l) v S B hB k).trans (Nat.add_le_add_left hle B)

private lemma iterate_step_stack_bound (tm : FinTM2) (n : ℕ) {c c' : tm.Cfg}
    (h : (flip bind tm.step)^[n] (some c) = some c') {B : ℕ} (hB : ∀ k, (c.stk k).length ≤ B) :
    ∀ k, (c'.stk k).length ≤ B + n * tm2MaxPush tm := by
  induction n generalizing c B with
  | zero =>
    simp only [Function.iterate_zero_apply, Option.some.injEq] at h
    subst h
    simpa using hB
  | succ n ih =>
    rw [Function.iterate_succ_apply] at h
    have h' : (flip bind tm.step)^[n] (tm.step c) = some c' := by
      simpa only [flip, bind, Option.bind_some] using h
    cases hs : tm.step c with
    | none =>
      rw [hs, iterate_bind_none] at h'
      cases h'
    | some c₁ =>
      rw [hs] at h'
      have h1 := step_stack_bound tm hs hB
      intro k
      have h2 := ih h' h1 k
      rw [Nat.succ_mul]
      omega

/-- A `FinTM2` run that halts in at most `t` steps from `inp` outputs a list of length at most
`inp.length + t * tm2MaxPush tm`. -/
theorem output_length_le_of_tm2OutputsInTime (tm : FinTM2)
    (inp : List (tm.Γ tm.k₀)) (out : List (tm.Γ tm.k₁)) (t : ℕ)
    (h : TM2OutputsInTime tm inp (some out) t) :
    out.length ≤ inp.length + t * tm2MaxPush tm := by
  have hinit : ∀ k, ((initList tm inp).stk k).length ≤ inp.length := by
    intro k
    simp only [initList]
    split
    · next hk => subst hk; exact le_rfl
    · simp
  have hres := iterate_step_stack_bound tm h.steps h.evals_in_steps hinit tm.k₁
  have hout : ((haltList tm out).stk tm.k₁).length = out.length := by
    simp [haltList]
  rw [hout] at hres
  exact hres.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ h.steps_le_m) _)

end

end MetricTSP
