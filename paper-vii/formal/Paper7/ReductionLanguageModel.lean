import Paper7.ReductionMachineCalls
import Paper7.ReductionPolynomialOverhead
import Paper7.ReductionPublishedBudgets
import Paper7.WordMultiTapeExecution

/-! Language-time quantifiers on one concrete machine model. The
second input-symbol bit marks presence, so a trailing zero input bit
is not confused with the blank tape. Algorithms may depend on a fixed
positive exponent; no effective chooser for these algorithms is assumed. -/

namespace Paper7.ReductionLanguages
open WordSimulation.MultiTape Filter

abbrev Input := (n : ℕ) × (Fin n→Bool)
abbrev Language := Input→Prop

structure Decider where
  q : ℕ
  k : ℕ
  machine : Machine q k 2
  control : Fin q→Bool
  accept : Fin q

def Decider.inputStart (D : Decider) (n : ℕ) : Start n n D.q D.k 2 :=
  ⟨D.control,fun _=>false,fun j i b=>
    if j.val=0 then if b.val=0 then .inl i else .inr true else .inr false⟩

def Decider.initial (D : Decider) (x : Input) : Config D.q D.k 2 :=
  WordSimulation.MultiTape.initial (D.inputStart x.1) x.2

def Decider.stopped (D : Decider) (s : Config D.q D.k 2) : Prop :=
  D.machine.table[code (read s)]=none

def DecidesWithin (D : Decider) (L : Language) (T : ℕ→ℕ) : Prop :=
  ∀x : Input,∃t,t≤T x.1 ∧ D.stopped (run D.machine (D.initial x) t) ∧
    ((run D.machine (D.initial x) t).register D.accept=true↔L x)

def Weak (L : Language) : Prop :=
  ∃D : Decider,∃T : ℕ→ℕ,DecidesWithin D L T ∧ ReductionCalls.Subexponential T

def Strong (L : Language) : Prop :=
  ∀ε : ℝ,0<ε→∃D : Decider,∃T : ℕ→ℕ,∃C : ℝ,
    DecidesWithin D L T ∧ 1≤C ∧
      ∀ᶠN in atTop,(T N:ℝ)≤C*(2:ℝ)^((N:ℝ)^ε)

theorem strong_weak (L : Language) (strong : Strong L) : Weak L := by
  obtain ⟨D,T,C,correct,Cpos,bound⟩:=strong (1/2) (by norm_num)
  have small:(fun N : ℕ=>(N:ℝ)^(1/2:ℝ)) =o[atTop] (fun N=>(N:ℝ)):=by
    simpa only [Real.sqrt_eq_rpow] using ReductionSavings.sqrt_small
  have time:=ReductionCalls.polynomial_exponential small C 0 Cpos
    (Eventually.of_forall (fun _=>Real.rpow_nonneg (Nat.cast_nonneg _) _))
    (bound.mono (fun N h=>by simpa only [pow_zero,mul_one] using h))
  exact ⟨D,T,correct,time⟩

theorem class_implication (C : Language→Prop) (strong : ∀L,C L→Strong L) :
    ∀L,C L→Weak L := fun L h=>strong_weak L (strong L h)

theorem run_add (M : Machine q k B) (s : Config q k B) (t u : ℕ) :
    run M s (t+u)=run M (run M s t) u := by
  induction u with
  | zero=>rfl
  | succ u ih=>simpa only [Nat.add_succ,run] using congrArg (step M) ih

theorem stopped_padding (D : Decider) (s : Config D.q D.k 2) (stopped : D.stopped s)
    (u : ℕ) : run D.machine s u=s := by
  induction u with
  | zero=>rfl
  | succ u ih=>rw [run,ih];exact halted D.machine s stopped

theorem clocked_answer (D : Decider) (L : Language) (T : ℕ→ℕ)
    (correct : DecidesWithin D L T) (x : Input) :
    D.stopped (run D.machine (D.initial x) (T x.1)) ∧
      ((run D.machine (D.initial x) (T x.1)).register D.accept=true↔L x) := by
  obtain ⟨t,small,stop,value⟩:=correct x
  have identity:run D.machine (D.initial x) (T x.1)=run D.machine (D.initial x) t:=by
    rw [←Nat.add_sub_of_le small,run_add,stopped_padding D _ stop]
  rw [identity]
  exact ⟨stop,value⟩

#print axioms strong_weak
#print axioms class_implication
#print axioms clocked_answer
end Paper7.ReductionLanguages
