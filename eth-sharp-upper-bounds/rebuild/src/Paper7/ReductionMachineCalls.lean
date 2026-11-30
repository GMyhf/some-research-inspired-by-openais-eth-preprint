import Paper7.ReductionAdaptiveCalls
import Paper7.WordMultiTapeMachine

/-! The generic transition accounting instantiated on the actual
finite-control, two-sided, multitape bit machine used by NF1. -/

namespace Paper7.ReductionCalls
open WordSimulation.MultiTape
variable {q k B : ℕ} {Q A R : Type}

theorem run_front (M : Machine q k B) (s : Config q k B) (n : ℕ) :
    run M s (n+1)=run M (step M s) n := by
  induction n with
  | zero=>rfl
  | succ n ih=>simpa only [run] using congrArg (step M) ih

theorem steps_run (M : Machine q k B) {s t : Config q k B} {n : ℕ}
    (h : Steps (fun s t=>step M s=t) s t n) : run M s n=t := by
  induction h with
  | refl=>rfl
  | next edge tail ih=>rw [run_front,edge,ih]

theorem run_steps (M : Machine q k B) (s : Config q k B) (n : ℕ) :
    Steps (fun s t=>step M s=t) s (run M s n) n := by
  induction n generalizing s with
  | zero=>exact Steps.refl _
  | succ n ih=>rw [run_front];exact Steps.next rfl (ih _)

theorem steps_iff (M : Machine q k B) (s t : Config q k B) (n : ℕ) :
    Steps (fun s t=>step M s=t) s t n↔run M s n=t := by
  constructor
  · exact steps_run M
  · intro h;rw [←h];exact run_steps M s n

theorem machine_sequence (M : Machine q k B) (answer : Q→A) (price : Q→ℕ)
    (p : Plan (Config q k B) Q A R)
    (implementation : Implemented (fun s t=>step M s=t) answer price p) :
    ∃t,run M (start p) t=finish answer p ∧
      t≤localWork answer p+((queries answer p).map price).sum := by
  obtain ⟨t,exec,bound⟩:=actual_sequence _ answer price p implementation
  exact ⟨t,steps_run M exec,bound⟩

theorem machine_answer (M : Machine q k B) (answer : Q→A) (price : Q→ℕ)
    (p : Plan (Config q k B) Q A R) (readout : Config q k B→R)
    (implementation : Implemented (fun s t=>step M s=t) answer price p)
    (source_result : readout (finish answer p)=result answer p) :
    ∃t,readout (run M (start p) t)=result answer p ∧
      t≤localWork answer p+((queries answer p).map price).sum := by
  obtain ⟨t,exec,bound⟩:=machine_sequence M answer price p implementation
  exact ⟨t,by rw [exec,source_result],bound⟩

#print axioms machine_sequence
#print axioms machine_answer
end Paper7.ReductionCalls
