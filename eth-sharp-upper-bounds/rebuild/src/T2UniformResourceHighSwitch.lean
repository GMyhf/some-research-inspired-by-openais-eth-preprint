import HighParityEntry
import T2PhysicalGate

set_option autoImplicit false
set_option warningAsError true

namespace SharpETH.HighLaunch
open Paper7 NativeDfsControl NativeDfsControl.Files NativeDfsControl.Routines
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open WordSimulation.MultiTape CounterCode.Stmt.Emitter

/-- The physical raw count width comparison, read from the original
tally, neither supplied by the caller nor guessed from the row payload. -/
theorem raw_parity_print_small :
    Prints BareParityInput.file (fun x => decide (x.q.n<20)::x.file) := by
  let src := BareParityInput.file
  let n := fun x : BareParityInput => x.q.n
  let low := fun x : BareParityInput => [decide (x.q.n<20)]
  have read : Prints src (fun x=>tally (n x)) := (copy src).first
  have cmp : Prints src low := by
    apply ((read.both (constant src (tally 20))).then_ (lessThan (fun i=>tally (n i)) (fun _=>tally 20))).congr
    intro i
    simp [low,tally,n]
  exact cmp.append (copy src)

/-- The same raw-parity program dispatches before either count call, then
returns the physically selected branch's answer, with additive time and
a peak (rather than elapsed-time-controlled) visited-tape space bound. -/
theorem raw_parity_small_large_dispatch (small large : Routine) :
    ∃ Z : Routine, ∃ A a B b : Nat, ∀ (x : BareParityInput) (y : Word) (t W : Nat),
      (if x.q.n < 20 then small else large).takes x.file y t W →
      let P := A*(x.file.length+1)^a
      let Q := B*(x.file.length+1)^b
      ∃ u ≤ P+1+Q+t, Z.takes x.file y u (max P (Q+W)) := by
  obtain ⟨R,B,b,select⟩ := marked large small
  obtain ⟨D,d,A,a,prepare⟩ := forward raw_parity_print_small R.device R.out
  refine ⟨⟨D,d⟩,A,a,B,b,?_⟩
  intro x y t W h
  dsimp only
  have q : (if decide (x.q.n<20) then small else large).takes x.file y t W := by
    by_cases hr : x.q.n<20 <;> simpa [hr] using h
  obtain ⟨r,hr,run⟩ := select _ _ _ _ _ q
  obtain ⟨u,hu,last⟩ := prepare x (Fields.word y) r _ run
  exact ⟨u,by omega,last⟩

#print axioms raw_parity_print_small
#print axioms raw_parity_small_large_dispatch
end SharpETH.HighLaunch

