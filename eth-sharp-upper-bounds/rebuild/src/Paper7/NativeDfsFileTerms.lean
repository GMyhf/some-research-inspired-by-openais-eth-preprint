import Paper7.NativeDfsFileArguments
import Paper7.NativePhysicalStreamFile

/-! Fixed public arithmetic expressions are evaluated from fields
actually printed by the caller. The result is materialized in unary,
with a genuine ordinary-machine polynomial clock. -/
noncomputable section
namespace Paper7.NativeDfsControl.Files
open NativeBinary NativePhysicalSlots.Stream
open WordSimulation.MultiTape CounterCode.Stmt.Emitter CircuitLanguages ReductionLanguages

theorem term {α:Type u} (src:α→Word) (hk:k≤252) (ns:α→Fin k→ℕ)
    (fields:∀j,Prints src (fun a=>tally (ns a j))) (t:Term k):
    Prints src (fun a=>tally (t.eval (ns a))):=by
  obtain ⟨D,o,F,C,d,time,emits⟩:=physical hk (.empty:Family k) (many t true) (t.plus (.constant 1)) (.constant 0)
  have request:=frame src hk ns (fun _=>[]) fields (constant src [])
  apply request.raw time
  intro a
  have out:=emits (ns a) [] (Nat.zero_lt_succ _)
  exact out.trans (many_ t true (t.eval (ns a)+1) (memory []) 0 (ns a) (Nat.le_succ _))

end Paper7.NativeDfsControl.Files
#print axioms Paper7.NativeDfsControl.Files.term
