import Paper7.NativeDfsParameterTuple
/-! Recover the parameters of the public raw-family grammar as
ordinary binary files. The standard reader physically measures
the unary tokens of its one original source, including repeated zeros. -/
noncomputable section
namespace Paper7.NativeDfsControl.Files
open NativePhysicalSlots NativePhysicalSlots.Stream NativeBinary
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Public Interpreter Flat
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages

theorem raw_field {α:Type u} (v:α→Fin k→ℕ) (xs:α→Word) (hk:k≤252) (i:Fin k):
    Prints (fun a=>Fields.bits (RawFamily.binarySource hk (v a) (xs a))) (fun a=>tally (v a i)):=by
  let n:Term k:=.var i;let lim:=n.plus (.constant 1)
  obtain ⟨D,o,F,C,e,clk,printed⟩:=Stream.physical hk .empty (many n true) lim (.constant 0)
  refine (copy _).raw clk ?_;intro a
  have h:=printed (v a) (xs a) (show 0<lim.eval (v a) from Nat.zero_lt_succ _)
  rw [many_ _ _ _ _ _ _ (show n.eval (v a)≤lim.eval (v a) from Nat.le_succ _)] at h;exact h

theorem raw_tuple {α:Type u} (v:α→Fin k→ℕ) (xs:α→Word) (hk:k≤252):
    Prints (fun a=>Fields.bits (RawFamily.binarySource hk (v a) (xs a))) (fun a=>tuple (v a)):=
  tuple_written _ _ (raw_field v xs hk)
end Paper7.NativeDfsControl.Files
#print axioms Paper7.NativeDfsControl.Files.raw_tuple
