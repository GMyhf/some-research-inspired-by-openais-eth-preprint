import Paper7.NativeDfsFileTerms
import Paper7.AlgebraPermissionExposedSliceFile

/-! Read public fields and the entire true payload of a standard
parameter file on the ordinary machine. -/
noncomputable section
namespace Paper7.NativeDfsControl.Files
open NativeBinary NativePhysicalSlots.Stream
open WordSimulation.MultiTape CounterCode.Stmt.Emitter CircuitLanguages ReductionLanguages

def rawSource (hk:k≤252) (ns:Fin k→ℕ) (xs:Word):Word:=Fields.bits (RawFamily.binarySource hk ns xs)

theorem rawTerm {α:Type u} (hk:k≤252) (ns:α→Fin k→ℕ) (xs:α→Word) (t:Term k):
    Prints (fun a=>rawSource hk (ns a) (xs a)) (fun a=>tally (t.eval (ns a))):=by
  obtain ⟨D,o,F,C,d,time,emits⟩:=physical hk (.empty:Family k) (many t true) (t.plus (.constant 1)) (.constant 0)
  refine ⟨D,o,F,C,d,time,?_⟩
  intro a
  have out:=emits (ns a) (xs a) (Nat.zero_lt_succ _)
  have exact_:=out.trans (many_ t true (t.eval (ns a)+1) (memory (xs a)) 0 (ns a) (Nat.le_succ _))
  change F (Fields.word (Fields.bits (RawFamily.binarySource hk (ns a) (xs a))))=Fields.word _
  rw [Fields.word_bits]
  exact (Fields.word_bits _).symm.trans (congrArg Fields.word exact_)

theorem rawPayload {α:Type u} (hk:k≤252) (ns:α→Fin k→ℕ) (xs:α→Word) (size_:Term k)
    (size:∀a,size_.eval (ns a)=(xs a).length):
    Prints (fun a=>rawSource hk (ns a) (xs a)) xs:=by
  obtain ⟨D,o,F,C,d,time,emits⟩:=PermissionExposedSliceFile.ordinary (.empty:Family k) hk (.constant 0) size_
  refine ⟨D,o,F,C,d,time,?_⟩
  intro a
  have out:=emits (ns a) (xs a)
  rw [size a] at out
  have exact_:=out.trans (memory_view (xs a))
  change F (Fields.word (Fields.bits (RawFamily.binarySource hk (ns a) (xs a))))=Fields.word _
  rw [Fields.word_bits]
  exact (Fields.word_bits _).symm.trans (congrArg Fields.word exact_)

end Paper7.NativeDfsControl.Files
#print axioms Paper7.NativeDfsControl.Files.rawTerm
#print axioms Paper7.NativeDfsControl.Files.rawPayload
