import Paper7.CircuitLanguageCountSpecialized
import Paper7.NativeQueryBinaryOutput

/-! The actual second machine decodes all public fields, fills the
literal gates from the source bits, prints every tableau gate and
rewinds the complete canonical circuit SAT query. -/
namespace Paper7.CircuitLanguages.Preparation.CountCompiler
open ReductionLanguages NativeBoolean WordSimulation.MultiTape CounterCode.Stmt.Emitter

theorem downstream (V : Verifier):∃D : Decider,∃out : Fin D.k,∃f : Input→Input,∃C d : ℕ,
    PrintsWithin D out f (fun n=>C*(n+1)^d) ∧ ∀x m,
      f (QueryStream.binarySource (parameters x m) (prefixBits x))=BinaryCode.query (target V x m):=by
  let H:=header
  let T:=trailer V
  obtain ⟨K,h,clock⟩:=QueryStream.binary_clock H T
  let F:=QueryStream.binaryFamily H T K h
  let s:=QueryStream.binarySelection H T K h
  obtain ⟨C,d,physical⟩:=FamilyFile.files F s
  refine ⟨FamilyFile.transducer F s,FamilyFile.output F s,(fun x=>Fields.word (FamilyFile.original F s x)),C,d,physical,?_⟩
  intro x m
  let v:=parameters x m
  let pre:=prefixBits x
  obtain ⟨t,ht,done_⟩:=clock v pre
  have spell:QueryStream.output H T v pre=(target V x m).write:=spelling V x m
  have live:Symbol.blank∉QueryStream.output H T v pre:=by rw [spell];exact NativeArithmeticFile.Transpose.written_real _
  have bits:=QueryStream.binary_output H T K h v pre t ht done_ live
  rw [spell,←BinaryCode.bits_encoded] at bits
  have eq:=congrArg Fields.word bits;rw [Fields.word_bits] at eq
  exact eq

end Paper7.CircuitLanguages.Preparation.CountCompiler
#print axioms Paper7.CircuitLanguages.Preparation.CountCompiler.downstream
