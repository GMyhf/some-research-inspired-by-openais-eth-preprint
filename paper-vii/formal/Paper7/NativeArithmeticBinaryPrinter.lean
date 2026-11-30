import Paper7.NativeQueryBinaryOutput
import Paper7.NativeArithmeticStandardCount

/-! A true standard two-track polynomial-time transducer produces the
entire native counting query, including occupied cells and rewind. -/
namespace Paper7.NativeArithmeticFile.Threshold.Query
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000
open ReductionLanguages NativeBoolean
open WordSimulation WordSimulation.MultiTape CounterCode.Stmt.Emitter
open CircuitLanguages CircuitLanguages.Preparation

theorem binary_printed (C e : ℕ) : ∃D : Decider,∃out : Fin D.k,∃f : Input→Input,∃A d : ℕ,
    PrintsWithin D out f (fun n=>A*(n+1)^d) ∧
      ∀(w n : ℕ) (ps : List (Instruction w)) (N : ℕ),
        f (QueryStream.binarySource (values w n ps.length N) (publicFile w n ps))=
          BinaryCode.query (closedDescription C e w n ps N):=by
  let H:=header
  let T:=trailer C e
  obtain ⟨K,h,clock⟩:=QueryStream.binary_clock H T
  let F:=QueryStream.binaryFamily H T K h
  let s:=QueryStream.binarySelection H T K h
  obtain ⟨A,d,physical⟩:=FamilyFile.files F s
  refine ⟨FamilyFile.transducer F s,FamilyFile.output F s,
    (fun x=>Fields.word (FamilyFile.original F s x)),A,d,physical,?_⟩
  intro w n ps N
  let v:=values w n ps.length N
  let pre:=publicFile w n ps
  obtain ⟨t,ht,done_⟩:=clock v pre
  have spelling : QueryStream.output H T v pre=(closedDescription C e w n ps N).write:=closed_spelling C e w n ps N
  have live : Symbol.blank∉QueryStream.output H T v pre:=by
    rw [spelling]
    exact Transpose.written_real _
  have bits:=QueryStream.binary_output H T K h v pre t ht done_ live
  rw [spelling,←BinaryCode.bits_encoded] at bits
  have eq:=congrArg Fields.word bits
  rw [Fields.word_bits] at eq
  exact eq

theorem binary_source_length (w n : ℕ) (ps : List (Instruction w)) (N : ℕ)
    (hn : n+w≤N) (hg : ps.length≤N) :
    (QueryStream.binarySource (values w n ps.length N) (publicFile w n ps)).1≤2254*(N+1)^2:=by
  let v:=values w n ps.length N
  let pre:=publicFile w n ps
  have upper:=closed_dimensions w n ps N hn hg
  have params (i : Fin 4) : v i≤64*(N+1)^2:=by
    simpa only [QueryStream.dimensions,extend,Fin.lastCases_castSucc] using upper i.castSucc
  have file_ : pre.length≤64*(N+1)^2:=by
    simpa only [QueryStream.dimensions,extend,Fin.lastCases_last] using upper (Fin.last 4)
  have a:=params 0
  have b:=params 1
  have c:=params 2
  have d:=params 3
  change (QueryStream.binarySource v pre).1≤_
  rw [QueryStream.binary_length,QueryStream.source_length]
  have nonzero : 1≤(N+1)^2:=by have:=pow_pos (by omega : 0<N+1) 2;omega
  omega

#print axioms binary_printed
#print axioms binary_source_length
end Paper7.NativeArithmeticFile.Threshold.Query
