import Paper7.NativeRationalOriginalState
import Paper7.NativeMonicHornerFile

namespace Paper7.NativeRationalOriginalState
open NativeBinary FinitePrecision WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat
  CircuitLanguages CircuitLanguages.Preparation ReductionLanguages

def rawFile (P R:ℕ):List Bool:=BitStream.low (NativeRational.wordWidth P) R []
def source (P H R:ℕ):Input:=RawFamily.binarySource (by decide:2≤252) (params P H) (rawFile P R)

theorem routine_value (P H R:ℕ) (rb:R≤2^P) (hp:H≤P):
    view (rows 0 (memory (rawFile P R)) (routine.rows (params P H)))
      (outputT.eval (params P H)) (sizeT.eval (params P H))=
      NativeRational.pairBits (NativeRational.wordWidth P)
        (NativeRational.select (2^H) (NativeRational.candidate R (2^P)) (NativeRational.candidateCount P)):=by
  have input:view (memory (rawFile P R)) 0 (NativeRational.wordWidth P)=BitStream.low (NativeRational.wordWidth P) R []:=by
    have h:=memory_view (rawFile P R)
    simpa only [rawFile,BitStream.low_length,List.length_nil,Nat.add_zero] using h
  have sv:sizeT.eval (params P H)=2*NativeRational.wordWidth P:=by
    simp only [sizeT,Term.times_value,Term.eval,width_value]
  rw [sv]
  exact computed P H R _ rb hp input

theorem ordinary:
    ∃D:Decider,∃o:Fin D.k,∃f:Input→Input,∃C e:ℕ,
      PrintsWithin D o f (fun N=>C*(N+1)^e) ∧
      ∀P H R:ℕ,R≤2^P → H≤P →
        Fields.bits (f (source P H R))=
          NativeRational.pairBits (NativeRational.wordWidth P)
            (NativeRational.select (2^H) (NativeRational.candidate R (2^P)) (NativeRational.candidateCount P)):=by
  obtain ⟨D,o,f,C,e,run_,out⟩:=PermissionExposedSliceFile.ordinary routine (by decide) outputT sizeT
  exact ⟨D,o,f,C,e,run_,fun P H R rb hp=>(out (params P H) _).trans (routine_value P H R rb hp)⟩

theorem source_length (P H R:ℕ):(source P H R).1=8*(P+H+NativeRational.wordWidth P+1):=by
  change (RawFamily.file (params P H) (rawFile P R)).length*8=_
  simp only [RawFamily.file,RawFamily.header,params,rawFile,List.length_append,List.length_replicate,
    List.length_map,List.length_nil,List.length_singleton,Nat.zero_add,BitStream.low_length,Nat.add_zero]
  change (P+H+NativeRational.wordWidth P+1)*8=_
  ring

theorem original_reconstruction:
    ∃D:Decider,∃o:Fin D.k,∃f:Input→Input,∃C e:ℕ,
      PrintsWithin D o f (fun N=>C*(N+1)^e) ∧
      ∀B H R:ℕ,R≤2^(2*(B+H)+3) → ∀a:ℤ,∀b:ℕ,
        NativeRational.Valid (2^(B+H)) (2^(2*(B+H)+3)) R a b →
        ∃z:ℤ×ℕ,
          Fields.bits (f (source (2*(B+H)+3) (B+H) R))=
            NativeRational.pairBits (NativeRational.wordWidth (2*(B+H)+3)) z ∧
          NativeRational.Valid (2^(B+H)) (2^(2*(B+H)+3)) R z.1 z.2 ∧ (z.1:ℚ)/z.2=(a:ℚ)/b:=by
  obtain ⟨D,o,f,C,e,run_,out⟩:=ordinary
  refine ⟨D,o,f,C,e,run_,?_⟩
  intro B H R rb a b valid
  refine ⟨NativeRational.select (2^(B+H)) (NativeRational.candidate R (2^(2*(B+H)+3)))
    (NativeRational.candidateCount (2*(B+H)+3)),out _ _ _ rb (by omega),?_⟩
  exact NativeRational.selected _ _ _ _ (NativeRational.original_precision B H) le_rfl a b valid

end Paper7.NativeRationalOriginalState
#print axioms Paper7.NativeRationalOriginalState.ordinary
#print axioms Paper7.NativeRationalOriginalState.original_reconstruction
