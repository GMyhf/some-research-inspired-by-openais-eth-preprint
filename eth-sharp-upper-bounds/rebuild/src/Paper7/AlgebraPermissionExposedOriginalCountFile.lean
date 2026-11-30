import Paper7.AlgebraPermissionExposedOriginalCount

/-! The final response contains all n+1 bits of the original count,
including its top bit for an empty formula. The ordinary transducer
receives the complete signed formula bytes and the returned core word.
No factor, unused-variable list or empty-clause flag is supplied. -/
namespace Paper7.PermissionExposedOriginalCountFile
open DefinitionalCNF PermissionExposedUsed PermissionExposedOriginalCount NativeBinary
  WordSimulation.MultiTape CounterCode.Stmt.Emitter CircuitLanguages ReductionLanguages
open scoped Matrix Classical

def source {n:ℕ} (F:CNF (Fin n)) (x:ℕ):Input:=RawFamily.binarySource (by decide:4≤252) (dim F) (payload F x)
def read {n:ℕ} (f:Input→Input) (F:CNF (Fin n)) (x:ℕ):List Bool:=
  view (memory (Fields.bits (f (source F x)))) (RawFamily.outputBase (source F x)+addr F) (n+1)
theorem size {n:ℕ} (F:CNF (Fin n)) (x:ℕ):
    (source F x).1=(PermissionIndexedFile.width n F.length+F.length+2*(PermissionIndexedFile.write F).length+2*n+2)*8:=by
  simp [source,RawFamily.binarySource,FlattenedInput.encode,RawFamily.file,RawFamily.header,dim,payload,low_digits]
  ring

theorem ordinary:∃D:Decider,∃out:Fin D.k,∃f:Input→Input,∃A d:ℕ,
    Preparation.PrintsWithin D out f (fun l=>A*(l+1)^d) ∧
    ∀(n:ℕ) (F:CNF (Fin n)),(∀C∈F,C.length≤3)→
      read f F (PermissionExposedModelCount.core F)=BitStream.low (n+1) (PermissionExposedModelCount.source F) [] ∧
      PermissionExposedModelCount.source F<2^(n+1):=by
  obtain ⟨D,out,f,A,d,print_,run⟩:=RawFamily.array_files program (by decide)
  refine ⟨D,out,f,A,d,print_,?_⟩
  intro n F three
  exact ⟨(run (dim F) (payload F (PermissionExposedModelCount.core F)) _ _).trans (exact_count F three),PermissionExposedModelCount.bound F⟩

#print axioms ordinary
end Paper7.PermissionExposedOriginalCountFile
