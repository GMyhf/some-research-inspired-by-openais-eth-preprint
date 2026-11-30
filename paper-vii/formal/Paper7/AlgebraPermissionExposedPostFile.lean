import Paper7.AlgebraPermissionExposedPostState
import Paper7.AlgebraPermissionExposedGridIdentity

/-! One ordinary original-scope postprocessor consumes the entire
signed formula and the full normalized rectangular grid. It derives
the occurrence dimension, builds and solves the integer system, and
returns all n+1 bits, including all originally unused declarations. -/
set_option maxHeartbeats 1600000
namespace Paper7.PermissionExposedPostFile
open DefinitionalCNF CNFCloning PermissionTransferRank PermissionExposedUsed
  PermissionTransferResponse PermissionUniversalSoft PermissionExposedOriginalCount
  PermissionExposedModelCount NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter
  CircuitLanguages ReductionLanguages
open scoped Matrix Classical
attribute [local instance] Classical.propDecidable

def source {n:ℕ} (F:CNF (Fin n)) (Y:Sample (Fintype.card (Position F))→ℤ):Input:=
  RawFamily.binarySource (by decide:4≤252) (dim F) (PermissionExposedPostState.input F Y)
def read {n:ℕ} (f:Input→Input) (F:CNF (Fin n)) (Y:Sample (Fintype.card (Position F))→ℤ):List Bool:=
  let src:=source F Y
  view (memory (Fields.bits (f src))) (RawFamily.outputBase src+addr F) (n+1)

theorem ordinary:∃D:Decider,∃out:Fin D.k,∃f:Input→Input,∃C e:ℕ,
    Preparation.PrintsWithin D out f (fun l=>C*(l+1)^e) ∧
    ∀(n:ℕ) (F:CNF (Fin n)),(∀q∈F,q.length≤3)→
      ∀Y:Sample (Fintype.card (Position F))→ℤ,(∀u,Y u=soft (formula (trimmed F)) (integer u))→
        read f F Y=BitStream.low (n+1) (PermissionExposedModelCount.source F) []:=by
  obtain ⟨D,out,f,C,e,print_,run⟩:=RawFamily.array_files PermissionExposedPostState.family (by decide)
  refine ⟨D,out,f,C,e,print_,?_⟩
  intro n F three Y reads
  have result_:=PermissionExposedPostState.value F three Y (PermissionExposedGridIdentity.bounded F)
    (PermissionExposedGridIdentity.bind F _ (PermissionExposedOriginalBudget.same_count F).symm Y reads)
  exact (run (dim F) (PermissionExposedPostState.input F Y) (addr F) (n+1)).trans result_

theorem length {n:ℕ} (F:CNF (Fin n)) (Y:Sample (Fintype.card (Position F))→ℤ):
    let h:=Fintype.card (Position F)
    (source F Y).1=(PermissionIndexedFile.width n F.length+F.length+2*(PermissionIndexedFile.write F).length+
      2*n+PermissionTransferTables.nrow h*PermissionTransferPublicSchedule.w_ h+2)*8:=by
  simp [source,RawFamily.binarySource,FlattenedInput.encode,RawFamily.file,RawFamily.header,dim,
    PermissionExposedPostState.input,PermissionExposedPostState.blanks,PermissionTransferPublicFile.payload,PermissionCoordinateInput.bytes]
  ring

#print axioms ordinary
#print axioms length
end Paper7.PermissionExposedPostFile
