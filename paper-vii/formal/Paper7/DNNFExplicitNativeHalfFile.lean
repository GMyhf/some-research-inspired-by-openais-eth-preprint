import Paper7.PermissionBareRecordTable
import Paper7.DNNFExplicitNativeHalfFields

/-! The complete ordinary half of the common host is printed in true
source-component order on one standard ordinary output tape. Zero
field bits are occupied cells and the total length is exactly the
number of physical seats times the checked compact address width. -/
namespace Paper7.DNNF.Explicit.CanonicalHost.HalfFields
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat BooleanTree
open NativeLayout PermissionBareVacantProgram NativeBinary PermissionBareRecordTable
open PermissionIndexedFile PermissionBareLayoutContinuation
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages

def rows_:Family 7:=program predicate n₁ n₁ widthT top
def body:Family 7:=.seq code rows_
def lengthT:Term 7:=n₁.times widthT

theorem computed (N:ℕ) [NeZero N] (z:Variable N→Bool):
    view (Interpreter.rows 0 (PermissionBareLayoutFile.bank (source N z)) (body.rows (values N z)))
      (top.eval (values N z)) (lengthT.eval (values N z))=
        fields (addressBits N) (halfSerial N) (2*S N):=by
  let v:=values N z;let m:=state N z
  obtain ⟨_,_,_,_,n,_,w⟩:=measured N z
  have h:=PermissionBareRecordTable.checked_ predicate n₁ n₁ widthT top v m (halfSerial N)
    (by rw [show n₁.eval v=2*S N from n];exact fits_serial N) (by
      intro j hj;have small:=fits_serial N j (hj.trans_eq n)
      rw [show widthT.eval v=addressBits N from w];exact small.trans ((by omega:2*S N≤4*S N).trans_lt (field_fits N)))
    (fun i hi y _=>unique_ N z i y (hi.trans_eq n))
  have eq:(fields (addressBits N) (halfSerial N) (2*S N)).length=lengthT.eval v:=by
    rw [field_count,lengthT,Term.times_value,n,w]
  change view (Interpreter.rows 0 _ (_++_)) _ _=_
  rw [rows_append,←eq]
  simpa only [show n₁.eval v=2*S N from n,show widthT.eval v=addressBits N from w] using h.1

theorem ordinary:∃D:Decider,∃o:Fin D.k,∃f:Input→Input,∃A d:ℕ,PrintsWithin D o f (fun l=>A*(l+1)^d) ∧
    ∀(N:ℕ) [NeZero N] (z:Variable N→Bool),Fields.bits (f (Fields.word (PinnedFile.file N z)))=
      fields (addressBits N) (halfSerial N) (2*S N):=by
  obtain ⟨D,o,f,A,d,time,print_⟩:=PermissionBareSliceFile.file body top lengthT
  refine ⟨D,o,f,A,d,time,?_⟩
  intro N _ z
  have source_:PermissionIndexedFile.write (source N z)=PinnedFile.file N z:=congrArg PermissionIndexedFile.write (typed_source ..)
  have hi:N*N≤(PermissionIndexedFile.write (source N z)).length:=by rw [source_];exact (PinnedFile.raw_lengths N z).2
  exact (source_ ▸ print_ (N*N) (source N z) hi).trans (computed N z)

end Paper7.DNNF.Explicit.CanonicalHost.HalfFields
#print axioms Paper7.DNNF.Explicit.CanonicalHost.HalfFields.ordinary
