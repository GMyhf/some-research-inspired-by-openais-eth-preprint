import Paper7.NativeDfsChildHeader
import Paper7.NativePhysicalStreamFile

/-! Frame bounded, measured numerical fields and an arbitrary emitted
bit payload in exactly the standard binary-source grammar. -/
noncomputable section
namespace Paper7.NativeDfsNetwork.Scan
open NativePhysicalSlots.File NativePhysicalSlots.Stream NativeGraphFrame
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Public PermissionBarePhysicalField
open CircuitLanguages ReductionLanguages

def fieldFrame (hk:p≤252) (fs:Fin p→PermissionBarePhysicalField.Field k) (body:Plan k):Plan k:=
  frame hk (fun i=>unaryField hk i (fs i)) body

theorem field_frame (hk:p≤252) (fs:Fin p→PermissionBarePhysicalField.Field k) (body:Plan k)
    (U:ℕ) (v:Fin k→ℕ) (ram:ℤ→Bool) (cap:ℕ) (nums:Fin p→ℕ)
    (fields:∀i,Exact (fs i) v ram cap (nums i)) (fits:∀i,nums i<U):
    text_ U ram cap (fieldFrame hk fs body) v=Fields.bits (RawFamily.binarySource hk nums (text_ U ram cap body v)):=by
  let hs:=fun i=>unaryField hk i (fs i)
  have hh:=header_ hk hs nums v ram cap U (fun i=>unary_field hk i (fs i) U v ram cap (nums i) (fields i) (fits i)) p le_rfl
  change text_ U ram cap (header hs p le_rfl) v++(text_ U ram cap (expand _ body) v++text_ U ram cap (atom hk .end_) v)=_
  rw [hh,expanded,atom,literal_,RawFamily.binarySource,exact_bytes,RawFamily.file]
  simp only [List.flatMap_append,List.flatMap_map,List.flatMap_singleton,List.append_assoc]
end Paper7.NativeDfsNetwork.Scan
#print axioms Paper7.NativeDfsNetwork.Scan.field_frame
