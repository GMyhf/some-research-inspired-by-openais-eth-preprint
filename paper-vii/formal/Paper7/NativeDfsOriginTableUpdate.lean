import Paper7.NativeDfsOriginTableRow
import Paper7.NativeDfsFileOperations
import Paper7.NativeDfsOriginRowNormalized

/-! One ordinary row update internally emits its original Hermite
fraction, reads the nominal child vector, and updates every parent
coordinate in the common accumulator. -/
noncomputable section
namespace Paper7.NativeDfsOrigin.Table
open NativeBinary FinitePrecision NativeMesh NativeBudget NativeHermiteMachine NativeHermiteMachine.Mesh
open NativeDfsControl.Files PermissionCoordinateInput
open WordSimulation.MultiTape CounterCode.Stmt.Emitter CircuitLanguages ReductionLanguages

structure Update where
  parent:Parent
  entry:Entry parent
  acc:ℕ→FinitePrecision.Word (parent.B+parent.p)

namespace Update
def source (v:Update):List Bool:=pair v.entry.source (words (v.parent.B+v.parent.p) v.parent.C v.acc)
def fraction (v:Update):List Bool:=encode v.entry.W (numerator v.entry.row:FinitePrecision.Word v.entry.W)++
  encode (v.entry.W+v.entry.shift) (denominator v.entry.row:FinitePrecision.Word (v.entry.W+v.entry.shift))
def meshDims (v:Update):Fin 7→ℕ:=Mesh.dimensions v.parent.a v.parent.u (height v.parent.M v.parent.u)
  v.entry.row.1.val.val v.entry.row.2.val (count (height v.parent.M v.parent.u) v.entry.row.1)
def roundDims (v:Update):Fin 6→ℕ:=RowFile.params v.parent.B v.parent.p v.entry.n v.parent.C
  (v.entry.W-1) (v.entry.W+v.entry.shift-1)
def next (v:Update) (i:ℕ):FinitePrecision.Word (v.parent.B+v.parent.p):=
  multiplier v.parent.B v.parent.p (numerator v.entry.row) (denominator v.entry.row)*((v.entry.x i).val:FinitePrecision.Word (v.parent.B+v.parent.p))+v.acc i
def output (v:Update):List Bool:=words (v.parent.B+v.parent.p) v.parent.C v.next

theorem field (t:Term 11):Prints source (fun v=>tally (t.eval v.entry.params)):=
  (copy source).first.then_ (rawTerm (by decide:11≤252) (fun v:Update=>v.entry.params) (fun v=>v.entry.payload) t)

theorem child:Prints source (fun v=>v.entry.payload):=
  (copy source).first.then_ (rawPayload (by decide:11≤252) (fun v:Update=>v.entry.params)
    (fun v=>v.entry.payload) payloadSizeT (fun v=>payload_size v.entry))

theorem meshFields (j:Fin 7):Prints source (fun v=>tally (v.meshDims j)):=by
  fin_cases j
  · exact field (.var 1)
  · exact field (.var 2)
  · exact field (.var 3)
  · exact field (.var 4)
  · exact field (.var 7)
  · exact field (.var 8)
  · exact field (.var 9)

theorem generated:Prints source fraction:=by
  obtain ⟨D,o,F,C,d,time,run_⟩:=Mesh.raw_pair
  have request:=frame source (by decide:7≤252) meshDims (fun _=>[]) meshFields (constant source [])
  exact request.raw time (fun v=>run_ v.parent.a v.parent.u (height v.parent.M v.parent.u) v.entry.row.1 v.entry.row.2)

theorem roundFields (j:Fin 6):Prints source (fun v=>tally (v.roundDims j)):=by
  fin_cases j
  · exact (field commonT).congr (fun v=>congrArg tally (common_value v.entry))
  · exact field (.var 5)
  · exact field (.var 10)
  · exact field (.var 6)
  · apply (field (rowWidthT.minus (.constant 1))).congr
    intro v
    change tally (rowWidthT.eval v.entry.params-1)=tally (v.entry.W-1)
    rw [rowWidth_value]
  · apply (field ((rowWidthT.plus shiftT).minus (.constant 1))).congr
    intro v
    change tally (rowWidthT.eval v.entry.params+shiftT.eval v.entry.params-1)=tally (v.entry.W+v.entry.shift-1)
    rw [rowWidth_value,shift_value]

def ready (v:Update):List Bool:=pair v.fraction v.source

theorem bounds (v:Update):v.entry.n≤v.parent.B+v.parent.p ∧ denominator v.entry.row≠0 ∧
    (denominator v.entry.row).natAbs≤2^v.parent.B ∧ 0<v.entry.W ∧
    (numerator v.entry.row).natAbs<2^(v.entry.W-1) ∧
    (denominator v.entry.row).natAbs<2^(v.entry.W+v.entry.shift-1):=by
  have small:extra v.parent.M v.entry.row.1≤v.parent.B:=loss_small v.entry.row.1
  have bits:0<v.entry.W ∧ (numerator v.entry.row).natAbs<2^(v.entry.W-1) ∧
      (denominator v.entry.row).natAbs<2^(v.entry.W+v.entry.shift-1):=
    numerator_bits v.parent.M v.entry.row.1 v.entry.row.2
  refine ⟨?_,(original_row v.parent.M v.entry.row.1 v.entry.row.2).1,denom_small v.entry.row,bits⟩
  change v.parent.p+extra v.parent.M v.entry.row.1≤_
  omega

theorem row_interface:∃D:Decider,∃o:Fin D.k,∃F:Input→Input,∃C d:ℕ,
    Preparation.PrintsWithin D o F (fun n=>C*(n+1)^d) ∧ ∀v:Update,
    Fields.bits (F (RawFamily.binarySource (by decide:6≤252) v.roundDims
      (v.fraction++(v.entry.payload++words (v.parent.B+v.parent.p) v.parent.C v.acc))))=v.output:=by
  obtain ⟨D,o,F,C,d,time,run_⟩:=RowFile.normalized
  refine ⟨D,o,F,C,d,time,?_⟩
  intro v
  obtain ⟨width,nz,height,pos,as_,ds_⟩:=bounds v
  exact run_ v.parent.B v.parent.p v.entry.n v.parent.C v.entry.W (v.entry.W+v.entry.shift)
    (numerator v.entry.row) (denominator v.entry.row) v.entry.x v.acc v.parent.positive width nz height pos (by omega) as_ ds_

theorem calculated:Prints ready output:=by
  obtain ⟨D,o,F,C,d,time,run_⟩:=row_interface
  have old:Prints ready source:=(copy ready).second
  have fields (j:Fin 6):Prints ready (fun v=>tally (v.roundDims j)):=old.then_ (roundFields j)
  have body:=((copy ready).first).append ((old.then_ child).append old.second)
  have request:=frame ready (by decide:6≤252) roundDims
    (fun v=>v.fraction++(v.entry.payload++words (v.parent.B+v.parent.p) v.parent.C v.acc)) fields body
  exact request.raw time run_

theorem ordinary:Prints source output:=generated.concurrent.then_ calculated

end Update
end Paper7.NativeDfsOrigin.Table
#print axioms Paper7.NativeDfsOrigin.Table.Update.ordinary
