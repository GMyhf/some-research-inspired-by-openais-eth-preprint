import Paper7.NativeDfsRawFiles
import Paper7.NativeHermiteMeshRawPair
import Paper7.NativeHermiteCommonCost
import Paper7.NativeDfsOriginRowFile

/-! A real row record contains the measured parent/point fields and
only the nominal child vector. The common accumulator width and the
integer fraction are computed by the parent. -/
noncomputable section
namespace Paper7.NativeDfsOrigin.Table
open NativeBinary FinitePrecision NativeMesh NativeBudget NativeHermiteMachine NativeHermiteMachine.Mesh HermiteEmitter
open NativeDfsControl.Files PermissionCoordinateInput
open WordSimulation.MultiTape CounterCode.Stmt.Emitter

structure Parent where
  M:ℕ
  a:ℕ
  u:ℕ
  p:ℕ
  C:ℕ
  positive:0<p

def Parent.B (q:Parent):ℕ:=rowWidth q.a q.u q.M

def Parent.params (q:Parent):Fin 7→ℕ:=![q.M,2^q.a,q.a,q.u,height q.M q.u,q.p,q.C]
def Parent.source (q:Parent):List Bool:=rawSource (by decide:7≤252) q.params []

structure Entry (q:Parent) where
  row:Row q.a q.u q.M
  x:ℕ→FinitePrecision.Word (q.p+extra q.M row.1)

namespace Entry
def n {q:Parent} (r:Entry q):ℕ:=q.p+extra q.M r.row.1
def W {q:Parent} (r:Entry q):ℕ:=outputWidth (2^(q.a+1)) (height q.M q.u*q.u) q.a*count (height q.M q.u) r.row.1
def shift {q:Parent} (r:Entry q):ℕ:=(q.a+1)*r.row.2.val
def params {q:Parent} (r:Entry q):Fin 11→ℕ:=
  ![q.M,2^q.a,q.a,q.u,height q.M q.u,q.p,q.C,r.row.1.val.val,r.row.2.val,count (height q.M q.u) r.row.1,r.n]
def payload {q:Parent} (r:Entry q):List Bool:=words r.n q.C r.x
def source {q:Parent} (r:Entry q):List Bool:=rawSource (by decide:11≤252) r.params r.payload
end Entry

def maximumT:Term 11:=(Term.var 4).times (.var 3)
def baseWidthT:Term 11:=(Coefficients.radiusT ((Term.var 1).plus (.var 1)) maximumT (.var 2)).plus (.constant 1)
def rowWidthT:Term 11:=baseWidthT.times (.var 9)
def shiftT:Term 11:=((Term.var 2).plus (.constant 1)).times (.var 8)
def commonT:Term 11:=
  (((baseWidthT.plus ((Term.var 2).plus (.constant 1))).times maximumT).plus
    (((Term.constant 8).times (.var 4)).times (.var 1))).plus
    ((((Term.constant 8).times (.var 0)).times ((Term.var 2).plus (.constant 1))).plus (.constant 1))
def payloadSizeT:Term 11:=(Term.var 10).times (.var 6)

theorem radiusT_value (q h b:Term k) (v:Fin k→ℕ):
    (Coefficients.radiusT q h b).eval v=heightExponent (q.eval v) (h.eval v) (b.eval v)+1:=by
  simp only [Coefficients.radiusT,NativeHermiteMachine.addi,Term.plus,Term.eval,Bin.eval,Term.times_value,
    heightExponent,rowSize,pow_succ,pow_zero,one_mul]

theorem baseWidth_value {q:Parent} (r:Entry q):
    baseWidthT.eval r.params=outputWidth (2^(q.a+1)) (height q.M q.u*q.u) q.a:=by
  change (Coefficients.radiusT _ _ _).eval r.params+1=_
  rw [radiusT_value,maximumT,Term.times_value]
  change heightExponent (2^q.a+2^q.a) (height q.M q.u*q.u) q.a+1+1=_
  have power:2^q.a+2^q.a=2^(q.a+1):=by rw [pow_succ];omega
  rw [power];rfl

theorem rowWidth_value {q:Parent} (r:Entry q):rowWidthT.eval r.params=r.W:=by
  rw [rowWidthT,Term.times_value,baseWidth_value]
  rfl

theorem shift_value {q:Parent} (r:Entry q):shiftT.eval r.params=r.shift:=by
  rw [shiftT,Term.times_value]
  rfl

theorem common_value {q:Parent} (r:Entry q):commonT.eval r.params=q.B:=by
  change ((baseWidthT.plus ((Term.var 2).plus (.constant 1))).times maximumT).eval r.params+
    (((Term.constant 8).times (.var 4)).times (.var 1)).eval r.params+
    ((((Term.constant 8).times (.var 0)).times ((Term.var 2).plus (.constant 1))).eval r.params+1)=_
  rw [Term.times_value,Term.times_value,Term.times_value,Term.times_value,Term.times_value]
  change (baseWidthT.eval r.params+(q.a+1))*maximumT.eval r.params+8*height q.M q.u*2^q.a+(8*q.M*(q.a+1)+1)=_
  rw [baseWidth_value,maximumT,Term.times_value]
  change (outputWidth (2^(q.a+1)) (height q.M q.u*q.u) q.a+(q.a+1))*(height q.M q.u*q.u)+
    8*height q.M q.u*2^q.a+(8*q.M*(q.a+1)+1)=_
  dsimp only [Parent.B,rowWidth]
  omega

theorem payload_size {q:Parent} (r:Entry q):payloadSizeT.eval r.params=r.payload.length:=by
  rw [payloadSizeT,Term.times_value]
  exact ((bytes r.n q.C r.x).trans (Nat.mul_comm q.C r.n)).symm

end Paper7.NativeDfsOrigin.Table
#print axioms Paper7.NativeDfsOrigin.Table.common_value
