import Paper7.NativeDfsGeneralPoint
import Paper7.NativeDfsRawFileLift

/-! Word-file form of the original geometry interpreter. The public
input and output functions remain explicit at the composition boundary. -/
noncomputable section
namespace Paper7.NativeGeneralPoint
open NativeDfsControl NativeDfsControl.Files NativeMesh
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages WordSimulation.MultiTape CounterCode.Stmt.Emitter

structure Request where
  M:ℕ
  a:ℕ
  u:ℕ
  p:ℕ
  C:ℕ
  t:Points a u

def Request.input (q:Request):List Bool:=rawSource (by decide:7≤252) (dims q.M q.a q.u q.p q.C q.t.val.val) []
def Request.result (q:Request):List Bool:=rawSource (by decide:11≤252) (output q.M q.p q.C q.t) []

theorem Request.printed:Prints Request.input Request.result:=by
  unfold Request.input Request.result rawSource
  obtain ⟨D,o,F,A,e,clock,run_⟩:=ordinary
  exact from_raw
    (fun q:Request=>RawFamily.binarySource (by decide:7≤252) (dims q.M q.a q.u q.p q.C q.t.val.val) [])
    (fun q:Request=>RawFamily.binarySource (by decide:11≤252) (output q.M q.p q.C q.t) [])
    clock (fun q=>run_ q.M q.a q.u q.p q.C q.t)

end Paper7.NativeGeneralPoint
#print axioms Paper7.NativeGeneralPoint.Request.printed
