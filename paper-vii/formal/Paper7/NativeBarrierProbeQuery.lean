import Paper7.NativeBarrierProbeInput
import Paper7.NativeDfsFileOperations

noncomputable section
namespace Paper7.NativeBarrierProbes
open NativeBinary NativeBarrier NativeBarrierHost NativePackets NativeDfsControl.Files
open FinitePrecision PermissionJetRingRegisters PermissionCoordinateInput PermissionCompanionPolynomial Polynomial
open WordSimulation.MultiTape CounterCode.Stmt.Emitter CircuitLanguages ReductionLanguages
open scoped Polynomial

structure Data where
  w:ℕ
  ell:ℕ
  n:ℕ
  h:ℕ
  k:ℕ
  r:ℕ
  c:ℕ
  γ:SourceSeats.Word (k+1) r
  copies:Ports h↪Fin c
  switch:Ports h→Bool
  f:TruncatedProbeMenu.Base[X]
  monic:f.Monic
  degree:f.natDegree=n+1
  t:FinitePrecision.Word (k+2)

namespace Data
def payload (a:Data):List Bool:=NativeJetBinaryPower.sourceFile a.ell
  (array a.f a.monic a.degree (0:AlgebraWord a.f a.w a.ell))
  (TruncatedProbeMenu.reduce a.w∘coeffs (n:=a.n) a.f) (NativeBarrierSource.switches a.switch)
def context_ (a:Data):List Bool:=
  pair (tally a.w) (pair (tally a.ell) (pair (tally a.n) (pair (tally a.h)
    (pair (tally (2^(a.k+1))) (pair (tally a.t.val) a.payload)))))
def dimensions (a:Data):Fin 6→ℕ:=![a.w,a.ell,a.n,a.h,2^(a.k+1),a.t.val]
def point (a:Data) (j:ℕ):AlgebraWord a.f a.w a.ell:=NativeDfsProbe.node a.f (a.n+1) a.w a.ell j
def probe (a:Data) (j:ℕ):AlgebraWord a.f a.w a.ell:=
  let F:=packing a.γ a.copies a.switch (NativeBarrier.table (AlgebraWord a.f a.w a.ell) a.h)
  deformation F.P (NativeNetwork.leftValue F) (NativeNetwork.rightValue F) (NativePackets.weights F.P a.t (a.point j))
def answer (a:Data) (j:ℕ):List Bool:=xBlock a.w a.ell (a.n+1) (array a.f a.monic a.degree (a.probe j))
end Data

structure Query where
  data_:Data
  i:ℕ
  small:i<2^(data_.n+1)

namespace Query
def source (a:Query):List Bool:=pair a.data_.context_ (tally a.i)
def dims (a:Query):Fin 7→ℕ:=NativeBarrierProbeInput.params a.data_.w a.data_.ell a.data_.n a.data_.h
  (2^(a.data_.k+1)) a.data_.t.val a.i

theorem fields (j:Fin 7):Prints source (fun a=>tally (dims a j)):=by
  have all_:=copy source
  fin_cases j
  · exact all_.first.first
  · exact all_.first.second.first
  · exact all_.first.second.second.first
  · exact all_.first.second.second.second.first
  · exact all_.first.second.second.second.second.first
  · exact all_.first.second.second.second.second.second.first
  · exact all_.second

theorem payload:Prints source (fun a=>a.data_.payload):=
  (copy source).first.second.second.second.second.second.second

def ready (a:Query):List Bool:=NativeJetBinaryPower.sourceFile a.data_.ell
  (array a.data_.f a.data_.monic a.data_.degree (a.data_.point a.i))
  (TruncatedProbeMenu.reduce a.data_.w∘coeffs (n:=a.data_.n) a.data_.f) (NativeBarrierSource.switches a.data_.switch)

theorem generated:Prints source ready:=by
  obtain ⟨D,o,F,C,d,time,compute⟩:=NativeBarrierProbeInput.ordinary
  have request:=frame source (by decide:7≤252) dims (fun a=>a.data_.payload) fields payload
  exact request.raw time (fun a=>compute a.data_.w a.data_.ell a.data_.n a.data_.h
    (2^(a.data_.k+1)) a.data_.t.val a.i a.data_.f a.data_.monic a.data_.degree
      (NativeBarrierSource.switches a.data_.switch) (NativeBarrierSource.switches_length _) a.small)

theorem original:Prints source (fun a=>a.data_.answer a.i):=by
  obtain ⟨D,o,F,C,d,time,compute⟩:=NativeBarrierSource.compact_probe_file
  have numbers (j:Fin 6):Prints source (fun a=>tally (a.data_.dimensions j)):=by
    exact (fields j.castSucc).congr (fun a=>by
      congr 1
      fin_cases j <;> rfl)
  have request:=frame source (by decide:6≤252) (fun a=>a.data_.dimensions) ready numbers generated
  exact request.raw time (fun a=>compute a.data_.w a.data_.ell a.data_.n a.data_.h a.data_.k a.data_.r a.data_.c
    a.data_.γ a.data_.copies a.data_.switch a.data_.f a.data_.monic a.data_.degree a.data_.t (a.data_.point a.i))

end Query
end Paper7.NativeBarrierProbes
#print axioms Paper7.NativeBarrierProbes.Query.original
