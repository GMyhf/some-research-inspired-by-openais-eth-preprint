import Paper7.NativeBarrierAddressOriginal
import Paper7.NativeBarrierProbeCompact
import Paper7.NativeDfsRawFiles
import Paper7.NativeDfsFileOperations

/-! The original child request retains its true coefficient file,
switch bits, probe array, compact mode address and original labels.
The precision is exactly the original mode bound plus one. -/
noncomputable section
namespace Paper7.NativeBarrierMenu
open NativeBinary NativeBarrier NativeBarrierHost NativeBarrierSeats NativePackets NativeNetwork
open NativeDfsControl.Files FinitePrecision PermissionJetRingRegisters PermissionCoordinateInput
open Polynomial WordSimulation.MultiTape CounterCode.Stmt.Emitter CircuitLanguages ReductionLanguages
open scoped Polynomial
attribute [local instance] Classical.propDecidable

structure Request where
  p:ℕ
  ell:ℕ
  n:ℕ
  h:ℕ
  k:ℕ
  c:ℕ
  H:ℕ
  γ:SourceSeats.Word (k+1) 64
  copies:Ports h↪Fin c
  switch:Ports h→Bool
  f:TruncatedProbeMenu.Base[X]
  monic:f.Monic
  degree:f.natDegree=n+1
  t:FinitePrecision.Word (k+2)
  ζ:AlgebraWord f (p+1) ell
  d:Fin (k+1)
  active:ModeLabels.Active d.val t
  β:SelectedRows.Address (NativeBarrierSeats.symbols (b:=c) (r:=64) d) d.val p
  width:∀p r j,NativePhysicalSlots.exponent (NativeBarrierSeats.symbols d) β p r j<2^H
  g:Fin 64

namespace Request
abbrev Ring (a:Request):=AlgebraWord a.f (a.p+1) a.ell
def packing_ (a:Request):=packing a.γ a.copies a.switch (NativeBarrier.table a.Ring a.h)
def labels (a:Request):=NativeBarrierAddress.originalLabels a.k a.c
def probeDims (a:Request):Fin 6→ℕ:=![a.p+1,a.ell,a.n,a.h,2^(a.k+1),a.t.val]
def probePayload (a:Request):List Bool:=NativeJetBinaryPower.sourceFile a.ell
  (array a.f a.monic a.degree a.ζ)
  (TruncatedProbeMenu.reduce (a.p+1)∘PermissionCompanionPolynomial.coeffs (n:=a.n) a.f)
  (NativeBarrierSource.switches a.switch)
def probeSource (a:Request):List Bool:=rawSource (by decide:6≤252) a.probeDims a.probePayload
def addressDims (a:Request):Fin 7→ℕ:=NativeBarrierAddress.params (a.k+1) (pages (a.k+1) 64 a.c)
  a.d.val a.H a.p a.g.val
def addressPayload (a:Request):List Bool:=NativeBarrierAddress.payload a.labels a.d a.β a.H
def addressSource (a:Request):List Bool:=rawSource (by decide:7≤252) a.addressDims a.addressPayload
def source (a:Request):List Bool:=pair a.probeSource (pair a.addressSource (tally (a.γ a.d).val))
def hit (a:Request):Prop:=NativeBarrierHost.incident a.d a.β a.g
def distinguished (a:Request):Prop:=a.g=a.γ a.d
def probe (a:Request):a.Ring:=deformation a.packing_.P (leftValue a.packing_) (rightValue a.packing_)
  (NativePackets.weights a.packing_.P a.t a.ζ)
def child (a:Request):a.Ring:=contraction (SelectedRecurrence.childNet (NativeBarrierSeats.symbols a.d)
  a.d.isLt a.t a.ζ a.packing_ (groups a.γ a.copies a.switch (NativeBarrier.table a.Ring a.h) a.d) a.β a.g)
def coordinates (a:Request) (x:a.Ring):List Bool:=xBlock (a.p+1) a.ell (a.n+1) (array a.f a.monic a.degree x)
def output (a:Request):List Bool:=a.coordinates a.child

theorem nilpotent (a:Request):(2:a.Ring)^(a.p+1)=0:=by
  have eq:=congrArg (AdjoinRoot.of ((Polynomial.X:(NativeWords.Word (AdjoinRoot a.f) (a.p+1))[X])^a.ell))
    (NativeWords.two_zero (AdjoinRoot a.f) (a.p+1))
  simpa only [map_pow,map_ofNat,map_zero] using eq

theorem classified (a:Request):a.child=if a.hit then 0 else if a.distinguished then a.probe else 1:=by
  simpa only [child,hit,distinguished,probe,packing_] using NativeBarrierHost.whole_child_menu a.γ a.copies a.switch (NativeBarrier.table a.Ring a.h) a.d a.t a.ζ
    (algebraMap TruncatedProbeMenu.Base a.Ring) a.nilpotent a.active a.β a.g

theorem original_probe:Prints source (fun a=>a.coordinates a.probe):=by
  obtain ⟨D,o,F,C,d,time,run_⟩:=NativeBarrierSource.compact_probe_file
  exact (copy source).first.raw time (fun a=>run_ (a.p+1) a.ell a.n a.h a.k 64 a.c a.γ a.copies
    a.switch a.f a.monic a.degree a.t a.ζ)

theorem read_hit:Prints source (fun a=>[decide a.hit]):=by
  obtain ⟨D,o,F,C,d,time,run_⟩:=NativeBarrierAddress.original_file
  exact (copy source).second.first.raw time (fun a=>run_ a.k a.c a.p a.d a.β a.H a.g a.width)

theorem scalar_field (j:Fin 6):Prints source (fun a=>tally (a.probeDims j)):=
  (copy source).first.then_ (rawTerm (by decide:6≤252) probeDims probePayload (.var j))

theorem group_field:Prints source (fun a=>tally a.g.val):=
  (copy source).second.first.then_ (rawTerm (by decide:7≤252) addressDims addressPayload (.var 6))

theorem comparison:Prints source (fun a=>tally (a.g.val-(a.γ a.d).val+((a.γ a.d).val-a.g.val))):=by
  let ns:=fun a:Request=>(![a.g.val,(a.γ a.d).val]:Fin 2→ℕ)
  have fields (j:Fin 2):Prints source (fun a=>tally (ns a j)):=by
    fin_cases j
    · exact group_field
    · exact (copy source).second.second
  exact term source (by decide:2≤252) ns fields (((Term.var 0).minus (.var 1)).plus ((Term.var 1).minus (.var 0)))

end Request
end Paper7.NativeBarrierMenu
#print axioms Paper7.NativeBarrierMenu.Request.classified
#print axioms Paper7.NativeBarrierMenu.Request.read_hit
