import Paper7.NativeDfsLeafBareSource
import Paper7.NativeDfsRawFiles
import Paper7.NativeDfsParameterTuple
import Paper7.NativeBarrierProbeInput
/-! Generate the actual probe-argument source from the root scale,
the particular child's nominal word width, the jet length and a
probe ordinal. The program determines the extension degree and
fills the monic polynomial from the original root scale. -/
noncomputable section
namespace Paper7.NativeDfsActive.Probe
open NativeDfsControl NativeDfsControl.Files NativeDfsLeaf NativeDfsLagrange NativeDfsLagrange.Original
open FinitePrecision PermissionJetRingRegisters PermissionCompanionPolynomial PermissionModulusSchedule
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages WordSimulation.MultiTape CounterCode.Stmt.Emitter

structure Data where
  s:ℕ
  w:ℕ
  ell:ℕ
  i:ℕ
  fits:i<2^(degree s)

def Data.v (r:Data):Fin 4→ℕ:=![r.s,r.w,r.ell,r.i]
def Data.source (r:Data):List Bool:=tuple r.v
def Data.f (r:Data):=PermissionModulusLift.lifted r.s
def Data.hm (r:Data):r.f.Monic:=PermissionModulusLift.monic r.s
def Data.n (r:Data):ℕ:=n0 r.s
def Data.deg (r:Data):r.f.natDegree=r.n+1:=real_degree r.s
def Data.coeffs (r:Data):Fin (r.n+1)→FinitePrecision.Word r.w:=TruncatedProbeMenu.reduce r.w∘PermissionCompanionPolynomial.coeffs r.f

def Data.zeros (r:Data):ℕ→AlgebraWord r.f r.w r.ell:=fun _=>0
def Data.seed (r:Data):List Bool:=RingFiles.block r.s r.w r.ell (0:RingFiles.Element r.s r.w r.ell)
def Data.before (r:Data):List Bool:=PermissionJetInverseSource.file r.ell (array r.f r.hm r.deg (0:AlgebraWord r.f r.w r.ell)) r.coeffs
def Data.dst (r:Data):Fin 5→ℕ:=![r.w,r.ell,r.n,1,0]
def Data.wrapped (r:Data):Input:=RawFamily.binarySource (by decide:5≤252) r.dst r.before

theorem fixed (j:Fin 4):Prints Data.source (fun r=>tally (r.v j)):=tuple_field Data.v j

theorem headers (N:ℕ) (j:Fin 5):Prints Data.source (fun r=>tally (params r.s r.w r.ell N 0 j)):=by
  fin_cases j
  · exact fixed 0
  · exact fixed 1
  · exact fixed 2
  · exact constant Data.source (tally N)
  · exact constant Data.source []

theorem initial:Prints Data.source Data.seed:=by
  have ask:=Files.frame Data.source (by decide:5≤252) (fun r=>params r.s r.w r.ell 0 0) (fun _=>[]) (headers 0) (constant _ [])
  obtain ⟨D,o,F,A,e,clk,out⟩:=Seed.ordinary false
  exact ask.raw clk (fun r=>out r.s r.w r.ell)

theorem sampled (r:Data):samples r.s r.w r.ell 1 r.zeros=r.seed:=by
  unfold samples vectors
  rw [show List.range 1=[0] from rfl,List.flatMap_singleton];rfl

theorem input (r:Data):NativeDfsLagrange.source r.f r.hm r.deg 1 r.zeros=r.before:=by
  apply congrArg₂ List.append
  · change (List.range 1).flatMap _=_;rw [show List.range 1=[0] from rfl,List.flatMap_singleton];rfl
  · rfl

theorem wrapped:Prints Data.source (fun r=>Fields.bits r.wrapped):=by
  have ask:=Files.frame Data.source (by decide:5≤252) (fun r=>params r.s r.w r.ell 1 0) (fun r=>samples r.s r.w r.ell 1 r.zeros)
    (headers 1) (initial.congr (fun r=>(sampled r).symm))
  obtain ⟨D,o,F,A,e,clk,out⟩:=original_source
  apply ask.raw clk;intro r
  have real:=out r.s r.w r.ell 1 0 r.zeros
  exact congrArg Fields.bits (real.trans (congrArg (RawFamily.binarySource (by decide:5≤252) r.dst) (input r)))

end Paper7.NativeDfsActive.Probe
#print axioms Paper7.NativeDfsActive.Probe.wrapped
