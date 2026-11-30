import Paper7.NativeDfsPublicProbeSource
import Paper7.NativePacketPublicData
import Paper7.NativeDfsRawParameterFields
/-! A stored packet frame receives the genuine argument/modulus bytes
for the chosen original interpolation point. Only its ordinal and the
three original size registers are present in the input file. -/
noncomputable section
namespace Paper7.NativeDfsActive.Probe
open NativeDfsControl NativeDfsControl.Files NativeDfsLagrange NativeDfsLagrange.Original FinitePrecision
open PermissionJetRingRegisters PermissionModulusSchedule NativePacketPublicSource NativeBarrierProbeInput
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages WordSimulation.MultiTape CounterCode.Stmt.Emitter

def payloadLength:Term 5:=let w:Term 5:=.var 0;let e:Term 5:=(Term.var 2).plus (.constant 1)
  w.times (((Term.var 1).times e).plus e)

theorem size_ (r:Data):payloadLength.eval r.dst=r.before.length:=by
  have h: r.before.length=r.w*(r.ell*(r.n+1)+(r.n+1)):=(PermissionJetInverseSource.raw ..).1
  rw [h,payloadLength,Term.times_value]
  change r.w*(((Term.var (k:=5) 1).times ((Term.var 2).plus (.constant 1))).eval r.dst+(r.n+1))=_
  rw [Term.times_value];rfl

theorem prepared:Prints Data.source Data.before:=wrapped.then_ (rawPayload (by decide:5≤252) Data.dst Data.before payloadLength size_)

theorem field_n:Prints Data.source (fun r=>tally r.n):=
  wrapped.then_ (raw_field Data.dst Data.before (by decide:5≤252) 2)

def Data.params (r:Data):Fin 7→ℕ:=NativeBarrierProbeInput.params r.w r.ell r.n 0 0 0 r.i

theorem argumentFields (j:Fin 7):Prints Data.source (fun r=>tally (r.params j)):=by
  fin_cases j
  · exact fixed 1
  · exact fixed 2
  · exact field_n
  · exact constant Data.source []
  · exact constant Data.source []
  · exact constant Data.source []
  · exact fixed 3

def Data.node (r:Data):AlgebraWord r.f r.w r.ell:=NativeDfsProbe.node r.f (r.n+1) r.w r.ell r.i
def Data.arg (r:Data):NativeWords.Word (NativeOrder.Coeff r.f r.ell) r.w:=(NativeWordJet.equiv (AdjoinRoot r.f) r.w r.ell).symm r.node
def Data.payload (r:Data):List Bool:=payloadFile r.f r.hm r.deg r.arg

theorem payload:Prints Data.source Data.payload:=by
  have ask:=Files.frame Data.source (by decide:7≤252) Data.params Data.before argumentFields prepared
  obtain ⟨D,o,F,A,e,clk,solved⟩:=NativeBarrierProbeInput.ordinary
  apply ask.raw clk;intro r
  have ok:r.i<2^(r.n+1):=(dim r.s) ▸ r.fits
  have out:=solved r.w r.ell r.n 0 0 0 r.i r.f r.hm r.deg [] rfl ok
  change _=PermissionJetInverseSource.file r.ell (array r.f r.hm r.deg r.node) r.coeffs at out
  apply out.trans
  change _=PermissionJetInverseSource.file r.ell (array r.f r.hm r.deg ((NativeWordJet.equiv (AdjoinRoot r.f) r.w r.ell) ((NativeWordJet.equiv (AdjoinRoot r.f) r.w r.ell).symm r.node))) r.coeffs
  rw [RingEquiv.apply_symm_apply]
end Paper7.NativeDfsActive.Probe
#print axioms Paper7.NativeDfsActive.Probe.payload
