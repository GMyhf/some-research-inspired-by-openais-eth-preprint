import Paper7.NativeBarrierProbeQuery

/-! Read the original monic coefficients from the same source file;
no new coefficient table is added to an interpolation request. -/
noncomputable section
namespace Paper7.NativeBarrierProbes
open NativeBinary NativeDfsControl.Files FinitePrecision PermissionJetRingRegisters
open PermissionCoordinateInput PermissionCompanionPolynomial Polynomial
open WordSimulation.MultiTape CounterCode.Stmt.Emitter CircuitLanguages ReductionLanguages

namespace Data
def coefficients (a:Data):List Bool:=words a.w (a.n+1)
  (fun i=>if hi:i<a.n+1 then TruncatedProbeMenu.reduce a.w (coeffs a.f ⟨i,hi⟩) else 0)

theorem fields (j:Fin 6):Prints context_ (fun a=>tally (a.dimensions j)):=by
  have all_:=copy context_
  fin_cases j
  · exact all_.first
  · exact all_.second.first
  · exact all_.second.second.first
  · exact all_.second.second.second.first
  · exact all_.second.second.second.second.first
  · exact all_.second.second.second.second.second.first

def coefficientAt:Term 6:=((Term.constant 2).times (.var 3)).plus
  (NativeJetStore.sizeT (.var 0) (.var 1) ((Term.var 2).plus (.constant 1)))
def coefficientSize:Term 6:=(Term.var 0).times ((Term.var 2).plus (.constant 1))

theorem coefficient_view (a:Data):
    view (memory a.payload) (coefficientAt.eval a.dimensions) (coefficientSize.eval a.dimensions)=a.coefficients:=by
  let bs:=NativeBarrierSource.switches a.switch
  let xs:=xBlock a.w a.ell (a.n+1) (array a.f a.monic a.degree (0:AlgebraWord a.f a.w a.ell))
  let ys:=a.coefficients
  let m:=memory a.payload
  have input:view m 0 (bs++(xs++ys)).length=bs++(xs++ys):=memory_view a.payload
  obtain ⟨_,tail⟩:=view_split m 0 bs (xs++ys) input
  obtain ⟨_,coeff⟩:=view_split m (0+bs.length) xs ys tail
  have b:bs.length=2*a.h:=NativeBarrierSource.switches_length _
  have x:xs.length=NativeJetStore.size a.w a.ell (a.n+1):=(bytes ..).trans (Nat.mul_comm ..)
  have y:ys.length=a.w*(a.n+1):=(bytes ..).trans (Nat.mul_comm ..)
  have at_ : coefficientAt.eval a.dimensions=2*a.h+NativeJetStore.size a.w a.ell (a.n+1):=by
    change ((Term.constant (k:=6) 2).times (.var 3)).eval a.dimensions+
      ((Term.var 0).times ((Term.var 1).times ((Term.var 2).plus (.constant 1)))).eval a.dimensions=_
    simp only [Term.times_value]
    rfl
  have size:coefficientSize.eval a.dimensions=a.w*(a.n+1):=by rw [coefficientSize,Term.times_value];rfl
  rw [at_,size]
  simpa only [b,x,y,Nat.zero_add] using coeff

theorem coefficients_file:Prints context_ coefficients:=by
  obtain ⟨D,o,F,C,d,time,run_⟩:=PermissionExposedSliceFile.ordinary (.empty:Family 6)
    (by decide:6≤252) coefficientAt coefficientSize
  have payload_:Prints context_ payload:=(copy context_).second.second.second.second.second.second
  have request:=frame context_ (by decide:6≤252) dimensions payload fields payload_
  apply request.raw time
  intro a
  exact (run_ a.dimensions a.payload).trans (coefficient_view a)

end Data
end Paper7.NativeBarrierProbes
#print axioms Paper7.NativeBarrierProbes.Data.coefficients_file
