import Paper7.NativeDfsPlacedFrozen
import Paper7.NativeDfsFrozenFile
import Paper7.NativeWordJetCoordinates
import Paper7.AlgebraNativeFiniteOrder
/-! The immutable integral representative chosen by the original
numeric recursion has exactly the word zero-extended by the physical
creation record, at every later working precision. The statement
compares all U and V coordinates simultaneously. -/
noncomputable section
namespace Paper7.NativeDfsActive.Placed
open Polynomial NativeWords NativeFinite NativeOrder NativeDfsLeaf PermissionJetRingRegisters PermissionCompanionPolynomial
open scoped Polynomial
variable (f:TruncatedProbeMenu.Base[X]) (hm:f.Monic) {n:ℕ} (deg:f.natDegree=n+1)

def reduceAt (w ell:ℕ):Coeff f ell→+*AlgebraWord f w ell:=
  (NativeWordJet.equiv (AdjoinRoot f) w ell).toRingHom.comp (NativeWords.reduce (Coeff f ell) w)

theorem coords (w ell:ℕ) (a:Coeff f ell) (r:Fin ell) (j:Fin (n+1)):
    array f hm deg (reduceAt f w ell a) r j=TruncatedProbeMenu.reduce w
      ((twoBasis hm (by omega) ell).repr a ((finCongr deg).symm j,r)):=by
  rw [component,reduceAt,RingHom.comp_apply]
  exact (NativeWordJet.original_coordinate f hm deg w ell _ j r).trans (coord_reduce ..)

theorem creation (p w ell:ℕ) (x:NativeWords.Word (Coeff f ell) p) (r:Fin ell) (j:Fin (n+1)):
    array f hm deg (reduceAt f w ell ((numericOrder hm (by omega) ell).chosen p x)) r j=
      array f hm deg (FrozenInput.canonical f hm deg w (NativeWordJet.equiv (AdjoinRoot f) p ell x)) r j:=by
  let b:=twoBasis hm (show 0<f.natDegree by omega) ell
  change array f hm deg (reduceAt f w ell (least b p x)) r j=_
  rw [coords,FrozenInput.coordinate,component]
  have q:=NativeWordJet.original_coordinate f hm deg p ell x j r
  change coord (basis f hm deg) p (MainReconstruction.readJet ell r ((NativeWordJet.equiv _ p ell) x)) j=
    coord b p x ((finCongr deg).symm j,r) at q
  rw [q]
  change TruncatedProbeMenu.reduce w (b.repr (least b p x) ((finCongr deg).symm j,r))=_
  rw [least_coords,map_natCast];rfl

theorem probe_value (w ell e j:ℕ) (bound:j<2^e):
    reduceAt f w ell (NativeDfsProbe.Integral.liftPoint f ell e j)=NativeDfsProbe.node f e w ell j:=by
  have index_:(⟨j%2^e,Nat.mod_lt _ (Nat.two_pow_pos _)⟩:Fin (2^e))=⟨j,bound⟩:=Fin.ext (Nat.mod_eq_of_lt bound)
  rw [NativeDfsProbe.node,index_]
  let v:=PermissionModulusPoints.point f e j
  change NativeWordJet.equiv (AdjoinRoot f) w ell (NativeWords.reduce (Coeff f ell) w (MainReconstruction.takeJet ell (C v)))=_
  rw [NativeWordJet.reduced_polynomial,Polynomial.map_C]
  rfl

end Paper7.NativeDfsActive.Placed
#print axioms Paper7.NativeDfsActive.Placed.creation
#print axioms Paper7.NativeDfsActive.Placed.probe_value
