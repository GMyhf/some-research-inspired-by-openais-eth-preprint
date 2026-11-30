import Paper7.NativeDfsCreationPrecision
import Paper7.NativeDfsRootBaseRing
/-! The original callback and a created packet each determine one
integral table entry. Reducing that fixed value at any current
precision gives exactly the entire word returned by the archive
machine, including every higher jet and extension coordinate. -/
noncomputable section
namespace Paper7.NativeDfsActive.Placed
open Polynomial MainReconstruction NativeOrder NativeWords NativeDfsLeaf NativeFinite PermissionCompanionPolynomial PermissionJetRingRegisters
open scoped Polynomial
variable (f:TruncatedProbeMenu.Base[X]) (hm:f.Monic) {n:ℕ} (deg:f.natDegree=n+1)

def rootIntegral (ell:ℕ) {p:ℕ} (xs:ℕ→FinitePrecision.Word p):Coeff f ell:=
  takeJet ell (JetEntrances.representative (fun i:Fin ell=>((xs i.val).val:AdjoinRoot f)))

theorem root_reduced (w ell:ℕ) {p:ℕ} (xs:ℕ→FinitePrecision.Word p):
    reduceAt f w ell (rootIntegral f ell xs)=RootWord.lift f w ell xs:=by
  change NativeWordJet.equiv (AdjoinRoot f) w ell (reduce _ w (takeJet ell _))=_
  rw [NativeWordJet.reduced_polynomial,RootWord.lift]
  apply congrArg (takeJet ell)
  simp only [JetEntrances.representative,Polynomial.map_sum,Polynomial.map_monomial,map_natCast]

theorem array_injective (w ell:ℕ) (x y:AlgebraWord f w ell)
    (eqn:∀r:Fin ell,∀j:Fin (n+1),array f hm deg x r j=array f hm deg y r j):x=y:=by
  let e:=NativeWordJet.equiv (AdjoinRoot f) w ell
  let b:=twoBasis hm (show 0<f.natDegree by omega) ell
  apply e.symm.injective
  apply coord_injective b w
  funext k;obtain ⟨i,r⟩:=k
  let j:Fin (n+1):=finCongr deg i
  have index_:(finCongr deg).symm j=i:=Equiv.symm_apply_apply _ _
  have value (x:AlgebraWord f w ell):array f hm deg x r j=coord b w (e.symm x) (i,r):=by
    rw [component]
    have h:=NativeWordJet.original_coordinate f hm deg w ell (e.symm x) j r
    change coord (basis f hm deg) w (readJet ell r (e (e.symm x))) j=coord b w (e.symm x) ((finCongr deg).symm j,r) at h
    rwa [e.apply_symm_apply,index_] at h
  exact (value x).symm.trans ((eqn r j).trans (value y))

def birthIntegral {p ell:ℕ} (x:AlgebraWord f p ell):Coeff f ell:=
  (numericOrder hm (by omega) ell).chosen p ((NativeWordJet.equiv (AdjoinRoot f) p ell).symm x)

theorem birth_reduced (w:ℕ) {p ell:ℕ} (x:AlgebraWord f p ell):
    reduceAt f w ell (birthIntegral f hm deg x)=FrozenInput.canonical f hm deg w x:=by
  apply array_injective f hm deg
  intro r j
  have eqn:=creation f hm deg p w ell ((NativeWordJet.equiv (AdjoinRoot f) p ell).symm x) r j
  rwa [RingEquiv.apply_symm_apply] at eqn
end Paper7.NativeDfsActive.Placed
#print axioms Paper7.NativeDfsActive.Placed.root_reduced
#print axioms Paper7.NativeDfsActive.Placed.birth_reduced
