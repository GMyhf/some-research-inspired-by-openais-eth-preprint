import Paper7.NativeBivariateD2Original
import Paper7.AlgebraJet

/-! Every reported coefficient is interpreted in the actual mixed quotient
(Z/(2^p))[U]/(f)[V]/(V^ell), on exactly the original graph. -/
noncomputable section
namespace Paper7.NativeBivariateD2
open NativeDfsLeaf NativeDfsLeaf.OwnerFile Polynomial
open CircuitBlocks.Boundary.Monomial.SourceGraph
open scoped BigOperators Polynomial

def Problem.ringNetwork (p:Problem) {S:Type} [CommRing S] (u z:S):NativeNetwork.Net S:=
  fromPorts p.x.g.x p.x.g.y
    (fun i bs=>NativeBivariate.entryAt (p.coeffs (Fin.castAdd p.x.g.H i) bs) u z)
    (fun i bs=>NativeBivariate.entryAt (p.coeffs (Fin.natAdd p.x.g.V i) bs) u z)

theorem ring_contraction (p:Problem) {S:Type} [CommRing S] (u z:S):
    NativeNetwork.contraction (p.ringNetwork u z)=NativeBivariate.value p.coefficients u z:=by
  unfold NativeNetwork.contraction NativeBivariate.value
  apply Finset.sum_congr
  · ext σ;simp only [Finset.mem_univ]
  intro σ _
  apply (mask_product p.x.g.x p.x.g.y
    (fun i bs=>NativeBivariate.entryAt (p.coeffs (Fin.castAdd p.x.g.H i) bs) u z)
    (fun i bs=>NativeBivariate.entryAt (p.coeffs (Fin.natAdd p.x.g.V i) bs) u z) σ).symm.trans
  apply Finset.prod_congr rfl
  intro i _
  have get:=combined_port (problem ⟨p.x.g,3,p.x.source⟩ p.localValue).geom
    (fun i bs=>NativeBivariate.entryAt (p.coeffs i bs) u z) σ i
  rw [actual_port] at get
  exact get

def Problem.basePolynomial (p:Problem):(ZMod (2^p.x.precision))[X]:=
  p.x.f.map (Int.castRingHom _)
abbrev Problem.Coeff (p:Problem):=AdjoinRoot p.basePolynomial
abbrev Problem.Ring (p:Problem):=AlgebraCapacity.Jet p.Coeff p.x.ell
def Problem.uRoot (p:Problem):p.Ring:=
  AdjoinRoot.of ((X:p.Coeff[X])^p.x.ell) (AdjoinRoot.root p.basePolynomial)
def Problem.vRoot (p:Problem):p.Ring:=AlgebraCapacity.jetV p.Coeff p.x.ell

theorem original_relation (p:Problem):aeval p.uRoot p.x.f=0:=by
  have inner:aeval (AdjoinRoot.root p.basePolynomial) p.x.f=0:=by
    rw [AdjoinRoot.aeval_eq_of_algebra]
    change AdjoinRoot.mk p.basePolynomial p.basePolynomial=0
    exact AdjoinRoot.mk_self
  change aeval ((AdjoinRoot.of ((X:p.Coeff[X])^p.x.ell)).toIntAlgHom
    (AdjoinRoot.root p.basePolynomial)) p.x.f=0
  rw [aeval_algHom_apply,inner,map_zero]

theorem original_nilpotence (p:Problem):p.vRoot^p.x.ell=0:=
  AlgebraCapacity.jetV_pow p.Coeff p.x.ell

theorem original_characteristic (p:Problem):(2:p.Ring)^p.x.precision=0:=by
  have base:(2:ZMod (2^p.x.precision))^p.x.precision=0:=by
    simpa only [Nat.cast_pow,Nat.cast_ofNat] using ZMod.natCast_self (2^p.x.precision)
  have inner:=congrArg (AdjoinRoot.of p.basePolynomial) base
  simp only [map_pow,map_ofNat,map_zero] at inner
  have outer:=congrArg (AdjoinRoot.of ((X:p.Coeff[X])^p.x.ell)) inner
  simpa only [map_pow,map_ofNat,map_zero] using outer

theorem coordinates_are_exact (p:Problem):
    NativeNetwork.contraction (p.ringNetwork p.uRoot p.vRoot)=
      ∑t∈Finset.range p.x.ell,∑i:Fin (p.x.n+1),
        (((p.coordinates t i:FinitePrecision.Word p.x.precision).val:ℕ):p.Ring)*p.uRoot^i.val*p.vRoot^t:=by
  rw [ring_contraction]
  exact (original_coordinates p p.uRoot p.vRoot (original_relation p)
    (original_nilpotence p) (original_characteristic p)).symm

end Paper7.NativeBivariateD2
#print axioms Paper7.NativeBivariateD2.ring_contraction
#print axioms Paper7.NativeBivariateD2.coordinates_are_exact
