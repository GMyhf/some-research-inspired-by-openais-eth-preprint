import Paper7.NormalBarrierFieldBridge
import Paper7.NormalBarrierLiteralBasis
import Paper7.NativeDfsExtensionSelected

/-! The quotient isomorphism preserves the literal power coordinates.
Consequently the field sampler and the complete physical root machine
use exactly the same bit file, without a change-of-basis table. -/
noncomputable section
namespace Paper7.NormalBarrier.FieldBridge
open NativeDfsExtension PermissionCoordinateUnramified PermissionCoordinateResidue
open AlgebraCapacity MainReconstruction PermissionJetRingRegisters Polynomial
open scoped Polynomial Classical

local instance (p : Profile) : Fintype (Residue p.f) := finite_ p.f p.monic

theorem basis_repr {R : Type} [CommRing R] (f : R[X]) (hm : f.Monic) {n : ℕ}
    (degree : f.natDegree=n+1) (x : AdjoinRoot f) (i : Fin (n+1)) :
    (PermissionCompanionPolynomial.basis f hm degree).repr x i=quotientCoeff hm i.val x := by
  rw [PermissionCompanionPolynomial.basis,Module.Basis.repr_reindex_apply]
  rfl

theorem constant_coordinate {R : Type} [CommRing R] (x : AlgebraCapacity.Jet R 1) :
    readJet 1 (0:Fin 1) x=jetConstant (by decide:0<1) x := by
  obtain ⟨P,rfl⟩:=AdjoinRoot.mk_surjective x
  change readJet 1 (0:Fin 1) (takeJet 1 P)=_
  rw [read_take]
  simp [jetConstant,AdjoinRoot.lift_mk]

def residueDegree (p : Profile) : (p.f.map red).natDegree=p.n+1 :=
  (p.monic.natDegree_map red).trans p.deg

theorem word_coordinates (p : Profile) (x : NativeWords.Word (AdjoinRoot p.f) 1) (i : Fin p.e) :
    (PermissionCompanionPolynomial.basis (p.f.map red) (p.monic.map red) (residueDegree p)).repr
        (wordMap (reduced p.f) 1 (by decide) (PermissionModulusUnitDifference.two p.f) x) i=
      NativeFinite.coord (PermissionCompanionPolynomial.basis p.f p.monic p.deg) 1 x i := by
  obtain ⟨y,rfl⟩:=Ideal.Quotient.mk_surjective x
  rw [wordMap_mk,NativeFinite.coord_reduce,basis_repr,basis_repr]
  exact NativeOrder.quotient_coord_map red p.monic i.val y

theorem residue_coordinates (p : Profile) (x : Element p 1) (i : Fin p.e) :
    (PermissionCompanionPolynomial.basis (p.f.map red) (p.monic.map red) (residueDegree p)).repr
      (reduce p x) i=coords p x i := by
  change _=array p.f p.monic p.deg x (0:Fin 1).val i.val
  rw [component,constant_coordinate]
  exact word_coordinates p (jetConstant (by decide:0<1) x) i

theorem literal_basis (n : ℕ) : LiteralBasis.basis n=
    PermissionCompanionPolynomial.basis (BinaryModulus.divisor (FieldModulus.coefficients n))
      (BinaryModulus.divisor_monic _) (BinaryModulus.divisor_degree _) := by
  ext i
  rw [LiteralBasis.power,PermissionCompanionPolynomial.powers]

theorem cast_coefficient {R : Type} [CommRing R] {f g : R[X]} (eq_ : f=g)
    (hf : f.Monic) (hg : g.Monic) (x : AdjoinRoot f) (i : ℕ) :
    quotientCoeff hg i (RingEquiv.cast (R:=fun f : R[X]=>AdjoinRoot f) eq_ x)=quotientCoeff hf i x := by
  subst g;rfl

theorem literal_coordinates (n : ℕ) (x : Element (profile n) 1) (i : Fin (n+1)) :
    (LiteralBasis.basis n).repr (literal n x) i=coords (profile n) x i := by
  rw [literal_basis,basis_repr]
  change quotientCoeff (BinaryModulus.divisor_monic _) i.val
    (samePolynomial n (reduce (profile n) x))=_
  rw [samePolynomial,cast_coefficient (FieldModulus.reduction n)
    ((FieldModulus.lifted_monic n).map red)]
  have h:=residue_coordinates (profile n) x i
  rw [basis_repr] at h
  exact h

theorem one_byte (v : ZMod 2) : NativeBinary.encode 1 v=[QuadraticVerifier.SelectedIndex.bitEquiv.symm v] := by
  fin_cases v <;>decide

theorem complete_bytes (n : ℕ) (x : Element (profile n) 1) :
    data (profile n) x=(FieldModulus.encoding n).code (literal n x) := by
  rw [encoded]
  change (List.range (n+1)).flatMap (fun j=>NativeBinary.encode 1 (array _ _ _ x 0 j))=_
  rw [←List.map_coe_finRange,List.flatMap_map]
  change (List.finRange (n+1)).flatMap (fun i=>NativeBinary.encode 1 (coords (profile n) x i))=_
  have each (i : Fin (n+1)) : NativeBinary.encode 1 (coords (profile n) x i)=
      [QuadraticVerifier.SelectedIndex.bitEquiv.symm ((LiteralBasis.basis n).repr (literal n x) i)] := by
    rw [←literal_coordinates,one_byte]
  simp_rw [each]
  rw [←List.map_eq_flatMap]
  change (List.finRange (n+1)).map (fun i=>QuadraticVerifier.SelectedIndex.bitEquiv.symm
    ((BinaryModulus.chart (FieldModulus.coefficients n)).symm (literal n x) i))=
    List.ofFn (fun i=>QuadraticVerifier.SelectedIndex.bitEquiv.symm
    ((BinaryModulus.chart (FieldModulus.coefficients n)).symm (literal n x) i))
  exact List.ofFn_eq_map.symm

end Paper7.NormalBarrier.FieldBridge
#print axioms Paper7.NormalBarrier.FieldBridge.literal_coordinates
#print axioms Paper7.NormalBarrier.FieldBridge.complete_bytes
