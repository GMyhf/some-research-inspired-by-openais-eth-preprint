import Paper7.NativeDfsExtensionProfile
import Paper7.AlgebraPermissionModulusUnitDifference
import Paper7.AlgebraFrozenOrder
import Paper7.NormalBarrierFieldModulus

/-! At root precision one and jet length one, the actual machine ring
is isomorphic to the residue field of the same lifted modulus. Both
surjectivity and injectivity are proved from the two real quotients. -/
noncomputable section
namespace Paper7.NormalBarrier.FieldBridge
open NativeDfsExtension PermissionCoordinateUnramified PermissionCoordinateResidue
open AlgebraCapacity Polynomial
open scoped Polynomial

local instance (p : Profile) : Fintype (Residue p.f) := finite_ p.f p.monic

def reduce (p : Profile) : Element p 1→+*Residue p.f :=
  jetMap (reduced p.f) (by decide:0<1) (by decide:0<1) (PermissionModulusUnitDifference.two p.f)

theorem two_zero (p : Profile) : (2:Element p 1)=0 := by
  have h:=congrArg (AdjoinRoot.of ((Polynomial.X:(NativeWords.Word (AdjoinRoot p.f) 1)[X])^1))
    (NativeWords.two_zero (AdjoinRoot p.f) 1)
  simpa only [pow_one,map_ofNat,map_zero] using h

theorem injective (p : Profile) : Function.Injective (reduce p) := by
  intro x y eq
  apply sub_eq_zero.mp
  have zero:reduce p (x-y)=0:=by rw [map_sub,eq,sub_self]
  obtain ⟨b,c,h⟩:=jet_kernel (reduced p.f) (by decide:0<1) (by decide:0<1)
    (PermissionModulusUnitDifference.two p.f) (kernel p.f) (x-y) zero
  have v:jetV (NativeWords.Word (AdjoinRoot p.f) 1) 1=0:=by
    simpa only [pow_one] using jetV_pow (NativeWords.Word (AdjoinRoot p.f) 1) 1
  simpa only [two_zero,v,zero_mul,add_zero] using h

theorem surjective (p : Profile) : Function.Surjective (reduce p) := by
  intro x
  obtain ⟨b,hb⟩:=adjoinMap_surjective red red_surj p.f x
  obtain ⟨c,hc⟩:=jetConstant_surjective (R:=NativeWords.Word (AdjoinRoot p.f) 1) (by decide:0<1)
    (NativeWords.reduce (AdjoinRoot p.f) 1 b)
  refine ⟨c,?_⟩
  change wordMap (reduced p.f) 1 (by decide) (PermissionModulusUnitDifference.two p.f) (jetConstant (by decide:0<1) c)=x
  rw [hc,wordMap_mk]
  exact hb

def equiv (p : Profile) : Element p 1≃+*Residue p.f :=
  RingEquiv.ofBijective (reduce p) ⟨injective p,surjective p⟩

def profile (n : ℕ) : Profile :=
  ⟨n,FieldModulus.lifted n,FieldModulus.lifted_monic n,FieldModulus.degree n,FieldModulus.irreducible n⟩

def samePolynomial (n : ℕ) : Residue (FieldModulus.lifted n)≃+*FieldModulus.K n :=
  RingEquiv.cast (R:=fun f : (ZMod 2)[X]=>AdjoinRoot f) (FieldModulus.reduction n)

def literal (n : ℕ) : Element (profile n) 1≃+*FieldModulus.K n :=
  (equiv (profile n)).trans (samePolynomial n)

theorem product (n : ℕ) (x y : Element (profile n) 1) :
    literal n (x*y)=literal n x*literal n y := map_mul (literal n) x y

theorem zero_iff (n : ℕ) (x : Element (profile n) 1) : literal n x=0 ↔ x=0 :=
  map_eq_zero_iff (literal n) (literal n).injective

end Paper7.NormalBarrier.FieldBridge
#print axioms Paper7.NormalBarrier.FieldBridge.literal
#print axioms Paper7.NormalBarrier.FieldBridge.zero_iff
