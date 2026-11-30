import Paper7.AlgebraNativeFiniteOrder
import Paper7.FinitePrecisionCorrelatedLattice
import Paper7.AlgebraPermissionCoordinateUnramified
import Mathlib.Algebra.Polynomial.Eval.Irreducible
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-! The scalar coefficient orders of the original D route. A monic
polynomial whose reduction modulo two is irreducible gives an integral
scalar order, a genuine rational extension field, and an injective map
to one common characteristic-zero field. No truncated jet ring is given
a field structure. Its finite coordinates remain the original power
basis coordinates over the odd-denominator localization. -/
noncomputable section
namespace Paper7.NativeScalar
open TruncatedProbeMenu NativeCauchy NativeShadow NativeNetwork AlgebraCapacity Polynomial
open scoped Polynomial

structure Spec where
  f : Base[X]
  monic : f.Monic
  reduced : Irreducible (f.map (PermissionCoordinateUnramified.red))

abbrev Integral (s : Spec) := AdjoinRoot s.f
abbrev Rational (s : Spec) := AdjoinRoot (s.f.map rationalMap)
abbrev Residue (s : Spec) := AdjoinRoot (s.f.map (PermissionCoordinateUnramified.red))
abbrev Common := AlgebraicClosure ℚ

theorem integral_irreducible (s : Spec) : Irreducible s.f :=
  Polynomial.Monic.irreducible_of_irreducible_map
    (PermissionCoordinateUnramified.red) s.f s.monic s.reduced

theorem rational_irreducible (s : Spec) : Irreducible (s.f.map rationalMap) := by
  letI : IsIntegrallyClosed Base :=
    isIntegrallyClosed_of_isLocalization Base oddDenominators PromisePrecision.odd_regular
  change Irreducible (s.f.map (algebraMap Base ℚ))
  exact (s.monic.irreducible_iff_irreducible_map_fraction_map (K:=ℚ)).mp
    (integral_irreducible s)

instance rational_irreducible_fact (s : Spec) : Fact (Irreducible (s.f.map rationalMap)) :=
  ⟨rational_irreducible s⟩

instance residue_irreducible_fact (s : Spec) :
    Fact (Irreducible (s.f.map (PermissionCoordinateUnramified.red))) := ⟨s.reduced⟩

instance rational_finite (s : Spec) : Module.Finite ℚ (Rational s) :=
  (s.monic.map rationalMap).finite_adjoinRoot

def basis (s : Spec) : Module.Basis (Fin s.f.natDegree) Base (Integral s) :=
  AdjoinRoot.powerBasisAux' s.monic

def toRational (s : Spec) : Integral s →+* Rational s := adjoinMap rationalMap s.f

theorem toRational_injective (s : Spec) : Function.Injective (toRational s) :=
  NativeOrder.adjoinMap_injective rationalMap rationalMap_injective s.monic

def common (s : Spec) : Rational s →ₐ[ℚ] Common := IsAlgClosed.lift

theorem common_injective (s : Spec) : Function.Injective (common s) :=
  (common s).injective

def embed (s : Spec) : Integral s →+* Common :=
  (common s).toRingHom.comp (toRational s)

theorem embed_injective (s : Spec) : Function.Injective (embed s) :=
  (common_injective s).comp (toRational_injective s)

def residue (s : Spec) : Integral s →+* Residue s :=
  adjoinMap (PermissionCoordinateUnramified.red) s.f

theorem residue_two (s : Spec) : (2 : Residue s)=0 := by
  have two : (2 : ZMod 2)=0 := by decide
  have h:=congrArg (AdjoinRoot.of (s.f.map (PermissionCoordinateUnramified.red))) two
  simpa only [map_ofNat,map_zero] using h

def scalarOrder (s : Spec) : NativeShadow.Order (Integral s) (Integral s) Common :=
  NativeShadow.orderOfBasis (basis s) (RingHom.id _) (embed s)
    (IsLocalization.ringHom_ext oddDenominators (Subsingleton.elim _ _))

theorem words {s : Spec} {H p : ℕ} {N : Net (Integral s)}
    (T : Run (scalarOrder s) H p N) :
    Run.legalWords (basis s) T (p+1) ∧
    Run.words (basis s) T (p+1)=NativeWords.reduce (Integral s) (p+1) (contraction N) :=
  Run.words_root (basis s) (embed_injective s) T

theorem coordinates {s : Spec} {H p : ℕ} {N : Net (Integral s)}
    (T : Run (scalarOrder s) H p N) (i : Fin s.f.natDegree) :
    NativeFinite.coord (basis s) (p+1) (Run.words (basis s) T (p+1)) i=
      TruncatedProbeMenu.reduce (p+1) ((basis s).repr (contraction N) i) := by
  rw [(words T).2,NativeFinite.coord_reduce]

theorem natural_value (s : Spec) (n : ℕ) : embed s (n : Integral s)=(n : Common) :=
  map_natCast (embed s) n

end Paper7.NativeScalar
#print axioms Paper7.NativeScalar.integral_irreducible
#print axioms Paper7.NativeScalar.rational_irreducible
#print axioms Paper7.NativeScalar.toRational_injective
#print axioms Paper7.NativeScalar.common_injective
#print axioms Paper7.NativeScalar.embed_injective
#print axioms Paper7.NativeScalar.residue_two
#print axioms Paper7.NativeScalar.words
#print axioms Paper7.NativeScalar.coordinates
#print axioms Paper7.NativeScalar.natural_value
