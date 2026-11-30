import Paper7.AlgebraNativeScalarFields
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
import Mathlib.RingTheory.Ideal.Nonunits
import Mathlib.RingTheory.Ideal.Quotient.Basic

/-! One integral coefficient ring and one residue field for a
heterogeneous scalar menu. Every monic scalar order embeds in the
integral closure of the odd-localized integers in the same algebraic
closure of Q. Integrality reflects units, so two remains a nonunit.
A maximal ideal containing two supplies the common residue field. -/
noncomputable section
namespace Paper7.NativeScalar
open TruncatedProbeMenu NativeCauchy Polynomial
open scoped BigOperators

instance commonBaseAlgebra : Algebra Base Common :=
  ((algebraMap ℚ Common).comp rationalMap).toAlgebra

theorem base_common_injective : Function.Injective (algebraMap Base Common) :=
  (RingHom.injective (algebraMap ℚ Common)).comp rationalMap_injective

abbrev CommonIntegers := integralClosure Base Common

def inclusion : CommonIntegers →+* Common :=
  (integralClosure Base Common).val.toRingHom

theorem inclusion_injective : Function.Injective inclusion := Subtype.val_injective

theorem base_integers_injective : Function.Injective (algebraMap Base CommonIntegers) := by
  intro x y h
  apply base_common_injective
  exact congrArg inclusion h

instance integerFinite (s : Spec) : Module.Finite Base (Integral s) :=
  s.monic.finite_adjoinRoot

def algebraEmbedding (s : Spec) : Integral s →ₐ[Base] Common where
  toRingHom:=embed s
  commutes' x:=RingHom.congr_fun
    (IsLocalization.ringHom_ext oddDenominators (Subsingleton.elim _ _) :
      (embed s).comp (algebraMap Base (Integral s))=algebraMap Base Common) x

theorem image_integral (s : Spec) (x : Integral s) : IsIntegral Base (embed s x) :=
  IsIntegral.map (algebraEmbedding s) (IsIntegral.of_finite Base x)

def integerMap (s : Spec) : Integral s →ₐ[Base] CommonIntegers :=
  (algebraEmbedding s).codRestrict (integralClosure Base Common) (image_integral s)

theorem inclusion_integerMap (s : Spec) (x : Integral s) :
    inclusion (integerMap s x)=embed s x := rfl

theorem integerMap_injective (s : Spec) : Function.Injective (integerMap s) := by
  intro x y h
  apply embed_injective s
  exact congrArg inclusion h

theorem base_two_nonunit : ¬IsUnit (2 : Base) := by
  intro h
  have two : (2 : ZMod 2)=0 := by decide
  have zero : IsUnit (0 : ZMod 2) := by
    simpa only [map_ofNat,two] using h.map PermissionCoordinateUnramified.red
  exact not_isUnit_zero zero

theorem common_two_nonunit : ¬IsUnit (2 : CommonIntegers) := by
  letI : FaithfulSMul Base CommonIntegers :=
    (faithfulSMul_iff_algebraMap_injective Base CommonIntegers).mpr base_integers_injective
  intro h
  apply base_two_nonunit
  apply (isUnit_map_iff (algebraMap Base CommonIntegers) (2:Base)).mp
  simpa only [map_ofNat] using h

theorem exists_common_residue : ∃I : Ideal CommonIntegers,I.IsMaximal ∧ (2:CommonIntegers)∈I :=
  exists_max_ideal_of_mem_nonunits common_two_nonunit

def residueIdeal : Ideal CommonIntegers := Classical.choose exists_common_residue

instance residueIdeal_maximal : residueIdeal.IsMaximal :=
  (Classical.choose_spec exists_common_residue).1

theorem two_mem_residueIdeal : (2:CommonIntegers)∈residueIdeal :=
  (Classical.choose_spec exists_common_residue).2

abbrev CommonResidue := CommonIntegers ⧸ residueIdeal

instance commonResidueField : Field CommonResidue := Ideal.Quotient.field residueIdeal

def commonReduce : CommonIntegers →+* CommonResidue := Ideal.Quotient.mk residueIdeal

theorem common_residue_two : (2:CommonResidue)=0 := by
  have h : commonReduce (2:CommonIntegers)=0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr two_mem_residueIdeal
  simpa only [map_ofNat] using h

def scalarReduce (s : Spec) : Integral s →+* CommonResidue :=
  commonReduce.comp (integerMap s).toRingHom

theorem common_numeric_sum {I : Type} [Fintype I] (spec : I→Spec)
    (value : (i:I)→Integral (spec i)) :
    inclusion (∑i,integerMap (spec i) (value i))=∑i,embed (spec i) (value i) := by
  change inclusion.toAddMonoidHom (∑i,integerMap (spec i) (value i))=
    ∑i,inclusion.toAddMonoidHom (integerMap (spec i) (value i))
  exact map_sum inclusion.toAddMonoidHom _ _

theorem common_numeric_product {I : Type} [Fintype I] (spec : I→Spec)
    (value : (i:I)→Integral (spec i)) :
    inclusion (∏i,integerMap (spec i) (value i))=∏i,embed (spec i) (value i) := by
  simp only [map_prod,inclusion_integerMap]

end Paper7.NativeScalar
#print axioms Paper7.NativeScalar.base_common_injective
#print axioms Paper7.NativeScalar.image_integral
#print axioms Paper7.NativeScalar.integerMap_injective
#print axioms Paper7.NativeScalar.common_two_nonunit
#print axioms Paper7.NativeScalar.exists_common_residue
#print axioms Paper7.NativeScalar.common_residue_two
#print axioms Paper7.NativeScalar.common_numeric_sum
#print axioms Paper7.NativeScalar.common_numeric_product
