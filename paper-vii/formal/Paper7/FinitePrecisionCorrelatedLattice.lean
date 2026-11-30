import Paper7.FinitePrecisionNativeCrossing
import Paper7.CapacityPatterns
import Mathlib.RingTheory.Localization.Module
import Mathlib.RingTheory.Localization.LocalizationLocalization
import Mathlib.LinearAlgebra.Dimension.Free

/-! A common finite free lattice for degree-bounded rational functions
on an arbitrary finite attained message set. Its basis depends only on
that set and the degree, never on a receiver column or an individual gate. -/

namespace Paper7.CorrelatedDegree

open TruncatedProbeMenu NativeCauchy MvPolynomial
open scoped BigOperators

noncomputable instance baseRationalAlgebra : Algebra Base ℚ := rationalMap.toAlgebra

instance baseRationalTower : IsScalarTower ℤ Base ℚ where
  smul_assoc z b q := by
    change rationalMap (z • b)*q=z • (rationalMap b*q)
    simp only [zsmul_eq_mul,map_mul,map_intCast,mul_assoc]

instance baseRationalFraction : IsFractionRing Base ℚ := by
  letI := IsScalarTower.of_algebraMap_eq (R:=ℤ) (S:=Base) (A:=ℚ) (fun z=>by
    rw [eq_intCast,eq_intCast]
    change (z : ℚ)=rationalMap (z : Base)
    exact (map_intCast rationalMap z).symm)
  exact IsFractionRing.isFractionRing_of_isLocalization oddDenominators Base ℚ PromisePrecision.odd_regular

variable {I S : Type} [Fintype I] [Fintype S] (raw : I→S→Base)

noncomputable def evaluate : MvPolynomial I ℚ→ₗ[ℚ](S→ℚ) where
  toFun P s:=eval (fun i=>rationalMap (raw i s)) P
  map_add' P Q:=by funext s;exact map_add _ _ _
  map_smul' q P:=by funext s;simp [MvPolynomial.smul_eq_C_mul]

noncomputable def rationalSpace (D : ℕ) : Submodule ℚ (S→ℚ) :=
  (restrictTotalDegree I ℚ D).map (evaluate raw)

noncomputable def integralMap : (S→Base)→ₗ[Base](S→ℚ) where
  toFun v s:=rationalMap (v s)
  map_add' v u:=by funext s;exact map_add _ _ _
  map_smul' c v:=by funext s;exact map_mul _ _ _

noncomputable def integralSpace (D : ℕ) : Submodule Base (S→Base) :=
  ((rationalSpace raw D).restrictScalars Base).comap integralMap

omit [Fintype I] [Fintype S] in
theorem integral_mem (D : ℕ) (v : S→Base) : v∈integralSpace raw D ↔
    ∃P : MvPolynomial I ℚ,P.totalDegree ≤ D ∧
      ∀s,eval (fun i=>rationalMap (raw i s)) P=rationalMap (v s) := by
  change (∃P,P∈restrictTotalDegree I ℚ D ∧ evaluate raw P=integralMap v) ↔ _
  simp only [mem_restrictTotalDegree]
  exact exists_congr fun P=>and_congr_right fun _=>⟨congrFun,funext⟩

noncomputable def basisSize (D : ℕ) : ℕ := Module.finrank Base (integralSpace raw D)

noncomputable def commonBasis (D : ℕ) : Module.Basis (Fin (basisSize raw D)) Base (integralSpace raw D) :=
  Module.finBasis Base (integralSpace raw D)

noncomputable def inclusion (D : ℕ) : (integralSpace raw D)→ₗ[Base](rationalSpace raw D) where
  toFun v:=⟨integralMap v.val,v.property⟩
  map_add' v u:=by apply Subtype.ext;exact map_add integralMap _ _
  map_smul' c v:=by apply Subtype.ext;exact map_smul integralMap _ _

omit [Fintype I] [Fintype S] in
theorem inclusion_injective (D : ℕ) : Function.Injective (inclusion raw D) := by
  intro x y h
  apply Subtype.ext
  funext s
  apply rationalMap_injective
  exact congrFun (congrArg Subtype.val h) s

theorem common_rank (D : ℕ) : basisSize raw D ≤ (D+Fintype.card I).choose (Fintype.card I) := by
  have hb := (commonBasis raw D).linearIndependent.map' (inclusion raw D)
    (LinearMap.ker_eq_bot.mpr (inclusion_injective raw D))
  have hq := (LinearIndependent.iff_fractionRing Base ℚ).mp hb
  have small : basisSize raw D ≤ Module.finrank ℚ (rationalSpace raw D) := by
    simpa only [Fintype.card_fin] using hq.fintype_card_le_finrank
  exact small.trans ((Submodule.finrank_map_le (evaluate raw) (restrictTotalDegree I ℚ D)).trans_eq
    (CapacityPatterns.finrank_restrictTotalDegree ℚ I D))

noncomputable def generator (D : ℕ) (j : Fin (basisSize raw D)) : S→Base := (commonBasis raw D j).val

omit [Fintype I] in
theorem generator_polynomial (D : ℕ) (j : Fin (basisSize raw D)) :
    ∃P : MvPolynomial I ℚ,P.totalDegree ≤ D ∧
      ∀s,eval (fun i=>rationalMap (raw i s)) P=rationalMap (generator raw D j s) :=
  (integral_mem raw D _).mp (commonBasis raw D j).property

omit [Fintype I] in
theorem common_span (D : ℕ) (v : S→Base) (hv : v∈integralSpace raw D) :
    ∃c : Fin (basisSize raw D)→Base,∀s,v s=∑j,c j*generator raw D j s := by
  let u : integralSpace raw D := ⟨v,hv⟩
  refine ⟨fun j=>(commonBasis raw D).repr u j,?_⟩
  intro s
  have h := congrArg (fun z : integralSpace raw D=>z.val s) ((commonBasis raw D).sum_repr u)
  simpa only [Submodule.coe_sum,Finset.sum_apply,Submodule.coe_smul,Pi.smul_apply,smul_eq_mul,generator] using h.symm

#print axioms common_rank
#print axioms generator_polynomial
#print axioms common_span

end Paper7.CorrelatedDegree
