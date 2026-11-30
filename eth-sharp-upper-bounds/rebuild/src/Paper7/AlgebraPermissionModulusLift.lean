import Paper7.AlgebraPermissionModulusOriginal
import Paper7.AlgebraPermissionCoordinateUnramified

/-! The printed binary modulus has a monic coefficientwise 0/1 lift
in the original odd localization. Its true reduction is exactly the
selected irreducible, hence no defining polynomial is advice. -/
namespace Paper7.PermissionModulusLift
open Polynomial PermissionModulusWords PermissionModulusOriginal PermissionModulusSchedule TruncatedProbeMenu
  QuadraticVerifier.RankReduction.Tape NormalBarrier.BinaryModulus
open scoped Polynomial BigOperators
def scalar (b:Bool):Base:=if b then 1 else 0
noncomputable def low (s:ℕ):Base[X]:=∑i:Fin (PermissionModulusSchedule.degree s),C (scalar ((number s).testBit i.val))*X^i.val
noncomputable def lifted (s:ℕ):Base[X]:=X^(PermissionModulusSchedule.degree s)+low s
theorem low_degree (s:ℕ):(low s).degree<PermissionModulusSchedule.degree s:=degree_sum_fin_lt _
theorem monic (s:ℕ):(lifted s).Monic:=monic_X_pow_add (low_degree s)
theorem natDegree (s:ℕ):(lifted s).natDegree=PermissionModulusSchedule.degree s:=by
  have h:(low s).degree<(X^(PermissionModulusSchedule.degree s):Base[X]).degree:=by simpa only [degree_X_pow] using low_degree s
  rw [lifted,natDegree_add_eq_left_of_degree_lt h,natDegree_X_pow]
theorem reduce_scalar (b:Bool):PermissionCoordinateUnramified.red (scalar b)=PermissionModulusWords.scalar b:=by
  cases b <;> simp [scalar,PermissionModulusWords.scalar]
theorem reduction (s:ℕ):(lifted s).map PermissionCoordinateUnramified.red=original s:=by
  rw [lifted,Polynomial.map_add,Polynomial.map_pow,Polynomial.map_X,original,PermissionModulusWords.monic_eq]
  congr 1;unfold low PermissionModulusWords.plain fromFn
  rw [Polynomial.map_sum]
  apply Finset.sum_congr rfl;intro i _
  simp only [C_mul_X_pow_eq_monomial,Polynomial.map_monomial,reduce_scalar,mask]
theorem irreducible (s:ℕ):Irreducible ((lifted s).map PermissionCoordinateUnramified.red):=by rw [reduction];exact PermissionModulusOriginal.irreducible s
theorem low_coeff (s i:ℕ) (hi:i<PermissionModulusSchedule.degree s):(low s).coeff i=scalar ((number s).testBit i):=by
  rw [low,finset_sum_coeff,Finset.sum_eq_single (⟨i,hi⟩:Fin (PermissionModulusSchedule.degree s))]
  · rw [coeff_C_mul_X_pow];simp
  · intro j _ ne;rw [coeff_C_mul_X_pow,if_neg (by intro eq;exact ne (Fin.ext eq.symm))]
  · intro bad;exact (bad (Finset.mem_univ _)).elim
theorem coeff (s k:ℕ):(lifted s).coeff k=scalar (bit ((original s).coeff k)):=by
  rw [original,←PermissionModulusFactor.monic_bit,lifted,coeff_add,coeff_X_pow]
  unfold PermissionModulusFactor.targetBit PermissionModulusFactor.digit
  by_cases low':k<PermissionModulusSchedule.degree s
  · rw [if_neg low'.ne,if_pos low',low_coeff _ _ low',zero_add,if_neg low'.ne]
  · have zero:(low s).coeff k=0:=((degree_lt_iff_coeff_zero (low s) (PermissionModulusSchedule.degree s)).mp (low_degree s)) k (Nat.le_of_not_gt low')
    rw [zero,add_zero];by_cases eq:k=PermissionModulusSchedule.degree s <;> simp [eq,low',scalar]
#print axioms reduction
#print axioms coeff
end Paper7.PermissionModulusLift
