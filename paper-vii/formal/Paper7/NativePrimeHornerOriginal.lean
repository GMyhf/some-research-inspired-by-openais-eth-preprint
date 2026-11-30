import Paper7.NativePrimeHornerFile
import Paper7.NativeIntegerMonomial

/-! The actual full coefficient reply, at original precision M+1,
feeds the physical Horner machine and returns the original contraction. -/
namespace Paper7.NativePrimeHorner
open NativePrimeLogarithm NativeIntegerMonomial

def originalCoefficients (q:ℕ) (prime:q.Prime) (weights:Fin v→(Fin M→Bool)→ℤ) (j:ℕ):ℕ:=
  if h:j<1+v*(q-2) then coefficients q prime weights ⟨j,h⟩ else 0

theorem original_small (q:ℕ) (prime:q.Prime) (weights:Fin v→(Fin M→Bool)→ℤ)
    (j:ℕ) (hj:j<1+v*(q-2)):originalCoefficients q prime weights j<2^(M+1):=by
  rw [originalCoefficients,dif_pos hj]
  exact precision q prime weights ⟨j,hj⟩

theorem original_value (q:ℕ) (prime:q.Prime) (weights:Fin v→(Fin M→Bool)→ℤ):
    polynomial (generator q) (originalCoefficients q prime weights) (1+v*(q-2))%q=
      (contraction weights:ZMod q).val:=by
  letI:Fact q.Prime:=⟨prime⟩
  have cast_:(polynomial (generator q) (originalCoefficients q prime weights) (1+v*(q-2)):ZMod q)=
      ∑j:Fin (1+v*(q-2)),(coefficients q prime weights j:ZMod q)*(generator q:ZMod q)^j.val:=by
    rw [polynomial,Nat.cast_sum,←Fin.sum_univ_eq_sum_range]
    apply Finset.sum_congr rfl
    intro j hj
    rw [originalCoefficients,dif_pos j.isLt,Nat.cast_mul,Nat.cast_pow]
  have same:=congrArg ZMod.val (cast_.trans (NativeIntegerMonomial.evaluate q prime weights))
  simpa only [ZMod.val_natCast] using same

theorem original_file (q:ℕ) (prime:q.Prime) (weights:Fin v→(Fin M→Bool)→ℤ) (w:ℕ):
    file q (1+v*(q-2)) w (originalCoefficients q prime weights)=
      (BitStream.low w (contraction weights:ZMod q).val []).reverse:=by
  rw [file,original_value]

end Paper7.NativePrimeHorner
#print axioms Paper7.NativePrimeHorner.original_value
