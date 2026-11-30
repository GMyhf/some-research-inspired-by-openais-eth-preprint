import Paper7.FinitePrecisionDenseTrace

/-! The integer dense tests actually satisfy the normalized modular
product and unit-total promises at every working width. -/

namespace Paper7.ProductContraction

open FinitePrecision
open scoped BigOperators

variable {J A : Type} [Fintype J] [Fintype A] [DecidableEq J] [DecidableEq A]

theorem dense_word_promise (ρ : J→A) (r : ℕ) :
    ProductTable (fun z=>(dense ρ z : Word r)) ∧ IsUnit (total (fun z=>(dense ρ z : Word r))) := by
  refine ⟨?_,?_⟩
  · obtain ⟨c,f,h⟩ := dense_product ρ
    exact ⟨(c:Word r),fun i a=>(f i a:Word r),fun z=>by simp [h z]⟩
  · let s := total (dense ρ)
    have hs : Odd s := by
      rw [show s=total (dense ρ) from rfl,dense_total]
      exact (show Odd ((2:ℤ)*Fintype.card A+1) from ⟨Fintype.card A,rfl⟩).pow
    have hr : ((s*geometric (1-s) r:ℤ):Word r)=1 := by
      rw [←Int.cast_one (R:=Word r),ZMod.intCast_eq_intCast_iff]
      simpa only [Nat.cast_pow,Nat.cast_ofNat] using inverse_at_precision s hs r
    have ht : total (fun z=>(dense ρ z:Word r))=(s:Word r) := by simp [s,total]
    rw [ht]
    exact isUnit_of_mul_eq_one _ _ (by simpa only [Int.cast_mul] using hr)

#print axioms dense_word_promise

end Paper7.ProductContraction
