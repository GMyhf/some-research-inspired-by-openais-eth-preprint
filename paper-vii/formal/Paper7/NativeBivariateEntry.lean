import Paper7.NativeBivariateOriginalPost

namespace Paper7.NativeBivariate
open Polynomial NativeComplexity.IntegerWeightCode
open scoped BigOperators Polynomial

def rowAt (c:Fin e→Fin ell→ℤ) (t i:ℕ):ℤ:=
  if ht:t<ell then if hi:i<e then c ⟨i,hi⟩ ⟨t,ht⟩ else 0 else 0

theorem entry_evaluated (D:ℕ) (c:Fin e→Fin ell→ℤ) (base:ℤ):
    evalDigits (base^D) ((List.range ell).map (fun t=>evalDigits base ((List.range e).map (rowAt c t))))=
      (entry D c).eval base:=by
  simp_rw [NativeSignedRadix.eval_range]
  rw [entry,Polynomial.eval_finset_sum]
  simp_rw [Polynomial.eval_finset_sum,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_pow,
    Polynomial.eval_X,pow_add,pow_mul]
  rw [Finset.sum_comm]
  rw [←Fin.sum_univ_eq_sum_range (fun t=>
    (∑i∈Finset.range e,rowAt c t i*base^i)*(base^D)^t)]
  apply Finset.sum_congr rfl
  intro t _
  rw [←Fin.sum_univ_eq_sum_range (fun i=>rowAt c t i*base^i),Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  simp only [rowAt,dif_pos t.isLt,dif_pos i.isLt,mul_assoc]

theorem entry_degree (D:ℕ) (c:Fin e→Fin ell→ℤ) (de:e≤D) (dl:0<ell) (positive:0<D):
    (entry D c).natDegree<D*ell:=by
  have pos:0<D*ell:=Nat.mul_pos positive dl
  have bound:(entry D c).natDegree≤D*ell-1:=by
    apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
    intro j hj
    have high:D*ell≤j:=by omega
    simp only [entry,Polynomial.finset_sum_coeff]
    apply Finset.sum_eq_zero
    intro i _
    apply Finset.sum_eq_zero
    intro t _
    have bound:i.val+D*t.val<D*ell:=by
      have h:=Nat.mul_le_mul_left D t.isLt
      rw [Nat.mul_succ] at h
      have hi:=i.isLt
      omega
    simp only [Polynomial.coeff_C_mul,Polynomial.coeff_X_pow]
    rw [if_neg (by omega:j≠i.val+D*t.val),mul_zero]
  omega

theorem entry_coefficient (D:ℕ) (c:Fin e→Fin ell→ℤ) (de:e≤D) (positive:0<D) (j:ℕ):
    (entry D c).coeff j=rowAt c (j/D) (j%D):=by
  simp only [entry,Polynomial.finset_sum_coeff,Polynomial.coeff_C_mul,Polynomial.coeff_X_pow,
    mul_ite,mul_one,mul_zero]
  by_cases ti:j/D<ell
  · by_cases ii:j%D<e
    · rw [Finset.sum_eq_single (⟨j%D,ii⟩:Fin e)]
      · rw [Finset.sum_eq_single (⟨j/D,ti⟩:Fin ell)]
        · simp only [Nat.mod_add_div,if_true,rowAt,dif_pos ti,dif_pos ii]
        · intro t _ ht
          rw [if_neg]
          intro eq_
          have h:=congrArg (fun a=>a/D) eq_
          simp only [Nat.add_mul_div_left _ _ positive,Nat.div_eq_of_lt (Nat.mod_lt _ positive),Nat.zero_add] at h
          exact ht (Fin.ext h.symm)
        · simp
      · intro i _ hi
        apply Finset.sum_eq_zero
        intro t _
        rw [if_neg]
        intro eq_
        have h:=congrArg (fun a=>a%D) eq_
        simp only [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (i.isLt.trans_le de)] at h
        exact hi (Fin.ext h.symm)
      · simp
    · rw [show rowAt c (j/D) (j%D)=0 by simp only [rowAt,dif_pos ti,dif_neg ii]]
      apply Finset.sum_eq_zero
      intro i _
      apply Finset.sum_eq_zero
      intro t _
      rw [if_neg]
      intro eq_
      have h:=congrArg (fun a=>a%D) eq_
      simp only [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (i.isLt.trans_le de)] at h
      exact ii (h ▸ i.isLt)
  · rw [show rowAt c (j/D) (j%D)=0 by simp only [rowAt,dif_neg ti]]
    apply Finset.sum_eq_zero
    intro i _
    apply Finset.sum_eq_zero
    intro t _
    rw [if_neg]
    intro eq_
    have h:=congrArg (fun a=>a/D) eq_
    simp only [Nat.add_mul_div_left _ _ positive,Nat.div_eq_of_lt (i.isLt.trans_le de),Nat.zero_add] at h
    exact ti (h ▸ t.isLt)

end Paper7.NativeBivariate
#print axioms Paper7.NativeBivariate.entry_evaluated
#print axioms Paper7.NativeBivariate.entry_coefficient
