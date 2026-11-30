import Paper7.FinitePrecisionHermiteSize

/-! Finite binary height from the source expression itself. The bound
covers truncated convolution and its Horner value over the integers. -/

namespace Paper7.HermiteEmitter
namespace Expr

open Polynomial Finset
open scoped Polynomial BigOperators

def Bounded (A:ℤ) : Expr→Prop
  | .symbol=>True | .value z=>|z|≤A
  | .add p q | .sub p q | .mul p q=>Bounded A p ∧ Bounded A q

variable {A:ℤ} (hA:2≤A)
include hA

theorem two_terms (p q:ℕ) : A^p+A^q≤A^(p+q+1) := by
  have u:1≤A^p:=one_le_pow₀ (by omega)
  have v:1≤A^q:=one_le_pow₀ (by omega)
  rw [pow_succ,pow_add]
  exact (add_le_add (show A^p≤A^p*A^q by nlinarith) (show A^q≤A^p*A^q by nlinarith)).trans
    (by nlinarith [mul_le_mul_of_nonneg_left hA (mul_nonneg (by omega:0≤A^p) (by omega:0≤A^q))])

theorem coefficient_bound (P:Expr) (ok:Bounded A P) (J:ℕ) (hJ:(J:ℤ)≤A) (j:Fin J) :
    |P.poly.coeff j.val|≤A^P.nodes := by
  have apos:0≤A:=by omega
  induction P generalizing j with
  | symbol=>rw [poly,nodes,coeff_X,pow_one];split <;> simp <;> omega
  | value z=>rw [poly,nodes,coeff_C,pow_one];split <;> simp_all [Bounded]
  | add p q ih jh=>rw [poly,nodes,coeff_add];exact (abs_add_le ..).trans ((add_le_add (ih ok.1 j) (jh ok.2 j)).trans (two_terms hA ..))
  | sub p q ih jh=>rw [poly,nodes,coeff_sub];exact (abs_sub ..).trans ((add_le_add (ih ok.1 j) (jh ok.2 j)).trans (two_terms hA ..))
  | mul p q ih jh=>
    rw [poly,nodes,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun u v=>p.poly.coeff u*q.poly.coeff v)]
    calc
      _≤∑u∈range (j.val+1),|p.poly.coeff u*q.poly.coeff (j.val-u)|:=Finset.abs_sum_le_sum_abs ..
      _≤∑_u∈range (j.val+1),A^p.nodes*A^q.nodes:=by
        apply sum_le_sum;intro u hu
        rw [abs_mul];exact mul_le_mul (ih ok.1 ⟨u,(Nat.le_of_lt_succ (mem_range.mp hu)).trans_lt j.isLt⟩)
          (jh ok.2 ⟨j.val-u,(Nat.sub_le ..).trans_lt j.isLt⟩) (abs_nonneg _) (by have:=one_le_pow₀ (show 1≤A by omega) (n:=p.nodes);omega)
      _≤_:=by
        simp only [sum_const,card_range,nsmul_eq_mul,pow_succ,pow_add]
        have e:((j.val+1:ℕ):ℤ)≤A:=(by exact_mod_cast j.isLt:((j.val+1:ℕ):ℤ)≤(J:ℤ))|>.trans hJ
        have h0:0≤A^p.nodes*A^q.nodes:=by positivity
        exact (mul_le_mul_of_nonneg_right e h0).trans_eq (mul_comm ..)

theorem scalar_zero_bound (P:Expr) (ok:Bounded A P) : |P.scalar 0|≤A^P.nodes := by
  rw [scalar_spec,←coeff_zero_eq_eval_zero]
  exact coefficient_bound hA P ok 1 (by omega) 0

theorem unroll_bound (P:Expr) (ok:Bounded A P) (J:ℕ) (hJ:(J:ℤ)≤A) (v:ℤ) (hv:|v|≤A) :
    |unroll (P.dense J) v|≤A^(P.nodes+J+1) := by
  have apos:0≤A:=by omega
  change |∑i∈range J,get (dense J P) i*v^i|≤_
  calc
    _≤∑i∈range J,|get (dense J P) i*v^i|:=Finset.abs_sum_le_sum_abs ..
    _≤∑_i∈range J,A^P.nodes*A^J:=by
      apply sum_le_sum;intro i hi
      rw [abs_mul,abs_pow,get_lt _ (mem_range.mp hi),dense_spec P J ⟨i,mem_range.mp hi⟩]
      exact mul_le_mul (coefficient_bound hA P ok J hJ ⟨i,mem_range.mp hi⟩)
        ((pow_le_pow_left₀ (abs_nonneg _) hv _).trans (pow_le_pow_right₀ (by omega:1≤A) (mem_range.mp hi).le))
        (pow_nonneg (abs_nonneg _) _) (by positivity)
    _≤_:=by
      simp only [sum_const,card_range,nsmul_eq_mul,pow_succ,pow_add]
      exact (mul_le_mul_of_nonneg_right hJ (by positivity)).trans_eq (mul_comm ..)

theorem power_bounded (P:Expr) (hp:Bounded A P) (m:ℕ) : Bounded A (P.power m) := by
  induction m with
  | zero=>change |(1:ℤ)|≤A;simp;omega
  | succ m ih=>exact ⟨ih,hp⟩

theorem product_bounded (m:ℕ) (f:Fin m→Expr) (hf:∀i,Bounded A (f i)) : Bounded A (product m f) := by
  induction m with
  | zero=>change |(1:ℤ)|≤A;simp;omega
  | succ m ih=>exact ⟨hf 0,ih _ (fun i=>hf i.succ)⟩

theorem total_bounded (m:ℕ) (f:Fin m→Expr) (hf:∀i,Bounded A (f i)) : Bounded A (total m f) := by
  induction m with
  | zero=>change |(0:ℤ)|≤A;simp;omega
  | succ m ih=>exact ⟨hf 0,ih _ (fun i=>hf i.succ)⟩

#print axioms coefficient_bound
#print axioms unroll_bound

end Expr
end Paper7.HermiteEmitter
