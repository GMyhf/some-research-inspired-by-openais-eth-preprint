import Paper7.AlgebraPermissionPhysicalConcentration

/-! Conditional second moment from independence of the actual block
marks. Two distinct centered mark factors integrate to zero. -/
namespace Paper7.PermissionMenuVariance
open Finset PermissionExponentialMean PermissionMarkMoment PermissionJointMoment
open scoped Classical BigOperators

variable {k:ℕ} {O:Type} [Fintype O] (p v:Fin k→O→ℝ)
  (pos:∀i x,0≤p i x)(mass:∀i,∑x,p i x=1)(bound:∀i x,|v i x|≤1)

theorem cross (i j:Fin k)(ne:i≠j)(g:Fin k→O→ℝ)(centered:∀z,PermissionExponentialMean.expect (p z) (g z)=0):
    PermissionExponentialMean.expect (weight p) (fun s=>g i (s i)*g j (s j))=0:=by
  let A (t:Fin k)(x:O):=p t x*((if t=i then g t x else 1)*(if t=j then g t x else 1))
  have combine(s:Fin k→O): (∏t,A t (s t))=weight p s*(g i (s i)*g j (s j)):=by
    simp only [A,weight,prod_mul_distrib]
    simp
  have vanish:∑x,A i x=0:=by simpa only [A,if_pos rfl,if_neg ne,mul_one,PermissionExponentialMean.expect] using centered i
  unfold PermissionExponentialMean.expect;simp_rw [←combine];rw [←Fintype.prod_sum]
  exact prod_eq_zero (mem_univ i) vanish

include mass in
theorem mean_zero (i:Fin k):PermissionExponentialMean.expect (p i) (fun x=>v i x-PermissionExponentialMean.expect (p i) (v i))=0:=by
  unfold PermissionExponentialMean.expect;simp only [mul_sub,sum_sub_distrib,←sum_mul,mass,one_mul,sub_self]

include pos mass bound in
theorem one (i:Fin k):PermissionExponentialMean.expect (p i) (fun x=>(v i x-PermissionExponentialMean.expect (p i) (v i))^2)≤1:=by
  let m:=PermissionExponentialMean.expect (p i) (v i)
  have form(x:O):p i x*(v i x-m)^2=p i x*(v i x)^2-(2*m)*(p i x*v i x)+p i x*m^2:=by ring
  have cap:∑ x,p i x*(v i x)^2≤1:=by
    calc
      _≤∑x,p i x*1:=sum_le_sum (fun x _=>mul_le_mul_of_nonneg_left (by
        have h:|v i x|^2≤(1:ℝ)^2:=(sq_le_sq₀ (abs_nonneg _) zero_le_one).mpr (bound i x)
        simpa using h) (pos i x))
      _=1:=by simpa using mass i
  change (∑x,p i x*(v i x-m)^2)≤_
  simp_rw [form];rw [sum_add_distrib,sum_sub_distrib,←mul_sum,←sum_mul,mass,one_mul]
  change _-2*m*m+m^2≤_;nlinarith only [cap,sq_nonneg m]

include pos mass bound in
theorem conditional:PermissionExponentialMean.expect (weight p) (fun s=>(value v s-means p v)^2)≤k:=by
  let g(i:Fin k)(x:O):=v i x-PermissionExponentialMean.expect (p i) (v i)
  have zero(i:Fin k):PermissionExponentialMean.expect (p i) (g i)=0:=mean_zero p v mass i
  have diag(i j:Fin k):PermissionExponentialMean.expect (weight p) (fun s=>g i (s i)*g j (s j))≤(if i=j then 1 else 0):=by
    by_cases eq:i=j
    · subst j;rw [if_pos rfl];simp_rw [←pow_two]
      exact (single p (fun a o=>(g a o)^2) mass i).le.trans (one p v pos mass bound i)
    · rw [if_neg eq,cross p i j eq g zero]
  have form(s:Fin k→O):(value v s-means p v)^2=∑i,∑j,g i (s i)*g j (s j):=by
    rw [value,means,←sum_sub_distrib,pow_two,sum_mul];simp_rw [mul_sum];rfl
  unfold PermissionExponentialMean.expect;simp_rw [form,mul_sum];rw [sum_comm]
  calc
    _=∑i,∑j,PermissionExponentialMean.expect (weight p) (fun s=>g i (s i)*g j (s j)):=sum_congr rfl (fun i _=>sum_comm)
    _≤∑i:Fin k,∑j:Fin k,if i=j then (1:ℝ) else 0:=sum_le_sum (fun i _=>sum_le_sum (fun j _=>diag i j))
    _=(k:ℝ):=by simp

#print axioms conditional
end Paper7.PermissionMenuVariance
