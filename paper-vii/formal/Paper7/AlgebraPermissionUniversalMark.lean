import Paper7.AlgebraPermissionUniversalPath
import Paper7.AlgebraPermissionUniversalLocal

/-! One degree-two old equality and two opposite ordinary unit clauses
supply the contradiction marker. Its exact signed soft factor may be
removed before either composite modulus is used. -/
namespace Paper7.PermissionUniversalMark
open Finset SourceHost PermissionUniversalSoft PermissionUniversalRight PermissionUniversalDecode
  PermissionUniversalPath
open scoped Classical BigOperators
variable {R:Type} [CommRing R]

def pair:Bool×Bool ≃ (Bool→Bool) where
  toFun x b:=if b then x.2 else x.1
  invFun x:=(x false,x true)
  left_inv _:=rfl
  right_inv x:=funext (fun b=>by cases b <;> rfl)

def mark (z:Bool×Bool→Bool):R:=
  if z (false,false)=z (true,false) ∧ z (false,true)=false ∧ z (true,true)=true then 1 else 0

theorem spin (Q:Matrix Bool Bool R):soft mark Q=(Q.transpose*Q) false true:=by
  let e:= (Equiv.prodCongr pair pair).trans (twoSides Bool).symm
  let f (z:Bool×Bool→Bool):R:=mark z*∏u:Bool,Q (z (u,false)) (z (u,true))
  calc
    _=∑q:(Bool×Bool)×(Bool×Bool),f (e q):=by
      convert (e.sum_comp f).symm using 1
      unfold soft;dsimp only [f];congr 1;ext z;simp
    _=_:=by simp [Fintype.sum_prod_type,Matrix.mul_apply,twoSides,pair,mark,e,f,add_comm,mul_comm]

theorem right_factor (c:R):soft mark (edge c)=2*c*(1-c)*(c^2-c+1):=by
  rw [spin,Matrix.mul_apply,Fintype.sum_bool]
  obtain ⟨a,b,h,j⟩:=entries c
  simp only [Matrix.transpose_apply,a,b,h,j];ring

theorem right_nonzero (a:ℕ):soft (mark (R:=ℤ)) (edge (coeff a))≠0:=by
  rw [right_factor];have e:= (sizes a).1;have pos:=Nat.two_pow_pos (2^a-1)
  have hc:coeff a<0:=by change -(magnitude a:ℤ)<0;omega
  have h1:0<1-coeff a:=by omega
  have h2:0<(coeff a)^2-coeff a+1:=by nlinarith only [hc,sq_nonneg (coeff a)]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by decide) hc.ne) h1.ne') h2.ne'

theorem path_factor (d:ℕ):soft mark (mat^d)= -2*(seq (2*d)).1:=by
  rw [spin,Matrix.transpose_pow]
  have sym:mat.transpose=mat:=by ext a b;cases a <;> cases b <;> simp [Matrix.transpose_apply,PermissionUniversalPath.entries]
  rw [sym];exact marker d

theorem path_nonzero (n:ℕ):soft (mark (R:=ℤ)) (mat^(n+2))≠0:=by
  rw [path_factor]
  have hi:2*(n+2)=(2*n+3)+1:=by omega
  rw [hi];have h:=(grows (2*n+3)).1;have p:0<(5:ℤ)^(2*n+3):=by positivity
  exact mul_ne_zero (by decide) (p.trans_le h).ne'

variable {E J:Type} [Fintype E] [Fintype J]

def combine (W:Weights E R) (A:Weights J R):Weights (E⊕J) R:=fun z=>
  W (fun q=>z (.inl q.1,q.2))*A (fun q=>z (.inr q.1,q.2))

def bits:((E×Bool→Bool)×(J×Bool→Bool)) ≃ ((E⊕J)×Bool→Bool) where
  toFun x q:=q.1.elim (fun e=>x.1 (e,q.2)) (fun j=>x.2 (j,q.2))
  invFun z:=(fun q=>z (.inl q.1,q.2),fun q=>z (.inr q.1,q.2))
  left_inv _:=rfl
  right_inv z:=funext fun q=>by rcases q with ⟨e|j,s⟩ <;> rfl

theorem factors (W:Weights E R) (A:Weights J R) (Q:Matrix Bool Bool R):
    soft (combine W A) Q=soft W Q*soft A Q:=by
  classical
  letI : DecidableEq (E⊕J):=fun _ _=>Classical.propDecidable _
  unfold soft;rw [←bits.sum_comp,Fintype.sum_prod_type,sum_mul]
  apply sum_congr rfl;intro x _;rw [mul_sum];apply sum_congr rfl;intro y _;rw [Fintype.prod_sum_type]
  change W x*A y*((∏e,Q (x (e,false)) (x (e,true)))*(∏j,Q (y (j,false)) (y (j,true))))=_
  ring

theorem dead (W:Weights E R):hard (combine W mark)=0:=by
  rw [←identity,factors,spin];simp

theorem remove (a k p:ℕ) (W:Weights E ℤ) (count:ℕ) (valid:hard W=(count:ℤ))
    (room:count<PermissionUniversalDecode.modulus a)
    (fit:2*((2:ℤ)^k*soft (combine W mark) (edge (coeff a))).natAbs<2^p):
    (((((2:ℤ)^k*soft (combine W mark) (edge (coeff a)):ℤ):FinitePrecision.Word p).valMinAbs/2^k)/
      soft mark (edge (coeff a)))%(PermissionUniversalDecode.modulus a:ℕ)=count:=by
  rw [center _ fit,Int.mul_ediv_cancel_left _ (by positivity:(2:ℤ)^k≠0),factors,Int.mul_ediv_cancel _ (right_nonzero a)]
  have h:=(ZMod.intCast_eq_intCast_iff' _ _ _).mp (recovers_mod W a);rw [valid] at h
  exact h.trans (Int.emod_eq_of_lt (by positivity) (by exact_mod_cast room))

#print axioms spin
#print axioms path_factor
#print axioms dead
#print axioms remove
end Paper7.PermissionUniversalMark
