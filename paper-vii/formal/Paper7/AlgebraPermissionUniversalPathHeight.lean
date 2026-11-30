import Paper7.AlgebraPermissionUniversalPath
import Paper7.AlgebraPermissionUniversalHeight

/-! Size of the integer left after removing the explicitly odd padding
weights of the physical fixed-minus-one layouts. -/
namespace Paper7.PermissionUniversalPathHeight
open Finset PermissionUniversalPath PermissionUniversalSoft
open scoped Classical BigOperators
variable {E:Type} [Fintype E]

theorem entry (i j:Bool):|mat i j|≤5:=by
  cases i <;> cases j <;> simp [PermissionUniversalPath.entries]

theorem power_bound (d:ℕ) (i j:Bool):|(mat^(d+1)) i j|≤2^d*5^(d+1):=by
  induction d generalizing i j with
  | zero=>simpa using entry i j
  | succ d ih=>
    rw [pow_succ mat (d+1),Matrix.mul_apply,Fintype.sum_bool]
    apply (abs_add_le ..).trans
    have h (s:Bool):|(mat^(d+1)) i s*mat s j|≤(2^d*5^(d+1))*5:=by
      rw [abs_mul];exact mul_le_mul (ih i s) (entry s j) (abs_nonneg _) (by positivity)
    apply (add_le_add (h true) (h false)).trans_eq
    rw [pow_succ 2 d,pow_succ 5 (d+1)];ring

theorem core (d:ℕ) (W:Weights E ℤ) (row:∀z,|W z|≤1):
    |soft W (mat^(d+1))|≤2^(2*((d+1)*Fintype.card E))*5^((d+1)*Fintype.card E):=by
  let h:=Fintype.card E
  let B:ℤ:=2^d*5^(d+1)
  have term (z:E×Bool→Bool):|W z*∏e,(mat^(d+1)) (z (e,false)) (z (e,true))|≤B^h:=by
    rw [abs_mul,abs_prod]
    have pr:=prod_le_prod (s:=univ) (fun e _=>abs_nonneg ((mat^(d+1)) (z (e,false)) (z (e,true)))) (fun e _=>power_bound d (z (e,false)) (z (e,true)))
    apply (mul_le_mul (row z) (by simpa only [prod_const,card_univ] using pr) (prod_nonneg (fun _ _=>abs_nonneg _)) zero_le_one).trans_eq
    simp [h,B]
  calc
    _≤_:= (abs_sum_le_sum_abs ..).trans (sum_le_sum (s:=univ) (fun z _=>term z))
    _=(2:ℤ)^(h*2)*B^h:=by simp [h,Fintype.card_prod]
    _=(2:ℤ)^(h*2+d*h)*5^((d+1)*h):=by dsimp [B];rw [mul_pow,←pow_mul,←pow_mul,←mul_assoc,←pow_add]
    _≤_:=by apply mul_le_mul_of_nonneg_right _ (by positivity);apply pow_le_pow_right₀ (by norm_num);dsimp [h];nlinarith

theorem fits (d k M p:ℕ) (W:Weights E ℤ) (row:∀z,|W z|≤1) (columns:2*k≤M)
    (ports:2*((d+1)*Fintype.card E)≤M) (size:0<M) (width:8*M<p):
    2*((2:ℤ)^k*soft W (mat^(d+1))).natAbs<2^p:=by
  let J:=(d+1)*Fintype.card E
  have est:=core d W row
  have b:(5:ℤ)^J≤(2^3)^J:=pow_le_pow_left₀ (by norm_num) (by norm_num) _
  have a:|soft W (mat^(d+1))|≤(2:ℤ)^(5*J):=by
    apply est.trans ((mul_le_mul_of_nonneg_left b (by positivity)).trans_eq _)
    rw [←pow_mul,←pow_add];congr 1;ring
  have ex:1+k+5*J<p:=by change 2*J≤M at ports;omega
  apply Int.ofNat_lt.mp
  simp only [Nat.cast_mul,Nat.cast_ofNat,Int.natCast_natAbs,abs_mul,abs_of_nonneg (by positivity:(0:ℤ)≤2^k),Nat.cast_pow]
  calc (2:ℤ)*(2^k*|soft W (mat^(d+1))|)≤2*(2^k*2^(5*J)):=by gcongr
       _=2^(1+k+5*J):=by rw [pow_add,pow_add,pow_one];ring
       _<_:=pow_lt_pow_right₀ (by norm_num) ex

#print axioms power_bound
#print axioms core
#print axioms fits
end Paper7.PermissionUniversalPathHeight
