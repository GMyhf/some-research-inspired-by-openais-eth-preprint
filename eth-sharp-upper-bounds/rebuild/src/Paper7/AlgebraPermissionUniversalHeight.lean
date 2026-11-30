import Paper7.AlgebraPermissionUniversalDecode

/-! The centered-recovery hypothesis follows from the actual number of
hard ends, occupied packets, column spins, and nominal working precision. -/
namespace Paper7.PermissionUniversalHeight
open Finset PermissionUniversalRight PermissionUniversalSoft PermissionUniversalDecode
open scoped Classical BigOperators
variable {U V:Type} [Fintype U] [Fintype V]

theorem kernel_bound (c:ℤ) (a b:Bool):|(kernel c a b)|≤1+|c|:=by
  cases a <;> cases b <;> simp [kernel]
  · exact (abs_sub (1:ℤ) c).trans (by simp)
  · positivity

theorem edge_bound (c:ℤ) (a b:Bool):|(edge c a b)|≤2*(1+|c|)^2:=by
  change |∑s:Bool,kernel c a s*kernel c b s|≤_
  apply (abs_sum_le_sum_abs ..).trans
  have h (s:Bool):|kernel c a s*kernel c b s|≤(1+|c|)^2:=by rw [abs_mul,pow_two];exact mul_le_mul (kernel_bound ..) (kernel_bound ..) (abs_nonneg _) (by positivity)
  simpa using (sum_le_sum (s:=univ) (fun s _=>h s))

theorem ends (c:ℤ) (W:Weights U ℤ) (row:∀z,|W z|≤1):
    |soft W (edge c)|≤2^(3*Fintype.card U)*(1+|c|)^(2*Fintype.card U):=by
  let h:=Fintype.card U
  let B:=2*(1+|c|)^2
  apply (abs_sum_le_sum_abs ..).trans
  have each (z:U×Bool→Bool):|W z*∏e,edge c (z (e,false)) (z (e,true))|≤B^h:=by
    rw [abs_mul,Finset.abs_prod];have h_:=Finset.prod_le_prod (s:=univ) (fun u _=>abs_nonneg (edge c (z (u,false)) (z (u,true)))) (fun u _=>edge_bound c (z (u,false)) (z (u,true)))
    have bb:0≤B^h:=by dsimp [B];positivity
    exact (mul_le_mul (row z) (by simpa [B,h] using h_) (Finset.prod_nonneg (fun _ _=>abs_nonneg _)) zero_le_one).trans_eq (one_mul _)
  have count:=sum_le_sum (s:=univ) (fun z _=>each z)
  calc _≤ _:=count
       _=(2:ℤ)^(h*2)*B^h:=by simp [h,Fintype.card_prod]
       _=_:=by dsimp [B,h];rw [mul_pow,←mul_assoc,←pow_add,←pow_mul];congr 2;ring

theorem signed_height (a k M:ℕ) (W:Weights U ℤ) (row:∀z,|W z|≤1) (columns:2*k≤M)
    (packets:2*Fintype.card U*2^a≤M) (active:0<a) (size:0<M):
    ((2:ℤ)^k*soft W (edge (coeff a))).natAbs<2^(4*M):=by
  let h:=Fintype.card U
  let C:=magnitude a
  have absC:|coeff a|=(C:ℤ):=by simp [coeff,C]
  have mag:1+(C:ℤ)≤(2:ℤ)^(2*2^a):=by exact_mod_cast (sizes a).2
  have base:=ends (coeff a) W row
  rw [absC] at base
  have pow_:=(pow_le_pow_left₀ (show (0:ℤ)≤1+C by positivity) mag (2*h))
  have est:|soft W (edge (coeff a))|≤(2:ℤ)^(3*h+4*h*2^a):=by
    apply base.trans ((mul_le_mul_of_nonneg_left pow_ (by positivity)).trans_eq _)
    rw [←pow_mul,←pow_add];congr 1;ring
  have two:2≤2^a:=Nat.one_lt_two_pow active.ne'
  have ex:k+(3*h+4*h*2^a)<4*M:=by
    change 2*h*2^a≤M at packets
    nlinarith only [columns,packets,size,Nat.mul_le_mul_left h two]
  apply Int.ofNat_lt.mp;rw [Int.natCast_natAbs,abs_mul,abs_of_nonneg (by positivity : (0:ℤ)≤2^k),Int.natCast_pow]
  exact (mul_le_mul_of_nonneg_left est (by positivity)).trans_lt (by rw [←pow_add];exact pow_lt_pow_right₀ (by norm_num) ex)

theorem instance_word (a k M p:ℕ) (W:Weights U ℤ) (row:∀z,|W z|≤1) (columns:2*k≤M)
    (packets:2*Fintype.card U*2^a≤M) (active:0<a) (size:0<M) (precision:8*M<p)
    (count:ℕ) (n:ℕ) (counted:hard W=(count:ℤ)) (vars:count≤2^n) (fit:n+1≤2^a):
    read a k p (((2:ℤ)^k*soft W (edge (coeff a)):ℤ):FinitePrecision.Word p)=count:=by
  have limit:=signed_height a k M W row columns packets active size
  apply signed a k p W count counted
  · dsimp [modulus];have lower:2^n≤magnitude a:=(Nat.pow_le_pow_right (by decide) (by omega:n≤2^a-1)).trans (sizes a).1;omega
  · have room:2^(4*M+1)≤2^p:=Nat.pow_le_pow_right (by decide) (by omega)
    rw [pow_succ] at room;omega

#print axioms ends
#print axioms signed_height
#print axioms instance_word
end Paper7.PermissionUniversalHeight
