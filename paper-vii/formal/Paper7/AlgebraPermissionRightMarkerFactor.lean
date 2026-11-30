import Paper7.AlgebraPermissionWordExpression
import Paper7.AlgebraPermissionUniversalMark

/-! Compute the signed two-opposite-singleton marker from the actual
Pascal modulus q. Writing P=(q-1)q, the factor is -2P(P+1). -/
namespace Paper7.PermissionRightMarkerFactor
open PermissionWordExpression PermissionUniversalRight PermissionUniversalSoft PermissionUniversalDecode
def q:E Bool:=.input false
def one:E Bool:=.input true
def part:E Bool:=.gate .mul (.gate .sub q one) q
def negative:E Bool:=.gate .sub (.gate .sub one one) (.gate .add one one)
def expr:E Bool:=.gate .mul (.gate .mul negative part) (.gate .add part one)
noncomputable def marker (a:ℕ):ℤ:=soft PermissionUniversalMark.mark (edge (coeff a))

theorem identity (a:ℕ):marker a= -2*((magnitude a:ℤ)*(magnitude a+1))*((magnitude a:ℤ)*(magnitude a+1)+1):=by
  rw [marker,PermissionUniversalMark.right_factor,coeff];ring
theorem nonzero_ (a:ℕ):marker a≠0:=PermissionUniversalMark.right_nonzero a

theorem result {R:Type} [CommRing R] (qv:R):
    expr.eval (fun i=>if i then 1 else qv)= -2*((qv-1)*qv)*((qv-1)*qv+1):=by
  simp only [expr,negative,part,one,q,E.eval,Op.eval,Bool.false_eq_true,if_false,if_true];ring

theorem bounds (a:ℕ):(marker a).natAbs≤2^(8*(2^a)+1):=by
  let c:=magnitude a;let P:=c*(c+1)
  have h:(marker a).natAbs=2*P*(P+1):=by
    have z:marker a= -((2*P*(P+1):ℕ):ℤ):=by
      rw [identity];simp only [P,c,Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat];ring
    rw [z,Int.natAbs_neg,Int.natAbs_natCast]
  rw [h];have L:= (sizes a).2
  have u:P≤(c+1)^2:=by dsimp only [P];nlinarith
  have v:P+1≤(c+1)^2:=by dsimp only [P];nlinarith
  have b:c+1≤2^(2*2^a):=by simpa only [c,Nat.add_comm 1] using L
  have b':(c+1)^4≤(2^(2*2^a))^4:=Nat.pow_le_pow_left b _
  calc 2*P*(P+1)≤2*(c+1)^2*(c+1)^2:=Nat.mul_le_mul (Nat.mul_le_mul_left 2 u) v
       _=2*(c+1)^4:=by ring
       _≤2*(2^(2*2^a))^4:=Nat.mul_le_mul_left 2 b'
       _=2^(8*2^a+1):=by rw [←pow_mul,show 2*2^a*4=8*2^a by ring,pow_succ];exact Nat.mul_comm ..

theorem mapped {R:Type} [CommRing R] (a:ℕ):
    expr.eval (fun i=>if i then 1 else (modulus a:R))=(marker a:R):=by
  rw [result,identity,modulus];push_cast;ring

#print axioms bounds
#print axioms mapped
end Paper7.PermissionRightMarkerFactor
