import Paper7.AlgebraPermissionTransferFourPower
import Paper7.AlgebraPermissionUniversalPathRead

/-! Two fixed integer companion matrices generate the Lucas recurrence
and the inverses of the public odd padding integers at the actual word
width. Their entries have the explicit signed bounds used below. -/
namespace Paper7.PermissionLucasCoefficients
open FinitePrecision PermissionTransferCompute PermissionTransferFourPower PermissionUniversalPath

def companion:Four:=⟨6,-1,1,0⟩
def triangular (a:ℤ):Four:=⟨1-a,1,0,1⟩

theorem lucas (d:ℕ):
    (PermissionTransferFourPower.power eye companion d).c=(seq d).1 ∧
    (PermissionTransferFourPower.power eye companion d).d= -(seq d).2:=by
  induction d with
  | zero=>decide
  | succ d ih=>
    let t:=PermissionTransferFourPower.power eye companion d
    change t.c*6+t.d*1=6*(seq d).1-(seq d).2 ∧ t.c*(-1)+t.d*0= -(seq d).1
    change t.c=_ ∧ t.d=_ at ih
    rw [ih.1,ih.2];constructor <;> ring

theorem height (d:ℕ):|(seq d).1|≤(7:ℤ)^d ∧ |(seq d).2|≤(7:ℤ)^d:=by
  induction d with
  | zero=>decide
  | succ d ih=>
    simp only [seq,pow_succ]
    constructor
    · calc |6*(seq d).1-(seq d).2|≤|6*(seq d).1|+|-(seq d).2|:=abs_add_le .. 
           _≤7^d*7:=by rw [abs_mul,abs_neg];norm_num;linarith [ih.1,ih.2]
    · linarith [ih.1,show (0:ℤ)≤7^d by positivity]

theorem power_two_bound (d:ℕ):|(seq d).1|≤(2:ℤ)^(3*d) ∧ |(seq d).2|≤(2:ℤ)^(3*d):=by
  have small:(7:ℤ)^d≤(2^3)^d:=pow_le_pow_left₀ (by norm_num) (by norm_num) d
  rw [←pow_mul] at small
  exact ⟨(height d).1.trans small,(height d).2.trans small⟩

theorem geometric (a:ℤ) (r:ℕ):
    (PermissionTransferFourPower.power eye (triangular a) r).a=(1-a)^r ∧
    (PermissionTransferFourPower.power eye (triangular a) r).a+
      a*(PermissionTransferFourPower.power eye (triangular a) r).b=1:=by
  induction r with
  | zero=>simp [PermissionTransferFourPower.power,eye]
  | succ r ih=>
    let v:=PermissionTransferFourPower.power eye (triangular a) r
    change v.a*(1-a)+v.b*0=(1-a)^(r+1) ∧ (v.a*(1-a)+v.b*0)+a*(v.a*1+v.b*1)=1
    change v.a=_ ∧ v.a+a*v.b=1 at ih
    constructor
    · rw [ih.1,pow_succ];ring
    · linear_combination ih.2

theorem inverse_word (a:ℤ) (odd:Odd a) (w:ℕ):
    (a:Word w)*((PermissionTransferFourPower.power eye (triangular a) w).b:Word w)=1:=by
  obtain ⟨k,hk⟩:=odd
  have delta:1-a=2*(-k):=by omega
  have zero_:((2:Word w)^w)=0:=by simpa only [Nat.cast_pow,Nat.cast_ofNat] using (ZMod.natCast_self (2^w))
  have drop:(((1-a)^w:ℤ):Word w)=0:=by rw [delta,mul_pow,Int.cast_mul,Int.cast_pow,Int.cast_ofNat,zero_,zero_mul]
  have hv:=congrArg (Int.castRingHom (Word w)) (geometric a w).2
  simp only [map_add,map_mul,map_one] at hv
  change ((PermissionTransferFourPower.power eye (triangular a) w).a:Word w)+
    (a:Word w)*((PermissionTransferFourPower.power eye (triangular a) w).b:Word w)=1 at hv
  rwa [(geometric a w).1,drop,zero_add] at hv

#print axioms lucas
#print axioms height
#print axioms inverse_word
end Paper7.PermissionLucasCoefficients
