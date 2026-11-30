import Paper7.NativeDfsScheduleRate
import Paper7.NativeDfsMaskedHost
/-! The previous requests' precision fits the original, much finer
budget at this point. The constant is uniform over the input and its
jet length. This is the estimate needed for the actual address sweep. -/
namespace Paper7.NativeDfsActive.Rate
open NativePrinted NativeMesh NativeBudget

def logFactor (C:ℕ):ℕ:=(131072*C)^8*8^8
def priorFactor (C c:ℕ):ℕ:=c+64*C*(C+1)+1
def pointFactor (C c:ℕ):ℕ:=priorFactor C c*logFactor C+32+8*logFactor C

theorem log_power {C l j:ℕ} (down:(2^j)^3<C*l.sqrt):
    (l+1)^4≤logFactor C*2^(levels l j):=by
  let u:=levels l j
  have low:l+1≤(131072*C*(u+1))^2:=log_from_level down
  calc _≤((131072*C*(u+1))^2)^4:=Nat.pow_le_pow_left low _
       _=(131072*C)^8*(u+1)^8:=by ring
       _≤(131072*C)^8*(8^8*2^u):=Nat.mul_le_mul_left _ (absorbs 8 u (by decide))
       _=_:=by unfold logFactor;ring

theorem interval {l j:ℕ} (t:Points (exponent l j) (levels l j)):
    2^(previous l j)*2^(levels l j)≤scale t:=by
  let a:=exponent l j
  let u:=levels l j
  let i:=NativePole.level (NativePackets.origin a) t.val
  have small:i<u:=t.property.2
  have inc:a=previous l j+2*u:=grow .. 
  have sub:i≤a:=by omega
  have eq_:2^a=2^(a-i)*2^i:=by rw [←pow_add,Nat.sub_add_cancel sub]
  change _≤2^a/2^i
  rw [eq_,Nat.mul_div_cancel _ (Nat.two_pow_pos _),←pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem nominal {C c s l j m p:ℕ} (pos:0<l) (on_:leafThreshold s l<m)
    (down:(2^j)^3<C*l.sqrt) (um:levels l j≤m) (old:p≤cap C c s l j)
    (t:Points (exponent l j) (levels l j)):
    (p+extra m t)*levels l j≤pointFactor C c*m*scale t:=by
  let u:=levels l j;let a:=exponent l j;let D:=scale t
  let K:=logFactor C;let A:=priorFactor C c
  have lp:(l+1)^4≤K*2^u:=log_power down
  have span:2^(previous l j)*2^u≤D:=interval t
  have dmax:j≤(C+1)*(l+1):=by
    have j1:j≤2^j:=Nat.lt_two_pow_self.le
    have j2:2^j≤(2^j)^3:=by simpa only [pow_one] using Nat.pow_le_pow_right (Nat.two_pow_pos j) (by decide:1≤3)
    have j3:C*l.sqrt≤(C+1)*(l+1):=Nat.mul_le_mul (Nat.le_succ _) ((Nat.sqrt_le_self l).trans (Nat.le_succ _))
    exact j1.trans (j2.trans (down.le.trans j3))
  have cf:c+64*C*j+1≤A*(l+1):=by
    have bound:=Nat.mul_le_mul_left (64*C) dmax
    dsimp only [A,priorFactor]
    nlinarith only [bound]
  have ms:s+1≤m*(l+1):=by
    have cover:=threshold_covers pos s
    have lo:l.sqrt≤l:=Nat.sqrt_le_self _
    have big:=Nat.mul_le_mul lo on_.le
    have pm:0<m:=(Nat.zero_le _).trans_lt on_
    nlinarith only [cover,big,pm]
  have ul:u≤l+1:=(Nat.div_le_self ..).trans (Nat.le_succ _)
  have before:p*u≤A*m*((l+1)^4)*2^(previous l j):=by
    have q:=Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul cf ms) (le_refl (l+1))) (le_refl (2^(previous l j)))
    have all_:=Nat.mul_le_mul (old.trans q) ul
    calc _≤A*(l+1)*(m*(l+1))*(l+1)*2^(previous l j)*(l+1):=all_
         _=_:=by ring
  have oldp:p*u≤A*K*m*D:=by
    calc _≤A*m*(l+1)^4*2^(previous l j):=before
         _≤A*m*(K*2^u)*2^(previous l j):=Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ lp)
         _=A*K*m*(2^(previous l j)*2^u):=by ring
         _≤_:=Nat.mul_le_mul_left _ span
  have ht:height m u*u≤4*m:=by have q:=Nat.div_mul_le_self (3*m+u-1) u;change u≤m at um;unfold height;omega
  have lower:2^u≤D:=(Nat.le_mul_of_pos_left _ (Nat.two_pow_pos (previous l j))).trans span
  have width:a+1≤l+1:=Nat.add_le_add_right (exponent_bound l j) 1
  have tw:(a+1)*u≤K*D:=by
    calc _≤(l+1)*(l+1):=Nat.mul_le_mul width ul
         _≤(l+1)^4:=by simpa only [pow_two] using Nat.pow_le_pow_right (Nat.zero_lt_succ l) (by decide:2≤4)
         _≤K*2^u:=lp
         _≤_:=Nat.mul_le_mul_left _ lower
  have term_:=Nat.mul_le_mul_right (8*D) ht
  have pad:=Nat.mul_le_mul_left (8*m) tw
  change (p+(8*height m u*D+8*m*(a+1)))*u≤(A*K+32+8*K)*m*D
  nlinarith only [oldp,term_,pad]

end Paper7.NativeDfsActive.Rate
#print axioms Paper7.NativeDfsActive.Rate.nominal
