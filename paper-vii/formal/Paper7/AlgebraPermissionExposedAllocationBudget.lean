import Paper7.AlgebraPermissionUniversalLinearAllocation

/-! The published U2 dimensions have enough room for a bounded
first-fit allocation of the two wires of every occurrence. -/
namespace Paper7.PermissionExposedAllocationBudget
open PermissionUniversalLinearSize PermissionUniversalSchedule

def shortLen (s m:ℕ):=width s m-2
def bins (s m:ℕ):=64^shortLen s m
def cap (s m:ℕ):=copies (exp s m) (width s m)*4*2^shortLen s m

theorem class_count (k:ℕ):classes k=(64^k)^2:=by
  unfold classes;rw [show (64:ℕ)=2^6 by decide,←pow_mul,←pow_mul];congr 1;ring

theorem identity (s m:ℕ):cap s m*(bins s m)^2*(4*64^4)=mass (exp s m):=by
  let a:=width s m;let k:=shortLen s m;let lm:=exp s m;let b:=copies lm a
  have ak:k+2=a:=Nat.sub_add_cancel (powers s m).1
  have hi:load lm a*classes a=mass lm:=factors lm a (powers s m).2.1
  have cl:classes a=classes k*64^4:=by rw [←ak,PermissionUniversalLinearAllocation.short]
  have power:2^a=2^k*4:=by rw [←ak,pow_add];rfl
  rw [←hi,cl,load,power,class_count]
  change b*4*2^k*(64^k)^2*(4*64^4)=b*4*(2^k*4)*((64^k)^2*64^4);ring

set_option maxHeartbeats 650000 in
theorem dense (s m:ℕ):96*(s+m+2)≤cap s m*(bins s m)^2:=by
  have floor:131072≤exp s m:=(bounds s m).1
  have full:constant*base s m≤2^exp s m:=(bounds s m).2.1
  have scale:2^exp s m=2^(exp s m-2)*4:=by
    rw [show (4:ℕ)=2^2 by decide,←pow_add];congr 1;omega
  rw [scale] at full
  have eq:=identity s m
  rw [show constant=8589934592 by decide] at full
  change 8589934592*(s+m+2)≤2^(exp s m-2)*4 at full
  change (cap s m*(bins s m)^2)*(4*64^4)=3*2^(exp s m-2) at eq
  rw [show 4*(64:ℕ)^4=67108864 by decide] at eq
  omega

theorem positive (s m:ℕ):0<bins s m ∧ 12≤cap s m:=by
  constructor
  · unfold bins;positivity
  · unfold cap copies
    have lo:1≤2^(exp s m-(13*width s m+4)):=Nat.one_le_pow _ _ (by decide)
    have hi:1≤2^shortLen s m:=Nat.one_le_pow _ _ (by decide)
    nlinarith only [Nat.mul_le_mul lo hi]

theorem slack (s m:ℕ):
    6*(s/bins s m+1)<(cap s m-1)*bins s m:=by
  let q:=bins s m;let r:=cap s m
  obtain ⟨qp,rp⟩:=positive s m
  change 0<q at qp;change 12≤r at rp
  have dense':96*(s+m+2)≤r*q^2:=dense s m
  have q2:q≤q*q:=Nat.le_mul_of_pos_right q qp
  have rlink:12*(q*q)≤r*(q*q):=Nat.mul_le_mul_right _ rp
  have used:s/q*q≤s:=Nat.div_mul_le_self _ _
  have first:6*(s/q+1)*q<((r-1)*q)*q:=by
    have rr:r-1+1=r:=by omega
    have mult:=congrArg (fun n:ℕ=>n*q*q) rr
    nlinarith only [rlink,dense',q2,used,mult,qp]
  exact Nat.lt_of_mul_lt_mul_right first

#print axioms dense
#print axioms slack
end Paper7.PermissionExposedAllocationBudget
