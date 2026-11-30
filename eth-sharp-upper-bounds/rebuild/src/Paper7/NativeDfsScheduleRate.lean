import Paper7.NativeDfsFrameEnvelope
/-! Precision and branching use the shrinking edge count and the original
dyadic levels. The jet length never enters a point's nominal request. -/
namespace Paper7.NativeDfsActive.Rate
open NativePrinted NativeMesh NativeBudget Finset

def previous (l j:ℕ):ℕ:=2*∑i∈range j,levels l i

theorem grow (l j:ℕ):exponent l j=previous l j+2*levels l j:=by
  rw [exponent,previous,sum_range_succ,Nat.mul_add]

theorem absorbs (k n:ℕ) (pos:0<k):(n+1)^k≤k^k*2^n:=by
  have near:n+1≤k*(n/k+1):=by
    have rem:=Nat.mod_lt n pos
    have rec_:=Nat.mod_add_div n k
    rw [Nat.mul_add,Nat.mul_one];omega
  have power:n/k+1≤2^(n/k):=Nat.lt_two_pow_self
  calc
    _≤(k*(n/k+1))^k:=Nat.pow_le_pow_left near _
    _≤(k*2^(n/k))^k:=Nat.pow_le_pow_left (Nat.mul_le_mul_left _ power) _
    _=k^k*2^(n/k*k):=by rw [mul_pow,pow_mul]
    _≤_:=Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (Nat.div_mul_le_self ..))

theorem log_from_level {l j C:ℕ} (down:(2^j)^3<C*l.sqrt):
    l<(131072*C*(levels l j+1))^2:=by
  let k:=131072*2^j
  let u:=levels l j
  let q:=131072*C*(u+1)
  have kpos:0<k:=Nat.mul_pos (by decide) (Nat.two_pow_pos _)
  have rem:=Nat.mod_lt l kpos
  have rec_:=Nat.mod_add_div l k
  have first:l<k*(u+1):=by
    change l<k*(l/k+1);rw [Nat.mul_add,Nat.mul_one];omega
  have dj:2^j≤(2^j)^3:=by simpa only [pow_one] using Nat.pow_le_pow_right (Nat.two_pow_pos j) (by decide:1≤3)
  have cmp:k*(u+1)≤q*l.sqrt:=by
    calc _≤(131072*(C*l.sqrt))*(u+1):=Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (dj.trans down.le))
         _=q*l.sqrt:=by dsimp only [q];ring
  have fits:l.sqrt<q:=Nat.lt_of_mul_lt_mul_right ((Nat.sqrt_le l).trans_lt (first.trans_le cmp))
  exact Nat.sqrt_lt'.mp fits

def cap (C c s l j:ℕ):ℕ:=(c+64*C*j+1)*(s+1)*(l+1)*2^(previous l j)

theorem initial (C c s l p:ℕ) (root:p≤c*(s+1)):p≤cap C c s l 0:=by
  simp only [cap,previous,range_zero,sum_empty,Nat.mul_zero,Nat.add_zero,pow_zero,Nat.mul_one]
  exact root.trans ((Nat.mul_le_mul_right _ (Nat.le_succ _)).trans (Nat.le_mul_of_pos_right _ (Nat.zero_lt_succ _)))

theorem next {C c s l j m p:ℕ} (size:m≤C*s) (old:p≤cap C c s l j)
    (um:levels l j≤m) (t:Points (exponent l j) (levels l j)):
    p+extra m t≤cap C c s l (j+1):=by
  let a:=exponent l j
  let u:=levels l j
  let K:=2^a
  let F:=(s+1)*(l+1)*K
  have prev:2^(previous l j)≤K:=Nat.pow_le_pow_right (by decide) (by change previous l j≤exponent l j;rw [grow];omega)
  have p_:p≤(c+64*C*j+1)*F:=old.trans (by unfold cap;dsimp only [F];rw [←Nat.mul_assoc,←Nat.mul_assoc];exact Nat.mul_le_mul_left _ prev)
  have level:a≤l:=exponent_bound l j
  have hc:height m u≤4*m:=by have h:=Nat.div_le_self (3*m+u-1) u;change u≤m at um;unfold height;omega
  have dy:scale t≤K:=Nat.div_le_self .. 
  have A:8*height m u*scale t≤32*C*F:=by
    have hr:height m u≤4*(C*s):=hc.trans (Nat.mul_le_mul_left _ size)
    have ds:=Nat.mul_le_mul (Nat.mul_le_mul_left 8 hr) dy
    have sl:s≤(s+1)*(l+1):=(Nat.le_succ _).trans (Nat.le_mul_of_pos_right _ (Nat.zero_lt_succ _))
    have big:=Nat.mul_le_mul_right K (Nat.mul_le_mul_left (32*C) sl)
    dsimp only [F];nlinarith only [ds,big]
  have B:8*m*(a+1)≤8*C*F:=by
    have q:=Nat.mul_le_mul (Nat.mul_le_mul_left 8 size) (Nat.add_le_add_right level 1)
    have h:s*(l+1)≤F:=(Nat.mul_le_mul_right _ (Nat.le_succ _)).trans (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))
    have h':=Nat.mul_le_mul_left (8*C) h
    nlinarith only [q,h']
  change p+(8*height m u*scale t+8*m*(a+1))≤(c+64*C*(j+1)+1)*(s+1)*(l+1)*K
  have target:(c+64*C*(j+1)+1)*(s+1)*(l+1)*K=(c+64*C*j+1)*F+64*C*F:=by dsimp only [F];ring
  rw [target];nlinarith only [p_,A,B]

end Paper7.NativeDfsActive.Rate
#print axioms Paper7.NativeDfsActive.Rate.next
#print axioms Paper7.NativeDfsActive.Rate.log_from_level
