import Paper7.AlgebraPermissionUniversalSchedule

/-! The separate U5 pure-diagonal schedule uses exactly twice the
ceiling logarithm (with one fixed lower cutoff). A full reserved
packet fits for every old physical line. The resulting mass grows
quadratically in the measured augmented input. -/
namespace Paper7.PermissionDiagonalSchedule
open SourceSeats PermissionUniversalSchedule

def scale (s m:ℕ):=s+m+2
def depth_ (s m:ℕ):=max 65536 (Nat.clog 2 (64*scale s m))
def lam (s m:ℕ):=2*depth_ s m
def width (s m:ℕ):=2*(lam s m/131072)
def reps (s m:ℕ):=copies (lam s m) (width s m)

theorem powers (s m:ℕ):64*scale s m≤2^depth_ s m ∧
    2^depth_ s m≤(2^65536+128)*scale s m:=by
  let z:=scale s m
  have pos:1<64*z:=by dsimp [z,scale];omega
  have lower:=Nat.le_pow_clog (by decide:1<2) (64*z)
  have upper:2^(Nat.clog 2 (64*z)-1)<64*z:=Nat.pow_pred_clog_lt_self (by decide) pos
  have depth:0<Nat.clog 2 (64*z):=Nat.clog_pos (by decide) pos
  have step:2^Nat.clog 2 (64*z)=2^(Nat.clog 2 (64*z)-1)*2:=by rw [←pow_succ,show Nat.clog 2 (64*z)-1+1=Nat.clog 2 (64*z) by omega]
  have zpos:1≤z:=by dsimp [z,scale];omega
  have left:2^65536≤2^65536*z:=(Nat.mul_one _).symm.le.trans (Nat.mul_le_mul_left _ zpos)
  change 64*z≤2^max 65536 (Nat.clog 2 (64*z)) ∧ 2^max 65536 (Nat.clog 2 (64*z))≤(2^65536+128)*z
  constructor
  · exact lower.trans (Nat.pow_le_pow_right (by decide) (Nat.le_max_right ..))
  · rw [Nat.add_mul];rcases le_total 65536 (Nat.clog 2 (64*z)) with h|h
    · rw [max_eq_right h];omega
    · rw [max_eq_left h];omega

theorem limits (s m:ℕ):2≤width s m ∧ 13*width s m+4≤depth_ s m ∧ depth_ s m≤lam s m-2:=by
  have h:65536≤depth_ s m:=Nat.le_max_left .. 
  unfold width lam;omega

theorem packet_capacity (s m:ℕ):m≤Fintype.card (Copies (reps s m)):=by
  have a:depth_ s m≤lam s m-(13*width s m+4):=by have:=(limits s m).2.1;unfold lam;omega
  have p:=Nat.pow_le_pow_right (show 0<2 by decide) a
  have lo:=(powers s m).1;unfold scale at lo
  simp [reps,copies];omega

theorem mass_eq (s m:ℕ):Fintype.card (Seat (width s m) 64 (reps s m))=mass (lam s m):=by
  apply seat_mass
  have cap:=(limits s m).2.1;unfold lam;omega

theorem records (s h:ℕ):Nat.clog 2 (mass (lam s (2*h))+s-2*h)=lam s (2*h):=by
  have cap:=(limits s (2*h)).2.2
  have lo:=(powers s (2*h)).1;unfold scale at lo
  have p:=Nat.pow_le_pow_right (show 0<2 by decide) cap
  have large:2≤lam s (2*h):=by have:=Nat.le_max_left 65536 (Nat.clog 2 (64*scale s (2*h)));unfold lam depth_;omega
  exact (use_log large (by omega)).2.2

theorem triple {x a b:ℕ} (h:x≤a*b):3*x≤3*a*b:=by rw [Nat.mul_assoc];exact Nat.mul_le_mul_left 3 h

theorem quadratic (s m:ℕ):mass (lam s m)≤3*(2^65536+128)^2*(scale s m)^2:=by
  have bound:=Nat.pow_le_pow_left (powers s m).2 2
  have low:2^(lam s m-2)≤2^(lam s m):=Nat.pow_le_pow_right (by decide) (Nat.sub_le ..)
  have eq:2^(lam s m)=(2^(depth_ s m))^2:=by rw [lam,mul_comm 2,pow_mul]
  rw [eq] at low
  rw [mul_pow] at bound
  unfold mass
  exact triple (low.trans bound)

#print axioms packet_capacity
#print axioms records
#print axioms quadratic
end Paper7.PermissionDiagonalSchedule
