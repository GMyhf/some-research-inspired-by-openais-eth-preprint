import Paper7.AlgebraPermissionUniversalSeats
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Sqrt

/-! Actual source size, density, selected logarithm and complete packet
capacity of U1. The masses are computed from the publicly printed
number of initial formula records and old wires. -/
namespace Paper7.PermissionUniversalSchedule
open SourceSeats
def input (s h:ℕ):=s+2*h+2
def depth (s h:ℕ):=Nat.clog 2 (64*input s h)
def lambda (s h:ℕ):=131072*depth s h
def lengthExp (s h:ℕ):=2*depth s h
def mass (lam:ℕ):=3*2^(lam-2)
def copies (lam a:ℕ):=3*2^(lam-(13*a+4))
def padded (lam s h:ℕ):=mass lam+s-2*h

theorem sizes (s h:ℕ):0<depth s h ∧ 64*input s h≤2^(depth s h) ∧ 2^(depth s h)<128*input s h:=by
  have pos:1<64*input s h:=by dsimp [input];omega
  have p:0<depth s h:=Nat.clog_pos (by decide) pos
  have hi:=Nat.pow_pred_clog_lt_self (by decide:1<2) pos
  change 2^(depth s h-1)<64*input s h at hi
  have step:2^(depth s h)=2^(depth s h-1)*2:=by rw [←pow_succ,show depth s h-1+1=depth s h by omega]
  exact ⟨p,Nat.le_pow_clog (by decide) _,by omega⟩

theorem mesh (s h:ℕ):2≤lengthExp s h ∧ s+1≤2^(lengthExp s h) ∧ 13*lengthExp s h+4≤lambda s h:=by
  obtain ⟨b,lo,_⟩:=sizes s h
  have bigger:2^(depth s h)≤2^(lengthExp s h):=Nat.pow_le_pow_right (by decide) (by dsimp [lengthExp];omega)
  dsimp [input] at lo;dsimp [lengthExp,lambda] at *;omega

theorem seat_mass (lam a:ℕ) (room:13*a+4≤lam):Fintype.card (Seat a 64 (copies lam a))=mass lam:=by
  have id:(64:ℕ)^a=2^(6*a):=by rw [pow_mul];norm_num
  have eq:6*a+6*a+(lam-(13*a+4))+2+a=lam-2:=by omega
  change Fintype.card (((Word a 64×Word a 64)×(Fin (copies lam a)×Fin 4))×Fin (2^a))=_ 
  simp [Fintype.card_prod,Fintype.card_fin,Word,id,copies,mass,←eq,pow_add];ring

theorem room (s h:ℕ):2*h≤Fintype.card (Copies (copies (lambda s h) (lengthExp s h))):=by
  obtain ⟨b,lo,_⟩:=sizes s h
  have q:depth s h≤lambda s h-(13*lengthExp s h+4):=by dsimp [lambda,lengthExp];omega
  have pow_:2^(depth s h)≤2^(lambda s h-(13*lengthExp s h+4)):=Nat.pow_le_pow_right (by decide) q
  dsimp [input] at lo;simp [copies];omega

theorem budget (s h:ℕ):input s h<2^(lambda s h-2):=by
  obtain ⟨b,lo,_⟩:=sizes s h
  have q:depth s h≤lambda s h-2:=by dsimp [lambda];omega
  have p:=Nat.pow_le_pow_right (show 0<2 by decide) q
  dsimp [input] at *;omega

theorem use_log {lam s h:ℕ} (large:2≤lam) (fits:s+2*h<2^(lam-2)):
    2^(lam-1)<padded lam s h ∧ padded lam s h≤2^lam ∧ Nat.clog 2 (padded lam s h)=lam:=by
  have l1:2^(lam-1)=2^(lam-2)*2:=by rw [←pow_succ,show lam-2+1=lam-1 by omega]
  have l2:2^lam=2^(lam-1)*2:=by rw [←pow_succ,show lam-1+1=lam by omega]
  have core:2^(lam-1)<padded lam s h ∧ padded lam s h≤2^lam:=by dsimp [padded,mass];omega
  refine ⟨core.1,core.2,le_antisymm ((Nat.clog_le_iff_le_pow (by decide)).mpr core.2) ?_⟩
  have:= (Nat.lt_clog_iff_pow_lt (by decide)).mpr core.1;omega

set_option exponentiation.threshold 132000 in
theorem original (s h:ℕ):Nat.clog 2 (padded (lambda s h) s h)=lambda s h ∧
    4*2^(lambda s h-2)=2^(lambda s h) ∧ 4*((mass (lambda s h)-2*h)/2)≥mass (lambda s h) ∧
    mass (lambda s h)≤(128*input s h)^131072:=by
  obtain ⟨db,lo,hi⟩:=sizes s h;have budget_:=budget s h
  have lge:2≤lambda s h:=by dsimp [lambda];omega
  obtain ⟨_,_,log_⟩:=use_log lge (show s+2*h<2^(lambda s h-2) by dsimp [input] at budget_;omega)
  have eq:4*2^(lambda s h-2)=2^lambda s h:=by rw [show 4=2^2 by decide,←pow_add,show 2+(lambda s h-2)=lambda s h by omega]
  refine ⟨log_,eq,?_,?_⟩
  · dsimp [mass,input] at *;omega
  · have upper:2^lambda s h≤(128*input s h)^131072:=by
      change 2^(131072*depth s h)≤_;rw [Nat.mul_comm 131072 (depth s h),pow_mul];exact Nat.pow_le_pow_left hi.le _
    dsimp [mass];omega

#print axioms seat_mass
#print axioms room
#print axioms original
end Paper7.PermissionUniversalSchedule
