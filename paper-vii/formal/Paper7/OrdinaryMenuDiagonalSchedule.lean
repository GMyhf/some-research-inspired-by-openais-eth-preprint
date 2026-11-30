import Paper7.AlgebraPermissionUniversalSchedule
import Paper7.FinitePrecisionOrdinaryMenu
/-! The unclamped square-size target of the two-layout example. The
original active range gives four-slot packets; smaller inputs need no
such assertion. All counts use the measured original clause size. -/
namespace Paper7.OrdinaryMenuDiagonal
namespace Schedule
open SourceSeats OrdinaryMenu PermissionUniversalSchedule

def input (s h:ℕ):=s+2*h+2
def half (s h:ℕ):=Nat.clog 2 (64*input s h)
def lam (s h:ℕ):=2*half s h
def dim (s h:ℕ):=2*(lam s h/131072)
def q (s h:ℕ):=batches (lam s h) (dim s h)
def b₀ (s h:ℕ):=baselineQuarter (dim s h) (q s h)
theorem fit_log (s h:ℕ):0<half s h ∧ 64*input s h≤2^half s h ∧ 2^half s h<128*input s h:=by
  have more:1<64*input s h:=by unfold input;omega
  have pos:0<half s h:=Nat.clog_pos (by decide) more
  have hi:=Nat.pow_pred_clog_lt_self (by decide:1<2) more
  change 2^(half s h-1)<64*input s h at hi
  have step:2^half s h=2^(half s h-1)*2:=by rw [←pow_succ,show half s h-1+1=half s h by omega]
  exact ⟨pos,Nat.le_pow_clog (by decide) _,by omega⟩

theorem exact_padded (s h:ℕ):
    let lambda:=lam s h
    2^(lambda-1)<padded lambda s h ∧ padded lambda s h≤2^lambda ∧ Nat.clog 2 (padded lambda s h)=lambda:=by
  obtain ⟨p,lo,_⟩:=fit_log s h
  have base:1<64*input s h:=by unfold input;omega
  have high:2≤half s h:=by
    by_contra! small
    have u:2^half s h≤2^1:=Nat.pow_le_pow_right (by decide) (by omega)
    unfold input at lo;omega
  have more:=Nat.pow_le_pow_right (show 0<2 by decide) (show half s h≤lam s h-2 by unfold lam;omega)
  dsimp only;apply use_log (by unfold lam;omega)
  unfold input at lo;omega

theorem physical_mass (s h:ℕ) (on:2≤dim s h):
    NativePackets.wires (full (dim s h) (pages (dim s h) 64 (2*b₀ s h)))=mass (lam s h):=by
  apply printed_wires;unfold dim lam at *;omega
  omega

theorem ample (s h:ℕ) (on:2≤dim s h):
    64*input s h≤q s h ∧ q s h≤b₀ s h:=by
  have p:half s h≤lam s h-(15*dim s h+4):=by unfold dim lam at *;omega
  have pow_:=Nat.pow_le_pow_right (show 0<2 by decide) p
  have lo:=(fit_log s h).2.1
  have bp:0<2^(2*dim s h-1):=Nat.two_pow_pos _
  exact ⟨by unfold q batches;omega, Nat.le_mul_of_pos_right _ bp⟩

theorem square (s h:ℕ):mass (lam s h)≤3*128^2*(input s h)^2:=by
  have lo:2^(lam s h-2)≤2^(lam s h):=Nat.pow_le_pow_right (by decide) (Nat.sub_le ..)
  have p:=Nat.pow_le_pow_left (fit_log s h).2.2.le 2
  rw [show 2^(lam s h)=(2^(half s h))^2 from by rw [lam,Nat.mul_comm 2,pow_mul]] at lo
  rw [mul_pow] at p;unfold mass;omega

theorem actual_window (s h:ℕ):
    let n:=padded (lam s h) s h
    dim s h+1=2*(Nat.clog 2 n/131072)+1 ∧
      Nat.clog 2 n<131072*(dim s h+1) ∧ dim s h+1≤2*Nat.clog 2 n+1:=by
  dsimp only;rw [(exact_padded s h).2.2];unfold dim;omega
end Schedule
end Paper7.OrdinaryMenuDiagonal
#print axioms Paper7.OrdinaryMenuDiagonal.Schedule.physical_mass
#print axioms Paper7.OrdinaryMenuDiagonal.Schedule.actual_window
