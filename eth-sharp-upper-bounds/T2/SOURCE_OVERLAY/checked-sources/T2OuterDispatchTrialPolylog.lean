import T2OuterDispatchMeasured

set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
namespace ETHSharpOuter.SparseDfs.Flower.LeafRenderer
open ETHSharpOuter.BinaryCodeParams
open SharpETH.GeneralSender.ClauseBank

def senderLog (n : Nat) : Nat := Nat.clog 2 n+1
def senderScaleExp (k : Nat) : Nat := ETHSharpOuter.ThinSparse.safetyExponent k+2
def senderMExp (k : Nat) : Nat := 4+(senderScaleExp k+2)*(k-1)
def senderBCoeff (k : Nat) : Nat := 4*(2^senderScaleExp k)^(k-1)
def senderTrialCoeff (k : Nat) : Nat :=
  senderMExp k*(20000*(senderBCoeff k)^2*(senderMExp k+1)^2)

private theorem le_two_pow (u : Nat) : u≤2^u := by
  induction u with
  | zero => decide
  | succ u ih =>
    rw [pow_succ]
    have h := Nat.two_pow_pos u
    omega

theorem actual_sender_certifiedB_exact (k n : Nat) :
    certifiedB k n = senderBCoeff k*(senderLog n)^(2*(k-1)) := by
  unfold certifiedB occurrenceCap senderBCoeff senderScaleExp senderLog
  rw [mul_pow,pow_mul]
  ring

theorem actual_sender_base_exp (k n m : Nat) (density : m≤n*certifiedB k n) :
    2*m≤2^(senderMExp k*senderLog n) := by
  let L := senderLog n
  let C := senderScaleExp k
  have hL : 1≤L := Nat.succ_le_succ (Nat.zero_le _)
  have hN : n≤2^L := (Nat.le_pow_clog (by decide : 1<2) n).trans
    (Nat.pow_le_pow_right (by decide : 0<(2:Nat)) (Nat.le_succ _))
  have hF : 4≤2^(2*L) := by
    change 2^2≤2^(2*L)
    exact Nat.pow_le_pow_right (by decide) (Nat.le_mul_of_pos_right _ hL)
  have hInner : 2^C*L^2≤2^((C+2)*L) := by
    calc
      _ ≤ 2^(C*L)*(2^L)^2 := Nat.mul_le_mul
        (Nat.pow_le_pow_right (by decide) (Nat.le_mul_of_pos_right _ hL))
        (Nat.pow_le_pow_left (le_two_pow L) 2)
      _ = _ := by rw [←pow_mul,←pow_add]; congr 1; ring
  have hB : certifiedB k n≤2^((2+(C+2)*(k-1))*L) := by
    change 4*(2^C*L^2)^(k-1)≤_
    calc
      _ ≤ 2^(2*L)*(2^((C+2)*L))^(k-1) :=
        Nat.mul_le_mul hF (Nat.pow_le_pow_left hInner _)
      _ = _ := by rw [←pow_mul,←pow_add]; congr 1; ring
  calc
    _ ≤ 2*(2^L*2^((2+(C+2)*(k-1))*L)) :=
      Nat.mul_le_mul_left _ (density.trans (Nat.mul_le_mul hN hB))
    _ = 2^(1+L+(2+(C+2)*(k-1))*L) := by
      rw [pow_add,pow_add]; simp [Nat.mul_assoc]
    _ ≤ _ := by
      apply Nat.pow_le_pow_right (by decide)
      change 1+L+(2+(C+2)*(k-1))*L≤(4+(C+2)*(k-1))*L
      calc
        _ = 1+3*L+((C+2)*(k-1))*L := by ring
        _ ≤ 4*L+((C+2)*(k-1))*L := by omega
        _ = _ := by ring

theorem actual_sender_slots_polylog (k n m : Nat) (density : m≤n*certifiedB k n) :
    distanceDenom m (certifiedB k n)≤
      (20000*(senderBCoeff k)^2*(senderMExp k+1)^2)*
        (senderLog n)^(4*(k-1)+2) := by
  let L := senderLog n
  let A := senderMExp k
  have hh : m≤2^(A*L) := (show m≤2*m by omega).trans
    (actual_sender_base_exp k n m density)
  have l : logSize m≤(A+1)*L := by
    have h := Nat.log_mono_right (b:=2) hh
    rw [Nat.log_pow (by decide : 1<2)] at h
    unfold logSize
    rw [Nat.add_mul,Nat.one_mul]
    have hp : 1≤L := Nat.succ_le_succ (Nat.zero_le _)
    omega
  unfold distanceDenom
  calc
    _ ≤ 20000*(senderBCoeff k*L^(2*(k-1)))^2*((A+1)*L)^2 := by
      rw [actual_sender_certifiedB_exact]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left l _)
    _ = _ := by
      rw [mul_pow,mul_pow,←pow_mul, pow_add]
      have eq : 2*(k-1)*2=4*(k-1) := by ring
      rw [eq]
      ring

/-- Literal full Cartesian trial menu, including rejected candidates. The
bound is integer and already subexponential before the outer size gate. -/
theorem actual_sender_trial_upper (k n m : Nat) (density : m≤n*certifiedB k n) :
    (2*m)^distanceDenom m (certifiedB k n) ≤
      2^(senderTrialCoeff k*(senderLog n)^(4*(k-1)+3)) := by
  let L := senderLog n
  let p := distanceDenom m (certifiedB k n)
  let C := 20000*(senderBCoeff k)^2*(senderMExp k+1)^2
  calc
    _ ≤ (2^(senderMExp k*L))^p :=
      Nat.pow_le_pow_left (actual_sender_base_exp k n m density) p
    _ = 2^(senderMExp k*L*p) := (pow_mul (2:Nat) (senderMExp k*L) p).symm
    _ ≤ 2^(senderMExp k*L*(C*L^(4*(k-1)+2))) :=
      Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _
        (actual_sender_slots_polylog k n m density))
    _ = _ := by
      congr 1
      change _=senderMExp k*C*L^(4*(k-1)+3)
      rw [show 4*(k-1)+3=(4*(k-1)+2)+1 by omega,pow_succ]
      ring

#print axioms actual_sender_certifiedB_exact
#print axioms actual_sender_base_exp
#print axioms actual_sender_slots_polylog
#print axioms actual_sender_trial_upper
end ETHSharpOuter.SparseDfs.Flower.LeafRenderer