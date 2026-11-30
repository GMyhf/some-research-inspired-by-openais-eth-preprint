import T2OuterDispatchTrialPolylog

set_option autoImplicit false
namespace ETHSharpOuter.SparseDfs.Flower.LeafRenderer
open ETHSharpOuter.BinaryCodeParams SharpETH.GeneralSender.ClauseBank

def tannerDegreeCoeff (k : Nat) :=
  16 * (20000*(senderBCoeff k)^2*(senderMExp k+1)^2) * (senderMExp k+1)

theorem tanner_log_upper (k n m : Nat) (density : m ≤ n*certifiedB k n) :
    logSize m ≤ (senderMExp k+1)*senderLog n := by
  have hh : m ≤ 2^(senderMExp k*senderLog n) :=
    (show m ≤ 2*m by omega).trans (actual_sender_base_exp k n m density)
  have h := Nat.log_mono_right (b:=2) hh
  rw [Nat.log_pow (by decide : 1<2)] at h
  unfold logSize
  simp only [Nat.add_mul,Nat.one_mul]
  have hp : 1 ≤ senderLog n := Nat.succ_le_succ (Nat.zero_le _)
  omega

theorem tanner_degree_bound_polylog (k n m : Nat) (density : m ≤ n*certifiedB k n) :
    degreeBound m (certifiedB k n) ≤ tannerDegreeCoeff k*(senderLog n)^(4*(k-1)+3) := by
  unfold tannerDegreeCoeff
  calc
    _ = 16 * distanceDenom m (certifiedB k n) * logSize m := by
      unfold degreeBound gapDenom distanceDenom
      ring
    _ ≤ (16 * ((20000*(senderBCoeff k)^2*(senderMExp k+1)^2)*
          (senderLog n)^(4*(k-1)+2))) * ((senderMExp k+1)*senderLog n) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (actual_sender_slots_polylog k n m density))
        (tanner_log_upper k n m density)
    _ = _ := by rw [show 4*(k-1)+3 = (4*(k-1)+2)+1 by omega,pow_succ]; ring

def tannerMenusCoeff (k : Nat) :=
  (tannerDegreeCoeff k+1)*(tannerDegreeCoeff k+senderMExp k+2)+1

theorem tanner_menu_exp_polylog (k n m : Nat) (density : m ≤ n*certifiedB k n) :
    let d := degreeBound m (certifiedB k n)
    (d+1)*(d+logSize m+1)+1 ≤ tannerMenusCoeff k*(senderLog n)^(8*(k-1)+6) := by
  intro d
  let L := senderLog n
  let e := 4*(k-1)+3
  let q := tannerDegreeCoeff k
  let a := senderMExp k+1
  have hL : 1 ≤ L := Nat.succ_le_succ (Nat.zero_le _)
  have hE : 1 ≤ e := by dsimp [e]; omega
  have hPL : L ≤ L^e := by
    simpa using (Nat.pow_le_pow_right (by omega : 0<L) hE)
  have hP : 1 ≤ L^e := hL.trans hPL
  have hD : d ≤ q*L^e := tanner_degree_bound_polylog k n m density
  have hLog : logSize m ≤ a*L^e :=
    (tanner_log_upper k n m density).trans (Nat.mul_le_mul_left _ hPL)
  have hU : d+1 ≤ (q+1)*L^e := by
    simp only [Nat.add_mul,Nat.one_mul]; omega
  have hV : d+logSize m+1 ≤ (q+a+1)*L^e := by
    simp only [Nat.add_mul,Nat.one_mul]
    omega
  have hPP : 1 ≤ L^e * L^e := by
    simpa using (Nat.mul_le_mul hP hP)
  calc
    _ ≤ ((q+1)*L^e)*((q+a+1)*L^e) + L^e * L^e :=
      Nat.add_le_add (Nat.mul_le_mul hU hV) hPP
    _ = (q+1)*(q+a+1)*(L^e * L^e) + L^e * L^e := by ring
    _ = _ := by
      rw [←pow_add, show e+e = 8*(k-1)+6 by dsimp [e]; omega]
      unfold tannerMenusCoeff
      change (q+1)*(q+a+1)*L^(8*(k-1)+6) + L^(8*(k-1)+6) = ( (q+1)*(q+(a-1)+2)+1)*L^(8*(k-1)+6)
      have h : q+(a-1)+2=q+a+1 := by dsimp [a]; omega
      rw [h]
      ring

#print axioms tanner_log_upper
#print axioms tanner_degree_bound_polylog
#print axioms tanner_menu_exp_polylog
end ETHSharpOuter.SparseDfs.Flower.LeafRenderer
