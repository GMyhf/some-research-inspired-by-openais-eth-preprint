import Paper7.FinitePrecisionDigit
import Mathlib.Tactic.Linarith

/-! The particular chain of falling-binomial maps used to attain the
P2 distinguishability radius, for every list of stage weights. -/

namespace Paper7.FinitePrecision

private theorem odd_row_before_multiple (s u : ℕ) (hu : 0<u) :
    Odd ((2^s*u-1).choose (2^s-1)) := by
  rw [Nat.odd_iff]
  induction s with
  | zero => simp
  | succ s ih =>
    let v := 2^s*u
    let m := 2^s
    have hv : 0<v := by dsimp [v];positivity
    have hm : 0<m := Nat.two_pow_pos s
    have hn : 2^(s+1)*u=2*v := by dsimp [v];ring
    have hk : 2^(s+1)=2*m := by dsimp [m];ring
    rw [hn,hk]
    have h := Choose.choose_modEq_choose_mod_mul_choose_div_nat (p:=2) (n:=2*v-1) (k:=2*m-1)
    rw [show (2*v-1)%2=1 by omega,show (2*m-1)%2=1 by omega,
      show (2*v-1)/2=v-1 by omega,show (2*m-1)/2=m-1 by omega] at h
    simpa [Nat.ModEq,v,m,ih] using h

theorem choose_stage_content (s t z : ℕ) (hz : Odd z) :
    ∃u,Odd u ∧ (2^(s+t)*z).choose (2^s)=2^t*u := by
  let y := 2^t*z
  let m := 2^s
  have hy : 0<y := by obtain ⟨k,hk⟩ := hz;dsimp [y];rw [hk];positivity
  have hm : 0<m := Nat.two_pow_pos s
  let c := (m*y-1).choose (m-1)
  have hc : Odd c := odd_row_before_multiple s y hy
  refine ⟨z*c,hz.mul hc,?_⟩
  have h := Nat.succ_mul_choose_eq (m*y-1) (m-1)
  simp only [Nat.succ_eq_add_one] at h
  rw [Nat.sub_one_add_one_eq_of_pos (Nat.mul_pos hm hy),Nat.sub_one_add_one_eq_of_pos hm] at h
  have he : (m*y).choose m=y*c := by
    apply Nat.eq_of_mul_eq_mul_left hm
    change m*(m*y).choose m=m*(y*((m*y-1).choose (m-1)))
    calc
      _=(m*y).choose m*m := Nat.mul_comm _ _
      _=m*y*(m*y-1).choose (m-1) := h.symm
      _=_ := Nat.mul_assoc _ _ _
  rw [show 2^(s+t)*z=m*y by dsimp [m,y];ring,he]
  dsimp [y];ring

def chooseChain : List ℕ→ℕ→ℕ
  | [],y => y
  | s::ss,y => chooseChain ss (y.choose (2^s))

theorem chooseChain_zero (ss : List ℕ) : chooseChain ss 0=0 := by
  induction ss with
  | nil => rfl
  | cons s ss ih => simpa [chooseChain,Nat.choose_eq_zero_of_lt (Nat.two_pow_pos s)] using ih

theorem chooseChain_content (ss : List ℕ) (t z : ℕ) (hz : Odd z) :
    ∃u,Odd u ∧ chooseChain ss (2^(ss.sum+t)*z)=2^t*u := by
  induction ss generalizing z with
  | nil => exact ⟨z,hz,by simp [chooseChain]⟩
  | cons s ss ih =>
    obtain ⟨u,hu,he⟩ := choose_stage_content s (ss.sum+t) z hz
    simp only [chooseChain,List.sum_cons,add_assoc,he]
    exact ih u hu

theorem chooseChain_sharp (ss : List ℕ) (t : ℕ) :
    (chooseChain ss (2^(ss.sum+t)) : Word (t+1))≠(chooseChain ss 0 : Word (t+1)) := by
  obtain ⟨u,hu,he⟩ := chooseChain_content ss t 1 odd_one
  rw [mul_one] at he
  rw [chooseChain_zero,Nat.cast_zero,he]
  intro h
  have hd := (ZMod.natCast_eq_zero_iff _ _).mp h
  rw [pow_succ] at hd
  obtain ⟨v,hv⟩ := (Nat.dvd_of_mul_dvd_mul_left (Nat.two_pow_pos t) hd)
  obtain ⟨k,hk⟩ := hu
  omega

#print axioms choose_stage_content
#print axioms chooseChain_content
#print axioms chooseChain_sharp

end Paper7.FinitePrecision
