import Paper7.FinitePrecisionControlledProgram
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Log

/-! Explicit uniform growth in message dimension, quotient depth and
observed width, including an unbounded number of low-bit operations. -/

namespace Paper7.CorrelatedDegree

theorem controlled_step (h P c d : ℕ) : controlledDegree h P c d ≤ controlledDegree h P c (d+1) := by
  have hc : 1≤(controlledDegree h P c d+h).choose h := Nat.choose_pos (Nat.le_add_left h _)
  change _ ≤ _*blockDegree _ _ _
  apply Nat.le_mul_of_pos_right
  unfold blockDegree
  omega

theorem controlled_base (h P c d : ℕ) : blockDegree h P c ≤ controlledDegree h P c d := by
  induction d with
  | zero=>rfl
  | succ d ih=>exact ih.trans (controlled_step h P c d)

def growthFactor (P c : ℕ) : ℕ := P*2^c+3

theorem controlled_scaled_step (h P c d : ℕ) (hh : 1≤h) :
    growthFactor P c*(2+h+controlledDegree h P c (d+1)) ≤
      (growthFactor P c*(2+h+controlledDegree h P c d))^(h+1) := by
  let D:=controlledDegree h P c d
  let B:=2+h+D
  let K:=growthFactor P c
  have hd : 2*P≤D := by have e:=controlled_base h P c d;unfold blockDegree at e;omega
  have db : D≤B := by dsimp [B];omega
  have hb : 1≤B := by dsimp [B];omega
  have hk : 1≤K := by dsimp [K,growthFactor];omega
  have cp : (D+h).choose h ≤ B^h :=
    (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left (by dsimp [B];omega) _)
  have dr : D*(D+h).choose h ≤ B^(h+1) := by
    simpa only [pow_succ,mul_comm] using Nat.mul_le_mul db cp
  have dp : D*(2*P) ≤ B^(h+1) := by
    have e : D*(2*P) ≤ B*B := Nat.mul_le_mul db (hd.trans db)
    exact e.trans (by simpa only [pow_two] using Nat.pow_le_pow_right hb (show 2≤h+1 by omega))
  have small : 2+h ≤ B^(h+1) := (by dsimp [B];omega : 2+h≤B).trans (by
    simpa only [pow_one] using Nat.pow_le_pow_right hb (show 1≤h+1 by omega))
  have first := Nat.mul_le_mul_right (P*2^c) dr
  have e : 2+h+controlledDegree h P c (d+1) ≤ K*B^(h+1) := by
    change 2+h+D*blockDegree ((D+h).choose h) P c ≤ _
    dsimp [blockDegree,K,growthFactor]
    nlinarith
  calc
    _ ≤ K^2*B^(h+1) := by simpa only [pow_two,mul_assoc] using Nat.mul_le_mul_left K e
    _ ≤ (K*B)^(h+1) := by
      rw [mul_pow]
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hk (show 2≤h+1 by omega))

theorem controlled_scaled_growth (h P c d : ℕ) (hh : 1≤h) :
    growthFactor P c*(2+h+controlledDegree h P c d) ≤
      (growthFactor P c*(2+h+blockDegree h P c))^((h+1)^d) := by
  induction d with
  | zero=>simp [controlledDegree]
  | succ d ih=>
    exact (controlled_scaled_step h P c d hh).trans ((Nat.pow_le_pow_left ih (h+1)).trans_eq (by
      rw [←pow_mul,pow_succ]))

theorem controlled_initial (h P c : ℕ) :
    growthFactor P c*(2+h+blockDegree h P c) ≤ 2^(4+2*c+3*Nat.clog 2 (2+h+P)) := by
  let B:=2+h+P
  let T:=2^c
  have hb : 1≤B := by dsimp [B];omega
  have ht : 1≤T := Nat.one_le_two_pow
  have hp : P≤B := by dsimp [B];omega
  have hh : h≤B := by dsimp [B];omega
  have bt : B≤B*T := Nat.le_mul_of_pos_right _ ht
  have bb : B≤B^2 := by simpa only [pow_two] using Nat.le_mul_of_pos_right B hb
  have bt2 : B≤B^2*T := bb.trans (Nat.le_mul_of_pos_right _ ht)
  have k : growthFactor P c ≤ 4*B*T := by
    have e:=Nat.mul_le_mul_right T hp
    dsimp [growthFactor]
    change P*T+3≤_
    nlinarith
  have d : 2+h+blockDegree h P c ≤ 4*B^2*T := by
    have mul : h*P*T≤B^2*T := by
      simpa only [pow_two] using Nat.mul_le_mul_right T (Nat.mul_le_mul hh hp)
    dsimp [blockDegree]
    change 2+h+(h*P*T+h+2*P)≤_
    have small : 2+h+h+2*P≤3*B := by dsimp [B];omega
    nlinarith
  calc
    _ ≤ (4*B*T)*(4*B^2*T) := Nat.mul_le_mul k d
    _ = 16*T^2*B^3 := by ring
    _ ≤ 16*T^2*(2^Nat.clog 2 B)^3 := Nat.mul_le_mul_left _
      (Nat.pow_le_pow_left (Nat.le_pow_clog (by decide) B) 3)
    _ = _ := by
      dsimp [T,B]
      rw [←pow_mul,←pow_mul,pow_add,pow_add]
      ring

theorem controlled_rank_logarithm (h P c d : ℕ) (hh : 1≤h) :
    (controlledDegree h P c d+h).choose h ≤
      2^((h+1)^(d+1)*(4+2*c+3*Nat.clog 2 (2+h+P))) := by
  let K:=growthFactor P c*(2+h+blockDegree h P c)
  have hg : controlledDegree h P c d+h ≤ K^((h+1)^d) := by
    apply le_trans _ (controlled_scaled_growth h P c d hh)
    have hk : 1≤growthFactor P c := by unfold growthFactor;omega
    exact (by omega : controlledDegree h P c d+h≤2+h+controlledDegree h P c d).trans
      (Nat.le_mul_of_pos_left _ hk)
  have rank : (controlledDegree h P c d+h).choose h ≤ K^((h+1)^(d+1)) := by
    apply (Nat.choose_le_pow _ _).trans
    apply (Nat.pow_le_pow_left hg h).trans
    rw [←pow_mul,pow_succ]
    exact Nat.pow_le_pow_right (by dsimp [K,growthFactor];positivity)
      (Nat.mul_le_mul_left _ (by omega))
  exact rank.trans ((Nat.pow_le_pow_left (controlled_initial h P c) _).trans_eq (by
    rw [←pow_mul,Nat.mul_comm]))

#print axioms controlled_scaled_growth
#print axioms controlled_rank_logarithm

end Paper7.CorrelatedDegree
