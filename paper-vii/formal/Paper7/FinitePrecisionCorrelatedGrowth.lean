import Paper7.FinitePrecisionCorrelatedSchedule
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Log

/-! An explicit uniform logarithmic bound for the correlated recurrence,
including variable depth. No unspecified asymptotic constant is used. -/

namespace Paper7.CorrelatedDegree

theorem degree_step (h P d : ℕ) : degree h P d ≤ degree h P (d+1) := by
  have hc : 1 ≤ (degree h P d+h).choose h := Nat.choose_pos (Nat.le_add_left h _)
  change degree h P d ≤ degree h P d*((degree h P d+h).choose h+2*P)
  exact Nat.le_mul_of_pos_right _ (by omega)

theorem degree_base (h P d : ℕ) : h+2*P ≤ degree h P d := by
  induction d with
  | zero=>rfl
  | succ d ih=>exact ih.trans (degree_step h P d)

theorem scaled_step (h P d : ℕ) (hh : 1≤h) :
    3*(2+h+degree h P (d+1)) ≤ (3*(2+h+degree h P d))^(h+1) := by
  let D:=degree h P d
  let B:=2+h+D
  have hd : h+2*P ≤ D := degree_base h P d
  have db : D≤B := by dsimp [B];omega
  have hb : 1≤B := by dsimp [B];omega
  have small : 2+h≤B := by dsimp [B];omega
  have cp : (D+h).choose h ≤ B^h :=
    (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left (by dsimp [B];omega) _)
  have a : D*(D+h).choose h ≤ B^(h+1) := by
    simpa only [pow_succ,mul_comm] using Nat.mul_le_mul db cp
  have b : D*(2*P) ≤ B^(h+1) := by
    have e : D*(2*P) ≤ B*B := Nat.mul_le_mul db (by dsimp [B];omega)
    exact e.trans (by simpa only [pow_two] using Nat.pow_le_pow_right hb (show 2≤h+1 by omega))
  have c : 2+h ≤ B^(h+1) := small.trans (by
    simpa only [pow_one] using Nat.pow_le_pow_right hb (show 1≤h+1 by omega))
  have e : 2+h+degree h P (d+1) ≤ 3*B^(h+1) := by
    change 2+h+D*((D+h).choose h+2*P) ≤ _
    rw [Nat.mul_add]
    omega
  calc
    3*(2+h+degree h P (d+1)) ≤ 9*B^(h+1) := by nlinarith
    _ ≤ (3*B)^(h+1) := by
      rw [mul_pow]
      exact Nat.mul_le_mul_right _ (by
        simpa using Nat.pow_le_pow_right (by decide : 1≤3) (show 2≤h+1 by omega))

theorem scaled_growth (h P d : ℕ) (hh : 1≤h) :
    3*(2+h+degree h P d) ≤ (3*(2+h+(h+2*P)))^((h+1)^d) := by
  induction d with
  | zero=>simp [degree]
  | succ d ih=>
    exact (scaled_step h P d hh).trans ((Nat.pow_le_pow_left ih (h+1)).trans_eq (by
      rw [←pow_mul,pow_succ]))

theorem rank_power (h P d : ℕ) (hh : 1≤h) :
    (degree h P d+h).choose h ≤ (3*(2+h+(h+2*P)))^((h+1)^(d+1)) := by
  let B:=3*(2+h+(h+2*P))
  have hd : degree h P d+h ≤ B^((h+1)^d) :=
    (by omega : degree h P d+h ≤ 3*(2+h+degree h P d)).trans (scaled_growth h P d hh)
  calc
    _ ≤ (degree h P d+h)^h := Nat.choose_le_pow _ _
    _ ≤ (B^((h+1)^d))^h := Nat.pow_le_pow_left hd _
    _ ≤ B^((h+1)^(d+1)) := by
      rw [←pow_mul,pow_succ]
      exact Nat.pow_le_pow_right (by dsimp [B];omega) (Nat.mul_le_mul_left _ (by omega))

theorem rank_logarithm (h P d : ℕ) (hh : 1≤h) :
    (degree h P d+h).choose h ≤
      2^((h+1)^(d+1)*(3+Nat.clog 2 (2+h+P))) := by
  have hb : 3*(2+h+(h+2*P)) ≤ 2^(3+Nat.clog 2 (2+h+P)) := by
    have e := Nat.mul_le_mul_left 8 (Nat.le_pow_clog (by decide : 1<2) (2+h+P))
    rw [pow_add]
    norm_num only [show (2:ℕ)^3=8 by decide]
    omega
  exact (rank_power h P d hh).trans ((Nat.pow_le_pow_left hb _).trans_eq (by
    rw [←pow_mul,Nat.mul_comm]))

#print axioms scaled_growth
#print axioms rank_logarithm

end Paper7.CorrelatedDegree
