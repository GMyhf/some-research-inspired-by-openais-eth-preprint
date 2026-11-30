import Paper7.FinitePrecisionDigit
import Paper7.FinitePrecisionDepth

/-! Worst-case converse for the actual legal staged word instructions and a
fixed polynomial cap on the exponents. Each tested input is a canonical w-bit word. -/
namespace Paper7.AtomicProcessing
open FinitePrecision

theorem polynomial_log (w c a : ℕ) (hw : 0<w) (bound : a≤w^c) :
    Nat.log 2 (a+1) ≤ (c+1)*(Nat.log 2 (w+1)+1) := by
  let h := Nat.log 2 (w+1)+1
  have large : w<2^h := (Nat.lt_succ_self _).trans (Nat.lt_pow_succ_log_self (by decide : 1<2) (w+1))
  have wh : w^c ≤ (2^h)^c := Nat.pow_le_pow_left large.le _
  have cap : a+1≤(2^h)^c*2^h := by
    have one : 1≤(2^h)^c := Nat.one_le_pow _ _ (by positivity)
    have two : 2≤2^h := large.trans_le' hw
    nlinarith
  rw [←pow_succ,←pow_mul] at cap
  have le := Nat.log_mono_right (b:=2) cap
  rwa [Nat.log_pow (by decide : 1<2),Nat.mul_comm h] at le

theorem schedule_cap (caps : List ℕ) (w c : ℕ) (hw : 0<w) (bound : ∀a∈caps,a≤w^c) :
    depthOfSchedule caps ≤ caps.length*((c+1)*(Nat.log 2 (w+1)+1)) := by
  induction caps with
  | nil => simp [depthOfSchedule]
  | cons a caps ih =>
    rw [depthOfSchedule,List.length_cons,Nat.succ_mul]
    exact Nat.add_le_add (ih (fun t ht => bound t (by simp [ht]))) (polynomial_log _ _ _ hw (bound _ (by simp)))

theorem high_bit_lower (w c : ℕ) (positive : 0<w) (caps : List ℕ) (price : ∀a∈caps,a≤w^c)
    (program : Staged (fun _ : Unit => 2^w) caps 1
      (fun x => (digitTable (2^w) (w-1) x : Word 1))) :
    w-1 ≤ caps.length*((c+1)*(Nat.log 2 (w+1)+1)) := by
  obtain ⟨u,hu,path⟩ := staged_exists_path program
  have large : 2^(w-1)<2^w := Nat.pow_lt_pow_right (by decide : 1<2) (by omega)
  exact (digit_path_lower large path).trans (hu.trans (schedule_cap caps w c positive price))

end Paper7.AtomicProcessing
