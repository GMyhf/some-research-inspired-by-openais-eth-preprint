import Paper7.NormalBarrierSwitchFamily
import Mathlib.Data.List.Nodup

/-! A strict positive threshold changes once and a zero test at most
twice. A bounded number of switches on the actual list controls its
separated width by the fixed-degree power estimate. -/

namespace Paper7.ReadoutSwitches
open scoped BigOperators

theorem monotone_tail (D:ℝ→Bool) (mono:∀a b:ℝ,a≤b→D a=true→D b=true) (x:ℝ) (xs:List ℝ)
    (sorted:(x::xs).Pairwise (·<·)) : switches D (x::xs)≤(if D x then 0 else 1) :=  by
  cases xs with
  | nil => simp [switches]
  | cons y ys =>
    have pair := List.pairwise_cons.mp sorted
    have h := monotone_tail D mono y ys pair.2
    have forward := mono x y ((pair.1 y List.mem_cons_self).le)
    cases a:D x <;> cases b:D y <;> simp_all [switches]
termination_by xs.length

theorem threshold_switches (t:ℝ) (xs:List ℝ) (sorted:xs.Pairwise (·<·)) :
    switches (fun v => decide (t<v)) xs≤1 := by
  cases xs with
  | nil => simp [switches]
  | cons x xs =>
    have h := monotone_tail (fun v => decide (t<v)) (fun a b ab p => decide_eq_true ((of_decide_eq_true p).trans_le ab)) x xs sorted
    split at h <;> omega

theorem switch_charges (D:ℝ→Bool) (x:ℝ) (xs:List ℝ) :
    switches D (x::xs)+(if D x then 0 else 1)≤2*(x::xs).countP (fun t => !(D t)) := by
  cases xs with
  | nil => cases a:D x <;> simp [switches,a]
  | cons y ys =>
    have h := switch_charges D y ys
    rw [List.countP_cons] 
    cases a:D x <;> cases b:D y <;> simp only [a,b,Bool.false_eq_true,if_false,if_true,Bool.not_true,
      Bool.not_false,switches,Bool.true_eq_false] at h ⊢ <;> omega
termination_by xs.length

theorem zero_switches (z:ℝ) (xs:List ℝ) (unique:xs.Nodup) : switches (fun v => decide (v≠z)) xs≤2 := by
  classical
  cases xs with
  | nil => simp [switches]
  | cons x xs =>
    have c := List.nodup_iff_count_le_one.mp unique z
    have pred : (fun v:ℝ => !(decide (v≠z)))=(fun a => a==z) := by funext a; by_cases a=z <;> simp_all
    have h := switch_charges (fun v => decide (v≠z)) x xs
    rw [pred,←List.count_eq_countP] at h
    omega

theorem choose_word (h d:ℕ) : (h+d).choose d≤(h+1)^d := by
  induction d with
  | zero => simp
  | succ d ih =>
    have step : (h+d+1).choose (d+1)≤(h+1)*(h+d).choose d := by
      apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos d)
      rw [←Nat.succ_mul_choose_eq]
      have f : h+d+1≤(h+1)*(d+1) := by nlinarith
      simpa [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using Nat.mul_le_mul_right ((h+d).choose d) f
    rw [pow_succ']
    exact step.trans (Nat.mul_le_mul_left _ ih)

end Paper7.ReadoutSwitches

#print axioms Paper7.ReadoutSwitches.choose_word
#print axioms Paper7.ReadoutSwitches.zero_switches
