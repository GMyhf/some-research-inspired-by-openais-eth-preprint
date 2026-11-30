import Mathlib.Data.List.Basic
import Mathlib.Tactic

namespace ETHSharpOuter.Greedy

/-- First minimizer in the printed order, represented with a separate
head to exclude the unreachable empty candidate list. -/
def firstMin {R : Type*} (score : R → ℕ) (head : R) : List R → R
  | [] => head
  | next :: rest =>
    let tailMin := firstMin score next rest
    if score head ≤ score tailMin then head else tailMin

theorem firstMin_mem {R : Type*} (score : R → ℕ) (head : R) (rows : List R) :
    firstMin score head rows ∈ head :: rows := by
  induction rows generalizing head with
  | nil => simp [firstMin]
  | cons next rest ih =>
    simp only [firstMin]
    split
    · simp
    · exact List.mem_cons_of_mem _ (ih next)

theorem firstMin_le {R : Type*} (score : R → ℕ) (head r : R) (rows : List R)
    (hr : r ∈ head :: rows) :
    score (firstMin score head rows) ≤ score r := by
  induction rows generalizing head with
  | nil =>
    have e : r=head := by simpa using hr
    subst r
    rfl
  | cons next rest ih =>
    simp only [firstMin]
    split
    · rename_i h
      rcases List.mem_cons.mp hr with e | e
      · simp [e]
      · exact h.trans (ih next e)
    · rename_i h
      rcases List.mem_cons.mp hr with e | e
      · simpa [e] using (le_of_lt (Nat.lt_of_not_ge h))
      · exact ih next e

theorem minimum_full_counts {R : Type*} (head : R) (rows : List R)
    (baseline : ℕ) (falseCount : R → ℕ) (r : R) (hr : r ∈ head :: rows) :
    falseCount (firstMin (fun j => baseline + falseCount j) head rows) ≤ falseCount r := by
  have e := firstMin_le (fun j => baseline + falseCount j) head r rows hr
  change baseline + falseCount (firstMin (fun j => baseline + falseCount j) head rows) ≤ baseline + falseCount r at e
  omega

theorem firstMin_scale_le_sum {R : Type*}
    (score : R → ℕ) (head : R) (rows : List R) :
    (head :: rows).length * score (firstMin score head rows) ≤ ((head :: rows).map score).sum := by
  let a := score (firstMin score head rows)
  have hle (r : R) (hr : r ∈ head :: rows) : a ≤ score r := firstMin_le score head r rows hr
  have bound (ys : List R) (sub : ∀ x ∈ ys, x ∈ head :: rows) :
      ys.length*a ≤ (ys.map score).sum := by
    induction ys with
    | nil => simp
    | cons z rest ih =>
      have hz := hle z (sub z (by simp))
      have hh := ih (fun j hj => sub j (List.mem_cons_of_mem _ hj))
      simp only [List.length_cons, List.map_cons, List.sum_cons, Nat.add_mul, Nat.one_mul]
      omega
  exact bound _ (fun _ h => h)

theorem eliminate_after_three_rounds_per_variable (n : ℕ) (np : 0 < n) (bad : ℕ → ℕ)
    (start : bad 0 ≤ 2^n)
    (progress : ∀ j < 3*n, 4*bad (j+1) ≤ 3*bad j) :
    bad (3*n) = 0 := by
  have bound (j : ℕ) (hj : j ≤ 3*n) : 4^j * bad j ≤ 3^j * 2^n := by
    induction j with
    | zero => simpa using start
    | succ j ih =>
      have h : j < 3*n := by omega
      have a := Nat.mul_le_mul_left (4^j) (progress j h)
      have b := Nat.mul_le_mul_left 3 (ih (by omega))
      calc
        _ = 4^j * (4*bad (j+1)) := by rw [pow_succ]; ring
        _ ≤ 4^j * (3*bad j) := a
        _ = 3*(4^j*bad j) := by ring
        _ ≤ 3*(3^j*2^n) := b
        _ = _ := by rw [pow_succ]; ring
  have hn := bound (3*n) le_rfl
  have he : 3^(3*n)*2^n < (4:ℕ)^(3*n) := by
    rw [pow_mul,pow_mul,←mul_pow]
    exact Nat.pow_lt_pow_left (by decide) np.ne'
  by_contra! badpos
  have one : 1 ≤ bad (3*n) := by omega
  have mul := Nat.mul_le_mul_left (4^(3*n)) one
  omega

#print axioms firstMin_mem
#print axioms firstMin_le
#print axioms minimum_full_counts
#print axioms firstMin_scale_le_sum
#print axioms eliminate_after_three_rounds_per_variable
end ETHSharpOuter.Greedy

