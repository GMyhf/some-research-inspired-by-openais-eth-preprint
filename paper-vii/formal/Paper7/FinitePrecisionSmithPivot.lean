import Paper7.FinitePrecisionSmithDigits
import Paper7.AlgebraTreeEliminationOps
import Paper7.AlgebraRectSmith

/-! A minimum over a rectangular matrix of actual binary residue entries.
The order table, row minima and outer minimum are each evaluated once. -/

namespace Paper7.FinitePrecision.SmithDigits

open scoped BigOperators
open TreeDescent.Elimination TreeDescent.Elimination.Computation

theorem power_dvd_word {p k : ℕ} (hk : k≤p) (x : Word p) :
    (2 : Word p)^k ∣ x ↔ k ≤ order x := by
  constructor
  · rintro ⟨y,hy⟩
    have eqn : ((2^k*y.val : ℕ) : Word p) = x := by
      simpa only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,ZMod.natCast_zmod_val] using hy.symm
    have e := congrArg ZMod.val eqn
    rw [ZMod.val_natCast] at e
    apply (pow_dvd_iff_le p x.val k hk).mp
    rw [←e]
    exact (Nat.dvd_mod_iff (Nat.pow_dvd_pow 2 hk)).mpr (dvd_mul_right ..)
  · intro h
    exact ⟨shift k x,(power_shift k x h).symm⟩

theorem divides_iff {p : ℕ} (x y : Word p) : x ∣ y ↔ order x ≤ order y := by
  constructor
  · intro h
    have d : (2 : Word p)^order x ∣ x := ⟨unitPart x,(reconstruct x).symm⟩
    exact (power_dvd_word (order_le p x.val) y).mp (d.trans h)
  · intro h
    exact ⟨quotient x y,(mul_quotient x y h).symm⟩

def minimum : (n : ℕ) → (Fin (n+1) → ℕ) → Computation (Fin (n+1))
  | 0, _ => pure 0
  | n+1, f => (minimum n (fun i => f i.succ)).bind fun i =>
    (primitive (decide (f 0 ≤ f i.succ))).map (fun head => if head then 0 else i.succ)

theorem minimum_steps (n : ℕ) (f : Fin (n+1) → ℕ) : (minimum n f).steps=n := by
  induction n with
  | zero => rfl
  | succ n ih => change (minimum n (fun i => f i.succ)).steps+1 = _; rw [ih]

theorem minimum_le (n : ℕ) (f : Fin (n+1) → ℕ) (j : Fin (n+1)) :
    f (minimum n f).value ≤ f j := by
  induction n with
  | zero => have hj : j=0 := Fin.ext (by omega); rw [hj]; exact le_rfl
  | succ n ih =>
    let i := (minimum n (fun j => f j.succ)).value
    by_cases h : f 0 ≤ f i.succ
    · have e : (minimum (n+1) f).value = 0 := by
        change (if decide (f 0 ≤ f i.succ) then 0 else i.succ) = _
        simp [h]
      rw [e]
      cases j using Fin.cases with
      | zero => exact le_rfl
      | succ j => exact h.trans (ih (fun j => f j.succ) j)
    · have e : (minimum (n+1) f).value = i.succ := by
        change (if decide (f 0 ≤ f i.succ) then 0 else i.succ) = _
        simp [h]
      rw [e]
      cases j using Fin.cases with
      | zero => omega
      | succ j => exact ih (fun j => f j.succ) j

def select {p m n : ℕ} (B : Matrix (Fin (m+1)) (Fin (n+1)) (Word p)) :=
  (table fun i => table fun j => primitive (order (B i j))).bind fun V =>
  (table fun i => minimum n (V i)).bind fun C =>
  (minimum m (fun i => V i (C i))).map fun i => (i,C i)

theorem select_le {p m n : ℕ} (B : Matrix (Fin (m+1)) (Fin (n+1)) (Word p))
    (i : Fin (m+1)) (j : Fin (n+1)) : order (B (select B).value.1 (select B).value.2) ≤ order (B i j) := by
  let C (i) := (minimum n (fun j => order (B i j))).value
  exact (minimum_le m (fun i => order (B i (C i))) i).trans (minimum_le n (fun j => order (B i j)) j)

theorem select_steps {p m n : ℕ} (B : Matrix (Fin (m+1)) (Fin (n+1)) (Word p)) :
    (select B).steps = (m+1)*(n+1) + (m+1)*n + m := by
  simp [select,table,Computation.bind,Computation.map,primitive,minimum_steps,Nat.add_assoc]

end Paper7.FinitePrecision.SmithDigits

#print axioms Paper7.FinitePrecision.SmithDigits.divides_iff
#print axioms Paper7.FinitePrecision.SmithDigits.select_le
#print axioms Paper7.FinitePrecision.SmithDigits.select_steps
