import Paper7.CircuitOracleStageSearch
import Paper7.CircuitOracleEnumeration

/-! A single computably specified increasing sequence of finite raw
tables. Every ordinary oracle machine fails at arbitrarily large
lengths in the completed, unique, same-oracle world. -/

namespace Paper7.CircuitLanguages.Relativized.Stage

structure Regime (P : Scheme) where
  w : ℕ→ℕ
  D : ℕ→ℕ
  T : ℕ→ℕ
  cutoff : ℕ
  large : ∀n,cutoff≤n → Bounds P n (w n) (D n) (T n)

namespace Regime
variable {P : Scheme} (R : Regime P)

def lengthAt : ℕ→ℕ
  | 0 => R.cutoff
  | s+1 => max (lengthAt s+1) (R.T (lengthAt s)+1)

theorem length_succ (s : ℕ) : R.lengthAt s<R.lengthAt (s+1) := Nat.le_max_left .. 

theorem past (s : ℕ) : R.T (R.lengthAt s)<R.lengthAt (s+1) := Nat.le_max_right ..

theorem monotone : Monotone R.lengthAt := monotone_nat_of_le_succ (fun n => (R.length_succ n).le)

theorem at_least (s : ℕ) : s≤R.lengthAt s := by
  induction s with
  | zero => exact Nat.zero_le _
  | succ s ih => exact Nat.succ_le_of_lt (ih.trans_lt (R.length_succ s))

theorem valid (s : ℕ) : Bounds P (R.lengthAt s) (R.w (R.lengthAt s)) (R.D (R.lengthAt s)) (R.T (R.lengthAt s)) :=
  R.large _ (R.monotone (Nat.zero_le s))

theorem time_ge (s : ℕ) : R.lengthAt s≤R.T (R.lengthAt s) := by
  have h := (R.valid s).fit
  omega

def patch (s : ℕ) (base : Raw→Bool) :=
  let m := schedule s
  let n := R.lengthAt s
  install base n (R.w n) (chooseWorld P m.2.2 base n (R.w n) (R.T n))

def tables : ℕ→Raw→Bool
  | 0 => fun _ => false
  | s+1 => R.patch s (tables s)

theorem next_same (i s : ℕ) (after : i<s) (v : Raw) (short : (raw v.1 v.2).length≤R.T (R.lengthAt i)) :
    R.tables (s+1) v=R.tables s v := by
  have later := (R.past i).trans_le (R.monotone after)
  dsimp only [tables,patch]
  apply below
  omega

theorem stable (i j : ℕ) (later : i+1≤j) (v : Raw) (short : (raw v.1 v.2).length≤R.T (R.lengthAt i)) :
    R.tables j v=R.tables (i+1) v := by
  induction j, later using Nat.le_induction with
  | base => rfl
  | succ s hl ih => exact (R.next_same i s hl v short).trans ih

def full (v : Raw) : Bool := R.tables ((raw v.1 v.2).length+1) v

theorem full_frozen (i : ℕ) (v : Raw) (short : (raw v.1 v.2).length≤R.T (R.lengthAt i)) :
    R.tables (i+1) v=R.full v := by
  let L := (raw v.1 v.2).length
  let j := max (i+1) (L+1)
  have left := R.stable i j (Nat.le_max_left ..) v short
  have right := R.stable L j (Nat.le_max_right ..) v ((R.at_least L).trans (R.time_ge L))
  exact left.symm.trans right

theorem failed_stage (s : ℕ) :
    ∃i : Fin (2^(R.lengthAt s)), answerAt P (schedule s).2.2 R.full (R.lengthAt s) (R.T (R.lengthAt s)) i≠
      rowValue P R.full (R.lengthAt s) (R.w (R.lengthAt s)) i := by
  obtain ⟨i,bad⟩ := choose_exact P (schedule s).2.2 (R.tables s) _ _ _ _ (R.valid s)
  exact ⟨i,bad R.full (R.full_frozen s)⟩

theorem diagonal (M : Packed) (cutoff : ℕ) :
    ∃n,cutoff≤n ∧ ∃i : Fin (2^n),answerAt P M.2.2 R.full n (R.T n) i≠rowValue P R.full n (R.w n) i := by
  obtain ⟨s,late,eq⟩ := fair M cutoff
  have bad := R.failed_stage s
  rw [eq] at bad
  exact ⟨R.lengthAt s,late.trans (R.at_least s),bad⟩

end Regime
end Paper7.CircuitLanguages.Relativized.Stage
#print axioms Paper7.CircuitLanguages.Relativized.Stage.Regime.full_frozen
#print axioms Paper7.CircuitLanguages.Relativized.Stage.Regime.diagonal
