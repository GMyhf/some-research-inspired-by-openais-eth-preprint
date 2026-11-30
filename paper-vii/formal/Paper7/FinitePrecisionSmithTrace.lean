import Paper7.FinitePrecisionSmithStep

/-! The finite elimination schedule and its global operation count. -/

namespace Paper7.FinitePrecision.SmithDigits

open TreeDescent.Elimination TreeDescent.Elimination.Computation

inductive Trace (p : ℕ) : ℕ → ℕ → Type where
  | noRows (n : ℕ) : Trace p 0 n
  | noCols (m : ℕ) : Trace p (m+1) 0
  | next {m n : ℕ} (head : Step p m n) (tail : Trace p m n) : Trace p (m+1) (n+1)

def smith (p : ℕ) : (m n : ℕ) → Rect p m n → Computation (Trace p m n)
  | 0, n, _ => pure (.noRows n)
  | m+1, 0, _ => pure (.noCols m)
  | m+1, n+1, B => (step B).bind fun h => (smith p m n h.tail).map (Trace.next h)

def Trace.Valid {p : ℕ} : {m n : ℕ} → Trace p m n → Rect p m n → Prop
  | _, _, .noRows _, _ | _, _, .noCols _, _ => True
  | _, _, .next h t, B => Correct B h ∧ t.Valid h.tail

theorem smith_valid {p : ℕ} (m n : ℕ) (B : Rect p m n) : (smith p m n B).value.Valid B := by
  induction m generalizing n with
  | zero => trivial
  | succ m ih =>
    cases n with
    | zero => trivial
    | succ n => exact ⟨step_correct _,ih _ _⟩

def Trace.pivots {p m n : ℕ} : Trace p m n → ℕ
  | .noRows _ | .noCols _ => 0
  | .next _ t => t.pivots+1

theorem Trace.pivots_eq {p m n : ℕ} (T : Trace p m n) : T.pivots = min m n := by
  induction T with
  | noRows | noCols => simp [Trace.pivots]
  | next h t ih => simp [Trace.pivots,ih,Nat.succ_min_succ]

/-- Word arithmetic, order comparisons and a separately implemented odd inverse
call per nonzero pivot. The count includes the assigned cost of each inverse call. -/
theorem smith_cubic {p : ℕ} (m n : ℕ) (B : Rect p m n) :
    (smith p m n B).steps ≤ 6*(m+n+1)^3 := by
  induction m generalizing n with
  | zero => exact Nat.zero_le _
  | succ m ih =>
    cases n with
    | zero => exact Nat.zero_le _
    | succ n =>
      change (step B).steps + (smith p m n (step B).value.tail).steps ≤ _
      have hs := step_cost B
      have ht := ih n (step B).value.tail
      nlinarith

end Paper7.FinitePrecision.SmithDigits

#print axioms Paper7.FinitePrecision.SmithDigits.smith_cubic
#print axioms Paper7.FinitePrecision.SmithDigits.smith_valid
