import CanonicalRagged

namespace SharpUpper.Canonical.Physical
inductive Mode | tag | payload | done | reject
  deriving DecidableEq
structure State where
  mode : Mode
  unread : Word
  reversed : Word

/-- A fixed cursor/stack instruction table; one tag read or payload move per clock. -/
def step (q : State) : State :=
  match q.mode, q.unread with
  | .tag, false :: xs => ⟨.done, xs, q.reversed⟩
  | .tag, true :: xs => ⟨.payload, xs, q.reversed⟩
  | .payload, b :: xs => ⟨.tag, xs, b :: q.reversed⟩
  | .tag, [] | .payload, [] => ⟨.reject, [], q.reversed⟩
  | _, _ => q

def run : Nat → State → State
  | 0, q => q
  | t + 1, q => run t (step q)

def usage (q : State) : Nat := q.unread.length + q.reversed.length

theorem step_space (q : State) : usage (step q) ≤ usage q := by
  rcases q with ⟨s,w,r⟩
  cases s with
  | tag =>
    cases w with
    | nil => exact le_rfl
    | cons b bs =>
      cases b <;> simp [step, usage]
  | payload =>
    cases w with
    | nil => exact le_rfl
    | cons b bs => simp [step, usage]; omega
  | done => exact le_rfl
  | reject => exact le_rfl
theorem prefix_space (t : Nat) (q : State) : usage (run t q) ≤ usage q := by
  induction t generalizing q with
  | zero => exact le_rfl
  | succ t ih => exact Nat.le_trans (ih (step q)) (step_space q)

theorem escaped_frame_execution (w tail rev : Word) :
    run (2*w.length+1) ⟨.tag, frame w ++ tail, rev⟩ =
      ⟨.done, tail, w.reverse ++ rev⟩ := by
  induction w generalizing rev with
  | nil => rfl
  | cons b bs ih =>
    have h : 2*(b::bs).length+1 = (2*bs.length+1)+1+1 := by simp; omega
    rw [h]
    change run (2*bs.length+1) ⟨.tag, frame bs ++ tail, b::rev⟩ = _
    rw [ih]
    simp [List.reverse_cons, List.append_assoc]

theorem escaped_frame_with_resources (w tail : Word) :
    let q : State := ⟨.tag, frame w ++ tail, []⟩
    run (2*w.length+1) q = ⟨.done, tail, w.reverse⟩ ∧
      ∀ t, usage (run t q) ≤ (frame w ++ tail).length := by
  dsimp
  refine ⟨by simpa using escaped_frame_execution w tail [], ?_⟩
  intro t
  simpa [usage] using prefix_space t ⟨.tag, frame w ++ tail, []⟩

#print axioms escaped_frame_execution
#print axioms escaped_frame_with_resources
end SharpUpper.Canonical.Physical



