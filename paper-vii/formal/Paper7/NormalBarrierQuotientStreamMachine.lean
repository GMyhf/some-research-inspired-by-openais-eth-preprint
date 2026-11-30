import Paper7.NormalBarrierQuotientPhysicalRound
import Paper7.NormalBarrierQuotientWalshRepeat
import Paper7.CircuitLanguageScratchClose

/-! The stream collector runs its small state transducer on the original work
tapes. A separate head appends each sample. The terminal record initiates
the physical rewind of the completed output. -/
namespace Paper7.NormalBarrier.QuotientRecovery.Collection.Stream
open WordSimulation.MultiTape CircuitLanguages CircuitLanguages.Preparation FiniteControl
open CircuitLanguages.Preparation.Scratch
open WalshTape.Repeat (fetch lookup_table step_from)

abbrev Phase := Fin 12
abbrev Glyph := Fin 2 → Bool
abbrev Tape := ℤ → Glyph

structure Worker where
  q : ℕ
  k : ℕ
  machine : Machine q k 2
  entry_ : Fin q → Bool
  src : Fin k

def frame (ph : Phase) (C : Config q k 2) (p : ℤ) (out : Tape) : Config (12+q) (k+1) 2 :=
  ⟨registers ph C.register,Fin.snoc C.head p,Fin.snoc C.tape out⟩
def inputs (v : Query (12+q) (k+1) 2 → Bool) : Query q k 2 → Bool :=
  Sum.elim (fun i => v (.inl (Fin.natAdd 12 i))) (fun j => v (.inr (j.1.castSucc,j.2)))
def emit (a : Action q k 2) (ph : Phase) (glyph : Glyph) (d : Fin 3) : Action (12+q) (k+1) 2 :=
  ⟨registers ph a.register,Fin.snoc a.write glyph,Fin.snoc a.move d⟩
def shift (m : Worker) (v : Query m.q m.k 2 → Bool) (d : Fin 3) : Action m.q m.k 2 :=
  {stationary v with register := m.entry_, move := fun j => if j=m.src then d else 1}

def dispatch (m : Worker) (ph : Phase) (v : Query m.q m.k 2 → Bool) (out : Glyph) :
    Option (Action (12+m.q) (m.k+1) 2) :=
  let move_ (c : Phase) (src dst : Fin 3) := some (emit (shift m v src) c out dst)
  match ph.val with
  | 0 => match m.machine.table[code v] with
    | some a => some (emit a 0 out 1)
    | none => move_ 1 2 1
  | 1 => move_ 2 2 1
  | 2 => move_ 3 2 1
  | 3 => some (emit (shift m v 2) 4 (dataBit (v (.inr (m.src,0)))) 2)
  | 4 => move_ 5 2 1
  | 5 => if v (.inr (m.src,0)) then move_ 10 1 0 else move_ 6 0 1
  | 6 => move_ 7 0 1
  | 7 => move_ 8 0 1
  | 8 => move_ 9 0 1
  | 9 => move_ 0 0 1
  | 10 => if out 1 then move_ 10 1 0 else move_ 11 1 2
  | _ => none
def control (m : Worker) (v : Query (12+m.q) (m.k+1) 2 → Bool) :=
  dispatch m (phase (v ∘ Sum.inl)) (inputs v) (fun h => v (.inr (Fin.last m.k,h)))
def machine (m : Worker) : Machine (12+m.q) (m.k+1) 2 :=
  ⟨Vector.ofFn (fun i => control m (decodeKey i))⟩

theorem command (m : Worker) (ph : Phase) (C : Config m.q m.k 2) (p : ℤ) (out : Tape) :
    fetch (machine m) (frame ph C p out) = dispatch m ph (read C) (out p) := by
  rw [machine,lookup_table,control]
  have read_ : inputs (read (frame ph C p out)) = read C := by
    funext i
    rcases i with i | ⟨i,k⟩ <;> simp [inputs,WordSimulation.MultiTape.read,frame,registers]
  have mode_ : (read (frame ph C p out)) ∘ Sum.inl = registers ph C.register := rfl
  have port : (fun h => read (frame ph C p out) (.inr (Fin.last m.k,h))) = out p := by
    funext h
    simp only [WordSimulation.MultiTape.read,Sum.elim_inr,frame,Fin.snoc_last]
  rw [mode_,phase_exact,read_,port]

def put (out : Tape) (p : ℤ) (x : Glyph) : Tape := fun z b => if z=p then x b else out z b
theorem act (m : Worker) (a : Action m.q m.k 2) (ph next : Phase) (C : Config m.q m.k 2)
    (p : ℤ) (out : Tape) (x : Glyph) (d : Fin 3) :
    applyAction (emit a next x d) (frame ph C p out) =
      frame next (applyAction a C) (p+displacement d) (put out p x) := by
  apply Config.mk.injEq .. |>.mpr
  refine ⟨rfl,?_,?_⟩
  · funext i
    refine Fin.lastCases ?_ (fun j => ?_) i <;>
      simp only [frame,applyAction,emit,Fin.snoc_last,Fin.snoc_castSucc]
  · funext i z k
    refine Fin.lastCases ?_ (fun j => ?_) i <;>
      simp only [frame,applyAction,emit,put,Fin.snoc_last,Fin.snoc_castSucc]

theorem keep (out : Tape) (p : ℤ) : put out p (out p) = out := by
  funext z b
  by_cases h : z=p <;> simp [put,h]

theorem active_step (m : Worker) (C : Config m.q m.k 2) (p : ℤ) (out : Tape)
    (go : m.machine.table[code (read C)] ≠ none) :
    step (machine m) (frame 0 C p out) = frame 0 (step m.machine C) p out := by
  cases eq_ : m.machine.table[code (read C)] with
  | none => contradiction
  | some a =>
    have inst : fetch (machine m) (frame 0 C p out) = some (emit a 0 (out p) 1) := by
      rw [command]; change (match m.machine.table[code (read C)] with | some a => _ | none => _) = _
      rw [eq_]
    have local_ : fetch m.machine C = some a := eq_
    rw [step_from inst,step_from local_,act,keep]
    simp [displacement]

theorem work (m : Worker) (C : Config m.q m.k 2) (p : ℤ) (out : Tape) (n : ℕ)
    (on_ : ∀ j < n, m.machine.table[code (read (run m.machine C j))] ≠ none) :
    run (machine m) (frame 0 C p out) n = frame 0 (run m.machine C n) p out := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [run,ih (fun j hj => on_ j (by omega)),active_step m _ p out (on_ n (by omega)),run]

end Paper7.NormalBarrier.QuotientRecovery.Collection.Stream

#print axioms Paper7.NormalBarrier.QuotientRecovery.Collection.Stream.work
