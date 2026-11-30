import Paper7.CircuitOracleCountStreamsErase

/-! Time an actual ordinary oracle call, answer-cell write and query-tape
recovery. Each address is read from the written cells of the one oracle
port. The next call starts at cell zero with a completely blank port. -/
namespace Paper7.CircuitLanguages.Relativized.Counter.Streams
open WordSimulation.MultiTape

theorem address (c : Code r p) (x : Input) (s : State r p) (out : Word) (elapsed : ℕ) (room : s.reversed.length≤elapsed) :
    (machine c).scan (active x s out) 0 elapsed=s.reversed.reverse := by
  let C := active x s out
  let n := s.reversed.length
  have cells (z : ℤ) (b : Fin 2) : C.tape (machine c).port z b=outTape s.reversed z b := by
    change extend ((physical x s).tape) (outTape out) (port r).castSucc z b=_
    rw [inside]
    rfl
  have blankCell : C.tape (machine c).port ((0+n:ℕ):ℤ) 1=false := by rw [cells];apply blank;simp [n]
  change (machine c).scan C 0 elapsed=_
  rw [←Nat.add_sub_of_le room,(machine c).scan_blank _ 0 _ _ blankCell,←reverse_output s.reversed]
  apply RawWriter.scan_ofFn
  · intro j;rw [cells,Nat.zero_add];exact present _ j
  · intro j;rw [cells,Nat.zero_add]

theorem released (c : Code r p) (x : Input) (s : State r p) (out : Word) (A : Word→Bool) (t : ℕ) :
    (machine c).execute A t (wiping x s out) (s.reversed.length+1)=active x {s with reversed:=[]} out := by
  obtain ⟨pc,head,regs,w⟩ := s
  induction w generalizing t with
  | nil =>
    change (machine c).tick A t (wiping x _ out)=_
    rw [Machine.tick,wipe_command]
    exact cleared ..
  | cons b w ih =>
    let s : State r p := ⟨pc,head,regs,b::w⟩
    let s' : State r p := ⟨pc,head,regs,w⟩
    have move : (machine c).tick A t (wiping x s out)=wiping x s' out := by
      rw [Machine.tick,wipe_command];exact erasing x s out b w rfl
    change (machine c).execute A (t+1) ((machine c).tick A t (wiping x s out)) (w.length+1)=_
    rw [move]
    exact ih (t+1)

theorem submitted (c : Code r p) (x : Input) (s : State r p) (out : Word) (A : Word→Bool) (elapsed : ℕ)
    (room : s.reversed.length≤elapsed) (no yes : Fin p) (op : c.fetch s.pc (snapshot x s)=.ask no yes) :
    let b := A s.reversed.reverse
    let next : State r p := ⟨if b then yes else no,s.input,s.counter,[]⟩
    (machine c).execute A elapsed (active x s out) (s.reversed.length+2)=active x next (b::out) := by
  let b := A s.reversed.reverse
  let target := if b then yes else no
  let stepState := {s with pc:=target}
  have live : (machine c).tick A elapsed (active x s out)=wiping x stepState (b::out) := by
    rw [Machine.tick,commands,op,address _ _ _ _ _ room]
    cases truth : A s.reversed.reverse
    · simpa [stepState,target,b,truth] using saved_answer x s out no false
    · simpa [stepState,target,b,truth] using saved_answer x s out yes true
  change (machine c).execute A (elapsed+1) ((machine c).tick A elapsed (active x s out)) (s.reversed.length+1)=_
  rw [live]
  exact released c x stepState (b::out) A (elapsed+1)

theorem edited (c : Code r p) (x : Input) (s : State r p) (out : Word) (A : Word→Bool) (t : ℕ)
    (e : Edit r p) (op : c.fetch s.pc (snapshot x s)=.move e) :
    (machine c).tick A t (active x s out)=active x (edit s e) out := by
  rw [Machine.tick,commands,op]
  exact (local_apply ..).trans (congrArg (fun C=>headTape C false out) (edit_exact ..))

end Paper7.CircuitLanguages.Relativized.Counter.Streams
#print axioms Paper7.CircuitLanguages.Relativized.Counter.Streams.released
#print axioms Paper7.CircuitLanguages.Relativized.Counter.Streams.submitted
