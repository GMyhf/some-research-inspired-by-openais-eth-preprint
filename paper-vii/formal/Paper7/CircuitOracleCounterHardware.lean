import Paper7.CircuitOracleCounterState

/-! Each controller instruction is a literal single transition of the
ordinary oracle machine. Counter arithmetic updates actual tape-head
positions, copied input remains intact, and emitting appends one cell. -/

namespace Paper7.CircuitLanguages.Relativized.Counter
open WordSimulation.MultiTape

abbrev TapeCount (r : ℕ) := r+1+1
abbrev Key (r p : ℕ) := Query (p+1) (TapeCount r) 2
abbrev Physical (r p : ℕ) := Config (p+1) (TapeCount r) 2
def port (r : ℕ) : Fin (TapeCount r) := (0 : Fin (r+1)).succ

def sentinel (z : ℤ) (b : Fin 2) := decide (z=0 ∧ b=1)

def physical (x : ReductionLanguages.Input) (s : State r p) : Physical r p :=
  ⟨control s.pc,Fin.cons s.input (Fin.cons (s.reversed.length:ℤ) (fun j => (s.counter j:ℤ))),
    Fin.cons (RawWriter.sourceCell x) (Fin.cons (outTape s.reversed) (fun _ => sentinel))⟩

def viewed (v : Key r p→Bool) : Snap r :=
  ⟨v (.inr (0,0)),v (.inr (0,1)),fun j => v (.inr (j.succ.succ,1))⟩

theorem snapshot_exact (x : ReductionLanguages.Input) (s : State r p) :
    viewed (WordSimulation.MultiTape.read (physical x s))=snapshot x s := by
  simp [viewed,WordSimulation.MultiTape.read,physical,sentinel,snapshot,Fin.cons_succ]

def writeOut (v : Key r p→Bool) (e : Option Bool) (b : Fin 2) := match e with
  | none => v (.inr (port r,b))
  | some x => if b=0 then x else true

def action (v : Key r p→Bool) (e : Edit r p) : Action (p+1) (TapeCount r) 2 :=
  ⟨control e.dest,Fin.cons (fun b => v (.inr (0,b))) (Fin.cons (writeOut v e.emit) (fun j b => v (.inr (j.succ.succ,b)))),
    Fin.cons e.input.code (Fin.cons (if e.emit.isSome then 2 else 1)
      (fun j => ((e.counter j).guarded ((viewed v).zero j)).code))⟩

def retain (v : Key r p→Bool) (dest : Fin p) : Action (p+1) (TapeCount r) 2 :=
  ⟨control dest,fun j b => v (.inr (j,b)),fun _ => 1⟩

def prepare (c : Code r p) (v : Key r p→Bool) : Action (p+1) (TapeCount r) 2 :=
  ⟨control c.first,Fin.cons (fun b => v (.inr (0,b))) (Fin.cons (fun b => v (.inr (port r,b))) (fun _ => sentinel 0)),fun _ => 1⟩

def select (c : Code r p) (v : Key r p→Bool) : Command (p+1) (TapeCount r) :=
  if v (.inl 0) then match c.fetch (recover c (fun j => v (.inl j))) (viewed v) with
    | .stop => .halt
    | .move e => .localOp (action v e)
    | .ask no yes => .ask (retain v no) (retain v yes)
  else .localOp (prepare c v)

def machine (c : Code r p) : Machine (p+1) (TapeCount r) where
  table := Vector.ofFn (fun i => select c (decodeKey i))
  port := port r
  separate := by simp [port]
  control _ := false
  accept := c.accepting.succ

theorem command (c : Code r p) (s : Physical r p) : (machine c).command s=select c (WordSimulation.MultiTape.read s) := by
  change (Vector.ofFn (fun i => select c (decodeKey i)))[(code (WordSimulation.MultiTape.read s)).val]=_
  rw [Vector.getElem_ofFn]
  exact congrArg _ (decode_code _)

theorem program_command (c : Code r p) (x : ReductionLanguages.Input) (s : State r p) :
    (machine c).command (physical x s)=match c.fetch s.pc (snapshot x s) with
    | .stop => .halt
    | .move e => .localOp (action (WordSimulation.MultiTape.read (physical x s)) e)
    | .ask no yes => .ask (retain (WordSimulation.MultiTape.read (physical x s)) no) (retain (WordSimulation.MultiTape.read (physical x s)) yes) := by
  rw [command,select,snapshot_exact]
  change (if true then _ else _)=_
  rw [if_pos rfl]
  change (match c.fetch (recover c (control s.pc)) _ with | .stop => _ | .move e => _ | .ask no yes => _) = _
  rw [recover_control]

theorem edit_exact (x : ReductionLanguages.Input) (s : State r p) (e : Edit r p) :
    applyAction (action (WordSimulation.MultiTape.read (physical x s)) e) (physical x s)=physical x (edit s e) := by
  apply ReductionLanguages.config_ext
  · rfl
  · funext j
    refine Fin.cases rfl (fun j => ?_) j
    refine Fin.cases ?_ (fun j => ?_) j
    · cases h : e.emit <;> simp [applyAction,physical,action,edit,h,emit,displacement]
    · change (s.counter j:ℤ)+displacement _=_
      simp only [action,Fin.cons_succ,snapshot_exact,snapshot]
      exact moved (e.counter j) (s.counter j)
  · funext j z b
    refine Fin.cases ?_ (fun j => ?_) j
    · change (if z=s.input then RawWriter.sourceCell x s.input b else RawWriter.sourceCell x z b)=_
      by_cases h : z=s.input <;> simp [h,physical,edit]
    · refine Fin.cases ?_ (fun j => ?_) j
      · cases h : e.emit with
        | none =>
          change (if z=(s.reversed.length:ℤ) then writeOut _ e.emit b else outTape s.reversed z b)=outTape (emit e.emit _) z b
          rw [h]
          change (if z=(s.reversed.length:ℤ) then outTape s.reversed (s.reversed.length:ℤ) b else outTape s.reversed z b)=_
          by_cases h : z=(s.reversed.length:ℤ) <;> simp [h,emit]
        | some bit => simp [applyAction,action,h,physical,edit,emit,writeOut,outTape]
      · change (if z=(s.counter j:ℤ) then sentinel (s.counter j:ℤ) b else sentinel z b)=sentinel z b
        by_cases h : z=(s.counter j:ℤ) <;> simp [h]

theorem retained (x : ReductionLanguages.Input) (s : State r p) (i : Fin p) :
    applyAction (retain (WordSimulation.MultiTape.read (physical x s)) i) (physical x s)=physical x {s with pc:=i} := by
  apply ReductionLanguages.config_ext
  · rfl
  · funext j; simp [applyAction,retain,displacement,physical]
  · funext j z b
    change (if z=(physical x s).head j then (physical x s).tape j ((physical x s).head j) b else (physical x s).tape j z b)=(physical x s).tape j z b
    by_cases h : z=(physical x s).head j <;> simp [h]

end Paper7.CircuitLanguages.Relativized.Counter
#print axioms Paper7.CircuitLanguages.Relativized.Counter.edit_exact
