import Paper7.NativeDfsSavedContinuation

/-! A fixed finite table reads one real selector cell once, without
moving or rewriting tape data, and executes exactly the selected
ordinary table, including its own halt and arbitrary running time. -/
namespace Paper7.NativeDfsControl.Choice
open WordSimulation.MultiTape
variable {q r k B:ℕ}

def flags (start side:Bool) (a:Fin q→Bool) (b:Fin r→Bool):Fin (q+r+1+1)→Bool:=
  Fin.lastCases start (Sequential.registers side a b)
def queries (v:Query (q+r+1+1) k B→Bool):Query (q+r+1) k B→Bool:=
  Sum.elim (fun i=>v (.inl i.castSucc)) (fun p=>v (.inr p))
def make (start side:Bool) (a:Fin q→Bool) (b:Fin r→Bool) (heads:Fin k→ℤ) (cells:Fin k→ℤ→Fin B→Bool):Config (q+r+1+1) k B:=
  ⟨flags start side a b,heads,cells⟩
def laneL (b:Fin r→Bool) (C:Config q k B):=make true false C.register b C.head C.tape
def laneR (a:Fin q→Bool) (C:Config r k B):=make true true a C.register C.head C.tape
def command (L:Machine q k B) (R:Machine r k B) (tap:Fin k×Fin B) (v:Query (q+r+1+1) k B→Bool):Option (Action (q+r+1+1) k B):=
  let w:=queries v
  let a:=fun i=>w (.inl (Sequential.leftRef i));let b:=fun j=>w (.inl (Sequential.rightRef j))
  if v (.inl (Fin.last _)) then
    if w (.inl (Fin.last (q+r))) then (R.table[code (Sequential.rightQuery w)]).map (fun t=>⟨flags true true a t.register,t.write,t.move⟩)
    else (L.table[code (Sequential.leftQuery w)]).map (fun t=>⟨flags true false t.register b,t.write,t.move⟩)
  else some ⟨flags true (v (.inr tap)) a b,fun i h=>v (.inr (i,h)),fun _=>1⟩
def device (L:Machine q k B) (R:Machine r k B) (tap:Fin k×Fin B):Machine (q+r+1+1) k B:=
  ⟨Vector.ofFn (fun i=>command L R tap (decodeKey i))⟩

theorem fetched (L:Machine q k B) (R:Machine r k B) (tap:Fin k×Fin B) (C:Config (q+r+1+1) k B):
    (device L R tap).table[code (read C)]=command L R tap (read C):=by
  change (Vector.ofFn _)[(code (read C)).val]=_;rw [Vector.getElem_ofFn,decode_code]

theorem ls (b:Fin r→Bool) (C:Config q k B):Sequential.leftQuery (queries (read (laneL b C)))=read C:=by
  funext i;cases i <;>simp [Sequential.leftQuery,queries,WordSimulation.MultiTape.read,laneL,make,flags]
theorem rs (a:Fin q→Bool) (C:Config r k B):Sequential.rightQuery (queries (read (laneR a C)))=read C:=by
  funext i;cases i <;>simp [Sequential.rightQuery,queries,WordSimulation.MultiTape.read,laneR,make,flags]

theorem left_table (L:Machine q k B) (R:Machine r k B) (tap:Fin k×Fin B) (b:Fin r→Bool) (C:Config q k B):
    (device L R tap).table[code (read (laneL b C))]=(L.table[code (read C)]).map
      (fun t=>⟨flags true false t.register b,t.write,t.move⟩):=by
  rw [fetched,command]
  simp only [ls]
  simp [laneL,WordSimulation.MultiTape.read,make,flags,queries]
theorem right_table (L:Machine q k B) (R:Machine r k B) (tap:Fin k×Fin B) (a:Fin q→Bool) (C:Config r k B):
    (device L R tap).table[code (read (laneR a C))]=(R.table[code (read C)]).map
      (fun t=>⟨flags true true a t.register,t.write,t.move⟩):=by
  rw [fetched,command]
  simp only [rs]
  simp [laneR,WordSimulation.MultiTape.read,make,flags,queries]

theorem step_left (L:Machine q k B) (R:Machine r k B) (tap:Fin k×Fin B) (b:Fin r→Bool) (C:Config q k B):
    step (device L R tap) (laneL b C)=laneL b (step L C):=by
  cases e:L.table[code (read C)] with
  | none=>rw [halted _ _ (by rw [left_table,e];rfl),halted _ _ e]
  | some a=>unfold step result;rw [left_table,e];rfl
theorem step_right (L:Machine q k B) (R:Machine r k B) (tap:Fin k×Fin B) (a:Fin q→Bool) (C:Config r k B):
    step (device L R tap) (laneR a C)=laneR a (step R C):=by
  cases e:R.table[code (read C)] with
  | none=>rw [halted _ _ (by rw [right_table,e];rfl),halted _ _ e]
  | some t=>unfold step result;rw [right_table,e];rfl

theorem left_run (L:Machine q k B) (R:Machine r k B) (tap:Fin k×Fin B) (b:Fin r→Bool) (C:Config q k B) (t:ℕ):
    run (device L R tap) (laneL b C) t=laneL b (run L C t):=by
  induction t with
  | zero=>rfl
  | succ t ih=>rw [run,ih,step_left,run]
theorem right_run (L:Machine q k B) (R:Machine r k B) (tap:Fin k×Fin B) (a:Fin q→Bool) (C:Config r k B) (t:ℕ):
    run (device L R tap) (laneR a C) t=laneR a (run R C t):=by
  induction t with
  | zero=>rfl
  | succ t ih=>rw [run,ih,step_right,run]

theorem launch (L:Machine q k B) (R:Machine r k B) (tap:Fin k×Fin B) (a:Fin q→Bool) (b:Fin r→Bool)
    (heads:Fin k→ℤ) (cells:Fin k→ℤ→Fin B→Bool):
    step (device L R tap) (make false false a b heads cells)=make true (cells tap.1 (heads tap.1) tap.2) a b heads cells:=by
  let C:=make false false a b heads cells
  have cmd:command L R tap (read C)=some ⟨flags true (cells tap.1 (heads tap.1) tap.2) a b,
      fun i h=>cells i (heads i) h,fun _=>1⟩:=by simp [C,make,flags,WordSimulation.MultiTape.read,queries,command]
  change step (device L R tap) C=_
  unfold step result;rw [fetched,cmd];simp only [Option.getD_some]
  apply Config.mk.injEq .. |>.mpr
  refine ⟨rfl,?_,?_⟩
  · funext i;change heads i+displacement 1=heads i;simp [displacement]
  · funext i z h;change (if z=heads i then cells i (heads i) h else cells i z h)=_
    by_cases eq:z=heads i <;>simp [eq]

end Paper7.NativeDfsControl.Choice
#print axioms Paper7.NativeDfsControl.Choice.left_run
#print axioms Paper7.NativeDfsControl.Choice.right_run
#print axioms Paper7.NativeDfsControl.Choice.launch
