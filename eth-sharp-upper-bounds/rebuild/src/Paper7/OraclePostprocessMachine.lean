import Paper7.CircuitOraclePhysicalSequential

/-! Continue a genuine oracle computation with ordinary postprocessing
on the unchanged physical tapes. The query port is that of the first
phase and every real oracle query retains its true elapsed clock. -/
namespace Paper7.CircuitLanguages.Relativized.Postprocess
open WordSimulation WordSimulation.MultiTape Sequential Preparation

def entry (L : Relativized.Machine q k) (R : MultiTape.Machine r k 2) (rc : Fin r→Bool)
    (v : Query (q+r+1) k 2→Bool):Command (q+r+1) k:=
  if v (.inl (Fin.last (q+r))) then Handoff.localCommand (Sequential.command (erase L) R rc v)
  else match L.table[MultiTape.code (leftQuery v)] with
    | .halt=>.localOp ⟨registers true (fun i=>v (.inl (leftRef i))) rc,
        (fun i j=>v (.inr (i,j))),fun _=>1⟩
    | .localOp a=>.localOp ⟨registers false a.register (fun i=>v (.inl (rightRef i))),a.write,a.move⟩
    | .ask a b=>.ask
        ⟨registers false a.register (fun i=>v (.inl (rightRef i))),a.write,a.move⟩
        ⟨registers false b.register (fun i=>v (.inl (rightRef i))),b.write,b.move⟩

def machine (L : Relativized.Machine q k) (R : MultiTape.Machine r k 2) (rc : Fin r→Bool) (out : Fin r):
    Relativized.Machine (q+r+1) k:=
  ⟨Vector.ofFn (fun i=>entry L R rc (decodeKey i)),L.port,L.separate,
    registers false L.control (fun _=>false),rightRef out⟩

theorem fetch (L : Relativized.Machine q k) (R : MultiTape.Machine r k 2) (rc : Fin r→Bool) (out : Fin r)
    (C : Config (q+r+1) k 2):
    (machine L R rc out).command C=entry L R rc (read C):=by
  change (Vector.ofFn _)[(MultiTape.code (read C)).val]=_
  rw [Vector.getElem_ofFn,decode_code]

theorem left_scan (L : Relativized.Machine q k) (R : MultiTape.Machine r k 2) (rc : Fin r→Bool) (out : Fin r)
    (b : Fin r→Bool) (C : Config q k 2) (i t : ℕ):
    (machine L R rc out).scan (leftState b C) i t=L.scan C i t:=by
  induction t generalizing i with
  | zero=>rfl
  | succ t ih=>
    simp only [Machine.scan]
    change (if C.tape L.port (i:ℤ) 1 then C.tape L.port (i:ℤ) 0::_ else [])=_
    rw [ih]

theorem left_tick (L : Relativized.Machine q k) (R : MultiTape.Machine r k 2) (rc : Fin r→Bool) (out : Fin r)
    (A : Word→Bool) (t : ℕ) (b : Fin r→Bool) (C : Config q k 2) (live : L.command C≠.halt):
    (machine L R rc out).tick A t (leftState b C)=leftState b (L.tick A t C):=by
  have off : read (leftState b C) (.inl (Fin.last (q+r)))=false:=by simp [MultiTape.read,leftState]
  rw [Machine.tick,fetch,entry,off]
  simp only [Bool.false_eq_true,if_false,query_left]
  rw [show L.table[MultiTape.code (read C)]=L.command C from rfl]
  have keep : (fun i : Fin r=>read (leftState b C) (.inl (rightRef i)))=b:=by
    funext i;simp [MultiTape.read,leftState]
  rw [keep]
  cases command_:L.command C with
  | halt=>exact False.elim (live command_)
  | localOp a=>simp only [Machine.tick,command_];rfl
  | ask a c=>
    simp only [Machine.tick,command_,left_scan]
    split <;> rfl

theorem switched (L : Relativized.Machine q k) (R : MultiTape.Machine r k 2) (rc : Fin r→Bool) (out : Fin r)
    (A : Word→Bool) (t : ℕ) (b : Fin r→Bool) (C : Config q k 2) (halt : L.command C=.halt):
    (machine L R rc out).tick A t (leftState b C)=rightState C.register (transfer rc C):=by
  have off : read (leftState b C) (.inl (Fin.last (q+r)))=false:=by simp [MultiTape.read,leftState]
  rw [Machine.tick,fetch,entry,off]
  simp only [Bool.false_eq_true,if_false,query_left]
  rw [show L.table[MultiTape.code (read C)]=.halt from halt]
  have keep : (fun i : Fin q=>read (leftState b C) (.inl (leftRef i)))=C.register:=by
    funext i;simp [MultiTape.read,leftState]
  rw [keep]
  apply Config.mk.injEq .. |>.mpr
  refine ⟨?_,?_,?_⟩
  · rfl
  · funext i
    change C.head i+displacement 1=C.head i
    simp [displacement]
  · funext i z j
    change (if z=C.head i then C.tape i (C.head i) j else C.tape i z j)=C.tape i z j
    by_cases eq:z=C.head i <;> simp [eq]

theorem right_tick (L : Relativized.Machine q k) (R : MultiTape.Machine r k 2) (rc : Fin r→Bool) (out : Fin r)
    (A : Word→Bool) (t : ℕ) (a : Fin q→Bool) (C : Config r k 2):
    (machine L R rc out).tick A t (rightState a C)=rightState a (MultiTape.step R C):=by
  have on : read (rightState a C) (.inl (Fin.last (q+r)))=true:=by simp [MultiTape.read,rightState]
  rw [Machine.tick,fetch,entry,on]
  simp only [if_true,Sequential.command,on,if_true,query_right]
  have keep : (fun i : Fin q=>read (rightState a C) (.inl (leftRef i)))=a:=by
    funext i;simp [MultiTape.read,rightState]
  rw [keep]
  cases value_:R.table[MultiTape.code (read C)] with
  | none=>
    rw [Option.map_none]
    change rightState a C=rightState a (MultiTape.step R C)
    rw [MultiTape.halted _ _ value_]
  | some z=>
    rw [Option.map_some]
    change applyAction _ (rightState a C)=rightState a (MultiTape.step R C)
    rw [MultiTape.step,MultiTape.result,value_]
    rfl

theorem right_stop (L : Relativized.Machine q k) (R : MultiTape.Machine r k 2) (rc : Fin r→Bool) (out : Fin r)
    (a : Fin q→Bool) (C : Config r k 2) (halt : R.table[MultiTape.code (read C)]=none):
    (machine L R rc out).command (rightState a C)=.halt:=by
  have on : read (rightState a C) (.inl (Fin.last (q+r)))=true:=by simp [MultiTape.read,rightState]
  rw [fetch,entry,on]
  simp only [if_true,Sequential.command,on,if_true,query_right,halt,Option.map_none,Handoff.localCommand]

#print axioms left_tick
#print axioms right_tick
end Paper7.CircuitLanguages.Relativized.Postprocess
