import Paper7.WordMultiTapeComposition

/-! A reusable subroutine on a single real machine. A caller halt marked
as a call starts the callee; the callee halt returns to caller control.
Input preparation, tape positions and work-tape cleanup are physical data
of the calling state and are never supplied by an oracle. -/
namespace Paper7.WordSimulation.MultiTape.Subroutine
open Sequential
variable {q r k B : ℕ}

structure Interface (q r : ℕ) where
  calling : (Fin q→Bool)→Bool
  calleeControl : (Fin q→Bool)→Fin r→Bool
  resume : (Fin q→Bool)→(Fin r→Bool)→Fin q→Bool

def command (I : Interface q r) (L : Machine q k B) (R : Machine r k B)
    (v : Query (q+r+1) k B→Bool) : Option (Action (q+r+1) k B) :=
  let a:=fun i=>v (.inl (leftRef i))
  let b:=fun i=>v (.inl (rightRef i))
  if v (.inl (Fin.last (q+r))) then
    some (match R.table[code (rightQuery v)] with
      | some t=>⟨registers true a t.register,t.write,t.move⟩
      | none=>⟨registers false (I.resume a b) b,(fun i j=>v (.inr (i,j))),fun _=>1⟩)
  else
    match L.table[code (leftQuery v)] with
    | some t=>some ⟨registers false t.register b,t.write,t.move⟩
    | none=>if I.calling a then some ⟨registers true a (I.calleeControl a),
        (fun i j=>v (.inr (i,j))),fun _=>1⟩ else none

def machine (I : Interface q r) (L : Machine q k B) (R : Machine r k B) :
    Machine (q+r+1) k B := ⟨Vector.ofFn (fun i=>command I L R (decodeKey i))⟩

def enter (I : Interface q r) (C : Config q k B) : Config r k B := transfer (I.calleeControl C.register) C

def leave (I : Interface q r) (a : Fin q→Bool) (C : Config r k B) : Config q k B :=
  ⟨I.resume a C.register,C.head,C.tape⟩

theorem fetched (I : Interface q r) (L : Machine q k B) (R : Machine r k B)
    (C : Config (q+r+1) k B) :
    (machine I L R).table[code (read C)]=command I L R (read C) := by
  change (Vector.ofFn _)[(code (read C)).val]=_
  rw [Vector.getElem_ofFn,decode_code]

theorem step_left (I : Interface q r) (L : Machine q k B) (R : Machine r k B)
    (b : Fin r→Bool) (C : Config q k B) (active : L.table[code (read C)]≠none) :
    step (machine I L R) (leftState b C)=leftState b (step L C) := by
  obtain ⟨t,eq⟩:=Option.ne_none_iff_exists'.mp active
  have cmd:command I L R (read (leftState b C))=
      some ⟨registers false t.register b,t.write,t.move⟩:=by
    simp only [command,show read (leftState b C) (.inl (Fin.last (q+r)))=false by simp [read,leftState],
      Bool.false_eq_true,↓reduceIte,query_left,eq]
    simp only [read,leftState,Sum.elim_inl,registers_right]
  unfold step result
  rw [fetched,cmd,eq]
  rfl

theorem step_enter (I : Interface q r) (L : Machine q k B) (R : Machine r k B)
    (b : Fin r→Bool) (C : Config q k B)
    (stop : L.table[code (read C)]=none) (calling : I.calling C.register=true) :
    step (machine I L R) (leftState b C)=rightState C.register (enter I C) := by
  have cmd:command I L R (read (leftState b C))=
      some ⟨registers true C.register (I.calleeControl C.register),
        (fun i j=>C.tape i (C.head i) j),fun _=>1⟩:=by
    simp only [command,show read (leftState b C) (.inl (Fin.last (q+r)))=false by simp [read,leftState],
      Bool.false_eq_true,↓reduceIte,query_left,stop]
    simp only [read,leftState,Sum.elim_inl,registers_left,calling,↓reduceIte,Sum.elim_inr]
  unfold step result
  rw [fetched,cmd]
  simp only [Option.getD_some]
  apply Config.mk.injEq .. |>.mpr
  refine ⟨rfl,?_,?_⟩
  · funext i
    change C.head i+displacement 1=C.head i
    simp [displacement]
  · funext i z j
    change (if z=C.head i then C.tape i (C.head i) j else C.tape i z j)=C.tape i z j
    by_cases eq:z=C.head i <;> simp [eq]

theorem caller_stopped (I : Interface q r) (L : Machine q k B) (R : Machine r k B)
    (b : Fin r→Bool) (C : Config q k B)
    (stop : L.table[code (read C)]=none) (final : I.calling C.register=false) :
    (machine I L R).table[code (read (leftState b C))]=none := by
  rw [fetched]
  simp only [command,show read (leftState b C) (.inl (Fin.last (q+r)))=false by simp [read,leftState],
    Bool.false_eq_true,↓reduceIte,query_left,stop]
  simp only [read,leftState,Sum.elim_inl,registers_left,final,Bool.false_eq_true,↓reduceIte]

theorem step_right (I : Interface q r) (L : Machine q k B) (R : Machine r k B)
    (a : Fin q→Bool) (C : Config r k B) (active : R.table[code (read C)]≠none) :
    step (machine I L R) (rightState a C)=rightState a (step R C) := by
  obtain ⟨t,eq⟩:=Option.ne_none_iff_exists'.mp active
  have cmd:command I L R (read (rightState a C))=
      some ⟨registers true a t.register,t.write,t.move⟩:=by
    simp only [command,show read (rightState a C) (.inl (Fin.last (q+r)))=true by simp [read,rightState],
      ↓reduceIte,query_right,eq]
    simp only [read,rightState,Sum.elim_inl,registers_left]
  unfold step result
  rw [fetched,cmd,eq]
  rfl

theorem step_leave (I : Interface q r) (L : Machine q k B) (R : Machine r k B)
    (a : Fin q→Bool) (C : Config r k B) (stop : R.table[code (read C)]=none) :
    step (machine I L R) (rightState a C)=leftState C.register (leave I a C) := by
  have cmd:command I L R (read (rightState a C))=
      some ⟨registers false (I.resume a C.register) C.register,
        (fun i j=>C.tape i (C.head i) j),fun _=>1⟩:=by
    simp only [command,show read (rightState a C) (.inl (Fin.last (q+r)))=true by simp [read,rightState],
      ↓reduceIte,query_right,stop]
    simp only [read,rightState,Sum.elim_inl,registers_left,registers_right,Sum.elim_inr]
  unfold step result
  rw [fetched,cmd]
  simp only [Option.getD_some]
  apply Config.mk.injEq .. |>.mpr
  refine ⟨rfl,?_,?_⟩
  · funext i
    change C.head i+displacement 1=C.head i
    simp [displacement]
  · funext i z j
    change (if z=C.head i then C.tape i (C.head i) j else C.tape i z j)=C.tape i z j
    by_cases eq:z=C.head i <;> simp [eq]

theorem run_right (I : Interface q r) (L : Machine q k B) (R : Machine r k B)
    (a : Fin q→Bool) (C : Config r k B) (t : ℕ)
    (active : ∀j<t,R.table[code (read (run R C j))]≠none) :
    run (machine I L R) (rightState a C) t=rightState a (run R C t) := by
  induction t with
  | zero=>rfl
  | succ t ih=>
    rw [run,ih (fun j hj=>active j (by omega)),step_right I L R a _ (active t (by omega)),run]

theorem invocation (I : Interface q r) (L : Machine q k B) (R : Machine r k B)
    (b : Fin r→Bool) (C : Config q k B) (t : ℕ)
    (stop : L.table[code (read C)]=none) (calling : I.calling C.register=true)
    (callee : R.table[code (read (run R (enter I C) t))]=none) :
    ∃u,u≤t+2 ∧ run (machine I L R) (leftState b C) u=
      leftState (run R (enter I C) t).register (leave I C.register (run R (enter I C) t)) := by
  obtain ⟨s,small,active,halted,eq⟩:=earliest R (enter I C) t callee
  refine ⟨1+s+1,by omega,?_⟩
  rw [run,Sequential.run_add,show run (machine I L R) (leftState b C) 1=
    rightState C.register (enter I C) from step_enter I L R b C stop calling,
    run_right I L R C.register (enter I C) s active,step_leave I L R _ _ halted,eq]

#print axioms invocation
#print axioms caller_stopped
end Paper7.WordSimulation.MultiTape.Subroutine
