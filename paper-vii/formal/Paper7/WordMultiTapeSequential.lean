import Paper7.WordMultiTapeMachine
import Paper7.ReductionMachineCalls

/-! Sequential composition of two actual transition tables on the same
physical tapes. The only handoff step changes finite control; it neither
replaces a tape nor moves a head. -/
namespace Paper7.WordSimulation.MultiTape.Sequential
variable {q r k B : ℕ}

def registers (flag : Bool) (a : Fin q→Bool) (b : Fin r→Bool) : Fin (q+r+1)→Bool :=
  Fin.lastCases flag (Fin.addCases a b)

def leftRef (i : Fin q) : Fin (q+r+1) := (i.castAdd r).castSucc
def rightRef (i : Fin r) : Fin (q+r+1) := (i.natAdd q).castSucc

@[simp] theorem registers_left (flag : Bool) (a : Fin q→Bool) (b : Fin r→Bool) (i : Fin q) :
    registers flag a b (leftRef i)=a i := by simp [registers,leftRef]

@[simp] theorem registers_right (flag : Bool) (a : Fin q→Bool) (b : Fin r→Bool) (i : Fin r) :
    registers flag a b (rightRef i)=b i := by
  unfold registers rightRef
  rw [Fin.lastCases_castSucc]
  simp

@[simp] theorem registers_flag (flag : Bool) (a : Fin q→Bool) (b : Fin r→Bool) :
    registers flag a b (Fin.last (q+r))=flag := by simp [registers]

def leftQuery (v : Query (q+r+1) k B→Bool) : Query q k B→Bool :=
  Sum.elim (fun i=>v (.inl (leftRef i))) (fun p=>v (.inr p))

def rightQuery (v : Query (q+r+1) k B→Bool) : Query r k B→Bool :=
  Sum.elim (fun i=>v (.inl (rightRef i))) (fun p=>v (.inr p))

def leftState (b : Fin r→Bool) (C : Config q k B) : Config (q+r+1) k B :=
  ⟨registers false C.register b,C.head,C.tape⟩

def rightState (a : Fin q→Bool) (C : Config r k B) : Config (q+r+1) k B :=
  ⟨registers true a C.register,C.head,C.tape⟩

def transfer (b : Fin r→Bool) (C : Config q k B) : Config r k B :=
  ⟨b,C.head,C.tape⟩

def command (L : Machine q k B) (R : Machine r k B) (b : Fin r→Bool)
    (v : Query (q+r+1) k B→Bool) : Option (Action (q+r+1) k B) :=
  if v (.inl (Fin.last (q+r))) then
    (R.table[code (rightQuery v)]).map fun t=>
      ⟨registers true (fun i=>v (.inl (leftRef i))) t.register,t.write,t.move⟩
  else
    some (match L.table[code (leftQuery v)] with
      | some t=>⟨registers false t.register (fun i=>v (.inl (rightRef i))),t.write,t.move⟩
      | none=>⟨registers true (fun i=>v (.inl (leftRef i))) b,
          (fun i j=>v (.inr (i,j))),fun _=>1⟩)

def machine (L : Machine q k B) (R : Machine r k B) (b : Fin r→Bool) :
    Machine (q+r+1) k B := ⟨Vector.ofFn (fun i=>command L R b (decodeKey i))⟩

theorem fetched (L : Machine q k B) (R : Machine r k B) (b : Fin r→Bool)
    (C : Config (q+r+1) k B) :
    (machine L R b).table[code (read C)]=command L R b (read C) := by
  change (Vector.ofFn _)[(code (read C)).val]=_
  rw [Vector.getElem_ofFn,decode_code]

@[simp] theorem query_left (b : Fin r→Bool) (C : Config q k B) :
    leftQuery (read (leftState b C))=read C := by
  funext i
  cases i <;> simp [leftQuery,read,leftState]

@[simp] theorem query_right (a : Fin q→Bool) (C : Config r k B) :
    rightQuery (read (rightState a C))=read C := by
  funext i
  cases i <;> simp [rightQuery,read,rightState]

theorem step_left (L : Machine q k B) (R : Machine r k B) (b c : Fin r→Bool)
    (C : Config q k B) (active : L.table[code (read C)]≠none) :
    step (machine L R b) (leftState c C)=leftState c (step L C) := by
  obtain ⟨t,eq⟩:=Option.ne_none_iff_exists'.mp active
  have cmd:command L R b (read (leftState c C))=
      some ⟨registers false t.register c,t.write,t.move⟩:=by
    simp only [command,show read (leftState c C) (.inl (Fin.last (q+r)))=false by simp [read,leftState],
      Bool.false_eq_true,↓reduceIte,query_left,eq]
    simp only [read,leftState,Sum.elim_inl,registers_right]
  unfold step result
  rw [fetched,cmd,eq]
  rfl

theorem switch (L : Machine q k B) (R : Machine r k B) (b c : Fin r→Bool)
    (C : Config q k B) (stop : L.table[code (read C)]=none) :
    step (machine L R b) (leftState c C)=rightState C.register (transfer b C) := by
  have cmd:command L R b (read (leftState c C))=
      some ⟨registers true C.register b,(fun i j=>C.tape i (C.head i) j),fun _=>1⟩:=by
    simp only [command,show read (leftState c C) (.inl (Fin.last (q+r)))=false by simp [read,leftState],
      Bool.false_eq_true,↓reduceIte,query_left,stop]
    simp only [read,leftState,Sum.elim_inl,registers_left,Sum.elim_inr]
  unfold step result
  rw [fetched,cmd]
  simp only [Option.getD_some]
  apply Config.mk.injEq .. |>.mpr
  refine ⟨?_,?_,?_⟩
  · rfl
  · funext i
    change C.head i+displacement 1=C.head i
    simp [displacement]
  · funext i z j
    change (if z=C.head i then C.tape i (C.head i) j else C.tape i z j)=C.tape i z j
    by_cases eq:z=C.head i <;> simp [eq]

theorem step_right (L : Machine q k B) (R : Machine r k B) (b : Fin r→Bool)
    (a : Fin q→Bool) (C : Config r k B) :
    step (machine L R b) (rightState a C)=rightState a (step R C) := by
  cases eq:R.table[code (read C)] with
  | none=>
    have stop:(machine L R b).table[code (read (rightState a C))]=none:=by
      rw [fetched]
      simp only [command,show read (rightState a C) (.inl (Fin.last (q+r)))=true by simp [read,rightState],
        ↓reduceIte,query_right,eq,Option.map_none]
    rw [halted _ _ stop,halted _ _ eq]
  | some t=>
    have cmd:command L R b (read (rightState a C))=
        some ⟨registers true a t.register,t.write,t.move⟩:=by
      simp only [command,show read (rightState a C) (.inl (Fin.last (q+r)))=true by simp [read,rightState],
        ↓reduceIte,query_right,eq,Option.map_some]
      simp only [read,rightState,Sum.elim_inl,registers_left]
    unfold step result
    rw [fetched,cmd,eq]
    rfl

theorem run_right (L : Machine q k B) (R : Machine r k B) (b : Fin r→Bool)
    (a : Fin q→Bool) (C : Config r k B) (u : ℕ) :
    run (machine L R b) (rightState a C) u=rightState a (run R C u) := by
  induction u with
  | zero=>rfl
  | succ u ih=>rw [run,ih,step_right,run]

theorem run_left (L : Machine q k B) (R : Machine r k B) (b c : Fin r→Bool)
    (C : Config q k B) (t : ℕ)
    (active : ∀j<t,L.table[code (read (run L C j))]≠none) :
    run (machine L R b) (leftState c C) t=leftState c (run L C t) := by
  induction t with
  | zero=>rfl
  | succ t ih=>
    rw [run,ih (fun j hj=>active j (by omega)),step_left L R b c _ (active t (by omega)),run]

theorem execute (L : Machine q k B) (R : Machine r k B) (b c : Fin r→Bool)
    (C : Config q k B) (t u : ℕ)
    (active : ∀j<t,L.table[code (read (run L C j))]≠none)
    (stop : L.table[code (read (run L C t))]=none) :
    run (machine L R b) (leftState c C) (t+1+u)=
      rightState (run L C t).register (run R (transfer b (run L C t)) u) := by
  have add (M : Machine (q+r+1) k B) (s : Config (q+r+1) k B) (v w : ℕ) :
      run M s (v+w)=run M (run M s v) w:=by
    induction w with
    | zero=>rfl
    | succ w ih=>simpa only [Nat.add_succ,run] using congrArg (step M) ih
  rw [add,run,run_left L R b c C t active,switch L R b c _ stop,run_right]

#print axioms switch
#print axioms execute
end Paper7.WordSimulation.MultiTape.Sequential
