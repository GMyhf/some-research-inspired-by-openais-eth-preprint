import Paper7.CircuitLanguagePhysicalPreimage

/-! Read a validity bit in front of a candidate original-verifier word.
On zero the fixed ordinary machine halts rejecting. On one it erases
the tag's cell and advances into the underlying word. Translation
invariance of two-sided tapes includes visits left of the old origin. -/
namespace Paper7.CircuitLanguages.Preparation.TaggedCallee
open WordSimulation.MultiTape ReductionLanguages

def translated (d : Fin k→ℤ) (C : Config q k B) : Config q k B :=
  ⟨C.register,fun j=>C.head j+d j,fun j z=>C.tape j (z-d j)⟩

theorem seen (d : Fin k→ℤ) (C : Config q k B) : read (translated d C)=read C := by
  funext i
  rcases i with i|⟨j,b⟩ <;> simp [translated,WordSimulation.MultiTape.read]

theorem action (d : Fin k→ℤ) (C : Config q k B) (a : Action q k B) :
    applyAction a (translated d C)=translated d (applyAction a C) := by
  apply config_ext
  · rfl
  · funext j;change C.head j+d j+_=C.head j+_+d j;omega
  · funext j z b
    change (if z=C.head j+d j then _ else _)=(if z-d j=C.head j then _ else _)
    by_cases eq : z=C.head j+d j <;> simp [translated,eq,show z-d j=C.head j ↔ z=C.head j+d j by omega]

theorem local_run (M : WordSimulation.MultiTape.Machine q k B) (d : Fin k→ℤ) (C : Config q k B) (t : ℕ) :
    run M (translated d C) t=translated d (run M C t) := by
  induction t with
  | zero => rfl
  | succ t ih => rw [run,ih,step,seen,action];rfl

def registers (v : Fin q→Bool) : Fin (q+1)→Bool := Fin.lastCases true v
def base (i : Fin q) := i.castSucc
def active (C : Config q k 2) : Config (q+1) k 2 := ⟨registers C.register,C.head,C.tape⟩

def query (v : Query (q+1) k 2→Bool) : Query q k 2→Bool :=
  Sum.elim (fun i=>v (.inl (base i))) (fun j=>v (.inr j))

def liftAction (a : Action q k 2) : Action (q+1) k 2 := ⟨registers a.register,a.write,a.move⟩

def enter (D : Decider) (i : Fin D.k) (v : Query (D.q+1) D.k 2→Bool) : Action (D.q+1) D.k 2 :=
  ⟨registers D.control,fun j b=>if j=i then false else v (.inr (j,b)),fun j=>if j=i then 2 else 1⟩

def command (D : Decider) (i : Fin D.k) (v : Query (D.q+1) D.k 2→Bool) :=
  if v (.inl (Fin.last D.q)) then (D.machine.table[code (query v)]).map liftAction
  else if v (.inr (i,1)) && v (.inr (i,0)) then some (enter D i v) else none

def decider (D : Decider) (positive : 0<D.k) : Decider :=
  ⟨D.q+1,D.k,⟨Vector.ofFn (fun i=>command D ⟨0,positive⟩ (decodeKey i))⟩,fun _=>false,base D.accept⟩

theorem table (D : Decider) (pos : 0<D.k) (C : Config (D.q+1) D.k 2) :
    (decider D pos).machine.table[code (read C)]=command D ⟨0,pos⟩ (read C) := by
  change (Vector.ofFn _)[(code (read C)).val]=_
  rw [Vector.getElem_ofFn]
  exact congrArg (command D ⟨0,pos⟩) (decode_code _)

theorem located (C : Config q k 2) : query (read (active C))=read C := by
  funext j
  rcases j with z|z <;> simp [query,active,WordSimulation.MultiTape.read,registers,base]

theorem commands (D : Decider) (pos : 0<D.k) (C : Config D.q D.k 2) :
    (decider D pos).machine.table[code (read (active C))]=(D.machine.table[code (read C)]).map liftAction := by
  rw [table]
  have mark : WordSimulation.MultiTape.read (active C) (.inl (Fin.last D.q))=true := by simp [WordSimulation.MultiTape.read,active,registers]
  simp only [command,mark,ite_true,located]

theorem simulated (D : Decider) (pos : 0<D.k) (C : Config D.q D.k 2) (t : ℕ) :
    run (decider D pos).machine (active C) t=active (run D.machine C t) := by
  induction t with
  | zero=>rfl
  | succ t ih=>
    rw [run,ih]
    let S := run D.machine C t
    cases op : D.machine.table[code (read S)] with
    | none =>
      have z : (decider D pos).machine.table[code (read (active S))]=none := by rw [commands,op];rfl
      exact (halted _ _ z).trans (congrArg active (halted D.machine S op).symm)
    | some a =>
      change step (decider D pos).machine (active S)=active (step D.machine S)
      have tag : (decider D pos).machine.table[code (read (active S))]=some (liftAction a) := by rw [commands,op];rfl
      have l := congrArg (fun o : Option (Action (D.q+1) D.k 2)=>o.getD (stationary (decodeKey (code (read (active S)))))) tag
      have r := congrArg (fun o : Option (Action D.q D.k 2)=>o.getD (stationary (decodeKey (code (read S))))) op
      change applyAction _ _=active (applyAction _ _)
      exact (congrArg (fun b=>applyAction b (active S)) l).trans ((congrArg (fun b=>active (applyAction b S)) r).symm)

end Paper7.CircuitLanguages.Preparation.TaggedCallee
#print axioms Paper7.CircuitLanguages.Preparation.TaggedCallee.simulated
