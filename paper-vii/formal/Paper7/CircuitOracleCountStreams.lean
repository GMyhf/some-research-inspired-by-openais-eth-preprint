import Paper7.CircuitOracleCounterRun

/-! A second physical stream retains the count digits. An oracle answer
appends to that stream and starts a leftward erasure of the actual query
tape. Each old query cell is cleared before the next address is written. -/
namespace Paper7.CircuitLanguages.Relativized.Counter.Streams
open WordSimulation.MultiTape

def extend (f : Fin n→α) (last : α) : Fin (n+1)→α := Fin.lastCases last f

@[simp] theorem inside (f : Fin n→α) (last : α) (i : Fin n) : extend f last i.castSucc=f i := by simp [extend]
@[simp] theorem outside (f : Fin n→α) (last : α) : extend f last (Fin.last n)=last := by simp [extend]

abbrev Input := ReductionLanguages.Input
abbrev T (r : ℕ) := TapeCount r
abbrev Q (p : ℕ) := p+1
abbrev Signals (r p : ℕ) := Query (Q p+1) (T r+1) 2

def headTape (C : Physical r p) (wiping : Bool) (out : Word) : Config (Q p+1) (T r+1) 2 :=
  ⟨extend C.register wiping,extend C.head (out.length:ℤ),extend C.tape (outTape out)⟩

def subset (v : Signals r p→Bool) : Key r p→Bool :=
  Sum.elim (fun i=>v (.inl i.castSucc)) (fun j=>v (.inr (j.1.castSucc,j.2)))

theorem observed (C : Physical r p) (wiping : Bool) (out : Word) :
    subset (read (headTape C wiping out))=read C := by
  funext j
  rcases j with j|⟨j,b⟩ <;> simp [subset,WordSimulation.MultiTape.read,headTape]

def idle (v : Signals r p→Bool) (a : Action (Q p) (T r) 2) : Action (Q p+1) (T r+1) 2 :=
  ⟨extend a.register false,extend a.write (fun b=>v (.inr (Fin.last _,b))),extend a.move 1⟩

def answer (_v : Signals r p→Bool) (a : Action (Q p) (T r) 2) (bit : Bool) : Action (Q p+1) (T r+1) 2 :=
  ⟨extend a.register true,extend a.write (fun b=>if b=0 then bit else true),
    extend (fun j=>if j=port r then 0 else a.move j) 2⟩

def clean (v : Signals r p→Bool) (present : Bool) : Action (Q p+1) (T r+1) 2 :=
  ⟨extend (fun j=>v (.inl j.castSucc)) present,
    fun j b=>if present ∧ j=(port r).castSucc then false else v (.inr (j,b)),
    fun j=>if j=(port r).castSucc then (if present then 0 else 2) else 1⟩

def choose (c : Code r p) (v : Signals r p→Bool) : Command (Q p+1) (T r+1) :=
  if v (.inl (Fin.last _)) then .localOp (clean v (v (.inr ((port r).castSucc,1))))
  else match Counter.select c (subset v) with
    | .halt=>.halt | .localOp a=>.localOp (idle v a) | .ask no yes=>.ask (answer v no false) (answer v yes true)

def machine (c : Code r p) : Relativized.Machine (Q p+1) (T r+1) where
  table := Vector.ofFn (fun i=>choose c (decodeKey i))
  port := (port r).castSucc
  separate := by simp [port]
  control := extend (Counter.machine c).control false
  accept := (Counter.machine c).accept.castSucc

theorem dispatch (c : Code r p) (C : Config (Q p+1) (T r+1) 2) :
    (machine c).command C=choose c (read C) := by
  change (Vector.ofFn _)[(code (read C)).val]=_
  rw [Vector.getElem_ofFn]
  exact congrArg (choose c) (decode_code _)

theorem local_apply (C : Physical r p) (out : Word) (a : Action (Q p) (T r) 2) :
    applyAction (idle (read (headTape C false out)) a) (headTape C false out)=headTape (applyAction a C) false out := by
  apply ReductionLanguages.config_ext
  · rfl
  · funext j
    refine Fin.lastCases ?_ (fun i=>?_) j <;> simp [applyAction,idle,headTape,displacement]
  · funext j z b
    refine Fin.lastCases ?_ (fun i=>?_) j
    · change (if z=_ then _ else _)=_
      by_cases eq : z=(out.length:ℤ) <;> simp [applyAction,idle,headTape,WordSimulation.MultiTape.read,eq]
    · simp [applyAction,idle,headTape]

def active (x : Input) (s : State r p) (out : Word) := headTape (physical x s) false out
def behind (C : Physical r p) : Physical r p := {C with head:=fun j=>if j=port r then C.head j-1 else C.head j}
def wiping (x : Input) (s : State r p) (out : Word) := headTape (behind (physical x s)) true out

theorem commands (c : Code r p) (x : Input) (s : State r p) (out : Word) :
    let C := active x s out
    let v := read C
    (machine c).command C=match c.fetch s.pc (snapshot x s) with
      | .stop=>.halt | .move e=>.localOp (idle v (action (read (physical x s)) e))
      | .ask no yes=>.ask (answer v (retain (read (physical x s)) no) false) (answer v (retain (read (physical x s)) yes) true) := by
  change (machine c).command (headTape (physical x s) false out)=_
  rw [dispatch]
  have base := (Counter.command c (physical x s)).symm.trans (program_command c x s)
  let C := headTape (physical x s) false out
  have off : read C (.inl (Fin.last _))=false := by simp [C,WordSimulation.MultiTape.read,headTape]
  unfold choose
  rw [show read (headTape (physical x s) false out) (.inl (Fin.last _))=false from off,if_neg (by decide : ¬false=true)]
  rw [observed,base]
  cases c.fetch s.pc (snapshot x s) <;> rfl

end Paper7.CircuitLanguages.Relativized.Counter.Streams
#print axioms Paper7.CircuitLanguages.Relativized.Counter.Streams.local_apply
