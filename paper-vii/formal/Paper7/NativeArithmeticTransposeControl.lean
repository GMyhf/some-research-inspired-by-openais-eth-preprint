import Paper7.NativeArithmeticTransposeRows
import Paper7.NativeArithmeticRelative
import Paper7.NativeBooleanPackage
import Paper7.WordMultiTapeCounterOffsets
import Paper7.WordMultiTapeParentCalls

/-! Ten permanent head positions suffice. The first pass grows the
initial input bank, current position and final capacity by eighteen
real increments per input bit, including the initial copying block. -/
namespace Paper7.NativeArithmeticFile.Transpose
open WordSimulation WordSimulation.MultiTape CounterCode Stmt Call Emitter

structure Regs where
  capacity : ℕ
  width : ℕ
  cursor : ℕ
  left : ℕ
  right : ℕ
  base : ℕ
  gates : ℕ
  first : ℕ
  second : ℕ
  operand : ℕ

inductive Key where | capacity | width | cursor | left | right | base | gates | first | second | operand deriving DecidableEq
def Key.slot : Key→Fin 10
  | .capacity=>0
  | .width=>1
  | .cursor=>2
  | .left=>3
  | .right=>4
  | .base=>5
  | .gates=>6
  | .first=>7
  | .second=>8
  | .operand=>9
def Key.get (r : Regs) : Key→ℕ
  | .capacity=>r.capacity
  | .width=>r.width
  | .cursor=>r.cursor
  | .left=>r.left
  | .right=>r.right
  | .base=>r.base
  | .gates=>r.gates
  | .first=>r.first
  | .second=>r.second
  | .operand=>r.operand
def Key.put (r : Regs) (v : ℕ) : Key→Regs
  | .capacity=>{r with capacity:=v}
  | .width=>{r with width:=v}
  | .cursor=>{r with cursor:=v}
  | .left=>{r with left:=v}
  | .right=>{r with right:=v}
  | .base=>{r with base:=v}
  | .gates=>{r with gates:=v}
  | .first=>{r with first:=v}
  | .second=>{r with second:=v}
  | .operand=>{r with operand:=v}
def vals (r : Regs) : Fin 10→ℕ:=![r.capacity,r.width,r.cursor,r.left,r.right,r.base,r.gates,r.first,r.second,r.operand]
def core (r : Regs) (os : List Bool) : Store Bool 10:=⟨vals r,os⟩
theorem at_key (r : Regs) (k : Key) (os : List Bool) : (core r os).reg k.slot=k.get r:=by cases k <;> rfl
theorem alter (r : Regs) (os : List Bool) (k : Key) (n : ℕ) :
    (core r os).set k.slot n=core (k.put r n) os:=by
  apply Store.extensional
  · intro i;cases k <;> fin_cases i <;> simp [core,vals,Key.slot,Key.put,Store.set,update]
  · rfl

inductive Change where
  | add (k : Key) (n : ℕ)
  | clear (k : Key)
def Change.stmt : Change→Stmt Bool 10
  | .add k n=>advance k.slot n | .clear k=>Stmt.clear k.slot
def Change.act (r : Regs) : Change→Regs
  | .add k n=>k.put r (k.get r+n) | .clear k=>k.put r 0
def Change.steps (r : Regs) : Change→ℕ
  | .add _ n=>n+1 | .clear k=>2*k.get r+1

theorem Change.actual (a : Change) (r : Regs) (os : List Bool) :
    Does a.stmt (core r os) (a.steps r) (core (a.act r) os):=by
  cases a with
  | add k n=>simpa only [at_key,alter] using advanced (core r os) k.slot n
  | clear k=>simpa only [at_key,alter] using cleared (core r os) k.slot

def updates : List Change→Stmt Bool 10 | []=>.skip | c::cs=>.seq c.stmt (updates cs)
def after (r : Regs) : List Change→Regs | []=>r | c::cs=>after (c.act r) cs
def fee (r : Regs) : List Change→ℕ | []=>1 | c::cs=>c.steps r+fee (c.act r) cs

theorem update_run (cs : List Change) (r : Regs) (os : List Bool) :
    Does (updates cs) (core r os) (fee r cs) (core (after r cs) os):=by
  induction cs generalizing r with
  | nil=>exact Does.skip _
  | cons c cs ih=>exact Does.seq (c.actual r os) (ih _)

def block : List Change:=[.add .base 18,.add .capacity 18,.add .cursor 18]
def finished : List Change:=[.add .gates 1,.add .capacity 1]
def measureSmall : NativeBoolean.Symbol→Stmt Bool 10
  | .tick=>.cond Key.first.slot (updates block) (.cond Key.second.slot (updates [.add .width 1]) .skip)
  | .divider=>.cond Key.first.slot (updates (block++[.add .first 1]))
      (.cond Key.second.slot (updates [.add .second 1]) .skip)
  | .literal _ | .finish _=>updates finished
  | .blank=>.skip

def measuring (n w g f s : ℕ) : Regs:=
  ⟨18*n+g,w,18*n,0,0,18*n,g,f,s,0⟩

end Paper7.NativeArithmeticFile.Transpose
#print axioms Paper7.NativeArithmeticFile.Transpose.update_run
