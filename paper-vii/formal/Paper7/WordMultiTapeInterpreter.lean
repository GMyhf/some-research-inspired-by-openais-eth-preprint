import Paper7.WordMultiTapeExecution

/-! A fixed ordinary three-tape machine interprets physical Boolean memory
instructions. The program head advances one symbol at a time. The data
head moves by at most one cell, and the output head appends one bit for
every emit instruction. Each symbol has five fixed tracks. -/
namespace Paper7.WordSimulation.MultiTape.Interpreter
open DNNF.OrdinaryFile.Writer

inductive Op where
  | halt | left | right | loadA | loadB | emit | write (lut : Fin 16)
  deriving DecidableEq

def token : Op→Fin 32
  | .halt=>0 | .left=>1 | .right=>2 | .loadA=>3 | .loadB=>4 | .emit=>5
  | .write i=>⟨16+i.val,by omega⟩

def parse (i : Fin 32) : Op :=
  if h : 16 ≤ i.val then .write ⟨i.val-16,by omega⟩ else
  match i.val with | 1=>.left | 2=>.right | 3=>.loadA | 4=>.loadB | 5=>.emit | _=>.halt

theorem parse_token (op : Op) : parse (token op)=op := by
  cases op with
  | write i=>simp [token,parse]
  | _=>rfl

def truth (i : Fin 16) (a b : Bool) := i.val.testBit ((if a then 2 else 0)+(if b then 1 else 0))
def datum (op : Op) (a b old : Bool) := match op with | .write t=>truth t a b | _=>old
def direction : Op→Fin 3 | .left=>0 | .right=>2 | _=>1

structure State where
  pc : ℤ
  ptr : ℤ
  out : ℤ
  a : Bool
  b : Bool
  stopped : Bool
  mem : ℤ→Bool
  stream : ℤ→Bool

def go (op : Op) (s : State) : State :=
  if s.stopped then s else
  { pc:=s.pc+1,ptr:=s.ptr+displacement (direction op),out:=if op=.emit then s.out+1 else s.out,
    a:=if op=.loadA then s.mem s.ptr else s.a,
    b:=if op=.loadB then s.mem s.ptr else s.b,stopped:=decide (op=.halt),
    mem:=Function.update s.mem s.ptr (datum op s.a s.b (s.mem s.ptr)),
    stream:=Function.update s.stream s.out (if op=.emit then s.mem s.ptr else s.stream s.out) }

def pick {α : Type} (a b c : α) (i : Fin 3) : α := ![a,b,c] i

def symbol (b : Bool) (i : Fin 5) := if i=0 then b else false
def letter (op : Op) : Fin 5→Bool := bits (BitVec.ofFin (token op) : BitVec 5)

def embed (prog : ℤ→Op) (s : State) : Config 3 3 5 :=
  ⟨pick s.a s.b s.stopped,pick s.pc s.ptr s.out,fun j p=>
    pick (letter (prog p)) (symbol (s.mem p)) (symbol (s.stream p)) j⟩

def instruction (v : Query 3 3 5→Bool) := parse (bitWord (fun i=>v (.inr (0,i)))).toFin

def command (v : Query 3 3 5→Bool) : Option (Action 3 3 5) :=
  if v (.inl 2) then none else
  let op:=instruction v
  let src:=v (.inr (1,0))
  let old:=v (.inr (2,0))
  some ⟨pick (if op=.loadA then src else v (.inl 0)) (if op=.loadB then src else v (.inl 1)) (decide (op=.halt)),
    fun j=>pick (fun i=>v (.inr (0,i))) (symbol (datum op (v (.inl 0)) (v (.inl 1)) src))
      (symbol (if op=.emit then src else old)) j,
    pick 2 (direction op) (if op=.emit then 2 else 1)⟩

def machine : Machine 3 3 5 := ⟨Vector.ofFn (fun i=>command (decodeKey i))⟩

theorem fetched (prog : ℤ→Op) (s : State) : instruction (read (embed prog s))=prog s.pc := by
  change parse (bitWord (bits (BitVec.ofFin (token (prog s.pc)) : BitVec 5))).toFin=_
  rw [bitWord_bits]
  exact parse_token _

theorem one (prog : ℤ→Op) (s : State) :
    step machine (embed prog s)=embed prog (go (prog s.pc) s) := by
  let C:=embed prog s
  have table : machine.table[code (read C)]=command (read C) := by
    change (Vector.ofFn _)[(code (read C)).val]=_
    rw [Vector.getElem_ofFn]
    exact congrArg command (decode_code _)
  by_cases stop : s.stopped=true
  · have frozen : machine.table[code (read C)]=none := by rw [table];simp [command,C,embed,read,pick,stop]
    rw [go,if_pos stop]
    exact halted machine C frozen
  · let op:=prog s.pc
    have H : s.stopped=false := Bool.eq_false_iff.mpr stop
    have act := table
    unfold command at act
    change _=(if s.stopped then _ else _) at act
    rw [H] at act
    simp only [Bool.false_eq_true,if_false] at act
    have inst : instruction (read C)=prog s.pc := fetched _ _
    rw [inst] at act
    change applyAction ((machine.table[code (read C)]).getD _) C=_
    rw [act]
    simp only [Option.getD_some]
    have dir (t : Op) : displacement (if t=.emit then 2 else 1)=(if t=.emit then 1 else 0) := by cases t <;> rfl
    have pc : displacement 2=1 := rfl
    have keep (x : Type) (f : ℤ→x) (h p : ℤ) : (if p=h then f h else f p)=f p := by by_cases eq : p=h <;> simp [eq]
    have data (f : ℤ→Bool) (h p : ℤ) (b : Bool) (j : Fin 5) :
        (if p=h then symbol b j else symbol (f p) j)=symbol (Function.update f h b p) j := by
      by_cases eq : p=h <;> simp [Function.update_apply,eq]
    apply Config.mk.injEq .. |>.mpr
    refine ⟨?_,?_,?_⟩
    · funext j
      fin_cases j <;> simp [C,embed,read,pick,symbol,go,H]
    · funext j
      fin_cases j <;> simp [C,embed,pick,go,H,dir,pc]
      split <;> simp_all
    · funext j p i
      fin_cases j
      · change (if p=s.pc then letter (prog s.pc) i else letter (prog p) i)=_
        exact keep _ (fun z=>letter (prog z) i) _ _
      · change (if p=s.ptr then symbol (datum (prog s.pc) s.a s.b (s.mem s.ptr)) i else symbol (s.mem p) i)=_
        simp only [go,H,Bool.false_eq_true,if_false]
        exact data _ _ _ _ _
      · change (if p=s.out then symbol (if prog s.pc=.emit then s.mem s.ptr else s.stream s.out) i else symbol (s.stream p) i)=_
        simp only [go,H,Bool.false_eq_true,if_false]
        exact data _ _ _ _ _

end Paper7.WordSimulation.MultiTape.Interpreter
#print axioms Paper7.WordSimulation.MultiTape.Interpreter.one
