import Paper7.WordMultiTapeFlatExecution

/-! A single additional five-bit opcode appends the data cell precisely
when the enable register is set. All other opcodes retain the existing
interpreter semantics. This permits variable-length files on a physical
output tape without precomputing their sizes or rewinding the head. -/
namespace Paper7.WordSimulation.MultiTape.Guarded
open Interpreter
open DNNF.OrdinaryFile.Writer

inductive Cmd where
  | plain (op : Op) | emitIf
  deriving DecidableEq

def tag : Cmd→Fin 32 | .plain op=>token op | .emitIf=>6
def resolve : Cmd→Bool→Op | .plain op,_=>op | .emitIf,a=>if a then .emit else .loadB

theorem tag_free (op : Op) : token op≠6 := by
  cases op with
  | write n=>intro eq;have :=congrArg Fin.val eq;change 16+n.val=6 at this;omega
  | _=>decide

def untag (i : Fin 32) : Cmd := if i=6 then .emitIf else .plain (parse i)
theorem untag_tag (op : Cmd) : untag (tag op)=op := by cases op <;> simp [tag,untag,tag_free,parse_token]

def glyph (op : Cmd) : Fin 5→Bool := bits (BitVec.ofFin (tag op) : BitVec 5)

def config (file : ℤ→Cmd) (s : State) : Config 3 3 5 :=
  ⟨pick s.a s.b s.stopped,pick s.pc s.ptr s.out,fun j p=>
    pick (glyph (file p)) (symbol (s.mem p)) (symbol (s.stream p)) j⟩

def decode (v : Query 3 3 5→Bool) := resolve (untag (bitWord (fun j=>v (.inr (0,j)))).toFin) (v (.inl 0))

def control (v : Query 3 3 5→Bool) : Option (Action 3 3 5) :=
  if v (.inl 2) then none else
  let op:=decode v
  let src:=v (.inr (1,0))
  let old:=v (.inr (2,0))
  some ⟨pick (if op=.loadA then src else v (.inl 0)) (if op=.loadB then src else v (.inl 1)) (decide (op=.halt)),
    fun j=>pick (fun i=>v (.inr (0,i))) (symbol (datum op (v (.inl 0)) (v (.inl 1)) src))
      (symbol (if op=.emit then src else old)) j,
    pick 2 (direction op) (if op=.emit then 2 else 1)⟩

def machine : Machine 3 3 5 := ⟨Vector.ofFn (fun i=>control (decodeKey i))⟩

theorem decode_at (f : ℤ→Cmd) (s : State) : decode (read (config f s))=resolve (f s.pc) s.a := by
  change resolve (untag (bitWord (bits (BitVec.ofFin (tag (f s.pc)) : BitVec 5))).toFin) s.a=_
  rw [bitWord_bits,BitVec.toFin_ofFin,untag_tag]

theorem one (f : ℤ→Cmd) (s : State) :
    step machine (config f s)=config f (go (resolve (f s.pc) s.a) s) := by
  let C:=config f s
  have table : machine.table[code (read C)]=control (read C) := by
    change (Vector.ofFn _)[(code (read C)).val]=_
    rw [Vector.getElem_ofFn]
    exact congrArg control (decode_code _)
  by_cases stop : s.stopped=true
  · have frozen : machine.table[code (read C)]=none := by rw [table];simp [control,C,config,read,pick,stop]
    rw [go,if_pos stop]
    exact halted machine C frozen
  · have H : s.stopped=false := Bool.eq_false_iff.mpr stop
    have act:=table
    unfold control at act
    change _=(if s.stopped then _ else _) at act
    rw [H] at act
    simp only [Bool.false_eq_true,if_false] at act
    rw [show decode (read C)=_ from decode_at f s] at act
    change applyAction ((machine.table[code (read C)]).getD _) C=_
    rw [act]
    simp only [Option.getD_some]
    have dir (t : Op) : displacement (if t=.emit then 2 else 1)=(if t=.emit then 1 else 0) := by cases t <;> rfl
    have pc : displacement 2=1 := rfl
    have keep (t : ℤ→Bool) (h z : ℤ) : (if z=h then t h else t z)=t z := by by_cases eq : z=h <;> simp [eq]
    have upd (t : ℤ→Bool) (h z : ℤ) (b : Bool) (j : Fin 5) :
        (if z=h then symbol b j else symbol (t z) j)=symbol (Function.update t h b z) j := by
      by_cases eq : z=h <;> simp [Function.update_apply,eq]
    apply Config.mk.injEq .. |>.mpr
    refine ⟨?_,?_,?_⟩
    · funext j
      fin_cases j <;> simp [C,config,read,pick,symbol,go,H]
    · funext j
      fin_cases j <;> simp [C,config,pick,go,H,dir,pc]
      split <;> simp_all
    · funext j z i
      fin_cases j
      · exact keep (fun x=>glyph (f x) i) s.pc z
      · change (if z=s.ptr then symbol (datum _ s.a s.b (s.mem s.ptr)) i else symbol (s.mem z) i)=_
        simp only [go,H,Bool.false_eq_true,if_false]
        exact upd _ _ _ _ _
      · change (if z=s.out then symbol (if _ then s.mem s.ptr else s.stream s.out) i else symbol (s.stream z) i)=_
        simp only [go,H,Bool.false_eq_true,if_false]
        exact upd _ _ _ _ _

def eval : List Cmd→State→State
  | [],s=>s
  | op::rest,s=>eval rest (go (resolve op s.a) s)

theorem eval_append (xs ys : List Cmd) (s : State) : eval (xs++ys) s=eval ys (eval xs s) := by
  induction xs generalizing s with | nil=>rfl | cons op xs ih=>exact ih _

theorem ordinary (xs : List Op) (s : State) : eval (xs.map Cmd.plain) s=Interpreter.eval xs s := by
  induction xs generalizing s with | nil=>rfl | cons op xs ih=>exact ih _

def tape (xs : List Cmd) (pc : ℤ) : Cmd := if pc<0 then .plain .halt else xs[pc.toNat]?.getD (.plain .halt)

def Loaded (f : ℤ→Cmd) (pc : ℤ) (xs : List Cmd) := ∀i : Fin xs.length,f (pc+i.val)=xs.get i

theorem from_tape (xs : List Cmd) : Loaded (tape xs) 0 xs := by intro i;simp [tape]

theorem live_resolve (c : Cmd) (h : c≠.plain .halt) (a : Bool) : resolve c a≠.halt := by
  cases c with | plain o=>exact fun eq=>h (congrArg Cmd.plain eq) | emitIf=>cases a <;> decide

theorem segment (f : ℤ→Cmd) (s : State) (xs : List Cmd) (on_ : s.stopped=false)
    (live : ∀x∈xs,x≠.plain .halt) (loaded : Loaded f s.pc xs) :
    run machine (config f s) xs.length=config f (eval xs s) := by
  induction xs generalizing s with
  | nil=>rfl
  | cons a rest ih=>
    let op:=resolve a s.a
    have instr : f s.pc=a := by simpa using loaded ⟨0,by simp⟩
    have ok : op≠.halt:=live_resolve a (live _ List.mem_cons_self) _
    have next : (go op s).stopped=false := by simp [go,on_,ok]
    have pc : (go op s).pc=s.pc+1 := by simp [go,on_]
    have later : ∀z∈rest,z≠.plain .halt := fun z hz=>live z (List.mem_cons_of_mem _ hz)
    have body : Loaded f (go op s).pc rest := by
      intro i
      have plus : (go op s).pc+i.val=s.pc+(i.succ.val:ℤ) := by rw [pc];change s.pc+1+(i.val:ℤ)=s.pc+((i.val+1:ℕ):ℤ);push_cast;omega
      rw [plus]
      exact loaded i.succ
    rw [List.length_cons,run_first,one,instr]
    exact ih _ next later body

end Paper7.WordSimulation.MultiTape.Guarded
#print axioms Paper7.WordSimulation.MultiTape.Guarded.segment
