import Paper7.NativeArithmeticTransposeControl
import Paper7.WordMultiTapePersistentBanks

/-! The five syntactic record kinds share a finite workspace. All
five addressing parameters are the actual heads of the parser.
A printer call restores those heads and appends only its own bits. -/
namespace Paper7.NativeArithmeticFile.Transpose
open WordSimulation WordSimulation.MultiTape CounterCode Stmt Call Emitter

inductive Form where | literal (b : Bool) | binary (op : NativeBoolean.Kind) deriving DecidableEq
def Form.op (x y : ℕ) : Form→NativeBoolean.Op
  | .literal b=>.constant b | .binary k=>k.make x y
def Form.code : Form→Fin 4
  | .literal _=>0 | .binary .add=>1 | .binary .sub=>2 | .binary .mul=>3
def Form.bit : Form→Bool | .literal b=>b | .binary _=>false
def ref (p : Term 5):=((Term.var (2:Fin 5)).minus (.constant 1)).minus p
def operandTerm (p : Term 5) : Form→Term 5 | .literal _=>.constant 0 | .binary _=>ref p
def render (f : Form) : Printer Bool 5:=
  record (.var 0) (.var 1) (operandTerm (.var 3) f) (operandTerm (.var 4) f) f.code f.bit

def args (r : Regs) : Fin 5→ℕ:=![r.capacity,r.width,r.cursor,r.left,r.right]
theorem rendered (f : Form) (r : Regs) :
    (render f).text (args r)=(fromRelative r.width r.cursor (f.op r.left r.right)).bits r.capacity:=by
  unfold render;rw [record_value]
  cases f with
  | literal b=>cases b <;> simp [operandTerm,Form.code,Form.bit,Form.op,fromRelative,NativeBoolean.bit,args,Term.eval]
  | binary k=>cases k <;> simp [operandTerm,ref,Form.code,Form.bit,Form.op,NativeBoolean.Kind.make,fromRelative,args,Term.minus,Term.eval,Bin.eval]

def forms : List Form:=[.literal false,.literal true,.binary .add,.binary .sub,.binary .mul]
def workSize:=(forms.map (fun f=>(render f).scratch)).sum
theorem work_fits (f : Form) : (render f).scratch≤workSize:=by
  have mem : f∈forms:=by cases f with | literal b=>cases b <;> decide | binary k=>cases k <;> decide
  exact List.single_le_sum (fun _ _=>Nat.zero_le _) _ (List.mem_map_of_mem mem)

def registers:=10+workSize+1
def bank (r : Regs) (os : List Bool) : Store Bool registers:=pack (vals r) (emptyStore (h:=workSize) os)
def outer (c : Stmt Bool 10) : Stmt Bool registers:=Stmt.Placement.rename (parentBank 10 workSize) c
def key (k : Key) : Fin registers:=parent workSize k.slot
def params (i : Fin 5) : Fin registers:=parent workSize (Fin.castLE (show 5≤10 by decide) i)
def area (f : Form) : Space registers (render f).scratch:=⟨10,by
  change 10+(render f).scratch≤10+workSize+1;have:=work_fits f;omega⟩
def emitRow (f : Form):=(render f).stmt params (area f)
theorem key_value (k : Key) (r : Regs) (os : List Bool) : (bank r os).reg (key k)=k.get r:=by
  unfold bank key;rw [at_parent];exact at_key r k os
theorem params_value (r : Regs) (os : List Bool) : (bank r os).reg ∘ params=args r:=by
  funext i;change (pack (vals r) (emptyStore (h:=workSize) os)).reg (parent workSize _)=_
  rw [at_parent];fin_cases i <;> rfl

theorem outside_run {c : Stmt Bool 10} {r t : Regs} {xs ys : List Bool} (h : Does c (core r xs) n (core t ys)) :
    Does (outer c) (bank r xs) n (bank t ys):=parent_run workSize h

theorem write_row (f : Form) (r : Regs) (os : List Bool) (N : ℕ) (lim : ∀i,args r i≤N) :
    ∃t,t≤(render f).fee.eval N ∧ Does (emitRow f) (bank r os) t
      (bank r (os++(fromRelative r.width r.cursor (f.op r.left r.right)).bits r.capacity)):=by
  have before : Before params (area f):=by
    intro i;change i.val<10;exact Nat.lt_trans i.isLt (by decide : 5<10)
  have clean : Clear (bank r os) (area f):=by
    intro i
    let j:Fin workSize:=⟨i.val,i.isLt.trans_le (work_fits f)⟩
    change (pack (vals r) (emptyStore (h:=workSize) os)).reg (child 10 j)=0
    rw [at_child];rfl
  have bound : Limited (bank r os) params N:=by
    intro i;change (((bank r os).reg ∘ params) i)≤N;rw [params_value];exact lim i
  obtain ⟨t,ht,h⟩:=(render f).run params (area f) (bank r os) N before clean bound
  rw [params_value,rendered] at h
  exact ⟨t,ht,h⟩

end Paper7.NativeArithmeticFile.Transpose
#print axioms Paper7.NativeArithmeticFile.Transpose.write_row
