import Paper7.DNNFOriginalPublicPayloadLoop
import Paper7.WordMultiTapeCounterCalls

/-! The only permanent parameters of the whole sparse cell are its two
field starts, two option flags, first free address, and the word width.
All intermediate operand positions are explicit affine expressions. -/
namespace Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.Cell.Hardware
open WordSimulation WordSimulation.MultiTape WordSimulation.MultiTape.CounterCode
open Stmt Call

def parameters (x y c d t a : ℕ) : Fin 6→ℕ:=![x,y,c,d,t,a]
def compareArgs (rev : Bool) : Fin 8→Expr 6:=
  ![.shift (if rev then 1 else 0) 0,.shift (if rev then 0 else 1) 0,.shift 4 (if rev then 3 else 0),
    .literal 0,.literal 0,.shift 5 0,.literal 0,.literal 0]
def flagArgs : Fin 8→Expr 6:=![.shift 2 0,.shift 3 0,.shift 4 0,.shift 4 3,.shift 4 6,.literal 0,.literal 0,.literal 0]
def payloadArgs : Fin 8→Expr 6:=![.shift 0 0,.shift 1 0,.shift 4 (6+flags.gates),.shift 4 (6+flags.gates+1),
  .shift 4 (6+flags.gates+3),.shift 5 0,.literal 0,.literal 0]
def W:=6+flags.gates+3
def maxAddress (t a : ℕ):=arena (startDigits t) a
def flagBank (c d t : ℕ) (out : List RecordSource.Sym) : Writer.Bank:=⟨![c,d,t,t+3,flagBase t,0,0,0],out⟩

theorem compare_fields (rev : Bool) (x y c d t a : ℕ) (out : List RecordSource.Sym) :
    loadedStore (parameters x y c d t a) (compareArgs rev) out=
    Compare.cold (if rev then y else x) (if rev then x else y) (if rev then t+3 else t) a out := by
  ext i
  · cases rev <;> fin_cases i <;> simp [loadedStore,parameters,compareArgs,Compare.cold,Expr.shift,Expr.literal,Expr.value,Nat.add_comm]
  · rfl

theorem flag_fields (x y c d t a : ℕ) (out : List RecordSource.Sym) :
    loadedStore (parameters x y c d t a) flagArgs out=flagBank c d t out := by
  ext i
  · fin_cases i <;> simp [loadedStore,parameters,flagArgs,flagBank,flagBase,Expr.shift,Expr.literal,Expr.value,Nat.add_comm]
  · rfl

theorem payload_fields (x y c d t a : ℕ) (out : List RecordSource.Sym) :
    loadedStore (parameters x y c d t a) payloadArgs out=Writer.active x y (flagAt t 0) (flagAt t 1) (startDigits t) a out := by
  ext i
  · fin_cases i <;> simp [loadedStore,parameters,payloadArgs,Writer.active,flagAt,startDigits,flagBase,Expr.shift,Expr.literal,Expr.value] <;> omega
  · rfl

theorem parent_cap (x y c d t a : ℕ) (hx : x+a≤t) (hy : y+a≤t) (hc : c<t) (hd : d<t) :
    ∀i,parameters x y c d t a i≤maxAddress t a := by
  intro i;fin_cases i <;> simp [parameters,maxAddress,arena,startDigits,flagBase] <;> omega

def Fits (args : Fin 8→Expr 6) := ∀i,(args i).offset≤W ∧ (args i).terms.length≤W

theorem compare_fit (r : Bool) : Fits (compareArgs r) := by intro i;cases r <;> fin_cases i <;> simp [compareArgs,Expr.literal,Expr.shift,W]
theorem flag_fit : Fits flagArgs := by intro i;fin_cases i <;> simp [flagArgs,Expr.literal,Expr.shift,W];omega
theorem payload_fit : Fits payloadArgs := by intro i;fin_cases i <;> simp [payloadArgs,Expr.literal,Expr.shift,W]

end Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.Cell.Hardware
#print axioms Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.Cell.Hardware.payload_fields
