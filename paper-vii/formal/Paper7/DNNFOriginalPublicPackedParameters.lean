import Paper7.DNNFOriginalPublicPackedLoop

namespace Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.Cell.Packed.Hardware
open WordSimulation WordSimulation.MultiTape WordSimulation.MultiTape.CounterCode
open Stmt Call Cell.Hardware

/-- The first writable address after producing both consecutive words. -/
def nextAddress (t a : ℕ):=maxAddress t a+2*(a+1)
def bound (t a : ℕ):=t+24+11*a
def relative (d n : ℕ) : Expr 6:=⟨d,4::List.replicate n 5⟩
def flagArgs : Fin 8→Expr 6:=![.shift 4 14,.shift 4 13,relative 15 9,relative 16 10,.literal 0,.literal 0,.literal 0,.literal 0]
def digitsArgs : Fin 8→Expr 6:=![.shift 4 22,.shift 4 23,relative 16 9,relative 17 10,.shift 5 0,.literal 0,.literal 0,.literal 0]

theorem relative_value (d n x y c e t a : ℕ) :
    (relative d n).value (parameters x y c e t a)=t+d+n*a:=by simp [relative,Expr.value,parameters];omega

def firstBank (t a : ℕ) (out : List RecordSource.Sym):=
  Writer.active (flagAt t 2) (flagAt t 1) (maxAddress t a) (maxAddress t a+(a+1)) 0 out
def dataBank (t a : ℕ) (out : List RecordSource.Sym):=
  Writer.active (payloadAt (startDigits t) 0 0) (payloadAt (startDigits t) 0 1)
    (maxAddress t a+1) (maxAddress t a+(a+2)) a out

theorem flags_loaded (x y c d t a : ℕ) (out : List RecordSource.Sym) :
    loadedStore (parameters x y c d t a) flagArgs out=firstBank t a out:=by
  ext i
  · fin_cases i <;> simp [loadedStore,flagArgs,relative,Expr.value,Expr.shift,Expr.literal,parameters,firstBank,Writer.active,
      flagAt,flagBase,flag_count,work_address] <;> omega
  · rfl

theorem digits_loaded (x y c d t a : ℕ) (out : List RecordSource.Sym) :
    loadedStore (parameters x y c d t a) digitsArgs out=dataBank t a out:=by
  ext i
  · fin_cases i <;> simp [loadedStore,digitsArgs,relative,Expr.value,Expr.shift,Expr.literal,parameters,dataBank,Writer.active,
      payloadAt,arena,startDigits,flagBase,flag_count,digit_count,work_address] <;> omega
  · rfl

def fits (arg : Fin 8→Expr 6):=∀i,(arg i).offset≤24 ∧ (arg i).terms.length≤24
theorem flag_fits : fits flagArgs:=by intro i;fin_cases i <;> decide
theorem digits_fit : fits digitsArgs:=by intro i;fin_cases i <;> decide

theorem finite_series (t a : ℕ) :
    Writer.series (payloadAt (startDigits t) 0 0) (payloadAt (startDigits t) 0 1)
      (maxAddress t a+1) (maxAddress t a+(a+2)) stride a=(List.range a).flatMap (digitMoves t a) := by
  apply congrArg (fun f=>(List.range a).flatMap f)
  funext i
  simp [Writer.pair,digitMoves,payloadAt,arena,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

theorem boundary (t a : ℕ) : nextAddress t a=t+17+11*a:=by rw [nextAddress,work_address];omega

end Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.Cell.Packed.Hardware
#print axioms Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.Cell.Packed.Hardware.boundary
