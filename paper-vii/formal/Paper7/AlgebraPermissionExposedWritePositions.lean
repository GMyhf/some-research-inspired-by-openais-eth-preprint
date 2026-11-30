import Paper7.AlgebraPermissionExposedLinkWriter
import Paper7.AlgebraPermissionExposedRecordScan

/-! Each occurrence emits its complete ordered chain of transfer
records. Address strides include the two sign bits and all unary and
MSB pointer bytes. -/
set_option maxHeartbeats 1500000
namespace Paper7.PermissionExposedLinkBlocks
open DefinitionalCNF CNFCloning PermissionDiagonalOrder PermissionExposedUsed PermissionExposedCompactRank
  PermissionExposedSourceLocation PermissionExposedWriting PermissionExposedCompactOwner
  PermissionExposedSubdivisionBytes PermissionExposedPathLetters PermissionExposedWriteLoop
  WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter CircuitLanguages.Preparation
open CircuitEncoding.Code
open scoped Classical

def idx (d:ℕ):Term (d+1):=ResidueSlices.index d
theorem idx_eval (v:Fin d→ℕ) (j:ℕ):(idx d).eval (extend v j)=j:=by simp only [idx,ResidueSlices.index,Term.eval,extend,Fin.lastCases_last]

def block (V old e x y z w j:ℕ):List Bool:=
  two w (left_ V old e (length x y z) j) (right_ V e (length x y z) j) (kind x y j)
theorem block_length (V old e x y z w j:ℕ):(block V old e x y z w j).length=2*w+5:=by
  simp only [block,two,unary_,literal_,List.length_append,List.length_replicate,List.length_cons,List.length_nil,field_length];omega

def stride (w:Term d):=((Term.constant 2).times w).plus (.constant 5)
def advance (dst j s:Term d):=dst.plus (j.times s)
theorem stride_eval (w:Term d) (v:Fin d→ℕ):(stride w).eval v=2*w.eval v+5:=by simp only [stride,Term.plus,Term.times_value,Term.eval,Bin.eval]
theorem advance_eval (dst j s:Term d) (v:Fin d→ℕ):(advance dst j s).eval v=dst.eval v+j.eval v*s.eval v:=by
  simp only [advance,Term.plus,Term.times_value,Term.eval,Bin.eval]


end Paper7.PermissionExposedLinkBlocks
