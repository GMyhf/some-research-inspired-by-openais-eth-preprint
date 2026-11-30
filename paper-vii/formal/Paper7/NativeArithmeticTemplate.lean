import Paper7.NativeArithmeticExecution
import Paper7.NativeBinaryGateTemplate

/-! The complete interpreter row stream is generated uniformly from
public dimensions and offsets. The arithmetic gate file remains data. -/
namespace Paper7.NativeArithmeticFile
open NativeBinary WordSimulation.MultiTape Interpreter Flat CounterCode.Stmt.Emitter

def atRow (w count bank workspace pos base j : ℕ) :=
  let p:=pos+j*span w count
  gateRows w count bank (p+4) (p+4+count) (p+4+2*count) p workspace (bank+(base+j)*w)

theorem code_range (w count bank workspace n pos base : ℕ) :
    (List.range n).flatMap (atRow w count bank workspace pos base)=
      codeRows w count bank workspace n pos base := by
  induction n generalizing pos base with
  | zero=>rfl
  | succ n ih=>
    rw [List.range_succ_eq_map,List.flatMap_cons,List.flatMap_map,codeRows]
    simp only [atRow,Nat.zero_mul,Nat.add_zero]
    congr 1
    convert ih (pos+span w count) (base+1) using 1
    apply congrArg (fun f=>(List.range n).flatMap f)
    funext j
    have address : pos+(j+1)*span w count=(pos+span w count)+j*span w count:=by ring
    have index : base+(j+1)=(base+1)+j:=by omega
    simp only [atRow,address,index]

def spanTerm (w count : Term k) : Term k:=((Term.constant 4).plus ((Term.constant 2).times count)).plus w

theorem span_term (w count : Term k) (v : Fin k→ℕ) :
    (spanTerm w count).eval v=span (w.eval v) (count.eval v):=by
  simp only [spanTerm,Term.plus,Term.eval,Bin.eval,Term.times_value]
  rfl

def codeTemplate (w count bank workspace n pos base : Term k) : Family k:=
  let j:Term (k+1):=.var (Fin.last k)
  let p:=pos.up.plus (j.times (spanTerm w count).up)
  .each n (instructionTemplate w.up count.up bank.up (p.plus (.constant 4))
    ((p.plus (.constant 4)).plus count.up)
    ((p.plus (.constant 4)).plus ((Term.constant 2).times count.up))
    p workspace.up (bank.up.plus ((base.up.plus j).times w.up)))

theorem code_template (w count bank workspace n pos base : Term k) (v : Fin k→ℕ) :
    (codeTemplate w count bank workspace n pos base).rows v=
      codeRows (w.eval v) (count.eval v) (bank.eval v) (workspace.eval v) (n.eval v) (pos.eval v) (base.eval v) := by
  simp only [codeTemplate,Family.rows,instruction_template,Term.plus,Term.eval,Bin.eval,Term.times_value,
    Term.lifted,span_term,extend,Fin.lastCases_last]
  exact code_range ..

#print axioms code_template
end Paper7.NativeArithmeticFile
