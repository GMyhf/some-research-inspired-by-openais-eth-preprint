import Paper7.WordMultiTapeTemplateRecords
import Paper7.WordMultiTapeCounterRowExecution

/-! Every fixed finite row template has one ordinary polynomial-time
executor. Its public unary parameters are its entire generated-code input;
the Boolean memory is supplied separately. Printing time bounds file
length and therefore all physical operand visits of the consumer. -/
namespace Paper7.WordSimulation.MultiTape.CounterCode.Stmt.Emitter.Family
open Interpreter RecordSource

def producer (F : Family k):=UnaryLoader.fromUnary (sourceCode F.recordPrinter) Printer.symbol StreamCode.empty
def input (F : Family k) (v : Fin k→ℕ):=UnaryLoader.input (b:=6) (sourceCode F.recordPrinter)
  (rawValues F.recordPrinter.scratch v)
def machine (F : Family k):=Physical.Producer.hardware F.producer
def boot (F : Family k) (v : Fin k→ℕ) (m : ℤ→Bool):=Physical.Producer.bootConfig (F.input v) m

theorem physical (F : Family k) :
    ∃C d : ℕ,∀(v : Fin k→ℕ) (N : ℕ),(∀i,v i≤N)→∀m : ℤ→Bool,
      ∃t,t≤C*(N+1)^d ∧
      let R:=run F.machine (F.boot v m) t
      (∀z,R.tape ((Physical.Producer.rear (k+F.recordPrinter.scratch)).slot 3) z 0=Interpreter.rows 0 m (F.rows v) z) ∧
      F.machine.table[code (read R)]=none := by
  let P:=F.recordPrinter
  let fee : Fee:=.add (.mul (.fixed 17) (.add (.add .input P.fee) (.fixed 2))) (.fixed 13)
  obtain ⟨C,d,poly⟩:=fee.polynomial
  refine ⟨C,d,?_⟩
  intro v N bound m
  obtain ⟨u,hu,_,head,bytes,halt⟩:=ordinary P Printer.symbol StreamCode.empty StreamCode.physical_blank v N bound
  rw [F.record_file] at head bytes
  have reached:=(reach F.producer (F.input v) u (Fin.last (k+P.scratch))).2
  change (run F.producer (F.input v) u).head (Fin.last (k+P.scratch))≤0+(u:ℤ) at reached
  change (run F.producer (F.input v) u).head (Fin.last (k+P.scratch))=
    ((file ((F.rows v).flatMap RecordSource.gate)).length:ℤ) at head
  rw [head] at reached
  have printed : (file ((F.rows v).flatMap RecordSource.gate)).length≤u:=by omega
  have visits:=(size_cost ((F.rows v).flatMap RecordSource.gate)).2
  have expands_:=(Flat.accesses (F.rows v))
  change ((F.rows v).flatMap RecordSource.gate).flatMap instructions=(lines (F.rows v)).map Guarded.Cmd.plain at expands_
  rw [expands_,List.length_map] at visits
  obtain ⟨t,ht,mem,stop⟩:=Physical.Producer.boolean_rows F.producer (F.input v) (F.rows v) m u head bytes halt
  refine ⟨t,?_,mem,stop⟩
  apply le_trans _ (poly N)
  change t≤17*(N+P.fee.eval N+2)+13
  omega

end Paper7.WordSimulation.MultiTape.CounterCode.Stmt.Emitter.Family
#print axioms Paper7.WordSimulation.MultiTape.CounterCode.Stmt.Emitter.Family.physical
