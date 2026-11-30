import Paper7.WordMultiTapeRowTemplate
import Paper7.WordMultiTapeEmitterPhysical
import Paper7.WordMultiTapeRecordSource

/-! Print the actual unbounded unary operand and operation records of
a finite arithmetic row template from its coordinate inputs. -/
namespace Paper7.WordSimulation.MultiTape.CounterCode.Stmt.Emitter
open Interpreter

def unary (e : Term k) (tick stop : Z) : Printer Z k:=withTerm e (field (Fin.last k) tick stop)
theorem unary_value (e : Term k) (tick stop : Z) (v : Fin k→ℕ) :
    (unary e tick stop).text v=List.replicate (e.eval v) tick++[stop]:=by
  rw [unary,term_value,field_value];simp only [extend,Fin.lastCases_last]

def fetch (e : Term k) (op : Guarded.Cmd) : Printer RecordSource.Sym k:=
  append (letter .begin) (unary e .tick (.call op))
theorem fetched (e : Term k) (op : Guarded.Cmd) (v : Fin k→ℕ) :
    (fetch e op).text v=RecordSource.record ⟨e.eval v,op⟩:=by
  change _++(unary e _ _).text v=_;rw [unary_value];rfl

def rowWriter : Renderer RecordSource.Sym:=fun _ x y d op=>
  append (fetch x (.plain .loadA)) (append (fetch y (.plain .loadB)) (fetch d (.plain (.write op))))
def rowFile (r : Row):=RecordSource.file (RecordSource.gate r)
theorem row_written (w x y d : Term k) (op : Fin 16) (v : Fin k→ℕ) :
    (rowWriter w x y d op).text v=rowFile ⟨x.eval v,y.eval v,d.eval v,op⟩:=by
  simp only [rowWriter,append,fetched,rowFile,RecordSource.file,RecordSource.gate,List.flatMap_cons,
    List.flatMap_nil,List.append_nil]

def Family.recordPrinter (A : Family k):=A.render rowWriter (.constant 0)
theorem Family.record_file (A : Family k) (v : Fin k→ℕ) :
    A.recordPrinter.text v=RecordSource.file ((A.rows v).flatMap RecordSource.gate):=by
  rw [recordPrinter,A.rendered rowWriter (fun _=>rowFile) row_written]
  simp only [RecordSource.file,List.flatMap_assoc];rfl

end Paper7.WordSimulation.MultiTape.CounterCode.Stmt.Emitter
#print axioms Paper7.WordSimulation.MultiTape.CounterCode.Stmt.Emitter.Family.record_file
