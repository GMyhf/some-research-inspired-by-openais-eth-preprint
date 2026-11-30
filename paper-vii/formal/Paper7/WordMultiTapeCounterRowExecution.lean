import Paper7.WordMultiTapeProducerRows
import Paper7.WordMultiTapeUnaryProgram

/-! Physical row execution for an arbitrary counter program that emits
the canonical Boolean row bytes. The complete ordinary machine has a
finite fixed control, a loader from actual unary parameters, two rewinds
and an evaluator. -/
namespace Paper7.WordSimulation.MultiTape.CounterCode.Stmt.CounterRows
open Interpreter RecordSource

def producer (c : Stmt Sym k):=UnaryLoader.fromUnary c Printer.symbol StreamCode.empty
def machine (c : Stmt Sym k):=Physical.Producer.hardware (producer c)
def boot (c : Stmt Sym k) (ns : Fin k→ℕ) (m : ℤ→Bool):=Physical.Producer.bootConfig (UnaryLoader.input (b:=6) c ns) m

theorem physical (c : Stmt Sym k) (ns : Fin k→ℕ) (N : ℕ) (cap : ∀i,ns i≤N) (m : ℤ→Bool)
    (rs : List Row) (dest : Store Sym k) (n : ℕ) (trace : Does c ⟨ns,[]⟩ n dest) (file_ : dest.out=RecordSource.file (rs.flatMap gate)) :
    ∃u,u≤N+n+8*(lines rs).length+15 ∧ let R:=run (machine c) (boot c ns m) u
       (∀z,R.tape ((Physical.Producer.rear k).slot 3) z 0=rows 0 m rs z) ∧
         (machine c).table.get (code (read R))=none := by
  obtain ⟨t,ht,_,head,data,halt⟩:=UnaryLoader.ordinary Printer.symbol StreamCode.empty StreamCode.physical_blank ns N cap trace
  rw [file_] at head data
  obtain ⟨u,hu,mem,stop⟩:=Physical.Producer.boolean_rows (producer c) (UnaryLoader.input (b:=6) c ns) rs m t head data halt
  exact ⟨u,by omega,mem,stop⟩

end Paper7.WordSimulation.MultiTape.CounterCode.Stmt.CounterRows
#print axioms Paper7.WordSimulation.MultiTape.CounterCode.Stmt.CounterRows.physical
