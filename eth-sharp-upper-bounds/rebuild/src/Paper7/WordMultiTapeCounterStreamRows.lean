import Paper7.WordMultiTapeCounterRawStream
import Paper7.WordMultiTapeProducerRows

/-! A physically generated two-pass row stream feeds the real compiler
and evaluator on the same tapes. The only nonblank initial files are
the token geometry and the original Boolean input memory. -/
namespace Paper7.WordSimulation.MultiTape.CounterCode.Fold.Replay
open Streaming Stmt Interpreter RecordSource

def byte (z : Sym) : Fin 8→Bool:=Fin.lastCases false (Printer.symbol z)
theorem byte_blank : byte StreamCode.empty=fun _=>false:=by
  funext i;refine Fin.lastCases rfl (fun j=>?_) i
  simp [byte,StreamCode.physical_blank]

def producer (r u : ℕ) (alpha : Alphabet (Option X) 8) (f g : X→Stmt Sym k):=device r u alpha byte StreamCode.empty f g
def evaluator (r u : ℕ) (alpha : Alphabet (Option X) 8) (f g : X→Stmt Sym k):=Physical.Producer.hardware (producer r u alpha f g)
def source (r u k : ℕ) (alpha : Alphabet (Option X) 8) (xs : List X) (mem : ℤ→Bool):=Physical.Producer.bootConfig (start r u k alpha xs) mem

theorem row_run (r u : ℕ) (alpha : Alphabet (Option X) 8) (f g : X→Stmt Sym k) (fc : ∀x,(f x).size<2^r) (gc : ∀x,(g x).size<2^u)
    (xs : List X) (mem : ℤ→Bool) (rs : List Row) {middle final_ : Store Sym k}
    (first_ : Pass f (zero Sym k) xs n middle) (second_ : Pass g middle xs h final_) (bytes : final_.out=RecordSource.file (rs.flatMap gate)) :
    ∃v,v≤n+xs.length+h+8*(lines rs).length+19 ∧ let R:=run (evaluator r u alpha f g) (source r u k alpha xs mem) v
      (∀z,R.tape ((Physical.Producer.rear (k+1)).slot 3) z 0=rows 0 mem rs z) ∧
      (evaluator r u alpha f g).table.get (code (read R))=none := by
  let G:=producer r u alpha f g
  let C:=start r u k alpha xs
  let end_:=snapshot u alpha byte StreamCode.empty g xs xs.length final_
  obtain ⟨t,ht,heads,write,halt⟩:=physical r u alpha byte StreamCode.empty byte_blank f g fc gc xs first_ second_
  have head : (run G C t).head (Fin.last (k+1))=(RecordSource.file (rs.flatMap gate)).length:=by
    change (run G C t).head=end_.head at heads
    rw [heads,←bytes]
    simp [end_,snapshot,frame,Cursors.frame,state,Store.atPC]
  have data (z : ℤ) (j : Fin 7) : (run G C t).tape (Fin.last (k+1)) z j.castSucc=Printer.symbol (sym StreamCode.empty (RecordSource.file (rs.flatMap gate)) z) j:=by
    change (run G C t).tape=end_.tape at write
    rw [write,←bytes]
    simp [end_,snapshot,frame,Cursors.frame,driver,compiler,byte,state,Store.atPC]
  obtain ⟨v,hv,memory,stop⟩:=Physical.Producer.boolean_rows G C rs mem t head data halt
  exact ⟨v,by omega,memory,stop⟩

end Paper7.WordSimulation.MultiTape.CounterCode.Fold.Replay
#print axioms Paper7.WordSimulation.MultiTape.CounterCode.Fold.Replay.row_run
