import Paper7.WordMemoryPublicWitnessChunks
import Paper7.WordMultiTapeTemplateRecords
import Paper7.WordMemoryPublicSortParameters
import Paper7.WordMemoryPublicSortClock

/-! Fixed counter sources for complete row and output chunks. Address
arithmetic and all loops are compiled into finite head-movement programs. -/
namespace Paper7.WordSimulation.PackedLog.Reply.PublicFile
open MultiTape MultiTape.Interpreter MultiTape.RecordSource
open MultiTape.CounterCode.Stmt.Emitter MultiTape.CounterCode.Stmt.Emitter.Public

structure Source (k : ℕ) where
  printer : Printer Sym k
  chunks : (Fin k → ℕ) → List Chunk
  exact_ (v : Fin k → ℕ):printer.text v=file (records (chunks v))

def span (base n : ℕ):=(List.range n).map (fun i=>base+i)
def spanPrinter (base n : Term k):Printer Sym k:=
  forBound n (fetch (base.up.plus index) (.plain .emit))
theorem printed_span (b n : Term k) (v : Fin k → ℕ):
    (spanPrinter b n).text v=file ((span (b.eval v) (n.eval v)).map Flat.OutputFile.printAt):=by
  rw [spanPrinter,repeated]
  simp only [CounterCode.Stmt.Emitter.fetched,Term.plus,Term.eval,Bin.eval,Term.lifted,index_value,file,span,List.flatMap_map]
  rfl

def make (F : Family k) (base n : Term k) : Source k where
  printer:=append F.recordPrinter (spanPrinter base n)
  chunks:=fun v=>[⟨F.rows v,span (base.eval v) (n.eval v)⟩]
  exact_:=by intro v;change F.recordPrinter.text v++_=_
             rw [F.record_file,printed_span]
             simp [records,Chunk.records,Flat.OutputFile.records,file]

def only (F : Family k):Source k:=make F (.constant 0) (.constant 0)
def echo (base n : Term k):Source k:=make .empty base n

def combine (a b : Source k):Source k where
  printer:=append a.printer b.printer
  chunks:=fun v=>a.chunks v++b.chunks v
  exact_:=by intro v;change a.printer.text v++_=_
             rw [a.exact_,b.exact_];simp [file,records]

def loop (n : Term k) (body : Source (k+1)):Source k where
  printer:=forBound n body.printer
  chunks:=fun v=>(List.range (n.eval v)).flatMap (fun i=>body.chunks (extend v i))
  exact_:=by intro v;rw [repeated];simp [body.exact_,file,records,List.flatMap_assoc]

def according (n : Term k) (body : Source (k+2)):Source k where
  printer:=Bitonic.PublicTrace.dimensions n body.printer
  chunks:=fun v=>let d:=depth (n.eval v);body.chunks (extend (extend v (Bitonic.slots d)) d)
  exact_:=by intro v;rw [Bitonic.PublicTrace.measured_dimensions];exact body.exact_ _

end Paper7.WordSimulation.PackedLog.Reply.PublicFile
#print axioms Paper7.WordSimulation.PackedLog.Reply.PublicFile.according
