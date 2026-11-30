import Paper7.WordMemoryPublicWitnessMachine
import Paper7.WordMemoryPublicSortFile
import Paper7.WordMemoryPublicOutputRanges

/-! An indexed output description denotes reads from the original
physical memory. Its printer issues each real addressed output
instruction, in order, including reads whose data bit is zero. -/
namespace Paper7.DNNF.Explicit.PinnedFile
open WordSimulation WordSimulation.Bitonic.PublicTrace WordSimulation.PackedLog.Reply.PublicFile
open MultiTape MultiTape.RecordSource MultiTape.CounterCode.Stmt.Emitter MultiTape.CounterCode.Stmt.Emitter.Public

def stream (xs:List ℕ):=RecordSource.file (xs.map Flat.OutputFile.printAt)
theorem stream_append (xs ys:List ℕ):stream (xs++ys)=stream xs++stream ys:=by
  simp [stream,RecordSource.file]
theorem stream_flat (xs:List X) (f:X→List ℕ):stream (xs.flatMap f)=xs.flatMap (fun z=>stream (f z)):=by
  simp only [stream,RecordSource.file,List.map_flatMap,List.flatMap_assoc]
structure ReadPlan (k:ℕ) where
  printer:Printer Sym k
  keys:(Fin k→ℕ)→List ℕ
  writes:∀v,printer.text v=stream (keys v)
namespace ReadPlan
def none_:ReadPlan k:=⟨empty,fun _=>[],fun _=>rfl⟩
def cell (x:Term k):ReadPlan k:=⟨fetch x (.plain .emit),fun v=>[x.eval v],fun v=>by
  rw [fetched];simp [stream,RecordSource.file,Flat.OutputFile.printAt]⟩
def append_ (a b:ReadPlan k):ReadPlan k:=⟨append a.printer b.printer,fun v=>a.keys v++b.keys v,
  fun v=>by change a.printer.text v++b.printer.text v=_;rw [a.writes,b.writes,stream_append]⟩
def each_ (n:Term k) (a:ReadPlan (k+1)):ReadPlan k:=⟨forBound n a.printer,
  fun v=>(List.range (n.eval v)).flatMap (fun j=>a.keys (extend v j)),
  fun v=>by rw [repeated,stream_flat];apply List.flatMap_congr;intro j _;exact a.writes _⟩
def when_ (t:Test k) (a b:ReadPlan k):ReadPlan k where
  printer:=t.select a.printer b.printer
  keys v:=if t.scan.text v=[] then b.keys v else a.keys v
  writes v:=by rw [Test.select,Counted.empty_test];split <;>first | exact a.writes v | exact b.writes v
def atLE (x y:Term k) (a b:ReadPlan k):ReadPlan k where
  printer:=ifLE x y a.printer b.printer
  keys v:=if x.eval v≤y.eval v then a.keys v else b.keys v
  writes v:=by rw [le_test];split <;>first | exact a.writes v | exact b.writes v
def dyadic (rev:Bool) (n:Term k) (a:ReadPlan (k+1)):ReadPlan k where
  printer:=dyadicLoop rev n a.printer
  keys v:=(if rev then (dyads (n.eval v)).reverse else dyads (n.eval v)).flatMap (fun j=>a.keys (extend v j))
  writes v:=by rw [dyadic_text,stream_flat];apply List.flatMap_congr;intro j _;exact a.writes _
def measured (p:Printer X k) (a:ReadPlan (k+1)):ReadPlan k where
  printer:=Counted.withLength p a.printer
  keys v:=a.keys (extend v (p.text v).length)
  writes _:=a.writes _
def asSource (a:ReadPlan k):Source k where
  printer:=a.printer
  chunks v:=[⟨[],a.keys v⟩]
  exact_ v:=by rw [a.writes];simp [PackedLog.Reply.PublicFile.records,Chunk.records,Flat.OutputFile.records,stream]
theorem read_all (a:ReadPlan k) (v:Fin k→ℕ) (m:ℤ→Bool):
    result (a.asSource.chunks v) m=(m,(a.keys v).map (fun j:ℕ=>m j)):=by
  change (m,_++[])=_;simp only [List.append_nil];rfl
end ReadPlan
end Paper7.DNNF.Explicit.PinnedFile
#print axioms Paper7.DNNF.Explicit.PinnedFile.ReadPlan.read_all
