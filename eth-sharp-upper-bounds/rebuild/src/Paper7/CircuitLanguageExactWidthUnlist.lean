import Paper7.CircuitOracleThinHeader
import Paper7.CircuitOracleWidthReaderHead
import Paper7.CircuitLanguageDecoderTape
import Paper7.CircuitLanguageExplicitLayout

namespace Paper7.CircuitLanguages.Preparation.CountCompiler.ListedHeader
open ReductionLanguages Relativized Relativized.Counter WordSimulation.MultiTape

def dropCode : Piece 13:= (Piece.ofCode WidthReader.readHead).thenDo (.ofCode (scan some (fun _=>false)))
def strip:=warm dropCode
def stripped:Fin strip.k:=Counter.port 13

set_option maxRecDepth 8192 in
theorem tail_file (w : ℕ) (tail : Word):let x:=Fields.word (Fields.unary w++tail)
    Decoder.At strip stripped x (Fields.word tail) (3*x.1+5):=by
  let A:Word→Bool:=fun _=>false
  let x:=Fields.word (Fields.unary w++tail)
  let d:=WidthReader.data (w+1) 0 w
  have eq:WidthReader.data 0 0 0=Data.empty:=by unfold WidthReader.data Data.empty;congr 1;funext j;simp [WidthReader.regs]
  have header:Runs (.ofCode WidthReader.readHead) x A Data.empty d (w+1):=by
    refine ⟨(1:Fin 2),w+1,le_rfl,?_,rfl⟩
    simpa only [List.nil_append,List.length_nil,Nat.zero_add,eq,x,Fields.unary,List.append_assoc,List.singleton_append,d] using
      WidthReader.header [] tail A w 0
  have n:(Fields.unary w).length=w+1:=by simp [Fields.unary]
  have suffix:=ThinQuery.copied (Fields.unary w) tail A (WidthReader.regs 0 w) []
  rw [n,List.nil_append] at suffix
  have run_:=run_join header suffix
  obtain ⟨t,cap,stop,zero,file⟩:=warmed run_
  have size_:x.1=w+1+tail.length:=by change (Fields.unary w++tail).length=_;rw [List.length_append,n]
  refine ⟨t,?_,stop,zero,file⟩
  change t≤w+1+1+tail.length+tail.length+4 at cap
  change t≤3*x.1+5;omega

end Paper7.CircuitLanguages.Preparation.CountCompiler.ListedHeader
#print axioms Paper7.CircuitLanguages.Preparation.CountCompiler.ListedHeader.tail_file

