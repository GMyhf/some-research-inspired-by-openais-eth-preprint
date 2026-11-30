import Paper7.CircuitOracleCircuitDimensions
import Paper7.CircuitOracleCountBank

namespace Paper7.CircuitLanguages.Relativized.Counter.CircuitScan
open CountBank WordSimulation.MultiTape.CounterCode WordSimulation.MultiTape.CounterCode.Stmt

def firstTag (tag : Word):Word:=true::List.replicate tag.length true
def prefixCode (tag : Word):Piece 13:=
  (((Piece.write (firstTag tag)).thenDo (.arith (emitKept 11 4 5 true))).thenDo (.write (false::tag))).thenDo
    (.ofCode (scan some (fun _=>false)))
def prefixFee (n l : ℕ):=(l+2)+1+(10*n+3)+1+(l+2)+1+n
def prepared (tag xs : Word):Word:=true::Relativized.header (tag++xs)
theorem prefix_run (tag xs : Word) (w : ℕ) (A : Word→Bool):Runs (prefixCode tag) (Fields.word xs) A (start xs.length w)
    ⟨xs.length,(bank xs.length w 0 (empty [])).reg,prepared tag xs⟩ (prefixFee xs.length tag.length):=by
  let x:=Fields.word xs
  let n:=xs.length
  let a:=firstTag tag
  let b:=a++List.replicate n true
  let e:=b++(false::tag)
  let s:=bank n w 0 (empty a)
  have begin_:=run_write a x A (start n w)
  have kept_:=kept s (11:Fin 13) 4 5 true (by decide) (by decide) (by decide) rfl rfl
  have head_:=run_arith x A 0 kept_
  have tail:=run_write (false::tag) x A (⟨0,s.reg,b⟩:Data 13)
  let pre:Data 13:=⟨0,s.reg,e⟩
  have scan_:=scan_end x A some (fun _ : Fin 13=>false) pre rfl
  have last:Runs (.ofCode (scan some (fun _ : Fin 13=>false))) x A pre ⟨xs.length,s.reg,e++xs⟩ xs.length:=by
    refine ⟨(0:Fin 1),?_⟩
    simpa [pre,x,Fields.word,sourceWord] using scan_
  have final_:e++xs=prepared tag xs:=by
    simp only [e,b,a,firstTag,prepared,Relativized.header,Fields.unary,n,List.length_append,List.replicate_add tag.length xs.length,List.cons_append,List.append_assoc,List.nil_append]
  have path:=run_join (run_join (run_join begin_ head_) tail) last
  rw [final_] at path
  rw [show s.reg 11=xs.length from rfl] at path
  simpa only [a,firstTag,List.length_cons,List.length_replicate,prefixFee] using path

end Paper7.CircuitLanguages.Relativized.Counter.CircuitScan
#print axioms Paper7.CircuitLanguages.Relativized.Counter.CircuitScan.prefix_run



