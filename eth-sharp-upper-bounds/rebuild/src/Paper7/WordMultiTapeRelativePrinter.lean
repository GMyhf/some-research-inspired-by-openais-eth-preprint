import Paper7.WordMultiTapeRelativeFile
import Paper7.WordMultiTapeRelativeCircuit
import Paper7.WordMultiTapeTemplateRecords

/-! A single ordinary machine prints the entire immutable shared
Boolean description from finite unary length parameters. Every source
address comparison, loop, numeral copy and tape move has a polynomial
bound derived structurally from the original finite template. -/
namespace Paper7.WordSimulation.MultiTape.RelativeSSA
open CounterCode.Stmt.Emitter

def gapExpr (w j i : Term k):=j.plus ((w.minus (.constant 1)).minus i)
theorem gap_value (w j i : Term k) (v : Fin k→ℕ) :
    (gapExpr w j i).eval v=gap (w.eval v) (j.eval v) (i.eval v):=rfl

def gateEmitter (x y : Term k) (op : Fin 16) : Printer Sym k:=
  append (unary x .tick .divider) (unary y .tick (.finish op))
theorem gate_print (x y : Term k) (op : Fin 16) (v : Fin k→ℕ) :
    (gateEmitter x y op).text v=record ⟨x.eval v,y.eval v,op⟩:=by
  simp only [gateEmitter,append,unary_value,record]

def printLayer : Renderer Sym:=fun {k} W x y d op=>
  let j:=Term.var (Fin.last k)
  forBound W (ifEq j d.up (gateEmitter (gapExpr W.up j x.up) (gapExpr W.up j y.up) op)
    (gateEmitter (gapExpr W.up j j) (gapExpr W.up j j) (Flat.mask (fun a _=>a))))

theorem prints_layer (W x y d : Term k) (op : Fin 16) (v : Fin k→ℕ) :
    (printLayer W x y d op).text v=file (batch (W.eval v) ⟨x.eval v,y.eval v,d.eval v,op⟩):=by
  simp only [printLayer,repeated,eq_test,gate_print,gap_value,Term.lifted,Term.eval,extend,Fin.lastCases_last,
    file,batch,List.flatMap_map]
  congr 1;funext j
  simp only [cell]
  split <;> rfl

def printer (F : Family k) (w : Term k):=F.render printLayer w
theorem prints (F : Family k) (w : Term k) (v : Fin k→ℕ) :
    (printer F w).text v=file (layers (w.eval v) (F.rows v)):=by
  rw [printer,F.rendered printLayer (fun n r=>file (batch n r)) prints_layer]
  simp only [file,layers,List.flatMap_assoc]

theorem generated (F : Family k) (w : Term k) :
    ∃C d : ℕ,∀(v : Fin k→ℕ) (N : ℕ), (∀i,v i≤N)→
      ∃t,t≤C*(N+1)^d ∧
      let P:=printer F w
      let M:=UnaryLoader.fromUnary (sourceCode P) digits .blank
      let S:=MultiTape.run M (UnaryLoader.input (sourceCode P) (rawValues P.scratch v)) t
      let gs:=layers (w.eval v) (F.rows v)
      S.head (Fin.last (k+P.scratch))=((file gs).length:ℤ) ∧
      (∀z j,S.tape (Fin.last (k+P.scratch)) z j.castSucc=digits (Streaming.sym .blank (file gs) z) j) ∧
      M.table[code (read S)]=none ∧ parse (.first 0) (file gs)=some gs:=by
  let P:=printer F w
  obtain ⟨C,d,poly⟩:=uniform_cost P
  refine ⟨C,d,?_⟩
  intro v N bound
  obtain ⟨t,ht,_,len,bytes,halt⟩:=ordinary P digits .blank blank_digits v N bound
  have emitted : P.text v=file (layers (w.eval v) (F.rows v)):=prints F w v
  rw [emitted] at len bytes
  exact ⟨t,ht.trans (poly N),len,bytes,halt,reads _⟩

end Paper7.WordSimulation.MultiTape.RelativeSSA
#print axioms Paper7.WordSimulation.MultiTape.RelativeSSA.generated
