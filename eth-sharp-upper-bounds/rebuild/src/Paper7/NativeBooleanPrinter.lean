import Paper7.NativeBooleanFile
import Paper7.WordMultiTapeRelativePrinter

/-! One fixed ordinary machine prints the expanded arithmetic file
directly from the same finite source template and original length
parameters. Every printed symbol, operand field and movement is paid. -/

namespace Paper7.NativeBoolean

open WordSimulation.MultiTape
open WordSimulation.MultiTape.CounterCode.Stmt.Emitter

def joinPrinters (ps : List (Printer Symbol k)) : Printer Symbol k:=ps.foldr append empty

theorem joined (ps : List (Printer Symbol k)) (v : Fin k→ℕ) :
    (joinPrinters ps).text v=ps.flatMap (fun p=>p.text v) := by
  induction ps with
  | nil=>rfl
  | cons p ps ih=>change p.text v++(joinPrinters ps).text v=_;rw [ih];rfl

def printConstant (b : Bool) : Printer Symbol k:=letter (.literal b)
def printBinary (kind : Kind) (x y : Term k) : Printer Symbol k:=
  append (unary x .tick .divider) (unary y .tick (.finish kind))

theorem binary_print (kind : Kind) (x y : Term k) (v : Fin k→ℕ) :
    (printBinary kind x y).text v=binaryRecord kind (x.eval v) (y.eval v) := by
  simp only [printBinary,append,unary_value,binaryRecord]

def old (x : Term k) (j : ℕ) : Term k:=((Term.constant 18).times x).plus (.constant j)

theorem old_address (x : Term k) (j : ℕ) (v : Fin k→ℕ) :
    (old x j).eval v=18*x.eval v+j := by
  simp only [old,Term.plus,Term.eval,Bin.eval,Term.times_value]

def printExpand (x y : Term k) (op : Fin 16) : Printer Symbol k:=
  joinPrinters [
   printConstant true,
   printBinary .sub (.constant 0) (old x 1),
   printBinary .sub (.constant 1) (old y 2),
   printBinary .mul (.constant 1) (.constant 0),
   printConstant (Interpreter.truth op false false),
   printBinary .mul (.constant 0) (.constant 1),
   printBinary .mul (.constant 4) (old y 6),
   printConstant (Interpreter.truth op false true),
   printBinary .mul (.constant 0) (.constant 1),
   printBinary .mul (old x 9) (.constant 6),
   printConstant (Interpreter.truth op true false),
   printBinary .mul (.constant 0) (.constant 1),
   printBinary .mul (old x 12) (old y 12),
   printConstant (Interpreter.truth op true true),
   printBinary .mul (.constant 0) (.constant 1),
   printBinary .add (.constant 9) (.constant 6),
   printBinary .add (.constant 4) (.constant 1),
   printBinary .add (.constant 1) (.constant 0)]

theorem expand_print (x y : Term k) (op : Fin 16) (v : Fin k→ℕ) :
    (printExpand x y op).text v=file (expand ⟨x.eval v,y.eval v,op⟩) := by
  simp only [printExpand,joined,List.flatMap_cons,List.flatMap_nil,printConstant,letter,
    binary_print,old_address,Term.eval,file,expand,record]

def printLayer : Renderer Symbol:=fun {k} W x y d op=>
  let j:=Term.var (Fin.last k)
  forBound W (ifEq j d.up
    (printExpand (RelativeSSA.gapExpr W.up j x.up) (RelativeSSA.gapExpr W.up j y.up) op)
    (printExpand (RelativeSSA.gapExpr W.up j j) (RelativeSSA.gapExpr W.up j j)
      (Flat.mask (fun a _=>a))))

theorem layer_print (W x y d : Term k) (op : Fin 16) (v : Fin k→ℕ) :
    (printLayer W x y d op).text v=
      file (compile (RelativeSSA.batch (W.eval v) ⟨x.eval v,y.eval v,d.eval v,op⟩)) := by
  simp only [printLayer,repeated,eq_test,expand_print,RelativeSSA.gap_value,Term.lifted,
    Term.eval,extend,Fin.lastCases_last,file,compile,RelativeSSA.batch,List.flatMap_map,List.flatMap_assoc]
  congr 1
  funext j
  simp only [RelativeSSA.cell]
  split <;> rfl

def printer (F : Family k) (W : Term k) : Printer Symbol k:=F.render printLayer W

theorem prints (F : Family k) (W : Term k) (v : Fin k→ℕ) :
    (printer F W).text v=file (compile (RelativeSSA.layers (W.eval v) (F.rows v))) := by
  rw [printer,F.rendered printLayer (fun n r=>file (compile (RelativeSSA.batch n r))) layer_print]
  simp only [file,compile,RelativeSSA.layers,List.flatMap_assoc]

theorem generated (F : Family k) (W : Term k) :
    ∃C d : ℕ,∀(v : Fin k→ℕ) (N : ℕ),(∀i,v i≤N)→
      ∃t,t≤C*(N+1)^d ∧
      let P:=printer F W
      let M:=UnaryLoader.fromUnary (sourceCode P) digits .blank
      let S:=WordSimulation.MultiTape.run M (UnaryLoader.input (sourceCode P) (rawValues P.scratch v)) t
      let ops:=compile (RelativeSSA.layers (W.eval v) (F.rows v))
      S.head (Fin.last (k+P.scratch))=((file ops).length:ℤ) ∧
      (∀z j,S.tape (Fin.last (k+P.scratch)) z j.castSucc=digits (Streaming.sym .blank (file ops) z) j) ∧
      M.table[code (read S)]=none ∧ parse (.first 0) (file ops)=some ops := by
  let P:=printer F W
  obtain ⟨C,d,poly⟩:=uniform_cost P
  refine ⟨C,d,?_⟩
  intro v N bound
  obtain ⟨t,ht,_,len,bytes,halt⟩:=ordinary P digits .blank blank_digits v N bound
  have emitted : P.text v=file (compile (RelativeSSA.layers (W.eval v) (F.rows v))) :=prints F W v
  rw [emitted] at len bytes
  exact ⟨t,ht.trans (poly N),len,bytes,halt,reads _⟩

#print axioms prints
#print axioms generated

end Paper7.NativeBoolean
