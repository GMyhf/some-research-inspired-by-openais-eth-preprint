import Paper7.NativeBooleanPrinter
import Paper7.WordMultiTapeRelativePadding

/-! Raw inputs contain exactly the original Boolean wires. All later
zero cells are physically printed as constant Boolean macros, and
then expanded into the same arithmetic record format. -/

namespace Paper7.NativeBoolean

open WordSimulation.MultiTape
open WordSimulation.MultiTape.CounterCode.Stmt.Emitter

def rawPrinter (n W : Term k) (F : Family k) : Printer Symbol k:=
  append (forBound (W.minus n) (text (file (expand RelativeSSA.zeroGate)))) (printer F W)

theorem padding_file (n : ℕ) :
    (List.range n).flatMap (fun _=>file (expand RelativeSSA.zeroGate))=
      file (compile (List.replicate n RelativeSSA.zeroGate)) := by
  induction n with
  | zero=>rfl
  | succ n ih=>
    rw [List.range_succ,List.flatMap_append,ih,List.replicate_succ' (a:=RelativeSSA.zeroGate)]
    simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil,file,compile,List.flatMap_append]

theorem raw_printed (n W : Term k) (F : Family k) (v : Fin k→ℕ) :
    (rawPrinter n W F).text v=file (compile (RelativeSSA.rawGates (n.eval v) (W.eval v) (F.rows v))) := by
  simp only [rawPrinter,append,repeated,text_value,Term.minus,Term.eval,Bin.eval]
  rw [padding_file,prints]
  simp only [RelativeSSA.rawGates,RelativeSSA.padding,file,compile,List.flatMap_append]

theorem printed_machine (P : Printer Symbol k) (ops : (Fin k→ℕ)→List Op)
    (printed : ∀v,P.text v=file (ops v)) :
    ∃C d : ℕ,∀(v : Fin k→ℕ) (N : ℕ),(∀i,v i≤N)→
      ∃t,t≤C*(N+1)^d ∧
      let M:=UnaryLoader.fromUnary (sourceCode P) digits .blank
      let S:=WordSimulation.MultiTape.run M (UnaryLoader.input (sourceCode P) (rawValues P.scratch v)) t
      S.head (Fin.last (k+P.scratch))=((file (ops v)).length:ℤ) ∧
      (∀z j,S.tape (Fin.last (k+P.scratch)) z j.castSucc=digits (Streaming.sym .blank (file (ops v)) z) j) ∧
      M.table[code (read S)]=none ∧ parse (.first 0) (file (ops v))=some (ops v) ∧
      (file (ops v)).length≤t := by
  obtain ⟨C,d,poly⟩:=uniform_cost P
  refine ⟨C,d,?_⟩
  intro v N bound
  obtain ⟨t,ht,_,len,bytes,halt⟩:=ordinary P digits .blank blank_digits v N bound
  rw [printed] at len bytes
  let M:=UnaryLoader.fromUnary (sourceCode P) digits .blank
  let start:=UnaryLoader.input (b:=6) (sourceCode P) (rawValues P.scratch v)
  have reached:=(reach M start t (Fin.last (k+P.scratch))).2
  change (WordSimulation.MultiTape.run M start t).head (Fin.last (k+P.scratch))≤0+(t:ℤ) at reached
  rw [len] at reached
  exact ⟨t,ht.trans (poly N),len,bytes,halt,reads _,by omega⟩

#print axioms raw_printed
#print axioms printed_machine

end Paper7.NativeBoolean
