import Paper7.WordMemoryPublicWitnessSource
import Paper7.WordMultiTapeUniformFamily

/-! A single fixed source printer rewinds its generated record file and
hands it directly to the fixed physical evaluator. All computed output
bits are emitted in order, with every true head movement charged. -/
namespace Paper7.WordSimulation.PackedLog.Reply.PublicFile
open MultiTape MultiTape.Interpreter MultiTape.RecordSource
open MultiTape.CounterCode.Stmt.Emitter

def Source.producer (P : Source k):=UnaryLoader.fromUnary (sourceCode P.printer) Printer.symbol StreamCode.empty
def Source.input (P : Source k) (v : Fin k → ℕ):=
  UnaryLoader.input (b:=6) (sourceCode P.printer) (rawValues P.printer.scratch v)
def Source.machine (P : Source k):=Physical.Producer.hardware P.producer
def Source.boot (P : Source k) (v : Fin k → ℕ) (m : ℤ → Bool):=Physical.Producer.bootConfig (P.input v) m
def Source.output (P : Source k):=(Physical.Producer.rear (k+P.printer.scratch)).slot 4
def Source.ram (P : Source k):=(Physical.Producer.rear (k+P.printer.scratch)).slot 3

theorem Source.physical (P : Source k):
    ∃C d : ℕ,∀(v : Fin k → ℕ) N,(∀i,v i ≤ N) → ∀m : ℤ → Bool,∃t,t ≤ C*(N+1)^d ∧ 
      let X:=result (P.chunks v) m
      let S:=run P.machine (P.boot v m) t
      (∀z,S.tape P.ram z 0=X.1 z) ∧ S.head P.output=X.2.length ∧ 
      (∀i:Fin X.2.length,S.tape P.output i.val 0=X.2.get i) ∧ P.machine.table.get (code (read S))=none:=by
  let fee:Fee:=.add (.mul (.fixed 8) (.add (.add .input P.printer.fee) (.fixed 2))) (.fixed 13)
  obtain ⟨C,d,poly⟩:=fee.polynomial
  refine ⟨C,d,?_⟩;intro v N bound m
  let xs:=records (P.chunks v)
  obtain ⟨u,hu,_,head,data,halt⟩:=CounterCode.Stmt.Emitter.ordinary P.printer Printer.symbol StreamCode.empty StreamCode.physical_blank v N bound
  rw [P.exact_] at head data
  have reached:=(reach P.producer (P.input v) u (Fin.last (k+P.printer.scratch))).2
  change (run P.producer (P.input v) u).head (Fin.last (k+P.printer.scratch)) ≤ 0+(u:ℤ) at reached
  change (run P.producer (P.input v) u).head (Fin.last (k+P.printer.scratch))=(file xs).length at head
  rw [head] at reached
  have length_:(file xs).length ≤ u:=by omega
  obtain ⟨t,ht,mem,output_,stream,done⟩:=Physical.Producer.attached P.producer (P.input v) xs m u (live _) head data halt
  have limit:=StreamCode.price_bound xs
  have visits:=(size_cost xs).2
  change (StreamCode.ops xs).length ≤ 2*(file xs).length at visits
  have good:=all_exec (P.chunks v) (fresh m) rfl rfl
  let R:=result (P.chunks v) m
  change _ ∧ _ ∧ (Guarded.eval (StreamCode.ops xs) (fresh m)).mem=R.1 ∧ 
    (Guarded.eval (StreamCode.ops xs) (fresh m)).out=0+R.2.length ∧ 
    (Guarded.eval (StreamCode.ops xs) (fresh m)).stream=paste 0 (fun _=>false) R.2 at good
  refine ⟨t,le_trans ?_ (poly N),fun z=>(mem z).trans (congrFun good.2.2.1 z),?_,?_,done⟩
  · change t ≤ 8*(N+P.printer.fee.eval N+2)+13;omega
  · exact output_.trans (by simpa only [zero_add] using good.2.2.2.1)
  · intro i
    exact (stream _).trans ((congrFun good.2.2.2.2 _).trans (by simpa only [zero_add] using paste_at 0 (fun _=>false) R.2 i))

end Paper7.WordSimulation.PackedLog.Reply.PublicFile
#print axioms Paper7.WordSimulation.PackedLog.Reply.PublicFile.Source.physical
