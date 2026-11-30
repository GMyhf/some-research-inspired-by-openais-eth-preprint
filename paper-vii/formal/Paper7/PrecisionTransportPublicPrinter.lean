import Paper7.GlobalParityParameterFrame
import Paper7.NativePublicQueryBinaryOutput
import Paper7.NativeBooleanUniformCompiler
import Paper7.NativeDfsFileArguments

/-! The actual finite public arithmetic-symbol printer is run from the
unary original input length. Its complete seven-track spelling is returned
as an ordinary immutable file, before seeing any private assignment. -/
noncomputable section
namespace Paper7.NativeValueOracle.CodeConstructor
open NativeBoolean NativeBoolean.ParameterStream NativeDfsControl.Files NativeBinary
open WordSimulation WordSimulation.MultiTape CounterCode.Stmt.Emitter UniformTableau
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open scoped Classical
def parameters (n:ℕ):Fin 3→ℕ:=![n,0,0]
def asHeader (p:Printer Symbol 1):Printer Symbol 4 where
  scratch:=p.scratch
  fee:=p.fee
  text:=fun v=>p.text (fun _=>v 0)
  stmt:=fun f w=>p.stmt (fun _=>f 0) w
  run:=fun f w s n prior clean limit=>p.run (fun _=>f 0) w s n (fun _=>prior 0) clean (fun _=>limit 0)
abbrev boot (n:ℕ):=binarySource (by decide:3≤123) (parameters n) []
theorem started:Prints NativeDfsControl.Files.tally (fun n=>Fields.bits (boot n)):=by
  let P:=fun _ :Bool=>GlobalParityParameterFrame.spelling (.parameter 0)
  let end_:=GlobalParityParameterFrame.spelling (.parameter (Fin.last 3))++GlobalParityParameterFrame.spelling .end_
  apply ((substitute NativeDfsControl.Files.tally P).append (constant NativeDfsControl.Files.tally end_)).congr;intro n
  have at_:(NativeDfsControl.Files.tally n).flatMap P=(List.replicate n (.parameter 0:RawFamily.Token 4)).flatMap GlobalParityParameterFrame.spelling:=by
    induction n with
    | zero=>rfl
    | succ n ih=>change (List.replicate (n+1) true).flatMap P=_;rw [List.replicate_succ,List.replicate_succ,List.flatMap_cons,List.flatMap_cons];exact congrArg (_++·) ih
  rw [at_,boot,binarySource,GlobalParityParameterFrame.token_bits]
  have h0:Fin.lastCases 0 (![n,0,0]:Fin 3→ℕ) (0:Fin 4)=n:=rfl
  have h1:Fin.lastCases 0 (![n,0,0]:Fin 3→ℕ) (1:Fin 4)=0:=rfl
  have h2:Fin.lastCases 0 (![n,0,0]:Fin 3→ℕ) (2:Fin 4)=0:=rfl
  simp [sourceFile,RawFamily.header,parameters,extend,GlobalParityParameterFrame.spelling,end_,h0,h1,h2]
theorem printed (p:Printer Symbol 1) (D:ℕ→Description) (name:∀n,p.text (Fixed.values n)=(D n).write):
    Prints NativeDfsControl.Files.tally (fun n=>Fields.bits (BinaryCode.query (D n))):=by
  let H:=asHeader p;let T:Printer Symbol 4:=empty
  obtain ⟨C,d,clock⟩:=binary_clock H T (by decide:3≤123)
  let F:=binaryFamily H T (by decide:3≤123) C d;let s:=binarySelection H T (by decide:3≤123) C d
  obtain ⟨A,e,ordinary⟩:=FamilyFile.files F s
  apply started.raw ordinary;intro n
  obtain ⟨t,ht,done_⟩:=clock (parameters n) []
  have spell:output H T (parameters n) []=(D n).write:=by
    change p.text (fun _=>dimensions (parameters n) [] 0)++[]++[]=(D n).write
    simp only [List.append_nil];exact name n
  have live:Symbol.blank∉output H T (parameters n) []:=spell ▸ NativeArithmeticFile.Transpose.written_real _
  have q:=binary_output H T (by decide:3≤123) C d (parameters n) [] t ht done_ live
  rw [spell,←BinaryCode.bits_encoded] at q;simpa only [Fields.bits_word] using q
theorem tableau (D:Decider) (o:Fin D.k) (clock:Term 1) (b:Fin 2):Prints NativeDfsControl.Files.tally
    (fun n=>Fields.bits (BinaryCode.query (Tableau.description D.machine D.control clock o b n))):=
  printed (Tableau.packageWriter D.machine D.control clock o b) _ (Tableau.package_written D.machine D.control clock o b)
end Paper7.NativeValueOracle.CodeConstructor
#print axioms Paper7.NativeValueOracle.CodeConstructor.tableau
