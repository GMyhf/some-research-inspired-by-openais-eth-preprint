import Paper7.PrecisionTransportPublicPrinter
import Paper7.PrecisionTransportAddressCircuit
import Paper7.PrecisionTransportIntegerCircuit
import Paper7.WordClassVariableFiles

/-! A public length can choose any valid finite list of integer
addition, subtraction, multiplication and Boolean-constant instructions.
Together the two integer outputs spell a whole variable-length numerical
address reply, including its final zero bits. -/
noncomputable section
namespace Paper7.NativeValueOracle.IntegerFiles
open NativeBoolean NativeDfsControl.Files NativeBinary WordClass.Physical
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open WordSimulation.MultiTape UniformTableau CounterCode.Stmt.Emitter
structure Template where
  width:ℕ→ℕ
  body:Fin 2→ℕ→List Op
def Template.code (C:Template) (b:Fin 2) (n:ℕ):Description:=⟨n,C.width n,C.body b n⟩
structure Public (C:Template):Prop where
  width:Num tally C.width
  constructor:∀b,Prints tally (fun n=>Fields.bits (BinaryCode.query (C.code b n)))
  valid:∀b n,NativeBoolean.Valid (Evaluation.base n) (C.body b n)
def Gives (C:Template) (S:Addresses.Family):Prop:=∀a:S.Index,
  let x:=Fields.word (S.source a);let y:=Fields.word (S.value a)
  y.1≤C.width x.1 ∧ ∀b,
    CircuitInteger.integer (C.code b x.1) x.2=(FiniteThreshold.number (AddressCircuit.track (C.width x.1) y b):ℕ)
def HasArithmetic (S:Addresses.Family):Prop:=∃C:Template,Public C ∧ Gives C S
def fromTableau (D:Decider) (o:Fin D.k) (A e:ℕ):Template where
  width:=AddressCircuit.width_ A e
  body:=fun b n=>(AddressCircuit.circuit D o A e b n).body
theorem from_files {S:Addresses.Family} (works:S.FP):HasArithmetic S:=by
  obtain ⟨D,o,A,e,read_⟩:=AddressCircuit.of_machine works
  let C:=fromTableau D o A e
  have present:Num tally C.width:=by
    have both:=(WordClass.VariableFiles.budget A e (copy tally)).append (copy tally)
    have size:Num tally (fun n=>WordClass.VariableFiles.cap A e n+n):=both.congr (fun n=>(List.replicate_add ..).symm)
    apply size.successor.congr;intro n
    change List.replicate _ true=List.replicate (AddressCircuit.width_ A e n) true
    unfold AddressCircuit.width_ AddressCircuit.clock_;rw [Tableau.output_width,Fixed.polynomial_value];rfl
  refine ⟨C,⟨present,fun b=>CodeConstructor.tableau D o (AddressCircuit.clock_ A e) b,
    fun b n=>Tableau.description_valid D.machine D.control (AddressCircuit.clock_ A e) o b n⟩,?_⟩
  intro a;let x:=Fields.word (S.source a);let y:=Fields.word (S.value a)
  have h:=read_ a
  have W:C.width x.1=A*(x.1+1)^e+x.1+1:=by
    change (Tableau.outputWidth (Fixed.polynomial A e)).eval (Fixed.values x.1)=_
    rw [Tableau.output_width,Fixed.polynomial_value]
  refine ⟨?_,h.2⟩
  have hlen:y.1≤x.1+A*(x.1+1)^e:=h.1
  change y.1≤C.width x.1;rw [W];omega
end Paper7.NativeValueOracle.IntegerFiles
#print axioms Paper7.NativeValueOracle.IntegerFiles.from_files
