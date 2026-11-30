import Paper7.UniversalPhysicalUniversal
import Paper7.TruthPhysicalCompile

/-! From the sole unary family index, generate the actual universal
verifier, convert its gates with the measured NAND adapter, materialize
names, and print the original source file supplied to a rewriter. -/
namespace Paper7.UniversalPhysical
open SharedCircuit BitStream PolynomialBounds

def generateSource (s:ℕ) : Source×ℕ :=
  let v:=UniversalGenerator.generated s
  let t:=TruthPhysical.build v.1.body
  let p:Source:=⟨(s+1)*UniversalCodec.width s+s,t.code.length,
    UniversalPadding.inputMap (SerializedBox.universalNames s) t.code.body,t.code.refs v.1.output⟩
  (p,v.2.2.2+v.2.1+v.2.2.1+20*UniversalGenerator.allOpcodeColumns s+
    t.visits+t.accesses+t.code.length+p.inputs+(sourceFile.bits p).length+1)

theorem generate_source (s:ℕ) : (generateSource s).1=universalSource s := by
  let v:=UniversalGenerator.generated s
  let make (t:TruthToNand.Compiled (UniversalExecution.Input s) v.1.length):Source:=
    ⟨(s+1)*UniversalCodec.width s+s,t.length,
      UniversalPadding.inputMap (SerializedBox.universalNames s) t.body,t.refs v.1.output⟩
  change make (TruthPhysical.build v.1.body).code=make (TruthToNand.compile v.1.body)
  exact congrArg make (TruthPhysical.build_spec v.1.body)

theorem source_file_bound (p:Source) :
    sourceLength p≤p.inputs+1+2*(p.gates+1)+1+p.gates*(2+p.inputs+2*p.gates)+p.gates := by
  have h:=BitStream.nand_bound (address p.inputs) (addressWidth p.inputs) (fun _=>le_rfl) p.body p.output
  have wi:=clog_linear p.inputs
  have wg:=clog_linear p.gates
  have wh:=clog_linear (p.gates+1)
  have hg:=Nat.mul_le_mul_left p.gates (show 2+addressWidth p.inputs+2*addressWidth p.gates≤2+p.inputs+2*p.gates by omega)
  unfold sourceLength
  rw [Codec.bit_length]
  change p.inputs+1+(BitStream.dag (nandRecord (address p.inputs))).size ⟨p.gates,p.body,p.output⟩≤_
  omega

theorem width_polynomial : Bounded UniversalCodec.width :=
  mono (fun s=>clog_linear (2+s+s^2))
    (add (add (const 2) identity) (power identity 2))

theorem input_polynomial : Bounded (fun s=>(universalSource s).inputs) :=
  add (mul (add identity (const 1)) width_polynomial) identity

theorem verifier_polynomial : Bounded (fun s=>(UniversalOutput.verifier s).length) := by
  apply mono (fun s=>UniversalOutput.cost s)
  repeat' first | exact width_polynomial | exact identity | apply const | apply add | apply mul

theorem source_gates_polynomial : Bounded (fun s=>(universalSource s).gates) := by
  apply mono (fun s=>TruthToNand.circuit_cost (UniversalGenerator.generated s).1)
  have h:Bounded (fun s=>(UniversalGenerator.generated s).1.length):=by
    simpa only [UniversalGenerator.generated_value] using verifier_polynomial
  exact mul (const 49) h

theorem source_file_polynomial : Bounded (fun s=>sourceLength (universalSource s)) := by
  apply mono (fun s=>source_file_bound (universalSource s))
  have hi:=input_polynomial
  have hg:=source_gates_polynomial
  exact add (add (add (add (add hi (const 1)) (mul (const 2) (add hg (const 1)))) (const 1))
    (mul hg (add (add (const 2) hi) (mul (const 2) hg)))) hg

theorem generation_polynomial : Bounded (fun s=>(generateSource s).2) := by
  have width:=width_polynomial
  have ve:Bounded (fun s=>(UniversalGenerator.generated s).1.length):=by
    simpa only [UniversalGenerator.generated_value] using verifier_polynomial
  have opts:Bounded (fun s=>(UniversalGenerator.generated s).2.1):=by
    apply mono (fun s=>(UniversalGenerator.generated_work s).1)
    unfold UniversalGenerator.candidates
    repeat' first | exact identity | apply const | apply add | apply mul
  have digits:Bounded (fun s=>(UniversalGenerator.generated s).2.2.1):=by
    apply mono (fun s=>le_of_eq (UniversalGenerator.generated_work s).2.1)
    exact mul opts width
  have steps:Bounded (fun s=>(UniversalGenerator.generated s).2.2.2):=by
    apply mono (fun s=>(UniversalGenerator.generated_work s).2.2)
    unfold UniversalGenerator.limit UniversalGenerator.rowLimit UniversalGenerator.finalLimit
    repeat' first | exact width | exact identity | apply const | apply add | apply mul
  have cols:Bounded UniversalGenerator.allOpcodeColumns:=by
    apply mono UniversalGenerator.columns_bound
    unfold UniversalGenerator.candidates
    repeat' first | exact width | exact identity | apply const | apply add | apply mul
  have visits:Bounded (fun s=>(TruthPhysical.build (UniversalGenerator.generated s).1.body).visits):=
    mono (fun s=>(TruthPhysical.build_work _).1) (mul (const 100) ve)
  have access:Bounded (fun s=>(TruthPhysical.build (UniversalGenerator.generated s).1.body).accesses):=
    mono (fun s=>(TruthPhysical.build_work _).2) (mul (const 5000) (power (add ve (const 1)) 3))
  have eq:(fun s=>(generateSource s).2)=(fun s=>(UniversalGenerator.generated s).2.2.2+
      (UniversalGenerator.generated s).2.1+(UniversalGenerator.generated s).2.2.1+20*UniversalGenerator.allOpcodeColumns s+
      (TruthPhysical.build (UniversalGenerator.generated s).1.body).visits+
      (TruthPhysical.build (UniversalGenerator.generated s).1.body).accesses+
      (universalSource s).gates+(universalSource s).inputs+sourceLength (universalSource s)+1):=by
    funext s
    change (UniversalGenerator.generated s).2.2.2+(UniversalGenerator.generated s).2.1+
      (UniversalGenerator.generated s).2.2.1+20*UniversalGenerator.allOpcodeColumns s+
      (TruthPhysical.build (UniversalGenerator.generated s).1.body).visits+
      (TruthPhysical.build (UniversalGenerator.generated s).1.body).accesses+
      (generateSource s).1.gates+(generateSource s).1.inputs+sourceLength (generateSource s).1+1=_
    rw [generate_source]
  rw [eq]
  exact add (add (add (add (add (add (add (add (add steps opts) digits) (mul (const 20) cols))
    visits) access) source_gates_polynomial) input_polynomial) source_file_polynomial) (const 1)
end Paper7.UniversalPhysical
#print axioms Paper7.UniversalPhysical.generation_polynomial
