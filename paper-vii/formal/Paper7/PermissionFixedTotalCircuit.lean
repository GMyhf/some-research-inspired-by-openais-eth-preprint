import Paper7.PermissionFixedTotalMachine
import Paper7.PermissionFixedShapeCircuit
import Paper7.NativeFamilyClosedPrinter
import Paper7.CircuitLanguageExactWidthNamedPrinter
import Paper7.CircuitLanguageCountBooleanDAG

/-! The literalized ordinary tableau and its named circuit depend only
on the public sizes. The compact program and data occupy real input pins. -/
namespace Paper7.PermissionFixedTotalCircuit
open SharedCircuit UniversalCodec PermissionFixedOpcodeTable PermissionFixedGateStep PermissionFixedProgramBytes PermissionFixedProgramMachine
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter NativeBinary NativeBoolean
open CircuitLanguages CircuitLanguages.Preparation CountCompiler ReductionLanguages
open PermissionFixedSyntax PermissionFixedTotalMachine
open PermissionFixedShapeCircuit (S B v inputs_ result_ size_ input_size)
open scoped Classical
def F:Family 2:=PermissionFixedTotalMachine.program S B
def query (C e s:ℕ):=NativeFamilyClosedQuery.closed F inputs_ result_ C e (v s) []
def named (C e s:ℕ):=ExactWidth.Named.expanded (query C e s)
def bits {s:ℕ} (d:Desc s) (x:Fin s→Bool):Fin (size_ s)→Bool:=
  Fin.append (fun j:Fin ((s+1)*width s)=>let z:=finProdFinEquiv.symm j;d z.1 z.2) x
theorem spelling {s:ℕ} (d:Desc s) (x:Fin s→Bool):
    List.ofFn (bits d x)=file s (width s) d x:=by rw [bits,List.ofFn_fin_append];rfl

def ports {s:ℕ} (d:Desc s) (x:Fin s→Bool):Fin (inputs_.eval (v s))→Bool:=
  (bits d x)∘finCongr (input_size s)
theorem real_ports {s:ℕ} (d:Desc s) (x:Fin s→Bool):
    List.ofFn (ports d x)=file s (width s) d x:=
  (List.ofFn_congr (input_size s).symm (bits d x)).symm.trans (spelling d x)

theorem original:∃C e:ℕ,∀(s:ℕ) (d:Desc s) (x:Fin s→Bool),
    (named C e s).eval (ports d x)=decide (witness d x):=by
  obtain ⟨C,e,clock⟩:=NativeFamilyClosedQuery.clocked F
  refine ⟨C,e,?_⟩;intro s d x
  have phys:=clock inputs_ result_ (v s) [] (ports d x)
  rw [List.nil_append,real_ports] at phys
  have dst:result_.eval (v s)=R s (width s)+s:=(terms S B S (v s)).2.2.2
  rw [dst] at phys
  have val_:rows 0 (memory (file s (width s) d x)) (F.rows (v s)) (R s (width s)+s:ℕ)=decide (witness d x):=by
    rw [←dst];exact PermissionFixedTotalMachine.evaluated S B (v s) d x rfl
  rw [val_] at phys
  have legal:=NativeFamilyClosedQuery.valid F inputs_ result_ C e (v s) []
  have sem:=BooleanDAG.semantic (query C e s).inputs (query C e s).body (ports d x)
  rw [Evaluation.valueOne] at sem
  change NativeBoolean.run (query C e s).body (NativeBoolean.initial (R:=FinitePrecision.Word 1) (inputPorts (query C e s).inputs) (ports d x)) 0=_ at phys
  rw [phys] at sem
  apply (ExactWidth.Named.expanded_value (query C e s) (ports d x) legal).trans
  exact Bool.eq_iff_iff.mpr (sem.symm.trans (NativeArithmeticFile.Threshold.Query.bit_one _))

#print axioms original
end Paper7.PermissionFixedTotalCircuit
