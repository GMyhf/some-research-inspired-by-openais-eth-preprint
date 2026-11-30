import Paper7.PermissionFixedProgramMachine
import Paper7.NativeFamilyClosedPrinter
import Paper7.CircuitLanguageExactWidthNamedPrinter
import Paper7.CircuitLanguageCountBooleanDAG

/-! The literalized ordinary tableau and its named circuit depend only
on the public sizes. The compact program and data occupy real input pins. -/
namespace Paper7.PermissionFixedShapeCircuit
open SharedCircuit UniversalCodec PermissionFixedOpcodeTable PermissionFixedGateStep PermissionFixedProgramBytes PermissionFixedProgramMachine
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter NativeBinary NativeBoolean
open CircuitLanguages CircuitLanguages.Preparation CountCompiler ReductionLanguages
def S:Term 2:=.var 0
def B:Term 2:=.var 1
def v (s:ℕ):Fin 2→ℕ:=![s,width s]
def F:Family 2:=kernel S B
def inputs_:Term 2:=after S B
def result_:Term 2:=dest S B S
def size_ (s:ℕ):=(s+1)*width s+s
theorem input_size (s:ℕ):inputs_.eval (v s)=size_ s:=by
  simp only [inputs_,after,Term.plus,Term.eval,Bin.eval,Term.times_value];rfl
def query (C e s:ℕ):=NativeFamilyClosedQuery.closed F inputs_ result_ C e (v s) []
def named (C e s:ℕ):=ExactWidth.Named.expanded (query C e s)
def bits {s:ℕ} (p:Program (BoolGate (Fin s)) s) (o:Fin s) (x:Fin s→Bool):Fin (size_ s)→Bool:=
  Fin.append (fun j:Fin ((s+1)*width s)=>let z:=finProdFinEquiv.symm j;UniversalOutput.description p o z.1.val z.2) x
theorem spelling {s:ℕ} (p:Program (BoolGate (Fin s)) s) (o:Fin s) (x:Fin s→Bool):
    List.ofFn (bits p o x)=actual p o x:=by rw [bits,List.ofFn_fin_append];rfl

def ports {s:ℕ} (p:Program (BoolGate (Fin s)) s) (o:Fin s) (x:Fin s→Bool):Fin (inputs_.eval (v s))→Bool:=
  (bits p o x)∘finCongr (input_size s)
theorem real_ports {s:ℕ} (p:Program (BoolGate (Fin s)) s) (o:Fin s) (x:Fin s→Bool):
    List.ofFn (ports p o x)=actual p o x:=
  (List.ofFn_congr (input_size s).symm (bits p o x)).symm.trans (spelling p o x)

theorem original:∃C e:ℕ,∀(s:ℕ) (p:Program (BoolGate (Fin s)) s) (o:Fin s) (x:Fin s→Bool),
    (named C e s).eval (ports p o x)=p.run (BoolGate.interpret x) o:=by
  obtain ⟨C,e,clock⟩:=NativeFamilyClosedQuery.clocked F
  refine ⟨C,e,?_⟩;intro s p o x
  have phys:=clock inputs_ result_ (v s) [] (ports p o x)
  rw [List.nil_append,real_ports] at phys
  have dst:result_.eval (v s)=R s (width s)+s:=(terms S B S (v s)).2.2.2
  rw [dst] at phys
  have val_:rows 0 (memory (actual p o x)) (F.rows (v s)) (R s (width s)+s:ℕ)=p.run (BoolGate.interpret x) o:=PermissionFixedProgramMachine.executed S B (v s) s rfl rfl p o x
  rw [val_] at phys
  have legal:=NativeFamilyClosedQuery.valid F inputs_ result_ C e (v s) []
  have sem:=BooleanDAG.semantic (query C e s).inputs (query C e s).body (ports p o x)
  rw [Evaluation.valueOne] at sem
  change NativeBoolean.run (query C e s).body (NativeBoolean.initial (R:=FinitePrecision.Word 1) (inputPorts (query C e s).inputs) (ports p o x)) 0=_ at phys
  rw [phys] at sem
  apply (ExactWidth.Named.expanded_value (query C e s) (ports p o x) legal).trans
  exact Bool.eq_iff_iff.mpr (sem.symm.trans (NativeArithmeticFile.Threshold.Query.bit_one _))

#print axioms original
end Paper7.PermissionFixedShapeCircuit
