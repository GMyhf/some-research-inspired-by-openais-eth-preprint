import Paper7.GlobalParityNamedRequest
import Paper7.NativeFamilyClosedPrinter

/-! Compile an ordinary Boolean row computation and its literalized
public bytes all the way to one original positive-rule lowest-bit
request. The private word is quantified uniformly over the same clock. -/
noncomputable section
namespace Paper7.GlobalParityFamilyRequest
open GlobalParityNamedRequest PermissionFixedPhysicalMap
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter NativeBinary NativeBoolean
open CircuitLanguages CircuitLanguages.Preparation CountCompiler ReductionLanguages
structure Public (N:Term k) where
  v:Fin k→ℕ
  pre:List Bool
  positive:0<N.eval v
def sourceFile {N:Term k} (hk:k≤123) (I:Public N):=ParameterStream.binarySource hk I.v I.pre
def query (F:Family k) (N y:Term k) (C e:ℕ) (I:Public N):=NativeFamilyClosedQuery.closed F N y C e I.v I.pre
def namedSource (F:Family k) (N y:Term k) (C e:ℕ) (I:Public N):Source:=
  let D:=query F N y C e I;let c:=ExactWidth.Named.expanded D
  ⟨_,c,I.positive,by
    have fit:D.inputs≤c.gates:=by rw [show c.gates=ExactWidth.Named.fileLength D+NativeBoolean.Evaluation.base D.inputs from ExactWidth.Named.expanded_gates D];change D.inputs≤_+18*(D.inputs+1);omega
    simpa only [PermissionFixedRecordBytes.input,List.append_nil] using fit.trans (PermissionFixedHeaderReader.parsed c []).2.2.1⟩
theorem named (F:Family k) (hk:k≤123) (N y:Term k) (C e:ℕ):Computed (sourceFile (N:=N) hk) (fun I=>GlobalParityNamedRequest.src (namedSource F N y C e I)):=by
  obtain ⟨M,o,f,A,d,run_,yes⟩:=NativeFamilyClosedQuery.binary_printed F hk N y C e
  have one:Computed (sourceFile (N:=N) hk) (fun I=>BinaryCode.query (query F N y C e I)):=
    from_total _ _ M o f A d run_ (fun _=>yes ..)
  obtain ⟨D,p,H,b,out⟩:=ExactWidth.Named.translator
  apply compose one;refine ⟨D,p,H,b,?_⟩;intro I
  exact out _ (NativeFamilyClosedQuery.valid F N y C e I.v I.pre)
def count (F:Family k) (N y:Term k) (I:Public N):=Nat.card {x:Fin (N.eval I.v)→Bool//
  rows 0 (memory (I.pre++List.ofFn x)) (F.rows I.v) (y.eval I.v)=true}
theorem requested (F:Family k) (hk:k≤123) (N y:Term k):∃result:Public N→Input,Computed (sourceFile hk) result ∧
    ∀I,GlobalParityWholeRequest.Answers (result I) (count F N y I):=by
  obtain ⟨C,e,clock⟩:=NativeFamilyClosedQuery.clocked F
  let I':=namedSource F N y C e
  obtain ⟨q,⟨D,p,A,d,m⟩,yes⟩:=GlobalParityNamedRequest.requested
  refine ⟨q∘I',compose (named F hk N y C e) ⟨D,p,A,d,fun I=>m (I' I)⟩,?_⟩;intro I
  have accepts (x:Fin (N.eval I.v)→Bool):(I' I).circ.eval x=rows 0 (memory (I.pre++List.ofFn x)) (F.rows I.v) (y.eval I.v):=by
    let desc:=query F N y C e I
    have run_:=clock N y I.v I.pre x
    have sem:=BooleanDAG.semantic desc.inputs desc.body x
    rw [Evaluation.valueOne] at sem
    change NativeBoolean.run desc.body (NativeBoolean.initial (R:=FinitePrecision.Word 1) (inputPorts desc.inputs) x) 0=_ at run_
    rw [run_] at sem
    apply (ExactWidth.Named.expanded_value desc x (NativeFamilyClosedQuery.valid F N y C e I.v I.pre)).trans
    exact Bool.eq_iff_iff.mpr (sem.symm.trans (NativeArithmeticFile.Threshold.Query.bit_one _))
  have size_:Nat.card {x:Fin (I' I).n→Bool//(I' I).circ.eval x=true}=count F N y I:=by
    apply Nat.card_congr;apply Equiv.subtypeEquivRight;intro x;rw [accepts x]
  rw [←size_];exact yes _
#print axioms requested
end Paper7.GlobalParityFamilyRequest
end
