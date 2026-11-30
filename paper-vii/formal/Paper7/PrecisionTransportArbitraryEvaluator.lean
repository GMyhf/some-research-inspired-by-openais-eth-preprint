import Paper7.PrecisionTransportCircuitMedia
import Paper7.AlgebraPermissionExposedSliceFile
import Paper7.NativeBooleanBinaryCandidate

/-! Execute any valid public integer circuit on its original literals.
Its (possibly huge) integer intermediates are needed only through their
residues when an ordinary machine reads the declared output width. -/
noncomputable section
namespace Paper7.NativeValueOracle.CircuitMedia
open NativeBoolean NativeBoolean.Evaluation NativeBoolean.BinaryCode NativeBoolean.BinaryQuery NativeArithmeticFile NativeBinary
open WordSimulation WordSimulation.MultiTape CounterCode.Stmt.Emitter ScatteredInput
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages FinitePrecision
open scoped Classical
abbrev len:Term 3:=.var 0
abbrev n_:Term 3:=.var 1
abbrev width:Term 3:=.var 2
abbrev arguments (D:Description):Fin 3→ℕ:=![D.write.length,D.inputs,D.precision]
abbrev input_ (D:Description) (x:Fin D.inputs→Bool):=RawFamily.binarySource (by decide:3≤252) (arguments D) (Fields.bits (pair (query D) x))
def stop (C e:ℕ):Term 3:=(BinaryVerifier.clock C e len).plus width
abbrev inputSize:=size len n_
def circuitRows (C e:ℕ):Family 3:=ScatteredInput.program rawEvaluator (control exporter) (lanes exporter len n_) inputSize (stop C e)
def addressFor {q k B:ℕ} (_machine:Machine q k B) (n T:Term 3) (i:Fin k) (track:Fin B):Term 3:=ScatteredInput.resultCell q n T i track
def answerAt (C e:ℕ):Term 3:=addressFor rawEvaluator inputSize (stop C e) (Handoff.dataLane exporter) 0
theorem word_output (D:Description) (x:Fin D.inputs→Bool) (C e t:ℕ)
    (ht:t≤C*(D.write.length+1)^e)
    (read_:view (fun z=>(MultiTape.run rawEvaluator (rawInput D x) t).tape (Handoff.dataLane exporter) z 0) 0 D.precision=NativeBinary.encode D.precision (NativeBoolean.run D.body (NativeBoolean.initial (R:=FinitePrecision.Word D.precision) (inputPorts D.inputs) x) 0))
    (halt:rawEvaluator.table.get (MultiTape.code (MultiTape.read (MultiTape.run rawEvaluator (rawInput D x) t)))=none):
    let v:=arguments D;let raw:=rawPair (query D) x;let out:=Interpreter.rows 0 raw ((circuitRows C e).rows v)
    view out ((answerAt C e).eval v) D.precision=NativeBinary.encode D.precision (NativeBoolean.run D.body (NativeBoolean.initial (R:=FinitePrecision.Word D.precision) (inputPorts D.inputs) x) 0):=by
  let v:=arguments D;let raw:=rawPair (query D) x;let T:=stop C e;let d:=Handoff.dataLane exporter
  have time:T.eval v=C*(D.write.length+1)^e+D.precision:=by change (BinaryVerifier.clock C e len).eval v+_=_;rw [BinaryVerifier.clock_value];rfl
  have cells:=(frame rawEvaluator (control exporter) (lanes exporter len n_) inputSize T v (valid exporter len n_ v) raw raw (fun _ _=>rfl)).2
  have same:=inputs exporter D x len n_ v rfl rfl
  have held_:MultiTape.run rawEvaluator (rawInput D x) (T.eval v)=MultiTape.run rawEvaluator (rawInput D x) t:=ScatteredInput.held _ _ t _ (ht.trans (time ▸ Nat.le_add_right ..)) halt
  apply (NativeBinary.word_at ..).mpr;intro j
  have read_':=(word_at ..).mp read_ j
  have touch:=cells d 0 j.val (time ▸ j.isLt.le.trans (Nat.le_add_left ..))
  rw [same] at touch
  exact touch.trans ((congrArg (fun X=>X.tape d (j.val:ℤ) 0) held_).trans (by simpa only [Nat.zero_add] using read_'))
theorem arbitrary:∃D:Decider,∃o:Fin D.k,∃f:Input→Input,∃A e:ℕ,PrintsWithin D o f (fun n=>A*(n+1)^e) ∧
    ∀(C:Description) (x:Fin C.inputs→Bool),NativeBoolean.Valid (base C.inputs) C.body→
      Fields.bits (f (input_ C x))=NativeBinary.encode C.precision (NativeBoolean.run C.body (NativeBoolean.initial (R:=FinitePrecision.Word C.precision) (inputPorts C.inputs) x) 0):=by
  obtain ⟨C,e,works⟩:=original_uniform
  obtain ⟨D,o,f,A,d,time,emit⟩:=PermissionExposedSliceFile.ordinary (circuitRows C e) (by decide:3≤252) (answerAt C e) width
  refine ⟨D,o,f,A,d,time,?_⟩;intro Z x valid
  obtain ⟨t,ht,word,stop_⟩:=works Z x valid
  exact (emit (arguments Z) (Fields.bits (pair (query Z) x))).trans (word_output Z x C e t ht word stop_)
end Paper7.NativeValueOracle.CircuitMedia
#print axioms Paper7.NativeValueOracle.CircuitMedia.arbitrary
