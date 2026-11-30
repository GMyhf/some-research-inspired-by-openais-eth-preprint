import Paper7.QuantumSamplerMassUpdate
import Paper7.QuantumSamplingPrefixFile
import Paper7.NativeRadixEvaluate
import Paper7.QuantumGateInventoryFile

/-! Initialize the live sampler mass from the true number of H and CH
records and the original number of wires. No amplitude or oracle
reply is supplied before the first measured-prefix query. -/
noncomputable section
namespace Paper7.QuantumMassStage
open NativeBinary QuantumGates QuantumFrontier QuantumCircuit QuantumKernelRequest
open NativeDfsControl.Files WordSimulation.MultiTape CounterCode.Stmt.Emitter
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
theorem public_:Prints QuantumLocalArchive.raw (fun i=>tally (QuantumTrialSource.budget i.gs)) ∧
    Prints QuantumLocalArchive.raw (fun i=>tally (denom i.gs)):=by
  let src:=QuantumLocalArchive.raw
  have given:=(copy src).congr (fun i=>QuantumSamplingPrefix.format i.gs i.x i.z)
  have n:Prints src (fun i=>tally i.n):=given.first.length_.congr (fun i=>congrArg tally (List.length_ofFn (f:=i.x)))
  exact ⟨n.tallyAdd (QuantumGateInventory.occurrences.1.tallyTimes 6),QuantumGateInventory.occurrences.2⟩
theorem pow_word {α:Type u} (src:α→List Bool) (k w:α→ℕ) (pk:Prints src (fun i=>tally (k i))) (pw:Prints src (fun i=>tally (w i))):
    Prints src (fun i=>encode (w i) ((2^(k i):ℕ):FinitePrecision.Word (w i))):=by
  let v:=fun i=>![k i,w i];let P:=NativeRadixEvaluate.powerWord (.var 0:Term 2) (.var 1) (.constant 0)
  have par (j:Fin 2):Prints src (fun i=>tally (v i j)):=by fin_cases j;exact pk;exact pw
  have framed:=frame src (by decide:2≤252) v (fun _=>[]) par (constant src [])
  obtain ⟨D,o,f,A,e,clock,r⟩:=PermissionExposedSliceFile.ordinary P (by decide) (.constant 0) (.var 1)
  apply framed.raw clock;intro i
  exact (r (v i) []).trans ((NativeRadixEvaluate.power_written (.var 0:Term 2) (.var 1) (.constant 0) (v i) (memory [])).1.trans (encode_cast _ _).symm)
theorem zero_word {α:Type u} (src:α→List Bool) (w:α→ℕ) (pw:Prints src (fun i=>tally (w i))):
    Prints src (fun i=>encode (w i) (0:FinitePrecision.Word (w i))):=by
  let v:=fun i (_:Fin 1)=>w i
  have framed:=frame src (by decide:1≤252) v (fun _=>[]) (fun _=>pw) (constant src [])
  obtain ⟨D,o,f,A,e,clock,r⟩:=PermissionExposedSliceFile.ordinary (zeroTemplate (.var 0) (.constant 0):Family 1) (by decide) (.constant 0) (.var 0)
  apply framed.raw clock;intro i;have out:=r (v i) [];rw [zero_template] at out;exact out.trans (NativeBinary.zero_word (w i) 0 (memory []))
theorem initial:Prints QuantumLocalArchive.raw (fun i=>nums (QuantumTrialSource.budget i.gs+1) (QuantumOutputs.initial i.gs)):=by
  let src:=QuantumLocalArchive.raw;let cap:=public_.1.tallyAdd (constant src (tally 1));let w:=fun i:Source=>QuantumTrialSource.budget i.gs+1+1
  let width:=cap.tallyAdd (constant src (tally 1))
  have a:=pow_word src (fun i=>denom i.gs) w public_.2 width;have z:=zero_word src w width
  apply cap.both
  apply (a.append (z.append (z.append z))).congr
  intro i;rw [four];simp [w,coords,QuantumOutputs.initial,Int.cast_pow]
#print axioms initial
end Paper7.QuantumMassStage
end
