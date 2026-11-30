import Paper7.QuantumPrimePostDimensions
import Paper7.QuantumSamplerActualInitial

/-! Consume the actual D2 signed-MSB integer reply. Its own complete CRT
width is preserved as the input field for radix unpacking and monic
Horner. Both the numerator width and the H/CH exponent are emitted. -/
noncomputable section
namespace Paper7.QuantumPrimeRoot
open NativeBinary NativeDfsControl.Files NativeMonicHorner QuantumKernelRequest QuantumKernelRadix QuantumLocalArchive
open WordSimulation.MultiTape CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
def reply (s:Bool) (i:Source):=pair i.source (NativeCRTIntegerFile.file (B s i) (answer s i))
def answerFile (s:Bool) (i:Source):=pair (tally (wordWidth s i)) (pair (tally (QuantumCircuit.denom i.gs)) (coefficients (wordWidth s i) 3 (result s i)))
theorem monic (s:Bool):Prints QuantumMeasuredParameters.Input.source (fun i=>coefficients (wordWidth s i) 3 QuantumPolynomial.monic):=by
  let src:=QuantumMeasuredParameters.Input.source;let w:=wordWidth s;let width:=(dims_ s).1
  let one_:=QuantumMassStage.pow_word src (fun _=>0) w (constant src []) width
  let z:=QuantumMassStage.zero_word src w width
  apply (one_.append (z.append (z.append z))).congr
  intro i;rw [QuantumMassStage.four];simp [w,QuantumPolynomial.monic]
theorem normalized (s:Bool):Prints (reply s) (fun i=>coefficients (wordWidth s i) 3 (result s i)):=by
  let src:=copy (reply s);let o:=src.first
  let v:=fun i:Source=>NativePolynomialPost.params (radix s i) (wordWidth s i) (length_ s i) 3 (NativeIntegerCRT.width (B s i))
  have p (j:Fin 5):Prints (reply s) (fun i=>tally (v i j)):=by
    fin_cases j
    · exact o.then_ (oldFiles s).1
    · exact o.then_ (dims_ s).1
    · exact o.then_ (oldFiles s).2
    · exact constant _ (tally 3)
    · exact o.then_ (dims_ s).2.2
  have raw:Prints (reply s) (fun i=>NativePolynomialPost.rawFile (wordWidth s i) 3 (NativeIntegerCRT.width (B s i)) QuantumPolynomial.monic (answer s i)):=
    (o.then_ (monic s)).append src.second
  have declared:=frame (reply s) (by decide:5≤252) v _ p raw
  obtain ⟨D,o,f,A,e,clock,r⟩:=NativePolynomialPost.ordinary
  apply declared.raw clock;intro i
  let h:=(small s i).trans_le (Nat.pow_le_pow_right (by decide) (crt_room (B s i)))
  have cor:=r (radix s i) (wordWidth s i) (length_ s i) 3 (NativeIntegerCRT.width (B s i)) QuantumPolynomial.monic (QuantumKernelRadix.poly s i).coeff
    (fun j _=>digits_ s i j) (by rw [every_digit];exact h)
  rw [every_digit] at cor;exact cor.trans (reduced s i)
theorem output (s:Bool):Prints (reply s) (answerFile s):=by
  let orig:=(copy (reply s)).first
  have den:=(orig.second.then_ QuantumGateInventory.occurrences.2)
  exact (orig.then_ (dims_ s).1).both (den.both (normalized s))
theorem space (s:Bool):Computes (reply s) (answerFile s):=(output s).computes
#print axioms output
end Paper7.QuantumPrimeRoot
end
