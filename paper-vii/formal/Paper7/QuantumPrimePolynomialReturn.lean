import Paper7.QuantumPrimeDimensions
import Paper7.QuantumKernelRadixSum
import Paper7.NativeCRTIntegerFile

/-! Use the exact original monic postprocessor even when its returned
integer has the full CRT magnitude width. The integer bounds, degree
and coefficient digits refer to the unreduced contraction. -/
noncomputable section
namespace Paper7.QuantumPrimeRoot
open QuantumKernelRequest QuantumKernelRadix NativeIntegerPolynomial NativeMonicHorner
open NativeComplexity.IntegerWeightCode Polynomial QuantumCircuit
open scoped Classical Polynomial BigOperators
def nodes (s:Bool) (i:Source):=if s then QuantumDoubledPolynomial.nodeCount i.gs i.x i.z i.J else QuantumPolynomial.vertices i.gs i.x i.z
def length_ (s:Bool) (i:Source):=nodes s i*3+1
def wordWidth (s:Bool) (i:Source):=precision (radix s i) 0 (length_ s i)
def B (s:Bool) (i:Source):=length_ s i*(radix s i+1)
def answer (s:Bool) (i:Source):=(QuantumKernelRadix.poly s i).eval ((2:ℤ)^(radix s i+1))
def result (s:Bool) (i:Source):Fin 4→ℤ:=if s then
  let p:=QuantumMarginal.two i.gs i.x i.z i.J;![p.a,p.b,0,-p.b]
  else QuantumPolynomial.coords (QuantumMarginal.numerator i.gs i.x i.z)
theorem digits_ (s:Bool) (i:Source) (j:ℕ):((QuantumKernelRadix.poly s i).coeff j).natAbs<2^(radix s i):=by
  cases s with
  | false=>exact balanced (QuantumPolynomial.entries i.gs i.x i.z) _ (QuantumPolynomial.locals i.gs i.x i.z) j
  | true=>exact balanced (QuantumDoubledPolynomial.entries i.gs i.x i.z i.J) _ (QuantumDoubledPolynomial.entries_small i.gs i.x i.z i.J) j
theorem degree_ (s:Bool) (i:Source):(QuantumKernelRadix.poly s i).natDegree<length_ s i:=by
  cases s with
  | false=>exact Nat.lt_succ_of_le (degree_bound (QuantumPolynomial.entries i.gs i.x i.z))
  | true=>exact Nat.lt_succ_of_le (degree_bound (QuantumDoubledPolynomial.entries i.gs i.x i.z i.J))
theorem every_digit (s:Bool) (i:Source):evalDigits ((2^(radix s i+1):ℕ):ℤ) ((List.range (length_ s i)).map (QuantumKernelRadix.poly s i).coeff)=answer s i:=by
  have d:=NativeSignedRadix.polynomial_digits _ _ (degree_ s i) ((2^(radix s i+1):ℕ):ℤ)
  simpa only [Nat.cast_pow,Nat.cast_ofNat,answer] using d
theorem small (s:Bool) (i:Source):(answer s i).natAbs<2^(B s i):=by
  let r:=radix s i;let L:=length_ s i;let c:=(QuantumKernelRadix.poly s i).coeff
  have bounds (z:ℤ) (hz:z∈(List.range L).map c):2*z.natAbs<2^(r+1):=by
    obtain ⟨j,_,rfl⟩:=List.mem_map.mp hz;have bound:(c j).natAbs<2^r:=digits_ s i j;rw [pow_succ];omega
  have result:=NativeSignedRadix.encoded_bound (2^(r+1)) _ bounds
  rw [every_digit,List.length_map,List.length_range,←pow_mul,Nat.mul_comm (r+1)] at result
  exact (Nat.le_mul_of_pos_left _ (by decide:0<2)).trans_lt result
theorem crt_room (b:ℕ):b≤NativeIntegerCRT.width b:=by
  unfold NativeIntegerCRT.width NormalBarrier.Isolation.cap
  have lo:(b+2)≤(b+2)^2:=by rw [pow_two];exact Nat.le_mul_of_pos_left _ (by omega)
  let z:=16*(b+2)^2+1
  have hi:z≤z^2:=by rw [pow_two];exact Nat.le_mul_of_pos_left _ (by unfold z;omega)
  have before:b≤z:=by unfold z;omega
  exact before.trans (hi.trans (Nat.le_succ _))
theorem reduced (s:Bool) (i:Source):NativeMonicHorner.resultFile (wordWidth s i) 3 (length_ s i) QuantumPolynomial.monic (QuantumKernelRadix.poly s i).coeff=
    coefficients (wordWidth s i) 3 (result s i):=by
  unfold NativeMonicHorner.resultFile;apply congrArg (coefficients _ 3)
  cases s with
  | false=>exact QuantumPolynomial.recovered i.gs i.x i.z _ (degree_ false i)
  | true=>
    have reduct:=QuantumDoubledPolynomial.coordinates i.gs i.x i.z i.J _ (degree_ true i)
    obtain ⟨ec,ed,_⟩:=QuantumMarginal.original i.gs i.x i.z i.J
    apply reduct.trans;funext j;fin_cases j <;>first | rfl | exact ec | exact ed
#print axioms reduced
end Paper7.QuantumPrimeRoot
end
