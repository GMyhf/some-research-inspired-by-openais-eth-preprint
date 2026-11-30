import Paper7.QuantumKernelRadixValue
import Paper7.QuantumDoubledPostFile

/-! The signed local radix values returned by the two ordinary machines
contract to the integer used by the original monic D6a postprocessor. -/
noncomputable section
namespace Paper7.QuantumKernelRadix
open QuantumKernelRequest QuantumKernelNative NativeMonicHorner NativeComplexity.IntegerWeightCode
open Polynomial
theorem four_eval (c:Fin 4→ℤ) (b:ℕ):evalDigits ((2^b:ℕ):ℤ) ((List.range 4).map (extension c))=
    (NativeIntegerPolynomial.entry c).eval ((2:ℤ)^b):=by
  simp [NativeIntegerPolynomial.entry,Fin.sum_univ_four,show List.range 4=[0,1,2,3] from rfl,
    evalDigits,extension];ring
def table (s:Bool) (i:Source) (j:Fin (lefts s i+rights s i)) (σ:Fin (edges s i)→Bool):Fin 4→ℤ:=coordinate s ⟨i,j,σ⟩
def weight (s:Bool) (i:Source) (b:ℕ) (j:Fin (lefts s i+rights s i)) (σ:Fin (edges s i)→Bool):ℤ:=scalar (s:=s) ⟨⟨i,j,σ⟩,b⟩
def poly (s:Bool) (i:Source):ℤ[X]:=if s then QuantumDoubledPolynomial.poly i.gs i.x i.z i.J else QuantumPolynomial.poly i.gs i.x i.z
theorem identical (s:Bool) (i:Source):NativeIntegerPolynomial.contraction (table s i)=poly s i:=by
  cases s with
  | false=>exact QuantumLocalEntries.amplitude i.gs i.x i.z
  | true=>exact QuantumDoubledOrdered.unchanged i.gs i.x i.z i.J
theorem total (s:Bool) (i:Source) (b:ℕ):NativeIntegerMonomial.contraction (weight s i b)=(poly s i).eval ((2:ℤ)^b):=by
  rw [←identical,NativeIntegerPolynomial.eval_contraction]
  apply congrArg NativeIntegerMonomial.contraction
  funext j σ;exact four_eval (table s i j σ) b
#print axioms total
end Paper7.QuantumKernelRadix
end
