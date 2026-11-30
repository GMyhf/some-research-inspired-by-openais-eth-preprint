import Paper7.QuantumNativeNetwork
import Paper7.QuantumMarginalFactors
import Paper7.NativePolynomialQuotient
import Paper7.NativeMonicHornerExact

/-! Apply the source integer-polynomial contraction to the actual
four-coordinate tensor entries. Only after that contraction reduce by
U^4+1. Its monic remainder is the original amplitude numerator. -/
noncomputable section
namespace Paper7.QuantumPolynomial
open Polynomial QuantumCyclotomic QuantumFrontier QuantumCircuit QuantumNetwork
open scoped Polynomial Classical BigOperators Matrix
def coords (z:Word):Fin 4→ℤ:=![z.a,z.b,z.c,z.d]
def unpack (v:Fin 4→ℤ):Word:=⟨v 0,v 1,v 2,v 3⟩
theorem unpacked (v:Fin 4→ℤ):coords (unpack v)=v:=by funext i;fin_cases i <;>rfl
def monic:Fin 4→ℤ:=![1,0,0,0]
theorem modulus:PermissionCompanion.modulus monic=X^4+1:=by simp [PermissionCompanion.modulus,PermissionCompanion.poly,monic,Fin.sum_univ_four]
theorem root:aeval (value omega) (PermissionCompanion.modulus monic)=0:=by rw [modulus,map_add,map_pow,aeval_X,map_one,omega_fourth,neg_add_cancel]
theorem as_value (z:Word):aeval (value omega) (NativeIntegerPolynomial.entry (coords z))=value z:=by
  rw [NativeIntegerPolynomial.entry,map_sum];simp only [map_mul,map_pow,aeval_X,aeval_C]
  have two:value omega^2=value (mul omega omega):=by rw [value_mul,pow_two]
  have three:value omega^3=value (mul (mul omega omega) omega):=by rw [value_mul,value_mul];ring
  rw [Fin.sum_univ_four]
  change (z.a:ℂ)*(value omega)^0+(z.b:ℂ)*(value omega)^1+(z.c:ℂ)*(value omega)^2+(z.d:ℂ)*(value omega)^3=value z
  rw [two,three,pow_zero,pow_one,mul_one]
  apply Complex.ext <;>simp [value,omega,mul] <;>ring
def entries (gs:List (Gate n)) (x y:Basis n) (i:Fin (list_ gs x y).length) (s:Internal gs):Fin 4→ℤ:=
  coords (tensor (list_ gs x y)[i.val] (extend s))
def poly (gs:List (Gate n)) (x y:Basis n):ℤ[X]:=NativeIntegerPolynomial.contraction (entries gs x y)
theorem from_source (gs:List (Gate n)) (x y:Basis n):aeval (value omega) (poly gs x y)=value (QuantumMarginal.numerator gs x y):=by
  rw [poly,NativeIntegerPolynomial.contraction,map_sum,←original_sum]
  apply Finset.sum_congr rfl;intro s _;rw [map_prod];simp only [entries,as_value]
  rw [←List.prod_ofFn,List.ofFn_getElem_eq_map (list_ gs x y) (fun u=>value (tensor u (extend s)))];rfl
theorem recovered (gs:List (Gate n)) (x y:Basis n) (N:ℕ) (high:(poly gs x y).natDegree<N):
    NativeMonicHorner.reduce monic ((List.range N).map (poly gs x y).coeff)=coords (QuantumMarginal.numerator gs x y):=by
  let v:=NativeMonicHorner.reduce monic ((List.range N).map (poly gs x y).coeff)
  have h:=NativeMonicHorner.reduced_value monic (value omega) root ((List.range N).map (poly gs x y).coeff)
  rw [NativeMonicHorner.formal_coefficients _ _ high,from_source] at h
  have eq:value (unpack v)=value (QuantumMarginal.numerator gs x y):=by
    rw [←as_value,unpacked];exact h
  exact (unpacked v).symm.trans (congrArg coords (value_injective eq))
#print axioms recovered
end Paper7.QuantumPolynomial
end
