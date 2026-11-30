import Paper7.GlobalParityBinaryQuadratic

/-! In the basis (1, ξ) the trace of u+vξ is exactly v. This also
identifies the recursively calculated bit with the usual absolute trace. -/
noncomputable section
namespace Paper7.GlobalParityQuadraticTrace
open GlobalParityBinaryQuadratic
variable {K:Type} [Field K]
theorem basis0 (a:K):QuadraticAlgebra.basis a 1 (0:Fin 2)=(1:Q a):=by
  apply (QuadraticAlgebra.basis a (1:K)).repr.injective
  rw [Module.Basis.repr_self]
  ext j;fin_cases j <;> simp [QuadraticAlgebra.basis_repr_apply] <;> rfl
theorem basis1 (a:K):QuadraticAlgebra.basis a 1 (1:Fin 2)=(⟨0,1⟩:Q a):=by
  apply (QuadraticAlgebra.basis a (1:K)).repr.injective
  rw [Module.Basis.repr_self]
  ext j;fin_cases j <;> simp [QuadraticAlgebra.basis_repr_apply]
theorem relative (binary:∀x:K,x+x=0) {a:K} (z:Q a):Algebra.trace K (Q a) z=z.im:=by
  let b:=QuadraticAlgebra.basis a (1:K)
  rw [Algebra.trace_eq_matrix_trace b,Matrix.trace,Fin.sum_univ_two]
  simp only [Matrix.diag_apply,Algebra.leftMulMatrix_apply,LinearMap.toMatrix_apply,Algebra.coe_lmul_eq_mul]
  dsimp only [b]
  rw [basis0,basis1]
  change (z*1).re+(z*(⟨0,1⟩:Q a)).im=_
  rw [mul_one]
  change z.re+(z.re*1+z.im*0+1*z.im*1)=z.im
  rw [mul_one,mul_zero,add_zero,one_mul,mul_one,←add_assoc,binary,zero_add]
theorem absolute [Algebra F K] [FiniteDimensional F K] {a:K} (binary:∀x:K,x+x=0) (z:Q a):
    Algebra.trace F (Q a) z=Algebra.trace F K z.im:=by
  rw [←Algebra.trace_trace (R:=F) (S:=K) (T:=Q a) z,relative binary]
#print axioms relative
#print axioms absolute
end Paper7.GlobalParityQuadraticTrace
end
