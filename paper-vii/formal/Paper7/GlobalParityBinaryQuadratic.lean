import Paper7.GlobalParityCoordinates
import Mathlib.Algebra.QuadraticAlgebra
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Polynomial.SpecificDegree

/-! An explicit quadratic step in the deterministic binary field tower.
The public coefficients are a and one; a trace-one element rules out every
root. The inverse and its norm are expressed in the same two coordinates. -/
noncomputable section
namespace Paper7.GlobalParityBinaryQuadratic
open Polynomial
abbrev F:=ZMod 2
variable {K:Type} [Field K]
def modulus (a:K):K[X]:=X^2+X+C a
abbrev Q (a:K):=QuadraticAlgebra K a 1
def norm (a:K) (z:Q a):K:=z.re*z.re+z.re*z.im+a*z.im*z.im
def conjugate {a:K} (z:Q a):Q a:=⟨z.re+z.im,z.im⟩
def next {a:K} :Q a:=⟨0,a⟩
theorem neg_self (binary:∀x:K,x+x=0) (x:K):-x=x:=(neg_eq_iff_add_eq_zero).mpr (binary x)
theorem no_root (tr:K→F) (a:K) (one:tr a=1) (trace_:∀x,tr (x^2+x)=0) (x:K):x^2+x≠a:=by
  intro eq;have z:=trace_ x;rw [eq,one] at z;exact one_ne_zero z
theorem irreducible (binary:∀x:K,x+x=0) (tr:K→F) (a:K) (one:tr a=1) (trace_:∀x,tr (x^2+x)=0):
    Irreducible (modulus a):=by
  have deg:(modulus a).natDegree=2:=by dsimp only [modulus];compute_degree;exact one_ne_zero
  apply Polynomial.irreducible_of_degree_le_three_of_not_isRoot (by rw [deg];decide)
  intro x h;have z:=h;change eval x (X^2+X+C a)=0 at z
  simp only [eval_add,eval_pow,eval_X,eval_C] at z
  exact no_root tr a one trace_ x ((eq_neg_of_add_eq_zero_left z).trans (neg_self binary a))
theorem product (binary:∀x:K,x+x=0) (a:K) (z:Q a):z*conjugate z=QuadraticAlgebra.coe (norm a z):=by
  apply QuadraticAlgebra.ext
  · change z.re*(z.re+z.im)+a*z.im*z.im=norm a z;unfold norm;ring
  · change z.re*z.im+z.im*(z.re+z.im)+1*z.im*z.im=0
    calc _=(z.re*z.im+z.re*z.im)+(z.im*z.im+z.im*z.im):=by ring
         _=0:=by rw [binary,binary,add_zero]
theorem norm_ne (binary:∀x:K,x+x=0) (a:K) (free:∀x:K,x^2+x≠a) (z:Q a) (nz:z≠0):norm a z≠0:=by
  intro fail
  by_cases imag:z.im=0
  · have re:z.re*z.re=0:=by simpa [norm,imag] using fail
    apply nz;apply QuadraticAlgebra.ext (mul_self_eq_zero.mp re) imag
  · apply free (z.re/z.im)
    have eq:z.re*z.re+z.re*z.im=-(a*z.im*z.im):=eq_neg_of_add_eq_zero_left fail
    rw [neg_self binary] at eq
    field_simp;linear_combination eq
def field (binary:∀x:K,x+x=0) (tr:K→F) (a:K) (one:tr a=1) (trace_:∀x,tr (x^2+x)=0):Field (Q a):=by
  apply Field.ofIsUnitOrEqZero;intro z;by_cases nz:z=0
  · exact Or.inr nz
  · have good:=norm_ne binary a (no_root tr a one trace_) z nz
    refine Or.inl (isUnit_iff_exists_inv.mpr ⟨conjugate z*QuadraticAlgebra.coe ((norm a z)⁻¹:K),?_⟩)
    rw [←mul_assoc,product binary,←QuadraticAlgebra.coe_mul (norm a z) (norm a z)⁻¹,mul_inv_cancel₀ good];rfl
def traceNext {a:K} (tr:K→F) (z:Q a):F:=tr z.im
theorem lifted_binary (binary:∀x:K,x+x=0) {a:K} (z:Q a):z+z=0:=QuadraticAlgebra.ext (binary z.re) (binary z.im)
theorem lifted_trace (binary:∀x:K,x+x=0) (tr:K→F) (trace_:∀x,tr (x^2+x)=0) {a:K} (z:Q a):
    traceNext tr (z^2+z)=0:=by
  have eq:(z^2+z).im=z.im^2+z.im:=by
    rw [pow_two,QuadraticAlgebra.im_add,QuadraticAlgebra.im_mul];rw [mul_comm z.im z.re,binary,zero_add,one_mul,pow_two]
  exact (congrArg tr eq).trans (trace_ z.im)
theorem lifted_unit (tr:K→F) {a:K} (one:tr a=1):traceNext tr (next (a:=a))=1:=one
#print axioms field
#print axioms irreducible
#print axioms lifted_trace
end Paper7.GlobalParityBinaryQuadratic
end
