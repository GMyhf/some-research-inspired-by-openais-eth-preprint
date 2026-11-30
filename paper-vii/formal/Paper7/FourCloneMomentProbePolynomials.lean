import Paper7.FourCloneMomentKernel
import Paper7.FinitePrecisionNativeModes
import Mathlib.Algebra.Polynomial.Eval.Degree

/-! Factor the physical probe through Y=2z. The exceptional factor
q=t is z in isolation and is paired with the even prefactor from
the omitted crossing column. This gives a linear precision bound
on the degree after evaluation over any 2^p-torsion coefficient ring. -/
noncomputable section
namespace Paper7.FourCloneMoment.ProbePolynomials
open FinitePrecision NativeCauchy Polynomial TruncatedProbeMenu
open scoped Polynomial BigOperators
variable {m:ℕ} {R:Type} [CommRing R]
def line (t q:Word m):R[X]:=C (oddGap t q:R)+C ((slope t q/2:ℕ):R)*X
theorem multiplied (t q:Word m) (different:t≠q):((slope t q/2:ℕ):R)*2=(slope t q:R):=by
  simpa only [Nat.cast_mul,Nat.cast_ofNat] using congrArg (fun v:ℕ=>(v:R)) (Nat.div_mul_cancel (slope_even different))
theorem line_at (t q:Word m) (different:t≠q) (z:R):
    (line t q).eval (2*z)=(oddGap t q:R)+(slope t q:R)*z:=by
  simp only [line,eval_add,eval_C,eval_mul,eval_X,←mul_assoc,multiplied t q different]
def kernel (center t d:Word m):R[X]:=
  if t=d then C (Ring.inverse (oddDen center:R))*C (slope t d:R)*∏q∈Finset.univ.erase d,line t q
  else C (Ring.inverse (oddDen center:R))*C ((slope t d/2:ℕ):R)*X*∏q∈(Finset.univ.erase d).erase t,line t q
theorem kernel_at (center t d:Word m) (z:R):(kernel center t d).eval (2*z)=probe R center t d z:=by
  unfold kernel probe
  by_cases same:t=d
  · subst d;rw [if_pos rfl];simp only [eval_mul,eval_C,eval_prod];apply congrArg (fun w:R=>Ring.inverse (oddDen center:R)*(slope t t:R)*w)
    exact Finset.prod_congr rfl (fun q h=>line_at t q (Ne.symm (Finset.mem_erase.mp h).1) z)
  · rw [if_neg same];simp only [eval_mul,eval_C,eval_X,eval_prod]
    have eq_: (∏q∈(Finset.univ.erase d).erase t,(line t q).eval (2*z))=
        ∏q∈(Finset.univ.erase d).erase t,((oddGap t q:R)+(slope t q:R)*z):=
      Finset.prod_congr rfl (fun q h=>line_at t q (Ne.symm (Finset.mem_erase.mp h).1) z)
    rw [eq_,←Finset.mul_prod_erase (Finset.univ.erase d) (fun q=>(oddGap t q:R)+(slope t q:R)*z) (Finset.mem_erase.mpr ⟨same,Finset.mem_univ _⟩)]
    have self_:(oddGap t t:R)+(slope t t:R)*z=z:=by simp [oddGap,gap,slope]
    rw [self_,←multiplied (R:=R) t d same];ring
def Shape (f:R→R):Prop:=∃P:R[X],∀z,P.eval (2*z)=f z
theorem constant (c:R):Shape (fun _=>c):=⟨C c,fun _=>eval_C⟩
theorem add {f g:R→R} (x:Shape f) (y:Shape g):Shape (fun z=>f z+g z):=by
  obtain ⟨P,h⟩:=x;obtain ⟨Q,k⟩:=y;exact ⟨P+Q,fun z=>by rw [eval_add,h,k]⟩
theorem sub {f g:R→R} (x:Shape f) (y:Shape g):Shape (fun z=>f z-g z):=by
  obtain ⟨P,h⟩:=x;obtain ⟨Q,k⟩:=y;exact ⟨P-Q,fun z=>by rw [eval_sub,h,k]⟩
theorem mul {f g:R→R} (x:Shape f) (y:Shape g):Shape (fun z=>f z*g z):=by
  obtain ⟨P,h⟩:=x;obtain ⟨Q,k⟩:=y;exact ⟨P*Q,fun z=>by rw [eval_mul,h,k]⟩
theorem pow {f:R→R} (x:Shape f) (n:ℕ):Shape (fun z=>(f z)^n):=by
  obtain ⟨P,h⟩:=x;exact ⟨P^n,fun _=>by rw [eval_pow,h]⟩
theorem sum {I:Type} (T:Finset I) (f:I→R→R) (each:∀i∈T,Shape (f i)):Shape (fun z=>∑i∈T,f i z):=by
  classical
  induction T using Finset.induction_on with
  | empty=>simpa only [Finset.sum_empty] using constant (0:R)
  | @insert i t miss ih=>
    simp_rw [Finset.sum_insert miss];exact add (each i (Finset.mem_insert_self ..)) (ih (fun j h=>each j (Finset.mem_insert_of_mem h)))
theorem prod {I:Type} (T:Finset I) (f:I→R→R) (each:∀i∈T,Shape (f i)):Shape (fun z=>∏i∈T,f i z):=by
  classical
  induction T using Finset.induction_on with
  | empty=>simpa only [Finset.prod_empty] using constant (1:R)
  | @insert i t miss ih=>
    simp_rw [Finset.prod_insert miss];exact mul (each i (Finset.mem_insert_self ..)) (ih (fun j h=>each j (Finset.mem_insert_of_mem h)))
theorem actual_degree {f:R→R} (x:Shape f) (p:ℕ) (nil:(2:R)^p=0):
    ∃P:R[X],P.natDegree≤p ∧ ∀z,P.eval z=f z:=by
  obtain ⟨Q,h⟩:=x;refine ⟨Q.comp (C 2*X),?_,fun z=>by simpa only [eval_comp,eval_mul,eval_C,eval_X] using h z⟩
  apply natDegree_le_iff_coeff_eq_zero.mpr;intro j past;rw [comp_C_mul_X_coeff]
  obtain ⟨v,hv⟩:=Nat.exists_eq_add_of_le past.le;rw [hv,pow_add,nil,zero_mul,mul_zero]
end Paper7.FourCloneMoment.ProbePolynomials
#print axioms Paper7.FourCloneMoment.ProbePolynomials.kernel_at
#print axioms Paper7.FourCloneMoment.ProbePolynomials.actual_degree
