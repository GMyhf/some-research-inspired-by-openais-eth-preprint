import Paper7.NativeAKSParameters
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.CharP.Frobenius
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

namespace Paper7.NativeAKS
open Polynomial
open scoped BigOperators

variable {F:Type*} [CommRing F]

def Introspective (r m:ℕ) (f:F[X]):Prop:=
  ∀x:F,x^r=1→(f.eval x)^m=f.eval (x^m)

theorem introspective_one (r:ℕ) (f:F[X]):Introspective r 1 f:=by
  intro x _
  simp only [pow_one]

theorem introspective_mul_index {r m n:ℕ} {f:F[X]}
    (hm:Introspective r m f) (hn:Introspective r n f):Introspective r (m*n) f:=by
  intro x hx
  have root:(x^m)^r=1:=by rw [←pow_mul,Nat.mul_comm m r,pow_mul,hx,one_pow]
  rw [pow_mul,hm x hx,hn (x^m) root,←pow_mul]

theorem introspective_pow_index {r m:ℕ} {f:F[X]} (h:Introspective r m f) (i:ℕ):
    Introspective r (m^i) f:=by
  induction i with
  | zero=>simpa only [pow_zero] using introspective_one r f
  | succ i ih=>simpa only [pow_succ] using introspective_mul_index ih h

theorem introspective_one_polynomial (r m:ℕ):Introspective r m (1:F[X]):=by
  intro x _
  simp only [eval_one,one_pow]

theorem introspective_mul {r m:ℕ} {f g:F[X]} (hf:Introspective r m f) (hg:Introspective r m g):
    Introspective r m (f*g):=by
  intro x hx
  simp only [eval_mul,mul_pow,hf x hx,hg x hx]

theorem introspective_prod {α:Type*} (s:Finset α) (f:α→F[X]) {r m:ℕ}
    (h:∀a∈s,Introspective r m (f a)):Introspective r m (∏a∈s,f a):=by
  classical
  induction s using Finset.induction_on with
  | empty=>simpa only [Finset.prod_empty] using introspective_one_polynomial r m
  | @insert a s fresh ih=>
    rw [Finset.prod_insert fresh]
    exact introspective_mul (h a (Finset.mem_insert_self ..))
      (ih (fun b hb=>h b (Finset.mem_insert_of_mem hb)))

noncomputable def linear (a:ℕ):F[X]:=X+C (a:F)
noncomputable def linearProduct (s:Finset ℕ):F[X]:=∏a∈s,linear a

theorem prime_introspective [Nontrivial F] (p:ℕ) [Fact p.Prime] [CharP F p] (r a:ℕ):
    Introspective r p (linear a:F[X]):=by
  intro x _
  simp only [linear,eval_add,eval_X,eval_C]
  rw [add_pow_char]
  have fixed:(a:F)^p=(a:F):=frobenius_natCast F p a
  rw [fixed]

theorem linearProduct_introspective {r m:ℕ} (s:Finset ℕ)
    (h:∀a∈s,Introspective r m (linear a:F[X])):
    Introspective r m (linearProduct s:F[X]):=
  introspective_prod s linear h

theorem eval_power_mod {r:ℕ} {x:F} (root:x^r=1) (m:ℕ):x^m=x^(m%r):=by
  conv_lhs=>rw [←Nat.mod_add_div m r]
  rw [pow_add,pow_mul,root,one_pow,mul_one]

end Paper7.NativeAKS
#print axioms Paper7.NativeAKS.prime_introspective
#print axioms Paper7.NativeAKS.linearProduct_introspective
