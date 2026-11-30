import Mathlib.Data.Complex.Basic
import Mathlib.RingTheory.Real.Irrational
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! The four signed coordinates used by the original quantum gates.
Multiplication is the actual negacyclic product modulo U⁴+1. -/
namespace Paper7.QuantumCyclotomic
structure Word where
  a:ℤ
  b:ℤ
  c:ℤ
  d:ℤ
  deriving DecidableEq
def zero:Word:=⟨0,0,0,0⟩
def one:Word:=⟨1,0,0,0⟩
def omega:Word:=⟨0,1,0,0⟩
def phaseI:Word:=⟨0,0,1,0⟩
def radical:Word:=⟨0,1,0,-1⟩
def add (x y:Word):Word:=⟨x.a+y.a,x.b+y.b,x.c+y.c,x.d+y.d⟩
def neg (x:Word):Word:=⟨-x.a,-x.b,-x.c,-x.d⟩
def mul (x y:Word):Word:=
  ⟨x.a*y.a-x.b*y.d-x.c*y.c-x.d*y.b,
   x.a*y.b+x.b*y.a-x.c*y.d-x.d*y.c,
   x.a*y.c+x.b*y.b+x.c*y.a-x.d*y.d,
   x.a*y.d+x.b*y.c+x.c*y.b+x.d*y.a⟩
def conj (x:Word):Word:=⟨x.a,-x.d,-x.c,-x.b⟩
noncomputable def value (x:Word):ℂ:=⟨x.a+(x.b-x.d)*Real.sqrt 2/2,x.c+(x.b+x.d)*Real.sqrt 2/2⟩
theorem root_sq:(Real.sqrt 2)^2=2:=Real.sq_sqrt (by norm_num)
@[simp] theorem value_zero:value zero=0:=by apply Complex.ext <;>norm_num [value,zero]
@[simp] theorem value_one:value one=1:=by apply Complex.ext <;>norm_num [value,one]
@[simp] theorem value_radical:value radical=(Real.sqrt 2:ℂ):=by apply Complex.ext <;>norm_num [value,radical]
@[simp] theorem value_I:value phaseI=Complex.I:=by apply Complex.ext <;>norm_num [value,phaseI]
@[simp] theorem value_add (x y:Word):value (add x y)=value x+value y:=by
  apply Complex.ext <;>simp [value,add] <;>ring
@[simp] theorem value_neg (x:Word):value (neg x)= -value x:=by
  apply Complex.ext <;>simp [value,neg] <;>ring
@[simp] theorem value_mul (x y:Word):value (mul x y)=value x*value y:=by
  apply Complex.ext <;>simp [value,mul,Complex.mul_re,Complex.mul_im] <;>ring_nf <;>rw [root_sq] <;>ring
@[simp] theorem value_conj (x:Word):value (conj x)=star (value x):=by
  apply Complex.ext <;>simp [value,conj] <;>ring
theorem omega_fourth:value omega^4= -1:=by
  calc
    _=value (mul (mul omega omega) (mul omega omega)):=by rw [value_mul,value_mul];ring
    _=value (neg one):=rfl
    _= -1:=by simp
theorem sqrt_expression:value omega-value omega^3=(Real.sqrt 2:ℂ):=by
  have y:radical=add omega (neg (mul omega (mul omega omega))):=rfl
  rw [←value_radical,y];simp;ring
#print axioms value_mul
#print axioms omega_fourth
end Paper7.QuantumCyclotomic
