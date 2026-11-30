import Paper7.QuantumCyclotomicCoordinates
import Mathlib.Tactic.GCongr

/-! The true coordinate one-norm is submultiplicative, including the
negacyclic wrap signs. Real integral words have the two coefficients
needed by the marginal and the sampling comparison. -/
namespace Paper7.QuantumCyclotomic
def height (z:Word):ℕ:=z.a.natAbs+z.b.natAbs+z.c.natAbs+z.d.natAbs
theorem height_add (x y:Word):height (add x y)≤height x+height y:=by
  unfold height add;dsimp only
  have a:=Int.natAbs_add_le x.a y.a;have b:=Int.natAbs_add_le x.b y.b
  have c:=Int.natAbs_add_le x.c y.c;have d:=Int.natAbs_add_le x.d y.d;omega
theorem four (a b c d:ℤ):(a+b+c+d).natAbs≤a.natAbs+b.natAbs+c.natAbs+d.natAbs:=by
  have u:=Int.natAbs_add_le a b;have v:=Int.natAbs_add_le (a+b) c;have w:=Int.natAbs_add_le (a+b+c) d;omega
theorem height_mul (x y:Word):height (mul x y)≤height x*height y:=by
  unfold height mul;dsimp only
  simp only [sub_eq_add_neg]
  apply le_trans (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (four ..) (four ..)) (four ..)) (four ..))
  simp only [Int.natAbs_mul,Int.natAbs_neg];exact le_of_eq (by ring)
theorem independent (a b:ℤ) (h:(a:ℝ)+(b:ℝ)*Real.sqrt 2=0):a=0 ∧ b=0:=by
  by_cases bz:b=0
  · subst b;simp only [Int.cast_zero,zero_mul,add_zero] at h
    exact ⟨Int.cast_eq_zero.mp h,rfl⟩
  · have nz:(b:ℝ)≠0:=Int.cast_ne_zero.mpr bz
    exfalso;apply irrational_sqrt_two.ne_rational (-a) b
    apply (eq_div_iff nz).mpr;rw [Int.cast_neg];linarith
theorem real_word (z:Word) (h:(value z).im=0):z.c=0 ∧ z.d= -z.b ∧ (value z).re=z.a+z.b*Real.sqrt 2:=by
  change (z.c:ℝ)+((z.b:ℝ)+z.d)*Real.sqrt 2/2=0 at h
  obtain ⟨e,q⟩:=independent (2*z.c) (z.b+z.d) (by push_cast;linarith)
  have c:z.c=0:=by omega
  have d:z.d= -z.b:=by omega
  refine ⟨c,d,?_⟩;change (z.a:ℝ)+(z.b-z.d)*Real.sqrt 2/2=_
  rw [d,Int.cast_neg];ring
theorem value_injective:Function.Injective value:=by
  rintro ⟨a,b,c,d⟩ ⟨e,f,g,h⟩ eq
  have r:=congrArg Complex.re eq;have i:=congrArg Complex.im eq
  change (a:ℝ)+(b-d)*Real.sqrt 2/2=e+(f-h)*Real.sqrt 2/2 at r
  change (c:ℝ)+(b+d)*Real.sqrt 2/2=g+(f+h)*Real.sqrt 2/2 at i
  have R:=independent (2*(a-e)) (b-d-(f-h)) (by push_cast;linarith)
  have I:=independent (2*(c-g)) (b+d-(f+h)) (by push_cast;linarith)
  congr 1 <;>omega
#print axioms height_mul
#print axioms value_injective
end Paper7.QuantumCyclotomic
