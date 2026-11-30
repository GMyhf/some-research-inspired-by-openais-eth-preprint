import Paper7.GlobalTaylorProgram
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Tactic.LinearCombination

/-! At the scaled variable qT, the deviation of a register has the integral
presentation T A(T)/(1+T B(T)). Rescaling the register by the next operand
denominator keeps the denominator constant term one, even at an inverse. -/
noncomputable section
namespace Paper7.GlobalTaylor.Local
open Polynomial
open scoped Polynomial
structure Pair where
  a:ℤ[X]
  b:ℤ[X]

def subVar (d:ℕ) (f:ℤ[X]):ℤ[X]:=f.comp (C (d:ℤ)*X)
def shift (d:ℕ) (P:Pair):Pair:=⟨C (d:ℤ)*subVar d P.a,C (d:ℤ)*subVar d P.b⟩
def bot (P:Pair):ℤ[X]:=1+X*P.b
def lower (P Q:Pair):ℤ[X]:=P.b+Q.b+X*(P.b*Q.b)
def plus (neg:Bool) (P Q:Pair):Pair:=
  ⟨P.a*bot Q+(if neg then -Q.a else Q.a)*bot P,lower P Q⟩

def product (c d:ℚ) (P Q:Pair):Pair:=
  let q:=c.den*d.den
  let U:=shift q P;let V:=shift q Q
  ⟨C (c.num*(d.den:ℤ))*subVar q Q.a*bot U+C (d.num*(c.den:ℤ))*subVar q P.a*bot V+
      X*(U.a*V.a),lower U V⟩

def recip (b:ℚ) (P:Pair):Pair:=
  let q:=b.den^2
  ⟨-C (b.num^2)*subVar q P.a,(shift q P).b+C (b.num*(b.den:ℤ))*subVar q P.a⟩

variable {S:Type} [CommRing S] [Algebra ℚ S]
def val (t:S):ℤ[X]→+*S:=eval₂RingHom (Int.castRingHom S) t
def Fits (t:S) (c:ℚ) (P:Pair) (z:S):Prop:=
    (z-algebraMap ℚ S c)*val t (bot P)=t*val t P.a

omit [Algebra ℚ S] in
@[simp] theorem val_C (t:S) (z:ℤ):val t (C z)=(z:S):=by simp [val]
omit [Algebra ℚ S] in
@[simp] theorem val_X (t:S):val t X=t:=by simp [val]
omit [Algebra ℚ S] in
@[simp] theorem val_bot (t:S) (P:Pair):val t (bot P)=1+t*val t P.b:=by simp [bot]
omit [Algebra ℚ S] in
@[simp] theorem val_sub (t:S) (d:ℕ) (f:ℤ[X]):val t (subVar d f)=val ((d:S)*t) f:=by
  change eval₂ _ t (f.comp _) = _;rw [eval₂_comp];simp [val]
omit [Algebra ℚ S] in
@[simp] theorem shift_a (t:S) (d:ℕ) (P:Pair):val t (shift d P).a=(d:S)*val ((d:S)*t) P.a:=by simp [shift]
omit [Algebra ℚ S] in
@[simp] theorem shift_bot (t:S) (d:ℕ) (P:Pair):val t (bot (shift d P))=val ((d:S)*t) (bot P):=by simp [shift];ring

theorem fit_shift (t:S) (c:ℚ) (q:ℕ) (P:Pair) (z:S) (h:Fits ((q:S)*t) c P z):Fits t c (shift q P) z:=by
  change (_-_)*val t (bot (shift q P))=_;rw [shift_bot,shift_a,←mul_assoc,mul_comm t];exact h

omit [Algebra ℚ S] in
theorem lower_bot (t:S) (A:ℤ[X]) (P Q:Pair):val t (bot ⟨A,lower P Q⟩)=val t (bot P)*val t (bot Q):=by
  simp [bot,lower];ring

theorem fit_plus (t:S) (c d:ℚ) (P Q:Pair) (u v:S) (neg:Bool) (a:Fits t c P u) (b:Fits t d Q v):
    Fits t (if neg then c-d else c+d) (plus neg P Q) (if neg then u-v else u+v):=by
  unfold Fits at a b ⊢;cases neg <;>simp only [plus,Bool.false_eq_true,if_false,if_true,lower_bot,map_add,map_sub,map_mul,map_neg]
  · linear_combination (val t (bot Q))*a + (val t (bot P))*b
  · linear_combination (val t (bot Q))*a - (val t (bot P))*b

theorem rat_den (c:ℚ):algebraMap ℚ S c*(c.den:S)=(c.num:S):=by
  have h:=congrArg (algebraMap ℚ S) (Rat.mul_den_eq_num c)
  simpa only [map_mul,map_natCast,map_intCast] using h

theorem fit_product (t:S) (c d:ℚ) (P Q:Pair) (u v:S) (a:Fits (((c.den*d.den:ℕ):S)*t) c P u)
    (b:Fits (((c.den*d.den:ℕ):S)*t) d Q v):Fits t (c*d) (product c d P Q) (u*v):=by
  let q:=c.den*d.den
  let botP:=val ((q:S)*t) (bot P);let botQ:=val ((q:S)*t) (bot Q)
  let A:=val ((q:S)*t) P.a;let B:=val ((q:S)*t) Q.a
  change (u-algebraMap ℚ S c)*botP=(q:S)*t*A at a
  change (v-algebraMap ℚ S d)*botQ=(q:S)*t*B at b
  have ha:algebraMap ℚ S c*(q:S)=(c.num:S)*(d.den:S):=by simp only [q,Nat.cast_mul,←mul_assoc,rat_den]
  have hb:algebraMap ℚ S d*(q:S)=(d.num:S)*(c.den:S):=by rw [show (q:S)=(d.den:S)*(c.den:S) by simp [q,mul_comm],←mul_assoc,rat_den]
  unfold Fits product;rw [lower_bot,shift_bot,shift_bot]
  simp only [map_add,map_mul,val_C,Int.cast_natCast,val_sub,val_X,shift_a,shift_bot]
  change (u*v-algebraMap ℚ S c*algebraMap ℚ S d)*(botP*botQ)=
    t*((c.num:S)*(d.den:S)*B*botP+(d.num:S)*(c.den:S)*A*botQ+t*(((q:S)*A)*((q:S)*B)))
  rw [←ha,←hb]
  calc
    _=(algebraMap ℚ S c*botP)*((v-algebraMap ℚ S d)*botQ)+
       (algebraMap ℚ S d*botQ)*((u-algebraMap ℚ S c)*botP)+((u-algebraMap ℚ S c)*botP)*((v-algebraMap ℚ S d)*botQ):=by ring
    _=_:=by rw [a,b];ring

theorem denom_inverse (t:S) (c:ℚ) (P:Pair) (z:S) (nonzero:c≠0)
    (h:Fits (((c⁻¹.den^2:ℕ):S)*t) c P z):
    val t (bot (recip c⁻¹ P))=algebraMap ℚ S c⁻¹*z*val (((c⁻¹.den^2:ℕ):S)*t) (bot P):=by
  let b:=c⁻¹
  have cb:algebraMap ℚ S b*algebraMap ℚ S c=1:=by rw [←map_mul,show b*c=1 from inv_mul_cancel₀ nonzero,map_one]
  have bc:algebraMap ℚ S b*(b.den^2:S)=(b.num:S)*(b.den:S):=by rw [pow_two,←mul_assoc,rat_den]
  change val t (bot (recip b P))=algebraMap ℚ S b*z*val (((b.den^2:ℕ):S)*t) (bot P)
  have eq_:val t (bot (recip b P))=val (((b.den^2:ℕ):S)*t) (bot P)+
      t*((b.num:S)*(b.den:S))*val (((b.den^2:ℕ):S)*t) P.a:=by
    simp [bot,recip,shift];ring
  rw [eq_,←bc]
  change (z-algebraMap ℚ S c)*val (((b.den^2:ℕ):S)*t) (bot P)=((b.den^2:ℕ):S)*t*val (((b.den^2:ℕ):S)*t) P.a at h
  push_cast at h ⊢
  linear_combination -(algebraMap ℚ S b)*h-(val ((b.den^2:S)*t) (bot P))* cb

theorem fit_recip (t:S) (c:ℚ) (P:Pair) (z y:S) (nonzero:c≠0) (inverse:z*y=1)
    (h:Fits (((c⁻¹.den^2:ℕ):S)*t) c P z):Fits t c⁻¹ (recip c⁻¹ P) y:=by
  let b:=c⁻¹
  have cb:algebraMap ℚ S b*algebraMap ℚ S c=1:=by rw [←map_mul,show b*c=1 from inv_mul_cancel₀ nonzero,map_one]
  change (y-algebraMap ℚ S b)*val t (bot (recip b P))=t*val t (-(C (b.num^2))*subVar (b.den^2) P.a)
  rw [denom_inverse t c P z nonzero h]
  simp only [map_mul,map_neg,val_C,Int.cast_pow,val_sub,Nat.cast_pow]
  let B:=val ((b.den^2:S)*t) (bot P);let A:=val ((b.den^2:S)*t) P.a
  change (y-algebraMap ℚ S b)*(algebraMap ℚ S b*z*B)=t*(-(b.num:S)^2*A)
  change (z-algebraMap ℚ S c)*val (((b.den^2:ℕ):S)*t) (bot P)=((b.den^2:ℕ):S)*t*val (((b.den^2:ℕ):S)*t) P.a at h
  push_cast at h;change (z-algebraMap ℚ S c)*B=(b.den:S)^2*t*A at h
  rw [←rat_den b]
  linear_combination (algebraMap ℚ S b)*B*inverse-(algebraMap ℚ S b)^2*h-(algebraMap ℚ S b)*B*cb

end Paper7.GlobalTaylor.Local
#print axioms Paper7.GlobalTaylor.Local.fit_product
#print axioms Paper7.GlobalTaylor.Local.denom_inverse
