import Paper7.GlobalTaylorLocalProgram
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Algebra.Polynomial.Div

/-! Scale the actual uncollected Taylor coefficients by the register's operand
denominator. Along any integral direction they form an integer polynomial.
Comparison in the univariate truncated rational algebra yields integral
divisibility of the error numerator by the required power of X. -/
noncomputable section
namespace Paper7.GlobalTaylor.Local
open Polynomial SharedCircuit
open scoped Polynomial
variable {I S:Type} [CommRing S] [Algebra ℚ S]

def price (q:ℕ) (a:Atom I):ℤ:=a.2.num*((q^a.1.length/a.2.den:ℕ):ℤ)
def dirValue (dir:I→ℤ) (w:List I):ℤ:=(w.map dir).prod
def numerator (dir:I→ℤ) (q:ℕ) (u:Terms I):ℤ[X]:=total u fun a=>C (price q a*dirValue dir a.1)*X^a.1.length
def errorPoly (N:ℤ[X]) (P:Pair):ℤ[X]:=N*bot P-X*P.a

theorem price_correct {q:ℕ} {a:Atom I} (h:a.2.den∣q^a.1.length):
    (price q a:S)=algebraMap ℚ S a.2*(q:S)^a.1.length:=by
  have e:=Nat.mul_div_cancel' h
  have eq_:((a.2.den:ℕ):S)*((q^a.1.length/a.2.den:ℕ):S)=(q:S)^a.1.length:=by simpa only [Nat.cast_mul,Nat.cast_pow] using congrArg (fun n:ℕ=>(n:S)) e
  simp only [price,Int.cast_mul,Int.cast_natCast];rw [←eq_,←mul_assoc,rat_den]

omit [Algebra ℚ S] in
theorem word_input (dir:I→ℤ) (q:ℕ) (t:S) (w:List I):wordValue (input dir q t) w=
    ((q:S)*t)^w.length*(dirValue dir w:S):=by
  induction w with
  | nil=>simp [wordValue,dirValue]
  | cons i w ih=>
    change input dir q t i*wordValue (input dir q t) w=_
    rw [ih];simp only [input,dirValue,List.map_cons,List.prod_cons,Int.cast_mul,List.length_cons,pow_succ];ring

theorem eval_numerator (dir:I→ℤ) (q:ℕ) (t:S) (u:Terms I) (clean:Clean q u):
    val t (numerator dir q u)=sumValue (input dir q t) u:=by
  induction u with
  | nil=>simp [numerator,total,sumValue]
  | cons a u ih=>
    change val t ((C (price q a*dirValue dir a.1)*X^a.1.length)+numerator dir q u)=_+sumValue _ u
    rw [map_add,ih (fun b hb=>clean b (by simp [hb]))]
    simp only [map_mul,val_C,map_pow,val_X,word_input,price_correct (clean a (by simp)),mul_pow];ring

omit [Algebra ℚ S] in
theorem nil_inputs (dir:I→ℤ) (q cap:ℕ) (t:S) (ht:t^(cap+1)=0):Vanishes cap (input dir q t):=by
  intro w h;rw [word_input,mul_pow,pow_eq_zero_of_le (by omega : cap+1≤w.length) ht,mul_zero,zero_mul]

theorem tail_dvd (dir:I→ℤ) {n:ℕ} (p:Program (Gate I) n) (legal_:legal 0 p) (i:Fin n) (cap:ℕ):
    X^(cap+1)∣errorPoly (numerator dir (Q p) (jet cap p i).tail) (model dir p i):=by
  let f:ℚ[X]:=X^(cap+1)
  let t:AdjoinRoot f:=AdjoinRoot.root f
  have ht:t^(cap+1)=0:=by change (AdjoinRoot.mk f X)^(cap+1)=0;rw [←map_pow];exact AdjoinRoot.mk_self
  let x:=input dir (Q p) t
  have h:=fits_run dir p legal_ t _ (jet_exec p legal_ x (nil_inputs dir (Q p) cap t ht)) i
  change (algebraMap ℚ _ (jet cap p i).origin+sumValue x (jet cap p i).tail-algebraMap ℚ _ (run 0 p i))*_=t*_ at h
  rw [show (jet cap p i).origin=run 0 p i from congrFun (origins cap p) i,add_sub_cancel_left] at h
  let err:=errorPoly (numerator dir (Q p) (jet cap p i).tail) (model dir p i)
  have hz:val t err=0:=by
    simp only [err,errorPoly,map_sub,map_mul,val_X,eval_numerator dir (Q p) t _ (at_radius cap p i).clean,sub_eq_zero];exact h
  have div:f∣err.map (algebraMap ℤ ℚ):=by
    apply AdjoinRoot.mk_eq_zero.mp;rw [←AdjoinRoot.aeval_eq_of_algebra];exact hz
  apply X_pow_dvd_iff.mpr;intro j hj
  have e:=X_pow_dvd_iff.mp div j hj;rw [coeff_map] at e;change ((err.coeff j:ℤ):ℚ)=0 at e;change err.coeff j=0;exact_mod_cast e

end Paper7.GlobalTaylor.Local
#print axioms Paper7.GlobalTaylor.Local.tail_dvd
