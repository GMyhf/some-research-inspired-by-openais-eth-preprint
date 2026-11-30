import Paper7.GlobalTaylorLocalPair
import Paper7.FinitePrecisionErrorRules
import Mathlib.NumberTheory.Padics.PadicNumbers

/-! Signed two-adic precision on the rational input field is pulled back
from the actual valuation on the completed field. Polynomial evaluation of
an integral directional model preserves integrality; its normalized
denominator is a unit on every positive-radius input. -/
noncomputable section
namespace Paper7.GlobalTaylor.Dyadic
open NumericalPrecision
variable {F:Type} [Field F]

def rational:Val (K:=ℚ):=(Padic.addValuation (p:=2)).comap (Rat.castHom ℚ_[2])

theorem rational_value (x:ℚ) (ne_:x≠0):rational x=(padicValRat 2 x:ℤ):=by
  change Padic.addValuation (x:ℚ_[2])=_;rw [Padic.addValuation.apply (by exact_mod_cast ne_),Padic.valuation_ratCast]

theorem rational_natural (n:ℕ) (hn:n≠0):rational (n:ℚ)=(padicValNat 2 n:ℤ):=by
  rw [rational_value _ (by exact_mod_cast hn),padicValRat.of_nat]

theorem normalized:rational 2=1:=by rw [rational_value 2 (by decide),show padicValRat 2 (2:ℚ)=1 from padicValRat.self (p:=2) (by decide)];rfl

theorem whole_nat (v:Val (K:=F)) (n:ℕ):At v 0 (n:F):=by
  induction n with
  | zero=>simpa only [Nat.cast_zero] using at_zero v 0
  | succ n ih=>rw [Nat.cast_succ];exact at_add v ih (by simp [At])

theorem whole_int (v:Val (K:=F)) (z:ℤ):At v 0 (z:F):=by
  cases z with
  | ofNat n=>simpa using whole_nat v n
  | negSucc n=>simpa only [Int.cast_negSucc,Nat.cast_add_one] using at_neg v (whole_nat v (n+1))

theorem whole_pow (v:Val (K:=F)) {r:ℤ} {x:F} (hx:At v r x) (n:ℕ):At v (n*r) (x^n):=by
  induction n with
  | zero=>simp [At]
  | succ n ih=>rw [pow_succ,Nat.cast_succ,add_mul,one_mul];exact at_mul v ih hx

theorem pow_value (v:Val (K:=F)) (normal:v 2=1) (h:ℕ):v ((2:F)^h)=((h:ℤ):WithTop ℤ):=by
  induction h with
  | zero=>simp
  | succ h ih=>rw [pow_succ,v.map_mul,ih,normal];norm_cast

theorem zpow_value (v:Val (K:=F)) (normal:v 2=1) (h:ℤ):v ((2:F)^h)=(h:WithTop ℤ):=by
  cases h with
  | ofNat n=>simpa using pow_value v normal n
  | negSucc n=>rw [zpow_negSucc,v.map_inv,pow_value v normal];norm_cast

open Polynomial
open scoped Polynomial

theorem val_integral (v:Val (K:=F)) (t:F) (ht:At v 0 t) (f:ℤ[X]):At v 0 (Local.val t f):=by
  induction f using Polynomial.induction_on' with
  | add p q hp hq=>rw [map_add];exact at_add v hp hq
  | monomial n z=>
    rw [←C_mul_X_pow_eq_monomial,map_mul,Local.val_C,map_pow,Local.val_X]
    simpa only [mul_zero,Int.add_zero] using at_mul v (whole_int v z) (whole_pow v ht n)

theorem bot_value (v:Val (K:=F)) (t:F) (ht:At v 1 t) (P:Local.Pair):v (Local.val t (Local.bot P))=0:=by
  rw [Local.val_bot];apply (v.map_add_eq_of_lt_left ?_).trans (v.map_one)
  rw [v.map_one]
  have hh:=at_mul v ht (val_integral v t (at_mono v (by decide:0≤(1:ℤ)) ht) P.b)
  exact (WithTop.coe_lt_coe.mpr (by decide:0<(1:ℤ))).trans_le (by simpa only [Int.add_zero] using hh)

theorem bot_ne (v:Val (K:=F)) (t:F) (ht:At v 1 t) (P:Local.Pair):Local.val t (Local.bot P)≠0:=by
  intro h;have e:=bot_value v t ht P;rw [h,v.map_zero] at e;exact WithTop.top_ne_coe e

end Paper7.GlobalTaylor.Dyadic
#print axioms Paper7.GlobalTaylor.Dyadic.bot_value
