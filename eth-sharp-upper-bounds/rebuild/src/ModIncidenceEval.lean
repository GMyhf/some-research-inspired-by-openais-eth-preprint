import ModIncidenceDegree

/-! Evaluation at actual modular Boolean incidences.
Adapted from CP74 MainParityEvaluation.lean without any map from Q. -/
namespace SharpETH.Compact.ModDegree
open scoped BigOperators Polynomial
open Polynomial Paper7.MainParity
variable {U : Type} {w : ℕ}

theorem eval_base (ell : ℕ) (b : U→Coeff w) (p : MV U w) :
    MvPolynomial.eval (fun u => ringAt ell (b u)) (MvPolynomial.map (ringAt ell) p) =
      ringAt ell (MvPolynomial.eval b p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add,hp,hq]
  | mul_X p i hp => simp only [map_mul,MvPolynomial.map_X,MvPolynomial.eval_X,hp]

theorem eval_collapse (ell : ℕ) (b : U→Coeff w) (p : Polynomial (MV U w)) :
    MvPolynomial.eval (fun u => ringAt ell (b u)) (collapse ell p) =
      takeJet w ell (p.map (MvPolynomial.eval b)) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add,Polynomial.map_add,hp,hq]
  | monomial j a =>
    rw [← C_mul_X_pow_eq_monomial,map_mul,map_pow,map_mul,map_pow,Polynomial.map_mul,Polynomial.map_pow,
      Polynomial.map_C,map_X,map_mul,map_pow]
    simp only [collapse,coe_eval₂RingHom,eval₂_C,eval₂_X,MvPolynomial.eval_C]
    exact congrArg (fun z => z*(takeJet w ell X)^j) (eval_base ell b a)

theorem digit_at_integer (p : ℤ[X]) (y : MV U w) (b : U→Coeff w) (n : ℤ) (hy : MvPolynomial.eval b y=(n:Coeff w)) :
    MvPolynomial.eval b (evalDigit p y)=((p.eval n:ℤ):Coeff w) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [evalDigit,eval₂_add,map_add,eval_add,Int.cast_add] at hp hq ⊢; rw [hp,hq]
  | monomial j c =>
    simp [evalDigit,eval₂_monomial,hy]

theorem track_at_integer (d : ℕ) (y : MV U w) (b:U→Coeff w) (n:ℤ) (hy : MvPolynomial.eval b y=(n:Coeff w)) :
    (trackMV d y).map (MvPolynomial.eval b)=(track d n).map (Int.castRingHom (Coeff w)) := by
  ext j
  by_cases hj : j<d+1 <;> simp [trackMV,track,finset_sum_coeff,coeff_monomial,coeff_map,hj,
    digit_at_integer _ _ _ _ hy]


/-- Evaluating a collapsed factor agrees with the same tracked Jet of
the integer monomial count. -/
theorem eval_factor (d : ℕ) (y : MV U w) (b : U → Coeff w) (n : ℤ)
    (hy : MvPolynomial.eval b y = (n : Coeff w)) :
    MvPolynomial.eval (fun u => ringAt (d+1) (b u)) (collapse (d+1) (trackMV d y))
      = trackJet w d n := by
  rw [eval_collapse,track_at_integer d y b n hy]
  rfl

#print axioms track_at_integer
#print axioms eval_factor
end SharpETH.Compact.ModDegree

