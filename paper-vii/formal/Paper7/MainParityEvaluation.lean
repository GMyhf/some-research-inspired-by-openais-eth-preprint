import Paper7.MainParityDegree
import Paper7.MainLiteralMarks

/-! The tracked input polynomial over Q[V]/V^ell produces, on an actual
integer-valued row, the rational image of the very same integer parity sum. -/

namespace Paper7.MainParity
open scoped BigOperators Polynomial
open Polynomial MainReconstruction

variable {U F : Type}

theorem eval_base (ell : ℕ) (b : U→ℚ) (p : MV U) :
    MvPolynomial.eval (fun u => ringAt ell (b u)) (MvPolynomial.map (ringAt ell) p) =
      ringAt ell (MvPolynomial.eval b p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add,hp,hq]
  | mul_X p i hp => simp only [map_mul,MvPolynomial.map_X,MvPolynomial.eval_X,hp]

theorem eval_collapse (ell : ℕ) (b : U→ℚ) (p : Polynomial (MV U)) :
    MvPolynomial.eval (fun u => ringAt ell (b u)) (collapse ell p) =
      takeJet ell (p.map (MvPolynomial.eval b)) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add,Polynomial.map_add,hp,hq]
  | monomial j a =>
    rw [← C_mul_X_pow_eq_monomial,map_mul,map_pow,map_mul,map_pow,Polynomial.map_mul,Polynomial.map_pow,
      Polynomial.map_C,map_X,map_mul,map_pow]
    simp only [collapse,coe_eval₂RingHom,eval₂_C,eval₂_X,MvPolynomial.eval_C]
    exact congrArg (fun z => z*(takeJet ell X)^j) (eval_base ell b a)

theorem digit_at_integer (p : ℤ[X]) (y : MV U) (b : U→ℚ) (n : ℤ) (hy : MvPolynomial.eval b y=(n:ℚ)) :
    MvPolynomial.eval b (evalDigit p y)=((p.eval n:ℤ):ℚ) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [evalDigit,eval₂_add,map_add,eval_add,Int.cast_add] at hp hq ⊢; rw [hp,hq]
  | monomial j c =>
    simp [evalDigit,eval₂_monomial,hy]

theorem track_at_integer (d : ℕ) (y : MV U) (b:U→ℚ) (n:ℤ) (hy : MvPolynomial.eval b y=(n:ℚ)) :
    (trackMV d y).map (MvPolynomial.eval b)=(track d n).map (Int.castRingHom ℚ) := by
  ext j
  by_cases hj : j<d+1 <;> simp [trackMV,track,finset_sum_coeff,coeff_monomial,coeff_map,hj,
    digit_at_integer _ _ _ _ hy]

noncomputable def sumJet (ell : ℕ) (p : Jet ℚ ell) : ℚ := ∑ j : Fin ell, readJet ell j p

theorem sumJet_integer (ell : ℕ) (p : ℤ[X]) :
    sumJet ell (takeJet ell (p.map (Int.castRingHom ℚ)))=(retain ell p:ℚ) := by
  simp only [sumJet,read_take,coeff_map,Int.coe_castRingHom,retain,Int.cast_sum]
  exact Fin.sum_univ_eq_sum_range (fun j => (p.coeff j:ℚ)) ell

theorem source_equations [Fintype F] (d : ℕ) (y : F→MV U) (b:U→ℚ) (n:F→ℤ)
    (hy : ∀f, MvPolynomial.eval b (y f)=(n f:ℚ)) :
    ∃ z : ℤ, sumJet (d+1) (MvPolynomial.eval (fun u => ringAt (d+1) (b u))
      (∏ f, collapse (d+1) (trackMV d (y f))))=(z:ℚ) ∧
        z ≡ ∏ f, (if 2∣n f then 1 else 0) [ZMOD (2:ℤ)^(d+1)] := by
  refine ⟨retain (d+1) (∏ f,track d (n f)),?_,tracked_equations d n⟩
  rw [map_prod]
  simp only [eval_collapse,track_at_integer _ _ _ _ (hy _),←map_prod,← Polynomial.map_prod]
  exact sumJet_integer _ _

/-- An actual input equation is a list of monomial scopes. Repetition counts
multiplicity in the integer lift; the evenness test implements reduction mod 2. -/
noncomputable def equation (terms : List (Finset U)) : MV U :=
  (terms.map (fun S => ∏ v∈S, MvPolynomial.X v)).sum

def monomialCount [DecidableEq U] (terms : List (Finset U)) (a : Finset U) : ℕ :=
  (terms.filter (fun S => decide (S⊆a))).length

theorem equation_bits [DecidableEq U] (terms : List (Finset U)) (a : Finset U) :
    MvPolynomial.eval (MainDifferences.point a) (equation terms)=(monomialCount terms a : ℚ) := by
  induction terms with
  | nil => simp [equation,monomialCount]
  | cons S terms ih =>
    have term : (∏ v∈S, (MainDifferences.point a v : ℚ)) = if S⊆a then 1 else 0 := by
      have hiff : (∀v∈S, v∈a) ↔ S⊆a := ⟨fun hh _ hv => hh _ hv,fun hh _ hv => hh hv⟩
      simp only [MainDifferences.point,Finset.prod_boole,hiff]
    simp only [equation,List.map_cons,List.sum_cons,map_add,map_prod,MvPolynomial.eval_X] at ih ⊢
    rw [ih,term]
    by_cases hh:S⊆a <;> simp [monomialCount,hh,add_comm]

end Paper7.MainParity

#print axioms Paper7.MainParity.equation_bits
#print axioms Paper7.MainParity.track_at_integer
#print axioms Paper7.MainParity.source_equations
