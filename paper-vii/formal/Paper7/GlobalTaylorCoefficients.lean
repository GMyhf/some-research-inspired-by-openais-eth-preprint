import Paper7.GlobalTaylorProgram
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Data.Finsupp.Weight

/-! Collect the expanded words in the ordinary commutative multivariate
polynomial. The reduced denominator and absolute value bounds survive all
collisions and cancellations at one genuine exponent. -/
noncomputable section
namespace Paper7.GlobalTaylor
open MvPolynomial
open scoped Classical
variable {I:Type} [DecidableEq I]

def exponent:List I→I→₀ℕ
  | []=>0
  | i::is=>Finsupp.single i 1+exponent is

omit [DecidableEq I] in
theorem exp_degree (is:List I):(exponent is).degree=is.length:=by
  induction is with
  | nil=>simp [exponent]
  | cons i is ih=>simp [exponent,ih,add_comm]

def formal (u:Terms I):MvPolynomial I ℚ:=total u (fun a=>monomial (exponent a.1) a.2)

def select (α:I→₀ℕ) (a:Atom I):ℚ:=if exponent a.1=α then a.2 else 0

theorem coeff_formal (u:Terms I) (α:I→₀ℕ):coeff α (formal u)=total u (select α):=by
  induction u with
  | nil=>simp [formal,total]
  | cons a u ih=>
    change coeff α (monomial (exponent a.1) a.2+formal u)=_+total u _
    rw [coeff_add,coeff_monomial,ih];simp only [select,eq_comm]

theorem coeff_clear {q:ℕ} (u:Terms I) (hq:Clean q u) (α:I→₀ℕ):(coeff α (formal u)).den∣q^α.degree:=by
  rw [coeff_formal]
  induction u with
  | nil=>simp [total]
  | cons a u ih=>
    apply (Rat.add_den_dvd_lcm ..).trans;apply Nat.lcm_dvd _ (ih (fun b hb=>hq b (by simp [hb])))
    by_cases eq_:exponent a.1=α
    · have d:=congrArg Finsupp.degree eq_;rw [exp_degree] at d
      rw [select,if_pos eq_,←d];exact hq a (by simp)
    · simp [select,eq_]

theorem coeff_mass (ρ:ℚ) (positive:0≤ρ) (u:Terms I) (α:I→₀ℕ):|coeff α (formal u)| *ρ^α.degree≤mass ρ u:=by
  rw [coeff_formal]
  induction u with
  | nil=>simp [mass,total]
  | cons a u ih=>
    have cell:|select α a| *ρ^α.degree≤weight ρ a:=by
      by_cases eq_:exponent a.1=α
      · rw [select,if_pos eq_,←eq_,exp_degree];rfl
      · simp only [select,if_neg eq_,abs_zero,zero_mul,weight];exact mul_nonneg (abs_nonneg _) (pow_nonneg positive _)
    change |select α a+total u (select α)| *ρ^α.degree≤weight ρ a+mass ρ u
    calc
      _≤(|select α a|+|total u (select α)|)*ρ^α.degree:=mul_le_mul_of_nonneg_right (abs_add_le ..) (pow_nonneg positive _)
      _≤_:=by rw [add_mul];exact add_le_add cell ih

def polynomial (u:Jet I):MvPolynomial I ℚ:=C u.origin+formal u.tail

theorem coefficients (cap:ℕ) {n:ℕ} (p:SharedCircuit.Program (Gate I) n) (i:Fin n) (α:I→₀ℕ) (pos:0<α.degree):
    let a:=coeff α (polynomial (jet cap p i))
    a.den∣(Q p)^α.degree ∧ |a|≤(R p)^α.degree:=by
  have nz:α≠0:=by intro h;subst α;simp at pos
  have same:coeff α (polynomial (jet cap p i))=coeff α (formal (jet cap p i).tail):=by
    simp only [polynomial,coeff_add,coeff_C,if_neg nz.symm,zero_add]
  dsimp only;rw [same]
  have h:=at_radius cap p i
  refine ⟨coeff_clear _ h.clean _,?_⟩
  have ro:0<R p:=by unfold R;have e:=(products p).2;linarith
  have est:=(coeff_mass (R p)⁻¹ (inv_nonneg.mpr ro.le) (jet cap p i).tail α).trans h.mass_
  rw [inv_pow,←div_eq_mul_inv] at est
  exact (div_le_one (pow_pos ro _)).mp (est.trans (by norm_num))

end Paper7.GlobalTaylor
#print axioms Paper7.GlobalTaylor.coefficients
