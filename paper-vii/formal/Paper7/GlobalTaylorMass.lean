import Paper7.GlobalTaylorDenominator
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Positivity

/-! The factor charged at an inverse is computed from the exact rational
inverse of its actual origin operand. A finite geometric remainder proves
the majorant uniformly for every Taylor truncation order. -/
namespace Paper7.GlobalTaylor
variable {I:Type}

def mulL (a b:ℚ):ℚ:=2+|a|+|b|
def invL (b:ℚ):ℚ:=2*(1+|b|)^2

theorem mulL_one (a b:ℚ):1≤mulL a b:=by unfold mulL;linarith [abs_nonneg a,abs_nonneg b]
theorem invL_one (b:ℚ):1≤invL b:=by unfold invL;nlinarith [abs_nonneg b,sq_nonneg |b|]
theorem abs_le_invL (b:ℚ):|b|≤invL b:=by unfold invL;nlinarith [abs_nonneg b,sq_nonneg |b|]

theorem geo_mass {ρ:ℚ} (rho:0≤ρ) (b:ℚ) (u:Terms I) (small:2*|b| *mass ρ u≤1) (cap:ℕ):
    mass ρ (geo b u cap)≤2*|b|^2*mass ρ u:=by
  let t:=|b| *mass ρ u
  have tn:0≤t:=mul_nonneg (abs_nonneg _) (mass_nonneg rho u)
  have ht:2*t≤1:=by dsimp [t];nlinarith only [small]
  have step (j:ℕ):mass ρ (scale (b*(-b)^(j+1)) (pw u (j+1)))=|b| *t^(j+1):=by
    rw [mass_scale,mass_pw,abs_mul,abs_pow,abs_neg];simp only [t,mul_pow];ring
  have reserve (j:ℕ):mass ρ (geo b u j)+2*|b| *t^(j+1)≤2*|b| *t:=by
    induction j with
    | zero=>simp [geo,mass,total]
    | succ j ih=>
      rw [geo,mass_add,step,pow_succ t (j+1)]
      have coeff:0≤|b| *t^(j+1):=mul_nonneg (abs_nonneg _) (pow_nonneg tn _)
      nlinarith only [ih,mul_le_mul_of_nonneg_left ht coeff]
  have h:=reserve cap
  have tail:0≤2*|b| *t^(cap+1):=by positivity
  dsimp only [t] at h tail;nlinarith only [h,tail]

theorem add_mass {ρ z:ℚ} (a b:Jet I) (ha:mass ρ a.tail≤z) (hb:mass ρ b.tail≤z):
    mass ρ (addJet a b).tail≤2*z:=by change mass ρ (a.tail++b.tail)≤_;rw [mass_add];linarith

theorem sub_mass {ρ z:ℚ} (a b:Jet I) (ha:mass ρ a.tail≤z) (hb:mass ρ b.tail≤z):
    mass ρ (subJet a b).tail≤2*z:=by change mass ρ (a.tail++scale (-1) b.tail)≤_;rw [mass_add,mass_scale];norm_num;linarith

theorem mul_mass {ρ z:ℚ} (rho:0≤ρ) (cap:ℕ) (a b:Jet I) (ha:mass ρ a.tail≤z) (hb:mass ρ b.tail≤z) (small:z≤1):
    mass ρ (mulJet cap a b).tail≤mulL a.origin b.origin*z:=by
  have za:0≤z:=(mass_nonneg rho a.tail).trans ha
  change mass ρ (_++_++_)≤_;rw [mass_add,mass_add,mass_scale,mass_scale]
  have t:=(mass_trim rho cap (times a.tail b.tail)).trans_eq (mass_times ρ ..)
  have prod:=mul_le_mul ha hb (mass_nonneg rho _) za
  unfold mulL;nlinarith only [t,prod,mul_le_mul_of_nonneg_left hb (abs_nonneg a.origin),
    mul_le_mul_of_nonneg_left ha (abs_nonneg b.origin),mul_le_mul_of_nonneg_right small za,za]

theorem inv_mass {ρ z:ℚ} (rho:0≤ρ) (cap:ℕ) (a:Jet I) (ha:mass ρ a.tail≤z)
    (small:2*invL a.origin⁻¹*z≤1):mass ρ (invJet cap a).tail≤invL a.origin⁻¹*z:=by
  let b:=a.origin⁻¹
  have za:0≤z:=(mass_nonneg rho a.tail).trans ha
  have coef:2*|b| *mass ρ a.tail≤1:=by
    apply le_trans _ small
    have h:=mul_le_mul (abs_le_invL b) ha (mass_nonneg rho _) (by have e:=invL_one b;linarith)
    nlinarith only [h]
  have bound:=(mass_trim rho cap _).trans (geo_mass rho b a.tail coef cap)
  apply bound.trans
  have cost:2*|b|^2≤invL b:=by unfold invL;nlinarith [abs_nonneg b]
  exact mul_le_mul cost ha (mass_nonneg rho _) (by have e:=invL_one b;linarith)

end Paper7.GlobalTaylor
#print axioms Paper7.GlobalTaylor.geo_mass
#print axioms Paper7.GlobalTaylor.inv_mass
