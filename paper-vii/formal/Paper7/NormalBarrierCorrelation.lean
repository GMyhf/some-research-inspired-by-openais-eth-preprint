import Paper7.NormalBarrierFourier

/-! Uniformly normalized correlation with a binary bilinear phase.
The sole loss is the reciprocal square root of the cardinality of
the image of the actual binary linear map. -/

noncomputable section
namespace Paper7.NormalBarrier.Fourier
open scoped BigOperators
open QuadraticVerifier
variable {A B:Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

def meanC {D:Type*} [Fintype D] (f:D→ℂ) := (∑x,f x)/(Fintype.card D:ℂ)
def meanR {D:Type*} [Fintype D] (f:D→ℝ) := (∑x,f x)/(Fintype.card D:ℝ)
def second {D:Type*} [Fintype D] (f:D→ℂ) := meanR (fun x => ‖f x‖^2)
def rho (r:ℕ) : ℝ := (Real.sqrt ((2:ℝ)^r))⁻¹

theorem meanR_nonneg {D:Type*} [Fintype D] (f:D→ℝ) (nonneg:∀x,0≤f x) : 0≤meanR f :=
  div_nonneg (Finset.sum_nonneg (fun x _ => nonneg x)) (Nat.cast_nonneg _)
theorem second_nonneg {D:Type*} [Fintype D] (f:D→ℂ) : 0≤second f := meanR_nonneg _ (fun _ => sq_nonneg _)

def pairCorrelation (M:Cube A→ₗ[F]Cube B) (f:Cube A→ℂ) (g:Cube B→ℂ) :=
  meanC (fun p:Cube A×Cube B => (character p.2 (M p.1):ℂ)*f p.1*g p.2)

theorem correlation_numerator (M:Cube A→ₗ[F]Cube B) (f:Cube A→ℂ) (g:Cube B→ℂ) :
    pairCorrelation M f g=(∑x,f x*transform g (M x))/((Fintype.card (Cube A):ℂ)*Fintype.card (Cube B)) := by
  rw [pairCorrelation,meanC,Fintype.sum_prod_type,Fintype.card_prod,Nat.cast_mul]
  congr 1
  apply Finset.sum_congr rfl; intro x _
  rw [transform,Finset.mul_sum]
  apply Finset.sum_congr rfl; intro y _; ring

theorem single_cut (M:Cube A→ₗ[F]Cube B) (f:Cube A→ℂ) (g:Cube B→ℂ) :
    ‖pairCorrelation M f g‖≤rho (rank M)*Real.sqrt (second f*second g) := by
  let X := (Fintype.card (Cube A):ℝ)
  let Y := (Fintype.card (Cube B):ℝ)
  let D := (2:ℝ)^rank M
  let K := (Nat.card (LinearMap.ker M):ℝ)
  let U := ∑x,‖f x‖^2
  let V := ∑y,‖g y‖^2
  let S := ∑x,f x*transform g (M x)
  have xp : 0<X := by dsimp [X]; positivity
  have yp : 0<Y := by dsimp [Y]; positivity
  have dp : 0<D := by dsimp [D]; positivity
  have cardinal : K*D=X := by dsimp [K,D,X]; exact_mod_cast kernel_rank M
  have a := mul_le_mul_of_nonneg_left (raw_correlation M f g) dp.le
  have top : D*‖S‖^2≤(X*Y)*(U*V) := by
    exact a.trans_eq (show D*(U*(K*(Y*V)))=(X*Y)*(U*V) by rw [←cardinal]; ring)
  have normalized : D*‖pairCorrelation M f g‖^2≤second f*second g := by
    rw [correlation_numerator,norm_div,norm_mul,Complex.norm_natCast,Complex.norm_natCast]
    change D*(‖S‖/(X*Y))^2≤(U/X)*(V/Y)
    calc
      _ = (D*‖S‖^2)/(X*Y)^2 := by rw [div_pow,mul_div_assoc]
      _ ≤ ((X*Y)*(U*V))/(X*Y)^2 := div_le_div_of_nonneg_right top (sq_nonneg _)
      _ = _ := by field_simp
  have sq := Real.sqrt_le_sqrt normalized
  rw [Real.sqrt_mul dp.le,Real.sqrt_sq (norm_nonneg _)] at sq
  change ‖pairCorrelation M f g‖≤(Real.sqrt D)⁻¹*_
  exact (le_inv_mul_iff₀ (Real.sqrt_pos.mpr dp)).mpr sq

theorem rho_mono {a b:ℕ} (h:a≤b) : rho b≤rho a := by
  apply (inv_le_inv₀ (Real.sqrt_pos.mpr (by positivity)) (Real.sqrt_pos.mpr (by positivity))).mpr
  exact Real.sqrt_le_sqrt (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) h)

end Paper7.NormalBarrier.Fourier

#print axioms Paper7.NormalBarrier.Fourier.single_cut
