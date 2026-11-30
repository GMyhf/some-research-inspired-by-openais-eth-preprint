import Paper7.CircuitOracleThinExamplesSizes

namespace Paper7.CircuitLanguages.Relativized.Stage.Thin.Examples
open ReductionLanguages Counter Filter

def Quasi (T : ℕ→ℕ):Prop:=∃C : ℝ,0<C ∧ ∀ᶠn : ℕ in atTop,(T n:ℝ)≤(2:ℝ)^(C*(Real.log ((n:ℝ)+2))^2)
theorem quasi_of_square {T : ℕ→ℕ} (K : ℕ) (bound : ∀ᶠn : ℕ in atTop,T n≤2^(K*square n)):Quasi T:=by
  let c:ℝ:=2/(Real.log 2)
  have lg:0<Real.log (2:ℝ):=Real.log_pos (by norm_num)
  have cp:0<c:=div_pos (by norm_num) lg
  refine ⟨((K:ℝ)+1)*c^2,by positivity,?_⟩
  filter_upwards [bound] with n small
  let v:=Real.log ((n:ℝ)+2)
  have n0:0≤(n:ℝ):=Nat.cast_nonneg _
  have low : Real.log 2≤v:=Real.log_le_log (by norm_num) (by linarith)
  have hi : Real.log ((n:ℝ)+1)≤v:=Real.log_le_log (by positivity) (by linarith)
  have step:(height n:ℝ)≤c*v:=by
    change _≤(2/Real.log 2)*v
    rw [div_mul_eq_mul_div,le_div_iff₀ lg];linarith [upper_log n]
  have sq:=pow_le_pow_left₀ (Nat.cast_nonneg _) step 2
  have mul:=mul_le_mul_of_nonneg_left sq (Nat.cast_nonneg K : (0:ℝ)≤K)
  have exponent:((K*square n:ℕ):ℝ)≤((K:ℝ)+1)*c^2*v^2:=by
    simp only [square,Nat.cast_mul,Nat.cast_pow]
    rw [mul_pow] at mul
    nlinarith [mul_nonneg (sq_nonneg c) (sq_nonneg v)]
  calc
    (T n:ℝ)≤(2:ℝ)^(K*square n):=by exact_mod_cast small
    _=(2:ℝ)^((K*square n:ℕ):ℝ):= (Real.rpow_natCast ..).symm
    _≤_:=Real.rpow_le_rpow_of_exponent_le (by norm_num) exponent

theorem query_poly (c : ℕ):PolyBound (fun n=>ThinInput.square n c):=
  (((PolyBound.identity.add (PolyBound.constant c)).add (PolyBound.constant 2)).pow 2)
theorem quasi_clock (H : WidthMachine.Computes square) (m : Payload.Program):
    Quasi (ThinQuery.total H (SquareMachine.lead m none).length m.2.2.2) ∧ Quasi (ThinCount.total H m):=by
  let c:=(SquareMachine.lead m none).length
  obtain ⟨k,d⟩:=ThinQuery.absorbs square_hypotheses H c m.2.2.2
  obtain ⟨j,count⟩:=ThinCount.absorbs square_hypotheses H m
  obtain ⟨a,shape⟩:=square_image (query_poly c)
  have f:PolyBound (ThinCount.Scaling.base m):=(PolyBound.constant (ThinCount.Scaling.factor m)).mul (PolyBound.identity.add (PolyBound.constant 3))
  obtain ⟨b,shape2⟩:=square_image ((query_poly 0).comp f)
  constructor
  · apply quasi_of_square (k*a)
    filter_upwards [d] with n yes
    apply yes.trans (Nat.pow_le_pow_right (by decide : 0<2) ?_)
    exact (Nat.mul_le_mul_left k (shape n)).trans_eq (Nat.mul_assoc ..).symm
  · apply quasi_of_square (j*b)
    filter_upwards [count] with n yes
    apply yes.trans (Nat.pow_le_pow_right (by decide : 0<2) ?_)
    exact (Nat.mul_le_mul_left j (shape2 n)).trans_eq (Nat.mul_assoc ..).symm

end Paper7.CircuitLanguages.Relativized.Stage.Thin.Examples
#print axioms Paper7.CircuitLanguages.Relativized.Stage.Thin.Examples.quasi_clock

