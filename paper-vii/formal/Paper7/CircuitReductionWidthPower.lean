import Paper7.CircuitLanguageExactWidthRawEquivalence
import Paper7.ReductionPowerBudgets

namespace Paper7.CircuitLanguages.Preparation.CountCompiler.ExactWidth.WidthPower
open ReductionLanguages Filter Asymptotics

noncomputable def exponent (k:ℕ):ℝ:=1/(2*((k:ℝ)+1))
noncomputable def ticks (A w:ℕ):ℕ:=⌈((A:ℝ)+1)*(Real.sqrt (w:ℝ)+1)⌉₊

theorem positive (k:ℕ):0<exponent k:=by unfold exponent;positivity
theorem at_most (k:ℕ):exponent k≤1:=by unfold exponent;apply (div_le_iff₀ (by positivity)).mpr;have:=Nat.cast_nonneg (α:=ℝ) k;linarith

theorem rounded (A w:ℕ):((A:ℝ)+1)*(Real.sqrt (w:ℝ)+1)≤(ticks A w:ℝ):=Nat.le_ceil _
theorem sublinear (A:ℕ):Sublinear (ticks A):=by
  let a:ℝ:=(A:ℝ)+1
  have small:=((ReductionSavings.sqrt_small.const_mul_left a).add (ReductionCalls.constant_small (a+1)))
  apply nonnegative_part small (Eventually.of_forall (fun n=>Nat.cast_nonneg (ticks A n)))
  apply Eventually.of_forall;intro n
  have ceil_:((ticks A n):ℝ)<a*(Real.sqrt n+1)+1:=Nat.ceil_lt_add_one (by positivity)
  change (ticks A n:ℝ)≤a*Real.sqrt n+(a+1);nlinarith

theorem measured (A k w n:ℕ) (room:n≤A*(w+1)^k): (n:ℝ)^exponent k≤(ticks A w:ℝ):=by
  let X:ℝ:=(w:ℝ)+1;let Y:ℝ:=(A:ℝ)+1;let e:=exponent k
  have x:1≤X:=by dsimp [X];have:=Nat.cast_nonneg (α:=ℝ) w;linarith
  have y:1≤Y:=by dsimp [Y];have:=Nat.cast_nonneg (α:=ℝ) A;linarith
  have left_:(n:ℝ)≤(A:ℝ)*X^k:=by dsimp [X];exact_mod_cast room
  have big:(n:ℝ)≤Y*X^(k+1):=left_.trans (mul_le_mul (by dsimp [Y];linarith) (pow_le_pow_right₀ x (by omega)) (by positivity) (zero_le_one.trans y))
  have scale:((k+1:ℕ):ℝ)*e=1/2:=by dsimp [e,exponent];push_cast;field_simp
  have root_:Real.sqrt X≤Real.sqrt (w:ℝ)+1:=by
    apply Real.sqrt_le_iff.mpr;constructor
    · positivity
    · have sq:=Real.sq_sqrt (Nat.cast_nonneg (α:=ℝ) w);have nn:=Real.sqrt_nonneg (w:ℝ);dsimp [X];nlinarith
  calc
    (n:ℝ)^e≤(Y*X^(k+1))^e:=Real.rpow_le_rpow (Nat.cast_nonneg _) big (positive k).le
    _=Y^e*Real.sqrt X:=by rw [Real.mul_rpow (by linarith) (by positivity),←Real.rpow_natCast X,←Real.rpow_mul (by linarith),scale,Real.sqrt_eq_rpow]
    _≤Y*(Real.sqrt (w:ℝ)+1):=mul_le_mul (by simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le y (at_most k)) root_ (Real.sqrt_nonneg _) (zero_le_one.trans y)
    _≤_:=rounded A w

theorem all_lengths (T:ℕ→ℕ) (e C:ℝ) (upper:∀ᶠn:ℕ in atTop,(T n:ℝ)≤C*(2:ℝ)^((n:ℝ)^e)):
    ∃K:ℕ,∀n:ℕ,(T n:ℝ)≤(K:ℝ)*(2:ℝ)^((n:ℝ)^e):=by
  obtain ⟨cut,after⟩:=eventually_atTop.mp upper
  let B:ℕ:=(Finset.range cut).sup T
  let K:=⌈C⌉₊+B+1
  have cap:C≤(K:ℝ):=by
    have wide:⌈C⌉₊≤K:=by dsimp [K];omega
    exact (Nat.le_ceil C).trans (by exact_mod_cast wide)
  refine ⟨K,fun n=>?_⟩
  by_cases early:n<cut
  · have old:T n≤B:=Finset.le_sup (f:=T) (Finset.mem_range.mpr early)
    have large:T n≤K:=by dsimp [K];omega
    have one:1≤(2:ℝ)^((n:ℝ)^e):=Real.one_le_rpow (by norm_num) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    exact (show (T n:ℝ)≤(K:ℝ) by exact_mod_cast large).trans (le_mul_of_one_le_right (by positivity) one)
  · exact (after n (by omega)).trans (mul_le_mul_of_nonneg_right cap (by positivity))

theorem bounded_machine (L:Language) (H:Strong L) (A k:ℕ):
    ∃D:Decider,∃K:ℕ,∀(w:ℕ) (x:Input),x.1≤A*(w+1)^k→Decision D x (L x) (K*2^(ticks A w)):=by
  obtain ⟨D,T,C,run_,_,upper⟩:=H (exponent k) (positive k)
  obtain ⟨K,cap⟩:=all_lengths T (exponent k) C upper
  refine ⟨D,K,?_⟩;intro w x fits
  obtain ⟨t,small,done_⟩:=run_ x
  have price: (T x.1:ℝ)≤(K:ℝ)*(2:ℝ)^(ticks A w):=(cap x.1).trans (mul_le_mul_of_nonneg_left
    (by simpa only [Real.rpow_natCast] using (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤2) (measured A k w x.1 fits))) (by positivity))
  exact ⟨t,small.trans (by exact_mod_cast price),done_⟩

end Paper7.CircuitLanguages.Preparation.CountCompiler.ExactWidth.WidthPower
#print axioms Paper7.CircuitLanguages.Preparation.CountCompiler.ExactWidth.WidthPower.bounded_machine

