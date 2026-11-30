import Paper7.CircuitReductionWilliamsSpeed

namespace Paper7.CircuitLanguages.Preparation.CountCompiler.ExactWidth
open CircuitEncoding ReductionLanguages Filter

theorem all_size_speed (G:RawCircuits):
    ∃D:Decider,∃α:ℝ,0<α ∧ ∀ᶠw:ℕ in atTop,∀c:Circuit (Fin w),
      ((Code.write c).length:ℝ)≤(2:ℝ)^(α*w)→
      ∃t:ℕ,(t:ℝ)≤(2:ℝ)^((w:ℝ)/2) ∧ let z:=WordSimulation.MultiTape.run D.machine (D.initial (Fields.word (Code.write c))) t
      D.stopped z ∧ (z.register D.accept=true↔∃y:Fin w→Bool,c.eval y=true):=by
  obtain ⟨D,K,d,f,small,solve⟩:=G
  let α:ℝ:=1/(8*((d:ℝ)+1))
  have ap:0<α:=by dsimp [α];positivity
  have slope:α*d≤1/8:=by
    dsimp [α];have dd:=Nat.cast_nonneg (α:=ℝ) d
    field_simp;linarith
  refine ⟨D,α,ap,?_⟩
  filter_upwards [small.bound (by norm_num : (0:ℝ)<1/8),eventually_ge_atTop (8*(K+d+1))] with w fw high
  simp only [Real.norm_eq_abs,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) _)] at fw
  intro c sz
  let S:=(Code.write c).length
  have wr:(8:ℝ)*((K:ℝ)+d+1)≤w:=by exact_mod_cast high
  have room:(1:ℝ)≤2^(α*w):=Real.one_le_rpow (by norm_num) (by positivity)
  have wire:(S:ℝ)+1≤2*2^(α*w):=by change (S:ℝ)≤_ at sz;linarith
  have ff:(f w:ℝ)≤w/8:=by change (f w:ℝ)≤(1/8)*(w:ℝ) at fw;linarith
  have gates:(α*(w:ℝ))*d≤(w:ℝ)/8:=by have h:=mul_le_mul_of_nonneg_right slope (Nat.cast_nonneg (α:=ℝ) w);nlinarith
  obtain ⟨t,clock,done_⟩:=solve w c
  refine ⟨t,?_,done_⟩
  have ka:(K:ℝ)≤2^(K:ℝ):=by rw [Real.rpow_natCast];exact_mod_cast (show K<2^K from Nat.lt_two_pow_self).le
  have norm:((2:ℝ)*2^(α*w))^d=(2:ℝ)^(d:ℝ)*2^((α*w)*d):=by
    rw [mul_pow,←Real.rpow_natCast (2:ℝ) d,←Real.rpow_natCast ((2:ℝ)^(α*w)) d,←Real.rpow_mul (by norm_num)]
  calc
    (t:ℝ)≤(K:ℝ)*((S:ℝ)+1)^d*2^(f w:ℝ):=by rw [Real.rpow_natCast];exact_mod_cast clock
    _≤(2:ℝ)^(K:ℝ)*((2:ℝ)*2^(α*w))^d*2^(f w:ℝ):=by
      exact mul_le_mul_of_nonneg_right (mul_le_mul ka (pow_le_pow_left₀ (by positivity) wire d) (by positivity) (by positivity)) (by positivity)
    _=(2:ℝ)^((K:ℝ)+d+(α*w)*d+f w):=by rw [norm,←mul_assoc,←Real.rpow_add (by norm_num : 0<(2:ℝ)),←Real.rpow_add (by norm_num : 0<(2:ℝ)),←Real.rpow_add (by norm_num : 0<(2:ℝ))]
    _≤(2:ℝ)^((w:ℝ)/2):=by apply Real.rpow_le_rpow_of_exponent_le (by norm_num);linarith

end Paper7.CircuitLanguages.Preparation.CountCompiler.ExactWidth
#print axioms Paper7.CircuitLanguages.Preparation.CountCompiler.ExactWidth.all_size_speed

