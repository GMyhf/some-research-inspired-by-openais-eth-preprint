import Paper7.CircuitWilliamsSAT

namespace Paper7.CircuitLanguages.Preparation.CountCompiler.ExactWidth
open CircuitEncoding ReductionLanguages Filter

theorem arbitrary_fee (K d k:ℕ) (f:ℕ→ℕ) (small:Sublinear f) (ρ:ℝ) (pos:0<ρ):
    ∀ᶠw:ℕ in atTop,(K*(w^k+1)^d*2^(f w):ℕ)≤(2:ℝ)^(ρ*w):=by
  let t:=fun w:ℕ=>K*(w^k+1)^d*2^(f w)
  have growth:PolyBound (fun n=>K*(n^k+1)^d):=by
    repeat' first | exact PolyBound.identity | apply PolyBound.constant | apply PolyBound.add | apply PolyBound.mul | apply PolyBound.pow
  obtain ⟨A,a,bound⟩:=growth
  have sub:ReductionCalls.Subexponential t:=by
    apply ReductionCalls.polynomial_exponential small ((A:ℝ)+1) a (by have:=Nat.cast_nonneg (α:=ℝ) A;linarith)
      (Eventually.of_forall (fun _=>Nat.cast_nonneg _))
    apply Eventually.of_forall;intro w
    have paid:=Nat.mul_le_mul_right (2^(f w)) ((bound w).trans (Nat.mul_le_mul_right _ (Nat.le_succ A)))
    simpa only [t,Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_pow,Nat.cast_ofNat,Real.rpow_natCast] using (show (t w:ℝ)≤((A+1)*(w+1)^a*2^(f w):ℕ) by exact_mod_cast paid)
  filter_upwards [sub ρ pos] with w h
  change (t w:ℝ)≤_
  linarith

theorem polynomial_rates (G:PolynomialCircuits) (k:ℕ):
    ∃D:Decider,∀ρ:ℝ,0<ρ→∀ᶠw:ℕ in atTop,∀c:Circuit (Fin w),(Code.write c).length≤w^k→
      ∃t:ℕ,(t:ℝ)≤(2:ℝ)^(ρ*w) ∧ let final_:=WordSimulation.MultiTape.run D.machine (D.initial (Fields.word (Code.write c))) t
      D.stopped final_ ∧ (final_.register D.accept=true↔∃y:Fin w→Bool,c.eval y=true):=by
  obtain ⟨D,K,d,f,small,solve⟩:=G k
  refine ⟨D,?_⟩
  intro ρ pos
  filter_upwards [arbitrary_fee K d k f small ρ pos] with w cap
  intro c fit
  obtain ⟨t,clock,done_⟩:=solve w c fit
  have size:=Nat.mul_le_mul_right (2^(f w)) (Nat.mul_le_mul_left K (Nat.pow_le_pow_left (Nat.add_le_add_right fit 1) d))
  exact ⟨t,(show (t:ℝ)≤(K*(w^k+1)^d*2^(f w):ℕ) by exact_mod_cast clock.trans size).trans cap,done_⟩

theorem all_rates (G:RawCircuits):
    ∃D:Decider,∀ρ:ℝ,0<ρ→∃α:ℝ,0<α ∧ ∀ᶠw:ℕ in atTop,∀c:Circuit (Fin w),
      ((Code.write c).length:ℝ)≤(2:ℝ)^(α*w)→
      ∃t:ℕ,(t:ℝ)≤(2:ℝ)^(ρ*w) ∧ let z:=WordSimulation.MultiTape.run D.machine (D.initial (Fields.word (Code.write c))) t
      D.stopped z ∧ (z.register D.accept=true↔∃y:Fin w→Bool,c.eval y=true):=by
  obtain ⟨D,K,d,f,small,solve⟩:=G
  refine ⟨D,?_⟩;intro ρ pos
  let α:ℝ:=ρ/(4*((d:ℝ)+1))
  have ap:0<α:=by dsimp [α];positivity
  have slope:α*d≤ρ/4:=by
    dsimp [α];have dd:=Nat.cast_nonneg (α:=ℝ) d
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ (by positivity : 0<4*((d:ℝ)+1))).mpr
    nlinarith
  refine ⟨α,ap,?_⟩
  obtain ⟨m,hm⟩:=exists_nat_ge (((K:ℝ)+d+1)/(ρ/4))
  filter_upwards [small.bound (by positivity : 0<ρ/4),eventually_ge_atTop m] with w fw high
  simp only [Real.norm_eq_abs,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) _)] at fw
  intro c sz
  let S:=(Code.write c).length
  have wr:(K:ℝ)+d+1≤w*(ρ/4):=(div_le_iff₀ (by positivity)).mp (hm.trans (Nat.cast_le.mpr high))
  have room:(1:ℝ)≤2^(α*w):=Real.one_le_rpow (by norm_num) (by positivity)
  have wire:(S:ℝ)+1≤2*2^(α*w):=by change (S:ℝ)≤_ at sz;linarith
  have ff:(f w:ℝ)≤(ρ/4)*w:=fw
  have gates:(α*(w:ℝ))*d≤(ρ/4)*w:=by have h:=mul_le_mul_of_nonneg_right slope (Nat.cast_nonneg (α:=ℝ) w);nlinarith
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
    _≤(2:ℝ)^(ρ*w):=by apply Real.rpow_le_rpow_of_exponent_le (by norm_num);nlinarith

end Paper7.CircuitLanguages.Preparation.CountCompiler.ExactWidth
#print axioms Paper7.CircuitLanguages.Preparation.CountCompiler.ExactWidth.polynomial_rates
#print axioms Paper7.CircuitLanguages.Preparation.CountCompiler.ExactWidth.all_rates
