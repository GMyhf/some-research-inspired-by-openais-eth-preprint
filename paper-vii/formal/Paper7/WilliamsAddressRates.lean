import Paper7.WilliamsSolverRates

/-! Time is measured against the length of the original instance. A local clause
address may contain any fixed finite number of full time and position fields. -/
namespace Paper7.CircuitWilliams
open CircuitEncoding CircuitLanguages CircuitLanguages.Preparation.CountCompiler.ExactWidth ReductionLanguages Filter

def BadRun (D:Decider) (b:Board (Fin w) (Signal a)) (c:Circuit (Fin a)) (cap:ℝ):Prop:=
  ∃t:ℕ,(t:ℝ)≤cap ∧ let z:=WordSimulation.MultiTape.run D.machine (D.initial (Fields.word (Code.write (bad b c)))) t
    D.stopped z ∧ (z.register D.accept=false↔∀x,satisfied b c x)

theorem addresses (K:ℕ) (ρ:ℝ) (pos:0<ρ):
    ∃δ:ℝ,0<δ ∧ ∀n≥1,∀w:ℕ,w≤K*(n+1)→δ*w≤ρ*n:=by
  let δ:=ρ/(2*((K:ℝ)+1))
  refine ⟨δ,by dsimp [δ];positivity,?_⟩
  intro n high w bound
  have h:(w:ℝ)≤(K:ℝ)*(n+1):=by exact_mod_cast bound
  have at_:1≤(n:ℝ):=by exact_mod_cast high
  have k0:0≤(K:ℝ):=Nat.cast_nonneg _
  have gap:(w:ℝ)≤2*((K:ℝ)+1)*n:=by nlinarith [mul_nonneg k0 (sub_nonneg.mpr at_)]
  change ρ/(2*((K:ℝ)+1))*w≤ρ*n
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left gap pos.le]

theorem fixed_address_run (G:PolynomialCircuits) (k:ℕ):
    ∃D:Decider,∀K:ℕ,∀ρ:ℝ,0<ρ→∀ᶠn:ℕ in atTop,∀w:ℕ,n≤w→w≤K*(n+1)→
    ∀(a:ℕ)(b:Board (Fin w) (Signal a))(c:Circuit (Fin a)),length_ w (b.gates+3*c.gates+5)≤w^k→
    BadRun D b c (2^(ρ*n)):=by
  obtain ⟨D,all_⟩:=polynomial_rates G k;refine ⟨D,?_⟩;intro K ρ pos
  obtain ⟨δ,small,pay⟩:=addresses K ρ pos
  obtain ⟨N,limit⟩:=eventually_atTop.mp (all_ δ small)
  filter_upwards [eventually_ge_atTop N,eventually_ge_atTop 1] with n high one
  intro w lower upper a b c fit
  obtain ⟨t,fee,stop,ok⟩:=limit w (high.trans lower) (bad b c) ((encoded b c).le.trans fit)
  exact ⟨t,fee.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (pay n one w upper)),stop,reject b c t ok⟩

theorem exponential_address_run (G:RawCircuits):
    ∃D:Decider,∀K:ℕ,∀ρ:ℝ,0<ρ→∃α:ℝ,0<α ∧ ∀ᶠn:ℕ in atTop,∀w:ℕ,n≤w→w≤K*(n+1)→
    ∀(a:ℕ)(b:Board (Fin w) (Signal a))(c:Circuit (Fin a)),(length_ w (b.gates+3*c.gates+5):ℝ)≤2^(α*n)→
    BadRun D b c (2^(ρ*n)):=by
  obtain ⟨D,all_⟩:=all_rates G;refine ⟨D,?_⟩;intro K ρ pos
  obtain ⟨δ,small,pay⟩:=addresses K ρ pos
  obtain ⟨α,ap,limit_⟩:=all_ δ small;obtain ⟨N,limit⟩:=eventually_atTop.mp limit_
  refine ⟨α,ap,?_⟩;filter_upwards [eventually_ge_atTop N,eventually_ge_atTop 1] with n high one
  intro w lower upper a b c fit
  have size_:((Code.write (bad b c)).length:ℝ)≤(2:ℝ)^(α*w):=by
    rw [show (Code.write (bad b c)).length=length_ w (b.gates+3*c.gates+5) from encoded b c]
    apply fit.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) _)
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr lower) ap.le
  obtain ⟨t,fee,stop,ok⟩:=limit w (high.trans lower) (bad b c) size_
  exact ⟨t,fee.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (pay n one w upper)),stop,reject b c t ok⟩
end Paper7.CircuitWilliams
#print axioms Paper7.CircuitWilliams.fixed_address_run
#print axioms Paper7.CircuitWilliams.exponential_address_run
