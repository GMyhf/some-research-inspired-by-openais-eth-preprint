import Paper7.CircuitReductionPolynomialGoal

namespace Paper7.CircuitLanguages.Preparation.CountCompiler.ExactWidth
open CircuitEncoding ReductionLanguages Filter

theorem geometric_fee (K d k:ℕ) (f:ℕ→ℕ) (small:Sublinear f):
    ∀ᶠw:ℕ in atTop,(K*(w^k+1)^d*2^(f w):ℕ)≤(2:ℝ)^((w:ℝ)/2):=by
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
  filter_upwards [sub (1/2) (by norm_num)] with w h
  have eq:(1/2:ℝ)*w=(w:ℝ)/2:=by ring
  rw [eq] at h
  change (t w:ℝ)≤_
  linarith

theorem half_polynomial (G:PolynomialCircuits) (k:ℕ):
    ∃D:Decider,∀ᶠw:ℕ in atTop,∀c:Circuit (Fin w),(Code.write c).length≤w^k→
      ∃t:ℕ,(t:ℝ)≤(2:ℝ)^((w:ℝ)/2) ∧ let final_:=WordSimulation.MultiTape.run D.machine (D.initial (Fields.word (Code.write c))) t
      D.stopped final_ ∧ (final_.register D.accept=true↔∃y:Fin w→Bool,c.eval y=true):=by
  obtain ⟨D,K,d,f,small,solve⟩:=G k
  refine ⟨D,?_⟩
  filter_upwards [geometric_fee K d k f small] with w cap
  intro c fit
  obtain ⟨t,clock,done_⟩:=solve w c fit
  have size:=Nat.mul_le_mul_right (2^(f w)) (Nat.mul_le_mul_left K (Nat.pow_le_pow_left (Nat.add_le_add_right fit 1) d))
  exact ⟨t,(show (t:ℝ)≤(K*(w^k+1)^d*2^(f w):ℕ) by exact_mod_cast clock.trans size).trans cap,done_⟩

theorem half_saving (w:ℕ):(2:ℝ)^(w:ℝ)/(2:ℝ)^((w:ℝ)/2)=(2:ℝ)^((w:ℝ)/2):=by
  rw [←Real.rpow_sub (by norm_num : 0<(2:ℝ)),show (w:ℝ)-w/2=w/2 by ring]

end Paper7.CircuitLanguages.Preparation.CountCompiler.ExactWidth
#print axioms Paper7.CircuitLanguages.Preparation.CountCompiler.ExactWidth.half_polynomial

