import Paper7.CircuitWilliamsBadClause

/-! The original per-size or all-size SAT machines really check the
universal signed-clause condition on the same C1 encoding. Quantifiers
over the fixed ordinary machine precede every local reader and witness. -/
namespace Paper7.CircuitWilliams
open CircuitEncoding CircuitLanguages.Preparation.CountCompiler.ExactWidth ReductionLanguages Filter
open CircuitLanguages CircuitLanguages.Preparation

def length_ (w g:ℕ):ℕ:=g*(6+2*Code.width w g)+4*Code.width w g+1

theorem reject {D:Decider} (b:Board (Fin w) (Signal a)) (c:Circuit (Fin a)) (t:ℕ)
    (accepted:let z:=WordSimulation.MultiTape.run D.machine (D.initial (Fields.word (Code.write (bad b c)))) t
      z.register D.accept=true↔∃x:Fin w→Bool,(bad b c).eval x=true):
    let z:=WordSimulation.MultiTape.run D.machine (D.initial (Fields.word (Code.write (bad b c)))) t
    z.register D.accept=false↔∀x,satisfied b c x:=by
  dsimp only at accepted ⊢
  rw [Bool.eq_false_iff];exact (not_congr accepted).trans (unsat_iff b c)

theorem fixed_file (G:PolynomialCircuits) (k:ℕ):∃D:Decider,∀ᶠw:ℕ in atTop,
    ∀(a:ℕ) (b:Board (Fin w) (Signal a)) (c:Circuit (Fin a)),length_ w (b.gates+3*c.gates+5)≤w^k→
      ∃t:ℕ,(t:ℝ)≤(2:ℝ)^((w:ℝ)/2) ∧ let z:=WordSimulation.MultiTape.run D.machine (D.initial (Fields.word (Code.write (bad b c)))) t
        D.stopped z ∧ (z.register D.accept=false↔∀x,satisfied b c x):=by
  obtain ⟨D,fast⟩:=half_polynomial G k
  refine ⟨D,?_⟩;filter_upwards [fast] with w h
  intro a b c bound
  obtain ⟨t,fee,stop,ok⟩:=h (bad b c) ((encoded b c).le.trans bound)
  exact ⟨t,fee,stop,reject b c t ok⟩

theorem exponential_file (G:RawCircuits):∃D:Decider,∃α:ℝ,0<α ∧ ∀ᶠw:ℕ in atTop,
    ∀(a:ℕ) (b:Board (Fin w) (Signal a)) (c:Circuit (Fin a)),
      (length_ w (b.gates+3*c.gates+5):ℝ)≤(2:ℝ)^(α*w)→
      ∃t:ℕ,(t:ℝ)≤(2:ℝ)^((w:ℝ)/2) ∧ let z:=WordSimulation.MultiTape.run D.machine (D.initial (Fields.word (Code.write (bad b c)))) t
        D.stopped z ∧ (z.register D.accept=false↔∀x,satisfied b c x):=by
  obtain ⟨D,α,pos,fast⟩:=all_size_speed G
  refine ⟨D,α,pos,?_⟩;filter_upwards [fast] with w h
  intro a b c bound
  have width_:(Code.write (bad b c)).length=length_ w (b.gates+3*c.gates+5):=encoded b c
  obtain ⟨t,fee,stop,ok⟩:=h (bad b c) (by rwa [width_])
  exact ⟨t,fee,stop,reject b c t ok⟩

end Paper7.CircuitWilliams
#print axioms Paper7.CircuitWilliams.fixed_file
#print axioms Paper7.CircuitWilliams.exponential_file
