import Paper7.PermissionBarePhysicalArithmetic

/-! A finite trial-divisor predicate is itself a public ordinary
formula. It tests all original candidates, including 0, 1 and 2. -/
namespace Paper7.NativePrimeTrialFormula
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Public PermissionBarePhysicalField

def primeTest (q:Term k):Test k:=.both (less (.constant 1) q)
  (.neg (.some_ q (.both (less (.constant 1) index) (divMod true q.up index (.constant 0)))))

theorem prime_ (q:Term k) (v:Fin k→ℕ):(primeTest q).holds v↔(q.eval v).Prime:=by
  change (less (.constant 1) q).holds v ∧
    (¬∃d<q.eval v,(less (.constant 1) index).holds (extend v d) ∧
      (divMod true q.up index (.constant 0)).holds (extend v d)) ↔ _
  rw [less_,Nat.prime_def_lt']
  constructor
  · rintro ⟨two,no⟩
    refine ⟨by change 1<q.eval v at two;omega,?_⟩
    intro d lower upper divides
    apply no
    refine ⟨d,upper,?_,?_⟩
    · rw [less_,index_value];change 1<d;omega
    · rw [divMod_ok true _ _ _ (extend v d) (by rw [index_value];omega),Term.lifted,index_value]
      exact (Nat.mod_eq_zero_of_dvd divides).symm
  · rintro ⟨two,none_⟩
    refine ⟨by change 1<q.eval v;omega,?_⟩
    rintro ⟨d,upper,lower,zero⟩
    rw [less_,index_value] at lower
    change 1<d at lower
    rw [divMod_ok true _ _ _ (extend v d) (by rw [index_value];omega),Term.lifted,index_value] at zero
    exact none_ d (by omega) upper (Nat.dvd_of_mod_eq_zero zero.symm)

def oddTest (q:Term k):Test k:=.both (primeTest q) (.neg (.eq q (.constant 2)))
theorem odd_ (q:Term k) (v:Fin k→ℕ):(oddTest q).holds v↔(q.eval v).Prime ∧ q.eval v≠2:=by
  change (primeTest q).holds v ∧ q.eval v≠2↔_
  rw [prime_]

end Paper7.NativePrimeTrialFormula
#print axioms Paper7.NativePrimeTrialFormula.odd_
