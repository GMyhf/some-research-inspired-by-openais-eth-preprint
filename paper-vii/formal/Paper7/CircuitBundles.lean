import Paper7.HomogeneousCompilation
import Mathlib.Algebra.BigOperators.Fin

namespace Paper7.CircuitBundles

open TreeDescent
open scoped BigOperators

variable {I J : Type} {R S : Type*}

def bundle : (n : ℕ) → (Fin n → Circuit R I J) → Circuit R I (Fin n × J)
  | 0, _ => .wiring (fun v => v.1.elim0)
  | n+1, cs => .seq (.par (cs 0) (bundle n (fun i => cs i.succ)))
      (.wiring fun v => .inl (Fin.cases (.inl v.2) (fun i => .inr (i,v.2)) v.1))

theorem cost (n : ℕ) (cs : Fin n → Circuit R I J) : (bundle n cs).gates=∑ i, (cs i).gates := by
  induction n with
  | zero => simp [bundle,Circuit.gates]
  | succ n ih => simp [bundle,Circuit.gates,Fin.sum_univ_succ,ih]

theorem value [CommRing R] [CommRing S] (f : R →+* S) (n : ℕ)
    (cs : Fin n → Circuit R I J) (x : I → S) (i : Fin n) (j : J) :
    (bundle n cs).evalMap f x (i,j)=(cs i).evalMap f x j := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    refine Fin.cases ?_ (fun a => ?_) i
    · rfl
    · simpa only [bundle,Circuit.evalMap,Wire.evalMap,Fin.cases_succ,Sum.elim_inl,Sum.elim_inr] using
        ih (fun a => cs a.succ) a

#print axioms cost
#print axioms value

end Paper7.CircuitBundles
