import Paper7.HomogeneousCompilation
import Mathlib.Data.Fintype.EquivFin

namespace Paper7.CircuitFamily

open scoped BigOperators
open TreeDescent HomogeneousCompilation

variable {R S : Type*} {I O J : Type}

def bundle : (n : ℕ) → (Fin n → Circuit R I O) → Circuit R I (Fin n × O)
  | 0, _ => .wiring fun z => z.1.elim0
  | n+1, f => .seq (.par (f 0) (bundle n (fun i => f i.succ)))
      (.wiring fun z => Fin.cases (.inl (.inl z.2))
        (fun i => .inl (.inr (i,z.2))) z.1)

theorem bundle_cost (n : ℕ) (f : Fin n → Circuit R I O) :
    (bundle n f).gates=∑ i, (f i).gates := by
  induction n with
  | zero => simp [bundle,Circuit.gates]
  | succ n ih => simp [bundle,Circuit.gates,ih,Fin.sum_univ_succ]

variable [CommRing R] [CommRing S]

theorem bundle_correct (φ : R →+* S) (n : ℕ) (f : Fin n → Circuit R I O)
    (x : I → S) (i : Fin n) (o : O) :
    (bundle n f).evalMap φ x (i,o)=(f i).evalMap φ x o := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
      refine Fin.cases ?_ (fun j => ?_) i
      · rfl
      · exact ih (fun k => f k.succ) j

noncomputable def parallel [Fintype J] (f : J → Circuit R I O) : Circuit R I (J × O) :=
  .seq (bundle (Fintype.card J) (fun i => f ((Fintype.equivFin J).symm i)))
    (.wiring fun z => .inl (Fintype.equivFin J z.1,z.2))

omit [CommRing R] in
theorem parallel_cost [Fintype J] (f : J → Circuit R I O) :
    (parallel f).gates=∑ j, (f j).gates := by
  simp only [parallel,Circuit.gates,add_zero,bundle_cost]
  exact Equiv.sum_comp (Fintype.equivFin J).symm (fun j => (f j).gates)

theorem parallel_correct [Fintype J] (φ : R →+* S) (f : J → Circuit R I O)
    (x : I → S) (j : J) (o : O) :
    (parallel f).evalMap φ x (j,o)=(f j).evalMap φ x o := by
  simp [parallel,Circuit.evalMap,Wire.evalMap,bundle_correct]

#print axioms bundle_cost
#print axioms bundle_correct
#print axioms parallel_cost
#print axioms parallel_correct

end Paper7.CircuitFamily
