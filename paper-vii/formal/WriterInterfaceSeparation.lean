import NativeBitCopy

namespace CP131.PeakWriter
open Paper7.WordSimulation.MultiTape

/-- A read-only, already-populated interface. It promises a correct
view, not production from a blank slice. -/
def immediate : Machine 0 1 2 :=
  ⟨Vector.replicate _ none⟩

def prepared (n : Nat) : Config 0 1 2 :=
  ⟨Fin.elim0, fun _ => 0, fun _ z _ => n.testBit z.toNat⟩

theorem already_halted (n : Nat) :
    immediate.table[code (Paper7.WordSimulation.MultiTape.read (prepared n))] = none := by
  change (Vector.replicate 4 (none : Option (Action 0 1 2)))[(code (Paper7.WordSimulation.MultiTape.read (prepared n))).val] = none
  simp

/-- Exactly the same finite numerator-bit observation can be exposed by
two actual machines. One explicitly constructs the observation on a
fresh destination from available bits. The other exposes preprovided
numerator bits and takes no transitions at all. This compares two
different input contracts, not two algorithms on identical raw input. -/
theorem two_interfaces (n w : Nat) :
    (∀ j : Nat, j < w →
      (run BitCopy.machine (BitCopy.start n) w).tape 0 (j : Int) 1 =
      (run immediate (prepared n) 0).tape 0 (j : Int) 1) ∧
    immediate.table[code (Paper7.WordSimulation.MultiTape.read (run immediate (prepared n) 0))] = none := by
  constructor
  · intro j hj
    simpa [run, prepared] using (BitCopy.sweep n w).2.2 j hj
  · exact already_halted n

/-- Even the exact nonzero numerator \(2^a\) has equal observed digits
with no time bound on the preprovided route. It is only the fresh-copy
route that takes \(a+1\) steps. -/
theorem nonzero_power_separation (a T : Nat) (peak : 2^T ≤ a+1) :
    (run BitCopy.machine (BitCopy.start (2^a)) (a+1)).tape 0 (a : Int) 1 =
      (run immediate (prepared (2^a)) 0).tape 0 (a : Int) 1 ∧
    2^T ≤ a+1 ∧ 0 < 2^T := by
  refine ⟨(two_interfaces (2^a) (a+1)).1 a (by omega), peak, ?_⟩
  exact Nat.pow_pos (by omega)

#print axioms two_interfaces
#print axioms nonzero_power_separation
end CP131.PeakWriter
