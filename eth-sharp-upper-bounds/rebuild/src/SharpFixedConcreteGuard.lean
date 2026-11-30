import SharpFixedConcretePack
import SharpFixedConcreteNeutral

namespace SharpETH.Fixed.Concrete
open Incidence
variable {n : ℕ} {F : Formula (Fin n)}

def physicalSize (cs : List F) (hd : cs.Nodup) (hc : ∀ C, C∈cs) :=
  (packed [] (actualRows cs hd hc)).length+n

def physicalLeft (cs : List F) (hd : cs.Nodup) (hc : ∀ C, C∈cs) :
    Fin (physicalSize cs hd hc) → Fin ((emittedRows cs).length+n) :=
  appendNeutral (left (actualRows cs hd hc)) n

def physicalRight (cs : List F) (hd : cs.Nodup) (hc : ∀ C, C∈cs) :
    Fin (physicalSize cs hd hc) → Fin ((inventory cs).length+n) :=
  appendNeutral (right (actualRows cs hd hc)) n

theorem physical_guard_left (cs : List F) (hd : cs.Nodup) (hc : ∀ C, C∈cs)
    (k : ℕ) (hk : ∀ C : F, C.val.card≤k) (i : Fin ((emittedRows cs).length+n))
    (a : Fin (physicalSize cs hd hc)→Bool) :
    (localWord (physicalLeft cs hd hc) i a).length ≤ max k 3 := by
  refine Fin.addCases (fun v=>?_) (fun t=>?_) i
  · unfold physicalLeft
    rw [neutral_preserves_old_arity]
    exact emitted_left_physical_degree cs hd hc k hk (orderedId cs hd hc) v _
  · unfold physicalLeft
    rw [neutral_has_unary_arity]
    omega

theorem physical_guard_right (cs : List F) (hd : cs.Nodup) (hc : ∀ C, C∈cs)
    (i : Fin ((inventory cs).length+n)) (a : Fin (physicalSize cs hd hc)→Bool) :
    (localWord (physicalRight cs hd hc) i a).length =
      if i.val < (inventory cs).length then 2 else 1 := by
  refine Fin.addCases (fun v=>?_) (fun t=>?_) i
  · unfold physicalRight
    rw [neutral_preserves_old_arity]
    simpa [v.isLt] using emitted_right_physical_degree cs hd hc (orderedId cs hd hc) v _
  · unfold physicalRight
    rw [neutral_has_unary_arity]
    simp

theorem physical_exact_size (cs : List F) (hd : cs.Nodup) (hc : ∀ C, C∈cs)
    (k : ℕ) (hk : ∀ C : F, C.val.card≤k) :
    physicalSize cs hd hc=2*Fintype.card (Wire F)+n ∧ physicalSize cs hd hc≤4*(k*F.card)+n := by
  unfold physicalSize
  rw [actual_packed_length cs hd hc]
  have h:=old_wire_bound F k hk
  omega

#print axioms physical_guard_left
#print axioms physical_guard_right
#print axioms physical_exact_size
end SharpETH.Fixed.Concrete
