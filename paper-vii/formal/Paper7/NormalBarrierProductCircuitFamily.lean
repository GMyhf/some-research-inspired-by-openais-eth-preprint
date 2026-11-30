import Paper7.NormalBarrierProductCircuit

/-! Every adversary in the NB4b product distribution has an explicit
uniformly described NAND program on the original ordered witness bits. -/

namespace Paper7.NormalBarrier.ProductCircuit

open BooleanExpressions SharedCircuit Minimax FieldProbe
open scoped BigOperators

def family (order : Coords m b r ≃ Fin w) (a : Family (Word b) m) (tail : Word r) :
    Expr (Fin w) :=
  .and (all (List.ofFn (fun j =>
    table (fun i => order (.inl (j,i))) (a j).val)))
    (minterm (fun i => order (.inr i)) tail)

/-- Includes the tail point chosen in the actual hard input law. -/
theorem family_value (order : Coords m b r ≃ Fin w) (a : Family (Word b) m)
    (tail : Word r) (x : Word w) :
    (family order a tail).eval x = true ↔ familyTable a tail (chunk order x) ≠ 0 := by
  have whole :
      (all (List.ofFn (fun j : Fin m => table (fun i => order (.inl (j,i))) (a j).val))).eval x = true ↔
      ∀ j, (a j).val (fun i => x (order (.inl (j,i)))) ≠ 0 := by
    rw [all_eval]
    constructor
    · intro h j
      exact (table_value _ _ _).mp (h _ (List.mem_ofFn.mpr ⟨j,rfl⟩))
    · intro h E hE
      obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hE
      exact (table_value _ _ _).mpr (h j)
  simp only [family, Expr.eval, Bool.and_eq_true, whole, minterm_value]
  change ((∀ j, (a j).val (fun i => x (order (.inl (j,i)))) ≠ 0) ∧
    (fun i => x (order (.inr i))) = tail) ↔
    ((∏ j, (a j).val (fun i => x (order (.inl (j,i))))) *
      (if (fun i => x (order (.inr i))) = tail then 1 else 0)) ≠ 0
  by_cases ht : (fun i => x (order (.inr i))) = tail <;> simp [ht, Finset.prod_ne_zero_iff]

def blockBudget (b : ℕ) := 2^b*(4*b+4)+3

theorem family_cost (order : Coords m b r ≃ Fin w) (a : Family (Word b) m) (tail : Word r) :
    (family order a tail).charge ≤ m*blockBudget b + 4*r + 4 := by
  let rows := List.ofFn (fun j : Fin m => table (fun i => order (.inl (j,i))) (a j).val)
  have cost := sum_cost rows Expr.charge (2^b*(4*b+4)+1) (by
    intro E hE
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hE
    exact dense_cost _ _)
  have n : rows.length = m := List.length_ofFn
  have tailCost := minterm_cost (fun i => order (.inr i)) tail
  change (all rows).charge + (minterm (fun i => order (.inr i)) tail).charge + 2 ≤ _
  rw [all_charge,n]
  rw [n] at cost
  have budget : m*blockBudget b = m*(2^b*(4*b+4)+1)+2*m := by unfold blockBudget; ring
  rw [budget]
  omega

def emitted (E : Expr (Fin w)) := IndexedNand.build E (.empty : Program (BoolGate (Fin w)) 0)

theorem emitted_correct (E : Expr (Fin w)) (x : Word w) :
    (emitted E).body.run (BoolGate.interpret x) (emitted E).output = E.eval x := by
  change (IndexedNand.native (emitted E)).body.run (BoolGate.interpret x)
    (IndexedNand.native (emitted E)).output = _
  rw [emitted,IndexedNand.certified]
  exact (build_correct E .empty x).2

/-- Size, compiler visits, and semantics refer to the same generated program. -/
theorem family_program (order : Coords m b r ≃ Fin w) (a : Family (Word b) m) (tail : Word r) :
    let p := emitted (family order a tail)
    p.length ≤ m*blockBudget b + 4*r + 4 ∧ p.visits ≤ p.length ∧
    ∀ x, p.body.run (BoolGate.interpret x) p.output = true ↔ familyTable a tail (chunk order x) ≠ 0 := by
  let E := family order a tail
  have visits := IndexedNand.work E (.empty : Program (BoolGate (Fin w)) 0)
  have length := (emitted E).size_eq
  change (emitted E).span = E.charge ∧ (emitted E).visits ≤ E.charge at visits
  have cost := family_cost order a tail
  change E.charge ≤ _ at cost
  have len : (emitted E).length = E.charge := by
    calc
      (emitted E).length = 0 + (emitted E).span := length
      _ = E.charge := (Nat.zero_add _).trans visits.1
  refine ⟨len.le.trans cost, visits.2.trans_eq len.symm, fun x => ?_⟩
  rw [emitted_correct]
  exact family_value _ _ _ _

/-- At fixed field extension degree the coefficient of w is fixed. -/
theorem linear_size (w b : ℕ) (a : Family (Word b) (w/b)) (tail : Word (w%b)) :
    (emitted (family (coordinateOrder w b) a tail)).length ≤ w*(blockBudget b + 4) + 4 := by
  obtain ⟨cost,_,_⟩ := family_program (coordinateOrder w b) a tail
  have blocks := Nat.mul_le_mul_right (blockBudget b) (Nat.div_le_self w b)
  have tailSize := Nat.mod_le w b
  rw [Nat.mul_add,Nat.mul_comm w 4]
  omega

/-- Number of input-table bit lookups needed to prepare all block DNFs
with the concrete complete address enumerator. -/
theorem table_lookups (m b : ℕ) :
    (List.ofFn (fun _ : Fin m => (words b).length)).sum = m*2^b := by
  simp [words_length,List.ofFn_const,List.sum_replicate]

end Paper7.NormalBarrier.ProductCircuit

#print axioms Paper7.NormalBarrier.ProductCircuit.family_value
#print axioms Paper7.NormalBarrier.ProductCircuit.family_program
#print axioms Paper7.NormalBarrier.ProductCircuit.linear_size
#print axioms Paper7.NormalBarrier.ProductCircuit.table_lookups
