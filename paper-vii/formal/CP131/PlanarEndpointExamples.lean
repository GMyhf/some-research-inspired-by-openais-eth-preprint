import CP131.PlanarOddEndpoint

/-! Three live finite tables exercise the actual matrix constructor with
zero, one, and three endpoint paths. The finite evaluation is performed
on the exact source tables after using the proved witness bijection. -/
namespace Paper7.DegreeThreeHamiltonian.PlanarOddEndpoint.Examples

open scoped BigOperators

def enumerated {n m : ℕ} (T : ExactTable n m) : ℕ :=
  (Finset.univ.filter (fun x : Fin n → Bool =>
    ∀ c : Fin m, (∑ j : Fin 3, (x (T.owner c j)).toNat) = 1)).card

theorem enumerated_eq {n m : ℕ} (T : ExactTable n m) : Nat.card T.Models = enumerated T := by
  unfold ExactTable.Models ExactTable.Holds enumerated
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]

def unsatisfiable : Compiler.Input := ⟨1, 1, ⟨fun _ _ => 0⟩⟩
def unique : Compiler.Input := ⟨2, 1, ⟨fun _ j => if j = 2 then 1 else 0⟩⟩
def three : Compiler.Input := ⟨3, 1, ⟨fun _ j => j⟩⟩

theorem unsatisfiable_live : unsatisfiable.T.Live := by
  change ∀ v : Fin 1, ∃ _ : Fin 1, ∃ _ : Fin 3, (0 : Fin 1) = v
  exact fun v => ⟨0, 0, Subsingleton.elim _ v⟩
theorem unique_live : unique.T.Live := by
  change ∀ v : Fin 2, ∃ _ : Fin 1, ∃ j : Fin 3, (if j = 2 then 1 else 0) = v
  intro v
  fin_cases v
  · exact ⟨0, 0, rfl⟩
  · exact ⟨0, 2, rfl⟩
theorem three_live : three.T.Live := by
  change ∀ v : Fin 3, ∃ _ : Fin 1, ∃ j : Fin 3, j = v
  exact fun v => ⟨0, v, rfl⟩

theorem zero_paths : OddCore.count (query unsatisfiable) = 0 := by
  change endpointCount (query unsatisfiable) = 0
  rw [table_count _ unsatisfiable_live (by decide), enumerated_eq]
  decide

theorem one_path : OddCore.count (query unique) = 1 := by
  change endpointCount (query unique) = 1
  rw [table_count _ unique_live (by decide), enumerated_eq]
  decide

theorem three_paths : OddCore.count (query three) = 3 := by
  change endpointCount (query three) = 3
  rw [table_count _ three_live (by decide), enumerated_eq]
  decide

theorem three_planar_regular : Shape (query three) := (table _ three_live (by decide)).1

open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages NativeValueOracle
open NativeDfsControl.Files

/-- A genuinely clocked verifier with zero supplied witness bits gives either constant count. -/
theorem constant_sharp (b : Bool) : SharpP (fun _ : Input => b.toNat) := by
  let width : Input → ℕ := fun _ => 0
  let accept : NativeValueOracle.Padding.Var width → Bool := fun _ => b
  obtain ⟨g, inClass, counts⟩ := NativeValueOracle.Padding.ordinary Fields.bits width
    (constant Fields.bits []) accept (constant _ [b])
  have tally : Nat.card {y : Fin 0 → Bool // b = true} = b.toNat := by
    cases b
    · letI : IsEmpty {y : Fin 0 → Bool // false = true} := ⟨fun y => Bool.noConfusion y.property⟩
      exact Nat.card_of_isEmpty
    · letI : Subsingleton (Fin 0 → Bool) := ⟨fun _ _ => funext fun i => Fin.elim0 i⟩
      exact Nat.card_of_subsingleton (α := {y : Fin 0 → Bool // true = true}) ⟨fun _ => false, rfl⟩
  have equal : g = (fun _ : Input => b.toNat) := by
    funext x
    have h := counts x
    rw [Fields.word_bits] at h
    exact h.trans tally
  exact equal ▸ inClass

theorem constant_replies (b : Bool) :
    ∃ a : Input → Query, Prints Fields.bits (fun x => (a x).raw) ∧
      (∀ x, (a x).value = 2 * b.toNat + 1) ∧
      Prints (fun x => Fields.natField (a x).value) (fun _ => Fields.natField b.toNat) := by
  obtain ⟨a, emit, _, yes, readback⟩ := original (constant_sharp b)
  exact ⟨a, emit, fun x => (yes x).2.1, readback⟩

theorem zero_reply :
    ∃ a : Input → Query, Prints Fields.bits (fun x => (a x).raw) ∧
      (∀ x, (a x).value = 1) ∧
      Prints (fun x => Fields.natField (a x).value) (fun _ => Fields.natField 0) :=
  constant_replies false

theorem one_reply :
    ∃ a : Input → Query, Prints Fields.bits (fun x => (a x).raw) ∧
      (∀ x, (a x).value = 3) ∧
      Prints (fun x => Fields.natField (a x).value) (fun _ => Fields.natField 1) :=
  constant_replies true

end Paper7.DegreeThreeHamiltonian.PlanarOddEndpoint.Examples

#print axioms Paper7.DegreeThreeHamiltonian.PlanarOddEndpoint.Examples.enumerated
#print axioms Paper7.DegreeThreeHamiltonian.PlanarOddEndpoint.Examples.enumerated_eq
#print axioms Paper7.DegreeThreeHamiltonian.PlanarOddEndpoint.Examples.unsatisfiable
#print axioms Paper7.DegreeThreeHamiltonian.PlanarOddEndpoint.Examples.unique
#print axioms Paper7.DegreeThreeHamiltonian.PlanarOddEndpoint.Examples.three
#print axioms Paper7.DegreeThreeHamiltonian.PlanarOddEndpoint.Examples.unsatisfiable_live
#print axioms Paper7.DegreeThreeHamiltonian.PlanarOddEndpoint.Examples.unique_live
#print axioms Paper7.DegreeThreeHamiltonian.PlanarOddEndpoint.Examples.three_live
#print axioms Paper7.DegreeThreeHamiltonian.PlanarOddEndpoint.Examples.zero_paths
#print axioms Paper7.DegreeThreeHamiltonian.PlanarOddEndpoint.Examples.one_path
#print axioms Paper7.DegreeThreeHamiltonian.PlanarOddEndpoint.Examples.three_paths
#print axioms Paper7.DegreeThreeHamiltonian.PlanarOddEndpoint.Examples.three_planar_regular
#print axioms Paper7.DegreeThreeHamiltonian.PlanarOddEndpoint.Examples.constant_sharp
#print axioms Paper7.DegreeThreeHamiltonian.PlanarOddEndpoint.Examples.constant_replies
#print axioms Paper7.DegreeThreeHamiltonian.PlanarOddEndpoint.Examples.zero_reply
#print axioms Paper7.DegreeThreeHamiltonian.PlanarOddEndpoint.Examples.one_reply
