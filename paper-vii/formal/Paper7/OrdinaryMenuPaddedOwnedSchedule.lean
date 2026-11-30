import Paper7.OrdinaryMenuPaddedPhysicalSchedule

/-! The actual ordinal-matched completion of any printed degree-three CNF.
The clause and variable orders are the literal input reader's orders.
No equality with another clone ordering is assumed. -/
noncomputable section
namespace Paper7.OrdinaryMenuCore.Padded.OwnedSchedule
open DefinitionalCNF CNFCloning SourceFormula OrdinaryMenuPublic OrdinaryPermissions
open SourceSeats SourceFilling SourceHost NativeNetwork NativePackets
open PermissionUniversalSchedule SourceUnions
open scoped Classical

variable {X : Type} [Fintype X] [DecidableEq X]

def nodes (F : CNF X) : ℕ := Fintype.card (Nodes F)
def wires (F : CNF X) : ℕ := Fintype.card (Position F × Bool)
def level (F : CNF X) : ℕ := SourceSchedule.level (nodes F) (wires F)
def arity (F : CNF X) : ℕ := SourceSchedule.bits (level F)

omit [DecidableEq X] in
theorem wire_count (F : CNF X) : wires F = 2 * lengthSum F := by
  simp only [wires, Fintype.card_prod, Fintype.card_bool, PhysicalCells.positions,
    Nat.mul_comm]

omit [DecidableEq X] in
theorem level_depth (F : CNF X) :
    level F = PermissionUniversalSchedule.depth (nodes F) (lengthSum F) := by
  unfold level SourceSchedule.level PermissionUniversalSchedule.depth
    PermissionUniversalSchedule.input
  rw [wire_count]

omit [DecidableEq X] in
theorem completed_mass (F : CNF X) (P : ℕ) (positive : 0 < P)
    (noIsolated : nodes F ≤ wires F) (cap : wires F ≤ 19 * P) :
    mass (level F) ≤ 3840 * P := by
  have h := Padded.linear_size (nodes F) (lengthSum F)
  rw [← level_depth, ← wire_count] at h
  omega

omit [DecidableEq X] in
theorem growing_level (F : CNF X) (N : ℕ) (size : N ≤ nodes F) :
    Nat.clog 2 N ≤ level F := by
  apply Nat.clog_mono_right
  change N ≤ 64 * (nodes F + wires F + 2)
  omega

variable (F : CNF X) (names : Order X) (positions : Order (Position F))
local notation "a" => arity F
local notation "L" => level F
local notation "row" => NamedD.oldLabel F names positions a
local notation "col" => NamedD.subdivisionLabel F names positions a

omit [DecidableEq X] in
theorem old_count (r s : SourceSeats.Word a 64) :
    size (NamedD.fullCell F names positions a) (r, s) =
      oldLoad (sideOwner F) row col r s := by
  apply Fintype.card_congr
  exact Equiv.subtypeEquivRight (fun _ => Prod.ext_iff)

theorem capacity (small : ∀ x, occurrences F x ≤ 3)
    (width : ∀ c ∈ F, c.length ≤ 3) (big : SourceSchedule.cutoff 3 ≤ L) :
    ∀ r s, adjust (oldLoad (sideOwner F) row col r s) ≤
      height a (OrdinaryMenu.baselineQuarter a (OrdinaryMenu.batches L a)) := by
  have density := SourceSchedule.density big
  have sparse := SourceSchedule.sparse big
  have card : Fintype.card ((Fin a → Fin 64) × (Fin a → Fin 64)) =
      SourceSchedule.classes L := by
    simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin,
      SourceSchedule.classes, arity, ← pow_add, two_mul]
  have order : 0 < a ∧ 15 * a + 4 ≤ L := by
    unfold SourceSchedule.cutoff at big
    unfold arity SourceSchedule.bits
    omega
  have split : SourceSchedule.height L =
      2 * height a (OrdinaryMenu.baselineQuarter a (OrdinaryMenu.batches L a)) := by
    have exponent : L - 4 - 13 * a = 1 + ((L - (15 * a + 4)) + (2 * a - 1)) := by omega
    change 3 * 2 ^ (L - 4 - 13 * a) * 4 * 2 ^ a =
      2 * ((3 * 2 ^ (L - (15 * a + 4)) * 2 ^ (2 * a - 1)) * 4 * 2 ^ a)
    rw [exponent, pow_add, pow_add]
    ring
  intro r s
  have collision := NamedD.collision F names positions a small width (r, s)
  rw [old_count F names positions r s, card] at collision
  have one := SourceLabels.small_class
    (show 0 < SourceSchedule.classes L by unfold SourceSchedule.classes; positivity)
    collision density sparse
  change 16 * oldLoad (sideOwner F) row col r s < SourceSchedule.height L at one
  rw [split] at one
  unfold adjust
  split <;> omega

omit [DecidableEq X] in
theorem clock {k : ℕ} (sign : Fin k → Bool)
    (scheduled : 2 * lengthSum (Padded.host F sign) = mass L) :
    Nat.clog 2 (Fintype.card (Nodes (Padded.host F sign))) = L := by
  have added : Fintype.card (Nodes (Padded.host F sign)) = nodes F + 2 * k := by
    simp only [Nodes, Fintype.card_sum, Fintype.card_fin, Padded.rows, nodes]
    omega
  have balance : Fintype.card (Nodes (Padded.host F sign)) + wires F = mass L + nodes F := by
    rw [Padded.literal_count] at scheduled
    rw [wire_count]
    omega
  exact SourceSchedule.original_size (nodes F) (wires F) _ balance

theorem completion_schedule {k : ℕ}
    (name : Fin k ≃ Additional (h := OrdinaryMenu.batches L a) F row col)
    (small : ∀ x, occurrences F x ≤ 3) (width : ∀ c ∈ F, c.length ≤ 3)
    (big : SourceSchedule.cutoff 3 ≤ L) :
    2 * lengthSum (Padded.host F (fixed F row col name)) = mass L := by
  have order : 0 < a ∧ 15 * a + 4 ≤ L := by
    unfold SourceSchedule.cutoff at big
    unfold arity SourceSchedule.bits
    omega
  exact Padded.public_schedule F row col (fun _ _ => 0) positions order.1 order.2
    (capacity F names positions small width big) name

theorem completion_clock {k : ℕ}
    (name : Fin k ≃ Additional (h := OrdinaryMenu.batches L a) F row col)
    (small : ∀ x, occurrences F x ≤ 3) (width : ∀ c ∈ F, c.length ≤ 3)
    (big : SourceSchedule.cutoff 3 ≤ L) :
    Nat.clog 2 (Fintype.card (Nodes (Padded.host F (fixed F row col name)))) = L :=
  clock F (fixed F row col name) (completion_schedule F names positions name small width big)

theorem completion_word_bound {k : ℕ}
    (name : Fin k ≃ Additional (h := OrdinaryMenu.batches L a) F row col)
    (small : ∀ x, occurrences F x ≤ 3) (width : ∀ c ∈ F, c.length ≤ 3)
    (big : SourceSchedule.cutoff 3 ≤ L) :
    (64 ^ (L / 131072)) ^ 4000 ≤
      Fintype.card (Nodes (Padded.host F (fixed F row col name))) := by
  have actual := completion_clock F names positions name small width big
  have large : 6 ≤ L := SourceSchedule.level_large
  have positive : 1 < Fintype.card (Nodes (Padded.host F (fixed F row col name))) := by
    by_contra! h
    have bound := Nat.clog_mono_right 2 h
    rw [actual, Nat.clog_one_right] at bound
    omega
  exact Padded.retained_source_word _ L (L / 131072) positive actual rfl

end Paper7.OrdinaryMenuCore.Padded.OwnedSchedule
#print axioms Paper7.OrdinaryMenuCore.Padded.OwnedSchedule.completed_mass
#print axioms Paper7.OrdinaryMenuCore.Padded.OwnedSchedule.capacity
#print axioms Paper7.OrdinaryMenuCore.Padded.OwnedSchedule.completion_clock
#print axioms Paper7.OrdinaryMenuCore.Padded.OwnedSchedule.completion_word_bound
