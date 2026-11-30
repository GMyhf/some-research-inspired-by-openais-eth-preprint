import Paper7.OrdinaryMenuOrderedPins
import Paper7.GlobalParityHostBounds
import Paper7.AlgebraPhysicalCells

/-! The named positive inputs of the literal Hamiltonian printer. Their
numeric clause and within-clause offsets are stable under repainting. -/
noncomputable section
namespace Paper7.OrdinaryMenuPublic.OrderedSourcePins
open DefinitionalCNF CNFCloning OrdinaryPermissions HCPermissions PermanentEncoding HCSwitch
open GlobalParityOrderedPermissions GlobalParityChronologicalNames GlobalParityCompleteHost
open GlobalParityHostTruthIdentity GlobalParityFinalIncidences GlobalParityPermissionNumbers
open scoped Classical

section General
variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
variable (o : I≃Fin l) (A : CNF V) (pick : I→V) (want spin : I→Bool)
local notation "H" => body o A pick want spin

def physical : I ↪ Position (indexed H) :=
  (OrderedPins.source o A pick want spin).trans (OrderedPins.copy H)

theorem offsets (i : I) :
    (physical o A pick want spin i).1.val=A.length+(o i).val*2 ∧ (physical o A pick want spin i).2.val=0 := ⟨rfl,rfl⟩

theorem width_bit (i : I) :
    let p:=physical o A pick want spin i
    (indexed H)[p.1].length=1 ∧ (indexed H)[p.1][p.2].2=spin i := by
  let x:=OrderedPins.source o A pick want spin i
  have row : H[x.1]=[(Sum.inr i,spin i)] := OrderedPins.row_value o A pick want spin i
  exact ⟨(OrderedPins.copied_width H x.1).trans (congrArg List.length row),
    (congrArg Prod.snd (OrderedPins.copied_literal H x)).trans (OrderedPins.original_bit o A pick want spin i)⟩
end General

section Host
variable {V : Type} [Fintype V] [DecidableEq V] (A : CNF V) (names : V≃Fin t)
variable (d k : ℕ) (pick : Pin (Edge (loopless (d+1))) k→V) (spin : Pin (Edge (loopless (d+1))) k→Bool)
local notation "old" => GlobalParityCloneOrders.formula A (firstOrder A names)
local notation "marked" => GlobalParitySignedHost.marked A d k pick

def on_encoded : Pin (Edge (loopless (d+1))) k ↪ Position (encoded A names d k pick spin) :=
  physical (ids d k) old marked wanted spin

theorem entry (i : Pin (Edge (loopless (d+1))) k) :
    let B:=encoded A names d k pick spin; let p:=on_encoded A names d k pick spin i
    (p.1.val=List.length old+((ids d k) i).val*2 ∧ p.2.val=0) ∧ B[p.1].length=1 ∧ B[p.1][p.2].2=spin i :=
  ⟨offsets (ids d k) old marked wanted spin i,width_bit (ids d k) old marked wanted spin i⟩
end Host

variable (d w k : ℕ) (spin : Pin (Edge (loopless (d+1))) k→Bool)
attribute [local irreducible] GlobalParityHostTruthIdentity.F GlobalParityFinalIncidences.indexed GlobalParitySignedHost.raw GlobalParityCompleteHost.encoded

def all_pins : Pin (Edge (loopless (d+1))) k ↪ Position (form d w k spin) :=
  on_encoded (GlobalParityHostTruthIdentity.F d w) (id_ d w) d k (picked d w k) spin

def positive : CopyCuts.Port (d+1) k ↪ Position (form d w k spin) :=
  (⟨Sum.inr,Sum.inr_injective⟩ : CopyCuts.Port (d+1) k ↪ Pin (Edge (loopless (d+1))) k).trans (all_pins d w k spin)

def firstRows (d w : ℕ) : ℕ := (GlobalParityCloneOrders.formula (GlobalParityHostTruthIdentity.F d w)
  (firstOrder _ (id_ d w))).length

theorem actual (p : CopyCuts.Port (d+1) k) :
    let F:=form d w k spin; let a:=positive d w k spin p
    (a.1.val=firstRows d w+((ids d k) (Sum.inr p)).val*2 ∧ a.2.val=0) ∧
    F[a.1].length=1 ∧ F[a.1][a.2].2=spin (Sum.inr p) :=
  entry (GlobalParityHostTruthIdentity.F d w) (id_ d w) d k (picked d w k) spin (Sum.inr p)

end Paper7.OrdinaryMenuPublic.OrderedSourcePins
#print axioms Paper7.OrdinaryMenuPublic.OrderedSourcePins.positive
#print axioms Paper7.OrdinaryMenuPublic.OrderedSourcePins.actual
