import Paper7.OrdinaryMenuFreshOrder
import Paper7.OrdinaryMenuOrderedPrices

/-! Fix the additional-unit names to the original public printer's exact
enumeration. The completion and lower-bound witnesses now refer to one
specified ordinary input, with no caller-selected naming bijection. -/
set_option maxHeartbeats 1600000
noncomputable section
namespace Paper7.OrdinaryMenuPublic.OrderedPrinted
open DefinitionalCNF CNFCloning OrdinaryPermissions SourceFormula
open OrdinaryMenuCore.Padded OrderedExtents OrderedCompletion
open scoped Classical
attribute [local irreducible] OrderedExtents.Input.F

def additional (p : OrderedExtents.Input) : Order (Extra p) :=
  completionOrder (h:=OrdinaryMenu.batches (OwnedSchedule.level p.F) (OwnedSchedule.arity p.F))
    p.F (oldRow p) (oldCol p)

def signs (p : OrderedExtents.Input) : Fin (additional p).n → Bool :=
  fixedSigns p (additional p).name

def template (p : OrderedExtents.Input) := host p.F (signs p)

def input (p : OrderedExtents.Input) (x : CopyCuts.Port p.N p.k → Bool) :=
  OrderedCount.formula p (signs p) x

theorem exact_order (p : OrderedExtents.Input) :
    (additional p).name=
      ((newNames (h:=OrdinaryMenu.batches (OwnedSchedule.level p.F) (OwnedSchedule.arity p.F))
        (sideOwner p.F) (oldRow p) (oldCol p)).sum
        (unitNames (OwnedSchedule.arity p.F)
          (OrdinaryMenu.batches (OwnedSchedule.level p.F) (OwnedSchedule.arity p.F)))).name := rfl

theorem count (p : OrderedExtents.Input) (x : CopyCuts.Port p.N p.k → Bool) :
    Nat.card (OrdinaryMenuThreshold.Model (input p x))=CopyCuts.countCNF (0:Fin p.N) x :=
  OrderedCount.count p (signs p) x

theorem incidence (p : OrderedExtents.Input) (x : CopyCuts.Port p.N p.k → Bool) :
    OrdinaryPermissions.incidences (template p)=OrdinaryPermissions.incidences (input p x) := OrderedCount.same_incidence p (signs p) x

theorem schedule (p : OrderedExtents.Input) (large : 2≤p.N)
    (logs : SourceSchedule.cutoff 3≤Nat.clog 2 p.N) :
    2*lengthSum (template p)=PermissionUniversalSchedule.mass p.level ∧
      Nat.clog 2 (Fintype.card (Nodes (template p)))=p.level ∧
      (64^(p.level/131072))^4000≤Fintype.card (Nodes (template p)) :=
  ⟨complete_mass p (additional p).name large logs,
    complete_clock p (additional p).name large logs,
    complete_word p (additional p).name large logs⟩

theorem joint_source : ∃n₀ : ℕ,∀p : OrderedExtents.Input,n₀≤p.N→
    Nonempty (OrderedPrices.Witness p (signs p)) := by
  obtain ⟨n₀,ready⟩ := OrderedPrices.completed
  exact ⟨n₀,fun p large=>ready p large (additional p).n (additional p).name⟩

end Paper7.OrdinaryMenuPublic.OrderedPrinted
#print axioms Paper7.OrdinaryMenuPublic.OrderedPrinted.exact_order
#print axioms Paper7.OrdinaryMenuPublic.OrderedPrinted.count
#print axioms Paper7.OrdinaryMenuPublic.OrderedPrinted.incidence
#print axioms Paper7.OrdinaryMenuPublic.OrderedPrinted.schedule
#print axioms Paper7.OrdinaryMenuPublic.OrderedPrinted.joint_source
