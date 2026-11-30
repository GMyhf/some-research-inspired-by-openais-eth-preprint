import Paper7.OrdinaryMenuOrderedRepaint
import Paper7.OrdinaryMenuOrderedSourcePins
import Paper7.OrdinaryMenuOrderedPopulation

/-! Every literal row of the emitted numerical CNF depends only on the
permission whose source unit has that row. The graph is constant under
all substitutions and numeric names are compared in the original order. -/
noncomputable section
namespace Paper7.OrdinaryMenuPublic.OrderedSignFile
open DefinitionalCNF OrdinaryPermissions HCPermissions PermanentEncoding HCSwitch CNFCloning
open GlobalParityCompleteHost GlobalParityHostTruthIdentity GlobalParityPermissionNumbers GlobalParityChronologicalNames
open PermissionDiagonalOrder GlobalParityFinalIncidences GlobalParityOrderedPermissions
open scoped Classical

section Raw
variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
variable (o : I≃Fin b) (F : CNF V) (q : I→V) (w s t : I→Bool)

theorem one_row (r : ℕ) (agree : ∀i,OrderedPins.slot o F i=r→s i=t i) :
    (rename Fin.val (indexed (body o F q w s)))[r]?=(rename Fin.val (indexed (body o F q w t)))[r]? :=
  OrderedRepaint.same_row r (PermissionCloneChart.pin_rows o F q w s t) (OrderedRepaint.raw o F q w s t r agree)
end Raw

section Encoded
variable {V : Type} [Fintype V] [DecidableEq V] (A : CNF V) (names : V≃Fin a)
variable (d k : ℕ) (q : Pin (Edge (loopless (d+1))) k→V) (s t : Pin (Edge (loopless (d+1))) k→Bool)
local notation "A'" => GlobalParityCloneOrders.formula A (firstOrder A names)
theorem encoded_row (r : ℕ)
    (agree : ∀i,OrderedPins.slot (ids d k) A' i=r→s i=t i) :
    (rename Fin.val (encoded A names d k q s))[r]?=(rename Fin.val (encoded A names d k q t))[r]? :=
  one_row (ids d k) A' (GlobalParitySignedHost.marked A d k q) wanted s t r agree
end Encoded

attribute [local irreducible] GlobalParityHostTruthIdentity.F encoded indexed GlobalParitySignedHost.raw
variable (d w k : ℕ) (s t : Pin (Edge (loopless (d+1))) k→Bool)

theorem returned_row (r : ℕ)
    (agree : ∀i,OrderedSourcePins.firstRows d w+((ids d k) i).val*2=r→s i=t i) :
    (rename Fin.val (form d w k s))[r]?=(rename Fin.val (form d w k t))[r]? :=
  encoded_row (GlobalParityHostTruthIdentity.F d w) (id_ d w) d k (picked d w k) s t r agree

theorem positive_row (x y : CopyCuts.Port (d+1) k→Bool) (r : ℕ)
    (agree : ∀p,OrderedSourcePins.firstRows d w+((ids d k) (.inr p)).val*2=r→x p=y p) :
    (rename Fin.val (form d w k (OrderedPopulation.positiveSigns d k x)))[r]?=
    (rename Fin.val (form d w k (OrderedPopulation.positiveSigns d k y)))[r]? := by
  apply returned_row
  intro p h
  cases p with
  | inl e => rfl
  | inr a => exact agree a h

end Paper7.OrdinaryMenuPublic.OrderedSignFile
#print axioms Paper7.OrdinaryMenuPublic.OrderedSignFile.positive_row
