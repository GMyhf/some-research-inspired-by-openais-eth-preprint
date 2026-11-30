import ActualOldRowBits
import FrozenOriginalClause
import FrozenReferenceGraph

namespace Paper7.DiagonalCompose.MeasuredEdges
open DefinitionalCNF PermissionDiagonalOrder NativeDfsControl.Files
open NativeDfsActive.Direct Paper7.DiagonalCompose.GeometryRootABI
open Paper7.DiagonalFrontend FrozenReferenceOrder

theorem oldRowFields (h : SignedThree → Problem)
    (order : ∀ q, NativeRowsAgreement q.cnf (h q).g) (a : OldWire h) :
    ((h a.1.1).g.x a.1.2).val =
      (if a.1.2.val % 2 = 0 then a.1.1.n+a.1.2.val/2
        else a.1.1.n+total a.1.1.cnf+(Inverse.target (oldLocate a)).1.val) ∧
    (h a.1.1).g.X a.1.2 =
      (if a.1.2.val % 2 = 0 then false else
        (Paper7.GlobalLayout.CNFPorts.lit (literalAt a.1.1 (Inverse.target (oldLocate a)))).value.2) := by
  let q := a.1.1
  let F := q.cnf
  let e := Inverse.target (oldLocate a)
  have index : (serial F e).val=a.1.2.val/2 := by
    exact congrArg Fin.val ((numbering F).apply_symm_apply (oldLocate a).2)
  have ha := FrozenOriginalClause.frozen_prefix_rows F (reference F) e.1 e.2
  dsimp only at ha
  have hr := (order q).2 a.1.2
  have word : (NativeSeatCoordinates.oldRecords (DirectoryRaw.forgetIndices F)).length=total F :=
    FrozenOrdinalCoverage.orig_count F
  have clone : vertexId F (CNFCloning.copy F e)=q.n+a.1.2.val/2 :=
    (copy_id F e).trans (congrArg (q.n+·) index)
  have parity := Nat.mod_add_div a.1.2.val 2
  have parity_lt := Nat.mod_lt a.1.2.val (by decide : 0 < 2)
  by_cases even : a.1.2.val % 2 = 0
  · have eq : 2*(serial F e).val=a.1.2.val := by omega
    have same := ha.1
    change (CompactGraphRows.allRows (q.n+(NativeSeatCoordinates.oldRecords (DirectoryRaw.forgetIndices F)).length)
      (FullCloneCertificate.selectedRows q.n (DirectoryRaw.forgetIndices F) (reference F)))[2*(serial F e).val]?= _ at same
    rw [eq] at same
    have proofEq := Option.some.inj (hr.symm.trans same)
    simpa only [if_pos even] using
      And.intro ((congrArg (fun x : Nat×Nat×Bool×Bool => x.1) proofEq).trans clone)
        (congrArg (fun x : Nat×Nat×Bool×Bool => x.2.2.2) proofEq)
  · have eq : 2*(serial F e).val+1=a.1.2.val := by omega
    have same := ha.2
    change (CompactGraphRows.allRows (q.n+(NativeSeatCoordinates.oldRecords (DirectoryRaw.forgetIndices F)).length)
      (FullCloneCertificate.selectedRows q.n (DirectoryRaw.forgetIndices F) (reference F)))[2*(serial F e).val+1]?= _ at same
    rw [eq] at same
    have proofEq := Option.some.inj (hr.symm.trans same)
    simpa only [if_neg even, word] using
      And.intro (congrArg (fun x : Nat×Nat×Bool×Bool => x.1) proofEq)
        (congrArg (fun x : Nat×Nat×Bool×Bool => x.2.2.2) proofEq)

theorem actualOriginalFields (h : SignedThree → Problem)
    (order : ∀ q, NativeRowsAgreement q.cnf (h q).g) :
    Prints (oldRequest : OldWire h → Word) (fun a => tally ((h a.1.1).g.x a.1.2).val) ∧
    Prints (oldRequest : OldWire h → Word) (fun a => [(h a.1.1).g.X a.1.2]) :=
  ⟨(actualOriginalLeftAndX h).1.congr (fun a => congrArg tally (oldRowFields h order a).1.symm),
    (actualOriginalLeftAndX h).2.congr (fun a => congrArg (fun b : Bool => [b]) (oldRowFields h order a).2.symm)⟩

#print axioms oldRowFields
#print axioms actualOriginalFields
end Paper7.DiagonalCompose.MeasuredEdges

