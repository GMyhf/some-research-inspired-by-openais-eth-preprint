import MeasuredOriginalRows
import FrozenReferenceGraph
import NativeOriginalPrefix
import FrozenOrdinalCoverage

namespace Paper7.DiagonalCompose.MeasuredEdges
open DefinitionalCNF NativeDfsActive
open Paper7.DiagonalFrontend
open FrozenReferenceOrder FullCloneCertificate

/-- Uniform actual right address and Y flag of every row, including
cycle rows. Uses equality to the exact stored row, not a permutation. -/
theorem right_and_flag {n : Nat} (F : CNF (Fin n)) (g : OriginalGraph)
    (h : NativeRowsAgreement F g) (e : Fin g.E) :
    (g.y e).val = 1+e.val/2 ∧ g.Y e = decide (e.val % 2 = 1) := by
  let r := DirectoryRaw.forgetIndices F
  let rows := selectedRows n r (reference F)
  let v := n+(NativeSeatCoordinates.oldRecords r).length
  change g.E=2*rows.length ∧ _ at h
  let j := e.val/2
  have rem : e.val % 2 + 2*j = e.val := Nat.mod_add_div e.val 2
  have small : e.val % 2 < 2 := Nat.mod_lt _ (by decide)
  have fit : j < rows.length := by have bound := e.isLt.trans_le (Nat.le_of_eq h.1); omega
  have hit : rows[j]? = some rows[j] := List.getElem?_eq_getElem fit
  have obs := h.2 e
  change (CompactGraphRows.allRows v rows)[e.val]? = some ((g.x e).val,(g.y e).val,g.Y e,g.X e) at obs
  change (NativeOriginalPrefix.emit v 0 rows)[e.val]? = _ at obs
  by_cases z : e.val % 2 = 0
  · have eq : e.val = 2*j := by omega
    have b := NativeOriginalPrefix.even_index v 0 rows j rows[j] hit
    rw [eq,b] at obs
    have H := Option.some.inj obs
    refine ⟨?_,
      (congrArg (fun a : Nat×Nat×Bool×Bool => a.2.2.1) H).symm.trans (by simp [z])⟩
    simpa only [Nat.zero_add, j] using (congrArg (fun a : Nat×Nat×Bool×Bool => a.2.1) H).symm
  · have one : e.val % 2 = 1 := by omega
    have eq : e.val = 2*j+1 := by omega
    have b := NativeOriginalPrefix.odd_index v 0 rows j rows[j] hit
    rw [eq,b] at obs
    have H := Option.some.inj obs
    refine ⟨?_,
      (congrArg (fun a : Nat×Nat×Bool×Bool => a.2.2.1) H).symm.trans (by simp [one])⟩
    simpa only [Nat.zero_add, j] using (congrArg (fun a : Nat×Nat×Bool×Bool => a.2.1) H).symm

#print axioms right_and_flag
end Paper7.DiagonalCompose.MeasuredEdges
