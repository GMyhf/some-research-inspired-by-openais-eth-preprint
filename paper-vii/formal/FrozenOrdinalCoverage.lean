import FrozenFiberOrder
import OrdinalPartition

namespace Paper7.DiagonalFrontend.FrozenOrdinalCoverage
open DefinitionalCNF CNFCloning FrozenReferenceOrder
open FullCloneCertificate CompactGraphRows

private theorem record_count {n : Nat} (q : Nat) (F : CNF (Fin n)) :
    (ChronologicalSerial.records q (DirectoryRaw.forgetIndices F)).length =
      PermissionDiagonalOrder.total F := by
  induction F generalizing q with
  | nil=>rfl
  | cons C F ih=>
    change (ChronologicalSerial.records q ((C.map (fun (v,b)=>(v.val,b))) :: DirectoryRaw.forgetIndices F)).length =
      C.length+PermissionDiagonalOrder.total F
    simp only [ChronologicalSerial.records,List.zipIdx_cons,List.flatMap_cons,
      List.length_append,List.length_map]
    exact congrArg (C.length + ·) (ih (q+1))

theorem orig_count {n : Nat} (F : CNF (Fin n)) :
    (NativeSeatCoordinates.oldRecords (DirectoryRaw.forgetIndices F)).length =
      PermissionDiagonalOrder.total F :=
  record_count 0 F

theorem rows_length {n : Nat} (F : CNF (Fin n)) (V : Nat) :
    (allRows V (selectedRows n (DirectoryRaw.forgetIndices F) (reference F))).length =
      2*(PermissionDiagonalOrder.total F+2*Fintype.card (Clone F)) := by
  rw [CompactGraphRows.count,OrdinalPartition.all_length,orig_count]
  rw [show (reference F).carrier.length=Fintype.card (Clone F) from List.length_ofFn]

/-- Every actually emitted ordinal belongs to a real frozen occurrence
or an actual frozen cycle clause; there is no leftover row case. -/
theorem exhaustive {n : Nat} (F : CNF (Fin n)) (V k : Nat)
    (fit : k<(allRows V (selectedRows n (DirectoryRaw.forgetIndices F) (reference F))).length) :
    let h := PermissionDiagonalOrder.total F
    (∃ e : Position F, k=2*(serial F e).val ∨ k=2*(serial F e).val+1) ∨
    (∃ i : Fin (Fintype.card (Clone F)),
       k=2*(h+2*i.val) ∨ k=2*(h+2*i.val)+1 ∨
       k=2*(h+2*i.val+1) ∨ k=2*(h+2*i.val+1)+1) := by
  rw [rows_length] at fit
  rcases OrdinalPartition.pieces _ _ _ fit with ⟨i,hi,loc⟩|⟨i,hi,loc⟩
  · let x : Fin (PermissionDiagonalOrder.total F) := ⟨i,hi⟩
    let e := (serial F).symm x
    have hit : serial F e=x := Equiv.apply_symm_apply _ _
    exact Or.inl ⟨e,by rw [hit]; exact loc⟩
  · exact Or.inr ⟨⟨i,hi⟩,loc⟩

#print axioms orig_count
#print axioms exhaustive
end Paper7.DiagonalFrontend.FrozenOrdinalCoverage
