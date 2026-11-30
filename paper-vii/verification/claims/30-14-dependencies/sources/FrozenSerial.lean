import ChronologicalSerial
import FrozenReferenceOrder

namespace Paper7.DiagonalFrontend.FrozenSerial
open DefinitionalCNF CNFCloning FrozenReferenceOrder

/-- Each recursive Fin sum places the tail clause's occurrences after
exactly the preceding head clause's length, even if the head is empty. -/
theorem numbering_prefix {n : ℕ} (F : CNF (Fin n))
    (k : Fin F.length) (u : Fin F[k].length) :
    (serial F ⟨k,u⟩).val =
      ChronologicalSerial.serial (DirectoryRaw.forgetIndices F) k.val u.val := by
  induction F with
  | nil => exact Fin.elim0 k
  | cons C F ih =>
    induction k using Fin.cases with
    | zero => rfl
    | succ j =>
      have left : (serial (C::F) ⟨j.succ,u⟩).val = C.length+(serial F ⟨j,u⟩).val := rfl
      rw [left,ih j u]
      change _ = (C.map (fun (v,b)=>(v.val,b))).length+ChronologicalSerial.serial (DirectoryRaw.forgetIndices F) j.val u.val
      rw [List.length_map]

theorem lookup {n : ℕ} (F : CNF (Fin n))
    (k : Fin F.length) (u : Fin F[k].length) :
    (NativeSeatCoordinates.oldRecords (DirectoryRaw.forgetIndices F))[(serial F ⟨k,u⟩).val]? =
      some ⟨(F[k][u].1).val,k.val,F[k][u].2⟩ := by
  rw [numbering_prefix]
  apply ChronologicalSerial.canonical _ _ _
    (F[k].map (fun (v,b)=>(v.val,b))) (F[k][u].1).val F[k][u].2
  · simp [DirectoryRaw.forgetIndices,k.isLt]
  · simp; exact ⟨rfl,rfl⟩

#print axioms lookup
end Paper7.DiagonalFrontend.FrozenSerial
