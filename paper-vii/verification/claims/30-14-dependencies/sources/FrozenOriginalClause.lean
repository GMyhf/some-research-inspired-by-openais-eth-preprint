import NativeOriginalPrefix
import FrozenReferenceOrder
import FrozenSerial

namespace Paper7.DiagonalFrontend.FrozenOriginalClause
open DefinitionalCNF CNFCloning FrozenReferenceOrder NativeOriginalPrefix
open FullCloneCertificate CompactGraphRows

theorem source_literal {n : ℕ} (F : CNF (Fin n))
    (a : Fin F.length) (b : Fin F[a].length) :
    ((CNFCloning.source F)[a.val]?).bind (fun C=>C[b.val]?) =
      some (copy F ⟨a,b⟩,F[a][b].2) := by
  unfold CNFCloning.source
  simp [a.isLt]
  rfl

/-- Bare lookup, per-edge index, clone name, sign and both flags are derived. -/
theorem frozen_prefix_rows {n : ℕ} (F : CNF (Fin n)) (c : Certificate)
    (a : Fin F.length) (b : Fin F[a].length) :
    let input := DirectoryRaw.forgetIndices F
    let e := (serial F ⟨a,b⟩).val
    let v := n+(NativeSeatCoordinates.oldRecords input).length
    let rows := allRows v (selectedRows n input c)
    rows[2*e]?=some (vertexId F (copy F ⟨a,b⟩),1+e,false,false) ∧
      rows[2*e+1]?=some (v+a.val,1+e,true,F[a][b].2) := by
  dsimp only
  rw [copy_id]
  exact original_prefix n _ c _ _ (FrozenSerial.lookup F a b)

#print axioms frozen_prefix_rows
end Paper7.DiagonalFrontend.FrozenOriginalClause
