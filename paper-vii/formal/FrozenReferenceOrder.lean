import FullCloneCertificate
import OrderedRowBytes
import DirectoryRaw
import Paper7.AlgebraPermissionDiagonalOrder

/-! Native reference order, using the actual frozen clone and fiber
equivalences. Its noncomputability is only in the specification;
the printer on externally supplied certificates is executable. -/
namespace Paper7.DiagonalFrontend.FrozenReferenceOrder
open DefinitionalCNF CNFCloning
open FullCloneCertificate

abbrev serial {n : ℕ} (F : CNF (Fin n)) := PermissionDiagonalOrder.numbering F

def decodedId {n : ℕ} (F : CNF (Fin n)) : Fin n ⊕ Position F → ℕ
  | .inl v => v.val
  | .inr e => n+(serial F e).val

noncomputable def vertexId {n : ℕ} (F : CNF (Fin n)) (v : Clone F) : ℕ :=
  decodedId F (decode F v)

theorem root_id {n : ℕ} (F : CNF (Fin n)) (v : Fin n) :
    vertexId F (root F v)=v.val := rfl

theorem copy_id {n : ℕ} (F : CNF (Fin n)) (e : Position F) :
    vertexId F (copy F e)=n+(serial F e).val := by
  simp [vertexId,decodedId,decode_copy]

noncomputable def orderedFiber {n : ℕ} (F : CNF (Fin n)) (v : Fin n) : List ℕ :=
  List.ofFn (fun i : Fin (CNFCloning.count F v) =>
    (serial F ((Fintype.equivFin (Fiber F v)).symm i).val).val)

noncomputable def reference {n : ℕ} (F : CNF (Fin n)) : Certificate where
  fibers := (List.finRange n).flatMap (orderedFiber F)
  carrier := List.ofFn (fun i : Fin (Fintype.card (Clone F)) =>
    vertexId F ((Fintype.equivFin (Clone F)).symm i))

theorem fiber_get {n : ℕ} (F : CNF (Fin n)) (v : Fin n)
    (i : Fin (CNFCloning.count F v)) :
    (orderedFiber F v)[i.val]? =
      some ((serial F ((Fintype.equivFin (Fiber F v)).symm i).val).val) := by
  simp [orderedFiber,i.isLt]

#print axioms copy_id
#print axioms fiber_get
end Paper7.DiagonalFrontend.FrozenReferenceOrder
