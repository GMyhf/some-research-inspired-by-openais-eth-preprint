import CertifiedCycleRows
import FrozenReferenceOrder
import FrozenSerial

/-! The frozen carrier ordinal and fiber successor are independent.
Reference reading below uses both exact frozen choices, rather than
assuming the chronological cycle has the same weighted scalar. -/
namespace Paper7.DiagonalFrontend.FrozenCycleRows
open DefinitionalCNF CNFCloning FrozenReferenceOrder
open FullCloneCertificate CertifiedCycleRows

noncomputable abbrev allocated {n : ℕ} (F : CNF (Fin n))
    (i : Fin (Fintype.card (Clone F))) :=
  (Fintype.equivFin (Clone F)).symm i

theorem carrier_get {n : ℕ} (F : CNF (Fin n))
    (i : Fin (Fintype.card (Clone F))) :
    (reference F).carrier[i.val]?=some (vertexId F (allocated F i)) := by
  simp only [reference,List.getElem?_ofFn,dif_pos i.isLt]

theorem clause_get {n : ℕ} (F : CNF (Fin n))
    (i : Fin (Fintype.card (Clone F))) :
    (CNFCloning.cycle F)[i.val]? =
      some [(allocated F i,false),(CNFCloning.next F (allocated F i),true)] := by
  simp only [CNFCloning.cycle,List.getElem?_ofFn,dif_pos i.isLt]

/-- Frozen permutation uses one immediate local increment, except for
the last member, which returns to the root. -/
theorem next_index_step {n : ℕ} (F : CNF (Fin n)) (v : Fin n)
    (j : ℕ) (h : j<CNFCloning.count F v) :
    CNFCloning.next F (⟨v,⟨j,by omega⟩⟩ : Clone F) =
      ⟨v,⟨j+1,by omega⟩⟩ := by
  change (⟨v,finRotate (CNFCloning.count F v+1) ⟨j,_⟩⟩ : Clone F) = _
  rw [finRotate_of_lt h]

theorem next_index_wrap {n : ℕ} (F : CNF (Fin n)) (v : Fin n) :
    CNFCloning.next F (⟨v,⟨CNFCloning.count F v,by omega⟩⟩ : Clone F) =
      CNFCloning.root F v := by
  change (⟨v,finRotate (CNFCloning.count F v+1) ⟨CNFCloning.count F v,_⟩⟩ : Clone F) = _
  rw [finRotate_last']
  rfl

/-- This already fixes the negative port from the exact frozen carrier
at every cycle-clause ordinal, independently of the remaining lemma
transporting the filtered fiber to the particular positive successor. -/
theorem negative_cycle_prefix {n : ℕ} (F : CNF (Fin n))
    (i : Fin (Fintype.card (Clone F))) :
    let raw := DirectoryRaw.forgetIndices F
    let rs := NativeSeatCoordinates.oldRecords raw
    let cert := reference F
    let C := cert.carrier.zipIdx.flatMap (fun (a,j)=>cycleRow n F.length rs cert a j)
    C[2*i.val]?=some (vertexId F (allocated F i),F.length+i.val,false) :=
  (cycle_literals n F.length _ (reference F) i.val _ (carrier_get F i)).1

#print axioms carrier_get
#print axioms clause_get
#print axioms next_index_step
#print axioms next_index_wrap
#print axioms negative_cycle_prefix
end Paper7.DiagonalFrontend.FrozenCycleRows
