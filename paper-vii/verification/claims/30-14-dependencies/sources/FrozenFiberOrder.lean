import FrozenCycleRows
import NativeOriginalPrefix
import FiberGrouping
import FiberIndexSuccessor
import Mathlib.Data.List.FinRange

namespace Paper7.DiagonalFrontend.FrozenFiberOrder
open DefinitionalCNF CNFCloning FrozenReferenceOrder
open CertifiedCloneOrder FullCloneCertificate FrozenCycleRows

local notation "orig" => NativeSeatCoordinates.oldRecords

theorem owner_lookup {n : ℕ} (F : CNF (Fin n)) (e : Position F) :
    (orig (DirectoryRaw.forgetIndices F))[(serial F e).val]? =
      some ⟨(CNFCloning.owner F e).val,e.1.val,F[e.1][e.2].2⟩ :=
  FrozenSerial.lookup F e.1 e.2

/-- Filtering the actual reference certificate preserves the frozen
within-block ordinal, not merely the set of occurrences. -/
theorem reference_fiber_order {n : ℕ} (F : CNF (Fin n)) (v : Fin n) :
    fiber (orig (DirectoryRaw.forgetIndices F)) (reference F).fibers v.val =
      orderedFiber F v := by
  unfold fiber
  change ((List.finRange n).flatMap (orderedFiber F)).filter _ = _
  apply FiberGrouping.exact_filter (List.finRange n) v _ _ (List.nodup_finRange n) (by simp)
  intro w i mem_
  obtain ⟨j,rfl⟩ := List.mem_ofFn.mp mem_
  let e := (Fintype.equivFin (Fiber F w)).symm j
  rw [show (orig (DirectoryRaw.forgetIndices F))[(serial F e.val).val]? = _ from owner_lookup F e.val]
  simp [e.property,Fin.ext_iff]

theorem reference_fiber_nodup {n : ℕ} (F : CNF (Fin n)) (v : Fin n) :
    (orderedFiber F v).Nodup := by
  apply List.nodup_ofFn_ofInjective
  intro a b h
  apply (Fintype.equivFin (Fiber F v)).symm.injective
  apply Subtype.ext
  exact (serial F).injective (Fin.ext h)

/-- Local index 0 is the root; index i+1 is the i-th occurrence
in the actual frozen fiber, with its serial physical occurrence ID. -/
theorem vertex_of_succ {n : ℕ} (F : CNF (Fin n)) (v : Fin n)
    (i : Fin (CNFCloning.count F v)) :
    vertexId F (⟨v,i.succ⟩ : Clone F) =
       n+(serial F ((Fintype.equivFin (Fiber F v)).symm i).val).val := rfl

theorem reference_next {n : ℕ} (F : CNF (Fin n)) (x : Clone F) :
    CertifiedCloneOrder.next n x.1.val
      (fiber (orig (DirectoryRaw.forgetIndices F)) (reference F).fibers x.1.val)
      (vertexId F x) =
    vertexId F (CNFCloning.next F x) := by
  rcases x with ⟨v,j⟩
  rw [reference_fiber_order F v]
  induction j using Fin.cases with
  | zero =>
    change CertifiedCloneOrder.next n v.val (orderedFiber F v) v.val =
      vertexId F (CNFCloning.next F (CNFCloning.root F v))
    by_cases h : 0<CNFCloning.count F v
    · change _ = vertexId F (CNFCloning.next F ⟨v,⟨0,by omega⟩⟩)
      rw [next_index_step F v 0 h]
      -- A local head equation follows directly from getElem?_ofFn.
      have hit := fiber_get F v ⟨0,h⟩
      cases eq : orderedFiber F v with
      | nil => rw [eq] at hit; contradiction
      | cons a xs =>
        rw [CertifiedCycleRows.root_head]
        rw [eq] at hit
        have same := Option.some.inj hit
        change _ = vertexId F (⟨v,(⟨0,h⟩ : Fin (CNFCloning.count F v)).succ⟩ : Clone F)
        rw [vertex_of_succ,←same]
    · have len : CNFCloning.count F v=0 := by omega
      have empty : orderedFiber F v=[] := List.length_eq_zero_iff.mp (by simp [orderedFiber,len])
      rw [empty]
      have last : (CNFCloning.root F v : Clone F) =
          ⟨v,⟨CNFCloning.count F v,by omega⟩⟩ := by
        exact congrArg (Sigma.mk v) (Fin.ext len.symm)
      rw [last,next_index_wrap F v]
      simp [CertifiedCloneOrder.next,root_id]
  | succ i =>
    rw [vertex_of_succ]
    have fit : i.val<(orderedFiber F v).length := by simp [orderedFiber]
    have row : (orderedFiber F v)[i.val] =
        (serial F ((Fintype.equivFin (Fiber F v)).symm i).val).val := by
      simp [orderedFiber,List.getElem_ofFn]
    rw [←row,FiberIndexSuccessor.exact n v.val v.isLt _ (reference_fiber_nodup F v) _ fit]
    by_cases h : i.val+1<CNFCloning.count F v
    · rw [show (⟨v,i.succ⟩ : Clone F) = ⟨v,⟨i.val+1,by omega⟩⟩ from rfl]
      rw [next_index_step F v _ h]
      rw [fiber_get F v ⟨i.val+1,h⟩]
      rfl
    · have last : i.val+1=CNFCloning.count F v := by omega
      have vLast : (⟨v,i.succ⟩ : Clone F) =
          ⟨v,⟨CNFCloning.count F v,by omega⟩⟩ := by
        congr 1
        exact Fin.ext last
      rw [vLast,next_index_wrap F v,root_id]
      rw [List.getElem?_eq_none (by simp [orderedFiber]; omega)]

theorem owner_id {n : ℕ} (F : CNF (Fin n)) (x : Clone F) :
    FullCloneCertificate.owner n (orig (DirectoryRaw.forgetIndices F))
      (vertexId F x) = x.1.val := by
  obtain ⟨z,rfl⟩ := (cloneEquiv F).surjective x
  cases z with
  | inl v =>
    change FullCloneCertificate.owner n _ (vertexId F (root F v)) = v.val
    rw [root_id]
    exact if_pos v.isLt
  | inr e =>
    change FullCloneCertificate.owner n _ (vertexId F (copy F e)) =
      (CNFCloning.owner F e).val
    rw [copy_id,FullCloneCertificate.owner,if_neg (by omega),Nat.add_sub_cancel_left,owner_lookup]
    rfl

/-- Both literals of each frozen cycle row have exactly the canonical
serialized clone IDs and signs at the actual global carrier ordinal. -/
theorem exact_cycle_literals {n : ℕ} (F : CNF (Fin n))
    (i : Fin (Fintype.card (Clone F))) :
    let rs := orig (DirectoryRaw.forgetIndices F)
    let cert := reference F
    let C := cert.carrier.zipIdx.flatMap (fun (a,j)=>cycleRow n F.length rs cert a j)
    C[2*i.val]? = some (vertexId F (allocated F i),F.length+i.val,false) ∧
    C[2*i.val+1]? = some (vertexId F (CNFCloning.next F (allocated F i)),F.length+i.val,true) := by
  have h := CertifiedCycleRows.cycle_literals n F.length
    (orig (DirectoryRaw.forgetIndices F)) (reference F) i.val _ (carrier_get F i)
  rw [owner_id,reference_next] at h
  exact h

/-- Actual full-query wire indices for frozen implication clauses.
The original signed prefix remains ahead of the two cycle literals. -/
theorem exact_cycle_ports {n : ℕ} (F : CNF (Fin n))
    (i : Fin (Fintype.card (Clone F))) :
    let raw := DirectoryRaw.forgetIndices F
    let h := (orig raw).length
    let v := n+h
    let j := h+2*i.val
    let rows := CompactGraphRows.allRows v (selectedRows n raw (reference F))
    rows[2*j]?=some (vertexId F (allocated F i),1+j,false,false) ∧
    rows[2*j+1]?=some (v+(F.length+i.val),1+j,true,false) ∧
    rows[2*(j+1)]?=some (vertexId F (CNFCloning.next F (allocated F i)),1+(j+1),false,false) ∧
    rows[2*(j+1)+1]?=some (v+(F.length+i.val),1+(j+1),true,true) := by
  let raw := DirectoryRaw.forgetIndices F
  let h := (orig raw).length
  let v := n+h
  let j := h+2*i.val
  let S := selectedRows n raw (reference F)
  have l : (ChronologicalClone.originalRows n (orig raw)).length=h := by
    simp [ChronologicalClone.originalRows,h]
  have rl : raw.length=F.length := by simp [raw,DirectoryRaw.forgetIndices]
  obtain ⟨hn,hp⟩:=exact_cycle_literals F i
  have neg : S[j]?=some (vertexId F (allocated F i),F.length+i.val,false) := by
    unfold S selectedRows
    rw [List.getElem?_append_right (by rw [l];dsimp [j];omega),l]
    have index : j-h=2*i.val := by dsimp [j];omega
    rw [index]
    rw [rl]
    exact hn
  have pos : S[j+1]?=some (vertexId F (CNFCloning.next F (allocated F i)),F.length+i.val,true) := by
    unfold S selectedRows
    rw [List.getElem?_append_right (by rw [l];dsimp [j];omega),l]
    have index : j+1-h=2*i.val+1 := by dsimp [j];omega
    rw [index]
    rw [rl]
    exact hp
  change (NativeOriginalPrefix.emit v 0 S)[2*j]?=_ ∧
    (NativeOriginalPrefix.emit v 0 S)[2*j+1]?=_ ∧
    (NativeOriginalPrefix.emit v 0 S)[2*(j+1)]?=_ ∧
    (NativeOriginalPrefix.emit v 0 S)[2*(j+1)+1]?=_
  simpa only [Nat.zero_add] using
    And.intro (NativeOriginalPrefix.even_index v 0 S j _ neg) (And.intro
      (NativeOriginalPrefix.odd_index v 0 S j _ neg) (And.intro
      (NativeOriginalPrefix.even_index v 0 S (j+1) _ pos)
      (NativeOriginalPrefix.odd_index v 0 S (j+1) _ pos)))

#print axioms exact_cycle_ports
#print axioms exact_cycle_literals
#print axioms reference_fiber_order
#print axioms reference_fiber_nodup
#print axioms reference_next
end Paper7.DiagonalFrontend.FrozenFiberOrder
