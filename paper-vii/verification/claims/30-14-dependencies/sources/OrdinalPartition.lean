import FullCloneCertificate
import CompactGraphRows

namespace Paper7.DiagonalFrontend.OrdinalPartition
open FullCloneCertificate ChronologicalClone CompactGraphRows
open NativeSeatCoordinates (oldRecords)

theorem all_length (n : Nat) (F : Raw) (cert : Certificate) :
    (selectedRows n F cert).length=(oldRecords F).length+2*cert.carrier.length := by
  unfold selectedRows
  rw [List.length_append]
  have a : (originalRows n (oldRecords F)).length=(oldRecords F).length := by simp [originalRows]
  have b : (cert.carrier.zipIdx.flatMap (fun (id,i)=>cycleRow n F.length (oldRecords F) cert id i)).length =
      2*cert.carrier.zipIdx.length := by
    induction cert.carrier.zipIdx with
    | nil=>rfl
    | cons x l ih=>
      rw [List.flatMap_cons,List.length_append,show (cycleRow n F.length (oldRecords F) cert x.1 x.2).length=2 from rfl,
        List.length_cons,Nat.mul_succ,ih,Nat.add_comm]
  rw [a,b,List.length_zipIdx]

/-- Exhaustive source-edge ordinal split into the two original ports
and the four ports for each global carrier cycle clause. -/
theorem pieces (h carrier k : Nat) (fit : k<2*(h+2*carrier)) :
    (∃ i<h, k=2*i ∨ k=2*i+1) ∨
    (∃ i<carrier, k=2*(h+2*i) ∨ k=2*(h+2*i)+1 ∨
        k=2*(h+2*i+1) ∨ k=2*(h+2*i+1)+1) := by
  by_cases b : k<2*h
  · exact Or.inl ⟨k/2,by omega,by omega⟩
  · exact Or.inr ⟨(k-2*h)/4,by omega,by omega⟩

theorem actual_pieces (n : Nat) (c : Nat) (F : Raw) (cert : Certificate)
    (k : Nat) (fit : k<(allRows c (selectedRows n F cert)).length) :
    (∃ i<(oldRecords F).length, k=2*i ∨ k=2*i+1) ∨
    (∃ i<cert.carrier.length, k=2*((oldRecords F).length+2*i) ∨
       k=2*((oldRecords F).length+2*i)+1 ∨
       k=2*((oldRecords F).length+2*i+1) ∨ k=2*((oldRecords F).length+2*i+1)+1) := by
  rw [count,all_length] at fit
  exact pieces _ _ _ fit

#print axioms actual_pieces
end Paper7.DiagonalFrontend.OrdinalPartition
