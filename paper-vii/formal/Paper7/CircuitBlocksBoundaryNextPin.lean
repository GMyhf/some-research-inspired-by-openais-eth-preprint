import Paper7.CircuitBlocksBoundarySuccessor

namespace Paper7.CircuitBlocks.Boundary.Source
open SharedCircuit TruthCNF CircuitLanguages.Relativized

theorem no_marks (f : ℕ→Bool) {i j : ℕ} (order_:i≤j) (empty:∀k,i≤k→k<j→f k=false):
    CompactRank.count f j=CompactRank.count f i:=by
  induction j with
  | zero=>
    have z:i=0:=by omega
    rw [z]
  | succ j ih=>
    by_cases q:i=j+1
    · rw [q]
    · have within:i≤j:=by omega
      rw [CompactRank.count,empty j within (by omega),Bool.toNat_false,Nat.add_zero]
      exact ih within (fun k h kt=>empty k h (by omega))

theorem following_number (O : Owners w g b) (p : Program (Gate (Fin w)) g) (e : (chain O p).Link):
    (pinOrder O p ((chain O p).newer e)).val=(pinOrder O p ((chain O p).older e)).val+1:=by
  rcases e with ⟨s,i⟩
  let z:=addr (signal O p s)*b;let x:=(order O p s i.castSucc).val;let y:=(order O p s i.succ).val
  have lt:x<y:=increasing O p s (show i.castSucc < i.succ from Fin.castSucc_lt_succ i)
  have f:flag O p (z+x.val)=true:=by rw [flag,Ordinal.flat_cell];exact (port_correct O p s x).mpr (order O p s i.castSucc).property
  have gap:CompactRank.count (flag O p) (z+y.val)=CompactRank.count (flag O p) (z+x.val+1):=by
    apply no_marks (flag O p) (by change x.val < y.val at lt;omega)
    intro k lo hi;let j:Fin b:=⟨k-z,by have:=y.isLt;omega⟩
    have eq:k=z+j.val:=by change k=z+(k-z);omega
    rw [eq,flag,Ordinal.flat_cell];apply no_between O p s i j
    · change x.val<k-z;omega
    · change k-z<y.val;omega
  rw [pin_number,pin_number]
  change CompactRank.count (flag O p) (z+y.val)=CompactRank.count (flag O p) (z+x.val)+1
  rw [gap,CompactRank.count,f];rfl

end Paper7.CircuitBlocks.Boundary.Source
#print axioms Paper7.CircuitBlocks.Boundary.Source.following_number

