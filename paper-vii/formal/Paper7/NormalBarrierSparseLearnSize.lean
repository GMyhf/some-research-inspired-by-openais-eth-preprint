import Paper7.NormalBarrierSparseLearnPath
import Paper7.NativeDfsLeafProductLoop

namespace Paper7.NormalBarrier.SparseLearner
open LowWeight LowWeight.Physical CircuitEncoding NativeDfsControl.Files NativeDfsLeaf.Product
open SparseRecognition (Support)

theorem tuple_bound (f:Fin k→ℕ) (N:ℕ) (bound:∀j,f j≤N):(tuple f).length≤k*(2*N+1):=by
  induction k with
  | zero=>simp [tuple]
  | succ k ih=>
    have rest:=ih (f∘Fin.succ) (fun j=>bound j.succ)
    change (pair (tally (f 0)) (tuple (f∘Fin.succ))).length≤_
    rw [pair_size,tally,List.length_replicate,Nat.succ_mul k (2*N+1)];have fst_:=bound 0;omega

def lengthBase (C:Circuit (Fin w)) (t k:ℕ):=(sourceFile C).length+w+t+k
def boundFile (N:ℕ):=128*(N+1)^2

theorem state_bound (C:Circuit (Fin w)) (t k:ℕ) (s:Cursor w) (h:Bound t s):
    (state ⟨w,C,k,s⟩).length≤boundFile (lengthBase C t k):=by
  let a:Case:=⟨w,C,k,s⟩;let N:=lengthBase C t k
  have le:(sourceFile C).length+w+t+k=N:=rfl
  have total:=h.total;have pos:=h.pos
  have ids:∀i,numbers a i≤N:=by intro i;fin_cases i <;>dsimp [numbers,a] <;>omega
  have hdr:=tuple_bound (numbers a) N ids
  change (bundle (numbers a) _ _ (sourceFile C) (asList s.Z) (asList s.O) (masks s.terms)).length≤boundFile N
  simp only [bundle,pair_size,List.length_singleton,asList,List.length_ofFn,masks_size]
  have prod:=Nat.mul_le_mul (show s.terms.length≤N by omega) (show w≤N by omega)
  change (tuple (numbers a)).length≤5*(2*N+1) at hdr
  unfold boundFile;nlinarith [Nat.le_mul_self N]

theorem found_bound (C:Circuit (Fin w)) (t k:ℕ) (ts:List (Support w)) (h:ts.length≤t):
    (found ts).length≤boundFile (lengthBase C t k):=by
  let N:=lengthBase C t k;have eq:(sourceFile C).length+w+t+k=N:=rfl
  simp only [found,pair_size,tally,List.length_replicate,masks_size]
  have prod:=Nat.mul_le_mul (show ts.length≤N by omega) (show w≤N by omega)
  change _≤128*(N+1)^2;nlinarith [Nat.le_mul_self N]

end Paper7.NormalBarrier.SparseLearner
#print axioms Paper7.NormalBarrier.SparseLearner.state_bound
#print axioms Paper7.NormalBarrier.SparseLearner.found_bound

