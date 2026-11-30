import Paper7.MainGreedyHashPrice

/-! The original 3n-round preparation, priced on the actual binary requests.
The same frozen clause rows are valid for every subsequent literal marking.
The supplied sparse initial system retains its charged construction cost. -/
noncomputable section
namespace Paper7.MainGreedy
open DefinitionalCNF

structure Paid (m:ℕ) extends Result m where
  fee:ℕ

def install {n m:ℕ} (C:Fin m→Clause (Fin n)) (s:Service) (p:ℕ) (A:List (Row m)) (initialFee:ℕ):ℕ→Paid m
  | 0=>⟨⟨A,0⟩,initialFee⟩
  | j+1=>let prev:=install C s p A initialFee j
         let stage:=stagePaid C s p prev.systems
         ⟨⟨(stage.1.best.getD ([],0)).1::prev.systems,prev.calls+stage.1.calls⟩,prev.fee+stage.2⟩

theorem installed {n m p d k:ℕ} (C:Fin m→Clause (Fin n)) (s:Service) (hs:Correct n s) (A:List (Row m)) (mpos:0<m)
    (size:A.length≤3*n) (width:∀r∈A,r.length≤d) (D:∀i,(C i).length≤k) (initialFee tariff:ℕ)
    (service:∀(S:List (SparsePoly n)),S.length≤6*n→(∀q∈S,q.length≤2^k*max d p ∧ ∀u∈q,u.length≤k)→s.price (word S)≤tariff)
    (j:ℕ) (rounds:j≤3*n):
    let out:=install C s p A initialFee j
    out.systems=freeze (cube n) (violation C) p A j ∧ out.calls=j*(2*m)^p ∧
      out.fee ≤ initialFee+j*(prefixWork m p+(2*m)^p*(prepTime n k (max d p) (6*n)+tariff)):=by
  induction j with
  | zero=>simp [install,freeze]
  | succ j ih=>
    let v:=violation C
    let old:=freeze (cube n) v p A j
    have data (r:Row m) (hr:r∈rows m p): (r::old).length≤6*n ∧ ∀q∈r::old,q.length≤max d p:=
      candidate_size (cube n) v A j mpos (by omega) size width r hr
    have cost (r:Row m) (hr:r∈rows m p):s.price (word (compiled C (r::old)))≤tariff:=by
      apply service
      · simpa [compiled] using (data r hr).1
      · intro q hq;obtain ⟨t,ht,rfl⟩:=List.mem_map.mp hq
        have hh:=row_size C t k D
        exact ⟨hh.1.trans (Nat.mul_le_mul_left _ ((data r hr).2 _ ht)),hh.2⟩
    have before:=ih (by omega)
    have stage:=charged C s hs old k (max d p) (6*n) D (fun r hr=>(data r hr).1) (fun r hr=>(data r hr).2) tariff cost
    let f (r:Row m):=(alive (cube n) v (r::old)).length
    have calls: (stagePaid C s p old).1.calls=(2*m)^p:=by rw [stage.1];exact (selected (p:=p) f mpos).2.2.2
    refine ⟨?_,?_,?_⟩
    · change ((stagePaid C s p _).1.best.getD ([],0)).1::_=_
      rw [before.1];change ((stagePaid C s p old).1.best.getD ([],0)).1::old=_;rw [stage.1];rfl
    · change (install C s p A initialFee j).calls+(stagePaid C s p _).1.calls=_
      rw [before.2.1,before.1,calls,Nat.add_one_mul j]
    · change (install C s p A initialFee j).fee+(stagePaid C s p _).2≤_
      rw [before.1,Nat.add_one_mul j]
      exact (Nat.add_le_add before.2.2 stage.2).trans_eq (Nat.add_assoc ..)

theorem original_file {n p d k:ℕ} (F:CNF (Fin n)) (s:Service) (hs:Correct n s) (A:List (Row F.length))
    (pos:0<F.length) (vars:0<n) (size:A.length≤3*n) (width:∀r∈A,r.length≤d)
    (D:∀i,(F.get i).length≤k) (initialFee tariff:ℕ)
    (service:∀(S:List (SparsePoly n)),S.length≤6*n→(∀q∈S,q.length≤2^k*max d p ∧ ∀u∈q,u.length≤k)→s.price (word S)≤tariff)
    (distance:∀x,meets (violation F.get) A x=true→¬Holds F x→F.length≤p*hits (violation F.get x)):
    let output:=install F.get s p A initialFee (3*n)
    (∀x,zeroPred (compiled F.get output.systems) x=true ↔ Holds F x) ∧
      (∀(R:Type) [AddCommMonoid R] (mark:Assignment n→R),
        (((cube n).filter (zeroPred (compiled F.get output.systems))).map mark).sum=
          (((cube n).filter (model (violation F.get))).map mark).sum) ∧
      output.calls=3*n*(2*F.length)^p ∧ output.systems.length=A.length+3*n ∧
      output.fee ≤ initialFee+(3*n)*(prefixWork F.length p+(2*F.length)^p*(prepTime n k (max d p) (6*n)+tariff)):=by
  have equality:=installed F.get s hs A pos size width D initialFee tariff service (3*n) le_rfl
  have pure:=original F unweighted (fun _=>rfl) p A pos vars distance
  have abstract_:=built F.get unweighted (fun _=>rfl) p A (3*n) pos
  have same:=equality.1.trans abstract_.1.symm
  refine ⟨same ▸ pure.2.1,?_,equality.2.1,?_,equality.2.2⟩
  · intro R _ mark;rw [same,pure.1]
  · rw [equality.1];exact (structure_ (p:=p) (cube n) (violation F.get) A _ pos).1

end Paper7.MainGreedy
#print axioms Paper7.MainGreedy.original_file
