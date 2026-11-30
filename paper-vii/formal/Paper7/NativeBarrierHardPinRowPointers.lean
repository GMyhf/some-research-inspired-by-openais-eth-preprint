import Paper7.NativeBarrierHardPinFlat

namespace Paper7.NativeHardPins.Sparse
open DefinitionalCNF
open scoped BigOperators
structure Pointers where
  at_:ℕ→ℕ
  total:ℕ
  ops:ℕ
def rowPointers:(n:ℕ)→(Fin n→ℕ)→Pointers
  | 0,_=>⟨fun _=>0,0,1⟩
  | n+1,f=>
    let m:=rowPointers n (fun k=>f k.castSucc)
    ⟨fun i=>if i=n then m.total else m.at_ i,m.total+f (Fin.last n),m.ops+5⟩
theorem totals (n:ℕ) (f:Fin n→ℕ):(rowPointers n f).total=∑i,f i ∧ (rowPointers n f).ops=5*n+1:=by
  induction n with
  | zero=>simp [rowPointers]
  | succ n ih=>
    have h:=ih (fun k=>f k.castSucc)
    constructor
    · change (rowPointers n (fun k=>f k.castSucc)).total+f (Fin.last n)=∑i,f i
      rw [h.1];exact (Fin.sum_univ_castSucc f).symm
    · change (rowPointers n (fun k=>f k.castSucc)).ops+5=5*(n+1)+1;rw [h.2];omega

theorem pointer (f:Fin n→ℕ) (i:Fin n):(rowPointers n f).at_ i.val=∑k:Fin i.val,f (k.castLE i.isLt.le):=by
  induction n with
  | zero=>exact i.elim0
  | succ n ih=>
    refine Fin.lastCases ?_ (fun t=>?_) i
    · change (if n=n then (rowPointers n (fun k=>f k.castSucc)).total else _)=_
      rw [if_pos rfl,(totals _ _).1];rfl
    · change (if t.val=n then _ else (rowPointers n (fun k=>f k.castSucc)).at_ t.val)=_
      rw [if_neg (Nat.ne_of_lt t.isLt),ih];rfl

theorem row_address (F:CNF V) (p:CNFCloning.Position F):
    (rowPointers F.length (fun c=>F[c].length)).at_ p.1.val+p.2.val=(order F p).val:=by
  rw [pointer];exact (finSigmaFinEquiv_apply (n:=fun c:Fin F.length=>F[c].length) p).symm

theorem literal_read (F:CNF V) (p:CNFCloning.Position F):
    let ptr:=(rowPointers F.length (fun c=>F[c].length)).at_ p.1.val+p.2.val
    (flatOwners F)[ptr]?=some (CNFCloning.owner F p):=by
  dsimp only;rw [row_address]
  have cap:(order F p).val<(flatOwners F).length:=by rw [flat_length];exact (order F p).isLt
  rw [List.getElem?_eq_getElem cap];exact congrArg some (flat_at F p)

end Paper7.NativeHardPins.Sparse
#print axioms Paper7.NativeHardPins.Sparse.literal_read
#print axioms Paper7.NativeHardPins.Sparse.totals

