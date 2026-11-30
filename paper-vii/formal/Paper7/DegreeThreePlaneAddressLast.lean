import Paper7.DegreeThreePlaneAddressTerms

/-! The source scans select exactly the latest earlier change to a variable
port or track. The two ends of every inserted ladder are therefore computed
from its ordinal and the actual prior change. -/
noncomputable section
namespace Paper7.DegreeThreeHamiltonian.PlaneCross.Address
open scoped Classical BigOperators
open Finset Ordinals SourceAddress
variable {p:Input} {k:ℕ}

theorem empty_test (S:Finset (A p)):((∑j,bit (j∈S))=0) ↔ S=∅:=by
  rw [bit_test];exact Finset.eq_empty_iff_forall_notMem.symm
theorem max_test (S:Finset (A p)) (h:A p):((∑a,bit (a∈S)*bit (key p h<key p a))=0) ↔ ∀a∈S,key p a≤key p h:=by
  simp only [bit_mul,bit_test,not_and,not_lt]
theorem eval_same (v:Vars k p) (a b:Term k):(same a b).eval p v=bit (a.eval p v=b.eval p v):=by
  by_cases h:a.eval p v=b.eval p v <;> simp [same,equal,num,bit,h]
theorem eval_lastUse (v:Vars k p) (i h:Fin k):(lastUse i h).eval p v=
    let S:=active p (rank p (v i)).val (fun a=>Compiler.owner p a=Compiler.owner p (v i))
    bit (v h∈S ∧ ∀a∈S,key p a≤key p (v h)):=by
  change (reuse i h).eval p v*(same (hasLater reuse i h) (num 0)).eval p v=_
  rw [eval_reuse,eval_same]
  change _*bit ((∑a,(reuse i.succ 0).eval p (Fin.cons a v)*(prior h.succ 0).eval p (Fin.cons a v))=0)=_
  simp only [eval_reuse,eval_prior,Fin.cons_zero,Fin.cons_succ,bit_mul,bit_test,not_and,not_lt]
theorem eval_lastCut (v:Vars k p) (i j h:Fin k):(lastCut i j h).eval p v=
    let S:=active p (rank p (v i)).val (fun a=>cuts p a (v j))
    bit (v h∈S ∧ ∀a∈S,key p a≤key p (v h)):=by
  change (recuts i j h).eval p v*(same (total (mul_ (recuts i.succ j.succ 0) (prior h.succ 0))) (num 0)).eval p v=_
  rw [eval_recuts,eval_same]
  change _*bit ((∑a,(recuts i.succ j.succ 0).eval p (Fin.cons a v)*(prior h.succ 0).eval p (Fin.cons a v))=0)=_
  simp only [eval_recuts,eval_prior,Fin.cons_zero,Fin.cons_succ,bit_mul,bit_test,not_and,not_lt]
theorem eval_leftSlot (v:Vars k p) (i:Fin k):(leftSlot i).eval p v=ownerSlot p (rank p (v i)).val (Compiler.owner p (v i)):=by
  unfold ownerSlot
  rw [latest_sum]
  change (same (total (reuse i.succ 0)) (num 0)).eval p v*(baseN p+(Compiler.owner p (v i)).val)+
    (∑a,(lastUse i.succ 0).eval p (Fin.cons a v)*
       ((slots 0).eval p (Fin.cons a v)+16*(count_ 0).eval p (Fin.cons a v)+1))=_
  rw [eval_same]
  change bit ((∑a,(reuse i.succ 0).eval p (Fin.cons a v))=0)*_+_=_
  simp only [eval_reuse,eval_lastUse,Fin.cons_zero,Fin.cons_succ,eval_size,eval_count,empty_test,weighted]
  congr 1
  · split_ifs <;>simp_all
  · apply Finset.sum_congr rfl;intro a _;split_ifs <;>simp_all
theorem eval_railSlot (v:Vars k p) (i j:Fin k) (r:Fin 4):(railSlot i j r).eval p v=rail p (rank p (v i)).val (v j) r:=by
  unfold rail
  rw [latest_sum]
  change (same (total (recuts i.succ j.succ 0)) (num 0)).eval p v*
      ((slots j).eval p v+72*(count_ j).eval p v+(rung r).val)+
    (∑a,(lastCut i.succ j.succ 0).eval p (Fin.cons a v)*
      ((slots 0).eval p (Fin.cons a v)+4*(delta 0 j.succ r).eval p (Fin.cons a v)+(if r.val%2=1 then 3 else 0)))=_
  rw [eval_same]
  change bit ((∑a,(recuts i.succ j.succ 0).eval p (Fin.cons a v))=0)*_+_=_
  simp only [eval_recuts,eval_lastCut,Fin.cons_zero,Fin.cons_succ,eval_size,eval_count,eval_delta,empty_test,weighted]
  congr 1
  · split_ifs <;>simp_all
  · apply Finset.sum_congr rfl;intro a _;split_ifs <;>simp_all
def clauseSlot (p:Input) (i:A p):ℕ:=
  (Initial.record p.n p.m).signal (Initial.labelIds p.n p.m (.inr (finProdFinEquiv.symm i)))
def first (p:Input) (i:A p) (d:ℕ):ℕ:=if d=0 then ownerSlot p (rank p i).val (Compiler.owner p i)
  else sizeAt p (rank p i).val+4*(d-1)+2
def last_ (p:Input) (i:A p) (d:ℕ):ℕ:=if d=4*C p i then clauseSlot p i else sizeAt p (rank p i).val+4*d+1
theorem eval_linkA (v:Vars k p) (i:Fin k) (d:Term k):(linkA i d).eval p v=first p (v i) (d.eval p v):=by
  by_cases zero:d.eval p v=0 <;>simp [linkA,first,equal,num,plus_,times,mul_,minus_,zero,eval_leftSlot,eval_size]
theorem eval_linkB (v:Vars k p) (i:Fin k) (d:Term k):(linkB i d).eval p v=last_ p (v i) (d.eval p v):=by
  by_cases top:d.eval p v=4*C p (v i) <;>simp [linkB,last_,clauseSlot,clause_,equal,num,plus_,times,mul_,top,eval_count,eval_size]
end Paper7.DegreeThreeHamiltonian.PlaneCross.Address
#print axioms Paper7.DegreeThreeHamiltonian.PlaneCross.Address.eval_leftSlot
#print axioms Paper7.DegreeThreeHamiltonian.PlaneCross.Address.eval_railSlot

