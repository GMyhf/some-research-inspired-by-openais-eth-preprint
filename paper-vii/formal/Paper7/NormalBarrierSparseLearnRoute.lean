import Paper7.NormalBarrierSparseLearnPath

namespace Paper7.NormalBarrier.SparseLearner
open CircuitEncoding NativeDfsControl.Files
open SparseRecognition (Support)
variable {w:ℕ} {C:Circuit (Fin w)} {k:ℕ} {s:Cursor w} {l:List (Cursor w)} {r:List (Support w)}
theorem entry (p:Path C k s l r):l[0]?=some s:=by cases p <;>rfl
theorem nextEntry (p:Path C k s l r) (i:ℕ) (hi:i<l.length):
    runStep C k l[i]=(match l[i+1]? with|some z=>Signal.live z|none=>Signal.done_ r):=by
  induction p generalizing i with
  | last_ h=>simp at hi;subst i;exact h
  | @step_ a b l r h path ih=>
    cases i with
    | zero=>change runStep C k a=(match l[0]? with|some z=>Signal.live z|none=>Signal.done_ r);rw [entry path];exact h
    | succ i=>
      have lt:i<l.length:=by simpa using hi
      exact ih i lt

def page (C:Circuit (Fin w)) (k:ℕ) (l:List (Cursor w)) (r:List (Support w)) (j:ℕ):Word:=
  match l[j]? with|some c=>state ⟨w,C,k,c⟩|none=>found r
def halted (l:List (Cursor w)) (i:ℕ):Bool:=decide (l.length ≤ i)
theorem pages (C:Circuit (Fin w)) (k:ℕ) (p:Path C k s l r):
    page C k l r 0=state ⟨w,C,k,s⟩ ∧ page C k l r l.length=found r ∧
    ∀i (hi:i<l.length),output ⟨w,C,k,l[i]⟩=halted l (i+1)::page C k l r (i+1):=by
  refine ⟨by rw [page,entry p],by simp [page],?_⟩
  intro i hi;let a:Case:=⟨w,C,k,l[i]⟩;have step_:=nextEntry p i hi;change next a=_ at step_
  change encode a (next a)=_
  by_cases more:i+1<l.length
  · rw [List.getElem?_eq_getElem more] at step_;rw [step_];simp [page,halted,more,a,encode,withCursor]
  · have last_:l.length ≤ i+1:=by omega
    rw [List.getElem?_eq_none last_] at step_;rw [step_];simp [page,halted,last_,encode]

end Paper7.NormalBarrier.SparseLearner
#print axioms Paper7.NormalBarrier.SparseLearner.pages

