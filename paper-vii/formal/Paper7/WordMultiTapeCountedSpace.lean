import Paper7.WordMultiTapeCountedOutput

/-! A physical subprogram counts every emitted symbol on a fresh head.
Its source registers occupy a genuine prefix of the larger register bank;
all registers and the actual output stream outside that prefix survive. -/
namespace Paper7.WordSimulation.MultiTape.CounterCode.Stmt.Emitter.Counted
open MultiTape.Placement
variable {a b k K : ℕ}

def extent (w : Space K (a+2+b)):=w.first+a+1
def prefix_ (w : Space K (a+2+b)):Layout (extent w) K:=.prefix (by have:=w.fits;unfold extent;omega)
def result (w : Space K (a+2+b)):Fin K:=⟨extent w,by have:=w.fits;unfold extent;omega⟩
def param (p : Fin k→Fin K) (w : Space K (a+2+b)) (i : Fin k):Fin (extent w):=
  if h:(p i).val<extent w then ⟨(p i).val,h⟩ else ⟨0,by unfold extent;omega⟩
def subspace (w : Space K (a+2+b)):Space (extent w) a:=⟨w.first,by unfold extent;omega⟩
def nextSpace (w : Space K (a+2+b)):=w.later (a+2) b le_rfl
def extended (p : Fin k→Fin K) (w : Space K (a+2+b)):Fin (k+1)→Fin K:=Fin.lastCases (result w) p

theorem outside_ (w : Space K (a+2+b)):(prefix_ w).lookup (result w)=none:=by simp [prefix_,Layout.prefix,result]
theorem at_param (p : Fin k→Fin K) (w : Space K (a+2+b)) (outer:Before p w) (i : Fin k):
    (prefix_ w).slot (param p w i)=p i:=by
  apply Fin.ext;have h:(p i).val<extent w:=by have:=outer i;unfold extent;omega
  simp [param,h,prefix_,Layout.prefix]
theorem param_before (p : Fin k→Fin K) (w : Space K (a+2+b)) (out:Before p w):Before (param p w) (subspace w):=by
  intro i;have v:=congrArg Fin.val (at_param p w out i)
  exact v.trans_lt (out i)
theorem raw_count_zero (s : Store Z K) (w : Space K (a+2+b)) (clean:Clear s w):s.reg (result w)=0:=by
  exact clean ⟨a+1,by omega⟩

def sourceStmt (A : Printer X k) {b : ℕ} (p : Fin k→Fin K) (w : Space K (A.scratch+2+b)):Stmt Z K:=
  redirect (prefix_ w) (result w) (A.stmt (param p w) (subspace w))

theorem measured (A : Printer X k) {b : ℕ} (p : Fin k→Fin K) (w : Space K (A.scratch+2+b))
    (s : Store Z K) (N : ℕ) (out:Before p w) (clean:Clear s w) (limit:Limited s p N):
    ∃t,t≤A.fee.eval N ∧ (A.text (s.reg ∘ p)).length≤t ∧
      Does (sourceStmt A p w) s t (s.set (result w) (A.text (s.reg ∘ p)).length):=by
  let E:=prefix_ w
  let q:=param p w
  let low:=subspace w
  let small:Store X (extent w):=original E s
  have args:small.reg ∘ q=s.reg ∘ p:=by funext i;change s.reg (E.slot (q i))=s.reg (p i);rw [at_param p w out]
  have clear_:Clear small low:=by
    intro i
    exact clean ⟨i.val,by have:=i.isLt;omega⟩
  have bound:Limited small q N:=fun i=>(congrFun args i).le.trans (limit i)
  obtain ⟨t,ht,does⟩:=A.run q low small N (param_before p w out) clear_ bound
  rw [args] at does
  obtain ⟨xs,eq,len,_⟩:=does.rebase
  change []++A.text (s.reg ∘ p)=[]++xs at eq
  have ls:(A.text (s.reg ∘ p)).length≤t:=(congrArg List.length (List.append_cancel_left eq)).le.trans len
  have physical:=same_time does E (result w) (outside_ w) s
  rw [restored,raw_count_zero s w clean,Nat.zero_add] at physical
  change Does _ (state E (result w) s (original E s:Store X (extent w))) t _ at physical
  rw [fresh] at physical
  exact ⟨t,ht,ls,physical⟩

end Paper7.WordSimulation.MultiTape.CounterCode.Stmt.Emitter.Counted
#print axioms Paper7.WordSimulation.MultiTape.CounterCode.Stmt.Emitter.Counted.measured
