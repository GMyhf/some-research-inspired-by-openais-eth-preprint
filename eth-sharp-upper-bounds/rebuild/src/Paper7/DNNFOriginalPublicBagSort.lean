import Paper7.DNNFOriginalPublicBagSeed

/-! The complete numeric Boolean-row program for one original bag.
The recursive record sequence processes the original names from last
to first, exactly as the sparse insertion block does. Input fields and
all previously completed bag memory below this bank are preserved. -/
namespace Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.BagScan
open WordSimulation WordSimulation.MultiTape WordSimulation.MultiTape.Interpreter

def insertion (slot carry t a w x : ℕ):=seed x carry a++sweep carry t a w slot
def sortRows (slot carry t a w : ℕ) : ℕ→ℕ→List Row
  | 0,_=>[]
  | q+1,x=>sortRows slot carry t a w q (x+(a+1))++insertion slot carry t a w x

def raw (m : ℤ→Bool) (x a q : ℕ) (z : Fin q×Fin a):=m (location x a z.1.val+z.2.val:ℕ)

theorem sort_low (m : ℤ→Bool) (slot carry t a w q x : ℕ) (space : location slot a w≤carry) (fit_ : carry+a+1≤t) (j : ℕ) (below : j<slot) :
    rows 0 m (sortRows slot carry t a w q x) j=m j := by
  have slotFit : slot≤carry:=(Nat.le_add_right _ _).trans space
  induction q generalizing x with
  | zero=>rfl
  | succ q ih=>
    rw [sortRows,Flat.rows_append,insertion,Flat.rows_append]
    rw [sweep_low _ slot carry t a w space fit_ _ below,seed_low _ x carry a _ (by omega),ih]

def initialWord (v : Fin (q+1)×Fin a→Bool) : Port a→Bool | .present=>true | .bit j=>v (0,j)
def tailWords (v : Fin (q+1)×Fin a→Bool) (z : Fin q×Fin a):=v (z.1.succ,z.2)

theorem sort_succ (v : Fin (q+1)×Fin a→Bool) (w : ℕ) :
    (sortBlock a w (q+1)).run v=(putBlock a w).run (Sum.elim (initialWord v) ((sortBlock a w q).run (tailWords v))) := by
  change (putBlock a w).run _=_
  congr 1
  funext z
  rcases z with (_|j)|z
  · rfl
  · simp [oneWord,Block.run,initialWord]
  · rfl

theorem sorted (m : ℤ→Bool) (slot carry t a w q x : ℕ) (space : location slot a w≤carry) (fit_ : carry+a+1≤t)
    (fields : location x a q≤slot) (positive : 0<slot) (mark : m 0=true)
    (blank : ∀i : Fin w,∀p : Port a,word m (location slot a i.val) p=false) :
    ∀i : Fin w,∀p : Port a,word (rows 0 m (sortRows slot carry t a w q x)) (location slot a i.val) p=
      (sortBlock a w q).run (raw m x a q) (i,p) := by
  have upper : slot≤carry:=(Nat.le_add_right _ _).trans space
  induction q generalizing x with
  | zero=>exact blank
  | succ q ih=>
    let x':=x+(a+1)
    let v:=raw m x a (q+1)
    let M:=rows 0 m (sortRows slot carry t a w q x')
    let N:=rows 0 M (seed x carry a)
    have spanTail : location x' a q≤slot:=by rw [show location x' a q=location x a (q+1) from next_slot x a q];exact fields
    have sourceEnd : x+a+1≤slot:=by
      have low : x'≤location x' a q:=Nat.le_add_right _ _
      exact (Nat.add_assoc x a 1).le.trans (low.trans spanTail)
    have pull (i : ℕ) (hi : i<slot) : M i=m i:=sort_low m slot carry t a w q x' space fit_ i hi
    have sew:=seed_word M x carry a (by omega) (by omega)
    have remaining : tailWords v=raw m x' a q:=by
      funext z;rcases z with ⟨i,j⟩
      change m (location x a i.succ.val+j.val:ℕ)=m (location x' a i.val+j.val:ℕ)
      rw [next_slot];rfl
    have verified:=ih x' spanTail
    have start : bank N slot carry a w=Sum.elim (initialWord v) ((sortBlock a w q).run (tailWords v)):=by
      funext z
      rcases z with (_|j)|z
      · exact (sew .present).trans ((pull 0 positive).trans mark)
      · have inRange : x+j.val<slot:=by have:=j.isLt;omega
        have trueBit:= (sew (.bit j)).trans (pull _ inRange)
        simpa [initialWord,v,raw,location,rawAddress] using trueBit
      · rcases z with ⟨i,p⟩
        have low:= (span slot a w i p).2.trans_le space
        change N (spot (location slot a i.val) p)=_
        rw [remaining]
        exact (seed_low M x carry a _ low).trans (verified i p)
    intro i p
    have insert_:=sweep_value N slot carry t a w space fit_ i p
    rw [start,←sort_succ] at insert_
    change rows 0 m (sortRows slot carry t a w (q+1) x) _=_
    rw [sortRows,Flat.rows_append,insertion,Flat.rows_append]
    exact insert_

end Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.BagScan
#print axioms Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.BagScan.sorted
