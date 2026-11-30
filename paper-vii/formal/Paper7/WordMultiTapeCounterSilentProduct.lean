import Paper7.WordMultiTapeCounterOutputRebase
import Paper7.WordMultiTapePersistentBanks

/-! Two counter programs read the same actual source head while using
disjoint register banks and one append tape. When one pass is silent,
the whole emitted sequence is exactly that of the other pass. -/
namespace Paper7.WordSimulation.MultiTape.CounterCode.Fold.Product
open Stmt Call

def bank (s : Store Z k) (t : Store Z h) (os : List Z):=pack s.reg (withOut t os)
def combine (f : X→Stmt Z k) (g : X→Stmt Z h) (x : X):Stmt Z (k+h+1):=
  .seq (Stmt.Placement.rename (parentBank k h) (f x)) (Stmt.Placement.rename (localBank k h) (g x))

theorem idle_run {c : Stmt Z k} {s t : Store Z k} (work : Does c s n t) (same : s.out=t.out) (os : List Z) :
    Does c (withOut s os) n (withOut t os):=by
  obtain ⟨a,e,_,run_⟩:=work.rebase
  have len:=congrArg List.length (same.trans e)
  simp only [List.length_append] at len
  have nil : a=[]:=List.length_eq_zero_iff.mp (by omega)
  simpa only [nil,List.append_nil] using run_ os

theorem quiet_split {c : Stmt Z k} {f : X→Stmt Z k} {s t v : Store Z k} (head_ : Does c s n t)
    (tail : Pass f t xs u v) (eq : s.out=v.out) : s.out=t.out ∧ t.out=v.out:=by
  obtain ⟨a,h,_,_⟩:=head_.rebase
  obtain ⟨b,p,_⟩:=tail.emissions
  have len:=congrArg List.length (eq.trans (p.trans (congrArg (·++b) h)))
  simp only [List.length_append] at len
  have nil : a=[]:=List.length_eq_zero_iff.mp (by omega)
  have done_ : s.out=t.out:=by simpa only [nil,List.append_nil] using h.symm
  exact ⟨done_,done_.symm.trans eq⟩

theorem quiet_right {f : X→Stmt Z k} {g : X→Stmt Z h} {s t : Store Z k} {a b : Store Z h}
    (left_ : Pass f s xs n t) (right_ : Pass g a xs u b) (silent : a.out=b.out) :
    ∃v,v≤n+u ∧ Pass (combine f g) (bank s a s.out) xs v (bank t b t.out):=by
  induction left_ generalizing a b u with
  | nil s=>cases right_;exact ⟨0,le_rfl,Pass.nil _⟩
  | @cons x s n t' xs n' t l _ ih=>
    cases right_ with
    | @cons _ _ u m _ u' _ r rest=>
      obtain ⟨same,later⟩:=quiet_split r rest silent
      have first_ : Does (combine f g x) (bank s a s.out) (n+u) (bank t' m t'.out):=
        Does.seq (preserve_child a.reg l) (local_run t'.reg (idle_run r same t'.out))
      obtain ⟨v,hv,more⟩:=ih rest later
      exact ⟨(n+u+1)+v,by omega,Pass.cons first_ more⟩

theorem quiet_left {f : X→Stmt Z k} {g : X→Stmt Z h} {s t : Store Z k} {a b : Store Z h}
    (left_ : Pass f s xs n t) (right_ : Pass g a xs u b) (silent : s.out=t.out) :
    ∃v,v≤n+u ∧ Pass (combine f g) (bank s a a.out) xs v (bank t b b.out):=by
  induction left_ generalizing a b u with
  | nil s=>cases right_;exact ⟨0,le_rfl,Pass.nil _⟩
  | @cons x s n t' xs n' t l tail ih=>
    cases right_ with
    | @cons _ _ u m _ u' _ r rest=>
      obtain ⟨same,later⟩:=quiet_split l tail silent
      have first_ : Does (combine f g x) (bank s a a.out) (n+u) (bank t' m m.out):=
        Does.seq (preserve_child a.reg (idle_run l same a.out)) (local_run t'.reg r)
      obtain ⟨v,hv,more⟩:=ih rest later
      exact ⟨(n+u+1)+v,by omega,Pass.cons first_ more⟩

end Paper7.WordSimulation.MultiTape.CounterCode.Fold.Product
#print axioms Paper7.WordSimulation.MultiTape.CounterCode.Fold.Product.quiet_right
#print axioms Paper7.WordSimulation.MultiTape.CounterCode.Fold.Product.quiet_left
