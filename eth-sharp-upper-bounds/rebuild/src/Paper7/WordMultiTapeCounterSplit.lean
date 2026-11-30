import Paper7.WordMultiTapeCounterStream

/-! Split an actual finite input pass at any physical input boundary. -/
namespace Paper7.WordSimulation.MultiTape.CounterCode.Fold
open Stmt

theorem Pass.cut (f : X→Stmt Z k) (xs ys : List X) {s t : Store Z k} {n : ℕ} (ran : Pass f s (xs++ys) n t) :
    ∃m u v,n=u+v ∧ Pass f s xs u m ∧ Pass f m ys v t:=by
  induction xs generalizing s n with
  | nil=>exact ⟨s,0,n,(Nat.zero_add n).symm,.nil s,ran⟩
  | cons x xs ih=>
    cases ran with
    | @cons _ _ h mid _ j _ step rest=>
      obtain ⟨m,u,v,fee,p,q⟩:=ih rest
      exact ⟨m,h+1+u,v,by omega,.cons step p,q⟩

end Paper7.WordSimulation.MultiTape.CounterCode.Fold
#print axioms Paper7.WordSimulation.MultiTape.CounterCode.Fold.Pass.cut
