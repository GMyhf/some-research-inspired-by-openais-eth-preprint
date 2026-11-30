import Paper7.CircuitLanguageExplicitStackList

namespace Paper7.CircuitLanguages.Preparation.ExplicitStack
open WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree

def Emits (v : Fin k→ℕ) (m : ℤ→Bool) (b : ℕ) : List Bool→List (Test k)→List Bool→Prop
  | _,[],[]=>True
  | pre,t::ts,x::xs=>t.value v (stash m b pre)=x ∧ Emits v m b (pre++[x]) ts xs
  | _,_,_=>False

theorem effects (v : Fin k→ℕ) (m : ℤ→Bool) (b : ℕ) (before : List Bool) (ts : List (Test k)) (xs : List Bool)
    (h : Emits v m b before ts xs):
    memory v ts (b+before.length) (stash m b before)=stash m b (before++xs):=by
  induction ts generalizing before xs with
  | nil=>cases xs with | nil=>simp [memory] | cons _ _=>contradiction
  | cons t ts ih=>
    cases xs with
    | nil=>contradiction
    | cons x xs=>
      have head_:=h.1
      have tail_:=ih (before++[x]) xs h.2
      simp only [memory,head_,←snoc]
      simpa only [List.length_append,List.length_cons,List.length_nil,Nat.zero_add,Nat.add_assoc,List.append_assoc,List.singleton_append] using tail_

end Paper7.CircuitLanguages.Preparation.ExplicitStack
#print axioms Paper7.CircuitLanguages.Preparation.ExplicitStack.effects
