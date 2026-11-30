import Paper7.WordMultiTapeCounterStream

namespace Paper7.WordSimulation.MultiTape.CounterCode.Fold
open Stmt

def Bounded (code : X→Stmt Z k) (fee : ℕ) (s : Store Z k) (xs : List X) (t : Store Z k):=
  ∃n,n≤xs.length*fee ∧ Pass code s xs n t

theorem empty_pass (f : X→Stmt Z k) (F : ℕ) (s : Store Z k) : Bounded f F s [] s:=⟨0,Nat.zero_le _,Pass.nil _⟩

theorem single_pass {f : X→Stmt Z k} {x : X} (h : Does (f x) s n t) (limit : n+1≤K) : Bounded f K s [x] t:=by
  refine ⟨n+1,by simpa using limit,?_⟩
  simpa using Pass.cons h (Pass.nil t)

theorem Bounded.append {f : X→Stmt Z k} (p : Bounded f F s xs m) (q : Bounded f F m ys t) :
    Bounded f F s (xs++ys) t:=by
  obtain ⟨u,hu,a⟩:=p
  obtain ⟨v,hv,b⟩:=q
  exact ⟨u+v,by rw [List.length_append,Nat.add_mul];exact Nat.add_le_add hu hv,a.join b⟩

theorem Bounded.repeat_same {f : X→Stmt Z k} {x : X} (single : Bounded f F s [x] s) (n : ℕ) : Bounded f F s (List.replicate n x) s:=by
  induction n with
  | zero=>exact empty_pass .. 
  | succ n ih=>exact single.append ih

end Paper7.WordSimulation.MultiTape.CounterCode.Fold
#print axioms Paper7.WordSimulation.MultiTape.CounterCode.Fold.Bounded.append
