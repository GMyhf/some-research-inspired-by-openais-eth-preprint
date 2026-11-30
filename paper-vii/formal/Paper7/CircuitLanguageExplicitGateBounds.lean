import Paper7.CircuitLanguageExplicitGate

namespace Paper7.CircuitLanguages.Preparation.ExplicitGate
open WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree ResidueVerdict ExplicitStack

theorem choice_safe (x y z : Formula k) (v : Fin k→ℕ) (n : ℕ)
    (hx:x.safe v n) (hy:y.safe v n) (hz:z.safe v n):(Formula.choose x y z).safe v n:=⟨⟨hx,hy⟩,hx,hz⟩
theorem byte_safe (a : Term k) (j : ℕ) (v : Fin k→ℕ) (N : ℕ) (cap : a.eval v+j<N):(bitAt a j).safe v N:=cap

theorem truth_safe (a h : Term k) (v : Fin k→ℕ) (N : ℕ) (field : a.eval v+6≤N) (stored : h.eval v+4≤N):
    (truth a h).safe v N:=by
  unfold truth applyOp
  repeat' first | apply choice_safe | exact byte_safe _ _ _ _ (by omega) | trivial

theorem valid_safe (a h base_ i : Term k) (v : Fin k→ℕ) (N : ℕ)
    (field : a.eval v+6≤N) (stored : h.eval v+2≤N) (past : (start base_ i).eval v≤N) :
    (good a h base_ i).safe v N:=by
  constructor
  · unfold previous Formula.tree;split
    · trivial
    · rename_i nonzero
      change (start base_ i).eval v-1<N
      have on:i.eval v≠0:=nonzero
      have eq:(start base_ i).eval v=base_.eval v+6*i.eval v:=rfl
      omega
  · unfold admissible
    repeat' first | apply choice_safe | exact byte_safe _ _ _ _ (by omega) | trivial

theorem locate_safe (w i base_ y a width : Term k) (v : Fin k→ℕ) (N : ℕ)
    (input_ : y.eval v+w.eval v≤N) (history : base_.eval v+6*i.eval v≤N)
    (bound : w.eval v+i.eval v≤N) (field : a.eval v+width.eval v≤N):
    let fetch_:=named y.up base_.up w.up i.up (ResidueSlices.index k)
    (Test.locate a width (w.plus i) (.fixed true)).safe v N ∧
    (Test.locate a width (w.plus i) fetch_).safe v N:=by
  refine ⟨⟨field,bound,fun _ _=>trivial⟩,field,bound,?_⟩
  intro l fits
  apply named_safe
  · simpa only [Term.lifted] using input_
  · simpa only [Term.lifted] using history
  · simpa only [ResidueSlices.index,Term.eval,extend,Fin.lastCases_last,Term.lifted] using fits

theorem bounds (w i base_ y a width : Term k) (v : Fin k→ℕ)
    (input_ : y.eval v+w.eval v≤(start base_ i).eval v)
    (bound : w.eval v+i.eval v≤(start base_ i).eval v) (field : a.eval v+6+2*width.eval v≤(start base_ i).eval v) :
    Safe v (cells w i base_ y a width) ((start base_ i).eval v):=by
  let h:=start base_ i
  let H:=h.eval v
  have hEq : (start base_ i).eval v=H:=rfl
  have hist : base_.eval v+6*i.eval v=H:=rfl
  let x:=offset a 6
  let z:=x.plus width
  have rx:x.eval v=a.eval v+6:=rfl
  have rz:z.eval v=a.eval v+6+width.eval v:=rfl
  change y.eval v+w.eval v≤H at input_
  change w.eval v+i.eval v≤H at bound
  change a.eval v+6+2*width.eval v≤H at field
  have atx (n : ℕ):=locate_safe w i base_ y x width v (H+n) (by omega) (by omega) (by omega) (by omega)
  have atz (n : ℕ):=locate_safe w i base_ y z width v (H+n) (by omega) (by omega) (by omega) (by omega)
  refine ⟨(atx 0).1,(atz 1).1,(atx 2).2,(atz 3).2,?_,?_,trivial⟩
  · apply truth_safe <;>change _≤H+4 <;>omega
  · apply valid_safe <;>change _≤H+5 <;>omega

end Paper7.CircuitLanguages.Preparation.ExplicitGate
#print axioms Paper7.CircuitLanguages.Preparation.ExplicitGate.bounds

