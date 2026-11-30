import Paper7.CircuitLanguageExplicitGateSemantics

namespace Paper7.CircuitLanguages.Preparation.ExplicitGate
open WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree ResidueVerdict ExplicitStack

def finish (w g base y a B : Term k):Family k:=
  let h:=start base g
  let read_:=Test.locate a B (w.plus g) (named y.up base.up w.up g.up (ResidueSlices.index k))
  both h (read_.code h) ((previous base g).source (next h))

theorem front (b i : Term k) (v : Fin k→ℕ) (m : ℤ→Bool):
    (previous b i).value v m=current m (b.eval v) (i.eval v):=by
  simp only [previous,current,UniformTableau.branch_value,UniformTableau.bit_value,start,stride,one,
    Term.times_value,Term.plus,Term.minus,Term.eval,Bin.eval];rfl

theorem front_safe (b i : Term k) (v : Fin k→ℕ): (previous b i).safe v ((start b i).eval v):=by
  unfold previous Formula.safe Formula.tree;split
  · trivial
  · rename_i yes;change (start b i).eval v-1<(start b i).eval v
    have positive:i.eval v≠0:=yes
    have eq:(start b i).eval v=b.eval v+6*i.eval v:=rfl
    omega

theorem finished (w g b y a B : Term k) (v : Fin k→ℕ) (m : ℤ→Bool)
    (pair_ : y.eval v+w.eval v≤b.eval v) (address : a.eval v+B.eval v≤b.eval v) :
    let h:=start b g
    let p:=ExplicitAddress.numeric m (a.eval v) (B.eval v)
    Works (h.eval v) (finish w g b y a B) h v m
      ((decide (p<w.eval v+g.eval v) && namedBit m (y.eval v) (b.eval v) (w.eval v) (g.eval v) p) &&
        current m (b.eval v) (g.eval v)):=by
  let h:=start b g
  have eq:h.eval v=b.eval v+6*g.eval v:=rfl
  have safe:=(locate_safe w g b y a B v (h.eval v) (by omega) (by omega) (by omega) (by omega)).2
  apply conjunction _ h v m le_rfl
  · rw [←(locate_bit a B w g y b v m).2]
    exact Test.actual _ h v m safe
  · rw [←front b g v m]
    exact formula _ _ _ v m (front_safe b g v) (Nat.le_add_right ..)

end Paper7.CircuitLanguages.Preparation.ExplicitGate
#print axioms Paper7.CircuitLanguages.Preparation.ExplicitGate.finished

