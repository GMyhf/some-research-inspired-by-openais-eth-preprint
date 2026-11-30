import Paper7.CircuitLanguageExplicitGateSemantics
import Paper7.CircuitLanguageExplicitLayout

/-! Walk the newest-first source gate records in actual topological
order and place six permanent bits per gate on the evaluation stack. -/
namespace Paper7.CircuitLanguages.Preparation.ExplicitFile
open NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree Interpreter Flat
open ResidueVerdict ExplicitStack

def oneGate (w g B base y first_ : Term k):Family (k+1):=
  let i:=ResidueSlices.index k
  let a:=gateAt first_.up g.up i B.up
  render (ExplicitGate.cells w.up i base.up y.up a B.up) (ExplicitGate.start base.up i)
def process (w g B base y first_ : Term k):Family k:=.each g (oneGate w g B base y first_)

def trial (w g B base y first_ : ℕ) (raw : ℤ→Bool):ℕ→(ℤ→Bool)
  | 0=>raw
  | i+1=>
    let before:=trial w g B base y first_ raw i
    stash before (base+6*i) (ExplicitGate.result before w i base y (offset first_ g i B) B)

theorem run_gate (w g B base y first_ : Term k) (v : Fin k→ℕ) (i : ℕ) (m p : ℤ→Bool)
    (active : i<g.eval v) (input_ : y.eval v+w.eval v≤base.eval v) (pins : w.eval v≤base.eval v)
    (table : first_.eval v+g.eval v*(6+2*B.eval v)≤base.eval v)
    (same : agree (base.eval v+6*i) p m):
    agree (base.eval v+6*(i+1)) (rows 0 p ((oneGate w g B base y first_).rows (extend v i)))
      (stash m (base.eval v+6*i) (ExplicitGate.result m (w.eval v) i (base.eval v) (y.eval v)
          (offset (first_.eval v) (g.eval v) i (B.eval v)) (B.eval v))):=by
  let j:=ResidueSlices.index k
  let v':=extend v i
  let a:=gateAt first_.up g.up j B.up
  let b:=ExplicitGate.start base.up j
  let ts:=ExplicitGate.cells w.up j base.up y.up a B.up
  have index_:j.eval v'=i:=by simp only [j,v',ResidueSlices.index,Term.eval,extend,Fin.lastCases_last]
  have h : b.eval v'=base.eval v+6*i:=by simp only [b,ExplicitGate.start,ExplicitGate.stride,Term.times_value,Term.plus,
    Term.eval,Bin.eval,v',Term.lifted,j,ResidueSlices.index,extend,Fin.lastCases_last]
  have loc:a.eval v'=offset (first_.eval v) (g.eval v) i (B.eval v):=by
    rw [gate_value,index_];simp only [v',Term.lifted]
  have len:y.up.eval v'+w.up.eval v'≤b.eval v':=by rw [h];simp only [v',Term.lifted];omega
  have visible:w.up.eval v'+j.eval v'≤b.eval v':=by rw [h,index_];simp only [v',Term.lifted];omega
  have width_ : a.eval v'+6+2*B.up.eval v'≤b.eval v':=by
    rw [h,loc];simp only [v',Term.lifted]
    have last_:=(span (first_.eval v) (g.eval v) i (B.eval v) active).trans table;omega
  have safe:=ExplicitGate.bounds w.up j base.up y.up a B.up v' len visible width_
  have done_:=all_ ts b v' m p safe (h ▸ same)
  have result_:=ExplicitGate.gate w.up j base.up y.up a B.up v' m len visible width_
  change memory v' ts (b.eval v') m=_ at result_
  rw [result_] at done_
  change agree (b.eval v'+6) _ _ at done_
  rw [h] at done_
  simp only [index_,loc,v',Term.lifted] at done_
  convert done_ using 1

theorem table_run (w g B base y first_ : Term k) (v : Fin k→ℕ) (m p : ℤ→Bool)
    (input_ : y.eval v+w.eval v≤base.eval v) (pins : w.eval v≤base.eval v)
    (table : first_.eval v+g.eval v*(6+2*B.eval v)≤base.eval v) (same : agree (base.eval v) p m):
    agree (base.eval v+6*g.eval v) (rows 0 p ((process w g B base y first_).rows v))
      (trial (w.eval v) (g.eval v) (B.eval v) (base.eval v) (y.eval v) (first_.eval v) m (g.eval v)):=by
  let step_:=fun i=>(oneGate w g B base y first_).rows (extend v i)
  have go (i : ℕ) (active : i≤g.eval v):
      agree (base.eval v+6*i) (rows 0 p ((List.range i).flatMap step_))
        (trial (w.eval v) (g.eval v) (B.eval v) (base.eval v) (y.eval v) (first_.eval v) m i):=by
    induction i with
    | zero=>exact same
    | succ i ih=>
      rw [List.range_succ,List.flatMap_append,List.flatMap_singleton,rows_append]
      exact run_gate w g B base y first_ v i _ _ (by omega) input_ pins table (ih (by omega))
  exact go (g.eval v) le_rfl

theorem original_prefix (w g B base y first_ : ℕ) (m : ℤ→Bool) (i : ℕ):
    agree base (trial w g B base y first_ m i) m:=by
  induction i with
  | zero=>intro _ _;rfl
  | succ i ih=>
    intro j hj;exact (old _ (base+6*i) _ j (by omega)).trans (ih j hj)

end Paper7.CircuitLanguages.Preparation.ExplicitFile
#print axioms Paper7.CircuitLanguages.Preparation.ExplicitFile.table_run


