import Paper7.QuadraticVerifierPhysicalGateRun

namespace Paper7.QuadraticVerifier.RankReduction.Physical.GateQueries
open SharedCircuit CircuitEncoding CircuitLanguages.Preparation
open WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree Interpreter

def Source.target (s : Source w g) (r : ℕ):Fin g:=
  if h:r<SelectedIndex.count s.cut then ((SelectedIndex.index s.cut).symm ⟨r,h⟩).val else s.output
def route (e : Board k) (row d : Term k):Family k:=
  let st:=stack e d;let p:=port e d
  .branch row e.T (pick e.G e.B e.output st e.W (e.W.plus e.G) p)
    (pick e.G e.B (labelBase e.names_ e.B row) st (.constant 0) e.G p)

theorem routed (e : Board k) (row d : Term k) (v : Fin k→ℕ) (m : ℤ→Bool) (s : Source w g)
    (dim : s.Dimensions e v) (fit : e.Fits v (d.eval v)) (raw : s.Loaded e v m) (bounded : row.eval v≤e.T.eval v):
    let out:=rows 0 m ((route e row d).rows v)
    out ((port e d).eval v)=m (ExplicitFile.index_ ((stack e d).eval v) g (s.target (row.eval v)).val) ∧ agree ((port e d).eval v) out m:=by
  let st:=stack e d;let z:=port e d;let t:=SelectedIndex.count s.cut;let r:=row.eval v
  have A:=ins e d v;have S:=sp e d v;have Z:=spEnd e d v
  have w_:=dim.inputs;have g_:=dim.gates;have t_:=dim.cuts
  have room:d.eval v≤z.eval v:=by change d.eval v≤(port e d).eval v;omega
  have pool:e.W.eval v+e.G.eval v≤z.eval v:=by change _≤(port e d).eval v;omega
  let q:=s.target r;let q':Fin (e.G.eval v):=q.cast g_.symm
  have qq:q'.val=q.val:=rfl
  by_cases end_:row.eval v=e.T.eval v
  · have rt:r=t:=end_.trans t_
    have value:q=s.output:=by simp [q,Source.target,rt,t]
    have named:ExplicitAddress.numeric m (e.output.eval v) (e.B.eval v)=e.W.eval v+q'.val:=by rw [qq,value,w_,raw.output]
    have got:=typed_pick e.G e.B e.output st e.W (e.W.plus e.G) z v m q' pool (fit.out.trans room)
      (by rw [spEnd]) named (by change e.W.eval v+q'.val<e.W.eval v+e.G.eval v;exact Nat.add_lt_add_left q'.isLt _)
    simp only [route,Family.rows,if_pos end_]
    simpa only [g_,qq] using got
  · have small:r<e.T.eval v:=Nat.lt_of_le_of_ne bounded end_
    have h:r<SelectedIndex.count s.cut:=small.trans_eq t_
    have value:q.val=name s.cut r:=by simp only [q,Source.target,name,dif_pos h]
    have field:(labelBase e.names_ e.B row).eval v+e.B.eval v≤z.eval v:=by
      rw [labelBase_value];exact ((limit _ _ _ _ small).trans fit.names).trans room
    have named:ExplicitAddress.numeric m ((labelBase e.names_ e.B row).eval v) (e.B.eval v)=0+q'.val:=by
      rw [labelBase_value,qq,value,Nat.zero_add];exact raw.labels _ small
    have got:=typed_pick e.G e.B (labelBase e.names_ e.B row) st (.constant 0) e.G z v m q'
      (by omega) field (by rw [spEnd]) named (by change 0+q'.val<_;simpa only [Nat.zero_add] using q'.isLt)
    simp only [route,Family.rows,if_neg end_]
    simpa only [g_,qq] using got

def Source.probeBit (s : Source w g) (r a b : ℕ):Bool:=
  let val_:=(s.values r a b) (s.target r)
  if r=SelectedIndex.count s.cut then !val_ else light a b (w+r) ^^ val_

def finish (e : Board k) (row a b d : Term k):Formula k:=
  let x:=Formula.bit (port e d)
  .branch row e.T (Formula.binary (fun u _=>!u) x (.fixed false)) (Formula.binary (· ^^ ·) (sparse a b (e.W.plus row)) x)

def call (e : Board k) (row a b d : Term k):Family k:=
  let body:=.seq (stage e row a b d) (route e row d)
  .seq body ((finish e row a b d).source ((port e d).plus (.constant 1)))

end Paper7.QuadraticVerifier.RankReduction.Physical.GateQueries
#print axioms Paper7.QuadraticVerifier.RankReduction.Physical.GateQueries.routed
