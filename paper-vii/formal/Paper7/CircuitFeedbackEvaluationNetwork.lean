import Paper7.CircuitFeedbackEvaluationBoards

namespace Paper7.CircuitBlocks.Feedback.Evaluation.Network
open SharedCircuit TruthCNF CircuitEncoding Boundary Boundary.Source Boundary.BlockEntry NativeBinary CircuitLanguages.Preparation Matrix
open QuadraticVerifier.RankReduction.Physical.GateQueries QuadraticVerifier.RankReduction.Physical.GateQueries.BarePolicy
open WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree Formula Interpreter Flat

def closureStart (D G U:Term k):=after D G U
def closureEnd (D G U:Term k):=slab (closureStart D G U) U U
def labelsAt (D G U:Term k):=after (closureEnd D G U) U U
def gatesAt (D G U:Term k):=after (labelsAt D G U) U U
def prepare (N W G B start_ cut D:Term k):Family k:=
  let u:=unitCount W G
  .seq (dependencies N W G B start_ D) (.seq (closure W G u D cut (closureStart D G u))
    (owners u (closureEnd D G u) (labelsAt D G u)))

theorem positions (D G U:Term k) (v:Fin k→ℕ):
    let d:=D.eval v;let g:=G.eval v;let u:=U.eval v;let x:=(closureStart D G U).eval v;let y:=(closureEnd D G U).eval v;let z:=(labelsAt D G U).eval v
    x=d+g*u ∧ y=x+u*(u*u) ∧ z=y+u*u ∧ (gatesAt D G U).eval v=z+u*u:=by
  exact ⟨after_eval ..,slab_value ..,after_eval ..,after_eval ..⟩

theorem prepared (N W G B start_ cut D:Term k) (v:Fin k→ℕ) (m:ℤ→Bool) (p:Graph w g) (X:Cut w g)
    (wi:W.eval v=w) (gs:G.eval v=g) (cap:w+g≤2^B.eval v) (nums:w+g≤N.eval v) (room:start_.eval v+g*(6+2*B.eval v)≤N.eval v)
    (ds:N.eval v≤D.eval v) (xs:cut.eval v+(w+g)≤D.eval v)
    (raw:view m (start_.eval v) (g*(6+2*B.eval v))=Code.block (B.eval v) (table p (fun _=>none))) (bits:Line m (cut.eval v) (w+g) (encodedCut X)):
    let u:=unitCount W G;let out:=rows 0 m ((prepare N W G B start_ cut D).rows v)
    Board out (D.eval v) g (w+g) (valueAt p) ∧ Board out ((labelsAt D G u).eval v) (w+g) (w+g) (firstIn (nameConnection p X)) ∧ agree (D.eval v) out m:=by
  let u:=unitCount W G;let n:=w+g;let a:=closureStart D G u;let c:=closureEnd D G u;let b:=labelsAt D G u
  have sz:u.eval v=n:=congrArg₂ Nat.add wi gs
  obtain ⟨dp,cl,lb,_⟩:=positions D G u v;simp only [gs,sz] at dp cl lb
  change a.eval v=D.eval v+g*n at dp;change c.eval v=a.eval v+n*(n*n) at cl;change b.eval v=c.eval v+n*n at lb
  let m1:=rows 0 m ((dependencies N W G B start_ D).rows v);let m2:=rows 0 m1 ((closure W G u D cut a).rows v)
  obtain ⟨dep_,keep1⟩:=queried N W G B start_ D v m p wi gs cap nums room ds raw
  change Board m1 (D.eval v) (G.eval v) (u.eval v) (valueAt p) at dep_;rw [gs,sz] at dep_
  obtain ⟨cc,keep2⟩:=computed W G u D cut a v m1 p X wi gs sz dp.ge (by omega) dep_ (bits.keep xs keep1)
  have conn:Board m2 (c.eval v) n n (nameConnection p X):=by
    intro i hi j hj;let s:=unrank (w:=w) (g:=g) ⟨i,hi⟩;let t:=unrank (w:=w) (g:=g) ⟨j,hj⟩
    have si:addr s=i:=addr_unrank _;have tj:addr t=j:=addr_unrank _
    rw [←si,←tj,numbered_cell];exact cc s t
  obtain ⟨labs,keep3⟩:=identified u c b v m2 (nameConnection p X) (by rw [sz];exact lb.ge) (by rwa [sz])
  have dep2:=dep_.retain dp.ge keep2
  simp only [prepare,Family.rows,rows_append]
  exact ⟨dep2.retain (by omega) keep3,by rwa [sz] at labs,fun i hi=>(keep3 i (by omega)).trans ((keep2 i (by omega)).trans (keep1 i hi))⟩

end Paper7.CircuitBlocks.Feedback.Evaluation.Network
#print axioms Paper7.CircuitBlocks.Feedback.Evaluation.Network.prepared

