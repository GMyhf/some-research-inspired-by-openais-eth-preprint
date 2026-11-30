import Paper7.CircuitFeedbackWidthCheck
import Paper7.QuadraticVerifierPhysicalGateSource

namespace Paper7.CircuitBlocks.Feedback.Matrix
open SharedCircuit TruthCNF CircuitEncoding Boundary Boundary.Source NativeBinary CircuitLanguages.Preparation
open QuadraticVerifier.RankReduction.Physical.GateQueries
open QuadraticVerifier.RankReduction.Physical.GateQueries.BarePolicy
open WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree Formula Interpreter Flat

def test (N W G B A X H D:Term k):Family k:=
  let u:=unitCount W G;let z:=after D G u
  .seq (dependencies N W G B A D) (checkCut W G u D X H z)
def testCell (W G D:Term k):=answerCell (unitCount W G) W (after D G (unitCount W G))

/-- Every gate's actual operand fields are decoded for this trial.
The only auxiliary data are the current mask bits retained by the search. -/
theorem tested (N W G B A X H D:Term k) (v:Fin k→ℕ) (m:ℤ→Bool) (p:Graph w g) (S:Finset (Signal w g))
    (wi:W.eval v=w) (gs:G.eval v=g) (cap:w+g≤2^B.eval v) (nums:w+g≤N.eval v)
    (fit:A.eval v+g*(6+2*B.eval v)≤N.eval v) (space:N.eval v≤D.eval v) (maskFits:X.eval v+(w+g)≤D.eval v)
    (raw:view m (A.eval v) (g*(6+2*B.eval v))=Code.block (B.eval v) (table p (fun _=>none)))
    (flags:∀i<w+g,m (X.eval v+i:ℕ)=encodedCut (mask S) i):
    let out:=rows 0 m ((test N W G B A X H D).rows v)
    out ((testCell W G D).eval v)=accepts p (H.eval v) S ∧ agree (D.eval v) out m:=by
  let u:=unitCount W G;let z:=after D G u
  let first_:=rows 0 m ((dependencies N W G B A D).rows v)
  have dim:u.eval v=w+g:=by change W.eval v+G.eval v=_;rw [wi,gs]
  have base:z.eval v=D.eval v+g*(w+g):=by change (after D G u).eval v=_;rw [after_eval,dim,gs]
  obtain ⟨data_,keep⟩:=queried N W G B A D v m p wi gs cap nums fit space raw
  change Board first_ (D.eval v) (G.eval v) (u.eval v) (valueAt p) at data_
  rw [gs,dim] at data_
  obtain ⟨ok,past⟩:=checked_cut W G u D X H z v first_ p S wi gs dim base.ge (by rw [base];omega)
    data_
    (fun i hi=>(keep _ (by omega)).trans (flags i hi))
  simp only [test,Family.rows,rows_append]
  exact ⟨ok,fun i hi=>(past i (by rw [base];omega)).trans (keep i hi)⟩

end Paper7.CircuitBlocks.Feedback.Matrix
#print axioms Paper7.CircuitBlocks.Feedback.Matrix.tested

