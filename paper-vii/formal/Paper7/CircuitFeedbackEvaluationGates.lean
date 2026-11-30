import Paper7.CircuitFeedbackEvaluationCount
import Paper7.CircuitFeedbackEvaluationFactorReads

namespace Paper7.CircuitBlocks.Feedback.Evaluation
open SharedCircuit TruthCNF CircuitEncoding Boundary Boundary.Source Boundary.BlockEntry NativeBinary CircuitLanguages.Preparation Matrix
open QuadraticVerifier.RankReduction.Physical.GateQueries QuadraticVerifier.RankReduction.Physical.GateQueries.BarePolicy
open WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree Formula Interpreter Flat

def runGates (W G B start_ home ports inputs dst:Term k):Family k:=
  .seq (remake G B start_ home (ports.plus W) dst) (ExplicitFile.process W G B (afterGrid dst G (stepWidth B)) inputs dst)
theorem traced (W G B start_ home ports inputs dst:Term k) (v:Fin k→ℕ) (m:ℤ→Bool) (p:Graph w g) (X:Cut w g)
    (b:Option (Signal w g)) (a r:ℕ) (wi:W.eval v=w) (gs:G.eval v=g) (cap:w+g≤2^B.eval v)
    (droom:start_.eval v+g*(6+2*B.eval v)≤dst.eval v) (hroom:home.eval v+g≤dst.eval v) (proom:ports.eval v+(w+g)≤dst.eval v)
    (iroom:inputs.eval v+w≤dst.eval v) (given:view m (start_.eval v) (g*(6+2*B.eval v))=Code.block (B.eval v) (table p (fun _=>none)))
    (placed:∀j:Fin g,m (home.eval v+j.val:ℕ)=owned p X b j) (bits:∀s:Signal w g,m (ports.eval v+addr s:ℕ)=signalBit X a s)
    (prim:∀i:Fin w,m (inputs.eval v+i.val:ℕ)=primary p X b a r i):
    let d:=afterGrid dst G (stepWidth B);let out:=rows 0 m ((runGates W G B start_ home ports inputs dst).rows v)
    (∀j:Fin g,out (ExplicitFile.index_ (d.eval v) g j.val)=trace p X b a r j) ∧ agree (dst.eval v) out m:=by
  let Q:=table p (altered (owned p X b) (fun t=>signalBit X a (.inr t)));let d:=afterGrid dst G (stepWidth B)
  let mid:=rows 0 m ((remake G B start_ home (ports.plus W) dst).rows v)
  have ptr:(ports.plus W).eval v=ports.eval v+w:=congrArg (ports.eval v+·) wi
  have top_:d.eval v=dst.eval v+g*(6+2*B.eval v):=by rw [after_value,gs,stepWidth_value]
  obtain ⟨book,kept⟩:=remade G B start_ home (ports.plus W) dst v m p (owned p X b) (fun t=>signalBit X a (.inr t)) gs droom hroom
    (by rw [ptr];omega) placed (fun t=>by rw [ptr,Nat.add_assoc];exact bits (.inr t)) given
  obtain ⟨read_,keep⟩:=executed W G B d inputs dst v mid Q (primary p X b a r) wi gs cap (by rw [top_];omega) top_.ge book
    (fun i=>(kept _ (by have:=i.isLt;omega)).trans (prim i))
  simp only [runGates,Family.rows,rows_append];exact ⟨read_,fun i hi=>(keep _ (by rw [top_];omega)).trans (kept i hi)⟩

theorem test_trace (W G home cut ports stack outputs:Term k) (v:Fin k→ℕ) (m:ℤ→Bool) (dst:ℕ) (p:Graph w g) (X:Cut w g) (o:Fin g)
    (b:Option (Signal w g)) (a r:ℕ) (wi:W.eval v=w) (gs:G.eval v=g)
    (hs:home.eval v+g≤dst) (cs:cut.eval v+(w+g)≤dst) (ps:ports.eval v+(w+g)≤dst) (ss:stack.eval v+6*g≤dst) (os:outputs.eval v+(w+g)≤dst)
    (hosts:∀t:Fin g,m (home.eval v+t.val:ℕ)=owned p X b t) (flags:Line m (cut.eval v) (w+g) (encodedCut X))
    (supplied:∀s:Signal w g,m (ports.eval v+addr s:ℕ)=signalBit X a s)
    (values:∀t:Fin g,m (ExplicitFile.index_ (stack.eval v) g t.val)=trace p X b a r t)
    (named:∀t:Fin g,m (outputs.eval v+(w+t.val):ℕ)=decide (t=o)):
    (quiet G home (cut.plus W) (ports.plus W) stack (outputs.plus W)).Yields v m dst (pass p X b a r o):=by
  have off_ (P:Term k):(P.plus W).eval v=P.eval v+w:=congrArg (P.eval v+·) wi
  exact check_value G home (cut.plus W) (ports.plus W) stack (outputs.plus W) v m dst g (owned p X b) (fun t=>X (.inr t)) (trace p X b a r) (fun t=>signalBit X a (.inr t)) (fun t=>decide (t=o)) gs hs
    (by rw [off_];omega) (by rw [off_];omega) ss (by rw [off_];omega) hosts (fun t=>by rw [off_,Nat.add_assoc];exact (flags (addr (w:=w) (.inr t)) (addr_lt (.inr t))).trans (encoded X (.inr t)))
    values (fun t=>by rw [off_,Nat.add_assoc];exact supplied (.inr t)) (fun t=>by rw [off_,Nat.add_assoc];exact named t)

end Paper7.CircuitBlocks.Feedback.Evaluation
#print axioms Paper7.CircuitBlocks.Feedback.Evaluation.traced
#print axioms Paper7.CircuitBlocks.Feedback.Evaluation.test_trace

