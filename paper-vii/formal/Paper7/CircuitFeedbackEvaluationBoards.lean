import Paper7.CircuitFeedbackEvaluationFactorReads

namespace Paper7.CircuitBlocks.Feedback.Evaluation
open Boundary Boundary.Source Boundary.BlockEntry NativeBinary CircuitLanguages.Preparation Matrix
open QuadraticVerifier.RankReduction.Physical.GateQueries QuadraticVerifier.RankReduction.Physical.GateQueries.BarePolicy
open WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree Formula Interpreter Flat
open DNNF.OrdinaryTree.SparseOrder.PublicTree.RawTableau.GateSource

def gateFlags (W G U D X C A:Term k):Family k:=storeGrid (plus1 U) G A
  (gateRead W.up.up U.up.up D.up.up X.up.up C.up.up (line k) (col k))
def inputFlags (W U X C A:Term k):Family k:=storeGrid (plus1 U) W A (privateRead U.up.up X.up.up C.up.up (line k) (col k))
def gateAt (p:Graph w g) (X:Cut w g) (b i:ℕ):Bool:=if hi:i<g then owned p X (region w g b) ⟨i,hi⟩ else false
theorem gate_rows (W G U D X C A:Term k) (v:Fin k→ℕ) (m:ℤ→Bool) (p:Graph w g) (cut:Cut w g)
    (wi:W.eval v=w) (gs:G.eval v=g) (us:U.eval v=w+g) (ds:D.eval v+g*(w+g)≤A.eval v) (xs:X.eval v+(w+g)≤A.eval v)
    (cs:C.eval v+(w+g)*(w+g)≤A.eval v) (data_:Board m (D.eval v) g (w+g) (valueAt p)) (bits:Line m (X.eval v) (w+g) (encodedCut cut))
    (names:Board m (C.eval v) (w+g) (w+g) (firstIn (nameConnection p cut))):
    Frames m (A.eval v) g (w+g+1) (gateAt p cut) (rows 0 m ((gateFlags W G U D X C A).rows v)):=by
  have n:(plus1 U).eval v=w+g+1:=congrArg (·+1) us
  suffices frames_:Frames m (A.eval v) (G.eval v) ((plus1 U).eval v) (gateAt p cut) (rows 0 m ((gateFlags W G U D X C A).rows v)) by simpa only [gs,n] using frames_
  apply stored_grid;intro b hb j hj;let e:=inside v b j
  have bn:b<w+g+1:=hb.trans_eq n;have gn:j<g:=hj.trans_eq gs
  have row:=read_gate W.up.up U.up.up D.up.up X.up.up C.up.up (line k) (col k) e m (A.eval v) g (valueAt p) (encodedCut cut) (firstIn (nameConnection p cut))
    (by rw [co];exact gn) (by rw [li,twice,us];omega) (by simpa only [e,twice,us] using ds)
    (by simpa only [e,twice,us] using xs) (by simpa only [e,twice,us] using cs) (by simpa only [e,twice,us] using data_)
    (by simpa only [e,twice,us] using bits) (by simpa only [e,twice,us] using names)
  simp only [e,twice,li,co,wi,us] at row
  rw [show gateBit w (w+g) (valueAt p) (encodedCut cut) (firstIn (nameConnection p cut)) j b=owned p cut (region w g b) ⟨j,gn⟩ from gate_value p cut ⟨j,gn⟩ ⟨b,bn⟩] at row
  simpa only [gateAt,dif_pos gn] using row

theorem input_rows (W U X C A:Term k) (v:Fin k→ℕ) (m:ℤ→Bool) (p:Graph w g) (cut:Cut w g)
    (wi:W.eval v=w) (us:U.eval v=w+g) (xs:X.eval v+(w+g)≤A.eval v) (cs:C.eval v+(w+g)*(w+g)≤A.eval v)
    (bits:Line m (X.eval v) (w+g) (encodedCut cut)) (names:Board m (C.eval v) (w+g) (w+g) (firstIn (nameConnection p cut))):
    Frames m (A.eval v) w (w+g+1) (fun b=>privateBits p cut (region w g b)) (rows 0 m ((inputFlags W U X C A).rows v)):=by
  have n:(plus1 U).eval v=w+g+1:=congrArg (·+1) us
  suffices frames_:Frames m (A.eval v) (W.eval v) ((plus1 U).eval v) (fun b=>privateBits p cut (region w g b)) (rows 0 m ((inputFlags W U X C A).rows v)) by simpa only [wi,n] using frames_
  apply stored_grid;intro b hb j hj;let e:=inside v b j
  have bn:b<w+g+1:=hb.trans_eq n;have jn:j<w:=hj.trans_eq wi
  exact read_private U.up.up X.up.up C.up.up (line k) (col k) e m (A.eval v) p cut ⟨j,jn⟩ ⟨b,bn⟩
    ((twice ..).trans us) (co ..) (li ..) (by simpa only [e,twice] using xs)
    (by simpa only [e,twice] using cs) (by simpa only [e,twice] using bits) (by simpa only [e,twice] using names)

end Paper7.CircuitBlocks.Feedback.Evaluation
#print axioms Paper7.CircuitBlocks.Feedback.Evaluation.gate_rows
#print axioms Paper7.CircuitBlocks.Feedback.Evaluation.input_rows

