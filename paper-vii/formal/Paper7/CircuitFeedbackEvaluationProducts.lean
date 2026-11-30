import Paper7.CircuitFeedbackEvaluationWordProduct

namespace Paper7.CircuitBlocks.Feedback.Evaluation.Arithmetic
open FinitePrecision Boundary Boundary.Source Boundary.BlockEntry NativeBinary CircuitLanguages.Preparation Matrix
open QuadraticVerifier.RankReduction.Physical.GateQueries QuadraticVerifier.RankReduction.Physical.GateQueries.BarePolicy
open WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree Formula Interpreter Flat
open scoped BigOperators

def nextRows (R L D:Term k):=after D R L
def prodSite (R L D:Term k):=after (nextRows R L D) R L
def compute (R L old votes D:Term k):Family k:=
  .seq (bitRows R L votes D) (.seq (sums R L old D (nextRows R L D)) (folded R L (nextRows R L D) (prodSite R L D)))
theorem computed (R L old votes D:Term k) (v:Fin k→ℕ) (m:ℤ→Bool) (f:ℕ→ℕ) (y:ℕ→Bool)
    (size:old.eval v+R.eval v*L.eval v≤D.eval v) (bits_:votes.eval v+R.eval v≤D.eval v)
    (data_:Board m (old.eval v) (R.eval v) (L.eval v) (fun i j=>(f i).testBit j)) (vs:Line m (votes.eval v) (R.eval v) y):
    let out:=rows 0 m ((compute R L old votes D).rows v);let z:=fun i=>f i+(y i).toNat
    Board out ((nextRows R L D).eval v) (R.eval v) (L.eval v) (fun i j=>(z i).testBit j) ∧
      Number out ((prodSite R L D).eval v) (L.eval v) (∏i∈Finset.range (R.eval v),z i) ∧ agree (D.eval v) out m:=by
  let x:=nextRows R L D;let p:=prodSite R L D;let z:=fun i=>f i+(y i).toNat
  have ex:x.eval v=D.eval v+R.eval v*L.eval v:=after_eval ..;have ep:p.eval v=x.eval v+R.eval v*L.eval v:=after_eval ..
  let m1:=rows 0 m ((bitRows R L votes D).rows v);let m2:=rows 0 m1 ((sums R L old D x).rows v)
  obtain ⟨voteWords,keep1⟩:=expanded R L votes D v m y bits_ vs
  obtain ⟨frame_,keep2⟩:=added R L old D x v m1 f (fun i=>(y i).toNat) (by omega) ex.ge (data_.retain size keep1) voteWords
  obtain ⟨value,keep3⟩:=multiplied R L x p v m2 z ep.ge frame_
  simp only [compute,Family.rows,rows_append]
  exact ⟨Board.retain frame_ ep.ge keep3,value,fun i hi=>(keep3 i (by omega)).trans ((keep2 i (by omega)).trans (keep1 i hi))⟩

end Paper7.CircuitBlocks.Feedback.Evaluation.Arithmetic
#print axioms Paper7.CircuitBlocks.Feedback.Evaluation.Arithmetic.computed

