import Paper7.CircuitFeedbackCopy
import Paper7.CircuitFeedbackCandidateSets

namespace Paper7.CircuitBlocks.Feedback.Search
open SharedCircuit TruthCNF CircuitEncoding Boundary Boundary.Source Boundary.BlockEntry
open NativeBinary CircuitLanguages.Preparation
open QuadraticVerifier.RankReduction.Physical.GateQueries
open QuadraticVerifier.RankReduction.Physical.GateQueries.BarePolicy
open WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree Formula Interpreter Flat

theorem test_above (W G D:Term k) (v:Fin k→ℕ):D.eval v≤(Matrix.testCell W G D).eval v:=by
  simp only [Matrix.testCell,Matrix.answerCell,Matrix.resultCell,Matrix.after_eval,Matrix.slab_value];omega

def rankAt (W G D:Term k):=plus1 (Matrix.testCell W G D)
def possibleAt (W G D:Term k):=Successor.moreAt (rankAt W G D) (unitCount W G)
def selectionAt (W G D:Term k):=plus1 (possibleAt W G D)

def proposal (N W G B A X K H D:Term k):Family k:=
  let u:=unitCount W G;let yes:=Matrix.testCell W G D;let r:=rankAt W G D
  .seq (Matrix.test N W G B A X H D) (.seq (Successor.generate u K X r)
    (chooseBits u yes X (Successor.nextAt r u) (selectionAt W G D)))

theorem proposed (N W G B A X K H D:Term k) (v:Fin k→ℕ) (m:ℤ→Bool) (p:Graph w g) (xs:List Bool)
    (len:xs.length=w+g) (wi:W.eval v=w) (gs:G.eval v=g) (cap:w+g≤2^B.eval v) (nums:w+g≤N.eval v)
    (fit:A.eval v+g*(6+2*B.eval v)≤N.eval v) (space:N.eval v≤D.eval v) (maskFits:X.eval v+(w+g)≤D.eval v)
    (raw:view m (A.eval v) (g*(6+2*B.eval v))=Code.block (B.eval v) (table p (fun _=>none)))
    (flags:Line m (X.eval v) xs.length (Successor.bit xs)):
    let out:=rows 0 m ((proposal N W G B A X K H D).rows v);let ok:=accepts p (H.eval v) (Successor.subset_ w g xs)
    let mv:=Successor.move (K.eval v) xs
    Line out ((selectionAt W G D).eval v) xs.length (if ok then Successor.bit xs else Successor.bit mv.2) ∧
    out ((Matrix.testCell W G D).eval v)=ok ∧ out ((possibleAt W G D).eval v)=mv.1 ∧ agree (D.eval v) out m:=by
  let n:=w+g;let u:=unitCount W G;let yes:=Matrix.testCell W G D;let r:=rankAt W G D
  let high:=Successor.nextAt r u;let more:=possibleAt W G D;let dst:=selectionAt W G D
  let S:=Successor.subset_ w g xs;let ok:=accepts p (H.eval v) S
  let m1:=rows 0 m ((Matrix.test N W G B A X H D).rows v);let m2:=rows 0 m1 ((Successor.generate u K X r).rows v)
  have dim:u.eval v=n:=by change W.eval v+G.eval v=_;rw [wi,gs]
  have xm:X.eval v+xs.length≤D.eval v:=by rwa [len]
  have yr:r.eval v=yes.eval v+1:=rfl
  have Y:D.eval v≤yes.eval v:=test_above ..
  have rh:r.eval v≤high.eval v:=by change r.eval v≤(r.eval v+(Source.span u).eval v)+u.eval v;omega
  have hm:more.eval v=high.eval v+n:=congrArg (high.eval v+·) dim
  have mz:dst.eval v=more.eval v+1:=rfl
  have physical:∀i<n,m (X.eval v+i:ℕ)=Matrix.encodedCut (mask S) i:=by
    intro i hi;let s:=unrank (w:=w) (g:=g) ⟨i,hi⟩;have key:addr s=i:=addr_unrank ..
    have get:=Matrix.encoded (mask S) s;rw [Successor.subset_bit,key] at get
    exact (flags i (hi.trans_eq len.symm)).trans get.symm
  obtain ⟨truth_,p1⟩:=Matrix.tested N W G B A X H D v m p S wi gs cap nums fit space maskFits raw physical
  have old1:=flags.keep xm p1
  obtain ⟨next_,possible,p2⟩:=Successor.generated u K X r v m1 xs (len.trans dim.symm)
    (xm.trans (Y.trans (by rw [yr];omega))) old1
  have old2:=old1.keep (xm.trans (Y.trans (by rw [yr];omega))) p2
  have see:m2 (yes.eval v)=ok:=(p2 _ (by rw [yr];omega)).trans truth_
  obtain ⟨choice,p3⟩:=chosen u yes X high dst v m2 xs.length ok (Successor.bit xs) (Successor.bit (Successor.move (K.eval v) xs).2)
    (dim.trans len.symm) (by rw [mz,hm];omega) (by rw [mz,hm];omega) (by rw [mz,hm,len];omega) see old2 next_
  simp only [proposal,Family.rows,rows_append]
  exact ⟨choice,(p3 (yes.eval v) (by rw [mz,hm];omega)).trans see,(p3 (more.eval v) (by rw [mz];omega)).trans possible,
    fun i hi=>(p3 i (by rw [mz,hm];omega)).trans ((p2 i (by rw [yr];omega)).trans (p1 i hi))⟩

end Paper7.CircuitBlocks.Feedback.Search
#print axioms Paper7.CircuitBlocks.Feedback.Search.proposed

