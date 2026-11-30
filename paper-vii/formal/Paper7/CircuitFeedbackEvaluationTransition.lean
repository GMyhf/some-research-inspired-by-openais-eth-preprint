import Paper7.CircuitFeedbackEvaluationAnalysis
import Paper7.CircuitFeedbackEvaluationSweep

namespace Paper7.CircuitBlocks.Feedback.Evaluation.Plan
open SharedCircuit TruthCNF Boundary Boundary.Source Boundary.BlockEntry NativeBinary CircuitLanguages.Preparation Matrix
open QuadraticVerifier.RankReduction.Physical QuadraticVerifier.RankReduction.Physical.GateQueries QuadraticVerifier.RankReduction.Physical.GateQueries.BarePolicy
open WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree Formula Interpreter Flat
open scoped BigOperators

def settle (s:Plan k) (L sum_ oldRows:Term k):Family k:=Arithmetic.commitWords s.R L sum_ oldRows (s.newRows L) (s.productAt L) (s.lastBit L) (s.validBit L) (s.commitBase L)
def countRound (s:Plan k) (L sum_ oldRows:Term k):Family k:=.seq (s.compute L oldRows) (.seq (s.switches L) (s.settle L sum_ oldRows))

def Tallies (s:Plan k) (L oldRows:Term k) (v:Fin k→ℕ) (m:ℤ→Bool) (p:Graph w g) (X:Cut w g) (o:Fin g) (a r:ℕ):Prop:=
  Board m (oldRows.eval v) (s.R.eval v) (L.eval v) (fun i j=>(tally p X o (region w g i) a r).testBit j)

theorem settled (s:Plan k) (L sum_ oldRows:Term k) (v:Fin k→ℕ) (m:ℤ→Bool) (p:Graph w g) (X:Cut w g) (o:Fin g) (a r:ℕ)
    (sz:Sizes s v w g) (src:Source s v m p X o a r) (cap:visible X≤s.K.eval v) (height:∀b,dimension p X b≤s.H.eval v)
    (ar:a<2^s.K.eval v) (rr:r<2^s.H.eval v) (sep:sum_.eval v+L.eval v≤oldRows.eval v) (os:oldRows.eval v+s.R.eval v*L.eval v≤s.floor.eval v)
    (board:Tallies s L oldRows v m p X o a r) (global_:Number m (sum_.eval v) (L.eval v) (total p X o a (s.H.eval v))):
    let out:=rows 0 m ((s.countRound L sum_ oldRows).rows v);let end_:=r+1=2^s.H.eval v;let a':=if end_ then a+1 else a;let r':=if end_ then 0 else r+1
    Number out (sum_.eval v) (L.eval v) (total p X o a' (s.H.eval v)) ∧ Tallies s L oldRows v out p X o a' r' ∧
    ∀j<s.floor.eval v,(j<sum_.eval v ∨ sum_.eval v+L.eval v≤j)→(j<oldRows.eval v ∨ oldRows.eval v+s.R.eval v*L.eval v≤j)→ out j=m j:=by
  let h:=s.H.eval v;let n:=s.R.eval v;let w':=L.eval v;let fl:=s.floor.eval v
  let f:=fun i=>tally p X o (region w g i) a r
  let z:=fun i=>f i+(vote p X o (region w g i) a r).toNat
  let prod_:=∏i∈Finset.range n,z i;let acc:=total p X o a h
  let done_:=decide (r+1=2^h);let good:=decide (a<2^visible X)
  obtain ⟨_,ns,dl,ga,ip,rp,cp,np,op⟩:=sites s v w g sz
  obtain ⟨bb,xx,pp,ll,vv,fin⟩:=addresses s L v
  let m1:=rows 0 m ((s.compute L oldRows).rows v);let m2:=rows 0 m1 ((s.switches L).rows v)
  obtain ⟨info,keep1⟩:=assessed s L oldRows v m p X o a r f sz src cap height rr os board
  obtain ⟨finished,ok,keep2⟩:=switched s L v m1 p X o a r z sz info ar rr
  have early:agree fl m2 m:=fun j hj=>(keep2 j (by change j<s.floor.eval v at hj;omega)).trans (keep1 j hj)
  have root:Number m2 (sum_.eval v) w' acc:=Arithmetic.num_keep global_ (sep.trans ((Nat.le_add_right ..).trans os)) early
  have product_:Number m2 ((s.productAt L).eval v) w' prod_:=Arithmetic.num_keep info.prod ll.ge keep2
  have words:Board m2 ((s.newRows L).eval v) n w' (fun i j=>(z i).testBit j):=info.counts.retain (by omega) keep2
  obtain ⟨output,table_,other⟩:=Arithmetic.sealed s.R L sum_ oldRows (s.newRows L) (s.productAt L) (s.lastBit L) (s.validBit L) (s.commitBase L)
    v m2 z acc prod_ done_ good sep (by omega) (by omega) (by omega) (by omega) (by omega) words root product_ finished ok
  have value (i:ℕ):z i=tally p X o (region w g i) a (r+1):=(step p X o (region w g i) a r).symm
  have endCalc:acc+(if done_ && good then prod_ else 0)=total p X o (if r+1=2^h then a+1 else a) h:=by
    by_cases end_:r+1=2^h
    · have expr:prod_=product p X o a h:=by
        change (∏i∈Finset.range n,z i)=_;simp_rw [value,end_];rw [show n=w+g+1 from ns];exact products ..
      simp only [done_,good,end_,decide_true,Bool.true_and,decide_eq_true_eq,if_true,expr,transition,acc]
    · simp [done_,end_,acc]
  simp only [countRound,Family.rows,rows_append]
  refine ⟨endCalc ▸ output,?_,fun j hj away free_=>(other j (by omega) away free_).trans (early j hj)⟩
  intro i hi j hj
  have row:=table_ i hi j hj
  by_cases end_:r+1=2^h
  · have stop:r+1=2^s.H.eval v:=end_;rw [if_pos stop,if_pos stop]
    simpa only [done_,end_,decide_true,if_true,tally,Finset.range_zero,Finset.sum_empty] using row
  · have stop:¬r+1=2^s.H.eval v:=end_;rw [if_neg stop,if_neg stop]
    simpa only [done_,end_,decide_false,Bool.false_eq_true,if_false,value] using row

end Plan
end Paper7.CircuitBlocks.Feedback.Evaluation
#print axioms Paper7.CircuitBlocks.Feedback.Evaluation.Plan.settled

