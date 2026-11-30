import Paper7.CircuitFeedbackEvaluationAllRows
import Paper7.CircuitFeedbackEvaluationProducts
import Paper7.CircuitFeedbackEvaluationSeal

namespace Paper7.CircuitBlocks.Feedback.Evaluation.Plan
open SharedCircuit TruthCNF Boundary Boundary.Source Boundary.BlockEntry NativeBinary CircuitLanguages.Preparation Matrix
open QuadraticVerifier.RankReduction.Physical QuadraticVerifier.RankReduction.Physical.GateQueries QuadraticVerifier.RankReduction.Physical.GateQueries.BarePolicy
open WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree Formula Interpreter Flat
open scoped BigOperators

def plusBase (s:Plan k):=s.votes.plus s.R
def newRows (s:Plan k) (L:Term k):=Arithmetic.nextRows s.R L s.plusBase
def productAt (s:Plan k) (L:Term k):=Arithmetic.prodSite s.R L s.plusBase
def lastBit (s:Plan k) (L:Term k):=(s.productAt L).plus L
def validBit (s:Plan k) (L:Term k):=plus1 (s.lastBit L)
def commitBase (s:Plan k) (L:Term k):=plus1 (s.validBit L)
def compute (s:Plan k) (L oldRows:Term k):Family k:=
  .seq s.every (Arithmetic.compute s.R L oldRows s.votes s.plusBase)
def switches (s:Plan k) (L:Term k):Family k:=
  .seq (Walsh.flagLine s.H s.mask (s.lastBit L)) ((padding s.K s.U s.cutRanks s.high).source (s.validBit L))

theorem addresses (s:Plan k) (L:Term k) (v:Fin k→ℕ):
    let b:=s.votes.eval v;let n:=s.R.eval v;let d:=s.plusBase.eval v;let l:=L.eval v;let x:=(s.newRows L).eval v;let p:=(s.productAt L).eval v
    let f:=(s.lastBit L).eval v;let a:=(s.validBit L).eval v
    d=b+n ∧ x=d+n*l ∧ p=x+n*l ∧ f=p+l ∧ a=f+1 ∧ (s.commitBase L).eval v=a+1:=
  ⟨rfl,after_eval ..,after_eval ..,rfl,rfl,rfl⟩

structure Assessed (s:Plan k) (L:Term k) (v:Fin k→ℕ) (m:ℤ→Bool) (p:Graph w g) (X:Cut w g) (o:Fin g) (a r:ℕ) (f:ℕ→ℕ):Prop where
  counts:Board m ((s.newRows L).eval v) (s.R.eval v) (L.eval v) (fun i j=>(f i).testBit j)
  prod:Number m ((s.productAt L).eval v) (L.eval v) (∏i∈Finset.range (s.R.eval v),f i)
  cutRank:RankBoard m (s.cutRanks.eval v) (w+g) (encodedCut X)
  raw:Source s v m p X o a r

theorem assessed (s:Plan k) (L oldRows:Term k) (v:Fin k→ℕ) (m:ℤ→Bool) (p:Graph w g) (X:Cut w g) (o:Fin g) (a r:ℕ) (f:ℕ→ℕ)
    (sz:Sizes s v w g) (src:Source s v m p X o a r) (cap:visible X≤s.K.eval v) (height:∀b,dimension p X b≤s.H.eval v) (small:r<2^s.H.eval v)
    (os:oldRows.eval v+s.R.eval v*L.eval v≤s.floor.eval v) (data_:Board m (oldRows.eval v) (s.R.eval v) (L.eval v) (fun i j=>(f i).testBit j)):
    let out:=rows 0 m ((compute s L oldRows).rows v);let z:=fun i=>f i+(vote p X o (region w g i) a r).toNat
    Assessed s L v out p X o a r z ∧ agree (s.floor.eval v) out m:=by
  obtain ⟨_,_,dl,ga,ip,rp,cp,np,op⟩:=sites s v w g sz
  obtain ⟨bb,_,_,_,_,_⟩:=addresses s L v
  let mid:=rows 0 m (s.every.rows v)
  obtain ⟨votes,idx,hold⟩:=sampled s v m p X o a r sz src cap height small
  obtain ⟨counts,prod,keep⟩:=Arithmetic.computed s.R L oldRows s.votes s.plusBase v mid f _ (by omega) bb.ge (data_.retain os hold) votes
  have same:agree (s.floor.eval v) (rows 0 mid ((Arithmetic.compute s.R L oldRows s.votes s.plusBase).rows v)) m:=fun i hi=>(keep _ (by omega)).trans (hold i hi)
  simp only [compute,Family.rows,rows_append]
  exact ⟨⟨counts,prod,idx.cutRank.retain (by change s.cutRanks.eval v+(w+g+1)*(w+g+1)≤s.plusBase.eval v;omega) keep,kept sz src same⟩,same⟩

theorem switched (s:Plan k) (L:Term k) (v:Fin k→ℕ) (m:ℤ→Bool) (p:Graph w g) (X:Cut w g) (o:Fin g) (a r:ℕ) (f:ℕ→ℕ)
    (sz:Sizes s v w g) (known:Assessed s L v m p X o a r f) (ar:a<2^s.K.eval v) (rr:r<2^s.H.eval v):
    let out:=rows 0 m ((switches s L).rows v);let end_:=decide (r+1=2^s.H.eval v);let valid:=decide (a<2^visible X)
    out ((s.lastBit L).eval v)=end_ ∧ out ((s.validBit L).eval v)=valid ∧ agree ((s.lastBit L).eval v) out m:=by
  obtain ⟨us,_,dl,ga,ip,rp,cp,np,op⟩:=sites s v w g sz
  obtain ⟨bb,xx,pp,ll,vv,_⟩:=addresses s L v
  have pw:=sz.low;have cw:=sz.high;have hw:=sz.hfit;have kw:=sz.kfit
  let mid:=rows 0 m ((Walsh.flagLine s.H s.mask (s.lastBit L)).rows v)
  obtain ⟨last_,keep1⟩:=Walsh.flag_line s.H s.mask (s.lastBit L) v m _ r rfl rr (known.raw.low.bounded (by omega))
  have ranks:RankBoard mid (s.cutRanks.eval v) (w+g) (encodedCut X):=known.cutRank.retain (by omega) keep1
  have field:=padded s.K s.U s.cutRanks s.high v mid ((s.validBit L).eval v) a (encodedCut X) ar (by rw [us];exact kw)
    (by rw [us];omega) (by omega) (by rwa [us]) (Arithmetic.num_keep known.raw.high (by omega) keep1)
  obtain ⟨output,keep2⟩:=ResidueVerdict.formula ((s.validBit L).eval v) _ _ v mid field.1 le_rfl mid (fun _ _=>rfl)
  simp only [switches,Family.rows,rows_append]
  refine ⟨(keep2 _ (by omega)).trans last_,output.trans ?_,fun i hi=>(keep2 _ (by omega)).trans (keep1 i hi)⟩
  simpa only [us] using field.2

end Plan
end Paper7.CircuitBlocks.Feedback.Evaluation
#print axioms Paper7.CircuitBlocks.Feedback.Evaluation.Plan.assessed
#print axioms Paper7.CircuitBlocks.Feedback.Evaluation.Plan.switched

