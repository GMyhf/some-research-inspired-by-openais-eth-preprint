import Paper7.CircuitFeedbackEvaluationPlan

namespace Paper7.CircuitBlocks.Feedback.Evaluation.Plan
open SharedCircuit TruthCNF Boundary Boundary.Source Boundary.BlockEntry NativeBinary CircuitLanguages.Preparation Matrix
open QuadraticVerifier.RankReduction.Physical.GateQueries QuadraticVerifier.RankReduction.Physical.GateQueries.BarePolicy
open WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree Formula Interpreter Flat
open DNNF.OrdinaryTree.SparseOrder.PublicTree.RawTableau.GateSource

def point (s:Plan k):Point (k+1):=
  let i:=last k
  ⟨s.W.up,s.G.up,s.B.up,s.start.up,s.K.up,s.H.up,s.cut.up,s.cutRanks.up,labelBase s.privateFlags.up s.W.up i,
    labelBase s.privRanks.up (span s.W.up) i,s.high.up,s.mask.up,labelBase s.homes.up s.G.up i,s.named.up,(s.votes.plus s.R).up⟩

theorem selected (s:Plan k) (v:Fin k→ℕ) (m:ℤ→Bool) (p:Graph w g) (X:Cut w g) (o:Fin g) (a r:ℕ)
    (sz:Sizes s v w g) (src:Source s v m p X o a r) (idx:Indexed s v m p X o) (i:ℕ) (hi:i<s.R.eval v):
    let e:=CounterCode.Stmt.Emitter.extend v i
    s.votes.eval v+s.R.eval v≤s.point.work.eval e ∧ Point.Sizes s.point e w g ∧
    ∀old,agree (s.votes.eval v) old m→Point.Data s.point e old p X (region w g i) o a r:=by
  let e:=CounterCode.Stmt.Emitter.extend v i;let u:=w+g;let n:=u+1;let t:=(w+1)*(w+1)
  obtain ⟨us,ns,dl,gl,il,rl,cl,nl,vl⟩:=sites s v w g sz
  change s.R.eval v=n at ns
  change s.floor.eval v+g*u≤s.labs.eval v at dl;change s.homes.eval v=s.labs.eval v+u*u at gl
  change s.privateFlags.eval v=s.homes.eval v+n*g at il;change s.privRanks.eval v=s.privateFlags.eval v+n*w at rl
  change s.cutRanks.eval v=s.privRanks.eval v+n*t at cl
  change s.named.eval v=s.cutRanks.eval v+(u+1)*(u+1) at nl;change s.votes.eval v=s.named.eval v+u at vl
  have step (a:ℕ):i*a+a≤n*a:=by have le:=Nat.mul_le_mul_right a (hi.trans_eq ns);rwa [Nat.succ_mul] at le
  have hh:=step g;have pp:=step t;have xx:=step w
  have fw:s.floor.eval v≤s.votes.eval v:=by omega
  have floor:s.point.work.eval e=s.votes.eval v+s.R.eval v:=Term.lifted ..
  refine ⟨floor.ge,?_,?_⟩
  · constructor <;> simp only [point,Term.lifted,labelBase_value,last_value,span_value,sz.wi,sz.gs,Term.plus,Term.eval,Bin.eval]
    · exact sz.cap
    · exact sz.kfit
    · exact sz.hfit
    · have:=sz.body;omega
    · have:=sz.cut;omega
    · change s.cutRanks.eval v+(u+1)*(u+1)≤_;omega
    · omega
    · change s.privRanks.eval v+i*t+t≤_;omega
    · have:=sz.high;omega
    · have:=sz.low;omega
    · omega
    · change s.named.eval v+u≤_;omega
  · intro old same
    have early:=kept sz src (fun j hj=>same j (hj.trans_le fw))
    constructor <;> simp only [point,Term.lifted,labelBase_value,last_value,span_value,sz.wi,sz.gs]
    · exact early.raw
    · exact early.cut
    · exact idx.cutRank.retain (by change s.cutRanks.eval v+(u+1)*(u+1)≤_;omega) same
    · intro j hj;apply (same _ (by omega)).trans;exact idx.inputs i (hi.trans_eq ns) j hj
    · intro j hj l hl
      have fit:s.privRanks.eval v+i*t+(j*(w+1)+l)<s.cutRanks.eval v:=by
        have this:=within 0 (w+1) (w+1) j l hj hl;simp only [Nat.zero_add] at this;change j*(w+1)+l<t at this;omega
      have line_:=rank_cell m (s.privRanks.eval v) n w (fun b=>privateBits p X (region w g b)) idx.ranks i (hi.trans_eq ns) ⟨j,hj⟩ ⟨l,hl⟩
      change old (s.privRanks.eval v+i*t+j*(w+1)+l:ℕ)=_
      exact (same _ (by omega)).trans line_
    · exact early.high
    · exact early.low
    · intro j;have ix:=j.isLt;apply (same _ (by omega)).trans
      simpa only [gateAt,dif_pos j.isLt] using idx.where_ i (hi.trans_eq ns) j.val j.isLt
    · intro j;have ix:=j.isLt;exact (same _ (by change s.votes.eval v=s.named.eval v+(w+g) at vl;omega)).trans (idx.named j)

def every (s:Plan k):Family k:=.seq s.build (collection s.R s.votes s.point)
theorem sampled (s:Plan k) (v:Fin k→ℕ) (m:ℤ→Bool) (p:Graph w g) (X:Cut w g) (o:Fin g) (a r:ℕ)
    (sz:Sizes s v w g) (src:Source s v m p X o a r) (cap:visible X≤s.K.eval v) (height:∀b,dimension p X b≤s.H.eval v) (small:r<2^s.H.eval v):
    let out:=rows 0 m ((every s).rows v)
    Line out (s.votes.eval v) (s.R.eval v) (fun i=>vote p X o (region w g i) a r) ∧ Indexed s v out p X o ∧ agree (s.floor.eval v) out m:=by
  let mid:=rows 0 m (s.build.rows v)
  obtain ⟨idx,prefix_⟩:=built s v m p X o a r sz src
  have raw:=kept sz src prefix_
  obtain ⟨line_,past⟩:=collected s.R s.votes s.point v mid p X o a r (by
    intro i hi;obtain ⟨room,dims,read_⟩:=selected s v mid p X o a r sz raw idx i hi
    exact ⟨room,dims,read_,by simpa only [point,Term.lifted] using cap,by simpa only [point,Term.lifted] using height (region w g i),by simpa only [point,Term.lifted] using small⟩)
  obtain ⟨us,_,dl,gl,il,rl,cl,nl,vl⟩:=sites s v w g sz
  simp only [every,Family.rows,rows_append]
  refine ⟨line_,⟨idx.where_.retain (by omega) past,
    idx.inputs.retain (by change s.privateFlags.eval v+_≤s.votes.eval v;omega) past,
    idx.ranks.retain (by change s.privRanks.eval v+_≤s.votes.eval v;omega) past,
    idx.cutRank.retain (by change s.cutRanks.eval v+_≤s.votes.eval v;omega) past,?_⟩,fun j hj=>(past j (by omega)).trans (prefix_ j hj)⟩
  intro j;have hi:=j.isLt;exact (past _ (by change s.named.eval v+(w+j.val)<s.votes.eval v;omega)).trans (idx.named j)

end Paper7.CircuitBlocks.Feedback.Evaluation.Plan
#print axioms Paper7.CircuitBlocks.Feedback.Evaluation.Plan.sampled

