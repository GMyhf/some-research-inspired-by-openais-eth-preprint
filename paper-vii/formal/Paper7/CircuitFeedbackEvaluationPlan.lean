import Paper7.CircuitFeedbackEvaluationDirectory
import Paper7.CircuitFeedbackEvaluationCollection

namespace Paper7.CircuitBlocks.Feedback.Evaluation
open SharedCircuit TruthCNF CircuitEncoding Boundary Boundary.Source Boundary.BlockEntry NativeBinary CircuitLanguages.Preparation Matrix
open QuadraticVerifier.RankReduction.Physical.GateQueries QuadraticVerifier.RankReduction.Physical.GateQueries.BarePolicy
open WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree Formula Interpreter Flat

structure Plan (k:ℕ) where
  W:Term k
  G:Term k
  B:Term k
  start:Term k
  ptr:Term k
  cut:Term k
  K:Term k
  H:Term k
  mask:Term k
  floor:Term k

namespace Plan
def U (s:Plan k):=unitCount s.W s.G
def R (s:Plan k):=plus1 s.U
def high (s:Plan k):=s.mask.plus s.H
def labs (s:Plan k):=Network.labelsAt s.floor s.G s.U
def homes (s:Plan k):=Network.gatesAt s.floor s.G s.U
def privateFlags (s:Plan k):=Network.inputsAt s.homes s.G s.U
def privRanks (s:Plan k):=Network.ranksAt s.homes s.W s.G s.U
def cutRanks (s:Plan k):=Network.cutRankAt s.homes s.W s.G s.U
def named (s:Plan k):=Network.outputAt s.homes s.W s.G s.U
def votes (s:Plan k):=s.named.plus s.U

structure Sizes (s:Plan k) (v:Fin k→ℕ) (w g:ℕ):Prop where
  wi:s.W.eval v=w
  gs:s.G.eval v=g
  cap:w+g≤2^s.B.eval v
  kfit:s.K.eval v≤w+g
  hfit:s.H.eval v≤w
  names:w+g≤s.floor.eval v
  body:s.start.eval v+g*(6+2*s.B.eval v)≤s.floor.eval v
  ptr:s.ptr.eval v+s.B.eval v≤s.floor.eval v
  cut:s.cut.eval v+(w+g)≤s.floor.eval v
  high:s.high.eval v+(w+g)≤s.floor.eval v
  low:s.mask.eval v+w≤s.floor.eval v

structure Source (s:Plan k) (v:Fin k→ℕ) (m:ℤ→Bool) (p:Graph w g) (X:Cut w g) (o:Fin g) (a r:ℕ):Prop where
  raw:view m (s.start.eval v) (g*(6+2*s.B.eval v))=Code.block (s.B.eval v) (table p (fun _=>none))
  output:ExplicitAddress.numeric m (s.ptr.eval v) (s.B.eval v)=w+o.val
  cut:Line m (s.cut.eval v) (w+g) (encodedCut X)
  high:Number m (s.high.eval v) (s.K.eval v) a
  low:Number m (s.mask.eval v) (s.H.eval v) r

theorem kept {s:Plan k} {v:Fin k→ℕ} {m m':ℤ→Bool} {p:Graph w g} {X:Cut w g} {o:Fin g} {a r:ℕ}
    (sz:Sizes s v w g) (src:Source s v m p X o a r) (same:agree (s.floor.eval v) m' m):Source s v m' p X o a r:=by
  have c:=sz.high;have d:=sz.low;have k:=sz.kfit;have h:=sz.hfit
  exact ⟨(view_stable _ _ _ m m' same sz.body).trans src.raw,(ExplicitStack.number_stable _ _ _ m' m same sz.ptr).trans src.output,
    src.cut.keep sz.cut same,fun i=>(same _ (by have:=i.isLt;omega)).trans (src.high i),fun i=>(same _ (by have:=i.isLt;omega)).trans (src.low i)⟩

theorem sites (s:Plan k) (v:Fin k→ℕ) (w g:ℕ) (sz:Sizes s v w g):
    let u:=w+g;let n:=u+1;let d:=s.floor.eval v;let l:=s.labs.eval v;let a:=s.homes.eval v;let i:=s.privateFlags.eval v;let r:=s.privRanks.eval v;let c:=s.cutRanks.eval v;let f:=s.named.eval v
    s.U.eval v=u ∧ s.R.eval v=n ∧ d+g*u≤l ∧ a=l+u*u ∧ i=a+n*g ∧ r=i+n*w ∧ c=r+n*((w+1)*(w+1)) ∧ f=c+(u+1)*(u+1) ∧ s.votes.eval v=f+u:=by
  have us:s.U.eval v=w+g:=congrArg₂ Nat.add sz.wi sz.gs
  obtain ⟨ds,cl,lb,ga⟩:=Network.positions s.floor s.G s.U v;simp only [sz.gs,us] at ds cl lb ga
  obtain ⟨ip,rp,cp,np⟩:=Network.directory_shape s.homes s.W s.G s.U v;simp only [sz.wi,sz.gs,us] at ip rp cp np
  refine ⟨us,congrArg (·+1) us,?_,ga,ip,rp,cp,np,congrArg (s.named.eval v+·) us⟩
  change _≤(Network.labelsAt s.floor s.G s.U).eval v;omega

def build (s:Plan k):Family k:=.seq (Network.prepare s.floor s.W s.G s.B s.start s.cut s.floor)
  (.seq (Network.distribute s.W s.G s.U s.floor s.cut s.labs s.homes) (Network.directory s.W s.G s.U s.B s.ptr s.cut s.homes))
abbrev Indexed (s:Plan k) (v:Fin k→ℕ) (m:ℤ→Bool) (p:Graph w g) (X:Cut w g) (o:Fin g):Prop:=
  Network.Indexed s.W s.G s.U s.B s.ptr s.cut s.homes v m p X o

theorem built (s:Plan k) (v:Fin k→ℕ) (m:ℤ→Bool) (p:Graph w g) (X:Cut w g) (o:Fin g) (a r:ℕ)
    (sz:Sizes s v w g) (src:Source s v m p X o a r):
    let out:=rows 0 m ((build s).rows v);Indexed s v out p X o ∧ agree (s.floor.eval v) out m:=by
  obtain ⟨us,_,dl,gl,il,rl,_,_,_⟩:=sites s v w g sz
  let m1:=rows 0 m ((Network.prepare s.floor s.W s.G s.B s.start s.cut s.floor).rows v)
  let m2:=rows 0 m1 ((Network.distribute s.W s.G s.U s.floor s.cut s.labs s.homes).rows v)
  obtain ⟨dep_,lab_,k1⟩:=Network.prepared s.floor s.W s.G s.B s.start s.cut s.floor v m p X sz.wi sz.gs sz.cap sz.names sz.body le_rfl sz.cut src.raw src.cut
  have x:=sz.cut;have q:=sz.ptr
  obtain ⟨gh,pr,k2⟩:=Network.distributed s.W s.G s.U s.floor s.cut s.labs s.homes v m1 p X sz.wi sz.gs us (by omega) (by omega) gl.ge dep_ (src.cut.keep sz.cut k1) lab_
  have early:agree (s.floor.eval v) m2 m:=fun i hi=>(k2 i (by omega)).trans (k1 i hi)
  have fields:=kept sz src early
  obtain ⟨idx,k3⟩:=Network.indexed s.W s.G s.U s.B s.ptr s.cut s.homes v m2 p X o sz.wi sz.gs us (by omega) (by omega) fields.cut fields.output gh pr
  simp only [build,Family.rows,rows_append];exact ⟨idx,fun i hi=>(k3 i (by change i<s.privRanks.eval v;omega)).trans (early i hi)⟩

end Plan
end Paper7.CircuitBlocks.Feedback.Evaluation
#print axioms Paper7.CircuitBlocks.Feedback.Evaluation.Plan.built

