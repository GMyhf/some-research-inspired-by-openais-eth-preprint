import Paper7.CircuitFeedbackEvaluationBoards
import Paper7.CircuitFeedbackEvaluationGates
import Paper7.CircuitFeedbackEvaluationPadding

namespace Paper7.CircuitBlocks.Feedback.Evaluation
open SharedCircuit TruthCNF CircuitEncoding Boundary Boundary.Source Boundary.BlockEntry NativeBinary CircuitLanguages.Preparation Matrix
open QuadraticVerifier.RankReduction.Physical.GateQueries QuadraticVerifier.RankReduction.Physical.GateQueries.BarePolicy
open WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree Formula Interpreter Flat

structure Point (k:ℕ) where
  W:Term k
  G:Term k
  B:Term k
  start:Term k
  K:Term k
  H:Term k
  cut:Term k
  cutRank:Term k
  priv:Term k
  privRank:Term k
  cutWord:Term k
  privWord:Term k
  home:Term k
  named:Term k
  work:Term k

namespace Point
def U (s:Point k):=unitCount s.W s.G
def q (s:Point k):=s.work.plus s.U
def inputBank (s:Point k):=s.q.plus s.W
def block (s:Point k):=s.inputBank.plus s.W
def stack (s:Point k):=afterGrid s.block s.G (stepWidth s.B)
def flag (s:Point k):=after s.stack s.G (.constant 6)

structure Sizes (s:Point k) (v:Fin k→ℕ) (w g:ℕ):Prop where
  wi:s.W.eval v=w
  gs:s.G.eval v=g
  cap:w+g≤2^s.B.eval v
  kfit:s.K.eval v≤w+g
  hfit:s.H.eval v≤w
  body:s.start.eval v+g*(6+2*s.B.eval v)≤s.work.eval v
  cut:s.cut.eval v+(w+g)≤s.work.eval v
  cr:s.cutRank.eval v+(w+g+1)*(w+g+1)≤s.work.eval v
  priv:s.priv.eval v+w≤s.work.eval v
  pr:s.privRank.eval v+(w+1)*(w+1)≤s.work.eval v
  cw:s.cutWord.eval v+(w+g)≤s.work.eval v
  pw:s.privWord.eval v+w≤s.work.eval v
  gh:s.home.eval v+g≤s.work.eval v
  no_:s.named.eval v+(w+g)≤s.work.eval v

structure Data (s:Point k) (v:Fin k→ℕ) (m:ℤ→Bool) (p:Graph w g) (X:Cut w g) (b:Option (Signal w g)) (o:Fin g) (a r:ℕ):Prop where
  body:view m (s.start.eval v) (g*(6+2*s.B.eval v))=Code.block (s.B.eval v) (table p (fun _=>none))
  cut:Line m (s.cut.eval v) (w+g) (encodedCut X)
  cr:RankBoard m (s.cutRank.eval v) (w+g) (encodedCut X)
  priv:Line m (s.priv.eval v) w (privateBits p X b)
  pr:RankBoard m (s.privRank.eval v) w (privateBits p X b)
  cw:Number m (s.cutWord.eval v) (s.K.eval v) a
  pw:Number m (s.privWord.eval v) (s.H.eval v) r
  gh:∀i:Fin g,m (s.home.eval v+i.val:ℕ)=owned p X b i
  no_:∀t:Fin g,m (s.named.eval v+(w+t.val):ℕ)=decide (t=o)

theorem data_kept {s:Point k} {v:Fin k→ℕ} {m m':ℤ→Bool} {p:Graph w g} {X:Cut w g} {b:Option (Signal w g)} {o:Fin g} {a r:ℕ}
    (dims:Sizes s v w g) (known:Data s v m p X b o a r) (keep:agree (s.work.eval v) m' m):Data s v m' p X b o a r:=by
  have free:=dims.pw;have h:=dims.hfit;have pub:=dims.cw;have k:=dims.kfit
  refine ⟨(view_stable _ _ _ m m' keep dims.body).trans known.body,known.cut.keep dims.cut keep,known.cr.retain dims.cr keep,
    known.priv.keep dims.priv keep,known.pr.retain dims.pr keep,?_,?_,?_,?_⟩
  · intro i;have hi:=i.isLt;exact (keep _ (by omega)).trans (known.cw i)
  · intro i;have hi:=i.isLt;exact (keep _ (by omega)).trans (known.pw i)
  · intro i;have hi:=i.isLt;have:=dims.gh;exact (keep _ (by omega)).trans (known.gh i)
  · intro t;have hi:=t.isLt;have:=dims.no_;exact (keep _ (by omega)).trans (known.no_ t)

theorem geometry (s:Point k) (v:Fin k→ℕ) (w g:ℕ) (dims:Sizes s v w g):
    s.U.eval v=w+g ∧ s.q.eval v=s.work.eval v+(w+g) ∧ s.inputBank.eval v=s.q.eval v+w ∧ s.block.eval v=s.inputBank.eval v+w ∧
      s.stack.eval v=s.block.eval v+g*(6+2*s.B.eval v) ∧ s.flag.eval v=s.stack.eval v+6*g:=by
  have u:s.U.eval v=w+g:=congrArg₂ Nat.add dims.wi dims.gs
  exact ⟨u,congrArg (s.work.eval v+·) u,congrArg (s.q.eval v+·) dims.wi,congrArg (s.inputBank.eval v+·) dims.wi,
    by rw [stack,after_value,dims.gs,stepWidth_value],by rw [flag,after_eval,dims.gs];change _+g*6=_+6*g;omega⟩

end Point
end Paper7.CircuitBlocks.Feedback.Evaluation
#print axioms Paper7.CircuitBlocks.Feedback.Evaluation.Point.data_kept

