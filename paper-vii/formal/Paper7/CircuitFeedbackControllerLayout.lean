import Paper7.CircuitFeedbackEvaluationAdvance

namespace Paper7.CircuitBlocks.Feedback.Controller
open SharedCircuit TruthCNF CircuitEncoding Boundary Boundary.Source Boundary.BlockEntry NativeBinary CircuitLanguages.Preparation Matrix Evaluation
open QuadraticVerifier.RankReduction.Physical.GateQueries QuadraticVerifier.RankReduction.Physical.GateQueries.BarePolicy
open WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree Formula Interpreter Flat

def names (l:Search.Layout k):=unitCount l.W l.G
def word (l:Search.Layout k):=plus1 l.W
def flag (l:Search.Layout k):=(plus1 l.found).plus (names l)
def total (l:Search.Layout k):=plus1 (flag l)
def tallies (l:Search.Layout k):=(total l).plus (word l)
def counter (l:Search.Layout k):=after (tallies l) (plus1 (names l)) (word l)
def ceiling (l:Search.Layout k):=((counter l).plus l.W).plus (names l)
def pointer (l:Search.Layout k):=afterGrid l.start l.G (stepWidth l.B)
def plan (l:Search.Layout k):Evaluation.Plan k:=
  ⟨l.W,l.G,l.B,l.start,pointer l,plus1 l.found,l.limit,l.height,counter l,ceiling l⟩
def outputWidth (l:Search.Layout k):=plus1 (word l)

theorem here (l:Search.Layout k) (v:Fin k→ℕ) (w g:ℕ) (wi:l.W.eval v=w) (gs:l.G.eval v=g):
    let u:=w+g;let f:=l.found.eval v;let t:=(total l).eval v;let b:=(tallies l).eval v;let m:=(counter l).eval v
    (plan l).U.eval v=u ∧ (plan l).R.eval v=u+1 ∧ (word l).eval v=w+1 ∧ (flag l).eval v=f+1+u ∧ t=(flag l).eval v+1 ∧
      b=t+(w+1) ∧ m=b+(u+1)*(w+1) ∧ (ceiling l).eval v=m+w+u ∧ (pointer l).eval v=l.start.eval v+g*(6+2*l.B.eval v):=by
  have n:(names l).eval v=w+g:=congrArg₂ Nat.add wi gs;have r:(plus1 (names l)).eval v=w+g+1:=congrArg (·+1) n
  have a:(word l).eval v=w+1:=congrArg (·+1) wi
  exact ⟨n,r,a,congrArg (l.found.eval v+1+·) n,rfl,congrArg ((total l).eval v+·) a,
    by rw [counter,after_eval,r,a],by change (counter l).eval v+l.W.eval v+(names l).eval v=_;rw [wi,n],
    by rw [pointer,after_value,gs,stepWidth_value]⟩

theorem placed (l:Search.Layout k) (v:Fin k→ℕ) (w g:ℕ) (valid:Search.Valid l v w g) (kFit:l.limit.eval v≤w+g) (hFit:l.height.eval v≤w)
    (ptrFit:(pointer l).eval v+l.B.eval v≤l.found.eval v):
    (plan l).Placement (word l) (total l) (tallies l) v w g:=by
  obtain ⟨u,r,wid,f,t,b,m,c,ptr⟩:=here l v w g valid.wi valid.gs
  have z:=valid.zero;have s:=valid.body;have n:=valid.numerals
  have cap:=valid.cap
  have fits:Evaluation.Plan.Sizes (plan l) v w g:=by
    constructor
    · exact valid.wi
    · exact valid.gs
    · exact cap
    · exact kFit
    · exact hFit
    · change w+g≤(ceiling l).eval v;omega
    · change l.start.eval v+g*(6+2*l.B.eval v)≤(ceiling l).eval v;omega
    · change (pointer l).eval v+l.B.eval v≤(ceiling l).eval v;omega
    · change l.found.eval v+1+(w+g)≤(ceiling l).eval v;omega
    · change (counter l).eval v+l.height.eval v+(w+g)≤(ceiling l).eval v;omega
    · change (counter l).eval v+w≤(ceiling l).eval v;omega
  exact ⟨fits,by omega,by rw [b,wid],by change (tallies l).eval v+(plan l).R.eval v*(word l).eval v≤(counter l).eval v;rw [r,wid,m],
    by change (counter l).eval v+(l.height.eval v+l.limit.eval v)≤(ceiling l).eval v;omega,
    by change l.start.eval v+g*(6+2*l.B.eval v)≤(total l).eval v;omega,by change (pointer l).eval v+l.B.eval v≤(total l).eval v;omega,
    by change l.found.eval v+1+(w+g)≤(total l).eval v;omega,z,by change 0<(pointer l).eval v;omega,Nat.zero_lt_succ _⟩

theorem original_pointer (p:Graph w g) (o:Fin g) (K H:ℕ):
    let s:=Search.source p o;let B:=Code.width w g;let v:=Search.values s.length w g B K H;let m:=memory (false::s)
    (pointer Search.original).eval v+B≤Search.original.found.eval v ∧ ExplicitAddress.numeric m ((pointer Search.original).eval v) B=w+o.val:=by
  let s:=Search.source p o;let B:=Code.width w g;let v:=Search.values s.length w g B K H;let m:=memory (false::s)
  let h:=List.replicate B true++[false]++Code.field B w++Code.field B g
  let code:=Code.block B (table p (fun _=>none));let pre:=false::(h++code)
  have raw:false::s=pre++Code.field B (w+o.val):=by simp only [s,Search.source,circuit,Code.write,Code.address,h,code,pre,List.cons_append,List.append_assoc];rfl
  have e0:Search.original.start.eval v=3*B+2:=by change B+B+B+2=_;omega
  have e1:(pointer Search.original).eval v=3*B+2+g*(6+2*B):=by rw [pointer,after_value,stepWidth_value];change Search.original.start.eval v+g*(6+2*B)=_;rw [e0]
  have len:pre.length=3*B+2+g*(6+2*B):=by simp [pre,h,code,Code.field_length,Code.block_length];omega
  have f:Search.original.found.eval v=s.length+1:=rfl
  have length_:s.length=g*(6+2*B)+4*B+1:=Code.size (circuit p o)
  have all_:view m 0 (pre++Code.field B (w+o.val)).length=pre++Code.field B (w+o.val):=by rw [←raw];exact memory_view _
  have field:=(view_split m 0 pre (Code.field B (w+o.val)) all_).2;rw [Nat.zero_add,Code.field_length,len,←e1] at field
  have range_:=Code.room w g;change w+g+2<2^B at range_;have og:=o.isLt
  exact ⟨by rw [e1,f];omega,ExplicitFile.numeric_field _ _ _ _ field (by change w+o.val<2^B;omega)⟩

end Paper7.CircuitBlocks.Feedback.Controller
#print axioms Paper7.CircuitBlocks.Feedback.Controller.placed
#print axioms Paper7.CircuitBlocks.Feedback.Controller.original_pointer

