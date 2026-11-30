import Paper7.CircuitFeedbackEvaluationTransition

namespace Paper7.CircuitBlocks.Feedback.Evaluation.Plan
open SharedCircuit TruthCNF CircuitEncoding Boundary Boundary.Source Boundary.BlockEntry NativeBinary CircuitLanguages.Preparation Matrix
open QuadraticVerifier.RankReduction.Physical QuadraticVerifier.RankReduction.Physical.GateQueries QuadraticVerifier.RankReduction.Physical.GateQueries.BarePolicy
open WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree Formula Interpreter Flat

structure Placement (s:Plan k) (L sum_ oldRows:Term k) (v:Fin k→ℕ) (w g:ℕ):Prop where
  sz:Sizes s v w g
  positive:0<sum_.eval v
  arr:sum_.eval v+L.eval v≤oldRows.eval v
  mask:oldRows.eval v+s.R.eval v*L.eval v≤s.mask.eval v
  top_:s.mask.eval v+(s.H.eval v+s.K.eval v)≤s.floor.eval v
  source:s.start.eval v+g*(6+2*s.B.eval v)≤sum_.eval v
  ptr:s.ptr.eval v+s.B.eval v≤sum_.eval v
  cut:s.cut.eval v+(w+g)≤sum_.eval v
  start0:0<s.start.eval v
  ptr0:0<s.ptr.eval v
  cut0:0<s.cut.eval v

structure Original (s:Plan k) (v:Fin k→ℕ) (m:ℤ→Bool) (p:Graph w g) (X:Cut w g) (o:Fin g):Prop where
  raw:view m (s.start.eval v) (g*(6+2*s.B.eval v))=Code.block (s.B.eval v) (table p (fun _=>none))
  ptr:ExplicitAddress.numeric m (s.ptr.eval v) (s.B.eval v)=w+o.val
  cut:Line m (s.cut.eval v) (w+g) (encodedCut X)

theorem preserved {s:Plan k} {L sum_ oldRows:Term k} {v:Fin k→ℕ} {m m':ℤ→Bool} {p:Graph w g} {X:Cut w g} {o:Fin g}
    (place:Placement s L sum_ oldRows v w g) (src:Original s v m p X o) (stay:∀i:ℕ,0 < i → i < sum_.eval v → m' i=m i):Original s v m' p X o:=by
  have a:=place.source;have b:=place.ptr;have c:=place.cut;have ap:=place.start0;have bp:=place.ptr0;have cp:=place.cut0
  constructor
  · apply Eq.trans _ src.raw;apply view_congr;intro i hi;exact stay _ (by omega) (by omega)
  · apply Eq.trans _ src.ptr;apply congrArg FiniteThreshold.number;funext i;have:=i.isLt;exact stay _ (by omega) (by omega)
  · intro j hj;exact (stay _ (by omega) (by omega)).trans (src.cut j hj)

structure State (s:Plan k) (L sum_ oldRows:Term k) (v:Fin k→ℕ) (m:ℤ→Bool) (p:Graph w g) (X:Cut w g) (o:Fin g) (a r:ℕ):Prop where
  source:Original s v m p X o
  counter:Number m (s.mask.eval v) (s.H.eval v+s.K.eval v) (packed (s.H.eval v) a r)
  counts:Tallies s L oldRows v m p X o a r
  global_:Number m (sum_.eval v) (L.eval v) (total p X o a (s.H.eval v))

def advance (s:Plan k) (L sum_ oldRows:Term k):Family k:=.seq (s.countRound L sum_ oldRows) (Walsh.advanceMask (s.H.plus s.K) s.mask s.floor)

theorem advanced (s:Plan k) (L sum_ oldRows:Term k) (v:Fin k→ℕ) (m:ℤ→Bool) (p:Graph w g) (X:Cut w g) (o:Fin g) (a r:ℕ)
    (place:Placement s L sum_ oldRows v w g) (old:State s L sum_ oldRows v m p X o a r)
    (cap:visible X≤s.K.eval v) (height:∀b,dimension p X b≤s.H.eval v) (ar:a<2^s.K.eval v) (rr:r<2^s.H.eval v):
    let out:=rows 0 m ((s.advance L sum_ oldRows).rows v);let h:=s.H.eval v;let end_:=r+1=2^h
    out 0=decide (end_ ∧ a+1=2^s.K.eval v) ∧ State s L sum_ oldRows v out p X o (if end_ then a+1 else a) (if end_ then 0 else r+1) ∧
      ∀i:ℕ,0 < i → i < sum_.eval v → out i=m i:=by
  let h:=s.H.eval v;let k':=s.K.eval v;let n:=h+k';let A:=sum_.eval v;let B:=oldRows.eval v;let W:=L.eval v;let M:=s.mask.eval v;let F:=s.floor.eval v;let R:=s.R.eval v
  have pos:0<A:=place.positive;have arr:A+W≤B:=place.arr;have mb:B+R*W≤M:=place.mask;have fit:M+n≤F:=place.top_
  obtain ⟨low,high⟩:=split m M k' h a r rr old.counter
  have src:Source s v m p X o a r:=⟨old.source.raw,old.source.ptr,old.source.cut,high,low⟩
  let mid:=rows 0 m ((s.countRound L sum_ oldRows).rows v)
  obtain ⟨sumV,rowsV,rest⟩:=settled s L sum_ oldRows v m p X o a r place.sz src cap height ar rr arr (by change B+R*W≤F;omega) old.counts old.global_
  let j:=packed h a r
  have counter:Number mid M n j:=by
    intro i;have hi:=i.isLt
    exact (rest _ (by change M+i.val<F;omega) (Or.inr (by change A+W≤M+i.val;omega)) (Or.inr (by change B+R*W≤M+i.val;omega))).trans (old.counter i)
  obtain ⟨stop,word,keep⟩:=Walsh.incremented (s.H.plus s.K) s.mask s.floor v mid n j rfl (packed_lt k' h a r ar rr) (by change 0<M;omega) fit (counter.bounded fit)
  have num:=numeric_mask word
  let out:=rows 0 mid ((Walsh.advanceMask (s.H.plus s.K) s.mask s.floor).rows v)
  have early (i:ℕ) (nonzero:0 < i) (bound:i<A):out i=m i:=by
    exact (keep i (by change i<F;omega) (by omega) (Or.inl (by change i<M;omega))).trans (rest i (by change i<F;omega) (Or.inl bound) (Or.inl (by change i<B;omega)))
  have st:decide (j+1=2^n)=decide (r+1=2^h ∧ a+1=2^k'):=by apply Bool.eq_iff_iff.mpr;simp only [decide_eq_true_eq];exact terminal k' h a r ar rr
  have nextNum:j+1=packed h (if r+1=2^h then a+1 else a) (if r+1=2^h then 0 else r+1):=by
    by_cases end_:r+1=2^h
    · rw [if_pos end_,if_pos end_];exact packed_next h a r end_
    · rw [if_neg end_,if_neg end_];change 2^h*a+r+1=2^h*a+(r+1);omega
  simp only [advance,Family.rows,rows_append]
  refine ⟨stop.trans st,⟨preserved place old.source early,nextNum ▸ num,?_,?_⟩,early⟩
  · intro i hi z hz;have ix:=within B R W i z hi hz
    exact (keep _ (by change B+i*W+z<F;omega) (by change B+i*W+z≠0;omega) (Or.inl (by change B+i*W+z<M;omega))).trans (rowsV i hi z hz)
  · intro i;have hi:=i.isLt
    exact (keep _ (by change A+i.val<F;omega) (by change A+i.val≠0;omega) (Or.inl (by change A+i.val<M;omega))).trans (sumV i)

end Plan
end Paper7.CircuitBlocks.Feedback.Evaluation
#print axioms Paper7.CircuitBlocks.Feedback.Evaluation.Plan.advanced

