import Paper7.CircuitFeedbackControllerSeek

namespace Paper7.CircuitBlocks.Feedback.Controller
open SharedCircuit TruthCNF CircuitEncoding Boundary Boundary.Source Boundary.BlockEntry NativeBinary CircuitLanguages.Preparation Matrix Evaluation
open QuadraticVerifier.RankReduction.Physical.GateQueries QuadraticVerifier.RankReduction.Physical.GateQueries.BarePolicy
open WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree Formula Interpreter Flat

structure Site (l:Search.Layout k) (v:Fin k→ℕ) (w g:ℕ):Prop where
  valid:Search.Valid l v w g
  kBound:l.limit.eval v≤w+g
  hBound:l.height.eval v≤w
  address:(pointer l).eval v+l.B.eval v≤l.found.eval v

theorem Site.space {l:Search.Layout k} {v:Fin k→ℕ} {w g:ℕ} (s:Site l v w g):
    (plan l).Placement (word l) (total l) (tallies l) v w g:=placed l v w g s.valid s.kBound s.hBound s.address

theorem Site.ordering {l:Search.Layout k} {v:Fin k→ℕ} {w g:ℕ} (s:Site l v w g):
    let f:=l.found.eval v;let b:=(flag l).eval v;let a:=(total l).eval v;let c:=(ceiling l).eval v
    0<f ∧ f+1+(w+g)=b ∧ b+1=a ∧ a≤c ∧ a+(word l).eval v≤c:=by
  obtain ⟨_,_,L,b,a,t,m,ceil_,_⟩:=here l v w g s.valid.wi s.valid.gs
  have pos:=s.valid.zero;have sz:=s.valid.body
  exact ⟨by omega,b.symm,a.symm,by omega,by omega⟩

structure Frame (l:Search.Layout k) (v:Fin k→ℕ) (m:ℤ→Bool) (p:Graph w g) (o:Fin g):Prop where
  raw:Search.Body l v p m
  address:ExplicitAddress.numeric m ((pointer l).eval v) (l.B.eval v)=w+o.val

theorem Frame.stay {l:Search.Layout k} {v:Fin k→ℕ} {m z:ℤ→Bool} {p:Graph w g} {o:Fin g}
    (s:Site l v w g) (src:Frame l v m p o) (keep:∀i:ℕ,0 < i → i < l.found.eval v → z i=m i):Frame l v z p o:=by
  have a:=s.valid.body;have ap:=s.valid.zero;have b:=s.address;have bp:=s.space.ptr0
  change 0<(pointer l).eval v at bp
  constructor
  · apply Eq.trans _ src.raw;apply view_congr;intro i hi;exact keep _ (by omega) (by omega)
  · apply Eq.trans _ src.address;apply congrArg FiniteThreshold.number;funext i;have hi:=i.isLt;exact keep _ (by omega) (by omega)

theorem Frame.lower {l:Search.Layout k} {v:Fin k→ℕ} {m z:ℤ→Bool} {p:Graph w g} {o:Fin g}
    (s:Site l v w g) (src:Frame l v m p o) (keep:agree ((ceiling l).eval v) z m):Frame l v z p o:=by
  obtain ⟨_,a,b,c,_⟩:=s.ordering
  exact src.stay s (fun i _ lt=>keep i (by omega))

theorem holds_lower {l:Search.Layout k} {v:Fin k→ℕ} {m z:ℤ→Bool} {w g:ℕ} {xs:List Bool}
    (s:Site l v w g) (len:xs.length=w+g) (old:Search.Holds l v m xs) (keep:agree ((ceiling l).eval v) z m):Search.Holds l v z xs:=by
  obtain ⟨_,a,b,c,_⟩:=s.ordering;exact old.keep (by omega) keep

theorem seek_result (l:Search.Layout k) (v:Fin k→ℕ) (m:ℤ→Bool) (p:Graph w g) (o:Fin g) (xs:List Bool)
    (s:Site l v w g) (len:xs.length=w+g) (src:Frame l v m p o) (seen:Search.Holds l v m xs):
    let out:=rows 0 m ((seek l).rows v);let ok:=Search.judge p (l.height.eval v) xs;let mv:=Successor.move (l.limit.eval v) xs
    out 0=(!ok && !mv.1) ∧ out (l.found.eval v)=ok ∧ out ((flag l).eval v)=ok ∧
    Search.Holds l v out (if ok then xs else mv.2) ∧ Frame l v out p o ∧ Cleared l v out:=by
  let m1:=rows 0 m ((Search.round l).rows v);let m2:=rows 0 m1 ((initializeCounts l).rows v)
  let ok:=Search.judge p (l.height.eval v) xs;let mv:=Successor.move (l.limit.eval v) xs
  obtain ⟨pos,bank,_,_,_⟩:=s.ordering
  have lt:l.found.eval v<(flag l).eval v:=by omega
  obtain ⟨stop,hit,field,_⟩:=Search.round_value l v m p xs len s.valid src.raw seen
  change m1 0=(ok || !mv.1) at stop;change m1 (l.found.eval v)=ok at hit
  change Search.Holds l v m1 (if ok then xs else mv.2) at field
  have pre:=search_past l v m p xs len s.valid src.raw seen
  obtain ⟨halt,marker,keep,zero⟩:=initialized l v m1 pos
  have len2:(if ok then xs else mv.2).length=w+g:=by cases ok <;>simp only [Bool.false_eq_true,if_false,if_true,Successor.length_move,len,mv]
  simp only [seek,Family.rows,rows_append]
  refine ⟨?_,(keep _ pos lt).trans hit,marker.trans hit,?_,?_,zero⟩
  · change m2 0=(!ok && !mv.1);apply halt.trans;rw [stop,hit];cases ok <;>simp
  · intro i hi;have iLt:i<w+g:=hi.trans_eq len2
    exact (keep _ (by omega) (by omega)).trans (field i hi)
  · exact (src.stay s pre).stay s (fun i hi hj=>keep i hi (hj.trans lt))

end Paper7.CircuitBlocks.Feedback.Controller
#print axioms Paper7.CircuitBlocks.Feedback.Controller.seek_result

