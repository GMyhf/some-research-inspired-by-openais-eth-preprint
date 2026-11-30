import Paper7.CircuitFeedbackControllerFrame

namespace Paper7.CircuitBlocks.Feedback.Controller
open SharedCircuit TruthCNF CircuitEncoding Boundary Boundary.Source Boundary.BlockEntry NativeBinary CircuitLanguages.Preparation Matrix Evaluation
open QuadraticVerifier.RankReduction.Physical QuadraticVerifier.RankReduction.Physical.GateQueries QuadraticVerifier.RankReduction.Physical.GateQueries.BarePolicy
open WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree Formula Interpreter Flat

def program (l:Search.Layout k):Family k:=
  choose ((plan l).advance (word l) (total l) (tallies l)) (seek l) l.found (ceiling l)
def Active (l:Search.Layout k) (v:Fin k→ℕ) (m:ℤ→Bool):Prop:=m (l.found.eval v)=true ∧ m ((flag l).eval v)=true

theorem zero_state (l:Search.Layout k) (v:Fin k→ℕ) (m:ℤ→Bool) (p:Graph w g) (o:Fin g) (xs:List Bool)
    (site:Site l v w g) (len:xs.length=w+g) (frame:Frame l v m p o) (holds:Search.Holds l v m xs) (clear:Cleared l v m):
    (plan l).State (word l) (total l) (tallies l) v m p (mask (Successor.subset_ w g xs)) o 0 0:=by
  let s:=plan l;let a:=(total l).eval v;let b:=(tallies l).eval v;let d:=(counter l).eval v;let c:=(ceiling l).eval v
  let W:=(word l).eval v;let R:=s.R.eval v
  have space:=site.space
  have ar:a+W≤b:=space.arr;have br:b+R*W≤d:=space.mask;have dr:d+(l.height.eval v+l.limit.eval v)≤c:=space.top_
  constructor
  · refine ⟨frame.raw,frame.address,?_⟩
    intro i hi;have eq:addr (unrank (w:=w) (g:=g) ⟨i,hi⟩)=i:=addr_unrank ..
    change m (l.found.eval v+1+i:ℕ)=encodedCut _ i
    rw [encodedCut,dif_pos hi,Successor.subset_bit,eq];exact holds _ (hi.trans_eq len.symm)
  · intro i;have hi:=i.isLt;change i.val<l.height.eval v+l.limit.eval v at hi
    have z:=clear (d+i.val) (by change a≤d+i.val;omega) (by change d+i.val<c;omega)
    simpa only [Evaluation.packed,Nat.mul_zero,Nat.add_zero,Nat.zero_testBit] using z
  · intro i hi j hj;have ix:=within b R W i j hi hj
    have z:=clear (b+i*W+j) (by change a≤b+i*W+j;omega) (by change b+i*W+j<c;omega)
    simpa only [Evaluation.tally,Finset.range_zero,Finset.sum_empty,Nat.zero_testBit] using z
  · intro i;have hi:i.val<W:=i.isLt;have z:=clear (a+i.val) (Nat.le_add_right ..) (by change a+i.val<c;omega)
    simpa only [Evaluation.total,Finset.range_zero,Finset.sum_empty,Nat.zero_testBit] using z

theorem retained (l:Search.Layout k) (v:Fin k→ℕ) (m z:ℤ→Bool) (p:Graph w g) (X:Cut w g) (o:Fin g) (a r:ℕ)
    (site:Site l v w g) (st:(plan l).State (word l) (total l) (tallies l) v m p X o a r) (same:agree ((ceiling l).eval v) z m):
    (plan l).State (word l) (total l) (tallies l) v z p X o a r:=by
  have sp:=site.space;have ar:=sp.arr;have br:=sp.mask;have dr:=sp.top_
  change (counter l).eval v+(l.height.eval v+l.limit.eval v)≤(ceiling l).eval v at dr
  change (tallies l).eval v+(plan l).R.eval v*(word l).eval v≤(counter l).eval v at br
  exact ⟨Plan.preserved sp st.source (fun i _ lo=>same _ (by omega)),Arithmetic.num_keep st.counter sp.top_ same,
    st.counts.retain (by omega) same,Arithmetic.num_keep st.global_ (by omega) same⟩

theorem count_step (l:Search.Layout k) (v:Fin k→ℕ) (m:ℤ→Bool) (p:Graph w g) (X:Cut w g) (o:Fin g) (a r:ℕ)
    (site:Site l v w g) (st:(plan l).State (word l) (total l) (tallies l) v m p X o a r) (pin:Active l v m)
    (cap:visible X≤l.limit.eval v) (height:∀b,dimension p X b≤l.height.eval v) (aFit:a<2^l.limit.eval v) (rFit:r<2^l.height.eval v):
    let out:=rows 0 m ((program l).rows v);let done_:=r+1=2^l.height.eval v
    out 0=decide (done_ ∧ a+1=2^l.limit.eval v) ∧
      (plan l).State (word l) (total l) (tallies l) v out p X o (if done_ then a+1 else a) (if done_ then 0 else r+1) ∧ Active l v out:=by
  let s:=plan l;let yes:=s.advance (word l) (total l) (tallies l);let c:=(ceiling l).eval v;let f:=l.found.eval v;let b:=(flag l).eval v
  obtain ⟨pos,bank,arr,lim,_⟩:=site.ordering
  have fPos:0<f:=pos;have fLt:f<b:=by change f+1+(w+g)=b at bank;omega
  have bLt:b<(total l).eval v:=by change b+1=(total l).eval v at arr;omega
  have ok (z:ℤ→Bool) (same:agree c z m):rows 0 z (yes.rows v) f=true:=by
    have new_:=Plan.advanced s (word l) (total l) (tallies l) v z p X o a r site.space (retained l v m z p X o a r site st same) cap height aFit rFit
    exact (new_.2.2 f fPos (fLt.trans bLt)).trans ((same f ((fLt.trans bLt).trans_le lim)).trans pin.1)
  obtain ⟨z,copy,output⟩:=yes_run yes (seek l) l.found (ceiling l) v m ((fLt.trans bLt).trans_le lim) pin.1 ok
  obtain ⟨stop,step_,prefix_⟩:=Plan.advanced s (word l) (total l) (tallies l) v z p X o a r site.space (retained l v m z p X o a r site st copy) cap height aFit rFit
  have z0:=output 0 (by change 0<c;change (total l).eval v≤c at lim;omega)
  refine ⟨z0.trans stop,retained l v _ _ p X o _ _ site step_ output,?_,?_⟩
  · exact (output f ((fLt.trans bLt).trans_le lim)).trans (ok z copy)
  · exact (output b (bLt.trans_le lim)).trans ((prefix_ b (fPos.trans fLt) bLt).trans ((copy b (bLt.trans_le lim)).trans pin.2))

end Paper7.CircuitBlocks.Feedback.Controller
#print axioms Paper7.CircuitBlocks.Feedback.Controller.zero_state
#print axioms Paper7.CircuitBlocks.Feedback.Controller.count_step

