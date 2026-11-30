import Paper7.CircuitFeedbackEvaluationNetwork

namespace Paper7.CircuitBlocks.Feedback.Evaluation.Network
open SharedCircuit TruthCNF Boundary Boundary.Source Boundary.BlockEntry NativeBinary CircuitLanguages.Preparation Matrix
open QuadraticVerifier.RankReduction.Physical.GateQueries QuadraticVerifier.RankReduction.Physical.GateQueries.BarePolicy
open WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree Formula Interpreter Flat

def inputsAt (A G U:Term k):=after A (plus1 U) G
def ranksAt (A W G U:Term k):=after (inputsAt A G U) (plus1 U) W
def cutRankAt (A W G U:Term k):=after (ranksAt A W G U) (plus1 U) (span W)
def outputAt (A W G U:Term k):=endRank (cutRankAt A W G U) U

def distribute (W G U dep cut labels A:Term k):Family k:=
  .seq (gateFlags W G U dep cut labels A) (inputFlags W U cut labels (inputsAt A G U))
theorem distributed (W G U dep cut lab A:Term k) (v:Fin k→ℕ) (m:ℤ→Bool) (p:Graph w g) (X:Cut w g)
    (wi:W.eval v=w) (gs:G.eval v=g) (us:U.eval v=w+g) (dr:dep.eval v+g*(w+g)≤A.eval v) (xs:cut.eval v+(w+g)≤A.eval v)
    (lr:lab.eval v+(w+g)*(w+g)≤A.eval v) (data_:Board m (dep.eval v) g (w+g) (valueAt p)) (bits:Line m (cut.eval v) (w+g) (encodedCut X))
    (names:Board m (lab.eval v) (w+g) (w+g) (firstIn (nameConnection p X))):
    let out:=rows 0 m ((distribute W G U dep cut lab A).rows v);let n:=w+g+1
    Board out (A.eval v) n g (gateAt p X) ∧ Board out ((inputsAt A G U).eval v) n w (fun b=>privateBits p X (region w g b)) ∧ agree (A.eval v) out m:=by
  let B:=inputsAt A G U;let mid:=rows 0 m ((gateFlags W G U dep cut lab A).rows v)
  have extent:B.eval v=A.eval v+(w+g+1)*g:=by change (after A (plus1 U) G).eval v=_;rw [after_eval,gs];change _+(U.eval v+1)*g=_;rw [us]
  obtain ⟨hosts,kept⟩:=gate_rows W G U dep cut lab A v m p X wi gs us dr xs lr data_ bits names
  obtain ⟨privs,same⟩:=input_rows W U cut lab B v mid p X wi us (by omega) (by omega) (bits.keep xs kept) (names.retain lr kept)
  simp only [distribute,Family.rows,rows_append]
  exact ⟨Board.retain hosts extent.ge same,privs,fun q h=>(same _ (by omega)).trans (kept q h)⟩

def directory (W G U width ptr cut A:Term k):Family k:=
  let src:=inputsAt A G U;let ro:=ranksAt A W G U;let cr:=cutRankAt A W G U;let named:=outputAt A W G U
  .seq (banks (plus1 U) W src ro) (.seq (rankBook cut cr U) (labels U width ptr named))

theorem directory_shape (A W G U:Term k) (v:Fin k→ℕ):
    let a:=A.eval v;let w:=W.eval v;let g:=G.eval v;let u:=U.eval v;let n:=u+1
    let ip:=(inputsAt A G U).eval v;let pr:=(ranksAt A W G U).eval v;let cr:=(cutRankAt A W G U).eval v;let op:=(outputAt A W G U).eval v
    ip=a+n*g ∧ pr=ip+n*w ∧ cr=pr+n*((w+1)*(w+1)) ∧ op=cr+(u+1)*(u+1):=by
  exact ⟨after_eval ..,after_eval ..,by rw [cutRankAt,after_eval,span_value];rfl,rank_end ..⟩

structure Indexed (W G U width ptr cut A:Term k) (v:Fin k→ℕ) (m:ℤ→Bool) (p:Graph w g) (X:Cut w g) (o:Fin g):Prop where
  where_:Board m (A.eval v) (w+g+1) g (gateAt p X)
  inputs:Board m ((inputsAt A G U).eval v) (w+g+1) w (fun b=>privateBits p X (region w g b))
  ranks:Board m ((ranksAt A W G U).eval v) (w+g+1) ((w+1)*(w+1)) (fun b=>flatRank w (privateBits p X (region w g b)))
  cutRank:RankBoard m ((cutRankAt A W G U).eval v) (w+g) (encodedCut X)
  named:∀t:Fin g,m ((outputAt A W G U).eval v+(w+t.val):ℕ)=decide (t=o)

theorem indexed (W G U width ptr cut A:Term k) (v:Fin k→ℕ) (m:ℤ→Bool) (p:Graph w g) (X:Cut w g) (o:Fin g)
    (wi:W.eval v=w) (gs:G.eval v=g) (us:U.eval v=w+g) (xs:cut.eval v+(w+g)≤A.eval v) (ps:ptr.eval v+width.eval v≤A.eval v)
    (pins:Line m (cut.eval v) (w+g) (encodedCut X)) (output:ExplicitAddress.numeric m (ptr.eval v) (width.eval v)=w+o.val)
    (gates:Board m (A.eval v) (w+g+1) g (gateAt p X)) (inputs:Board m ((inputsAt A G U).eval v) (w+g+1) w (fun b=>privateBits p X (region w g b))):
    let out:=rows 0 m ((directory W G U width ptr cut A).rows v)
    Indexed W G U width ptr cut A v out p X o ∧ agree ((ranksAt A W G U).eval v) out m:=by
  let src:=inputsAt A G U;let ro:=ranksAt A W G U;let cr:=cutRankAt A W G U;let named:=outputAt A W G U
  let u:=w+g;let n:=u+1;let f:=fun b=>privateBits p X (region w g b);let h:=(w+1)*(w+1)
  have nsize:(plus1 U).eval v=n:=congrArg (·+1) us
  obtain ⟨ip,rp,cp,np⟩:=directory_shape A W G U v;simp only [wi,gs,us] at ip rp cp np
  change src.eval v=A.eval v+n*g at ip;change ro.eval v=src.eval v+n*w at rp
  change cr.eval v=ro.eval v+n*h at cp;change named.eval v=cr.eval v+(u+1)*(u+1) at np
  let m1:=rows 0 m ((banks (plus1 U) W src ro).rows v);let m2:=rows 0 m1 ((rankBook cut cr U).rows v)
  obtain ⟨bank,keep1⟩:=banked (plus1 U) W src ro v m f (by rw [nsize,wi];exact rp.ge) (by rw [nsize,wi];exact inputs)
  rw [nsize,wi] at bank
  have early1:agree (A.eval v) m1 m:=fun i hi=>keep1 _ (by omega)
  obtain ⟨count_,keep2⟩:=rank_written cut cr U v m1 (encodedCut X) (by rw [us];exact pins.keep xs early1) (by rw [us];omega)
  rw [us] at count_
  have early2:agree (A.eval v) m2 m:=fun i hi=>(keep2 i (by omega)).trans (early1 i hi)
  have port:ExplicitAddress.numeric m2 (ptr.eval v) (width.eval v)=w+o.val:=(ExplicitStack.number_stable _ _ _ _ _ early2 ps).trans output
  obtain ⟨labels_,keep3⟩:=label_values U width ptr named v m2 (w+o.val) (by omega) port
  have past:agree (ro.eval v) (rows 0 m2 ((labels U width ptr named).rows v)) m:=fun i hi=>(keep3 i (by omega)).trans ((keep2 i (by omega)).trans (keep1 i hi))
  simp only [directory,Family.rows,rows_append]
  refine ⟨⟨gates.retain (by change A.eval v+n*g≤ro.eval v;omega) past,inputs.retain rp.ge past,(Board.retain bank cp.ge keep2).retain (by change ro.eval v+n*h≤named.eval v;omega) keep3,count_.retain np.ge keep3,?_⟩,past⟩
  intro t;have hit:=labels_ (w+t.val) (by rw [us];exact Nat.add_lt_add_left t.isLt w)
  apply hit.trans;apply Bool.eq_iff_iff.mpr;simp only [decide_eq_true_eq,Nat.add_left_cancel_iff,Fin.val_inj];exact eq_comm

end Paper7.CircuitBlocks.Feedback.Evaluation.Network
#print axioms Paper7.CircuitBlocks.Feedback.Evaluation.Network.distributed
#print axioms Paper7.CircuitBlocks.Feedback.Evaluation.Network.indexed

