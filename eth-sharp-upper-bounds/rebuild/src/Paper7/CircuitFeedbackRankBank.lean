import Paper7.CircuitFeedbackComponents
import Paper7.CircuitBlocksLocalRankReads

namespace Paper7.CircuitBlocks.Feedback.Matrix
open Boundary Boundary.Source Boundary.BlockEntry NativeBinary CircuitLanguages.Preparation CircuitLanguages.Relativized
open QuadraticVerifier.RankReduction.Physical.GateQueries
open QuadraticVerifier.RankReduction.Physical.GateQueries.BarePolicy
open WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree Formula Interpreter Flat
open DNNF.OrdinaryTree.SparseOrder.PublicTree.Origins.Operand
open DNNF.OrdinaryTree.SparseOrder.PublicTree.RawTableau.GateSource

def flagTable (R W C X H:Term k):Family k:=
  storeGrid R W H (binary (fun c x=>c && !x) (cell C.up.up R.up.up (line k) (col k)) (lineBit X.up.up (col k)))

theorem flagged (R W C X H:Term k) (v:Fin k→ℕ) (m:ℤ→Bool) (f:ℕ→ℕ→Bool) (cut:ℕ→Bool)
    (size:W.eval v≤R.eval v) (roomC:C.eval v+R.eval v*R.eval v≤H.eval v) (roomX:X.eval v+R.eval v≤H.eval v)
    (known:Board m (C.eval v) (R.eval v) (R.eval v) f) (bits:Line m (X.eval v) (R.eval v) cut):
    Frames m (H.eval v) (W.eval v) (R.eval v) (fun i j=>f i j && !cut j) (rows 0 m ((flagTable R W C X H).rows v)):=by
  apply stored_grid;intro i hi j hj;let e:=inside v i j
  apply binary_results
  · exact at_cell C.up.up R.up.up (line k) (col k) e m (H.eval v) _ _ _ _ _ f
      (twice ..) (twice ..) (li ..) (co ..) hi (hj.trans_le size) roomC known
  · have zz:=line_at X.up.up (col k) e m (R.eval v) (H.eval v) cut (by rwa [twice]) (by rw [co];exact hj.trans_le size) (by rwa [twice])
    simpa only [e,co] using zz

def banks (U W S H:Term k):Family k:=
  let i:=last k
  .each U (rankBook (labelBase S.up W.up i) (labelBase H.up (span W.up) i) W.up)

def flatRank (w:ℕ) (f:ℕ→Bool):ℕ→Bool:=Ordinal.flat (w+1) (fun t j=>decide (CompactRank.count f t=j))
theorem span_value (W:Term k) (v:Fin k→ℕ):(span W).eval v=(W.eval v+1)*(W.eval v+1):=by rw [span,Term.times_value];rfl

theorem banked (U W S H:Term k) (v:Fin k→ℕ) (m:ℤ→Bool) (f:ℕ→ℕ→Bool)
    (fit:S.eval v+U.eval v*W.eval v≤H.eval v) (bits:Board m (S.eval v) (U.eval v) (W.eval v) f):
    Frames m (H.eval v) ((W.eval v+1)*(W.eval v+1)) (U.eval v) (fun i=>flatRank (W.eval v) (f i)) (rows 0 m ((banks U W S H).rows v)):=by
  apply batch;intro i hi old same
  let e:=CounterCode.Stmt.Emitter.extend v i;let I:=last k;let A:=labelBase S.up W.up I;let B:=labelBase H.up (span W.up) I;let w:=W.eval v;let z:=(w+1)*(w+1)
  have ax:A.eval e=S.eval v+i*w:=by simp only [A,I,labelBase_value,e,last_value,Term.lifted];rfl
  have bx:B.eval e=H.eval v+i*z:=by simp only [B,I,labelBase_value,span_value,e,last_value,Term.lifted];rfl
  have earlier:S.eval v+i*w+w≤H.eval v:=by
    have le:=Nat.mul_le_mul_right w (Nat.succ_le_of_lt hi);rw [Nat.succ_mul] at le;change S.eval v+U.eval v*w≤H.eval v at fit;omega
  have fields:∀j<w,old (A.eval e+j:ℕ)=f i j:=by
    intro j hj;rw [ax];exact (same _ (by omega)).trans (bits i hi j hj)
  obtain ⟨rk,keep⟩:=rank_written A B W.up e old (f i) (by simpa only [e,Term.lifted] using fields)
    (by rw [ax,bx,Term.lifted];change S.eval v+i*w+w≤H.eval v+i*z;omega)
  have flat_:=rk.flat_read
  simp only [e,Term.lifted,bx] at flat_ keep
  exact ⟨flat_,keep⟩

theorem rank_cell (m:ℤ→Bool) (H n w:ℕ) (f:ℕ→ℕ→Bool)
    (data_:Board m H n ((w+1)*(w+1)) (fun i=>flatRank w (f i))) (i:ℕ) (hi:i<n) (a b:Fin (w+1)):
    m (H+i*((w+1)*(w+1))+a.val*(w+1)+b.val:ℕ)=decide (CompactRank.count (f i) a.val=b.val):=by
  have range_:=within 0 (w+1) (w+1) a.val b.val a.isLt b.isLt
  simp only [Nat.zero_add] at range_
  have eq:=data_ i hi (a.val*(w+1)+b.val) range_
  simpa only [Nat.add_assoc,flatRank,Ordinal.flat_cell] using eq

end Paper7.CircuitBlocks.Feedback.Matrix
#print axioms Paper7.CircuitBlocks.Feedback.Matrix.banked
#print axioms Paper7.CircuitBlocks.Feedback.Matrix.rank_cell

