import Paper7.CircuitFeedbackEvaluationPadding
import Paper7.NativeWordProduct

namespace Paper7.CircuitBlocks.Feedback.Evaluation.Arithmetic
open FinitePrecision Boundary Boundary.Source Boundary.BlockEntry NativeBinary CircuitLanguages.Preparation Matrix
open QuadraticVerifier.RankReduction.Physical.GateQueries QuadraticVerifier.RankReduction.Physical.GateQueries.BarePolicy
open WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree Formula Interpreter Flat
open DNNF.OrdinaryTree.SparseOrder.PublicTree.Origins.Operand
open DNNF.OrdinaryTree.SparseOrder.PublicTree.RawTableau.GateSource
open scoped BigOperators

theorem bits (m:ℤ→Bool) (a w n:ℕ):Number m a w n ↔ view m a w=encode w (n:Word w):=by
  rw [encode_cast];exact (QuadraticVerifier.RankReduction.Physical.Walsh.bit_view ..).symm

def bitRows (R L src dst:Term k):Family k:=storeGrid R L dst
  (whenEq (col k) (.constant 0) (lineBit src.up.up (line k)) (.fixed false))
theorem expanded (R L src dst:Term k) (v:Fin k→ℕ) (m:ℤ→Bool) (f:ℕ→Bool) (space:src.eval v+R.eval v≤dst.eval v) (data_:Line m (src.eval v) (R.eval v) f):
    Frames m (dst.eval v) (L.eval v) (R.eval v) (fun i j=>(f i).toNat.testBit j) (rows 0 m ((bitRows R L src dst).rows v)):=by
  apply stored_grid;intro i hi j _;let e:=inside v i j
  have val_:=line_at src.up.up (line k) e m (R.eval v) (dst.eval v) f (by rwa [twice]) (by rwa [li]) (by rwa [twice])
  have eq:((if j=0 then f i else false))=(f i).toNat.testBit j:=by
    rw [Nat.testBit_bool_toNat];split <;>simp_all
  have done_:=lift_eq (col k) (.constant 0) (lineBit src.up.up (line k)) (.fixed false) val_ (fixed_yields false e m (dst.eval v))
  simpa only [e,co,li,Term.eval,eq] using done_

def sums (R L A B D:Term k):Family k:=
  let i:=last k;let stop:=after D R L
  .each R (addTemplate L.up (labelBase A.up L.up i) (labelBase B.up L.up i) (labelBase D.up L.up i) stop.up false)
theorem added (R L A B D:Term k) (v:Fin k→ℕ) (m:ℤ→Bool) (x y:ℕ→ℕ)
    (as:A.eval v+R.eval v*L.eval v≤D.eval v) (bs:B.eval v+R.eval v*L.eval v≤D.eval v)
    (left_:Board m (A.eval v) (R.eval v) (L.eval v) (fun i j=>(x i).testBit j)) (right_:Board m (B.eval v) (R.eval v) (L.eval v) (fun i j=>(y i).testBit j)):
    Frames m (D.eval v) (L.eval v) (R.eval v) (fun i j=>(x i+y i).testBit j) (rows 0 m ((sums R L A B D).rows v)):=by
  apply batch;intro i hi old kept;let e:=CounterCode.Stmt.Emitter.extend v i;let I:=last k
  let w:=L.eval v;let n:=R.eval v;let d:=D.eval v+i*w;let s:=D.eval v+n*w
  let a:=A.eval v+i*w;let b:=B.eval v+i*w
  have inc:(i+1)*w≤n*w:=Nat.mul_le_mul_right _ hi
  have low:i*w+w≤n*w:=by rwa [Nat.succ_mul] at inc
  change A.eval v+n*w≤D.eval v at as;change B.eval v+n*w≤D.eval v at bs
  have fitA:a+w≤D.eval v:=by dsimp only [a];omega
  have fitB:b+w≤D.eval v:=by dsimp only [b];omega
  have leD:D.eval v≤d:=Nat.le_add_right ..;have ds:d+w≤s:=by dsimp only [d,s];omega
  have nx:Number old a w (x i):=fun j=>(kept _ (by have:=j.isLt;omega)).trans (left_ i hi j.val j.isLt)
  have ny:Number old b w (y i):=fun j=>(kept _ (by have:=j.isLt;omega)).trans (right_ i hi j.val j.isLt)
  let mid:=rows 0 old (addRows w a b d s false)
  have result:=word_add w a b d s old (x i:Word w) (y i:Word w) (fitA.trans leD) (fitB.trans leD) ds ((bits ..).mp nx) ((bits ..).mp ny)
  rw [←Nat.cast_add] at result
  have value: Number mid d w (x i+y i):=(bits ..).mpr result
  have prev:agree d mid old:=add_old _ _ _ _ _ old false (fitA.trans leD) (fitB.trans leD) ds
  simp only [add_template,labelBase_value,Term.lifted,last_value,after_eval]
  exact ⟨fun j hj=>value ⟨j,hj⟩,prev⟩

end Paper7.CircuitBlocks.Feedback.Evaluation.Arithmetic
#print axioms Paper7.CircuitBlocks.Feedback.Evaluation.Arithmetic.expanded
#print axioms Paper7.CircuitBlocks.Feedback.Evaluation.Arithmetic.added

