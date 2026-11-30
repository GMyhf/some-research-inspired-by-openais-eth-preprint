import Paper7.CircuitFeedbackEvaluationProducts

namespace Paper7.CircuitBlocks.Feedback.Evaluation.Arithmetic
open FinitePrecision Boundary Boundary.Source Boundary.BlockEntry NativeBinary CircuitLanguages.Preparation Matrix
open QuadraticVerifier.RankReduction.Physical.GateQueries QuadraticVerifier.RankReduction.Physical.GateQueries.BarePolicy
open WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree Formula Interpreter Flat
open DNNF.OrdinaryTree.SparseOrder.PublicTree.Origins.Operand
open DNNF.OrdinaryTree.SparseOrder.PublicTree.RawTableau.GateSource

def maskWord (L last_ allowed prod D:Term k):Family k:=lineWrite L D
  (binary (· && ·) (binary (· && ·) (.bit last_.up) (.bit allowed.up)) (lineBit prod.up (last k)))
theorem masked (L last_ allowed prod D:Term k) (v:Fin k→ℕ) (m:ℤ→Bool) (p:ℕ) (end_ good:Bool)
    (ef:last_.eval v<D.eval v) (gf:allowed.eval v<D.eval v) (pf:prod.eval v+L.eval v≤D.eval v)
    (endBit:m (last_.eval v)=end_) (goodBit:m (allowed.eval v)=good) (num:Number m (prod.eval v) (L.eval v) p):
    let out:=rows 0 m ((maskWord L last_ allowed prod D).rows v)
    Number out (D.eval v) (L.eval v) (if end_ && good then p else 0) ∧ agree (D.eval v) out m:=by
  let z:=if end_ && good then p else 0
  let f:=binary (· && ·) (binary (· && ·) (.bit last_.up) (.bit allowed.up)) (lineBit prod.up (last k))
  have code:=line_result L D f v m (fun j=>z.testBit j) (by
    intro j hj;let e:=CounterCode.Stmt.Emitter.extend v j
    have bit (Z:Term k) (x:Bool) (safe:Z.eval v<D.eval v) (known:m (Z.eval v)=x):(.bit Z.up:Formula (k+1)).Yields e m (D.eval v) x:=bit_yields _ _ _ (by rwa [Term.lifted]) (by rwa [Term.lifted])
    have value:=seen_bit prod.up (last k) e m (D.eval v) (L.eval v) ⟨j,hj⟩ (fun i=>p.testBit i.val) (last_value ..) (by rwa [Term.lifted])
      (by simpa only [e,Term.lifted] using num)
    have now:=binary_results (· && ·) _ _ (binary_results (· && ·) _ _ (bit last_ end_ ef endBit) (bit allowed good gf goodBit)) value
    have same:((end_ && good) && p.testBit j)=z.testBit j:=by cases h:(end_ && good) <;>simp [z,h]
    change f.Yields e m (D.eval v) (z.testBit j);rw [←same];exact now)
  exact ⟨fun i=>code.1 i.val i.isLt,code.2⟩

def resetRows (R L flag src dst:Term k):Family k:=storeGrid R L dst
  (binary (fun a b=>!a && b) (.bit flag.up.up) (cell src.up.up L.up.up (line k) (col k)))
theorem reset (R L flag src dst:Term k) (v:Fin k→ℕ) (m:ℤ→Bool) (f:ℕ→ℕ) (done_:Bool)
    (fs:flag.eval v<dst.eval v) (ss:src.eval v+R.eval v*L.eval v≤dst.eval v) (bit:m (flag.eval v)=done_)
    (fields:Board m (src.eval v) (R.eval v) (L.eval v) (fun i j=>(f i).testBit j)):
    Frames m (dst.eval v) (L.eval v) (R.eval v) (fun i j=>(if done_ then 0 else f i).testBit j) (rows 0 m ((resetRows R L flag src dst).rows v)):=by
  apply stored_grid;intro i hi j hj;let e:=inside v i j
  have seen:(Formula.bit flag.up.up).Yields e m (dst.eval v) done_:=bit_yields flag.up.up e m (dst:=dst.eval v) (by rwa [twice]) (by rw [twice];exact bit)
  have val_:=at_cell src.up.up L.up.up (line k) (col k) e m (dst.eval v) _ _ _ _ _ (fun t b=>(f t).testBit b)
    (twice ..) (twice ..) (li ..) (co ..) hi hj ss fields
  have result:=binary_results (fun x y=>!x && y) _ _ seen val_
  cases done_ <;>simpa only [Bool.not_true,Bool.not_false,Bool.false_and,Bool.true_and,if_true,Bool.false_eq_true,if_false,Nat.zero_testBit] using result

def addWord (L A B D:Term k):Family k:=addTemplate L A B D (D.plus L) false
theorem sum_word (L A B D:Term k) (v:Fin k→ℕ) (m:ℤ→Bool) (x y:ℕ)
    (ax:A.eval v+L.eval v≤D.eval v) (bx:B.eval v+L.eval v≤D.eval v) (a:Number m (A.eval v) (L.eval v) x) (b:Number m (B.eval v) (L.eval v) y):
    let out:=rows 0 m ((addWord L A B D).rows v);Number out (D.eval v) (L.eval v) (x+y) ∧ agree (D.eval v) out m:=by
  let w:=L.eval v;let d:=D.eval v
  have hit:=word_add w (A.eval v) (B.eval v) d (d+w) m (x:Word w) (y:Word w) ax bx le_rfl ((bits ..).mp a) ((bits ..).mp b)
  rw [←Nat.cast_add] at hit;simp only [addWord,add_template,Term.plus,Term.eval,Bin.eval]
  exact ⟨(bits ..).mpr hit,add_old _ _ _ _ _ m false ax bx le_rfl⟩

end Paper7.CircuitBlocks.Feedback.Evaluation.Arithmetic
#print axioms Paper7.CircuitBlocks.Feedback.Evaluation.Arithmetic.masked
#print axioms Paper7.CircuitBlocks.Feedback.Evaluation.Arithmetic.reset
#print axioms Paper7.CircuitBlocks.Feedback.Evaluation.Arithmetic.sum_word

