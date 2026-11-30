import Paper7.CircuitFeedbackEvaluationAccumulate

namespace Paper7.CircuitBlocks.Feedback.Evaluation.Arithmetic
open FinitePrecision Boundary Boundary.Source Boundary.BlockEntry NativeBinary CircuitLanguages.Preparation Matrix
open QuadraticVerifier.RankReduction.Physical.GateQueries QuadraticVerifier.RankReduction.Physical.GateQueries.BarePolicy
open WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree Formula Interpreter Flat

theorem num_keep {m m':ℤ→Bool} {a w x d:ℕ} (h:Number m a w x) (fit:a+w≤d) (keep:agree d m' m):Number m' a w x:=
  fun j=>(keep _ (by have:=j.isLt;omega)).trans (h j)

def commitWords (R L total oldRows next prod last_ valid D:Term k):Family k:=
  let sum_:=D.plus L;let entries:=sum_.plus L
  .seq (maskWord L last_ valid prod D) (.seq (addWord L total D sum_) (.seq (resetRows R L last_ next entries)
    (.seq (Search.copy (R.times L) entries oldRows) (Search.copy L sum_ total))))

theorem sealed (R L total oldRows next prod last_ valid D:Term k) (v:Fin k→ℕ) (m:ℤ→Bool)
    (f:ℕ→ℕ) (x p:ℕ) (done_ good:Bool)
    (arr:total.eval v+L.eval v≤oldRows.eval v) (bounds:oldRows.eval v+R.eval v*L.eval v≤D.eval v)
    (ns:next.eval v+R.eval v*L.eval v≤D.eval v) (ps:prod.eval v+L.eval v≤D.eval v)
    (z:last_.eval v<D.eval v) (q:valid.eval v<D.eval v)
    (vals:Board m (next.eval v) (R.eval v) (L.eval v) (fun i j=>(f i).testBit j))
    (result:Number m (total.eval v) (L.eval v) x) (value:Number m (prod.eval v) (L.eval v) p)
    (endBit:m (last_.eval v)=done_) (goodBit:m (valid.eval v)=good):
    let out:=rows 0 m ((commitWords R L total oldRows next prod last_ valid D).rows v)
    Number out (total.eval v) (L.eval v) (x+if done_ && good then p else 0) ∧
    Board out (oldRows.eval v) (R.eval v) (L.eval v) (fun i j=>(if done_ then 0 else f i).testBit j) ∧
    ∀j<D.eval v,(j<total.eval v ∨ total.eval v+L.eval v≤j)→(j<oldRows.eval v ∨ oldRows.eval v+R.eval v*L.eval v≤j)→ out j=m j:=by
  let w:=L.eval v;let n:=R.eval v;let s:=D.plus L;let b:=s.plus L;let C:=R.times L
  have ss:s.eval v=D.eval v+w:=rfl;have bs:b.eval v=s.eval v+w:=rfl;have cs:C.eval v=n*w:=Term.times_value ..
  let d:=if done_ && good then p else 0
  let m1:=rows 0 m ((maskWord L last_ valid prod D).rows v);let m2:=rows 0 m1 ((addWord L total D s).rows v)
  let m3:=rows 0 m2 ((resetRows R L last_ next b).rows v);let m4:=rows 0 m3 ((Search.copy C b oldRows).rows v)
  obtain ⟨word,keep1⟩:=masked L last_ valid prod D v m p done_ good z q ps endBit goodBit value
  have totalFit:total.eval v+w≤D.eval v:=arr.trans ((Nat.le_add_right ..).trans bounds)
  obtain ⟨sum_,keep2⟩:=sum_word L total D s v m1 x d (totalFit.trans (by omega)) ss.ge (num_keep result totalFit keep1) word
  have old2:agree (D.eval v) m2 m:=fun i hi=>(keep2 i (by omega)).trans (keep1 i hi)
  obtain ⟨tab,keep3⟩:=reset R L last_ next b v m2 f done_ (by omega) (by omega) ((old2 _ z).trans endBit) (vals.retain ns old2)
  obtain ⟨pages,keep4⟩:=Search.copied C b oldRows v m3 (by rw [cs];change oldRows.eval v+n*w≤D.eval v at bounds;omega)
  obtain ⟨answer,keep5⟩:=Search.copied L s total v m4 (totalFit.trans (by omega))
  simp only [commitWords,Family.rows,rows_append]
  refine ⟨?_,?_,?_⟩
  · intro j;have hj:=j.isLt
    have right_:oldRows.eval v+C.eval v≤s.eval v+j.val:=by rw [cs];change oldRows.eval v+n*w≤D.eval v at bounds;omega
    exact (answer j.val hj).trans ((keep4 _ (Or.inr right_)).trans ((keep3 _ (by omega)).trans (sum_ j)))
  · intro i hi j hj;have h:=within 0 n w i j hi hj;simp only [Nat.zero_add] at h
    have row:=pages (i*w+j) (by rw [cs];exact h)
    change (rows 0 m4 ((Search.copy L s total).rows v)) (oldRows.eval v+i*w+j:ℕ)=_
    rw [Nat.add_assoc];apply (keep5 _ (Or.inr (by omega))).trans;apply row.trans
    simpa only [Nat.add_assoc] using tab i hi j hj
  · intro j hj away free_;exact (keep5 j away).trans ((keep4 j (by simpa only [cs] using free_)).trans
      ((keep3 j (by omega)).trans (old2 j hj)))

end Paper7.CircuitBlocks.Feedback.Evaluation.Arithmetic
#print axioms Paper7.CircuitBlocks.Feedback.Evaluation.Arithmetic.sealed

