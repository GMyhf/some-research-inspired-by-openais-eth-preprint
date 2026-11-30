import Paper7.NormalBarrierSparseCountPowers

noncomputable section
namespace Paper7.NormalBarrier.SparseCount
open NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter Public BooleanTree Interpreter Flat FinitePrecision
attribute [local instance] Classical.propDecidable

theorem Table.keep {m z:ℤ→Bool} (t:Table m b n c H) (ag:agree H z m):Table z b n c H:=by
  refine ⟨t.1,?_⟩;intro i hi;obtain ⟨lo,eq⟩:=t.2 i hi
  exact ⟨lo,(ag _ lo).trans eq⟩
def positiveBits (W S b c L d:Term k):Family k:=
  NativeGraphCounter.fill L d d (valueRel W.up S.up b.up c.up index)
def flagBits (S b L d:Term k):Family k:=
  NativeGraphCounter.fill (.constant 1) (d.plus L) d (negativeRel S.up b.up)
def signedBase (L d:Term k):=(d.plus L).plus (.constant 1)
def operandAt (L d:Term k):=PermissionGaussianNegate.oT L (signedBase L d)
def operand (W S b c L d:Term k):Family k:=
  .seq (positiveBits W S b c L d) (.seq (flagBits S b L d)
    (PermissionGaussianNegate.emit L d (d.plus L) (signedBase L d)))

theorem positiveWritten (W S b c L d:Term k) (v:Fin k→ℕ) (m:ℤ→Bool) (r h:ℕ)
    (bt:Table m (b.eval v) (S.eval v) r (d.eval v)) (ct:Table m (c.eval v) (W.eval v) h (d.eval v)):
    let z:=rows 0 m ((positiveBits W S b c L d).rows v)
    agree (d.eval v) z m ∧ view z (d.eval v) (L.eval v)=BitStream.low (L.eval v) (magnitude (W.eval v) r h) []:=by
  have fill:=NativeGraphCounter.filled L d d (valueRel W.up S.up b.up c.up index) v m le_rfl
  refine ⟨fill.1,(low_at ..).mpr ?_⟩;intro i
  apply (fill.2 i.val i.isLt).trans;apply Bool.eq_iff_iff.mpr;rw [decide_eq_true_eq]
  simpa only [Term.lifted,index_value] using magnitude_at W.up S.up b.up c.up index (extend v i.val) m r h (d.eval v)
    (by simpa only [Term.lifted] using bt) (by simpa only [Term.lifted] using ct)

theorem signWritten (S b L d:Term k) (v:Fin k→ℕ) (m:ℤ→Bool) (r:ℕ)
    (bt:Table m (b.eval v) (S.eval v) r (d.eval v)):
    let z:=rows 0 m ((flagBits S b L d).rows v)
    agree (d.eval v+L.eval v) z m ∧ z (d.eval v+L.eval v:ℕ)=minusSign r:=by
  have fill:=NativeGraphCounter.filled (.constant 1) (d.plus L) d (negativeRel S.up b.up) v m (Nat.le_add_right ..)
  refine ⟨fill.1,?_⟩
  have bit:=fill.2 0 (by exact Nat.zero_lt_one)
  change rows 0 m ((flagBits S b L d).rows v) (d.eval v+L.eval v:ℕ)=_ at bit;apply bit.trans;apply Bool.eq_iff_iff.mpr;rw [decide_eq_true_eq]
  exact sign_at S.up b.up (extend v 0) m r (d.eval v) (by simpa only [Term.lifted] using bt)

theorem written (W S b c L d:Term k) (v:Fin k→ℕ) (m:ℤ→Bool) (r h:ℕ)
    (bt:Table m (b.eval v) (S.eval v) r (d.eval v)) (ct:Table m (c.eval v) (W.eval v) h (d.eval v)):
    let z:=rows 0 m ((operand W S b c L d).rows v)
    agree (d.eval v) z m ∧ view z ((operandAt L d).eval v) (L.eval v)=encode (L.eval v) ((weight (W.eval v) r h:ℤ):Word (L.eval v)):=by
  let D:=d.eval v;let n:=L.eval v;let mag:=magnitude (W.eval v) r h
  let z:=rows 0 m ((positiveBits W S b c L d).rows v)
  let y:=rows 0 z ((flagBits S b L d).rows v)
  have pos:=positiveWritten W S b c L d v m r h bt ct
  have sg:=signWritten S b L d v z r (bt.keep pos.1)
  have vals:view y D n=encode n (mag:Word n):=((below_view z y (D+n) D n sg.1 le_rfl).trans pos.2).trans (encode_cast n mag).symm
  have bd:(signedBase L d).eval v=D+n+1:=rfl
  have dest:(operandAt L d).eval v=PermissionGaussianNegate.out n (D+n+1):=by
    simp only [operandAt,PermissionGaussianNegate.oT,PermissionGaussianNegate.mT,plusValue,Term.times_value,Term.eval,bd,
      PermissionGaussianNegate.out,PermissionGaussianNegate.mux,PermissionGaussianNegate.scratch,D,n]
  have neg:=PermissionGaussianNegate.word n D (D+n) (D+n+1) y (mag:Word n) (by omega) (by omega) vals
  have sign_:y (D+n:ℕ)=minusSign r:=sg.2
  rw [sign_] at neg
  simp only [operand,Family.rows,rows_append,PermissionGaussianNegate.printed,plusValue,bd,dest]
  refine ⟨?_,?_⟩
  · intro i hi;exact (PermissionGaussianNegate.before n D (D+n) (D+n+1) y i (by change i<D at hi;omega)).trans
      ((sg.1 _ (hi.trans_le (Nat.le_add_right ..))).trans (pos.1 _ hi))
  · apply neg.trans;apply congrArg (encode n);rw [signed_weight]
    cases minusSign r <;>simp [mag,n]

end Paper7.NormalBarrier.SparseCount
#print axioms Paper7.NormalBarrier.SparseCount.written
