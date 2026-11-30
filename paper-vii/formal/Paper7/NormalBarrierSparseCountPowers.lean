import Paper7.NormalBarrierSparseCountRows
import Paper7.NativeRadixEvaluate

noncomputable section
namespace Paper7.NormalBarrier.SparseCount
open NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter Public BooleanTree Interpreter Flat
open PermissionBareRecordRelation
attribute [local instance] Classical.propDecidable
def exponent (w r h:ℕ):=r-1+(w-h)
def magnitude (w r h:ℕ):ℕ:=if r=0 then 0 else 2^exponent w r h
def minusSign (r:ℕ):Bool:=decide (r%2=0)
theorem signed_weight (w r h:ℕ):weight w r h=(if minusSign r then -(magnitude w r h:ℕ) else (magnitude w r h:ℕ):ℤ):=by
  by_cases z:r=0
  · subst r;simp [weight,magnitude]
  · by_cases b:r%2=0
    · have par:Odd (r-1):=by rw [Nat.odd_iff];omega
      rw [weight,if_neg z,par.neg_pow];simp [magnitude,z,minusSign,b,exponent,pow_add]
    · have par:Even (r-1):=by rw [Nat.even_iff];omega
      rw [weight,if_neg z,par.neg_pow];simp [magnitude,z,minusSign,b,exponent,pow_add]
def entry (b n j:Term k):Rel k:=.read (NativeGraphCounter.lookup b n j)
def Table (m:ℤ→Bool) (b n c H:ℕ):Prop:=
  c≤n ∧ ∀j≤n,NativeGraphCounter.address b n j<H ∧ m (NativeGraphCounter.address b n j)=decide (j=c)
theorem entry_iff (b n j:Term k) (v:Fin k→ℕ) (m:ℤ→Bool) (c H:ℕ)
    (tb:Table m (b.eval v) (n.eval v) c H) (le:j.eval v≤n.eval v):
    (entry b n j).holds v m H ↔ j.eval v=c:=by
  obtain ⟨small,hit⟩:=tb.2 _ le
  simp only [entry,Rel.holds,NativeGraphCounter.location,small,true_and,hit,decide_eq_true_eq]
def expT (w r h:Term k):=(r.minus (.constant 1)).plus (w.minus h)
def nonzero (r:Term k):Rel k:=.not (.pure_ (.eq r (.constant 0)))
def valueRel (W S b c idx:Term k):Rel k:=
  .ex (S.plus (.constant 1)) (.ex (W.up.plus (.constant 1))
    (.and (entry b.up.up S.up.up index.up) (.and (entry c.up.up W.up.up index)
      (.and (nonzero index.up) (.pure_ (.eq idx.up.up (expT W.up.up index.up index)))))))
def negativeRel (S b:Term k):Rel k:=
  .ex (S.plus (.constant 1)) (.ex (S.up.plus (.constant 1))
    (.and (entry b.up.up S.up.up index.up) (.pure_ (.eq index.up (index.plus index)))))
theorem magnitude_at (W S b c idx:Term k) (v:Fin k→ℕ) (m:ℤ→Bool) (r h H:ℕ)
    (bt:Table m (b.eval v) (S.eval v) r H) (ct:Table m (c.eval v) (W.eval v) h H):
    (valueRel W S b c idx).holds v m H ↔ (magnitude (W.eval v) r h).testBit (idx.eval v)=true:=by
  let go:=fun i j=>extend (extend v i) j
  have one (i j:ℕ) (small:i≤S.eval v):(entry b.up.up S.up.up index.up).holds (go i j) m H ↔ i=r:=by
    simpa only [go,Term.lifted,index_value] using entry_iff b.up.up S.up.up index.up (go i j) m r H
      (by simpa only [go,Term.lifted] using bt) (by simpa only [go,Term.lifted,index_value] using small)
  have two (i j:ℕ) (small:j≤W.eval v):(entry c.up.up W.up.up index).holds (go i j) m H ↔ j=h:=by
    simpa only [go,Term.lifted,index_value] using entry_iff c.up.up W.up.up index (go i j) m h H
      (by simpa only [go,Term.lifted] using ct) (by simpa only [go,Term.lifted,index_value] using small)
  change (∃i<S.eval v+1,∃j<(W.up.plus (.constant 1)).eval (extend v i),
    (entry b.up.up S.up.up index.up).holds (go i j) m H ∧ (entry c.up.up W.up.up index).holds (go i j) m H ∧
      (nonzero index.up).holds (go i j) m H ∧ idx.up.up.eval (go i j)=(expT W.up.up index.up index).eval (go i j)) ↔ _
  have form (i j:ℕ):(nonzero (index.up:Term (k+2))).holds (go i j) m H ↔ i≠0:=by
    simp only [nonzero,Rel.holds,Test.holds,go,Term.lifted,index_value,Term.eval]
  have ex (i j:ℕ):(expT W.up.up index.up index).eval (go i j)=exponent (W.eval v) i j:=by
    simp only [expT,exponent,go,plusValue,minusValue,Term.lifted,index_value,Term.eval]
  simp only [plusValue,Term.lifted,Term.eval]
  by_cases z:r=0
  · rw [magnitude,if_pos z];simp only [Nat.zero_testBit,Bool.false_eq_true,iff_false]
    rintro ⟨i,hi,j,_,hv,_,hz,_⟩;exact (form i j).mp hz (((one i j (by omega)).mp hv).trans z)
  · rw [magnitude,if_neg z,Nat.testBit_two_pow,decide_eq_true_eq]
    constructor
    · rintro ⟨i,hi,j,hj,have1,have2,_,eq⟩
      obtain rfl: i=r:=(one i j (by omega)).mp have1
      obtain rfl: j=h:=(two i j (by omega)).mp have2
      simpa only [go,Term.lifted,ex] using eq.symm
    · intro bit_;refine ⟨r,Nat.lt_succ_of_le bt.1,h,Nat.lt_succ_of_le ct.1,(one _ _ bt.1).mpr rfl,
        (two _ _ ct.1).mpr rfl,(form _ _).mpr z,?_⟩
      rw [ex];simpa only [go,Term.lifted] using bit_.symm

theorem sign_at (S b:Term k) (v:Fin k→ℕ) (m:ℤ→Bool) (r H:ℕ) (tb:Table m (b.eval v) (S.eval v) r H):
    (negativeRel S b).holds v m H ↔ minusSign r=true:=by
  let go:=fun i j=>extend (extend v i) j
  have one (i j:ℕ) (small:i≤S.eval v):(entry b.up.up S.up.up index.up).holds (go i j) m H ↔ i=r:=by
    simpa only [go,Term.lifted,index_value] using entry_iff b.up.up S.up.up index.up (go i j) m r H
      (by simpa only [go,Term.lifted] using tb) (by simpa only [go,Term.lifted,index_value] using small)
  change (∃i<S.eval v+1,∃j<(S.up.plus (.constant 1)).eval (extend v i),
    (entry b.up.up S.up.up index.up).holds (go i j) m H ∧ index.up.eval (go i j)=(index.plus index).eval (go i j)) ↔ _
  simp only [plusValue,Term.lifted,Term.eval,minusSign,decide_eq_true_eq]
  constructor
  · rintro ⟨i,hi,j,_,hit,half⟩;have eq: i=r:=(one i j (by omega)).mp hit
    simp only [go,Term.lifted,index_value] at half;omega
  · intro even_;refine ⟨r,Nat.lt_succ_of_le tb.1,r/2,?_,(one _ _ tb.1).mpr rfl,?_⟩
    · have:=tb.1;omega
    · simp only [go,Term.lifted,index_value];omega

end Paper7.NormalBarrier.SparseCount
#print axioms Paper7.NormalBarrier.SparseCount.magnitude_at
#print axioms Paper7.NormalBarrier.SparseCount.sign_at
