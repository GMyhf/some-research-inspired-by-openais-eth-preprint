import Paper7.QuantumMeasuredBare

/-! The final ordinary serializer recovers all its dimensions from
the actual memory: the raw delimiter gives n, the two-gate rank gives G,
and the free-wire prefix table gives the exact open-terminal count. -/
namespace Paper7.QuantumMeasuredSelections
open QuantumGates QuantumFrontier QuantumCircuit QuantumCircuitFile QuantumNetwork QuantumEndpointScan QuantumDoubledNames QuantumMeasuredSource QuantumMeasuredFlags
open NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter Public PermissionBareRecordRelation PermissionBarePhysicalField
def selectRank (b n i j:Term k):Rel k:=.and (lt_ j (inc n)) (.read (atR b n i j))
theorem rank_ {gs:List (Gate n)} {J:Finset (Fin n)} {t l:ℕ} (b N i j:Term k) (v:Fin k→ℕ) (m:ℤ→Bool) (C:ℕ)
    (data_:Checked gs J l t (b.eval v) C m) (n_:N.eval v=n) (at_:i.eval v≤n):
    (selectRank b N i j).holds v m C↔j.eval v=PermissionExposedCompactRank.rank (flag gs J) (i.eval v):=by
  have maxr:PermissionExposedCompactRank.rank (flag gs J) (i.eval v)≤n:=by
    have small:=PermissionExposedCompactRank.mono (flag gs J) at_
    have cap:opens gs J≤n:=by rw [size_,Fintype.card_coe];exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin _)
    exact small.trans cap
  change (_∧(_<C∧m _=true))↔_
  rw [show (lt_ j (inc N)).holds v m C↔j.eval v<N.eval v+1 from less_ ..,n_,location,n_]
  by_cases ok:j.eval v≤n
  · have h :=data_.ranks _ at_ _ ok
    have fits:cell (b.eval v) n (i.eval v) (j.eval v)<C:=(covered _ _ _ _ at_ ok).trans_le data_.budget
    rw [and_iff_right (Nat.lt_succ_of_le ok),and_iff_right fits,h,decide_eq_true_eq]
  · simp only [Nat.lt_succ_iff,ok,false_and];exact (iff_false_intro (by omega)).symm
theorem flag_ {gs:List (Gate n)} {J:Finset (Fin n)} {t l:ℕ} (b a:Term k) (v:Fin k→ℕ) (m:ℤ→Bool) (C:ℕ)
    (data_:Checked gs J l t (b.eval v) C m) (i:Fin n) (idx:a.eval v=i.val):
    (Rel.read (b.plus a)).holds v m C↔flag gs J i.val=true:=by
  have keep:=data_.budget;unfold NativeGraphCounter.width at keep;have is:=i.isLt
  change ((_+a.eval v)<C∧m (b.eval v+a.eval v:ℕ)=true)↔_
  rw [idx,data_.flags i,and_iff_right (by omega)]
theorem unique_head {m:ℤ→Bool} (h:NativeUnaryHeader.headed m n) (j:ℕ):NativeUnaryHeader.headed m j↔j=n:=by
  constructor
  · intro q;rcases lt_trichotomy j n with lt|eq|gt
    · have z: true=false:=(h.1 _ lt).symm.trans q.2;contradiction
    · exact eq
    · have z:true=false:=(q.1 _ gt).symm.trans h.2;contradiction
  · rintro rfl;exact h
theorem header {gs:List (Gate n)} {J:Finset (Fin n)} {l b:ℕ} (T a:Term k) (v:Fin k→ℕ) (m:ℤ→Bool) (C:ℕ)
    (data_:Checked gs J l (T.eval v) b C m):
    (QuantumGraphCounters.head_ T a).holds v m C↔a.eval v=n:=by
  change (_∧_)↔_
  rw [show (lt_ a T).holds v m C↔a.eval v<T.eval v from less_ ..]
  have before:T.eval v≤C:=data_.before.trans ((Nat.le_add_right ..).trans data_.budget)
  by_cases h:a.eval v<T.eval v
  · rw [and_iff_right h,embedded _ _ _ _ (NativeUnaryHeader.safe _ _ _ (h.trans_le before)),NativeUnaryHeader.tested,unique_head data_.delimiter]
  · simp only [h,false_and];exact (iff_false_intro (by have s:=data_.wires;omega)).symm
#print axioms rank_
end Paper7.QuantumMeasuredSelections
