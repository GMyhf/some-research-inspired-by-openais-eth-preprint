import Paper7.PermissionBareSegmentBits

/-! A chronological occurrence is decoded at its own physical time in
the final layout bank. Reads of an earlier height retain the original
total-occurrence offset of the bank. -/
namespace Paper7.PermissionBareWireReads
open WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree
open PermissionExposedFirstFit PermissionExposedPackingBits PermissionExposedGrid4 PermissionExposedPackingFormula
open DNNF.Explicit.NativeLayout (returned)

def site (A K Q R i h c t:Term d):Term d:=A.plus (addr (((Term.constant 2).times K).times Q) (Q.plus (.constant 2)) Q R i h c t)
theorem located (A K Q R i h c t:Term d) (v:Fin d→ℕ):
    (site A K Q R i h c t).eval v=
      A.eval v+place (2*K.eval v*Q.eval v) (Q.eval v) (R.eval v) (i.eval v) (h.eval v) (c.eval v) (t.eval v):=by
  simp only [site,evaluate,place,Term.plus,Term.times_value,Term.eval,Bin.eval]

def side (A Q i r:Term d) (b:Bool):Formula d:=
  .bit (A.plus ((((Term.constant 2).times i).plus (.constant b.toNat)).times Q |>.plus r))
def chosen (A K Q R i c:Term d):Formula d:=.bit (site A K Q R i (.constant 1) c (.constant 0))
def load (A K Q R i r c t:Term d):Formula d:=
  .branch i (.constant 0) (.fixed false) (.bit (site A K Q R (i.minus (.constant 1)) (r.plus (.constant 2)) c t))

def cut (A K q R:ℕ):=A+PermissionExposedMeasuredLayout.cells K q R

theorem side_ok (A K Q R i row:Term d) (v:Fin d→ℕ) (m:ℤ→Bool) (q:ℕ) [NeZero q] (es:ℕ→Pair q)
    (r:Fin q) (b:Bool) (qq:Q.eval v=q) (rr:row.eval v=r.val) (hi:i.eval v<K.eval v) (bank:returned (R.eval v) (K.eval v) (A.eval v) es m):
    Means (side A Q i row b) v m (cut (A.eval v) (K.eval v) q (R.eval v)) (r=owner (es (i.eval v)) b):=by
  let d:=data 0 q (i.eval v) b.toNat r.val
  have a:(A.plus ((((Term.constant 2).times i).plus (.constant b.toNat)).times Q |>.plus row)).eval v=A.eval v+d:=by
    simp only [Term.plus,Term.eval,Bin.eval,Term.times_value,qq,rr,d,data,Nat.zero_add]
  apply read_
  · rw [a];apply Nat.add_lt_add_left
    exact PermissionExposedMeasuredLayout.port_inside _ _ _ _ r b hi
  · rw [a,bank.2 _ hi r b,decide_eq_true_eq]

theorem chosen_ok (A K Q R i col:Term d) (v:Fin d→ℕ) (m:ℤ→Bool) (q:ℕ) [NeZero q] (es:ℕ→Pair q)
    (c:Fin q) (qq:Q.eval v=q) (cc:col.eval v=c.val) (hi:i.eval v<K.eval v) (hp:0<R.eval v)
    (bank:returned (R.eval v) (K.eval v) (A.eval v) es m):
    Means (chosen A K Q R i col) v m (cut (A.eval v) (K.eval v) q (R.eval v)) (c=color (R.eval v) es (i.eval v)):=by
  apply read_
  · rw [located,qq,cc];apply Nat.add_lt_add_left
    exact PermissionExposedMeasuredLayout.slot_inside _ _ _ _ _ _ _ hi (by change 1<q+2;omega) c.isLt hp
  · rw [located,qq,cc];simp only [Term.eval];rw [bank.1 _ hi 1 (by omega) _ 0 hp]
    simp [values,c.isLt]

theorem load_ok (A K Q R i row col t:Term d) (v:Fin d→ℕ) (m:ℤ→Bool) (q:ℕ) [NeZero q] (es:ℕ→Pair q)
    (r c:Fin q) (qq:Q.eval v=q) (rr:row.eval v=r.val) (cc:col.eval v=c.val) (hi:i.eval v≤K.eval v) (ht:t.eval v<R.eval v)
    (bank:returned (R.eval v) (K.eval v) (A.eval v) es m):
    Means (load A K Q R i row col t) v m (cut (A.eval v) (K.eval v) q (R.eval v)) (t.eval v<state (R.eval v) es (i.eval v) r c):=by
  by_cases z:i.eval v=0
  · apply if_true _ _ _ _ z;apply equal (no ..);simp [z,state]
  · have pre:i.eval v-1<K.eval v:=by omega
    have suc:i.eval v-1+1=i.eval v:=by omega
    have pos:(i.minus (.constant 1)).eval v=i.eval v-1:=rfl
    have h:(row.plus (.constant 2)).eval v=r.val+2:=by change row.eval v+2=_;rw [rr]
    apply if_false _ _ _ _ z
    apply read_
    · rw [located,qq,cc,pos,h];apply Nat.add_lt_add_left
      exact PermissionExposedMeasuredLayout.slot_inside _ _ _ _ _ _ _ pre (Nat.add_lt_add_right r.isLt 2) c.isLt ht
    · rw [located,qq,cc,pos,h,bank.1 _ pre _ (Nat.add_lt_add_right r.isLt 2) c _ ht]
      simp [values,c.isLt,r.isLt,suc]

end Paper7.PermissionBareWireReads
#print axioms Paper7.PermissionBareWireReads.load_ok
