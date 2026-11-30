import Paper7.PermissionBareOldSeatRelation
import Paper7.PermissionBareVacancyLookup

/-! The complete unmarked half is indexed by real source component
and endpoint side: reserved positions come from chronological
first-fit, ordinary fillers from the actual ranked vacancy table. -/
namespace Paper7.PermissionBareHalfTable
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Public
open PermissionBareRecordRelation PermissionBareWireReads
open PermissionBareVacancyLookup PermissionExposedFirstFit PermissionBareWholeSlots
open DNNF.Explicit.NativeLayout (returned)

def twice (x:Term d) (b:Bool):Term d:=((Term.constant 2).times x).plus (.constant b.toNat)
theorem val_ (x:Term d) (b:Bool) (v:Fin d→ℕ):(twice x b).eval v=2*x.eval v+b.toNat:=by
  simp only [twice,Term.plus,Term.eval,Bin.eval,Term.times_value]

def old (A K Q R H row y:Term d) (b:Bool):Rel d:=.ex K
  (.and (.pure_ (.eq row.up (twice index b))) (PermissionBareOldSeatRelation.code A.up K.up Q.up R.up H.up index y.up b))
def fresh (K pads bnd n row y:Term d) (b:Bool):Rel d:=.ex pads
  (.and (.pure_ (.eq row.up (twice (K.up.plus index) b))) (flag bnd.up n.up y.up (twice index b)))

theorem old_iff (A K Q R H row y:Term d) (b:Bool) (v:Fin d→ℕ) (m:ℤ→Bool) (cap q:ℕ) [NeZero q] (es:ℕ→Pair q)
    (qq:Q.eval v=q) (limit:cut (A.eval v) (K.eval v) q (R.eval v)≤cap)
    (bank:returned (R.eval v) (K.eval v) (A.eval v) es m)
    (fit:∀i:Fin (K.eval v),ordinal (R.eval v) es i.val b<R.eval v):
    (old A K Q R H row y b).holds v m cap ↔ ∃i:Fin (K.eval v),row.eval v=2*i.val+b.toNat ∧
      y.eval v=wire (R.eval v) es (H.eval v) (i.val,b):=by
  have sem (i:Fin (K.eval v)):
      (PermissionBareOldSeatRelation.code A.up K.up Q.up R.up H.up index y.up b).holds (extend v i.val) m cap ↔
        y.eval v=wire (R.eval v) es (H.eval v) (i.val,b):=by
    simpa only [Term.lifted,index_value] using PermissionBareOldSeatRelation.checked_ A.up K.up Q.up R.up H.up index y.up b
      (extend v i.val) m cap q es ((Term.lifted ..).trans qq)
      (by rw [index_value,Term.lifted];exact i.isLt) (by simpa only [Term.lifted] using limit)
      (by simpa only [Term.lifted] using bank) (by simpa only [Term.lifted,index_value] using fit i)
  change (∃i<K.eval v,(_=(twice index b).eval (extend v i)) ∧ _)↔_
  simp only [Term.lifted,val_,index_value]
  exact ⟨fun ⟨i,hi,eq,h⟩=>⟨⟨i,hi⟩,eq,(sem ⟨i,hi⟩).mp h⟩,fun ⟨i,eq,h⟩=>⟨i.val,i.isLt,eq,(sem i).mpr h⟩⟩

theorem fresh_iff (K pads loc n row y:Term d) (b:Bool) (v:Fin d→ℕ) (m:ℤ→Bool) (cap:ℕ) (f:ℕ→Bool)
    (table:Table (loc.eval v) (n.eval v) m f) (size:finish (loc.eval v) (n.eval v)≤cap)
    (room:∀j<pads.eval v,2*j+b.toNat<PermissionExposedCompactRank.rank f (n.eval v)):
    (fresh K pads loc n row y b).holds v m cap ↔ ∃j:Fin (pads.eval v),row.eval v=2*(K.eval v+j.val)+b.toNat ∧
      y.eval v=PermissionBareVacancyRank.select_ f (n.eval v) (2*j.val+b.toNat):=by
  have sem (j:Fin (pads.eval v)):(flag loc.up n.up y.up (twice index b)).holds (extend v j.val) m cap ↔
      y.eval v=PermissionBareVacancyRank.select_ f (n.eval v) (2*j.val+b.toNat):=by
    have read_:=found loc.up n.up y.up (twice index b) (extend v j.val) m f cap (by simpa only [Term.lifted] using table)
      (by simpa only [Term.lifted] using size)
    rw [val_,index_value,Term.lifted,Term.lifted] at read_
    exact read_.trans (inverse f (n.eval v) (y.eval v) (2*j.val+b.toNat) (room j j.isLt))
  change (∃j<pads.eval v,(_=(twice (K.up.plus index) b).eval (extend v j)) ∧ _)↔_
  simp only [val_,Term.plus,Term.eval,Bin.eval,Term.lifted,index_value]
  exact ⟨fun ⟨j,hj,eq,h⟩=>⟨⟨j,hj⟩,eq,(sem ⟨j,hj⟩).mp h⟩,fun ⟨j,eq,h⟩=>⟨j.val,j.isLt,eq,(sem j).mpr h⟩⟩

end Paper7.PermissionBareHalfTable
#print axioms Paper7.PermissionBareHalfTable.old_iff
#print axioms Paper7.PermissionBareHalfTable.fresh_iff
