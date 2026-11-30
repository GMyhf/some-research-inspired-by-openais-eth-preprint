import Paper7.NormalBarrierLowWeightPivot
import Paper7.AlgebraPermissionExposedResponseLookup

namespace Paper7.NormalBarrier.LowWeight.Physical
open WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree Public
open PermissionBareRecordRelation PermissionBareVacancyLookup PermissionExposedResponseLookup
open PermissionExposedCompactRank

def candidate (b n d i:Term k):Rel k:=
  .ex (n.plus (.constant 1)) (.and (.pure_ (before index d.up)) (keptR b.up n.up i.up index))
def any_ (b n d:Term k):Rel k:=.ex n (candidate b.up n.up d.up index)
def after_ (b n d i:Term k):Rel k:=
  .ex n (.and (.pure_ (before i.up index)) (candidate b.up n.up d.up index))
def dst (b n d i:Term k):Rel k:=
  .or (.and (candidate b n d i) (.not (after_ b n d i)))
    (.and (.read (b.plus i)) (after_ b n d i))

theorem prefixRank (xs:List Bool) (i:ℕ) (hi:i≤xs.length):rank (bit xs) i=(xs.take i).count true:=by
  induction i with
  | zero=>simp [rank,PermissionExposedCountShift.count]
  | succ i ih=>
    have h : i < xs.length := hi
    rw [PermissionExposedCompactRank.step,ih h.le,List.take_succ_eq_append_getElem h,List.count_append]
    simp only [bit,List.getElem?_eq_getElem h,Option.getD_some]
    cases xs[i] <;>rfl

theorem can (b n d i:Term k) (v:Fin k→ℕ) (m:ℤ→Bool) (xs:List Bool) (T:ℕ)
    (len:n.eval v=xs.length) (t:Table (b.eval v) (n.eval v) m (bit xs))
    (cap:finish (b.eval v) (n.eval v)≤T) (hi:i.eval v<n.eval v):
    (candidate b n d i).holds v m T ↔ movable (d.eval v) xs (i.eval v):=by
  have eq_ (j:ℕ) (hj:j≤n.eval v):
      (keptR b.up n.up i.up (index (k:=k))).holds (extend v j) m T ↔
      rank (bit xs) (i.eval v)=j ∧ bit xs (i.eval v)=false:=by
    simpa only [Term.lifted,index_value] using kept b.up n.up i.up (index (k:=k)) (extend v j) m
      (bit xs) T (by simpa only [Term.lifted] using t) (by simpa only [Term.lifted] using cap)
      (by simpa only [Term.lifted] using hi) (by simpa only [Term.lifted,index_value] using hj)
  have ranked:=rank_bounded (bit xs) (i.eval v)
  have count:=prefixRank xs (i.eval v) (len ▸ hi.le)
  change (∃j<n.eval v+1,(before index d.up).holds (extend v j) ∧ _) ↔ _
  constructor
  · rintro ⟨j,hj,under,hit⟩
    obtain ⟨number,off⟩:=(eq_ j (by omega)).mp hit
    have small:= (less_ ..).mp under
    simp only [Term.lifted,index_value] at small
    exact ⟨len ▸ hi,off,by omega⟩
  · rintro ⟨_,off,small⟩
    refine ⟨rank (bit xs) (i.eval v),by omega,(less_ ..).mpr ?_,(eq_ _ (by omega)).mpr ⟨rfl,off⟩⟩
    simp only [Term.lifted,index_value];omega

theorem moves (b n d:Term k) (v:Fin k→ℕ) (m:ℤ→Bool) (xs:List Bool) (T:ℕ)
    (len:n.eval v=xs.length) (t:Table (b.eval v) (n.eval v) m (bit xs)) (cap:finish (b.eval v) (n.eval v)≤T):
    (any_ b n d).holds v m T ↔ hasMove (d.eval v) xs:=by
  have one (j:ℕ) (hj:j<n.eval v):
      (candidate b.up n.up d.up index).holds (extend v j) m T ↔ movable (d.eval v) xs j:=by
    simpa only [Term.lifted,index_value] using can b.up n.up d.up index (extend v j) m xs T
      (by simpa only [Term.lifted] using len) (by simpa only [Term.lifted] using t)
      (by simpa only [Term.lifted] using cap) (by simpa only [Term.lifted,index_value] using hj)
  constructor
  · rintro ⟨j,hj,h⟩;exact ⟨j,(one j hj).mp h⟩
  · rintro ⟨j,h⟩;have hj:j<n.eval v:=len ▸ h.1;exact ⟨j,hj,(one j hj).mpr h⟩

theorem suffix (b n d i:Term k) (v:Fin k→ℕ) (m:ℤ→Bool) (xs:List Bool) (T:ℕ)
    (len:n.eval v=xs.length) (t:Table (b.eval v) (n.eval v) m (bit xs)) (cap:finish (b.eval v) (n.eval v)≤T):
    (after_ b n d i).holds v m T ↔ later (d.eval v) xs (i.eval v):=by
  have one (j:ℕ) (hj:j<n.eval v):
      (candidate b.up n.up d.up index).holds (extend v j) m T ↔ movable (d.eval v) xs j:=by
    simpa only [Term.lifted,index_value] using can b.up n.up d.up index (extend v j) m xs T
      (by simpa only [Term.lifted] using len) (by simpa only [Term.lifted] using t)
      (by simpa only [Term.lifted] using cap) (by simpa only [Term.lifted,index_value] using hj)
  constructor
  · rintro ⟨j,hj,order,h⟩
    have rg:=(less_ ..).mp order
    exact ⟨j,by simpa only [Term.lifted,index_value] using rg,(one j hj).mp h⟩
  · rintro ⟨j,order,h⟩
    have hj:j<n.eval v:=len ▸ h.1
    exact ⟨j,hj,(less_ ..).mpr (by simpa only [Term.lifted,index_value] using order),(one j hj).mpr h⟩

theorem digit_ (b n d i:Term k) (v:Fin k→ℕ) (m:ℤ→Bool) (xs:List Bool) (T:ℕ)
    (len:n.eval v=xs.length) (t:Table (b.eval v) (n.eval v) m (bit xs))
    (cap:finish (b.eval v) (n.eval v)≤T) (hi:i.eval v<n.eval v):
    (dst b n d i).holds v m T ↔ bit (target (d.eval v) xs) (i.eval v)=true:=by
  classical
  change ((candidate b n d i).holds v m T ∧ ¬(after_ b n d i).holds v m T ∨
    (Rel.read (b.plus i)).holds v m T ∧ (after_ b n d i).holds v m T)↔_
  rw [can b n d i v m xs T len t cap hi,suffix b n d i v m xs T len t cap,flag_ b n i v m (bit xs) T t cap hi,digit]
  simp [outputBit]

end Paper7.NormalBarrier.LowWeight.Physical
#print axioms Paper7.NormalBarrier.LowWeight.Physical.digit_

