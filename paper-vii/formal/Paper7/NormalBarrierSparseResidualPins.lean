import Paper7.NormalBarrierSparseBallPhysical
import Paper7.NormalBarrierRestrictions

namespace Paper7.NormalBarrier.SparseResidual
open LowWeight LowWeight.Physical WordSimulation.MultiTape CounterCode.Stmt.Emitter Public
open PermissionBareRecordRelation

def zerosOf (w:ℕ) (xs:List Bool):Finset (Fin w):=Finset.univ.filter (fun i=>bit xs i.val=true)
def ones (Z O:Finset (Fin w)) (xs:List Bool):=(pinned Z O (zerosOf w xs))ᶜ
def atBit (a i:Term k):Rel k:=.read (a.plus i)
def pin (z o d i:Term k):Rel k:=.not (.or (atBit z i) (.and (atBit d i) (.not (atBit o i))))
def made (r W z o d j:Term k):Rel k:=
  .not (.ex W (.and (atBit (r.up.plus (W.up.times j.up)) index) (.not (pin z.up o.up d.up index))))

def WindowBits (m:ℤ→Bool) (a:ℕ) (data:Fin w→Bool):Prop:=∀i:Fin w,m (a+i.val:ℕ)=data i

theorem read_at (a j:Term k) (v:Fin k→ℕ) (m:ℤ→Bool) (cap:ℕ) (data:Fin w→Bool) (i:Fin w)
    (loc:j.eval v=i.val) (room:a.eval v+w≤cap) (file:WindowBits m (a.eval v) data):
    (atBit a j).holds v m cap↔data i=true:=by
  change (a.eval v+j.eval v<cap ∧ m (a.eval v+j.eval v:ℕ)=true)↔_
  rw [loc,file i,and_iff_right (by have h:=i.isLt;omega)]

theorem pinned_at (z o d j:Term k) (v:Fin k→ℕ) (m:ℤ→Bool) (cap:ℕ) (Z O:Finset (Fin w)) (xs:List Bool) (i:Fin w)
    (loc:j.eval v=i.val) (bounds:z.eval v+w≤cap ∧ o.eval v+w≤cap ∧ d.eval v+w≤cap)
    (zero:WindowBits m (z.eval v) (indicator Z)) (one:WindowBits m (o.eval v) (indicator O))
    (mask:WindowBits m (d.eval v) (fun i:Fin w=>bit xs i.val)):
    (pin z o d j).holds v m cap ↔ i∈ones Z O xs:=by
  change (¬((atBit z j).holds v m cap ∨ ((atBit d j).holds v m cap ∧ ¬(atBit o j).holds v m cap)))↔_
  rw [read_at z j v m cap _ i loc bounds.1 zero,read_at o j v m cap _ i loc bounds.2.1 one,
    read_at d j v m cap _ i loc bounds.2.2 mask]
  simp only [indicator,decide_eq_true_eq,ones,pinned,zerosOf,Finset.mem_compl,Finset.mem_union,Finset.mem_sdiff,
    Finset.mem_filter,Finset.mem_univ,true_and]

theorem made_at (r W z o d j:Term k) (v:Fin k→ℕ) (m:ℤ→Bool) (cap:ℕ) (A Z O:Finset (Fin w)) (xs:List Bool)
    (width_:W.eval v=w) (range_:r.eval v+w*j.eval v+w≤cap)
    (bounds:z.eval v+w≤cap ∧ o.eval v+w≤cap ∧ d.eval v+w≤cap)
    (zero:WindowBits m (z.eval v) (indicator Z)) (one:WindowBits m (o.eval v) (indicator O))
    (mask:WindowBits m (d.eval v) (fun i:Fin w=>bit xs i.val))
    (row_:WindowBits m (r.eval v+w*j.eval v) (indicator A)):
    (made r W z o d j).holds v m cap ↔ A⊆ones Z O xs:=by
  change (¬∃i<W.eval v,(atBit (r.up.plus (W.up.times j.up)) index).holds (extend v i) m cap ∧
    ¬(pin z.up o.up d.up index).holds (extend v i) m cap)↔_
  rw [width_]
  have bad (i:Fin w):
      ((atBit (r.up.plus (W.up.times j.up)) index).holds (extend v i.val) m cap ∧
        ¬(pin z.up o.up d.up index).holds (extend v i.val) m cap) ↔ i∈A ∧ i∉ones Z O xs:=by
    let e:=extend v i.val;let a:=r.up.plus (W.up.times j.up)
    have address:a.eval e=r.eval v+w*j.eval v:=by change r.up.eval e+(W.up.times j.up).eval e=_;simp only [e,Term.times_value,Term.lifted,width_]
    have read:=read_at a index e m cap (indicator A) i (index_value ..) (by rwa [address]) (address ▸ row_)
    have pin_:=pinned_at z.up o.up d.up index e m cap Z O xs i (index_value ..)
      (by simpa only [e,Term.lifted] using bounds) (by simpa only [e,Term.lifted] using zero)
      (by simpa only [e,Term.lifted] using one) (by simpa only [e,Term.lifted] using mask)
    exact and_congr (read.trans (by simp [indicator])) (not_congr pin_)
  constructor
  · intro none i hi
    by_contra no
    exact none ⟨i.val,i.isLt,(bad i).mpr ⟨hi,no⟩⟩
  · rintro incl ⟨i,hi,h⟩
    obtain ⟨mem,miss⟩:=(bad ⟨i,hi⟩).mp h
    exact miss (incl mem)

end Paper7.NormalBarrier.SparseResidual
#print axioms Paper7.NormalBarrier.SparseResidual.pinned_at
#print axioms Paper7.NormalBarrier.SparseResidual.made_at

