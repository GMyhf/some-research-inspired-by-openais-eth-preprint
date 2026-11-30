import Paper7.NativeDfsNumericalMask
import Paper7.NativeDfsPublicWalk

/-! Finite numerical dimensions now determine the full legal mask.
Initialize each immutable weight from the actual packet identity and
its two labels. The following iterations use the same old stack code. -/
namespace Paper7.NativeDfsBudget.Masked
open NativePhysicalSlots NativePhysicalSlots.Packing NativeGraphTable NativeGraphLabels Original Bank ModeLabels SelectedRows
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Public PermissionBarePhysicalField PermissionBareRecordRelation

def static_ (B L R n q a:Term k):Rel k:=
  .ex B (.ex ((Term.constant 2).times R.up) (.ex n.up.up (
    let p:Term (k+3):=(index (k:=k)).up.up;let r:Term (k+3):=(index (k:=k+1)).up
    let col:Term (k+3):=(p.times ((Term.constant 2).times R.up.up.up)).plus r
    let i:Term (k+3):=(col.times n.up.up.up).plus index
    let cell:=fun v=>Micro.eqv a.up.up.up (Micro.W q.up.up.up i v)
    Micro.either (enabled p B.up.up.up L.up.up.up R.up.up.up) (cell (Micro.one index)) (cell (Micro.one n.up.up.up)))))

theorem branches (c:Prop) [Decidable c] (f:ℕ→ℕ) (x i j:ℕ):
    (if c then x=f i else x=f j)↔x=f (if c then i else j):=by
  by_cases yes:c
  · rw [if_pos yes,if_pos yes]
  · rw [if_neg yes,if_neg yes]

theorem statics (B L R n q a:Term k) (v:Fin k→ℕ) (m:ℤ→Bool) (C:ℕ)
    (tag:Fin E→Class d) (coord:Fin d) (pk:B.eval v=packets tag)
    (width:L.eval v=2^d) (period:R.eval v=2^coord.val):
    (static_ B L R n q a).holds v m C↔data (q.eval v) (weights (on (symbols (labels tag) coord) coord.val) (n.eval v)) (a.eval v):=by
  rw [stored_iff]
  have rr:2*R.eval v=2^(coord.val+1):=by rw [period,pow_succ,Nat.mul_comm]
  have step (p:Fin (packets tag)) (r:Tile coord.val) (j:Fin (n.eval v)):
      (enabled (index (k:=k)).up.up B.up.up.up L.up.up.up R.up.up.up).holds (extend (extend (extend v p.val) r.val) j.val) m C↔labels tag p false coord≠labels tag p true coord:=by
    apply actual _ _ _ _ _ _ _ tag coord p
    · simpa only [Term.lifted] using pk
    · simp only [Term.lifted,Public.index_value]
    · simpa only [Term.lifted] using width
    · simpa only [Term.lifted] using period
  simp only [static_,Rel.holds,Term.lifted,Term.times_value,Term.eval,pk,rr]
  constructor
  · rintro ⟨p,hp,r,hr,j,hj,cell⟩
    let p':Fin (packets tag):=⟨p,hp⟩;let r':Tile coord.val:=⟨r,hr⟩;let j':Fin (n.eval v):=⟨j,hj⟩
    refine ⟨p',r',j',?_⟩;rw [Micro.either_holds,step p' r' j'] at cell
    rw [Original.index_value]
    simp only [symbols,Micro.eqv_value,Micro.W_value,Term.lifted,Public.index_value,Term.plus,Term.eval,Bin.eval,Term.times_value,Micro.one,rr] at cell ⊢
    exact (branches (labels tag p' false coord≠labels tag p' true coord) _ _ _ _).mp cell
  · rintro ⟨p,r,j,cell⟩
    refine ⟨p.val,p.isLt,r.val,r.isLt,j.val,j.isLt,?_⟩;rw [Micro.either_holds,step p r j]
    rw [Original.index_value] at cell
    simp only [symbols,Micro.eqv_value,Micro.W_value,Term.lifted,Public.index_value,Term.plus,Term.eval,Bin.eval,Term.times_value,Micro.one,rr] at cell ⊢
    exact (branches (labels tag p false coord≠labels tag p true coord) _ _ _ _).mpr cell
end Paper7.NativeDfsBudget.Masked
#print axioms Paper7.NativeDfsBudget.Masked.statics
