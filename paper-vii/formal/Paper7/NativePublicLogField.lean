import Paper7.NativeDfsPointFields
import Paper7.AlgebraPermissionExposedMeasuredWidth

/-! The ceiling logarithm is selected by the actual bounded power
table. Both the candidate exponent and the read address are guarded.
This is a physical field, with no supplied logarithm or power value. -/
namespace Paper7.NativePublicLog
open NativePhysicalSlots.File NativeDfsSchedule.Point
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Public
open PermissionBarePhysicalField PermissionBareRecordRelation

def candidate (b u n l p:Term k):Rel k:=
  .and (powerAt b u l p)
    (.and (.not (.pure_ (less p n)))
      (.or (.pure_ (.eq l (.constant 0)))
        (.pure_ (less p ((Term.constant 2).times n)))))

theorem candidate_value (b u n l p:Term k) (v:Fin k→ℕ) (m:ℤ→Bool) (C:ℕ)
    (grid:Powers m (b.eval v) (u.eval v) C)
    (exponent:l.eval v≤u.eval v) (number:p.eval v≤u.eval v):
    (candidate b u n l p).holds v m C ↔
      PermissionExposedMeasuredWidth.Satisfied (n.eval v) (l.eval v) (p.eval v):=by
  change ((powerAt b u l p).holds v m C ∧
    (¬(less p n).holds v) ∧
    (l.eval v=0 ∨ (less p ((Term.constant 2).times n)).holds v))↔_
  rw [read_power b u l p v m C grid exponent number,less_,less_,Term.times_value]
  change (p.eval v=2^l.eval v ∧ ¬p.eval v<n.eval v ∧
    (l.eval v=0 ∨ p.eval v<2*n.eval v))↔_
  rw [Nat.not_lt]
  rfl

def test (b u n l:Term k):Rel k:=
  .and (.pure_ (less l (u.plus (.constant 1))))
    (.ex (u.plus (.constant 1)) (candidate b.up u.up n.up l.up index))

theorem tested (b u n l:Term k) (v:Fin k→ℕ) (m:ℤ→Bool) (C:ℕ)
    (grid:Powers m (b.eval v) (u.eval v) C) (positive:0<n.eval v)
    (room:2*n.eval v≤u.eval v):
    (test b u n l).holds v m C ↔ l.eval v=Nat.clog 2 (n.eval v):=by
  have bound:Nat.clog 2 (n.eval v)≤u.eval v:=
    (PermissionExposedMeasuredWidth.bounded _ positive).1.trans room
  change ((less l (u.plus (.constant 1))).holds v ∧
    ∃p<u.eval v+1,(candidate b.up u.up n.up l.up index).holds (extend v p) m C)↔_
  rw [less_]
  change (l.eval v<u.eval v+1 ∧ ∃p<u.eval v+1,_ )↔_
  by_cases hl:l.eval v≤u.eval v
  · rw [and_iff_right (Nat.lt_succ_of_le hl)]
    have at_ (p:ℕ) (hp:p<u.eval v+1):
        (candidate b.up u.up n.up l.up index).holds (extend v p) m C ↔
          PermissionExposedMeasuredWidth.Satisfied (n.eval v) (l.eval v) p:=by
      have table:Powers m (b.up.eval (extend v p)) (u.up.eval (extend v p)) C:=by
        simpa only [Term.lifted] using grid
      have e:l.up.eval (extend v p)≤u.up.eval (extend v p):=by
        simpa only [Term.lifted] using hl
      have val:index.eval (extend v p)≤u.up.eval (extend v p):=by
        simpa only [Term.lifted,index_value] using Nat.le_of_lt_succ hp
      simpa only [Term.lifted,index_value] using
        candidate_value b.up u.up n.up l.up index (extend v p) m C table e val
    constructor
    · rintro ⟨p,hp,hit⟩
      exact ((PermissionExposedMeasuredWidth.unique _ _ _).mp ((at_ p hp).mp hit)).1
    · intro eq
      have hp:2^l.eval v<u.eval v+1:=by
        rw [eq]
        exact Nat.lt_succ_of_le ((PermissionExposedMeasuredWidth.bounded _ positive).2.trans room)
      exact ⟨2^l.eval v,hp,(at_ _ hp).mpr ((PermissionExposedMeasuredWidth.unique _ _ _).mpr ⟨eq,rfl⟩)⟩
  · exact iff_of_false (fun h=>hl (Nat.le_of_lt_succ h.1)) (fun h=>hl (h ▸ bound))

def field (b u n:Term k):Field k:=
  ⟨u.plus (.constant 1),test b.up u.up n.up index⟩

theorem measured (b u n:Term k) (v:Fin k→ℕ) (m:ℤ→Bool) (C:ℕ)
    (grid:Powers m (b.eval v) (u.eval v) C) (positive:0<n.eval v)
    (room:2*n.eval v≤u.eval v):
    Exact (field b u n) v m C (Nat.clog 2 (n.eval v)):=by
  refine ⟨Nat.lt_succ_of_le ((PermissionExposedMeasuredWidth.bounded _ positive).1.trans room),?_⟩
  intro j
  have table:Powers m (b.up.eval (extend v j)) (u.up.eval (extend v j)) C:=by
    simpa only [Term.lifted] using grid
  have pos:0<n.up.eval (extend v j):=by simpa only [Term.lifted] using positive
  have cap:2*n.up.eval (extend v j)≤u.up.eval (extend v j):=by
    simpa only [Term.lifted] using room
  simpa only [field,Term.lifted,index_value] using
    tested b.up u.up n.up index (extend v j) m C table pos cap

end Paper7.NativePublicLog
#print axioms Paper7.NativePublicLog.measured
