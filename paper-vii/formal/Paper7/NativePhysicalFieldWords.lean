import Paper7.NativePublicBinaryFiles

namespace Paper7.NativePhysicalSlots.Stream
open NativePhysicalSlots.File PermissionBarePhysicalField PermissionBareRecordRelation
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Public

def fieldWord (b u W:Term k) (f:Field k):Plan k:=
  select_ f.test (word b.up u.up W.up index)

theorem fieldWord_ (b u W:Term k) (f:Field k) (U:ℕ) (v:Fin k→ℕ) (m:ℤ→Bool) (C x:ℕ)
    (grid:Powers m (b.eval v) (u.eval v) C) (known:Exact f v m C x)
    (small:x<U) (window:W.eval v≤U) (width_:W.eval v≤u.eval v)
    (bound:x≤u.eval v) (fits:x<2^W.eval v):
    text_ U m C (fieldWord b u W f) v=CircuitEncoding.Code.field (W.eval v) x:=by
  unfold fieldWord
  rw [selected_ _ _ _ _ _ x _ small (fun j _=>known.2 j)]
  have result:=word_ b.up u.up W.up index U (extend v x) m C
    (by simpa only [Term.lifted] using grid)
    (by simpa only [Term.lifted] using window)
    (by simpa only [Term.lifted] using width_)
    (by simpa only [index_value,Term.lifted] using bound)
    (by simpa only [index_value,Term.lifted] using fits)
  simpa only [Term.lifted,index_value] using result

theorem bit_ (p:Rel k) (b:Bool) (U:ℕ) (v:Fin k→ℕ) (m:ℤ→Bool) (C:ℕ)
    (known:p.holds v m C↔b=true):text_ U m C (put p) v=[b]:=by
  classical
  rw [one_]
  exact congrArg (fun z=>[z]) (determined b _ known)

end Paper7.NativePhysicalSlots.Stream
#print axioms Paper7.NativePhysicalSlots.Stream.fieldWord_
