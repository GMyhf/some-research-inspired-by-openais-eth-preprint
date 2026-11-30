import Paper7.PermissionBareGuardedWrite
import Paper7.PermissionBareRecordRelation
import Paper7.AlgebraPermissionExposedMeasuredSigned

/-! A pair of measured predicates is emitted to consecutive cells.
The work of both Boolean circuits takes place above the output area. -/
namespace Paper7.PermissionExposedBooleanEmit
open PermissionBareRecordRelation PermissionExposedWriting PermissionExposedMeasuredSigned
  NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree Interpreter Flat
open scoped Classical
def bit_ (p:Formula d) (dst cap:Term d):Family d:=.seq (p.source (high cap)) (single (high cap) dst id)
theorem bit_value (p:Formula d) (dst cap:Term d) (v:Fin d→ℕ) (m:ℤ→Bool) (safe:p.safe v ((high cap).eval v)):
    Writes (cap.eval v) (dst.eval v) [p.value v m] m (rows 0 m ((bit_ p dst cap).rows v)):=by
  let a:=high cap;let mid:=rows 0 m ((p.source a).rows v)
  have checked:mid (a.eval v)=p.value v m:=by change rows 0 m ((p.source a).rows v) _=_;rw [p.compiled];exact (p.tree v).real m _ safe
  have keep:agree (cap.eval v+1) mid m:=by change agree (a.eval v) (rows 0 m ((p.source a).rows v)) m
                                           rw [p.compiled];exact unchanged m _ _ ((p.tree v).writes _)
  have out:=PermissionExposedWriting.bit a dst id v mid (cap.eval v)
  dsimp only [id] at out;rw [checked] at out
  rw [bit_,Family.rows,rows_append];exact prior keep out

def two (a b:Rel d) (src dst cap:Term d):Family d:=
  .seq (bit_ (a.compile src) dst cap) (bit_ (b.compile src) (dst.plus (.constant 1)) cap)
theorem written (a b:Rel d) (src dst cap:Term d) (v:Fin d→ℕ) (m:ℤ→Bool) (x y:Bool)
    (early:src.eval v≤dst.eval v) (room:dst.eval v+2≤cap.eval v)
    (ax:a.holds v m (src.eval v)↔x=true) (by_:b.holds v m (src.eval v)↔y=true):
    Writes (cap.eval v) (dst.eval v) [x,y] m (rows 0 m ((two a b src dst cap).rows v)):=by
  let A:=a.compile src;let B:=b.compile src;let mid:=rows 0 m ((bit_ A dst cap).rows v)
  have old:src.eval v≤(high cap).eval v:=(early.trans (by omega)).trans (Nat.le_succ _)
  have ap:=a.compiled src v m;have bp:=b.compiled src v m
  have xval:A.value v m=x:=Bool.eq_iff_iff.mpr (ap.2.trans ax)
  have first_:=bit_value A dst cap v m ((A.tree v).increase old ap.1)
  rw [xval] at first_
  have keep:agree (src.eval v) mid m:=fun i hi=>first_.2 i (by omega) (.inl (hi.trans_le early))
  have yval:B.value v mid=y:=((B.tree v).congr_mem mid m _ bp.1 keep).trans (Bool.eq_iff_iff.mpr (bp.2.trans by_))
  have second:=bit_value B (dst.plus (.constant 1)) cap v mid ((B.tree v).increase old bp.1)
  rw [yval] at second
  rw [two,Family.rows,rows_append]
  exact PermissionExposedWriting.append (cap.eval v) (dst.eval v) [x] [y] m mid _ (by change dst.eval v+1≤_;omega) first_ second

#print axioms written
end Paper7.PermissionExposedBooleanEmit
