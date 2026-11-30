import Paper7.AlgebraPermissionExposedScheduleFields
import Paper7.NativeFieldChoice

/-! The two generated MSB fields select the two numerical registers
of any continuation by an actual charged scan on the same memory. -/
namespace Paper7.PermissionExposedScheduleRun
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat BooleanTree NativeBinary
  PermissionExposedScheduleFields PermissionExposedScheduleNumbers PermissionExposedPublicPowers
  PermissionExposedAllocationBudget

def boundT (U:Term d):Term d:=(Term.constant 6).times U
def right (F:Family (d+2)) (b U S live:Term d):Family (d+1):=
  NativeFieldChoice.code F S.up (inc S).up (second b U S).up live.up
def selected (F:Family (d+2)) (b U S live:Term d):Family d:=
  NativeFieldChoice.code (right F b U S live) S (inc S) (top b U) live

theorem selection (F:Family (d+2)) (b U S live:Term d) (v:Fin d→ℕ) (m:ℤ→Bool) (q r:ℕ)
    (qsmall:q≤S.eval v) (rsmall:r≤S.eval v)
    (left_:view m ((top b U).eval v) (S.eval v+1)=(BitStream.low (S.eval v+1) q []).reverse)
    (right_:view m ((second b U S).eval v) (S.eval v+1)=(BitStream.low (S.eval v+1) r []).reverse):
    agree (live.eval v) (rows 0 m ((selected F b U S live).rows v)) (rows 0 m (F.rows (extend (extend v q) r))):=by
  let w:=extend v q
  have big:(inc S).eval v≤2^(S.eval v+1):=Nat.lt_two_pow_self.le
  have a:=NativeFieldChoice.value (right F b U S live) S (inc S) (top b U) live v q m big (Nat.lt_succ_of_le qsmall) left_
  have b':=NativeFieldChoice.value F S.up (inc S).up (second b U S).up live.up w r m
    (by simpa only [w,Term.lifted] using big)
    (by rw [Term.lifted];exact Nat.lt_succ_of_le rsmall)
    (by simpa only [w,Term.lifted] using right_)
  have top_:=NativeFieldChoice.live_bound (right F b U S live) (inc S) live v
  have inner:=NativeFieldChoice.live_bound F (inc S).up live.up w
  rw [Term.lifted] at inner
  intro j hj
  exact (a j (hj.trans top_)).trans (b' j (hj.trans inner))

def family (F:Family (d+2)) (b U Z live:Term d):Family d:=
  let S:=boundT U
  .seq (PermissionExposedScheduleFields.both b U Z S) (selected F b U S live)

theorem both_fit (s m:ℕ):bins s m≤6*limit s m ∧ cap s m≤6*limit s m:=by
  let q:=bins s m;let R:=cap s m
  have pos:=positive s m
  have hq:0<q:=pos.1;have hr:0<R:=(by change 0<cap s m;omega)
  have bound:=((identity s m).le).trans (PermissionUniversalLinearSize.prices s m).2.2.2
  have qr:q≤q^2:=by simpa only [pow_one] using Nat.pow_le_pow_right (n:=q) hq (show 1≤2 by decide)
  have x:q^2≤R*q^2:=Nat.le_mul_of_pos_left _ hr
  have y:R≤R*q^2:=Nat.le_mul_of_pos_right _ (pow_pos hq _)
  have z:R*q^2≤R*q^2*(4*64^4):=Nat.le_mul_of_pos_right _ (by decide)
  have a:3*(2^131072+2*PermissionUniversalLinearSize.constant)*PermissionUniversalLinearSize.base s m≤6*limit s m:=by
    rw [Nat.mul_assoc,limit];exact Nat.mul_le_mul_right _ (by decide:3≤6)
  exact ⟨qr.trans (x.trans (z.trans (bound.trans a))),y.trans (z.trans (bound.trans a))⟩

theorem run (F:Family (d+2)) (s m:ℕ) (b U Z live:Term d) (v:Fin d→ℕ) (raw:ℤ→Bool)
    (lo:Z.eval v=lower s m) (hi:U.eval v=limit s m):
    let S:=boundT U;let mem:=rows 0 raw ((PermissionExposedScheduleFields.both b U Z S).rows v)
    agree (b.eval v) mem raw ∧
    agree (live.eval v) (rows 0 raw ((family F b U Z live).rows v))
      (rows 0 mem (F.rows (extend (extend v (bins s m)) (cap s m)))):=by
  let S:=boundT U;let mem:=rows 0 raw ((PermissionExposedScheduleFields.both b U Z S).rows v)
  obtain ⟨lhs,rhs,save⟩:=generated s m b U Z S v raw lo hi
  have bnd:S.eval v=6*limit s m:=by rw [show S=(Term.constant 6).times U from rfl,Term.times_value,hi];rfl
  have sizes:=both_fit s m
  refine ⟨save,?_⟩
  dsimp only
  simp only [family,Family.rows,rows_append]
  exact selection F b U S live v mem (bins s m) (cap s m) (bnd ▸ sizes.1) (bnd ▸ sizes.2) lhs rhs

#print axioms selection
#print axioms run
end Paper7.PermissionExposedScheduleRun
