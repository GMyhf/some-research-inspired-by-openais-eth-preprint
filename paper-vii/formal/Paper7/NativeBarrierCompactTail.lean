import Paper7.NativeBarrierCompactFields

noncomputable section
namespace Paper7.NativeBarrierCompact.Writer
open NativeBarrierFamily NativeBarrierGeometry NativeBarrier NativeBarrierSeats NativeBinary
open NativePhysicalSlots.File NativePhysicalSlots.Stream PermissionBarePhysicalField PermissionBareRecordRelation
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Public Interpreter BooleanTree

theorem relation_not (p:Rel k) (b:Bool) (v:Fin k→ℕ) (m:ℤ→Bool) (C:ℕ)
    (hp:p.holds v m C↔b=true):(Rel.not p).holds v m C↔(!b)=true:=by
  change (¬p.holds v m C)↔(!b)=true
  rw [hp]
  cases b <;>decide

theorem relation_and (p q:Rel k) (b c:Bool) (v:Fin k→ℕ) (m:ℤ→Bool) (C:ℕ)
    (hp:p.holds v m C↔b=true) (hq:q.holds v m C↔c=true):
    (Rel.and p q).holds v m C↔(b&&c)=true:=by
  change (p.holds v m C∧q.holds v m C)↔(b&&c)=true
  rw [hp,hq]
  cases b <;>cases c <;>decide

theorem relation_or (p q:Rel k) (b c:Bool) (v:Fin k→ℕ) (m:ℤ→Bool) (C:ℕ)
    (hp:p.holds v m C↔b=true) (hq:q.holds v m C↔c=true):
    (Rel.or p q).holds v m C↔(b||c)=true:=by
  change (p.holds v m C∨q.holds v m C)↔(b||c)=true
  rw [hp,hq]
  cases b <;>cases c <;>decide

def tail:Plan 7:=append
  [put (fixed false),
    put (.not (switchTest true)),
    put (.or (.and (markTest false) (switchTest false)) (.and (markTest true) (.not (switchTest true)))),
    put (.and (.not (markTest false)) (.or (.not (markTest true)) (switchTest true))),
    put (markTest false),put (switchTest true)]

theorem tail_value (q:Query) (m:ℤ→Bool) (C U:ℕ)
    (room:2*q.x.h≤C) (prior:agree (2*q.x.h) m (memory (NativeBarrierSource.switches q.bits))):
    text_ U m C tail q.params=
      CircuitEncoding.Code.field 2 (row q.x q.bits q.wire false)++
        (CircuitEncoding.Code.field 2 (row q.x q.bits q.wire true)++[main q.x q.wire,pin q.x q.bits q.wire]):=by
  have hd:=data_test q m C
  have hp:=pin_test q m C
  have hb:=data_bit_test q m C room prior
  have hu:=pin_bit_test q m C room prior
  have hnu:=relation_not _ _ _ _ _ hu
  have hnd:=relation_not _ _ _ _ _ hd
  have hnp:=relation_not _ _ _ _ _ hp
  have h0:=bit_ (fixed false) false U q.params m C (fixed_ ..)
  have h1:=bit_ _ _ U q.params m C hnu
  have h2:=bit_ _ _ U q.params m C
    (relation_or _ _ _ _ _ _ _ (relation_and _ _ _ _ _ _ _ hd hb) (relation_and _ _ _ _ _ _ _ hp hnu))
  have h3:=bit_ _ _ U q.params m C
    (relation_and _ _ _ _ _ _ _ hnd (relation_or _ _ _ _ _ _ _ hnp hu))
  have h4:=bit_ _ _ U q.params m C hd
  have h5:=bit_ _ _ U q.params m C hu
  rw [tail,append_]
  simp only [List.flatMap_cons,List.flatMap_nil]
  rw [h0,h1,h2,h3,h4,h5]
  exact (table_bits q.x q.bits q.wire).symm

end Paper7.NativeBarrierCompact.Writer
#print axioms Paper7.NativeBarrierCompact.Writer.tail_value
