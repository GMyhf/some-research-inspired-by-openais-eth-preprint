import Paper7.NativeBarrierCompactQuery
import Paper7.NativePhysicalFieldWords

namespace Paper7.NativeBarrierCompact.Writer
open NativeBarrierFamily NativeBarrierGeometry NativeBarrier NativeBarrierSeats NativeBinary
open NativePhysicalSlots.File NativePhysicalSlots.Stream PermissionBarePhysicalField PermissionBareRecordRelation
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Public Interpreter BooleanTree

def H:Term 7:=.var 0
def R:Term 7:=.var 1
def L:Term 7:=.var 2
def copies_:Term 7:=.var 3
def start:Term 7:=.var 4
def edge:Term 7:=.var 5
def W:Term 7:=.var 6
def payload:Term 7:=(Term.constant 2).times H
def limit:Term 7:=((((((H.plus R).plus L).plus copies_).plus start).plus edge).plus W).plus (.constant 8)

def page_:Field 7:=(input edge).quot (input L)
def slot_:Field 7:=(input edge).rem (input L)
def class_:Field 7:=page_.quot (input copies_)
def left_:Field 7:=class_.quot (input R)
def right_:Field 7:=class_.rem (input R)
def rowWord:Field 7:=turned R (input L) slot_ left_ right_
def colWord:Field 7:=turned R (input L) slot_ right_ left_
def port_:Field 7:=((input edge).sub (input start)).quot (input L)

theorem page_exact (q:Query) (m:ℤ→Bool) (C:ℕ):Exact page_ q.params m C
    (NativeBarrierCode.packet (arity q.x) 64 (copies q.x.h) q.z.1).val:=by
  rw [q.packet]
  exact (entered edge q.params m C).div (entered L q.params m C) (Nat.two_pow_pos _)

theorem slot_exact (q:Query) (m:ℤ→Bool) (C:ℕ):Exact slot_ q.params m C q.z.2.val:=by
  rw [q.slot]
  exact (entered edge q.params m C).mod (entered L q.params m C) (Nat.two_pow_pos _)

theorem class_exact (q:Query) (m:ℤ→Bool) (C:ℕ):Exact class_ q.params m C
    (q.index.val/2^arity q.x/copies q.x.h):=by
  have p:=page_exact q m C
  rw [q.packet] at p
  exact p.div (entered copies_ q.params m C) q.copy_positive

theorem left_exact (q:Query) (m:ℤ→Bool) (C:ℕ):Exact left_ q.params m C
    (NativeBarrierCode.word (arity q.x) 64 q.z.1.1.1).val:=by
  rw [q.left]
  exact (class_exact q m C).div (entered R q.params m C) (by positivity)

theorem right_exact (q:Query) (m:ℤ→Bool) (C:ℕ):Exact right_ q.params m C
    (NativeBarrierCode.word (arity q.x) 64 q.z.1.1.2).val:=by
  rw [q.right]
  exact (class_exact q m C).mod (entered R q.params m C) (by positivity)

theorem row_exact (q:Query) (m:ℤ→Bool) (C:ℕ):Exact rowWord q.params m C
    (NativeBarrierCode.word (arity q.x) 64 (cell q.z).1).val:=
  turned_ R q.z.1.1 q.z.2 rfl (entered L q.params m C) (slot_exact q m C)
    (left_exact q m C) (right_exact q m C)

theorem col_exact (q:Query) (m:ℤ→Bool) (C:ℕ):Exact colWord q.params m C
    (NativeBarrierCode.word (arity q.x) 64 (cell q.z).2).val:=
  turned_ R q.z.1.1.swap q.z.2 rfl (entered L q.params m C) (slot_exact q m C)
    (right_exact q m C) (left_exact q m C)

theorem port_exact (q:Query) (m:ℤ→Bool) (C:ℕ):Exact port_ q.params m C
    ((q.index.val-NativeBarrierCode.base (arity q.x) (copies q.x.h))/2^arity q.x):=
  ((entered edge q.params m C).minus (entered start q.params m C)).div
    (entered L q.params m C) (Nat.two_pow_pos _)

def markTest (side:Bool):Rel 7:=.ex payload
  (.pure_ (.eq edge.up ((start.up.plus (L.up.times index)).plus (.constant side.toNat))))
def switchTest (side:Bool):Rel 7:=.ex payload
  (.and (.pure_ (.eq edge.up ((start.up.plus (L.up.times index)).plus (.constant side.toNat)))) (.read index))

theorem mark_test (q:Query) (m:ℤ→Bool) (C:ℕ) (side:Bool):
    (markTest side).holds q.params m C↔mark q.x q.index.val side:=by
  simp only [markTest,Rel.holds,Test.holds,Term.lifted,Term.plus,Term.eval,Bin.eval,
    Term.times_value,index_value]
  rfl

theorem switch_test (q:Query) (m:ℤ→Bool) (C:ℕ) (side:Bool)
    (room:2*q.x.h≤C) (prior:agree (2*q.x.h) m (memory (NativeBarrierSource.switches q.bits))):
    (switchTest side).holds q.params m C↔switched q.x q.bits q.index.val side:=by
  simp only [switchTest,Rel.holds,Test.holds,Term.lifted,Term.plus,Term.eval,Bin.eval,
    Term.times_value,index_value]
  change (∃j<2*q.x.h,q.index.val=NativeBarrierCode.base (arity q.x) (copies q.x.h)+2^arity q.x*j+side.toNat ∧
    j<C ∧ m (j:ℕ)=true)↔_
  constructor
  · rintro ⟨j,hj,eq,_,bit⟩
    exact ⟨j,hj,eq,(prior j hj).symm.trans bit⟩
  · rintro ⟨j,hj,eq,bit⟩
    exact ⟨j,hj,eq,hj.trans_le room,(prior j hj).trans bit⟩

theorem data_test (q:Query) (m:ℤ→Bool) (C:ℕ):
    (markTest false).holds q.params m C↔main q.x q.wire=true:=by
  rw [mark_test,←q.number]
  exact mark_data q.x q.wire

theorem pin_test (q:Query) (m:ℤ→Bool) (C:ℕ):
    (markTest true).holds q.params m C↔isPin q.x q.wire=true:=by
  rw [mark_test,←q.number]
  exact mark_pin q.x q.wire

theorem data_bit_test (q:Query) (m:ℤ→Bool) (C:ℕ)
    (room:2*q.x.h≤C) (prior:agree (2*q.x.h) m (memory (NativeBarrierSource.switches q.bits))):
    (switchTest false).holds q.params m C↔dataBit q.x q.bits q.wire=true:=by
  rw [switch_test q m C false room prior,←q.number]
  exact switched_data q.x q.bits q.wire

theorem pin_bit_test (q:Query) (m:ℤ→Bool) (C:ℕ)
    (room:2*q.x.h≤C) (prior:agree (2*q.x.h) m (memory (NativeBarrierSource.switches q.bits))):
    (switchTest true).holds q.params m C↔pin q.x q.bits q.wire=true:=by
  rw [switch_test q m C true room prior,←q.number]
  exact switched_pin q.x q.bits q.wire

end Paper7.NativeBarrierCompact.Writer
#print axioms Paper7.NativeBarrierCompact.Writer.row_exact
#print axioms Paper7.NativeBarrierCompact.Writer.pin_bit_test
