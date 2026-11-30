import Paper7.NativeBarrierCompactMarks
import Paper7.NativePublicBinaryFiles

namespace Paper7.NativeBarrierCode
open NativeBarrierSeats

theorem seat_div {a r b:ℕ} (z:Seat a r b):
    (seat a r b z).val/2^a=(packet a r b z.1).val:=by
  rw [seat_code,Nat.add_mul_div_left _ _ (Nat.two_pow_pos _),Nat.div_eq_of_lt z.2.isLt,Nat.zero_add]

theorem packet_div {a r b:ℕ} (z:Page a r b) (pos:0<b):
    (packet a r b z).val/b=(cell a r z.1).val:=by
  rw [packet_code,Nat.add_mul_div_left _ _ pos,Nat.div_eq_of_lt z.2.isLt,Nat.zero_add]

theorem cell_div {a r:ℕ} (z:SourceSeats.Cell a r) (pos:0<r):
    (cell a r z).val/r^a=(word a r z.1).val:=by
  rw [cell_code,Nat.add_mul_div_left _ _ (Nat.pow_pos pos),
    Nat.div_eq_of_lt (word a r z.2).isLt,Nat.zero_add]

theorem cell_mod {a r:ℕ} (z:SourceSeats.Cell a r):
    (cell a r z).val%r^a=(word a r z.2).val:=by
  rw [cell_code,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (word a r z.2).isLt]

end Paper7.NativeBarrierCode

noncomputable section
namespace Paper7.NativeBarrierCompact
open NativeBarrierFamily NativeBarrierGeometry NativeBarrier NativeBarrierSeats
open NativeDfsControl.Files

structure Query where
  input:Input_
  index:Fin (count input.1)

abbrev Query.x (q:Query):Index:=q.input.1
abbrev Query.bits (q:Query):Ports q.x.h→Bool:=q.input.2
def Query.wire (q:Query):Wire q.x:=(numbered q.x).symm q.index
def Query.z (q:Query):Seat (arity q.x) 64 (copies q.x.h):=
  seating (NativeBarrierCode.gamma (arity q.x)) (reserve q.x.h q.x.large) q.wire
def Query.source (q:Query):List Bool:=pair (Source.source q.input) (tally q.index.val)
def Query.params (q:Query):Fin 7→ℕ:=
  ![q.x.h,64^arity q.x,2^arity q.x,copies q.x.h,
    NativeBarrierCode.base (arity q.x) (copies q.x.h),q.index.val,width q.x.h]
def Query.raw (q:Query):List Bool:=rawSource (by decide:7≤252) q.params (NativeBarrierSource.switches q.bits)
def Query.output (q:Query):List Bool:=record q.x q.bits q.wire

theorem Query.number (q:Query):(numbered q.x q.wire).val=q.index.val:=
  congrArg Fin.val ((numbered q.x).apply_symm_apply q.index)

theorem Query.z_number (q:Query):(NativeBarrierCode.seat (arity q.x) 64 (copies q.x.h) q.z).val=q.index.val:=
  q.number

theorem Query.copy_positive (q:Query):0<copies q.x.h:=by
  have cap:=capacity q.x.h q.x.large
  have h:=q.x.large
  omega

theorem Query.packet (q:Query):
    (NativeBarrierCode.packet (arity q.x) 64 (copies q.x.h) q.z.1).val=q.index.val/2^arity q.x:=by
  rw [←q.z_number,NativeBarrierCode.seat_div]

theorem Query.slot (q:Query):q.z.2.val=q.index.val%2^arity q.x:=by
  rw [←q.z_number,NativeBarrierCode.seat_code,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt q.z.2.isLt]

theorem Query.left (q:Query):(NativeBarrierCode.word (arity q.x) 64 q.z.1.1.1).val=
    q.index.val/2^arity q.x/copies q.x.h/64^arity q.x:=by
  rw [←q.packet,NativeBarrierCode.packet_div q.z.1 q.copy_positive,
    NativeBarrierCode.cell_div q.z.1.1 (by decide)]

theorem Query.right (q:Query):(NativeBarrierCode.word (arity q.x) 64 q.z.1.1.2).val=
    (q.index.val/2^arity q.x/copies q.x.h)%64^arity q.x:=by
  rw [←q.packet,NativeBarrierCode.packet_div q.z.1 q.copy_positive,
    NativeBarrierCode.cell_mod q.z.1.1]

theorem Query.fields (q:Query):numbers q.x q.wire=
    ![q.index.val,column q.x (owner q.x q.wire),q.index.val/2^arity q.x,q.index.val%2^arity q.x,
      (NativeBarrierCode.word (arity q.x) 64 (cell q.z).1).val,
      (NativeBarrierCode.word (arity q.x) 64 (cell q.z).2).val,port q.x q.wire]:=by
  dsimp only [numbers]
  change ![(numbered q.x q.wire).val,column q.x (owner q.x q.wire),
    (NativeBarrierCode.packet (arity q.x) 64 (copies q.x.h) q.z.1).val,q.z.2.val,
    (NativeBarrierCode.word (arity q.x) 64 (cell q.z).1).val,
    (NativeBarrierCode.word (arity q.x) 64 (cell q.z).2).val,port q.x q.wire]=_
  rw [q.number,q.packet,q.slot]

end Paper7.NativeBarrierCompact
#print axioms Paper7.NativeBarrierCompact.Query.fields
