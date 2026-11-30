import Paper7.NativeGraphPacketCoordinates
import Paper7.NativeGraphVertexFile

/-! Print each occupied packet number and slot in compact big-endian
representation, then copy both unmodified original row and column
literal bits from this same incidence record. -/
namespace Paper7.NativeGraphWriter
open NativeGraphTable NativeGraphLabels NativeGraphProgram NativeGraphTrial NativePhysicalSlots.Packing NativePhysicalSlots.File NativePhysicalSlots.Stream NativeBinary NativeMoment
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Public PermissionBareRecordRelation PermissionBarePhysicalField

def fieldCode (base lim w:Term k) (f:Field k):Plan k:=select_ f.test (word base.up lim.up w.up index)
theorem field_code (base lim w:Term k) (f:Field k) (v:Fin k→ℕ) (m:ℤ→Bool) (C U x:ℕ)
    (data:Exact f v m C x) (grid:Powers m (base.eval v) (lim.eval v) C)
    (room:x<U) (bw:w.eval v≤U) (width_:w.eval v≤lim.eval v) (xlim:x≤lim.eval v) (fits:x<2^w.eval v):
    text_ U m C (fieldCode base lim w f) v=CircuitEncoding.Code.field (w.eval v) x:=by
  have picked:=selected_ f.test (word base.up lim.up w.up index) U m C x v room (fun j _=>data.2 j)
  apply picked.trans
  have copied:=word_ base.up lim.up w.up index U (extend v x) m C
  simp only [Term.lifted,index_value] at copied
  exact copied grid bw width_ xlim fits

def signAt (vw cw e:Term k):Term k:=((edgeStart (.constant 0) vw cw e).plus vw).plus cw
def edge (P:Ports k) (b u pw a vw cw e:Term k):Plan k:=
  .seq (fieldCode b u pw (packetId P e)) (.seq (fieldCode b u a (seat P e)) (interval (signAt vw cw e) (.constant 2)))

theorem signs (vw cw e:Term k) (v:Fin k→ℕ) (m:ℤ→Bool) (C U:ℕ) (x:Fin E→Fin V) (y:Fin E→Fin B) (Y X:Fin E→Bool)
    (i:Fin E) (vi:vw.eval v=V.size) (ci:cw.eval v=B.size) (ei:e.eval v=i.val)
    (room:(rawEdges x y Y X).length≤C) (data:view m 0 (rawEdges x y Y X).length=rawEdges x y Y X) (two:2≤U):
    text_ U m C (interval (signAt vw cw e) (.constant 2)) v=[Y i,X i]:=by
  let S:=V.size+B.size+2;let pos:=S*i.val+V.size+B.size
  have loc:(signAt vw cw e).eval v=pos:=by
    simp only [signAt,edgeStart,Term.plus,Term.eval,Bin.eval,Term.times_value,vi,ci,ei,Nat.zero_add];rfl
  have size:(rawEdges x y Y X).length=E*S:=raw_size ..
  have hi:S*(i.val+1)≤E*S:=(Nat.mul_le_mul_left S i.isLt).trans_eq (Nat.mul_comm S E)
  have read_:pos+2≤C:=by rw [Nat.mul_succ] at hi;rw [size] at room;unfold pos S at *;omega
  have bit:=edge_fields (endpoints x y) Y X m 0 data i
  have first_:m (pos:ℕ)=Y i:=by simpa only [Nat.zero_add] using bit.2.2.1
  have second:m (pos+1:ℕ)=X i:=by simpa only [Nat.zero_add] using bit.2.2.2
  rw [interval_ _ _ _ _ _ _ two (by rw [loc];exact read_),loc]
  change view m pos 2=[Y i,X i]
  rw [view_ofFn,List.ofFn_succ,List.ofFn_succ,List.ofFn_zero]
  simpa only [Fin.val_zero,Fin.val_succ,Nat.zero_add,Nat.add_zero] using congrArg₂ List.cons first_ (congrArg (fun j=>[j]) second)

theorem edge_code (P:Ports k) (b u pw a_ vw cw e:Term k) (v:Fin k→ℕ) (m:ℤ→Bool) (C U:ℕ) (x:Fin E→Fin V) (y:Fin E→Fin B) (Y X:Fin E→Bool)
    (ready:Ready P v m C a x y) (grid:Powers m (b.eval v) (u.eval v) C) (lim:u.eval v=U)
    (i:Fin E) (ei:e.eval v=i.val) (vi:vw.eval v=V.size) (ci:cw.eval v=B.size) (av:a_.eval v=a)
    (pw_:pw.eval v=(packets (graphTag x y a)).size) (pp:packets (graphTag x y a)<U) (sp:2^a<U)
    (two:2≤U) (room:(rawEdges x y Y X).length≤C) (data:view m 0 (rawEdges x y Y X).length=rawEdges x y Y X):
    text_ U m C (edge P b u pw a_ vw cw e) v=edgeRow (placement (graphTag x y a)) Y X i.val:=by
  let tag:=graphTag x y a;let p:=(placement tag i).1;let s:=(placement tag i).2
  obtain ⟨packet_,seat_⟩:=addresses P e v m C x y ready i ei
  have pid:p.val<U:=p.isLt.trans pp
  have sid:s.val<U:=s.isLt.trans sp
  have width_:pw.eval v≤U:=by rw [pw_];exact (Nat.size_le.mpr Nat.lt_two_pow_self).trans pp.le
  have axis:a_.eval v≤U:=av ▸ (Nat.lt_two_pow_self (n:=a)).le.trans sp.le
  have h:=field_code b u pw (packetId P e) v m C U p.val packet_ grid pid width_ (lim ▸ width_) (lim ▸ pid.le)
    (by rw [pw_];exact p.isLt.trans (Nat.size_le.mp le_rfl))
  have q:=field_code b u a_ (seat P e) v m C U s.val seat_ grid sid axis (lim ▸ axis) (lim ▸ sid.le) (av ▸ s.isLt)
  change _++(_++_)=_;rw [h,q,signs vw cw e v m C U x y Y X i vi ci ei room data two,pw_,av]
  simp only [edgeRow,edgeIndex,bitAt,dif_pos i.isLt,Bool.false_eq_true,if_false,if_true];rfl

end Paper7.NativeGraphWriter
#print axioms Paper7.NativeGraphWriter.edge_code
