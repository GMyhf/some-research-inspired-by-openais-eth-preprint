import Paper7.CircuitLanguageExactWidthTagLayout
import Paper7.CircuitLanguageExactWidthCompactDAG
import Paper7.CircuitOracleWitnessAddressRead

namespace Paper7.CircuitLanguages.Preparation.CountCompiler.OrdinaryFile
open WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree Relativized ResidueHeaders QuerySegments CompactMemory CircuitEncoding.Code

def packet (tag : Bool) (c : CircuitEncoding.Circuit (Fin w)):Word:=
  let B:=CircuitEncoding.Code.width w c.gates
  text tag (header_ B w c.gates) (rowList B c.table) (field B (address c.output))

theorem transit (B : ℕ) (p : SharedCircuit.Program (CircuitEncoding.Op (Fin w)) g):
    (rowList B p).flatMap (decorate true)=Gates.File.records B (addTags p):=by
  induction p with
  | empty=>rfl
  | push p op ih=>simp only [rowList,List.flatMap_cons,addTags,Gates.File.records,Gates.File.gate,decorate,if_true,ih]

theorem plain (c : CircuitEncoding.Circuit (Fin w)):packet false c=CircuitEncoding.Code.write c:=by
  simp only [packet,text,header_,flattened,CircuitEncoding.Code.write,Fields.unary,List.append_assoc]
theorem tagged (c : CircuitEncoding.Circuit (Fin w)):packet true c=Gates.File.write (embed c):=by
  simp only [packet,text,header_,transit,Gates.File.write,embed,List.append_assoc]

def total (tag : Bool) (b g : Term k):=(((b.times (.constant 4)).plus (.constant 1)).plus (g.times (pitch tag b)))
def shape (tag : Bool) (N b g : Term k):Formula k:=.branch N (total tag b g) (.fixed true) (.fixed false)
def locate (tag : Bool) (N : Term k) (f : Formula (k+2)):Formula k:=
  pick N (header (.constant 0) (last k)) (pick N.up (shape tag N.up.up (last k).up (last (k+1))) f)
def localSlot (tag : Bool) (N i j : Term k):=WitnessRows.closed (plan tag N.up.up (last k).up (last (k+1))) i.up.up j.up.up
def slot (tag : Bool) (N i j : Term k):CompactOutput.Slot k:=
  ⟨locate tag N (localSlot tag N i j).mask,locate tag N (localSlot tag N i j).data⟩

theorem size_packet (tag : Bool) (c : CircuitEncoding.Circuit (Fin w)):
    let B:=CircuitEncoding.Code.width w c.gates;(packet tag c).length=4*B+1+c.gates*(tag.toNat+(6+2*B)):=by
  simp only [packet,text,List.length_append,field_length,header_length,uniform_length _ _ tag (bytes_length _ _),rows_length]
  omega
theorem leading (tag : Bool) (c : CircuitEncoding.Circuit (Fin w)):Header (Streaming.sym false (packet tag c)) 0 (CircuitEncoding.Code.width w c.gates):=by
  let B:=CircuitEncoding.Code.width w c.gates
  let rest:=field B w++(field B c.gates++((rowList B c.table).flatMap (decorate tag)++field B (address c.output)))
  have ans:=WitnessShape.header_key [] rest B
  simpa only [packet,text,header_,B,rest,List.nil_append,List.length_nil,List.append_assoc] using ans

theorem found (tag : Bool) (N : Term k) (f : Formula (k+2)) (c : CircuitEncoding.Circuit (Fin w)) (v : Fin k→ℕ)
    (sz:N.eval v=(packet tag c).length):
    (locate tag N f).value v (Streaming.sym false (packet tag c))=f.value (extend (extend v (CircuitEncoding.Code.width w c.gates)) c.gates) (Streaming.sym false (packet tag c)):=by
  let B:=CircuitEncoding.Code.width w c.gates
  let G:=c.gates
  let R:=tag.toNat+(6+2*B)
  let raw:=Streaming.sym false (packet tag c)
  let V:=extend v B
  have size_:N.eval v=4*B+1+G*R:=sz.trans (size_packet tag c)
  have positive:0<R:=by unfold R;omega
  have small:G≤G*R:=Nat.le_mul_of_pos_right _ positive
  have h:=leading tag c
  have one (j : ℕ) (_:j≤N.eval v):(header (.constant 0) (last k)).value (extend v j) raw=true↔j=B:=by
    rw [header_iff,last_at];exact ⟨fun t=>WitnessShape.unique t h,fun eq=>eq ▸ h⟩
  have two (j : ℕ) (_:j≤N.up.eval V):(shape tag N.up.up (last k).up (last (k+1))).value (extend V j) raw=true↔j=G:=by
    simp only [shape,UniformTableau.branch_value,total,pitch,width_,Term.plus,Term.eval,Bin.eval,Term.times_value,Term.lifted,V,last_at]
    have ordering:4*B+1+G*R=B*4+1+j*(tag.toNat+(6+B*2)) ↔ j=G:=by
      rw [Nat.mul_comm B 4,Nat.mul_comm B 2]
      change _+G*R=_+j*R↔_
      rw [Nat.add_left_cancel_iff,Nat.mul_left_inj (by omega:R≠0)]
      exact eq_comm
    rw [size_];split_ifs with yes
    · exact ⟨fun _=>ordering.mp yes,fun _=>rfl⟩
    · exact ⟨fun no=>Bool.noConfusion no,fun eq=>False.elim (yes (ordering.mpr eq))⟩
  rw [locate,pick_value _ _ _ _ _ _ (by omega) one,pick_value _ _ _ _ _ _ (by rw [Term.lifted];omega) two]

end Paper7.CircuitLanguages.Preparation.CountCompiler.OrdinaryFile
#print axioms Paper7.CircuitLanguages.Preparation.CountCompiler.OrdinaryFile.found
