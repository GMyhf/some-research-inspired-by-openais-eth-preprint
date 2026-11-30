import Paper7.PrecisionTransportScaledWords
import Paper7.AlgebraPermissionDivisionSignedMachine

/-! Every divisibility test for a public pole reads the remainder of
the actual ordinary restoring divider. Both final signed exact
quotients are read from its sign and magnitude output records. File
sizes and elapsed times are charged at the precision of the operands. -/
noncomputable section
namespace Paper7.NativeRow.PublicFile.Divisions
open NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter
open scoped Classical
def sourceN (w x y:ℕ):=RawFamily.file (PermissionDivisionMachine.params w) (PermissionDivisionMachine.data_ w x y)
def sourceZ (w:ℕ) (x y:ℤ):=RawFamily.file (fun _:Fin 1=>w) (PermissionDivisionSignedRows.data_ w x y)
theorem sizes (w x y:ℕ) (a b:ℤ):
    (sourceN w x y).length=3*w+1 ∧ (sourceZ w a b).length=3*w+3:=by
  simp only [sourceN,sourceZ,PermissionDivisionMachine.params,PermissionDivisionMachine.data_,PermissionDivisionSignedRows.data_,
    RawFamily.file,RawFamily.header,List.length_append,List.length_replicate,List.length_cons,List.length_nil,List.length_map,BitStream.low_length]
  constructor <;>omega
def remAt (w x y t:ℕ) (value:ℕ):Prop:=
  let F:=PermissionDivisionMachine.family;let s:=run (RawFamily.machine F (by decide)) (RawFamily.boot F (by decide) (sourceN w x y)) t
  view (fun j=>s.tape (RawFamily.memory F) j 0) (PermissionDivisionSweep.rslot w (2*w) w) w=BitStream.low w value []
def quotientAt (w:ℕ) (x y:ℤ) (t:ℕ) (value:ℤ):Prop:=
  let F:=PermissionDivisionSignedRows.family;let s:=run (RawFamily.machine F (by decide)) (RawFamily.boot F (by decide) (sourceZ w x y)) t
  let mem:=fun j=>s.tape (RawFamily.memory F) j 0
  view mem (PermissionDivisionSignedRows.result w) w=BitStream.low w value.natAbs [] ∧
    mem (PermissionDivisionSignedRows.sign w)=PermissionDivisionSign.neg value
theorem remainders:∃C e:ℕ,∀W z:ℕ,z<2^W→∀j:Fin (W+1),
    ∃t≤C*(3*(W+1)+2)^e,remAt (W+1) z (2^j.val) t (z%2^j.val):=by
  obtain ⟨C,e,exec_⟩:=PermissionDivisionMachine.physical
  refine ⟨C,e,?_⟩;intro W z fit j
  have pow_:2^j.val<2^(W+1):=Nat.pow_lt_pow_right (by decide) j.isLt
  obtain ⟨t,ht,run_⟩:=exec_ (W+1) z (2^j.val) (Nat.two_pow_pos _) (fit.trans (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _))) pow_
  have len:=(sizes (W+1) z (2^j.val) 0 0).1;change t≤C*((sourceN (W+1) z (2^j.val)).length+1)^e at ht
  rw [len] at ht;exact ⟨t,ht,run_.2.2.1⟩
theorem quotients:∃C e:ℕ,∀W A:ℕ,∀x y:ℤ,y≠0→x.natAbs<2^W→y.natAbs<2^W→evaluatedPole W x y≤A→
    let d:=divisor W y;let v:=normalized W A x y;let w:=A+W+1
    ∃s t:ℕ,s+t≤2*(C*(3*w+4)^e) ∧ quotientAt w (2^A*x) d s v.1 ∧ quotientAt w y d t v.2:=by
  obtain ⟨C,e,exec_⟩:=PermissionDivisionSignedMachine.physical
  refine ⟨C,e,?_⟩;intro W A x y ny xs ys cut d v w
  obtain ⟨nz,hx,hy,_⟩:=facts W A x y ny xs ys cut
  have xd:d∣2^A*x:=⟨v.1,by rw [←hx,mul_comm]⟩
  have yd:d∣y:=⟨v.2,by rw [←hy,mul_comm]⟩
  have xy:(2^A*x).natAbs<2^w:=by
    rw [Int.natAbs_mul,Int.natAbs_pow];change 2^A*x.natAbs<2^(A+W+1)
    rw [pow_succ,pow_add];have h:=Nat.mul_lt_mul_of_pos_left xs (Nat.two_pow_pos A);omega
  have yy:y.natAbs<2^w:=ys.trans_le (Nat.pow_le_pow_right (by decide) (show W≤w by dsimp [w];omega))
  have dd:d.natAbs<2^w:=by
    have dv:d.natAbs∣y.natAbs:=by obtain ⟨k,h⟩:=yd;exact ⟨k.natAbs,by rw [h,Int.natAbs_mul]⟩
    exact (Nat.le_of_dvd (Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr ny)) dv).trans_lt yy
  obtain ⟨s,hs,er⟩:=exec_ w (2^A*x) d nz xd xy dd
  obtain ⟨t,ht,el⟩:=exec_ w y d nz yd yy dd
  change s≤C*((sourceZ w (2^A*x) d).length+1)^e at hs;rw [(sizes w 0 0 _ _).2] at hs
  change t≤C*((sourceZ w y d).length+1)^e at ht;rw [(sizes w 0 0 _ _).2] at ht
  rw [show 3*w+3+1=3*w+4 from by omega] at hs ht
  exact ⟨s,t,(Nat.add_le_add hs ht).trans_eq (two_mul _).symm,⟨er.2.1,er.2.2.1⟩,⟨el.2.1,el.2.2.1⟩⟩
end Paper7.NativeRow.PublicFile.Divisions
#print axioms Paper7.NativeRow.PublicFile.Divisions.remainders
#print axioms Paper7.NativeRow.PublicFile.Divisions.quotients
