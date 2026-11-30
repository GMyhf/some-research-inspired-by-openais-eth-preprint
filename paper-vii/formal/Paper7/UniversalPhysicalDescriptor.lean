import Paper7.UniversalPhysicalPins
import Paper7.FinitePrecisionUniversalTape
import Paper7.FinitePrecisionIndexedPrograms

/-! Read a row of the original padded verifier by scanning its explicit
program spine. The selected opcode is produced by the verified binary
multiplier and ripples, reversed, and read at the requested column. -/
namespace Paper7.UniversalPhysical
open SharedCircuit BitStream UniversalCodec

structure RowRead where
  tape : Tape
  visits : ℕ
  columns : ℕ
  tests : ℕ

def readRow (s : ℕ) : {n : ℕ} → Program (BoolGate (Fin s)) n → ℕ → RowRead
  | _,.empty,_ => ⟨low (width s) 0 [],1,0,0⟩
  | n+1,.push p g,i =>
    if i=n then
      let t:=UniversalGenerator.tapeNumber s (ofGate g)
      ⟨t.tape.reverse,1,t.columns,t.tests⟩
    else let r:=readRow s p i; {r with visits:=r.visits+1}

theorem zero_low (q : ℕ) : low q 0 []=List.replicate q false := by
  induction q with
  | zero=>rfl
  | succ q ih=>simp [low,ih,List.replicate_succ]

theorem row_tape (s n : ℕ) (p : Program (BoolGate (Fin s)) n) (hn:n≤s) (i:ℕ) :
    (readRow s p i).tape=List.ofFn (UniversalSemantics.rows p i) := by
  induction p with
  | empty=>simp [readRow,UniversalSemantics.rows,zero_low]
  | @push n p g ih=>
    by_cases h:i=n
    · simp only [readRow,UniversalSemantics.rows,if_pos h]
      rw [(UniversalGenerator.taped s n (ofGate g)).1]
      exact UniversalGenerator.big_list _ _ ((number_bound (by omega) _).trans_le (Nat.le_pow_clog (by decide) _))
    · simp only [readRow,UniversalSemantics.rows,if_neg h]
      exact ih (by omega)

theorem row_work (s n : ℕ) (p : Program (BoolGate (Fin s)) n) (i:ℕ) :
    (readRow s p i).visits≤n+1 ∧
    (readRow s p i).columns≤2*width s*width s+3*width s ∧
    (readRow s p i).tests≤width s := by
  induction p with
  | empty=>simp [readRow]
  | @push n p g ih=>
    by_cases h:i=n
    · simp only [readRow,if_pos h]
      exact ⟨by omega,(UniversalGenerator.taped s n (ofGate g)).2⟩
    · simp only [readRow,if_neg h]
      exact ⟨by omega,ih.2⟩

namespace Source
def readDescriptor (p:Source) (i:Fin (p.size+1)) : RowRead :=
  if i.val=p.size then ⟨(low (width p.size) p.output'.val []).reverse,1,0,0⟩
  else readRow p.size p.padded i.val

theorem descriptor_tape (p:Source) (i:Fin (p.size+1)) :
    (p.readDescriptor i).tape=List.ofFn (fun j=>p.descriptor (i,j)) := by
  unfold readDescriptor descriptor UniversalOutput.description
  by_cases h:i.val=p.size
  · simp only [if_pos h]
    exact UniversalGenerator.big_list _ _ (UniversalOutput.index_bound p.output')
  · simp only [if_neg h]
    exact row_tape _ _ _ le_rfl _

def descriptorBit (p:Source) (j:Fin (p.size+1)×Fin (width p.size)) : Bool :=
  ((p.readDescriptor j.1).tape[j.2.val]?).getD false

theorem descriptor_bit (p:Source) (j:Fin (p.size+1)×Fin (width p.size)) :
    p.descriptorBit j=p.descriptor j := by
  simp [descriptorBit,descriptor_tape,j.2.isLt]

theorem descriptor_work (p:Source) (i:Fin (p.size+1)) :
    (p.readDescriptor i).visits≤p.size+1 ∧
    (p.readDescriptor i).columns≤2*width p.size*width p.size+3*width p.size ∧
    (p.readDescriptor i).tests≤width p.size ∧
    (p.readDescriptor i).tape.length=width p.size := by
  have len:(p.readDescriptor i).tape.length=width p.size:=by rw [descriptor_tape,List.length_ofFn]
  by_cases h:i.val=p.size
  · simp only [readDescriptor,if_pos h]
    exact ⟨by omega,Nat.zero_le _,Nat.zero_le _,by simpa [readDescriptor,h] using len⟩
  · simp only [readDescriptor,if_neg h] at len ⊢
    exact ⟨(row_work _ _ _ _).1,(row_work _ _ _ _).2.1,(row_work _ _ _ _).2.2,len⟩

def actualPin (p:Source) (z:UniversalExecution.Input p.size×Bool) : (Fin p.inputs×Bool)⊕Bool :=
  match z.1 with
  | .inl j=>.inr (z.2==p.descriptorBit j)
  | .inr j=>if h:j.val<p.inputs then .inl (⟨j.val,h⟩,z.2) else .inr (!z.2)

theorem actual_pin (p:Source) (z:UniversalExecution.Input p.size×Bool) : p.actualPin z=p.pin z := by
  cases z with
  | mk a b=>cases a <;> simp [actualPin,pin,descriptor_bit]

/-- Per-query certificate, including a sequential lookup of the selected
descriptor bit. Each ripple column has a fixed Boolean implementation;
the source indices and all arithmetic operands have at most width(s) bits. -/
def pinWork (p:Source) (z:UniversalExecution.Input p.size×Bool) : ℕ :=
  match z.1 with
  | .inl j=>let r:=p.readDescriptor j.1
    r.visits+20*r.columns+10*r.tests+10*r.tape.length+10
  | .inr _=>10*(width p.size+1)

theorem pin_work (p:Source) (z:UniversalExecution.Input p.size×Bool) :
    p.pinWork z≤p.size+40*(width p.size)^2+80*width p.size+11 := by
  cases z with
  | mk a b=>
    cases a with
    | inl j=>
      have h:=p.descriptor_work j.1
      change _+20*_+10*_+10*_+10≤_
      nlinarith
    | inr j=>change 10*(width p.size+1)≤_;nlinarith
end Source
end Paper7.UniversalPhysical
#print axioms Paper7.UniversalPhysical.Source.actual_pin
#print axioms Paper7.UniversalPhysical.Source.pin_work
