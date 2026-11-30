import Paper7.NormalBarrierSparseWalshCISigned
import Paper7.NativeBinaryMultiplyTemplate
import Paper7.NativeBinarySubtractTemplate
import Paper7.NativeBinaryCompareTemplate

/-! At the local ALU boundary a fixed ordinary tape machine actually
generates and executes every addressed Boolean row. Its input is just
one raw file containing the width and the two packed bit strings. -/
namespace Paper7.NormalBarrier.SparseWalshCI.OpcodeMachine
open BitRows NativeBinary WordSimulation.MultiTape Interpreter Flat CounterCode.Stmt.Emitter

def family (op : BitRows.Op) : Family 1 :=
  let w:Term 1:=.var 0
  let d:Term 1:=(Term.constant 2).times w
  let s:=((accTerm d w w).plus ((Term.constant 4).times w)).plus (.constant 10)
  match op with
  | .add=>addTemplate w (.constant 0) w d s false
  | .sub=>subTemplate w (.constant 0) w d s
  | .mul=>mulTemplate w w (.constant 0) w d s
  | .lt=>lessTemplate w (.constant 0) w d
  | .divrem=>PermissionDivisionPrinter.emitter w (.constant 0) w d
  | .copy=>copyTemplate w (.constant 0) d

theorem rows_eq (op : BitRows.Op) (w : ℕ) :
    (family op).rows (PermissionDivisionMachine.params w)=BitRows.code op w := by
  cases op <;> simp only [family,BitRows.code,add_template,sub_template,mul_template,less_template,PermissionDivisionPrinter.printed,
    copy_template,acc_term,Term.times_value,Term.plus,Term.eval,Bin.eval,PermissionDivisionMachine.params,carry,dest]

def overhead : Fee :=
  .add (RawFamily.totalFee (family .add)) (.add (RawFamily.totalFee (family .sub))
    (.add (RawFamily.totalFee (family .mul)) (.add (RawFamily.totalFee (family .lt))
    (.add (RawFamily.totalFee (family .divrem)) (RawFamily.totalFee (family .copy))))))

theorem in_overhead (op : BitRows.Op) (n : ℕ) : (RawFamily.totalFee (family op)).eval n≤overhead.eval n := by
  cases op <;> change _≤(RawFamily.totalFee (family .add)).eval n+((RawFamily.totalFee (family .sub)).eval n+
    ((RawFamily.totalFee (family .mul)).eval n+((RawFamily.totalFee (family .lt)).eval n+
    ((RawFamily.totalFee (family .divrem)).eval n+(RawFamily.totalFee (family .copy)).eval n)))) <;> omega

theorem fee_mono (F : Fee) : Monotone F.eval := by
  induction F with
  | fixed=>exact monotone_const
  | input=>exact monotone_id
  | add f g hf hg=>exact fun _ _ h=>Nat.add_le_add (hf h) (hg h)
  | mul f g hf hg=>exact fun _ _ h=>Nat.mul_le_mul (hf h) (hg h)

def raw (w x y : ℕ) := RawFamily.file (PermissionDivisionMachine.params w) (PermissionDivisionMachine.data_ w x y)

theorem raw_size (w x y : ℕ) : (raw w x y).length=3*w+1 := by
  simp [raw,RawFamily.file,RawFamily.header,PermissionDivisionMachine.params,PermissionDivisionMachine.data_,BitStream.low_length];omega

theorem physical (op : BitRows.Op) (w x y : ℕ) :
    let f:=raw w x y
    let source:=NativeBinary.memory (PermissionDivisionMachine.data_ w x y)
    ∃t,t≤overhead.eval (3*w+1) ∧
      let R:=WordSimulation.MultiTape.run (RawFamily.machine (family op) (by decide)) (RawFamily.boot (family op) (by decide) f) t
      (∀z,R.tape (RawFamily.memory (family op)) z 0=rows 0 source (BitRows.code op w) z) ∧
      (RawFamily.machine (family op) (by decide)).table.get (WordSimulation.MultiTape.code (WordSimulation.MultiTape.read R))=none := by
  obtain ⟨t,bill,mem,stop⟩:=RawFamily.executed (family op) (by decide) (PermissionDivisionMachine.params w) (PermissionDivisionMachine.data_ w x y)
  refine ⟨t,?_,?_,stop⟩
  · change t≤(RawFamily.totalFee (family op)).eval (raw w x y).length at bill
    rw [raw_size] at bill;exact bill.trans (in_overhead op _)
  · rw [RawFamily.native_memory,rows_eq] at mem
    exact mem

end Paper7.NormalBarrier.SparseWalshCI.OpcodeMachine
#print axioms Paper7.NormalBarrier.SparseWalshCI.OpcodeMachine.physical
