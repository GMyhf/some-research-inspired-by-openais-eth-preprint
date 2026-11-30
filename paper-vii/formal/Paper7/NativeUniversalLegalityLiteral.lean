import Paper7.NativeUniversalLegalityCertificates
import Paper7.NativeUniversalLegalityTrace
import Paper7.NativeDfsFileArguments

/-! Reuse the given shared arithmetic records at two bits. Squaring the
last value modulo four canonically produces the integer literal 0 or 1.
The final typed exact /2 is therefore legal on the box exactly for UNSAT.
The reduction prints the original wire records and actual two tail opcodes. -/
namespace Paper7.NativeRecognition
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open NativeBoolean FinitePrecision
open NativeDfsControl.Files

def core (D : Description) (x : Fin D.inputs→Bool) : FinitePrecision.Word 2 :=
  NativeBoolean.run D.body (NativeBoolean.initial (inputPorts D.inputs) x) 0

theorem modular_execution {R T : Type} [Ring R] [Ring T] (h : R→+*T) (ops : List Op) (s : ℕ→R) :
    h ∘ NativeBoolean.run ops s=NativeBoolean.run ops (h ∘ s) := by
  induction ops generalizing s with
  | nil=>rfl
  | cons a ops ih=>
    change h ∘ NativeBoolean.run ops (NativeBoolean.step s a)=NativeBoolean.run ops (NativeBoolean.step (h ∘ s) a)
    rw [ih]
    apply congrArg (NativeBoolean.run ops)
    funext j
    cases j with
    | succ j=>rfl
    | zero=>cases a with
      | constant b=>cases b <;> simp [NativeBoolean.step,Op.value,bit]
      | add i j=>exact h.map_add .. 
      | sub i j=>exact h.map_sub .. 
      | mul i j=>exact h.map_mul ..

theorem core_low (D : Description) (x : Fin D.inputs→Bool) :
    narrow (by decide : 1≤2) (core D x)=bit (CountCompiler.BooleanDAG.eval D.inputs D.body x) := by
  let h := narrow (by decide : 1≤2)
  have init : (h ∘ NativeBoolean.initial (inputPorts D.inputs) x)=
      (fun i => bit (R:=FinitePrecision.Word 1) (CountCompiler.BooleanDAG.inputs D.inputs x i)) := by
    funext i
    simp only [Function.comp_apply,NativeBoolean.initial,CountCompiler.BooleanDAG.inputs]
    cases (inputPorts D.inputs)[i/18]? with
    | none=>exact h.map_zero
    | some j=>cases b : x j <;> simp [b,bit]
  have nat_ := congrFun (modular_execution h D.body (NativeBoolean.initial (inputPorts D.inputs) x)) 0
  rw [init,CountCompiler.BooleanDAG.executed] at nat_
  exact nat_

theorem idempotent_literal (z : FinitePrecision.Word 2) (b : Bool)
    (value : narrow (by decide : 1≤2) z=bit b) : z*z=bit b := by
  fin_cases z <;> cases b <;> revert value <;> decide

inductive TailOp | square | half deriving DecidableEq

def tailBytes : TailOp→List Bool | .square=>[false] | .half=>[true]

abbrev Value := FinitePrecision.Word 2 ⊕ FinitePrecision.Word 1

def tailStep : TailOp→Value→Option Value
  | .square,.inl z=>some (.inl (z*z))
  | .half,.inl z=>if 2∣z.val then some (.inr (publicShift 1 1 z)) else none
  | _,.inr _=>none

structure LiteralProgram where
  arithmetic : Description
  tail : List TailOp

def LiteralProgram.file (P : LiteralProgram) : List Bool :=
  NativeDfsControl.Files.pair (CircuitFile P.arithmetic) (P.tail.flatMap tailBytes)

def LiteralProgram.good (P : LiteralProgram) :=
  onBox tailStep P.tail (fun x=>Sum.inl (core P.arithmetic x)) (fun _=>true)

def checkHalf (D : Description) : LiteralProgram := ⟨D,[.square,.half]⟩

theorem arithmetic_literal (D : Description) (x : Fin D.inputs→Bool) :
    scan tailStep (checkHalf D).tail (.inl (core D x)) 1=
      .live (.inl (bit (CountCompiler.BooleanDAG.eval D.inputs D.body x))) := by
  simpa only [checkHalf,scan,advance,List.getElem?_cons_zero,tailStep,Checked.live.injEq,Sum.inl.injEq] using
    idempotent_literal _ _ (core_low D x)

theorem final_half (D : Description) (x : Fin D.inputs→Bool) :
    failed (scan tailStep (checkHalf D).tail (.inl (core D x)) 2)=
      CountCompiler.BooleanDAG.eval D.inputs D.body x := by
  change failed (advance tailStep (some TailOp.half) 1
    (scan tailStep (checkHalf D).tail (.inl (core D x)) 1))=_
  rw [arithmetic_literal]
  cases h : CountCompiler.BooleanDAG.eval D.inputs D.body x <;> decide

theorem legal_exactly (D : Description) : (checkHalf D).good ↔ unsat D := by
  change (∀x : Fin D.inputs→Bool,true=true → failed (scan tailStep (checkHalf D).tail (.inl (core D x)) 2)=false) ↔ _
  simp only [final_half,true_implies,unsat]

theorem print_reduction : Prints CircuitFile (LiteralProgram.file ∘ checkHalf) :=
  (copy CircuitFile).both (constant CircuitFile [false,true])

theorem whole_box_hard : Hard LiteralProgram.file LiteralProgram.good :=
  unsat_hard _ _ checkHalf print_reduction (fun D _ _=>legal_exactly D)

end Paper7.NativeRecognition
