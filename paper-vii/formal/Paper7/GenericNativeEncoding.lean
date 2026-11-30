import Paper7.GenericNativePaid
import Paper7.GenericNativeBlocks

/-! Public binary representations connect the primitive signature to
the charged ordinary evaluator. Both directions of the truth encoding
are real file programs. Injectivity alone is used only for two public
truth constants, whose complete encodings are physically compared. -/
noncomputable section
namespace Paper7.GenericNative.Encoding
open NativeDfsControl NativeDfsControl.Files NativeValueOracle
open NormalBarrier.QuotientRecovery
attribute [local irreducible] Prints Computes

structure Call (S : Signature) where
  op : S.Op
  args : Fin (S.arity op) → S.Value
  certificate : Word

def descriptor {S : Signature} (opcode : S.Op → Word) (encode : S.Value → Word) (c : Call S) :=
  pair (opcode c.op) (pair (FoldFiles.frames (List.ofFn (fun j=>encode (c.args j)))) c.certificate)

structure Paid (S : Signature) where
  opcode : S.Op → Word
  encode : S.Value → Word
  faithful : Function.Injective encode
  checked : Call S → Bool
  sound : ∀c,checked c=true→S.legal c.op c.args
  check_machine : Prints (descriptor opcode encode) (fun c=>[checked c])
  evaluate_machine : Prints (descriptor opcode encode) (fun c=>
    if checked c then true::encode (S.eval c.op c.args) else [false])

def Paid.primitives {S : Signature} (P : Paid S) : Primitives where
  Ty:=Unit
  Value:=fun _=>S.Value
  Call:=Encoding.Call S
  outputType:=fun _=>()
  descriptor:=descriptor P.opcode P.encode
  encode:=fun _=>P.encode
  legal:=fun c=>S.legal c.op c.args
  checked:=P.checked
  sound:=P.sound
  value:=fun c=>S.eval c.op c.args
  check_machine:=P.check_machine
  eval_machine:=P.evaluate_machine

theorem actual_operation {S : Signature} (P : Paid S) (c : Call S) (valid : P.checked c=true) :
    S.legal c.op c.args ∧ P.primitives.reply c=true::P.encode (S.eval c.op c.args) :=
  checked_reply P.primitives c valid

theorem truth_input {S : Signature} (T : Truth S) (encode : S.Value → Word) :
    Prints (fun b : Bool=>[b]) (fun b=>encode (T.bit b)) := by
  have choose_:=NativeDfsLeaf.MaskFile.choose (copy (fun b : Bool=>[b]))
    (constant _ (encode (T.bit true))) (constant _ (encode (T.bit false)))
  exact choose_.congr (fun b=>by cases b <;>rfl)

theorem truth_output {S : Signature} (T : Truth S) (encode : S.Value → Word)
    (faithful : Function.Injective encode) :
    Prints (fun b : Bool=>encode (T.bit b)) (fun b=>[b]) := by
  let src:=fun b : Bool=>encode (T.bit b)
  have query:Prints src (fun b=>pair (encode (T.bit b)) (encode (T.bit true))) :=
    (copy src).both (constant src (encode (T.bit true)))
  have flag:=query.then_ (WordCompare.equal.reindex (fun b=>(encode (T.bit b),encode (T.bit true))))
  apply flag.congr
  intro b
  have e : encode (T.bit b)=encode (T.bit true) ↔ b=true :=
    ⟨fun h=>T.separated (faithful h),fun h=>congrArg (encode ∘ T.bit) h⟩
  cases b <;>simp_all

#print axioms actual_operation
#print axioms truth_input
#print axioms truth_output
end Paper7.GenericNative.Encoding
