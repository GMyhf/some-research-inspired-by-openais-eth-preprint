import Paper7.NativeBooleanRawEvaluation
import Paper7.NativeBinaryBitwise

/-! One fixed clock for the genuine original-file evaluator, padded
only after its real halt. Its output bit decides the width-one word. -/
namespace Paper7.NativeBoolean.Evaluation
set_option maxRecDepth 12000
set_option maxHeartbeats 1500000
open NativeBinary NativeArithmeticFile WordSimulation WordSimulation.MultiTape FinitePrecision

def oneBit (n : ℕ) (ops : List Op):Description:=⟨n,1,ops⟩
def valueOne (n : ℕ) (ops : List Op) (x : Fin n→Bool):FinitePrecision.Word 1:=
  NativeBoolean.run ops (initial (inputPorts n) x) 0
def outputBit (n : ℕ) (ops : List Op) (x : Fin n→Bool) (t : ℕ):Bool:=
  (MultiTape.run rawEvaluator (rawInput (oneBit n ops) x) t).tape (Handoff.dataLane exporter) 0 0

theorem bit_one (x : FinitePrecision.Word 1) : x.val.testBit 0=decide (x=1):=by
  have low : x.val<2:=ZMod.val_lt x
  apply Bool.eq_iff_iff.mpr
  simp only [Nat.testBit_eq_decide_div_mod_eq,Nat.pow_zero,Nat.div_one,Nat.mod_eq_of_lt low,decide_eq_true_eq]
  exact ZMod.val_eq_one (by decide) x

theorem clocked : ∃C e : ℕ,∀n ops,Valid (base n) ops→∀(x : Fin n→Bool) (N : ℕ),
    (oneBit n ops).write.length≤N → outputBit n ops x (C*(N+1)^e)=decide (valueOne n ops x=1):=by
  obtain ⟨C,e,works⟩:=original_uniform
  refine ⟨C,e,?_⟩
  intro n ops legal x N size
  obtain ⟨t,ht,result_,halt⟩:=works (oneBit n ops) x legal
  have time : t≤C*(N+1)^e:=ht.trans (Nat.mul_le_mul_left C (Nat.pow_le_pow_left (Nat.add_le_add_right size 1) e))
  unfold outputBit
  rw [←Nat.add_sub_of_le time,Sequential.run_add,Sequential.halted_run _ _ halt]
  have first:=(word_at _ 0 1 (valueOne n ops x)).mp result_ (0:Fin 1)
  change (MultiTape.run rawEvaluator (rawInput (oneBit n ops) x) t).tape (Handoff.dataLane exporter) 0 0=(valueOne n ops x).val.testBit 0 at first
  exact first.trans (bit_one _)

#print axioms clocked
end Paper7.NativeBoolean.Evaluation
