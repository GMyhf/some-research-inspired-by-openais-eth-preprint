import Paper7.NativePacketThreshold
import Paper7.NativeSourceRotation

/-! Public packet data precede every private choice. The program
physically restores the original weight-file order before invoking its
unchanged threshold computation. No computed weight is an input. -/
namespace Paper7.NativePacketPublicSource
open NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat

def inputsT:Term 19:=Family.Window.term NativePacketThreshold.args NativePacketWeight.inputT
def choicesT:Term 19:=Family.Window.term NativePacketThreshold.args NativePacketWeight.choicesT
def choiceSizeT:Term 19:=(Term.var 13).times ((Term.var 14).plus (.constant 1))
def middleT:Term 19:=choicesT.plus choiceSizeT
def payloadT:Term 19:=NativeOriginalMatrix.payloadT (.var 0) (.var 1) (.var 2)
def flagT:Term 19:=NativeSourceRotation.flagT (.var 0) middleT payloadT NativePacketThreshold.flagT
@[irreducible] def family:Family 19:=NativeSourceRotation.program NativePacketThreshold.family
  Term.var (.var 0) middleT payloadT NativePacketThreshold.flagT

theorem identity (v:Fin k→ℕ):Family.Window.args Term.var v=v:=rfl

theorem source (v:Fin 19→ℕ) (pay common picks threshold:List Bool)
    (payLen:pay.length=payloadT.eval v) (commonLen:common.length=choicesT.eval v)
    (pickLen:picks.length=choiceSizeT.eval v) (thresholdLen:threshold.length=v 0):
    rows 0 (NativeBinary.memory ((pay++common)++(picks++threshold))) (family.rows v) (flagT.eval v)=
      rows 0 (NativeBinary.memory (threshold++(common++(picks++pay))))
        (NativePacketThreshold.family.rows v) (NativePacketThreshold.flagT.eval v):=by
  have h:=NativeSourceRotation.value NativePacketThreshold.family Term.var (.var 0) middleT payloadT
    NativePacketThreshold.flagT v threshold (common++picks) pay thresholdLen
    (by simp only [List.length_append,commonLen,pickLen,middleT,Term.plus,Term.eval,Bin.eval]) payLen
  rw [identity] at h
  simpa only [family,flagT,List.append_assoc] using h

#print axioms source
end Paper7.NativePacketPublicSource
