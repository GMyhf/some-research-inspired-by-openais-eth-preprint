import Paper7.NativeOriginalSourceProduct
import Paper7.NativeChosenRows
import Paper7.NativeOriginalChoiceVerdict
import Paper7.NativeGuardJet
import Paper7.NativeJetZero

/-! All input slices, original address-bank offsets, live registers,
and finite callee windows are computed from seventeen charged public
parameters. No row value, moment, degree check, or table is supplied. -/
namespace Paper7.NativePacketWeight
open NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat

def powerArgs:Fin 13→Term 17:=![.var 0,.var 1,.var 2,.var 3,.var 4,.var 5,.var 6,.var 7,.var 8,.var 9,.var 10,.var 11,.var 12]
def powerValues (v:Fin 17→ℕ):Fin 13→ℕ:=![v 0,v 1,v 2,v 3,v 4,v 5,v 6,v 7,v 8,v 9,v 10,v 11,v 12]
def sourceT:Term 17:=Family.Window.term powerArgs NativeSourceProduct.inputT
def coefficientsT:Term 17:=Family.Window.term powerArgs NativeSourceProduct.coefficientsT
def exponentsT:Term 17:=
  (Family.Window.term powerArgs NativeSourceProduct.exponentsT).plus
    ((((Term.var 7).times (.var 6)).times (.var 8)).times (.var 11))
def rowsT:Term 17:=sourceT
def flagsT:Term 17:=rowsT.plus ((Term.var 13).times ((Term.var 3).plus (.constant 1)))
def choicesT:Term 17:=flagsT.plus (.var 13)
def payloadT:Term 17:=choicesT.plus ((Term.var 13).times ((Term.var 14).plus (.constant 1)))
def inputT:Term 17:=payloadT.plus (NativeOriginalMatrix.payloadT (.var 0) (.var 1) (.var 2))
def zeroT:Term 17:=inputT.plus (.constant 1)
def accumulatorT:Term 17:=zeroT.plus (.var 0)
def sizeT:Term 17:=NativeJetStore.sizeT (.var 0) (.var 1) ((Term.var 2).plus (.constant 1))
def temporaryT:Term 17:=accumulatorT.plus sizeT
def bufferT:Term 17:=temporaryT.plus sizeT
def baseT:Term 17:=
  (((bufferT.plus sourceT).plus (NativeLocalRow.sourceLengthT (.var 0) (.var 1) (.var 2) (.var 3) (.var 5))).plus
    (NativeOriginalTile.sourceLengthT (.var 0) (.var 1) (.var 2) (.var 3))).plus
      (NativeJetProductCall.lengthT (.var 0) (.var 1) (.var 2))

def rowArgs:Fin 22→Term 17:=![.var 0,.var 1,.var 2,.var 3,.var 16,.var 15,.var 5,.var 8,.var 6,.var 8,
  .var 14,.var 13,choicesT,rowsT,.constant 0,payloadT,flagsT,coefficientsT,accumulatorT,temporaryT,bufferT,baseT]
def verdictArgs:Fin 7→Term 17:=![.var 14,(Term.var 8).times (.var 6),.var 13,choicesT,.var 7,exponentsT,inputT]
def unit:Family 17:=PermissionJetSeedFile.fullT (.var 0) ((Term.var 1).times ((Term.var 2).plus (.constant 1))) zeroT accumulatorT
@[irreducible] def rowProduct:Family 17:=Family.Window.place NativeChosenRows.family rowArgs (.constant 0)
@[irreducible] def sourceProduct:Family 17:=NativeFamilyJetCall.code NativeSourceProduct.machineFamily powerArgs
  (.var 0) (.var 1) (.var 2) sourceT (.constant 0) baseT
  (Family.Window.term powerArgs NativeSourceProduct.accumulatorT) temporaryT
@[irreducible] def multiply:Family 17:=NativeJetProductCall.call (.var 0) (.var 1) (.var 2)
  accumulatorT temporaryT coefficientsT bufferT baseT accumulatorT
@[irreducible] def good:Family 17:=.seq unit (.seq rowProduct (.seq sourceProduct multiply))
@[irreducible] def verdict:Family 17:=Family.Window.place NativeChoiceVerdict.family verdictArgs (.constant 0)
@[irreducible] def program:Family 17:=.seq verdict
  (.seq (zeroTemplate sizeT accumulatorT) (NativeGuardLive.code good inputT (accumulatorT.plus sizeT)))

theorem power_values (v:Fin 17→ℕ):Family.Window.args powerArgs v=powerValues v:=by
  funext i;fin_cases i <;> rfl

theorem source_value (v:Fin 17→ℕ):sourceT.eval v=NativeSourceProduct.inputEnd (powerValues v):=by
  rw [sourceT,Family.Window.term_value,power_values]
  simp only [NativeSourceProduct.inputT,NativeSourceProduct.coefficientsT,NativeSourceProduct.exponentsT,
    NativeSourceProduct.symbolsT,NativeSourceProduct.flagT,Term.plus,Term.times_value,Term.eval,Bin.eval,
    NativeSourceProduct.inputEnd,NativeSourceProduct.sourceEnd,NativeSourceProduct.coefficientsAt,
    NativeSourceProduct.exponentsAt,NativeSourceProduct.symbolsAt,NativeSourceProduct.flagsAt]

theorem result_value (v:Fin 17→ℕ):(Family.Window.term powerArgs NativeSourceProduct.accumulatorT).eval v=
    NativeSourceProduct.accumulator (powerValues v):=by
  rw [Family.Window.term_value,power_values]
  simp only [NativeSourceProduct.accumulatorT,NativeSourceProduct.zeroT,NativeSourceProduct.maskedT,
    NativeSourceProduct.tileT,NativeSourceProduct.inputT,NativeSourceProduct.coefficientsT,
    NativeSourceProduct.exponentsT,NativeSourceProduct.symbolsT,NativeSourceProduct.flagT,
    Term.plus,Term.times_value,Term.eval,Bin.eval,
    NativeSourceProduct.accumulator,NativeSourceProduct.zeroBase,NativeSourceProduct.maskedBase,
    NativeSourceProduct.tileBase,NativeSourceProduct.inputEnd,NativeSourceProduct.sourceEnd,
    NativeSourceProduct.coefficientsAt,NativeSourceProduct.exponentsAt,NativeSourceProduct.symbolsAt,NativeSourceProduct.flagsAt]

#print axioms source_value
#print axioms result_value
end Paper7.NativePacketWeight
