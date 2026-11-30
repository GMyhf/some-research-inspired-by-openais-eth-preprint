import Paper7.NativeSourceGroupLoop
import Paper7.NativeSourceProductData
import Paper7.NativeGeometryUnpackLoop
import Paper7.AlgebraPermissionJetRingOne

/-! Compute every finite source, array, accumulator and callee window
address from the thirteen charged public parameters. -/
namespace Paper7.NativeSourceProduct
open NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat

def inputEnd (v:Fin 13→ℕ):ℕ:=sourceEnd (v 0) (v 2) (v 3) (v 5) (v 10) (v 7) (v 6) (v 8) (v 12)
def tileBase (v:Fin 13→ℕ):ℕ:=inputEnd v+v 5*(v 3+1)
def maskedBase (v:Fin 13→ℕ):ℕ:=tileBase v+v 5*(v 4+1)
def zeroBase (v:Fin 13→ℕ):ℕ:=maskedBase v+v 7
def accumulator (v:Fin 13→ℕ):ℕ:=zeroBase v+v 0
def registerSize (v:Fin 13→ℕ):ℕ:=NativeJetStore.size (v 0) (v 1) (v 2+1)
def filteredBase (v:Fin 13→ℕ):ℕ:=accumulator v+registerSize v
def temporary (v:Fin 13→ℕ):ℕ:=filteredBase v+v 5
def bufferBase (v:Fin 13→ℕ):ℕ:=temporary v+registerSize v
def workBase (v:Fin 13→ℕ):ℕ:=bufferBase v+(v 5*(v 3+1)+v 5+(v 2+1)*v 0)+
  (v 7+registerSize v+v 0*(v 2+1))+(registerSize v+registerSize v+v 0*(v 2+1))

def flagT:Term 13:=(Term.var 5).times ((Term.var 3).plus (.constant 1))
def symbolsT:Term 13:=flagT.plus (.var 5)
def exponentsT:Term 13:=symbolsT.plus ((Term.constant 2).times ((Term.var 10).plus (.constant 1)))
def coefficientsT:Term 13:=exponentsT.plus ((((Term.var 7).times (.var 6)).times (.var 8)).times (.var 12))
def inputT:Term 13:=coefficientsT.plus (((Term.var 2).plus (.constant 1)).times (.var 0))
def tileT:Term 13:=inputT.plus ((Term.var 5).times ((Term.var 3).plus (.constant 1)))
def maskedT:Term 13:=tileT.plus ((Term.var 5).times ((Term.var 4).plus (.constant 1)))
def zeroT:Term 13:=maskedT.plus (.var 7)
def accumulatorT:Term 13:=zeroT.plus (.var 0)
def registerT:Term 13:=NativeJetStore.sizeT (.var 0) (.var 1) ((Term.var 2).plus (.constant 1))
def filteredT:Term 13:=accumulatorT.plus registerT
def temporaryT:Term 13:=filteredT.plus (.var 5)
def bufferT:Term 13:=temporaryT.plus registerT
def workT:Term 13:=((bufferT.plus (NativeMomentCall.lengthT (.var 0) (.var 2)
  ((Term.var 3).plus (.constant 1)) (.var 5))).plus
  (NativeJetPowerCall.lengthT (.var 0) (.var 1) (.var 2) (.var 7))).plus
  (NativeJetProductCall.lengthT (.var 0) (.var 1) (.var 2))

def groupParameters:Fin 25→Term 13:=![.var 0,.var 1,.var 2,(Term.var 3).plus (.constant 1),.var 5,
  .var 6,.var 7,.var 4,.var 8,.var 9,.var 10,.var 11,symbolsT,inputT,tileT,flagT,coefficientsT,
  exponentsT,maskedT,accumulatorT,filteredT,temporaryT,bufferT,workT,.var 12]

@[irreducible] def machineFamily:Family 13:=
  .seq (NativeGeometryUnpack.loopT ((Term.var 4).plus (.constant 1)) ((Term.var 3).minus (.var 4))
    (.constant 0) inputT tileT (.var 5))
    (.seq (PermissionJetSeedFile.fullT (.var 0) ((Term.var 1).times ((Term.var 2).plus (.constant 1))) zeroT accumulatorT)
      (Family.Window.place groupFamily groupParameters (.constant 0)))

theorem arguments (v:Fin 13→ℕ):Family.Window.args groupParameters v=
    ![v 0,v 1,v 2,v 3+1,v 5,v 6,v 7,v 4,v 8,v 9,v 10,v 11,symbolsAt (v 3) (v 5),inputEnd v,
      tileBase v,flagsAt (v 3) (v 5),coefficientsAt (v 3) (v 5) (v 10) (v 7) (v 6) (v 8) (v 12),
      exponentsAt (v 3) (v 5) (v 10),maskedBase v,accumulator v,filteredBase v,temporary v,bufferBase v,workBase v,v 12]:=by
  funext i
  fin_cases i <;>
    simp only [Family.Window.args,groupParameters,Matrix.cons_val_zero',Matrix.cons_val_succ',
      symbolsT,inputT,tileT,flagT,coefficientsT,exponentsT,maskedT,accumulatorT,filteredT,temporaryT,bufferT,workT,
      zeroT,registerT,NativeMomentCall.length_value,NativeJetPowerCall.length_value,NativeJetProductCall.length_value,
      NativeJetStore.sizeT,Term.plus,Term.times_value,Term.eval,Bin.eval,
      inputEnd,tileBase,flagsAt,symbolsAt,coefficientsAt,exponentsAt,sourceEnd,maskedBase,accumulator,
      filteredBase,temporary,bufferBase,workBase,zeroBase,registerSize,NativeJetStore.size]

theorem machine_rows (v:Fin 13→ℕ):machineFamily.rows v=
    NativeGeometryUnpack.loopRows (v 4+1) (v 3-v 4) 0 (inputEnd v) (tileBase v) (v 5)++
      (PermissionJetSeedFile.full (v 0) (v 1*(v 2+1)) (zeroBase v) (accumulator v)++
        groupFamily.rows (Family.Window.args groupParameters v)):=by
  rw [machineFamily]
  simp only [Family.rows,NativeGeometryUnpack.loop_printed,PermissionJetSeedFile.printed,NativeFamilyCompose.zero_rows,
    inputT,coefficientsT,exponentsT,symbolsT,flagT,tileT,zeroT,maskedT,accumulatorT,
    Term.plus,Term.minus,Term.times_value,Term.eval,Bin.eval,
    inputEnd,sourceEnd,coefficientsAt,exponentsAt,symbolsAt,flagsAt,tileBase,zeroBase,maskedBase,accumulator]

#print axioms machine_rows
end Paper7.NativeSourceProduct
