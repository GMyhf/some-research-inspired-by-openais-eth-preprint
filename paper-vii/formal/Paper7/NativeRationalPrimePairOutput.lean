import Paper7.NativeRationalPrimePair
import Paper7.NativePositiveOutput

namespace Paper7.NativeRationalPrimePair
open NativeBinary NativeRationalPrimeStar WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat

def outputAt (L:Term h):Term h:=(numeratorAt L).plus (width L)
def denominatorOutputAt (L:Term h):Term h:=(outputAt L).plus ((width L).plus (.constant 1))
def outputLength (L:Term h):Term h:=(Term.constant 2).times ((width L).plus (.constant 1))
def outputProgram (L:Term h):Family h:=
  .seq (program L) (.seq (NativePositiveOutput.family (width L) (numeratorAt L) (outputAt L))
    (NativePositiveOutput.family (width L) (denominatorAt L) (denominatorOutputAt L)))
def pairBits (L N:ℕ):List Bool:=
  (false::(BitStream.low (L+1) (localNumerator N) []).reverse)++
    (false::(BitStream.low (L+1) (localDenominator N) []).reverse)

theorem output (L:Term h) (v:Fin h→ℕ) (m:ℤ→Bool) (N:ℕ) (size:N<2^L.eval v)
    (raw:view m 0 (L.eval v)=(BitStream.low (L.eval v) N []).reverse):
    view (rows 0 m ((outputProgram L).rows v)) ((outputAt L).eval v) ((outputLength L).eval v)=
      pairBits (L.eval v) N:=by
  have ov:(outputAt L).eval v=(numeratorAt L).eval v+(width L).eval v:=rfl
  have dv:(denominatorOutputAt L).eval v=(outputAt L).eval v+((width L).eval v+1):=rfl
  have len:(outputLength L).eval v=((width L).eval v+1)+((width L).eval v+1):=by
    change 2*((width L).eval v+1)=_
    omega
  have before:(denominatorAt L).eval v+(width L).eval v≤(outputAt L).eval v:=by
    simp only [denominatorAt,numeratorAt,NativePrimePairSelect.denominatorAt,
      NativePrimePairSelect.numeratorAt,outputAt,Term.plus,Term.eval,Bin.eval,Term.times_value]
    omega
  let paired:=rows 0 m ((program L).rows v)
  let first:=rows 0 paired ((NativePositiveOutput.family (width L) (numeratorAt L) (outputAt L)).rows v)
  let out:=rows 0 first ((NativePositiveOutput.family (width L) (denominatorAt L) (denominatorOutputAt L)).rows v)
  have pair:=computed L v m N size raw
  have numerator:=NativePositiveOutput.written (width L) (numeratorAt L) (outputAt L) v paired (localNumerator N)
    (by rw [ov]) pair.2.1
  have den:view first ((denominatorAt L).eval v) ((width L).eval v)=
      BitStream.low ((width L).eval v) (localDenominator N) []:=
    (below_view paired first ((outputAt L).eval v) _ _ numerator.1 before).trans pair.2.2
  have denominator:=NativePositiveOutput.written (width L) (denominatorAt L) (denominatorOutputAt L) v first (localDenominator N)
    (by omega) den
  have num:view out ((outputAt L).eval v) ((width L).eval v+1)=
      false::(BitStream.low ((width L).eval v) (localNumerator N) []).reverse:=
    (below_view first out ((denominatorOutputAt L).eval v) _ _ denominator.1 (by rw [dv])).trans numerator.2
  simp only [outputProgram,Family.rows,rows_append,len]
  change view out ((outputAt L).eval v) (((width L).eval v+1)+((width L).eval v+1))=_
  rw [view_append,←dv,num,denominator.2]
  rfl

end Paper7.NativeRationalPrimePair
#print axioms Paper7.NativeRationalPrimePair.output
