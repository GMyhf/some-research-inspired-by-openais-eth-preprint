import Paper7.NativePrimePairSelect
import Paper7.NativeAKSRetainedWords
import Paper7.NativePrimeAddressCodec

namespace Paper7.NativeRationalPrimePair
open NativeBinary NativeAKSMachine NativeRationalPrimeStar WordSimulation.MultiTape
  CounterCode.Stmt.Emitter Interpreter Flat

def width (L:Term h):Term h:=L.plus (.constant 1)
def start (L:Term h):Term h:=(NativeAKSBinaryInput.outputT L).plus (.constant 1)
def numeratorAt (L:Term h):Term h:=NativePrimePairSelect.numeratorAt (width L) (start L)
def denominatorAt (L:Term h):Term h:=NativePrimePairSelect.denominatorAt (width L) (start L)
def program (L:Term h):Family h:=
  .seq (NativeAKSBinaryInput.program L)
    (NativePrimePairSelect.program (width L) L (NativeAKSBinaryInput.outputT L) (start L))

theorem computed (L:Term h) (v:Fin h→ℕ) (m:ℤ→Bool) (N:ℕ) (size:N<2^L.eval v)
    (raw:view m 0 (L.eval v)=(BitStream.low (L.eval v) N []).reverse):
    let out:=rows 0 m ((program L).rows v)
    (∀i:ℕ,i<L.eval v → out i=m i) ∧
      view out ((numeratorAt L).eval v) ((width L).eval v)=
        BitStream.low ((width L).eval v) (localNumerator N) [] ∧
      view out ((denominatorAt L).eval v) ((width L).eval v)=
        BitStream.low ((width L).eval v) (localDenominator N) []:=by
  have wv:(width L).eval v=L.eval v+1:=rfl
  have sv:(start L).eval v=L.eval v+(widthT L).eval v+1:=rfl
  have ov:(NativeAKSBinaryInput.outputT L).eval v=L.eval v+(widthT L).eval v:=rfl
  have wide:(width L).eval v≤(widthT L).eval v:=by
    have b:=(width_bounds L v).2.2.2.1
    omega
  let tested:=rows 0 m ((NativeAKSBinaryInput.program L).rows v)
  have run_:=NativeAKSBinaryInput.data_checked L v m N size raw
  have flag:tested ((NativeAKSBinaryInput.outputT L).eval v)=decide N.Prime:=run_.2.1
  have word:view tested (L.eval v) ((width L).eval v)=BitStream.low ((width L).eval v) N []:=
    NativeAKSBinaryInput.short_word _ _ _ _ tested wide run_.2.2
  have chosen:=NativePrimePairSelect.selected (width L) L (NativeAKSBinaryInput.outputT L) (start L) v tested N
    (by omega) (by omega) word
  simp only [flag,decide_eq_true_eq] at chosen
  simp only [program,Family.rows,rows_append]
  refine ⟨fun i hi=>(chosen.1 i (by omega)).trans (run_.1 i hi),chosen.2.2,chosen.2.1⟩

theorem height (L N:ℕ) (size:N<2^L):
    localNumerator N<2^(L+1) ∧ localDenominator N<2^(L+1):=by
  have one:1<2^(L+1):=by
    calc 1<2:=(by decide)
         _≤2^(L+1):=by
           have b:(2:ℕ)^1≤2^(L+1):=Nat.pow_le_pow_right (by decide) (by omega)
           exact b
  by_cases prime:N.Prime
  · simp only [localNumerator,localDenominator,prime,↓reduceIte]
    exact ⟨one,size.trans_le (Nat.pow_le_pow_right (by decide) (by omega))⟩
  · simp only [localNumerator,localDenominator,prime,↓reduceIte]
    exact ⟨Nat.two_pow_pos _,one⟩

end Paper7.NativeRationalPrimePair
#print axioms Paper7.NativeRationalPrimePair.computed
