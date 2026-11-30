import Paper7.CircuitOracleWidthReaderNumber
import Paper7.CircuitLanguageCounterTransfers
import Paper7.CircuitOracleCountInitialize
import Paper7.CircuitLanguageLengthBinary

/-! Decode the canonical binary numeral physically. The permitted
clock here is polynomial in its numeric argument. -/
namespace Paper7.CircuitLanguages.Relativized.Counter.ExampleWidth
open Preparation ReductionLanguages CountBank WordSimulation.MultiTape.CounterCode WordSimulation.MultiTape.CounterCode.Stmt

def begin_ : List (Transfer.Op 13):=[.move 11 12]
def reader := (measureInput.thenDo (.arith (Transfer.code begin_))).thenDo WidthReader.word
def readFee (n : ℕ):=let h:=Fields.width n;(2*h+1+1+(3*h+2))+1+h*(10*n+7)
theorem read_ (n : ℕ) (A : Word→Bool):
    Runs reader (BinaryLength.natInput n) A Data.empty (WidthReader.data (Fields.width n) n 0) (readFee n):=by
  let digits:=BinaryLength.digits n
  let h:=Fields.width n
  let x:=BinaryLength.natInput n
  have len : digits.length=h:=CircuitEncoding.Code.field_length ..
  have L:x.1=h:=len
  have M:=raw_length x A;rw [L] at M
  let a:=bank h 0 0 (empty [])
  have T:=Transfer.executes begin_ a (by trivial)
  have end_:Transfer.output begin_ a=WidthReader.store 0 h:=by
    apply Store.extensional
    · intro i;fin_cases i <;>simp +decide [a,begin_,Transfer.output,Transfer.Op.after,WidthReader.store,WidthReader.regs,bank,outer,empty,
          Placement.fill,layout,WordSimulation.MultiTape.Placement.Layout.prefix,Store.set,update]
    · rfl
  have time_:Transfer.cost begin_ a=3*h+2:=by change (3*h+1)+1=3*h+2;omega
  rw [time_,end_] at T
  have B:=WidthReader.loop [] digits [] A
  simp only [List.nil_append,List.append_nil,List.length_nil,Nat.zero_add,len] at B
  have correct:Bounded.value digits 0=n:=WidthReader.canonical n
  change Runs WidthReader.word x A (WidthReader.data 0 0 h) (WidthReader.data h (Bounded.value digits 0) 0)
    (h*(10*Bounded.value digits 0+5+2)) at B
  rw [correct] at B
  exact run_join (run_join M (run_arith x A 0 T)) B

end Paper7.CircuitLanguages.Relativized.Counter.ExampleWidth
#print axioms Paper7.CircuitLanguages.Relativized.Counter.ExampleWidth.read_

