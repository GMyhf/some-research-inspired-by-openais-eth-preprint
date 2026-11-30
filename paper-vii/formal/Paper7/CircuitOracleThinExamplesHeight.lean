import Paper7.CircuitOracleThinExamplesBinary
import Paper7.CircuitOracleThinExamplesLog

/-! The actual width machine increments the decoded numeral, computes
its binary length with the silent halving routine, and restores its
working registers before the square or square-root branch. -/
namespace Paper7.CircuitLanguages.Relativized.Counter.ExampleWidth
open Preparation ReductionLanguages CountBank WordSimulation.MultiTape.CounterCode WordSimulation.MultiTape.CounterCode.Stmt
open Stage.Thin.Examples

def loadValue : List (Transfer.Op 13):=[.move 10 6,.inc 6]
def saveWidth : List (Transfer.Op 13):=[.clear 6,.move 3 11]
def inputBank (v : ℕ):=bank 0 0 0 (GatePrinter.slot v 0 0 [])
def widthBank (v : ℕ):=bank 0 0 0 (BinaryCounter.stage (GatePrinter.slot v 0 0 []) 0 (Fields.width v) 0 0 [])
def measure:= (Transfer.code loadValue).seq ((lift (Silent.code DynamicHeader.measureAll)).seq (Transfer.code saveWidth))
def measureFee (n : ℕ):=(3*n+3)+(DynamicHeader.measureFee (n+1)+((2*(n+1)+1)+(3*height n+1+1)))

theorem measured (n : ℕ):∃t≤measureFee n,Does measure (WidthReader.store n 0) t (bank (height n) 0 0 (empty [])):=by
  let S:=WidthReader.store n 0
  have A:=Transfer.executes loadValue S (by trivial)
  have a:Transfer.output loadValue S=inputBank (n+1):=by
    apply Store.extensional
    · intro i;fin_cases i <;>simp +decide [S,loadValue,Transfer.output,Transfer.Op.after,WidthReader.store,WidthReader.regs,
        inputBank,GatePrinter.slot,bank,outer,layout,Placement.fill,WordSimulation.MultiTape.Placement.Layout.prefix,Store.set,update]
    · rfl
  have ca:Transfer.cost loadValue S=3*n+3:=by change 3*n+1+(1+1)=_;omega
  rw [a,ca] at A
  let s:=GatePrinter.slot (n+1) 0 0 []
  obtain ⟨u,hu,eval⟩:=DynamicHeader.width_field s []
  have silence:=Silent.same eval []
  have in_:Silent.retain (BinaryCounter.stage s 0 0 0 0 []) []=s:=by
    rw [show BinaryCounter.stage s 0 0 0 0 []=s from GatePrinter.scratch ..];rfl
  rw [in_] at silence
  have B:=placed silence 0 0 0
  change Does (lift (Silent.code DynamicHeader.measureAll)) (inputBank (n+1)) u (widthBank (n+1)) at B
  have D:=Transfer.executes saveWidth (widthBank (n+1)) (by trivial)
  have c:Transfer.output saveWidth (widthBank (n+1))=bank (height n) 0 0 (empty []):=by
    apply Store.extensional
    · intro i;fin_cases i <;>simp +decide [saveWidth,Transfer.output,Transfer.Op.after,widthBank,height,
        BinaryCounter.stage,BinaryCounter.frame,BinaryCounter.slots,GatePrinter.slot,bank,outer,layout,Placement.fill,
        WordSimulation.MultiTape.Placement.Layout.prefix,Store.set,update,empty]
    · rfl
  have cc:Transfer.cost saveWidth (widthBank (n+1))=(2*(n+1)+1)+(3*height n+1+1):=rfl
  rw [c,cc] at D
  exact ⟨_,Nat.add_le_add_left (Nat.add_le_add_right hu _) _,Does.seq A (Does.seq B D)⟩

def heightPiece:=reader.thenDo (.arith measure)
def fee (n : ℕ):=readFee n+1+measureFee n
theorem originalHeight (n : ℕ) (A : Word→Bool):
    Runs heightPiece (BinaryLength.natInput n) A Data.empty
      ⟨Fields.width n,(bank (height n) 0 0 (empty [])).reg,[]⟩ (fee n):=by
  obtain ⟨u,hu,H⟩:=measured n
  exact run_more (run_join (read_ n A) (run_arith _ A (Fields.width n) H)) (Nat.add_le_add_left hu _)

end Paper7.CircuitLanguages.Relativized.Counter.ExampleWidth
#print axioms Paper7.CircuitLanguages.Relativized.Counter.ExampleWidth.originalHeight

