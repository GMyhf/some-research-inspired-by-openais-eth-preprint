import Paper7.CircuitOracleThinExamplesHeight
import Paper7.CircuitOracleCounterPower

namespace Paper7.CircuitLanguages.Relativized.Counter.ExampleWidth
open Preparation ReductionLanguages CountBank WordSimulation.MultiTape.CounterCode WordSimulation.MultiTape.CounterCode.Stmt
open Stage.Thin.Examples

def seedPower : List (Transfer.Op 13):=[.move 11 0,.inc 6]
def cleanPower : List (Transfer.Op 13):=[.clear 0]
def squareCode:Stmt Bool 13:=(Transfer.code seedPower).seq ((lift (PowerCounter.raised 2)).seq
    ((Transfer.code cleanPower).seq (lift BinaryLength.bare)))
def squareFee (a : ℕ):=(3*a+3)+(PowerCounter.clock a 2+((2*a+2)+BinaryLength.price (a^2)))
theorem squared (a : ℕ):
    ∃t≤squareFee a,∃d : Wide,Does squareCode (bank a 0 0 (empty [])) t d ∧ d.out=BinaryLength.digits (a^2):=by
  let orig:=bank a 0 0 (empty [])
  let base:=empty []
  let state (j : ℕ):=bank 0 0 0 (PowerCounter.frame base a j 0)
  have A:=Transfer.executes seedPower orig (by trivial)
  have init:Transfer.output seedPower orig=state 1:=by
    apply Store.extensional
    · intro i;fin_cases i <;>simp +decide [seedPower,Transfer.output,Transfer.Op.after,orig,state,PowerCounter.frame,
        base,bank,outer,empty,layout,Placement.fill,WordSimulation.MultiTape.Placement.Layout.prefix,Store.set,update]
    · rfl
  have ca:Transfer.cost seedPower orig=3*a+3:=by change 3*a+1+(1+1)=_;omega
  rw [init,ca] at A
  have B:=placed (PowerCounter.powered base a 2) 0 0 0
  have D:=Transfer.executes cleanPower (state (a^2)) (by trivial)
  have cleaned:Transfer.output cleanPower (state (a^2))=inputBank (a^2):=by
    apply Store.extensional
    · intro i;fin_cases i <;>simp +decide [cleanPower,Transfer.output,Transfer.Op.after,state,PowerCounter.frame,
        inputBank,GatePrinter.slot,base,bank,outer,empty,layout,Placement.fill,WordSimulation.MultiTape.Placement.Layout.prefix,Store.set,update]
    · rfl
  have cd:Transfer.cost cleanPower (state (a^2))=2*a+2:=by change 2*a+1+1=_;omega
  rw [cleaned,cd] at D
  obtain ⟨u,cap,raw⟩:=BinaryLength.printed (a^2) []
  have E:=placed raw 0 0 0
  refine ⟨_,Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_left cap _) _) _,_,Does.seq A (Does.seq B (Does.seq D E)),rfl⟩

def squarePiece:=heightPiece.thenDo (.arith squareCode)
def squareTime (n : ℕ):=fee n+1+squareFee (height n)
theorem squarePrint (n : ℕ) (A : Word→Bool):∃d,Runs squarePiece (BinaryLength.natInput n) A Data.empty d (squareTime n) ∧
    d.word=BinaryLength.digits (square n):=by
  obtain ⟨u,small,d,H,word⟩:=squared (height n)
  exact ⟨_,run_more (run_join (originalHeight n A) (run_arith _ A (Fields.width n) H)) (Nat.add_le_add_left small _),word⟩

end Paper7.CircuitLanguages.Relativized.Counter.ExampleWidth
#print axioms Paper7.CircuitLanguages.Relativized.Counter.ExampleWidth.squarePrint
