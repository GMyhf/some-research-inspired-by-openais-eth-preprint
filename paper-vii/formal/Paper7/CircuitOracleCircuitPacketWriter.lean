import Paper7.CircuitOracleCircuitDigitDimensions
import Paper7.CircuitOracleThinCountRecords

/-! Write the current binary digit index directly from the countdown
register, then copy the whole raw gate file and rewind its source.
The initial bank is restored for the next different digit. -/
namespace Paper7.CircuitLanguages.Relativized.Counter.CircuitRecords
open Preparation CountBank WordSimulation.MultiTape.CounterCode WordSimulation.MultiTape.CounterCode.Stmt

def into : List (Transfer.Op 13):=[.move 10 6]
def back : List (Transfer.Op 13):=[.move 6 10]
def field:Stmt Bool 13:=(Transfer.code into).seq ((lift BinaryCounter.numeral).seq (Transfer.code back))
def fieldFee (j : ℕ):=3*j+1+1+(BinaryCounter.fee j+(3*j+1+1))
theorem number (s j : ℕ) (out : Word):∃t≤fieldFee j,Does field (bank s j 0 (empty out)) t (bank s j 0 (empty (out++Fields.natField j))):=by
  have begin_:=Transfer.executes into (bank s j 0 (empty out)) (by trivial)
  have landed:Transfer.output into (bank s j 0 (empty out))=bank s 0 0 (temp j 0 out):=by
    apply Store.extensional
    · intro i;fin_cases i <;>simp +decide [into,Transfer.output,Transfer.Op.after,bank,outer,Placement.fill,layout,empty,temp,
        WordSimulation.MultiTape.Placement.Layout.prefix,Store.set,update]
    · rfl
  rw [landed] at begin_
  obtain ⟨t,ht,digits⟩:=BinaryCounter.natural (temp j 0 out) out
  have clean (o : Word):BinaryCounter.stage (temp j 0 out) 0 0 0 0 o=temp j 0 o:=by
    apply Store.extensional
    · intro i;fin_cases i <;>rfl
    · rfl
  rw [clean,clean] at digits
  have mid:=placed digits s 0 0
  let written:=out++Fields.natField j
  have after_:=Transfer.executes back (bank s 0 0 (temp j 0 written)) (by trivial)
  have reset:Transfer.output back (bank s 0 0 (temp j 0 written))=bank s j 0 (empty written):=by
    apply Store.extensional
    · intro i;fin_cases i <;>simp +decide [back,Transfer.output,Transfer.Op.after,bank,outer,Placement.fill,layout,empty,temp,
        WordSimulation.MultiTape.Placement.Layout.prefix,Store.set,update]
    · rfl
  rw [reset] at after_
  refine ⟨_,?_,Does.seq begin_ (Does.seq mid after_)⟩
  exact Nat.add_le_add_left (Nat.add_le_add_right ht _) _

def writer:= (Piece.arith field).thenDo (transfer some)
def fee (s j : ℕ):=fieldFee j+1+(2*s+1)
theorem written (x : ReductionLanguages.Input) (j : ℕ) (A : Word→Bool):
    Runs writer x A (start x.1 j) {(start x.1 j) with word:=CircuitScan.packet j (sourceWord x)} (fee x.1 j):=by
  obtain ⟨u,hu,first⟩:=number x.1 j []
  have header:=run_more (run_arith x A (0:ℤ) first) hu
  have copy_:=copy_run x A (bank x.1 j 0 (empty [])).reg (Fields.natField j) (show (bank x.1 j 0 (empty [])).reg 12=0 from rfl) some
  rw [List.filterMap_some] at copy_
  exact run_join header copy_
theorem local_writer:Streams.Local writer.code:=
  Streams.local_link (Streams.local_arith _) (Streams.local_link (CountDriver.scan_local _ _) (CountDriver.rewind_local _))
end Paper7.CircuitLanguages.Relativized.Counter.CircuitRecords
#print axioms Paper7.CircuitLanguages.Relativized.Counter.CircuitRecords.written

