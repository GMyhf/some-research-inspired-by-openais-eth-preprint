import Paper7.CircuitOracleThinExamplesHeight
import Paper7.CircuitOracleGatePrinterRoot

namespace Paper7.CircuitLanguages.Relativized.Counter.ExampleWidth
open Preparation ReductionLanguages CountBank WordSimulation.MultiTape.CounterCode WordSimulation.MultiTape.CounterCode.Stmt
open Stage.Thin.Examples

theorem power_digits (r : ℕ):BinaryLength.digits (2^r)=true::List.replicate r false:=by
  have L:Fields.width (2^r)=r+1:=by simp [Fields.width,Nat.log2_eq_log_two,Nat.log_pow]
  have cap:=Fields.width_pos (2^r);rw [L] at cap
  rw [BinaryLength.digits,L,←BinaryCounter.field _ _ cap,BinaryCounter.serial_eq,List.ofFn_succ]
  apply List.cons.injEq .. |>.mpr;constructor
  · simp
  · apply List.ext_getElem
    · simp
    · intro i il ir
      have B:i<r:=by simpa using ir
      have ne : r≠r+1-1-(i+1):=by omega
      simp [Nat.testBit_two_pow,show r≠r-(i+1) by omega]

def exponentWord:Stmt Bool 13:=.seq (.emit true) (emitKept 10 4 5 false)
def rootCode:Stmt Bool 13:=GatePrinter.seedRoot.seq ((RootMachine.search 1).seq exponentWord)
def rootFee (a : ℕ):=(7*a+2)+(RootMachine.time a 1+(1+(10*Fields.root 1 a+3)))
theorem powerPrint (a : ℕ):∃t≤rootFee a,∃d : Wide,Does rootCode (bank a 0 0 (empty [])) t d ∧
    d.out=BinaryLength.digits (2^Fields.root 1 a):=by
  let r:=Fields.root 1 a
  let s:=bank a r 0 (empty [])
  let u:Wide:={s with out:=[true]}
  let e:Wide:={s with out:=true::List.replicate r false}
  have A:=GatePrinter.seeded a
  obtain ⟨t,cap,B⟩:=RootMachine.finished a 1
  have E:Does (.emit true) s 1 u:=Does.emit ..
  have D:Does (emitKept 10 4 5 false) u (10*r+3) e:=kept u _ _ _ _ (by decide) (by decide) (by decide) rfl rfl
  exact ⟨_,Nat.add_le_add_left (Nat.add_le_add_right cap _) _,e,Does.seq A (Does.seq B (Does.seq E D)),(power_digits r).symm⟩

def exponentialPiece:=heightPiece.thenDo (.arith rootCode)
def exponentialTime (n : ℕ):=fee n+1+rootFee (height n)
theorem exponentialPrint (n : ℕ) (A : Word→Bool):∃d,Runs exponentialPiece (BinaryLength.natInput n) A Data.empty d (exponentialTime n) ∧
    d.word=BinaryLength.digits (exponential n):=by
  obtain ⟨u,small,d,H,word⟩:=powerPrint (height n)
  exact ⟨_,run_more (run_join (originalHeight n A) (run_arith _ A (Fields.width n) H)) (Nat.add_le_add_left small _),word⟩

end Paper7.CircuitLanguages.Relativized.Counter.ExampleWidth
#print axioms Paper7.CircuitLanguages.Relativized.Counter.ExampleWidth.exponentialPrint

