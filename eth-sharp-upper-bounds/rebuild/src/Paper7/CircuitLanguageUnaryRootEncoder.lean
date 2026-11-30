import Paper7.CircuitLanguageRootMachineSearch
import Paper7.CircuitOracleCountIndexField
import Paper7.CircuitOracleCounterPieces
import Paper7.CircuitLanguageUnary

/-! Write the canonical original unary source encoder, using the actual
minimal padding root and the measured input length. The measured input
length follows the unary root terminator in its canonical binary field. -/
namespace Paper7.CircuitLanguages.Preparation.RootMachine
open Relativized Counter CountBank WordSimulation.MultiTape.CounterCode WordSimulation.MultiTape.CounterCode.Stmt

def fields : Stmt Bool 13 := .seq (emitKept 10 4 5 true) (.seq (.emit false) (.seq (copyAdd 11 6 5) (lift BinaryCounter.numeral)))
def fieldFee (n r : ℕ) := (10*r+3)+(1+((7*n+2)+BinaryCounter.fee n))

theorem rendered (n r : ℕ) :
    ∃t≤fieldFee n r,∃d : Wide,Does fields (bank n r 0 (empty [])) t d ∧ d.out=Fields.unary r++Fields.natField n := by
  let a := bank n r 0 (empty [])
  let b : Wide := {a with out:=List.replicate r true}
  let c : Wide := {b with out:=Fields.unary r}
  let z := temp n 0 []
  have U : Does (emitKept 10 4 5 true) a (10*r+3) b := kept a _ _ _ _ (by decide) (by decide) (by decide) rfl rfl
  have E : Does (.emit false) b 1 c := Does.emit ..
  have C := copied c (11:Fin 13) 6 5 (by decide) (by decide) (by decide) (show c.reg 5=0 from rfl)
  have start : c.set 6 (c.reg 6+c.reg 11)=bank n r 0 (BinaryCounter.stage z 0 0 0 0 (Fields.unary r)) := by
    apply Store.extensional
    · intro i;fin_cases i <;> simp +decide [c,b,a,z,bank,outer,empty,Placement.fill,layout,WordSimulation.MultiTape.Placement.Layout.prefix,
        BinaryCounter.stage,BinaryCounter.slots,BinaryCounter.frame,Store.set,update,temp]
    · rfl
  rw [start] at C
  obtain ⟨t,fee,run⟩ := BinaryCounter.natural z (Fields.unary r)
  refine ⟨_,?_,_,Does.seq U (Does.seq E (Does.seq C (placed run ..))),rfl⟩
  change 10*r+3+(1+(7*n+2+t))≤fieldFee n r
  change t≤BinaryCounter.fee n at fee
  unfold fieldFee;omega

def branch (k : ℕ) := (Piece.arith (search k)).thenDo (.arith fields)
def branchFee (n k : ℕ) := time n k+1+fieldFee n n

theorem exact (x : ReductionLanguages.Input) (A : Word→Bool) (k : ℕ) (pos : ℤ) :
    ∃d : Data 13,Runs (branch k) x A ⟨pos,(bank x.1 0 x.1 (empty [])).reg,[]⟩ d (branchFee x.1 k) ∧
      d.word=Unary.encode k x.1 := by
  let r := Fields.root k x.1
  obtain ⟨t,limit,solver⟩ := finished x.1 k
  obtain ⟨u,price,s,output,eq⟩ := rendered x.1 r
  have small := at_most k x.1
  refine ⟨_,run_more (run_join (run_arith x A pos solver) (run_arith x A pos output)) ?_,eq⟩
  unfold branchFee
  change u≤(10*r+3)+(1+(7*x.1+2+BinaryCounter.fee x.1)) at price
  dsimp only [r] at price
  unfold fieldFee;omega

end Paper7.CircuitLanguages.Preparation.RootMachine
#print axioms Paper7.CircuitLanguages.Preparation.RootMachine.exact
