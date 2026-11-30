import Paper7.CircuitLanguageSparseRecord
import Paper7.CircuitLanguagePaddingShape
import Paper7.CircuitLanguageCounterTransfers

/-! Measure the actual original input, rewind to zero, compute its
least integer root and move both values to the persistent control bank. -/
namespace Paper7.CircuitLanguages.Preparation.PrimeStream
open Relativized Counter ReductionLanguages WordSimulation.MultiTape.CounterCode WordSimulation.MultiTape.CounterCode.Stmt

def rootCode (k : ℕ):=CountBank.measureInput.thenDo (.arith (Padded.rootStart k))
def rootOps : List (Transfer.Op 18):=[.move 11 12,.move 10 13]
def readRoot (k : ℕ) := (CounterLayout.lift (layout (by decide : 13≤18)) (rootCode k)).thenDo (.arith (Transfer.code rootOps))
def rootFee (n k : ℕ) := (2*n+1+1+Padded.rootFee n k)+1+(3*n+1+(3*Fields.root k n+1+1))

theorem root_control (x : Input) (k : ℕ) (A : Word→Bool) :
    let g:=params x.1 (Fields.root k x.1) 0 0 0 0
    Runs (readRoot k) x A Data.empty ⟨0,(top g []).reg,[]⟩ (rootFee x.1 k) := by
  let n:=x.1
  let d:=Fields.root k n
  let s:=CountBank.bank n d 0 (CountBank.empty [])
  let E:=layout (by decide : 13≤18)
  let h:=Placement.fill E (fun _=>0) s
  let g:=params n d 0 0 0 0
  obtain ⟨t,lt,p⟩:=Padded.root_run n k
  have src:=run_join (CountBank.raw_length x A) (run_more (run_arith x A 0 p) lt)
  have read_:=CounterLayout.run src E (fun _=>0)
  have init : CounterLayout.data E (fun _=>0) Data.empty=Data.empty:=by
    change (⟨0,_,[]⟩:Data 18)=⟨0,_,[]⟩
    congr 1;funext j;fin_cases j <;>rfl
  rw [init] at read_
  have copied_:=Transfer.executes rootOps h (by trivial)
  have time : Transfer.cost rootOps h=3*n+1+(3*d+1+1):=rfl
  rw [time] at copied_
  have dest : Transfer.output rootOps h=top g [] := by
    ext j
    · fin_cases j <;>simp +decide [h,g,E,rootOps,Transfer.output,Transfer.Op.after,Placement.fill,layout,s,CountBank.bank,CountBank.outer,
        CountBank.layout,CountBank.empty,WordSimulation.MultiTape.Placement.Layout.prefix,top,params,Store.set,update]
    · rfl
  rw [dest] at copied_
  exact run_join read_ (run_arith x A 0 copied_)

theorem root_price (k : ℕ) : PolyBound (fun n=>rootFee n k) := by
  have N:=PolyBound.identity
  have d:PolyBound (Fields.root k):=N.dominated (RootMachine.at_most k)
  have h:=RootMachine.polynomial k
  unfold rootFee Padded.rootFee
  repeat' first | exact N | exact d | exact h | apply PolyBound.constant | apply PolyBound.add | apply PolyBound.mul
end Paper7.CircuitLanguages.Preparation.PrimeStream
#print axioms Paper7.CircuitLanguages.Preparation.PrimeStream.root_control
