import Paper7.CircuitOracleGatePrinterFile
import Paper7.CircuitOracleCountInitialize
import Paper7.CircuitLanguageRootMachineSearch
import Paper7.CircuitLanguagePhysicalPreimage

/-! From an arbitrary raw source word, measure and rewind the input,
calculate its exact integer root, and physically serialize the original
single-oracle-gate file. All fixed exponents share this constructor. -/
namespace Paper7.CircuitLanguages.Relativized.Counter.GatePrinter
open CountBank WordSimulation.MultiTape.CounterCode WordSimulation.MultiTape.CounterCode.Stmt Preparation ReductionLanguages

def seedRoot : Stmt Bool 13 := copyAdd 11 12 5
theorem seeded (n : ℕ) : Does seedRoot (bank n 0 0 (empty [])) (7*n+2) (bank n 0 n (empty [])) := by
  let s := bank n 0 0 (empty [])
  have C := Stmt.copied s (11:Fin 13) 12 5 (by decide) (by decide) (by decide) (show s.reg 5=0 from rfl)
  have eq : s.set 12 (s.reg 12+s.reg 11)=bank n 0 n (empty []) := by
    apply Store.extensional
    · intro i;fin_cases i <;> simp +decide [s,bank,Placement.fill,layout,outer,empty,
      WordSimulation.MultiTape.Placement.Layout.prefix,Store.set,update]
    · rfl
  exact eq ▸ C

def rootInit (k : ℕ) := (CountBank.measureInput.thenDo (.arith seedRoot)).thenDo (.arith (RootMachine.search k))
def initTime (k n : ℕ) := (2*n+1+1+(7*n+2))+1+RootMachine.time n k

theorem root_computed (k : ℕ) (x : Input) (A : Word→Bool) :
    Runs (rootInit k) x A Data.empty (start x.1 (Fields.root k x.1)) (initTime k x.1) := by
  obtain ⟨t,le,H⟩ := RootMachine.finished x.1 k
  exact run_more (run_join (run_join (raw_length x A) (run_arith x A 0 (seeded x.1))) (run_arith x A 0 H))
    (Nat.add_le_add_left le _)

def rootCode (k : ℕ) := (rootInit k).thenDo code
def output (w : ℕ→ℕ) (x : Input) := Fields.word (Gates.File.write (Gates.one (sourceWord x) (w x.1)))
def actualTime (k n : ℕ) := initTime k n+1+fee n (Fields.root k n)
def fullTime (k n : ℕ) := actualTime k n+(6*n+n*(n+4+2)+4*(n+4)+9)+4

theorem raw (k : ℕ) (x : Input) (A : Word→Bool) :
    ∃d : Data 13,Runs (rootCode k) x A Data.empty d (actualTime k x.1) ∧ d.word=Fields.bits (output (Fields.root k) x) := by
  obtain ⟨d,R,E⟩ := printed x A (Fields.root k x.1)
  exact ⟨d,run_join (root_computed k x A) R,E.trans (Fields.bits_word _).symm⟩

theorem width_bound (w : ℕ) : bits w≤w+4 := Nat.add_le_add_right (Nat.log2_le_self (w+3)) 1

theorem raw_size (k : ℕ) (x : Input) : (output (Fields.root k) x).1≤6*x.1+x.1*(x.1+4+2)+4*(x.1+4)+9 := by
  let w := Fields.root k x.1
  have small := RootMachine.at_most k x.1
  have B : bits w≤x.1+4 := (width_bound w).trans (Nat.add_le_add_right small 4)
  change (Gates.File.write (Gates.one (sourceWord x) w)).length≤_
  rw [Gates.File.gate_size,show (sourceWord x).length=x.1 by simp [sourceWord]]
  change 6*x.1+w*(bits w+2)+4*bits w+9≤_
  gcongr

theorem physical (k : ℕ) : PrintsWithin (warm (rootCode k)) (port 13) (output (Fields.root k)) (fullTime k) :=
  compiled_print _ _ (actualTime k) _ (fun x=>raw k x (fun _=>false)) (raw_size k)

end Paper7.CircuitLanguages.Relativized.Counter.GatePrinter
#print axioms Paper7.CircuitLanguages.Relativized.Counter.GatePrinter.physical
