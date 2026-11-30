import Paper7.NativeFamilyStart
import Paper7.WordMultiTapeTableauPolynomial

/-! The Boolean oracle-query block is the true clocked physical family
machine, seeded by its actual unary headers and public data bytes. -/
set_option maxRecDepth 10000
namespace Paper7.WordSimulation.MultiTape.CounterCode.Stmt.Emitter.Family
open NativeBinary

def bitBlock (F : Family k) (v : Fin k→ℕ) (pre : List Bool) (n L T z : ℕ) (fit : z≤L+T) :=
  outputBlock F.machine (F.start v pre n L) T (fun _ : Fin 1=>
    .inr (.inr (((RecordSource.Physical.Producer.rear (k+F.recordPrinter.scratch)).slot 3,
      (⟨T+z,by dsimp [windowSize];omega⟩:Fin (windowSize L T))),0)))

theorem bit_block_value (F : Family k) (v : Fin k→ℕ) (pre : List Bool) (n L T z : ℕ) (fit : z≤L+T)
    (bound : ∀i,v i≤L) (fits : pre.length+n≤L) (x : Fin n→Bool) :
    (F.bitBlock v pre n L T z fit).run x 0=
      (run F.machine (F.boot v (memory (pre++List.ofFn x))) T).tape
        ((RecordSource.Physical.Producer.rear (k+F.recordPrinter.scratch)).slot 3) z 0 := by
  change (tableau F.machine (F.start v pre n L) T).run x _=_
  rw [tableau_value,start_value F v pre n L bound fits x]
  simp only [pins,position,Nat.cast_add]
  congr 1
  omega

def bitBlockConstant {q r B : ℕ} (_M : Machine q r B) : ℕ:=tableauConstant q r B

theorem bit_block_polynomial (F : Family k) :
    ∃C : ℕ,∀(v : Fin k→ℕ) (pre : List Bool) (n L T z : ℕ) (fit : z≤L+T),
      (F.bitBlock v pre n L T z fit).gates≤C*(L+T+1)^3 := by
  refine ⟨bitBlockConstant F.machine,?_⟩
  intro v pre n L T z fit
  exact (Block.gates_project _ _).le.trans (tableau_polynomial F.machine (F.start v pre n L) T)

#print axioms bit_block_value
#print axioms bit_block_polynomial
end Paper7.WordSimulation.MultiTape.CounterCode.Stmt.Emitter.Family
