import Paper7.DNNFOriginalPublicClauseRegisters
import Paper7.WordMultiTapeCounterPowers

/-! The mask count is constructed inside the permanent scanner bank.
The chosen five heads contain the source width, three work positions
and the destination mask count. All other coordinates are preserved. -/
namespace Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.BagSource.LocalScanner
open WordSimulation WordSimulation.MultiTape WordSimulation.MultiTape.CounterCode Stmt

def powerLayout : MultiTape.Placement.Layout 5 12 where
  slot:=![4,9,6,10,11]
  lookup:=![none,none,none,none,some 0,none,some 2,none,none,some 1,some 3,some 4]
  lookup_slot:=by intro i;fin_cases i <;> rfl
  slot_lookup:=by intro j i;fin_cases j <;> fin_cases i <;> decide

def power : Stmt Z 12:=Stmt.Placement.rename powerLayout Powers.program
def powerFee (w : ℕ):=7*w+3+((10*2^w+5)*w+1)

theorem power_state (q : Scalars) (R : ℕ) (os : List Z) :
    Stmt.Placement.fill powerLayout (vals q) (Powers.bank q.width 0 R 0 os)=small {q with masks:=R} os:=by
  apply Store.extensional
  · intro i;fin_cases i <;> rfl
  · rfl

theorem power_run (q : Scalars) (os : List Z) (absent : q.masks=0) :
    ∃u,u≤powerFee q.width ∧ Does power (small q os) u (small {q with masks:=2^q.width} os):=by
  obtain ⟨u,hu,ran⟩:=Powers.raised q.width os
  have real:=Stmt.Placement.exact ran powerLayout (vals q)
  rw [power_state,power_state] at real
  simpa only [←absent] using (⟨u,hu,real⟩:∃u,u≤powerFee q.width ∧
    Does power (small {q with masks:=0} os) u (small {q with masks:=2^q.width} os))

end Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.BagSource.LocalScanner
#print axioms Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.BagSource.LocalScanner.power_run
