import Paper7.CircuitLanguageRootMachineTrial
import Paper7.CircuitLanguageRoot
import Paper7.ReductionPolynomialSize

/-! Termination at the actual least integer r with n≤r^(k+1).
All rejected candidates are evaluated by the same finite program, and
the complete scan has one polynomial clock for each fixed exponent. -/
namespace Paper7.CircuitLanguages.Preparation.RootMachine
open Relativized Counter CountBank ReductionLanguages WordSimulation.MultiTape.CounterCode WordSimulation.MultiTape.CounterCode.Stmt

def limit (n k : ℕ) := let u := n+1
  ((2*n+1)+(1+((7*u+2)+1)))+((k+2)*(10*u+6)*u^(k+1)+((7*n+2)+((3*u^(k+1)+1)+(2*u+1))))
def search (k : ℕ) : Stmt Bool 13 := .loop 12 (body k)
def time (n k : ℕ) := (1+limit n k)*n+1

theorem at_most (k n : ℕ) : Fields.root k n≤n := by
  apply (Fields.minima k n).2
  by_cases z : n=0
  · simp [z]
  · exact (Nat.pow_one n).symm.le.trans (Nat.pow_le_pow_right (Nat.pos_of_ne_zero z) (by omega))

theorem single_bound (n d k : ℕ) (fits : d≤n) : single n d k≤limit n k := by
  have small : d+1≤n+1 := Nat.succ_le_succ fits
  have clock : PowerCounter.clock (d+1) (k+1)≤(k+2)*(10*(n+1)+6)*(n+1)^(k+1) := by
    apply (PowerCounter.clock_bound (d+1) (k+1) (Nat.succ_pos _)).trans
    gcongr
  dsimp only [single,limit]
  gcongr
  exact Nat.sub_le _ _

theorem finished (n k : ℕ) : ∃t≤time n k,Does (search k) (bank n 0 n (empty [])) t (bank n (Fields.root k n) 0 (empty [])) := by
  let r := Fields.root k n
  have cap : r≤n := at_most k n
  have final : state n r k=bank n r 0 (empty []) := by
    rw [state,Nat.sub_eq_zero_of_le (Fields.minima k n).1]
  have loop_ (steps d : ℕ) (line : d+steps=r) :
      ∃t≤(1+limit n k)*steps+1,Does (search k) (state n d k) t (state n r k) := by
    induction steps generalizing d with
    | zero=>
      have eq : d=r := by omega
      subst d
      have z : (state n r k).reg 12=0 := by rw [final];rfl
      exact ⟨1,by simp,Does.stop z⟩
    | succ steps ih=>
      have low : d<r := by omega
      have below : d^(k+1)<n := by
        by_contra! pass
        exact (Nat.not_le_of_gt low) ((Fields.minima k n).2 d pass)
      have guard : (state n d k).reg 12≠0 := show n-d^(k+1)≠0 from by omega
      obtain ⟨t,budget,end_⟩ := ih (d+1) (by omega)
      have cost := single_bound n d k (by omega)
      exact ⟨_,by rw [Nat.mul_succ];omega,Does.again guard (trial n d k) end_⟩
  obtain ⟨t,lo,path⟩ := loop_ r 0 (by omega)
  have first : state n 0 k=bank n 0 n (empty []) := by simp [state]
  rw [first,final] at path
  refine ⟨t,lo.trans ?_,path⟩
  exact Nat.add_le_add_right (Nat.mul_le_mul_left _ cap) 1

theorem polynomial (k : ℕ) : PolyBound (fun n=>time n k) := by
  dsimp only [time,limit]
  repeat' first | exact PolyBound.identity | apply PolyBound.constant | apply PolyBound.add | apply PolyBound.mul | apply PolyBound.pow

end Paper7.CircuitLanguages.Preparation.RootMachine
#print axioms Paper7.CircuitLanguages.Preparation.RootMachine.finished
#print axioms Paper7.CircuitLanguages.Preparation.RootMachine.polynomial
