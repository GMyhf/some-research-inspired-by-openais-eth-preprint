import Paper7.CircuitOraclePhysicalCall
import Paper7.CircuitOracleGatePrinterCost
import Paper7.CircuitOracleTheorems

/-! A solver correct only on the promised single-gate files at all
sufficiently large lengths still conflicts with the same-oracle
diagonal stage. The new machine's true elapsed time includes all
ordinary preprocessing and the physical one-transition handoff. -/
namespace Paper7.CircuitLanguages.Relativized.Gates.Lower
open Preparation Counter.GatePrinter ReductionLanguages Filter

def correctFile (M : Relativized.Machine q k) (A : Word→Bool) (w : ℕ→ℕ) (x : Input) (t : ℕ) : Prop :=
  let S := M.execute A 0 (M.initial (output w x)) t
  M.command S=.halt ∧ (M.readout S=true ↔ ∃y,(one (Counter.sourceWord x) (w x.1)).value A y=true)

theorem diagonal {scheme : Scheme} (R : Stage.Regime scheme) (D : Decider) (out : Fin D.k)
    (P F : ℕ→ℕ) (M : Relativized.Machine q k)
    (printed : PrintsWithin D out (output R.w) P)
    (budget : ∀ᶠn in atTop,P n+1+F n≤R.T n) :
    ¬∀ᶠn in atTop,∀x : Fin n→Bool,∃t≤F n,correctFile M (scheme.oracle R.full) R.w ⟨n,x⟩ t := by
  intro solves
  obtain ⟨K,all⟩ := eventually_atTop.1 (budget.and solves)
  let J := Handoff.call D out M
  obtain ⟨n,large,i,wrong⟩ := R.diagonal ⟨_,_,J⟩ K
  let x := Stage.input n i
  let A := scheme.oracle R.full
  obtain ⟨b,limit,prepared,head,cells⟩ := printed x
  obtain ⟨u,price,done,ok⟩ := (all n large).2 x.2
  obtain ⟨t,spent,halt,answer⟩ := Handoff.called D out M A x (output R.w x) b u prepared head cells done
  have cash : t≤R.T n := by
    have h := (all n large).1
    change b≤P n at limit
    omega
  have same : J.execute A 0 (J.initial x) (R.T n)=J.execute A 0 (J.initial x) t := by
    rw [←Nat.add_sub_of_le cash,Machine.execute_add,J.stays _ _ _ _ halt]
  apply wrong
  change J.readout (J.execute A 0 (J.initial x) (R.T n))=_
  rw [same,answer]
  apply Bool.eq_iff_iff.mpr
  exact ok.trans ((one_decision A R.w x).trans (Stage.row_iff scheme R.full n (R.w n) i).symm)

end Paper7.CircuitLanguages.Relativized.Gates.Lower
#print axioms Paper7.CircuitLanguages.Relativized.Gates.Lower.diagonal
