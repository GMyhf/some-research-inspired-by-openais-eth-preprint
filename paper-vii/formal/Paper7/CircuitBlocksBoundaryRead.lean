import Paper7.CircuitBlocksOriginalOwners
import Paper7.QuadraticVerifierPhysicalPolicyEdges

namespace Paper7.CircuitBlocks.Boundary
open SharedCircuit TruthCNF Placed
open QuadraticVerifier.RankReduction.Physical.GateQueries.BarePolicy

theorem primary_lift (g : Gate (Fin w) n) (f : Fin n→Fin k) (x : Fin w):
    reads (liftGate f g) (.inl x)=reads g (.inl x):=by cases g <;>rfl
theorem gate_lift (g : Gate (Fin w) n) (i : Fin n):
    reads (liftGate Fin.succ g) (.inr i.succ)=reads g (.inr i):=by
  cases g <;>simp [liftGate,reads]
theorem head_lift (g : Gate (Fin w) n):reads (liftGate Fin.succ g) (.inr 0)=false:=by
  cases g <;>simp [liftGate,reads]

theorem primary_record (p : Program (Gate (Fin w)) n) (i : Fin n) (x : Fin w):
    ((info p i).un && decide ((info p i).l=x.val))=reads (record p i) (.inl x):=by
  induction p with
  | empty=>exact i.elim0
  | push p g ih=>cases i using Fin.cases with
    | zero=>cases g <;>simp [info,QuadraticVerifier.RankReduction.Physical.GateQueries.BarePolicy.record,Placed.record,liftGate,reads,Fin.ext_iff]
    | succ i=>exact (ih i).trans (primary_lift _ _ _).symm

theorem used_gate (p : Program (Gate (Fin w)) n) (i j : Fin n):links p i.val j.val=reads (record p i) (.inr j):=by
  induction p with
  | empty=>exact i.elim0
  | @push n p g ih=>cases i using Fin.cases with
    | zero=>cases j using Fin.cases with
      | zero=>exact (head_lift g).symm
      | succ j=>
        change (if h:j.val<n then QuadraticVerifier.SelectedPolicy.feeds g ⟨j.val,h⟩ else false)=reads (liftGate Fin.succ g) (.inr j.succ)
        rw [dif_pos j.isLt,gate_lift];cases g with
        | input _=>rfl
        | constant _=>rfl
        | binary _ a b=>
          change decide (j=a ∨ j=b)=decide (a=j ∨ b=j)
          apply Bool.eq_iff_iff.mpr;simp only [decide_eq_true_eq];exact or_congr eq_comm eq_comm
    | succ i=>cases j using Fin.cases with
      | zero=>exact (head_lift (record p i)).symm
      | succ j=>exact (ih i j).trans (gate_lift _ j).symm

end Paper7.CircuitBlocks.Boundary
#print axioms Paper7.CircuitBlocks.Boundary.primary_record
#print axioms Paper7.CircuitBlocks.Boundary.used_gate

