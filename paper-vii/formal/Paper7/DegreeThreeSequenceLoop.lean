import Paper7.DegreeThreeSequenceBounds
import Paper7.DegreeThreeSequenceStep
import Paper7.MainUniformBoundedLoop

/-! A single actual ordinary machine performs every requested XOR
replacement. Its complete state has a quadratic input-size bound and
the number of real iterations is at most input length plus one. -/
noncomputable section
namespace Paper7.DegreeThreeHamiltonian.Sequence.State
open NativeDfsControl NativeDfsControl.Files MainUniform
open scoped Classical
attribute [local irreducible] Computes Prints

theorem terminal (p:State) (k:ℕ) (inside:k<p.pending.length+1):
    decide ((run p k).pending=[])=decide (k+1=p.pending.length+1):=by
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq,←List.length_eq_zero_iff]
  rw [(run_sizes p k).2.2.2]
  omega

theorem original:Computes raw (fun p=>(result p).raw):=by
  let count:=fun p:State=>p.pending.length+1
  let state:=fun (p:State) (k:ℕ)=>(run p k).raw
  have start:Prints raw (fun p=>state p 0):=copy raw
  have finish:Prints (fun p=>state p (count p)) (fun p=>(result p).raw):=by
    have h:Prints (fun p=>state p (count p)) (fun p=>(run p (count p)).G.raw):=
      (copy (fun p=>state p (count p))).first
    apply h.congr
    intro p
    exact congrArg PhysicalGraph.raw (finished p).2
  have step:Computes (fun z:Σp:State,Fin (count p)=>state z.1 z.2.val)
      (fun z=>decide (z.2.val+1=count z.1)::state z.1 (z.2.val+1)):=by
    have h:=original_step.reindex (fun z:Σp:State,Fin (count p)=>run z.1 z.2.val)
    apply h.congr
    intro z
    dsimp only [Function.comp_apply]
    rw [terminal z.1 z.2.val z.2.isLt]
    rfl
  apply Loops.bounded raw (fun p=>(result p).raw) count state (fun _=>Nat.succ_pos _)
    30000 2 (fun p k h=>state_bound p k h) 1 1 _ start finish step
  intro p
  simpa only [Nat.one_mul,pow_one] using Nat.add_le_add_right (raw_bounds p).2.2.2 1

theorem matrix:Computes raw (fun p=>PermissionBridgeOrdinary.table (result p).allowed.cells):=
  original.then_ (PhysicalGraph.adjacency.reindex result)

end Paper7.DegreeThreeHamiltonian.Sequence.State
#print axioms Paper7.DegreeThreeHamiltonian.Sequence.State.original
#print axioms Paper7.DegreeThreeHamiltonian.Sequence.State.matrix
