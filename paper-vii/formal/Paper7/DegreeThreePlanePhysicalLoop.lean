import Paper7.DegreeThreePlanePhysicalStep
import Paper7.MainUniformBoundedLoop

/-! An ordinary tape interpreter for an arbitrary finite stream of both
kinds of stable-slot instructions. The attached finite index proofs
are erased from the actual file. All large banks are written and the
iteration bound and the peak state length are charged. -/
noncomputable section
namespace Paper7.DegreeThreeHamiltonian.PlaneCross.Physical.State
open NativeDfsControl NativeDfsControl.Files MainUniform
attribute [local irreducible] Computes Prints

theorem terminal (p:State) (k:ℕ) (early:k<p.prog.count+1):isDone (run p k)=decide (k+1=p.prog.count+1):=by
  simp only [isDone,decide_eq_decide]
  rw [(many p k).2.2.2.2.1];omega

theorem original:Computes raw (fun p=>p.prog.result.raw):=by
  let count:=fun p:State=>p.prog.count+1
  let state:=fun (p:State) (k:ℕ)=>(run p k).raw
  have start:Prints raw (fun p=>state p 0):=copy raw
  have finish:Prints (fun p=>state p (count p)) (fun p=>p.prog.result.raw):=by
    have g:Prints (fun p=>state p (count p)) (fun p=>(run p (count p)).G.raw):=(copy _).first
    exact g.congr (fun p=>congrArg PhysicalGraph.raw (end_ p))
  have step:Computes (fun z:Σp:State,Fin (count p)=>state z.1 z.2.val)
      (fun z=>decide (z.2.val+1=count z.1)::state z.1 (z.2.val+1)):=by
    apply (Physical.original.reindex (fun z:Σp:State,Fin (count p)=>run z.1 z.2.val)).congr
    intro z;change isDone (run z.1 z.2.val)::_=_
    rw [terminal z.1 z.2.val z.2.isLt];rfl
  apply Loops.bounded raw _ count state (fun _=>Nat.succ_pos _) 80000 2 (fun p k h=>state_bound p k h)
    1 1 _ start finish step
  intro p;have h:=p.prog.length_le
  simp only [raw,NativeDfsLeaf.Product.pair_size,count,Nat.one_mul,pow_one];omega

theorem matrix:Computes raw (fun p=>PermissionBridgeOrdinary.table p.prog.result.allowed.cells):=
  original.then_ (PhysicalGraph.adjacency.reindex (fun p:State=>p.prog.result))
end Paper7.DegreeThreeHamiltonian.PlaneCross.Physical.State
#print axioms Paper7.DegreeThreeHamiltonian.PlaneCross.Physical.State.original
#print axioms Paper7.DegreeThreeHamiltonian.PlaneCross.Physical.State.matrix
