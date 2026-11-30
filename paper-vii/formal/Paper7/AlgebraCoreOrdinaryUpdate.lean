import Paper7.AlgebraCoreOrdinarySelect

/-! The selected location is written to the actual embedding matrix.
The untouched rows remain byte-for-byte equal to the old mapping. -/
noncomputable section
namespace Paper7.PermissionCoreOrdinary
open Finset Equiv PermissionBridgeOrdinary
open NativeDfsControl NativeDfsControl.Files MainUniform MainUniform.Numbers

namespace Step
theorem result_cell (j:Step) (x y:Fin j.problem.host.n):
    j.result.matrix.edge x y=
      if x.val=j.state.done then decide (j.chosen=y) else j.state.matrix.edge x y:=by
  by_cases inside:x.val<j.problem.core.n
  · simp only [State.matrix,result,updated,dif_pos inside,vertex,Fin.ext_iff]
    split_ifs <;>rfl
  · have ne:x.val≠j.state.done:=fun h=>inside (h ▸ j.room)
    simp only [State.matrix,result,dif_neg inside,if_neg ne]

theorem cell_file:Computes
    (fun z:Σj:Step,Fin j.problem.host.n×Fin j.problem.host.n=>
      pair (raw z.1) (pair (tally z.2.1.val) (tally z.2.2.val)))
    (fun z=>[z.1.result.matrix.edge z.2.1 z.2.2]):=by
  let ctx:=fun z:Σj:Step,Fin j.problem.host.n×Fin j.problem.host.n=>
    pair (raw z.1) (pair (tally z.2.1.val) (tally z.2.2.val))
  have src:Computes ctx ctx:=(copy ctx).computes
  have original_:=GraphFile.read_edge ctx (fun z=>z.1.state.matrix) (State.matrix_file src.first)
    (fun z=>z.2.1) (fun z=>z.2.2) src.second.first src.second.second
  have selected:N ctx (fun z=>z.1.chosen.val):=src.first.then_ (chosen_file.reindex Sigma.fst)
  apply (Loops.choose (equals src.second.first (State.done_file src.first))
    (equals selected src.second.second) original_).congr
  intro z
  simp only [result_cell,Fin.val_inj,decide_eq_true_eq]
  split_ifs <;>rfl

theorem original:Computes raw (fun j=>j.result.raw):=by
  have src:Computes raw raw:=(copy raw).computes
  have dim:N raw (fun j=>j.problem.host.n):=(State.host_file src).first
  have next:N raw (fun j=>j.state.done+1):=plus (State.done_file src) (const raw 1)
  exact src.first.both (next.both (GraphFile.write raw (fun j=>j.result.matrix) dim cell_file))
end Step

namespace State
theorem raw_bound {p:Problem} (s:State p):s.raw.length≤6*(p.raw.length+1):=by
  have host:p.host.raw.length≤p.raw.length:=by
    simp only [Problem.raw,NativeDfsLeaf.Product.pair_size]
    omega
  have dim:p.host.n≤p.host.raw.length:=by rw [GraphFile.size];omega
  have len:s.raw.length=2*p.raw.length+2*s.done+p.host.raw.length+2:=by
    simp only [raw,NativeDfsLeaf.Product.pair_size,tally,List.length_replicate,GraphFile.size,matrix]
    omega
  have le:=s.bounded.trans p.core_le
  omega

theorem initial_file:Computes Problem.raw (fun p=>(initial p).raw):=by
  have src:Computes Problem.raw Problem.raw:=(copy Problem.raw).computes
  have dim:N Problem.raw (fun p=>p.host.n):=src.first.first
  let ctx:=fun z:Σp:Problem,Fin p.host.n×Fin p.host.n=>
    pair z.1.raw (pair (tally z.2.1.val) (tally z.2.2.val))
  have all_:Computes ctx ctx:=(copy ctx).computes
  have cells:Computes ctx (fun z=>([(initial z.1).matrix.edge z.2.1 z.2.2])):=by
    have size:N ctx (fun z=>z.1.core.n):=all_.first.second.first.first
    have first:N ctx (fun z=>z.1.first.val):=all_.first.second.second.second.first
    apply (and_ (lt_ all_.second.first size) (equals first all_.second.second)).congr
    intro z
    simp only [matrix,initial,Fin.val_inj]
    by_cases h:z.2.1.val<z.1.core.n <;>simp [h]
  exact src.both ((const Problem.raw 0).both
    (GraphFile.write Problem.raw (fun p=>(initial p).matrix) dim cells))
end State
end Paper7.PermissionCoreOrdinary
#print axioms Paper7.PermissionCoreOrdinary.Step.original
#print axioms Paper7.PermissionCoreOrdinary.State.initial_file
