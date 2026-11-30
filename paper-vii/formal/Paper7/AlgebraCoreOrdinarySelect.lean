import Paper7.AlgebraCoreOrdinaryLookup

/-! The greedy embedding choice is fully read from physical inputs.
The machine checks the arena, the two protected vertices, every used
location and all incident prior core vertices, then returns the first
admissible host index. -/
noncomputable section
namespace Paper7.PermissionCoreOrdinary
open Finset Equiv PermissionBridgeOrdinary
open NativeDfsControl NativeDfsControl.Files MainUniform MainUniform.Numbers
open scoped Classical

namespace Step
def raw (j:Step):Word:=j.state.raw
abbrev At:=Σj:Step,Fin j.problem.host.n
def query (z:At):Word:=pair (raw z.1) (tally z.2.val)
def conflicts (j:Step) (v:Fin j.problem.host.n) (x:Fin j.problem.core.n):Bool:=
  decide (x.val<j.state.done) && (decide (j.state.assign x=v) ||
    (j.problem.core.edge j.vertex x && j.problem.host.edge (j.state.assign x) v))

theorem conflict_file:Computes
    (fun z:Σq:At,Fin q.1.problem.core.n=>pair (query z.1) (tally z.2.val))
    (fun z=>[z.1.1.conflicts z.1.2 z.2]):=by
  let ctx:=fun z:Σq:At,Fin q.1.problem.core.n=>pair (query z.1) (tally z.2.val)
  have src:Computes ctx ctx:=(copy ctx).computes
  have position:N ctx (fun z=>(z.1.1.state.assign z.2).val):=
    (src.first.first.both src.second).then_ (State.lookup_file.reindex
      (fun z:Σq:At,Fin q.1.problem.core.n=>(⟨z.1.1.problem,z.1.1.state,z.2⟩:State.At)))
  have done:N ctx (fun z=>z.1.1.state.done):=State.done_file src.first.first
  have near:=GraphFile.read_edge ctx (fun z=>z.1.1.problem.core) (State.core_file src.first.first)
    (fun z=>z.1.1.vertex) Sigma.snd done src.second
  have bad:=GraphFile.read_edge ctx (fun z=>z.1.1.problem.host) (State.host_file src.first.first)
    (fun z=>z.1.1.state.assign z.2) (fun z=>z.1.2) position src.first.second
  apply (and_ (lt_ src.second done) (or_ (equals position src.first.second) (and_ near bad))).congr
  intro z
  simp only [conflicts,Fin.val_inj]

theorem others_file:Computes query (fun z=>[decide (∃x,z.1.conflicts z.2 x=true)]):=by
  have src:Computes query query:=(copy query).computes
  have dim:N query (fun z=>z.1.problem.core.n):=(State.core_file src.first).first
  exact table_exists (fun z:At=>z.1.problem.core.n) (fun z=>z.1.conflicts z.2)
    (table_write query (fun z=>z.1.problem.core.n) (fun z=>z.1.conflicts z.2) dim conflict_file)

theorem eligible_file:Computes query (fun z=>[decide (z.1.Eligible z.2)]):=by
  have src:Computes query query:=(copy query).computes
  have arena:=table_read (fun z:At=>z.1.problem.host.n)
    (fun z v=>decide (v∈z.1.problem.arena)) Sigma.snd src.second (State.arena_file src.first)
  have first:=equals src.second (State.first_file src.first)
  have last:=equals src.second (State.last_file src.first)
  have bad:=GraphFile.read_edge query (fun z=>z.1.problem.host) (State.host_file src.first)
    (fun z=>z.1.problem.first) Sigma.snd (State.first_file src.first) src.second
  apply (and_ arena (negate (or_ (or_ (or_ first last) bad) others_file))).congr
  intro z
  congr 1
  apply Bool.eq_iff_iff.mpr
  simp [Eligible,conflicts,Fin.val_inj,and_assoc,imp_and]

theorem search_file:Computes raw (fun j=>j.search.raw):=by
  have src:Computes raw raw:=(copy raw).computes
  have dim:N raw (fun j=>j.problem.host.n):=(State.host_file src).first
  exact dim.both (table_write raw (fun j=>j.problem.host.n) (fun j v=>decide (j.Eligible v)) dim eligible_file)

theorem chosen_file:N raw (fun j=>j.chosen.val):=
  search_file.then_ (FirstTrue.original.reindex search)

end Step
end Paper7.PermissionCoreOrdinary
#print axioms Paper7.PermissionCoreOrdinary.Step.eligible_file
#print axioms Paper7.PermissionCoreOrdinary.Step.chosen_file
