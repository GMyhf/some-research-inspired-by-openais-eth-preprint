import Paper7.AlgebraDenseOrdinaryFiles

/-! A fresh allowed insertion is chosen by scanning the actual finite
membership and adjacency banks. Both new edges are tested, so the
operation also closes the one unrestricted edge of an initial path. -/
noncomputable section
namespace Paper7.PermissionDenseOrdinary
open Finset Equiv PermissionBridgeOrdinary
open NativeDfsControl NativeDfsControl.Files MainUniform MainUniform.Numbers

structure Fresh where
  problem:Instance
  state:State problem
  good:state.PathGood
  room:state.count+2*problem.degree<problem.graph.n

namespace Fresh
def raw (j:Fresh):Word:=j.state.raw
def tests (j:Fresh) (v:Fin j.problem.graph.n):Bool:=
  !(j.state.members v || j.problem.graph.edge j.state.tip v ||
    j.problem.graph.edge (j.state.order.formPerm j.state.tip) v)

theorem tested (j:Fresh) (v:Fin j.problem.graph.n):tests j v=true↔
    v∉j.state.order ∧ v∉j.problem.bad j.state.tip ∧
      j.state.order.formPerm j.state.tip∉j.problem.bad v:=by
  rw [j.problem.bad_symmetric v (j.state.order.formPerm j.state.tip)]
  simp only [tests,State.members,Instance.bad,mem_filter,mem_univ,true_and]
  simp [and_assoc]

theorem available (j:Fresh):∃v,tests j v=true:=by
  let w:=j.state.order.formPerm j.state.tip
  let blocked:=j.state.order.toFinset∪j.problem.bad j.state.tip∪j.problem.bad w
  have small:blocked.card<(univ:Finset (Fin j.problem.graph.n)).card:=by
    have a:=card_union_le (j.state.order.toFinset∪j.problem.bad j.state.tip) (j.problem.bad w)
    have b:=card_union_le j.state.order.toFinset (j.problem.bad j.state.tip)
    have c:=j.problem.bad_bound j.state.tip
    have d:=j.problem.bad_bound w
    have h:=j.room
    rw [card_univ,Fintype.card_fin]
    change (j.state.order.toFinset∪j.problem.bad j.state.tip∪j.problem.bad w).card<_
    change j.state.order.toFinset.card+2*j.problem.degree<j.problem.graph.n at h
    omega
  obtain ⟨v,_,outside⟩:=exists_mem_notMem_of_card_lt_card small
  apply Exists.intro v
  apply (tested j v).mpr
  refine ⟨?_,?_,?_⟩
  · exact fun h=>outside (mem_union_left _ (mem_union_left _ (List.mem_toFinset.mpr h)))
  · exact fun h=>outside (mem_union_left _ (mem_union_right _ h))
  · exact fun h=>outside (mem_union_right _ ((j.problem.bad_symmetric w v).mpr h))

def search (j:Fresh):FirstTrue:=⟨⟨j.problem.graph.n,j.problem.positive,j.tests⟩,j.available⟩
def chosen (j:Fresh):Fin j.problem.graph.n:=j.search.chosen
theorem chosen_properties (j:Fresh):j.chosen∉j.state.order ∧
    j.chosen∉j.problem.bad j.state.tip ∧
      j.state.order.formPerm j.state.tip∉j.problem.bad j.chosen:=
  (j.tested j.chosen).mp j.search.chosen_true
def insertion (j:Fresh):Insert j.problem:=⟨j.state,j.chosen,j.chosen_properties.1⟩
def result (j:Fresh):State j.problem:=j.insertion.grown
theorem result_good (j:Fresh):j.result.CycleGood:=
  j.insertion.cycle_good j.good j.chosen_properties.2.1 j.chosen_properties.2.2
theorem result_count (j:Fresh):j.result.count=j.state.count+1:=j.insertion.grown_count

theorem next_file:N raw (fun j=>(j.state.order.formPerm j.state.tip).val):=by
  have src:Computes raw raw:=(copy raw).computes
  exact (src.both (State.tip_file src)).then_
    (State.next_file.reindex (fun j:Fresh=>(⟨j.problem,j.state,j.state.tip⟩:State.At)))

theorem search_file:Computes raw (fun j=>j.search.raw):=by
  have src:Computes raw raw:=(copy raw).computes
  have dim:N raw (fun j=>j.problem.graph.n):=State.dimension_file src
  let ctx:=fun z:Σj:Fresh,Fin j.problem.graph.n=>pair (raw z.1) (tally z.2.val)
  have all_:Computes ctx ctx:=(copy ctx).computes
  have mem:=table_read (fun z:Σj:Fresh,Fin j.problem.graph.n=>z.1.problem.graph.n)
    (fun z=>z.1.state.members) Sigma.snd all_.second (State.members_file all_.first)
  have front:=GraphFile.read_edge ctx (fun z=>z.1.problem.graph)
    all_.first.first.second (fun z=>z.1.state.tip) Sigma.snd (State.tip_file all_.first) all_.second
  have back:=GraphFile.read_edge ctx (fun z=>z.1.problem.graph)
    all_.first.first.second (fun z=>z.1.state.order.formPerm z.1.state.tip) Sigma.snd
    (all_.first.then_ (next_file.reindex Sigma.fst)) all_.second
  have cells:Computes ctx (fun z=>[z.1.tests z.2]):=negate (or_ (or_ mem front) back)
  exact dim.both (table_write raw (fun j=>j.problem.graph.n) tests dim cells)

theorem chosen_file:N raw (fun j=>j.chosen.val):=
  search_file.then_ (FirstTrue.original.reindex search)

theorem original:Computes raw (fun j=>j.result.raw):=
  ((copy raw).computes.both chosen_file).then_
    (Insert.original.reindex (fun j:Fresh=>(⟨j.problem,j.insertion⟩:Insert.Job)))

end Fresh
end Paper7.PermissionDenseOrdinary
#print axioms Paper7.PermissionDenseOrdinary.Fresh.result_good
#print axioms Paper7.PermissionDenseOrdinary.Fresh.original
