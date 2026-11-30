import Paper7.AlgebraDenseOrdinaryFresh

/-! Insert an arbitrary missing vertex into an allowed cycle of more
than 2d vertices. The first suitable edge is located by real matrix
reads; its endpoints are not supplied in the input. -/
noncomputable section
namespace Paper7.PermissionDenseOrdinary
open Finset Equiv PermissionBridgeOrdinary
open NativeDfsControl NativeDfsControl.Files MainUniform MainUniform.Numbers

structure Enlarge where
  problem:Instance
  state:State problem
  good:state.CycleGood
  big:2*problem.degree<state.count
  vertex:Fin problem.graph.n
  fresh:vertex∉state.order

namespace Enlarge
def raw (j:Enlarge):Word:=pair j.state.raw (tally j.vertex.val)
def tests (j:Enlarge) (e:Fin j.problem.graph.n):Bool:=j.state.members e &&
  !(j.problem.graph.edge e j.vertex || j.problem.graph.edge j.vertex (j.state.order.formPerm e))

theorem tested (j:Enlarge) (e:Fin j.problem.graph.n):j.tests e=true↔
    e∈j.state.order ∧ j.vertex∉j.problem.bad e ∧ j.state.order.formPerm e∉j.problem.bad j.vertex:=by
  simp [tests,State.members,Instance.bad]

theorem available (j:Enlarge):∃e,j.tests e=true:=by
  let avoid:=j.problem.bad j.vertex ∪ (j.problem.bad j.vertex).map j.state.order.formPerm.symm.toEmbedding
  have small:avoid.card<j.state.order.toFinset.card:=by
    have h:=card_union_le (j.problem.bad j.vertex)
      ((j.problem.bad j.vertex).map j.state.order.formPerm.symm.toEmbedding)
    rw [card_map] at h
    have bound:=j.problem.bad_bound j.vertex
    have big:=j.big
    change 2*j.problem.degree<j.state.order.toFinset.card at big
    change (j.problem.bad j.vertex ∪ (j.problem.bad j.vertex).map j.state.order.formPerm.symm.toEmbedding).card<_
    omega
  obtain ⟨e,inside,outside⟩:=exists_mem_notMem_of_card_lt_card small
  refine ⟨e,(j.tested e).mpr ⟨List.mem_toFinset.mp inside,?_,?_⟩⟩
  · exact fun h=>outside (mem_union_left _ ((j.problem.bad_symmetric e j.vertex).mp h))
  · exact fun h=>outside (mem_union_right _
      (mem_map.mpr ⟨j.state.order.formPerm e,h,j.state.order.formPerm.symm_apply_apply _⟩))

def search (j:Enlarge):FirstTrue:=⟨⟨j.problem.graph.n,j.problem.positive,j.tests⟩,j.available⟩
def chosen (j:Enlarge):Fin j.problem.graph.n:=j.search.chosen
theorem chosen_properties (j:Enlarge):j.chosen∈j.state.order ∧
    j.vertex∉j.problem.bad j.chosen ∧ j.state.order.formPerm j.chosen∉j.problem.bad j.vertex:=
  (j.tested j.chosen).mp j.search.chosen_true
def reset (j:Enlarge):State j.problem:=⟨j.state.order,j.state.nodup,j.chosen,j.chosen_properties.1⟩
def insertion (j:Enlarge):Insert j.problem:=⟨j.reset,j.vertex,j.fresh⟩
def result (j:Enlarge):State j.problem:=j.insertion.grown

theorem result_good (j:Enlarge):j.result.CycleGood:=
  j.insertion.cycle_good (fun x hx _=>j.good x hx)
    j.chosen_properties.2.1 j.chosen_properties.2.2
theorem result_count (j:Enlarge):j.result.count=j.state.count+1:=j.insertion.grown_count
theorem result_members (j:Enlarge) (x:Fin j.problem.graph.n):
    x∈j.result.order↔x=j.vertex ∨ x∈j.state.order:=j.insertion.grown_members x

theorem search_file:Computes raw (fun j=>j.search.raw):=by
  have src:Computes raw raw:=(copy raw).computes
  have dim:N raw (fun j=>j.problem.graph.n):=State.dimension_file src.first
  let ctx:=fun z:Σj:Enlarge,Fin j.problem.graph.n=>pair (raw z.1) (tally z.2.val)
  have all_:Computes ctx ctx:=(copy ctx).computes
  have mem:=table_read (fun z:Σj:Enlarge,Fin j.problem.graph.n=>z.1.problem.graph.n)
    (fun z=>z.1.state.members) Sigma.snd all_.second (State.members_file all_.first.first)
  have next:N ctx (fun z=>(z.1.state.order.formPerm z.2).val):=
    (all_.first.first.both all_.second).then_ (State.next_file.reindex
      (fun z:Σj:Enlarge,Fin j.problem.graph.n=>(⟨z.1.problem,z.1.state,z.2⟩:State.At)))
  have front:=GraphFile.read_edge ctx (fun z=>z.1.problem.graph)
    all_.first.first.first.second Sigma.snd (fun z=>z.1.vertex) all_.second all_.first.second
  have back:=GraphFile.read_edge ctx (fun z=>z.1.problem.graph)
    all_.first.first.first.second (fun z=>z.1.vertex) (fun z=>z.1.state.order.formPerm z.2)
    all_.first.second next
  have cells:Computes ctx (fun z=>[z.1.tests z.2]):=and_ mem (negate (or_ front back))
  exact dim.both (table_write raw (fun j=>j.problem.graph.n) tests dim cells)

theorem chosen_file:N raw (fun j=>j.chosen.val):=
  search_file.then_ (FirstTrue.original.reindex search)

theorem reset_file:Computes raw (fun j=>j.reset.raw):=by
  have src:Computes raw raw:=(copy raw).computes
  exact src.first.first.both (chosen_file.both src.first.second.second)

theorem original:Computes raw (fun j=>j.result.raw):=
  (reset_file.both (copy raw).computes.second).then_
    (Insert.original.reindex (fun j:Enlarge=>(⟨j.problem,j.insertion⟩:Insert.Job)))

end Enlarge
end Paper7.PermissionDenseOrdinary
#print axioms Paper7.PermissionDenseOrdinary.Enlarge.result_good
#print axioms Paper7.PermissionDenseOrdinary.Enlarge.original
