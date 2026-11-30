import Paper7.AlgebraCoreOrdinaryTrailer

/-! Print the actual compact trailer cycle and its first compatible
cut. Every rank and inverse rank is recovered from the actual mask,
and every chosen connector is checked in the original graph matrix. -/
noncomputable section
namespace Paper7.PermissionCoreOrdinary
open Finset Equiv PermissionBridgeOrdinary
open NativeDfsControl NativeDfsControl.Files MainUniform MainUniform.Numbers

namespace Trailer
theorem mask_file:Computes raw (fun p=>p.selection.mask.raw):=
  (copy raw).computes.second.first.then_ (Selection.mask_file.reindex Trailer.selection)

abbrev At:=Σp:Trailer,Fin p.selection.child.n
def query (z:At):Word:=pair (raw z.1) (tally z.2.val)

theorem next_file:N query (fun z=>(z.1.permutation.val z.2).val):=by
  have src:Computes query query:=(copy query).computes
  have state:=src.first.then_ (cycle_file.reindex Sigma.fst)
  exact (state.both src.second).then_ (PermissionDenseOrdinary.State.next_file.reindex
    (fun z:At=>(⟨z.1.problem,z.1.result,z.2⟩:PermissionDenseOrdinary.State.At)))

theorem index_file:N query (fun z=>(z.1.number z.2).val):=by
  have src:Computes query query:=(copy query).computes
  exact Mask.select_file query (fun z=>z.1.selection.mask)
    (src.first.then_ (mask_file.reindex Sigma.fst)) Sigma.snd src.second

theorem successor_file:N query (fun z=>(z.1.number (z.1.permutation.val z.2)).val):=by
  have src:Computes query query:=(copy query).computes
  exact Mask.select_file query (fun z=>z.1.selection.mask)
    (src.first.then_ (mask_file.reindex Sigma.fst)) (fun z=>z.1.permutation.val z.2) next_file

theorem tests_file:Computes query (fun z=>[z.1.tests z.2]):=by
  have src:Computes query query:=(copy query).computes
  have first:=GraphFile.read_edge query (fun z=>z.1.selection.graph) src.first.second.first.first
    (fun z=>z.1.source) (fun z=>z.1.number (z.1.permutation.val z.2))
    src.first.second.second.first successor_file
  have last:=GraphFile.read_edge query (fun z=>z.1.selection.graph) src.first.second.first.first
    (fun z=>z.1.number z.2) (fun z=>z.1.target) index_file src.first.second.second.second
  exact negate (or_ first last)

theorem chosen_file:N raw (fun p=>p.chosen.val):=by
  have dim:N raw (fun p=>p.selection.child.n):=mask_file.then_ (Mask.count_file.reindex (fun p:Trailer=>p.selection.mask))
  have search_:Computes raw (fun p=>p.search.raw):=
    dim.both (table_write raw (fun p=>p.selection.child.n) tests dim tests_file)
  exact search_.then_ (FirstTrue.original.reindex search)

def output (p:Trailer):Word:=pair p.selection.mask.raw
  (pair p.result.successor.raw (tally p.chosen.val))
theorem original:Computes raw output:=
  mask_file.both ((PermissionDenseOrdinary.State.successor_file cycle_file).both chosen_file)

theorem begin_file:N raw (fun p=>(p.number (p.permutation.val p.chosen)).val):=
  ((copy raw).computes.both chosen_file).then_ (successor_file.reindex (fun p:Trailer=>(⟨p,p.chosen⟩:At)))
theorem end_file:N raw (fun p=>(p.number p.chosen).val):=
  ((copy raw).computes.both chosen_file).then_ (index_file.reindex (fun p:Trailer=>(⟨p,p.chosen⟩:At)))

def equiv (p:Trailer):Fin p.selection.child.n≃p.selection.mask.members:=
  (p.selection.mask.members.orderIsoOfFin rfl).toEquiv
def spanning (p:Trailer):CycleCompletion.Spanning p.selection.mask.members:=
  ⟨p.equiv.permCongr p.permutation.val,CycleCompletion.relabel p.equiv p.permutation.property⟩
def cut (p:Trailer):p.selection.mask.members:=p.equiv p.chosen

theorem equiv_val (p:Trailer) (i:Fin p.selection.child.n):(p.equiv i).val=p.number i:=rfl
theorem spanning_at (p:Trailer) (i:Fin p.selection.child.n):
    p.spanning.val (p.equiv i)=p.equiv (p.permutation.val i):=by
  change p.equiv (p.permutation.val (p.equiv.symm (p.equiv i)))=_
  rw [p.equiv.symm_apply_apply]

theorem original_allowed (p:Trailer) (v:p.selection.mask.members):
    p.selection.graph.edge v.val (p.spanning.val v).val=false:=by
  obtain ⟨i,rfl⟩:=p.equiv.surjective v
  rw [p.spanning_at,p.equiv_val,p.equiv_val]
  exact p.allowed i

theorem original_connectors (p:Trailer):
    p.selection.graph.edge p.source (p.spanning.val p.cut).val=false ∧
      p.selection.graph.edge p.cut.val p.target=false:=by
  change p.selection.graph.edge p.source (p.spanning.val (p.equiv p.chosen)).val=false ∧ _
  rw [p.spanning_at,p.equiv_val]
  exact p.connectors

end Trailer
end Paper7.PermissionCoreOrdinary
#print axioms Paper7.PermissionCoreOrdinary.Trailer.original
#print axioms Paper7.PermissionCoreOrdinary.Trailer.original_connectors
