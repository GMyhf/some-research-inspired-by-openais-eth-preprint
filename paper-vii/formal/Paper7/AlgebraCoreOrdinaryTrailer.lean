import Paper7.AlgebraDenseOrdinaryCycle
import Paper7.AlgebraBridgeOrdinaryInduce

/-! Construct the dense remainder cycle in its actual increasing
vertex numbering and choose a real cut position compatible with the
two exterior endpoints. -/
noncomputable section
namespace Paper7.PermissionCoreOrdinary
open Finset Equiv PermissionBridgeOrdinary
open NativeDfsControl NativeDfsControl.Files MainUniform MainUniform.Numbers

structure Trailer where
  selection:Selection
  source:Fin selection.graph.n
  target:Fin selection.graph.n
  degree:ℕ
  symmetric:∀x y,selection.graph.edge x y=selection.graph.edge y x
  inside:∀x∈selection.mask.members,
    (univ.filter (fun y=>selection.graph.edge x y=true)).card≤degree
  source_degree:(univ.filter (fun y=>selection.graph.edge source y=true)).card≤degree
  target_degree:(univ.filter (fun y=>selection.graph.edge target y=true)).card≤degree
  room:4*degree+1<selection.mask.members.card

namespace Trailer
def raw (p:Trailer):Word:=pair (tally p.degree)
  (pair p.selection.raw (pair (tally p.source.val) (tally p.target.val)))
def problem (p:Trailer):PermissionDenseOrdinary.Instance:=
  ⟨p.selection.child,p.degree,fun x y=>p.symmetric _ _,fun x=>by
    have bound:(univ.filter (fun y=>p.selection.child.edge x y=true)).card≤
        (univ.filter (fun y=>p.selection.graph.edge (Subset.number p.selection.mask.members x) y=true)).card:=by
      apply card_le_card_of_injOn (Subset.number p.selection.mask.members)
      · intro y hy
        exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hy).2⟩
      · exact (Subset.number p.selection.mask.members).injective.injOn
    exact bound.trans (p.inside _ (Subset.numbered_mem p.selection.mask.members x)),p.room⟩
def result (p:Trailer):PermissionDenseOrdinary.State p.problem:=PermissionDenseOrdinary.Cycle.result p.problem
def permutation (p:Trailer):CycleCompletion.Spanning (Fin p.selection.child.n):=
  PermissionDenseOrdinary.Cycle.permutation p.problem
def number (p:Trailer):Fin p.selection.child.n↪Fin p.selection.graph.n:=
  (Subset.number p.selection.mask.members).toEmbedding
def tests (p:Trailer) (e:Fin p.selection.child.n):Bool:=
  !(p.selection.graph.edge p.source (p.number (p.permutation.val e)) ||
    p.selection.graph.edge (p.number e) p.target)

theorem available (p:Trailer):∃e,p.tests e=true:=by
  let badIn:=univ.filter (fun e:Fin p.selection.child.n=>p.selection.graph.edge p.source (p.number (p.permutation.val e))=true)
  let badOut:=univ.filter (fun e:Fin p.selection.child.n=>p.selection.graph.edge (p.number e) p.target=true)
  have incoming:badIn.card≤p.degree:=by
    apply (card_le_card_of_injOn (fun e:Fin p.selection.child.n=>p.number (p.permutation.val e))
      (t:=univ.filter (fun y=>p.selection.graph.edge p.source y=true)) ?_ ?_).trans p.source_degree
    · intro e he;exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp he).2⟩
    · exact (p.number.injective.comp p.permutation.val.injective).injOn
  have outgoing:badOut.card≤p.degree:=by
    apply (card_le_card_of_injOn p.number
      (t:=univ.filter (fun y=>p.selection.graph.edge p.target y=true)) ?_ ?_).trans p.target_degree
    · intro e he
      refine mem_filter.mpr ⟨mem_univ _,?_⟩
      rw [p.symmetric]
      exact (mem_filter.mp he).2
    · exact p.number.injective.injOn
  have bound:=(card_union_le badIn badOut).trans (Nat.add_le_add incoming outgoing)
  have less:(badIn∪badOut).card<(univ:Finset (Fin p.selection.child.n)).card:=by
    rw [card_univ,Fintype.card_fin]
    have room:=p.room
    change 4*p.degree+1<p.selection.child.n at room
    omega
  obtain ⟨e,_,outside⟩:=exists_mem_notMem_of_card_lt_card less
  refine ⟨e,?_⟩
  have a:p.selection.graph.edge p.source (p.number (p.permutation.val e))=false:=
    Bool.eq_false_iff.mpr (fun h=>outside (mem_union_left _ (mem_filter.mpr ⟨mem_univ _,h⟩)))
  have b:p.selection.graph.edge (p.number e) p.target=false:=
    Bool.eq_false_iff.mpr (fun h=>outside (mem_union_right _ (mem_filter.mpr ⟨mem_univ _,h⟩)))
  simp only [tests,a,b,Bool.false_or,Bool.not_false]

def search (p:Trailer):FirstTrue:=⟨⟨p.selection.child.n,p.problem.positive,p.tests⟩,p.available⟩
def chosen (p:Trailer):Fin p.selection.child.n:=p.search.chosen
theorem connectors (p:Trailer):
    p.selection.graph.edge p.source (p.number (p.permutation.val p.chosen))=false ∧
      p.selection.graph.edge (p.number p.chosen) p.target=false:=by
  have h:p.tests p.chosen=true:=p.search.chosen_true
  simpa only [tests,Bool.not_eq_true',Bool.or_eq_false_iff] using h

theorem allowed (p:Trailer) (x:Fin p.selection.child.n):
    p.selection.graph.edge (p.number x) (p.number (p.permutation.val x))=false:=
  PermissionDenseOrdinary.Cycle.allowed p.problem x

theorem problem_file:Computes raw (fun p=>p.problem.raw):=by
  have src:Computes raw raw:=(copy raw).computes
  exact src.first.both (src.second.first.then_ (Selection.child_file.reindex Trailer.selection))

theorem cycle_file:Computes raw (fun p=>p.result.raw):=
  problem_file.then_ (PermissionDenseOrdinary.Cycle.original.reindex problem)

end Trailer
end Paper7.PermissionCoreOrdinary
#print axioms Paper7.PermissionCoreOrdinary.Trailer.connectors
#print axioms Paper7.PermissionCoreOrdinary.Trailer.cycle_file
