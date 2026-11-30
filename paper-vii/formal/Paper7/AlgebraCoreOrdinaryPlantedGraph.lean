import Paper7.AlgebraCoreOrdinaryPlantedFields

/-! Print every original host-matrix entry of the planted graph:
entry edge, the embedded supplied core, the core-to-trailer edge,
all uncut trailer edges, and its final edge to the protected exit. -/
noncomputable section
namespace Paper7.PermissionCoreOrdinary
open Finset Equiv PermissionBridgeOrdinary
open NativeDfsControl NativeDfsControl.Files MainUniform MainUniform.Numbers
open scoped Classical

namespace Planted
def tailCell (z:At) (k:Fin z.1.trailer.selection.child.n):Bool:=
  decide (k≠z.1.trailer.chosen) && decide (z.1.trailer.number k=z.2.1) &&
    decide (z.1.trailer.number (z.1.trailer.permutation.val k)=z.2.2)

theorem tailCell_file:Computes
    (fun z:Σq:At,Fin q.1.trailer.selection.child.n=>pair (query z.1) (tally z.2.val))
    (fun z=>[tailCell z.1 z.2]):=by
  let ctx:=fun z:Σq:At,Fin q.1.trailer.selection.child.n=>pair (query z.1) (tally z.2.val)
  have src:Computes ctx ctx:=(copy ctx).computes
  have data_:Computes ctx (fun z=>z.1.1.trailer.raw):=
    src.first.first.then_ (trailer_file.reindex (fun z:Σq:At,Fin q.1.trailer.selection.child.n=>z.1.1))
  let ask:=fun z:Σq:At,Fin q.1.trailer.selection.child.n=>(⟨z.1.1.trailer,z.2⟩:Trailer.At)
  have whole:Computes ctx (fun z=>Trailer.query (ask z)):=data_.both src.second
  have index:N ctx (fun z=>(z.1.1.trailer.number z.2).val):=whole.then_ (Trailer.index_file.reindex ask)
  have next:N ctx (fun z=>(z.1.1.trailer.number (z.1.1.trailer.permutation.val z.2)).val):=
    whole.then_ (Trailer.successor_file.reindex ask)
  have chosen:N ctx (fun z=>z.1.1.trailer.chosen.val):=
    data_.then_ (Trailer.chosen_file.reindex (fun z:Σq:At,Fin q.1.trailer.selection.child.n=>z.1.1.trailer))
  apply (and_ (and_ (negate (equals src.second chosen)) (equals index src.first.second.first))
    (equals next src.first.second.second)).congr
  intro z
  congr 1
  apply Bool.eq_iff_iff.mpr
  simp [tailCell,Fin.val_inj,and_assoc]

theorem tailPart_file:Computes query
    (fun z=>[decide (∃k:Fin z.1.trailer.selection.child.n,k≠z.1.trailer.chosen ∧
      z.1.trailer.number k=z.2.1 ∧ z.1.trailer.number (z.1.trailer.permutation.val k)=z.2.2)]):=by
  have src:Computes query query:=(copy query).computes
  have data_:=src.first.then_ (trailer_file.reindex Sigma.fst)
  have masks:=data_.then_ (Trailer.mask_file.reindex (fun z:At=>z.1.trailer))
  have dim:N query (fun z=>z.1.trailer.selection.child.n):=
    masks.then_ (Mask.count_file.reindex (fun z:At=>z.1.trailer.selection.mask))
  have values:=table_write query (fun z=>z.1.trailer.selection.child.n) tailCell dim tailCell_file
  apply (table_exists (fun z:At=>z.1.trailer.selection.child.n) tailCell values).congr
  intro z
  simp only [tailCell,Bool.and_eq_true,decide_eq_true_eq,and_assoc]

def graph (p:Planted):GraphFile:=⟨p.plant.input.host.n,fun x y=>
  decide (x=p.first ∧ y=p.intoCore) ||
  decide (∃i j,p.image i=x ∧ p.image j=y ∧ p.core.edge i j=true) ||
  decide (x=p.fromCore ∧ y=p.intoTail) ||
  decide (∃k:Fin p.trailer.selection.child.n,k≠p.trailer.chosen ∧
    p.trailer.number k=x ∧ p.trailer.number (p.trailer.permutation.val k)=y) ||
  decide (x=p.fromTail ∧ y=p.last)⟩

theorem cell_file:Computes query (fun z=>[z.1.graph.edge z.2.1 z.2.2]):=by
  have src:Computes query query:=(copy query).computes
  have a:=src.first.then_ (first_file.reindex Sigma.fst)
  have b:=src.first.then_ (intoCore_file.reindex Sigma.fst)
  have c:=src.first.then_ (fromCore_file.reindex Sigma.fst)
  have d:=src.first.then_ (intoTail_file.reindex Sigma.fst)
  have e:=src.first.then_ (fromTail_file.reindex Sigma.fst)
  have f:=src.first.then_ (last_file.reindex Sigma.fst)
  have entry:=and_ (equals src.second.first a) (equals src.second.second b)
  have middle:=and_ (equals src.second.first c) (equals src.second.second d)
  have finish:=and_ (equals src.second.first e) (equals src.second.second f)
  apply (or_ (or_ (or_ (or_ entry corePart_file) middle) tailPart_file) finish).congr
  intro z
  simp only [graph,Bool.decide_and,Fin.val_inj]

theorem original:Computes raw (fun p=>p.graph.raw):=
  GraphFile.write raw graph (copy raw).computes.first.first.first.first cell_file

end Planted
end Paper7.PermissionCoreOrdinary
#print axioms Paper7.PermissionCoreOrdinary.Planted.original
