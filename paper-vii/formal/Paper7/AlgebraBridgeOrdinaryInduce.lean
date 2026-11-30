import Paper7.AlgebraBridgeOrdinaryMask
import Paper7.AlgebraBridgeOrdinaryGraphOps
import Paper7.AlgebraBridgeOrdinaryWidths
import Paper7.AlgebraPermissionBridgeReindex

/-! Print an actual compact induced adjacency file in increasing
original vertex order. Endpoint indices are recovered from physical
prefix counts. The numbered child represents exactly the original
restricted graph and therefore preserves its endpoint path count. -/
noncomputable section
namespace Paper7.PermissionBridgeOrdinary
open NativeDfsControl NativeDfsControl.Files MainUniform MainUniform.Numbers

structure Selection where
  graph:GraphFile
  positive:0<graph.n
  active:Fin graph.n→Bool

namespace Selection
def mask (p:Selection):Mask:=⟨p.graph.n,p.positive,p.active⟩
def raw (p:Selection):Word:=pair p.graph.raw (table p.active)
def child (p:Selection):GraphFile:=
  ⟨p.mask.members.card,fun i j=>p.graph.edge (Subset.number p.mask.members i) (Subset.number p.mask.members j)⟩

theorem mask_file:Computes raw (fun p=>p.mask.raw):=
  (copy raw).computes.first.first.both (copy raw).computes.second

theorem child_file:Computes raw (fun p=>p.child.raw):=by
  have dim:N raw (fun p=>p.child.n):=mask_file.then_ (Mask.count_file.reindex mask)
  let A:=Σp:Selection,Fin p.child.n×Fin p.child.n
  let ctx:=fun p:A=>pair p.1.raw (pair (tally p.2.1.val) (tally p.2.2.val))
  have src:Computes ctx ctx:=(copy ctx).computes
  have current:Computes ctx (fun p=>p.1.mask.raw):=src.first.then_ (mask_file.reindex Sigma.fst)
  have row:=Mask.select_file ctx (fun p=>p.1.mask) current (fun p=>p.2.1) src.second.first
  have col:=Mask.select_file ctx (fun p=>p.1.mask) current (fun p=>p.2.2) src.second.second
  have entry:=GraphFile.read_edge ctx (fun p=>p.1.graph) src.first.first
    (fun p=>Subset.number p.1.mask.members p.2.1) (fun p=>Subset.number p.1.mask.members p.2.2) row col
  exact GraphFile.write raw child dim entry

theorem child_size (p:Selection):p.child.n≤p.graph.n:=by
  exact (Finset.card_le_univ p.mask.members).trans_eq (Fintype.card_fin _)
end Selection

structure Subproblem where
  selection:Selection
  first:Fin selection.graph.n
  second:Fin selection.graph.n
  first_in:first∈selection.mask.members
  second_in:second∈selection.mask.members
  total:ℕ
  bounded:selection.graph.n≤total

namespace Subproblem
def raw (p:Subproblem):Word:=
  pair (tally p.total) (pair p.selection.raw (pair (tally p.first.val) (tally p.second.val)))
def enum (p:Subproblem):Fin p.selection.child.n≃p.selection.mask.members:=
  (p.selection.mask.members.orderIsoOfFin rfl).toEquiv
def a (p:Subproblem):Fin p.selection.child.n:=p.enum.symm ⟨p.first,p.first_in⟩
def d (p:Subproblem):Fin p.selection.child.n:=p.enum.symm ⟨p.second,p.second_in⟩
def child (p:Subproblem):Endpoint:=
  ⟨p.total,⟨p.selection.child,p.a,p.d⟩,p.selection.child_size.trans p.bounded⟩

theorem enum_val (p:Subproblem) (i:Fin p.selection.child.n):
    (p.enum i).val=Subset.number p.selection.mask.members i:=rfl

theorem first_rank (p:Subproblem):p.a.val=Subset.position p.selection.mask.members p.first:=by
  have e:Subset.number p.selection.mask.members p.a=p.first:=
    congrArg Subtype.val (p.enum.apply_symm_apply ⟨p.first,p.first_in⟩)
  rw [←e,Subset.position_number]

theorem second_rank (p:Subproblem):p.d.val=Subset.position p.selection.mask.members p.second:=by
  have e:Subset.number p.selection.mask.members p.d=p.second:=
    congrArg Subtype.val (p.enum.apply_symm_apply ⟨p.second,p.second_in⟩)
  rw [←e,Subset.position_number]

theorem original:Computes raw (fun p=>p.child.raw):=by
  have src:Computes raw raw:=(copy raw).computes
  have actual:Computes raw (fun p=>p.selection.raw):=src.second.first
  have masks:Computes raw (fun p=>p.selection.mask.raw):=actual.then_ (Selection.mask_file.reindex Subproblem.selection)
  have rows:=actual.then_ (Selection.child_file.reindex Subproblem.selection)
  have start:N raw (fun p=>p.a.val):=
    (Mask.position_file raw (fun p=>p.selection.mask) masks Subproblem.first src.second.second.first).congr
      (fun p=>congrArg tally (p.first_rank).symm)
  have finish:N raw (fun p=>p.d.val):=
    (Mask.position_file raw (fun p=>p.selection.mask) masks Subproblem.second src.second.second.second).congr
      (fun p=>congrArg tally (p.second_rank).symm)
  exact src.first.both (rows.both (start.both finish))

theorem actual_count (p:Subproblem):
    (PermissionBridgeBrute.paths p.child.query.graph.edge p.child.query.first p.child.query.second).card=
      (PermissionBridgeBrute.paths
        (fun x y:p.selection.mask.members=>p.selection.graph.edge x.val y.val)
        ⟨p.first,p.first_in⟩ ⟨p.second,p.second_in⟩).card:=by
  let G:=fun x y:p.selection.mask.members=>p.selection.graph.edge x.val y.val
  have same (x y:p.selection.mask.members):p.selection.child.edge (p.enum.symm x) (p.enum.symm y)=G x y:=by
    change p.selection.graph.edge (p.enum (p.enum.symm x)).val (p.enum (p.enum.symm y)).val=G x y
    rw [Equiv.apply_symm_apply,Equiv.apply_symm_apply]
  exact PermissionBridgeReindex.counts p.enum.symm G p.selection.child.edge same
    ⟨p.first,p.first_in⟩ ⟨p.second,p.second_in⟩

end Subproblem
end Paper7.PermissionBridgeOrdinary
#print axioms Paper7.PermissionBridgeOrdinary.Selection.child_file
#print axioms Paper7.PermissionBridgeOrdinary.Subproblem.original
#print axioms Paper7.PermissionBridgeOrdinary.Subproblem.actual_count
