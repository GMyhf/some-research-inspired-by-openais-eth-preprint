import Paper7.AlgebraBridgeOrdinaryWidths
import Paper7.AlgebraBridgeOrdinaryCases
import Paper7.AlgebraBridgeOrdinaryLeafTests

/-! The entire original endpoint leaf is one ordinary file program.
Its tiny branch reads a complete six-vertex table; its large branch
tests the actual clique cells and computes the factorial in binary.
All answers have a shared nonoverflowing width based on the original
graph, and a real one-bit flag distinguishes unknown from zero. -/
noncomputable section
namespace Paper7.PermissionBridgeOrdinary
open NativeDfsControl NativeDfsControl.Files MainUniform MainUniform.Numbers

theorem local_tiny (p:ArcQuery) (small:p.graph.n≤6):
    PermissionBridgeLocal.localCount p.graph.edge p.first p.second=
      some (PermissionBridgeBrute.paths p.graph.edge p.first p.second).card:=by
  by_cases same:p.first=p.second
  · have count:(PermissionBridgeBrute.paths p.graph.edge p.first p.second).card=
        if p.graph.n=1 then 1 else 0:=by
      rw [same,PermissionBridgeBrute.path_count]
      simpa only [Fintype.card_fin] using PermissionBridgeLocal.same p.graph.edge p.second
    simp only [PermissionBridgeLocal.localCount,if_pos same,Fintype.card_fin,count]
  · simp only [PermissionBridgeLocal.localCount,if_neg same,Fintype.card_fin,if_pos small]

namespace Endpoint
def smallFlag (p:Endpoint):Bool:=decide (p.query.graph.n≤6)

theorem small_test:Computes raw (fun p=>[smallFlag p]):=by
  apply (negate (lt_ (const raw 6) dimension)).congr
  intro p
  apply congrArg (fun b=>[b])
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.not_eq_true',decide_eq_false_iff_not,smallFlag,decide_eq_true_eq]
  omega

abbrev Small:={p:Endpoint//smallFlag p=true}
abbrev Big:={p:Endpoint//smallFlag p=false}

theorem small_leaf:Computes (raw∘Subtype.val (p:=fun p=>smallFlag p=true))
    (fun p=>reply (width p.val.total)
      (PermissionBridgeLocal.localCount p.val.query.graph.edge p.val.query.first p.val.query.second)):=by
  let s:=raw∘Subtype.val (p:=fun p=>smallFlag p=true)
  let q:=fun p:Small=>p.val.query
  have small (p:Small):(q p).graph.n≤6:=of_decide_eq_true p.property
  have src:Computes s (fun p=>(q p).raw):=(copy s).computes.second
  have count_:=Tiny.original_paths s q small src
  have w:N s (fun p=>width p.val.total):=width_file.reindex Subtype.val
  have number:=Words.nat_word s (fun p=>width p.val.total)
    (fun p=>(PermissionBridgeBrute.paths (q p).graph.edge (q p).first (q p).second).card)
    (fun p=>count_fits p.val) w count_
  apply ((constant s [true]).computes.append number).congr
  intro p
  rw [local_tiny p.val.query (small p)]
  simp only [reply,Option.isSome_some,Option.getD_some,List.cons_append,List.nil_append,Int.cast_natCast,q]

theorem big_leaf:Computes (raw∘Subtype.val (p:=fun p=>smallFlag p=false))
    (fun p=>reply (width p.val.total)
      (PermissionBridgeLocal.localCount p.val.query.graph.edge p.val.query.first p.val.query.second)):=by
  let s:=raw∘Subtype.val (p:=fun p=>smallFlag p=false)
  let q:=fun p:Big=>p.val.query
  have src:Computes s s:=(copy s).computes
  have equals_:Computes s (fun p=>[decide ((q p).first=(q p).second)]):=
    (equals src.second.second.first src.second.second.second).congr (fun p=>by simp only [Fin.val_inj,q])
  have complete:=src.second.then_ (ArcQuery.clique_file.reindex q)
  have simple:=Loops.choose complete (factorial_reply.reindex Subtype.val) (none_reply.reindex Subtype.val)
  apply (Loops.choose equals_ (zero_reply.reindex Subtype.val) simple).congr
  intro p
  have large:¬p.val.query.graph.n≤6:=of_decide_eq_false p.property
  have ne:p.val.query.graph.n≠1:=by omega
  dsimp only [q,Function.comp_apply]
  simp only [decide_eq_true_eq,PermissionBridgeLocal.localCount,Fintype.card_fin,if_neg large,if_neg ne]
  split_ifs <;>rfl

theorem local_file:Computes raw
    (fun p=>reply (width p.total)
      (PermissionBridgeLocal.localCount p.query.graph.edge p.query.first p.query.second)):=
  cases_file raw _ smallFlag small_test big_leaf small_leaf

theorem original_leaf:Computes raw
    (fun p=>reply (width p.total)
      (PermissionBridgeLeaf.leaf p.query.graph.edge p.query.first p.query.second)):=by
  have passed:Computes raw (fun p=>[PermissionBridgeLeaf.passes p.query.graph.edge p.query.first p.query.second]):=
    (copy raw).computes.second.then_ (ArcQuery.passes_file.reindex Endpoint.query)
  apply (Loops.choose passed local_file zero_reply).congr
  intro p
  unfold PermissionBridgeLeaf.leaf
  split_ifs <;>rfl

end Endpoint
end Paper7.PermissionBridgeOrdinary
#print axioms Paper7.PermissionBridgeOrdinary.Endpoint.local_file
#print axioms Paper7.PermissionBridgeOrdinary.Endpoint.original_leaf
