import Paper7.AlgebraBridgeOrdinaryBranch
import Paper7.NativeValueTotalFile

/-! A complete graph-only node instruction is a real ordinary file
program. It executes the original leaf first, locates the original
first bridge only when needed, and returns the actual finish/fork
record. Neither leaf replies nor bridge witnesses are source fields. -/
noncomputable section
namespace Paper7.PermissionBridgeOrdinary
open NativeDfsControl NativeDfsControl.Files MainUniform MainUniform.Numbers

namespace Endpoint
def rootQuery (p:Endpoint):ReachQuery:=⟨p.query.graph,p.query.first⟩
def after (p:Endpoint):Action:=
  match h:PermissionBridgeFind.find p.query.graph.edge with
  | none=>.finish none
  | some e=>Found.branch ⟨p,e,h⟩

theorem has_bridge:Computes raw
    (fun p=>[(PermissionBridgeFind.find p.query.graph.edge).isSome]):=by
  have src:Computes raw raw:=(copy raw).computes
  have index:N raw (fun p=>p.rootQuery.bridgeCode):=
    (src.second.first.both src.second.second.first).then_ (ReachQuery.original_find.reindex rootQuery)
  apply (lt_ (const raw 0) index).congr
  intro p
  change [decide (0<(PermissionBridgeFind.find p.query.graph.edge).elim 0
    (fun e=>(finProdFinEquiv e.val).val+1))]=_
  cases PermissionBridgeFind.find p.query.graph.edge <;>simp

theorem after_file:Computes raw (fun p=>Action.word p.total p.after):=by
  let L:Type:={p:Endpoint//PermissionBridgeFind.find p.query.graph.edge=none}
  let out:=fun p:Endpoint=>Action.word p.total p.after
  have left:Computes (raw∘Subtype.val (p:=fun p=>PermissionBridgeFind.find p.query.graph.edge=none))
      (out∘Subtype.val):=by
    let s:=raw∘Subtype.val (p:=fun p=>PermissionBridgeFind.find p.query.graph.edge=none)
    apply ((constant s [false]).computes.append (none_reply.reindex Subtype.val)).congr
    intro p
    dsimp only [out,Function.comp_apply,after]
    split
    · rfl
    · rename_i e he
      rw [p.property] at he
      cases he
  have right:Computes (raw∘Found.endpoint) (out∘Found.endpoint):=by
    apply Found.branch_file.congr
    intro p
    dsimp only [out,Function.comp_apply,after]
    split
    · rename_i he
      rw [p.selected] at he
      cases he
    · rename_i e he
      have eq : e=p.edge:=Option.some.inj (he.symm.trans p.selected)
      subst e
      rfl
  apply Computes.partition raw out (fun p=>(PermissionBridgeFind.find p.query.graph.edge).isSome)
    (NativeValueOracle.Capped.totalize has_bridge) (Subtype.val (p:=fun p=>PermissionBridgeFind.find p.query.graph.edge=none))
    Found.endpoint left right
  intro p
  cases h:PermissionBridgeFind.find p.query.graph.edge with
  | none=>exact .inl ⟨(⟨p,h⟩:L),rfl,rfl⟩
  | some e=>exact .inr ⟨⟨p,e,h⟩,rfl,rfl⟩

def leafValue (p:Endpoint):Option ℕ:=PermissionBridgeLeaf.leaf p.query.graph.edge p.query.first p.query.second
def inspect (p:Endpoint):Action:=
  match p.leafValue with
  | none=>p.after
  | some k=>.finish (some k)

theorem leaf_flag:Computes raw (fun p=>[p.leafValue.isSome]):=
  original_leaf.then_ (NativeDfsLeaf.MaskFile.takeBit (fun p:Endpoint=>p.leafValue.isSome)
    (fun p=>NativeBinary.encode (width p.total) ((p.leafValue.getD 0):FinitePrecision.Word (width p.total)))).computes

structure Known where
  endpoint:Endpoint
  value:ℕ
  yes:endpoint.leafValue=some value

theorem original_node:Computes raw (fun p=>Action.word p.total p.inspect):=by
  let L:Type:={p:Endpoint//p.leafValue=none}
  let out:=fun p:Endpoint=>Action.word p.total p.inspect
  have left:Computes (raw∘Subtype.val (p:=fun p=>p.leafValue=none)) (out∘Subtype.val):=by
    apply (after_file.reindex Subtype.val).congr
    intro p
    simp only [out,Function.comp_apply,inspect,p.property]
  have right:Computes (raw∘Known.endpoint) (out∘Known.endpoint):=by
    let s:=raw∘Known.endpoint
    apply ((constant s [false]).computes.append (original_leaf.reindex Known.endpoint)).congr
    intro p
    change false::reply (width p.endpoint.total) p.endpoint.leafValue=out p.endpoint
    simp only [out,inspect,p.yes,Action.word]
  apply Computes.partition raw out (fun p=>p.leafValue.isSome)
    (NativeValueOracle.Capped.totalize leaf_flag) (Subtype.val (p:=fun p=>p.leafValue=none)) Known.endpoint left right
  intro p
  cases h:p.leafValue with
  | none=>exact .inl ⟨(⟨p,h⟩:L),rfl,rfl⟩
  | some k=>exact .inr ⟨⟨p,k,h⟩,rfl,rfl⟩

end Endpoint
end Paper7.PermissionBridgeOrdinary
#print axioms Paper7.PermissionBridgeOrdinary.Endpoint.after_file
#print axioms Paper7.PermissionBridgeOrdinary.Endpoint.original_node
