import Paper7.AlgebraBridgeOrdinarySearch
import Paper7.AlgebraBridgeOrdinaryBridge
import Paper7.AlgebraPermissionBridgeFind

/-! The ordinary graph-only finder writes the actual bridge bitmap
then sequentially scans it in the original lexicographic vertex-pair
order. The returned index agrees with the proof-indexed original find. -/
noncomputable section
namespace Paper7.PermissionBridgeOrdinary
open NativeDfsControl NativeDfsControl.Files MainUniform.Numbers

namespace GraphFile
def bridges (g:GraphFile):GraphFile:=⟨g.n,PermissionBridgeCycles.isBridge g.edge⟩

theorem bridges_file:Computes raw (fun g=>g.bridges.raw):=by
  let q:=fun p:Σg:GraphFile,Fin g.n×Fin g.n=>(⟨p.1,p.2.1,p.2.2⟩:ArcQuery)
  exact write raw bridges (dimension raw id (copy raw).computes) (ArcQuery.bridge.reindex q)
end GraphFile

theorem pairs_fin (n:ℕ):PermissionBridgeFind.pairs (Fin n)=
    (List.finRange (n*n)).map finProdFinEquiv.symm:=by
  unfold PermissionBridgeFind.pairs
  rw [Fin.sort_univ]
  simp only [List.finRange,List.flatMap_def,List.map_ofFn]
  rw [List.ofFn_mul]
  apply congrArg List.flatten
  apply congrArg List.ofFn
  funext i
  apply congrArg List.ofFn
  funext j
  have code (h:i.val*n+j.val<n*n):(⟨i.val*n+j.val,h⟩:Fin (n*n))=finProdFinEquiv (i,j):=by
    apply Fin.ext
    change i.val*n+j.val=j.val+n*i.val
    ring
  dsimp only [Function.comp_apply]
  rw [code,Equiv.symm_apply_apply]

theorem erase_find (g:GraphFile):
    (PermissionBridgeFind.find g.edge).map Subtype.val=
      (PermissionBridgeFind.pairs (Fin g.n)).find? (fun e=>PermissionBridgeCycles.isBridge g.edge e.1 e.2):=by
  unfold PermissionBridgeFind.find
  split
  next h=>exact h.symm
  next e h=>exact h.symm

namespace ReachQuery
def search (p:ReachQuery):Search:=
  ⟨p.graph.n*p.graph.n,Nat.mul_pos (Nat.zero_lt_of_lt p.root.isLt) (Nat.zero_lt_of_lt p.root.isLt),p.graph.bridges.cells⟩
def foundPair (p:ReachQuery):Option (Fin p.graph.n×Fin p.graph.n):=
  ((p.search).found (p.search).n).map finProdFinEquiv.symm

theorem found_original (p:ReachQuery):foundPair p=(PermissionBridgeFind.find p.graph.edge).map Subtype.val:=by
  rw [erase_find,pairs_fin,List.find?_map]
  unfold foundPair
  rw [Search.complete]
  rfl

theorem bridge_index:N raw (fun p=>p.search.record p.search.n):=by
  have src:Computes raw raw:=(copy raw).computes
  have dim:N raw (fun p=>p.graph.n):=src.first.first
  have tests:Computes raw (fun p=>table p.graph.bridges.cells):=
    (src.first.then_ (GraphFile.bridges_file.reindex ReachQuery.graph)).second
  exact ((mul dim dim).both tests).then_ (Search.computed.reindex search)

def bridgeCode (p:ReachQuery):ℕ:=
  (PermissionBridgeFind.find p.graph.edge).elim 0 (fun e=>(finProdFinEquiv e.val).val+1)

theorem record_original (p:ReachQuery):p.search.record p.search.n=p.bridgeCode:=by
  have h:=congrArg (fun t:Option (Fin p.graph.n×Fin p.graph.n)=>
    t.elim 0 (fun e=>(finProdFinEquiv e).val+1)) (found_original p)
  have left:(p.foundPair).elim 0 (fun e=>(finProdFinEquiv e).val+1)=p.search.record p.search.n:=by
    unfold foundPair Search.record
    cases p.search.found p.search.n with
    | none=>rfl
    | some i=>
      change (finProdFinEquiv (finProdFinEquiv.symm i)).val+1=i.val+1
      rw [Equiv.apply_symm_apply]
  have right:((PermissionBridgeFind.find p.graph.edge).map Subtype.val).elim 0
      (fun e=>(finProdFinEquiv e).val+1)=p.bridgeCode:=by
    unfold bridgeCode
    cases PermissionBridgeFind.find p.graph.edge <;>rfl
  exact left.symm.trans (h.trans right)

theorem original_find:N raw bridgeCode:=bridge_index.congr (fun p=>congrArg tally (record_original p))

end ReachQuery
end Paper7.PermissionBridgeOrdinary
#print axioms Paper7.PermissionBridgeOrdinary.ReachQuery.found_original
#print axioms Paper7.PermissionBridgeOrdinary.ReachQuery.original_find
