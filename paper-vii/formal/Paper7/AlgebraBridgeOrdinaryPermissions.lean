import Paper7.AlgebraBridgeOrdinaryPermissionFile

/-! Form every true adjacency bit by reading all actual positive
permission copies, then execute the full graph-only terminal. The
input contains only the original numbered sign array and dimensions. -/
noncomputable section
namespace Paper7.PermissionBridgeOrdinary
open NativeDfsControl NativeDfsControl.Files MainUniform MainUniform.Numbers

namespace PermissionFile
abbrev Cell:=Σp:PermissionFile,Fin (p.d+1)×Fin (p.d+1)
def cellSource (p:Cell):Word:=pair p.1.raw (pair (tally p.2.1.val) (tally p.2.2.val))
def diagonal (p:Cell):Bool:=decide (p.2.1=p.2.2)

theorem cell_file:Computes cellSource (fun p=>[p.1.graph.edge p.2.1 p.2.2]):=by
  have src:Computes cellSource cellSource:=(copy cellSource).computes
  have flag:Computes cellSource (fun p=>[diagonal p]):=
    (equals src.second.first src.second.second).congr (fun p=>by simp only [diagonal,Fin.val_inj])
  let L:Type:={p:Cell//diagonal p=false}
  let R:Type:={p:Cell//diagonal p=true}
  let s:=cellSource∘Subtype.val (p:=fun p:Cell=>diagonal p=false)
  have ne (p:L):p.val.2.1≠p.val.2.2:=of_decide_eq_false p.property
  let edge:=fun p:L=>(⟨p.val.2,decide_eq_true (ne p)⟩:CopyCuts.Edge (p.val.1.d+1))
  let values:=fun (p:L) (j:Fin p.val.1.K)=>p.val.1.signs (edge p,j)
  have no:Computes s (fun p=>[p.val.1.graph.edge p.val.2.1 p.val.2.2]):=by
    have original_:Computes s s:=(copy s).computes
    have copies:N s (fun p=>p.val.1.K):=original_.first.second.first
    let A:=Σp:L,Fin p.val.1.K
    let ctx:=fun p:A=>pair (s p.1) (tally p.2.val)
    have file:Computes ctx ctx:=(copy ctx).computes
    let ask:=fun p:A=>(⟨p.1.val.1,(edge p.1,p.2)⟩:PortQuery)
    have query:Computes ctx (portSource∘ask):=
      file.first.first.both (file.first.second.first.both (file.first.second.second.both file.second))
    have entry:Computes ctx (fun p=>[values p.1 p.2]):=query.then_ (port_file.reindex ask)
    have bits:=table_write s (fun p=>p.val.1.K) values copies entry
    apply (table_every (fun p=>p.val.1.K) values copies bits).congr
    intro p
    change [decide (∀j,values p j=true)]=
      [PermissionBridgeTerminal.originalGraph p.val.1.signs p.val.2.1 p.val.2.2]
    rw [PermissionBridgeTerminal.originalGraph,dif_pos (ne p)]
  have yes:Computes (cellSource∘Subtype.val (p:=fun p:Cell=>diagonal p=true))
      (fun p=>[p.val.1.graph.edge p.val.2.1 p.val.2.2]):=by
    apply (constant _ [false]).computes.congr
    intro p
    have eq:p.val.2.1=p.val.2.2:=of_decide_eq_true p.property
    simp only [graph,PermissionBridgeTerminal.originalGraph,eq,ne_eq,not_true_eq_false,dif_neg,not_false_eq_true]
  exact cases_file cellSource _ diagonal flag no yes

theorem graph_file:Computes raw (fun p=>p.graph.raw):=
  GraphFile.write raw graph (copy raw).computes.first cell_file

theorem query_file:Computes raw (fun p=>p.query.raw):=
  graph_file.both (copy raw).computes.second.second.first

theorem original:Computes raw (fun p=>reply (width (p.d+1)) p.query.terminal):=
  query_file.then_ (ReachQuery.terminal_file.reindex query)

theorem counted (p:PermissionFile) (large:2≤p.d+1) (k:ℕ) (yes:p.query.terminal=some k):
    k=CopyCuts.countCNF p.root p.signs:=by
  have h:=p.query.terminal_sound k yes
  refine h.trans (PermissionCoreModels.count p.root p.signs
    (fun x y=>PermissionBridgeTerminal.originalGraph p.signs x y=true) large ?_).symm
  intro e
  have ne:e.val.1≠e.val.2:=of_decide_eq_true e.property
  simp only [PermissionBridgeTerminal.originalGraph,dif_pos ne,decide_eq_true_eq]

theorem complete (p:PermissionFile) (large:2≤p.d+1) (u v:Fin (p.d+1))
    (present:p.graph.edge u v=true) (level:Fin (p.d+1)→ℕ)
    (law:PermissionBridgeLayout.Shape (PermissionBridgeReach.delete p.graph.edge u v) level)
    (varies:∃b,level b≠level v):p.query.terminal=some (CopyCuts.countCNF p.root p.signs):=by
  have h:=p.query.terminal_complete u v present level law varies
  exact h.trans (congrArg some (p.counted large _ h))

end PermissionFile
end Paper7.PermissionBridgeOrdinary
#print axioms Paper7.PermissionBridgeOrdinary.PermissionFile.original
#print axioms Paper7.PermissionBridgeOrdinary.PermissionFile.counted
#print axioms Paper7.PermissionBridgeOrdinary.PermissionFile.complete
