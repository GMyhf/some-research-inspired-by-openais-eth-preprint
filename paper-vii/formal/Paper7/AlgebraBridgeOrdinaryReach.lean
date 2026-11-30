import Paper7.AlgebraBridgeOrdinarySpread

/-! The graph-only reachability algorithm runs on one ordinary file
machine. A measured unary counter controls exactly n simultaneous
expansions of a real n-bit membership bank. Every state and round is
bounded by the length of the original graph file. -/
noncomputable section
namespace Paper7.PermissionBridgeOrdinary
open NativeDfsControl NativeDfsControl.Files MainUniform MainUniform.Numbers

structure ReachQuery where
  graph:GraphFile
  root:Fin graph.n

namespace ReachQuery
def raw (p:ReachQuery):Word:=pair p.graph.raw (tally p.root.val)
def bank (p:ReachQuery) (j:ℕ):Word:=table (wave p.graph p.root j)
def ready (p:ReachQuery):Word:=pair p.raw (p.bank 0)
def frame (p:ReachQuery) (j:ℕ):Word:=pair p.raw (pair (tally j) (p.bank j))
abbrev Live:=Σp:ReachQuery,Fin p.graph.n
def current (p:Live):Word:=p.1.frame p.2.val

theorem seed:Computes raw (fun p=>p.bank 0):=by
  let query:=fun p:Σq:ReachQuery,Fin q.graph.n=>pair p.1.raw (tally p.2.val)
  have src:Computes query query:=(copy query).computes
  have item:Computes query (fun p=>[wave p.1.graph p.1.root 0 p.2]):=by
    apply (equals src.second src.first.second).congr
    intro p;simp only [wave,Fin.val_inj]
  exact table_write raw (fun p=>p.graph.n) (fun p=>wave p.graph p.root 0)
    (GraphFile.dimension raw ReachQuery.graph (copy raw).computes.first) item

theorem step:Computes current
    (fun p=>decide (p.2.val+1=p.1.graph.n)::p.1.frame (p.2.val+1)):=by
  let src:Computes current current:=(copy current).computes
  have original_:Computes current (fun p=>p.1.raw):=src.first
  have graph:Computes current (fun p=>p.1.graph.raw):=original_.first
  have counter:N current (fun p=>p.2.val):=src.second.first
  have old:Computes current (fun p=>p.1.bank p.2.val):=src.second.second
  let mask:=fun p:Live=>(⟨p.1.graph,wave p.1.graph p.1.root p.2.val⟩:Masked)
  have advanced:Computes current (fun p=>p.1.bank (p.2.val+1)):=
    (graph.both old).then_ (Masked.step.reindex mask)
  have inc:=plus counter (const current 1)
  have n:=GraphFile.dimension current (fun p=>p.1.graph) graph
  exact ((equals inc n).append (original_.both (inc.both advanced))).congr (fun _=>rfl)

theorem dimension_bound (p:ReachQuery):p.graph.n≤p.raw.length:=by
  simp only [raw,NativeDfsLeaf.Product.pair_size,GraphFile.size,tally,List.length_replicate]
  omega

theorem state_size (p:ReachQuery) (j:ℕ) (inside:j≤p.graph.n):
    (p.frame j).length≤8*(p.ready.length+1)^1:=by
  have h:=dimension_bound p
  simp only [frame,ready,NativeDfsLeaf.Product.pair_size,bank,table_size,tally,List.length_replicate,pow_one]
  omega

theorem computed:Computes raw (fun p=>p.bank p.graph.n):=by
  have start:Prints ready (fun p=>p.frame 0):=
    (copy ready).first.both ((constant ready []).both (copy ready).second)
  have finish:Prints (fun p:ReachQuery=>p.frame p.graph.n) (fun p=>p.bank p.graph.n):=
    (copy _).second.second
  have rounds (p:ReachQuery):p.graph.n≤1*(p.ready.length+1)^1:=by
    have h:=dimension_bound p
    simp only [ready,NativeDfsLeaf.Product.pair_size,Nat.one_mul,pow_one]
    omega
  have loop:=Loops.bounded ready (fun p=>p.bank p.graph.n) (fun p=>p.graph.n) frame
    (fun p=>Nat.zero_lt_of_lt p.root.isLt) 8 1 state_size 1 1 rounds start finish step
  exact ((copy raw).computes.both seed).then_ loop

theorem original:Computes raw
    (fun p=>table (fun y=>decide (y∈PermissionBridgeReach.component p.graph.edge p.root))):=by
  apply computed.congr
  intro p
  apply congrArg table
  funext y
  apply Bool.eq_iff_iff.mpr
  simpa only [decide_eq_true_eq,PermissionBridgeReach.component,Fintype.card_fin]
    using wave_membership p.graph p.root y p.graph.n

end ReachQuery
end Paper7.PermissionBridgeOrdinary
#print axioms Paper7.PermissionBridgeOrdinary.ReachQuery.computed
#print axioms Paper7.PermissionBridgeOrdinary.ReachQuery.original
