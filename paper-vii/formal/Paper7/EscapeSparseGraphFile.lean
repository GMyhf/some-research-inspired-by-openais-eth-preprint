import Paper7.EscapeSparseCycle
import Paper7.AlgebraBridgeOrdinaryReach
import Paper7.AlgebraBridgeOrdinaryGraphOps
import Paper7.MainUniformSparseLogic

/-! An ordinary bit machine reads first the two directed incidence rows per
vertex, then the whole reachability bank obtained by expanding the root. -/
noncomputable section
namespace Paper7.EscapeSparse.GraphFile
open NativeDfsControl NativeDfsControl.Files MainUniform MainUniform.Numbers
open PermissionBridgeOrdinary MainUniform.SumDispatch
open scoped Classical

abbrev At:=Σp:ReachQuery,Fin p.graph.n
abbrev Probe:=Σp:At,Fin p.1.graph.n
def atFile (p:At):Word:=pair p.1.raw (tally p.2.val)
def probeFile (p:Probe):Word:=pair (atFile p.1) (tally p.2.val)
def row (forward:Bool) (p:At) (j:Fin p.1.graph.n):Bool:=
  if forward then p.1.graph.edge p.2 j else p.1.graph.edge j p.2

theorem entry (forward:Bool):Computes probeFile (fun i=>[row forward i.1 i.2]):=by
  let s:=probeFile
  have src:Computes s s:=(copy s).computes
  have g:Computes s (fun p=>p.1.1.graph.raw):=src.first.first.first
  cases forward with
  | false=>exact PermissionBridgeOrdinary.GraphFile.read_edge s _ g Sigma.snd (fun i=>i.1.2) src.second src.first.second
  | true=>exact PermissionBridgeOrdinary.GraphFile.read_edge s _ g (fun i=>i.1.2) Sigma.snd src.first.second src.second

theorem degree (forward:Bool):SparseLogic.Test atFile (fun i=>∃!j,row forward i j=true):=by
  have dim:N atFile (fun i=>i.1.graph.n):=(copy atFile).computes.first.first.first
  have cell:SparseLogic.Test probeFile (fun i=>row forward i.1 i.2=true):=by
    apply (entry forward).congr
    intro i;cases h:row forward i.1 i.2 <;> simp [h,SparseLogic.truth]
  have val:=SparseLogic.count dim (fun i j=>row forward i j=true) cell
  apply SparseLogic.replace (SparseLogic.natural val (const atFile 1))
  intro i
  rw [Fintype.existsUnique_iff_card_one]
  simp only [SparseLogic.yes]

theorem degrees (forward:Bool):SparseLogic.Test ReachQuery.raw
    (fun p=>∀v,∃!j,row forward ⟨p,v⟩ j=true):=
  SparseLogic.all (s:=ReachQuery.raw) (n:=fun p:ReachQuery=>p.graph.n) (copy ReachQuery.raw).computes.first.first
    (fun p v=>∃!j,row forward ⟨p,v⟩ j=true) (degree forward)

theorem reached:SparseLogic.Test ReachQuery.raw (fun p=>∀j,j∈PermissionBridgeReach.component p.graph.edge p.root):=by
  have dim:N ReachQuery.raw (fun p=>p.graph.n):=(copy ReachQuery.raw).computes.first.first
  let f:=fun (p:ReachQuery) (j:Fin p.graph.n)=>decide (j∈PermissionBridgeReach.component p.graph.edge p.root)
  apply (table_every (fun p:ReachQuery=>p.graph.n) f dim ReachQuery.original).congr
  intro p;simp only [f,SparseLogic.same,SparseLogic.yes]

theorem ordinary:Computes ReachQuery.raw (fun p=>[decide (passes p.graph.edge p.root)]):=by
  apply (SparseLogic.and_ (degrees true) (SparseLogic.and_ (degrees false) reached)).congr
  intro p;simp only [passes,row,if_true,Bool.false_eq_true,if_false,SparseLogic.same]
end Paper7.EscapeSparse.GraphFile
#print axioms Paper7.EscapeSparse.GraphFile.ordinary
