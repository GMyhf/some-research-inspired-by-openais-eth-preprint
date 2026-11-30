import Paper7.AlgebraBridgeOrdinaryBridge
import Paper7.AlgebraPermissionBridgeLeaf

/-! The original endpoint leaf's graph predicates are computed from
physical cells. The procedure scans every incoming/outgoing row and
every required clique pair; it receives no structural certificates. -/
noncomputable section
namespace Paper7.PermissionBridgeOrdinary
open NativeDfsControl NativeDfsControl.Files MainUniform.Numbers

namespace ArcQuery
abbrev Vertex:=Σp:ArcQuery,Fin p.graph.n
def vertexFile (p:Vertex):Word:=pair p.1.raw (tally p.2.val)
abbrev Probe:=Σp:Vertex,Fin p.1.graph.n
def probeFile (p:Probe):Word:=pair (vertexFile p.1) (tally p.2.val)
def degree (forward:Bool) (p:Vertex):Bool:=
  decide (∃y,(if forward then p.1.graph.edge p.2 y else p.1.graph.edge y p.2)=true)

theorem probe (forward:Bool):Computes probeFile
    (fun p=>[if forward then p.1.1.graph.edge p.1.2 p.2 else p.1.1.graph.edge p.2 p.1.2]):=by
  have src:Computes probeFile probeFile:=(copy probeFile).computes
  have original_:Computes probeFile (fun p=>p.1.1.graph.raw):=src.first.first.first
  have x:N probeFile (fun p=>p.1.2.val):=src.first.second
  have y:N probeFile (fun p=>p.2.val):=src.second
  cases forward with
  | false=>exact GraphFile.read_edge probeFile (fun p=>p.1.1.graph) original_ Sigma.snd (fun p=>p.1.2) y x
  | true=>exact GraphFile.read_edge probeFile (fun p=>p.1.1.graph) original_ (fun p=>p.1.2) Sigma.snd x y

theorem degree_file (forward:Bool):Computes vertexFile (fun p=>[degree forward p]):=by
  have count_:N vertexFile (fun p=>p.1.graph.n):=(copy vertexFile).computes.first.first.first
  exact table_exists (fun p:Vertex=>p.1.graph.n)
    (fun p y=>if forward then p.1.graph.edge p.2 y else p.1.graph.edge y p.2)
    (table_write vertexFile (fun p=>p.1.graph.n)
      (fun p y=>if forward then p.1.graph.edge p.2 y else p.1.graph.edge y p.2) count_ (probe forward))

def degreePass (forward:Bool) (p:Vertex):Bool:=
  decide (p.2=(if forward then p.1.second else p.1.first)) || degree forward p

theorem degree_pass (forward:Bool):Computes vertexFile (fun p=>[degreePass forward p]):=by
  have src:Computes vertexFile vertexFile:=(copy vertexFile).computes
  have end_:N vertexFile (fun p=>(if forward then p.1.second else p.1.first).val):=by
    cases forward with
    | false=>exact src.first.second.first
    | true=>exact src.first.second.second
  have equal:Computes vertexFile (fun p=>[decide (p.2=(if forward then p.1.second else p.1.first))]):=
    (equals src.second end_).congr (fun p=>by simp only [Fin.val_inj])
  exact or_ equal (degree_file forward)

theorem all_degrees (forward:Bool):Computes raw
    (fun p=>[decide (∀x,x≠(if forward then p.second else p.first)→
      ∃y,(if forward then p.graph.edge x y else p.graph.edge y x)=true)]):=by
  have dim:N raw (fun p=>p.graph.n):=(copy raw).computes.first.first
  have all_:=table_every (fun p:ArcQuery=>p.graph.n) (fun p x=>degreePass forward ⟨p,x⟩) dim
    (table_write raw (fun p=>p.graph.n) (fun p x=>degreePass forward ⟨p,x⟩) dim (degree_pass forward))
  apply all_.congr
  intro p
  simp only [degreePass,degree,Bool.or_eq_true,decide_eq_true_eq,or_iff_not_imp_left]

theorem passes_file:Computes raw
    (fun p=>[PermissionBridgeLeaf.passes p.graph.edge p.first p.second]):=by
  let r:=fun p:ArcQuery=>(⟨p.graph,p.first⟩:ReachQuery)
  have src:Computes raw raw:=(copy raw).computes
  have connected:= (src.first.both src.second.first).then_ (ReachQuery.connected.reindex r)
  apply (and_ connected (and_ (all_degrees false) (all_degrees true))).congr
  intro p
  simp only [PermissionBridgeLeaf.passes,Bool.decide_and,Bool.false_eq_true,if_false,if_true,r]

def cliqueCells (p:ArcQuery) (x y:Fin p.graph.n):Bool:=
  decide (x=p.second) || decide (y=p.first) || decide (x=y) ||
    (decide (x=p.first) && decide (y=p.second)) || p.graph.edge x y
def cliqueGraph (p:ArcQuery):GraphFile:=⟨p.graph.n,p.cliqueCells⟩

theorem clique_table:Computes raw (fun p=>p.cliqueGraph.raw):=by
  have src:Computes query query:=(copy query).computes
  have x:N query (fun p=>p.2.1.val):=src.second.first
  have y:N query (fun p=>p.2.2.val):=src.second.second
  have a:N query (fun p=>p.1.first.val):=src.first.second.first
  have d:N query (fun p=>p.1.second.val):=src.first.second.second
  have edge:=read_edge
  have flags:=or_ (or_ (or_ (or_ (equals x d) (equals y a)) (equals x y))
    (and_ (equals x a) (equals y d))) edge
  apply GraphFile.write raw cliqueGraph (copy raw).computes.first.first
  exact flags.congr (fun p=>by simp only [cliqueGraph,cliqueCells,Fin.val_inj])

theorem clique_file:Computes raw
    (fun p=>[PermissionBridgeLocal.complete p.graph.edge p.first p.second]):=by
  have dim:N raw (fun p=>p.graph.n):=(copy raw).computes.first.first
  have all_:=table_every (fun p:ArcQuery=>p.graph.n*p.graph.n) (fun p=>p.cliqueGraph.cells)
    (mul dim dim) clique_table.second
  apply all_.congr
  intro p
  apply congrArg (fun b=>[b])
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq,GraphFile.cells,cliqueGraph,cliqueCells,Bool.or_eq_true,
    Bool.and_eq_true,PermissionBridgeLocal.complete]
  constructor
  · intro h x y xd ya xy border
    have at_:=h (finProdFinEquiv (x,y))
    simp only [Equiv.symm_apply_apply] at at_
    rcases at_ with (((bad|bad)|bad)|bad)|edge
    · exact False.elim (xd bad)
    · exact False.elim (ya bad)
    · exact False.elim (xy bad)
    · rcases border with h|h
      · exact False.elim (h bad.1)
      · exact False.elim (h bad.2)
    · exact edge
  · intro h i
    let x:Fin p.graph.n:=(finProdFinEquiv.symm i).1
    let y:Fin p.graph.n:=(finProdFinEquiv.symm i).2
    change (((x=p.second ∨ y=p.first) ∨ x=y) ∨ x=p.first ∧ y=p.second) ∨ p.graph.edge x y=true
    by_cases xd:x=p.second
    · exact Or.inl (Or.inl (Or.inl (Or.inl xd)))
    by_cases ya:y=p.first
    · exact Or.inl (Or.inl (Or.inl (Or.inr ya)))
    by_cases xy:x=y
    · exact Or.inl (Or.inl (Or.inr xy))
    by_cases border:x=p.first ∧ y=p.second
    · exact Or.inl (Or.inr border)
    · exact Or.inr (h x y xd ya xy (by tauto))

end ArcQuery
end Paper7.PermissionBridgeOrdinary
#print axioms Paper7.PermissionBridgeOrdinary.ArcQuery.passes_file
#print axioms Paper7.PermissionBridgeOrdinary.ArcQuery.clique_file
