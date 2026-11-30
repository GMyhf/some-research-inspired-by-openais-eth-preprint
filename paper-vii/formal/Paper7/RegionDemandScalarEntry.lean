import Paper7.RegionDemandBindings
import Paper7.RegionDemandLeaf
/-! An internal graph with one isolated tensor is an exact base test of the
shared regional stack at arbitrary external width. The ground request uses
the source port file, and preserves the original query for the D2 return. -/
noncomputable section
namespace Paper7.RegionHierarchy.Deployment.Demand.Scalar
open NativeDfsControl NativeDfsControl.Files NativeDfsControl.Routines NativeDfsControl.StackFile
open NativeDfsNetwork.Directory.Creation
open CircuitBlocks.Boundary.Monomial.SourceGraph
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages

structure Shape (r:Region):Prop where
  edges:r.graph.E=0
  vertices:r.graph.V+r.graph.H=1

structure Task where
  q:Demand.Query
  shape:Shape q.row.region

def Task.site (s:Task):Site:=⟨s.q.row,fun _=>false,⟨0,s.shape.vertices ▸ by decide⟩⟩
def port0:Word:=pair (CircuitEncoding.Code.field (originWidth 1 0) 0) []
def opening (s:Task):Event:=
  .descend (Suspend.ground s.q.x.original (began s.site.argument)) (true::s.q.file)

theorem no_spins (s:Site) (ed:s.row.region.graph.E=0):s.spins=[]:=by
  let sg:Sign s.row.region.graph:=fun _ _=>false;let mg:Magnitude s.row.region.graph:=fun _ _=>[]
  have geom:=s.issued 2 Nat.prime_two sg mg
  have h:s.spins.length≤s.row.region.graph.E:=by rw [←geom.1];apply port_length
  apply List.length_eq_zero_iff.mp;omega

theorem first_port (s:Task):s.site.port=port0:=by
  unfold Site.port port0
  rw [no_spins s.site s.shape.edges]
  change pair (CircuitEncoding.Code.field (originWidth (s.q.row.region.graph.V+s.q.row.region.graph.H) s.q.row.region.graph.E) 0) []=_
  rw [s.shape.vertices,s.shape.edges]

theorem same {s:Task} (_σ:Fin s.q.row.region.graph.E→Bool) (i:Fin (s.q.row.region.graph.V+s.q.row.region.graph.H)):
    i=s.site.index:=by
  apply Fin.ext
  change i.val=0
  have lo:=i.isLt;have one:=s.shape.vertices;omega

theorem computed:Computes (fun s:Task=>s.q.file) (fun s=>(opening s).code):=by
  let src:=fun s:Task=>s.q.file
  have ctx:Computes src (fun s=>s.q.row.localContext):=
    (prepared.reindex Task.q).then_ (Row.context_file.computes.reindex (fun s:Task=>s.q.row))
  have arg:Computes src (fun s=>s.site.argument):=by
    apply (ctx.both (constant src port0).computes).congr
    intro s;exact congrArg (fun w=>pair s.q.row.localContext w) (first_port s).symm
  have tagged {f:Task→Word} (h:Computes src f) (b:Bool):Computes src (fun s=>b::f s):=
    h.then_ (((copy f).tag b).computes)
  have origin:Computes src (fun s=>s.q.x.original):=(copy src).first.computes
  have child:=tagged (tagged (origin.both (tagged arg false)) true) false
  exact tagged (tagged (child.both (tagged (copy src).computes true)) true) false

theorem enter_device:∃E:Routine,∃A e:ℕ,∀s:Task,let P:=A*(s.q.file.length+1)^e
    ∃t≤P,E.takes s.q.file (opening s).code t P:=by
  obtain ⟨E,o,A,e,run_⟩:=computed;exact ⟨⟨E,o⟩,A,e,run_⟩

end Paper7.RegionHierarchy.Deployment.Demand.Scalar
#print axioms Paper7.RegionHierarchy.Deployment.Demand.Scalar.enter_device
