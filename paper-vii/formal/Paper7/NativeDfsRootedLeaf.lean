import Paper7.NativeDfsRootFrame
import Paper7.NativeDfsActiveThreshold
import Paper7.NativeDfsLeafContraction
import Paper7.NativeDfsFrameAccess
/-! Transform an actual node frame into the source of the original
incidence leaf machine. The work fields, graph, directory and
creation records come only from that frame and the root scale. -/
noncomputable section
namespace Paper7.NativeDfsActive.Rooted
open NativeDfsControl NativeDfsControl.Files NativeDfsLeaf NativeDfsNetwork NativeDfsSchedule
open NativeDfsControl.Archive NativeDfsLagrange.Original PermissionModulusSchedule
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages WordSimulation.MultiTape CounterCode.Stmt.Emitter

theorem field (j:Fin 9):Prints Rooted.source (fun r=>tally (r.node.fields j)):=
  (copy Rooted.source).second.first.then_ (tuple_field (fun r:Rooted=>r.node.fields) j)

def probe (z:Rooted):Probe.Data:=⟨z.node.scale,z.node.p,z.node.ell,0,Nat.two_pow_pos _⟩

theorem extension:Prints Rooted.source (fun r=>tally (degree r.node.scale)):=by
  have ff (j:Fin 4):Prints Rooted.source (fun r=>tally ((probe r).v j)):=by
    fin_cases j
    · exact field 3
    · exact field 6
    · exact field 7
    · exact constant _ []
  let sub:=tuple_written Rooted.source (fun r=>(probe r).v) ff
  have out:=sub.then_ (Probe.field_n.reindex probe)
  exact out.successor.congr (fun r=>congrArg tally (dim r.node.scale).symm)

def work (r:Rooted):Word:=Files.pair (tally r.node.p) (Files.pair (tally r.node.ell) (tally (degree r.node.scale)))
def media (r:Rooted):Word:=Files.pair (work r) (Files.pair (tally r.node.B) r.node.book)
def geom (r:Rooted):OwnerFile.Geometry:=
  let g:=r.node.graph
  ⟨g.E,g.V,g.H,r.rootV,r.rootE,g.x,g.y,g.Y,g.X,r.node.origin,media r⟩
def leaf (r:Rooted):Bare.Problem:=Bare.graphSource (geom r) r.node.scale r.node.p r.node.ell

theorem metadata:Prints Rooted.source media:=
  ((field 6).both ((field 7).both extension)).both ((field 8).both (copy Rooted.source).second.second.second.second)

theorem directory:Prints Rooted.source (fun r=>Directory.Creation.savedFile (Directory.Creation.originWidth r.rootV r.rootE)
    (r.node.graph.V+r.node.graph.H) r.node.origin):=by
  have src:Prints Rooted.source (fun r=>r.node.dir):=(copy Rooted.source).second.second.second.first
  apply src.congr;intro r;unfold Node.dir;rw [r.width]

theorem geometry:Prints Rooted.source (OwnerFile.Geometry.file∘geom):=by
  have s:=copy Rooted.source
  have ds:Prints Rooted.source (fun r=>(geom r).dims):=(field 0).both ((field 1).both ((field 2).both s.first))
  exact ds.both (s.second.second.first.both (directory.both metadata))

theorem sourceFile:Prints Rooted.source (Bare.Problem.source∘leaf):=
  geometry.both ((field 3).both ((field 6).both ((field 7).both (((field 1).tallyAdd (field 2)).both (field 0)))))

theorem selection (L:ℕ) (low:0<L) (eligible:Rooted→Prop) (pos : ∀ r : Rooted, eligible r → 0 < r.node.delta)
    (live : ∀ r : Rooted, eligible r → r.node.delta ≤ r.node.scale):
    Prints (Rooted.source∘Subtype.val (p:=eligible)) (fun r=>[Cut.keeps L r.val.node.graph.E r.val.node.scale r.val.node.delta]):=by
  let get:=Subtype.val (p:=eligible)
  apply Cut.ordinary (Rooted.source∘get) (fun r=>(get r).node.graph.E) (fun r=>(get r).node.scale) (fun r=>(get r).node.delta)
    L low _ (fun r=>pos r.val r.property) (fun r=>live r.val r.property)
  intro j;fin_cases j
  · exact (field 0).reindex get
  · exact (field 3).reindex get
  · exact (field 4).reindex get
end Paper7.NativeDfsActive.Rooted
#print axioms Paper7.NativeDfsActive.Rooted.sourceFile
