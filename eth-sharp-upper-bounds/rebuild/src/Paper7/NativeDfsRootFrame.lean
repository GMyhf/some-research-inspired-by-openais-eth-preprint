import Paper7.NativeDfsActiveDescendant
import Paper7.NativeDfsCreationRoot
import Paper7.NativeDfsFileTerms
/-! Construct the first physical stack frame from the root's declared
machine-size integers, compact original edges and original callback
descriptor. Its uniform directory uses creation depth zero and the
combined row/column name. -/
noncomputable section
namespace Paper7.NativeDfsActive
open NativeDfsControl NativeDfsControl.Files NativeDfsNetwork NativeDfsNetwork.Directory.Creation
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages WordSimulation.MultiTape CounterCode.Stmt.Emitter

structure Rooted where
  node:Node
  rootV:ℕ
  rootE:ℕ
  width:node.B=originWidth rootV rootE

def Rooted.source (r:Rooted):Word:=Files.pair (Files.pair (tally r.rootV) (tally r.rootE)) r.node.file

structure OriginalGraph where
  E:ℕ
  V:ℕ
  H:ℕ
  x:Fin E→Fin V
  y:Fin E→Fin H
  Y:Fin E→Bool
  X:Fin E→Bool
  s:ℕ
  delta:ℕ
  p:ℕ
  ell:ℕ
  descriptor:Word

def OriginalGraph.fields (r:OriginalGraph):Fin 7→ℕ:=![r.E,r.V,r.H,r.s,r.delta,r.p,r.ell]
def OriginalGraph.graph (r:OriginalGraph):BareGraph.Data:=⟨r.E,r.V,r.H,NativePrinted.exponent (r.s/r.delta).log2 0,r.x,r.y,r.Y,r.X⟩
def OriginalGraph.source (r:OriginalGraph):Word:=Files.pair (tuple r.fields) (Files.pair r.graph.raw r.descriptor)
def OriginalGraph.width (r:OriginalGraph):ℕ:=originWidth (r.V+r.H) r.E
def OriginalGraph.head (r:OriginalGraph):Word:=false::Files.pair (tally r.p) r.descriptor
def OriginalGraph.archive (r:OriginalGraph):Word:=Archive.stamp (CircuitEncoding.Code.field r.width 0) r.head
def OriginalGraph.start (r:OriginalGraph):Rooted:=
  ⟨⟨r.graph,r.s,r.delta,0,r.p,r.ell,r.width,fun i=>(0,i),r.archive⟩,r.V+r.H,r.E,rfl⟩

theorem OriginalGraph.field (j:Fin 7):Prints OriginalGraph.source (fun r=>tally (r.fields j)):=
  (copy OriginalGraph.source).first.then_ (tuple_field OriginalGraph.fields j)

theorem OriginalGraph.W:Prints OriginalGraph.source (fun r=>tally r.width):=by
  let v:=fun r:OriginalGraph=>Root.env r.E r.V r.H
  have ns (j:Fin 3):Prints OriginalGraph.source (fun r=>tally (v r j)):=by
    fin_cases j
    · exact OriginalGraph.field 0
    · exact OriginalGraph.field 1
    · exact OriginalGraph.field 2
  exact (Files.term OriginalGraph.source (by decide:3≤252) v ns Root.bits).congr (fun r=>congrArg tally (Root.shape r.E r.V r.H))

theorem OriginalGraph.owners:Prints OriginalGraph.source (fun r=>r.start.node.dir):=by
  let hk:3≤252:=by decide
  let v:=fun r:OriginalGraph=>Root.env r.E r.V r.H
  have ns (j:Fin 3):Prints OriginalGraph.source (fun r=>tally (v r j)):=by
    fin_cases j
    · exact OriginalGraph.field 0
    · exact OriginalGraph.field 1
    · exact OriginalGraph.field 2
  have first:=Files.frame OriginalGraph.source hk v (fun _=>[]) ns (constant _ [])
  obtain ⟨D,o,F,A,e,clk,printed⟩:=Root.ordinary
  exact first.raw clk (fun r=>printed r.E r.V r.H [])

theorem OriginalGraph.saved:Prints OriginalGraph.source OriginalGraph.archive:=by
  have key_:=binaryId OriginalGraph.source OriginalGraph.width (fun _=>0) OriginalGraph.W
    (constant _ []) (fun r=>Nat.two_pow_pos r.width)
  have head_:Prints OriginalGraph.source OriginalGraph.head:=((OriginalGraph.field 5).both (copy OriginalGraph.source).second.second).tag false
  exact (key_.both head_).then_ (Archive.annotated _ _)

theorem OriginalGraph.allFields (j:Fin 9):Prints OriginalGraph.source (fun r=>tally (r.start.node.fields j)):=by
  fin_cases j
  · exact OriginalGraph.field 0
  · exact OriginalGraph.field 1
  · exact OriginalGraph.field 2
  · exact OriginalGraph.field 3
  · exact OriginalGraph.field 4
  · exact constant _ []
  · exact OriginalGraph.field 5
  · exact OriginalGraph.field 6
  · exact OriginalGraph.W

theorem OriginalGraph.boot:Prints OriginalGraph.source (Rooted.source∘OriginalGraph.start):=by
  have main:=tuple_written OriginalGraph.source (fun r=>r.start.node.fields) OriginalGraph.allFields
  have rooted:= (OriginalGraph.field 1).append (OriginalGraph.field 2)
  have verts:Prints OriginalGraph.source (fun r=>tally (r.V+r.H)):=
    rooted.congr (fun r=>(List.replicate_add ..).symm)
  exact (verts.both (OriginalGraph.field 0)).both (main.both ((copy OriginalGraph.source).second.first.both (OriginalGraph.owners.both OriginalGraph.saved)))

theorem OriginalGraph.book (r:OriginalGraph):r.archive=Archive.book (Archive.frames r.width 1 (fun _=>r.head)):=by
  change _=Archive.book ((List.range 1).map _)
  rw [show List.range 1=[0] from rfl];simp only [List.map_cons,List.map_nil,Archive.book,List.flatMap_cons,List.flatMap_nil,List.append_nil];rfl
end Paper7.NativeDfsActive
#print axioms Paper7.NativeDfsActive.OriginalGraph.boot
