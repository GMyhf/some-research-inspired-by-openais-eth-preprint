import Paper7.NativeDfsPacketCreationEntry
import Paper7.NativeDfsCursorStepFile
import Paper7.NativeDfsPointScan
import Paper7.NativeDfsAddressOriginalFile
import Paper7.NativeDfsUnaryRecordList
import Paper7.NativeDfsLinkOriginal
/-! An active frame retains the compact original endpoints, creation
directory and ancestor records once. Its first six numerical fields
are shared by all original mesh, child and address requests. -/
noncomputable section
namespace Paper7.NativeDfsActive
open NativeDfsControl NativeDfsControl.Files NativeDfsNetwork.PacketPorts
open NativeDfsNetwork.Directory.Creation NativeDfsNetwork NativeDfsSchedule NativeGraphTrial NativeMesh
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages WordSimulation.MultiTape CounterCode.Stmt.Emitter

structure Parent where
  site:ActiveSite
  p:ℕ
  ell:ℕ
  rootV:ℕ
  rootE:ℕ
  origins:ℕ→Origin
  book:Word

def Parent.B (z:Parent):ℕ:=originWidth z.rootV z.rootE
def Parent.fields (z:Parent):Fin 9→ℕ:=![z.site.E,z.site.V,z.site.H,z.site.scale,z.site.delta,z.site.depth,z.p,z.ell,z.B]
def Parent.geometry (z:Parent):Word:=rawEdges z.site.x z.site.y z.site.Y z.site.X
def Parent.directory (z:Parent):Word:=savedFile z.B (z.site.V+z.site.H) z.origins
def Parent.file (z:Parent):Word:=Files.pair (tuple z.fields) (Files.pair z.geometry (Files.pair z.directory z.book))
def Parent.params (z:Parent) (i j:ℕ):Fin 8→ℕ:=NativeDfsSchedule.dims z.site.E z.site.V z.site.H z.site.scale z.site.delta z.site.depth i j
def Parent.raw (z:Parent) (i j:ℕ):Input:=RawFamily.binarySource (by decide:8≤252) (z.params i j) z.geometry
def Parent.u (z:Parent):ℕ:=NativePrinted.levels (z.site.scale/z.site.delta).log2 z.site.depth
abbrev Parent.points (z:Parent):=Points z.site.a z.u
def Parent.menu (z:Parent):Word:=Point.Menu.file z.site.a z.u

theorem consistent (z:Parent):z.site.delta≤z.site.scale:=by
  by_contra o;have h:=z.site.large;rw [Nat.div_eq_of_lt (by omega:z.site.scale<z.site.delta)] at h;contradiction

theorem field (j:Fin 9):Prints Parent.file (fun z=>tally (z.fields j)):=(copy Parent.file).first.then_ (tuple_field Parent.fields j)

theorem raw_fields {α:Type u} (s:α→Word) (parent:α→Parent) (i j:α→ℕ) (file_:Prints s (Parent.file∘parent))
    (one:Prints s (fun z=>tally (i z))) (two:Prints s (fun z=>tally (j z))):
    ∀f:Fin 8,Prints s (fun z=>tally ((parent z).params (i z) (j z) f)):=by
  have get (f:Fin 9):Prints s (fun z=>tally ((parent z).fields f)):=file_.then_ ((field f).reindex parent)
  intro f;fin_cases f
  · exact get 0
  · exact get 1
  · exact get 2
  · exact get 3
  · exact get 4
  · exact get 5
  · exact one
  · exact two

theorem request {α:Type u} (s:α→Word) (parent:α→Parent) (i j:α→ℕ) (file_:Prints s (Parent.file∘parent))
    (one:Prints s (fun z=>tally (i z))) (two:Prints s (fun z=>tally (j z))):
    Prints s (fun z=>Fields.bits ((parent z).raw (i z) (j z))):=
  Files.frame s (by decide:8≤252) (fun z=>(parent z).params (i z) (j z)) (Parent.geometry∘parent)
    (raw_fields s parent i j file_ one two) file_.second.first

theorem mesh:Prints Parent.file Parent.menu:=by
  obtain ⟨D,o,F,C,e,clk,out⟩:=Point.Menu.original
  have raw:=request Parent.file id (fun _=>0) (fun _=>0) (copy Parent.file) (constant _ []) (constant _ [])
  apply raw.raw clk;intro z
  have dig:=out (z.params 0 0) z.geometry z.site.pos (consistent z) (show 0<(z.site.scale/z.site.delta).log2 by have:=z.site.large;omega) z.site.active
  exact (congrArg Fields.bits dig).trans (Fields.bits_word _)

structure NodePoint where
  parent:Parent
  point:parent.points

def NodePoint.file (z:NodePoint):Word:=Files.pair z.parent.file (tally z.point.val.val)
def NodePoint.sheet (z:NodePoint):Fin 9→ℕ:=Point.sheet z.parent.site.E z.parent.p z.point
def NodePoint.bank (z:NodePoint):NativeDfsBudget.Masked.Runtime.Cursor.Frame:=
  let s:=z.parent.site
  ⟨s.E,s.a,s.tag,Point.layer z.point,z.parent.p+NativeBudget.extra s.E z.point-1,s.E⟩
end Paper7.NativeDfsActive
#print axioms Paper7.NativeDfsActive.mesh
