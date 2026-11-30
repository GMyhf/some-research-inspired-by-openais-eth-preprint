import Paper7.NormalBarrierOwnedTemplateFiles
import Paper7.NormalBarrierOwnedEntryMeaning
import Paper7.NativeDfsRootFrame
import Paper7.NativeDfsLeafMaskSum
/-! The source of both original NB3 machines, independent of which ring
is used for a trial. Every port has its physical edge position. Site and
witness tables contain one copy of each given DAG and the actual owner. -/
noncomputable section
namespace Paper7.NormalBarrier.ExtensionNetwork
open NativeDfsActive NativeDfsExtension NativeDfsLeaf NativeDfsNetwork.PortWords
open NativeDfsControl NativeDfsControl.Files NativePhysicalSlots
open CircuitEncoding OwnedLocals Fingerprint NativeNetwork
open scoped BigOperators Classical
open OwnedTemplateFiles CircuitLanguages.Preparation
abbrev Site (g:OriginalGraph):=Fin (g.V+g.H)
def endpoint (g:OriginalGraph) (e:Fin g.E):Bool→Site g
  | false=>Fin.castAdd g.H (g.x e)
  | true=>Fin.natAdd g.V (g.y e)
def ports (g:OriginalGraph) : Site g→ℕ:=Fin.addCases (fun v=>(slots (incidents g.x v)).length)
  (fun v=>(slots (incidents g.y v)).length)
def portWord (g:OriginalGraph) : (v:Site g)→Local (endpoint g) v→Word:=
  Fin.addCases
    (fun v p=>portTable g.x v (fun e=>p e.val false (congrArg (Fin.castAdd g.H) e.property)))
    (fun v p=>portTable g.y v (fun e=>p e.val true (congrArg (Fin.natAdd g.V) e.property)))
def readBits (n:ℕ) (word:Word) (j:Fin n):Bool:=word[j.val]?.getD false

structure Source where
  graph : OriginalGraph
  width : ℕ
  hidden : Site graph→ℕ
  owner : Fin width→Site graph
  accept : (v:Site graph)→Circuit (Fin (ports graph v+hidden v))
  test : (i:Fin width)→Circuit (Fin (ports graph (owner i)+hidden (owner i)))

def Source.testAt (a:Source) (v:Site a.graph) (i:Fin a.width) : Circuit (Fin (ports a.graph v+a.hidden v)):=
  if h:a.owner i=v then h▸a.test i else a.accept v
def Source.model (a:Source):Model (Fin a.graph.E) (Site a.graph) a.width where
  endpt:=endpoint a.graph
  hidden:=a.hidden
  table v ps h:=(a.accept v).eval (Fin.append (readBits _ (portWord a.graph v ps)) h)
  owner:=a.owner
  bit v i ps h:=(a.testAt v i).eval (Fin.append (readBits _ (portWord a.graph v ps)) h)
def Source.presentation (a:Source) (v:Site a.graph):Presentation a.model v where
  ports:=ports a.graph v
  encode ps:=readBits _ (portWord a.graph v ps)
  accept:=a.accept v
  witness:=a.testAt v
  accept_correct _ _:=rfl
  witness_correct _ _ _:=rfl

def Source.base (a:Source):OriginalGraph:={a.graph with p:=1,ell:=1,descriptor:=[]}
def Source.site (a:Source) (i:Site a.graph):OwnedTemplateFiles.Site:=⟨ports a.graph i,a.hidden i,ExplicitFile.word (a.accept i)⟩
def Source.mark (a:Source) (j:Fin a.width):OwnedTemplateFiles.Mark:=⟨(a.owner j).val,ExplicitFile.word (a.test j)⟩
def Source.programs (a:Source):=pair (table (OwnedTemplateFiles.Site.file ∘ a.site)) (table (OwnedTemplateFiles.Mark.file ∘ a.mark))
def Source.raw (a:Source):=pair a.base.source a.programs

end Paper7.NormalBarrier.ExtensionNetwork
