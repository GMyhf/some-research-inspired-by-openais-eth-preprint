import Paper7.NativeDfsComparedFields
import Paper7.NativeDfsLeafCreationFile
/-! Route the actual flat vertex ordinal to its proper side. Read
its creation coordinates, then exactly its assigned incidence bits
from the compact endpoints, passing through the original archive. -/
noncomputable section
namespace Paper7.NativeDfsLeaf.OwnerFile
open NativeDfsControl NativeDfsControl.Files NativeDfsNetwork.Directory NativeDfsNetwork.PortWords
open NativeGraphTrial NativePhysicalSlots.File CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open WordSimulation.MultiTape CounterCode.Stmt.Emitter

structure Geometry where
  E:ℕ
  V:ℕ
  H:ℕ
  RV:ℕ
  RE:ℕ
  x:Fin E→Fin V
  y:Fin E→Fin H
  Y:Fin E→Bool
  X:Fin E→Bool
  origin:ℕ→Creation.Origin
  archive:List Bool

def Geometry.dims (g:Geometry):List Bool:=pair (tally g.E) (pair (tally g.V) (pair (tally g.H) (pair (tally g.RV) (tally g.RE))))
def Geometry.file (g:Geometry):List Bool:=
  pair g.dims (pair (rawEdges g.x g.y g.Y g.X) (pair (Creation.savedFile (Creation.originWidth g.RV g.RE) (g.V+g.H) g.origin) g.archive))

structure Query where
  g:Geometry
  σ:Fin g.E→Bool
  i:Fin (g.V+g.H)

def Query.source (q:Query):List Bool:=pair (pair q.g.file (List.ofFn q.σ)) (tally q.i.val)
def Query.left (q:Query):Bool:=decide (q.i.val<q.g.V)
def Query.localID (q:Query) (side:Bool):ℕ:=if side then q.i.val-q.g.V else q.i.val
def Query.spin (q:Query) (side:Bool):List Bool:=selected side q.g.x q.g.y (q.localID side) q.σ
def Query.word (q:Query):List Bool:=pair q.g.archive
  (Creation.pair (Creation.originWidth q.g.RV q.g.RE) (q.g.origin q.i.val).1 (q.g.origin q.i.val).2++q.spin (!q.left))

theorem selector:Prints Query.source (fun q=>[q.left]):=by
  have p:=copy Query.source
  apply ((p.second.both p.first.first.first.second.first).then_ (lessThan _ _)).congr;intro q
  simp only [Query.left,tally,List.length_replicate]

theorem on_side {α:Type u} (get:α→Query) (side:Bool) (actual:∀i,Bool.not (get i).left=side):
    Prints (Query.source∘get) (Query.word∘get):=by
  let g:=fun i=>(get i).g;let node:=fun i=>(get i).i.val;let q:=fun i=>(get i).localID side
  let env:=fun i=>CreationRequest.env (g i).E (g i).V (g i).H (q i) (g i).RV (g i).RE
  let src:=Query.source∘get
  have s_:=copy src
  have values:=s_.first.first.first
  have id_:Prints src (fun i=>tally (q i)):=by
    cases side with
    | false=>exact s_.second
    | true=>
      apply ((s_.second.both values.second.first).then_ (difference _ _)).congr;intro i
      simp only [tally,List.length_replicate];rfl
  have hdr (j:Fin 6):Prints src (fun i=>tally (env i j)):=by
    fin_cases j
    · exact values.first
    · exact values.second.first
    · exact values.second.second.first
    · exact id_
    · exact values.second.second.second.first
    · exact values.second.second.second.second
  let file:=fun i=>CreationRequest.file (g i).x (g i).y (g i).Y (g i).X (get i).σ (Creation.originWidth (g i).RV (g i).RE) (g i).origin
  have raw:=s_.first.first.second
  have xs:Prints src file:=raw.first.append (s_.first.second.append raw.second.first)
  have req:=Files.frame src (by decide:6≤252) env file hdr xs
  obtain ⟨D,o,F,A,e,clk,make⟩:=CreationRequest.ordinary side
  have fits (i:α):(q i)<(if side then (g i).H else (g i).V):=by
    have direction:=actual i;have row:node i<(g i).V+(g i).H:=(get i).i.isLt
    change Bool.not (decide (node i<(g i).V))=side at direction
    cases side with
    | false=>
      change node i<(g i).V
      by_contra n;simp [n] at direction
    | true=>
      change node i-(g i).V<(g i).H
      by_cases h:node i<(g i).V
      · simp [h] at direction
      · omega
  let B:=fun i=>Creation.originWidth (g i).RV (g i).RE
  let id:=fun i=>if side then (g i).V+q i else q i
  have reads:Prints src (fun i=>Creation.pair (B i) ((g i).origin (id i)).1 ((g i).origin (id i)).2++(get i).spin side):=
    req.raw clk (fun i=>make _ _ _ _ _ _ _ _ _ _ _ _ (fits i))
  apply (raw.second.second.both reads).congr;intro i
  have idx:id i=node i:=by
    have h:=actual i;change Bool.not (decide (node i<(g i).V))=side at h
    cases side with
    | false=>rfl
    | true=>
      have ne:¬node i<(g i).V:=by intro lt;simp [lt] at h
      change (g i).V+(node i-(g i).V)=node i;omega
  change pair (g i).archive (Creation.pair _ _ _++(get i).spin side)=(get i).word
  simp only [idx,Query.word,actual];rfl

theorem request:Prints Query.source Query.word:=by
  apply chooseOn Query.source Query.word Query.left selector
  · exact on_side Subtype.val false (fun i=>by simp [i.property])
  · exact on_side Subtype.val true (fun i=>by simp [i.property])
end Paper7.NativeDfsLeaf.OwnerFile
#print axioms Paper7.NativeDfsLeaf.OwnerFile.request
