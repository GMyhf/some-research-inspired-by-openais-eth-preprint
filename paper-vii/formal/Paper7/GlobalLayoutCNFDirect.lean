import Paper7.GlobalLayoutCNFLocal
import Paper7.GlobalLayoutFixedGeometry
import Paper7.GlobalLayoutCNFPortNames

/-! The deterministic layout receives exactly the original numbered
edges, the seven actual root header fields, and the true local CNF tables.
The source printer measures the wires and precision on its single input. -/
noncomputable section
namespace Paper7.GlobalLayout.CNFDirect
open CNFPorts CNFGraph CNFLocal NativeDfsControl NativeDfsControl.Files NativeValueOracle NativeDfsActive
open NormalBarrier.QuotientRecovery NativeDfsLeaf NativePublicNumbers PermissionDiagonalOrder
attribute [local irreducible] Prints Computes

def left (p:Form):Nm p→Files.Word→ℕ:=Fin.addCases (fun _=>copies) (fun c=>clause ⟨p,c⟩)
def value (p:Form):Fin (p.val.n+p.val.m+total p.val.F)→Files.Word→ℕ:=Fin.addCases (left p) (fun _=>copies)
def bytes (p:Form) (i) (bs:Files.Word):=encoded (precision p) (value p i bs)
def descriptor (p:Form):Files.Word:=Catalog.descriptor (bytes p) 3
def original (p:Form):OriginalGraph:=graph p (all_ p) 3 (precision p) (descriptor p)
def problem (p:Form):Direct.Problem:=⟨original p,fun i bs _=>(value p i bs:FinitePrecision.Word (precision p))⟩

theorem cat {u v:ℕ} (f:Fin (u+v)→Files.Word→Files.Word) (d:ℕ):
    Catalog.descriptor f d=Catalog.descriptor (fun i=>f (Fin.castAdd v i)) d++
      Catalog.descriptor (fun j=>f (Fin.natAdd u j)) d:=by
  unfold Catalog.descriptor Catalog.vertices;rw [List.ofFn_add,Addresses.flat,List.flatMap_append,←Addresses.flat,←Addresses.flat];rfl

theorem descriptors:Prints source descriptor:=by
  have l:Prints source (fun p=>Catalog.descriptor (fun v:Nm p=>fun bs=>encoded (precision p) (left p v bs)) 3):=by
    apply ((copyBank (fun p=>p.val.n) names).append clauseBank).congr
    intro p;rw [cat (u:=p.val.n) (v:=p.val.m)]
    simp only [left,Fin.addCases_left,Fin.addCases_right];rfl
  apply (l.append (copyBank (fun p=>total p.val.F) count)).congr
  intro p;unfold descriptor;rw [cat (u:=p.val.n+p.val.m) (v:=total p.val.F)]
  have lEq: (fun i:Nm p=>bytes p (Fin.castAdd (total p.val.F) i))=(fun i bs=>encoded (precision p) (left p i bs)):=by
    funext i bs;unfold bytes value;rw [Fin.addCases_left]
  have rEq: (fun i:Col p=>bytes p (Fin.natAdd (p.val.n+p.val.m) i))=copyTable (fun p=>total p.val.F) p:=by
    funext i bs;unfold bytes value copyTable;rw [Fin.addCases_right]
  rw [lEq,rEq]

theorem canonical (p:Form):(original p).descriptor=Threshold.store (problem p) 3:=by
  change Catalog.descriptor (bytes p) 3=Catalog.descriptor (Threshold.table (problem p)) 3
  apply congrArg (fun f=>Catalog.descriptor f 3);funext i bs
  change encoded (precision p) (value p i bs)=PermissionCoordinateInput.words (precision p) 1 (fun _=>(value p i bs:FinitePrecision.Word (precision p)))
  rw [PermissionCoordinateInput.words,show List.range 1=[0] from rfl,List.flatMap_cons,List.flatMap_nil,List.append_nil];rfl

theorem measure:Prints source (fun p=>tally (all_ p)):=by
  apply (count.tallyAdd count).congr;intro p;apply congrArg tally;rw [population];omega

theorem fields (j:Fin 7):Prints source (fun p=>tally ((original p).fields j)):=by
  fin_cases j
  · exact measure
  · exact vertices
  · exact count
  · exact measure
  · exact constant _ (tally 3)
  · exact CNFLocal.width
  · exact constant _ (tally 1)

theorem ordinary:Prints source (OriginalGraph.source∘original):=by
  have raw:Prints source (fun p=>(original p).graph.raw):=records.congr (fun p=>(actual p _ _ _ _).symm)
  exact (tuple_written source (fun p=>(original p).fields) fields).both (raw.both descriptors)
end Paper7.GlobalLayout.CNFDirect
#print axioms Paper7.GlobalLayout.CNFDirect.descriptors
#print axioms Paper7.GlobalLayout.CNFDirect.ordinary
