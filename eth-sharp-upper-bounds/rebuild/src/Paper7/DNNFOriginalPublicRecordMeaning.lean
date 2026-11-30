import Paper7.DNNFOriginalPublicRecordFormula

/-! The materialized planes specify the complete typed normalized
record. Each field agrees with the original child, parent, actual
removed name, and original leaf clause value at this postorder row. -/
namespace Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.RawTableau
open OrdinarySource DefinitionalCNF BitStream WordSimulation WordSimulation.MultiTape
open SourceTape SourceTape.BagSource SourceTape.BagSource.ClauseScan SourceTape.BagScan Origins OrdinaryFile.Writer

def sourcePins (s : Shape (Fin m)) (F : CNF (Fin m)) (w : ℕ) : Row w→RecordPin (addressWidth m) w→Bool
  | .leaf k,.coordinate (u,p)=>StableFilter.packed (chosenNames s (some k)) u.val (offset p)
  | .leaf _,.kind kind=>decide (kind=Kind.leaf)
  | .leaf _,.label _=>false
  | .leaf k,.allowed r=>localValue s F w r.val k
  | .lift p,.coordinate (u,j)=>StableFilter.packed (chosenNames s p) u.val (offset j)
  | .lift _,.kind kind=>decide (kind=Kind.pass)
  | .lift _,.label _=>false
  | .lift _,.allowed _=>true
  | .join k,.coordinate (u,p)=>StableFilter.packed (chosenNames s (some k)) u.val (offset p)
  | .join _,.kind kind=>decide (kind=Kind.join)
  | .join _,.label _=>false
  | .join _,.allowed _=>true
  | .edge c p h,pin=>
    let C:=chosenSet s (some c)
    let D:=diffNames (Equiv.refl _) C (chosenSet s p)
    match pin with
    | .coordinate (u,j)=>StableFilter.packed (Coordinates.listing (Equiv.refl _) (C\(D.take (h.val+1)).toFinset)).values u.val (offset j)
    | .kind .forget=>StableFilter.packed D h.val 0
    | .kind .pass=>!(StableFilter.packed D h.val 0)
    | .kind _=>false
    | .label j=>StableFilter.packed D h.val (j.val+1)
    | .allowed _=>true

def actualPin (s : Shape (Fin m)) (F : CNF (Fin m)) (w i : ℕ) : RecordPin (addressWidth m) w→Bool
  | .coordinate (u,p)=>actualCoord s w i u.val (offset p)
  | .kind k=>actualFlag s w i k
  | .label j=>actualLabel s w i (j.val+1)
  | .allowed r=>actualAllowed s F w i r.val

theorem row_meaning (s : Shape (Fin m)) (F : CNF (Fin m)) (w i : ℕ) (r : Row w) (hit:(generate w (postorder s))[i]?=some r) :
    actualPin s F w i=sourcePins s F w r:=by
  funext pin
  cases r with
  | leaf k=>cases pin with
    | coordinate p=>simp [actualPin,sourcePins,actualCoord,inKind,hit,Operand.read,Operand.digit,Operand.select,Side.coordinates,Side.ordinal,Side.source]
    | kind j=>cases j <;> simp [actualPin,sourcePins,actualFlag,actualLabel,inKind,hit,Operand.read,Operand.digit,Operand.select,stageOf]
    | label j=>simp [actualPin,sourcePins,actualLabel,stageOf,hit]
    | allowed j=>simp [actualPin,sourcePins,actualAllowed,inKind,hit,Operand.read,Operand.digit,Operand.select,Side.ordinal,Side.source]
  | lift p=>cases pin with
    | coordinate q=>simp [actualPin,sourcePins,actualCoord,inKind,hit,Operand.read,Operand.digit,Operand.select,Side.coordinates,Side.ordinal,Side.source]
    | kind j=>cases j <;> simp [actualPin,sourcePins,actualFlag,actualLabel,inKind,hit,Operand.read,Operand.digit,Operand.select,stageOf]
    | label j=>simp [actualPin,sourcePins,actualLabel,stageOf,hit]
    | allowed j=>simp [actualPin,sourcePins,actualAllowed,inKind,hit,Operand.read,Operand.digit,Operand.select]
  | join k=>cases pin with
    | coordinate q=>simp [actualPin,sourcePins,actualCoord,inKind,hit,Operand.read,Operand.digit,Operand.select,Side.coordinates,Side.ordinal,Side.source]
    | kind j=>cases j <;> simp [actualPin,sourcePins,actualFlag,actualLabel,inKind,hit,Operand.read,Operand.digit,Operand.select,stageOf]
    | label j=>simp [actualPin,sourcePins,actualLabel,stageOf,hit]
    | allowed j=>simp [actualPin,sourcePins,actualAllowed,inKind,hit,Operand.read,Operand.digit,Operand.select]
  | edge c p h=>cases pin with
    | coordinate q=>simp [actualPin,sourcePins,actualCoord,inKind,hit,Operand.read,Operand.digit,Operand.select,Side.ordinal,Side.source,stageOf,afterDrop,dropList,edgeSet]
    | kind j=>cases j <;> simp [actualPin,sourcePins,actualFlag,actualLabel,inKind,hit,Operand.read,Operand.digit,Operand.select,stageOf,dropList,edgeSet,Side.ordinal,Side.source]
    | label j=>simp [actualPin,sourcePins,actualLabel,stageOf,dropList,edgeSet,Side.ordinal,Side.source,hit]
    | allowed j=>simp [actualPin,sourcePins,actualAllowed,inKind,hit,Operand.read,Operand.digit,Operand.select]

end Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.RawTableau
#print axioms Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.RawTableau.row_meaning
