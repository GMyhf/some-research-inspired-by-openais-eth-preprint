import Paper7.DNNFOriginalPublicRecordTruth

/-! The four record fields are Boolean programs on the shared tape.
A forget flag is determined by the presence of its actual removed name.
The other cases use the previously computed local truth and bag banks. -/
namespace Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.RawTableau
open OrdinarySource DefinitionalCNF BitStream WordSimulation.MultiTape BooleanTree CounterCode.Stmt.Emitter Formula
open SourceTape SourceTape.BagSource SourceTape.BagSource.ClauseScan SourceTape.BagScan Origins OrdinaryFile.Writer

def inKind (r : Option (Row w)) (k : Operand.Kind):=Operand.read (.tag k) 0 r
def tagFormula (g : Geometry d) (i : Term d) (k : Operand.Kind) : Formula d:=.bit (g.desc i (.tag k) (.constant 0))
def coordFormula (g : Geometry d) (i u j : Term d) : Formula d:=
  choose (tagFormula g i .edge) (g.nextBit i u j)
    (choose (tagFormula g i .leaf) (.bit (g.route .child i u j)) (.bit (g.route .parent i u j)))
def flagFormula (g : Geometry d) (i : Term d) : Kind→Formula d
  | .leaf=>tagFormula g i .leaf | .join=>tagFormula g i .join
  | .forget=>g.labelBit i (.constant 0)
  | .pass=>.binary (· || ·) (tagFormula g i .lift) (.binary (fun a b=>a && !b) (tagFormula g i .edge) (g.labelBit i (.constant 0)))
def allowedFormula (g : Geometry d) (i r : Term d):=choose (tagFormula g i .leaf) (g.allowedBit i r) (.fixed true)

def actualLabel (s : Shape (Fin m)) (w i j : ℕ):=
  (stageOf ((generate w (postorder s))[i]?)).elim false (fun h=>StableFilter.packed (dropList s w i) h j)
def actualCoord (s : Shape (Fin m)) (w i u j : ℕ):=
  let r:=(generate w (postorder s))[i]?
  if inKind r .edge then (stageOf r).elim false (fun h=>StableFilter.packed (afterDrop s w i (h+1)) u j)
  else if inKind r .leaf then StableFilter.packed (Side.child.coordinates s w i) u j
  else StableFilter.packed (Side.parent.coordinates s w i) u j
def actualFlag (s : Shape (Fin m)) (w i : ℕ) : Kind→Bool
  | .leaf=>inKind ((generate w (postorder s))[i]?) .leaf | .join=>inKind ((generate w (postorder s))[i]?) .join
  | .forget=>actualLabel s w i 0
  | .pass=>inKind ((generate w (postorder s))[i]?) .lift || (inKind ((generate w (postorder s))[i]?) .edge && !(actualLabel s w i 0))
def actualAllowed (s : Shape (Fin m)) (F : CNF (Fin m)) (w i r : ℕ):=
  let y:=(generate w (postorder s))[i]?
  if inKind y .leaf then (Side.child.ordinal y).elim false (localValue s F w r) else true

theorem tag_bit (g : Geometry d) (geo:Exact g v s F w) (db : Banks g v s F w src mem) (i : Term d) (k : Operand.Kind)
    (row:i.eval v<Operand.rowCount (postorder s).length w):
    (tagFormula g i k).Yields v mem (g.afterEdges.eval v) (inKind ((generate w (postorder s))[i.eval v]?) k):=by
  have pos:0<Operand.rowWidth (postorder s).length w:=Nat.zero_lt_succ _
  have bit:=flag_field g geo db i (.constant 0) (.tag k) row pos
  exact bit_yields _ _ _ bit.1 bit.2

theorem coord_bit {s : Shape (Fin m)} {F : CNF (Fin m)} (g : Geometry d) (geo : Exact g v s F w) (db : Banks g v s F w src mem)
    (i u j : Term d) (row:i.eval v<Operand.rowCount (postorder s).length w) (slot:u.eval v<w) (digit:j.eval v<addressWidth m+1):
    (coordFormula g i u j).Yields v mem (g.afterEdges.eval v) (actualCoord s w (i.eval v) (u.eval v) (j.eval v)):=by
  apply choose_yields _ _ _ (tag_bit g geo db i .edge row) (next_selected g geo db i u j row slot digit)
  apply choose_yields _ _ _ (tag_bit g geo db i .leaf row)
  · have h:=route_field g geo db .child i u j row slot digit;exact bit_yields _ _ _ h.1 h.2
  · have h:=route_field g geo db .parent i u j row slot digit;exact bit_yields _ _ _ h.1 h.2

theorem flag_bit {s : Shape (Fin m)} {F : CNF (Fin m)} (g : Geometry d) (geo : Exact g v s F w) (db : Banks g v s F w src mem)
    (i : Term d) (row:i.eval v<Operand.rowCount (postorder s).length w) (k : Kind) :
    (flagFormula g i k).Yields v mem (g.afterEdges.eval v) (actualFlag s w (i.eval v) k):=by
  have live:=label_selected g geo db i (.constant 0) row (Nat.zero_lt_succ _)
  cases k with
  | leaf=>exact tag_bit g geo db i .leaf row
  | join=>exact tag_bit g geo db i .join row
  | forget=>exact live
  | pass=>exact Operand.binary_results _ _ _ (tag_bit g geo db i .lift row) (Operand.binary_results (fun a b=>a && !b) _ _ (tag_bit g geo db i .edge row) live)

theorem allowed_bit {s : Shape (Fin m)} {F : CNF (Fin m)} (g : Geometry d) (geo : Exact g v s F w) (good : Proper s F w)
    (db : Banks g v s F w src mem) (i r : Term d) (row:i.eval v<Operand.rowCount (postorder s).length w) (mask:r.eval v<2^w) :
    (allowedFormula g i r).Yields v mem (g.afterEdges.eval v) (actualAllowed s F w (i.eval v) (r.eval v)):=
  choose_yields _ _ _ (tag_bit g geo db i .leaf row) (local_selected g geo good db i r row mask) (fixed_yields ..)

end Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.RawTableau
#print axioms Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.RawTableau.coord_bit
