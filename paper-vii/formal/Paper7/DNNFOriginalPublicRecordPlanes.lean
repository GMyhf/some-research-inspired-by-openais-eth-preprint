import Paper7.DNNFOriginalPublicRowScopes

/-! Four finite rectangles hold the typed normalized gate-record inputs.
The public tag selector is a fixed four-way Boolean branch; a label
contains the actual source-width name bits with no unary name field. -/
namespace Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.RawTableau
open OrdinarySource DefinitionalCNF BitStream WordSimulation.MultiTape BooleanTree CounterCode.Stmt.Emitter Formula
open SourceTape.BagSource Origins OrdinaryFile.Writer

inductive Plane | coordinates | labels | kinds | allowed deriving DecidableEq

def kindAt : ℕ→Kind | 0=>.leaf | 1=>.pass | 2=>.forget | _=>.join
def kindIndex : Kind→Fin 4 | .leaf=>0 | .pass=>1 | .forget=>2 | .join=>3
theorem indexed_kind (k : Kind):kindAt (kindIndex k).val=k:=by cases k <;> rfl

def pickKind (g : Geometry d) (i h : Term d):=
  Operand.whenEq h (.constant 0) (flagFormula g i .leaf)
    (Operand.whenEq h (.constant 1) (flagFormula g i .pass)
      (Operand.whenEq h (.constant 2) (flagFormula g i .forget) (flagFormula g i .join)))

theorem picked_kind {s : Shape (Fin m)} {F : CNF (Fin m)} (g : Geometry d) (geo : Exact g v s F w) (db : Banks g v s F w src mem)
    (i h : Term d) (row:i.eval v<Operand.rowCount (postorder s).length w):
    (pickKind g i h).Yields v mem (g.afterEdges.eval v) (actualFlag s w (i.eval v) (kindAt (h.eval v))):=by
  have result_:=Operand.lift_eq h (.constant 0) _ _ (flag_bit g geo db i row .leaf)
    (Operand.lift_eq h (.constant 1) _ _ (flag_bit g geo db i row .pass)
      (Operand.lift_eq h (.constant 2) _ _ (flag_bit g geo db i row .forget) (flag_bit g geo db i row .join)))
  refine ⟨result_.1,result_.2.trans ?_⟩
  generalize height:h.eval v=t
  cases t with
  | zero=>rfl
  | succ t=>cases t with
    | zero=>rfl
    | succ t=>cases t <;> rfl

def Plane.level (g : Geometry d) : Plane→Term d | .coordinates=>g.width | _=>.constant 1
def Plane.columns (g : Geometry d) : Plane→Term d | .coordinates=>g.slotWidth | .labels=>g.digits | .kinds=>.constant 4 | .allowed=>g.masks
def height (w : ℕ):Plane→ℕ | .coordinates=>w | _=>1
def widthOf (a R : ℕ):Plane→ℕ | .coordinates=>a+1 | .labels=>a | .kinds=>4 | .allowed=>R

def Plane.bit (g : Geometry d) (i u j : Term d) : Plane→Formula d
  | .coordinates=>coordFormula g i u j
  | .labels=>g.labelBit i (j.plus (.constant 1))
  | .kinds=>pickKind g i j
  | .allowed=>allowedFormula g i j

def Plane.data (s : Shape (Fin m)) (F : CNF (Fin m)) (w i u j : ℕ):Plane→Bool
  | .coordinates=>actualCoord s w i u j | .labels=>actualLabel s w i (j+1)
  | .kinds=>actualFlag s w i (kindAt j) | .allowed=>actualAllowed s F w i j

theorem sizes {s : Shape (Fin m)} {F : CNF (Fin m)} (p : Plane) (g : Geometry d) (geo : Exact g v s F w):
    (p.level g).eval v=height w p ∧ (p.columns g).eval v=widthOf (addressWidth m) (2^w) p:=by
  cases p <;> simp only [Plane.level,Plane.columns,height,widthOf,Geometry.slotWidth,Term.plus,Term.eval,Bin.eval,geo.width,geo.digits,geo.masks,and_self]

theorem plane_bit {s : Shape (Fin m)} {F : CNF (Fin m)} (p : Plane) (g : Geometry d) (geo : Exact g v s F w) (good : Proper s F w)
    (db : Banks g v s F w src mem) (i u j : Term d) (row:i.eval v<Operand.rowCount (postorder s).length w)
    (slot:u.eval v<height w p) (digit:j.eval v<widthOf (addressWidth m) (2^w) p):
    (p.bit g i u j).Yields v mem (g.afterEdges.eval v) (p.data s F w (i.eval v) (u.eval v) (j.eval v)):=by
  cases p with
  | coordinates=>exact coord_bit g geo db i u j row slot digit
  | labels=>exact label_selected g geo db i (j.plus (.constant 1)) row (Nat.succ_lt_succ digit)
  | kinds=>exact picked_kind g geo db i j row
  | allowed=>exact allowed_bit g geo good db i j row digit

end Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.RawTableau
#print axioms Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.RawTableau.plane_bit
