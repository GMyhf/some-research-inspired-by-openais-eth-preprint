import Paper7.DNNFOriginalPublicVisibleTest

/-! Projection preserves displayed variable bit positions and ordered
children. A hidden literal becomes true. A disabled gate becomes false,
including its unused payload. -/
namespace Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.RawTableau.GateSource
open OrdinarySource BitStream DefinitionalCNF WordSimulation WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree Formula Interpreter
open SourceTape SourceTape.BagSource OrdinaryFile.Writer OrdinaryScan Origins.Operand

def extBit (e : V≃Fin m) (z : Gate V (Fin n)) (c : Column) (j : ℕ):Bool:=
  match c with
  | .nonConstant=>gatePins e z .nonConstant | .branch=>gatePins e z .branch | .flag=>gatePins e z .flag
  | .name=>(nameNumber e z).testBit j | .child b=>(childNumber z b).testBit j

def transform (c : Column) (keep seen nc br flag data : Bool):Bool:=
  match c with
  | .nonConstant=>keep && (nc && (br || seen))
  | .branch=>keep && br
  | .flag=>keep && (flag || (nc && (!br && !seen)))
  | .name=>keep && (seen && data)
  | .child _=>keep && data

theorem variable_transform (e : V≃Fin m) (f : W≃Fin n) (node : Gate (V⊕W) (Fin i)) (keep : Bool) (c : Column) (j : ℕ):
    let E:=joined e f
    transform c keep (decide (nameNumber E node<m)) (gatePins E node .nonConstant)
      (gatePins E node .branch) (gatePins E node .flag) (extBit E node c j)=extBit e (if keep then node.forget else .const false) c j:=by
  cases node with
  | const b=>cases keep <;> cases c <;> simp [transform,extBit,gatePins,nameNumber,childNumber,Gate.forget]
  | branch b kids=>cases keep <;> cases c <;> simp [transform,extBit,gatePins,nameNumber,childNumber,Gate.forget]
  | lit z b=>
    cases z with
    | inl x=>cases keep <;> cases c <;> simp [transform,extBit,gatePins,nameNumber,childNumber,Gate.forget,Fin.is_lt]
    | inr y=>cases keep <;> cases c <;> simp [transform,extBit,gatePins,nameNumber,childNumber,Gate.forget]

def keepGate (D : DAG V g) (mode : Bool) (t : Fin g):=if mode then (mark D).flags[t.val] else true

theorem kept_node (D : DAG (V⊕W) g) (mode : Bool) (t : Fin g):
    (OrdinaryFile.Writer.selected mode D).node t=if keepGate D mode t then (D.node t).forget else .const false:=by
  cases mode <;> simp [OrdinaryFile.Writer.selected,projected,projectWith,DAG.project,DAG.mask,keepGate]

def rootOp (p : Ports (Term d)):= (Term.constant 4).plus ((Term.constant 5).times (p.r.times (p.n.minus (.constant 1))))
def markOp (p : Ports (Term d)) (t : Term d):=
  ((endGates p).plus ((rootOp p).times (stride p))).plus (t.plus (.constant 1))
def keepBit (p : Ports (Term d)) (src i : Term d):Formula d:=
  .choose (.bit ((src.plus p.a).plus (.constant 1))) (.bit (markOp p i)) (.fixed true)

theorem keep_value {p : Ports (Term d)} {v : Fin d→ℕ} {c : Term d} {D : DAG V g}
    (X:Partition (p.values v) (c.eval v) cut mode e D mem) (i : Term d) (t : Fin g) (iv:i.eval v=t.val):
    (keepBit p c i).Yields v mem ((cutLimit p c).eval v) (keepGate D mode t):=by
  have source:=X.toGateMemory
  have root:(rootOp p).eval v=D.root.val:=by
    rw [source.root]
    simp only [rootOp,Term.plus,Term.minus,Term.eval,Bin.eval,Term.times_value,rootNumber,Ports.values,Ports.map]
  have loc:(markOp p i).eval v=markAddr ((endGates p).eval v) g D.root.val (t.val+1):=by
    simp only [markOp,Term.plus,Term.eval,Bin.eval,Term.times_value,root,stride_value source,iv,markAddr]
  have bound:markAddr ((endGates p).eval v) g D.root.val (t.val+1)<c.eval v:=by
    have low:=Cuboid.inside ((endGates p).eval v) g (g+1) 1 D.root.val (t.val+1) 0 D.root.isLt (by omega) (by decide)
    rw [index_mark,Nat.mul_one,upper_eq source] at low
    rw [upper_eq source]
    exact low.trans_le X.room
  have val:mem ((markOp p i).eval v)=(mark D).flags[t.val]:=by
    rw [loc,upper_eq source,source.root];exact X.flags t
  have safe:(markOp p i).eval v<(cutLimit p c).eval v:=by
    rw [loc];change _<c.eval v+p.a.eval v+2;omega
  apply choose_yields
  · apply bit_yields
    · change c.eval v+p.a.eval v+1<c.eval v+p.a.eval v+2;omega
    · exact X.modeCell
  · exact bit_yields _ _ _ safe val
  · exact fixed_yields ..

end Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.RawTableau.GateSource
#print axioms Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.RawTableau.GateSource.keep_value
