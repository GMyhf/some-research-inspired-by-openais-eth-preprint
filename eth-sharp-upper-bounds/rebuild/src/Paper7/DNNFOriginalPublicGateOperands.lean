import Paper7.DNNFOriginalPublicGateInventory

/-! Typed public operand formulas read exactly the original assembled
nice-record circuit pins. The same input certificate can be carried
unchanged into each generated bounded loop. -/
namespace Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.RawTableau.GateSource
open OrdinarySource BitStream DefinitionalCNF WordSimulation WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree Formula
open SourceTape SourceTape.BagSource OrdinaryFile.Writer

theorem Data.up {p : Ports (Term d)} {v : Fin d→ℕ} (h:Data (p.values v) P m) (j : ℕ):Data (p.up.values (extend v j)) P m:=by rw [raised];exact h

def known (p : Ports (Term d)) (j n : Term d):Formula d:=.bit (digitOp p j n)
def present (p : Ports (Term d)) (i u : Term d):Formula d:=.bit (nameOp p i u (.constant 0))
def key (p : Ports (Term d)) (i u j : Term d):Formula d:=.bit (nameOp p i u (j.plus (.constant 1)))
def kind (p : Ports (Term d)) (i : Term d) (k : Kind):Formula d:=.bit (flagOp p i k)
def label (p : Ports (Term d)) (i j : Term d):Formula d:=.bit (labelOp p i j)
def allowed (p : Ports (Term d)) (i j : Term d):Formula d:=.bit (allowedOp p i j)

theorem known_value {p : Ports (Term d)} {v : Fin d→ℕ} (h:Data (p.values v) P m) (j x : Term d)
    (jok:j.eval v<p.bound.eval v) (xok:x.eval v<p.bound.eval v+p.bound.eval v):
    (known p j x).Yields v m (p.end_.eval v) ((x.eval v).testBit (j.eval v)):=by
  have f:=h.binary (j.eval v) jok (x.eval v) xok
  apply bit_yields <;> rw [digitOp,MaskTable.operand_value]
  · exact f.1
  · exact f.2

theorem record_value {p : Ports (Term d)} {v : Fin d→ℕ} {P : RecordPlan Bool a w} (h:Data (p.values v) P m)
    (i : Fin P.layout.count) (q : RecordPin a w) (where_ : Term d) (pin : NicePin a P.layout.count w)
    (input:addressInfo P.layout pin=.inl (i,q)) (loc:where_.eval v=addr (p.values v) i.val q):
    (Formula.bit where_).Yields v m (p.end_.eval v) (pins P pin):=by
  have f:=h.cells i q
  rw [compiled_pin,operandValue,input]
  exact bit_yields _ _ _ (loc ▸ f.1) (loc ▸ f.2)

theorem present_value {p : Ports (Term d)} {v : Fin d→ℕ} {P : RecordPlan Bool a w} (h:Data (p.values v) P m)
    (i u : Term d) (t : Fin P.layout.count) (c : Fin w) (hi:i.eval v=t.val) (hu:u.eval v=c.val):
    (present p i u).Yields v m (p.end_.eval v) (pins P (.used t c)):=by
  apply record_value h t (.coordinate (c,.present)) _ _ rfl
  rw [nameOp,Cuboid.operand_value,hi,hu]
  change Cuboid.index _ (p.w.eval v) (p.a.eval v+1) _ _ 0=_
  rw [show p.w.eval v=w from h.width,show p.a.eval v=a from h.arity];rfl

theorem key_value {p : Ports (Term d)} {v : Fin d→ℕ} {P : RecordPlan Bool a w} (h:Data (p.values v) P m)
    (i u j : Term d) (t : Fin P.layout.count) (c : Fin w) (z : Fin a) (hi:i.eval v=t.val) (hu:u.eval v=c.val) (hj:j.eval v=z.val):
    (key p i u j).Yields v m (p.end_.eval v) (pins P (.key t c z)):=by
  apply record_value h t (.coordinate (c,.bit z)) _ _ rfl
  rw [nameOp,Cuboid.operand_value,hi,hu]
  change Cuboid.index _ (p.w.eval v) (p.a.eval v+1) _ _ (j.eval v+1)=_
  rw [show p.w.eval v=w from h.width,show p.a.eval v=a from h.arity,hj];rfl

theorem kind_value {p : Ports (Term d)} {v : Fin d→ℕ} {P : RecordPlan Bool a w} (h:Data (p.values v) P m)
    (i : Term d) (t : Fin P.layout.count) (k : Kind) (hi:i.eval v=t.val):
    (kind p i k).Yields v m (p.end_.eval v) (pins P (.kind t k)):=by
  apply record_value h t (.kind k) _ _ rfl
  simp only [flagOp,Absolute.Bank.slot,Term.plus,Term.eval,Bin.eval,Term.times_value,hi,addr,Cuboid.index,Nat.zero_mul,Nat.one_mul,Nat.add_zero,Ports.values,Ports.map]

theorem label_value {p : Ports (Term d)} {v : Fin d→ℕ} {P : RecordPlan Bool a w} (h:Data (p.values v) P m)
    (i j : Term d) (t : Fin P.layout.count) (z : Fin a) (hi:i.eval v=t.val) (hj:j.eval v=z.val):
    (label p i j).Yields v m (p.end_.eval v) (pins P (.label t z)):=by
  apply record_value h t (.label z) _ _ rfl
  simp only [labelOp,Term.plus,Term.eval,Bin.eval,Term.times_value,hi,hj,addr,Cuboid.index,Nat.zero_mul,Nat.one_mul,Nat.add_zero,Ports.map,Ports.values,
    show p.a.eval v=a from h.arity,Nat.add_assoc]

theorem allowed_value {p : Ports (Term d)} {v : Fin d→ℕ} {P : RecordPlan Bool a w} (h:Data (p.values v) P m)
    (i k : Term d) (t : Fin P.layout.count) (u : Fin (2^w)) (hi:i.eval v=t.val) (hk:k.eval v=u.val):
    (allowed p i k).Yields v m (p.end_.eval v) (pins P (.allowed t u)):=by
  apply record_value h t (.allowed u) _ _ rfl
  simp only [allowedOp,Term.plus,Term.eval,Bin.eval,Term.times_value,hi,hk,addr,Cuboid.index,Nat.zero_mul,Nat.one_mul,Nat.add_zero,Ports.map,Ports.values,
    show p.r.eval v=2^w from h.masks,Nat.add_assoc]

end Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.RawTableau.GateSource
#print axioms Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.RawTableau.GateSource.allowed_value
