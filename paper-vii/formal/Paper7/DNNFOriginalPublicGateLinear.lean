import Paper7.DNNFOriginalPublicGateRelabel

/-! The existing work area is already consecutive in gate-number order.
A later scan can access the fields of an arbitrary numerical gate with a
single publicly computed address expression. The digit and root banks
remain available beside the gate table. -/
namespace Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.RawTableau.GateSource
open OrdinarySource BitStream DefinitionalCNF WordSimulation WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree Formula Interpreter
open SourceTape SourceTape.BagSource OrdinaryFile.Writer

def fieldAt (base K i : ℕ) (c : Column) (j : ℕ):=base+i*(6*K)+c.number*K+j
def fieldOp (base K i : Term d) (c : Column) (j : Term d):=
  ((base.plus (i.times ((Term.constant 6).times K))).plus ((Term.constant c.number).times K)).plus j

theorem field_op (b K i : Term d) (c : Column) (j : Term d) (v : Fin d→ℕ):
    (fieldOp b K i c j).eval v=fieldAt (b.eval v) (K.eval v) (i.eval v) c (j.eval v):=by
  simp only [fieldOp,fieldAt,Term.plus,Term.eval,Bin.eval,Term.times_value]

theorem linear_addr (p : Ports ℕ) (P : RecordPlan Bool a w) (r:p.r=2^w)
    (x : Fin (P.layout.count*2^w*5)) (q : GatePin a x.val):
    busPos p P (.inl ⟨x,q⟩)=fieldAt p.end_ p.bound x.val (Column.ofPin q) (digit q):=by
  obtain ⟨⟨⟨i,k⟩,z⟩,rfl⟩:=(addrCode P.layout.count w).surjective x
  simp only [busPos,Equiv.symm_apply_apply,gatePos,Cuboid.index,fieldAt,number,r]
  change _ = p.end_+(z.number.val+5*(k.val+2^w*i.val))*(6*p.bound)+(Column.ofPin q).number*p.bound+digit q
  ring

theorem field_inside (base g K i : ℕ) (c : Column) (j : ℕ) (hi:i<g) (hj:j<K):
    fieldAt base K i c j<base+g*(6*K):=by
  have col:c.number<6:=by cases c <;> (try rename_i b;cases b) <;> decide
  have row:=Nat.mul_le_mul_right (6*K) hi
  have slot:=Nat.mul_le_mul_right K col
  rw [Nat.succ_mul] at row slot
  unfold fieldAt;omega

structure GateMemory (p : Ports ℕ) (e : V≃Fin m) (D : DAG V g) (mem : ℤ→Bool):Prop where
  arity : p.a=addressWidth m
  gateCount : p.n*p.r*5=g
  size : g<p.bound
  bits : ∀j<p.bound,∀x<p.bound+p.bound,MaskTable.address p.digits p.bound j x<p.end_ ∧
    mem (MaskTable.address p.digits p.bound j x)=x.testBit j
  fields : ∀i : Fin g,∀q : GatePin (addressWidth m) i.val,
    mem (fieldAt p.end_ p.bound i.val (Column.ofPin q) (digit q))=gatePins e (D.node i) q
  root : D.root.val=rootNumber p.n p.r

theorem root_eq {p : Ports (Term d)} {v : Fin d→ℕ} {P : RecordPlan Bool (addressWidth m) w}
    (D:Data (p.values v) P old) (G : DAG (Fin m) (P.layout.count*2^w*5))
    (B:(niceBlock (addressWidth m) P.layout.count w).run (pins P)=dagPins (Equiv.refl _) G):
    G.root.val=rootNumber (p.n.eval v) (p.r.eval v):=by
  rw [show p.n.eval v=P.layout.count from D.nodes,show p.r.eval v=2^w from D.masks,←root_number]
  apply congrArg Fin.val
  apply addressBits_inj
  funext j
  have h:=congrFun B (.inr j)
  change (Block.vector _ _).run (pins P) j=G.root.val.testBit j.val at h
  rw [Block.run_vector,root_read,←root_number] at h
  exact h.symm

theorem gate_memory {p : Ports (Term d)} {v : Fin d→ℕ} {P : RecordPlan Bool (addressWidth m) w}
    (F:Data (p.values v) P old) (e : V≃Fin m) (D : DAG V (P.layout.count*2^w*5))
    (B:(niceBlock _ P.layout.count w).run (pins P)=dagPins e D) (root_:D.root.val=rootNumber (p.n.eval v) (p.r.eval v)):
    GateMemory (p.values v) e D (rows 0 old ((gateGrid p).rows v)):=by
  refine ⟨F.arity,?_,(size_bounds F).2.2.2.2,?_,?_,root_⟩
  · rw [F.nodes,F.masks]
  · intro j hj x hx
    have yes:=F.binary j hj x hx;exact ⟨yes.1,((gate_grid F).2 _ yes.1).trans yes.2⟩
  · intro i q
    have y:=(bus_field F (.inl ⟨i,q⟩)).trans (congrFun B (.inl ⟨i,q⟩))
    rwa [linear_addr _ P F.masks] at y

end Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.RawTableau.GateSource
#print axioms Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.RawTableau.GateSource.gate_memory
