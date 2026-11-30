import Paper7.DNNFOriginalPublicGatePorts

/-! A gate template receives the raw normalized record arrays, the
physical child stack and the independently generated numeral table.
Every numeric bound and every referenced value follows from the same
original machine; all three regions lie below the next output address. -/
namespace Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.RawTableau.GateSource
open OrdinarySource BitStream DefinitionalCNF WordSimulation WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree Interpreter
open SourceTape SourceTape.BagSource OrdinaryFile.Writer

set_option maxRecDepth 8192

structure Data (q : Ports ℕ) (P : RecordPlan Bool a w) (mem : ℤ→Bool):Prop where
  nodes : q.n=P.layout.count
  arity : q.a=a
  width : q.w=w
  masks : q.r=2^w
  size : q.bound=q.n*q.r*5+q.n+q.r+q.a+q.w+1
  cells : ∀i : Fin P.layout.count,∀p : RecordPin a w,addr q i.val p<q.end_ ∧ mem (addr q i.val p)=(P.atIndex i.val).run id p
  kinds : ∀i : Fin P.layout.count,
    (P.atIndex i.val).run id (.kind .leaf)=decide (Absolute.read (encoded P.layout) i.val=.atom) ∧
    (P.atIndex i.val).run id (.kind .join)=decide (Absolute.read (encoded P.layout) i.val=.binary)
  pile : ∀t≤q.n,∀h<q.n+2,∀j<q.n+1,
    Origins.Memory.addr q.stackBase q.n t h j<q.end_ ∧
    mem (Origins.Memory.addr q.stackBase q.n t h j)=Absolute.lane (Absolute.read (encoded P.layout)) t h j
  binary : ∀j<q.bound,∀x<q.bound+q.bound,MaskTable.address q.digits q.bound j x<q.end_ ∧
    mem (MaskTable.address q.digits q.bound j x)=x.testBit j

theorem inventory {s : Shape (Fin m)} {F : CNF (Fin m)} (g : Geometry d) (v : Fin d→ℕ) (geo:Exact g v s F w)
    (good:Proper s F w) (mem : ℤ→Bool) (bank:Numerals g v s F w mem):Data ((ports g).values v) (plan s F w) mem:=by
  have end_ : g.available.eval v=g.afterStack.eval v+g.bound.eval v*(g.bound.eval v+g.bound.eval v):=by
    simp only [Geometry.available,Term.plus,Term.eval,Bin.eval,Term.times_value]
  have safe:g.afterStack.eval v≤g.available.eval v:=by rw [end_];exact Nat.le_add_right _ _ 
  have low:g.afterRecords.eval v≤g.afterStack.eval v:=by rw [after_stack_value];exact Nat.le_add_right _ _
  refine ⟨nodes_value g v geo,geo.digits,geo.width,geo.masks,?_,?_,?_,?_,?_⟩
  · change g.bound.eval v=_
    rw [bound_math,gates_math];rfl
  · intro i p
    rw [raw_addr]
    exact ⟨((inside_record g v geo i.val i.isLt p).trans_le low).trans_le safe,bank.tree.records i.val i.isLt p⟩
  · intro i
    have src:=source_row s F w i.val good i.isLt
    have x:=source_arity s F w i.val i.isLt
    exact ⟨(congrFun src.2 (.kind .leaf)).symm.trans x.1,(congrFun src.2 (.kind .join)).symm.trans x.2⟩
  · intro t ht h hh j hj
    have inside:=Cuboid.inside (g.afterRecords.eval v) (g.nodes.eval v+1) (g.nodes.eval v+2) (g.nodes.eval v+1) t h j (Nat.lt_succ_of_le ht) hh hj
    rw [←after_stack_value] at inside
    exact ⟨inside.trans_le safe,bank.tree.stack t ht h hh j hj⟩
  · intro j hj x hx
    change j<g.bound.eval v at hj
    change x<g.bound.eval v+g.bound.eval v at hx
    have lim:=Nat.mul_le_mul_right (g.bound.eval v+g.bound.eval v) hj
    rw [Nat.succ_mul] at lim
    refine ⟨?_,bank.bit j hj x hx⟩
    change g.afterStack.eval v+j*(g.bound.eval v+g.bound.eval v)+x<g.available.eval v
    rw [end_];omega

def child (P : RecordPlan Bool a w) (i : Fin P.layout.count) (b : Bool):Fin P.layout.count:=
  ⟨(((P.layout.atIndex i.val).delta b).map (i.val-·)).getD 0,by
    cases h:(P.layout.atIndex i.val).delta b with
    | none=>exact Nat.zero_lt_of_lt i.isLt
    | some n=>exact (Nat.sub_le i.val n).trans_lt i.isLt⟩

theorem child_word (P : RecordPlan Bool a w) (i : Fin P.layout.count) (b : Bool) (j : Fin (addressWidth P.layout.count)):
    pins P (.child i b j)=(child P i b).val.testBit j.val:=by
  rw [compiled_pin]
  have optionBits (x : Option ℕ):x.elim false (fun a=>(i.val-a).testBit j.val)=((x.map (i.val-·)).getD 0).testBit j.val:=by
    cases x <;> simp
  exact optionBits ((P.layout.atIndex i.val).delta b)

theorem gate_address (i : Fin N) (k : Fin (2^w)) (z : Part):
    ((addrCode N w) (entry i k z)).val=(Part.number z).val+5*(k.val+2^w*i.val):=rfl

end Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.RawTableau.GateSource
#print axioms Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.RawTableau.GateSource.inventory
