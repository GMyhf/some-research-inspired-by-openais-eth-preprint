import Paper7.DNNFOriginalPublicGateOperands

/-! A binary node uses the top and the second stack root in positional
order. Both sides of a unary row use its top; a leaf has neither side.
Each candidate is tested against the actual addressed stack, with no
precomputed child table in the initial input. -/
namespace Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.RawTableau.GateSource
open OrdinarySource BitStream DefinitionalCNF WordSimulation WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree Formula
open SourceTape SourceTape.BagSource OrdinaryFile.Writer

def childOption (P : RecordPlan Bool a w) (i : Fin P.layout.count) (b : Bool):=
  ((P.layout.atIndex i.val).delta b).map (i.val-·)

def oneSide (p : Ports (Term d)) (i j : Term d) (side : Bool):Formula d:=
  let top:=Formula.bit (stackOp p i (.constant 0) j)
  let second:=Formula.bit (stackOp p i (.constant 1) j)
  .choose (kind p i .leaf) (.fixed false) (if side then top else .choose (kind p i .join) second top)

theorem stack_value {p : Ports (Term d)} {v : Fin d→ℕ} {P : RecordPlan Bool a w} (h:Data (p.values v) P mem)
    (i j : Term d) (t u : Fin P.layout.count) (hi:i.eval v=t.val) (hj:j.eval v=u.val) (l : ℕ) (small:l≤1):
    (Formula.bit (stackOp p i (.constant l) j)).Yields v mem (p.end_.eval v)
      (Absolute.lane (Absolute.read (encoded P.layout)) t.val l u.val):=by
  have n:(p.values v).n=P.layout.count:=h.nodes
  have table:=h.pile t.val (by rw [n];exact t.isLt.le) l (by omega) u.val (by rw [n];omega)
  have loc:(stackOp p i (.constant l) j).eval v=Origins.Memory.addr (p.values v).stackBase (p.values v).n t.val l u.val:=by
    rw [stackOp,Cuboid.operand_value,hi,hj];rfl
  exact bit_yields _ _ _ (loc ▸ table.1) (loc ▸ table.2)

theorem option_value {p : Ports (Term d)} {v : Fin d→ℕ} {P : RecordPlan Bool a w} (h:Data (p.values v) P mem)
    (i j : Term d) (t u : Fin P.layout.count) (side : Bool) (hi:i.eval v=t.val) (hj:j.eval v=u.val):
    (oneSide p i j side).Yields v mem (p.end_.eval v) (decide (childOption P t side=some u.val)):=by
  let f:=Absolute.read (encoded P.layout)
  have leaf_:=kind_value h i t .leaf hi
  have join_:=kind_value h i t .join hi
  have c:=h.kinds t
  have leaf:pins P (.kind t .leaf)=decide (f t.val=.atom):=(compiled_pin P _).trans c.1
  have join:pins P (.kind t .join)=decide (f t.val=.binary):=(compiled_pin P _).trans c.2
  rw [leaf] at leaf_;rw [join] at join_
  have top:=stack_value h i j t u hi hj 0 (by decide)
  have below:=stack_value h i j t u hi hj 1 (by decide)
  have eq:getSide (Absolute.peek (f t.val) (Absolute.history f t.val)) side=childOption P t side:=Absolute.source_child P.layout t side
  rw [←eq]
  cases side with
  | false=>
    have y:=choose_yields _ _ _ leaf_ (fixed_yields false v mem (p.end_.eval v)) (choose_yields _ _ _ join_ below top)
    have ev:(if decide (f t.val=.atom) then false else if decide (f t.val=.binary) then Absolute.lane f t.val 1 u.val else Absolute.lane f t.val 0 u.val)=
      decide (getSide (Absolute.peek (f t.val) (Absolute.history f t.val)) false=some u.val):=by cases a:f t.val <;> rfl
    exact ⟨y.1,y.2.trans ev⟩
  | true=>
    have y:=choose_yields _ _ _ leaf_ (fixed_yields false v mem (p.end_.eval v)) top
    have ev:(if decide (f t.val=.atom) then false else Absolute.lane f t.val 0 u.val)=
      decide (getSide (Absolute.peek (f t.val) (Absolute.history f t.val)) true=some u.val):=by cases a:f t.val <;> rfl
    exact ⟨y.1,y.2.trans ev⟩

end Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.RawTableau.GateSource
#print axioms Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.RawTableau.GateSource.option_value
