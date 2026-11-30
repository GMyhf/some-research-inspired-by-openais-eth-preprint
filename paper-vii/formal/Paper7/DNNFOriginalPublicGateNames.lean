import Paper7.DNNFOriginalPublicGateQueries

/-! Each candidate child assignment is rebuilt from its real normalized
coordinate list. A key equality includes every original binary name bit;
padded and absent slots are tested separately by their presence flags. -/
namespace Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.RawTableau.GateSource
open OrdinarySource BitStream DefinitionalCNF WordSimulation WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree Formula
open SourceTape SourceTape.BagSource OrdinaryFile.Writer Origins.Operand

def equalNames (p : Ports (Term d)) (i j t h : Term d):Formula d:=
  ClauseScan.every p.a (.binary (· == ·) (key p.up i.up j.up (last d)) (key p.up t.up h.up (last d)))

theorem equal_names {p : Ports (Term d)} {v : Fin d→ℕ} {P : RecordPlan Bool a w} (D:Data (p.values v) P mem)
    (i j t h : Term d) (a0 a1 : Fin P.layout.count) (s0 s1 : Fin w)
    (e0:i.eval v=a0.val) (e1:j.eval v=s0.val) (e2:t.eval v=a1.val) (e3:h.eval v=s1.val):
    (equalNames p i j t h).Yields v mem (p.end_.eval v)
      ((Block.equal a (NicePin.key a0 s0) (NicePin.key a1 s1)).run (pins P) ()):=by
  rw [Block.run_equal]
  let same:=fun h : Fin a=>pins P (.key a0 s0 h)==pins P (.key a1 s1 h)
  have eq:decide (∀h,same h=true)=decide (∀z,pins P (.key a0 s0 z)=pins P (.key a1 s1 z)):=by simp [same]
  rw [←eq]
  apply every_fin p.a _ v mem _ a same D.arity
  intro z
  let va:=extend v z.val
  have v0:=key_value (D.up z.val) i.up j.up (last d) a0 s0 z ((Term.lifted ..).trans e0) ((Term.lifted ..).trans e1) (last_value ..)
  have v1:=key_value (D.up z.val) t.up h.up (last d) a1 s1 z ((Term.lifted ..).trans e2) ((Term.lifted ..).trans e3) (last_value ..)
  have result_:=binary_results (· == ·) _ _ v0 v1
  simpa only [show p.up.end_.eval (extend v z.val)=p.end_.eval v from Term.lifted ..] using result_

def oppositeBit (p : Ports (Term d)) (i t k s j : Term d) (b : Bool):Formula d:=
  .binary (fun bit both=> !(bit == b) && both) (known p j k)
    (.binary (· && ·) (present p i j) (equalNames p i j t s))

theorem opposite_bit {p : Ports (Term d)} {v : Fin d→ℕ} {P : RecordPlan Bool a w} (D:Data (p.values v) P mem)
    (i t k s j : Term d) (i0 t0 : Fin P.layout.count) (k0 : Fin (2^w)) (h0 j0 : Fin w) (b : Bool)
    (iv:i.eval v=i0.val) (tv:t.eval v=t0.val) (kv:k.eval v=k0.val) (sv:s.eval v=h0.val) (jv:j.eval v=j0.val):
    (oppositeBit p i t k s j b).Yields v mem (p.end_.eval v) ((opposite i0 t0 k0 h0 j0 b).run (pins P) ()):=by
  have mh:w<p.bound.eval v:=(size_bounds D).2.2.1
  have kh:2^w<p.bound.eval v:=(size_bounds D).2.1
  have bit:=known_value D j k (jv ▸ j0.isLt.trans mh) (by rw [kv];have:=k0.isLt;omega)
  rw [jv,kv] at bit
  have used:=present_value D i j i0 j0 iv jv
  have equal:=equal_names D i j t s i0 t0 j0 h0 iv jv tv sv
  have run_:=binary_results (fun bit both=> !(bit == b) && both) _ _ bit (binary_results (· && ·) _ _ used equal)
  refine ⟨run_.1,run_.2.trans ?_⟩
  by_cases sign:k0.val.testBit j0.val=b
  · simp [opposite,sign,Block.run]
  · simp [opposite,sign,Block.run_combine]

def inherited (p : Ports (Term d)) (i t k s : Term d) (b : Bool):Formula d:=
  .binary (fun used any=>used && (b ^^ any)) (present p t s)
    (.any p.w (oppositeBit p.up i.up t.up k.up s.up (last d) b))

theorem inherited_value {p : Ports (Term d)} {v : Fin d→ℕ} {P : RecordPlan Bool a w} (D:Data (p.values v) P mem)
    (i t k s : Term d) (i0 t0 : Fin P.layout.count) (k0 : Fin (2^w)) (h0 : Fin w) (b : Bool)
    (iv:i.eval v=i0.val) (tv:t.eval v=t0.val) (kv:k.eval v=k0.val) (sv:s.eval v=h0.val):
    (inherited p i t k s b).Yields v mem (p.end_.eval v) ((childDigit i0 t0 k0 h0 b).run (pins P) ()):=by
  rw [childDigit,Block.run_combine,Block.run_input,anyG_run]
  apply binary_results _ _ _ (present_value D t s t0 h0 tv sv)
  apply some_fin p.w _ v mem _ w _ D.width
  intro j
  have y:=opposite_bit (D.up j.val) i.up t.up k.up s.up (last d) i0 t0 k0 h0 j b
    ((Term.lifted ..).trans iv) ((Term.lifted ..).trans tv) ((Term.lifted ..).trans kv) ((Term.lifted ..).trans sv) (last_value ..)
  simpa only [show p.up.end_.eval (extend v j.val)=p.end_.eval v from Term.lifted ..] using y

end Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.RawTableau.GateSource
#print axioms Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.RawTableau.GateSource.inherited_value
