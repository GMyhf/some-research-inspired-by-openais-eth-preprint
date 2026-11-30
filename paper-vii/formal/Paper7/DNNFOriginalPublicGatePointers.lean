import Paper7.DNNFOriginalPublicGateMatches

/-! The pointer formula scans actual ordered child roots and candidate
assignment rows. Its value equals the existing bit compiler's pointer,
including the root and every digit of a predecessor gate index. -/
namespace Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.RawTableau.GateSource
open OrdinarySource BitStream DefinitionalCNF WordSimulation WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree Formula
open SourceTape SourceTape.BagSource OrdinaryFile.Writer Origins.Operand

def gateNumber (p : Ports (Term d)) (i k : Term d) (part : Part):Term d:=
  (Term.constant (Part.number part).val).plus ((Term.constant 5).times (k.plus (p.r.times i)))
def fixedBit (p : Ports (Term d)) (i k : Term d) (q : Part) (j : Term d):Formula d:=known p j (gateNumber p i k q)

theorem fixed_value {p : Ports (Term d)} {v : Fin d→ℕ} {P : RecordPlan Bool a w} (D:Data (p.values v) P mem)
    (i k j : Term d) (i0 : Fin P.layout.count) (k0 : Fin (2^w)) (q : Part)
    (iv:i.eval v=i0.val) (kv:k.eval v=k0.val) (hi:j.eval v<p.bound.eval v):
    (fixedBit p i k q j).Yields v mem (p.end_.eval v) (addressBit i0 k0 q (j.eval v)):=by
  let addr0:=(addrCode P.layout.count w) (entry i0 k0 q)
  have pos:(gateNumber p i k q).eval v=addr0.val:=by
    simp only [gateNumber,Term.plus,Term.eval,Bin.eval,Term.times_value,iv,kv,show p.r.eval v=2^w from D.masks]
    exact (gate_address i0 k0 q).symm
  have bound:addr0.val<p.bound.eval v:=addr0.isLt.trans (size_bounds D).2.2.2.2
  have bit:=known_value D j (gateNumber p i k q) hi (by rw [pos];omega)
  rw [pos] at bit;exact bit

theorem pointer_reference (P : RecordPlan Bool a w) (i : Fin P.layout.count) (k : Fin (2^w)) (side b : Bool) (j : ℕ):
    (pointer i k side b j).run (pins P) ()=addressBit (child P i side) (rowNumber P i (child P i side) k b) .result j:=by
  let t:=child P i side
  have selected:(pins P) ∘ NicePin.child i side=addressBits t:=funext (child_word P i side)
  rw [pointer,selectNode_value _ _ _ _ t selected]
  apply finiteLookup_value
  funext h
  exact (Block.run_vector ..).trans (row_digit P i t k b h).symm

theorem one_value (v : Fin k) (f : Fin k→Bool): (List.finRange k).any (fun u=>decide (v=u) && f u)=f v:=by
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true,List.mem_finRange,true_and,Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨i,eq,b⟩;exact eq ▸ b
  · intro b;exact ⟨v,rfl,b⟩

def maskLookup (p : Ports (Term d)) (i t k j : Term d) (b : Bool):Formula d:=
  .any p.r (.binary (· && ·) (matchMask p.up i.up t.up k.up (last d) b) (fixedBit p.up t.up (last d) .result j.up))
def follow (p : Ports (Term d)) (i k : Term d) (side b : Bool) (j : Term d):Formula d:=
  .any p.n (.binary (· && ·) (matchNode p.up i.up (last d) side) (maskLookup p.up i.up (last d) k.up j.up b))

theorem lookup_value {p : Ports (Term d)} {v : Fin d→ℕ} {P : RecordPlan Bool a w} (D:Data (p.values v) P mem)
    (i t k j : Term d) (i0 t0 : Fin P.layout.count) (k0 : Fin (2^w)) (b : Bool)
    (iv:i.eval v=i0.val) (tv:t.eval v=t0.val) (kv:k.eval v=k0.val) (fit:j.eval v<p.bound.eval v):
    (maskLookup p i t k j b).Yields v mem (p.end_.eval v) (addressBit t0 (rowNumber P i0 t0 k0 b) .result (j.eval v)):=by
  let f:=fun (u : Fin (2^w))=>addressBit t0 u .result (j.eval v)
  rw [show addressBit t0 (rowNumber P i0 t0 k0 b) .result (j.eval v)=f (rowNumber P i0 t0 k0 b) from rfl,←one_value (rowNumber P i0 t0 k0 b) f]
  apply some_fin p.r _ v mem _ (2^w) _ D.masks
  intro u
  have lhs:=match_mask (D.up u.val) i.up t.up k.up (last d) i0 t0 k0 u b
    ((Term.lifted ..).trans iv) ((Term.lifted ..).trans tv) ((Term.lifted ..).trans kv) (last_value ..)
  have rhs:=fixed_value (D.up u.val) t.up (last d) j.up t0 u .result ((Term.lifted ..).trans tv) (last_value ..)
    (by rw [Term.lifted,show p.up.bound.eval (extend v u.val)=p.bound.eval v from Term.lifted ..];exact fit)
  rw [Term.lifted] at rhs
  have out:=binary_results (· && ·) _ _ lhs rhs
  rw [show p.up.end_.eval (extend v u.val)=p.end_.eval v from Term.lifted ..] at out
  exact out

theorem follow_value {p : Ports (Term d)} {v : Fin d→ℕ} {P : RecordPlan Bool a w} (D:Data (p.values v) P mem)
    (i k j : Term d) (i0 : Fin P.layout.count) (k0 : Fin (2^w)) (side b : Bool)
    (iv:i.eval v=i0.val) (kv:k.eval v=k0.val) (fit:j.eval v<p.bound.eval v):
    (follow p i k side b j).Yields v mem (p.end_.eval v) ((pointer i0 k0 side b (j.eval v)).run (pins P) ()):=by
  let f:=fun t : Fin P.layout.count=>addressBit t (rowNumber P i0 t k0 b) .result (j.eval v)
  rw [pointer_reference,show addressBit (child P i0 side) (rowNumber P i0 (child P i0 side) k0 b) .result (j.eval v)=f (child P i0 side) from rfl,
      ←one_value (child P i0 side) f]
  apply some_fin p.n _ v mem _ P.layout.count _ D.nodes
  intro t
  have lhs:=match_node (D.up t.val) i.up (last d) i0 t side ((Term.lifted ..).trans iv) (last_value ..)
  have rhs:=lookup_value (D.up t.val) i.up (last d) k.up j.up i0 t k0 b ((Term.lifted ..).trans iv) (last_value ..) ((Term.lifted ..).trans kv)
    (by rw [Term.lifted,show p.up.bound.eval (extend v t.val)=p.bound.eval v from Term.lifted ..];exact fit)
  rw [Term.lifted] at rhs
  have out:=binary_results (· && ·) _ _ lhs rhs
  rw [show p.up.end_.eval (extend v t.val)=p.end_.eval v from Term.lifted ..] at out
  exact out

end Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.RawTableau.GateSource
#print axioms Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.RawTableau.GateSource.follow_value
