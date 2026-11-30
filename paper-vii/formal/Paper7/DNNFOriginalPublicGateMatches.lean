import Paper7.DNNFOriginalPublicGatePinBits
import Paper7.DNNFOriginalPublicGateNames

/-! Separate finite tests recover the exact designated child number and
its recalculated child assignment. All tests read digits generated from
the same original source; the zero-width assignment bank is included. -/
namespace Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.RawTableau.GateSource
open OrdinarySource BitStream DefinitionalCNF WordSimulation WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree Formula
open SourceTape SourceTape.BagSource OrdinaryFile.Writer Origins.Operand

theorem low_bits (x y : Fin n):(∀j : Fin n,x.val.testBit j.val=y.val.testBit j.val) ↔ x=y:=by
  refine ⟨fun h=>Fin.ext (Nat.eq_of_testBit_eq (fun k=>?_)),?_⟩
  · by_cases hk:k<n
    · exact h ⟨k,hk⟩
    · have large:n≤2^k:=(Nat.lt_two_pow_self (n:=n)).le.trans (Nat.pow_le_pow_right (by decide) (by omega))
      rw [Nat.testBit_lt_two_pow (x.isLt.trans_le large),Nat.testBit_lt_two_pow (y.isLt.trans_le large)]
  · rintro rfl j;rfl

def matchNode (p : Ports (Term d)) (i t : Term d) (b : Bool):Formula d:=
  ClauseScan.every p.n (.binary (· == ·) (childBit p.up i.up b (last d)) (known p.up (last d) t.up))

theorem match_node {p : Ports (Term d)} {v : Fin d→ℕ} {P : RecordPlan Bool a w} (D:Data (p.values v) P mem)
    (i t : Term d) (i0 t0 : Fin P.layout.count) (b : Bool) (iv:i.eval v=i0.val) (tv:t.eval v=t0.val):
    (matchNode p i t b).Yields v mem (p.end_.eval v) (decide (child P i0 b=t0)):=by
  let f:=fun j : Fin P.layout.count=>(child P i0 b).val.testBit j.val==t0.val.testBit j.val
  have eq:decide (∀j,f j=true)=decide (child P i0 b=t0):=by simp only [f,beq_iff_eq,low_bits]
  rw [←eq];apply every_fin p.n _ v mem _ P.layout.count f D.nodes
  intro j
  let e:=extend v j.val
  have bound:P.layout.count<p.bound.eval v:=(size_bounds D).1
  have shift:p.up.bound.eval e=p.bound.eval v:=Term.lifted .. 
  have small:j.val<p.up.bound.eval e:=by rw [shift];exact j.isLt.trans bound
  have left:=child_pin (D.up j.val) i.up (last d) i0 b j.val ((Term.lifted ..).trans iv) (last_value ..) small
  have right:=known_value (D.up j.val) (last d) t.up (by rw [last_value];exact small)
    (by rw [Term.lifted,tv,show p.up.bound.eval (extend v j.val)=p.bound.eval v from shift];have:=t0.isLt;omega)
  rw [Term.lifted,tv,last_value] at right
  have res:=binary_results (· == ·) _ _ left right
  rw [show p.up.end_.eval (extend v j.val)=p.end_.eval v from Term.lifted ..] at res
  exact res

def rowNumber (P : RecordPlan Bool a w) (i t : Fin P.layout.count) (k : Fin (2^w)) (b : Bool):Fin (2^w):=
  (bitWord ((childWord i t k b).run (pins P))).toFin

theorem row_digit (P : RecordPlan Bool a w) (i t : Fin P.layout.count) (k : Fin (2^w)) (b : Bool) (j : Fin w):
    (rowNumber P i t k b).val.testBit j.val=(childDigit i t k j b).run (pins P) ():=by
  have bit: (rowNumber P i t k b).val.testBit j.val=(childWord i t k b).run (pins P) j:=bitWord_digit _ j
  exact bit.trans (Block.run_vector ..)

def matchMask (p : Ports (Term d)) (i t k u : Term d) (b : Bool):Formula d:=
  ClauseScan.every p.w (.binary (· == ·) (inherited p.up i.up t.up k.up (last d) b) (known p.up (last d) u.up))

theorem match_mask {p : Ports (Term d)} {v : Fin d→ℕ} {P : RecordPlan Bool a w} (D:Data (p.values v) P mem)
    (i t k u : Term d) (i0 t0 : Fin P.layout.count) (k0 u0 : Fin (2^w)) (b : Bool)
    (iv:i.eval v=i0.val) (tv:t.eval v=t0.val) (kv:k.eval v=k0.val) (uv:u.eval v=u0.val):
    (matchMask p i t k u b).Yields v mem (p.end_.eval v) (decide (rowNumber P i0 t0 k0 b=u0)):=by
  let selected:=rowNumber P i0 t0 k0 b
  let f:=fun j : Fin w=>(childDigit i0 t0 k0 j b).run (pins P) ()==u0.val.testBit j.val
  have eq:decide (∀j,f j=true)=decide (selected=u0):=by
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq,f,beq_iff_eq,←row_digit]
    exact ⟨fun h=>valueBits_inj w (funext h),fun h j=>congrArg (fun z : Fin (2^w)=>z.val.testBit j.val) h⟩
  rw [show rowNumber P i0 t0 k0 b=selected from rfl,←eq]
  apply every_fin p.w _ v mem _ w f D.width
  intro j
  have left:=inherited_value (D.up j.val) i.up t.up k.up (last d) i0 t0 k0 j b
    ((Term.lifted ..).trans iv) ((Term.lifted ..).trans tv) ((Term.lifted ..).trans kv) (last_value ..)
  have B:w<p.bound.eval v:=(size_bounds D).2.2.1
  have R:2^w<p.bound.eval v:=(size_bounds D).2.1
  have bound:p.up.bound.eval (extend v j.val)=p.bound.eval v:=Term.lifted ..
  have right:=known_value (D.up j.val) (last d) u.up (by rw [last_value,bound];exact j.isLt.trans B)
    (by rw [Term.lifted,uv,bound];have:=u0.isLt;omega)
  rw [Term.lifted,uv,last_value] at right
  have result_:=binary_results (· == ·) _ _ left right
  rw [show p.up.end_.eval (extend v j.val)=p.end_.eval v from Term.lifted ..] at result_
  exact result_

end Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.RawTableau.GateSource
#print axioms Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.RawTableau.GateSource.match_mask
