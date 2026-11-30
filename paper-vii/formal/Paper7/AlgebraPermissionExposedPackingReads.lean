import Paper7.AlgebraPermissionExposedPackingCode

/-! Every occupancy read is from the immediately preceding physical
occurrence. At occurrence zero it is a real false constant. -/
namespace Paper7.PermissionExposedPackingReads
open PermissionExposedFirstFit PermissionExposedPackingBits PermissionExposedPackingFormula PermissionExposedPackingCode
open WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree
variable {q:ℕ} [NeZero q]

def Source (x i:ℕ) (es:ℕ→Pair q) (m:ℤ→Bool):Prop:=
  ∀r:Fin q,∀a:Bool,m (data x q i a.toNat r.val)=decide (r=owner (es i) a)

theorem endpoint (p:Params (Term d)) (v:Fin d→ℕ) (x b R i dst:ℕ) (spec:pvals p v=⟨x,b,q,R,i⟩)
    (es:ℕ→Pair q) (m:ℤ→Bool) (readable:x+(2*i+2)*q≤b) (src:Source x i es m)
    (lo:b≤dst) (a:Bool) (r:Fin q) (row:Term d) (rv:row.eval v=r.val):
    Means (endF p a.toNat row) v (model m b R es) dst (r=owner (es i) a):=by
  have addr_:(inp p a.toNat row).eval v=data x q i a.toNat r.val:=(input_address p v x b q R i spec _ _).trans (by rw [rv])
  have aa:a.toNat<2:=by cases a <;> decide
  have below:data x q i a.toNat r.val<b:=by
    have lt:=PermissionExposedPackingBits.offset_lt (2*i+2) q (2*i+a.toNat) r.val (by omega) r.isLt
    unfold data;omega
  apply read_
  · rw [addr_];exact below.trans_le lo
  · rw [addr_,←prior m b R es _ below,src,decide_eq_true_eq]

theorem old_load (p:Params (Term d)) (v:Fin d→ℕ) (x b R i:ℕ) (spec:pvals p v=⟨x,b,q,R,i⟩)
    (es:ℕ→Pair q) (m:ℤ→Bool) (r c:Fin q) (t hd cd td:ℕ) (ht:t<R) (row col pos:Term d)
    (rv:row.eval v=r.val) (cv:col.eval v=c.val) (tv:pos.eval v=t):
    Means (occupancy p row col pos) v (model m b R es) (place b q R i hd cd td) (t<state R es i r c):=by
  have ip:p.i.eval v=i:=congrArg Params.i spec
  cases i with
  | zero=>
    apply if_true _ _ _ _ ip
    exact equal (no ..) (by simp [state])
  | succ i=>
    apply if_false _ _ _ _ (by change p.i.eval v≠0;omega)
    have addr_:(raddr p (prev_ p.i 1) (next_ row 2) col pos).eval v=place b q R i (r.val+2) c.val t:=by
      rw [address p v x b q R (i+1) spec]
      simp only [prev_,next_,Term.minus,Term.plus,Term.eval,Bin.eval,ip,rv,cv,tv,Nat.add_sub_cancel]
    apply read_
    · rw [addr_];exact before_time _ _ _ _ _ _ _ _ _ _ (by omega) c.isLt ht
    · rw [addr_,load_cell _ _ _ _ _ _ _ _ ht,decide_eq_true_eq]

theorem first_row (p:Params (Term d)) (v:Fin d→ℕ) (x b R i:ℕ) (spec:pvals p v=⟨x,b,q,R,i⟩)
    (es:ℕ→Pair q) (m:ℤ→Bool) (rpos:0<R) (c:Fin q) (hd cd td:ℕ) (later:0<hd)
    (col:Term d) (cv:col.eval v=c.val):
    Means (good p col) v (model m b R es) (place b q R i hd cd td) (fits R (state R es i) (es i) c):=by
  have ip:p.i.eval v=i:=congrArg Params.i spec
  have addr_:(raddr p p.i (.constant 0) col (.constant 0)).eval v=place b q R i 0 c.val 0:=by
    rw [address p v x b q R i spec];simp only [ip,cv,Term.eval]
  apply read_
  · rw [addr_];exact before_level _ _ _ _ _ _ _ _ _ _ c.isLt rpos later
  · rw [addr_,fit_cell _ _ _ _ _ _ _ rpos,decide_eq_true_eq]

theorem second_row (p:Params (Term d)) (v:Fin d→ℕ) (x b R i:ℕ) (spec:pvals p v=⟨x,b,q,R,i⟩)
    (es:ℕ→Pair q) (m:ℤ→Bool) (rpos:0<R) (c:Fin q) (hd cd td:ℕ) (later:1<hd)
    (col:Term d) (cv:col.eval v=c.val):
    Means (selected p col) v (model m b R es) (place b q R i hd cd td) (c=color R es i):=by
  have ip:p.i.eval v=i:=congrArg Params.i spec
  have addr_:(raddr p p.i (.constant 1) col (.constant 0)).eval v=place b q R i 1 c.val 0:=by
    rw [address p v x b q R i spec];simp only [ip,cv,Term.eval]
  apply read_
  · rw [addr_];exact before_level _ _ _ _ _ _ _ _ _ _ c.isLt rpos later
  · rw [addr_,selected_cell _ _ _ _ _ _ _ rpos,decide_eq_true_eq]

#print axioms old_load
#print axioms endpoint
end Paper7.PermissionExposedPackingReads
