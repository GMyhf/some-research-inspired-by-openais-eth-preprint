import Paper7.NativeGraphPacketCoordinates

/-! Decode both six-bit symbols at an original packet and coordinate.
The modulus, quotient, and digit mask are obtained on the physical
grid; every zero-valued digit remains part of the output file. -/
namespace Paper7.NativeGraphTable
open NativePhysicalSlots.Packing NativePhysicalSlots NativePhysicalSlots.File NativeGraphLabels SourceSeats
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Public PermissionBareRecordRelation PermissionBarePhysicalField

def powerField (b u d:Term k):Field k:=⟨u.plus (.constant 1),
  .and (.pure_ (less index (u.up.plus (.constant 1)))) (powerAt b.up u.up d.up index)⟩
theorem power_read (b u d:Term k) (v:Fin k→ℕ) (m:ℤ→Bool) (C:ℕ)
    (grid:Powers m (b.eval v) (u.eval v) C) (small:d.eval v≤u.eval v) (fits:2^d.eval v≤u.eval v):
    Exact (powerField b u d) v m C (2^d.eval v):=by
  refine ⟨Nat.lt_succ_of_le fits,?_⟩;intro j
  simp only [powerField,Rel.holds,less_,Term.plus,Term.eval,Bin.eval,Term.lifted,index_value]
  by_cases hj:j≤u.eval v
  · rw [and_iff_right (Nat.lt_succ_of_le hj)]
    have h:=read_power b.up u.up d.up index (extend v j) m C
    simp only [Term.lifted,index_value] at h
    exact h grid small hj
  · exact iff_of_false (fun h=>hj (Nat.le_of_lt_succ h.1)) (fun eq=>hj (eq ▸ fits))

def packetWord (first_:Bool) (P:Ports k) (p:Term k):Field k:=
  let cls:=(input p).quot (numCopies P)
  if first_ then cls.quot (input (P.dims 3)) else cls.rem (input (P.dims 3))
def digitField (first_:Bool) (P:Ports k) (b u p d:Term k):Field k:=
  ((packetWord first_ P p).quot (powerField b u ((Term.constant 6).times d))).rem (input (.constant 64))

theorem word_parts (tag:Fin E→Class a) (p:Fin (packets tag)):
    let c:=(unname tag p).1
    ((finFunctionFinEquiv c.1).val=p.val/copies tag/W a) ∧ ((finFunctionFinEquiv c.2).val=p.val/copies tag%W a):=by
  let n:Fin (classes a)×Fin (copies tag):=finProdFinEquiv.symm p
  let w:Fin (W a)×Fin (W a):=finProdFinEquiv.symm n.1
  change (finFunctionFinEquiv (finFunctionFinEquiv.symm w.1)).val=_ ∧ (finFunctionFinEquiv (finFunctionFinEquiv.symm w.2)).val=_
  rw [Equiv.apply_symm_apply,Equiv.apply_symm_apply];exact ⟨rfl,rfl⟩

theorem symbol_read (orient:Bool) (P:Ports k) (b u p d:Term k) (v:Fin k→ℕ) (m:ℤ→Bool) (C:ℕ)
    (x:Fin E→Fin V) (y:Fin E→Fin B) (ready:Ready P v m C a x y) (grid:Powers m (b.eval v) (u.eval v) C)
    (wordFits:W a≤u.eval v) (j:Fin (packets (graphTag x y a))) (coord:Fin a) (pin:p.eval v=j.val) (di:d.eval v=coord.val):
    Exact (digitField orient P b u p d) v m C (labels (graphTag x y a) j orient coord).val:=by
  let tag:=graphTag x y a;let wd:=labels tag j orient
  obtain ⟨_,cp,_⟩:=counts_ P v m C x y ready
  have pos:0<copies tag:=by by_contra! h;have hj:=j.isLt;change j.val<classes a*copies tag at hj;rw [Nat.eq_zero_of_le_zero h,Nat.mul_zero] at hj;omega
  have Wpos:0<W a:=Nat.pow_pos (by decide)
  have W_:Exact (input (P.dims 3)) v m C (W a):=ready.sizes_.2.2.2 ▸ entered _ _ _ _
  have pid:Exact (input p) v m C j.val:=pin ▸ entered _ _ _ _
  have pieces:=word_parts tag j
  have complete:Exact (packetWord orient P p) v m C (finFunctionFinEquiv wd).val:=by
    cases orient
    · change Exact _ _ _ _ (finFunctionFinEquiv (unname tag j).1.2).val;rw [pieces.2];exact (pid.div cp pos).mod W_ Wpos
    · change Exact _ _ _ _ (finFunctionFinEquiv (unname tag j).1.1).val;rw [pieces.1];exact (pid.div cp pos).div W_ Wpos
  let exp_:=(Term.constant 6).times d
  have val_:exp_.eval v=6*coord.val:=by rw [Term.times_value,di];rfl
  have exact_:2^exp_.eval v=64^coord.val:=by rw [val_,pow_mul];rfl
  have small:64^coord.val≤u.eval v:=(Nat.pow_le_pow_right (by decide:0<64) coord.isLt.le).trans wordFits
  have ee:exp_.eval v≤u.eval v:=(Nat.lt_two_pow_self (n:=exp_.eval v)).le.trans (exact_ ▸ small)
  have mask:Exact (powerField b u exp_) v m C (64^coord.val):=exact_ ▸ power_read b u exp_ v m C grid ee (exact_ ▸ small)
  have digit:=PermissionBareWordDigit.read_word wd coord
  rw [←digit]
  exact (complete.div mask (Nat.pow_pos (by decide))).mod (show Exact (input (.constant 64)) v m C 64 from entered _ _ _ _) (by decide)

end Paper7.NativeGraphTable
#print axioms Paper7.NativeGraphTable.symbol_read
